import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2451797 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816283967642) (lf 1630362445917274154) (lf 15033811040)) (node (lf 10134659219) (lf 7181295691) (lf 2039929) (lf 10134659219)) (node (lf 532509) (lf 8265082710607389065360) (lf 3178821) (lf 532509)) (node (lf 16174686383) (lf 123709890863261) (lf 3228021) (lf 16174686383))) (node (node (lf 13355901063) (lf 11806492703664571351088) (lf 1974509) (lf 123157785346106)) (node (lf 1677910023) (lf 14832738507) (lf 16443482301) (lf 1677910023)) (node (lf 417827) (lf 14832804051) (lf 3244369) (lf 417827)) (node (lf 133053390700723) (lf 123709958095064) (lf 3539327) (lf 133053390700723))) (node (node (lf 11476885643) (lf 1630279) (lf 1990771) (lf 15435874371)) (node (lf 972878684850667668) (lf 122609573945487) (lf 3187075) (lf 972878684850667668)) (node (lf 58827831861259) (lf 1777753) (lf 3375457) (lf 58827831861259)) (node (lf 100617327796375) (lf 958565) (lf 100065759117336) (lf 100617327796375))) (node (node (lf 927837190347636870) (lf 5973352521) (lf 2007157) (lf 16107044965)) (node (lf 102265051635858) (lf 123709085573325) (lf 3326247) (lf 102265051635858)) (node (lf 1450125) (lf 1117012018828214424) (lf 3391851) (lf 1450125)) (node (lf 66524279021593) (lf 66528037642281) (lf 128653330300956) (lf 66524279021593)))) (node (node (node (lf 9799024774) (lf 12953559227) (lf 129758144512170) (lf 16107552880)) (node (lf 12013723795) (lf 129206509478091) (lf 13872528070710125068344) (lf 12013723795)) (node (lf 794649) (lf 7718215763) (lf 3293509) (lf 794649)) (node (lf 12953460881) (lf 1008927826794610844) (lf 3375481) (lf 12953460881))) (node (node (lf 109960827576454) (lf 12953551024) (lf 70926084186217) (lf 136351925076026)) (node (lf 188423) (lf 14027432077) (lf 15839494332) (lf 188423)) (node (lf 10846928731713944436742) (lf 14564368533) (lf 3473751) (lf 10846928731713944436742)) (node (lf 7852171315) (lf 1859683) (lf 100065222246416) (lf 7852171315))) (node (node (lf 10537279629) (lf 5302181895) (lf 1666395641519685682) (lf 13825253454)) (node (lf 3959660571) (lf 999913480378728590) (lf 3449251) (lf 3959660571)) (node (lf 11745452171) (lf 8120967257) (lf 3260771) (lf 11745452171)) (node (lf 1107986675685277846) (lf 1612345848116068390) (lf 123155503644696) (lf 1107986675685277846))) (node (node (lf 114910844559503) (lf 15638012103) (lf 16712114419) (lf 136354877866086)) (node (lf 846763051944411276) (lf 132505178595529) (lf 3424567) (lf 846763051944411276)) (node (lf 1941645) (lf 190221686292554) (lf 3244397) (lf 1941645)) (node (lf 136901614297241) (lf 136905372803303) (lf 1425443) (lf 136901614297241)))) (node (node (node (lf 4764852231) (lf 12953559197) (lf 1941613) (lf 12214362166)) (node (lf 14161436819) (lf 128656686538890) (lf 136905641238745) (lf 14161436819)) (node (lf 1946361873) (lf 14228807826) (lf 3342667) (lf 1946361873)) (node (lf 1466419) (lf 6510321753) (lf 3219847) (lf 1466419))) (node (node (lf 5033287691) (lf 680003) (lf 13577380161132188794928) (lf 12885729344)) (node (lf 83573018345606) (lf 1695823) (lf 2015454) (lf 83573018345606)) (node (lf 127005338427527) (lf 9003002018649834406036) (lf 3440987) (lf 127005338427527)) (node (lf 30239992635415) (lf 106994141370980030466244642) (lf 123154966773776) (lf 30239992635415))) (node (node (lf 5301723143) (lf 127007486173319) (lf 134706483716307) (lf 133054732320846)) (node (lf 221203) (lf 53331750412365) (lf 3383707) (lf 221203)) (node (lf 102816082649227) (lf 136904298930389) (lf 3408231) (lf 102816082649227)) (node (lf 1515577) (lf 1044962122311188646) (lf 136349643374616) (lf 1515577))) (node (node (lf 936845489248256140) (lf 15638143177) (lf 136355885498580) (lf 136355548954736)) (node (lf 990895282651824268) (lf 132505178595473) (lf 3391803) (lf 990895282651824268)) (node (lf 96768768688294) (lf 1810525) (lf 3457393) (lf 96768768688294)) (node (lf 136352328261784) (lf 136355549880550) (lf 15435874339) (lf 136352328261784)))) (node (node (node (lf 10134610055) (lf 1581121) (lf 16175177963) (lf 136351656640566)) (node (lf 116558702747794) (lf 6241787981) (lf 1121531563521933496) (lf 116558702747794)) (node (lf 6510092313) (lf 6241853525) (lf 3457359) (lf 6510092313)) (node (lf 102816619585683) (lf 123710025212113) (lf 3408255) (lf 102816619585683))) (node (node (lf 13624254603) (lf 1679561) (lf 132506990739664) (lf 133053792796736)) (node (lf 119309428007061) (lf 1504246261309063182) (lf 8657969249) (lf 119309428007061)) (node (lf 7046766631) (lf 188022394601542) (lf 3178845) (lf 7046766631)) (node (lf 101717107957927) (lf 16242262243) (lf 133050571571216) (lf 101717107957927))) (node (node (lf 113811198713999) (lf 1646665) (lf 1108019665061036210) (lf 128657893703776)) (node (lf 3959644179) (lf 53331750412305) (lf 3178789) (lf 3959644179)) (node (lf 1548459) (lf 123709622395033) (lf 3211625) (lf 1548459)) (node (lf 66524279136281) (lf 66528037642343) (lf 105563585773596) (lf 66524279136281))) (node (node (lf 1812127763) (lf 1663051) (lf 16577880295) (lf 1812127763)) (node (lf 1812127759) (lf 132506252353737) (lf 3350935) (lf 1812127759)) (node (lf 1450033) (lf 12839366271999003951132) (lf 3473779) (lf 1450033)) (node (lf 1414162721943142426) (lf 1925227) (lf 12483674170) (lf 1414162721943142426))))) (node (node (node (node (lf 1138823) (lf 1548349) (lf 1630361895557480490) (lf 1425509)) (node (lf 10403094675) (lf 5302214667) (lf 66528306077785) (lf 10403094675)) (node (lf 794653) (lf 1728595) (lf 3195205) (lf 794653)) (node (lf 106114751783057) (lf 15101304989) (lf 3277173) (lf 106114751783057))) (node (node (lf 13356032135) (lf 106115557171377) (lf 16175177933) (lf 128655343566906)) (node (lf 3691192343) (lf 15906480331) (lf 16376496348) (lf 3691192343)) (node (lf 811043) (lf 16443416787) (lf 3359063) (lf 811043)) (node (lf 133053122240658) (lf 123709958095056) (lf 83572547584016) (lf 133053122240658))) (node (node (lf 13624369291) (lf 5302198343) (lf 64329148555347) (lf 16107044931)) (node (lf 972878684850667656) (lf 122609439694991) (lf 3195139) (lf 972878684850667656)) (node (lf 1342104577679573002) (lf 6510288981) (lf 3490145) (lf 1342104577679573002)) (node (lf 135801968418967) (lf 1892455) (lf 102264782405656) (lf 135801968418967))) (node (node (lf 1187857) (lf 7047094345) (lf 66528306159669) (lf 16241279077)) (node (lf 102265051635850) (lf 132505178595533) (lf 3309867) (lf 102265051635850)) (node (lf 1941681) (lf 6241804363) (lf 3441003) (lf 1941681)) (node (lf 94300641436780481642561560) (lf 108807456308923179341512744) (lf 131951865233436) (lf 94300641436780481642561560)))) (node (node (node (lf 1105927) (lf 12685107357) (lf 129758144315562) (lf 16241770610)) (node (lf 14161207443) (lf 129206509461643) (lf 13872528070709319761976) (lf 14161207443)) (node (lf 532497) (lf 942163) (lf 3342661) (lf 532497)) (node (lf 16174817457) (lf 15101321423) (lf 3424633) (lf 16174817457))) (node (node (lf 1138699) (lf 12953518256) (lf 62129722695761) (lf 12885450816)) (node (lf 450583) (lf 15906611405) (lf 134156258083004) (lf 450583)) (node (lf 10847144904496058220550) (lf 16443482325) (lf 3490135) (lf 10847144904496058220550)) (node (lf 4094107701) (lf 63229100089443) (lf 102264245534736) (lf 4094107701))) (node (node (lf 1171471) (lf 6912794631) (lf 1666395090623021106) (lf 126457662455886)) (node (lf 237595) (lf 999913480378695822) (lf 3482023) (lf 237595)) (node (lf 15772016811) (lf 6510288921) (lf 3309923) (lf 15772016811)) (node (lf 9076626847213796245654) (lf 1612345298024710182) (lf 126454038577176) (lf 9076626847213796245654))) (node (node (lf 114910844559501) (lf 14564335817) (lf 136905641320661) (lf 131957099724906)) (node (lf 990878240020267148) (lf 114912858284177) (lf 3506487) (lf 990878240020267148)) (node (lf 97318524510375) (lf 190221686292506) (lf 3285391) (lf 97318524510375)) (node (lf 136902151184537) (lf 132506789404873) (lf 12885426211) (lf 136902151184537)))) (node (node (node (lf 2617434119) (lf 1581245) (lf 62129722712141) (lf 113261912113206)) (node (lf 7748434236364146507923) (lf 1679437) (lf 136905641238713) (lf 7748434236364146507923)) (node (lf 6509797401) (lf 1744981) (lf 3359055) (lf 6509797401)) (node (lf 63225878470707) (lf 6510288977) (lf 3416479) (lf 63225878470707))) (node (node (lf 2885902347) (lf 811075) (lf 13577380161131920359472) (lf 126456722931776)) (node (lf 100065692762246) (lf 44535523139655) (lf 8658034801) (lf 100065692762246)) (node (lf 126455515504774) (lf 5973368903) (lf 3473755) (lf 126455515504774)) (node (lf 1396146674501828630) (lf 133606435250403) (lf 126453501706256) (lf 1396146674501828630))) (node (node (lf 96216999387275) (lf 113263121064070) (lf 134706483716275) (lf 136353267253326)) (node (lf 3959644171) (lf 62127843434573) (lf 3408159) (lf 3959644171)) (node (lf 129205167055019) (lf 123709622493337) (lf 3424615) (lf 129205167055019)) (node (lf 35737953558553) (lf 1108013067185733798) (lf 11678220316) (lf 35737953558553))) (node (node (lf 936845489248256136) (lf 14564270217) (lf 16712130803) (lf 136355683172466)) (node (lf 221207) (lf 132506252353741) (lf 3440955) (lf 221207)) (node (lf 96768768688270) (lf 6510321749) (lf 3482023) (lf 96768768688270)) (node (lf 32439015923739) (lf 131957033582792) (lf 16107044899) (lf 32439015923739)))) (node (node (node (lf 11208351879) (lf 4362575929) (lf 15906726093) (lf 105565599039546)) (node (lf 1237015) (lf 7315529805) (lf 1121531563521802424) (lf 1237015)) (node (lf 6510092305) (lf 7852466261) (lf 3490127) (lf 6510092305)) (node (lf 133603213631667) (lf 123710025179345) (lf 3441023) (lf 133603213631667))) (node (node (lf 10403045515) (lf 1745097) (lf 132506990739632) (lf 136352327729216)) (node (lf 119309428007049) (lf 1504246261309030414) (lf 8657969217) (lf 119309428007049)) (node (lf 7046832169) (lf 188022394601494) (lf 3244381) (lf 7046832169)) (node (lf 101717107957911) (lf 827491) (lf 136349106503696) (lf 101717107957911))) (node (node (lf 113811198697611) (lf 5436416071) (lf 1108019665060905138) (lf 131956428636256)) (node (lf 102814874558611) (lf 62127843434513) (lf 3195173) (lf 102814874558611)) (node (lf 1400973) (lf 136904298930329) (lf 3228009) (lf 1400973)) (node (lf 66524816023605) (lf 62129454243913) (lf 113260167282716) (lf 66524816023605))) (node (node (lf 3422740499) (lf 5302231115) (lf 16577880247) (lf 3422740499)) (node (lf 157231907782670) (lf 123709085524113) (lf 3375425) (lf 157231907782670)) (node (lf 62126769446929) (lf 15101305045) (lf 3506547) (lf 62126769446929)) (node (lf 103366643826858) (lf 58830516477995) (lf 12886327360) (lf 103366643826858))))) (node (node (node (node (lf 1204359) (lf 12953559227) (lf 130307900334251) (lf 15436464230)) (node (lf 12013707411) (lf 7181262859) (lf 66528305946681) (lf 12013707411)) (node (lf 204817) (lf 696403) (lf 3227973) (lf 204817)) (node (lf 132504104607919) (lf 14832803997) (lf 3309941) (lf 132504104607919))) (node (node (lf 84122371432583) (lf 106115490054320) (lf 1941709) (lf 131953878499386)) (node (lf 188435) (lf 14832771277) (lf 16376496316) (lf 188435)) (node (lf 1315106070263562274) (lf 14832836821) (lf 3408215) (lf 1315106070263562274)) (node (lf 133053390676114) (lf 123709958062288) (lf 85771570872336) (lf 133053390676114))) (node (node (lf 13624500363) (lf 6912811079) (lf 1666395641519816786) (lf 16643981379)) (node (lf 972878684850651272) (lf 999913480378728646) (lf 3293443) (lf 972878684850651272)) (node (lf 1342130965958639626) (lf 8120901717) (lf 3514795) (lf 1342130965958639626)) (node (lf 828762948696850582) (lf 1612345848116297798) (lf 105563317338136) (lf 828762948696850582))) (node (node (lf 97316511015053) (lf 14027399367) (lf 13724904574675183108148) (lf 16643981413)) (node (lf 6241624093) (lf 114912858316945) (lf 3326251) (lf 6241624093)) (node (lf 1548429) (lf 6241804315) (lf 3457387) (lf 1548429)) (node (lf 106115288719513) (lf 108807751456828358694338600) (lf 133051376877596) (lf 106115288719513)))) (node (node (node (lf 1543626759) (lf 1548475) (lf 1062978719843958954) (lf 16644423800)) (node (lf 12013756563) (lf 113263389532298) (lf 136905775554777) (lf 12013756563)) (node (lf 794641) (lf 679955) (lf 3162439) (lf 794641)) (node (lf 16174686353) (lf 15034212558) (lf 3449251) (lf 16174686353))) (node (node (lf 1812062219) (lf 581699) (lf 70926084186193) (lf 113262583201856)) (node (lf 100615582834835) (lf 15906480269) (lf 3129472) (lf 100615582834835)) (node (lf 100617059360903) (lf 14832803989) (lf 3539287) (lf 100617059360903)) (node (lf 7852204085) (lf 106993846205060452603936802) (lf 105562780467216) (lf 7852204085))) (node (node (lf 5301739535) (lf 98531217785703672605851654) (lf 135806129692899) (lf 128656685744206)) (node (lf 3959660571) (lf 999912930287337614) (lf 3514795) (lf 3959660571)) (node (lf 12550758539) (lf 8120901705) (lf 3342691) (lf 12550758539)) (node (lf 1107986675685179542) (lf 1108013067185963206) (lf 131951596797976) (lf 1107986675685179542))) (node (node (lf 792713258540826760) (lf 15638077641) (lf 16443662549) (lf 136355146301546)) (node (lf 990895282651873428) (lf 132506252353743) (lf 3522871) (lf 990895282651873428)) (node (lf 97318524510351) (lf 190221686226970) (lf 3375473) (lf 97318524510351)) (node (lf 105565532897432) (lf 136904835915977) (lf 13825064995) (lf 105565532897432)))) (node (node (node (lf 4764917767) (lf 12953559197) (lf 1639370194860933196) (lf 123157516910646)) (node (lf 86321931657363) (lf 5436448843) (lf 136905641107641) (lf 86321931657363)) (node (lf 6510092317) (lf 6241820755) (lf 3408207) (lf 6510092317)) (node (lf 63225610002451) (lf 12987084341976316444752) (lf 3359103) (lf 63225610002451))) (node (node (lf 5033517067) (lf 630857) (lf 132507057856721) (lf 128655746220096)) (node (lf 1253401) (lf 43435743043599) (lf 8658034785) (lf 1253401)) (node (lf 126456052375686) (lf 5973368855) (lf 3490139) (lf 126456052375686)) (node (lf 1396146674501730326) (lf 15705358563) (lf 128652524994576) (lf 1396146674501730326))) (node (node (lf 96216999387271) (lf 126457260597382) (lf 133605898215603) (lf 15033213024)) (node (lf 221195) (lf 53331750412361) (lf 3490079) (lf 221195)) (node (lf 129204361715851) (lf 136903762026649) (lf 3457383) (lf 129204361715851)) (node (lf 66524816023607) (lf 1108012517094375590) (lf 100066027552796) (lf 66524816023607))) (node (node (lf 936845489248239752) (lf 15638012041) (lf 16712130791) (lf 936845489248239752)) (node (lf 221199) (lf 123709085556881) (lf 3506491) (lf 221199)) (node (lf 96768768655502) (lf 6510321741) (lf 3391859) (lf 96768768655502)) (node (lf 1414163272303001626) (lf 136355080093896) (lf 16643981347) (lf 1414163272303001626)))) (node (node (node (lf 13355835527) (lf 4362575921) (lf 1941739) (lf 12482797626)) (node (lf 1677910035) (lf 7315628109) (lf 1121531562716496056) (lf 1677910035)) (node (lf 319523) (lf 7852499029) (lf 3539279) (lf 319523)) (node (lf 133602945163411) (lf 123709890961617) (lf 3473791) (lf 133602945163411))) (node (node (lf 11476787339) (lf 1745101) (lf 132506990543024) (lf 13825065027)) (node (lf 828746454143238280) (lf 1504245711217672206) (lf 8657838145) (lf 828746454143238280)) (node (lf 7046897705) (lf 188022394503190) (lf 3277149) (lf 7046897705)) (node (lf 135802102669491) (lf 860261) (lf 85772107743256) (lf 135802102669491))) (node (node (lf 113811198697607) (lf 5973286983) (lf 1099011914909499570) (lf 133055940280416)) (node (lf 102814874558603) (lf 62128917192781) (lf 3309861) (lf 102814874558603)) (node (lf 1941675) (lf 136903761928345) (lf 3309929) (lf 1941675)) (node (lf 66524816023593) (lf 66527500755017) (lf 123155772080156) (lf 66524816023593))) (node (node (lf 3422773267) (lf 58829174317131) (lf 16577781943) (lf 3422773267)) (node (lf 237593) (lf 132505178546321) (lf 3522881) (lf 237593)) (node (lf 12953460911) (lf 123709890928797) (lf 3539315) (lf 12953460911)) (node (lf 103366643826842) (lf 1630362445917470794) (lf 1425475) (lf 103366643826842))))) (node (node (node (node (lf 1204363) (lf 106115557187741) (lf 129758144512202) (lf 15704899690)) (node (lf 10403111059) (lf 99740291179273090748661770) (lf 13872528070710125199448) (lf 10403111059)) (node (lf 532505) (lf 7718215763) (lf 3260741) (lf 532505)) (node (lf 132503030849681) (lf 14832738461) (lf 3252619) (lf 132503030849681))) (node (node (lf 110511187435657) (lf 12953551032) (lf 1974385) (lf 133053390143546)) (node (lf 3691175955) (lf 15906513101) (lf 16376365244) (lf 3691175955)) (node (lf 1368103) (lf 16443449557) (lf 3424599) (lf 1368103)) (node (lf 3825639475) (lf 123709823844560) (lf 11678122000) (lf 3825639475))) (node (node (lf 7453250302387237781643) (lf 6912860231) (lf 1666395641519816754) (lf 123159127523406)) (node (lf 1269787) (lf 936862535504150670) (lf 3326211) (lf 1269787)) (node (lf 12550791339) (lf 6510288969) (lf 3162467) (lf 12550791339)) (node (lf 1107986675685277862) (lf 1612345848116297766) (lf 113259898847256) (lf 1107986675685277862))) (node (node (lf 114908697059465) (lf 14564270279) (lf 13724918087123332661300) (lf 131956831289446)) (node (lf 121506572230805) (lf 123709085573321) (lf 3408183) (lf 121506572230805)) (node (lf 1941693) (lf 5570650139) (lf 3178861) (lf 1941693)) (node (lf 136902151184567) (lf 108807751488355205353373736) (lf 136349911810076) (lf 136902151184567)))) (node (node (node (lf 2617368583) (lf 12685107357) (lf 129207784521898) (lf 105565330604086)) (node (lf 14161240211) (lf 128656552321162) (lf 136905775456473) (lf 14161240211)) (node (lf 794689) (lf 7718199315) (lf 3162443) (lf 794689)) (node (lf 132504104607889) (lf 1843297) (lf 3187075) (lf 132504104607889))) (node (node (lf 2885804043) (lf 614467) (lf 13577380161132188991568) (lf 123158187999296)) (node (lf 100615582834823) (lf 8707854109071898132620) (lf 2023647) (lf 100615582834823)) (node (lf 127005875364007) (lf 16443416725) (lf 3391835) (lf 127005875364007)) (node (lf 1499191) (lf 106994141352965631956762658) (lf 113259361976336) (lf 1499191))) (node (node (lf 5301723147) (lf 127007486189767) (lf 135806129692883) (lf 131955220676686)) (node (lf 3959644179) (lf 1712209) (lf 3547567) (lf 3959644179)) (node (lf 15772115115) (lf 8120901657) (lf 3359079) (lf 15772115115)) (node (lf 1107986125593821334) (lf 1108013067185963174) (lf 133051108442136) (lf 1107986125593821334))) (node (node (lf 936828446616682632) (lf 14027399305) (lf 16712114389) (lf 133057014022256)) (node (lf 990895282651873420) (lf 123709085573265) (lf 3211577) (lf 990895282651873420)) (node (lf 97318524477583) (lf 190221015138330) (lf 3441009) (lf 97318524477583)) (node (lf 136352328261814) (lf 136905372803273) (lf 15033172003) (lf 136352328261814)))) (node (node (node (lf 9597689991) (lf 1548445) (lf 1639371844329701452) (lf 131953610063926)) (node (lf 117108525703317) (lf 6241755211) (lf 1121531563521933528) (lf 117108525703317)) (node (lf 6509764625) (lf 7852433491) (lf 3440975) (lf 6509764625)) (node (lf 63225878437907) (lf 123710025212121) (lf 3383707) (lf 63225878437907))) (node (node (lf 9597722763) (lf 11953940565911115726914) (lf 132507057856689) (lf 131954281152576)) (node (lf 101715094462601) (lf 1504246261309063238) (lf 8658034753) (lf 101715094462601)) (node (lf 3825541159) (lf 5570617367) (lf 3539291) (lf 3825541159)) (node (lf 1396146124410372118) (lf 16242229475) (lf 131951059927056) (lf 1396146124410372118))) (node (node (lf 113809185431687) (lf 126457663250566) (lf 1108019665061036242) (lf 126458870415456)) (node (lf 483355) (lf 62128917192783) (lf 3522847) (lf 483355)) (node (lf 1450155) (lf 136904298930377) (lf 3506535) (lf 1450155)) (node (lf 66524279136297) (lf 1908841) (lf 102265050841116) (lf 66524279136297))) (node (node (lf 1204243) (lf 8560262142083443769480) (lf 16712130743) (lf 1204243)) (node (lf 188431) (lf 132505178579089) (lf 3522875) (lf 188431)) (node (lf 96218677297294) (lf 6510321693) (lf 3424627) (lf 96218677297294)) (node (lf 1414163272302936090) (lf 136355549880520) (lf 12215238710) (lf 1414163272302936090)))) (node (node (node (lf 11208417415) (lf 4362543153) (lf 16175177933) (lf 113262180548666)) (node (lf 204823) (lf 14027432139) (lf 16443613405) (lf 204823)) (node (lf 352291) (lf 14564368595) (lf 3178833) (lf 352291)) (node (lf 102266796662930) (lf 1013431976714764496) (lf 3506559) (lf 102266796662930))) (node (node (lf 13624270987) (lf 14228750536) (lf 132506722107568) (lf 15033172035)) (node (lf 972861642219094152) (lf 114912858267791) (lf 3162371) (lf 972861642219094152)) (node (lf 1400875) (lf 188021991850006) (lf 3318163) (lf 1400875)) (node (lf 101717107859607) (lf 893029) (lf 11678187544) (lf 101717107859607))) (node (node (lf 927820697673220230) (lf 7047028807) (lf 1108019114164240562) (lf 136354475212896)) (node (lf 85772310036618) (lf 101553310987325458780586000) (lf 3211559) (lf 85772310036618)) (node (lf 1548465) (lf 1117015867454554312) (lf 3342697) (lf 1548465)) (node (lf 66524816023577) (lf 66528037642313) (lf 126454307012636) (lf 66524816023577))) (node (node (lf 5570256915) (lf 7181279307) (lf 1117028513516142774) (lf 5570256915)) (node (lf 237585) (lf 132506252353681) (lf 3547567) (lf 237585)) (node (lf 11879702673) (lf 15101305037) (lf 3178869) (lf 11879702673)) (node (lf 103366643761306) (lf 1630362445917470762) (lf 13825851470) (lf 103366643761306))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d62d3817b0bf5 0xf1233bc2d7056d 0xf1a33cc22d0466 0x8fa33dc11d0246) (w 0x994164467d84d6 0x165c2a7467f859a 0x195c1ec865e8d03 0x13f626784fc8d07)) (q (w 0x15ba342c58d0b15 0x18822b7c58b0b1a 0xecc1e6468781ae 0x1a2e1ec84868d13) (w 0x134626885950959 0x1504346c5970b29 0x1a042c4468f895a 0x1a061ec868b078a))) (q (q (w 0x494284853f09b9 0x132c2aa4691846e 0x162234ac3cb0d27 0x1a2c256868d8d1a) (w 0x1a6614f867c8d2f 0x165434dc5970ad9 0x8fa34ec4ad0866 0x135a172c2e505d6)) (q (w 0x161c2b4469f899e 0x1a8611b84150a0a 0x7ea351c15302ed 0x167c25646a58336) (w 0x12b426785a08d4f 0x16c226bc4d70d53 0x1292355c10f0216 0x10e2356c15902ba)))) (q (q (q (w 0xfa421d46af8832 0x1ace2c385048d63 0xfa435ac12f079d 0x17ec307863308ee) (w 0x186a35bc63b0c6e 0x7f235cc215041e 0x15142a146bb841e 0x1afe2b985188d7b)) (q (w 0x146a360c2f90749 0x1324274451b8a8a 0x13a626684f48993 0x14d2278c59309e1) (w 0xb9c11f44e989d2 0xe841d2837f06f6 0x1b0e2cd84ac89eb 0xdfc362c2e10745))) (q (q (w 0x13d41ac8353047e 0x1aa427646c78716 0x1b261bd823e8d53 0x58c11446cb86fe) (w 0x382366c2130952 0x8fa070c0e3000e 0x163429340e385c2 0x1b3e2cb85228a4f)) (q (w 0x1b4623882a70945 0x21c05946d3847e 0x1b5629385168167 0x84c36bc17d0451) (w 0x1b6e09781ce8db3 0x1352367c6cf0a81 0x75432f44cd899a 0x136a26ac6150c5e))))) (q (q (q (q (w 0x136e09284ef0b22 0x8a2277c501046d 0x11ec25846dd8426 0x1b8601d81768dbf) (w 0x7ec04681b90012 0x126a371c14703fe 0x11a422c46e588d2 0x1ba61d984088dcf)) (q (w 0x14ba375c38b0961 0x1bbe29286ed8b26 0x1bc62398469092d 0x1bce25984bb0c75) (w 0x1bd631784b50c75 0x1bd425e84b70cbd 0x1bde0c582288deb 0x57c11546f98426))) (q (q (w 0x4bc1e946fb844e 0x1bfe09781768dfb 0xf22380c30b0c71 0x1b840ff470387b2) (w 0xeac32c46e182a2 0x10ec13683f48e0b 0x15142cf4707887a 0x9ac138843e8b3f)) (q (w 0x132e26585708e13 0x102a385c3490c19 0x15da386c15902ce 0x13ce27985778b1a) (w 0xb2c166829f051d 0x1c462c984e68e1f 0x163c25f47138aea 0x1c5e2c985748e2b)))) (q (q (q (w 0x15462ba85930aa1 0x12fe26084bf0001 0xb34164826504a9 0x15d60ab81748983) (w 0x7542e8471982ee 0x7542fd471b83a6 0xba411f471d8bee 0x133e26784f68e3f)) (q (w 0x1060208043081d 0x13de01e803f081d 0x144a390c4190811 0x1c8e219869b8d36) (w 0x129a392c4610945 0x106425147278406 0x1cae0c9844a8e53 0x1cb623a8473076d))) (q (q (w 0x1cbe23d847d076d 0x5ca398c5730ac9 0x5ca399c15d02c6 0x7d239ac15902be) (w 0x164c2b047378326 0x164e23084a48ac3 0x143a39cc3eb0871 0xbb41cf450f8b1e)) (q (w 0x1cf610484a68e77 0x182239fc1790861 0x76431d47418cea 0x1d162c685528e87) (w 0x10e23a3c325047d 0xc9c11f43f587ea 0x1d2e1ab823e8e93 0x18d2297c7110a5d)))))) (q (q (q (q (q (w 0xeac31a47118816 0x1d3e1f984968e9b 0x73a3a8c2e701c5 0x5e411547538266) (w 0x438a85008eab 0xbe411f4501846e 0x1d5e0cd82008e2b 0x1d661d1826b0741)) (q (w 0x73a3adc3270945 0x115a3aec19b08f6 0x11cc372475f8656 0x1d860cd845e8dcb) (w 0x1d8e256868d0911 0xda43b2c6ed0b31 0x14bc0d94767895a 0x14be185819306d6))) (q (q (w 0x1da613d82830a01 0x1dae136826507a5 0x112a3b6c1670945 0x121a0f9c40303e6) (w 0x10fa3b7c3d708c2 0x1acc290477187d2 0x1402290c2df046e 0x12b2359c30d060a)) (q (w 0x1dd62b987738b3a 0xd4c11f45558aaa 0xd443a5477786b2 0x1c5617987148e97) (w 0x1de614080cb06d9 0xda42b285730a65 0x52400445658806 0x10223bec1310ef7)))) (q (q (q (w 0x1aa40d9477f883a 0x1e063ba85188d53 0x7f42fc4783857a 0x1e1e20c86088f0b) (w 0xf123c4c1030ba5 0x12b23c5c54b0762 0x11b422b45998b32 0x12b42cf852a8f1b)) (q (w 0x1e3e123859f867a 0xddc3c8c20f0ba5 0x3023cac4a70f27 0x1e523cbc5bf0136) (w 0x142c11b479586e2 0x167e055859e8a17 0xf642aac5550789 0x1dd42b847998c12))) (q (q (w 0x14aa3bac42f0ae3 0x14407d452b8a8a 0x167a3cec0a90f37 0x133c2d0479f848e) (w 0x1e8e25681f90f43 0xf64345856f085d 0x1e222b7c6050c12 0x13fc2764789870a)) (q (w 0x28c0ec86a889db 0x1e9606585d289ff 0x1e9e164801d0589 0x126a347c68f0729) (w 0xb5c2b747a983d2 0xd041d0456f8c12 0x12e43a586008f57 0x9523a7c6090e9e))))) (q (q (q (q (w 0x8fa3d6c2c50f4e 0x8a42fd47af8836 0xf641e247b1821e 0x1db63b684a68f67) (w 0x94a282c505046d 0x1ed61e683cf0046 0xf32128c25107a9 0xfdc3da47b787ee)) (q (w 0x1eee1f484968f73 0x128a3dec0ab0675 0x7a40e647bf88d2 0x180436587be8f83) (w 0x46c2d347c38972 0x1f1e14487ac8f8b 0x1e2a3e4c23f0ea2 0x1acc26283db0a7e))) (q (q (w 0xa0c186800d0002 0x19dc15d8339067a 0x165c2ab85130a46 0xe542a185410a8a) (w 0xf121edc2d7048e 0x27c2df478b8752 0xdb23e6c33d0f97 0xb3c1d347cf81ae)) (q (w 0xcf436783948fa3 0x1294150870c8d9f 0x8fc20e84690f7e 0x1f5628482368fa7) (w 0x1a36256868d0915 0x11843ebc3a908ad 0x16242a9868b078a 0x16542cd85970b1a)))) (q (q (q (w 0x10522a9c3d90966 0x11842c7856f0ace 0xea41d884570a8e 0x110430185e90bfa) (w 0x105630484b307f2 0xe542b3c3710945 0x153c23085970a82 0xf6425983c50d02)) (q (w 0x153e30482d70c0a 0x10562ff8247082a 0x162434584610d59 0x102c25985950b2e) (w 0x10542598289095a 0x182414986050e16 0x154c25644158c1a 0xec42aa45538966))) (q (q (w 0x8dc284853f0a96 0x91c2a9834d068a 0x1054300838b0bfe 0x110430185e90bfa) (w 0xf64259829307f2 0x12c430286090c1a 0x105620e823f0fa6 0xf141e5813907cd)) (q (w 0xf9e17983f48273 0x35c06587910bf1 0xc3418287688a13 0xadc19c83dd0026) (w 0x144c29183c50796 0x15042a285970aae 0x12d41ca86cf0a86 0x46c2fd43dd848e))))))) (q (q (q (q (q (q (w 0xddc2e984a9042a 0x169c1d4870b07ba 0xbdc2ff84070c02 0xb8c14f8715054a) (w 0x1f4c30683f5059e 0x107430185e90bfa 0x46e20a823f0c0a 0x12b220ac5450a69)) (q (w 0x4542fd45138f42 0x180408ac5d30426 0x1efc252837b070a 0x148e08d846b083a) (w 0x181229ac6970c11 0x14d430245438f32 0xcc604b83308a6b 0x102420380450519))) (q (q (w 0x144e28981f48a8b 0x154e30287b30c11 0x11b42aac37b0945 0x165625a86010adf) (w 0x169c28c804d0575 0xfd417f8573059e 0x165425685430b3a 0xea42a745198c1a)) (q (w 0x153e302824708ae 0x17a42fe856707b9 0x2ac2fb43dd8c06 0xc040c687068ae7) (w 0x1804385854f07ea 0x8f42ff82470a32 0x115c1d4860d0c0a 0x18043c484a28a33)))) (q (q (q (w 0x12c428c838b0a9f 0x146620e811b0a46 0x1462291c2470a85 0x150a08dc11b08da) (w 0x1d941b545198752 0xc941d24543895a 0x15522cbc4af0746 0x153e20e854f083a)) (q (w 0x1eac1508519080d 0x146630285ff048e 0x128a2cdc79f0c09 0x14642cd459d8d96) (w 0xfd2340c5ff0bee 0x1f2434086cf8e2a 0x183423d84af083a 0x153c11f811b08e6))) (q (q (w 0x1eb415284a28d03 0x159c1ed85ff0512 0xfe430185e90bfa 0xf6e30286090526) (w 0x17fc20383a907b9 0xfd416782e3053e 0x1a04300870b07b6 0x1074220854f047e)) (q (w 0x11cc30684af0c0a 0x91c15b43db8236 0xc9c19583a08a9f 0x1f2428c86968d03) (w 0x18143048681047e 0x1184239860d095e 0x146608d841d07b6 0x14641fa86810e29))))) (q (q (q (q (w 0x10741ed8473095e 0x91c33b45198236 0x1d96236823e8d03 0x145c34085ff0512) (w 0x1184345858b0b1a 0xa7c3b2451784f2 0x1c2c28b860907ea 0x113420385190c02)) (q (w 0x1834302841d07b6 0x18021edc11b08e6 0x12d42ca86090d9e 0x11cc30683db0966) (w 0x1cea08dc41d0236 0xf5c24343db8716 0x145e30687b50e16 0x1e3228cc4790961))) (q (q (w 0x162e08d83b308f2 0x1ba42c6c1590951 0x101c2c5823f0542 0x46e08d841d0766) (w 0x18322c5c3e90871 0x7dc2fc459588d2 0x1f0c259860c8d03 0x1cee02685a68d9f)) (q (w 0x1bf2042c0850131 0x8643a046fd88fa 0x1d8623d87608e83 0x5123b2c4750f75) (w 0x12cc3454145823e 0xf8e1de83e28d17 0xa1a232c3c108c9 0xef41f24287845e)))) (q (q (q (w 0x119e1e0846687cb 0x105a094c11d0251 0x47c0a143bf877e 0x4ae08e812a8287) (w 0xeba126c22d0499 0x48c1d643af8246 0xec609183b0875b 0x1da220bc38b09e9)) (q (w 0x8c435944f5845e 0x131626280008d67 0x2263c4c70001 0x136409240018986) (w 0x49626e81248987 0x8da26cc503046d 0x168425642378a0e 0x13762c78546895b))) (q (q (w 0x2281c58f0a19 0x164426c40018b22 0x141e2c3855a89b3 0x1412286c5870b01) (w 0x15ac2a445058b0e 0x8de2b582368a8f 0x1f52262c53f0989 0x13e4270453f8a7e)) (q (w 0x139627c84e489c3 0xeba263c4f9098d 0x8cc1d643af8466 0xec611983b0875b) (w 0xeb21d7c3bb075d 0xeec1d843ad8776 0x8fc191859c8763 0x154a27cc11b083a)))))) (q (q (q (q (q (w 0xf5c24b860d07ce 0x1d1419c83c50682 0x11641d486c30a4e 0x46c27c8303083a) (w 0xd1429f43e78c0a 0x72c2fb4549869a 0xcfc07c82bc8397 0x149c35f80f986de)) (q (w 0x166436187730dda 0x114420382790aa7 0x244181841d07ce 0x46c27c823d0622) (w 0x12c41c585ff048e 0x55c20443e78c0a 0x14a434983c50752 0x73c2fb80ab067e))) (q (q (w 0x10f421c83d70266 0xf9c367860905e6 0x140458091048e 0x12c41c583110bfe) (w 0x181408d8303083a 0x1672099c4f9047a 0x46c20e8133089e 0x16321f3c5190267)) (q (w 0xf9c1c5828d0542 0xecc3748407008a 0x153a099c41d0266 0x10442ce43e78502) (w 0x1452227c3d9085e 0xf9c2ff44f98dda 0x156e16782ed0a9f 0x153a227c44f0c11)))) (q (q (q (w 0x16622a7c2cf05c2 0xa043b3456b8dda 0xc4404884588b03 0x163620f83f48b0f) (w 0x22e002808b0ea5 0x23c100815903f9 0xbcc36786088403 0x156c227458f854e)) (q (w 0x18340998607059e 0x64427f444f88e6 0xd4c22e85bf09ff 0x11b4227839f063e) (w 0x13443b9856d0d7e 0x17dc30283b50d92 0x8fc239860d08f6 0x1172227c1330962))) (q (q (w 0x7d41b781910606 0x17fc26786ed0502 0x156c176851d0a2a 0x17e42e980cd0b2e) (w 0x129c1018209042a 0x17ec30486cb08da 0x181c22784b70966 0x183409983b50c0a)) (q (w 0x113e11f84b108e6 0x1dcc35f854f0745 0x181c22786050d96 0x163430445158266) (w 0x18342c7851d8966 0x145422784b108e6 0x1456190875e889f 0xc8e22c832308bd))))) (q (q (q (q (w 0xa042a983030f19 0x1f042df454f848e 0x26c04f81270c1a 0xcf41e484870bee) (w 0x1acc13082630b3e 0xaf4230804f00a2 0x1a4c295845707ce 0x1a9c18185890d7e)) (q (w 0xa4c2a984d10ee6 0x17a4301854f047e 0x91c14084af076a 0x113c302838b0bfe) (w 0x7d22a7c1330c0e 0x14242fc836f09d2 0x17ec25382030412 0x10842aa44e9896e))) (q (q (w 0xc0c274860d0e9e 0xc8c0c8846d08ae 0x12bc1da823f0a2a 0x113c1c585ff0502) (w 0x13a62a781330c0e 0x115c2ca84810a39 0x113c09984af076a 0x14562a784e90b1e)) (q (w 0x35c19f86ef06dd 0x8042fb85f90156 0xc0c18880910116 0x91c274823d0a2a) (w 0x12bc1c585ff0502 0x4cc3038605089e 0xb1401f828e8117 0x1464045444f8596)))) (q (q (q (w 0x12fc06c814289d3 0xa7429f84ef09c6 0xdbc01782490486 0xadc1fe840306d2) (w 0x1afc39884150572 0x17f430187730d4e 0x129a28ac2810bd2 0x153e2aa851d82ce)) (q (w 0x14022adc46b0ec9 0x8a22c8c2490486 0x1cec15c45958422 0xff418187d68b2f) (w 0x1664376856106de 0x129c2aa85090822 0x22c23c86cb08da 0xe2c2ff8281047e))) (q (q (w 0x1556099860709d2 0x16861c082f50745 0x165a364c12707a5 0x1a422cbc2cf05ea) (w 0xf7c0fa8315034e 0x17e41b6836f027a 0x8242848763090e 0x167425484610406)) (q (w 0xa4c2f485fd0c06 0x13c4306828106fe 0x13442c485990dda 0x13a41c585ff0aaa) (w 0x1ee20d3c1330c0e 0x1b3e20883fd0752 0x22c23c8341034e 0x17fc2cc85610502)))))))) (q (q (q (q (q (q (q (w 0x4cc30384e90716 0x1dbc21c41a78c12 0xd040d3841f0b3a 0x1624306837f074e) (w 0x1a9c28d859709a2 0x17fc09986070502 0x69e2aa84e90716 0x76c1ef83150d21)) (q (w 0x121c1b6836f03ba 0x12a423085090ec6 0x17a42fe86030b3a 0x1834140837f0526) (w 0x13442c485990dda 0x13a41c585ff0aaa 0x69c2fd81330c0e 0x22c23c83410d9e))) (q (q (w 0x17fc2cc85610502 0x4cc27486070716 0x165c1bf83a70c12 0x181c14086a70a36) (w 0x13a41c585ff0266 0x57c21e41a78aaa 0x107c2cec4a903bb 0x146c2cb81a70d23)) (q (w 0x17fc140837f0d4e 0x155427486070716 0x3f42e941338266 0x41c2fd41a7842a) (w 0xe9c1ad85bf034e 0x1efc23484a7054e 0x4ce2aa837f0266 0x156a274c2090951)))) (q (q (q (w 0xdec2a7455586a2 0x156e11f854f88da 0x182420f82130951 0x156c25b84b30bf6) (w 0xe9a2cbc6cb0266 0x129c0d385bf06b6 0x163c25d85fb08d2 0x183436581330ab6)) (q (w 0x107c21c41a78b2e 0x69c30486cf87d2 0x163c04585970c1a 0xda2099c1330ab6) (w 0x1bbc19d41a789f2 0x156e065854289f3 0xdf418585d306e2 0x163e099860b047e))) (q (q (w 0x12c22adc30b0ab5 0x954165459788ea 0xa3c39dc03f0006 0x150a3a9c7ad0e9f) (w 0xcbc076475f8616 0x142406584a70ba6 0x104439f40ed818e 0x1cfe10484a90452)) (q (w 0x10440f287550861 0x4fc0c9840b0bee 0x1cfc2fc81f703ea 0x40407e85fb0b7e) (w 0x90c19c40e581ca 0xde429d8505069a 0xdbc13c80e504f6 0x15b427886ed0a56))))) (q (q (q (q (w 0x1d7c26885990d4e 0x180c1d382cf01da 0xc2c189838f0bfa 0x8fc258838b0bfe) (w 0x182c304860d0b1e 0x1edc30240e58266 0x154c1d582410e7f 0x17fc18582810a2a)) (q (w 0xe841d3838b059e 0x182c2c7823f0626 0x39409983b90c0e 0x39425783a081cb) (w 0x6c00440e58b1e 0xae4016836e8eab 0x1a9c295833a8ed3 0x1e261a0876f813e))) (q (q (w 0xc2c1a9878d8b7e 0x394099860b047e 0x1e4604f833a81cb 0x1e66124824309e9) (w 0x1e7e10a80ff0ba5 0x169a2aec53f0ab9 0x163c1d382ff0f3e 0x131c2af46f78dee)) (q (w 0x1bdc08585fa8abf 0x163c1d382ff0b4e 0xc2c3c440e581ca 0xd4c2df81330c16) (w 0x12c2072c23f01ca 0x1cc429446f788fa 0x91c1d5833907fa 0x1cfa3c4c30b0502)))) (q (q (q (w 0xea439fc241048e 0x1e8610282288f3f 0x10443ba47ab8316 0x128c30483d70eeb) (w 0xb3c2378729092e 0x163c1d084af074e 0x1ede11f80e506a2 0x1a9c20a80ed06dd)) (q (w 0xc2c3db86070502 0x182c1d0838b0bfe 0x3941a8858f0266 0x11bc3b640e5847e) (w 0x11143cf82ba8b1f 0x1b0c35385770a36 0xbcc2d3804d0e4a 0xe9c16782f5054e))) (q (q (w 0x17fc072830b0d96 0x1b4a3cfc1330c16 0x4cc369c0e5047a 0x1e7c257837f073e) (w 0x15dc298479f81ca 0x1ee61eb84388f6f 0xda42988685090e 0x149c39f83388f77)) (q (w 0x106c20f83b90d86 0x128a39fc0e50266 0xc2c39f47c188e2 0x8f43e081330c16) (w 0x1cfe072837f0266 0x1cfc25786d10745 0x39411e813306fe 0x1b463cf83410bfe)))))) (q (q (q (q (q (w 0x11b41b8851d0acd 0x182c347873f847e 0x1aca3cfc60905ae 0x19dc15c8249005e) (w 0x180c14085150806 0x16642b082d70bd2 0x145a28ac6a70a36 0xebc28a86070766)) (q (w 0xf7c1b9853f0a96 0x1a1435e8487072a 0x17f430186c30d4e 0x17fc16b860b0c1a) (w 0x182430685350786 0x14d62ff879f0526 0xa04038804b0571 0x181c2fd81790e82))) (q (q (w 0x106c15382150862 0x129c2e98411055a 0xe541b883770ace 0x134428d86bd0ada) (w 0xab630482d70d4e 0xab23a0c2a1080d 0x17fc3cf853508c2 0x10e417b87c4855b)) (q (w 0x12a42e982150bf6 0x14d620f837106ee 0x14d41ca82cf0871 0x14d635386bd083e) (w 0x14fc1d782450671 0x115c09284dd0606 0x17ec1d481db0986 0x174c208821507fa)))) (q (q (q (w 0xdd41bb8567094e 0x17a42fe860306e2 0xf0c1f141db8c16 0x136422b8559076a) (w 0xda413182d10606 0xc4c23681db072a 0xf5c09e8535047e 0x1bb42b086bd090e)) (q (w 0x1a9c3b185270d0a 0x181c14086c30b32 0x182c2ff85fd0c06 0x85c2e941db884e) (w 0x130e1b883770952 0x14d613c829f0f75 0x18141fa82cf07b9 0x18341d483b308a2))) (q (q (w 0x14d21eec11b083a 0xf742a284070986 0x76c20e811b0606 0x76e30585ff0c1a) (w 0x7d419c80d90b21 0xc8c22b81910606 0xff411f81410752 0x107c2fc82030802)) (q (w 0x159c3ca84a70822 0x180c1b88375063a 0xa0423085e90bfa 0x5061df83fc81b3) (w 0x115c28283a90ad2 0xc0c18282d505a2 0x1af406c8369072a 0x133c29386ed0ac2))))) (q (q (q (q (w 0x12b436185990d4e 0x109c2fe86030502 0x1d042a240d988c2 0x181c20e83dd0e52) (w 0x17fc0ed846101b2 0x85c25441db8c16 0x129415281dc87bb 0xab2213c41f0946)) (q (w 0x1e4c25442ad83b6 0x166c2fb445186e2 0xab429ac47b08f2 0x1c72156c5ff0c16) (w 0x8540e881910392 0x1c9425487630892 0x149c19d809b0aee 0x1e4263459b8d86))) (q (q (w 0x10041b780330e53 0x1da426347418502 0x112c03d876989ea 0x166c2088741075a) (w 0x14fc28585d30a96 0xdc41ba837306ee 0xe5412382430492 0x146c35e83390676)) (q (w 0x149c2bb86ed0ac2 0xb5c36185990d4e 0x17a42fe86030c12 0x142a03dc30b0bfe) (w 0x90c12483750e82 0x158419c833b06d2 0x1b0c2cc85270dda 0x8fc30383130502)))) (q (q (q (w 0x180c208841f0832 0xcea2cdc5e90bfa 0x149c0e881df0f2e 0x8542fd86c30ec6) (w 0x1c9425485d3065e 0xdc41bb85670f82 0x1834185859b0882 0xe52197c6010bfe)) (q (w 0x1af419c83690566 0x166435385270dda 0x1ec19782b38d86 0x18342ff86010616) (w 0xbc02885008f27 0x90415b82bd05aa 0x110c24383d7079a 0x1814076836f061e))) (q (q (w 0xff4200823f0756 0x17f43018411083e 0xfe41dc82810bd2 0xb5c34740ed8882) (w 0x121c09e83e2861f 0x1a141d584430ec6 0x15642b481410d86 0x160418484d90a0a)) (q (w 0x4f62cc85610502 0x11f42fb80a70ed1 0x90c12486050a16 0xc2c19c833b048e) (w 0x17a42fe860305ae 0x1b0c293837306ea 0x1a9c28d85990dda 0x29c1978608814f))))))) (q (q (q (q (q (q (w 0x122a053c5ff0c02 0x11f40c783d70e3a 0x10641fa843d0872 0xb6409e85a70c0e) (w 0xe5416782d505a2 0x1b0c35386850d7a 0xc3c30485fd0c06 0xc2c15941418c1a)) (q (w 0x1e4c05381408613 0x29e2ff8601055a 0xab61c28387047d 0x17ec10a832f8952) (w 0xf8e081810f0ba6 0x32c284832f0ba5 0x101c13c8368865f 0x110e08d83b30606))) (q (q (w 0x29e300870b014d 0x18243008341061d 0xeb439585f889b3 0x1d042a587950bee) (w 0x14fc285832708fa 0xd7c03d82490c0a 0xce419d83d907be 0x17f4301842f0616)) (q (w 0xdd416b83410bd2 0x1054295860106e6 0x158436185770d4e 0x18343b984cb0b32) (w 0x1f0203dc5ff0c12 0x1ec2088567064e 0xd7a03dc3710882 0x1ec305873f047a)))) (q (q (q (w 0x3b203dc5ff09b2 0x1a142b0839505a2 0x166428d84150d7a 0xc940a086a70d86) (w 0x106411f86070626 0x3b63068341083e 0xb642d3818d0879 0x1a9c35e8395059e)) (q (w 0xb66192875a8283 0x136606380cd0f09 0xd0430080ed0281 0x17dc124859e81db) (w 0x115c285847b098e 0xcc1d482d505a2 0xff4200839500fe 0x1bb42b086bd06da))) (q (q (w 0x180c2cc86a70b02 0xc7c14085e90bfa 0x181c11f831308da 0xd04208841d083e) (w 0x1804076860b07c6 0x1fe053807b0bfe 0x1f02076c30b0b35 0x110407683e385b2)) (q (w 0x14d40ed40ed8682 0x3b430583410bfe 0x29c03d807f06e2 0xdba03dc5ff0c02) (w 0x35c1b7407f83e6 0xb54168813c814f 0xc2c22240ed872a 0x4941d68463027b))))) (q (q (q (q (w 0xf841ef853f0a96 0x15dc16b842f07b2 0xdd43b984cb0d86 0xac403d412586e6) (w 0xd2418741db871e 0x104409243df8c1a 0x76c11d84410f82 0x17a430683df06e2)) (q (w 0x1ca2092c6030bfa 0xc2c19d836f005a 0xa0433b82b90022 0xdcc285870b024a) (w 0x76c12c83df06ea 0x1a9c28d852b082a 0x17a42fe860305ae 0x50620c8140824b))) (q (q (w 0x1c2c0a080ed0c0d 0x17f430186a70d7a 0x3b609286090c1a 0x174c10a818f0451) (w 0x45c08985fb0b4e 0x8542fd41418232 0x76e11d87c0831f 0x104420c87410c0d)) (q (w 0x1ea1f0c5e90bfa 0x90c28583e103b6 0xc2c19d83390492 0x166429584150ac2) (w 0xac42fe86030d4e 0xdd41b88441071e 0x49430480ed06e6 0x8e42a2407b8e16)))) (q (q (q (w 0x9a4132843881db 0x10f4136843a824b 0xecc076844283b7 0xdb401682bc81db) (w 0xf2c00984f5097e 0x13bc2a583b1067a 0x1af41ca82d10a7e 0x149c3a286ed0a36)) (q (w 0xc3436185990d4e 0xf8612382b3060a 0xaf21efc3df0f0d 0x110e124833d001a) (w 0xcc16a82d10d66 0x1af41b68401072a 0x149c37685610a36 0xa0436185990d4e))) (q (q (w 0x180c20883df0c0e 0xf7e38582b30bd2 0x15141f083b30c09 0xfe408d823904b2) (w 0xac42f485fd0c06 0x46e15983030c16 0xaf42018247075d 0x110c25f802d0066)) (q (w 0xb4429f84ef0a96 0x1af41b6839505aa 0x149c37685610a36 0xa0436185990d4e) (w 0xc141ef811b0c0e 0x17f430182b3061a 0xce385807b0bd2 0x101a08dc6890c0d)))))) (q (q (q (q (q (w 0x6b423242b38766 0x19da0d6c4870916 0x46a1efc33906c6 0x181423c83af0a2a) (w 0x180c29f854b0c16 0x6b41eb82470bfa 0x90412182370b06 0x149c342851b07be)) (q (w 0x17f430186c30d4e 0x145a08dc37306ea 0x152c29f825901b2 0xa041fe83a9075e) (w 0x180c20884190c0e 0xdcc1ba82b10bfa 0x1824302860b08f2 0x1ec019870b0236))) (q (q (w 0x158436186850c1a 0x174c1b883dd0b32 0x181a06cc03306ee 0x90e20884190802) (w 0x12a422882030d01 0xb54359802f0486 0xd9422182b7057a 0x158428d833906c6)) (q (w 0x166435384cf0a4e 0x36412384ad0d86 0x17a4301811b0c12 0xcc1ba83710c1a) (w 0xada019c70b00f6 0x131a03dc299052e 0xaec15b8031001a 0x15fc1eb81ac801b)))) (q (q (q (w 0xebc23c84dd079a 0x3661d486050c16 0xf64217829d0d41 0xa7414b83fc8237) (w 0xa7628385688487 0xf3a16ac49f0871 0x7f21b2c3d504d2 0xf121d7c45b0942)) (q (w 0xa842a243df8f72 0x1aba159c3b30566 0x6ca1f0c26b04e2 0x7fa200c4ed0322) (w 0x1c541d1444381ba 0xc2c14080a688c7 0x137612083cc88cb 0x1f32283c5230c09))) (q (q (w 0x1aca284c34106b2 0xdac13d82830f3a 0xc2c2c0451586da 0x148e12383388a2f) (w 0x181429ac4790d11 0xaec14082470c0e 0x9942d3804d0572 0x13616782fb04da)) (q (w 0x15663ac86d30745 0xdc41c1855b0ba5 0x182c01986010ab2 0x159e20f87c08ab3) (w 0x1abc2a283eb076d 0x9c41e643eb8832 0x90412383a70c0a 0xa042c0855306e2))))) (q (q (q (q (w 0xbe41f586070772 0xac43688239095e 0xcc30085590616 0x1b3433a43eb8c16) (w 0x156616782fb0862 0xd041ac87cb0675 0xe9c20885588ad3 0xdaa2acc23b0f82)) (q (w 0x15641b883830f4a 0x14ac20a84cb0ad2 0xfac30486a70ee6 0x180418582b10da2) (w 0x4a21f5c60b0066 0x7840ec80a109c2 0x122c1e4833d0a9a 0x141c1ec82470762))) (q (q (w 0x18341fc85350c0a 0x1d1429383eb0882 0x28630486c30d0a 0xf5c30282490f15) (w 0x1abc07684f5080e 0xc1418682790832 0x1de41b5836d0c0e 0xdc41c185d30196)) (q (w 0x96415885e90c06 0xff2076c13305f2 0x91c208828101b2 0x142421c8607060a) (w 0x99c13883e10ad2 0x158407683a70682 0x149c3a286850dda 0x110430686c30b32)))) (q (q (q (w 0x18041f5813305f2 0x13409940ed8066 0x35402780fa809b 0x181c1fe84130d66) (w 0x92405080d909ea 0xc141868337048e 0x9c42b485090b7e 0x180c1a0835904ce)) (q (w 0x964220860d0bd2 0x1a1429383eb0266 0x13342cc85610d86 0x180407686090d4e) (w 0x32c28a40a18066 0xe9c1b883830ba6 0x1afc266804d0142 0x16643b986a70dda))) (q (q (w 0x4cc12c85e90c06 0xce019860107d6 0x30c06280810131 0x2fc04283ae809b) (w 0x1401080df0622 0x9c13b82570006 0x15741f240218476 0x21620f84a28103)) (q (w 0x2860e883410935 0x1ed2061c3ef047d 0x8fa062c3cd04ce 0x16fc06cc35d06aa) (w 0xc94152867c81db 0x12a40af843a8253 0x12a20f0c41907d2 0x12a212bc41d0e1a))))))))) (q (q (q (q (q (q (q (q (w 0x8541ae83550f5e 0x40c08485d30b7e 0x9de019810f0bf6 0x2021aec1eb0939) (w 0xfa406240818276 0x834254413b88ea 0x2340d143af883a 0x11120d1c1fb03fe)) (q (w 0xcfa1f2c6c30aee 0x182412482d7001a 0x118403e876509ea 0xf0c1d684450896) (w 0x152c285830b0bd2 0x17f4301827b0a7e 0xeb620e83dc8493 0xf761b883770ba6))) (q (q (w 0xda41a383430491 0x15dc1ee830906d6 0x1b0c28d852b082a 0x182c019830b0d4e) (w 0x1802124c60107f2 0xf5c35743dd87ba 0xb3c16b83c90c12 0x142c27a800d0026)) (q (w 0xd1c1a1807904f6 0xc241b58369067e 0x17f4301830b048e 0x1054295851b0bd2) (w 0x182c36187450d4e 0xa7c0ab843c801b 0x106420385450812 0x18141ee800c80f3)))) (q (q (q (w 0x392006c6010492 0x1022124c23b047a 0x118422281590752 0x1b2c20d84a90946) (w 0xea42a2430981ca 0x125c2308445083a 0x15dc184823907da 0x3415884750d86)) (q (w 0xc26305830b0066 0x11240c881b10395 0x49c04d84610926 0x1ab413c840c8397) (w 0x72c251837106d2 0x15ca0e5c30b083a 0xf240e583dd88ee 0x9e41b741cb87ae))) (q (q (w 0x174c2fc840d019a 0x12a41d683af02b2 0x13642e940cd883a 0xdc41c184a106d6) (w 0x11842248191019a 0x72c1ee830b092e 0x10543a28577067e 0x91c35386c30a56)) (q (w 0xc2c1848605076e 0x36019800d0c16 0x33630385170c15 0x10c4217825f0101) (w 0x108430482d70cee 0x12042fe86030822 0xdcc1ba84c30786 0x17e4185807e8103))))) (q (q (q (q (w 0xeac1fe841108a2 0x15dc2b080810c0a 0x16642b6851b082a 0x182c26886a70d86) (w 0x180400686070502 0x34066407f8066 0xcbc1b7407f80fe 0x181c140860b0616)) (q (w 0x1a9c20a8425001a 0xcc1f6807f01ca 0x1f4426e82b68103 0x11d4185858106e2) (w 0x20430586a70a36 0xee4303828100fe 0xefa03fc033001a 0xa6c2158139053a))) (q (q (w 0xadc1e283fd04c6 0x166428d87450ac2 0xeac12386a70d86 0x181c140807f0c0a) (w 0xcc2408603001a 0x85c255400d8c16 0xddc20885d300ff 0xb5c187842f06e2)) (q (w 0xfa426886090ada 0x341a083d70922 0xdc413b40818066 0x3360068341061e) (w 0x1824357812903c1 0x2040068033019a 0x3341dc80c4819b 0xcc15884750102)))) (q (q (q (w 0x148a040c601001a 0x1a9c29580cd8616 0xd0404086050397 0x1e32040c00d0c16) (w 0xcc040830b06b6 0x1dba006c60b001a 0x2061ad85bf0616 0x12920f0c2cf0879)) (q (w 0x85c08a425f8822 0x9de28c83b4822b 0x182214dc19b03f9 0xd04300830f084e) (w 0xa76006803308d2 0xc3c304814101d9 0xcc1a08601053a 0xdc428e87be81db))) (q (q (w 0xcc006846901da 0x506024806c81db 0x15b4217811504bd 0xf5c30082d709a2) (w 0x11cc0768469092e 0x1292076c033001a 0x3b430481150842 0xcc00684690c02)) (q (w 0x4562c3845681db 0x1d1412383c50752 0x18141eb82490d86 0xd5c234849707da) (w 0x34076813308e6 0x99c3d6400d8066 0x143c1434033858a 0x6a423340ed89de)))))) (q (q (q (q (q (w 0x8fa0d4c4450896 0x163c11f425f88de 0xce400a824c853b 0x106c3e0424d8676) (w 0xf41644309847e 0x63e0c785d2861f 0x1d1a197c1e7044d 0x124408a43738542)) (q (w 0xefe171871e86ef 0x8fa1eec2390f8d 0xfae20c83e105b2 0x4342d381890f61) (w 0x1612206c10f0bf6 0x63c20644278a7e 0x18040c7c10f0206 0x10ae295857a881b))) (q (q (w 0x114621f81630871 0x12a2233c23d0acd 0xcea245c2170842 0xc2c1b744a18616) (w 0x136618583388987 0xcfa26ec6cd0bf5 0x1032270c3690dde 0xc22040c3410102)) (q (w 0xe2c1d143098d96 0x17fc20682490ea2 0xdc43b34507801a 0xb1418582790a0e) (w 0x1d441c5830904ce 0x103400685ff0492 0xe8a040c60b0102 0x1d441c583098d96)))) (q (q (q (w 0x103400685ff0492 0x8e4133844e8a0f 0x1d441c580810a0e 0x342ff840d0492) (w 0x141e1ab83088103 0x8e413383e1089d 0x182c1b8855a8a13 0x2041cf83830ba6)) (q (w 0x17fc1c582490ea2 0x1baa040c40d001a 0x18340ec85f708f6 0x4cc1ac85bf06ae) (w 0x14d430283d90d1a 0x9243a8838b089e 0x182411c800d0bfe 0x183413382710682))) (q (q (w 0x1034040813306ae 0xe2c1248751074a 0x143e00685ff081a 0x4cc28785090749) (w 0x9243a8838b0102 0x36206800d0bfe 0x12a4253841f04bd 0x10f2040c3ef0426)) (q (w 0x17ec099c4210316 0x92625c8609097a 0xa94252832b047d 0x9b421a80810426) (w 0x10840c5843a8103 0x17ec12480818102 0x182425a860d097a 0xe920c5c6010972))))) (q (q (q (q (w 0x106c25142498a0e 0x1834124818a84bf 0x12c2206c00d0966 0xa9c21ac4a3091a) (w 0xe82283c74b0252 0x1834283850f8d96 0x145600686090966 0x69e14081a707cd)) (q (w 0x69c303841d0a89 0x1cb430586050616 0xdc4258847308ea 0x141c28a82390742) (w 0x12cc306840d059e 0x340c585ff0c12 0x11441388308881b 0x1034006818b074a))) (q (q (w 0x85408885d28a0f 0x16fc25b85fb094e 0x1d2c19383530c1a 0x1c541bd82f3001a) (w 0xdec1d082ff0b4e 0x62c20685070e2a 0x133c0fb4111801a 0x2060408132881b)) (q (w 0x107c21c84910945 0x1b12283c6090267 0x4441ab874b0d96 0xe8a28ac18f0c02) (w 0x444259860905da 0x180400685150c1a 0xbb428486cb031e 0x145430684b30c12)))) (q (q (q (w 0x63c3008111001a 0x63c3008111082e 0x63e170874a8223 0x137220bc4c50b09) (w 0x1d2c28385158976 0x340c5839b072e 0x12dc26e45078222 0x62c1cb85070c1a)) (q (w 0x320c5c111001a 0x58c25244dd8a2a 0x8a411384930a0f 0x3f42df45158426) (w 0xe0c2e9851506ba 0x12e42fd860109ba 0x444257800d0976 0x105407c44dd8316))) (q (q (w 0xf142ab851b0a56 0xc2c30382810756 0xedc123860b00f2 0xfa41f786050116) (w 0x18041c585ff07ae 0x182404085fb097a 0x1e6088800d09ba 0x125c237871508a1)) (q (w 0x17ec25e860100f2 0x3426e86090102 0x1e60c58111095e 0x182425b86f90bf5) (w 0x3403c860d0966 0x1e624784b0801b 0x7fa040c4770961 0x77c30c408b82a2))))))) (q (q (q (q (q (q (w 0x33c06984c681f3 0xe041be823e819f 0xc9c18f84568223 0x123e02a81748317) (w 0xc4226ec18102e5 0x4d40bb4515863e 0x14760c381748a2f 0x11fe1da845d08fd)) (q (w 0x14fe1b786ef0671 0x103c20482a30519 0x109e21381ac8813 0x16522abc2ef0745) (w 0x20c07845598312 0x9c411f455b81de 0x2340fd455d818a 0x1a4c1ef456783fe))) (q (q (w 0x15462a8844487bf 0x74422287130369 0x15a624b849d08c2 0xc022b9c1810e0d) (w 0x224004457f853e 0x161609781cc8b03 0x161e207815d080d 0x11222cac1930891)) (q (w 0x741ea459b8e2e 0xdf43a845a78036 0x109425445bf874a 0x17a612786ca8ba7) (w 0x10e2134c26904a9 0x11a408a443987de 0x62e239818b0bf3 0x17f620e820d0949)))) (q (q (q (w 0x32300c2db0865 0x4342d6460382a6 0xaf2302c6ab0c5e 0x181e3278667048e) (w 0x50e0a184c509c5 0x1d52262c15902e1 0x138e0b981710076 0x7fc0a38567028e)) (q (w 0x11c233ac1470c1b 0x19de25484a50656 0x94a33ec47d07a9 0x91c319425386ca) (w 0x1a2610681a28d03 0x1dfa2b9c4210ae5 0x1cd40ff46a18296 0x4b40bb46ab828e))) (q (q (w 0x1b1638a843e8d7b 0xe041d182a901e1 0x1b4623484a48553 0x1aca369c15703fd) (w 0x102237cc28304f6 0x11e423f440982a6 0x1c1e098817488ff 0xbec11f470b8b4e)) (q (w 0x7c0ba42f585ea 0x1c762c087138032 0x1c7e25781cd038e 0xab415286cb0711) (w 0x12a4356832b8656 0xfca394c15902ba 0x1cae24c849b04e2 0x1cb60ae816302e1))))) (q (q (q (q (w 0x1b5619c86d5056d 0xcae252832b0951 0xa04353851b0571 0x1d0613c870c8e7f) (w 0x8fa3a8c28106d9 0x15441e242fd85fa 0x1d561b884a88aa3 0xe2c17780590591)) (q (w 0x1fe156807e8eb7 0x1a561d586950ee5 0x8923b1c26d07ed 0x5c23b3c17d0426) (w 0x2240d2403d807a 0x5d2044c1cd038e 0x1ddc360403d807a 0x10ac22547698472))) (q (q (w 0x19fa215c30b0942 0x160233fc239051e 0x1dbe0fe81ff02a2 0x1b9a272c4e50a21) (w 0xba421c451188e6 0x142613585088dcf 0x50a076c22f01d9 0x12cc34b411f823e)) (q (w 0x46e259811a8287 0xf1a34bc2a70601 0x5740b847798756 0x15362a683b08f0b) (w 0x14fa3bdc19d0ef5 0x14fe164824104f2 0xd961e7836507ed 0xf521e7c47d0b09)))) (q (q (q (w 0xa04388425384a6 0xa2c26043f784f2 0xa041b745858006 0x1e1e14084028e23) (w 0x7f23c5c1530c19 0x5740fd478d81b6 0x11f409783648f27 0x5ae0b582248f2b)) (q (w 0x732112c47b08b5 0x12723cbc01b0032 0xf2136c26d04d6 0x6640fd479d82be) (w 0x1e9609781c68f3f 0x64c0d947af88fa 0x1ee623a86ea8f63 0x191a3ddc1470acd))) (q (q (w 0x2ac0da47c18502 0x53e0a7877e8f87 0x16523bfc4af0f49 0x19c01445958616) (w 0x12dc338402984de 0xe043bb40678976 0xe0608385ca84df 0x8922e5c1830451)) (q (w 0x91c15d42258336 0x1cb6097872c8f4b 0x1f3a128c13104a1 0x1cc41ff47c584f2) (w 0x1f2602d81728f8f 0x1c623e5c5a704a5 0xd6c24d47cd80ba 0x1f4e17f843c8fa3)))))) (q (q (q (q (q (w 0xe92206c40d0959 0xe9a3eac38b05de 0xbd23ebc34106e2 0x1ddc1d283a106fa) (w 0xc8c188437d8b42 0x554207431188be 0x117e2aa871482ab 0x10f22aac2e10eed)) (q (w 0x6c09a47d98e2a 0x1b161f786c48037 0xe841d1835305e9 0x1f7623484a68fb7) (w 0x10f438482ab047d 0x246048819e8e13 0xe8a0cfc4190879 0xc9438447df85fe))) (q (q (w 0x55c0b1840a8e13 0x10fc21180c28fc3 0xbdc17e40c3887a 0x1c2061c0c305fb) (w 0xf438e44238092 0x1c7609783cf038e 0x112a38fc03d0e3d 0x9e416347e38756)) (q (w 0x16642b08402858f 0x1f9e01f87e08fcb 0x110a38fc12d0e3d 0x5740ff444382a2) (w 0x1fae02e81748fd3 0x12c09381750019 0x17438347ed82f2 0x59c0af86b08e0f)))) (q (q (q (w 0x1fc602e81768fdf 0x51c3f9c17f02e5 0x1c6c07c85c08feb 0x1c6c3a185c481f3) (w 0x1d0e10687928e37 0x1ac23c9c03b01bd 0xef424346978d2e 0x76c2bf43bd8782)) (q (w 0x15fe20c840b033e 0x7fa211c18d0845 0x124077414d829a 0x536105814c8d63) (w 0x1ac2211c2f10845 0xe1c2e946b1842e 0x85c3684387842e 0x6643c647f7883a))) (q (q (w 0x37406d80088f1b 0x1fee0c985128ff3 0xf2a3e5c4af0f95 0x75432947fd848e) (w 0x25c06047ff8c26 0x64c185844a9003 0x115c04884589007 0x1ae42ec4459895e)) (q (w 0x78e26d81e28d73 0xdba26dc1030bb1 0x1692402c0d5050a 0x89a403c103021a) (w 0x3fc2ee4809840a 0x43c08485c49017 0x42408185bc901b 0x161627b8584901f))))) (q (q (q (q (w 0x1d52408c3d90d19 0x5c0144755883a 0xa606e814c802f 0x109a0a6c23b0d89) (w 0x11f435a4427877a 0x1b1623e871c8d6b 0x7ea061c18d0185 0xd4c23141bd837a)) (q (w 0x664004471d8742 0x20561a486209027 0x16c240bc6c50019 0x1b5a2d8c8071016) (w 0x131411446d78422 0x1772262c17d025e 0x52c0b9480781fa 0x173c07e85e49017))) (q (q (w 0x206e0be800c9033 0x1a72314c8150c51 0x1b64006481582f2 0x2c4043876e903b) (w 0x207e16b87a48edf 0x22410c09b0679 0x110e10784430f1a 0x1e3608187f90bb1)) (q (w 0x2f2411c81303f9 0xab43584825812a 0x136e08784da8d63 0x43c38044438886) (w 0x18e2413c3490676 0x20a608786350756 0x1614415c10f0c59 0xf241e382471052)))) (q (q (q (w 0xf261db81c5024e 0x6941e4809b104d 0xe54121811a8b0b 0x109c22b82dd0752) (w 0xcec1228303062e 0xef41ec809b1042 0x11ec22084610692 0x45428a880085bb)) (q (w 0x49c1e383a908ae 0x11ec16e8317839a 0x150426d880d0b0a 0x14ac26885890ada) (w 0x19e42cc85610d4e 0x7441ec86c30e8a 0xd240a184611022 0x43c31944438886))) (q (q (w 0x110e00484430b0b 0x74441280270d61 0xe3c30283491022 0x207440680ad09b6) (w 0x3440e84430b0a 0x37606e84da8887 0x150404d82dd104d 0x14ac26885890ada)) (q (w 0x19e42cc85610d4e 0x50c1ec86c30e8a 0x6941e442dd8692 0x11ec18b41a5800e) (w 0x74423082dd034a 0x1c1a488110286 0x1d141ec84db101a 0x1c4431641a58d86)))))))) (q (q (q (q (q (q (q (w 0x6942c242dd8c6a 0x43c3c640dd81ba 0xb6420e8828834b 0x11ec093835f078e) (w 0x7240e280c1004e 0x1d1440881d1104a 0x181440683d90d86 0xd242c284db071e)) (q (w 0x2404680870106 0x20e40e844301ba 0x20c06ec10f0c6d 0x43c31d4083903a) (w 0x112a041c81d0106 0xc3a18bc1210246 0xc2c3f14045808a 0x342b98082861f))) (q (q (w 0xd7e2c6823e8107 0xb1411c82a307e9 0xb8c1af4239889e 0x22c411435f847a) (w 0xf1e340862c8117 0xf26021803b0981 0x1f321fac3ab0f0d 0x41c2e34443825a)) (q (w 0x15ce0a381768983 0x1542279c4f30e6d 0x5e40b8458d8756 0x145e0a885168d63) (w 0x2fa23fc47f08b5 0x1c6c30740998132 0x1e1e2b587508e37 0x169608581010b49)))) (q (q (q (w 0x191a3c6c0d706d5 0x43c31a47cd9056 0x1722400c6590fc7 0x1712410c62f020e) (w 0x20962ec882381fa 0x16f608081070b79 0x16ba17dc2fb0749 0x194a413c62d0216)) (q (w 0x18da414c62d096e 0x1772033c6f300ce 0x136e26d862f0202 0x18da2eec18703b5) (w 0x193a25cc4b9097a 0x7d2379c6530966 0x16f4412482b81ae 0x20b607e85c6904b))) (q (q (w 0x192c30981d91021 0x16b2417c6530b8e 0x51c0ff483181fe 0x123e098848e9067) (w 0x197a41ac3a90b0d 0x43c30a4837821e 0x2400c81769073 0x1af241dc1990382)) (q (w 0x1e7437046bd8032 0x1e76063836e8dc3 0x10f43d682a30e9d 0x61430542a385da) (w 0x5340b18438907b 0x1b2c210859c829b 0x1084251414d829a 0xbe4365846f0873))))) (q (q (q (q (w 0xd720a6c14d0e2a 0x60400642f986b6 0x20fe08285ac86bb 0x6e0b8801b02e5) (w 0x90415d48418296 0xbce17986ce9087 0x5c4129814b0771 0xe92367c17f091e)) (q (w 0x1c05847098e12 0x10840ee40b18006 0x1d96237876483bb 0x21162c581630ee1) (w 0x1a3e25a83490d1d 0x211e05f812900e9 0x40c2dc85590bc9 0x21260878639021a))) (q (q (w 0x3c2425c5cb0c15 0x844425406b80d6 0x213626b80fa9097 0x173c42581050b71) (w 0x20f421e48199032 0xe941d187770556 0xaae40c88490cba 0x44441ec0ff0bc9)) (q (w 0x1c542dc83530742 0x19743b482ab05fe 0x182a155c8191092 0x1c56114860b82fa) (w 0x624154883d0b71 0x212432e87770446 0x1f6a0c4c8190172 0x179407f85b9108e)))) (q (q (q (w 0x62411481650422 0x212432e80b90176 0x11a0c4c8190df6 0x9400484150f8a) (w 0x2fc04986a7002e 0xbd4196832101c2 0x6842f280ff0b72 0x5940ac82110c4e)) (q (w 0xe9438a8371040a 0x19cc25981890742 0x197437d81e503d6 0xaac33788191092) (w 0x1b4025884c802f 0x179406480ff0b72 0x8140b282110c4e 0x19cc259860b0452))) (q (q (w 0x19bc40c81eb016e 0x1bec00b809b0556 0x5c0858638802f 0xdf42f240478b72) (w 0x18e4424865d0202 0x173a023c047002e 0x5c31c8047020e 0x11e3bb83a6802f)) (q (w 0x1b63f8805b0011 0x5da049c1050b89 0x5440e081710fce 0x3263db836e816f) (w 0xf1c070c12f0cf9 0xd740ed41898482 0x10f2108c32b0343 0x12e4108822386ba)))))) (q (q (q (q (q (w 0xb041c642118c5e 0x564155c00d09ba 0x774108862f0972 0x84631784b90422) (w 0x12f425d82230cb5 0x137400642238422 0x11bc35682aa8583 0x12ec32d86f50712)) (q (w 0x88c10884bd054a 0x19640d38646854b 0x11bc1858721077e 0x1efc251865d076e) (w 0x85c3948657054a 0x68419582cf0fde 0x12f437a84bb0cb6 0x19620d0c2230422))) (q (q (w 0x15fc1eb82470b1a 0x1fbc0ac843b0cae 0xbf41df864702be 0x1974230846f0616) (w 0xdc43df84a90946 0x12ec32d86f50342 0x68610884bd0446 0x18bc25d84210cb5)) (q (w 0xf3434041a78342 0x12e2108c4af0482 0x6860d081a70842 0x69e31983c70b19) (w 0x88e06b80cb0d71 0x11841f6830b034d 0x129c31a829d0c72 0x59c20e84250fba)))) (q (q (q (w 0x19c1eb81a10716 0x5a403a8830834f 0xe642ec827502c6 0x6840d383830d96) (w 0x57c0b28074834f 0x15143a68550854b 0x118431c83b70616 0x16b415284a50da2)) (q (w 0x9d431983c701fe 0xdfc1cc85d907da 0x6841c583830d96 0x9d603381a707ae) (w 0xb74155c74106dd 0xcfc0c485fa8643 0x6441d481c90136 0x1cdc41584450c1e))) (q (q (w 0x14c426785270aee 0x186c18583210a6e 0x88c23084930c72 0x128c3df8203041a) (w 0x19c0d382750952 0x6260d0838b095e 0xbfc0d3c8310bb1 0x68425481dd042e)) (q (w 0x9d607f85d88447 0x9d42d685dd0019 0x68411183830d96 0x62421081890447) (w 0x183c0f488228313 0x125412f42758ad2 0xee413a83970e96 0x18b410883a90882))))) (q (q (q (q (w 0x62412083d3024e 0x6841c583c7095e 0xb741a084f884bf 0x18e42348535092e) (w 0x9040c484af04be 0x97e0d0838b078e 0x125c0dc835b03d9 0xc2c31c846908b6)) (q (w 0xf1c1e9825f0606 0x6841c584af0482 0xd6c41241ed8312 0xc843aa425f8342) (w 0x149437682dd06d6 0x11a431c830b067e 0x12bc0f6825f092e 0x17640c481a10716))) (q (q (w 0x17140f4860e83db 0x7b412fc09f0156 0x88e210822283db 0x7b60f6827580ce) (w 0x84419f86ef05b9 0x18b431c83b90616 0x8460c481a10716 0x19c24e835b1045)) (q (w 0x12bc2ec81ed0446 0x1d2a0f6c1890342 0x12bc24e8223870e 0xeb412f82108643) (w 0xc84111849708d2 0x6841c18189095e 0x12a20c4c27503da 0x17641c182170fd2)))) (q (q (q (w 0x31c06b80cb0c36 0x11220c4c1a10312 0x1f74337830b0192 0x19ac033864f0502) (w 0x31c0c883ad0842 0x12ec1c581ff0e86 0x57425384610312 0x3260d083830952)) (q (w 0x3430b872d0ccd 0x15dc1fe85950756 0xdbc29985310e62 0x19ac33782810616) (w 0x193c31283ad0fba 0x62425d838b00ce 0x129c23084a90822 0x35c0d080c90706))) (q (q (w 0x3240c484bb0c4a 0x6841c184a90842 0x7b627985948193 0x179a064c2170191) (w 0x53425b82118202 0x6860d081890192 0x684111c1010bc5 0x3260c484bb0192)) (q (w 0x1ea20c4c2a10519 0x102400641a188ee 0x9d606484b084bf 0x12e432d84bb0c5d) (w 0xedc22684a4851b 0x76c0ab872103ba 0x1b2c39c81250472 0x1bd417680c907b6))))))) (q (q (q (q (q (w 0x49637a86eb00ce 0x76e31c84b70ce5 0x8e6181830b08ba 0x49603384210249) (w 0xb8411f837b0539 0x1ab2190c28d05ce 0xc841df836b88de 0x12f43194321824a)) (q (w 0xa3c3d643898cae 0x10fc022841f07de 0x18e21d6c771087a 0x157a1edc66f0976) (w 0xf2c09c833f0026 0x15ec14286930a56 0xeac22285650af2 0x190c330866b0cce))) (q (q (w 0x10a43e340138be6 0xeac22285510af2 0x4c25d86350c66 0xf6c35684610616) (w 0x2412c80770de2 0x9043d387ad04d2 0x1204022844f051e 0xe7c1bf8371027e)) (q (w 0x55c19083ad051a 0x113a009c0c9024a 0xe7c1bf80130bd2 0x55c19083ad051a) (w 0xe92009c1250192 0x8fa022c28d0192 0xa3417382e106d6 0xf7203bc125008a)))) (q (q (q (w 0x11bc1df823f0b16 0x106437380c90d5a 0x4e0098077024a 0x1de0b1815f0655) (w 0x4e632c84bd0c69 0x12c423b801b0019 0x1dc3b280130192 0x49417482e3047e)) (q (w 0x107c1f7875280ef 0x67c21e8771087e 0x10dc24984a4833f 0x3240ee8451033e) (w 0x1672134c12500ee 0x1cec390828f0542 0x1b9c2c587ad076e 0x1dc13486e50842))) (q (q (w 0x4e00981250192 0x163c0924045808a 0xb9c170823f06f6 0x4e009828d008a) (w 0x11632e84bd0c71 0x1de03383570519 0x49633684b70c69 0x4c064850900ed)) (q (w 0xa86271800c84d3 0x324170c2690611 0x8fa173c6f505da 0xbb41a887ad05e6) (w 0xbce064851885d3 0x4a421087ef0955 0xc2600983bf064e 0x181200ac015082d))))) (q (q (w 0x4c13482e705d2 0x11cc22b42e78192 0x924071828c85d3 0xb9c033828d06a2) (w 0x38e13480130192 0x19c1af82ed0e9d 0xd4414642498dea 0xa241f5823f00ce)) (q (w 0xa2607182690026 0x324146818f0745 0x9a400980e306e6 0x3240c082a2831f) (w 0x63c144800d04d2 0x547 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(6,174),(9,118761148907649),(10,112734952413978905945456650),(11,16242163826),(13,1035927981665935530),(16,22473297530324510128550436693874630169321184370833),(20,12550643851),(25,8486502192334641946826),(30,96768768655499),(32,129207784136843),(34,1089994268011929714),(35,1013430876397731993),(38,7969948304129068834952),(51,136355549544577),(53,66498631664601462463430801),(54,7637740269920173834383),(59,1080983221070987393),(60,136904835842265),(61,1504253408134668358),(63,134156257919133),(64,16711925943),(65,74961887318280646809354337),(66,134156593627341),(68,9076888057641853968550),(69,6936818045462168944774),(72,116010960470195),(73,105563317338129),(76,65289816381322892860866696),(80,1121531563520761913),(83,190221015138363),(88,10201784459),(89,100065961238662),(91,71031291808900181231067275),(97,136905372631185),(98,9076843046387410739406),(100,14966849665),(102,1540294301392240719),(103,15089733922307694616582),(108,136903761952921),(110,131954281152609),(112,1040455772025577647),(113,932356186426179713),(114,1013422079767593088),(118,262473514573395310948597170186),(124,1116992773347090489),(136,123709890822301),(138,1108019665061036244),(141,500915750973232424705161973518060919259202),(143,2435231450148756340742),(146,1117021363334291562),(148,14832836817),(149,1324114368224616454),(153,9187564037178396377293),(156,1053965470992965738),(157,9187564043226314383566),(158,203417436708962),(160,792719855811936392),(161,544999334170386520),(162,163834346430474),(166,16712081633),(167,15772434619),(170,1058470170803429515),(181,7121289990348647784615),(196,121509860958346),(197,136905506963673),(199,9187559526430265180289),(207,9187564038277304017072),(208,1121530462130856089),(209,1089974476467519658),(210,864793943195304033),(211,105563586428992),(212,112443752355270242096283730),(214,931043344366741608341088960596),(222,9113538351959217987754),(229,576523981134954575),(237,1117025761380802674),(238,16174940349),(240,132506990280785),(241,297135834935421606908727148568),(246,4280162572047072288794),(249,7505387856700126030729720984199195),(256,116011027546259),(264,136349911810113),(273,131951865233473),(274,1099011913835569335),(283,14794739153262386675778),(284,74962403845134059941404755),(289,1630361895557636173),(292,5030617007165425737674212414849153),(294,103375185313602399072010312),(296,9076838540037728886919),(297,9076838540037661704326),(299,15772385482),(303,1058470171071963274),(308,113812943929473),(310,1121531561172869304),(311,1013431426757140633),(314,16510353537),(315,133606368108766),(323,12175328513094859710474),(324,1058459724771623041),(326,131956429291649),(333,1094478076094898330),(334,136903963279560),(336,96768433021074),(337,75264118786708301017120897),(338,114361894051976),(340,8302034744999134077076),(341,1558374676370702362),(342,14832697501),(345,8966180598543021744334),(352,16174629006),(355,936862535235256395),(362,1103514415427985616),(364,15839469781),(366,104580717400739001540280346),(368,8302034746649676873857),(370,116562259992721),(372,1121530463943147730),(377,133606166495361),(378,123709286916241),(380,9187586561774139744409),(381,1013431976446206097),(382,132505379938449),(388,75264524642100620910133377),(391,1666395091227172914),(392,1108019114163978386),(395,203417369329699),(401,1108019114164265138),(405,129756399468732),(407,136902151209143),(408,73752592536779443454320793),(430,1974449),(431,9150670554527864299720),(434,9150693078025170075814),(441,121510599155912),(443,75264709163597748948902100),(446,1013431972486389905),(448,126454038577217),(451,1679517),(452,1035951072483483750),(471,15772385467),(472,194621209395299),(478,1693423836756484184),(483,1035941176878358592),(484,8486502186833526481030),(487,1040432681274695830),(493,1090003064104951922),(495,128457260727661745998151750),(496,132506923507913),(497,1117025764334338265),(498,576524531696156754),(499,1504261106326700111),(501,132506923507916),(506,13355960682153647923242),(507,8707727987383154073664),(512,1950157048700657686),(518,576493741612023834),(522,3514715),(529,1085481320187043982),(531,62476312249936261170533370821792563266),(533,517967839123357718),(538,1121526064487301337),(540,16376537308),(545,113811735830663),(556,9003105606939492958390),(559,9187573055923462873297),(561,1085491220154384596),(562,1558308700170084411),(563,1117025764669882573),(575,74962403921718345498804402),(581,16175038621),(583,1040428282691068039),(592,188024206589974),(598,3539072),(607,14351864145614343323654),(608,113259898847297),(609,190223229730842),(610,127006546518191),(611,15089733908562725388294),(612,3449143),(613,3481969),(614,3514655),(615,3547451),(616,3383424),(618,9150593972441799458873),(619,2351232),(620,188024206590022),(621,15033958556),(624,414376250661453846),(625,792729753094414482),(626,2711851),(628,129757137608891),(630,3547447),(631,14315123807345938333762),(632,3416379),(634,247613398214211335395356065798),(635,129207784038539),(638,3547457),(639,806214710164119577),(640,2028448957264014187361744988487686),(641,3187015),(642,14647165200672710262850),(643,16376103089),(645,15052993570294320398402),(646,3252597),(647,123709958062280),(648,136905506963634),(649,576493741612089370),(650,14564352146),(651,69520134529876093897367686),(652,16309346526),(653,3514703),(654,1085463728604979342),(656,2028478670243140771177216585777168),(657,1540287703315791951),(659,3449175),(661,3514711),(663,34760011780573319361937430),(671,549708249223177143685128798234),(673,70374918864922),(674,1062978719843991756),(675,3285347),(676,14942407690241203339330),(678,224308023345251),(679,16309297365),(681,576505837582368838),(682,1013429227197423769),(683,1013431976714690705),(684,12953297041),(685,990895282651816076),(686,74357461319994575083389132),(688,3416427),(691,103366643761299),(693,2842752),(695,133606502310101),(696,3022976),(697,102816082608270),(698,96218744406158),(699,3449203),(704,98416425255046),(706,126456722931809),(707,15772434634),(709,1121528814205984976),(712,2028448958170856148560897942634506),(713,15839232117),(714,1666395641519497271),(715,16711999710),(716,3408000),(717,1878064824006098994),(719,70374650331191),(720,1013431975707648145),(722,10470162497),(723,1108012517093924999),(728,15033663632),(734,10470228033),(735,8302034753797106557085),(741,106115489980561),(745,14765629628),(764,1121531563454775508),(766,16376488123),(768,111225898279992691517685777),(769,15772115115),(770,15033958544),(771,100954161410918088182415374),(774,846779546095444138),(788,1117015865373171770),(826,103366643810479),(827,136355684122812),(828,196819561537603),(829,196819561537571),(831,8634076139426289926282),(833,9150621011627119288416),(834,3449209),(835,123157785346075),(836,133053457809578),(837,13872496542763753201752),(838,576527279736946744),(839,66526963794000),(840,132505916801229),(841,3481959),(842,4722884455657577693222),(843,5050916748231932654310808907808912),(844,119311240405195),(845,3023183),(846,576522881690370096),(847,3547423),(848,15772434607),(849,1058448728514674830),(850,1094478076094898346),(851,3506304),(852,576491542320398358),(853,102816082509966),(854,1999019),(855,132506923630800),(856,96218677297201),(857,30226207992195121533763590),(858,1044962122311065775),(859,68311392898444387619962934),(861,102816283861146),(862,824254950485975175),(863,3481935),(864,1085491220154351817),(865,3440768),(866,1040432681274704047),(867,15101190297),(868,1108013067185733671),(869,15101305032),(870,1802433),(871,74357867170876145033068689),(872,136905507045564),(873,103366643818650),(874,3246996296128092782662),(875,12953444509),(876,1581231),(877,9076838516396282732694),(878,1581232),(879,16309272759),(880,102816082608267),(881,6936818046562217615494),(882,136905506881720),(884,1094504467595583658),(885,16510623951),(886,3416411),(888,136905507012824),(889,1117024662808698958),(890,136354475802753),(891,15503966391),(892,30226208005707572233650182),(893,1581240),(894,1044962120432017583),(895,1040432130981970062),(896,133053792542784),(897,13208413754460270542886),(898,8634085096041432768608),(899,1040445325188653191),(900,8892344075504785686704),(901,9076838540035648512135),(902,15772238013),(903,8634076139426088599690),(904,1558304300445851674),(905,96768768532615),(907,3416435),(908,11745411214),(909,9150449851754151936057),(910,1085491220154384537),(911,8228076619823022727303),(913,12359895052267089952816),(914,15839494261),(915,16376365117),(917,9187586568372216447160),(919,16577749175),(920,3481963),(921,15906234510),(922,12685009038),(925,69521425919072440157798539),(926,134155184119995),(927,576519581544865806),(930,3449191),(931,121510599164104),(932,134704738697416),(933,136904298930380),(935,579425459811477041093015068872),(936,1558304301116940314),(939,1094477526070542490),(940,123709958095049),(941,1013423729169260689),(942,1094477526070509718),(943,70376462450714),(944,1094498968359362743),(945,136355549880529),(947,12953518255),(948,1085491220154228889),(949,1108012515953549478),(950,1999068),(951,6936818041062578905222),(953,3473536),(954,1067423488015138896),(955,123709622419609),(956,13208386729564038815782),(957,8965941876972687024262),(958,1040427732666998930),(959,8523400165938068603055),(960,2744448),(961,576504187979350030),(962,130303940485286),(963,576519582350172186),(964,4243237584543737905231),(965,1058449279075877039),(966,190221686292539),(967,576517383058481174),(968,188022394601497),(969,85772310036623),(970,9150666051479267631279),(971,1107986675684991111),(972,30226244899195719585644562),(973,1288072925882269703),(974,190225914150986),(975,846779546565165203),(976,12953542832),(977,576493191252230170),(978,1504258905759932430),(981,16174817467),(983,1040432681274720431),(984,11437499272096421175318),(985,13208413754460270772294),(986,9076843046387410649288),(988,136904701649103),(989,103366643802259),(990,188022394601527),(991,136905507045596),(992,1008919573410086987),(993,170428060852262),(996,932341891634380939),(997,8523413698178970861711),(998,123159128309838),(999,190221686227003),(1000,9187586568371209437337),(1001,1085497267669303441),(1002,123709555335313),(1003,123709017530457),(1004,1085497267669598384),(1005,1013431976714248337),(1006,136905506914492),(1007,1085491220154384529),(1008,15772238001),(1009,128655746220129),(1010,576519582752784426),(1013,932341891634348167),(1014,3288653839),(1016,932341341542989959),(1017,96218677125262),(1018,102816082436238),(1019,136905507037341),(1020,102814874558598),(1021,4722884429816101527578),(1022,1612345298024783910),(1023,9150512902143969075257),(1024,128657894408298),(1025,1666395090622832695),(1026,190222692925451),(1027,123155772080153),(1028,12953542840),(1029,129204428857486),(1030,12886147169),(1031,10470228065),(1032,4722911480553876947000),(1033,842273747645841542),(1034,797207510372909136),(1035,127005942538416),(1037,1581233),(1038,193),(1039,12322934004627232382990),(1040,123158188458080),(1042,12886179992),(1043,113262583742542),(1044,1117005970171502670),(1046,113259898847261),(1047,5030607096390080549679124378746958),(1049,103366643802266),(1050,15772237923),(1051,136354475212865),(1052,123157516656694),(1053,56524034381555443589898378),(1055,105562780467225),(1056,1058472368484516015),(1057,1504311682318065678),(1058,136905372786896),(1060,16241279073),(1062,70370489188366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451797,get4 s2451797 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451797 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9e39d8133051d 0x4c07183730192 0xc860c7828904d2 0x171407e80eb0bb1) (w 0xa3c00180390792 0x1a64171832906aa 0xdcc064818f0642 0xa24134801301c6)) (q (w 0x9a406482890492 0xd7c3a7403981c6 0x1bd403382ed0512 0x3ae07182690192) (w 0x27400a418f8546 0x15dc25084d90352 0xb6200ac30b0a4e 0x542b183fd0822))) (q (q (w 0xac17480450756 0xc7c1aa828f0b92 0x1a641718313064e 0x3ac25b82790682) (w 0x17bc31f8389051a 0x19641da801301c6 0x63c01c84bd0512 0xa341b9828905ce)) (q (w 0x4c06480eb031e 0x129a00ac0e304d2 0x107c11f832703ba 0xa34184858b06e6) (w 0x38c13480130dea 0x10e4033402b802a 0x4c193832506a2 0x1a4403340398056)))) (q (q (q (w 0xd84176877706e6 0x38c134801300ce 0x1762009c0390056 0x4a01cc5e30976) (w 0x4e00a802b0f72 0x562e684bb0b89 0x4c17882ef0519 0x67c0c3800c8057)) (q (w 0xa3400980c90056 0xac06482e10dea 0x18b425e86468027 0xf7c294402b8026) (w 0x91c3c480cd0822 0xac14683410756 0x2740c58044813b 0xe2409c83b50dea))) (q (q (w 0x27403c86ae813b 0x1e614686f50192 0x1abc06285190771 0x32403c847507d2) (w 0x1e614686f50026 0x10443c4813b0711 0xfac09c802b0682 0xba4022801305ee)) (q (w 0x1e417e831f064e 0xbf416c86f5051a 0xed2015c28d00f2 0xac1f583b905e6) (w 0xae146807905ee 0x212022c1810519 0xa9c022843b0922 0x9ac006802b0602))))) (q (q (q (q (w 0x1bd414680790252 0x1d2c092402b8026 0x1d2c41440458056 0x76a03cc02b0026) (w 0x1d2c3344085829a 0x2760158633096e 0xe7406482d908c5 0x11fa071c4210056)) (q (w 0x3ae22e845b0e5e 0x4a62e280a30c1d 0x12dc2e880a30c31 0x3e40d940a38252) (w 0x6ca094c63b0c32 0x4a425b860f0e36 0x28c19e852d09da 0x11e423d809d048e))) (q (q (w 0xd04075819104ea 0x1e41a9831f064e 0xac1a8823d07d6 0x1e421083e280f3) (w 0x1e60158351064a 0xda2075c0f90e35 0x104437683e306e2 0x3343c4830b0a4a)) (q (w 0x20a41a0809d0502 0x119a04ec1250026 0x12dc30740cd86fe 0x13b40da80f98c32) (w 0x3ac05184a10a5a 0x15741e8847d024e 0x1ddc1dc827104ce 0x3341f5809d047e)))) (q (q (q (w 0x21403c83410026 0xac3a580858056 0x2741bf8132813b 0x216015808501c6) (w 0x27633484b70c65 0x108425480e303b9 0x4961798084819b 0x138429684010471)) (q (w 0x3e407580a3067a 0x91c16a811508f6 0xa0409283b5013a 0xd641f08271008a) (w 0x3341b886cb06fe 0x1e4042814d1052 0xac1a0801301c6 0x11cc13b85f8808b))) (q (q (w 0x11403383510192 0x129a03cc3f90056 0x5407e8039042e 0xd4411f837f06b6) (w 0xac022807700ce 0x4c23a80c50922 0x199a042c04500ce 0x1b541f383c70976)) (q (w 0xa0402283410026 0x3c03e811e813b 0xb4215840303e6 0x181c1d582470796) (w 0x1a4c35f86430cce 0xdbc38b85290e62 0xc2c19d85250dda 0x1e24319407d8502)))))) (q (q (q (q (q (w 0x27403e84bb085a 0xcec29486bf010a 0xfe41dc83410026 0x11403c83db0616) (w 0x19c1ad8015013e 0x193a03cc0450056 0x4e009862d0976 0x12ec335841b0869)) (q (w 0xd4411f837f0192 0x1e4015807700ce 0x9d203ec0450026 0xdfc20d84a3091a) (w 0x1dc0338351047e 0x11400980790c6a 0xe82009c07d0056 0xbec365402b8706))) (q (q (w 0x1160648013051a 0x1143ed80fd0029 0x4c064802b0072 0x3241d04015851a) (w 0xe2022c28d0026 0x16b4022838301fe 0xe4080828d002a 0x5614680450706)) (q (w 0x1bd401cc6c10a1d 0x1160648013002a 0x19e40681070c5d 0x5400980c90071) (w 0x10840c6843a8027 0xe60098605002a 0x108403f846f0185 0x181426d803907de)))) (q (q (q (w 0x4e02280150026 0x151200ac30b067d 0xf9201cc407053e 0x116328830b0e4a) (w 0x1de3da82650799 0x184c218812f0d61 0x1144018411080a 0x15dc1d483b30ca2)) (q (w 0x1e63b984cb0d86 0x209c05584c50c25 0x5c4025806901f6 0x1044195406982ee) (w 0x4fc20683ff0406 0x133430f876b00d2 0x1bcc2cc85610d4e 0x1bec31640698c9a))) (q (q (w 0x184c3e181d103aa 0x1e40348127025e 0xea416786530c9e 0x1b0c264861f01ae) (w 0x209a034c00d0de6 0x1044274856f05ea 0x1f0a03cc3990716 0x814309862d03aa)) (q (w 0x5c43068127025e 0x10c41ff8179027e 0x13242b084cb00f2 0xee436185990ee6) (w 0x1bcc329864f0c9a 0xe6403483a9059e 0xebc1c585ff095e 0xe641c584af00d2))))) (q (q (q (q (w 0x1a43b1807680d3 0x1a72034c38b095e 0x192c1ec82cf0de6 0xe2c329864f00d2) (w 0x19441d5804480ef 0x132c217854f0822 0xb3c379864d0ee6 0x1a432583d90732)) (q (w 0xe2c17a86530c9e 0x1143ba8038808b 0x192c1ec82cf0de6 0xe2c329864f00d2) (w 0x5ec36c862c8073 0x1dc2ff80390b5e 0x209a01cc38b0c9e 0x1bcc40a838b0dba))) (q (q (w 0x193c32583d9059e 0x116034838b0ca6 0x132c21784110add 0xedc02282f50ee6) (w 0x1a432583d90072 0x1bcc329864f059e 0x8ac31640398716 0xd3c34681d103be)) (q (w 0x9141e240458716 0xd04392868a80d3 0x10443618685074e 0xf643b984cb085e) (w 0x1e608085da80ef 0x3ea03ec38b0706 0x35c055807f8096 0x79430f86130e6a)))) (q (q (q (w 0x18b4114822b040a 0x1a9c26685ff00fa 0x5e41ec80450b8e 0x194c03b838b0ca6) (w 0x1ffc3e140458716 0x1de093812f0c26 0xe2c03ec1470bfd 0x35c10e81f6810b)) (q (w 0x5c409f80850c3e 0x13240bc85ff00ee 0xe2c2cc84f10d86 0x1dc36e862c80ef) (w 0xe2c0bc80450c96 0x1de08883a6808b 0x12403a80270176 0x18b40f88079010b))) (q (q (w 0x2761c580390dba 0x28e32588170ffd 0x2ee10184110b25 0x12241a08383074d) (w 0x88408085db0176 0x132c27d84310146 0x1b0c3b984d10d0a 0x452051c38b0ca6)) (q (w 0x12bc159837b093e 0x193a05dc3b30716 0xe2c01c86f30146 0x11404e822b0c5a) (w 0xe2c32786f30072 0x28e0bf800c813b 0x84416409d813a 0xe5c1c186cb0bb6))))))) (q (q (q (q (q (q (w 0x18b2010c38b095e 0xf6434e40c380f2 0x194c3278045013a 0x11601c838b0de6) (w 0x194401c83f10041 0xe0c2ed80cb0ebe 0xf0c1b8838b0de6 0xdb413f85208043)) (q (w 0x1a9c2a18415060a 0x1d7c32880bb0c9a 0x1b2c2ed82590196 0xe3c010864b0706) (w 0xe2c379863d0c92 0x861b8804500c6 0xa5429082590d95 0x10542a1836d060a))) (q (q (w 0x8430f86a701ae 0x18f4324838f06e2 0x114031838b0de6 0x35c39385128043) (w 0x72411281910c3e 0xcf4243809b08c2 0x14ac34281d10c26 0x1a9c361868d0b3e)) (q (w 0xc2c3288303095e 0x984131825b0716 0x184a04ec38b0ca6 0xc9c112845b09fe) (w 0x10543e7861f074e 0x194418184af0d4e 0x1f0a05dc38b0616 0x184c41781d90d92)))) (q (q (q (w 0x31632985c7069e 0x9c4062820f0535 0x904063861f074e 0xcf41b687cf0bb6) (w 0x14ac20a84c901fa 0xd3c25786a70d86 0xe2c2e3809f0ca6 0x11c2e380bb047e)) (q (w 0x148414982950532 0xc2c1828651013a 0x194c31e8649071e 0x1e4204ec0630716) (w 0xc742a140bb869e 0x12fc12680d50286 0x148416f851f0a06 0xce405280a904b6))) (q (q (w 0xe9c14983410676 0x14ac05d85c7008e 0x114010809d0d4e 0x18f4324838f00c6) (w 0x1bcc329864f0bda 0x16ba010c0390716 0xe0c2ed804581fe 0x112031c0210716)) (q (w 0xe1c3bb40458716 0x171c02285db074e 0x18c1c580390042 0xe2c01085af020a) (w 0x12843eb878c8043 0xe6185852b082a 0xa5c14384e50289 0x7e43c6836f006a))))) (q (q (q (q (w 0x15f42bd84cf082a 0x17a01ac0d70896 0x1b3c05881770d7a 0x73c3bf81e90296) (w 0x184a022c3b9095e 0xd40c880450326 0xc2c1d483b907f2 0x1f2c38c40458ca2)) (q (w 0xe2c30f8021008a 0xa5c1fd80ec808b 0x200c017831904ba 0xcfc3c6836f03f2) (w 0x13c438b80fb0f7a 0x139c266852b082a 0x2ac0c981b709d6 0x114093812f0c26))) (q (q (w 0xc2c30f80d70c92 0x3b2022c38b0ca2 0xc6412e82970756 0xdbc0fc8803005e) (w 0x3ec3de833f0f1a 0x14ac20a84f10e2e 0x6dc27584e7099a 0xc2c06b80ab0326)) (q (w 0x4c101832e805f 0x18e267859903ea 0x18a04ec5370dda 0xeac225857d0e2e) (w 0xdbc13c85870c9a 0xc2c06b8021013a 0x187c093802f0c26 0x1272031c38b0c92)))) (q (q (q (w 0x12bc1cd826d07e6 0x2c6260862c813b 0x4a05dc1e703d2 0x26c01c86a70ece) (w 0x64405d81c9013a 0x49c017861300c6 0x187c0108649095e 0xfca017c38b0c96)) (q (w 0x22201cc49906ae 0xe424d4063895e 0x89c0094039895e 0x165410187170b32) (w 0xe2c30f80d703da 0x2742308038813b 0xbc03186130042 0xe2c3288045076e))) (q (q (w 0xdc43668012805f 0x2ac0c9852f0d52 0xbc0e880bb0c26 0x194430f80d70042) (w 0x8a2017c00d0716 0xe623482130a0e 0x1fca022c0210026 0xe0c3ee40638296)) (q (w 0x1fb427e82210406 0x3ec25684ed0f86 0x7a430980ab09ae 0x41c08085c70bb6) (w 0x35c010881d0c5a 0x1140e8838b0c3e 0xe4010409d805e 0x11a40174039805e)))))) (q (q (q (q (q (w 0x1f44260402f8042 0x27401084af005e 0xbe1c580390c5a 0x5e417a80850bb5) (w 0x11ac11088270202 0xd6c24e849703a2 0xe2c25781070b8e 0xe6256821909fa)) (q (w 0x176c103881b0451 0x216017838b01fa 0x12bc04282f90b8d 0x7ea04ec0210716) (w 0x2ac354819100fa 0x12740e881e90c26 0x1f61c584af06b6 0x18b401c82030982))) (q (q (w 0xe2c0178021013a 0x55c1144039808a 0x82411381e70346 0x83403e40458026) (w 0x1f61c581070b8e 0xd6c250809f0b8d 0x1f431640c58682 0xe2c01c8045013a)) (q (w 0xcfa01cc02f0042 0x21431640458a56 0xe2c04f86a903a6 0x216404801280fb) (w 0x6441ad85c700fa 0x89430984af08b6 0x8401c8491005e 0x1154100407d8716)))) (q (q (q (w 0x1b94017807d0a2a 0xd441bb407d8042 0x8403e86e5095e 0x8342e9407d8072) (w 0xfb4365829d013b 0x32601c802f0042 0x192c1d5808507c9 0xc2c01784610192)) (q (w 0xe2c326807d0ca2 0x33600986a6810b 0xe5c062873d0a56 0x8425780850936) (w 0xe2c03e8651005e 0x316017814f010b 0xedc1f686cb075d 0x8403e8085018a))) (q (q (w 0x17f203ec039005e 0xe403e80210926 0x51c0064085805e 0x4543568688818b) (w 0x3241da83f30476 0x1f4249802f095e 0x2ec04280390042 0x861c5802100fa)) (q (w 0x146c07d83370579 0xe606281fe805f 0xcfa03ec59b0b31 0x2161b780fb056a) (w 0x2ee3b481110e39 0x51c102817d0c19 0x38e42183d28193 0x1b2c075c35905f5))))) (q (q (q (q (w 0x4c26840ed8fb6 0x44609887f081f3 0x1c4208ac70105b9 0x12142ca411f8616) (w 0x13b405587bd0f62 0x14c42bb85270a6e 0x1ecc31941258616 0xd0c1a3850a8253)) (q (w 0x4ce3c083e68263 0xb24165826706e5 0x4ee1c183a28273 0x18320a1c47d0db5) (w 0x15dc22384610a0e 0x4c33586c30756 0xedc0218767081e 0x240c881b90cde))) (q (q (w 0x199c2b381fb0d4a 0x51c096808b025e 0x5ac3cf4043841a 0x16dc08586368117) (w 0x5c4029817d028b 0x5360a8804302ee 0x10c0a7c15f02e1 0x7140de81ce82d7)) (q (w 0x15408585b682f7 0x66400480430ae6 0x5360648637029a 0x5ea0c5c5a70dfd) (w 0x51c021814d029e 0x53608386368087 0x51c0a7c14f03f5 0x5ee02181bf0376)))) (q (q (q (w 0x7040bb803b1075 0x10c0b581fb03fe 0x24056876e82d7 0x63e02181510032) (w 0x2bc2e6881d0299 0x70c0fe80870012 0x5ac106804302a2 0x5360a685cc810f)) (q (w 0x71c2c0817d015e 0x5ec0a88175010e 0x5ac106818f0086 0x2b4045814c810f) (w 0x834043812d0012 0x5ac021817b02a2 0x21e00985988087 0xbbc02c81390fa9))) (q (q (w 0xe2c17783a30716 0x4e63e785d68117 0x320a6c2110c75 0x2034317408b8116) (w 0x5ee2b5836c82d7 0x1e4a0aac28b02a9 0x9cc3a3408d811a 0x5c205ec0bd0182)) (q (w 0x70437040c18302 0x1c7c0ab86bc831f 0x67e00681bb1026 0x195a0d1c80d1041) (w 0x67c04041a98e0a 0x561238014833f 0x18e2021c0430c11 0xdfc04e41b38942)))))))) (q (q (q (q (q (q (q (w 0x340c7819e813b 0x67e22f8844831f 0x320dcc2db0575 0x63c0e641bb8286) (w 0xa6c0ac8756831f 0x6fe1a4868a837b 0x63e23b818f038d 0x3ea0e0c05d0019)) (q (w 0x69a0e1c52d0d3e 0x11a417441a78b4a 0x19e05a8066838b 0x20a05ac47d0315) (w 0x4c041418b896a 0x62e240818a8107 0xcfa0e6c4b31021 0x202c00641cf8482))) (q (q (w 0x1cd411441d38096 0x76600681d582fa 0x76e40788070b91 0x83425481630ce9) (w 0x77e3fa800c83bb 0xa420f2c0d70c3d 0x1c02f41e7807e 0x20dc31d41ed800a)) (q (w 0x7d636b800c83e7 0x7de3ee81670f7d 0x50a036c06d02ed 0xea41db844b0322) (w 0x1e3c31641778882 0xdca0fcc0130c66 0x1d6c3ea87db01d6 0x940a040eb8716)))) (q (q (q (w 0x1d643a441fd80aa 0x1eca100c3830056 0x1f4a103c2470756 0xfdc0bd42098842) (w 0x1e1c2f0417b8026 0x846009817b0202 0x32c06b81ff0bad 0x842058211018e)) (q (w 0x5a410482a502b6 0xe2c01b80650312 0xde1cc838306e2 0x175c032c20d0da5) (w 0x56e06380cb01ae 0x2360ff808d03f5 0x14003817f00c1 0x9e409c40078132))) (q (q (w 0x17840ab808d0fc2 0x3ec26986ed0ea2 0x88410180070136 0x4c1b885db0bb2) (w 0x56c0bc804b03a2 0x18b40b1817a800f 0x56c00381570202 0xdc41c5803700ea)) (q (w 0xe5c1cc837b0706 0x1ca003c0f909f6 0xe64003806f02c2 0xe5c1bd8383009a) (w 0x1c1c181a6800f 0x32c06b85d6800f 0x69c01386ca806f 0x1e40e80070706))))) (q (q (q (q (w 0xe0c003881d1049 0x179423285e0800f 0x13635384150202 0x134313811f0c45) (w 0x843538415022a 0xe2c254841d0842 0x18601b8013000e 0xaaa039c1010bad)) (q (w 0x13408085e50616 0x18403986a7082a 0xe2c03c80370026 0x4c2b58114809b) (w 0x1a9c20a82aa80e7 0x13431c830b00e6 0xdc009838b00c2 0x1a9c266802e809b))) (q (q (w 0x57c0e9825704f2 0x10541b7402f8026 0xbc12b82790d4e 0x8401b8013000e) (w 0xbd415780468043 0x3439a81e7034e 0x2094003816502ce 0xe2c010804d0a9e)) (q (w 0x69c17a80468043 0x11b42548825084a 0x1340038021094e 0x1f62017c4210043) (w 0xbc254856f02be 0x86003804d0042 0x8601080070d99 0xbe02780510d65)))) (q (q (q (w 0x1704023c0fd0ba9 0x18640e80cc809b 0x574077855b0541 0x12a4010816302d2) (w 0x860108217000e 0x1ce307810b0b51 0x1e611d84710ed9 0x3400381dd0041)) (q (w 0x392010c081000f 0x27440e80130cea 0x834254807902c6 0x20433b40218042) (w 0x37a03cc20d000e 0x32046c1ff0ace 0x2340ff803b0e66 0x841c1807902ba))) (q (q (w 0x8600386df041a 0x1e62d680bb0125 0x41c08580bb0b45 0xe0c302407980f2) (w 0x20740d1408d834e 0x3422180088133 0xeec09e8662813b 0x207430240cb8782)) (q (w 0x3963f5800c819b 0x1600180050139 0x1aa04ec1070ba1 0xb9404b80bf064a) (w 0x504024815f00de 0x33402b802509b6 0x9604c80af103a 0x1d84188808f0379)))))) (q (q (q (q (q (w 0x3202bc19b08f6 0x16c28b406b82aa 0x16400640038006 0x23e00380ec80df) (w 0x16942ed80eb0019 0x25e10c84db0b7a 0xe8204cc0030019 0x38a057c3a30aaa)) (q (w 0x180205fc04b02de 0x1c241d140cd8d36 0x7a423b81c881c7 0xc34052808481db) (w 0x1c424865c810b 0x4bc0c54017802e 0x4bc06040a5825a 0x3be097814e8183))) (q (q (w 0xf4c15c83d70e45 0x9e42d6801d05b6 0x57c3f0817f0dc6 0x1a8c025847d0026) (w 0x1b4316817102f2 0x30431b812f0332 0x22060c81d02a6 0x3041e78797016e)) (q (w 0x4bc351847d0332 0x5c205bc15301de 0x1bfc01f812f0fc2 0x2fe1eb80be807f) (w 0x20fa01fc03f0011 0x35c0e140c182fe 0x3042e240ef8366 0x4bc0b8803f015a)))) (q (q (q (w 0xfe0a58143103a 0x50c01f80190e31 0x1e040dc403f825e 0x1afc05f84328183) (w 0xb6c26887730ada 0x27c07740bf82f2 0x186c09787190096 0x18b204fc81d016e)) (q (w 0x18dc2d680bf0dd6 0x1c640b8818102fe 0x27c1a5862f0296 0x2074097847d0026) (w 0x2fc1858034813f 0x1bfc0bf83a90b5a 0x55c0f4863706ca 0x4bc00980890302))) (q (q (w 0xfc0c8861b07f2 0x17ec23e80b7002e 0x17ec04f85c5103a 0x52c0b84035903a) (w 0x20742fd812f006a 0x5c4385877a806b 0x1ba2044c12f08fa 0xecc044815702c6)) (q (w 0x20742fd8035007e 0x38415f843c806b 0xfe23e812f06ca 0x1dcc35f81e10575) (w 0x4c1b2803f0c5a 0x12c0708241025e 0x17ec01a83b908fa 0x11f4129403f903a))))) (q (q (q (q (w 0x27e40e85fb025e 0x27c05bc059107d 0x169c01f81e90b8a 0x1b1401a83b908fa) (w 0x5b43c2881d0bf6 0x1c6440e85fb025e 0xfe40e85fb025e 0x207400480ad03e1)) (q (w 0x5c40c08364813f 0xd41dc847d025e 0x2fe40e85fb007e 0x2b412980b70b89) (w 0x2de097847d103a 0x18b42d680cd0371 0x2dc004805b00a6 0x6bc05f84810d6e))) (q (q (w 0x1ad41eb83c30026 0xee405a80e10482 0x5e437f804b006a 0x17ec097803f02e2) (w 0x7a40494053903a 0x6040bf83650b5a 0xfc0b88053079e 0x17ec097847d0772)) (q (w 0x24a01fc81d006a 0x240ce8143015a 0x17ec01f805d00b6 0x60401e4053903a) (w 0x6600c805f80be 0xd341a2827d0a15 0x1e8c34687e5019e 0x4fc3bd83a90016)))) (q (q (q (w 0x6440c081710112 0x643ae81430c36 0x18ac2f5801307ae 0x18b401a86350c62) (w 0x4bc01f85ad00a6 0x74440e863b0bf6 0x1bf400e805e8017 0x14c2fd812f0016)) (q (w 0x1b12005c81d0b5a 0x1dac34b40198302 0x2c4228181033e 0x17ec097847d0032) (w 0x20742d68053007e 0x114c0ac84a48017 0x1c4c38581430f0a 0x11f40b8803d0012))) (q (q (w 0x207401f85fb025e 0xf5c2b886008033 0x762d686370026 0x7437e82410181) (w 0x18dc2fd801302f2 0x16b4029862d0016 0x14c0f68019103a 0x1bfa005c81d0b5a)) (q (w 0x4bc00580198aea 0x1c62005c81d0bf6 0x17ec005812f0096 0x5fc2fd400b903a) (w 0x1b4200ec00b103a 0x1b1404f815d02b2 0xfc004819d0286 0x123c0978171007a))))))) (q (q (q (q (q (q (w 0x20742fd800b003a 0xe4c37c82b68017 0x91c3c7833f068e 0x76353852b0a36) (w 0xd61ba82d10729 0x5a01ec0c90019 0x8a400940538a32 0x84c009800d02fa)) (q (w 0xc8c00b40138026 0x197c07585ba80bf 0x3f408180ff0ba2 0x2262b3820b0bce) (w 0x1cd43e4805d0011 0x17604481ff02be 0x5fc31d810b0b75 0x22402e84e30192))) (q (q (w 0x4c39f866c80bb 0x7fc105814c8113 0x1e2a049c1ff040a 0x27e0a68183040a) (w 0x18ea049c1530125 0x7b4271817d0216 0x16ec0a9809300ba 0x2406d809e816b)) (q (w 0x24c01d80b500aa 0x18ec0c287a08077 0x22416d810b0ce2 0x24e01d86530096) (w 0x7ca04fc00701c5 0x27e0c3809f0f56 0x1e8431d808f0139 0x27c33882d70cbe)))) (q (q (q (w 0x194c0258089059e 0x24c2dd817f0076 0xec0a3805c8077 0x209404781a68077) (w 0x19d4006408989b6 0x24e10684a502c6 0x27e0b586d703b5 0x2d600680590719)) (q (w 0x2de2d9810b0c65 0x2fe08581070b45 0x30606a828306dd 0x18da042c0d10109) (w 0x1e6415c40c98252 0x33e23d8016819b 0xee2068c457002d 0x11a400b40d58882))) (q (q (w 0x386236801681b7 0x5a071c013085d 0x4c21940eb833a 0x3e622083b681df) (w 0x1aa207ec6df002d 0x4c2cf41158026 0x4a60098552823f 0x12b2096c01309a1)) (q (w 0x4c36141398026 0x5060098598827b 0x6b20a1c0130ee5 0x4c3d1414b8026) (w 0x53e00981ca829b 0x1a520aac013084d 0x4c1f241578026 0x56e288801682b3))))) (q (q (q (q (w 0x1e0a0aec6a5002d 0x4c1de41618026 0x59e009840c82cb 0x1fea0b4c459002d) (w 0x1fdc00b416b8026 0x5be009854282db 0x5a0b8c0130ebd 0x1bc400b4179838a)) (q (w 0x5f6009878e82f7 0x2132099c0130265 0x6f400b41818026 0x1f6009807c830b) (w 0x5a0c4c4410d11 0x1104065419983ee 0x5e02b80168197 0x7201fc441007d))) (q (q (w 0x4c01a401d8026 0xd600383a08027 0x1de202bc6ed0281 0x64c08a419b87b2) (w 0x67e08185e0833b 0x12820d6c08f0b51 0x17da0d9c0610a56 0x16a42ea82150b96)) (q (w 0x46408b81130c1e 0x18541c180468227 0x1852023c5c10226 0x40e08180ff035a) (w 0x43430a4047808e 0x44e02385d50706 0x45e41c85590c1d 0x17541c181130b52)))) (q (q (q (w 0x23c08b4047808e 0x44c08185d48227 0x129a026c04d0207 0x1c2d082150402) (w 0x42408386150c1e 0x11c08185c1009a 0x1ddc05c82a8809b 0x185401a8227000e)) (q (w 0x41408682150b82 0x1342d4804700e6 0x11c07f85d4808f 0x2f2023c04d0b52) (w 0xd2026c23d065a 0xe0c01a40738b7e 0x2bc13780728173 0x3fe0a487c880e7))) (q (q (w 0xd7400681470035 0x4162c286568207 0x9c0c6804900e9 0x18140d182ad05fa) (w 0x136a013c81d070a 0x5ea013c027103a 0xd240e6407587da 0xc1c18e81588213)) (q (w 0x1a613180688227 0x18208bc15301a9 0x45c1284045808a 0x33415d41118222) (w 0x45e0558044819b 0x15c118822f014d 0x8c4116811680af 0x1bb43ce8184814f)))))) (q (q (q (q (q (w 0x1844118822f0282 0x15c30e4117814e 0x43c3154057822e 0xce208bc63f103a) (w 0x14ac3a286790906 0x8b40308159027a 0x190402b82310466 0x1bdc30840578c8a)) (q (w 0x18f202bc057014e 0x15c08cc38b0252 0x45c118822f045a 0x46405386110102) (w 0x45c118822f045a 0x29e01e862e80af 0x17e02f80eb0011 0x4540d984610141))) (q (q (w 0x20fc2e2407d80fa 0x5f41c040a1817e 0xdb416782c6817f 0xb403d8500822b) (w 0x13d40b0836906de 0x15c185834d068a 0x48c3fe85f0805b 0x15c2c84117823a)) (q (w 0x4760c186368233 0x48e0ab81b1067d 0x3320a4c3630a45 0x33616780610a36) (w 0x155a0a9c6ab0019 0x15c2a4417b8716 0x61602b84c68307 0x141208dc0570235)))) (q (q (q (w 0x15c11b418d80ae 0x6c602b84ee835b 0x20dcc057097d 0x15c0aa400180ae) (w 0x15e02b813082ab 0x17a057c38b015d 0x1e40d3405f819e 0x5ac30740798c0a)) (q (w 0x54400641318c36 0x15602a851c82a3 0x41c32d837d0b99 0x18dc1118145021e) (w 0x4760c3811c828b 0x47a0c3c10f0c35 0x6d20d3c2470692 0x4f40b384c90436))) (q (q (w 0x6d61b8817082cf 0x186a0b0c24702c1 0x61c31041bd81ae 0x5ac10d819c830f) (w 0x27604e863a82d7 0x16d20cec5590fc5 0x4360cf819d021a 0x55e007801102ad)) (q (w 0x76a0cec193036d 0x36c049419f83ea 0x2c405f81f88127 0x6142a68068817f) (w 0x1c0d140698df2 0xda206dc007033e 0x34c0c0419f84fe 0x4ac26f8001009e))))) (q (q (q (q (w 0x64c3d881b703ae 0x183a000c13909da 0xd2408787bd0016 0x164097801881a7) (w 0x1a8c06a83d48033 0x11431481270482 0x2ac3de87c30f62 0x34c00c804709aa)) (q (w 0x18429584af03e6 0x3402c813909da 0x661c6830b0c0a 0x6440c386870299) (w 0x1ebc087818f027e 0x7a4005812f0dfe 0x1fe2005c0db001a 0x64c0c386ab0222))) (q (q (w 0x2c02380ab00fa 0x16426d84af0032 0xe341858605001a 0xe440cf80568017) (w 0x15e29384a08033 0x1f638682c30e69 0x32069c0ab0339 0x35600580f90d42)) (q (w 0xd041a481a103e5 0x108c06e411181b6 0x7240f981d10212 0x4440d9809b01da) (w 0x2d40ac819108c2 0x1814185830f0756 0x1f8c1c6858509b6 0x12bc0a0871701aa)))) (q (q (q (w 0x7ca076c00b01b6 0x71c093872b0336 0x19640058657095e 0x426076865b01aa) (w 0x1c640f981270335 0x3432d810903d2 0x1964005865701b6 0x118421180ed01aa)) (q (w 0xc2c18781590322 0x136c302838d00b2 0x6a432c8657001a 0x50438b80ed01aa) (w 0x3b6005813d0e8a 0xe34084c05900c5 0x62088c00d0c0a 0x92c3de8805030a))) (q (q (w 0xc3c09081950246 0x11c2c280cb0616 0x14ac06a87e301da 0x50438b8061082a) (w 0x90c1b440198016 0x6e418d81b104fe 0xc3c4028159032a 0x92c08486590352)) (q (w 0x12841858045048a 0x3430280ab071a 0x19542f780ed008e 0x105429580190cae) (w 0x50438b856100c2 0xe9a005c0070016 0x1141a080f3036a 0xc2c030852b09b2))))))))) (q (q (q (q (q (q (q (w 0x35636b85b08033 0x6ea005c81d0015 0x16c00480eb015a 0x4bc00584430e32) (w 0x1d202dc0db001a 0x6641c382ad01b2 0x210203ac00b01b6 0x17c17240ad82fe)) (q (w 0x3fc02fc071076a 0x16c0bf804900c6 0x2241c6800d004a 0x16e30280b50016) (w 0x1c4059804d05c9 0x12439a80e901e2 0x5d43be809503de 0x340bf870702e6))) (q (q (w 0x181405a8089071a 0x18da026c05b01b6 0x11842c4862f037e 0xed40b4812d02ce) (w 0x5d409f81270222 0x414211817f02e6 0x16c02380ab009a 0x2241c6800d03e6)) (q (w 0x35c30280b50016 0x1d4044405b830e 0x17c09a405b80b6 0x7f4024806301fe) (w 0x2d402d817f02ea 0x36c00680890c0a 0x752024c00b071a 0x12400680d5016a)))) (q (q (q (w 0x16e00580928093 0xed2026c049009a 0x2c00b815d00fa 0x1eec06f400b828e) (w 0xc00d806502be 0x341c681470016 0x2f2001c04d0092 0x36c1c384a901ce)) (q (w 0x24036801f0416 0x82c3dd883303de 0x2c00d81630052 0x1340018147071a) (w 0x12402d800d0092 0x412001c049007a 0xa004c7cd034e 0x5943324003800e))) (q (q (w 0x2e00180fc800f 0x122a00bc0030ded 0x14a00dc4db004e 0xbfc09d401f8006) (w 0xc00d80790112 0xc29f82ca804f 0x1f3405d80c28053 0x11201ec0030162)) (q (w 0x5dc089809b0232 0x17bc00687950752 0x5aa024c10f0caa 0x9ec02480470156) (w 0x1c5c042836f0182 0x5c434f852b082a 0xc2c09c8061010e 0x9c3e681870d0e))))) (q (q (q (q (w 0x23c2e14049821e 0xc40dc404d8b56 0x11407d85390022 0x112c04d8379032e) (w 0x1e541d481770226 0xa5c18b81390d3e 0xc2c030841506de 0x1c5c00680d702e2)) (q (w 0x43c0138011810e 0x41c024804d0202 0x35c0b540318216 0x2ac083810b009a) (w 0xc60248031008e 0x61c080810f0021 0x1640e782cc8023 0x13ac00682790a56))) (q (q (w 0x2ac09287b106de 0xc2c008804709aa 0x61c0f986050d0e 0xc018810f004e) (w 0x9e03980a08023 0x282022c08b0b55 0x93c03b40498d8e 0x16401482cb0682)) (q (w 0x35c006804905de 0x42c1858097008a 0x4401882b10202 0x1e6c00040118006) (w 0x21401f80470156 0x18434f852b082a 0x17ac1e1862d0272 0xfa000c61b037a)))) (q (q (q (w 0xd240d940298022 0x1d6c02440318c5e 0x130c00682790062 0xa402380ab024a) (w 0x6f430d863b0002 0x512000c01f0022 0xdf42dd40118006 0xe0c0bd4029813a)) (q (w 0x1cc0bd80a08063 0xc3ef403f8006 0x14e1a081cc809b 0x21400a80a90059) (w 0x146c266814f048e 0xb603084150a56 0x6e40ab80a901f5 0x44c0cb83790a72))) (q (q (w 0x19640d4830f100a 0x130c13c82970b0e 0x5c426684150aee 0x3e40808061027a) (w 0x17bc3108001020a 0x43c343830b021e 0x12841a0802a80b3 0x18429580f3006e)) (q (w 0x3dc06640378006 0x2140a780190632 0x194c1238171002a 0x14ac26685f50cd2) (w 0x15dc0658061082a 0xdf41c04015827a 0x40405b85df0033 0xb4001800100b2)))))) (q (q (q (q (q (w 0x15dc0658745022e 0x16401b8015027a 0x23c41340158002 0x5602c80150162) (w 0x16406b810b0089 0xfc2de4037802a 0xdc0b88371015e 0x1aca00ac059002a)) (q (w 0x144027817d069a 0xde1b7816101ee 0xc1413d81830295 0x4b42c4816f06da) (w 0x160c2a58061082a 0x60c0a4403f8a8e 0x152c01f807b006e 0x18420a852b0a36))) (q (q (w 0x1ec01b403f848e 0x13e12387510502 0xfe027803f0761 0x6c32d83d90f66) (w 0x19542f78647048e 0x18420a851b021e 0xb2a02cc13d0e8a 0xc120833700fe)) (q (w 0x8d414c811a80b7 0x6341a6814a80bf 0x18e1bc853b0a1a 0xdbc1b6831500be) (w 0x20d43d9405f87b2 0xcc202dc05b00cb 0xab4070821f00a6 0xb3c17582e501de)))) (q (q (q (w 0x14e1ec830300b6 0xc162824100c9 0x46c1a681cc80b7 0xb940778313043e) (w 0x14c0b7805b059e 0x4041fc805f04f2 0x4b42c4856d021e 0x1d140308415099a)) (q (w 0x14f2029c3d9027a 0x38a02dc379035a 0xc5403184130532 0x16242b6836f06da) (w 0x17e0308415025a 0x3ec359800f0e05 0x3e19a834d0666 0x118426a80cf01a1))) (q (q (w 0xc0c007868b039a 0x16a007c6550bde 0x16a031c34d068a 0x1a2c19c831d048a) (w 0xa14007816f00c6 0xed432c805f04fe 0x68c044810100a6 0x162408786550c0a)) (q (w 0x18429584cd025a 0x7cc1ec813d0e8a 0x6c32d8001020a 0x4082801500b2) (w 0x3e087868703e6 0x2240008019016d 0xa200cc003001e 0xc00780890216))))) (q (q (q (q (w 0x5841b3833e8037 0x1140f24029848e 0x3cc07a80d70052 0x14ac00c800f0216) (w 0x1a43d2402980c2 0x5f414180f70152 0x105428d8117009e 0xc3409e874500c2)) (q (w 0x114019803c808b 0x5bc1b6800704f2 0x1341d283710682 0x4b42c4807905fe) (w 0x1e0018061082a 0xb3c0e6821f01dd 0xe0c01583a30682 0xfa015c00307b2))) (q (q (w 0x19ec03084150a36 0x42019c13d0e8a 0x4b42b680890056 0x6400d8029000e) (w 0x3e0008015001e 0x4c2918045006d 0x4b42a08349005a 0x4603084150a56)) (q (w 0xc31780250105 0x5608a868e8027 0x34178811d087d 0x5541eb83d901ba) (w 0x914182801506ea 0x47c3de804b0482 0x183c05580570302 0x105400887cd0026)))) (q (q (q (w 0x18409e85890a56 0x18c42f581bd025a 0xd2430280010c66 0x46007863b0c5e) (w 0x18dc06483d90065 0xb409e80070e8a 0x18ec31885eb037a 0xf1c31680110c66)) (q (w 0x222003c001001e 0xc0088007004e 0x4400380890062 0x2240188048800f) (w 0x460018596801f 0x27a009c0030101 0x43432c401583d6 0x1d9c10c80148033))) (q (q (w 0x60402581d8802b 0x5e200dc0470156 0x1682012c15b0122 0xc33f40278006) (w 0xae001837c8053 0x1c3a018c0030315 0xc05240338006 0xde1a0817c8007)) (q (w 0x3201dc03b0019 0xc006403d80ba 0xfe02a800c8007 0x32022c0ad0019) (w 0x2e4044400d802a 0x1e40e8006802b 0x4dc09881ab03c5 0x5b43d880d3037a))))))) (q (q (q (q (q (w 0x17ac30d8481035e 0x4e4276881d0c62 0x19c26d80ab000e 0x1a1c0b54049903a) (w 0x61c024810f0156 0x207426d816d103a 0x9c4124049800e 0x541ad874b0142)) (q (w 0x12400ac007103a 0x2ac028801c804f 0x18c43178637103e 0x61a00ec0610a36) (w 0xeac4014049903a 0x207440081050092 0x54013813d0aee 0x5440e8000802b))) (q (q (w 0x92000c0150022 0xed2008c001035e 0x9c0038011003e 0x4c00340018002) (w 0xcc0148254800f 0x400380468023 0xc4001803e8003 0x1e30180008007)) (q (w 0x200ac1fb0001 0x83c000402583fe 0xa60628000804f 0x201fc1510001) (w 0x97c0004049841a 0x1360a980008097 0x2027c1df0001 0x69400040518ff2)))) (q (q (q (w 0xe601c800080a7 0x2021c0430001 0x8400040558312 0x15e04c80008043) (w 0x201dc03b0001 0x40c000403d807a 0x16e409800080b3 0x202ec0a70001)) (q (w 0x8c01940018d76 0xe2011c1c101ca 0x9e40e84db004e 0x1812012c0490049) (w 0xe640e8033808a 0x14c011c0a30045 0x15c01c881d0c0a 0x1040254053804e))) (q (q (w 0x207400481f28083 0x13a004c053008e 0x2074302804f80de 0x1f04016805e80a7) (w 0x181408080450cb2 0x195c063881d00ba 0x14c32385ef0caa 0x2432d865f0d06)) (q (w 0x340194009804e 0x8c00840278012 0x743e6805700de 0x9c08286050bd6) (w 0x24023800d021e 0x60c880008013 0x4a413082d3005d 0x91c099817d02c2))))) (q (q (q (q (w 0x181402786470f82 0x2ac01c8659103a 0x196c32b86550bde 0x2602c80090c2a) (w 0x3600280310079 0x1ac02d80490029 0x3e40038009000a 0x10427b804c800f)) (q (w 0x2c07c80070096 0xec00840078012 0x140068031007e 0xc3c0288000801b) (w 0x3432b865909b6 0x2074002813d0aee 0x7ca000c009000e 0x6408287cd040e))) (q (q (w 0x50c349881d0086 0xfd409f82c0800b 0xec33486530cda 0x1812006c1430e62) (w 0x2074002800d0006 0xe00080070012 0x17bc32f802d0c8d 0x400186570caa)) (q (w 0x2400980090016 0xe01480248003 0x16000881d001d 0x2e40158341017d) (w 0x2dc01b8034800f 0x2ac0038827011a 0x6a003c089008e 0x140038003018e)))) (q (w 0x8400040038002 0xa402a40018006 0x400b8001003e 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h16 h23 h31 h43 h45 h55 h59 h61 h79 h84 h86 h95 h97 h107 h109 h114 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2451797 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1499 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R Z4025 u23 23)⟩,⟨(R u65 Z434 65),(R u45 Z1866 45),Z3071,(R u65 Z434 65)⟩,⟨(R u16 (R u15 Z780 15) 16),Z2059,Z3632,(R u16 (R u15 Z780 15) 16)⟩,⟨(R u86 Z1212 86),Z2370,Z3845,(R u86 Z1212 86)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1628 u31 31),(R u126 (R u86 Z2794 86) 126),Z4056⟩,⟨(R u43 Z521 43),(R u98 Z1936 98),(R u126 Z3222 126),(R u43 Z521 43)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2148 98),Z3691,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z2484 u80 80) u128 128),Z3886,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z237 65),Z1746,Z2912,Z4091⟩,⟨(R Z614 u80 80),Z1993,Z3318,(R Z614 u80 80)⟩,⟨Z1043,Z2223,Z3758,Z1043⟩,⟨Z1381,(R u34 (R u18 Z2561 18) 34),Z3923,Z1381⟩⟩,⟨⟨(R Z352 u79 79),(R u34 Z1810 34),Z2965,Z4145⟩,⟨(R (R Z667 u79 79) u109 109),Z2039,Z3506,(R (R Z667 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1114 82) 86),(R Z2273 u107 107),Z3803,(R u86 (R u82 Z1114 82) 86)⟩,⟨Z1414,Z2665,Z3956,Z1414⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u126 Z1530 126),(R (R Z2748 u119 119) u125 125),(R Z4030 u23 23)⟩,⟨(R u65 Z446 65),Z1881,(R Z3094 u59 59),(R u65 Z446 65)⟩,⟨(R u16 (R u15 Z784 15) 16),(R u45 Z2070 45),Z3639,(R u16 (R u15 Z784 15) 16)⟩,⟨(R u86 Z1222 86),(R Z2377 u109 109),Z3858,(R u86 Z1222 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2870,Z4063⟩,⟨(R u43 (R u15 Z530 15) 43),(R u98 Z1944 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u43 (R u15 Z530 15) 43)⟩,⟨(R Z938 u23 23),(R u98 Z2158 98),Z3721,(R Z938 u23 23)⟩,⟨(R u18 Z1297 18),Z2488,Z3901,(R u18 Z1297 18)⟩⟩,⟨⟨(R u86 Z287 86),(R u43 Z1764 43),(R (R Z2935 u59 59) u61 61),Z4106⟩,⟨(R u15 Z621 15),(R Z2008 u119 119),Z3333,(R u15 Z621 15)⟩,⟨(R u86 Z1052 86),(R u43 Z2229 43),Z3771,(R u86 Z1052 86)⟩,⟨(R Z1390 u95 95),(R (R Z2619 u55 55) u59 59),Z3931,(R Z1390 u95 95)⟩⟩,⟨⟨Z389,(R u98 Z1828 98),(R u126 Z2992 126),Z4156⟩,⟨(R Z718 u80 80),Z2043,Z3575,(R Z718 u80 80)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3813,(R u86 (R u82 Z1121 82) 86)⟩,⟨Z1430,Z2678,(R Z3981 u23 23),Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u86 Z1540 86),Z2753,Z4036⟩,⟨(R u65 Z452 65),(R (R Z1904 u97 97) u109 109),Z3111,(R u65 Z452 65)⟩,⟨(R u16 Z788 16),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3670,(R u16 Z788 16)⟩,⟨Z1235,(R u16 Z2448 16),Z3868,Z1235⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R u1 Z1668 1) 34),(R Z2883 u55 55),Z4071⟩,⟨(R (R Z560 u79 79) u107 107),Z1958,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),(R (R Z560 u79 79) u107 107)⟩,⟨Z962,Z2166,Z3737,Z962⟩,⟨Z1355,Z2513,Z3909,Z1355⟩⟩,⟨⟨(R u15 Z318 15),Z1791,Z2946,Z4111⟩,⟨(R u45 (R u15 Z631 15) 45),Z2013,Z3341,(R u45 (R u15 Z631 15) 45)⟩,⟨Z1063,Z2261,Z3786,Z1063⟩,⟨Z1394,(R Z2643 u119 119),Z3938,Z1394⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1839 98),(R (R Z3015 u90 90) u114 114),Z4163⟩,⟨(R Z723 u80 80),Z2047,Z3591,(R Z723 u80 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2329,Z3829,(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z2695 u84 84) u114 114),Z4005,(R (R Z1446 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1606,(R u126 Z2781 126),Z4048⟩,⟨(R (R Z510 u66 66) u90 90),(R u34 Z1916 34),(R Z3119 u128 128),(R (R Z510 u66 66) u90 90)⟩,⟨(R u16 Z796 16),(R u34 Z2128 34),Z3684,(R u16 Z796 16)⟩,⟨Z1273,Z2463,Z3882,Z1273⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1735 98),(R (R Z2906 u119 119) u128 128),Z4076⟩,⟨Z607,(R (R Z1982 u47 47) u55 55),(R u63 Z3272 63),Z607⟩,⟨(R u18 Z974 18),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3742,(R u18 Z974 18)⟩,⟨Z1369,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3915,Z1369⟩⟩,⟨⟨Z336,Z1799,(R Z2960 u125 125),Z4136⟩,⟨(R u45 Z637 45),Z2020,Z3488,(R u45 Z637 45)⟩,⟨(R u86 (R u82 Z1107 82) 86),Z2267,Z3794,(R u86 (R u82 Z1107 82) 86)⟩,⟨Z1404,Z2652,Z3946,Z1404⟩⟩,⟨⟨(R u1 Z417 1),Z1852,(R u127 Z3055 127),(R u1 Z417 1)⟩,⟨(R u15 Z735 15),Z2054,Z3613,(R u15 Z735 15)⟩,⟨Z1182,(R Z2355 u62 62),Z3839,Z1182⟩,⟨(R (R Z1473 u31 31) u61 61),Z2700,(R Z4018 u23 23),(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1500,(R (R Z2726 u55 55) u61 61),(R Z4026 u23 23)⟩,⟨(R u65 Z437 65),(R u45 Z1867 45),Z3085,(R u65 Z437 65)⟩,⟨(R u16 (R u15 Z781 15) 16),Z2064,Z3633,(R u16 (R u15 Z781 15) 16)⟩,⟨Z1216,(R u126 Z2371 126),Z3847,Z1216⟩⟩,⟨⟨(R u65 Z130 65),Z1643,(R u86 Z2795 86),Z4060⟩,⟨(R u43 Z522 43),(R u98 Z1937 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u43 Z522 43)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2151 98),Z3716,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z2485 u80 80) u128 128),Z3895,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z238 65),(R u43 Z1751 43),Z2920,Z4095⟩,⟨(R Z616 u80 80),Z1999,Z3319,(R Z616 u80 80)⟩,⟨(R (R Z1044 u22 22) u23 23),(R u43 Z2224 43),Z3762,(R (R Z1044 u22 22) u23 23)⟩,⟨Z1383,Z2594,Z3924,Z1383⟩⟩,⟨⟨Z353,(R u34 Z1811 34),Z2969,Z4147⟩,⟨(R (R Z668 u79 79) u109 109),Z2040,Z3524,(R (R Z668 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u45 Z2281 45),Z3805,(R u86 (R u82 Z1115 82) 86)⟩,⟨Z1420,Z2670,Z3957,Z1420⟩⟩⟩,⟨⟨⟨Z88,(R u86 Z1534 86),(R (R Z2750 u119 119) u125 125),(R Z4031 u23 23)⟩,⟨(R u65 Z447 65),Z1894,(R Z3096 u59 59),(R u65 Z447 65)⟩,⟨(R u16 (R u15 Z785 15) 16),(R u45 (R u43 Z2076 43) 45),Z3641,(R u16 (R u15 Z785 15) 16)⟩,⟨(R u86 Z1223 86),(R u127 Z2416 127),Z3860,(R u86 Z1223 86)⟩⟩,⟨⟨Z194,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2871,Z4065⟩,⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1948 98),(R (R u126 Z3229 126) u128 128),(R u43 (R u15 Z531 15) 43)⟩,⟨(R Z940 u23 23),(R u98 Z2160 98),Z3722,(R Z940 u23 23)⟩,⟨(R u18 Z1299 18),Z2499,Z3902,(R u18 Z1299 18)⟩⟩,⟨⟨Z300,(R u43 Z1766 43),(R (R Z2938 u59 59) u61 61),Z4108⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z2009 u119 119),Z3335,(R u45 (R u15 Z622 15) 45)⟩,⟨(R u86 Z1053 86),(R u43 Z2230 43),Z3773,(R u86 Z1053 86)⟩,⟨Z1391,(R (R Z2620 u55 55) u59 59),Z3934,Z1391⟩⟩,⟨⟨Z395,(R u98 Z1836 98),Z2994,Z4158⟩,⟨(R Z719 u80 80),Z2044,Z3578,(R Z719 u80 80)⟩,⟨Z1156,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3823,Z1156⟩,⟨Z1439,Z2679,Z3987,Z1439⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u126 (R u86 Z1541 86) 126),Z2756,Z4038⟩,⟨Z455,Z1905,Z3112,Z455⟩,⟨(R u16 Z790 16),Z2117,Z3680,(R u16 Z790 16)⟩,⟨Z1248,(R u16 Z2453 16),Z3875,Z1248⟩⟩,⟨⟨(R u1 Z211 1),(R u34 (R u1 Z1669 1) 34),(R Z2884 u55 55),Z4073⟩,⟨(R (R Z564 u79 79) u107 107),Z1959,(R u63 Z3269 63),(R (R Z564 u79 79) u107 107)⟩,⟨(R (R Z966 u81 81) u84 84),(R u43 Z2172 43),Z3738,(R (R Z966 u81 81) u84 84)⟩,⟨(R (R Z1364 u31 31) u59 59),Z2525,Z3912,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z329,(R (R Z1794 u97 97) u107 107),Z2947,Z4112⟩,⟨(R u15 Z632 15),Z2014,Z3462,(R u15 Z632 15)⟩,⟨Z1064,Z2262,Z3787,Z1064⟩,⟨Z1400,(R Z2645 u119 119),(R Z3943 u23 23),Z1400⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z1840 98),(R u127 Z3045 127),Z4165⟩,⟨(R u16 (R u15 Z725 15) 16),Z2051,Z3593,(R u16 (R u15 Z725 15) 16)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u45 Z2330 45),Z3830,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1464,(R (R Z2696 u84 84) u114 114),Z4009,Z1464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u16 Z1618 16),(R u126 Z2787 126),Z4050⟩,⟨Z512,(R u34 Z1917 34),(R Z3120 u128 128),Z512⟩,⟨(R u16 Z797 16),(R u34 Z2131 34),Z3686,(R u16 Z797 16)⟩,⟨Z1274,Z2466,Z3883,Z1274⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1736 98),(R (R Z2907 u119 119) u128 128),Z4077⟩,⟨Z611,(R (R Z1983 u47 47) u55 55),(R u63 Z3273 63),Z611⟩,⟨(R u18 Z983 18),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3745,(R u18 Z983 18)⟩,⟨Z1370,(R u34 (R u18 Z2551 18) 34),Z3916,Z1370⟩⟩,⟨⟨Z342,(R u34 Z1800 34),(R Z2961 u125 125),Z4137⟩,⟨Z650,Z2021,Z3489,Z650⟩,⟨(R u86 (R u82 Z1108 82) 86),Z2268,Z3795,(R u86 (R u82 Z1108 82) 86)⟩,⟨Z1407,Z2653,Z3949,Z1407⟩⟩,⟨⟨(R u1 Z420 1),(R u45 Z1854 45),(R u127 Z3057 127),(R u1 Z420 1)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2055,Z3614,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1202,(R u126 Z2367 126),Z3840,Z1202⟩,⟨(R (R Z1495 u95 95) u125 125),Z2719,(R Z4019 u23 23),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u86 Z1528 86),Z2733,(R Z4028 u23 23)⟩,⟨(R u65 Z440 65),(R u45 Z1872 45),Z3087,(R u65 Z440 65)⟩,⟨(R u16 (R u15 Z782 15) 16),(R u45 (R u43 Z2065 43) 45),Z3635,(R u16 (R u15 Z782 15) 16)⟩,⟨Z1217,(R u126 Z2374 126),Z3848,Z1217⟩⟩,⟨⟨Z172,(R (R Z1654 u95 95) u128 128),(R u126 (R u86 Z2799 86) 126),Z4061⟩,⟨(R u43 (R u15 Z525 15) 43),(R u98 Z1942 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u43 (R u15 Z525 15) 43)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R u98 Z2154 98),Z3718,(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2486 u80 80) u128 128),Z3896,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z239 65),(R u43 Z1754 43),(R (R Z2933 u59 59) u61 61),Z4099⟩,⟨(R Z617 u80 80),(R Z2005 u119 119),Z3325,(R Z617 u80 80)⟩,⟨(R (R Z1046 u22 22) u23 23),(R u43 Z2226 43),Z3763,(R (R Z1046 u22 22) u23 23)⟩,⟨(R Z1388 u95 95),(R (R Z2615 u55 55) u59 59),Z3925,(R Z1388 u95 95)⟩⟩,⟨⟨Z382,(R u98 Z1826 98),(R Z2990 u62 62),Z4149⟩,⟨(R u16 Z687 16),Z2041,Z3525,(R u16 Z687 16)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u45 Z2283 45),Z3806,(R u86 (R u82 Z1119 82) 86)⟩,⟨Z1426,Z2671,Z3958,Z1426⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u126 (R u86 Z1535 86) 126),(R Z2751 u125 125),(R Z4032 u23 23)⟩,⟨(R u65 Z449 65),(R (R Z1900 u97 97) u109 109),Z3100,(R u65 Z449 65)⟩,⟨(R u16 (R u15 Z786 15) 16),(R u45 (R u43 Z2077 43) 45),Z3642,(R u16 (R u15 Z786 15) 16)⟩,⟨(R u86 Z1224 86),(R (R (R Z2430 u79 79) u107 107) u109 109),Z3861,(R u86 Z1224 86)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1663 1) 34),Z2873,Z4067⟩,⟨Z541,(R u98 Z1950 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z541⟩,⟨Z960,(R u98 Z2161 98),Z3724,Z960⟩,⟨(R u18 Z1303 18),Z2511,Z3903,(R u18 Z1303 18)⟩⟩,⟨⟨(R u15 Z309 15),Z1769,Z2940,Z4109⟩,⟨(R u45 Z628 45),(R Z2010 u119 119),Z3337,(R u45 Z628 45)⟩,⟨(R u86 Z1057 86),(R u43 Z2231 43),Z3774,(R u86 Z1057 86)⟩,⟨(R Z1392 u95 95),(R Z2641 u119 119),Z3936,(R Z1392 u95 95)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1837 98),(R u126 Z2997 126),Z4160⟩,⟨(R Z720 u80 80),Z2045,Z3579,(R Z720 u80 80)⟩,⟨Z1158,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3826,Z1158⟩,⟨(R (R Z1441 u84 84) u90 90),Z2681,Z3993,(R (R Z1441 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u126 Z1542 126),(R (R Z2778 u22 22) u62 62),Z4041⟩,⟨Z486,(R u34 Z1906 34),Z3113,Z486⟩,⟨(R u16 Z793 16),(R u34 Z2122 34),Z3682,(R u16 Z793 16)⟩,⟨Z1251,(R Z2456 u47 47),Z3880,Z1251⟩⟩,⟨⟨(R u1 Z213 1),(R u34 Z1719 34),Z2897,Z4074⟩,⟨Z565,Z1971,(R u63 Z3270 63),Z565⟩,⟨(R (R Z967 u81 81) u84 84),(R u43 Z2174 43),Z3739,(R (R Z967 u81 81) u84 84)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3913,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z332,(R (R Z1796 u97 97) u107 107),Z2958,Z4133⟩,⟨(R u45 (R u15 Z633 15) 45),Z2016,Z3465,(R u45 (R u15 Z633 15) 45)⟩,⟨Z1065,Z2265,Z3789,Z1065⟩,⟨Z1401,(R Z2646 u119 119),Z3944,Z1401⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1841 98),(R u127 Z3049 127),(R Z405 u80 80)⟩,⟨(R u16 (R u15 Z726 15) 16),Z2052,Z3595,(R u16 (R u15 Z726 15) 16)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u45 Z2331 45),Z3835,(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z2697 u84 84) u114 114),Z4013,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u16 Z1620 16),(R u126 (R u86 Z2788 86) 126),Z4051⟩,⟨(R u43 Z516 43),(R u34 Z1922 34),(R Z3122 u128 128),(R u43 Z516 43)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z2134 34),Z3688,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1277,Z2472,Z3884,Z1277⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z4079⟩,⟨(R Z612 u80 80),(R (R Z1984 u47 47) u55 55),(R u63 Z3274 63),(R Z612 u80 80)⟩,⟨(R u18 Z985 18),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3746,(R u18 Z985 18)⟩,⟨Z1371,(R u34 (R u18 Z2557 18) 34),Z3918,Z1371⟩⟩,⟨⟨Z345,(R u34 Z1801 34),(R Z2963 u125 125),Z4138⟩,⟨Z652,Z2025,Z3495,Z652⟩,⟨(R u86 (R u82 Z1109 82) 86),Z2269,Z3799,(R u86 (R u82 Z1109 82) 86)⟩,⟨Z1412,Z2655,Z3952,Z1412⟩⟩,⟨⟨(R u1 Z423 1),Z1855,(R u127 Z3062 127),(R u1 Z423 1)⟩,⟨(R u16 (R u15 Z778 15) 16),Z2056,Z3619,(R u16 (R u15 Z778 15) 16)⟩,⟨(R u86 Z1210 86),Z2368,Z3841,(R u86 Z1210 86)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z2721 u55 55) u61 61),(R Z4020 u23 23),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1529,(R (R Z2747 u119 119) u125 125),(R Z4029 u23 23)⟩,⟨(R u65 Z443 65),Z1875,(R Z3092 u59 59),(R u65 Z443 65)⟩,⟨(R u16 (R u15 Z783 15) 16),(R u43 Z2067 43),Z3637,(R u16 (R u15 Z783 15) 16)⟩,⟨Z1218,(R u126 Z2375 126),Z3854,Z1218⟩⟩,⟨⟨Z185,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2859,Z4062⟩,⟨(R u43 Z528 43),(R u98 Z1943 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u43 Z528 43)⟩,⟨Z917,(R u98 Z2157 98),Z3719,Z917⟩,⟨(R u18 Z1290 18),(R (R Z2487 u80 80) u128 128),(R Z3900 u23 23),(R u18 Z1290 18)⟩⟩,⟨⟨Z244,(R u43 Z1763 43),(R (R Z2934 u59 59) u61 61),Z4105⟩,⟨Z618,(R Z2007 u119 119),Z3327,Z618⟩,⟨(R u86 Z1051 86),(R u43 Z2228 43),Z3765,(R u86 Z1051 86)⟩,⟨(R Z1389 u95 95),(R (R Z2616 u55 55) u59 59),Z3928,(R Z1389 u95 95)⟩⟩,⟨⟨Z386,(R u98 Z1827 98),(R Z2991 u62 62),Z4154⟩,⟨Z704,Z2042,Z3574,Z704⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u45 Z2294 45),Z3810,(R u86 (R u82 Z1120 82) 86)⟩,⟨Z1427,Z2673,Z3959,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u126 Z1536 126),(R (R Z2752 u119 119) u125 125),Z4035⟩,⟨(R u65 Z450 65),(R (R Z1903 u97 97) u109 109),Z3105,(R u65 Z450 65)⟩,⟨(R u16 (R u15 Z787 15) 16),(R u45 Z2083 45),Z3661,(R u16 (R u15 Z787 15) 16)⟩,⟨Z1228,Z2435,Z3866,Z1228⟩⟩,⟨⟨(R u1 Z206 1),(R u34 (R u1 Z1666 1) 34),(R Z2880 u55 55),Z4070⟩,⟨Z546,Z1955,(R u127 Z3258 127),Z546⟩,⟨Z961,(R u98 Z2163 98),Z3735,Z961⟩,⟨Z1341,Z2512,Z3906,Z1341⟩⟩,⟨⟨(R u15 Z315 15),Z1778,Z2941,Z4110⟩,⟨(R u15 Z630 15),Z2011,Z3339,(R u15 Z630 15)⟩,⟨(R u86 Z1058 86),(R u43 Z2233 43),Z3784,(R u86 Z1058 86)⟩,⟨(R Z1393 u95 95),(R Z2642 u119 119),Z3937,(R Z1393 u95 95)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1838 98),(R u126 Z3003 126),Z4162⟩,⟨(R Z721 u80 80),Z2046,Z3582,(R Z721 u80 80)⟩,⟨Z1161,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3828,Z1161⟩,⟨(R (R Z1442 u84 84) u90 90),Z2690,Z3999,(R (R Z1442 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u126 (R u86 Z1546 86) 126),(R (R Z2779 u22 22) u62 62),Z4046⟩,⟨Z498,(R u34 Z1910 34),(R Z3118 u128 128),Z498⟩,⟨(R u16 Z795 16),(R u34 Z2125 34),Z3683,(R u16 Z795 16)⟩,⟨Z1254,Z2462,Z3881,Z1254⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R Z1729 u2 2) 34),Z2898,Z4075⟩,⟨Z599,(R (R Z1979 u47 47) u55 55),(R u63 Z3271 63),Z599⟩,⟨(R u18 Z972 18),(R u43 Z2185 43),Z3741,(R u18 Z972 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3914,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨Z333,(R (R Z1798 u97 97) u107 107),(R Z2959 u125 125),Z4135⟩,⟨(R u45 (R u15 Z634 15) 45),Z2019,Z3467,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u86 (R u82 Z1103 82) 86),Z2266,Z3791,(R u86 (R u82 Z1103 82) 86)⟩,⟨Z1403,Z2647,Z3945,Z1403⟩⟩,⟨⟨Z406,Z1850,(R u127 Z3051 127),Z406⟩,⟨(R u16 (R u15 Z729 15) 16),Z2053,Z3596,(R u16 (R u15 Z729 15) 16)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u45 Z2333 45),Z3837,(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z2699 u84 84) u114 114),(R Z4017 u23 23),(R (R Z1471 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u16 Z1623 16),(R u126 Z2793 126),Z4053⟩,⟨(R u43 (R u15 Z519 15) 43),(R u98 Z1932 98),(R u126 Z3220 126),(R u43 (R u15 Z519 15) 43)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z2145 98),Z3689,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z2482 u128 128),Z3885,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z233 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2910 u119 119) u128 128),Z4085⟩,⟨(R Z613 u80 80),Z1991,Z3317,(R Z613 u80 80)⟩,⟨Z1023,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3756,Z1023⟩,⟨Z1375,(R u34 (R u18 Z2560 18) 34),(R Z3922 u23 23),Z1375⟩⟩,⟨⟨(R Z348 u79 79),(R u34 Z1802 34),(R Z2964 u125 125),Z4139⟩,⟨(R (R Z666 u79 79) u109 109),Z2033,Z3500,(R (R Z666 u79 79) u109 109)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R Z2270 u107 107),Z3800,(R u86 (R u82 Z1113 82) 86)⟩,⟨Z1413,Z2664,Z3955,Z1413⟩⟩,⟨⟨(R u1 Z424 1),(R u45 Z1860 45),(R Z3068 u107 107),(R u1 Z424 1)⟩,⟨(R u16 (R u15 Z779 15) 16),Z2057,Z3620,(R u16 (R u15 Z779 15) 16)⟩,⟨(R u86 Z1211 86),(R u126 Z2369 126),Z3842,(R u86 Z1211 86)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z2722 u55 55) u61 61),(R Z4022 u23 23),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
