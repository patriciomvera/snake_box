import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2452350 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094042157) (lf 123709085556881) (lf 2039929)) (node (node (lf 11745222795) (lf 136354475212896) (lf 11745222795) (lf 11745222795)) (lf 3825639445) (lf 123709622395033) (lf 3408159)) (node (lf 100065692762246) (lf 1414163272302936090) (lf 2007269) (lf 3440987)) (node (lf 88521223381137) (lf 14027399367) (lf 132507057873069) (lf 83572547584016))) (node (node (node (lf 10134560903) (lf 16644423800) (lf 10134560903) (lf 10134560903)) (lf 792729753094504590) (lf 1744981) (lf 1121531562716496056)) (node (node (lf 7674638247921714299016) (lf 133056342933606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 31339772796951) (lf 6510321693) (lf 3309867)) (node (lf 237595) (lf 33539064504349) (lf 1108013067185963206) (lf 3424615)) (node (lf 1417379) (lf 128656552321162) (lf 132506789224625) (lf 10939990040))) (node (node (node (lf 1812062219) (lf 123157785346106) (lf 1812062219) (lf 1812062219)) (lf 97318457409680) (lf 16443482325) (lf 8658067521)) (node (lf 12013723795) (lf 1107986675685277846) (lf 53332555800609) (lf 3506491)) (node (lf 85837127663781805736280084) (lf 11806492703664571351088) (lf 132506789404873) (lf 3482023)) (node (lf 1035923583015338118) (lf 14027432077) (lf 135805995344083) (lf 10940022812))) (node (node (node (lf 9887797121270329483274) (lf 16241279040) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 102816485367955) (lf 6510288969) (lf 3449251)) (node (lf 1677910023) (lf 94300641405253634983526424) (lf 63229100089443) (lf 3162439)) (node (lf 157232310468622) (lf 125358554317000) (lf 129207851638955) (lf 3539321)) (node (lf 129204361732267) (lf 53331750395921) (lf 112434676543674628493180980) (lf 1425571)))) (node (node (node (node (lf 1204363) (lf 1335420) (lf 1204363) (lf 1204363)) (lf 7315234829) (lf 132505178546321) (lf 66527500640313)) (node (node (lf 26939175854093) (lf 15704342629) (lf 26939175854093) (lf 26939175854093)) (lf 12416622771) (lf 1117012018828214424) (lf 3522847)) (node (lf 84628054252200188107210760) (lf 102816351084699) (lf 1612345848116297798) (lf 3318163)) (node (lf 88521156264080) (lf 14564335817) (lf 1080994217999302828) (lf 100065222246416))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 96218677297294) (lf 6241853525) (lf 68727329235005)) (node (node (lf 1543675923) (lf 133056611369066) (lf 1543675923) (lf 1543675923)) (lf 1396146674501730326) (lf 68725987057749) (lf 3277107)) (node (lf 3959644171) (lf 68723839311925) (lf 1108012517094375590) (lf 3260777)) (node (lf 1876149) (lf 7315497035) (lf 132506722107568) (lf 10201071640))) (node (node (node (lf 5033385995) (lf 128655343566906) (lf 5033385995) (lf 5033385995)) (lf 63225610018867) (lf 5973368903) (lf 8657969249)) (node (lf 14161436819) (lf 35737953558581) (lf 12987084341976316444704) (lf 3375425)) (node (lf 103914654638221) (lf 581699) (lf 1117020816129425608) (lf 3506547)) (node (lf 7046766631) (lf 14027382927) (lf 1108019665061036210) (lf 10469507100))) (node (node (node (lf 918820095555379338) (lf 1876035) (lf 918820095555379338) (lf 918820095555379338)) (lf 133603213631667) (lf 5973286937) (lf 3383707)) (node (lf 3691192343) (lf 136901614297241) (lf 133606435250403) (lf 3342667)) (node (lf 2214830105) (lf 12027736542807803314182) (lf 129207784521898) (lf 3391869)) (node (lf 102816082649227) (lf 12396644407632368042000) (lf 134706483601589) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 1425475) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 696403) (lf 13872528070709319761976)) (node (node (lf 88520417992841) (lf 16241279077) (lf 88520417992841) (lf 88520417992841)) (lf 12685090997) (lf 190221686292554) (lf 3260709)) (node (lf 6789122479188201341064) (lf 103366643761306) (lf 128108608643271) (lf 3473761)) (node (lf 352291) (lf 8560262142083443769480) (lf 62129722499121) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 35737416572945) (lf 7852433429) (lf 14020102025498824769596)) (node (node (lf 5570224147) (lf 136355548954736) (lf 5570224147) (lf 5570224147)) (lf 135802102669491) (lf 105181121531399715324264476) (lf 3408183)) (node (lf 3959644171) (lf 95507501207548606221221916) (lf 66527500755017) (lf 3457387)) (node (lf 56628540137479) (lf 7315628109) (lf 64329148424243) (lf 15369175064))) (node (node (node (lf 13624254603) (lf 12483264570) (lf 13624254603) (lf 13624254603)) (lf 63225610002451) (lf 188022394601542) (lf 3187075)) (node (lf 86321931657363) (lf 66524816023607) (lf 123709890961617) (lf 3506497)) (node (lf 8117288054694580748428) (lf 630857) (lf 59930564976683) (lf 3309941)) (node (lf 7046897705) (lf 14966907023) (lf 2007157) (lf 15369207836))) (node (node (node (lf 1140973579) (lf 16643981379) (lf 1140973579) (lf 1140973579)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3375385)) (node (lf 188423) (lf 136351858475160) (lf 1876069) (lf 3359063)) (node (lf 2214797329) (lf 126457260597382) (lf 68726792478797) (lf 3539325)) (node (lf 6862972516324592599178) (lf 14027432081) (lf 1117027413064843444) (lf 15033720928)))) (node (node (node (node (lf 4764852231) (lf 15436464230) (lf 4764852231) (lf 4764852231)) (lf 15906218125) (lf 7718199315) (lf 136905641107641)) (node (node (lf 114910844559497) (lf 1015909) (lf 114910844559497) (lf 114910844559497)) (lf 16443220149) (lf 1810525) (lf 3211559)) (node (lf 7969822190145161576584) (lf 35738222026805) (lf 128108608413863) (lf 3162467)) (node (lf 1400995) (lf 12175328511995280900106) (lf 13577380161132188794928) (lf 136349106503696))) (node (node (node (lf 83572548509830) (lf 136351656640566) (lf 83572548509830) (lf 83572548509830)) (lf 97318524526737) (lf 14295916693) (lf 2015454)) (node (node (lf 10403094675) (lf 16644014200) (lf 10403094675) (lf 10403094675)) (lf 135801968418967) (lf 121510263619740) (lf 3211577)) (node (lf 102265051635858) (lf 103915929829532) (lf 108807456308923179341512744) (lf 3285391)) (node (lf 127005875364007) (lf 15906480331) (lf 1666395090623021106) (lf 133051108442136))) (node (node (node (lf 11476885643) (lf 1876032) (lf 11476885643) (lf 11476885643)) (lf 92487031319405306755432466) (lf 1777753) (lf 3285391)) (node (lf 117110136316053) (lf 66524816023605) (lf 1013431976714698912) (lf 3195205)) (node (lf 8117414157133615890572) (lf 1876169) (lf 1630361895557480490) (lf 3408249)) (node (lf 10994520700901422022666) (lf 122059750949006) (lf 68727329415221) (lf 133051376877596))) (node (node (node (lf 9731956875) (lf 126458870415456) (lf 9731956875) (lf 9731956875)) (lf 4094074931) (lf 136904298930389) (lf 3375389)) (node (lf 100615582834823) (lf 33539064487963) (lf 958565) (lf 3490135)) (node (lf 6509830161) (lf 7047028807) (lf 110016382146554406048989228) (lf 3441023)) (node (lf 3288703019) (lf 16175079633) (lf 16577880295) (lf 15704342563))))) (node (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 3288702989) (lf 132505178579089) (lf 66528306077785)) (node (node (lf 11745222791) (lf 15033401440) (lf 11745222791) (lf 11745222791)) (lf 7852204085) (lf 136904298930329) (lf 3440927)) (node (lf 1253401) (lf 1414162721943142426) (lf 1892455) (lf 3490139)) (node (lf 123705863938201) (lf 14564270279) (lf 130307900154029) (lf 85771570872336))) (node (node (node (lf 11208302727) (lf 1425532) (lf 11208302727) (lf 11208302727)) (lf 96768768688294) (lf 5973385299) (lf 1121530463204868280)) (node (node (lf 7674638256168252850316) (lf 136354877866086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 30239992635415) (lf 8389369941) (lf 3326251)) (node (lf 3959660571) (lf 68723570860085) (lf 1108013067185963174) (lf 3457383)) (node (lf 1482915) (lf 1679437) (lf 132506990739664) (lf 11678187544))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 131953275011216) (lf 14832803989) (lf 8658034801)) (node (lf 14161207443) (lf 1107986675685179542) (lf 53332555735073) (lf 3522875)) (node (lf 85837127663781805736280076) (lf 11806492703664571351072) (lf 136904835915977) (lf 3506545)) (node (lf 1035927981061849222) (lf 15906611405) (lf 135805995344051) (lf 11678220316))) (node (node (node (lf 86321394720907) (lf 16643981376) (lf 86321394720907) (lf 86321394720907)) (lf 133603213615283) (lf 8120967257) (lf 3482023)) (node (lf 3691192343) (lf 94300641436780481642561560) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 157232310435854) (lf 1630279) (lf 129758144512202) (lf 3187075)) (node (lf 102815948431499) (lf 62128917192777) (lf 112434676557187076642734132) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 12215238710) (lf 1335435) (lf 1335435)) (lf 11879686315) (lf 132506252353681) (lf 13872528070710125199448)) (node (node (lf 44533509398543) (lf 15705350250) (lf 44533509398543) (lf 44533509398543)) (lf 12685058227) (lf 6241804315) (lf 3178789)) (node (lf 101715631349911) (lf 846779546229620890) (lf 1612345848116297766) (lf 3375457)) (node (lf 123156108116112) (lf 15638077641) (lf 1974385) (lf 102264245534736))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 7852466261) (lf 68726792364093)) (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 1396146124410372118) (lf 68725987057741) (lf 3309875)) (node (lf 221195) (lf 68723839311917) (lf 1908841) (lf 3309929)) (node (lf 125356406571170) (lf 6241787981) (lf 1085497268139327664) (lf 10201096216))) (node (node (node (lf 5033517067) (lf 131953878499386) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 5973368855) (lf 8657969217)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 12987084341976316379168) (lf 3408193)) (node (lf 121508719763613) (lf 614467) (lf 1117024664621449416) (lf 3539315)) (node (lf 3825606697) (lf 14966988943) (lf 1108019665060905138) (lf 10469531676))) (node (node (node (lf 918828891648401546) (lf 15435874371) (lf 918828891648401546) (lf 918828891648401546)) (lf 133602945163411) (lf 8120901657) (lf 3244301)) (node (lf 3691175955) (lf 136901614280857) (lf 1053968771944571042) (lf 3211601)) (node (lf 2214830097) (lf 15503794375) (lf 1941613) (lf 3416479)) (node (lf 129205167055019) (lf 12396716465226405969936) (lf 136905641074869) (lf 524323)))) (node (node (node (node (lf 1006706695) (lf 15033811040) (lf 1006706695) (lf 1006706695)) (lf 15906250925) (lf 7718215763) (lf 136905775554793)) (node (node (lf 97317584773263) (lf 16242221170) (lf 97317584773263) (lf 97317584773263)) (lf 12416622741) (lf 190221686292506) (lf 3309861)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 128108608643239) (lf 3490145)) (node (lf 417827) (lf 1663051) (lf 62129454063665) (lf 126453501706256))) (node (node (node (lf 7305658333200028598407) (lf 128655075131446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446953) (lf 14564368595) (lf 14020102025498287898684)) (node (node (lf 3422773267) (lf 16107143280) (lf 3422773267) (lf 3422773267)) (lf 101717107859607) (lf 123709890928797) (lf 3424567)) (node (lf 102814874558611) (lf 103916399665309) (lf 66527500754985) (lf 3244397)) (node (lf 10846928731713944436742) (lf 7315496973) (lf 1666395641519816786) (lf 126454038577176))) (node (node (node (lf 10403045515) (lf 548928) (lf 10403045515) (lf 10403045515)) (lf 63225878437907) (lf 188022394601494) (lf 3195139)) (node (lf 99516071190675) (lf 66524279136297) (lf 123709622460577) (lf 3522881)) (node (lf 8117414157133615939732) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3342709)) (node (lf 1400875) (lf 122059750981830) (lf 68727597867123) (lf 126454307012636))) (node (node (node (lf 1140973575) (lf 1015875) (lf 1140973575) (lf 1140973575)) (lf 8929061900174174208146) (lf 53332287234073) (lf 3424537)) (node (lf 450583) (lf 136351858458776) (lf 827491) (lf 3408215)) (node (lf 4362346521) (lf 1646665) (lf 68726792478765) (lf 3359103)) (node (lf 8633859947400709554314) (lf 15101206729) (lf 16712130803) (lf 1876003)))) (node (node (node (node (lf 4764917767) (lf 15704899690) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 133604958691475) (lf 1121531563521933528)) (node (node (lf 114910844690577) (lf 1876092) (lf 114910844690577) (lf 114910844690577)) (lf 9002857885867424759956) (lf 6510321749) (lf 3309863)) (node (lf 7969822190145161560200) (lf 35738222026797) (lf 135805190037671) (lf 3260771)) (node (lf 1466531) (lf 15772262603) (lf 13577380161131920359472) (lf 9664692240))) (node (node (node (lf 109960827576454) (lf 12214829110) (lf 109960827576454) (lf 109960827576454)) (lf 132503030849709) (lf 14832836821) (lf 8658067577)) (node (lf 12013707411) (lf 135801968320663) (lf 1843423) (lf 3359035)) (node (lf 102265051635850) (lf 35738222010417) (lf 108807751456828358694338600) (lf 3375473)) (node (lf 127005338427527) (lf 13758980237) (lf 135806129692899) (lf 136349643374616))) (node (node (node (lf 13624369291) (lf 15435874368) (lf 13624369291) (lf 13624369291)) (lf 102816619602099) (lf 6510288981) (lf 3293443)) (node (lf 954862087519248530) (lf 35737953443865) (lf 1013431976446263456) (lf 3227973)) (node (lf 2214813719) (lf 1745101) (lf 130307900334283) (lf 3424633)) (node (lf 10994736873683535806474) (lf 122059348295822) (lf 68727597867093) (lf 136349911810076))) (node (node (node (lf 96216999387271) (lf 128657893703776) (lf 96216999387271) (lf 96216999387271)) (lf 3557187605) (lf 123709622493337) (lf 3490077)) (node (lf 83573018345606) (lf 32439015923739) (lf 1876195) (lf 3539287)) (node (lf 6510092321) (lf 5973352521) (lf 110016824868412175078228012) (lf 3473791)) (node (lf 4094009387) (lf 15101206673) (lf 16577880247) (lf 16107044899))))) (node (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 132506252353737) (lf 66528306077753)) (node (node (lf 783705509597364358) (lf 15435874405) (lf 783705509597364358) (lf 783705509597364358)) (lf 4094074901) (lf 136903761928345) (lf 3473695)) (node (lf 48932092846103) (lf 103916399648939) (lf 57731273482311) (lf 3539291)) (node (lf 123705863938193) (lf 15638012103) (lf 132507057627309) (lf 10939924496))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 96768768688270) (lf 6241820755) (lf 68727329366109)) (node (node (lf 7674638256168252850312) (lf 15436054630) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1396146674501828646) (lf 8389369933) (lf 3211569)) (node (lf 3959644179) (lf 68723570860077) (lf 1044962122311188646) (lf 3178857)) (node (lf 1482925) (lf 5436448843) (lf 132506990739632) (lf 100065759117336))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 1466419) (lf 16443416725) (lf 8658034785)) (node (lf 12013756563) (lf 1107986125593821334) (lf 53332287299617) (lf 3326269)) (node (lf 103914654638235) (lf 11806492703664571285536) (lf 136905372803273) (lf 3391859)) (node (lf 3288670247) (lf 15906480269) (lf 133605898215603) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 1015872) (lf 95118293082253) (lf 95118293082253)) (lf 133602810945683) (lf 6510288921) (lf 3514795)) (node (lf 204823) (lf 101717107974297) (lf 106994141352965631956762658) (lf 3342663)) (node (lf 157231907782670) (lf 6912811079) (lf 129758144512170) (lf 3219847)) (node (lf 129205167038635) (lf 53331750363153) (lf 136905641320661) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 12483674170) (lf 1335443) (lf 1335443)) (lf 12684992683) (lf 8855446076609772716176) (lf 13872528070710125199416)) (node (node (lf 44533509529617) (lf 16107044965) (lf 44533509529617) (lf 44533509529617)) (lf 12148170901) (lf 6241738779) (lf 3195173)) (node (lf 101715631349897) (lf 103366643826858) (lf 1612345848116068390) (lf 3408225)) (node (lf 123156108083344) (lf 15638143177) (lf 62129722695761) (lf 9664200720))) (node (node (node (lf 11208417415) (lf 12214640694) (lf 11208417415) (lf 11208417415)) (lf 35737416605713) (lf 5973385237) (lf 14020102025498824900700)) (node (node (lf 3422724115) (lf 15704490090) (lf 3422724115) (lf 3422724115)) (lf 101717107957927) (lf 68725987057693) (lf 3326259)) (node (lf 483355) (lf 68723839311901) (lf 66528037642343) (lf 3342697)) (node (lf 1368103) (lf 7315529805) (lf 1990771) (lf 123155503644696))) (node (node (node (lf 10403029131) (lf 133053390143546) (lf 10403029131) (lf 10403029131)) (lf 32439284424723) (lf 5973270551) (lf 8657838145)) (node (lf 1220629) (lf 35737953558569) (lf 12987084341976047943712) (lf 3440961)) (node (lf 121506572181645) (lf 680003) (lf 1925227) (lf 3178869)) (node (lf 3288670217) (lf 13624729743) (lf 1099011914909499570) (lf 123155772080156))) (node (node (node (lf 918828892453707914) (lf 16107044931) (lf 918828892453707914) (lf 918828892453707914)) (lf 133603213598867) (lf 66526963769429) (lf 3244303)) (node (lf 188435) (lf 101717040857240) (lf 1089997568963535010) (lf 3244369)) (node (lf 4362346525) (lf 13490512007) (lf 68727060930667) (lf 3441021)) (node (lf 129204361715851) (lf 15101206733) (lf 1117027414004498644) (lf 1335360)))) (node (node (node (node (lf 1543626759) (lf 1425509) (lf 1543626759) (lf 1543626759)) (lf 12684992653) (lf 942163) (lf 136905775456473)) (node (node (lf 114908697043081) (lf 16643981413) (lf 114908697043081) (lf 114908697043081)) (lf 16443187381) (lf 190221686226970) (lf 3326245)) (node (lf 7969822190145161576596) (lf 102816283967642) (lf 135805324288199) (lf 3514795)) (node (lf 811043) (lf 7181279307) (lf 13577380161132188991568) (lf 131951059927056))) (node (node (node (lf 84122371432583) (lf 131953610063926) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446929) (lf 14832804051) (lf 3129472)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 100617327796375) (lf 123709890863261) (lf 3506487)) (node (lf 102814874558603) (lf 103916399599773) (lf 66528037642313) (lf 3309933)) (node (lf 10847144904496058220550) (lf 14027432139) (lf 1666395641519816754) (lf 128653061865496))) (node (node (node (lf 11476787339) (lf 15033172032) (lf 11476787339) (lf 11476787339)) (lf 92484965266054652776169490) (lf 188022394503190) (lf 3227907)) (node (lf 99516339658901) (lf 66524279136281) (lf 1013431976714764496) (lf 3547567)) (node (lf 8117414157133615939724) (lf 1679561) (lf 1630362445917470762) (lf 3252619)) (node (lf 58827831877675) (lf 114362766901390) (lf 66528306159669) (lf 128653330300956))) (node (node (node (lf 1215980696489771014) (lf 15033213024) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 1482805) (lf 66526963769369) (lf 3490073)) (node (lf 3691175943) (lf 1531963) (lf 860261) (lf 3424599)) (node (lf 6509830169) (lf 5436416071) (lf 68727060930637) (lf 3383707)) (node (lf 8633913990596238000266) (lf 16174948553) (lf 16712130791) (lf 15435874339)))) (node (node (node (node (lf 4765048839) (lf 16107552880) (lf 4765048839) (lf 4765048839)) (lf 97318524510351) (lf 14228807826) (lf 1121531563521933496)) (node (node (lf 6493974569610265067656) (lf 128658296356966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1499191) (lf 6510321741) (lf 3162411)) (node (lf 1269787) (lf 35738222026781) (lf 127008828350631) (lf 3309923)) (node (lf 1859747) (lf 13758980235) (lf 132507057856689) (lf 85772107743256))) (node (node (node (lf 1138699) (lf 12482773050) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 16443449557) (lf 8658067569)) (node (lf 14161191059) (lf 828762948696850582) (lf 1843297) (lf 3391803)) (node (lf 102264984453258) (lf 35738222010401) (lf 108807751488355205353373736) (lf 3441009)) (node (lf 127005875298439) (lf 14832771277) (lf 134706483716307) (lf 10201563160))) (node (node (node (lf 13624500363) (lf 15704342592) (lf 13624500363) (lf 13624500363)) (lf 100617462112403) (lf 8120901717) (lf 3326211)) (node (lf 1237015) (lf 66524816023593) (lf 1013430876934635680) (lf 3293509)) (node (lf 1812127759) (lf 1876173) (lf 130307900334251) (lf 3449251)) (node (lf 102816082665643) (lf 1712209) (lf 68727597867061) (lf 10469998620))) (node (node (node (lf 9731956871) (lf 131956428636256) (lf 9731956871) (lf 9731956871)) (lf 7852171315) (lf 136903762026649) (lf 3522845)) (node (lf 100065759912082) (lf 1414163272303001642) (lf 1908965) (lf 3359067)) (node (lf 53330676293657) (lf 7047094345) (lf 110016824881924623227781164) (lf 3506559)) (node (lf 3020251149) (lf 16174948497) (lf 16577781943) (lf 16107462768))))) (node (node (node (node (node (lf 1335431) (lf 1015843) (lf 1335431) (lf 1335431)) (lf 7315365933) (lf 123709085524113) (lf 66528305946681)) (node (node (lf 1187857) (lf 15436914790) (lf 1187857) (lf 1187857)) (lf 7852236853) (lf 1008925627771322520) (lf 3490079)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 57731273252903) (lf 3178845)) (node (lf 123705863905425) (lf 13490512009) (lf 1067481769849749676) (lf 11678122000))) (node (node (node (lf 10134610055) (lf 12214337590) (lf 10134610055) (lf 10134610055)) (lf 96768768655502) (lf 7852433491) (lf 68727329366077)) (node (node (lf 1204243) (lf 131957099724906) (lf 1204243) (lf 1204243)) (lf 1396146674501828630) (lf 8389369885) (lf 3162419)) (node (lf 221203) (lf 68723570860061) (lf 1108013067185733798) (lf 3211625)) (node (lf 1876141) (lf 6241755211) (lf 132506990543024) (lf 102264782405656))) (node (node (node (lf 2885902347) (lf 126456320278586) (lf 2885902347) (lf 2885902347)) (lf 32439284441139) (lf 9003002018649834406036) (lf 8658034753)) (node (lf 14161240211) (lf 1515577) (lf 12987084341976316444752) (lf 3350935)) (node (lf 121506840682651) (lf 11806492703664302850080) (lf 1080992019110461640) (lf 3424627)) (node (lf 3825541159) (lf 14966988999) (lf 1108019665061036242) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 15033172035) (lf 112710479126669) (lf 112710479126669)) (lf 102816619585683) (lf 8120901705) (lf 3547567)) (node (lf 1677910023) (lf 136901614297269) (lf 106994141370980030466244642) (lf 3162443)) (node (lf 1318945) (lf 6912794631) (lf 129758144315562) (lf 3375485)) (node (lf 129204227498123) (lf 62128917192721) (lf 136905641320629) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 1425472) (lf 89070240874630) (lf 89070240874630)) (lf 15906218155) (lf 1728595) (lf 13872528070710125068344)) (node (node (lf 79724190736521) (lf 16108003440) (lf 79724190736521) (lf 79724190736521)) (lf 16443154611) (lf 5570650139) (lf 3227941)) (node (lf 119309428072601) (lf 103366643826842) (lf 1612345298024710182) (lf 3440993)) (node (lf 319523) (lf 14564270217) (lf 62129722695729) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 15369420854) (lf 13355901063) (lf 13355901063)) (lf 62126769446957) (lf 7852499029) (lf 14020102025498824900668)) (node (node (lf 3422740499) (lf 133057014022256) (lf 3422740499) (lf 3422740499)) (lf 101717107957911) (lf 68725718491165) (lf 3359031)) (node (lf 3959644179) (lf 68723570810909) (lf 62129454243913) (lf 3391851)) (node (lf 56628540153895) (lf 5436448781) (lf 64329148555315) (lf 10201374744))) (node (node (node (lf 11476770955) (lf 136351925076026) (lf 11476770955) (lf 11476770955)) (lf 63225878470707) (lf 5570617367) (lf 3162371)) (node (lf 10182981059645284720658) (lf 35737953558553) (lf 123710025212065) (lf 3473729)) (node (lf 6936696433977169445004) (lf 811075) (lf 59930565173323) (lf 3277173)) (node (lf 7046832169) (lf 14966939791) (lf 1108019114164240562) (lf 10469810204))) (node (node (node (lf 1171471) (lf 16241279043) (lf 1171471) (lf 1171471)) (lf 6863008549520194945170) (lf 53332287332377) (lf 3227925)) (node (lf 3691175943) (lf 136351858475188) (lf 1089999767986790562) (lf 3260753)) (node (lf 6509830173) (lf 15503777927) (lf 62129722712141) (lf 3506557)) (node (lf 129205167022219) (lf 16174948557) (lf 1103514964915290292) (lf 15033172003)))) (node (node (node (node (lf 2617368583) (lf 1876142) (lf 2617368583) (lf 2617368583)) (lf 15906349229) (lf 679955) (lf 136905775456441)) (node (node (lf 114910844559501) (lf 16644874360) (lf 114910844559501) (lf 114910844559501)) (lf 12685058197) (lf 190221015138330) (lf 3162407)) (node (lf 7969822186296669536392) (lf 1548349) (lf 135805324288167) (lf 3539297)) (node (lf 1368227) (lf 7181262859) (lf 13577380161132188991536) (lf 133050571571216))) (node (node (node (lf 110511187435657) (lf 133053121708086) (lf 110511187435657) (lf 110511187435657)) (lf 11216124826914660876304) (lf 16443416787) (lf 2023647)) (node (node (lf 10134659219) (lf 16241361010) (lf 10134659219) (lf 10134659219)) (lf 135801968418983) (lf 123160135106764) (lf 3522871)) (node (lf 85772310036618) (lf 103916332548268) (lf 66528037642281) (lf 3342701)) (node (lf 100617059360903) (lf 14832738507) (lf 1666395641519685682) (lf 131951596797976))) (node (node (node (lf 13624270987) (lf 827456) (lf 13624270987) (lf 13624270987)) (lf 92487031301390908245950482) (lf 188021991850006) (lf 3260675)) (node (lf 117108525703317) (lf 35737953542169) (lf 1013431976714764448) (lf 3178821)) (node (lf 8117414155484147122316) (lf 1745097) (lf 1630362445917274154) (lf 3375481)) (node (lf 58827831861259) (lf 122059750981774) (lf 68727329415253) (lf 131951865233436))) (node (node (node (lf 96216999387275) (lf 15369764960) (lf 96216999387275) (lf 96216999387275)) (lf 3825639475) (lf 66526426767385) (lf 3522841)) (node (lf 100615582834835) (lf 33539064487979) (lf 893029) (lf 3473751)) (node (lf 4362346513) (lf 5973286983) (lf 68727060930605) (lf 3408255)) (node (lf 1417261) (lf 14027399313) (lf 16712130743) (lf 15436374118)))) (node (node (node (node (lf 9597689991) (lf 16241770610) (lf 9597689991) (lf 9597689991)) (lf 96218744414351) (lf 16242073746) (lf 1121531563521802424)) (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 31339772796967) (lf 8389402717) (lf 3244331)) (node (lf 3959660571) (lf 68723839311931) (lf 135805189808295) (lf 3342691)) (node (lf 10773348927599370633250) (lf 15772246155) (lf 132507057660081) (lf 10200834072))) (node (node (node (lf 1006739467) (lf 12482797626) (lf 1006739467) (lf 1006739467)) (lf 132503030833297) (lf 14564368533) (lf 8658067553)) (node (lf 10403111059) (lf 1107986675685277862) (lf 53332555800657) (lf 3440955)) (node (lf 33537319477275) (lf 35737953509409) (lf 136905372803303) (lf 3457393)) (node (lf 819750800901554310) (lf 15906513101) (lf 134706483716275) (lf 10469269532))) (node (node (node (lf 7453250302387237781643) (lf 16107044928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133602945179827) (lf 5973385241) (lf 3350935)) (node (lf 1677910035) (lf 66524816023577) (lf 1859683) (lf 3342661)) (node (lf 157232310468630) (lf 1876181) (lf 130307900137643) (lf 3473785)) (node (lf 96218878664843) (lf 62128917192781) (lf 112434528969722038816768052) (lf 1425443))) (node (node (node (lf 11745239183) (lf 133055940280416) (lf 11745239183) (lf 11745239183)) (lf 4094107701) (lf 136904298930377) (lf 3359007)) (node (lf 100065759912070) (lf 1414163272303001626) (lf 1941733) (lf 3391835)) (node (lf 53330676293649) (lf 7047159881) (lf 132507057873101) (lf 3539327)) (node (lf 7315234859) (lf 132506252353741) (lf 1117028513516142774) (lf 16241279011))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ee3c38235101d 0x22f61a4834f0a11 0x22fe0c781950a15 0xf5a460c38906c1) (w 0x166a461c3db0702 0x1dd433f48c59176 0x57c463c6c90cff 0x21e429688809193)) (q (w 0x233623a87b29197 0x1eda467c7750d91 0x2346458887d08ea 0x5ec469c12d02bd) (w 0xfc41eb48d5909e 0x1b4a46cc07f11af 0x233443c46d38cce 0x47418748cd9146))) (q (q (w 0x23763ae875a91b7 0x1d7439e48df8d9a 0x4b4420473d8eb6 0x238e3ae870e91c3) (w 0x14b430548e58eb6 0x23a633f870a91cf 0x23ae33487730c69 0x1c2c476c7750ee5)) (q (w 0x1334478c63511df 0x1aee3ba86ba91e7 0x23d644f83e70f25 0x67c36e87090d25) (w 0x1c8a47cc35311ef 0x23f628788fb8cc6 0x18d4476c8ed0ead 0xb02480c8e711ff)))) (q (q (q (w 0xed44604903858e 0xd541d0490587b2 0xfc41fb8360920f 0xfde333868887e3) (w 0x15ec34787550e65 0x7ac114457b833e 0x242e13482c09213 0x243607c81b70585)) (q (w 0x18d2487c2690619 0x199c3bf49118efa 0x245634489138c6a 0x5ec48bc0f311a5) (w 0x246e18e87d69233 0xb1248ec0dd0581 0x58248fc50f035a 0x248e0bd8921825a))) (q (q (w 0x2312482c90507b5 0x5dc3c748c58a5a 0x118c479492582f6 0x1334304859a924f) (w 0x1b24385873b068e 0x66c136800e9253 0x24b61fd83d89257 0x1a2c353c7630d4d)) (q (w 0xa9212bc19f04ae 0x14642a4492f85a2 0xc7c1a04931870a 0xe041f783609267) (w 0x89402b8566926b 0x24de0f0823b0b02 0x9ba46dc31711b5 0x1aec36449398512))))) (q (q (q (q (w 0x24f60c188549277 0x19ba49fc53f0b49 0x1b6a335c66b0eaa 0x6e4291466f8eaa) (w 0xd1446381628db7 0x1da43b5870c9283 0x25161fc84da9287 0x1b444a3c7150e25)) (q (w 0x252e17d82aa9293 0x1aca4a6c40509b5 0x23a426546618cc2 0x1da43b586ca8d67) (w 0x3a4a8c345129f 0x1bf24a9c133026a 0x255e38589558eea 0x1a0435ec76b0d79))) (q (q (w 0x256e320888292b3 0x3a4aec9550ecd 0x1fb4007495f9012 0x1fc63f8800e8fdb) (w 0x18d23f4c7e9001d 0x244c35b49618ef2 0x258e0dc82229227 0x4e609d80090271)) (q (w 0x1aba09dc3ed06c1 0x199435a46af8eea 0x259e3ae86f492cb 0x25ae22a89698d06) (w 0x1d5c4b6c7750de1 0x25c6330868292df 0x259634389650555 0x3a4b9c0bf0201)))) (q (q (q (w 0x6e416247e58fca 0x20ac231883892eb 0x25e64b6870a92ef 0x1a1a4bdc76b0ed1) (w 0x233c37846658cca 0x215416888808d0f 0x1d94346497d9056 0x1aa24bfc19f0d72)) (q (w 0x196634882590cb2 0x6aa4c0c6d706a5 0x1a52404c89b1012 0x23da32fc19f0cbe) (w 0x18e2140c3530502 0x14c11446958bf6 0x260e28085c891ef 0xc3c4c2c0590619))) (q (q (w 0x26264a48344930f 0x18e24c5c4e90ac9 0x1dac37f498d8976 0x218a4c8c6f3131f) (w 0x22ca4c9c6410c76 0x22024cac8a50a7e 0xd824cbc63f0c76 0x266626c83d3076e)) (q (w 0x26624cdc96b02c5 0x6e4293499987da 0x267e0dc8228933b 0x268618f831d0fb9) (w 0x18d41a288cf0ee5 0x1f6418e884c919f 0x26960f482289347 0x269e3e1832d1045)))))) (q (q (q (q (q (w 0xb824d4c52d0a19 0xc424d5c89512fe 0x3a47bc1e911ee 0x138443d49ad8fc2) (w 0x26c609087cc935f 0x26ce27d85010b8d 0x2044dac1e90449 0x24d649a85a8936f)) (q (w 0x15220e0c1970381 0x26e62d385a50716 0x58a3bec7150ef9 0x140430e49bb922a) (w 0x99c16049bd89fa 0xe342d449bf81ee 0x198c39f49c18712 0x16c2b384ee8cc7))) (q (q (w 0x271623188209387 0x271e3e684a71105 0x272610682170acd 0x272e27f83bf0b11) (w 0x10361ab835b0819 0x1afc3a3c75d0e8d 0xf6c1da83a08d7f 0x253c1a149cd87b2)) (q (w 0x1dac35849cf8c62 0x13fc2c346b18e8a 0xa24148830e93a3 0xd0c49d82fe93a7) (w 0x275e3b1864e93ab 0x27660cf80010d16 0x36a3a2c76b0e89 0xe3c01d443f887e)))) (q (q (q (w 0x1944327800093b7 0xe061c083708c9f 0x16da328c02f07b1 0xe041eb49dd8ba6) (w 0x82c0fa438187b6 0x8a24efc229044e 0x277e4ef81970332 0x203a4f0c93b0601)) (q (w 0xd824f1c80b05a2 0x199c36149e587ea 0x1b0e2e986308ccf 0x279e0ce84fb09d9) (w 0x21024f4c6bb0ecd 0x27ae122824f062a 0x27b602c805b0ad1 0x8a24f7c2d1068d))) (q (q (w 0x7ac11249f183a6 0x27d612785b893e7 0x27de2fa85f309d9 0x13b62fd85fd09d9) (w 0x892398c7410e61 0x8924fcc20f0426 0xbfa4fdc20d0422 0x1dac39749fd849e)) (q (w 0x27fe1fa83d88e5f 0xbf2500c4e10ab1 0x1d8c3734a038cce 0x28161fc84d48dcf) (w 0x18ca503c8bb1039 0xdac2904a098ada 0x28362b685989417 0x1f22507c75d0e41))))) (q (q (q (q (w 0x10ec1b04a11864e 0x28560d282429427 0xd8250bc5490b45 0xa542f74a1988fe) (w 0x183a50dc61b0c42 0x138442e4a1d88d6 0x14ac3104a1f90b6 0x288e2a3861a9443)) (q (w 0x4ea512c1bf0a45 0xfe41e9413b87e6 0x28a60e082c4944f 0x18ca3d0c7a1001d) (w 0x1b5a334c6690ece 0x1b5e1a9800113ae 0x936123824d13b1 0x286a202c40506c1))) (q (q (w 0x17224ebc61b0a02 0xef426b4a2b89be 0xd6c2448a2d89b6 0x9a418a4a2f86aa) (w 0x13641c484d69463 0x202c16787a29467 0x13ae27d84ea946b 0x28de31f864d10c9)) (q (w 0x13324c4c9890991 0x1c543a14a3987ce 0x9a42fd82c48e87 0x196632c819e9477) (w 0x10c41d9820911f1 0x18c431982d905ba 0x1d9c1a181410286 0x1322104c6c90cf2)))) (q (q (q (w 0x57a1d9c15f11d2 0x9a42e74a3d81ca 0x147628e89e6947f 0x1a02520c25d0581) (w 0x23b43074a438ed6 0x291e2e98a458c6a 0x1dda524c8f10991 0x18d42488a4b931e)) (q (w 0x822526c63f093e 0x191c0b6832d0242 0x190419683428413 0x161e1e18586949f) (w 0xbee2ac82fb0b71 0x19a624886690df9 0x289a528c56d0aa5 0x14fc2d44a278976))) (q (q (w 0x11544bc84cc94a7 0x290e52186fe94ab 0x295e096849511a6 0xfa41a9866f0dd9) (w 0x105c20886d687d3 0x1bb63bd86348cdf 0x1c8e391877b8e82 0xd8252cc5f50c39)) (q (w 0x16a252dc48108f6 0xd1c308822b0a56 0x11e450c4a5d85be 0x10161ff84049433) (w 0x16a42d182130b0d 0x3c0ef81aa8b0f 0xa641864a5f8376 0x23a42664a61851e))))))) (q (q (q (q (q (q (w 0x298e08f815e91d3 0x28f4072846512d5 0x299e24f849494cb 0x29a602d805307ad) (w 0x29ae24989570991 0xe6432e86c70dd1 0x1d0c3894a6d8002 0x14bc1f1859494df)) (q (w 0x6ac2c0854a94e3 0x17c2539c5e90bca 0x29d62e385cf051e 0x29de274839f0ad1) (w 0x173c0f785e904dd 0x1f842748a770b8e 0xa9a53cc0090c6e 0x35c3e149139226))) (q (q (w 0x29f648a815e94f7 0x25c60af8971054d 0xa2453fc5810355 0x18dc540c61f1446) (w 0x2a1631d88229507 0x238e37a88e30991 0x266c1ee806f07a9 0x2a1e25d881314aa)) (q (w 0x48438b83f71479 0x18c1ee87c3099a 0x5d403c805f07aa 0x208a544c4bb1026) (w 0x23c42648a8b893e 0x11f43d18175151b 0x17942e58a8308b2 0x204c31b88170fc2)))) (q (q (q (w 0x1d0c2ca4a8f8976 0x133440e87130a5a 0x1e41ea83dd07fa 0x1d0e25d88131032) (w 0x2a46229896902c5 0xf841ea866f00de 0x1e1c4798a9387ba 0x2a1c1b283670e86)) (q (w 0x15ac40a87df1022 0x12ec4098819007a 0x5ec4074a9581e6 0x20844e28a95152f) (w 0x2a5625d8813151e 0x2a5454cc63f1045 0x202c25d83711026 0x5d44794a7994f2))) (q (q (w 0x2a0c22c847d0f46 0x205c3f085e50b96 0x23a40af4a958c6e 0x25ae4b5815e91d3) (w 0x18c02f4a9b81e6 0x2a7e0f78a30953b 0x171c0f385e90355 0x205c3f084e914ee)) (q (w 0xd9c54941e78c6e 0x23a43c38a7786ca 0x394544817514ca 0x2a0c22c847d0f46) (w 0x17942e385cb0aba 0x20543f087df1022 0x206401e8637102e 0x1332532c4bb1026))))) (q (q (q (q (w 0x1dd41a9870b07ca 0x18d45248773093a 0x432e86c70dbe 0x1f7c40880f101da) (w 0x29dc4744a89902a 0x1d0c3c38a89150e 0x15ac40a87df1022 0x12ec4098819007a)) (q (w 0x271454b8743825a 0x204c0968a651042 0x2a7c40684210976 0x29de24c8a4894cb) (w 0x29e40f3837114c9 0x5d407288e894cb 0x2a0c22c847d0f46 0x205c3f085e50b96))) (q (q (w 0x2032543c11d0c6e 0x17442e582690e86 0x208c3b7849f0c5a 0x15ac26687130e2a) (w 0x12ec40986370842 0x20844e28a9707ba 0xf5440983dd150e 0xdc453280530976)) (q (w 0x204a389ca7903ce 0x2a0c50c87439532 0x2a1441085e50b96 0x1f840f387130edf) (w 0x79e31b835b102e 0x1dac389c7770c69 0x29e63178a658ed2 0x1f0a543c1750f45)))) (q (q (q (w 0x18bc253831702ae 0x1dd43b381578c5a 0x208c54286350ee6 0x179422284411042) (w 0x16c2ad85c70ba2 0x18dc2b581e700a2 0x2a2603789ba83cf 0x5d454a83dd07aa)) (q (w 0x3a41ad8a191026 0x172c541847d0f46 0x18dc2f285c709d2 0x1be2541c7e1102e) (w 0x11543bec6350efa 0x13a41b88a829527 0x2a0e31b85e50b8e 0x24ac2e7855d0629))) (q (q (w 0x24544694a958c6e 0x2a860798a971533 0x2034551c4bb1026 0x1c342644a95952a) (w 0x1f0c3b4816f0ed6 0x271424f89530c5a 0x12ec5518813101a 0x1744411856b0fc2)) (q (w 0x18dc54a80c50b96 0x2a0c3f081e7001e 0x24ac10781f092a7 0x18dc2e785691507) (w 0x205c3f0876e952b 0xafa3b7c63706b6 0x1d6430782c70382 0x127c31687690ed6)))))) (q (q (q (q (q (w 0x70641089c50c6e 0x704551c4bb1025 0x172c2e885e51046 0x1dbc4a9880b04d6) (w 0x18dc2b58a9509d2 0x7063f081e7001e 0x4b4316895d14cd 0x2a1425d8813093e)) (q (w 0x24ac40685e51042 0x171c2e888230b9e 0x15ac1c986370ab6 0x20320e0c1e70382) (w 0x299431641e79532 0x2a5624f8a4892a7 0x2922546ca971519 0x27145464aa5952e))) (q (q (w 0x1dda553c4bb1026 0x45a554c7690ed6 0x1b7c1a940d981b2 0x239c53f881c8dbf) (w 0x2ab60798a929557 0x148a547ca8f154d 0x171c53985210062 0x1dbc5474a7389d2)) (q (w 0x1f8431b81c114e6 0x1c8c28441c1902e 0x18e23b7c81d0a5a 0x29fc5114a738382) (w 0x2a3e49c861e94ff 0x18e24a7c94f0c65 0x2abe0e08aa78be6 0x127c26389430c59)))) (q (q (q (w 0x2a0a558c5d11046 0x2a0e2e1856900aa 0x5e4029831503cd 0x131a042c787010a) (w 0x1c440b284530916 0x1cfc3a086850dee 0xff440e852d0b2a 0x20642b580f3010a)) (q (w 0x17342ae83dd00de 0x29cc2fd880b1506 0x15ac3f089c51562 0xdc41e983dd07b6) (w 0x21655788210382 0x16540f3c77b0e7d 0x289c40e852d0d0b 0x2abc41080851026))) (q (q (w 0x15ac1b883d307ba 0x2a02042c8190382 0x1be2388c81308f2 0x2aa431946f98e2a) (w 0x61c26d477b8c6a 0x129c53d84469503 0x199c3bf4a7b8932 0x2aa631a83031507)) (q (w 0x1da43b587591555 0x205c3f0849f0c5a 0x208c2f485d10ad6 0x239c39e85948eb3) (w 0xfe440c881d0a5a 0x1d6440984d507ba 0x17cc41088190ad6 0x1cf6220843d0ba2))))) (q (q (q (q (w 0x269c52784a7129d 0x59c40789e30f86 0x204c3d184d70306 0x208c39e89c508d6) (w 0x17ec2b5843d0882 0x299a39ec5f31042 0x1ddc3b586ff025a 0xe7c495880d0c6a)) (q (w 0x278c30847598726 0x1732555c7570ed3 0x204c2ad873d0eb2 0x2140e08a731046) (w 0x1ade36a86b68eb3 0x2abe07482d51225 0x12cc31983270f85 0x1e8c23d84470932))) (q (q (w 0x24ac05d880d155e 0x1dd43b3839f001e 0x202c3f086350ee6 0x173412285f31042) (w 0x15ac3ac88230bf6 0x156c0e08a730e7a 0x5f45244085810a 0xf5c01583d28177)) (q (w 0x1d6647884c6888f 0x187a478c44707ba 0xc9c17f4ab185d2 0x2ad650288129567) (w 0x2ade2ca8a6f098d 0x2714411849f11e1 0x7040428a730be6 0xd8c55648f19026)))) (q (q (q (w 0xf9c3c3807d07b2 0x2ae640e880b07ba 0x207455c852d156d 0x6aa55bc8190ad6) (w 0x2ae640b87e104c6 0x160455c8aa11019 0x156c2e68a8b156e 0x202c40989c511e2)) (q (w 0x1cf42f988210bf6 0x23c653981c1010a 0x14b422383dd0d09 0x208440c856b103a) (w 0x29cc0e080850be6 0x2ae61fc84469543 0x23c40e080851542 0x3cc4f18912810b))) (q (q (w 0x20842fd82451016 0x2142ad85cd0be6 0x2160e08a730e7a 0x21604285f914e5) (w 0x13a4411863f0e21 0x17cc2f285c70b96 0x1f840428a851042 0x111c1b84085902e)) (q (w 0xbc16141c187a6 0x17444a9455b8062 0x208c31e85c70e23 0x205c2a3861c8e7b) (w 0x23c60798913058e 0x20844e2852d1555 0x18d43b9877511e2 0x16fc40c880b103a)))))))) (q (q (q (q (q (q (q (w 0x127c40e863d0e7a 0xf5239ec2451046 0x97c0d548f186e2 0x160c2b587e10e7a) (w 0x205c04283610afe 0x1cf438885ca8e7b 0x207431e856b093e 0x2141b088230afe)) (q (w 0x4b45544711902e 0x1e8c0728a928e7b 0x204a539c4590906 0x1c463888aa1931a) (w 0xee438886370381 0x205c0428361077e 0x173c14781aa8e23 0x1c4427485f90b8e))) (q (q (w 0x1f8404283610b06 0x11642634085902e 0x4fc0a987c28e23 0x4fe0b38317023a) (w 0x2aae40e8649156d 0x135255bc0f302bd 0x1f0a55dc3c3077e 0x2af60b3816f02a2)) (q (w 0x11644e285d11445 0x2af43b38a490c5a 0x2f431a87730eea 0x205c20e849f018e) (w 0x207432480850ad6 0x208c1e283c306b6 0x192424f8aa4957b 0x1c243a84abf903a)))) (q (q (q (w 0x2b061a985e10dba 0x182c30883df0506 0x1cec3ab8a710b2a 0x2afc475852d0c92) (w 0x10dc5118821138a 0x2af41b084210866 0x205c40a88110c92 0x2064042856b0b5a)) (q (w 0x14b42844abd903a 0x18e455e8aa2957f 0x2b0e31e8822957b 0x1e8c40784650175) (w 0x1f8430f8a7f05d6 0x208c24f84370866 0x205c55e857f06c2 0x259c22940bb810a))) (q (q (w 0x2af64e28aa494ff 0x2a8c411849f0176 0x190440740bb8c72 0x2ee41180bb158b) (w 0x6aa563c0c30581 0x10dc2f383610b06 0x1722564c61f0b07 0x212565c5e704be)) (q (w 0x160e3f088170b06 0x1dd43858a970991 0x15a41c984910dfa 0x10741ad8589041e) (w 0x103c2c185c90192 0x208c24f80bb09d2 0xa9a37ec817010a 0xba44058acd81e6))))) (q (q (q (q (w 0x119438a87a30d6a 0x15a41c984910e06 0xa2412281ab041e 0x160c56485c9058e) (w 0x103c24f86fd08b2 0x21441180bb09d2 0x18e455187e1102e 0xc41cf800e8b07)) (q (w 0x152c2b485210a46 0xdbc29446fd841e 0x2b3e2a585209593 0x208c2e485d102ad) (w 0xf1406380c9017a 0x205c1b0841d0786 0x2ec27480850ad6 0x106c37e8588817b))) (q (q (w 0x1dd43b380bd06b6 0x1f844e284510de2 0x2b3c1b18085081e 0x205c05d84e90b06) (w 0x55e14c830e817b 0x186a05ec0bd1541 0x127c55e45838a7e 0x160c31c84bb1026)) (q (w 0x208c1b08433086e 0x21440b80bd0afe 0x10dc30d40bd8176 0x15fc29f8a1906c2) (w 0x18f431f881d1026 0x2f454288211046 0x2ee04288170176 0x2f61dc83bf0381)))) (q (q (q (w 0xe7c24f8aab001d 0x1f8410785691046 0x208440b89c50b12 0xd1c0c388ba8dfb) (w 0x184423587a3101e 0x1d04367875f13c6 0x59c1ee85950e7e 0x1bf440984d709aa)) (q (w 0xd8420d8433086a 0x205c40e852d017a 0x2142e086370ad6 0x2a142fd85f91032) (w 0x2f605d85f31042 0xf742e0c3930381 0x1c2c38084c70922 0x1bc437a87750eba))) (q (q (w 0x1bc607984528d9f 0x127c40586370d9e 0x2ad44108a85138a 0x208c1b08433086a) (w 0x17ec2f980bd0afe 0x103c05d86370bf2 0x203a042c817010a 0xba416140bb949e)) (q (w 0x1c2c54b84ca817b 0x1b3e31a87730eea 0xe6c0e046fd893e 0x143a39fc3610276) (w 0x151c3104741802e 0x179c12f85ca8ebf 0x288c2e8862c9543 0x2ab428484590b1a)))))) (q (q (q (q (q (w 0x1c843b987750ece 0x2aae31a87790eba 0x1314095866f08a5 0xf54037816302ca) (w 0x1bd4555836306ce 0xf8c36a875d0d12 0x1bf43bf877907ba 0x1f7c40880f30c6a)) (q (w 0x206440e8817102a 0xba424344c5893e 0x18b42e88a230c3a 0x58a555c52b0b1a) (w 0xb1406e80f7150e 0x1f403c800f04d6 0xd8c0d683d500de 0x1c8455585090a16))) (q (q (w 0x1d743c387670d12 0xf741f387750daa 0x1bf43b9877f0ef2 0x206440e87e10c6a) (w 0x204c262880b093e 0x137c40b83610746 0xd8425d839b0ac6 0x21440e8ac3102e)) (q (w 0x1a260968494898b 0x131641184c50c71 0x184236ec6dd06a5 0x182a476c63511da) (w 0x190c5524a8791ca 0x27144118821093e 0x131431c8aa3103a 0x143c0e4853c898b)))) (q (q (q (w 0x116454741c98a12 0x98c1328a49151f 0x2a5c2f38aa10b96 0x159c2d3820b0356) (w 0x127c31f839b07de 0x2141b084c51046 0x242a552c7e1102e 0x2a94409490b85d2)) (q (w 0x285a552c6390976 0x2145528aab87de 0x1316262881706c2 0x1c0a552c47d0c3d) (w 0x2a0c31a47038e2a 0x11640ba8a489507 0x11f43d188171446 0x127c2f288171446))) (q (q (w 0x98c1328a8e956b 0x2a5c0d58a491542 0x1bf41ee85a70416 0x127c2e588170fc2) (w 0x186c1ee871084cb 0x1c84284852b0b46 0x1de43ba875d0e16 0x293452484490ee6)) (q (w 0xe4c54b849f0c6a 0x21455a82650ace 0x13142f285c709be 0x208c31c8aa31032) (w 0x1316562882284cb 0x1bf6072817514a9 0x2062132c4c504c9 0x1cec46247118ede))))) (q (q (q (q (w 0x206431a87730eea 0x23161fd876f903a 0x19ba52ac3dd140a 0xe4c5268a670256) (w 0x131c1ee83df0382 0x1dd43b5870b0dfe 0xd941b387730eee 0x204440e87110c6a)) (q (w 0x127c40c88150fbe 0x2a8e1fc8a16951f 0x1324533813f0c61 0x127c38787010eda) (w 0x1c3e54182fe827f 0x204c4e28a851519 0x208431c84bb0edb 0x23bc265426584ca))) (q (q (w 0x2a0e24f88ef8c6a 0x125432d812b0001 0x1c7453d83930e12 0x105c0d887a30ac6) (w 0x116423584df09ce 0x2ab438884570a1a 0x153440a87df1022 0x3cc40c881d0a5a)) (q (w 0x1bd43bb876b0dfe 0x18d43bc875d0e42 0x5441fd806a8deb 0x7bc25980d70306) (w 0x1f0c2b381c103ca 0x4b40908393101a 0x29ec2498491023a 0x116423584490f46)))) (q (q (q (w 0x1bfc37a876906b6 0x1ddc3ba876b0eae 0x14b440586350ee6 0x124a0f7c819103a) (w 0x136a37ac6351496 0x18dc37fc4d90876 0x18dc2d681ee8e23 0x208404288230bf6)) (q (w 0x205c55182650be6 0x7be13285f3010a 0x1c8626f8a8f1045 0x17cc41081ef0ed9) (w 0x18dc39f41ef84ca 0x205c0f782650ed3 0xe6c39085628ed7 0x1dac40989c51556))) (q (q (w 0x21440b81ef06c2 0x9942f988210c6e 0x110452a84d483df 0x18dc40b873f087a) (w 0x9940f785f31042 0x110409f88228e43 0x1d741cd8361088a 0x174440b88e70eb6)) (q (w 0x278c307473f8726 0x208c09f875d0eb6 0xed41b084450882 0x271439f881d142e) (w 0x158c1c987211026 0x205c0f785d10b76 0x20842fd8819010a 0x208454282650be6))))))) (q (q (q (q (q (q (w 0x289209fc2650be6 0xdbc007826b0a96 0x173c2e385e5159e 0x28120f7c05d0bf2) (w 0x11040f782658976 0x171c40b87e1087a 0xe6c1b041ef8bf2 0x13a42b1881703de)) (q (w 0x1116042813f1316 0x18c22ddc5f90c71 0x203c18f82fd13d2 0x1f840d581e5101a) (w 0x9142e881d3102e 0x171c411849f051e 0x204c4c585f90b9e 0x4fc04284e9088a))) (q (q (w 0x1c8629f85a2888b 0x208c53a863d103a 0x205c0f78361076a 0x158c22287430bf2) (w 0x21409f84e91316 0xb0401682be827f 0x11160ce84ea83df 0x6fa139c19b04e5)) (q (w 0x14042f641bf832e 0x17b628085ee89d7 0x9c2277c19d09dd 0x6640f842718336) (w 0x7d60cc81f483e3 0x70a0f9c19903e5 0x13f449841c3832e 0x9be0cd826e8bdf)))) (q (q (q (w 0x151a2f8c5010be1 0x13f42a5473f89fa 0x162627f85888a97 0x24e22a4c4fd0a91) (w 0x17f44ce47438336 0x1dae0ce89f68eb7 0x28fa276c19d09d9 0x17d42c1476d8bf6)) (q (w 0x76e0c881da8b07 0x14e23b9c64311cd 0x13e42f0453989ea 0xe661a583988bc3) (w 0x14f229dc4f50a75 0x13e42f1453d89ea 0x177e27c85de8bc7 0x95212cc19304b1))) (q (q (w 0x63c0d942558326 0x15f627b857c8367 0x7622bcc4f70af1 0x63c0da41d98322) (w 0xda61a48368836b 0x138a272c19509c9 0x65427344e3832a 0x1dd625d8ab889cf)) (q (w 0x95a3bbc6491471 0x200c4d542578326 0x1f860cc8a5e8ef3 0x270a473c34b14d9) (w 0x19344c44931833a 0x19be1a6866e9273 0x24a24c4c3551331 0x196c00049298c8e))))) (q (q (q (q (w 0x197632e80008cb7 0x2329c6530001 0x195c00046558caa 0x195e345819e8003) (w 0x67a345c68d033d 0x1a440cf468d8d1e 0x67e349819e8d1f 0x18d21a9c6d906a5)) (q (w 0x1d7433946358efe 0x19d638a86748ce7 0x19da33dc7150cf5 0x1b5433e46778daa) (w 0x1a463b187188cfb 0x1a5a349c7630dc1 0x1d8c34e46978ec6 0x194e3b286528d3b))) (q (q (w 0xd4a345c7650d15 0x1d5432a43538eca 0x1a363aa868c8cab 0x1bba36ac7390e35) (w 0x1ce439446d98e72 0x639c80008dc3 0x196a347c7390d1d 0x1c2436e465b8e12)) (q (w 0x1a8e36386a28dbb 0x1b12356c6c70d59 0x1b1c32e46c58d8e 0x65e0cb800e8cbb) (w 0x3a0d1c1a3001d 0x664007419d833a 0x66e0cd800e8333 0x3a0d0c1a1001d)))) (q (q (q (w 0x200400746c78fee 0x1c263fe800e8ddf 0x3a38ac7c1001d 0x1e140074719900a) (w 0x1e00381aa801f 0x6aa005c00b0355 0xd3c272400d801a 0x138e1a784e28357)) (q (w 0x6aa272c34f09cd 0x13cc27141ab89e6 0x139627984e489c7 0x24ca273c4fb09dd) (w 0x16449844ef8c82 0x1ca631f8a948e37 0x2a0a39cc35d1311 0x9943b747558c7e))) (q (q (w 0x20841ee863b07f6 0x263431b85f309aa 0xd8421a84331046 0x1b723aec13f102e) (w 0xf4a3b1c46708ba 0x1da44c6476586c6 0x205c3ae835b0ed3 0x208a3aec4bb0b76)) (q (w 0x206c29685950ada 0x15242d4476f8eba 0x2aca3bfc9d10426 0xfe446247858246) (w 0x13541ee88230c76 0x1fde19d860c8f83 0x25ec3ab85970c5e 0x1bb438988eb0cc6)))))) (q (q (q (q (q (w 0x2c003819a8ffb 0x20160968a3c9003 0xd0a3b7c76f1039 0xb7c52748c5863a) (w 0x107406485c89263 0x26261bd88f89267 0x2666298853311f1 0x124a4cec8eb0d91)) (q (w 0x1d9c4c7863111b6 0x16624d5c8eb0e26 0x196c35541e783ce 0x183c4b784529387) (w 0xf741fc876e93d3 0x2ea3b7c5f31042 0x1dbc388816713c6 0x1f0c47586c90e76))) (q (q (w 0x17ec40c84b31046 0x205c1b085f31042 0x10f43e040bb8c72 0x1c4631c85f31042) (w 0x17343d18245155d 0x1dbc26a843308f6 0x2ec475873b0e22 0x17ec4058819088a)) (q (w 0x205c1b085f31042 0x2084542875d0c72 0x70205dc6390be6 0x1c4605d83b7077a) (w 0x1f0c3aec121156d 0x13540b384890306 0x18d41fb83ed09b2 0x17cc2fd880b0e22)))) (q (q (q (w 0x2ee31c80bb06b6 0x18e42f98a851041 0x10dc2e740bb8176 0x12ec05d47118b92) (w 0xf4c02b83a08177 0x16ec05d476f87b2 0x16a410989d08177 0x3b432e47c18b46)) (q (w 0x197a4f1c16301e2 0x269c1a249f78656 0x18cc4ae8494940b 0x289619384a70246) (w 0x2ea51cc5e50b05 0x253c1a240bb8976 0x28fe0de82c2929f 0x1004525c18509b1))) (q (q (w 0xc5c3194a55896a 0x29b64ce834694bf 0x1b241a24a35946a 0x2a0e0e5825694f7) (w 0x14ac1a388df0c21 0x237e2d385a30456 0x2c00680071359 0x2a3620785ca950b)) (q (w 0x23e2547c06f02c1 0x48451e4a9583aa 0x28ae1228a2a9547 0x206c40e856d0ef5) (w 0x240e12289029557 0x29fa4cdc0e51335 0x79a53fc68308d6 0x60c50241e78ada))))) (q (q (q (q (w 0x2abe48a8a3c940b 0x124a559ca650c61 0x2644229495d92ba 0x105423580e50926) (w 0x126409086f4956b 0xd8425984150f86 0x2ae605d881f102e 0x18e24f4c0e913d1)) (q (w 0x26741a14ac38bea 0x2b165218492933b 0x18c2567c56b0b4d 0x2576193812312ba) (w 0x12442d9854f0c59 0xdc41ec4ad192f6 0xe84569c0570006 0x1e142d8849295ab))) (q (q (w 0x16c43184ad78c62 0x1d1412285b68b63 0xd1a4d5c7131356 0xb7c07284530d0e) (w 0x22ec40787a308d6 0x1a1e0b381850306 0x1bd256cc4bb09ad 0x25443184adb882a)) (q (w 0x25462e984a7065a 0x61c36989310f45 0x254431888bb0ee2 0x174c40784a7065a) (w 0x2ae456c477182ce 0x29fe0728a7e9263 0x208a56ec0e908a5 0x105434387c30ee2)))) (q (q (q (w 0x135c05d881f103a 0x208455c898d0c6e 0x2b7e01481968d0f 0x114a48ec2451239) (w 0x3944888ae18df2 0x11ec3d18ae388b2 0x207c40b8361082a 0x27a2343c6870176)) (q (w 0x39422949e985aa 0x2b9e2e885b295cb 0x11ac07281711521 0x1a1c55c826495d3) (w 0x207c20a8ae28d0f 0x1a1c23d87a30176 0x18e2343c81706c2 0x1b7439a4ae38bfa))) (q (q (w 0x14e2575c2070af2 0x45a393c68b0e4e 0x5c451e4aed8076 0x2576253895c95df) (w 0x2bc62bb857511f1 0x24c2579c56d0b29 0x205c1b0868708f2 0x2bd607289ba9263)) (q (w 0x1b9632e86e506d1 0x203c45d8a051469 0x26342fb88eb0d92 0x99426a881d07f6) (w 0x1a1c23c8ab90976 0x24c40b3881706c2 0x22ee08e8ab68d0f 0x18c416385d10c3d))))))))) (q (q (q (q (q (q (q (q (w 0x281618f88ce9263 0x2ae6253812315ad 0x2b5e09084a70925 0x47457bc245061d) (w 0x2a1640b8a8495f3 0x291430581d10a71 0x2bee32f87368a73 0x125a17dc2fb092d)) (q (w 0x10542d94afd825a 0x18c4103857895ff 0x1ccc2bc4b018c5a 0x1cce147830e8af3) (w 0x29d2581c347101d 0x158a582c5f909d2 0x8ac4674b0789d2 0x184414185e09613))) (q (q (w 0xeec04f4b0b8c16 0xec41d38552961b 0x2c4632f872c961f 0x2c4e31889430991) (w 0x1cd636e87351601 0x21410783550b11 0x2c062748b070ad2 0x2c1e29483850a45)) (q (w 0x9c258ac2990be1 0x2c5e18a83110516 0xc42359c6b302bd 0x101426c4b19826a) (w 0x124c17c86309637 0x1d1c4c7897b0b6e 0x13ba58ec9610e26 0x18c258fc23305ba)))) (q (q (q (w 0x129c1044b218c0e 0xb7411983408413 0x18c42ee85db15e2 0x10544d54b238c66) (w 0x15d42ca49ab8ba6 0x17ec13482be964b 0x2ca632f8752964f 0x1a7e346869f03b5)) (q (w 0x148c2908031037d 0xb0c1448272837f 0x116430f4b2b858a 0x15fc2b14b2d858e) (w 0x2cc62a28360965f 0xd82290c5430a41 0x286a599c48508fa 0x17d42c18b358882))) (q (q (w 0xef44604b378a7e 0x151450d48c18876 0x15fc2d14b3986ae 0x2cf618f83429677) (w 0x9c259fc31f0689 0x9c61868311018a 0x76632b869d03b1 0x1a764b087470b65)) (q (w 0x187a5a0c2670589 0x96c1874b4385ce 0x82c1204b458666 0xd5c1ad8686968f) (w 0x2cee2028b3a9693 0x2d0e2f985e71685 0x2d2e13481e50619 0x57a5a6c5851509))))) (q (q (q (q (w 0x3e451f4b4f81c6 0x11940be84cc947f 0x2d4617487a3101e 0x172a5a9c269061d) (w 0x2a125aac5e704c6 0x17cc30d4b5785d6 0x276032809c96b3 0x2d6e2d185811509)) (q (w 0x171a5aec2110619 0xe4c3b249339266 0x2ae61938ab88ecb 0x255422887650921) (w 0x56c249476592da 0x2d7e37c870308a6 0x7025b0c5d10c39 0x29225b1c3d30706))) (q (q (w 0x2d7e20a891116be 0x2d9622c881f1026 0x14220f8c20f03e1 0x1a2c3524b6789c2) (w 0x1e44d64237846e 0x1b9c1cc46a580fa 0x56c22b49ad9302 0x20720adc3d306c6)) (q (w 0x2bce295853f15e6 0x2bcc3108b51037d 0x14ac1b3850895e7 0x1744059861b0c9e) (w 0x2d4627085b30b72 0xb1c5814b699302 0xcac118865e9607 0xb1c4078343068e)))) (q (q (q (w 0x1764375861f07d6 0x1cd436f83530ba2 0xd4e3ef8811102a 0x6fa375c46515b9) (w 0x203a0dfc62105d2 0x8042ec865f0466 0xf7c2cb862d0dbe 0x14fc40e8aab0ada)) (q (w 0x11943d181bf0a56 0x204440a846108b6 0x1cec57987670fbe 0x2b7640d88eb0e16) (w 0x12426583df1359 0x56e1c9849302b6 0x116c579c0491359 0x1d94248849308c2))) (q (q (w 0x56c2484b6b92aa 0x263c230845b0e16 0x1c4c5af88eb12ce 0x204440a881d12c2) (w 0xa3c0ab415b882a 0xb1c2e8862282af 0x25ec5b6c3470c5a 0x2dbe38b870d0da6)) (q (w 0x25545b583a50921 0x1b243b38b6c96d7 0x203c5b784cb16d6 0x15142b589350456) (w 0x7042b183d306ae 0x15344088815102e 0x8ac3138344926b 0x15ac1d685a70e6a)))))) (q (q (q (q (q (w 0x9408b47358b16 0x2a3a5b5c371005e 0xc5c2af8311023a 0x1a925b6c31f101a) (w 0x2a14120829b04c2 0x2db42b285a703ca 0xd8406b8b6b07b2 0x17d430b86130a8a)) (q (w 0xc5c1cd88170ed6 0x906407831f101a 0x174431182eb16b5 0x19a431689a70482) (w 0x118422d880f0e6a 0x1bac26484cb0f46 0xfdc4b3870d0ece 0x1c044c789550da6))) (q (q (w 0x24d41c984910e0a 0x205c3b58811102a 0x56c20a85f71016 0x2a5c41185f50a9a) (w 0x56c1ee86ce82b7 0xd9c07a845682b7 0xe541cb89810c9e 0x116c2dc849104a2)) (q (w 0x259c3a3898f08c2 0x13844b0871316be 0x205420a815b1036 0x17d440c87df1022) (w 0x2d9431c85f71016 0xda20adc81f1026 0x6e22984510036 0x2cba120c05507ad)))) (q (q (q (w 0x239426446138736 0x8bc119865e8c2f 0x14cc0d7850a8d4b 0x1bae07981628d9f) (w 0x56c4e28b5f103d 0x9dc12b415b9026 0x23961c983d68e6b 0x177a49ac3630a11)) (q (w 0x284a542c6dd0ea2 0x2ca42ef4b2f876e 0xa1c2158a849653 0x18cc31683df16bf) (w 0x2db62f285c696cb 0x2d7e3198b5f0c59 0xa9c15280f50369 0x235e1cd88d681eb))) (q (q (w 0x27925b7c3b90b45 0x179c5ad49e587de 0x179c5a64b718c36 0x14fc2c185a30f82) (w 0x1dfe1dc877e969b 0x285a5b7cb6f0f81 0x1504505477f8efe 0x282e13683148a83)) (q (w 0x18e42f98abd1025 0x2714524415b82b6 0x2bce5798492957b 0x118422d870307be) (w 0x29244888755149a 0x204c4088815082a 0x153440e881f1046 0x26ac58e880c96e7))))) (q (q (q (q (w 0x26ae20a88210ba6 0x124c4c08b511031 0x283c1ef839715ba 0x118422d87030e8a) (w 0x25843aa8a4d08b2 0x139c52489110e26 0x204440a8b731036 0x26ac20a86370fbe)) (q (w 0x56c411881f103a 0x26ae4098a971026 0xd4a56ec6a904a9 0x29343648767074a) (w 0x187a1a9c8eb0eaa 0x15ac31685d116ae 0xe4c2b48563041e 0x1c344aa897b0922))) (q (q (w 0x116c1a94b1d8e16 0x1534394845908c2 0x105441186371026 0x26ac2c5815b103e) (w 0x18dc29f81be86a7 0xe5c5b4849296a3 0x1c0c3a28a0f072a 0x24443898961149a)) (q (w 0x11943d18b511032 0x1ca422c846108b6 0x20541a9881b09ce 0x18dc40987df1022) (w 0x56c40f84151046 0x271439443539356 0x2a5c411881306a6 0x1ca441143539026)))) (q (q (q (w 0x2934207813e9357 0x2c040df83930a86 0x12420dfc82309d2 0x1394284844915e6) (w 0x2d7c36e858d0e3a 0x263c4bd8a0f07be 0x206438989610eaa 0x116c23287a3037e)) (q (w 0x15344d5845908c2 0x208c31b8811102a 0x6fe300881d0b5a 0x23ac3aa876716c9) (w 0x206c2b68a4908c2 0x204440a8601037e 0x2af440e85ad1046 0x20341318b5a837f))) (q (q (w 0x3942e888d30b96 0x12142b587a30c5a 0xfd42a28b710b46 0x25ec38b83f7027e) (w 0x242c3d149ab8e1a 0x3cc072880d1016 0x29ac229812d01ba 0x1c2c4b689ab081e)) (q (w 0x297a485c8230992 0x26b4406830f0752 0x474095812d0b8a 0x103c2488493163a) (w 0x1c344d5895512f6 0x153440888150e16 0x16f430983608b8b 0x1b24581861f0bca))))))) (q (q (q (q (q (q (w 0x2142d3822b11d6 0xf745b88545027e 0x11943d185c50996 0x242c22c846108b6) (w 0x204a09fc823102e 0x6c433745bd9492 0x202c31682ab0ae2 0x173c3b685d1048a)) (q (w 0x104096880d0b8e 0x103c22589bb14fa 0x23ac3b387df102a 0x7222e2c9610cc2) (w 0x153c395865d06ce 0x49c5af86dd0dbe 0x12442498395072e 0x2d3440c84450b8a))) (q (q (w 0x1d9c3818a0f07ba 0x23ac48889610eaa 0x16f422c846108b6 0x2054300813f1036) (w 0x208c31b87df1022 0xd4c0df858b0b5a 0x204c55e881302b6 0x1d4209fc813152e)) (q (w 0x6f4564415b8dba 0x6f41b78526837f 0x4fc54588128393 0xd4e3ab860a827f) (w 0x1d222a7ca870999 0xdac29045bd8df2 0x171648a8ab68a43 0x13343088593068d)))) (q (q (q (w 0x23ac4a388dd0d92 0xf62386c91112c2 0x1054229475186da 0x205620a84968fbf) (w 0x203a40cc41508a1 0xf640378af502e6 0x1a1c52d83830f46 0x4ec25d84db14aa)) (q (w 0x4fc0c288171692 0x242e495830e9037 0x12ec1ec83830911 0x205c09f8b490276) (w 0x12ec1ec836314e6 0x205c09f8b490276 0x39420a8a909357 0x297e0378af4938b))) (q (q (w 0x60c4d5c7a31356 0x12ec26a84d902ce 0x205c09f8b490276 0x296c57a87a294e7) (w 0x136c1c183d900de 0x12ec53984b50d0e 0x205c09f8b490276 0x136c52d87a302e2)) (q (w 0x205c5a4813b0976 0x29cc25a881b0f0e 0x264422b4787827e 0x281c51a4a878922) (w 0x157c4958312940f 0x281c3e085a3073e 0x2a1c20a881f0d2a 0xdb40728a57101a))))) (q (q (q (q (w 0xf641c98363070a 0x2d2409d84bb07ae 0x1e8c09f8687102e 0x60c40787a314be) (w 0x1e1c0b381470296 0x4fc5398499096a 0x263c56b43139036 0xd8c20a88190de6)) (q (w 0x136422c84b90e72 0x2d2409d84bb09b6 0x1f0c4118817027e 0x120c4d546878626) (w 0x269c31885d31042 0x10543b2880f0ece 0x2d2409d84bb08b2 0x208c2538817027e))) (q (q (w 0x1a1c0b383130f86 0x286c28885628de7 0x2aac3b888210bea 0xf4c55d85ad103a) (w 0x12e41db83550382 0x2d2409d86f309aa 0x203c4d384bb102e 0x1f0c41184a70d0e)) (q (w 0x254239cc313027e 0x2cdc2d388210456 0xedc0e0880f0e72 0x135425c83551576) (w 0x12ec34381670de6 0x205c09f8b490276 0x208c2d683130f86 0x1e8c52f83d88d0f)))) (q (q (q (w 0x1364240838302ce 0x4ec25d84b909aa 0xd5418988171692 0x4fc343881f0176) (w 0x4fe1c1876e8177 0xc4e12a86ad0dbd 0x124a343c44106c1 0x1a044c786ad882a)) (q (w 0x2ee26280ba8de7 0x17b2262c6670601 0x18e239cc61d087a 0x176c57847658bee) (w 0x48c24947718bba 0x1e8e2fb86208f0f 0x1f0e01680c3032d 0xc42406c1ed0acd))) (q (q (w 0x10b4140481783d2 0x5040e58203075e 0x7ac18a42038286 0x10b619386328503) (w 0x206e29a853715e1 0x208e09281290cb9 0x254616c83290685 0xca41a182830c61)) (q (w 0xc7c4f08b3e934f 0x49c095865a9357 0x12d4259836093c3 0xd0a50dc4d5140f) (w 0x236251ac31905ae 0xa2c18a48d98736 0xc7453d4a5f8622 0x2c3f24a7391d6)))))) (q (q (q (q (q (w 0xf5253dc82f001a 0x1c53d4a8b8772 0x2a4628b822294f7 0x2a5e21e84330b8d) (w 0x17a555c07b044d 0x8f4112405f83da 0x2af60f583109577 0x892579c5a1044d)) (q (w 0x145c5794af58476 0x27e64fc85a495e7 0x1072580c08107b5 0x70c1144b038866) (w 0x239e02288e6963b 0x14725a4c0310451 0x7d41114b4d8b5a 0x11e459d8a1896a3))) (q (q (w 0x2d6e11e822696af 0x2d9622285cd0bfd 0x255e26489570921 0x264624b899108a1) (w 0x29ea0adc15b1615 0xfec26c4a7b905e 0xc3a5b4c6371617 0x295452d4b7184da)) (q (w 0x2dce326891094ab 0x18dc28a83850381 0x55405c815896eb 0xc44062830c96ef) (w 0x2dee1e18a1696f3 0x8a25bec12102c1 0xc5c1a24b7f835a 0x2cd659a861a9703)))) (q (q (q (w 0x220a5c1c23b1371 0x3040cd4b8594a2 0x2e262b9862e970f 0x8a25c5c1b90585) (w 0x16225c6c199032e 0x7c42b14b8f8786 0x93c2db41f18ad2 0xe4c2b585669723)) (q (w 0x2e563a285b69727 0x14a25cbc24f0549 0x1832015c0290056 0xf744724b998ba6) (w 0x27fe1b689fe9737 0xfd43e0838507b1 0x2e7629f852287eb 0x2e7e123832305f9))) (q (q (w 0x2e8626d84b30275 0x15a25d1c38506e1 0x2ea5d2c5650772 0x5e43c64ba783d6) (w 0x2a5c4994ba990aa 0x47c3eb4bab8be6 0x12b42644bad9096 0x2ec62c08564975f)) (q (w 0x66c01582250109 0x85c2b4831100b6 0x2ec451185650426 0x1d0c144880103ca) (w 0x13f42e480c90c3e 0x17cc2e38bab0c36 0x24964928ba8810b 0x24ca5d4c64b1165))))) (q (q (q (q (w 0x2162f9808506ae 0x12e25d5c63d0b29 0x2ece26a84db028e 0x280e18f8a030c69) (w 0x224c00580070ddd 0x1c0cc8222976b 0x2c00381970016 0x2c00387e8976f)) (q (w 0x14c56f4bb9908a 0x77456fc2250446 0x77418881dd16f2 0x2ee60068bb89777) (w 0xc445dec1e90331 0x2f065bc8ade977f 0xc425dbc00d176d 0x343f64bc19782))) (q (q (w 0x7740f480071787 0x2c5e14bc590b2 0xb125e1c859000e 0x27425e3c1b701f2) (w 0x16942d483bf877e 0x25762e9895c9793 0xc3a30bc6170c1d 0xbba5e5c315041a)) (q (w 0x14a25e6c289055a 0x13a42944bcf8bfa 0x2f4e274852297a3 0x14a25eac2910619) (w 0x10d420e4bd786c6 0x8a40f089de97b3 0x7744fd831097b7 0x2f561448bd497bb)))) (q (q (q (w 0x2f7e24f84a10fb9 0x16a25f0c1b70451 0xa241624be3880a 0x210425087c697cb) (w 0x2fa624f883a97cf 0x2fae3cd85d30f2d 0x20c2471c8e30fbd 0x10fc0884bed89c2)) (q (w 0x7ac2b4443f8232 0x2d962fc8b6497df 0xa6a546c5d11519 0xd5c25c40cd819a) (w 0x2f7c4e34bf186aa 0x28ce5f88a32938f 0x172c0f585f90889 0x2dc40638b790b9a))) (q (q (w 0x2fd60dd822697e7 0x101c1b04bf78056 0xb41134bf98802 0x2ff65c38bfb804e) (w 0x2ffe31b82c3057e 0x151a5d8c1e11761 0x151e30e861f071a 0x17b421e83570ebd)) (q (w 0xeac4c4475f8a8e 0x165410081cb04fe 0x18f42cb862f0c5a 0x298402c830e9313) (w 0x88a600c28f0532 0x165a601c20f0426 0x144c1114c058a5a 0x302620284d4980f)))))))) (q (q (q (q (q (q (q (w 0x1a12204c40906c1 0x27a2342c63d0ada 0x1fc1eb49e988d6 0x2152605c4bb07f6) (w 0x1bb24adca3712b6 0x2a1a47ec4e111fa 0x11ac3d34a37882a 0x11ac3d24c0d909e)) (q (w 0xe2c2a54c0f9072 0x69c10b89b89823 0x118c23587ac9827 0x1eec2328880982b) (w 0x77c1144c17982a 0x306e14782be9833 0x307643d84650f69 0x307e3dc846510fd))) (q (q (w 0x9ca610c0550445 0x308e16182bf0182 0x30962fb846310c5 0x2532610cc21044d) (w 0x16e2613c35514b6 0x16f620a87df0b7a 0x230a1fac35507e9 0x2d3a461c3550742)) (q (w 0x121c30d4b4f82d2 0xd64280835f09fa 0xc440f48b8686bf 0x1a8c3744c29861e) (w 0x1ba60f58a608d47 0xbac615c0d50235 0x13ec3b54c2d9666 0x13b627d84ec8ed7)))) (q (q (q (w 0x2a82290c5f50a41 0x190459f4aa18bee 0x283631e8a0c967f 0x1b0a400c00d1001) (w 0x18f450446c38c76 0x30be0f08af49413 0x2ce238dc4fb0e35 0x5a45514b3986b2)) (q (w 0x254631d89509547 0x2a124d9c9b314e9 0x119437e4a7589f2 0x26b61a589ac8dfb) (w 0x24022a3c9bd0a8d 0x6a461649018c86 0x291e31d8a46950b 0x2bc24e7c641139d))) (q (q (w 0x13d440d4af189ee 0x269e32089a69037 0x26623b8c4f70ee1 0x19142a7499989ea) (w 0x1ff631d87fc8a9f 0x297246fc64711bd 0x1407f4a5d8c8e 0x192453840fd81fa)) (q (w 0x9b61368bf281ff 0x2e0a4d5c6411355 0x19045024a71834e 0x280e3208a02940b) (w 0x1d632a866d00e9 0x172232ac8451771 0x2caa2f8c7110be2 0xcb44e7466d836e))))) (q (q (q (q (w 0x2e0e270850a939f 0x146601885190385 0x1745dcc20f03e9 0x30845dc4bf38abe) (w 0xd544e84bb98446 0x13f427f85a4985b 0x30b661685489863 0x30ce2fb81b90a8d)) (q (w 0x9ac5e181df0341 0x230c1b84c3584be 0x17dc61982c2986f 0xd8c1c989909873) (w 0x2c1c2a5499187ae 0xd8c3ad45238a46 0x14b445c475b8a56 0x1a640d94b07914a))) (q (q (w 0x14ee588853a8367 0xb0234cc0830ca1 0x2c462fb861d051e 0x16225c5c5fd1715) (w 0x22d22c4c565174a 0x2e3261dc8a10a5a 0x3438c4b8d801a 0x30f644b80070016)) (q (w 0x30fe001839f0701 0x2f02620c7df10fd 0x2fc09b4c4383d6 0x311e0f08222988b) (w 0xc3a036c3c500d9 0x174c44d43c5817e 0x2ed2624c8971126 0x3438c895f0ba6)))) (q (q (q (w 0x312e62480070016 0x672626c1eb0ac9 0x13ec003800b001a 0x17f40dc8522989f) (w 0x314e12d880098a3 0x22ba62ac00d032d 0x1f6262bc8b30ba6 0x7ec0ec4c59894e)) (q (w 0xc4402d813698b7 0x3943ef4c5d96f2 0x12ec2698b6298bf 0x3186296860c89a7) (w 0x8a2631c5fb0b95 0xb41604c6580f6 0x88a633c269164e 0x122426a4c6983ba))) (q (q (w 0xe2c1c4862098d7 0x31b61b683d48713 0x17b6134825b0bd9 0xc3418a805313f5) (w 0x31c61088c2098df 0xb04639c0bf0629 0x99c1864c7584ce 0x31e62b5859698ef)) (q (w 0x165a63dc2110445 0x84c2b24c7d8e76 0x1a2c0d94c7f8b12 0x30b66168bc88367) (w 0x32062fe81b9057d 0x299631d8a650d85 0x2a362498a8d0c61 0x244447587030ece)))))) (q (q (q (q (q (w 0x13244a186c29907 0x32161fc85a88d87 0x2bc440d84670c15 0x93c1534c878c76) (w 0x322e5ea8c4e9913 0x1e82646c2e7189d 0x1c3d8800b001a 0x245449047a18f62)) (q (w 0x32460ee8b78991f 0x324e00680070331 0x1fc25b0c52b16c1 0x3256005800d000e) (w 0x5640a9804d00d5 0x326632288f2992f 0x1e9264dc1210f8d 0x325264ec0f301ca))) (q (q (w 0x1c3634c9590ee 0x327e443800b001a 0x16a25dac00d1769 0x3cc4124ca187fa) (w 0x329631e86ec9947 0x2d3a653c0f30551 0x17445154ca9823e 0x283c306892f0a16)) (q (w 0x31e2515c8dd0cc2 0x31ec6454c798456 0xb3c0b9834298f7 0x71c141819e9957) (w 0xf140cb4cad89f2 0xb0401682991802 0xa3c31b8295057e 0x10f621e84ea878b)))) (q (q (q (w 0x54c0a78067096d 0x13ae37c8c40896f 0x186a5c8c4151721 0x296a620c50109fa) (w 0x5cc3d94caf896a 0x32ce1688a6c9963 0xbca631c26918c5 0x6e46014cb5834a)) (q (w 0x32e625486dc996f 0x2c924fbc32913ed 0x1a943a94b2587be 0x12ac25486de9977) (w 0xa0c65d85de997b 0x32e62558cb8997f 0x308a660c0f90585 0x6ec5644cc38b5a))) (q (q (w 0x3316130830e9593 0x31ba4f8c9f10aa9 0x18c0a74c6f83d2 0x239603788e4998f) (w 0x332632b86970369 0x26d2665c1ed0449 0x1cc42aa4ccd80ee 0x334624f84ca999f)) (q (w 0x2bc2669c0810449 0x277a66ac46d08e2 0x4a43274cd78106 0x336e29f8a5899b3) (w 0x15e266ec4830c3d 0x59c0a945798d1a 0x15b46678ca48d1b 0x338620585a699bf))))) (q (q (q (q (w 0x2672262c4c50c69 0xe6c2b34ce382f6 0xfec26d4ce58afe 0x295652a8ce78976) (w 0x12cc5fc4ce98976 0x1072675c4db09ae 0x1252676c5cf0e22 0x15a22a8c6330aa2)) (q (w 0x263c5464cef83da 0x1bc1134a8d92f6 0x1bc0d6822099e3 0x18f41f38cd08443) (w 0x61c241811499a3 0x33d6077864e99e7 0xd121f6c3ed14b5 0xdec36b4cf78456))) (q (q (w 0xfc21880a9002a 0x13242658631075e 0x50c0a0816102be 0x19ec33289470ece) (w 0x12b417f86c10d76 0x2a631f8327023e 0x18fc096849f0d65 0x10c63238cb2875f)) (q (w 0x70a0ebc1d70601 0x60c26b46b38052 0x109e21385e29967 0xa6a2f1c6970cad) (w 0x714664469781aa 0x33e659986209993 0x2f8a67dc11f05fd 0x2fe426e4be38a8a)))) (q (q (q (w 0x2c6c23c84d699fb 0x136423d8bf899ff 0x190c6304bf989ae 0x143c1bc853c9a03) (w 0xf0c1b0453d8a16 0x3362681c5a71382 0x341632b8cd9824a 0x251267ac0eb19e9)) (q (w 0x255453349458976 0x342650c84da9a0f 0x136426d84b51431 0x16d421385b89a17) (w 0x34363a984e3084f 0x67c27185d50b69 0x3241374d0f8e3a 0x3446022849684df))) (q (q (w 0x292a686c71f1a19 0x10ec6814a4b8816 0x338e3268ce29a07 0x2b2a689c1e10acd) (w 0x84c2b34acb8bee 0x16145984d158416 0x10222c2c5a70b52 0x1cd2201c5850806)) (q (w 0x102618082fd0166 0x2ff239ac0650145 0x6e45c582bf1842 0x151c147875e9663) (w 0x234c48e82fe97fb 0xd14364867f0d76 0x30845ff4d17825a 0x346627085b897ff))))))) (q (q (q (q (q (q (w 0x1cfa5a8cc2116a1 0x6b42864d1b871a 0x184421585e09a3b 0x2bec2be4d1f8c1a) (w 0xea61d4857c95f7 0x15622bec39307a9 0x1384690c7130e5e 0xa2c14882be9a47)) (q (w 0x14b43fb8c049a4b 0x23942ab47f78c8e 0x349e2008a1891cb 0x1f725fcc18717f1) (w 0x2192694c7d90ba6 0xb443e24d2b8e52 0x9664e182589a5b 0x29ea4e1c49f1171))) (q (q (w 0x16da697c333066a 0x6dc5ff45b7882a 0x2c660f48b1897ff 0xb12486c6371219) (w 0x34003800b032e 0x89a698c63718a6 0xd3422b4d338106 0x89c05d4d358692)) (q (w 0x8ac03781ad1a6f 0x64c05982589a73 0x2fd60418bf484b3 0xd1a69dc36307a9) (w 0x34fe1668d3d8462 0x2ada6a0c0f312e1 0xb2432b4d4387ee 0x31960f58c649a8b)))) (q (q (q (w 0x1baa6a3c0830451 0x30040054d4980de 0x352e20a8ad69803 0x1ea21d9c1210765) (w 0xe342434d4d88ca 0x187c30e843b090f 0x2ace24f8ab29a9f 0x7746a8c2390449)) (q (w 0x355603b82249aa7 0x324a0f7c63703dd 0x112c2494c938016 0x2c09b4d578e06) (w 0x25a43ef4d59801a 0x35761728d309ab7 0x29244888d5714f9 0x18dc6ae82c09aaf))) (q (q (w 0xece25083b29abb 0x29f437c848b08a5 0x2ed26afc9111492 0xb443c44bb59126) (w 0x65c15f4d618f32 0x3596003800b1ac7 0x22ca6b3c49f0f35 0x4da6b4c7d7065a)) (q (w 0x4843eb4d6b80a6 0x1cce19987329adb 0x35666498d590629 0x355a6aecc531ab9) (w 0x1ae41704d6f825a 0x13e427a860a85c3 0xb7418d819e8d73 0x18826b8c6dd05b2))))) (q (q (q (q (w 0x49c36b4d738a7e 0x35de3328b7c9aeb 0x18b431883ad15d5 0x1cd611f873495d7) (w 0x1252399c7330c3d 0x1c4c477898f074a 0x78c1884d79893a 0xc002813683c7)) (q (w 0x35664008d589af7 0x32f20f1c33503c5 0x1409e4d7d93ee 0xff439a4d7f8006) (w 0x360e394883a9b03 0x4426c2c12d1049 0x20046b24d8781aa 0x66c6b14d658c6e))) (q (q (w 0x362606a81149ac7 0x1fc26c5c37d14e9 0x33b26c6c1350266 0x363e31b82c101ee) (w 0x1c3a2f6c5ed0c3d 0x179c30f4d91849e 0x10545264d9385d6 0x365e021865a9b2b)) (q (w 0x30f2696cd2d0fb5 0x1c226ccca7b05a2 0x366e0058007001a 0x367612784150b71) (w 0x1fec446886d11f1 0x169410b8bc891f3 0x368624f88ac9b3f 0x85619b821502a1)))) (q (q (q (w 0x171c2e480c90e85 0x17223a1c637066f 0x9be31b85c704de 0x4be09781310cb5) (w 0x2f5a098c97f05c5 0x104c36b42e3835a 0x2f5e0b787c892ff 0x125a6d1c4a10f91)) (q (w 0x1fb26d2c12b072e 0x82c6494da7826a 0x36ae08f81609b53 0x36b60b781790f05) (w 0x33b26d7c02d0225 0xa642e44db19002 0x21426d9c6370516 0x346b24db59242))) (q (q (w 0x36de0b587cc9acb 0xafc0f780f7032d 0x4da6dcc6370582 0x1ea24c3c30f130e) (w 0x357a6ddc17b02ea 0x36c26afc46501ca 0x366a6d8c00d189e 0x11d445c4d9b911e)) (q (w 0xe846364dbd8f7a 0x36fe23287bc98db 0x56a6e0cd251845 0x25a44694dc3885e) (w 0x4b44284dc58fbe 0x22e405487da9b8f 0x213c4388803112a 0x22cc52388ae8153)))))) (q (q (q (q (q (w 0x1dcc4434dc99162 0x366c61e8c531896 0x2fac3b9488784b6 0x23d63cc88f50f2a) (w 0x2fae005800718a9 0x9ca62ac52d11d9 0xf8c6e14dcb851e 0x2924480875707be)) (q (w 0x370e29688eb1932 0x1d7a520c0f71481 0x15b44a9475f937a 0x373e23287b69b9b) (w 0x1e726e8c4650f4d 0x174c4804dd388ca 0x1b610c806c9bab 0x78a10cc18f1959))) (q (q (w 0x140460041e3826a 0x2cee1ae8b3a9803 0x2c92588c2e71621 0x190c6024b258c7a) (w 0x26e661889b8980b 0x76229dc4f50a75 0x64462d41d98322 0x15e627b857898b7)) (q (w 0x2f8a656c18119d1 0x60452a4be386ae 0x2bee27b8afa94ab 0x1612126c1930499) (w 0x69c2014585834e 0x2ace31f8ab28807 0x56a5fec9bd17f9 0x192c591415b8d72)))) (q (q (q (w 0x13a42fc85c68c97 0x319e2fd8c669647 0x2d5236dc5fd0db5 0xd646134b558be6) (w 0x2cc62fe8b30984f 0x340a0f3c63d03cd 0x8fc2014ce99862 0xece0b783b2847f)) (q (w 0x21ba201c3e711e9 0x287247ac3491032 0x340e3db88b118ae 0x324a6ebc19b0629) (w 0x15b443d4dd9841e 0x263c3a28ad09bb7 0x37760728a6295a3 0x1222158c2b10619))) (q (q (w 0x2c1a244c4db0dfe 0x1f5a6efc8ed148e 0x11ec58d4de182d2 0x4fc2444b1b89ae) (w 0x15b4602413f89b6 0x4fe517813e9bc7 0x66a517c2170b11 0x118c4204de584ce)) (q (w 0x60008adc9bcf 0x2b764768ddf1875 0x34a2616cc2d1371 0x34a6319862f094e) (w 0x36b66d68db70f1d 0x30fa6dbc4631201 0x2b746e44ddf8102 0x37a6231888295bb))))) (q (q (q (q (w 0x30b26f0cde10f6d 0x12c0ec4c139826 0x359e1f38d669bd7 0xf5a054c0a91101) (w 0x159e2b38ded843a 0x1a24c4caf11311 0x36ac3ee40698782 0x118c64a43c190a2)) (q (w 0x11342844def987a 0x22c4231887c9be3 0x379e6f3884e9be7 0x1dda6fac1ad1705) (w 0x2fc614417982f2 0x37e60ee8c929bef 0x258446e840311e5 0x211c6ea884c8807))) (q (q (w 0x332a6fdc8511096 0x14b45cc4ccb80ee 0x36f446887570f72 0x2b744758475119a) (w 0x23360cc858888eb 0x217c4328dd510c1 0x174c3b948d190b6 0x1edc3de87b30f72)) (q (w 0x11d447582df0eae 0x305c46884bd182e 0x34ea23ac695097a 0x37544af4b9987ba) (w 0xc2a363c6ef0d8e 0x8ac44388cf062e 0x1dc4db8a691aa6 0x3264201875707ba)))) (q (q (q (w 0x221e0f488d111d6 0xe1c64f80d3022d 0xd8c1b889a90706 0x1fc0d68d5307b2) (w 0x283c16383dd057a 0x258456e8c990806 0x221c36380f704ce 0x23440bd84750176)) (q (w 0x22cc0bd8728870f 0x1a5423188d1070e 0x174c2c8862e870f 0x2294450831f140a) (w 0x1a9418d88ce8807 0x10bc36e86df033e 0x14b445e88bf1202 0xf7c1f186b90806))) (q (q (w 0x1d9c50782dd05b2 0x2b7464c8a490eae 0x37ec0bd88eb12c2 0x233a201c38711a2) (w 0x18bc4cc820502f6 0xb6425584a90c16 0x2b7453287570ece 0x227c43687fb11d6)) (q (w 0x22cc18f88af18ae 0x127c589447591a2 0x37ec20184748d8f 0x30fa1c3c463070e) (w 0x1a541c3440380f2 0x2a7c2228cec870f 0x369a23ac5fb04d2 0x221e0b787c90266)))))))))) (q (q (q (q (q (w 0x66223ac00908e9 0x2346188830f04ce 0x44254fc26919d9 0x347a589c0d10302) (w 0x6040a74c3f9976 0x7ac13383149977 0x2f5e0bd8bd69a3f 0x1fb26d3c17b10b5)) (q (w 0x276c0884dbd82f6 0x5ec44349db822a 0x233c6b88346910f 0x23ac364808b07ca) (w 0x35c601b809e8117 0x365e0cf80151b2d 0x1242410c3871041 0xe4c45a8dd5882a))) (q (q (w 0xf7403f83d70d2a 0x127c66888ef0f32 0x23ac38588b11172 0x20841c389110e06) (w 0xe1e1c3886302f6 0x20860c981950b71 0x3b41b286df0cba 0x10543ef881901e2)) (q (w 0x127445b88a51bf7 0x1ca447a86b90936 0x244437c803d1492 0x118c4b0874711ba) (w 0x174120447588ea 0x37f603b8aba8483 0x16e41ba85d50625 0x105422880a70d3a)))) (q (q (q (w 0x22dc452895f09c2 0x1ae424d849d1b42 0x292464c872911ea 0x1d1c46e89110df2) (w 0x105468c431392c2 0x347c0f58dd68bab 0x346423183129a33 0x2ec14e82f508ea)) (q (w 0xb7469e43138d2a 0x347e0c6815288eb 0x36d424d849d0115 0x214440388730f36) (w 0x326433288651132 0x22e48887291492 0xd541ae83b9142d 0x22a439c76f07a6))) (q (q (w 0x20641b183d900fe 0x1ca437c83dd116e 0x2ec231891111e6 0x2342045c6950626) (w 0x2c241124313902e 0x3260648ac6902f 0x37ec468c4151a21 0x126c47a88a5116e)) (q (w 0xeac35c81610e52 0x199437c87030e8e 0x258452488f30eae 0x23d608e88eb1222) (w 0x22a563c1f904ad 0x1a72045c46311ea 0x63464b48f5889e 0x16c02983809613))))) (q (q (w 0x22e34a808a80b7 0x173e06280c70b9d 0xdc264bc17b1785 0xff41ec80a5006e) (w 0x8f46dd816700fe 0x2aea688c4bd124a 0x34440454d3d80fe 0x2162045c3870176)) (q (w 0x10644bf438782f6 0xd0c48182fe92ff 0x277a481c6d10d82 0x6dc66b4d11804e) (w 0x37e66fc82289baf 0x1dfe3bf84fd16dd 0x37ee27e84ff0b45 0x35fc6bf13f9)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,657604719695413264),(13,12619041175976855355464),(21,1108012517093924999),(45,1035949970488909958),(47,71031845175179849388621963),(52,941338093692231818),(54,130302598029450),(58,19948530483311984024567814),(66,9187577560622870315190),(69,614087780911355058662230925409),(78,53199119357155448965939336),(84,74961665795207331362258976),(93,174),(94,9187586534832145113238),(100,1108001519159402643),(102,9002857885867424759829),(108,65289853400927223210492040),(122,93702598165047054264844328),(126,12215058583),(127,13577312604388663763017),(151,14942159969718018203654),(152,2434136759790973803798492227059736),(156,12483526811),(157,125359426797777),(159,74962034905765480810938520),(171,134702725243034),(173,511805950012342414503419243233543486767170),(188,1585329197751664657),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,95117554827398),(209,99515601338502),(213,194621209362531),(217,247604330274300416515931127814),(218,1324114368224616454),(223,1108012517094252679),(224,1035949974046195912),(225,126456052375686),(228,1108013067185610887),(235,11585037196439035527179),(236,30225285546889652440727562),(237,1342130966025822218),(241,102815948316811),(243,563012083009585200),(247,1004403884255756423),(248,8670987639222433071242),(249,1053937981860438154),(250,1053944578930204810),(257,212523165492200682788326650029407069528578917757329434),(260,8356662278288005276187728172826653),(266,544750745893543643508466991252),(268,1819518574713471015),(272,792729753093464079),(283,277328793864097631546246447120),(287,1121528812594897041),(288,122059750727819),(294,2028404386284037923462673126735878),(298,11289668611578937106450),(299,282280554095039643588122443794),(300,282270278373146871828672757766),(306,132506252443864),(310,9003105586046356021395),(311,73753441132048326315131060),(312,8929070911221921120426),(313,1089973376486105234),(320,1058448728716075162),(344,9113538351959217987754),(368,118479157797546218477649944),(369,1108012517093335079),(381,7505387926515887301920928452657211),(393,6936818045462168944774),(411,74357941011906631254352054),(425,15200693644017212915800),(431,1121531562515234968),(436,1468229558448218118),(448,1035949973643051142),(451,15368724513),(452,1121531561172869304),(460,1486246156249423882),(468,13429788193594314154028),(471,4612122911575667638294),(473,576514084523188246),(479,130307833077932),(480,10552375365462783164430),(482,1103504516803125429),(500,247617025176164643819313709072),(502,1026944424662933657),(504,125358554357905),(506,1085496167956553870),(507,3547423),(513,1058472371168616587),(514,1085492869623087313),(516,52174511276858908223245567086349860904),(518,1080987070167130256),(531,921139219441970303187357696050),(534,114852675792881974466011165),(536,544971292731113504),(542,136355885498585),(543,455616342022563348727372857480),(546,15705358563),(547,122059750981767),(570,96718788480624495413166097),(579,1049461873043996824),(580,74961702850853658038632600),(603,554661217604986372478236524689),(610,576493741612023834),(617,1035951623917617313),(625,194620672491619),(626,194621209395299),(627,16242262243),(629,15828396409504364429334),(630,16577749175),(631,11806479192865622130736),(652,128106460790951),(654,133056142303399),(656,136904701657289),(657,9150693078025170075814),(668,7627077366491404415415201427030088),(669,297137347494716228791800496162),(670,891425031574052344718489354278),(672,1108018014988288201),(675,9187586568372216447160),(676,136355080093896),(677,136355549880520),(679,36574286156395326617550880),(680,7708172342585058639872488351555610),(685,1107994922089635975),(691,71335294326891244839903407),(700,277331515939561726010775109666),(701,2515288693821595256373964144181282),(702,114362498007115),(705,1121530463808970968),(706,9187564032779745624237),(707,8892384613399460028624),(708,1080993118353195178),(728,940873120095320660024565923891),(731,203417436708914),(733,16309346526),(734,517967839123357718),(736,1035949974046179403),(738,70372435427354),(743,1108019114163789971),(746,1666395091227172914),(751,13724918087124272185396),(752,13724936101522781667380),(753,10884029392041627942946),(758,616568496471973982374223863987),(759,136355079839911),(760,9150693079674101596338),(777,132506923581645),(779,316949224343182217754622492704),(794,3539072),(805,4237577169922119083631047376055497164277121058),(807,14351864145614343323654),(808,999913476620140679),(809,14499438098204019736582),(810,102266662387770),(811,14315123789751604543522),(812,2312442300355490579888528234397714),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(816,3449143),(817,3481969),(818,3514655),(819,3547451),(820,38690238400125903772926012),(821,2269453),(822,609139646203506830684535799943),(823,30226207992195121533763590),(825,3449113),(826,3514649),(827,3547417),(829,3514653),(830,3547421),(831,3383583),(834,563012083009781840),(835,1103507267864068296),(836,190221686227003),(837,14499591230488700059682),(838,8117414155484147122209),(839,14794739135668052885538),(840,3187043),(841,3187015),(842,16309272759),(843,73751411801025943633633433),(844,999913478230827143),(846,576524531696156754),(847,262473513392650549699564290058),(849,2711851),(850,123616834470152191827386402),(851,3186995),(854,190223229878298),(855,3383607),(856,3039543),(857,126456052375695),(859,3547447),(860,1693423836756484184),(861,3383611),(862,3416379),(863,13688002049638943612954),(865,2596457950851484390713205973286944),(866,3350845),(867,38690238436157449973497888),(871,13208413748962376736809),(873,3547457),(874,3285347),(875,2028448957264014187361744988487686),(876,3285329),(877,1044962122311065775),(878,14942313105852063088706),(879,15052993570294320398402),(880,3285353),(882,252561531298705554139634548742),(883,3187019),(884,1103511113872875695),(885,157233854021646),(886,3473536),(887,1089951383434608754),(888,188022394601527),(889,157787636858906),(890,70374918864922),(892,3514711),(894,576514083986653209),(895,1013431976244936864),(897,3514715),(900,1080944184179867760),(902,316949224232501751111798423584),(903,576493741612089370),(904,1108019114164265138),(905,3408000),(906,702641815480746012),(908,1116972981198831736),(909,1090000867430719627),(912,1121528814205984976),(913,2941056),(915,2271889873848535090615370251567138),(916,68725987016736),(919,3416427),(920,3481963),(921,616568496471861390734070620314),(922,72845455256526777952116878),(924,75264709159093598961467572),(926,70372704010282),(927,131957033582792),(928,13208332681418425622535),(929,73753441132048326315155638),(930,3416435),(931,3449203),(936,999913479975583879),(938,68725986951200),(940,576514084792107088),(941,1040432130981437511),(942,157233854021661),(943,75264709159097997880393908),(945,14942407690241203339330),(946,16711925943),(948,8671005667917211271368),(949,16712130787),(950,1094498968359362743),(951,1053964372555694278),(952,2535600817311215543840439949131810),(953,13872496542763753201752),(954,132506252296327),(955,12987016787981636993041),(956,614054529363309102598229131288),(957,576529479028670524),(958,2809984),(959,74962293200719307437859016),(962,1414199006430904349),(963,1558296054108479517),(976,98967590469656),(977,1121523865061097655),(992,1085496168627699916),(993,116009685147786),(1007,188024206589974),(1008,69823878608786598065922194),(1010,819735405792378934),(1012,837749804301860922),(1014,80273610948672),(1016,1008886590141939808),(1019,7627097171416228316220263823319101),(1022,37783396497502685851615297),(1024,125356406628524),(1026,157234122457113),(1028,12081004668),(1030,1062978718233125003),(1034,190223229730842),(1035,52896777140706607834300448),(1036,188024206590022),(1037,2535600816102142132265419658395682),(1040,203417369329699),(1041,15089733922307694616582),(1081,74962293200719308377424070),(1091,842258351462817825),(1117,157240565096480),(1118,196819561537603),(1119,196819561537571),(1120,125359158403281),(1121,1053964372085424266),(1122,96718788228419618752167965),(1123,2629919),(1124,176473763954710),(1125,9150621011627119288416),(1126,72544220164500477556375686),(1127,576496490458251296),(1128,1558308694733742091),(1129,157234122457110),(1130,86447346525242053827764246),(1131,1058467971981254798),(1132,1058467971981500561),(1133,102816283074587),(1134,3449209),(1135,596758433233301074223644999712),(1136,123157785346075),(1137,38689869415704834083127318),(1138,109415977966300770653782031),(1139,32039338462675541940101126),(1140,38689205292379183065022486),(1141,3383424),(1142,576527279736946744),(1143,576514084792041504),(1144,8486439133692984148102),(1145,576514084523606048),(1146,4722888963654916038679),(1147,846779546028261515),(1148,594245071879327059109264850984),(1149,3481959),(1150,4722884455657577693222),(1151,3088512),(1152,544999334170386520),(1153,71118687700386891330621947790678556698),(1154,8412715216040072102030),(1155,128656485195914),(1156,1058448728514674830),(1157,8965964399367460831366),(1158,8228076619822955438215),(1159,1094478076094898346),(1160,3506304),(1161,576491542320398358),(1162,2351232),(1163,157234122645536),(1164,1288082824104468535),(1165,8855139778499468304443),(1166,1107986675684237335),(1167,886439423818548630703670313030),(1168,157234122457102),(1169,1288082824104468494),(1170,15033565217),(1171,576527279267119136),(1172,1020099166546597742856454406176),(1173,1094477525801844870),(1174,1013431975237787790),(1175,11437526296992653131814),(1176,7707932217884106356745869977944121),(1177,1108019665061036244),(1178,1612398074985767010),(1179,1085496714558021771),(1180,29319845722916825407553568),(1181,2629947),(1182,725165861937872960),(1183,1121528814205984944),(1184,38688024574640083901267982),(1185,3121505),(1186,132506252411040),(1187,3514721),(1188,2892097),(1189,93693927983656080322551830),(1190,8892344075504450085024),(1191,316950432973831394361021431840),(1192,11806479223652350337056),(1193,576529479565672540),(1194,3383643),(1195,38689205310397982976852000),(1196,2580767),(1197,1835137),(1198,38690238458685343312338973),(1199,80273610948732),(1200,3440768),(1201,1040432131049119914),(1202,1292563332980850710),(1203,3449175),(1204,2810143),(1205,396355252263272470),(1206,3383639),(1207,3088727),(1208,2066283061724913549334),(1209,100065961238662),(1210,9076838516396282732694),(1211,1117015865104736310),(1212,2892119),(1213,3416445),(1214,1117015865104793657),(1215,2332724717515814161207132285911046),(1216,14315123807345938333762),(1217,1108019114365698226),(1218,846779546229497995),(1219,846779546229506194),(1220,2329668603827925542803029412029136331589442111276283396130),(1221,1094504467595583658),(1222,2015457),(1223,3416411),(1224,67103057730440979448217626),(1225,16644055165),(1226,1121524408642306150),(1227,136354475286653),(1228,2454431560583041301546289728946210),(1229,396355252263264270),(1230,576496490458316832),(1231,1040432130981970062),(1232,85766269542459),(1233,8929061886975671803965),(1234,842269348726947979),(1235,114859759342597481028821024),(1236,13208413754460270542886),(1237,37781330205425513064038426),(1238,32040223946946570214768650),(1239,8634085096041432768608),(1240,123155772080155),(1241,9150693079674101858514),(1242,842269899086741643),(1243,102816149790859),(1244,1117025214578606256),(1245,70370891841550),(1246,136905708314808),(1247,9076640358562769608851),(1248,132505715417264),(1249,136347495702621),(1250,517962337806917646),(1251,15033663581),(1252,129206173802669),(1253,131957301846188),(1254,1053964371884097674),(1255,37783211921949165929889821),(1256,130307833036972),(1257,102816753819802),(1258,316932297315501120111107112986),(1259,9187586567272167833812),(1260,2028404384168011861222355525255174),(1261,55616491349509745386061958),(1262,13651153631026661179442),(1263,8633913992245169733770),(1264,1823994135250690054),(1265,123623216890462264228954122),(1266,132506453704913),(1267,16242229475),(1268,4722911482201734832153),(1269,67706118485021866007650355),(1270,129207784136843),(1271,96718788480624496352821280),(1272,109414243783225349371682914),(1273,1058448728581857422),(1274,13651108582383788974135),(1275,123617277192009961460531234),(1276,8892375575410322546830),(1277,103915594293390),(1278,11585073225236054728730),(1279,1085489569477017735),(1280,13355960682153647882282),(1281,562985691509047338),(1282,562985691509030944),(1283,1026944424931295389),(1284,14020088508102268911676),(1285,1094477525197996179),(1286,13577366650333239574576),(1287,3449191),(1288,702630265642000443),(1289,1026942225639637192),(1290,131953543487632),(1291,74962293209726508034818248),(1292,1121521666642092236),(1293,68917073752784910748811421),(1294,13872528070710124806169),(1295,1053968764360220736),(1296,1121531561642492009),(1297,616568497505117774933978185928),(1298,4722929492201660964893),(1299,132506252296390),(1300,74357424232830200660017286),(1301,573076384584673241546671031368121154199590),(1302,1013431976446238880),(1303,8855504637700055998634),(1304,1094477526070542490),(1305,1013431975439237276),(1306,96718788228419618550841369),(1307,517964539649114134),(1308,9187573055923462799573),(1309,1094477526070509718),(1310,157232310468633),(1311,9076838516946373910663),(1312,9076626847213997465747),(1313,2842911),(1314,576527280542253112),(1315,563016481593032760),(1316,576514084792107040),(1317,8892344075504718160017),(1318,68725986967626),(1319,11806479192865420607517),(1320,13356005721448725102666),(1321,1121528813870252208),(1322,8412728729584041926801),(1323,414371851607998486),(1324,1121530463204991160),(1325,1026944424662892697),(1326,7626978365443625745080110658355225),(1327,102816485294234),(1328,134702725243050),(1329,1288061931168702486),(1330,563016481593065532),(1331,1558314197057093658),(1332,122059750596747),(1333,38689205310397982976507930),(1334,576496490189815840),(1335,3023201),(1336,9150670557827942441133),(1337,4722659249284238802973),(1338,297140974714950986839901093940),(1339,995365892903338016),(1340,576529479565672508),(1341,100067639132214),(1342,70370891874326),(1343,157788039430169),(1344,8302034751047790174353),(1345,2312442300053332916468614301057042),(1346,75263159357832243644145800),(1347,414376250661453846),(1348,78623671582742),(1349,1067467474655035534),(1350,8458373944670886132889695073828890),(1351,157239759601690),(1352,9113741038131101425834),(1353,70374650331158),(1354,145657470096019569166547312004427082432546),(1355,1108019114164297941),(1356,70372703862806),(1357,396355253806825498),(1358,61057026490673648194666635),(1359,9076892583231915221138),(1360,1121529911972389045),(1361,19193372697),(1362,9187586568370404130969),(1363,16712098014),(1364,576493191252230170),(1365,792729752825897095),(1366,70374650331191),(1367,70370891874329),(1368,9187586568370605449369),(1369,68727262158908),(1370,544998783004655641),(1371,157233854021658),(1372,940939013525417482116043071517),(1373,1085463728873414798),(1374,1058449279075868826),(1375,13208413754460270772294),(1376,2515308503280075497729613917339700),(1377,16711999710),(1378,157786093273114),(1379,2312442299146564760276648040136722),(1380,1108012517094187143),(1381,1121529913046130869),(1382,170428060852274),(1383,132505111232621),(1384,1032480683002443316612723081298),(1385,8486502187386504020107),(1386,70730646949643193291464904),(1387,190223900885021),(1388,123709823844512),(1389,70376462450714),(1390,614091408353108355086780399672),(1391,792729753094414482),(1392,235851150409750),(1393,15503966391),(1394,188022394601497),(1395,1666466560019808338),(1396,544980636566429710),(1397,4237315833064222388369022851401518292576829506),(1398,534850550051355962556565028998),(1399,157231907807249),(1400,2535581007851665260734022372622370),(1401,74660061741312600339505294),(1402,1085463729074946190),(1403,103366643630131),(1404,103366642786331),(1405,307042983687456028022492430370),(1406,190221015138363),(1407,203417436708962),(1408,999910181239644299),(1409,14564352146),(1410,74962366992199753001500882),(1411,1117019159747502185),(1412,4543804506497413293108400376414352),(1413,1013431976714305681),(1414,62871706699349633019265160),(1415,1630361895557636173),(1416,1121523862846480534),(1417,55616380669045303061651592),(1418,136355885252797),(1419,8929066404872709161106),(1420,846779546028187787),(1421,72846193360510996045889689),(1422,8486322025257252274310),(1423,96718677800186443045756969),(1424,940873120095347681622732800057),(1425,1099011915513651410),(1426,13577366650333038387277),(1427,1094477526137757862),(1428,2434178864865468816020628893401122),(1429,74357866968201516813566098),(1430,1121531563520761913),(1431,1026942225639629000),(1432,1040432681274704047),(1433,1121521666105114777),(1434,75264709159093599699968216),(1435,75264561580636860640370904),(1436,9187586567272771813577),(1437,8892389116998885998797),(1438,96718788498638895130804256),(1439,11806479192865622065184),(1440,9076640358011872919699),(1441,1121529912375042229),(1442,842273747780214938),(1443,97318457401488),(1444,896312544523829383),(1445,8966176069101918019757),(1446,124807925784691),(1447,1288059731944095769),(1448,8633913992795529773222),(1449,1094478076094898330),(1450,1121529911972421813),(1451,75264524660127665212891353),(1452,1121530463943196888),(1453,1085463728604979342),(1454,842270998732841130),(1455,4237315833064303522959802078134545244209348674),(1456,1121531559494459497),(1457,1035949974650224842),(1458,614092919658015431038170742962),(1459,13208386729564038815814),(1460,1112512817783898257),(1461,69521204522110359302250644),(1462,9187586567821520969938),(1463,1085496168627699915),(1464,1094478076094660755),(1465,28723388481),(1466,1112517215025447111),(1467,8117414157133615882380),(1468,103366643761299),(1469,614091105752709613889171071176),(1470,157232310493198),(1471,96218677100583),(1472,11806767457876792705056),(1473,13208386729564038815782),(1474,109416051325434550532440138),(1475,98416425255046),(1476,114852675792886373519163437),(1477,1040432681274695830),(1478,68915413334124900717248646),(1479,131957301944492),(1480,1666395641519497271),(1481,129204025663563),(1482,1878064824006098994),(1483,11437499272096421175334),(1484,111060204527687),(1485,122055320805451),(1486,9187586566722344992934),(1487,11585118260682304167978),(1488,68917073752787660064424093),(1489,128108541304966),(1490,129207784546474),(1491,15772115115),(1492,131950053392449),(1493,13577366650333306880080),(1494,1080966175620202523),(1495,106390195055573522660458525),(1496,1085496717980590253),(1497,68010268680585699823026331),(1498,133052987965554),(1499,1026919682899566764),(1500,8744810635517526139046),(1501,846779546095444141),(1502,842269349062525062),(1503,6936818041062713081990),(1504,846779546095444138),(1505,12081004608),(1506,842272098110234688),(1507,9076622340865188372615),(1508,1085496168627437740),(1509,102816283992218),(1510,136351858450599),(1511,1040455772025577638),(1512,9076892588182670459046),(1513,9076892588182737838246),(1514,102816753819818),(1515,10469777441),(1516,14832787602),(1517,6862977020473640075402),(1518,842269349196808334),(1519,10469777501),(1520,824254950485901447),(1521,9187564041576979701936),(1522,9076631350813624942742),(1523,1008908581582118970),(1524,100062068449334),(1525,125356406571175),(1526,8486321992267675230262),(1527,1058470170803527855),(1528,14832705692),(1529,130305752514731),(1530,127005405601927),(1531,9076838540035648512135),(1532,8412728729588269785233),(1533,96768768532615),(1534,75264709159097997880393907),(1535,8228076619823022727303),(1536,134702725169291),(1537,130303873360038),(1538,13577348635934797389872),(1539,8597223194668955984042),(1540,72846193360510996046348500),(1541,123708615549073),(1542,1116994972370542650),(1543,1116992773347287094),(1544,136355549880529),(1545,9150670556728430928048),(1546,123155503849561),(1547,136354475475033),(1548,788225053686874251),(1549,9076901567341157327014),(1550,1053965468308422745),(1551,1089994265327452249),(1552,96768768655499),(1553,74357866968202067710476454),(1554,1112489719784742976),(1555,8892344075503443116185),(1556,6936818041062713122950),(1557,65288783476248604570755208),(1558,9150670556728430821548),(1559,1085496714558021774),(1560,16175112368),(1561,75264635363083714307678375),(1562,73448995856160252102754368),(1563,70730646949638241327857798),(1564,75264635363083714307678358),(1565,9150675058121249792105),(1566,136351522848888),(1567,34346715893769085416363877286143451656974466687010),(1568,136905708314840),(1569,1058449279075877039),(1570,85772310077578),(1571,1058442681200779430),(1572,136355684065397),(1573,1117025760575848565),(1574,1062978719843836079),(1575,15235186860),(1576,9150666051479267631279),(1577,1026923531660058796),(1578,4722911480553876947000),(1579,1090003059340124272),(1580,1089956880120168541),(1581,30225396254380090508771338),(1582,914334090999971996),(1583,188024206589977),(1584,113643749955257346237980728),(1585,1099011913835569335),(1586,8670811983992216232071),(1587,1094477526137757831),(1588,842269899086995622),(1589,614086269754247216448298090648),(1590,70729835211835304326545543),(1591,842270998598623371),(1592,851276548451647627),(1593,842270998262898835),(1594,9076640358562769748115),(1595,846779546565165203),(1596,13577871088677286715496),(1597,68613513974664914764382374),(1598,15200693639618629533744),(1599,1080993118353236138),(1600,1040432681274720431),(1601,609139948139566103691287560218),(1602,132506722246832),(1603,511805451490984386646572033744089213370402),(1604,11437499272096421175318),(1605,1022419932166848682),(1606,1121521114201645228),(1607,70372703862798),(1608,846779546028318867),(1609,125356406571179),(1610,123157383315552),(1611,98967590019105),(1612,544988887132012576),(1613,102265050841115),(1614,12215058455),(1615,126455918198886),(1616,132506721845393),(1617,102266795671575),(1618,28455182449),(1619,170428060852262),(1620,1288061932712206361),(1621,11806492703664571342873),(1622,1026944420635943057),(1623,8412728729038312677529),(1624,1035911484024561697),(1625,8302034753247350333593),(1626,136351858401432),(1627,1067480117562171565),(1628,122408351372412926619615298),(1629,56825306493165181198278796),(1630,123315045737123898500644930),(1631,19940793260981850140194676532354359330),(1632,9076626847212990832775),(1633,74355800923858063028699251),(1634,846779546430816403),(1635,56825417187140972093513867),(1636,252569993078390026048196853766),(1637,1058442681200550027),(1638,842269899086766219),(1639,1914089222441812010),(1640,12987070839973862440977),(1641,96768768688267),(1642,20771641885508748052392930660361502754),(1643,8633913992245169700999),(1644,14351864159359312551942),(1645,1121530463808970936),(1646,9187586568371209437337),(1647,563012083009732650),(1648,1085497267669303441),(1649,53330676514872),(1650,132506923409578),(1651,123709554950289),(1652,1085489020795486384),(1653,68917073752784907527233681),(1654,1108019114163978386),(1655,1058470170803429515),(1656,96768768655375),(1657,75263934134590289566924945),(1658,14351864157160289263626),(1659,11806713414681264357408),(1660,75264709114055402792091801),(1661,1414163272303001629),(1662,68917073743777711762178193),(1663,75264524628598619127906464),(1664,13872496542763753201720),(1665,931005871872727152890439663672),(1666,2028404386283927211470834052063238),(1667,1860055372090916890),(1668,75264044999740253590356128),(1669,75264044999740253589995677),(1670,8276139231400080858977336694308914),(1671,549957784193497929607120731413282958934050),(1672,70729023424472431063023751),(1673,1062978718233125037),(1674,129206173704365),(1675,4989928379745846850851306169827360),(1676,71031291808897980798419078),(1677,131957033582809),(1678,1612380482799722566),(1679,554663635456612089288302166160),(1680,576519582752784426),(1681,4722884455657577725994),(1682,1107989424464371878),(1683,9187505493132019638417),(1684,940907575624936374465685454908),(1685,53332220051488),(1686,9150404801458388541468),(1687,851283146125320246),(1688,68916999808164485131501718),(1689,96768768655495),(1690,22951780374),(1691,11812520078),(1692,3288653839),(1693,114362766442567),(1694,132502896590993),(1695,96718788228417418722279441),(1696,252231819058216986),(1697,238047958663194),(1698,960671696029278924051612762146),(1699,96218677297287),(1700,157239759790112),(1701,190223901155357),(1702,83569393999936),(1703,75264709168096400438132888),(1704,788225053955334286),(1705,842269349196734606),(1706,792729753094332555),(1707,576514084791648282),(1708,1026923531458674844),(1709,157787636826134),(1710,68916999808164484594475158),(1711,70375253999641),(1712,9150404794861318774800),(1713,9076626847211648532614),(1714,8412719701495811309740),(1715,648580475258642513),(1716,1080949679992610877),(1717,85772310036623),(1718,131951865233435),(1719,576514084791869472),(1720,62871558931738411075223692),(1721,9187586566722344911032),(1722,2028448957264014187361745592467462),(1723,235847391879182),(1724,576514083785015322),(1725,10470252679),(1726,20771215915288153484462613428554760226),(1727,12483518599),(1728,8892109854235006476430),(1729,819708464401399840),(1730,102266795638811),(1731,55617266144289887205113992),(1732,65288783476248604570755222),(1733,2434178864865653283477311055216692),(1734,8264983604474263158880),(1735,73450582474313923336487065),(1736,4722884429816101527578),(1737,9187586567820849619097),(1738,68727195050058),(1739,16616688715104353277841031299877453839),(1740,9150404814659708788793),(1741,131953476337776),(1742,1666395090622832695),(1743,1085496168627544240),(1744,128649974784093),(1745,85768417288256),(1746,190222692925451),(1747,126450683093025),(1748,125356406612139),(1749,1288061931168702478),(1750,123155772473377),(1751,65288156192370657376403591),(1752,1108019114298212524),(1753,1094498969231794357),(1754,1288131756331106318),(1755,544999334170386529),(1756,8228076619823156764810),(1757,10201341985),(1758,657601420891791393),(1759,83571206004825),(1760,74357866981713966171349158),(1761,174245177351909006016041879820547385737248),(1762,517962339618914326),(1763,12483264539),(1764,9150675063618673508408),(1765,1103514962096447634),(1766,4722929496602325114972),(1767,1080947480969617497),(1768,837753100084912186),(1769,702645111263797276),(1770,190223229878346),(1771,8633913996643820191879),(1772,130307430187179),(1773,8634085101539662078048),(1774,1288061931168702489),(1775,1058472371168862347),(1776,1080949682677350433),(1777,111225787635561995961163824),(1778,842273747645841542),(1779,1117015865373171770),(1780,123153624801369),(1781,30225912763214154443350056),(1782,8191291228512088088747),(1783,1117015864971198553),(1784,13208337187768711716887),(1785,1117024664016519257),(1786,13208620921142909927527),(1787,6936818041062511763590),(1788,8412557569709665730702),(1789,16175112400),(1790,1085463728873414795)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2452350,get4 s2452350 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2452350 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a26ffcba70ac9 0x6844664e0198ba 0xcb450448cd833a 0x38162b685569c07) (w 0x9c2703c1e91639 0x2d942e54e098be6 0x13f4176862296cb 0x36a705c1a90a02)) (q (w 0x36e08981190526 0x3836321863b1165 0x383e31d863d1161 0x38460bb816d0f05) (w 0x290c709c12d0925 0x5ec42e4e1591a6 0x1eb270cc87b1c2f 0x1ea270dc85502e6))) (q (q (w 0x1e7270ec7c902d2 0x38c4644e1f82e6 0x179c2c14e219956 0x338c4bd8b209c47) (w 0x2dea590c7131492 0x6bc15443bd877a 0x31045114b7b85a6 0x18f4320885e9447)) (q (w 0x389e70688b89c4b 0x21f270fc16d1c3d 0x101c5404ddb9bb6 0x2a061158c30880f) (w 0x2f5c42a816d0f99 0x38ae09682fe9c53 0x219248dc91b10bd 0x264e4c988b90c8e)))) (q (q (q (w 0x219270ece1f1c39 0x389a716c7dd02da 0x7744004e0f9c1e 0x2c644854e2784c6) (w 0xc44713830e9217 0x2aae0dd8aaa9c4f 0x4d4099819915bd 0x16409981989c5f)) (q (w 0x672718c90f16a6 0x221c6c64e338266 0x4cc0cc830c9c6b 0x242e58c890b1256) (w 0x220a719c1351c65 0x78c0054e379bb6 0x38945d4886483c7 0x389626f81f09753))) (q (q (w 0xd0c11583171781 0x28ae1688a2a9c73 0xd1a71dc3950dad 0x5ec4404e399c72) (w 0x38fe0bd882a9c7b 0x59c26d840b1c21 0xaa411582209c83 0xfdc35b834702c6)) (q (w 0x9144ea42218da6 0x6e45c582c5058e 0x314c5ea82c093ab 0x9c1144d319a62) (w 0x390e13382b50336 0x23da5f0c02717c1 0x47424b4e4598e2 0x35de6bb89109c8f))))) (q (q (q (q (w 0x2182724c63f116d 0x266a725c8b70c82 0x266e1eb836300de 0x2ea726cdf90175) (w 0x19044134e4f844a 0x19043de4e519076 0x190442c4e538f52 0x8ec05d4e559136)) (q (w 0x394a2c2c5851caf 0x3cc0728e5105d2 0x2f065e080ba9cb3 0x2a9a72dc1710f19) (w 0x115a72ece4b0976 0x1acc1124e5f92d2 0x39860f086b38446 0x398e0af88d31935))) (q (q (w 0x1b7a700c1eb1c01 0x187a237c46f08e6 0x582239c2e71836 0x33a426d4e65918e) (w 0x132c1d885989ccf 0x39a61ef870b0e76 0x1f62510ca210b2d 0x1e5a735c8b7065a)) (q (w 0x306c66d4e6d846a 0x2407d4c1b85ce 0x84c5294e6f8006 0x2ac0af47218e42) (w 0x1d62055c0df020e 0x21823acc64508c6 0x25c0ac4e7182f6 0x39d648a81649ce7)))) (q (q (q (w 0x192a73bc66502c9 0x18d447586d30ece 0x2182325c641063e 0x1f6273cc79702ee) (w 0x21fc449816d14aa 0x39e673c88611ce2 0x218473c81730f71 0x39ee1728bb49cf3)) (q (w 0x44a73eca5b09b9 0x80432f4e7f8302 0x3a0e0db89089d03 0x114a742c2951bf1) (w 0x1dc6a9496d92da 0x351c040819a9d0f 0x3a2e1338c729d13 0x31d2746c1710f51))) (q (q (w 0x1d944314c758c6e 0x3a4604588629d1f 0xb040db8267032d 0x174c4324e938586) (w 0x3a5e0f58b1c9d2b 0xb0274cc1b9179d 0x380274dc63705ca 0x397c0b24e9d9632)) (q (w 0xaac17184569d3f 0xb8e31b866112ce 0x3502750cabd0175 0x1be440c4ea3849e) (w 0x3a9e11180ba9d4b 0x22aa35fc6bf1721 0x290c24b4ea989c2 0x3946ad8a3c9487)))))) (q (q (q (q (q (w 0x116424187bd02e6 0x3ab625d895a9d57 0x24d24cdc99b144d 0x1bc37b890511f6) (w 0x26544e287df09c2 0xe6c4568b6f0a56 0x342c0b380e51336 0x116472e858b1d5a)) (q (w 0xffc2418e5308f2 0x2ea472a89931432 0x484755490592b6 0x264c48287dd1cba) (w 0x1da2482c86512b6 0x2d5c29f847f08f2 0x256c4c98e551752 0x14fc5b3885a9337))) (q (q (w 0xf645b783630a56 0x59c4e2806f07ae 0x23ec55187c91a16 0x1f7c37d86f707ee) (w 0x116472e8ead01ca 0x28641ff84831ca6 0x256c5d48e551326 0x2414320899b10ba)) (q (w 0x24c10e8b4687ff 0x352237bc3d70ad2 0xfdc2fb8e5102ce 0x1bdc1c984910e0a) (w 0x2cd420a84991d5a 0x2cdc4f38c850b0e 0x39742d68e5504ca 0xffc4a283f91326)))) (q (q (q (w 0x28da482c95b1752 0x24141ec836301e6 0x17dc72886f70726 0x3ab46428b350b0e) (w 0x279c24c83f9128a 0xffc72a8265166e 0x264c5d48e5d0b5a 0x39451b46f792b6)) (q (w 0x61c1ec8e5306c6 0x251472e8ead0126 0x9944c9849907f2 0x24e1ff8ba912b6) (w 0x25140c48e5916d5 0xedc1b084431436 0xe4c24c8363146e 0xfe437b85450382))) (q (q (w 0x39541328b371d5a 0xffc4ad8e5d0b5a 0x3942482cba91326 0x1bc4cdc6eb0eca) (w 0x59c049890507b2 0x124438283f7128a 0x3ab41fc81c10726 0x105424c85ad166e)) (q (w 0x264c37b85451cba 0x2ea44ad82651caa 0x3ab44cd409387fe 0x25140b3806f1326) (w 0x266e1ff8ba912b6 0x2e8c48280250141 0x169c036899b07b2 0x124438283f70126))))) (q (q (q (q (w 0x7041c98ad3082a 0x2cdc37b85451436 0x3ab41fc82650932 0x2ea472e85ad1caa) (w 0x1b61ff895b1326 0x2e32049c5f71561 0x30bc050c00b000e 0x1bde11d89f887ff)) (q (w 0x9041d08ded03e5 0xbac64941f38416 0x241635980ba8483 0x188a4adc24f1095) (w 0x2b7c05d499385d6 0x271611480ba9337 0x1dba4fcc23d0175 0x27e42d34a37870a))) (q (q (w 0x172c2768b649563 0x7fc18045cd8b9a 0x242405d41ff840e 0x4b4521892095a7) (w 0x1b44dd4a43882a 0x2d1e2ce8904966f 0x29b25abc11d14f9 0x27ec05d4b65858e)) (q (w 0x23bc4d88a7c96cf 0x2e3611d8bba96d7 0x16d45d4c74712c1 0x37b65ea861e985f) (w 0x38e2710c1731c41 0x7846494e5183d6 0x39561b285089ca7 0x2b9272cc06f02c9)))) (q (q (q (w 0xc5c4674ae588d6 0x3ab65f8803a9d57 0xe9c1cc86a303b5 0x384c24b81fb0096) (w 0x199c381830305fe 0x4b42dc874b0e92 0x1d2e0368aa88d47 0x263c757c06d0e25)) (q (w 0x16e43a28eae9d63 0x3ad60b889ba9d67 0x3542546c4a71519 0x5cc51e4d5183c2) (w 0xfdc1a188db1d6f 0x115a46dc1730da6 0x77405d4eb98df2 0x3af62e78cec9d77))) (q (q (w 0x10545cacb950e25 0xa6414585ca9d7f 0xff42d34ec18c6e 0x301e2d08c069d87) (w 0x29603d80350149 0x2c6e6138a071635 0x29e2613c49f0991 0x155253cc56d0c7a)) (q (w 0xaa26f5ca511bd6 0x3af41874ec59a72 0x310a75ec2631b66 0x142a763c2170426) (w 0xf9c26547238e46 0x101e24084069d93 0xaa413c80af0cb1 0x1b4c35b8343054a))))))) (q (q (q (q (q (q (w 0x29b431a8233045e 0x3b3613c86589d97 0x16a2767c1bb1a8d 0x1c9a1e3c5ef078e) (w 0x60c58d45ef839e 0x2c6e14f853c8e4f 0x1112768c91502c1 0x2eda769c30d03d6)) (q (w 0x2e4276ac3350666 0x3cc3788c890c0e 0x1d1c4b387050d6e 0x28da380c4150e02) (w 0x2b5251bc63706aa 0x2b5631b81c1076e 0x1b5a5c8c3b707a5 0x1a240588423008a))) (q (q (w 0x543818d790f0e 0x29f4488866502c2 0x23bc524837b023e 0x1a2655f885a8163) (w 0x276236bcd470175 0xc04021801503aa 0x24443328a7d02c2 0x1b7a3c3c7130d7a)) (q (w 0x297276bc45b08c2 0x233a52ec6c90eae 0xa144ec4ed9846a 0x41c0e680130402) (w 0x58c08483470156 0x73618f877a8157 0x2cba3bdc5d312a5 0xe0e1eb83d90706)))) (q (q (q (w 0x24400f810d0071 0x136c310839107b2 0x17d423f854306d6 0x17f44ba401f8976) (w 0x4360b688c48073 0x10541c8c4e10d39 0x32c207869c8a87 0x7a4453870909c2)) (q (w 0x32e44f83150502 0x138447e88f514f9 0x4741838589114e 0x22bc62b816d0196) (w 0x17dc2fd84ed1162 0xb043eb806d10be 0x366c1488333052e 0x6dc0d6888f18a6))) (q (q (w 0x35da065c1b9113e 0x5b403689fb00de 0x32c19a87d710be 0x13b60b687d68197) (w 0x231606581b70625 0x129c56d8bfd1c1d 0xab438481350fae 0x47445980c5056e)) (q (w 0x6e445781b7118a 0x1c2215bc0cb121e 0xada47ac133026a 0x32c0ee830d03ba) (w 0x22c462b89ce856f 0xb9c6f0885f04da 0x22cc16382e5052a 0x2b6c45749758fae))))) (q (q (q (q (w 0x3a4c2fb85fb1c1e 0x261438484a712ea 0x223c15b8c531b36 0x1f5c08e80cb1166) (w 0x32e0db88c511ea 0x1b442f81771d55 0x14c11587950626 0x32c114822300ee)) (q (w 0x366a15bc1e90006 0x231614882230422 0xac615e82b10589 0x96c06580831bf1) (w 0xadc1338709111e 0x25d60ee8c52856f 0xac2015c02b133d 0x32c15b82bd118a))) (q (q (w 0x26161728d9a8563 0x26143db846b1b91 0x17dc45882b103ba 0xadc15e82c5058e) (w 0xd0a065c0cb1476 0x199436480ab8156 0x23ac53e80410cea 0x21b40b989bb1222)) (q (w 0x217c036888d0ff6 0x90a15bc46b0563 0x19d6610822900ee 0x22c2436c1731375) (w 0x32c16380dd056e 0x366a15bc9850f6e 0xc3215bc2b705ce 0xabc15b81dd118a)))) (q (q (q (w 0x1c2215bc0cb0566 0x32c1148be100a6 0x5b44648344918b 0x2b7c1158e0f10be) (w 0x23d43eb811d062e 0x37418a88c5036e 0x2502462c0cb1d16 0x1e54036885f02ee)) (q (w 0x390c03780770456 0x231415a82290446 0x231606580dd062e 0xad411480531c85) (w 0x32c462830d0622 0x1e5452a87d6918b 0x5dc0b687b710fa 0x8ac467817302f6))) (q (q (w 0x223c31c82bb044e 0x23ac3ab8d028577 0xadc6dc87b705be 0x217c03683051162) (w 0xc5c15d88c503d2 0xaee065885f00da 0x6e43e184450ed9 0xc160f481eb164e)) (q (w 0x231406582b70576 0x1b4436885e8577 0x9c38480f70f6e 0x7a406e82bb00de) (w 0xac215dc8c50196 0x1edc235885f05be 0x1c24436c0f90563 0x37415c830f017e)))))) (q (q (q (q (q (w 0xaec06581e91162 0x21b45c342b9918a 0x22c406e82b9057e 0x231406582b703d2) (w 0x1c2407b82b08573 0x22c406e82b9036e 0xac646280cb03d2 0x319c1828e8b0e11)) (q (w 0x1e8a15cc2b70196 0x314c15f42bb8e72 0x223c5f0802d03ba 0xac42fb82b70196) (w 0x227c2e88542860b 0x2e1c15f81b91866 0x17dc15b80cb060a 0x229c15c88af0562))) (q (q (w 0x3a2c5f087088573 0xae2182c0cb03d6 0x30ca15cc30500da 0x31c462942998532) (w 0x17dc15f82b9111e 0xae447b82b70562 0x150e04082b8860b 0x150e2a189b50571)) (q (w 0x150c10882991b35 0xc3418282b1056e 0x32c15a82b903d2 0x105453f40cb860a) (w 0x1fc1c18ce68533 0xfec26c84bb07f6 0xb4441e42b18976 0x5b43ed42b7909e)))) (q (q (q (w 0xac405d42b990c6 0x20dc73c86ea8563 0xe0e096884a860b 0x2ea2a1cdbb10a9) (w 0xec42bc47098502 0x21b62fa8d728e73 0x17402b8b1d1025 0x204e2fd85f90006)) (q (w 0x1174233823507d1 0x232c62a8c050b2a 0xed43bf887d1bb6 0x204c1d083550746) (w 0x2154440887510ce 0x17ec475873b12fa 0x17e443c85f3132e 0x3cc64448139106))) (q (q (w 0x23d622689a8918b 0x1e1247bc24f1551 0x18f4488478592b2 0x265e2fc8bd29283) (w 0x18bc4d4c42f0bbd 0x23ac3b3831f039a 0x22d4599886c936b 0xb1c16782d10f72)) (q (w 0xc6432b49cf9126 0x27660ae8cf505fe 0x29f44898cd91a89 0x18d4333824d13b2) (w 0xe7c677424d80da 0x1ce6102873893b3 0x29fe31d8e5d1169 0x2c320edc6a103b5))))) (q (q (q (q (w 0x38c54c43b5876a 0x2c363b585648d43 0x284a5e9c0c51ad5 0xe3e0888115071e) (w 0x24608b80910229 0xf52509c09b1ce5 0x23046744bfd8abe 0xaee2fb82ba9183)) (q (w 0x1cfc1ab838d0bd9 0x96c13485f70576 0x17b611d8800871b 0x26f412d8e451001) (w 0x30ce15a82af0bee 0x2f82617c4e1185d 0x379412d8bff1b52 0x2ec15785f7137a))) (q (q (w 0x315e6dd8e1a855f 0x21fa4d7c9af10f1 0xabc3b245bd8b7a 0x2076065881c855f) (w 0x16f2638c7df10c1 0x21f22dec87f135e 0x30cc1574ce99b9e 0xe1c43b42af8176)) (q (w 0x30ce09a89c6870f 0xe32677c5f71319 0x2044cf8229055a 0x2821c6c0bb03d2) (w 0x8a457a82ad137a 0x96c2fb81e90102 0xd7a156c38d0176 0xd7e2fb89bd05d2)))) (q (q (q (w 0x3a6a1c6c6450c2d 0x97c74d428b8516 0x16de2e985b68c2f 0x26f603789151b55) (w 0x340e20a849f1c29 0x1f346ee89591c55 0x35ba4acc8410f5a 0x11f41764d45893e)) (q (w 0x8fc2f28a3919b6 0x274c64942ed834a 0x35ae0408b869473 0x342a6b9c0390175) (w 0x61425d8d9b87f6 0xb9c2f38cda9b93 0xdd41bc85949b9f 0x377607484549bb7))) (q (q (w 0x4ee09d87510ed1 0x16a3a8c00300b5 0x298a02dc059133e 0x4740a847858f0a) (w 0x383e20a8e149bc3 0x1c3a53fca7f116d 0xf6248eca7d123a 0xabc1614e1b80fe)) (q (w 0x38ae1fc8dfa855f 0x260a721c1b70175 0x28c41068a39189e 0x83614882690bf6) (w 0x21940b08a8d0d01 0x1b473283430f92 0xb041068b529307 0x2182106c2690bf6)))))))) (q (q (q (q (q (q (q (w 0x28c642e885b0baa 0x217442d8c2f10c1 0x118c2644a8d80da 0x17dc15782be96a7) (w 0x30be04180ba855f 0x1b226ecc4ff1bb1 0xfdc0b2496d92da 0x5ac3c64e5d8df6)) (q (w 0x2cea732ce110f92 0xfcc00f4b3b86b6 0x2f8e1ac8be2803f 0x29025d7c63f175d) (w 0x190459e4a4185ca 0x39ce3248ec8967b 0x309a015c5fd0055 0xe2c51b4c278c7e))) (q (q (w 0x22e322808a946f 0x11ca363c63f0d8d 0x192473444738bee 0x306e2fb8c1a8c93) (w 0xac2734c6371d79 0x191c23a42b1830e 0x3a2e7638c4c88eb 0x38224aec63b12b9)) (q (w 0x30c44604e098bee 0x161e6fd85869183 0x2cd2755cdfb142d 0xd541de4b359882) (w 0x3a460368e90877b 0x1a7a698c6371a61 0x13d42f7469f8322 0x14e029805a89eb)))) (q (q (q (w 0x373202dc1751abd 0x18ec36141758c7a 0x1b0e1a6897e8bdf 0x1c324bfc63b1a51) (w 0x1934590470d8c9a 0x2b767068adc8c9b 0xd12323c6471455 0x18040454a2b80da)) (q (w 0x2c863218c548117 0x1dea1dec35d0779 0x19040e6463b8c76 0x14e0018052839b) (w 0x2b7209dc4bb0275 0x17f44ea477b8c02 0x2b761b1845693ab 0x24fc52982ed077d))) (q (q (w 0xefe10b89d085db 0x329a1c6c4630719 0x8ac6784c559a72 0x2e261928b8899e3) (w 0x39da4dcc20f1371 0x9d44044d29825a 0x21fc4d787229abf 0x24944dd472390f2)) (q (w 0xb3c4ce4dcd80da 0x59c0a98e1c9c1b 0x4e402681589cef 0x8540a9404d827a) (w 0x1e9c16f884e8273 0x8566a980ba82a7 0x96260ccc1913bd 0x3af615582a904ee))))) (q (q (q (q (w 0x218a763c1d30d65 0xadc4124e3d9c7a 0x217c16888b0856f 0x12840584ec9906a) (w 0x3b6e09684c48163 0x249405d807b1aa5 0x188276ecbcb110e 0xb4459e4edf8a26)) (q (w 0x3b8e163899c9dc3 0x1aca772c6c91955 0x10fa2aec5a70aba 0x9b44c3443f8316) (w 0x261e13182950522 0x26843e3832d10a1 0x3a2674482289343 0x3a22773c3a51359))) (q (q (w 0x6e407b8b8703da 0x15a2774cb8b1902 0xe22b1c5631bb2 0x137c4f385b9048a) (w 0x24346b14eeb8b5a 0x3bb631b82e51482 0x20c262ccc59116d 0x1040554eef81e6)) (q (w 0x179c56580848157 0x34762958d1c9de3 0x158a6c9c5f31b25 0x3cc5314ef39de2) (w 0x114c4b48e629deb 0x19d60f6867492d3 0x11c34fc1f90d3d 0x80a77bc2ff05fa)))) (q (q (q (w 0x101c597420386f6 0x12ec6058ce717f2 0x1ec01a809c965f 0x1d9c4c785509df3) (w 0x4b447587131db6 0x27a620a89e88aa3 0x288a700ce010175 0x27bc4554a238be6)) (q (w 0x2eaa4f7c85d1066 0xa4c0894bab8ada 0x2f4c18642938232 0x37ec1214bd38622) (w 0x4b464d4edb834e 0x2b16562815e9937 0x297277dc48310d9 0x5dc3c44efd88d6))) (q (q (w 0x35ec58b4eff904e 0x1bac3e24f01800a 0x3cc41c4f0396fa 0x229c2ea889e9e0b) (w 0x2b6c57c8b949e0f 0xb7c3e44f09882a 0x28fe2fe8a3e9e17 0x301c2b24f0d85d2)) (q (w 0x282603c5a50b4e 0x2a0a145c9fb0516 0xd140fe80ad04f6 0x1b4c0a181410686) (w 0xc7426240ad8cfa 0x3c2c3ce41fd8246 0x19f62d68b3884f7 0x2a0e53e8af91225)))))) (q (q (q (q (q (w 0x11e423f85f50ed1 0xe941d6855288f3 0x7440e3850a9673 0x3c3e27485ce9e17) (w 0xcde2f983370c3d 0x211a31fc63f12a5 0x20ca788c84909c2 0x17e45e84bed97da)) (q (w 0x3c4e1728bc297a3 0x1e5278acc530589 0x330278bc85f02ee 0x1c9c7464cc185d2) (w 0x1c9a746c8590f1a 0x5cc0bb87810f22 0x1c047094e8d9d1a 0x127c3ac4f19882a))) (q (q (w 0x3c7648b883c9e37 0x1ea26d7c0351b5d 0x89c6d48eed00b6 0x215405d81b71a8e) (w 0x1f442c806d0976 0x105452688649e3f 0xfec43088550726 0x3c7c03e83db07b2)) (q (w 0x2d6c05d4f218fda 0x1f2406b8e7e9e47 0x116407281210f52 0x1c0c40c8457092e) (w 0x39fe20a89110df2 0x39fa791c07d1e45 0x218403684470726 0x309405e88629cff)))) (q (q (q (w 0x1df440c40bd88c6 0x215437e87a9017a 0xd8473f83dd07f6 0x218442c806d11ae) (w 0xc4012802f00fa 0x3a3a05ec36306da 0x138437688fb157e 0x3c8c42f80bd10ba)) (q (w 0xd8c1b7803110b6 0x1fb478f806d1e42 0x3c7c34a40bd90c2 0x1bfa05ec0bd0fda) (w 0x24d21b6c3fb030a 0x105457e46fd8a56 0xaf41728da88efb 0xc0c3d4824501f2))) (q (q (w 0x21641fb866715de 0x1e34036863503a6 0x351c0418227107a 0x20f409687ed036e) (w 0x20c74143038176 0x1fb449ac0bb11af 0x6fa577c0bd0606 0x189443241bf8bfa)) (q (w 0x42aa80b315b6 0x348c37683970e62 0x139c2d781bf10b6 0x214c036829d10c2) (w 0x217417a80110fd6 0xd6c5844c2584fa 0x10d421c89871a4a 0x2f1c4c68df9083a))))) (q (q (q (q (w 0x17ec633843598c6 0x20c42c8245184a 0x6dc6a381dd03a6 0x9a421a49878ba2) (w 0x77404185fb18ce 0x28c221ac1b71a8e 0x10d427381bf1752 0x216403685d1130e)) (q (w 0x6fc1c8885a930f 0x2174036886109ce 0x319c74284348723 0xe4221ac1b70106) (w 0x10d44308415130e 0xc0c57780bb10b2 0xbca05ec7ed017a 0xb7c590430384b6))) (q (q (w 0x261e21981128723 0x21f443d89af1709 0x6fc49a84e69613 0xe2c6364b858d2a) (w 0x22421c5c00306aa 0x2ea627c84f315fe 0x15225e3c46308a1 0xc5c287651186)) (q (w 0x16dc3cd4c25985e 0x24d461245b78f32 0x5fc24f838c984b 0x21dc44d88971892) (w 0x774121438d8f22 0x20c0db8d47044e 0x378c45447918176 0x226e45088b5116e)))) (q (q (q (w 0x13ae48888f309d5 0x24943ba83f916dd 0x111e3bf84468eeb 0x30f46f78c991929) (w 0x29b416382bd04b6 0xf741fc8c4980da 0x2e1400280bd088e 0x8ac6a381dd13fe)) (q (w 0x273401781b7044e 0x235c3ba80830006 0x1d9461287910176 0x1dd669980ba888f) (w 0x18dc1628c531cae 0x235e22384bb06be 0x2e163c0805b0f1d 0x393246bce4311ad))) (q (q (w 0x9c01682af05ce 0x111c25d835f11ae 0x3b6c2f647918f22 0x251c3bb83dd0196) (w 0x1b44888b8509d6 0x7bc12285bd04b6 0x2d9406e8c1718ce 0xb120f7c22b00da)) (q (w 0xc0f78e930606 0x7be0db82270c6e 0x28ec6ae82c70719 0x6dc0f780f9121a) (w 0x10d427341ef83ba 0x7bc0e481bf09fa 0x2ec04181b71a8e 0xc00280bd0f22))))))) (q (q (q (q (q (q (w 0x111c25d89250c6e 0xc0e27e8f1483df 0x1eea0f7c93503dd 0x1eea1c6c8b518be) (w 0xe2c2a5443582e6 0x7262fe81c88717 0xe3412d82df0f41 0x305c53682c7057e)) (q (w 0xc00280bd18ae 0x1be4113822b1aa6 0x2ec0db806d1222 0x3c521c6c1ef00fa) (w 0x12ec0f9869906ba 0x89c6328d4707f6 0x111e03e8d53036e 0x142238a9f0719))) (q (q (w 0x2d6c1c581c9088a 0x6dc0f78c6500fa 0xd74629438d8176 0xf7416381f3057a) (w 0x1b462b8c4914da 0x354c6a38005017a 0x273401782270456 0x3194001838d0c6e)) (q (w 0x7bc03e80bb036e 0x2b541ad8c6a86bb 0x230c1ae83fb03e6 0x351c001838d0c6e) (w 0x2d6c1c581c9044e 0x1f405d81b718ca 0xed40f941c983de 0xfec25d81871816)))) (q (q (q (w 0x314c17282bc83e7 0x37bc40c435d9b52 0x7cc1ae81a91126 0xd451d803306c6) (w 0x244437c81c901f2 0x351c63282271aa6 0x1f403680bb036e 0x3a4c05d41c983de)) (q (w 0x17dc00180f905d2 0x315c5b241f38392 0x89c22382af0456 0x17dc0f980bb036e) (w 0x1b40f7807d0392 0x7260018005017a 0x7245ed835f000d 0x7be04181b70006))) (q (q (w 0x271c4d0893912b1 0xafc147861c83e7 0x6dc2fb81ef05ce 0x26c04b814e86bb) (w 0x11cc0df8d1a86bf 0x90c1af83d50ac2 0x349404182271a8e 0xb9c15f828d0ab6)) (q (w 0x347a0dfc5f7036e 0x2f6c0df8b5b1a9e 0xafc146828f1a4a 0x20c0db89df1afe) (w 0xc2fb81ef05ce 0x1e146e841bf8392 0x7cc4ac8dbf1ba6 0x2f41ae81bf1342))))) (q (q (q (q (w 0x1462b82270456 0xafc12282c301ba 0x7242fb81ef05ce 0x33040418003036e) (w 0x1eda0dfc5f7036e 0x2ea0f7c3831d6e 0x1433641bf837e 0xd76013865083e7)) (q (w 0x361a0dfccef037d 0x10ec509435f85ca 0x27c1f880d70226 0x1c04e80650422) (w 0xd4714838706be 0x3e40b3892500fa 0x27e4f28872813b 0x375a1afc439130d))) (q (q (w 0x27462b438b8006 0x31c061820c813b 0x9a42fd876d19da 0xed64ec80ba871b) (w 0x381a21dc39f1019 0x88a223c0030102 0x13ae0db81dd0476 0x16f642c816d0fa1)) (q (w 0x3992328c07f0175 0x16f470e8e290562 0x1fb40b687148cdb 0x59c59780ba8d33) (w 0x38a470f8e110fa2 0x23bc2c881cc8e2b 0x111c05d476d940a 0x1e160dd85228eef)))) (q (q (q (w 0x1e461a0858f0c5d 0xb6416e86091311 0x203607c81f28c13 0x1c2c263858d0c75) (w 0x27dc3e444c791d6 0x1efc3e7858d0c5e 0x9fc740458d83a2 0x343a2ccc62f0b32)) (q (w 0x15b42bb881b04ee 0x32f465c858d0b32 0x240430581d10a6a 0x174c3e587bf0f9e) (w 0x1d9c3ab873b0952 0x190c4b0874711d6 0x11c430487c88b1b 0x23ac39d87670b1a))) (q (q (w 0x190c3e587bf0f9e 0x1f222c6c4a90ba6 0x291c3ed45999342 0x1f343ed858d08c6) (w 0x206c13c8d0e8b1b 0x190c3068c610a6e 0xcc246bc5770ba6 0x182413f859905ea)) (q (w 0x1b7c36e86c511ae 0x1d9c3a385770aea 0x2584532863b0e76 0x1f2c3df87cf11d6) (w 0xcc62e981750c86 0x11b423888eb0eae 0x16343e687db0c86 0x23ac26383528b33)))))) (q (q (q (q (q (w 0x190c3e6858d0b32 0x1a721a9c7db0ba6 0x197c38f84e30826 0x18ec13f85771036) (w 0x1f2c3df87cf14ca 0x7442e981750c86 0x2404321860f0c16 0x1f6c32188ff0ba6)) (q (w 0x166c19d87c8898f 0x190c29a837b0c1a 0x163422e83308b1b 0x23ac532873b0eae) (w 0x1f6c2e98643098e 0x1f4c25d8ae28663 0x10c431587c50fee 0x1e0c3e48235119e))) (q (q (w 0x1d5c39d8167030e 0x1b7a263c64311d6 0x14dc4fb84a3094a 0x1f3c31587fd0a6a) (w 0x206a29ac7cb0f7e 0x291c30582d90946 0x18bc25d84d708b2 0x12643e587bf0a6a)) (q (w 0x190c47587670eae 0x174c1a98331098e 0x291a198c7c90fb6 0xcc413d879d08d6) (w 0xb44566427b8fb6 0xd4e22c86f08663 0x1622263ca2f0ac9 0x23b229ac1eb1d16)))) (q (q (q (w 0xb4c5bd81af11ea 0x190c31a86b70a5a 0x13641f684d68a6f 0x20b4414878687db) (w 0x9dc0c880af0542 0x13143878a7d0462 0x190418f8a05133a 0x2fac6278b9c8b1b)) (q (w 0x190607188d28b33 0x27ca362c25f19d9 0x26e4359478380de 0x1f2e3a989b48f3b) (w 0x155450186a50b5e 0x3294398856d173e 0xc7c53c86350cce 0x1f2e35287ca91af))) (q (q (w 0x235c2d78d8b0b2d 0x198c5cf85551406 0x18d43338ca50e62 0xeac18f8a79085e) (w 0x2a522d7c56d039a 0xb341d585af06fa 0x198c27781e70b2e 0x10bc31a86d3194a)) (q (w 0x15b40e6831f14f2 0x57c0398cd889df 0x20438c45af82c6 0x6440ca855491af) (w 0x164466a854e91eb 0x8d40f3454f8b1e 0x366c685879707ba 0x39b443048ff9126))))) (q (q (q (q (w 0x28d46824935830a 0x261e0f58ece92b3 0xcb42b5816d129d 0x6743ec8c590e36) (w 0x22dc31e89871c66 0x7ac1888b7913ce 0x1c6e60f8a488c7b 0x2eba4a7c87f1c92)) (q (w 0x1cc4472498788c6 0x22d2472c6ed1376 0xcec204498988c6 0x26d673384d88813) (w 0xa1400982f904b1 0x41c08482a70082 0x19dc35b8305156e 0x3cc73c886f07ee))) (q (q (w 0x30fa009c46b106e 0x42644887ff0676 0xb74142c3ad0af5 0x4241a385970b36) (w 0x22443ff831b0632 0x310c63c8c4c8213 0x207c2968109109a 0xa9a084c3170a9a)) (q (w 0x1adc0718a7d05f2 0x39e45ab43ad8c6a 0x24080457b9c92 0x2e0418546778006) (w 0x19dc15a89b990c2 0x8ac11488eb0d92 0x39e433bccd30102 0x15ec40f81e91c92)))) (q (q (q (w 0xd14430457b81ba 0xb45c389b893e7 0x1bc11282290456 0x29f44dd86c9023a) (w 0x26e606e881f11d6 0x284e3778b8718e5 0x1e5a4dcce491371 0x307c337818100e6)) (q (w 0x29341db83bb02a2 0x23941c983a10ae2 0x12f444887ff07ae 0x26ec020806f1152) (w 0x1ca43aa837b07ba 0x392453e81210fb2 0x2fc4dc81d31cf2 0x3742bd86ef016e))) (q (q (w 0x4843ec43b79cf2 0xede1db88b68777 0xedc01780271399 0x9c48443b78af6) (w 0x2fc14048e5805a 0xedc47286ef170e 0x18e21dbc81f0af6 0x1b453e457b8a36)) (q (w 0x47406e8e791373 0x2a564db881e945f 0x29fc40f81e90ced 0xedc43f8e79145e) (w 0x2ed2509ca130cef 0x57c09087d90666 0x37473c89110cca 0x207c6148a1303ba))))))))) (q (q (q (q (q (q (q (q (w 0x19dc37780bf14fe 0x30aa33bc3b710fe 0xb3c3dc84830306 0x284e16382af106e) (w 0xb7c41b80f90f71 0x60c47f4a2f85a2 0x22d45098bb4953f 0x29b419687d9145e)) (q (w 0x8a411581dd119e 0x21fc73c881f17f6 0x9c010802d076e 0x22dc430806d0cee) (w 0x19de0168d10876f 0x33e2509c2d50551 0x2182517c63705d6 0x2cc441b4b57940a))) (q (q (w 0x267411582c705a2 0xc7c725881f140a 0x28e25b2c84d116e 0x207c449822503ba) (w 0x33241524a39823a 0x1bc4dd80ef15f2 0x140c44887ff1472 0x8ac31a86b7058e)) (q (w 0x28e413c8acc9473 0x1adc18b82010b8a 0x20dc31a899d14da 0x28e6163886100da) (w 0x13122bdc57b1761 0xc9c40f822503a6 0x22dc72587d9023e 0x8ac5ab4b81909a)))) (q (q (q (w 0x213445b8b8102ce 0x1f647258167137a 0x8ac4f949bd909a 0x2e062358ddc93e7) (w 0xfdc115878302c1 0x13123c1c635119e 0x2e167258861063e 0x17dc1604b9d916e)) (q (w 0x2e744264baf85d2 0x1ee46ae8836983f 0x29f406e80e501e6 0x224c0e98c1f03ba) (w 0x12ec43f8e49103e 0x1bbc6198e72983f 0x324445781b70f2e 0x2bd41148d5317ba))) (q (q (w 0x20dc0378d310516 0x39407981610f72 0x29f4385866501ba 0x207c44988eb1222) (w 0x307c25d887f1c92 0x21346a288b6983f 0x12ec43f8e49183e 0x116453b8150983f)) (q (w 0x3745898091011e 0x39c460f811d1c92 0x3440c084bb10fe 0x207c03d80770dde) (w 0x39c47248a88811f 0x2132048c4bb10fe 0x39c460f8a77825a 0xc3a589c4bb10fe))))) (q (q (q (q (w 0xaac1228b131daa 0x89c0d6811d1126 0x2444b08661103e 0x21fc7248e71183e) (w 0x2d1453b40918976 0x4740488837176a 0x12ec43f8e71183e 0xa346638eec8123)) (q (w 0x224c14582c1176a 0xa2e0c08637103e 0x23c14580f3106d 0x307c08e809101ba) (w 0x23e25d887f1ce2 0x2ed408e89d314ed 0x21fc7388c1f011e 0x307c1dd87970976))) (q (q (w 0x23e25d887f1ce2 0x1cc11381ad1d79 0x21bc4dd806f0082 0x2464b08661103e) (w 0x39247388c1f01e6 0x358a145c4bb10fe 0x39ec4df8bff152a 0x207c17a828b106e)) (q (w 0x307c53b808f0c6e 0x23e25d887f1ce2 0xcb442687330fb1 0x233c53682c7167e) (w 0x218447586c90c6e 0x2ed445b8463116a 0x39c460f811d08b2 0x21fc724808f0456)))) (q (q (q (w 0x127c45b408f8976 0x39c4724808f1492 0x21fa047c4bb10fe 0x22dc38d84bb093e) (w 0x12ec43f8e711c92 0x3b54426408f811e 0x224c090812d0fb2 0x39c460f8211103e)) (q (w 0xa2e04784bb10fe 0x207c0478bbb14ed 0x21fc7388c1f0516 0x281445b43bb8976) (w 0x82c4308311109a 0x23c14583bb0456 0x21fc7388c1f023a 0x1604603408f8976))) (q (q (w 0x8941e785688517 0x7ac5c2884c8777 0xe238dc81f03a6 0x1744e64a778512) (w 0x1744614b1387b6 0x18e25a2c3710702 0x26244794b85811e 0x2eee0478e791c92)) (q (w 0x26225ffc06f0609 0xa0c4ce4c078bea 0xa0e35289f714f2 0x207c7288b3d1099) (w 0xb4460fc08f1cf2 0x9dc66c8258984b 0x70c65382ab0022 0x1bc0208227035a)))))) (q (q (q (q (q (w 0x260418280f3156e 0x301c2fb8461106e 0x207c448886f0ffe 0x12ac31c808f1cf2) (w 0x244433288f30852 0x23bc45b89610cc2 0x2624724808f1cf2 0x39240478e7911e6)) (q (w 0xb346be88b6980f 0x1ffc2fb8461106e 0x29b431c889110de 0x8ac5dd8861119e) (w 0x39e447988ef180e 0x14d25ddce49011e 0x2d7c2b688a90c7a 0x224443788af0c92))) (q (q (w 0x233c18b8767103e 0x1b2445b8b3f109a 0x23c73c8e4911d6 0x19265dd84bf06f6) (w 0x3b5c0c083e10f2d 0xb3406a89f7022a 0x17dc5c68837176a 0x18043248b85129e)) (q (w 0x207c448886f0ffe 0x29b41638317097a 0xedc467832d0fb2 0x1b2445b8b3f109a) (w 0x23c73c8e4911d6 0x26245dd84bf08b2 0x23c73c88b70e52 0xf9c70d87968c93)))) (q (q (q (w 0x253e1ee808f103e 0x67c65c8b5f1491 0x1e5c11683e507c2 0x89c6ec807f04ea) (w 0x1ffc0d681c50446 0x23c73c889110de 0x22dc72488eb0ece 0x207c2d3856b0c02)) (q (w 0x2eec1ee86490456 0x1bc3b283049313 0x2624286836307b2 0x19944b08a0f011e) (w 0x294c4508e491222 0x2eec1ee85a90a56 0x207a4c4c6490456 0x11b45244a5380fe))) (q (q (w 0xf840cf8cb90dba 0x254423a822d07ca 0x22a1f2c8eb0d92 0x171259fc1b70372) (w 0xd0c426831715f2 0x20dc168892f167a 0x294c11381ad167e 0x207c11589610cc2)) (q (w 0xf943cb88eb0d92 0x192445b8989116a 0x23c73c8e491776 0x24be3ff886f1122) (w 0x1f2a4c4c07f044d 0x20dc164884d16ca 0x22a40dc8c1f0a6a 0x74c28685571142))))) (q (q (q (q (w 0x8941c981ad0a3a 0xd8c03f83d7044e 0x16442c9894f0f2e 0x22dc49788af07ce) (w 0x22443ff86490456 0x283c0478e79103e 0x1cc447586c912c2 0x2eec1ee8e490dda)) (q (w 0x89c28c83d88a3b 0x147628e88608b23 0x272a2c9c08f17fd 0x16442d4459f8b3e) (w 0x15ee2bd82228b23 0x2461081b90201 0x2b0c45a464997ea 0x253e3328916925f))) (q (q (w 0x23c56149cb9222 0x26f449a8b5694a7 0x213473c89ca96af 0x22bc52988b50c86) (w 0x190e0478ae3106e 0x2424364867f0b25 0x18e445a851b184a 0x392c45b808f1586)) (q (w 0x190c40f88610a6a 0x8446454593906e 0x6e463d8b8a9397 0x7ac04783b70b26) (w 0x164e40f86430a6a 0x164c621822b0c79 0x22bc321853510c2 0x39e445d4593903e)))) (q (q (q (w 0x17b42bd463d811e 0x18f41408a5f176a 0x218461286c90cfe 0x22d441b88b71c96) (w 0x224c0f58ac315c6 0x15ee2c9881f011e 0x8a231ec1ad194d 0x1abc33f863d17fe)) (q (w 0x22d416883430d92 0x1b473c88371586 0x207c0478861062e 0x74c0968b9c8c7b) (w 0x2b8c2bd884d0c7a 0x1a42d3463d811e 0x8ec2c0821b19c2 0x1592034c93703c2))) (q (q (w 0xc1210dc5a50a26 0x273c1a186c90cfe 0x1bc41b821b0afe 0x39e411182250372) (w 0x22dc1938e4b011e 0x15ec43087d9109a 0x1c6a321c81f0b26 0x213445b86430246)) (q (w 0x26f2321c7d90af6 0x251443f471b8af6 0x91406648bb8a3a 0xbc407482a7020e) (w 0x14ac59d8a5b0f72 0x22ec22c843d0c22 0x2b0c41b88b505a2 0x237436486af15c6))))))) (q (q (q (q (q (q (w 0x8ac1a286cd0ce6 0x21844d18e7900da 0x190c31e8069176a 0x147443f85930e36) (w 0x15ec449881f011e 0x3360f0828a80d3 0x20dc1a188c70c81 0x2b0c45a8ae305be)) (q (w 0x1b443088b7063e 0x213403487270f72 0x39e444985930af6 0x1a628e887f011e) (w 0x1b40478e791c19 0x174453c4107906e 0x17d477d8cdd115e 0x2cf416382d1116a))) (q (q (w 0x41c3dc88eb0d92 0x21fc0478e79106e 0x1b403488a90a3a 0x3b8c5984107863e) (w 0x23c73c831f020e 0x41e45b806d103e 0x244a145c53f1909 0x1b453e899d05f2)) (q (w 0xb447628430854f 0x39e441b830501e6 0x18d435b83f7011e 0x22d457182f180da) (w 0x147443f808f0516 0x1b6c63483028517 0x33ca181c5fd0372 0x1bbc16787b901a6)))) (q (q (q (w 0x6b40dd8bb51d96 0x894113879703ba 0x1bc45a8a950122 0xc1417880f3156e) (w 0xfdc18188371472 0xedc14588af0c6a 0x22443ff8107109a 0x147443f808f1cf2)) (q (w 0x1b403484e7103e 0x60c07d409190c2 0x156c1db80c11346 0x6e415f8bcf1716) (w 0x207c28e887f0bfa 0x29b416388cf09ce 0x23c73c886100d2 0x1a603680910456))) (q (q (w 0x23c03482f1125d 0xedc5c5406990c2 0x29b450282c7109a 0x8ac0478e79103e) (w 0x22dc430806d0122 0x28b41c486868183 0x337424184db09ae 0xb3c45a87b90bea)) (q (w 0x20dc53682f1058e 0x1b443080690182 0x39e444980910456 0x1a628e887f011e) (w 0x21fc4498a071cd5 0x60c73540918a3a 0x1ee4241809109ae 0x22d44678a6d059e))))) (q (q (q (q (w 0x23c73c843100da 0x2ca2060c51d10fe 0x10842b982d1059a 0x269c3188633133a) (w 0x28b424c809106c2 0x224c44887ff09ae 0x147443f808f1cf2 0x1d9c36488611152)) (q (w 0x1e5a083c06d11d6 0x2eac11a8c3b1a4e 0x147443f889303ce 0x22ba145c3dd00d2) (w 0x21fc083828b07f2 0x1cec43088a90a3a 0x302083c06d11d6 0x22da060c797046a))) (q (q (w 0x3044574107820e 0xc5c57c40c190c2 0x32a46558913109a 0x1ee40718b4f059e) (w 0x21fc0c281870fb2 0xfdc47586c90a3a 0xfe406042f18c6a 0x1b4430810705e2)) (q (w 0x2b3a060c51d10fe 0x22dc083c63313e6 0x23c73c84990122 0x120c3dc42f180da) (w 0x29b421882cf116a 0x147443f808f1cf2 0x17042ab430380da 0xa7403486b303a6)))) (q (q (q (w 0x15ac37687311152 0x1354181822b0b4e 0x23ac364876705e2 0x21fc40f808f00da) (w 0xc1643080c10a3a 0x23ac3b38e0310c1 0xe263ec88b71c96 0x224c26a8a1b0932)) (q (w 0x22a428e887f011e 0x156e18288af0182 0x224c24c8a070711 0x22bc454851d10fe) (w 0xb3c0554389860a 0x1ee40718b4f02c6 0x24d43cb87d9030e 0x1b2433883f7046a))) (q (q (w 0x218447586350606 0x11641c484d900da 0x224443787ff0ab6 0x147443f808f1cf2) (w 0x2ae18288af0182 0x61447f80131169 0x267445b8a4f0fb2 0x39e420387b9059e)) (q (w 0xa7428e887f011e 0x1b2431a80ab1152 0x2a7c3ec401391d6 0x147443f808f065a) (w 0xc163ae87d88183 0x22d43dc80c1116d 0x233c5368431059e 0x39e40098797046a)))))) (q (q (q (q (q (w 0x18e2009c8a9011e 0x1e7461640c18bfe 0x151445a84310456 0x4c45784050f82) (w 0x23c73c881f1126 0xa74034851d10fe 0x2184055835706aa 0x4e28e887f14fe)) (q (w 0x2ae28e83f310fd 0x22dc29a8b571099 0x21fc0478e79103e 0x22bc03489e70a3a) (w 0x1ee2203c0130713 0x1c9c475831f1dca 0x224c42689bd10c2 0x22dc28e887f011e))) (q (q (w 0x51c55e455b9c96 0x17fa0a3cbf10296 0x18e40a384d508fe 0x21fc04784070ab6) (w 0x4c14e80690a3a 0x21820a3c0ab103e 0x25344e0822b0606 0x51c28e887f011e)) (q (w 0x3094084899c8297 0x1b2439d875705a2 0x39e4036886111d6 0x4c0a588af1142) (w 0x342445a806913ce 0x21fc1aa80ab028e 0x2ae449808f0a3a 0x1a414e808f0181)))) (q (q (q (w 0x60c18240c18c02 0x147443f808f1cf2 0x135c22181148213 0x7ac5d283610212) (w 0x279c0478893076e 0x2ac40f801300d2 0x21fc06088b50906 0x8ac76341158a3a)) (q (w 0x2443ec88cf03fa 0x207c44984d7140e 0x21fc034808f1cf2 0x45442681090a3a) (w 0xb1c16787b90906 0x2ac14e851d10fe 0xfdc43080c1116a 0x22da055c06d0c6a))) (q (q (w 0x23ac36480ab183e 0x4e009806d10c2 0x116452d8a5d0f71 0x21fc0478e791126) (w 0x1ee2055c8610a3a 0x286452d88b50722 0x228428e887f1126 0x30622c886100d2)) (q (w 0x48c0fe80ad05fd 0x39e4448884d1346 0x18d43338861011e 0x2b63ec801300da) (w 0x23c0098765106d 0x1e5c5fc87b88213 0x226c3bd823505be 0x21fc0478893116a))))) (q (q (q (q (w 0x1cec22c88610a3a 0x1b403488af11d6 0x28244d48a78822b 0x1ffc141833b0ea6) (w 0x21840478e791122 0x1b44758767116e 0xedc58882ba828f 0x28142cb884d0a56)) (q (w 0xb1c16b82db028e 0x1cec430808f1cf2 0x4c41b806d11d6 0x51e30088b70ada) (w 0xd1c52789350fb1 0x45424187b9028e 0x23ac1c486c91152 0x21fc0478e79115e))) (q (q (w 0x22dc430806d0a3a 0x1f64196897e822b 0x1ee475581830ad6 0x1d9c0558a5d06aa) (w 0x22dc43080691cf2 0x21fc26c811508b2 0x42445a808f0a3a 0x242084c06d11d6)) (q (w 0x23ac46780ab06aa 0x1b40478e79116a 0x424460822b10c2 0x11fc04888ce8157) (w 0x39e4460822b0156 0x424430806d011e 0x22a2055c51d10fe 0x24450480ad189a)))) (q (q (q (w 0xd5425a83c30ece 0x2ac45780c111d6 0x21fc40f81090932 0x1b403489e70a3a) (w 0x2132048c8b710c2 0x8d44548a050a6a 0x100439d87970516 0x207c45780c111d6)) (q (w 0x147443f808f1cf2 0x2184036806913ce 0x2441fc8091116e 0x21fa048c51d10fe) (w 0x41a055c51d07f2 0x1d9c36488b71cf2 0x135424c806d11d6 0x21fc04780910156))) (q (q (w 0x17dc59a40ad8a3a 0x1ee477e88b50a8a 0x2b419687d90e4e 0x1d9c05584d505e2) (w 0x39e444988eb0d92 0x20dc430806d011e 0x21fc04888b70026 0x17dc51040ab8a3a)) (q (w 0x14d4454889b0ada 0x2814536884d058e 0x279c0478e79103e 0x1cec04888b710c2) (w 0x1a405588af11d6 0x2b6009883700da 0x293c3ec89351b35 0x224c2fb8e93058e)))))))) (q (q (q (q (q (q (w 0x147443f8e79103e 0x1b447586c9116e 0x2ac45782350f2e 0xedc009883710c2) (w 0x380c3ec40c1811e 0x135426d8499030a 0x30461d868507ba 0x207c29a8ccd1152)) (q (w 0x279c28e887f011e 0x23ac3b38091116e 0x1e5c115806d00d2 0x2ac45780ad046a) (w 0x1bc490406990c2 0x2cf420481d3044a 0x8bc1198069109a 0x207c44880ad0456))) (q (q (w 0x1994430808f1cf2 0x23ac36488b71282 0x2ac45786350cce 0xc32009c01300da) (w 0x6e41118c811396 0x6e41338e8880d3 0x27b43f6408f83d6 0xa0403480bf17c2)) (q (w 0x23e0f5808f0072 0x2f0c048c2e51cdd 0x6e411180391a2a 0x1fb44cf80571902) (w 0x5c4521801280af 0x84c1c9878d1316 0x2ae0378d150472 0x2b6638812d1cb9)))) (q (q (q (w 0xa5443185cb08d6 0x1ea40558bc305ce 0x1bc02b80c301ee 0x6e42fe899f0446) (w 0x374640808f107a 0x39dc46940578072 0x1bec55a83f70932 0x1ea42358c71025a)) (q (w 0x34944318b230026 0x2dc64982e7052a 0x1fb406180bf01ee 0x216402b81e103da) (w 0x23c41e81b90bfa 0x15e640803901ba 0x23b2055c17102c5 0x14ac646886308d6))) (q (q (w 0x2f6c2938bcf0f52 0xc017802701f2 0xe464082c700ae 0x23c0dc85fd00da) (w 0x2de03688ec80af 0x17f412e82f31845 0x40c02b808f0372 0x2cac7378aee8183)) (q (w 0x23c0dc85fd0182 0x2b2060c6010206 0x2f0c5ed806f01ca 0x20f40dc800904ba) (w 0x16d2056c08f00ae 0x34342cb82fd0c4e 0x208c39d86670e8a 0x2aa447586350e26))))) (q (q (q (q (w 0x2f3c0e9852b09be 0x440178be10a4e 0x217c33a822b0fda 0x9d41738c1b1662) (w 0x2b41398b2b034a 0x1fac03680c110c6 0x6e42fe850310a6 0x15c122883d0a9a)) (q (w 0x2152056c08f0026 0x17f40568465131a 0x137c20a86a2815b 0x308c2f682e90a46) (w 0x15340dc885904ba 0x4c02b8245107a 0x30640785fd011e 0x30413982e51dd1))) (q (q (w 0x2b43d4880d00ae 0x23e2fe880f011e 0x2cc411182891ca5 0x15c0dc8859011e) (w 0x2fdc61a408f901e 0x2b60dc85fd0446 0x36a45e182131315 0x2164274825f015a)) (q (w 0x15e407808f00ae 0x148c74c83c90b4d 0x15c27385fd0372 0x394055408f901e) (w 0x18d41fb807f0f1a 0x1b404782e90f52 0x2ee44078b3100de 0x203c02b81b9043a)))) (q (q (q (w 0x2a4c22c8472811f 0x139c74c836300da 0x37440781b900ae 0x2b6231896a8157) (w 0x12ec42a8925025a 0x8f42d080c187ae 0x37405588630a46 0x36a4004805d1656)) (q (w 0x20f4047822713be 0x1b6c0dc85fd10b2 0x15c2738e9906c6 0x203c42c8975101e) (w 0x68c6928df6811f 0x32d2055c1e9178a 0x41e0fa81a101ee 0x8f42d080550181))) (q (q (w 0x148c0838c2100ba 0x20f406e86db10c6 0xe4640802f0156 0x139c74c8363011e) (w 0x17f440781b900ae 0x26ec03f8e5a80ab 0x36a4113806f0157 0x1b417482e70f52)) (q (w 0xe406e81b910b2 0x154407808f1902 0x3dc05587a880ab 0x23e06e806f00da) (w 0xac04780810fd9 0x1544cf805709ce 0x39475a402b901e 0x148c3c682e90f52)))))) (q (q (q (q (q (w 0xa245e185ed0472 0x1bc0158b8b0072 0x139c02a899f0446 0x6e42fe885900da) (w 0x2cda015c057101e 0x37407b87a902e2 0x2043f6826b0072 0x156407802b0106)) (q (w 0x17b2047c75b08a9 0x2ae6408b3104be 0x90a02ac0550f19 0x89c4cf80c18416) (w 0x41e40781b900aa 0xe442c80910155 0x82c0838bc304be 0x6e402a8227133e))) (q (q (w 0x2ba2048c80f0056 0x2444ef8c63081e 0xa5417288630f52 0x41c0558bc31b9e) (w 0x1544cf82270416 0x15c40781b910b2 0x2f202ac78d0056 0x28ec6fc89d3017e)) (q (w 0x1bc42c89df164e 0x3204122873c8123 0x74c03680fb1e26 0x2400182270416) (w 0xac04881e9107a 0x154037899f0372 0xe2083c057101e 0x203c4cf802b186a)))) (q (q (q (w 0x15c0488003020e 0x6e402a806f0056 0x1be40474055901e 0x218c235891111da) (w 0xb1c78982e70f52 0x97c01c8c8101ba 0x203c03682391786 0x262202bc0550056)) (q (w 0x203c02a80570372 0x169c3698cf680ab 0x48c24a856b0e0a 0x15e18f84a7144a) (w 0x2812047c5d314f1 0x166a048c23502ee 0x2cf2083c60d067e 0xaba084c31f1262))) (q (q (w 0x2f4400941158372 0x126c24e89808247 0x52e0bd87ac828f 0x342a0fec6450999) (w 0x4a12ec4b3080a 0xfe41eb42738b76 0xd5c1c2809e8517 0x92c17f409f8a92)) (q (w 0x103c57042bb8642 0xbce1dc8a2685e3 0x4a181c7110025 0xcdc0094305954e) (w 0xd5603689148643 0x1b4114806f1da1 0xc5c3c18862870b 0x27321c4c06d16f2))))) (q (q (q (q (w 0x19940b0806f186e 0x1408e83891222 0xe2603685030012 0x1eec4408b2f0f31) (w 0x59c0b4816f02d6 0xe240b4c7db112e 0x3b8c431416b8266 0x1b45bc831718ea)) (q (w 0x1428183850386 0xe261aa8ab6870b 0x228c01c83919072 0x31405f811d070a) (w 0x20e21c2c13302d2 0x228c01c83b78b8a 0x4cc0b4838502d6 0x1b408e80bf018a))) (q (q (w 0x14c0b48390817f 0x4747678719026a 0x1c640e483b682d7 0x1b40b5811d0ea2) (w 0xc5c1a2886282d7 0x1b241558245061a 0x1b4341867f0cc2 0xe160368a88868b)) (q (w 0x1b418b8863102e 0xc4c6198b6a8723 0xf5425d8b1907ba 0x316c2ac83931602) (w 0x23f427083631e16 0x1c6401e8e9d1156 0x9fc47d873118ee 0x279c53688cf0dda)))) (w 0x8ac0d681b71146 0x22541128229133e 0x243c009886305ea 0x1ec06d0722))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,125356406571143),(5,125356406571147),(6,125356406571155),(7,657604719695413264),(9,1982578),(13,12619041175976855355464),(15,136904701649097),(21,133056410607680),(28,1040432131183337622),(30,5030500626595120370846823709147158),(38,66497856892333821424468114),(41,999899734335512715),(42,15503646784),(43,4888575736226633537354317087113245),(45,8590729241),(47,71031845175179849388621963),(52,69823841746828046554751146),(54,129),(58,19948530483311984024567814),(66,9187577560622870315190),(69,8486502173637977514081),(71,4612231017211802509372),(72,563012080190840849),(73,1121530462130856089),(78,123157584338977),(79,74962293200720958181900510),(80,1026919682832433294),(82,62870636662092568835793031),(84,74961665795207331362258976),(85,73451135912689120964960431),(86,4464548953486621098006),(88,316942876781513336416477904925),(91,66527433523256),(93,174),(94,100615112966208),(95,74960300686613979885363320),(96,131953275003024),(100,1108001519159402643),(101,1080966727188471920),(102,8892389116445841547437),(108,65289853400927223210492040),(109,534854175943384603354314457224),(122,93702598165047054264844328),(126,12215058583),(127,13577312604388663763017),(131,62481180045574414184449226366842839073),(132,517282371890586984194557086910195232628768),(134,11806492703664504242205),(138,9187518983037966016687),(145,1058472919313989746),(151,14942159969718018203654),(152,2434136759790973803798492227059736),(156,66497783078335928956305556),(157,71032878431577794734571655),(159,74962034905765480810938520),(163,14315123814493904764994),(165,1008889883777048600),(169,9150422813657874776121),(171,134702725243034),(173,511805950012342414503419243233543486767170),(180,1116988925325279265),(181,5030587283606796167087844393680928),(186,563013732679901276),(188,1585329197751664657),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(207,14905419600110310195234),(208,95117554827398),(209,99515601338502),(213,194621209362531),(217,247604330274300416515931127814),(218,1324114368224616454),(223,16711606407),(224,1035949974046195912),(225,126456052375686),(228,12550856839),(230,563009333223759931),(235,11585037196439035527179),(236,30225285546889652440727562),(237,1819512526527094794),(241,1026923531458551947),(243,563012083009585200),(247,10552618576337215291457),(248,8670987639222433071242),(249,74357866968201517417545863),(250,1053944578930204810),(254,12987052816778656350240),(255,1414190210337841178),(257,25942769225122153660669548427196984680334556897306),(260,8356662278288005276187728172826653),(262,1094477526070411414),(266,102815948218510),(268,1819518574713471015),(269,72846488553457116522037415),(272,8782716688778993169534749866459158),(283,277328793864097631546246447120),(287,1121528812594897041),(288,9187505471138766872729),(294,1115127105272572548936901141727482351823437830),(298,11289668611578937106450),(299,282280554095039643588122443794),(300,282270278373146871828672757766),(302,616566985757479887895876862109),(306,132506252443864),(310,9003105586046356021395),(311,73753441132048326315131060),(312,8929070911221921120426),(313,15503966322),(317,9150287690829002579996),(320,1058448728716075162),(321,556723222466168892127839933873859724591136),(322,2515288693821595278891962281033762),(325,1085491220154237070),(329,7969808679346279465096),(332,157788039700505),(339,2398342472750273396758),(342,1121499123834839179),(343,1121499123901980838),(344,125359426314385),(347,1116994974383554617),(348,136349911810081),(349,11585073224685896048666),(368,118479157797546218477649944),(369,1042415336883305605417190965270),(374,616567590700045578468744102033),(376,235859404849174),(377,1085497817425354950),(381,7505387926515887301920928452657211),(385,1108009767442727026),(386,16711925874),(393,6936818045462168944774),(400,75264635300050911911919730),(408,1396182409300860978),(411,75264635376617605148655798),(418,47691084849406521022221363818700996630),(425,188031051644983),(426,287),(430,122059750563975),(431,7859263322892843270280),(436,1468229558448218118),(438,1013431976244519057),(448,1035949973643051142),(449,131953878499355),(450,9596829718),(451,15369764897),(452,3691249690),(453,1053944579668435079),(454,133605830910135),(455,564567458592767445992035500180),(456,74960374473590272373817366),(460,1486246156249423882),(468,13429788193594314154028),(470,38687876996188294187581465),(471,4612122911575667638294),(473,576514084523188246),(474,15772434571),(477,8670987650766634082474),(478,1117025214175879373),(479,130307833036989),(480,10552375365462783164430),(482,1103504516803125429),(483,9150670550679036493991),(498,1427417853996022267682086205939635749331927057),(500,247617025176164643819313709072),(502,8412728729588269842585),(504,125358554357905),(506,1085496167956553870),(507,3547423),(511,8892389114796842541198),(513,1058472371168616587),(518,1080987070167130256),(531,921139219441970303187357696050),(534,114852675792881974466011165),(536,544971292731113504),(538,1116976278525190177),(541,129758144094347),(542,136355885498585),(543,4543715367559849150847873566507144),(546,15705358563),(547,1035930730847658123),(567,123314123386405014953541657),(569,1121515066753458342),(570,11806461178465904492561),(572,9187591067023236145369),(579,1049461873043996824),(580,74961702850853658038632600),(603,554661217604986372478236524689),(610,576493741612023834),(611,1080993118353334442),(617,1035951623917617313),(625,194620672491619),(626,194621209395299),(627,16242262243),(629,8892172917275381571719),(630,1080949679992610849),(631,11693407058576445147532184591507060052734196973602),(634,277330306866150144393750085666),(652,128106460790951),(656,136904701657289),(657,9150693078025170075814),(666,1080993118353318063),(667,13208413754460270420009),(668,7627077366491404415415201427030088),(669,297137347494716228791800496162),(670,891425031574052344718489354278),(672,1108018014988288201),(673,123155503382561),(675,9187586568372216447160),(676,136355080093896),(677,136355549880520),(679,1393961290849851801629038911756614519897735200),(680,4722929491653113118779),(686,596758131813980357348623253679),(689,129207784521908),(691,71335294326891244839903407),(700,277331515939561726010775109666),(702,114362498007115),(705,1121530463808970968),(706,1121528812595183789),(707,1085496168627806416),(708,1080993118353195178),(710,450647957179637375412354629649),(712,72845971922998924680749198),(716,75264709154589450316447916),(719,130306155094188),(727,963203791195364248659031146513),(728,940873120095320660024565923891),(731,13651707586425211207696),(734,15369207841),(736,1035949974046179403),(742,9150684072475383972018),(743,1108019114163789971),(746,1666395091227172914),(751,13724918087124272185396),(752,13724936101522781667380),(753,10884029392041627942946),(758,8892357563211104788655),(759,309521584070576447957808676896),(760,9150693079674101596338),(772,284383374490720373382679385148133515967118628992000034),(777,132506923581645),(779,8966122023157207605398),(794,3539072),(797,563016481593196636),(799,563013732344275036),(803,8539503583083389777662593693311014),(804,1040428282691117195),(805,20771641885506027784754795814830170146),(806,37783396411922745173442592),(807,14351864145614343323654),(808,1187983),(809,14499438098204019736582),(810,102266662387770),(811,14315123789751604543522),(812,2312442300355490579888528234397714),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(816,3449143),(817,3481969),(818,3514655),(819,3547451),(820,38690238400125903772926012),(821,2269453),(822,1277985),(823,30226207992195121533763590),(827,8633913992244163068039),(829,3514653),(830,9187586566721338155123),(831,3383583),(834,563012083009781840),(836,108207346902780901425987648),(837,14499591230488700059682),(838,8117414155484147122209),(839,14794739135668052885538),(840,3187043),(841,3187015),(842,16309272759),(843,73751411801025943633633433),(844,702641815480746017),(846,576524531696156754),(847,32040223802816536584192010),(848,576493191587692569),(850,123616834470152191827386402),(851,3186995),(854,190223229878298),(856,3039543),(857,1035927981665935530),(859,3547447),(860,1693423836756484184),(861,3383611),(862,3416379),(863,4280162572047072288794),(865,284756435243629658348332335110),(866,9076892583231646769298),(867,4612208489316382900256),(871,13208413748962376736809),(873,3547457),(874,3285347),(875,11409866887),(876,3285329),(878,14942313105852063088706),(879,15052993570294320398402),(880,3285353),(882,252561531298705554139634548742),(883,3187019),(884,1103511113872875695),(885,157233854021646),(886,3473536),(888,188022394601527),(889,157787636858906),(890,70374918864922),(891,1085495065290580110),(892,3514711),(894,1612416773058781282),(895,1013431976244936864),(896,1562815598869045303),(897,3514715),(900,129205167079578),(902,36574175444400737622622240),(903,576493741612089370),(905,3408000),(906,85766269313052),(908,1116972981198831736),(912,1121528813870252205),(913,599233709661082659456545456166),(915,8892357587953001930905),(916,68725987016736),(919,3416427),(920,3481963),(921,616568496471861390734070620314),(922,72845455256526777952116878),(924,277331515939638287204775952418),(927,131957033582792),(928,13208332681418425622535),(929,73753441132048326315155638),(930,3416435),(931,3449203),(933,32438948806682),(938,68725986951200),(940,66526963794000),(942,157233854021661),(943,75264709159097997880393908),(945,14942407690241203339330),(946,16711925943),(948,8671005667917211271368),(949,16712130787),(950,316950433158321367939996409888),(951,1053964372555694278),(952,2535600817311215543840439949131810),(953,13872496542763753201752),(954,11812520071),(955,126456388042891),(956,614054529363309102598229131288),(957,8929305122037949988920),(958,190223229730875),(959,74962293200719307437859016),(962,74962477695182193261142151),(963,1427393350175690777636576004053539818221813778),(968,63144820487807105766540395606845128760),(976,98967590469656),(977,1121523865061097655),(993,116009685147786),(997,1427417853830152761565665606005765183031877666),(1007,188024206589974),(1008,69823878608786598065922194),(1010,819735405792378934),(1012,837749804301860922),(1014,80273610948672),(1016,1008886590141939808),(1019,7627097171416228316220263823319101),(1022,37783396497502685851615297),(1024,125356406628524),(1026,157234122457113),(1028,12081004668),(1030,74357866968201517417570439),(1033,9113786075779864027232),(1034,190223229730842),(1036,188024206590022),(1037,2535600816102142132265419658395682),(1038,131953946189936),(1040,203417369329699),(1078,1121528813870317752),(1081,74962293200719308377424070),(1091,842258351462817825),(1118,196819561537603),(1119,196819561537571),(1121,1053964372085424266),(1122,1396179110363332663),(1123,2629919),(1124,176473763954710),(1125,9150621011627119288416),(1126,1080993112984207494),(1127,576496490458251296),(1128,1558308694733742091),(1129,157234122457110),(1130,86447346525242053827764246),(1131,9150373270768673931384),(1132,1058467971981500561),(1133,130873119857278282312908825),(1134,3449209),(1135,596758433233301074223644999712),(1136,123157785346075),(1137,38689869415704834083127318),(1138,1058448728514551943),(1139,32039338462675541940101126),(1140,38689205292379183065022486),(1141,3383424),(1143,576514084792041504),(1144,8486439133692984148102),(1145,576514084523606048),(1146,199018853261347),(1147,4722884429266077171738),(1148,594245071879327059109264850984),(1149,3481959),(1150,4722884455657577693222),(1152,544999334170386520),(1153,71118687700386891330621947790678556698),(1154,126456052449450),(1155,128656485195914),(1156,1058448728514674830),(1157,8965964399368870273158),(1158,8228076619822955438215),(1159,1094478076094898346),(1160,3506304),(1161,576491542320398358),(1163,157234122645536),(1164,1288082824104468535),(1165,1080949679992578107),(1166,609122116668194192911713435674),(1167,886439423818548630703670313030),(1168,157234122457102),(1169,1288082824104468494),(1170,15033565217),(1171,576527279267119136),(1172,1020099166546597742856454406176),(1173,1094477525801844870),(1174,1013431975237787790),(1177,1108019665061036244),(1180,29319845722916825407553568),(1181,2629947),(1182,725165861937872960),(1183,1121528814205984944),(1184,28723617905),(1185,3121505),(1186,132506252411040),(1187,3514721),(1188,2892097),(1189,93693927983656080322551830),(1191,235849204031520),(1192,11806479223652350337056),(1193,576529479565672540),(1194,3383643),(1195,38689205310397982976852000),(1196,29231460130434678541798080343250570125018075963398),(1197,8855274888140710928435),(1198,4612231017209721741341),(1199,80273610948732),(1200,3440768),(1201,1040432131049119914),(1202,1292563332980850710),(1203,3449175),(1204,6862891405345837809686),(1205,396355252263272470),(1206,176477522509846),(1207,3088727),(1208,2066283061724913549334),(1209,100065961238662),(1211,1117015865104736310),(1212,2892119),(1213,3416445),(1214,1117015865104793657),(1216,14315123807345938333762),(1217,4990074455160358246353386560765966),(1218,8855270421928506237040),(1219,12987070844371908952093),(1222,2015457),(1223,3416411),(1224,67103057730440979448217626),(1225,9187577554574280925337),(1226,1121524408642306150),(1227,1094503917638443174),(1228,2454431560583041301546289728946210),(1229,96768433021074),(1230,576496490458316832),(1231,1040432130981970062),(1232,102265050898493),(1234,842269348726947979),(1235,114859759342597481028821024),(1237,37781330205425513064038426),(1238,32040223946946570214768650),(1239,8634112177563386011744),(1240,123155772080155),(1241,9150693079674101858514),(1242,8892344075503913009312),(1243,102816149790859),(1244,2147696662),(1245,70370891841550),(1247,9076640358562769608851),(1249,136347495702621),(1250,11409866894),(1251,15033663581),(1252,129206173802669),(1254,1053964371884097674),(1256,130307833036972),(1257,102816753819802),(1258,38385170492571267276562905856058064922),(1259,9187586567272167833812),(1260,129207784300683),(1261,55616491349509745386061958),(1262,13651153631026661179442),(1263,8633913992245169733770),(1264,1823994135250690054),(1265,123623216890462264228954122),(1266,132506453704913),(1267,16242229475),(1268,4722911482203949424665),(1269,67706118485021866007650355),(1271,792356587177355434948380983328),(1272,109414243783225349371682914),(1274,13651108582383788974135),(1275,123617277192009961460531234),(1276,16174686353),(1277,103915594293390),(1278,11585073225236054728730),(1279,1085489569477017735),(1280,13355960682153647882282),(1281,562985691509047338),(1282,562985691509030944),(1283,1026944424931295389),(1284,14020088508102268911676),(1285,1094477525197996179),(1286,13577366650333239574576),(1287,3449191),(1288,702630265642000443),(1289,11437526291493953937430),(1290,131953543487632),(1291,74962293209726508034818248),(1292,1121521666642092236),(1293,68917073752784910748811421),(1294,13872528070710124806169),(1295,1053968764360220736),(1297,75264635376625302669820104),(1300,74357424232830200660017286),(1301,1441187618913386528),(1303,75264192587204191636070553),(1304,13651680614313187868722),(1305,1013431975439237276),(1306,96718788228419618550841369),(1307,135805391413449),(1309,1094477526070509718),(1310,157232310468633),(1311,1040432681274515591),(1312,1107986125795041427),(1314,576527280542253112),(1315,563016481593032760),(1316,576514084792107040),(1317,8892344075504718160017),(1318,68725986967626),(1319,11806479192865420607517),(1320,13356005721448725102666),(1322,8412728729584041926801),(1323,414371851607998486),(1324,1121530463204991160),(1325,1026944424662892697),(1327,102816485294234),(1328,134702725243050),(1329,1288061931168702486),(1330,563016481593065532),(1331,1558314197057093658),(1332,122059750596747),(1333,38689205310397982976507930),(1334,576496490189815840),(1335,3023201),(1336,9150670557827942441133),(1337,4722659249284238802973),(1338,297140974714950986839901093940),(1339,8523229028602338467990),(1340,563013732679901244),(1341,100067639132214),(1342,70370891874326),(1344,16175112241),(1345,56826413180662680903745558),(1346,75263159357832243644145800),(1347,414376250661453846),(1349,1067467474655035534),(1350,8929278100439850025010),(1351,157239759601690),(1352,9113741038131101425834),(1355,1108019114164297941),(1356,70372703862806),(1357,396355253806825498),(1358,61057026490673648194666635),(1360,1121529911972389045),(1361,19193372697),(1362,9187586568370404130969),(1365,1040428282691068039),(1366,70374650331191),(1367,70370891874329),(1368,132506990542993),(1369,68727262158908),(1371,157233854021658),(1372,940939013525417482116043071517),(1373,1085463728873414798),(1374,1058449279075868826),(1375,13208413754460270772294),(1376,2515308503280075497729613917339700),(1377,16711999710),(1378,414376247842521110),(1379,2312442299146564760276648040136722),(1380,1108012517094187143),(1381,1121529913046130869),(1382,170428060852274),(1384,1032480683002443316612723081298),(1385,129205166981262),(1386,9113745541183993151688),(1387,190223900885021),(1388,123709823844512),(1389,70376462450714),(1390,188029843685398),(1391,792729753094414482),(1393,15503966391),(1394,188024609194009),(1395,1666466560019808338),(1397,4237315833064222388369022851401518292576829506),(1398,534850550051355962556565028998),(1400,2535581007851665260734022372622370),(1401,74660061741312600339505294),(1402,1085463729074946190),(1403,103366643630131),(1405,307042983687456028022492430370),(1406,190221015138363),(1407,203417436708962),(1409,14564352146),(1410,74962366992199753001500882),(1411,1117019159747502185),(1412,896341132625904374340834295882),(1413,1013431976714305681),(1414,1121532112740901034),(1415,1630361895557636173),(1416,1121523862846480534),(1417,1053964371884335246),(1418,136355885252797),(1419,8929066404872709161106),(1420,846779546028187787),(1421,59822521210098784730594229708680224808),(1422,8486322025257252274310),(1423,96718677800186443045756969),(1424,544997684231733304),(1425,1099011915513651410),(1426,13577366650333038387277),(1429,74357866968201516813566098),(1430,1121531563520761913),(1431,8412728703745720000657),(1432,1040432681274704047),(1433,1121521666105114777),(1435,2147663886),(1436,1630361895557537869),(1438,11806479192865622130720),(1439,8191178623677325320289),(1440,9076640358011872919699),(1441,1121529912375042229),(1442,70730646949638243274047622),(1443,8892398124748231852202),(1444,896312544523829383),(1445,8966176069101918019757),(1446,124807925784691),(1448,8633913992795529773222),(1449,12987084355170791555104),(1450,1121529911972421813),(1452,1121530463943196888),(1453,1085463728604979342),(1454,842270998732841130),(1455,4237315833064303522959802078134545244209348674),(1456,1121531559494459497),(1457,1035949974650224842),(1459,12684992654),(1460,1112512817783898257),(1462,9187586567821520969938),(1463,1085496168627699915),(1464,1094478076094660755),(1465,28723388481),(1466,1112517215025447111),(1467,8117414157133615882380),(1468,103366643761299),(1469,11437526317883373985814),(1470,157232310493198),(1471,96218677100583),(1472,1540297597712261145),(1473,13208386729564038815782),(1475,98416425255046),(1476,114852675792886373519155245),(1477,1040432681274695830),(1478,1085470876840091821),(1479,131957301944492),(1480,999920627271442630),(1481,129204025663563),(1482,576524531696025650),(1483,11437499272096421175334),(1484,111060204527687),(1485,122055320805451),(1487,11585118260682304167978),(1488,68917073752787660064424093),(1489,128108541304966),(1490,129207784546474),(1491,15772115115),(1492,24832262245),(1493,13577366650333239771216),(1494,1080966175620202523),(1495,1121496924475826326),(1496,1085496717980590253),(1497,68010268680585699823026331),(1499,1026919682899566764),(1502,842269349062525062),(1503,6936818041062713081990),(1504,103366643810474),(1505,12081004608),(1507,1540297599524421702),(1508,1085496168627437740),(1509,102816283992218),(1510,136351858450599),(1513,846779545692635279),(1514,102816753819818),(1515,10469777441),(1516,14832787602),(1517,6862977020473640075402),(1518,842269349196808334),(1519,10469777501),(1520,824254950485975175),(1521,1121528813467541680),(1522,9076631350813624942742),(1523,1008908581582118970),(1524,100062068449334),(1525,125356406571175),(1526,8634112154473641828406),(1527,1058470170803527855),(1528,14832705692),(1529,130305752514731),(1530,127005405601927),(1532,8412728729588269785233),(1533,96768768532615),(1534,8744815151213257777294),(1536,134702725169291),(1537,130303873360038),(1538,13577348635934797389872),(1540,72846193360510996046348500),(1541,123708615549073),(1542,1116994972370542650),(1543,1116992773347287094),(1544,136355549880529),(1545,9150670556728430928048),(1546,123155503849561),(1547,136354475475033),(1548,8633913992245639692430),(1550,1053965468308422745),(1552,96768768655499),(1555,1585335794821431328),(1558,9150670556728430821548),(1559,1171591),(1560,16175112368),(1561,1008909131271200861),(1562,73448995856160252102754368),(1564,75264635363083714307678358),(1566,136351522848888),(1568,136905708314840),(1570,85772310077578),(1571,1058442681200779430),(1573,1117025760575848565),(1574,1062978719843836079),(1575,15235186860),(1576,9150666051479267631279),(1577,1026923531660058796),(1578,1396146674501820431),(1579,15033630753),(1581,30225396254380090508771338),(1582,914334090999971996),(1585,1099011913835569335),(1591,842270998598623371),(1598,15200693639618629533744),(1599,1080993118353236138),(1600,1040432681274720431),(1601,609139948139566103691287560218),(1602,132506722246832),(1603,511805451490984386646572033744089213370402),(1604,11437499272096421175318),(1607,70372703862798),(1608,846779546028318867),(1609,125356406571179),(1610,123157383315552),(1611,98967590019105),(1612,544988887132012576),(1613,12483526683),(1614,12215058455),(1615,126455918198886),(1616,132506721845393),(1617,102266795671575),(1618,28455182449),(1619,170428060852262),(1621,11806492703664571342873),(1622,1026944420635943057),(1623,8412728729038312677529),(1624,1035911484024561697),(1625,8302034753247350333593),(1627,1067480117562171565),(1628,122408351372412926619615298),(1629,56825306493165181198278796),(1630,123315045737123898500644930),(1631,19940793260981850140194676532354359330),(1633,74355800923858063028699251),(1634,846779546430816403),(1637,1058442681200550027),(1639,1914089222441812010),(1640,12987070839973862440977),(1641,96768768688267),(1643,8633913992245169700999),(1644,14351864159359312551942),(1645,1121530463808970936),(1646,9187586568371209437337),(1647,563012083009732650),(1649,53330676514872),(1650,132506923409578),(1651,123709554950289),(1652,1080987066072694873),(1653,68917073752784907527233681),(1654,1108019114163978386),(1655,16711950519),(1656,96218407903247),(1658,14351864157160289263626),(1661,1414163272303001629),(1662,68917073743777711762178193),(1663,75264524628598619127906464),(1664,13872496542763753201720),(1665,4612203985714809143318),(1667,1860055372090916890),(1668,75264044999740253590356128),(1673,1062978718233125037),(1674,129206173704365),(1675,4989928379745846850851306169827360),(1676,71031291808897980798419078),(1678,1612416770911297606),(1680,576519582752784426),(1681,4722884455657577725994),(1682,1107989424464371878),(1684,235849203761166),(1685,53332220051488),(1686,9150404801458388541468),(1687,851283146125320246),(1688,68916999808164484594614422),(1690,22951780374),(1691,11812520078),(1692,3288653839),(1693,114362766442567),(1694,132502896590993),(1695,96718788228417418722279441),(1696,252231819058216986),(1697,238047958663194),(1698,576529478290202656),(1699,96218677297287),(1700,157239759790112),(1701,190223901155357),(1702,83569393999936),(1704,1058442131310518414),(1705,842269349196734606),(1706,792729753094332555),(1707,576514084791648282),(1708,1026923531458674844),(1709,157787636826134),(1710,68916999808164484594475158),(1711,11543740469),(1712,9150404794861318774800),(1713,9076626847211648532614),(1714,8412719701495811309740),(1715,648580475258642513),(1716,1080949679992610877),(1717,806240550701359238),(1718,131951865233435),(1719,576514084791869472),(1720,62871558931738411075223692),(1721,127005875388566),(1722,2028448957264014187361745592467462),(1723,70370891898894),(1724,576514083785015322),(1725,10470252679),(1726,20771215915288153484462613428554760226),(1727,12483518599),(1728,8892109854235006476430),(1729,819708464401399840),(1730,102266795638811),(1732,65288783476248604570755222),(1734,8264983604474263158880),(1735,73450582474313923336487065),(1736,4722884429816101527578),(1737,1121529912375025817),(1738,68727195050058),(1739,16616688715104353277841031299877453839),(1740,9150404814659708788793),(1741,75264044999740250368745617),(1742,1666395090622832695),(1743,1085496168627544240),(1744,128649974784093),(1745,85768417288256),(1746,190222692925451),(1747,126450683093025),(1748,125356406612139),(1749,1288061931168702478),(1750,123155772473377),(1751,65288156192370657376477319),(1752,1108019114298212524),(1753,1094498969231794357),(1754,1288131756331106318),(1755,544999334170386529),(1756,8228076619823156764810),(1757,10201341985),(1758,657601420891791393),(1759,83571206004825),(1760,74357866981713966171349158),(1761,174245177351909006016041879820547385737248),(1762,517962339618914326),(1763,12483264539),(1764,1121521666641600657),(1765,1103514962096447634),(1766,123154966167566),(1768,837753100084912186),(1769,702645111263797276),(1770,190223229878346),(1772,15906275499),(1773,13577380161132188737607),(1775,1058472371168862347),(1776,8117288054694178029595),(1778,842273747645841542),(1779,1117015865373171770),(1780,123153624801369),(1781,492749638781132747009060418482659999973416),(1782,75264709168092000109895850),(1783,1117015864971198553),(1784,13208337187768711716887),(1785,1117024664016519257),(1786,13208620921142909927527),(1788,8412557569709665730702),(1789,16175112400),(1790,1085463728873414795),(1791,129758144512187),(1792,1058470169864003740),(1794,13356005721448724906026),(1796,9187591041181961060522),(1797,1121522215793639576),(1799,517964538642169878),(1801,190221686292539),(1802,414376249654509590),(1803,128649974784033),(1804,128657893703713),(1806,10470228001),(1807,85772108046369),(1808,4722659249834464329753),(1809,9187573055923462799541),(1810,8670879544034477555811),(1811,8966144543904526360730),(1812,15033663521),(1813,16175112417),(1814,10469998625),(1815,6899875013319594303622),(1816,8965964399369407144070),(1817,1022419930287661190),(1818,8264983604474263158817),(1819,1080992568462647392),(1820,792338148881836467957459779616),(1821,17780452892580211582820877518944419846),(1822,136354475212833),(1823,1008906376451637281),(1824,72846082666532452075839521),(1826,842269349196906635),(1827,190225914150986),(1831,11812552846),(1832,792352656434416219274722344992),(1834,1612345848116297801),(1835,16174686381),(1836,157239759552534),(1837,79169132437529),(1839,157785422086166),(1840,8671005642625155195053),(1841,1288131758478589974),(1842,10470162465),(1844,1094498969231777973),(1847,10201784459),(1849,12987016787981905428497),(1850,70370489188366),(1854,68917073743773313178796185),(1859,842269349196734603),(1860,806240551976616082),(1861,1058470169796796589),(1862,8892344075500490194977),(1864,74961887318280646809100352),(1865,74355837817346210112127114),(1866,66528306159680),(1867,71032878246906568029356166),(1868,1040455772025577647),(1869,8228072115124017766550),(1871,369333654096363534),(1872,129205234262170),(1873,4243016880121228558362),(1874,235852962398278),(1875,11812552870),(1876,9150638968851158327395),(1877,9150670557827942711496),(1878,995381289220644998),(1879,416),(1880,347),(1881,63228495937586),(1883,157234525061145),(1884,235850747658262),(1885,12550774955),(1887,70376529748018),(1888,1094497319091937461),(1889,132506990280849),(1892,1117024661197946937),(1893,174243515654620321212117155498786189230112),(1894,2312442301262406305528384630046738),(1895,127005338452103),(1897,8486524694388450672815),(1899,15052993577442018426946),(1900,4722875425365692776465),(1902,8264983616020342906913),(1903,75264709109551254214213799),(1904,96718677800160054364004384),(1907,32040223946949318993838090),(1908,71032915126884466322251910),(1909,111834013960417611940257874),(1910,8228072115123816439946),(1911,126456051843095),(1912,1121529913650462901),(1913,1121529913650462922),(1914,1288061932712230941),(1915,6368939089060312379133258705018920),(1916,435807790716356108556700885127),(1919,100065222246433),(1920,8929066404872709177479),(1921,1288129559455334414),(1922,136351656640535),(1923,111834493805477343605424178),(1924,6936818015221639438428),(1925,1612345298024603689),(1926,1121523313090437255),(1927,9076892588182670106771),(1928,8634112156672665083962),(1931,131951059927073),(1932,544998783004926007),(1933,68727597703248),(1934,1288131752304762912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2452350 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6405f82670615 0xe4401e80810106 0x9fe1c88310807b 0x20e40d6834502bd) (w 0x2b7c115811d007a 0x8a201ec27f017e 0x2fc01e8d4711ae 0x9fe079803d84fe)) (q (w 0x30f441c833502d2 0x2de418a8a5f04ce 0x20c0d040bf817e 0x30f410889fb19a6) (w 0xc2e05f8a5f0622 0x5ac06e8d311e09 0x30f41998169007a 0x2fc56f88970422))) (q (q (w 0xe4621a8862868b 0x1c6401680230222 0x9fc0b381691632 0x314c144828d1072) (w 0xc347448897187a 0x44605f830b068a 0x3a4c0098c3315b5 0x18dc25d8839121e)) (q (w 0xf40b5827f01ba 0x218c5e6879902ee 0xc3474481110472 0xc2c56f811d068a) (w 0x7ac01ec06d017e 0x4460bb8862817f 0x324a0b4ca0b0025 0x1eec13382bd05ca)))) (q (q (q (w 0x225c07980e51072 0xf410f81dd01ba 0x5ae04080830e32 0x1e640b581111375) (w 0x446036806f00fe 0x219442e808f10bd 0x246c27688ce82d7 0x87e036884b10be)) (q (w 0x10b424a8b9310b9 0x23ac3b384a70aa2 0x13140e98713131e 0x1f2408f8865064e) (w 0x1d9c2d8427f80da 0x1b4475870f0dea 0x1c8471185988513 0x38742418ce6857b))) (q (q (w 0xc2e0b38e291cca 0x59c7328ce71c51 0xd160b68714864f 0x174442e8b230ed1) (w 0x1b442f86311412 0x64022866e876f 0x3cc5568e751bb6 0x17443138c63104e)) (q (w 0x1b420788570fd6 0x254c40d860a8793 0x12541db832f0792 0x237439d8767131e) (w 0x23ac389840f0822 0x129c41e86f512c2 0x214c13f885f0242 0xe8c1a287c90fd6))))) (q (q (q (q (w 0x120415c8a5b1c5a 0x16f4193845908f6 0x1b41858e291c3a 0xc2e25d8e288573) (w 0x390452d83c31561 0x38742de830b17f2 0x399471482b90816 0x169c11e880e8617)) (q (w 0x2fe426d8a5b0786 0x16f415c81670816 0xc2c7148e1d1cca 0x355a15cce290976) (w 0xc2e03684a10242 0xc2a193cd531ab9 0x12ec42a87c90572 0x33c33580608617))) (q (q (w 0x1044102803f0112 0x50c0a08633134e 0xcb42538ad7119e 0x23ac3b386790d92) (w 0x2a8c5be8713131e 0x29f407689110cca 0x2f0a01fc06d0242 0x3be4495406184c6)) (q (w 0x24945eb8e870472 0x12f40b380610a86 0x1ea2030c0bb02f6 0x3b7464b40898296) (w 0x1a5a067c061097a 0xbac2f38bd70666 0x12f462b8061019e 0x30d46aa8dbc80c3)))) (q (q (q (w 0xba44868d8f04d6 0x2f0a067c055088a 0x111456580cf0472 0x36ec05d817b00aa) (w 0x2492067c4bd124a 0x8e464b4141897a 0x15b44758c7c8287 0x5ec70c886510be)) (q (w 0x1874295806d097a 0x8f40a182eb0bce 0x36ec0a086370456 0x8fc5e1432f8176) (w 0x114a11fc5e70bca 0x171c19b840f08b2 0x25844b3823f066f 0x1b431b82ed088a))) (q (q (w 0xbb631b8336847f 0x1bc0d6894b02c9 0xcde0e982250446 0x73c2828ddb0a75) (w 0x13040f38685155a 0x17445c481750986 0x2e7c66f84df05da 0x25ec39d8661066e)) (q (w 0x258433286f90d7a 0x24442b68eaf11d6 0x20f4079823f10be 0x386441387eb10ca) (w 0x12f4300832f02f6 0x2ec0a080cf00c2 0x8e4050406180da 0x1e4c0bb885a819f)))))) (q (q (q (q (q (w 0x79e0dd80ba8283 0x217a11fc27f1079 0x1b448841ef83de 0xbb655580ba84ff) (w 0x1e02197c2050af1 0x1f5a1a2c17702e6 0x174c34e427b84f6 0xbfa1d1c06d082a)) (q (w 0x217a1dbc12d063e 0xccc62743c38d12 0x2c142f48b228793 0x93c1648ef68803) (w 0x8ec62344058396 0x1de03b8a9c880f 0x4a204c4e91de1 0x17cc009442d8bf6))) (q (q (w 0x97e12f8012886b 0x4a131c2630025 0x1724009447b8bce 0x12062e5801288ff) (w 0x4a250c4e90025 0x16b427344e99256 0x14762df801289cf 0xd1a29dc5c30025)) (q (w 0x1b41a0434780da 0x133603684cc8683 0x183a264c06d0991 0x1b4308455180da) (w 0x156e036860a8ab3 0x4a2bdc06d0c19 0x16b420f441b8836 0x164e0368594883f)))) (q (q (q (w 0x18ca2cac06d0c59 0x1b42cb45b180da 0x16ee036862e8b2f 0x18c2265c06d0995) (w 0x17e400945bd80da 0x170e2d685fe8b7f 0x4a134c2690025 0x9ac00945c58bca)) (q (w 0xd0e036834284d7 0x279a2cdc06d0b35 0x16b44eb45c78b5a 0x172e03686688b93) (w 0x4a2f2c06d1491 0x1a5400945e79366 0x17ce03689128bd3 0x23a22fcca3b0025))) (q (q (w 0x2a8400945fb80da 0x182e0368a6a8bff 0x23aa306c06d1559 0x1b4522460f80da) (w 0x14e603685388c23 0x2582316c06d0c69 0x1b4376462f80da 0x18ce0368aae8c63)) (q (w 0x2d7a31ac06d1571 0x24cc009463d80da 0x190e5a180128c83 0x28d2322ca970025) (w 0x16b4595466980da 0x21604280128cd7 0x56a337c06d11e5 0x1b447e415b80da))))) (q (q (q (q (w 0x19ce2d6875e8ce3 0x1a7233acb710025 0x9b4009467980da 0x17c62f8801284db) (w 0x23ba343c06d14e5 0x16b4625468980da 0x1a5e48780128d2b 0x254a34ec06d1439)) (q (w 0x318c00946a380da 0x1b6e5aa80128d5f 0x4a376c06d0e1d 0x32aa377c06d1906) (w 0x2d2c009470f80da 0x1c4e0368d168e23 0x4a38dc06d119d 0x33b4009473d9596))) (q (q (w 0x1d6e0368d228ea3 0x1ae23afc06d1add 0x1b41d946b980da 0x1da60368aea8767) (w 0x13123c0c06d1af1 0x1b469f44c580da 0x1e4e03688e28f07 0x9c202dc06d00b5)) (q (w 0x1d0c00942718b5a 0x9be13780128e87 0x36423cbcdb30025 0x1b46e1479d80da) (w 0x1dee2d6877a8f73 0x37023e0c06d191d 0x1b456847d98b5a 0x203e03689028fff)))) (q (q (q (w 0x255a40bc06d1531 0x173c009481b80da 0x207e0368e208b9f 0x4a411c06d13a9) (w 0x38c400948379216 0x21860368e38909b 0x4a110c06d0441 0x191c009486f9c4e)) (q (w 0x1bd603686f48c8f 0x4a43fc06d15b5 0x1b453648919b62 0x17362e680129127) (w 0x4a086c06d0219 0x1b447b489b9cd2 0x1e1e03687869143 0x1a82454c06d1d95))) (q (q (w 0x265c00946a180da 0x22d603688da915f 0x348245bc06d1aed 0x204c00948bb80da) (w 0x230676080129027 0x2c2467c06d1ca1 0x1b45a940b180da 0x236e0368e7491af)) (q (w 0x28c2471c06d1a89 0x16b421e48e98b5a 0x23ae036891c887b 0x376a476c5ad1519) (w 0x83400948ef80da 0x23ce2d68b16841b 0x1c8e03685ad0e45 0x4a47bc06d1729))))))) (q (q (q (q (q (q (w 0x1b45c448fd9306 0x240e5b6801291ff 0x3b62485c5ad1e01 0x1b44ce490f80da) (w 0x244e0368a829223 0x4a48ac06d13d1 0x1b4784491d9446 0x24be03689ee9257)) (q (w 0x4a498cef30025 0x3c3c00946c58d8a 0x1db6036876c9267 0x3afa277c06d09dd) (w 0x16b45d4493580da 0x7ce2d681f2926f 0x1e42406c5ad1019 0x1b44ac479180da))) (q (q (w 0x25362d68dca9297 0x4a3e5c06d0f95 0x1b41d6438d871a 0xa0e0368282875b) (w 0x4a1f2c06d07c9 0x16b4015495396b2 0x2ae05580128057 0x15a2d6c06d124d)) (q (w 0x1b4083405780da 0x1b60368108820f 0x4a084c2bd0025 0x185c00942bd9b26) (w 0xae615c80128c2f 0x4a185c30b0025 0x1004009406180c2 0x4e20480128803)))) (q (q (q (w 0x212a204cd610f19 0x38a4731491b9236 0x2efa493c27f0cca 0x183c3b346758cea) (w 0x2566167891092af 0x16f24b0c2390015 0xf7426549758ba2 0x18c42708cce92ff)) (q (w 0x2ddc09e81549307 0x26262968b8282ab 0x20aa0bec17d0295 0x93c2f9498b8d42) (w 0xa6614c8a3c932f 0x1f7a4cec60f0e15 0x20d24d1c27f0df2 0x75c27149a9811e))) (q (q (w 0x75e348864f19b2 0x1c9432b85770a71 0x75e18f85bb03ae 0x138c29c832b011d) (w 0x1aa436a86e10d1e 0x19e428281d704aa 0x20b4227837913ba 0x1d1c3b388290fc6)) (q (w 0x74431686670c5e 0x174c30787570ab6 0x3c422c8a4705b2 0x209c40c87df01da) (w 0x74622c827f0df2 0x20e42418c9d1345 0x74641d845903a2 0x1164413817b1b05))))) (q (q (q (q (w 0x5820ebc1d11056 0x51c327812b11a2 0x3c464c85e506ea 0x1c0c33289a301da) (w 0x183c364437984fe 0x110c1c745058682 0x5b4413438f86b6 0x38fc41344438f8a)) (q (w 0x110c4178a550a73 0x35c0a68cfc8887 0x53614882ee81af 0x281c03380951cf9) (w 0x110c77f4037806e 0x25425d8538812b 0x296c06b8112812b 0x5cc413406780ce))) (q (q (w 0x120206bc0950f4a 0x34a413f4113848a 0x14e60c28cea8887 0x1b5606b8c9d102d) (w 0x27321c2cc9d0709 0x11541398363088e 0x2cdc37c806f1016 0x115606b827f1346)) (q (w 0x474370cd2f1579 0x115406b89b91016 0x303c64e86d5104a 0x1b5618f891088ab) (w 0x2b6222ac4bb08a9 0x20bc25d89b39742 0x15b46f549bb83a2 0xcac29a883317da)))) (q (q (q (w 0xb5c4058a2b104a 0x8d4048834705b6 0x61441387a50f12 0x1b2439889bb0306) (w 0x20b441d860f0c62 0x202e41a85c701ae 0xe1606b83850515 0x1c0c1c283931ba9)) (q (w 0x99424c84cf04fe 0x251440581d10306 0x11521c2c1d11016 0x74426b81831586) (w 0xfcc50384bb070a 0x7c22a43f3905e 0x20bc26d8a1b0306 0xfcc25d838503a2))) (q (q (w 0x1b2c4bd85ba803f 0xfb465789b283a3 0x12ec41784550306 0xfce21a898c870b) (w 0x14d21c2c01f070a 0x137c4f844558942 0x1ee03d87850376 0x3b0c28c8a8b13a1)) (q (w 0x1fc11383fd1942 0x14661158892899f 0x109a365c1df19a5 0x197c3a7872d1636) (w 0x1d3e16482cd0d1e 0x2ec3c2c1dd0d65 0x369c43c480b9cae 0x1fc449187e8928b)))))) (q (q (q (q (q (w 0x20923f4c06f0fda 0x19445ad49238f82 0x2c824dec0bb1377 0x174408949c188c6) (w 0x104c21786788227 0xdf61be8e548827 0x65a00dc4150035 0x2d6c05280a300c6)) (q (w 0x2dfc15240a5847a 0x27f4450833d03a6 0x3abc35e862f0cc2 0x3a44d142a5849e) (w 0x273e0f084e69397 0x7f24eac1eb09cd 0xa542cc41fd92f2 0x166611d886d0b06))) (q (q (w 0x209c41d80d71355 0x275e4e1888092f3 0x9fa4f3c2d10685 0x275456449e99d72) (w 0x129c53249d59d9e 0x218a4f6c8650f92 0x284443249ef82d6 0x1d9c03649f19342)) (q (w 0x18a447b49f38da6 0x93c20a879d10fe 0x255e4ab8a088c53 0x59c0c18a4f0fa1) (w 0x10ac1bb8e3a9417 0x115c24887ff0092 0x222c20a887f1346 0x6c442280bb189a)))) (q (q (q (w 0x17cc1548c8904a2 0x1fcc27f84f109f6 0x18b435b880910d2 0x3abc4c7862f12ce) (w 0x3cc24c81a70352 0x2f0c7058a0b09ae 0x17dc4178c9f0c6e 0x140427e8623058e)) (q (w 0x17d431686d31012 0x13f60d381a9086a 0x116424189cb0f61 0x10d42fb882f09fa) (w 0x277417c884489fb 0x1d1c20a887f1256 0x1a54532862f062e 0x69c40484fd112e))) (q (q (w 0x340217cc4990352 0x38ac4478af10596 0x21a43f9845d08ce 0x2162280c4fd112e) (w 0x2dec280861105a2 0x327c27e889701e6 0xbe4216882f0b7e 0x18bc46e862d0d6e)) (q (w 0x2024757897b0b2a 0x140624c81a9034e 0x164c3ffce2b111d 0x2f0c50584db07ba) (w 0x11ac30386030f62 0x18dc0d381a908b2 0x18b436984fd112e 0x24ae31386310cc6))))) (q (q (q (q (w 0x102c74680f31225 0x2c843e8888f1d56 0x7346cc832d108a 0x18dc27f83591786) (w 0x69c64f84fd112e 0x24ac18b882f0352 0x126440485010c4e 0x10b40d481a70b7e)) (q (w 0x2a0444741cd85f2 0x225c6cc8b210682 0x69c2df8c9f085a 0x18b436988590352) (w 0x14dc3b8434189fa 0x2f0a27fc8690fe6 0x223c618822b0a0a 0xd04233860709fe))) (q (q (w 0x25ec0e685b10b7a 0x225c3178eaf141e 0x327c24c880909fa 0x20bc0d481a70b7e) (w 0x1f420e6c2f9085a 0x1bc456b84591966 0x18dc20a89150f62 0x73440484fd112e)) (q (w 0x263c31789670d2a 0x13f40d381a91d5e 0x135c50587b085f3 0x3664590845908d6) (w 0x6a431686d31786 0x13f444b8637034e 0xbe42df8c9f053a 0x7340d481a71012)))) (q (q (q (w 0x119c3048d00839b 0x23744bd866308ba 0x18bc75786311202 0x17f45e18695193e) (w 0x13c40e6882f085a 0x13f444b88690fe6 0x1ffc0d481a71012 0x279c4a488d6839b)) (q (w 0xd062b6898285f3 0x158c22ec3931b29 0x20240e6887709f6 0x21da235c1a70352) (w 0x69c40481cd0eaa 0x170452844d78352 0x223c235888b09c2 0x327c404863706b2))) (q (q (w 0x69c0d48eaf0e5e 0x135c1ee8dfb07ba 0x1ca21acc4350bea 0x6a40d388091bde) (w 0xd660e6887706b2 0x7361ac81cd070d 0xb1c4754359931a 0x135e22c855a88d7)) (q (w 0x1c32278c38b0115 0x202227dc2d108c6 0x69c1ac8877093e 0x31046f744fd8352) (w 0x7340d381a908b2 0xd6443b85e506b2 0x69e1ac838709fa 0x17a20d4cdbd0fe1)))))))) (q (q (q (q (q (q (q (w 0x25bc2ac41cd883e 0xfc41ea435988a6 0x5444b4438780f2 0x1ac4c6818d182e) (w 0xd1c60b896c80d7 0xafc2b082c71816 0x1ac003825f0d8a 0xe2c5f08bdb0456)) (q (w 0x9c6bf80bb044e 0x37407d81bf0392 0x2f6405e87c3081e 0x10b420e843906b6) (w 0x1ae0d380c3083e 0x3e40ce8b870ea1 0x30c20f842d00d6 0x12ec581853880d7))) (q (q (w 0x30c62b8e1d068a 0x32b400740fb834e 0x3ec07c86990fe2 0x2f4035817b02ee) (w 0x46a035c1a70186 0x69c4b0809905ca 0x324c22286c48133 0x334c3658ccb0c92)) (q (w 0x39bc05d842d0132 0xffc60c4099834e 0xb941598df91122 0x264206803b0236) (w 0x10e41ab8b030006 0x30c20f842d083a 0x12ec73780bb0102 0x17a04cc1a700d6)))) (q (q (q (w 0xa6c2228149028a 0x1bdc005825f0d8a 0x10340c580ab0a92 0x17e0d3842d06ae) (w 0x2ae15a84450ea1 0x26c6108ccb1662 0x264085861f00be 0x10dc21c8b0307aa)) (q (w 0x30c20f842d083a 0x12ec73780bb0102 0x2ac114405f80d6 0x17c1cf805d133e) (w 0x10b403580bb0102 0x30c0e680c3083e 0x1ae0d3838680bf 0x2661fd818709b9))) (q (q (w 0x27a2055c17b10bd 0x17c1b180dd081e 0x3ee6f488b880bf 0x42e4f889a11079) (w 0x51623181fd08a5 0x351a0a4caf30175 0x2ec0168bfb0182 0x30602f80c30202)) (q (w 0x15845f98321142d 0xb4091802707aa 0x270a0c3c1a7005e 0x1c2c22984cb08c6) (w 0x636341867f12ce 0x5140e6c8d510c5 0x4b44d54145831a 0x51442a88831082))))) (q (q (q (q (w 0x61c1ee85a112a6 0x351c11581d3124a 0x239401680dd17f6 0x9941ab840f0176) (w 0x107421b80c11606 0x30c080841f17b2 0x111444d418780be 0x16846d48527031b)) (q (w 0x2ec5fd8d4719ae 0xe841ed83d50c6e 0x9c017802d0006 0x4040608187034e) (w 0x10741ad841f00be 0xb44de40c18186 0x12940958d74830f 0x114c248849708ce))) (q (q (w 0x220c4a086f90e06 0x1fbc433887510fa 0x60408d41fd9102 0xd641d982c70fba) (w 0x293458388b901f6 0x3c6c45942b381ba 0x3740fe82b31162 0xe4c1d08123123a)) (q (w 0x103c1ae83db07ba 0xbc01680110006 0xd5c20f80270042 0x10dc21c842106b6) (w 0x2f6404c8187083a 0x40407e80c11606 0x335a0fec05f0186 0x24e20c6c003031a)))) (q (q (q (w 0xc2c08580a908c6 0x46c0b38181138e 0x18dc1818743048a 0x54415c40a9857a) (w 0xf7404b809b028a 0x8ac054856107aa 0x26405d80cf057a 0xc5c3464097834e)) (q (w 0x4b428289b9124e 0x25c420897d10aa 0x149c0c688e5027a 0x8ac06782bd0a96) (w 0x18dc05d8bfb1a8e 0x30404c818703fa 0x107c1ab8439086e 0x9c5818bd9083a))) (q (q (w 0xc016802f0042 0x103c06e810101fa 0x860d3805f0186 0x1a244dc849f1b8d) (w 0x1446b88360804f 0xfc403c806b073a 0x29bc668402d834e 0xd6c20e4051941a)) (q (w 0x1461f3805080bf 0x15ec2ac85d301f5 0x1e60d3836080d7 0x286204bc1a70fc1) (w 0x69c52d4099834e 0x360d3800c8137 0x1a005c1a70015 0x69c5994007834e)))))) (q (q (q (q (q (w 0x3060d388008153 0x2792061c1a71811 0x69c5db40fd834e 0x4f60d38c528237) (w 0x35720a2c1a714a9 0x69c6ac4151834e 0x6360d38c92830f 0x21ba0fec1a71ac9)) (q (w 0x69c0f142b3834e 0xad60d38a0683c7 0x902190c1a707fd 0x69c0504241834e) (w 0xd5e0d388908143 0xac21acc1a70e4d 0x69c6d442b1834e 0xd760d383f086b7))) (q (q (w 0x2faa1b0c1a71b91 0x69c09d4387834e 0xe760d384788277 0x17b21d9c1a71b35) (w 0x69c59743f1834e 0xfb60d383ec87ff 0x33fa206c1a7145d 0x69c04f441f834e)) (q (w 0x33e0d380ce813f 0x3422193c1a7064d 0x69c2004421834e 0x4260d381088803) (w 0x258212ec1a704b9 0x69c1c74437834e 0xde0d38036871f 0x14e2033c1a700cd)))) (q (q (q (w 0x69c4d94439834e 0x69e0d3859888f3 0x284a27ec0d5029d 0x8ac60244ff81d2) (w 0x14de07988168a03 0x10bc65f45399056 0x29e44ab89110e36 0x16662df85268a93)) (q (w 0x2bf22e0c0f313d1 0x224a2f6c34d0696 0x171403c460782ee 0x1926507862e8c4f) (w 0x1a361a68349178d 0x17022f6ceb10bd9 0x344a2e0c34d0692 0x191432046958b02))) (q (q (w 0x263c723820c8c83 0xd244f48eaf01ba 0x1704414834d0696 0xd5c1e68bda841b) (w 0x3a6439e856313b2 0xd2e0dc842d0942 0x83610685ed107d 0x8341a6834f1d65)) (q (w 0xba45c58810879b 0x37423288710f56 0xd2469a84510d1a 0x17b62e08829069a) (w 0x21c234cc31d19f5 0x170441485f70d1a 0xd341a489e88d1b 0x1a3448f472781ba))))) (q (q (q (q (w 0x18bc12286f9141e 0x21ac39383cd04fe 0x20a4433834f0692 0x1be42f643cd8b82) (w 0xd3c12285b90e92 0xf34433820d069a 0xd1c67881628d1b 0x17b2393c6d307ee)) (q (w 0x37416387270df6 0x5ec34680391902 0x20a40dc886710a6 0xf361e688110b82) (w 0x283c45e860308a1 0x9fc33c862f0df2 0x8341a6834f0692 0x20a2106c87110d6))) (q (q (w 0x12ec10685c115c6 0x17044148765079a 0x9ca106c3cd0976 0x9ac0cb43498976) (w 0x4c05041978606 0xd3611482270416 0x103c05088c10565 0x82c13f86f90de2)) (q (w 0x18321a7c229044e 0x3cc22143cd86c6 0x110e0378055104e 0x2194030856d00f5) (w 0x50c42e8333106e 0x26f4113890910be 0x57c46d892500de 0x209c079830b0c6e)))) (q (q (q (w 0x18b41fb80bb00aa 0x1ee25e8eaf0e5e 0x118c43182bd0141 0x209c5ee834f08b2) (w 0x37321a7c0bb00aa 0x4741a7806f00fe 0x15441380f300f6 0x12f402d87a90176)) (q (w 0x13c65d407b907a 0xdac2a5404f80b2 0x277c09188af069a 0x131406a8317009e) (w 0x8a411381d3019e 0x150c49280bb137a 0x3cc1858817025a 0xbd425e8055104e))) (q (q (w 0x331203dc07b0886 0xcd464841238666 0x2cb21a6c1231786 0x23dc2f989a30ba2) (w 0x674719834c869f 0xf221a6c0830102 0x110e719867517ba 0x273425d807b10a9)) (q (w 0x110c001836f0376 0xaca03dc4a1069a 0x38c4dc434d8792 0x231c1a140e38f5a) (w 0x8d430343c982be 0x58446383468887 0x32e065884a88a3 0x2822a1c5eb00f1))))))) (q (q (q (q (q (q (w 0x17060f58bdd14be 0x17b62f288171081 0x1ea203cc41b00f1 0x22ca1a2c3451cb6) (w 0x133439485e51ace 0x2102266c60f0e16 0x1e3c441887d0122 0x181e266860390aa)) (q (w 0x4844d88dd30991 0x1a3630789b90e16 0x20aa320c6370c81 0xb3c36a47439b06) (w 0x309c4a185948dab 0x118c6954595893e 0x1e540bf84308e93 0x5fe458885f106a))) (q (q (w 0x83424e849b1581 0x18dc74583568ea3 0xf742be47ab9136 0x64372457d892a) (w 0x27a42308041024e 0x10544d18b371372 0xddc2ad46e5841a 0x18f2298c5310a12)) (q (w 0x3abc0ba897b09f2 0x424674856d07be 0x305460b83dd06f6 0x13242658459183a) (w 0x18dc02a817d133a 0x426106849f097a 0x18b44bd86d300d9 0x374423287a91d5e)))) (q (q (q (w 0x116431b8445071a 0x1bba0bec4bd182e 0x1c445e58317023a 0x1b4c0368dd104d2) (w 0x127c757862d12f6 0x1164321863706ae 0x169a1efc4bd182e 0xf7c6a644cb8476)) (q (w 0x2bd20bec49f02fa 0x1a560f08695079e 0x2442285c6490a15 0x1702235c63708d6) (w 0x1bac55b806f023a 0xcd40f282708ddf 0x9c62df893283cb 0x16fe42f891b1221))) (q (q (w 0x7e40e58d971b55 0x16fc10f86650496 0x9fc4dc86ed098a 0x1f5c425888d0ff6) (w 0x83442f84ed1236 0x16fe41b80ba843f 0x196a388c0f30be5 0x2b3415582190362)) (q (w 0x115a3d8c20d01e6 0x87a151c6710546 0xdc033421f975a 0x19e18b8958806f) (w 0x217c2df87c382e6 0x166444f47d1800a 0x6b429583630a0e 0xb5427f85591702))))) (q (q (q (q (w 0xecc21c88b108b2 0x1d5c35b86f90f2a 0x183c316827f02e2 0x5c63e8884b0d42) (w 0x11e404d84b507d9 0x5c60b887b7096b 0x13fe4f388c70dd5 0x5c60b885e91069)) (q (w 0x1409980670ce9 0x217c3db80bb02ce 0x5c40c185e9106a 0xe0c1d6881e80cf) (w 0x20d416780671096 0x60c3db885f0bd2 0x19e25d817102ce 0xc5c18f884d1095))) (q (q (w 0x20620b8c85f000a 0x2ebc1b288b108ce 0x4e432780c51302 0x126425184a5008a) (w 0x3c406881831482 0x7bc49086ad102a 0x199437c870311a6 0x22343fd80a7101e)) (q (w 0xe0c05d8823113e 0x217c425831f00ce 0x60c25a40c5841a 0x22c414c87b70273) (w 0xe0c03380c50bee 0x31406e89b8818b 0xe0c18f846b0706 0x22cc40e885f1096)))) (q (q (q (w 0x1edc0a28f16818b 0x12ec42f80c502e6 0x12d607989a2818b 0x19c062883508b2) (w 0x16662e080ba8a0f 0x141c356c4bb08f1 0x2c2a3cac1830a0f 0x1f0c57b47d18976)) (q (w 0x25c23e1c2cf0be6 0x1f864258383049e 0xb3c3f081330f85 0x141c0b387b710be) (w 0x31441a879501e6 0x35b44dc406780ce 0x13b442f40c580ce 0x3160798067018a))) (q (q (w 0x20d440e80a7043d 0x822053c067018a 0x22cc01f860f06a2 0x1f5c44687fb1162) (w 0x19c05382b910be 0x12ec0538305041a 0x126c13e8998807f 0x235c2a88559093a)) (q (w 0x28a40658df305fe 0x1aec45887fb113e 0x251c36688dd0d92 0xb0416383430da2) (w 0x21f442f817b085a 0x26140fb8d73041a 0x10b413580050582 0x2eba033c0f7007e)))))) (q (q (q (q (q (w 0x35a2053c0f704d6 0x31642f88b302e2 0x604032835d1ae1 0x314033417180fe) (w 0x309c4594067814e 0x33a475b867f0e16 0x217c0bd80670f6e 0xe22033c03f10fa)) (q (w 0x20d401f887d0156 0x9f43a8403f80ce 0x1c2c2a884c9184e 0x1a0c33f837511ba) (w 0x2adc54d85fb1a82 0x29e106876280cf 0x1972062c20d0cb5 0x8344f14209841a))) (q (q (w 0xbfe10686dc843f 0x1b7a1a8c20d1301 0x834327449b841a 0x154610686528a0f) (w 0x29d22fdc20d0c79 0x8344f0463d841a 0x194e10687708c9f 0x26620adc20d02b5)) (q (w 0x834643465b841a 0x1aee1068cb88cbb 0x33d2366c20d1979 0x83466c46d1841a) (w 0x1b7e10687688dbb 0x4ba12cc20d04b1 0x8343dc412f841a 0x11be106846e8ea3)))) (q (q (q (w 0x1e1a325c20d0c95 0x8341264763841a 0xfa610683e8849b 0x2c23b4c20d1dad) (w 0x83403a40b1841a 0x80e106820280eb 0x1822277c20d09dd 0x8344a54609841a)) (q (w 0x153e106854e8ee3 0x16ba000c20d0001 0x8341f245af841a 0x1e1e1068d7c87cb) (w 0xde20a3c20d028d 0x2ef405d420d841a 0x19d633a80ba86f3 0x44e30881130be5))) (q (q (w 0xa6018802907a9 0xdb23cac4351205 0x17d40d3436d8976 0xfb625d83ec834f) (w 0x79212ec25d083d 0x157422241e5834a 0x17d621686c48abb 0x2c20cbc42d032d)) (q (w 0x6f433540b182de 0xf9c3c5416f8bfa 0x24947468e64837b 0x1ee608f84c48d8b) (w 0x209a3e1c9b70175 0x38723f0c83d0f3a 0x59c7148e6507fe 0x1f8638d87e087ff))))) (q (q (q (q (w 0x1c6c1a182351ac1 0x2ada3f9c62d0da6 0x22b23ffc0f31cbe 0x200640388990ec6) (w 0x2c0a408c50706a1 0x190c2ff82e70192 0x2044cf85c68193 0x2e0a2ffc1ed13b2)) (q (w 0x1bc47e46498c92 0x207618b811d13f6 0x26ea40fc1e90175 0x20a605d88238372) (w 0x224c19582dd0cad 0x183c36489510e36 0xb1412f80a0905f 0xc0db8bdb03e6))) (q (q (w 0x23241a341f38c6e 0x140b78348907f 0x3874085871a8693 0x4ec15880bd06da) (w 0x2f6c0508a150456 0xd2411380050006 0xd260db80831212 0xa2c4ff855f1d55)) (q (w 0x5bc33585f707f2 0xd2400289090bd2 0x12ec04181b70452 0x1400180bc82df) (w 0x57c16d87708693 0xc6c3de8899100e 0x1d940a9436d940a 0xd2438d889306da)))) (q (q (q (w 0x183c31686c907ee 0x89c11584bb0022 0x24240b780f901ba 0xd120dbc1b70106) (w 0xbc25d81b7125a 0x5be041816f01f2 0x5143db41b78176 0x3c5c0bd817310fa)) (q (w 0x26e21a4c85f09da 0x90a1b6c6ed0542 0x1de0f68d1500ee 0x13b61c18ea31095) (w 0x7fe19281ff0b61 0x20f2192c23d10bd 0x5ec432455f82f6 0x1e4e24f87928cd7))) (q (q (w 0xc42422c95b1069 0x2e2a105c20b0422 0x24ec4f3484d94ee 0x19ec101485393fa) (w 0x17943448ce30e36 0x4745e5420396e6 0x18dc5f282c28cf7 0x2166096883c8587)) (q (w 0x2492433c49f0c75 0x3be400348698472 0x38a44928dbd0286 0x16ea435c0bb02ce) (w 0x9ec3ee486f8ba2 0x21c608d80ba84f7 0x210243bc8690175 0xd6c114455f8abe))))))))) (q (q (q (q (q (q (q (q (w 0x19ac441488b844e 0x223e096879c8cd7 0x1fb2448c16d0f8d 0x265a007c00f02ee) (w 0x9ea19ec79d067a 0x34f405d47ed82da 0x126a457c1d3112f 0x50c05d48bd8cbe)) (q (w 0x1e463c8857a8287 0xe2a204c1770811 0x8042d848c98392 0x164c2cb819f0986) (w 0x176c592865305fe 0x1d6431285928987 0xb2c2ad84c307c6 0x25ec39d875705a6))) (q (q (w 0x118c757860f016e 0x59c1af841c8597 0x76e06281da85a7 0x19c220ec1271371) (w 0x22ea261c0170032 0x1722023c0470092 0x172631b861b0bd6 0x1eb22edc24f0555)) (q (w 0x130c1cc45eb9b7e 0x87c104815d0dca 0x1243d6879f024e 0xe943b483510dce) (w 0x116c3d780890eaa 0x21fc20a8a4d08c2 0x9fc33287ad093e 0x374407421f8bd6)))) (q (q (q (w 0x384c18f8e150e06 0x37921ccc637025a 0x4240be42ad855a 0x1cca084c7a907be) (w 0x2ea0bec63713a6 0x5f41ab83a597ba 0x1a3459b811d00de 0x37440848c9d1372)) (q (w 0x127c22c863711c6 0x305c10f85eb0f5a 0xf1430f40898112 0x222084c63705ce) (w 0x2014044421f88ca 0x3ada173c27f0cca 0x4241568c950cf6 0x19941738841037e))) (q (q (w 0x22460b845904fe 0x22d2084c21f10aa 0x5f40c642ad859e 0x4744d889eb1796) (w 0xd3c420824501c6 0x116431b82e7082a 0x42441580e9182e 0x5f662b821f0112)) (q (w 0x1b432f84a50935 0x1b243b382db05ae 0x220c18f860f1222 0x190c42a8c9503ee) (w 0x21d43f784590c6e 0x5f4044845f08d2 0x262c10f8841182e 0xb6e10f80891082))))) (q (q (q (q (w 0x20ac13182ad10a9 0x47403783a4855b 0x9fc33280e30dd6 0x18b41568c9501c7) (w 0x22416d81091056 0x22662b821f02fa 0x18dc4e981570c3d 0x7ac3748dec8213)) (q (w 0x216443f41578c6e 0x22625d808882fb 0x9fc37c80e50fbe 0x2fe05f80ba843f) (w 0x1a742e8840f0d5d 0x22d437d876115ca 0x4ba156c2df04d2 0x10bc229849301ce))) (q (q (w 0xa1c18f85e10822 0x39c156884081cf 0xa1c32f819f0ea6 0x1be438181cf0402) (w 0x2dc30888931222 0x1fbc10f808904fe 0x215444082df10ea 0x2ea073cc5700b6)) (q (w 0xbc4089412f8dde 0x1bba089c63704fe 0xa1e05d88cf118e 0x20ac16a80e90225) (w 0x87c044805b1102 0xcd415940e781ce 0x39a156c34d01d3 0x1ca43de40e78976)))) (q (q (q (w 0x1ea404487ad0296 0x39e25d80e70297 0x8365b9820d1d49 0x322023c04702c1) (w 0xb5607380c98c6e 0x17b216dc5c501f9 0x1be44dc84530916 0x9a45e542e784fe)) (q (w 0xd5c4dc811d05ce 0x12ec044863705aa 0x187216ac21f01ca 0x4244e98433090e) (w 0xb9c36d8633023a 0x11ec07280890c6e 0x39e10f84bb01ce 0xb5402d80e31055))) (q (q (w 0x18dc073835705ce 0x12ec044821f01ca 0x2263c9885080b7 0x1c9c071c1ad0551) (w 0x39e1cd862681cb 0x87e11d82390c0d 0x2fbc16ac3cf0141 0x88c2748b5c85e3)) (q (w 0x51a1a6c1dd1c8a 0x20641ba801b0d26 0x9fc2f2866f0df2 0x16c25d8c568037) (w 0x226044884080b7 0x51c1bacda50a0d 0x12ec02d814a878b 0x52e4df8d6280b7)))))) (q (q (q (q (q (w 0x1c9c03782c7134a 0xf7e02d863702c6 0x379c4d28a3f0295 0x1c9c469806f058e) (w 0x2ec0dc805502c6 0x3a620a5c63700b6 0x2134775888b07a2 0x6e420a814b01ba)) (q (w 0x64c171414b8176 0x170437184e70aa2 0x379c1bb801906d2 0x10740378041023a) (w 0x1bac55b891713d2 0x2ec0a5897701e6 0x1994317862d0a06 0x1054757874504fe))) (q (q (w 0x215462a88928297 0x1bac31686b712fa 0xb8e415827f0cca 0x8ac74c89cf12c5) (w 0x222c060889307a2 0x2e2c4268039058e 0xe605d80550372 0x1d1449b801b05c5)) (q (w 0x268c06e80391d5e 0x398a01cc14b0a06 0x336c121828d009e 0x1f643328e8903be) (w 0x3dc5c3894d1986 0x2cc4157827f01ba 0x6e47868b8b1902 0x16c05d863705d2)))) (q (q (q (w 0xa54190404f8072 0x1a6a0a5c58310da 0x2820dac1b5018a 0x2bfa084c10917ba) (w 0x2c941a8869109c6 0x172430f852b0ba2 0x16c31b82eb1b8e 0x1d1449b860f0e76)) (q (w 0x3b7c2b241df9d5e 0x8941108213058e 0x77c05081e10452 0x52c42c83831b0a) (w 0x140c31b854d0b82 0x1bc4dc811d0c5a 0x1bdc5e4414b966e 0x164a109c53f034e))) (q (q (w 0x14ac2e8863f097e 0x371c2e4861f0ada 0x16c31b82eb03be 0x116c22c860f0e76) (w 0x64c37241df88c2 0x28460c81ad0556 0x1adc6c2838303be 0x2cdc03789b90c5a)) (q (w 0x116c230814a83bf 0x84c0ef414b88b2 0x1bc08488e10296 0x2ec4dc8b37023a) (w 0xe422c804f0a06 0x205447381608073 0x9fc38186650f02 0x36143708f028297))))) (q (q (q (q (w 0x15340a5811d02ba 0x3c4076827f0cca 0x12420aec0f30fc6 0x1da40a381df872a) (w 0x20cc6d282090a0e 0x1f8c415846102ba 0x112c07980ed01e2 0x1c0c05d89370072)) (q (w 0x13c757874504fe 0x3cc00d882a8073 0x1d1401c89371346 0xe6281804f1d5e) (w 0x3622027c33b0809 0x154413415d85d6 0x84e231817b0de2 0xd6c27385ff1dd9))) (q (q (w 0x208c4cf82270a46 0x1fc02d86370372 0x242427385288443 0x27a46f381ad06c6) (w 0x3cc3788ca71912 0x84c110809512fa 0x9fc37c86371c7a 0x2ec03f862d0d6e)) (q (w 0xe420a892500b6 0x157c470874a8427 0x5ec15781d3048a 0x1540dc899f1902) (w 0x88602d80bb05d2 0x157c08489d51c69 0x1bc41a78459049e 0x84c110809501e6)))) (q (q (q (w 0x9fc37c8e290c6e 0x249402d80bb00fe 0x1da201cc039082a 0x33204ac4c103be) (w 0x259c3ef40cd8476 0x3cc6ad86ee83bf 0x209407980888427 0x1bc44540899bce)) (q (w 0x90e0798dc48443 0x3452146c6370a81 0x7841118229079e 0x8a663f83ba8447) (w 0xa564e483cf13f5 0x452091c1330245 0xf1c5fe411585d2 0xff44de8ec31576))) (q (q (w 0xabe05d807f047a 0x46e02d8eed0235 0x150a190c0f30bb5 0xbac206861f0a8a) (w 0x16c31b80a90caa 0x16c7768c3c86b7 0x309c403820c86d3 0x3bb432a43bb88c6)) (q (w 0x290440443c780b6 0xf4602d863712be 0xf42202c4630e51 0xf4602d8637101a) (w 0x7f452083990179 0x101424f836905d2 0x10541e3805b0c6e 0x2f47768c94817b))))))) (q (q (q (q (q (q (w 0x171c5d889d907a2 0x2f602d80bb0072 0x25dc07d80f31a05 0x90c5f4860a86d3) (w 0x22420a8369025a 0x3cc1a74369817a 0x105431b883b049e 0x25544f98826878f)) (q (w 0x340c70980f30e0a 0x105431b83c7093e 0x2f477682f0878f 0xe42e38bb113b2) (w 0xf1a05ec05b0176 0x184c1b4835b0152 0x2ec01c85c71762 0x21021adc0bd00b6))) (q (q (w 0x2f41ad83698a72 0x116410981d686b7 0x239401180d5022e 0xf3c74b89091216) (w 0x7ac5f782f117aa 0x2ec5d880bd06b6 0x2f601c85c700b6 0x158a0f5c1e10451)) (q (w 0x276402d8eed05aa 0x8a629b89768427 0x3b407887e30295 0x8a40968dc501e6) (w 0x7ac109854d0112 0x2ec01c85c7017a 0x1d40a38e728297 0xd9c09582298a0e)))) (q (q (q (w 0x26e420e8b3706ee 0x1c2c37c84571346 0x2094307827f01e6 0x212c42388430fce) (w 0x84c1e342d5882a 0xe42e380bd03d6 0x90c0eb435b8176 0x84c16a835b08b2)) (q (w 0xe42e380bd03d6 0x84c1b4814b0176 0xe42e380bd03d6 0x2ec05e85350176) (w 0x175205ec0390b8e 0x37bc4558e9b048a 0x141a0a5c05b08c6 0x11ca121c0ed01e2))) (q (q (w 0xba431b86211a3a 0x2b9c049435b80b6 0xda602d84590892 0x1da407680f10411) (w 0xf1e00d86e50f02 0x4b4305849f1149 0x265424f8398879f 0x116423188a30c42)) (q (w 0x211c64f82e5079e 0x16c31b885b082a 0x52c06e81cc8733 0x1d1413f866508c6) (w 0x1814449414b9d5e 0x368449a8b830456 0x6b461689d71a56 0x283c74d82c3048a))))) (q (q (q (q (w 0x17944d180dd0c5e 0x162c02d83990296 0x1fa21e7c0bd0072 0x2ec00580a1001a) (w 0xf466d0875e8017 0xd6c1b484e11e22 0x283c757874508b2 0x2e0c6d0435b8c5e)) (q (w 0x2c440d683698a56 0x268c2f280dd0586 0x283c00583cf06b6 0x203413f862f0cca) (w 0x16c05d83990c6e 0xe6601c80bd0b16 0x9fc1e387031b49 0x105444e8847025a))) (q (q (w 0xe444283cf8fea 0x1014455440d817a 0x36d42d4852b0c92 0x6b457a806f0796) (w 0x8ec5388c03041e 0xe413f86650176 0x9146dc4405817a 0x10be02d88490baa)) (q (w 0x13845c18b610b65 0x1d1420a842f07a2 0x6b43178a0f1d5e 0x69402d82e91986) (w 0x1b2c05e84050c6e 0x103405d83990476 0x11ac18f88828733 0x215442088e107a3)))) (q (q (q (w 0x66453043998732 0x85c1e585a6880b 0x8ec0ee8b8d044a 0x1c640f4803c881b) (w 0x7f4600840483d3 0x118c0f482e90126 0x16c0a880f708b2 0x23240a880dd1346)) (q (w 0x10340f4c05b0176 0x3e41ef41fd8176 0xf7e02d80bb01ba 0x2d042758e450fe1) (w 0x2ec31b83df02a2 0x2bc20e440580b6 0x369433c827d0002 0x19c41b384150baa))) (q (q (w 0x1c0c3a28405035a 0x9fc757862d0cca 0x1fbc43d8879135e 0xe6417a81fd10aa) (w 0x7f605e8039053a 0x218a1ccc0f303ad 0x118c04489771232 0x2d442d088f0880b)) (q (w 0x9040e186210cfa 0x199431b8459080a 0x2c7402e80bd04fe 0x16c05d80390102) (w 0x2062120c1fd0006 0x174120866f1732 0x2ec0018081163a 0xe413f86f903fa)))))) (q (q (q (q (q (w 0x45c06e8b368007 0x1bc3f482eb01a6 0x2ec58e800b0076 0xe413f866500b6) (w 0x62a02ec0bd03ea 0xbac08c811701aa 0x335c00386770046 0x1acc33e823d00ba)) (q (w 0x2ec31b8459080a 0x9fc33281fd00b6 0x2f400181f50072 0x13844fa8922800f) (w 0x22605e8089125e 0x8f431b867d00b9 0x2ec0fa81fd0d66 0x2241cc80bd0072))) (q (q (w 0x183c3648b1d00de 0x113c7778eaf0e8a 0x268c13f86f91032 0x7f400386b30456) (w 0x2f400181f50072 0xda42d1405d8176 0x6b401483a10772 0x3bbc1ee805d19ae)) (q (w 0x1c4d185e50cde 0x2ec3178a0f0006 0xe0fe80bd0072 0x9c60c8df51ddd) (w 0xf7434483cb1b42 0x83c2d285a70a56 0xc507823b120a 0x2f401c80bb0c5e)))) (q (q (q (w 0x1d146ce400383fa 0x210441589af1d5e 0x7f405e80390006 0x47403781088007) (w 0x9fc332815f166e 0x9e11d8784800f 0xa63fa8eef0dc9 0x141c3ad839506a1)) (q (w 0x36940e984c3083a 0x200c07986eb082a 0x19944bb803d1156 0x1d1449b827f0e06) (w 0x9d4000405d9d5e 0x20cc53d85d51b4a 0x3cc07680f10fc6 0x2ec02e80070896))) (q (q (w 0x1d1413f870305ea 0x1184000c4591d5e 0x20ca044c46308b6 0x1bc407687e3078a) (w 0xd9c22787030df2 0x268c2f2881906ca 0x24dc01480890213 0xc0fe80bb004e)) (q (w 0x3abc3a2827f0df2 0x2044c0bd0072 0xa8c30083770856 0x175417186f10cf2) (w 0x21e441589af082a 0x1be43a2808910f6 0x9c05e827f1d5e 0xe400181fd0176))))) (q (q (q (q (w 0xf3c1ad814a8003 0x2c7578745126e 0x232401c827f0cca 0x3682001c0bd0176) (w 0x3c1c61c89d71312 0xb0c122828f035a 0x268c2f280dd1d36 0x199400582e50006)) (q (w 0x23243178a0f04fe 0x24dc1e7805b0176 0x2f40008eaf0e8a 0x3c41ba40038072) (w 0x10543af814701da 0x379c0e688ab1006 0x205a005c46108c6 0x142c2868f11089a))) (q (q (w 0x1e8c661852b035a 0x18dc22c800b05d2 0x9fc381866500b6 0x24dc1e7862f141e) (w 0xe405e8eaf0e8a 0x2172005c003034a 0x832044c7f9041a 0x262208cc85f0ff6)) (q (w 0x4644e089010432 0x1384209837d05fe 0xeac3178a0f0112 0x1d1449b85e50cde) (w 0x91449a40899d5e 0xba461c8baf0ba2 0x37404489c30233 0x7dc00589a30bca)))) (q (q (q (w 0x16c05d83cf0006 0x47578745126e 0x19ca001c039017a 0x18dc231803d05d2) (w 0x2e0ee81a500b6 0x6c04481190079 0x77400589a301ba 0x24dc00181e903ee)) (q (w 0x3abc3a2805b0176 0xe05e80390002 0x1d416082c70885 0x1f046d280dd048a) (w 0x205c2ea80ed01e2 0x1c0c31b8841082a 0x1fbc757874504fe 0x18dc1ef82c48017))) (q (q (w 0x232c17485468037 0x174400d81ad0e46 0x10542ea8679048a 0x21e443e89af0016) (w 0x18dc001885510f6 0x9fc332862d00b6 0xe40008eaf0e8a 0x21147834003817a)) (q (w 0x2122005ceaf0e8a 0x6e419885d1232 0x51c6d287e30485 0xb546ce875f102e) (w 0xa42708937082a 0x9fc38186650036 0x40018eaf0e8a 0x19ba00dc039017a)))))))) (q (q (q (q (q (q (w 0x2c00d846107c6 0xc05e80390002 0x26bc6ce88408003 0x3abc3a280011056) (w 0x600180bd0072 0x1a005c5070e49 0x37c4003401b81e6 0x283c31b861b0a56)) (q (w 0x2bfa003c4590c5e 0x6c5f680070ba2 0x3abc3a280bb00ba 0x118c22d846108b2) (w 0xc05e80290002 0x24dc01481090072 0x3abc3a2827f0df2 0x1e00180bd0072))) (q (q (w 0x105417183530035 0xc00080071056 0x605d827f0df2 0x2ec1098bb103d5) (w 0x7d2001c0390b8e 0xff46c080a50012 0x38f2003c05b1576 0x16c22c84630126)) (q (w 0xc9c00380aa8013 0xb0471e82c71382 0x244d180dd175e 0x194433c82450ba2) (w 0x249420a85d509c2 0xc70b8da71c52 0x2ec31b8eaf0e8a 0x40b3803900b6)))) (q (q (q (w 0x151c4c48e3c8013 0x431b82bf035a 0xc43d803910f2 0x262202ec00910fa) (w 0xba44458e3d035a 0x2ec43e805d05ca 0xe443c800100b6 0x176004800310f6)) (q (w 0x360400389b70235 0x9142e8805d047a 0x1fc20a85d50cf2 0x59c05d8e29124a) (w 0x26bc43d88790002 0x3abc3a280090006 0xe01c862f141e 0x35c71e84630de1))) (q (q (w 0x16c0ae80a08013 0xd741cd8d3a80bb 0x116423e80a91032 0xd3c06e805c8113) (w 0x17620a8637049e 0x1742af815705e1 0x354420a80090112 0x2ec714892500fe)) (q (w 0x35c0b385c700b6 0x9fc37c80010006 0x82404a40098072 0xa8c1b386f11b4a) (w 0x10542ea819304a2 0xc06b8da7126e 0x1be400080091c2e 0x3abc3a2827f0e06))))) (q (q (q (q (w 0x238415240098072 0x215400180d70abe 0x249405d807f0012 0x3546d7405d8002) (w 0x35444848e9705e2 0x1242044c07f00b6 0x10ac1a88395161e 0x369433c82510a0e)) (q (w 0x22443d89af0baa 0x27a41b2836700ba 0x3cc3ef841508b2 0x171c05d8e29124a) (w 0x400180d702ce 0x2443c88750fde 0x1cbc13f87030df2 0x12ec01c8eaf0e8a))) (q (q (w 0x28140278b3c8003 0x3abc35e860f0d92 0x2648b88508007 0x352c3e240399076) (w 0xad426e404f870a 0x2261c287c480bb 0x24e18f895d10a6 0x1f0204ac5d30d7d)) (q (w 0x20946c283c711a2 0x208413f87031056 0x29620a8eaf0e8a 0x3cc55b86e511c1) (w 0x1d1449b8821014a 0x105413f8eaf0cca 0x2f66a880a0814b 0x20d441d80510f11)))) (q (q (q (w 0xb9412f82be80a3 0x402d86370372 0x209405887c48213 0x3cc41687e31056) (w 0x336a058cc9b1372 0x402d82eb08f6 0x8ec65b85a68233 0x18dc44583570796)) (q (w 0x11aa08dc1b90002 0xf2c37b414b863a 0x6820abc7210a7e 0xe2c36585f104d6) (w 0xd5c34a823b088a 0x1d420aec0010c6e 0x1f320c9c46311c6 0x42c10141cd8296))) (q (q (w 0x210c3f38be70f8e 0x1f720f4cc9b1082 0x7a40e6814b11c6 0x418580b11936) (w 0x10dc0de85ac8163 0x32045c58b31170e 0x32c38682c7147e 0x154420884f1bce)) (q (w 0x15602d80bb0212 0x1540dc82210f81 0x15605d81090236 0x68413580f71ae5) (w 0x88c1c58c190102 0x6e4084800106ae 0x46e31b805b0176 0x2e2c1ab8d6b1831)))))) (q (q (q (q (q (w 0xba40df834b1902 0x18dc0dc810900aa 0x15602d80bb0002 0x21046f3859510a1) (w 0x25ac18f80fa8297 0x6f631b812d0e26 0x215442c80ad10c5 0x167c1ea40ad837a)) (q (w 0x17440a580ad06c6 0x334c240856b0456 0x10ec040839f03da 0x67406e8021088a) (w 0x185c12f85f5121a 0x18dc0d282e51482 0x2b602d80bb0002 0x379c06587290ea1))) (q (q (w 0x21044238843109e 0x13320a5c0bb0002 0x67605d823901f6 0x78413584450be1) (w 0x67436582250332 0x2ec1ab87c100de 0x7cc44180010c6e 0x11ac03780dd063e)) (q (w 0x52c09687c1102e 0x15405680bb02ba 0x218c0c9885e833b 0x67442b885510b6) (w 0x2ec056815d0296 0x1e2a056c00100aa 0x32c39f8cd102e2 0x1714351856b0996)))) (q (q (q (w 0x116430f87a30ba2 0x127c3aa872907ba 0x210430788510e16 0xd5c02d82e90176) (w 0x32e00080c90c6e 0x1b2c1048769043d 0x9ac3a581a10086 0x3b40788baf048a)) (q (w 0x22643e0881701ba 0x238c3af849d100e 0xd5c0df805b0176 0x32c09680c90c6e) (w 0x40588055015a 0x32c09683d10297 0x1560588055015a 0xc7c3b685491b41))) (q (q (w 0x1540a58854815b 0x379c079811280ab 0x4412884f056e 0x52e471883a8197) (w 0x32c40b82e301e6 0xa3403c81a28197 0x10044ec86131592 0x1e600086370942)) (q (w 0x19a072c6b701c9 0xd5a033c0f305a2 0x431b84a103d6 0x32e02a80ca82bb) (w 0x5c608c81570ca9 0x16c15e845905cd 0x196415541938002 0x306416482cd035a))))) (q (q (q (q (w 0x18b403786b701ca 0x5740fb841d166e 0x18dc0b8819306ae 0x1f9c42180010176) (w 0x6c4283417181e6 0x7dc32c86570556 0xb24166819306ae 0x26e435b80e50256)) (q (w 0x5c4423841d0c5a 0x20f442187e701e6 0x405d8637104a 0x4640ab835681cb) (w 0x277a08cc0010c6e 0x28540c08651005a 0x2964288851316a2 0xbac009847d0c82))) (q (q (w 0x4640d282bd08f6 0x4e02d80bb0002 0x1522016c5370295 0x220c43d814b863e) (w 0x55e3f7887510fa 0x574016817190aa 0x180405d81190026 0x2c402a80cb01ca)) (q (w 0x2a6c4bc40b18002 0x8741ea8363025a 0x3f40e985a70456 0x1cfc672839b0afe) (w 0x2a4320861d088a 0xbac22c848508fa 0x16c05d82bd08f6 0x60607280010c6e)))) (q (q (q (w 0x111426582db04dd 0x8ec4828e611bb2 0x39820c9c0010176 0x5c4301819d8472) (w 0x64c01680bb0002 0x394058818106ae 0x18dc02a80cb0c02 0x2e3c026402d8002)) (q (w 0x37f466580771182 0x111421d839f03da 0x17d406a8eed0042 0x18dc0d28a410c2e) (w 0xd72026c00100b6 0x1560518445032e 0x1946a886cb044e 0x46c0268357019e))) (q (w 0x59c05d8637013a 0x249432880010572 0x1de03c8006809b 0x664138841b096d) (w 0x2b243cb858913b2 0x431b84a10802 0x16c06a81a50176 0xf3))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1826931),(1,309519770349819128640803627040),(3,4888640137822915550668843050475662),(4,1288131756331294752),(5,1625818158386462726),(6,12081004691),(7,657604719695413281),(9,9187519002829309517981),(13,75263860491747876179206176),(15,1013409982253522998),(16,1728663),(19,8892366574258851537069),(20,8486321992267339669536),(21,127005874872384),(22,123160269111328),(27,68007981018575742337949837),(28,1288131760224174112),(30,1116995523670524024),(31,1080944732324888602),(35,10552019549200209526795),(38,1008928924561236001),(39,12766160308987115757622),(40,594266230294919229297446486048),(41,999899734335512715),(42,2609500278415310692136594133504863224321851506),(43,596749967690192573756363505693),(45,1826968),(46,8302007725051442626717),(47,14161649810),(48,9187532513623359103009),(51,2454453842597533743068828454354970),(52,69823841746828046554751146),(53,113648177637708547062825016),(54,63144820787425168969048615455581233184),(58,1254459670602641915910),(59,337600155664732772269125106947270806478990),(60,41210936229538910656276987501750755473),(61,69823841746823647098454080),(66,9187577556224219463794),(68,123707272380444),(69,8486502173637977514081),(71,4612231017211802509372),(72,563012080190840849),(73,37388229089520207599945611088163504154),(74,37783396492969945877372954),(75,8523206506205483950226),(76,136904298930380),(77,123709622419609),(78,123157584338977),(79,9150670556728632590558),(80,98967791960206),(82,8264979114615846518816),(83,1824024376250146892),(84,136903761952921),(85,131948912320545),(86,318525067059603978035234461930717119266848),(91,66527433523256),(93,174),(94,1058444880223805582),(95,136355213959288),(96,12081062060),(97,8892344075504718643412),(98,1823976541990764550),(100,1121518915044155506),(102,1085496718316134573),(103,810745251450986638),(107,12214255649),(108,65289853400927223210492040),(109,534854175943384603354314457224),(113,1396207697464320022),(115,9187582059822303477874),(116,6899870508620455297138),(122,93702598165047054264844328),(125,136354475245657),(126,16174973137),(127,13577312604388663763017),(131,7627097171416228316218063256559649),(132,1040454121751486639),(133,12483526717),(134,1441187618846343197),(136,1116995523670302840),(137,67402079069040153991766038),(138,9187518983037898842265),(140,1121528813870375087),(145,102816485187731),(151,1288158698594033696),(152,2434136759790973803798492227059736),(156,123709957578905),(157,8671005666267070840967),(158,102816619585708),(159,74962034905765480810938520),(160,126453501706273),(161,810745249437327393),(162,1013431972486389905),(163,1747451637511462984),(164,9113777068031323283598),(165,20771621605576233774097302412889178144),(166,136352126935222),(168,8228090130621636223126),(169,9150422813657874776121),(170,66497856892333821558620298),(171,4868357728519060090176055615643680),(173,7626493056676983223126425174900808),(174,8855495628301576601775),(180,842266599142613106),(181,8855491064221560995900),(183,1058469619772547207),(186,563013732679901276),(188,1585329197751664657),(190,102262299656256),(191,74962256072996693952176176),(195,102816418201756),(198,12081004715),(204,94018043199622),(205,98416089710726),(206,8671005642625088069777),(207,14905419600110310195234),(209,99515601338502),(211,9187564043225642967215),(212,1008886590141939745),(213,194621209362531),(217,247604330274300416515931127814),(218,30829084315358019092299782),(219,129207717257351),(224,1035949974046195912),(225,126456052375686),(228,12550856839),(232,1445724207648178236),(235,119309226369078),(236,30225285546889652440727562),(237,32038157726939636452900870),(239,231454915887126),(241,102816418078859),(242,8670811987840976789619),(243,15503515783),(247,1288161447306788976),(248,8670987639222433071242),(255,114859537981668596111482906),(260,1841990940500246534),(261,102816216883354),(262,299616249814161659403000102944),(266,102815948218510),(269,72846488553457116522037415),(276,479136349998602960987843895492133741740038),(283,277328793864097631546246447120),(287,12483526720),(294,136123747942639491146247041674997001175046),(298,11289668611578937106450),(299,282280554095039643588122443794),(300,34456525915544701768908806),(302,9187564039927510597789),(305,102816485367922),(306,132506252443864),(308,102816619585650),(310,9002857887516289294450),(313,15503966322),(317,1117024659453141020),(319,428),(320,1058448728716075162),(321,67959316865511071794822338479277752352),(322,2515288693821595278891962281033762),(323,8670811923511693991968),(324,4612203982966097403930),(325,1085491220154237070),(329,7969808679346279465096),(330,1058468520663572653),(332,544998778978123801),(339,2398342472750273396758),(342,8375664078812259500146),(343,1117025214511440017),(344,15100747921),(345,846779546028163186),(346,123709890822301),(347,1116994974383554617),(348,10469916705),(349,11585073224685896048666),(350,1121515066619011186),(357,2535600816101957642313830513262625),(361,7785215132321589559329),(368,118479157797546218477649944),(371,1008908577018216470),(374,127005405356167),(377,1085497817425354950),(380,36573585126059736060846112),(381,7505387926515887301920928452657211),(385,1108009767442727026),(386,16711925874),(389,122606016413760),(393,6936818045462168944774),(400,1396179110363324454),(402,797233351043711040),(407,277331515939561726011110653986),(408,1396182409300860978),(411,767609269047080292743284875286),(414,34759015656392787813941270),(416,4612203994514123972650),(417,1441187618913452064),(418,10201727009),(419,1441187618644951072),(420,131956294418465),(422,6899870508621059113074),(424,1747451636638908488),(426,287),(427,135252011221106),(428,1085491220153868441),(430,14228791441),(431,7859263322892843270280),(432,136904298438801),(438,2213875032562933694490),(444,102815814008966),(448,1035949973643051142),(449,131953878499355),(450,123707273224246),(451,12081004711),(452,3691249690),(454,124257364795506),(455,8154420248466060157078),(456,136349643374625),(462,1121532112673710297),(465,68727597850722),(466,102815948292238),(468,13429788193594314154028),(470,2250768520160596983833),(471,4612122911575667638294),(473,9187491980680044454033),(474,15772434571),(475,1414199006833631282),(477,106389936756122144324722720),(478,1117025214175879373),(479,130307833036989),(480,10552375365462783164430),(481,108207716328559133046915136),(484,2398346976348357214230),(486,13355384887),(498,20771641853318679663110293528640749585),(500,30226687643574785622474768),(502,123709823385753),(504,1085466478256726191),(505,16711950450),(506,1085496167956553870),(507,3547423),(511,11745329185),(513,1058472371168616587),(515,1085496714558021798),(516,9150404794861318774817),(521,63228496027733),(527,9187564039927511089312),(528,9187491980683266064544),(531,921139219441970303187357696050),(534,16577388658),(536,544971292731113504),(538,16712130674),(539,810745251450986635),(540,1013431976445845649),(542,136355885293683),(543,4543715367559849150847873566507144),(545,62126769504273),(546,15705358563),(547,1035930730847658123),(552,2398328957551801221134),(554,8855495628299160641650),(558,111608819769441),(567,15052993577442018426905),(570,11806461178465904492561),(572,1013431976445870237),(573,136905640812658),(575,1108019663919792242),(576,1108019662846050418),(580,74961702850853658038632600),(589,1837523629186318408),(592,129208120270962),(602,7718240311),(609,517972787932028935),(610,32989308600346),(611,1080993118353334442),(612,1585320401323098144),(615,72846414527759804796338321),(617,1035951623917617313),(619,1693472765024043112),(626,194621209395299),(627,15705333875),(628,842271545871089778),(630,72542411883648703992881184),(631,170161124172583240076370522944585802842146),(632,579425459811377948705126555745),(634,277330306866150144393750085666),(637,4464621025926280831008),(638,56826191963904516446953612),(639,4464404832802530656270),(640,13577600841912312234087),(642,35738154893360),(643,1751918947952836614),(645,57181517660198),(652,97311141593120),(654,134705409581170),(656,136904701657289),(664,113652235457531251960594505),(666,1080993118353318063),(667,3959873568),(669,135804921208946),(670,891425031574052344718489354278),(675,9187586568372216447160),(676,20771621605576233774097302412956287008),(677,136355549880520),(679,170161290386944800003544725980745203728416),(684,1693419987324829752),(685,1693419988130267224),(686,72846267156486791007436975),(687,123157785034785),(691,71335294326891244839903407),(700,277331515939561726010775109666),(701,1693419988130267192),(702,12766038689804729327642),(705,1121530463808970968),(706,1121528812595183789),(707,1085496168627806416),(710,450647957179637375412354629649),(712,72845971922998924680749198),(713,1657386792527921232),(714,4612208495364301062176),(715,1657386792527921200),(716,129205166882958),(717,1657386792259289136),(727,117578587760863920963895313),(728,1711436585126035516),(731,13651707586425211207696),(733,1711436585663037500),(734,1711436585662906428),(735,846779544820039794),(737,1117028512710443123),(738,136905641074802),(739,15436898419),(741,4612172457770182328380),(742,9150684067525970772082),(743,1108009763550158962),(746,1666395091227172914),(751,13724918087124272185396),(753,10884029392041627942946),(754,53332488683552),(755,9150693070327313481842),(756,14899667058),(759,309521584070576447957808676896),(761,30790016974870),(764,842273746773524594),(765,63140865398124028221031242144504447048),(772,34714767393886764328940354632340517085829843591202),(774,5906153527),(775,413),(788,563013179299782682),(790,432),(791,420),(792,424),(794,114860719424487788795879453),(797,563016481593196636),(798,36272091640008665385730100),(800,1099002568859394162),(802,1108009767711449202),(803,8539503546210894024999371931050022),(804,517972787999858726),(805,2535600816101810032318700593831970),(806,37783396411922745173442592),(807,222653386547206),(808,1187983),(810,102266662387770),(811,14315123789751604543522),(812,2312442300355490579888528234397714),(813,299613227610234533879222730786),(814,62476251402708055010567875211961892898),(815,15089887040847405711394),(816,3449143),(817,3481969),(818,3514655),(819,3547451),(820,11806208973589042167833),(821,15033401377),(822,1277985),(823,53332220182560),(826,846779544618713202),(828,63779392733266),(831,3383583),(834,563012083009781840),(835,292766414593589277),(836,53332488618016),(837,14499591230488700059682),(839,14794739135668052885538),(843,846779546565165170),(844,1414166021082071069),(847,32040223802816536584192010),(848,32439284269081),(850,123616834470152191827386402),(851,3186995),(854,123709554950301),(856,3039543),(857,1035927981665935530),(859,3547447),(860,206716307021912),(861,14942425704640249831496),(865,284756435243629658348332335110),(866,132506050494497),(867,4612208489316382900256),(869,96768768712843),(870,15053106169082507141192),(871,13208413748962376736809),(872,1751930493898776586),(873,3547457),(874,4611978784842451255321),(875,11409866887),(876,3285329),(877,1121511768487010418),(878,1751932692922064902),(879,63140865388219903370051416335550390344),(884,1103511113872875695),(885,157233854021646),(886,32989308665882),(888,188022394601527),(889,157787636858906),(890,6174687258),(892,3514711),(894,1612416773058781282),(895,1013431976244936864),(896,1562815598869045303),(897,3514715),(900,129205167079578),(903,1441187618913443865),(904,3758546994),(906,85766269313052),(908,1116972981198831736),(909,35738154827808),(916,68725987016736),(919,3416427),(920,3481963),(922,72845455256526777952116878),(924,277331515939638287204775952418),(926,1121520564311597170),(927,131957033582792),(928,13208332681418425622535),(929,1008906377995141152),(930,3416435),(931,3449203),(932,66526963564576),(935,276899572657911084732245871725231149004965029429477410),(938,68725986951200),(940,66526963794000),(942,157233854021661),(945,17780452833154253255857309269333590034),(946,16711925943),(948,1837523630058840140),(949,16712130787),(950,37783101264017565820608544),(951,1053964372555694278),(952,435578046327251259143184955956725259902982),(953,13872496542763753201752),(954,11812520071),(955,126456388042891),(956,614054529363309102598229131288),(957,8855473049823051710520),(958,190223229730875),(959,74962293200719307437859016),(960,53331481591834),(961,11806208971389213605905),(963,2535548817784198423395765091368994),(968,63145956778113885530151118148204986424),(970,1121520566325100658),(974,517946946456313882),(976,98967590469656),(981,8670987650767372279922),(984,6287836686233079832536956499279882),(988,32989308600349),(993,12550799499),(997,170161124192880507379636556270046649131042),(1000,123709823385745),(1007,188024206589974),(1008,56221765744870032618553370),(1010,819735405792378934),(1014,9150666010240131538977),(1017,74960116079530312219459616),(1019,7627097171416228316220263823319101),(1022,37783396497502685851615297),(1023,369333656042602522),(1024,4746390874520297897741140134936594),(1026,157234122457113),(1029,1085493966584332461),(1032,247613398103517339262421909510),(1033,9113745537884249538656),(1034,190223229730842),(1035,3959685142),(1037,3579082729849386254368),(1038,40877594686560804130981807289771950112),(1039,12550758539),(1040,203417369329699),(1044,132506654793873),(1047,960679253881880512021227913248),(1051,6936818041062914310258),(1055,2398328957551801221142),(1062,1040432131384664214),(1068,12482773019),(1072,96720965439677298989531168),(1075,563016481593196641),(1076,1008903635055517729),(1077,67706487415416785820459041),(1078,1121528813870317752),(1079,1711502556964683836),(1080,12081037484),(1081,74962293200719308377424070),(1083,123157181997089),(1087,7718273050),(1091,842258351462817825),(1093,98967791911054),(1095,63225945612343),(1096,837755296960430113),(1097,35737886392352),(1099,16174629009),(1101,1017936123883069554),(1104,517946396431958042),(1108,18943791099827918869356493720864964640),(1111,16174424107),(1115,2147721230),(1117,58830449360938),(1118,247613398103517349159771635746),(1119,196819561537571),(1121,1053964372085424266),(1122,1396179110363332663),(1125,9150621011627119288416),(1126,1080993112984207494),(1131,1585333595798208544),(1132,1058467971981500561),(1133,1745010702),(1135,596758433233301074223644999712),(1136,123157785346075),(1138,1058448728514551943),(1139,32039338462675541940101126),(1140,13651644583309428129842),(1142,8634112118189757825074),(1143,1657386792527667271),(1145,6899902032168378056819),(1146,199018853261347),(1148,594245071879327059109264850984),(1149,3481959),(1151,14020088509751536082989),(1152,544999334170386520),(1154,126456052449450),(1155,128656485195914),(1159,508942496047562769),(1160,35738154893344),(1163,157234122645536),(1170,15033565217),(1172,1020099166546597742856454406176),(1174,1013431975237787790),(1175,96723216208173269390852128),(1176,1121525514999775346),(1179,24831221861),(1180,29319845722916825407553568),(1182,725165861937872960),(1183,1121528814205984944),(1184,28723617905),(1186,126458870415393),(1191,235849204031520),(1192,11806479223652350337056),(1193,1121530463204868210),(1194,3383643),(1195,563012083009683516),(1202,1292563332980850710),(1203,3449175),(1209,100065961238662),(1210,1711502556964552764),(1211,1117015865104736310),(1214,1117015865104793657),(1215,1585381974309830688),(1217,517973337956999210),(1219,12987070844371908952093),(1220,108203325485551235583762470),(1222,2015457),(1223,3416411),(1224,67103057730440979448217626),(1225,9187577554574280925337),(1227,517946396499173398),(1229,96768433021074),(1231,1040432130981970062),(1233,7718240278),(1235,114859759342597481028821024),(1236,594266229594006014790428229686),(1238,32040223946946570214768650),(1239,8634112177563386011744),(1240,123155772080155),(1242,8892344075503913009312),(1244,2147696662),(1249,136347495702621),(1250,11409866894),(1251,15033663581),(1254,1053964371884097674),(1256,130307833036972),(1259,136354475212893),(1261,55616491349509745386061958),(1263,8633913992245169733770),(1267,11806461178467179749408),(1268,5503500310),(1270,702628070041321532),(1271,9150666053121085014076),(1275,123617277192009961460531234),(1276,16174686353),(1277,103915594293390),(1278,11585073225236054728730),(1280,13355960682153647882282),(1281,562985691509047338),(1282,562985691509030944),(1284,14020088508102268911676),(1287,3449191),(1290,131953543487632),(1295,1053968764360220736),(1301,1441187618913386528),(1305,1013431975439237276),(1307,135805391413449),(1310,157232310468633),(1312,1107986125795041427),(1315,563016481593032760),(1317,8892344075504718160017),(1318,68725986967626),(1320,13356005721448725102666),(1323,414371851607998486),(1324,1121530463204991160),(1327,102816485294234),(1329,1288061931168702486),(1330,563016481593065532),(1331,1558314197057093658),(1332,122059750596747),(1336,9150670557827942441133),(1340,563013732679901244),(1341,100067639132214),(1346,75263159357832243644145800),(1347,414376250661453846),(1351,157239759601690),(1352,9113741038131101425834),(1362,9187586568370404130969),(1369,68727262158908),(1371,157233854021658),(1373,1085463728873414798),(1375,13208413754460270772294),(1377,16711999710),(1378,414376247842521110),(1379,2312442299146564760276648040136722),(1380,1108012517094187143),(1382,170428060852274),(1385,129205166981262),(1386,9113745541183993151688),(1387,190223900885021),(1388,123709823844512),(1390,188029843685398),(1393,15503966391),(1398,534850550051355962556565028998),(1405,307042983687456028022492430370),(1409,14564352146),(1411,1117019159747502185),(1412,896341132625904374340834295882),(1414,1121532112740901034),(1415,1630361895557636173),(1417,1053964371884335246),(1418,136355885252797),(1420,846779546028187787),(1422,8486322025257252274310),(1423,96718677800186443045756969),(1424,544997684231733304),(1435,2147663886),(1436,1630361895557537869),(1438,11806479192865622130720),(1439,8191178623677325320289),(1442,70730646949638243274047622),(1443,8892398124748231852202),(1444,896312544523829383),(1446,124807925784691),(1448,8633913992795529773222),(1457,1035949974650224842),(1459,12684992654),(1460,1112512817783898257),(1463,1085496168627699915),(1465,28723388481),(1466,1112517215025447111),(1468,103366643761299),(1469,11437526317883373985814),(1478,1085470876840091821),(1480,999920627271442630),(1481,129204025663563),(1483,11437499272096421175334),(1485,122055320805451),(1489,128108541304966),(1490,129207784546474),(1491,15772115115),(1493,13577366650333239771216),(1497,68010268680585699823026331),(1504,103366643810474),(1505,12081004608),(1508,1085496168627437740),(1509,102816283992218),(1513,846779545692635279),(1514,102816753819818),(1519,10469777501),(1521,1121528813467541680),(1526,8634112154473641828406),(1528,14832705692),(1530,127005405601927),(1538,13577348635934797389872),(1541,123708615549073),(1542,1116994972370542650),(1544,136355549880529),(1545,9150670556728430928048),(1555,1585335794821431328),(1558,9150670556728430821548),(1559,1171591),(1570,85772310077578),(1575,15235186860),(1576,9150666051479267631279),(1579,15033630753),(1581,30225396254380090508771338),(1582,914334090999971996),(1591,842270998598623371),(1602,132506722246832),(1604,11437499272096421175318),(1608,846779546028318867),(1610,123157383315552),(1612,544988887132012576),(1613,12483526683),(1614,12215058455),(1617,102266795671575),(1618,28455182449),(1619,170428060852262),(1624,1035911484024561697),(1637,1058442681200550027),(1640,12987070839973862440977),(1646,9187586568371209437337),(1647,563012083009732650),(1649,53330676514872),(1650,132506923409578),(1655,16711950519),(1664,13872496542763753201720),(1667,1860055372090916890),(1674,129206173704365),(1676,71031291808897980798419078),(1682,1107989424464371878),(1685,53332220051488),(1686,9150404801458388541468),(1691,11812520078),(1692,3288653839),(1697,238047958663194),(1699,96218677297287),(1700,157239759790112),(1704,1058442131310518414),(1705,842269349196734606),(1709,157787636826134),(1711,11543740469),(1715,648580475258642513),(1725,10470252679),(1730,102266795638811),(1734,8264983604474263158880),(1742,1666395090622832695),(1743,1085496168627544240),(1745,85768417288256),(1746,190222692925451),(1749,1288061931168702478),(1750,123155772473377),(1754,1288131756331106318),(1755,544999334170386529),(1763,12483264539),(1775,1058472371168862347),(1776,8117288054694178029595),(1778,842273747645841542),(1779,1117015865373171770),(1791,129758144512187),(1792,1058470169864003740),(1794,13356005721448724906026),(1796,9187591041181961060522),(1799,517964538642169878),(1801,190221686292539),(1804,128657893703713),(1807,85772108046369),(1810,8670879544034477555811),(1812,15033663521),(1814,10469998625),(1815,6899875013319594303622),(1817,1022419930287661190),(1819,1080992568462647392),(1822,136354475212833),(1831,11812552846),(1835,16174686381),(1836,157239759552534),(1841,1288131758478589974),(1842,10470162465),(1847,10201784459),(1860,806240551976616082),(1864,74961887318280646809100352),(1866,66528306159680),(1867,71032878246906568029356166),(1871,369333654096363534),(1872,129205234262170),(1875,11812552870),(1876,9150638968851158327395),(1878,995381289220644998),(1879,416),(1885,12550774955),(1892,1117024661197946937),(1894,2312442301262406305528384630046738),(1895,127005338452103),(1897,8486524694388450672815),(1904,96718677800160054364004384),(1907,32040223946949318993838090),(1908,71032915126884466322251910),(1909,111834013960417611940257874),(1914,1288061932712230941),(1916,435807790716356108556700885127),(1925,1612345298024603689),(1928,8634112156672665083962),(1931,131951059927073),(1932,544998783004926007),(1934,1288131752304762912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2452350 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5d416586050225 0x2ac24f87eb10ae 0x3cc000817b08c6 0x1adc11583368163) (w 0x18b428284c50cca 0x21544be831f04fe 0x19ac03c8e190162 0xae40b380bb00ee)) (q (w 0x4b449286510002 0x35c0798e3d0abe 0xd7203bc02d009a 0x5640518973071e) (w 0xbbc03289fb029e 0x89c04b838701a2 0x1dc0678bf5044a 0x415c81670176))) (q (q (w 0x13402d89250ca2 0xabc0034077805a 0x14b416540078176 0x5ec05587eb10ae) (w 0x236c69c864680f3 0xc7c46585050c5e 0x1e442a897d10fa 0x3cc71e80010c6e)) (q (w 0x1c335894501ae 0xae40b3804d00ee 0x4b449286510002 0x255a003c02d0abe) (w 0xfc42a8499063e 0x6a4335806102aa 0x2fd403289fb0d96 0x57406783571c32)))) (q (q (q (w 0x2ec31b81190026 0x249432882b902ce 0x1c016855f025a 0x8f42ae40138002) (w 0x190430e835d0e7e 0x11ec175848508fa 0x16c31b80c9057a 0x1540e1403f8002)) (q (w 0x3be40328d510d96 0xfc0678357044e 0x249432880070026 0x18dc01681670572) (w 0x1e000805b0176 0x1a407b80810331 0x9a40e485f91116 0x16c0dc8109071a))) (q (q (w 0x1d743ed40138002 0x18b44bb846307ee 0xae400989c70bca 0xb605d80070002) (w 0x1c1201fc18b13b5 0x1364bb84951a86 0x132438589550929 0x341c41d404d809a)) (q (w 0x237c2ad82d10eae 0x174402689d708c6 0xe4c1d0805f0b9a 0x1684295892507aa) (w 0x6ec293823d0b3a 0x4741b7808317ea 0x12841568b19106e 0x98c091833300f6))))) (q (q (q (q (w 0x1c00986371136 0x13605d8001005a 0x1341ab83351719 0x2ec00380010c6e) (w 0x241c1ea404d805a 0x6ec2938c110a96 0x2c6441b836f0106 0x422a86370666)) (q (w 0xcd4767883680ab 0x18dc1ab805f83ba 0x13402ac0550002 0xb600380bb005a) (w 0x13600082ad1135 0x89c01fc07f007d 0x144c18b89390456 0x271c002826d01a6))) (q (q (w 0x8422c8b030c3a 0x226c15e847b05d6 0xae400386370db6 0x2ec01680010616) (w 0x2074186406180b6 0x254c163851d1796 0x415c86370c42 0xfc4fd406583ba)) (q (w 0xc3462281370172 0x296428e8bcb18de 0x1c5c3698861058e 0x144c03284590992) (w 0x3b3c18582b9069a 0x431b835703ba 0x16c05d8061138e 0x1e5201fc007005a)))) (q (q (q (w 0x16c08080db06be 0x173c0b440658002 0x1902034c0010c6e 0xec032843f0c32) (w 0x77403481010316 0x2ec000863706ae 0x354a01dc00700b6 0xfc290803b0ca2)) (q (w 0x1841ab81dd1d9e 0x1c05d81150c6e 0xee000802d00b6 0x1b6c0918b030579) (w 0x2ea01fc00100b6 0xec01f835700be 0x40168637000e 0x4dc0a88446805b))) (q (q (w 0xa0424080c70042 0x226c13184450dd2 0x402d8637034a 0x1a5c14a84448043) (w 0xee0ee8001071a 0x82c1088c91026d 0x77401d84470d66 0x84000863706ae)) (q (w 0xb4010c0070176 0x98c1998ed280bf 0x5fa030c0011136 0x118c64c85e51ace) (w 0x32444358027007a 0x8e411581e3066a 0xd5c0ee803b0d66 0xb402f80610c6e)))))) (q (q (q (q (q (w 0x402d80bb000e 0x224c00d882680cb 0xb1c11581e310d6 0x2a40138c910a8e) (w 0xec3598d150736 0xcd4186851d088a 0x17c030835703ba 0x1c02d80bb005a)) (q (w 0x6e03286370002 0x199455b80511065 0x8e400d87ab04fe 0x1acc08e886b0456) (w 0xec1598c91004e 0x78c1ab81dd066a 0xb402f80610c6e 0x402d80bb000e))) (q (q (w 0x18dc07483568037 0xd543ae40278002 0x1c009882b0f9a 0xb600d80bb07fe) (w 0x8ac11e8925107d 0x4744be805517ea 0xccc026803f106e 0x4c41580f310aa)) (q (w 0x6c05d80070002 0x7747674001805a 0x40138c951b1a 0xb400d80070176) (w 0x2ada009c0210003 0x6b412280f312ca 0x351c186882b10d2 0x77419a803b0d66)))) (q (q (q (w 0x9c64a811d1b1a 0x4c05d800700c2 0x20d2000c01b0002 0x1f8c41288330296) (w 0x13ba003c827105a 0x178c07a40138f96 0x625d80008037 0x222a010c6b91129)) (q (w 0x17a2013c1b9109a 0x1bc013402d8002 0x19944dc816101ba 0x4571403b84fe) (w 0xcac23b84f4807f 0x24444498a470af6 0x1d5c3f387a702a6 0x13642785d30c1e))) (q (q (w 0x27f2028c0f3104d 0x218c41c88b9063e 0x16e000827280ab 0x29202fc03b0175) (w 0x379c39440618a06 0xec0968dc711c2 0x254402640658176 0x4b46e38139109e)) (q (w 0x140c01d802b1936 0x431686d30b16 0x214201dc0650176 0x13642782b7148e) (w 0x245c3e381391819 0xe40278ad70de2 0x199437c80a5082a 0xec757827f131e))))) (q (q (q (q (w 0x18e201dc0010a06 0x26441ec404f8002 0x253c36040658002 0x156096883900aa) (w 0x1c4039827904b1 0x244459b89b90be6 0x45c8876e80d3 0x401d827280e7)) (q (w 0x220c033883a8077 0x19e45c889901f6 0x401d88290d89 0x238418f809480ef) (w 0x5ec2af8e3d0cd6 0x1e9c24c8f1880f3 0x1e415884d90722 0x1b141fe816702e6))) (q (q (w 0x401d807701ae 0x1bc1b18e9e80f3 0x20541c983d707a6 0x216441e88630e02) (w 0x1b141fe841500f2 0xec03b80d701e6 0x1cd4267403b8002 0x16a03bc07f047a)) (q (w 0xff403b403b8076 0x1e6053819e80ef 0xfc41a8ec909d9 0xf9c494407b8076) (w 0x15844cf4081846a 0x302c628807f09ce 0x18601f80608107 0x1f4202ac055109d)))) (q (q (q (w 0x2a1c64d8499030a 0xd8c20a80f30ffe 0x1fc60583d90726 0x2ec221878b07f6) (w 0x18403d8825056e 0x1f1204ac001007e 0xfdc18e8917003e 0x20ea00fc62d0fe6)) (q (w 0xd8c20a87ff0126 0x7c05d807f125a 0x1ec02a8095025a 0x7e0008061007e) (w 0x141a02ac0f30679 0x5943838019008a 0x374258825313d2 0x3bac1d184130b72))) (q (q (w 0x18b41fb8c5109be 0x1c0c24b83a71042 0x4b443f841504fe 0x5ec75787450176) (w 0x18671e855f02da 0x1be403f8add07b5 0x125c35a80bb0726 0x25f407987011912)) (q (w 0x238420a806101ae 0xec2af8e3d124a 0x186000801f02f6 0x20c03dc1390689) (w 0x18401d866d0176 0x1e9a01dc001003e 0x16da041c78b0562 0x93c2048c890d62))))))) (q (q (q (q (q (q (w 0xdac02e409381ae 0x1fc03283d908b2 0x4b405d809307f6 0x35c07987150106) (w 0x5dc0b384150076 0x18400f817302da 0x17c028401f8002 0xee41e8859102e)) (q (w 0x2192015c01f0055 0xec01580d70c52 0x16c00f8859107a 0x1e2c0a287a6803f) (w 0xee00083488057 0x1761c881450f31 0x18c7378d2509f9 0x267c013843700b2))) (q (q (w 0x1fc0dc822713be 0x10c441d40278176 0xbe441d4059940a 0x265a02fc4630bde) (w 0x157c06b897d01e6 0x18e0ea82fc80c3 0x24940b385fd004d 0x1dc05d40279c52)) (q (w 0xc741b6810c80cb 0x1de30786c9023e 0x1f8c13b80af0ec5 0x1dc34c8a63105a) (w 0x1c6c69681cb023e 0x9fc332810b1222 0x1f22049c62d0cce 0x1d204ac83d1dea)))) (q (q (q (w 0xd1204bc0410166 0x40b381390fa2 0x29618e87b88147 0x13c2054c24f0661) (w 0xe9c47340b18002 0x5443f877d01da 0x32619785ba818f 0x16f42dd82dd0e71)) (q (w 0xc7c59e8a0512a2 0x1fbc44088830ba6 0x4b414440cb9082 0x33e18f88b91386) (w 0x1b7a069c84f1172 0x1d54394846d08e2 0x3563078767093e 0x153442188510ba6))) (q (q (w 0x1c2c44c83ba81b7 0xc7c55940dd8c1e 0x195a072c0dd0ba6 0x39406d40e98dba) (w 0x1b243b380cb01a6 0x32e2c5854d0c1e 0x11b423886090af5 0x240439d87570ece)) (q (w 0x211c29685d30c1e 0x1f9c427884b10a2 0x37445c40d39086 0x37624f876c81b7) (w 0x118c36340e59162 0x36c07285d3063e 0x36e065801f01a6 0x8cc21482d90cb9))))) (q (q (q (q (w 0x281453289110eae 0x14b418f87fd0c1e 0x21f444185d31202 0x21043f7888110f2) (w 0x32e00f80cb01b6 0x1a242b883e507d5 0x1b6435d882f0c76 0x36e35486ab0d4e)) (q (w 0x11b432d8b390d11 0x1342bd832b0f0e 0xa7416889e70d9e 0x16d405a80db04aa) (w 0x1d1c39789510a62 0x162c3698757141e 0x19e4307862f1d5e 0x3c44069862d0ba6))) (q (q (w 0x213c4248851108e 0x2ea026c8430fce 0x2a441d40b18162 0x22e431686b70162) (w 0x2a600f80cb009a 0x2c60ea85730aa9 0x32c02680cf0151 0xb7406440cf803e)) (q (w 0x24443b384ab05b2 0xc7c3078a050c9a 0x29c45a840c98ff2 0x15ac05d8001167e) (w 0x28143b3822b0b76 0x22f2069c31f0c1e 0x20c441687e30a62 0xb6416e88ff17da)))) (q (q (q (w 0x283c25584a905a2 0x244406487570ece 0xc7c307862f0c9a 0x33c2e980d30ba6) (w 0x32c026858b0152 0x3e401940a9803e 0xb7c3de807d006a 0x22e404580fb0ab2)) (q (w 0x1aa019c001160e 0xd8c019883b05a2 0x262455f879b035a 0x22cc2708b070102) (w 0x1d5c45288b9115a 0xce3178a0f0c1e 0xa0c2b680ff0d99 0x228c45588b11412))) (q (q (w 0x1d9c39d88951006 0x1fe42a7406b8c1e 0x1384298407d914e 0x1f4047889f11f2) (w 0x16ec25584a9040a 0x1ac2e989510c9a 0xc7c5028b3d0396 0x1d5c3b38a0f0066)) (q (w 0x2a4307862f0d92 0xce065801f009a 0x72c58784251179 0x29944a8853111fe) (w 0x1d9c507872f1222 0x281433c86c90eae 0x183c3178eaf063e 0x220443c88830ba6)))))) (q (q (q (q (q (w 0x21ec42087ef10ea 0x7c0658033135e 0x15541d488ba8067 0x1cdc3a9842705ee) (w 0x1d1c18c831b0cbe 0x8142aa404d8c5e 0x714324406b83aa 0x2444449804d039e)) (q (w 0xd643d9407d89c2 0x582040c0010fa6 0x37c3b880c500e2 0x195c11b85af01c2) (w 0x116421c408f833e 0x8c405b80a98f36 0x224c04780010a66 0xc6c1ac87bd05be))) (q (q (w 0x21442c5810b0632 0x183c36488071132 0x2de000827f0cca 0xf0405280430d3d) (w 0xb743de83590fba 0x244438d82d905be 0x214413f8665016e 0x45a064c0011132)) (q (w 0x32445240cb8136 0xcc45c801f0a9a 0x33e0008a4a8193 0x47c34c82531001) (w 0xb743de83590fba 0x2dc48882d905be 0x2144452862d0cce 0x22e4019801f0192)))) (q (q (q (w 0x81c14240b78002 0xb7419d8c050b36 0x76a064c52d05b2 0x7e4021801504a6) (w 0x298c6d586990322 0x199c13f8665014a 0x110c05440a58c5a 0x1cec08580c90ef6)) (q (w 0x201c44c88a50c1e 0x2a6000854d1166 0x1ef43cd814504f5 0x1c6c16f8235014a) (w 0xcc2a680a91222 0x22cc428801f1172 0x6ca054c001016e 0x201c44c82d105ba))) (q (q (w 0x214418d8319003a 0x2ce42b785928193 0x10ac1bb849a81a7 0x224c3bd8d010d4a) (w 0x183c3ab83190192 0x2624403889910a2 0x229445684e1157e 0x326459862f141e)) (q (w 0xb6416e822f0365 0x324488871b13ce 0x262455f801d01a6 0x2c1c05488ad09c2) (w 0x229444c88071166 0x1b2439d8a0f0e5e 0x7c307862f1d5e 0x23a00ec0b71172))))) (q (q (q (q (w 0x1994096830103f2 0xc7c316866704fe 0x19a459e8a050396 0xd643dd860f0d92) (w 0x213c50280a50fb6 0x42c588951006 0x8ac2958c848153 0xcc0a988930af6)) (q (w 0x7430785d30eae 0xb74257832e816f 0x244438d8a650b76 0x2dc1ac810b0f8e) (w 0x174c3b3858b0fce 0xcc2a680a912a2 0x400e860f0d92 0x15e429588be816f))) (q (q (w 0x8141d880810b4a 0x72c05282df0ad6 0x2cf453285bb0456 0x254405b831f140a) (w 0x1d9c50780a90ba6 0x7c307862f0d92 0x1534019858b003a 0x15ac0e883428103)) (q (w 0x2de00083588153 0x23e0e582d7011d 0xa7408f82bb0ef1 0x1eec1ac80930fb6) (w 0x199c397806b011e 0x24440e586650d92 0x183c270862d1d5e 0x22ac18f8a0504fe)))) (q (q (q (w 0x225440188a3109e 0x162c00e8033003e 0x1a3a035c0010102 0x42c35485bb0ae6) (w 0xb4416e835904aa 0x43f3884302a6 0x15c4587863a811f 0x15ec19584230cb6)) (q (w 0x2d40478911148e 0x1d1c39789510b6a 0x19e436487570ece 0x3c44307862f1d5e) (w 0x174c3f388471092 0x135429584d6811f 0x15ac1fc80010b56 0x1d9c11584990b76))) (q (q (w 0x183c5028a650eae 0x1ac047831f0ba6 0x7400f80330102 0x206402884e80d7) (w 0xdc37684991bc1 0x3dc068824b134e 0x1c6404087bb0ef2 0x20e40c2816f1996)) (q (w 0x1534052800304f6 0x2443cc80bb112a 0x8ac30787670d92 0x8bc18f89110396) (w 0xde458884f140a 0x126c29788ef0a11 0x29e41418b0f0bae 0x22ac2b684e112ae)))))))) (q (q (q (q (q (q (q (w 0x23ec39881cb006e 0x281448886650cc6 0x22c418f8941194a 0x225440188a3109e) (w 0x15d42bb8078806f 0x15ec3fe895105ba 0x183c29686c90eae 0x1f9c423884b1202)) (q (w 0x156a03cc5d31086 0x1fd42c7819f014e 0x20610284f7113e 0x1972047c7fb0af1) (w 0x14b43b988bf0852 0x283c3ab8081011e 0x244416c81cb0c5e 0x16ec1028a650762))) (q (q (w 0x174c18f860f0ece 0x23e2040ca05006e 0x138433c8531084a 0x814040856d113e) (w 0x72c16c85bb0762 0x29943ab8767141e 0x183c3178a051222 0xdc03c831f0ba6)) (q (w 0x7400f806b0066 0x2bc1258762803b 0x2192019c9b90dda 0x215c06a4037803a) (w 0x7443180370ba6 0x1ea2035c58b0a9a 0x18d43e48359147a 0x1c0c3078767107a)))) (q (q (q (w 0x9fc332862d0cce 0x1ac42a88590002 0x217a035c01d006e 0x174c00f885b1b6e) (w 0x1e600e8863006e 0x18d43e4893d08f1 0x1c0c3078767107a 0x9fc42a862d0cce)) (q (w 0x26e408287a90002 0x340422c807910b2 0x216c035885f1202 0x1d5c43180370ba6) (w 0x1ae00f801d0c1e 0xdc0358a1f0745 0x7600f801d10c6 0x199401c8037805a))) (q (q (w 0xdb4488406b84fe 0xc7c09680371072 0x96203cc06b109e 0x329c566812b0362) (w 0x211c41282b7156e 0x2b1a040c01d003e 0x26e437684c501da 0x3b8416e8d85105a)) (q (w 0x20418f8059167a 0x19943308951006e 0x183c13f862f0d92 0xde035801d00f2) (w 0xfd4000877f0515 0x16ea02cc00107f2 0x3b32035c4f909ee 0x198419580b316f6))))) (q (q (q (q (w 0x1e631789110be6 0x295a040c49912e9 0x424f83af1736 0x205c0168050811f) (w 0x7600e8037107a 0x100c1c0807f03e1 0xde000809d124a 0x141c26180f102c9)) (q (w 0x104c12984b10e0e 0x26bc2ea8da50746 0xe4c1d3803710f6 0x19943818747102a) (w 0x18413f862f10fe 0x7c4a285c702da 0x5ec3f78e3d1082 0x5ec470801d082a))) (q (q (w 0x5146584037803a 0x5cc0bb808280a3 0x7401b8061825a 0xfb40518e1e8107) (w 0x20c43f849902ce 0x16c201bc037003a 0x1d02041c4951726 0x1c74021850709ca)) (q (w 0x29c224816506a2 0xf62048c44b08ce 0x41b1844f1cb2 0xc7c45784c48127) (w 0x3892053c9250cd6 0xf5c1b18abf00fe 0x72057c00107a6 0xcfc60240b38cd6)))) (q (q (q (w 0x2d63b98b210c4a 0x119c04883e90d09 0x109420b84a5016a 0x5ec0bb8497092a) (w 0x199430787570e76 0x18bc507827f0e06 0x20c70c40918a5a 0x1a144d6408392ae)) (q (w 0x128c05a846707d2 0x2440258083094a 0x2cc18f84c503a6 0x1c0c053887d0a5a) (w 0x9fc39d87570ece 0x251401b81770c1e 0x1fbc71e8841003e 0x740bd88e110ea))) (q (q (w 0xb642ee87908097 0x7c02881408107 0x12c00e80370572 0x5dc02e40518002) (w 0x7402580370572 0x123c22b405d8002 0x74030804a8123 0x12541c98b6280c3)) (q (w 0x102c06784db0932 0x1c0c15c81670d8a 0x1aa053c00104fe 0x2ce27c84f70fee) (w 0x5dc3cd82b10f79 0x32600e804b02e6 0x33e0f782b11e2d 0x95a015c0010055)))))) (q (q (q (q (q (w 0x20c1b284670c1a 0x2c7c1db864b03fe 0x1bd420b802b063e 0x183c3b387570d92) (w 0x14b445f862d0cce 0x41a015c62f141e 0x119c1f485930c4a 0xac25284a3016a)) (q (w 0x1cec0bd817302ee 0x2cc296860f0eae 0x18405380c9019e 0x12c01b82b900ba) (w 0x1d9c3ab873b00a2 0x7413f86650c1e 0x2aec05d402b803e 0x215404e8e90806f))) (q (q (w 0x15f43ac404b8002 0xff419285a880a3 0x14ac29680ab0176 0x14424f849d02b6) (w 0x1bc1b183650822 0x77c46d860d0de2 0x1c0c025882701e6 0x9fc31787570df2)) (q (w 0x7c42d88590c1e 0x218c42a8463124a 0x28a025c01d0056 0x12c11f817d0932) (w 0x8fa028c01d0056 0xac00e804b00f6 0x19142f3405d8002 0xf0c5b484dd09be)))) (q (q (q (w 0x125420780930932 0x100c0578393092e 0x19940b3805d07f6 0x18bc507827f0e06) (w 0x218c02880a710be 0x74025885b10b2 0x176000802b003e 0x2eac2b6808d0b2d)) (q (w 0xfa2030c78d10ca 0x12541b98411072a 0x12f424c82b50dea 0x2eac051827f0e06) (w 0x2174030808710ca 0x29c42f852d00ba 0x2164307873b00a2 0x7411f886310ae))) (q (q (w 0x12c00f802b10b6 0xae0008ac2803b 0x1e72025c233068d 0x22cc4258835063e) (w 0x1d5442840518706 0x12e166804a80bb 0x74030c0010ec9 0x1744054893e80f7)) (q (w 0x160c0d3831f058e 0x20e0eb883b10da 0x21e44480031159 0x236345846f05c1) (w 0x6543fc8cdf100d 0x418240938322 0x71c0c781b4814f 0x93c64481250556))))) (q (q (q (q (w 0x2be2e28aa48153 0x2c72059c0010271 0x2d600083db1692 0x64402181fb03b5) (w 0x543ce88a101d6 0xff403f85908087 0x10c0b0407f8002 0x2144668884a8193)) (q (w 0x426a40cf8f16 0x34e00083d281a3 0x136206ac00107b1 0x41ed40db8002) (w 0x38600083d681bf 0x702072c00114d1 0x446c40f58002 0x3e60008bb281ef))) (q (q (w 0x28ca061c0010185 0x446140fb8002 0x406000838081ff 0x1222082c0010dfd) (w 0x409f41078002 0x43600085668213 0x21ca045c0010115 0x46ef41138002)) (q (w 0x45e00089cc822b 0xeca029c00100a5 0x420f41198002 0x27e000809e8237) (w 0x2c4a092c0011689 0x44da41398002 0x5060008420827f 0x1b120a2c00104b9)))) (q (q (q (w 0x4496414f8002 0x54610e80ba8003 0x2ea07bc0f70175 0x302c05d41539522) (w 0x43608680ba82ab 0x2ea0acc3130175 0x346405d4115822a 0x57671780ba82b7)) (q (w 0x2ea050c0a10175 0x14c05d41659d9e 0x5be77480ba80a7 0x2ea0b8ce890175) (w 0x1ba405d417387e2 0x33606680ba82fb 0x2ea0bfc5350175 0xf405d418191ca))) (q (q (w 0x44608880ba807b 0x2ea0c5c4070175 0x1b2c05d41919592 0x65674b80ba8327) (w 0x2ea03fc07f0175 0x2d405d40bd817a 0x65e0ce80ba816b 0x12e2041c0830175)) (q (w 0xfe406d8105077a 0x18b41fb8f1c8177 0x2b340d88096820b 0x212c2218ab70dd6) (w 0x18b435b83f7108e 0x641144097831e 0x1184093841513d2 0x1bac07980411346))))))) (q (q (q (q (q (q (w 0x210c420884b156e 0xfdc307870b0fce 0x25c45440418c5a 0x25e3f388431096) (w 0x66627c84f30b69 0x2adc00b818f01d1 0x322074c6eb0642 0xc6407786570dba)) (q (w 0x338c44982a70402 0x1d1c0cc862d07ee 0x102064c24f0c5e 0x4b431440418a6e) (w 0x106020855f0cd6 0x464077c0b30689 0x4140b3823f033b 0x110a0d0c01d0082))) (q (q (w 0x2cc3c587a7059e 0x1040798e6306c2 0x212c4a086650342 0x26e20d2c851003a) (w 0xc6da8dc70086 0x18bc1fb87470332 0xe2a6824f0c5a 0x1e2a021c1a50342)) (q (w 0x59c44881770232 0x1566e38054834f 0x223a0cec1670339 0x1040d38055063e) (w 0x10602181a1003a 0x29a021c1a71079 0x3b9a020c01d0082 0x2adc22d8a4d0256)))) (q (q (q (w 0x174394837b082a 0x1534421884110a2 0x414001862d07ee 0x156053801c8007) (w 0x4342d340038006 0x4162bf83ef0736 0x15941c9856b0b95 0x27e403f410d8ad2)) (q (w 0x2a120d0c92500ff 0x68400141a7806a 0x1462001c041053a 0xad43d38be3059e) (w 0x10545628c9b016e 0x68624c883d01e6 0x59c0d080f31c1d 0x99424c83f90282))) (q (q (w 0x10400181050132 0xe00e80a7003a 0x1ef416783ad0e1d 0x72020c60f0d92) (w 0x63c00d40438086 0x2e5c18d8319038a 0x18b435b89111126 0x93c31787470332)) (q (w 0x5060ce866c8037 0x23c1f386510f19 0x2154432885f075e 0x2140738930811f) (w 0xe4c0ea8a00810b 0x5c080824d0152 0x2adc190806f0252 0x1adc1fb80f30dd6))))) (q (q (q (q (w 0x664757872f0c5a 0x5e3178747049e 0x93427080b1084d 0x4a405482c90e9a) (w 0x1bac55b8acd0dba 0x18b435b83f701e6 0x93c0cc8eaf0e5e 0x24c025862f0e8e)) (q (w 0x2a6043860f0d92 0x39e1ee839301c1 0x33c02e8a510ca2 0x2124425884110a2) (w 0x1cbc307870b1e22 0x23a202ec0031d5e 0x93c001862f0e8e 0x5c00880a8819f))) (q (q (w 0x21c02880930096 0x183c364829d019e 0x4600e86010006 0x4a419e401780ba) (w 0x63c0e387b10262 0x1adc0798321159a 0x1d1c12781990c5a 0x13846ce40518c5e)) (q (w 0x5c70c89450abe 0x5e001862f0e8e 0x69202ec32918b5 0x50400e40118022) (w 0x4600880170153 0x46008802b003e 0x2cc66e810b10dd 0x20f416382cf0f4e)))) (q (q (q (w 0x10c2af401790a2 0x5dc08c879a803f 0x177a067c1671c5a 0x4660ba85e50856) (w 0xf8c337837f0d09 0x27dc3a981190f0e 0x7430085490652 0x20f442187e71082)) (q (w 0x15b400b80968233 0x46400e84350ece 0x20f430786c90096 0xc424884b10a2) (w 0x12402e40178022 0x6ac5288555156e 0x19942b680170a06 0x1c7c757872f04fe))) (q (q (w 0x74300854913ee 0x1f9c42188490022 0xc30786c90096 0x7c428884b107a) (w 0x5c079808e802f 0x18f423083cc803f 0xe4c1ca832301be 0x299c4ab81750822)) (q (w 0x194442c849f1c26 0x1c0c00e86010022 0xc42e801704fe 0x249442a885f10ca) (w 0xfdc004401f803e 0x24c05640098c5a 0x183c3b3806b0c02 0xe0c1b64049863e)))))) (q (q (q (q (q (w 0x7c00b831f1222 0x24008801d0092 0x55c0018017003e 0x180400180170022) (w 0x2b32004c01f003a 0x220c00982c9048e 0x1fbc43a887d1c6e 0x386431686b702f6)) (q (w 0x74300801f0012 0x2600b80110006 0x2cc31683f70129 0x1a8400b40138012) (w 0xe2009c0130f52 0x60c56c849900da 0x52a00fc483086a 0x1f543eb87cf0f7e))) (q (q (w 0xa7403b801f0fba 0x4c00480170022 0x1d9c364801d0c02 0xc31683f70c1e) (w 0x1edc3cf814a803f 0xc7c36a806b0f6a 0x183c3b3801f0082 0x5c009801d0c02)) (q (w 0x22008c0030022 0x21ea004c0110152 0x63c0d7807d0192 0x18b435b8b970036) (w 0x93c0cc8eaf0e5e 0x1d3a008c62f0e8e 0x199c270804d00c6 0x3abc3978a0f0c5a)))) (q (q (q (w 0x18bc3a3824f0332 0x3a544764013859a 0x1c4023401790c6 0x17ca00fc62d07ee) (w 0x6c406286d104a2 0x67c32b872d0a7a 0xd0c194832b13ee 0x18bc507860f0d92)) (q (w 0x18bc3a385d48073 0x14f4261800a8083 0x944150829f02c6 0x1e0c00f80390082) (w 0x162c14e807f0f16 0x18b41fb860f0d92 0x74300862f141e 0x212442187e70012))) (q (q (w 0x211c0018f11107a 0x25fc2d3400b90a2 0x74c4c1856b0c56 0xd0c449822b120a) (w 0x11e307870b0d92 0x2c44628f0b01d1 0x216c50f88650bb2 0x1adc1fb885d11da)) (q (w 0x3abc3978a0f0c5a 0x18bc3a3824f0332 0x1b2459e80108093 0x4c45240118c1e) (w 0x74c4824013900e 0x4c5028a030456 0x12404380110027 0x93c300858b053a))))) (q (q (q (q (w 0xc004801d0016 0x6c403807c8023 0x1cbc30786c9167a 0x1d1c12781991d5e) (w 0x42009c0130c5e 0x1064028401b8abe 0x16d42dc85d30bb2 0x315c27081030162)) (q (w 0x4470c866b128a 0x3abc397862f0e8e 0x4600d824f0006 0x4441e80a90091) (w 0x1804009401b8006 0x242c5829d003a 0x2c127801b010e 0x44021800b8006))) (q (q (w 0x741db80ce8027 0x6c31686670022 0x2e009824f0016 0x1e0c03480eb0cb1) (w 0xaa2008c60f0d92 0x4411b81af1946 0x224c194832b0e22 0x2c2c5829d0686)) (q (w 0x18b435b860f0d92 0x211c41e88430fce 0xb9a008c00910a2 0x195415e845901e6) (w 0x10d405780fd0b0a 0xb1c41e82cf0f4e 0x74004800b0022 0x3cc034878a8023)))) (q (q (q (w 0xd0c0858145030a 0x183c364800b0012 0x30a009c01d107a 0x3374057810b0102) (w 0xb3c3d380b70906 0x7421a8013058e 0x20f430787670016 0x14dc008800910a2)) (q (w 0xae403289248023 0x2c004829d02ce 0x72001c0110006 0x2c00482b9028a) (w 0xe001801102ce 0x2620589f9027d 0xa005c0b71cc9 0x20ea001c01d0056))) (q (q (w 0x209441a882b01ba 0x582008c003104e 0x1c0c6c289b9018e 0x1f8c4158b730cca) (w 0x15340018827104a 0x9fc38182fa8027 0x3abc397862f0e8e 0x1ec008401b882a)) (q (w 0x1e003883a8023 0x6a43288a410179 0x17dc04e892518ae 0x4406b8115003a) (w 0xe4c00d40438006 0x251432884e10202 0x45a00dc09d124a 0x21dc0c98e4f024a))))))))) (q (q (q (q (q (q (q (q (w 0x194400d873d0142 0x386400e8445124a 0x35c04e855f0086 0x5ba00dc0030022) (w 0x315c32880bd05ca 0x35c013809d124a 0x46008801b0006 0x209c18e80a50fc1)) (q (w 0xfcc0018825023e 0xe143e2854d003a 0x1ec00dc0030022 0x1422013c0110152) (w 0xe4c1b185530b1e 0x1e240aa86510002 0x1a1c507872f046a 0x20c4270862f1d5e))) (q (q (w 0x20cc02a83850f8a 0x9c4138825106a 0x72000c0030022 0x6000801119de) (w 0x9e08b80ff06e1 0x600880a90001 0x209c3f082330065 0xc41687e3104a)) (q (w 0x7408f8601000e 0xe143e2831d106a 0x20cc41288270022 0x42003c0030036) (w 0x1c008c5fd131a 0x4406b40078002 0x60008003000e 0x1e00e8013014d)))) (q (q (q (w 0x2fc402b839301e9 0x34441d8825104e 0x41404c83f90f8a 0x1c1c28001003a) (w 0x148404240078006 0x209c00080830942 0x740038003104a 0x20ec096858c800f)) (q (w 0xc4198825104e 0xc000807f0f12 0x600e8061000e 0xc000807b01ad) (w 0xe5b780e08003 0x13a003c2f50001 0x170c02740118a76 0x21e471b89828027))) (q (q (w 0x96c000401b90f6 0xce1308000803b 0x2021c2630001 0x2e9c00040498666) (w 0x1462748000809b 0x202ac3090001 0x4cc0004057826a 0x196186800080c7)) (q (w 0x2034c3110001 0xc54000406b861e 0x1c6003825480db 0x203bc2690001) (w 0x207c000407b9d76 0x206133800080fb 0x2041c3350001 0x1f0c0004085860e))))) (q (q (q (q (w 0x23e0b48000810f 0x2049cb790001 0x2b4c00040959782 0x2661d28000812f) (w 0x204ecbd50001 0x317400040a5827a 0x2b600381d88153 0x2057c00718b5)) (q (w 0x85400040b18db6 0x2f66c68000816f 0x2061c1590001 0x221c00040c582b6) (w 0x3262df8000818f 0x2067ce330001 0x61c00040dd82ba 0x3ae700800081d3))) (q (q (w 0x207acea10001 0x37fc00040fd8e12 0x406704800081ff 0x2081c8f30001) (w 0x5f4000410597a6 0x4563bb80008217 0x208cc17f0001 0x604000411f8392)) (q (w 0x2fe05f8000824b 0x201ec03d0001 0x444000412994be 0x4b61bc80008223) (w 0x2098c80b0001 0x379400041338cea 0x48e0918000826b 0x209ec1950001)))) (q (q (q (w 0x4bc000413f8b32 0x5160f28000825f 0x1e2000c2870001 0x1c02e4079800e) (w 0x20d44878788800f 0x2adc41a405d904e 0x26604c80a08297 0xe4c05a41558252)) (q (w 0x22ac70288b882af 0x2adc079807882b3 0x227c45888b31d92 0x20d43fd888d10be) (w 0xb2a03cc62d07ee 0x3aa445140218042 0x1bc168845082b7 0x8ac0508bc314f6))) (q (q (w 0x5a618b806482bb 0x1dd40b7c031022d 0xd0441d4175985e 0x13ec3a141779062) (w 0x2420bdc4631a56 0x45c55b80f306c6 0x5ec088883902b2 0x74c08a801300f2)) (q (w 0x9fc37c862d07ee 0x24602686310e62 0x118c29688f50041 0xec71e89450ada) (w 0x24406b8e190cd6 0x183c31887570e62 0x30bc04c4021809a 0x23c094806d0336)))))) (q (q (q (q (q (w 0x204c32880e08077 0x1a14027878f07ba 0x232c42a88830886 0x8443d887d12fa) (w 0x4c08a803b009a 0x2462e38118811f 0x1440b88c2f02dd 0x52a028c0650126)) (q (w 0x47431683f702f6 0x266010803d011e 0xf423184b501ad 0x19440678dac8297) (w 0x14b4285416f985e 0x25c4a280ab035a 0x2ae08c84df02de 0x31c024814302e9))) (q (q (w 0x2ac0288e29124a 0x8401e80990296 0xa4a010c08f022a 0x25f4071405188b2) (w 0x5d204cc82b012e 0x26471b80270a02 0x236c35b873b00de 0x454079862d0c1e)) (q (w 0x21f4415808f023a 0x8601088791102 0x194459b80f300b9 0x1c0c40a405d80de) (w 0x10544f4408f84fe 0x1bac037811706c6 0x26631683f701e6 0x8243c0876902f1)))) (q (q (q (w 0x3c43f1883500ea 0x2adc0b0804501da 0x18b41fb808f02be 0x1d1c49b860f0e16) (w 0x1a9c1a840458c5e 0x116c13e8071072a 0x175452885b308c2 0x20cc5f6883b0e86)) (q (w 0x105404c8127106a 0x45449b80450052 0x18bc3a386310e62 0x33a014c5c70232) (w 0x29a022cc45024a 0x4fa014c0210052 0x57c0b1811d00de 0x4f40d380a080e3))) (q (q (w 0x24940cb865101ee 0x59c0108c571c52 0x14430640758052 0xd41b1802f0286) (w 0x1944013811702ea 0x1d462b8925022a 0xa6014816701ae 0x20ac31683f7025d)) (q (w 0x12340b040358052 0x2d4003806f1412 0x2c240e98393072e 0x21ec43a887d0036) (w 0x84053888310aa 0x1cc4307876707ee 0x21f442a804b0c62 0x20ac01a862d0da6))))) (q (q (q (q (w 0x24405340078052 0x1054058401b8042 0x27a436b82d3031a 0xc4012802f000a) (w 0x2dc08b802706c6 0x315c49281150ca2 0x20ac00380f30036 0x2002c0210052)) (q (w 0x1652003c86505a2 0x20ea00dc5d308c6 0x15942b5801b000e 0x1e026803d0b8e) (w 0x1c2c613806710c9 0x474231812f0cfe 0xf400381150076 0x1bc0ab401b809a))) (q (q (w 0xfdc4aa816114ce 0x127c46b87170e16 0xec08e801b1076 0x13401e8115000e) (w 0x22941b38506800f 0x4ac230849f028e 0x208422b8491024e 0x24dc20a88150fbe)) (q (w 0x1a0c4c7874512ce 0xe4c079812f0d02 0x6e026876b0ad2 0x4043d2810b1325) (w 0x43440d831708ca 0x75c41d8415093e 0x1dac2b48393014e 0x2c345a3801b009a)))) (q (q (q (w 0x134003804f014e 0x442a4007800a 0x2042000c82b12fa 0x1294251837706ce) (w 0x1f7c22b81270256 0x263c4b388150922 0x4bc20a86810d06 0x1dac2b4839301e6)) (q (w 0x220c000804f014e 0x20ac43c88750fde 0x2492000c04d000e 0x1340028001112e) (w 0x1e116871a8003 0x11b42b985711179 0x260c367824908e2 0x287c00b88651a56))) (q (q (w 0x215c3f5885b10ba 0x30b200dc63111f6 0x2b2010c4310456 0x924433801f0ae6) (w 0x21943c6801b0d9e 0x216c42e8a1f002e 0x8431888fb10ae 0x22ea00bc13100fe)) (q (w 0x22ac0e9875501ce 0x44401e88b902b6 0x5e0008005002e 0x1b4c4a884750cbd) (w 0x15cc238846d0936 0x1d541f0862d104e 0x20ec3c488670e52 0x1f8c41688331072))))))) (q (q (q (q (q (q (w 0x4002807f002e 0x3245ef88d6802f 0x279c115831702ea 0x18b436987490862) (w 0x126a00dc60f0e16 0xe4c32f8a4d0846 0xf742fd80e10ae6 0x269c1f0878306f6)) (q (w 0x1e6445587290eaa 0x44445c89c310c6 0x1d9c00d88951006 0x454316860f0da6) (w 0x5c000800500fe 0x1b4c23a89f6802f 0x11c4236864d0936 0x1d541f0862d104e))) (q (q (w 0x20ec3c48729093e 0x5c3f1882d1072 0xa00bc00500fe 0x2cdc03781170dfa) (w 0x21943aa80f307ba 0x18c447d885b143e 0x81c6af8afa8037 0x96403858b19c6)) (q (w 0x943a78207000d 0x162c4c188bb072a 0x1d1c31888fb0c02 0x138444c88070c5e) (w 0x18b43698783115a 0x224c16480ae800f 0x74c482822b0e36 0x13843c1801f000e)))) (q (q (q (w 0x226445288ad0f36 0x1e31686d30262 0xee40278b7501a5 0x4c45e485a713a2) (w 0x11746a480e0804b 0x1fc003875507ba 0x45400d862d07ee 0x1e0028001002e)) (q (w 0x1c6c19589f70119 0x269c1ee80250456 0x127c3aa83e11e16 0x1e2441380470e52) (w 0x20c44198bed1076 0x23ec00387e3105a 0x183c31886d30ece 0x5c300807f0c5a))) (q (q (w 0x5c05380050002 0x4c40108880800f 0x193a00bc8551056 0x26e459b872b0032) (w 0xa7c150853d0a1e 0x26bc00f80390082 0x1e0c00b8601014e 0x18c442a86d311f6)) (q (w 0x220c43d878f0c5a 0x20ac43c88750fde 0x403f858b000e 0x1403f8925000a) (w 0x47c045803c8003 0x432003c04d000b 0xc5c44189c7082a 0x31409a80bd00ca))))) (q (q (q (q (w 0x134000811f076a 0xb400080070b8e 0x44401340078002 0x47c002808b00fa) (w 0x26bc1d18882800b 0x400380051102 0x1e231820c800b 0x5e02b80630345)) (q (w 0x18400080050059 0x1bc45b40018002 0x662188864800b 0x4cc18b805d004d) (w 0x6e026807d0026 0x155c0ac856d0031 0x3cc55b89e9091e 0x18c4398827f0cca))) (q (q (w 0x20ec1968a2a8033 0x8641383850f8a 0x1b24497801900f1 0x8ac1b180210c1e) (w 0x6c61781750272 0x1f40e980130002 0x66026860f0d92 0x22200dcb1508fd)) (q (w 0x19940b086eb0242 0x96037802184fe 0x64616815100b1 0x66000804d00f6) (w 0x64014c1150075 0x5dc41a40198026 0x26a441d402f9066 0x362018c8391066)))) (q (q (q (w 0x2840a6839b0136 0x2d9c64e80230276 0x1bc09e80b5012e 0x474000807102c2) (w 0x6408c8045009a 0x285419c4023822a 0x8e1aa8022806b 0x4c011801100c9)) (q (w 0x992008c119009a 0x62404d80cb1d5a 0xa5c6bd80bb188a 0x10c04e80650092) (w 0x339403f890502ba 0x13401e80110262 0x4c00c811d0002 0x35ec0134011822a))) (q (q (w 0x58455b806f070a 0x19940008115023a 0x4400c802384fe 0x6600d80648023) (w 0x6e009804d0051 0x59c03f80ef0175 0x28a014c0010022 0x33c617813b0966)) (q (w 0x401481190572 0x6e00d80130022 0xa622b8363022d 0x422007c063001d) (w 0x28c35680b309a2 0x6c15c803982ce 0x4600980010022 0x59c004800b0689)))))) (q (q (q (q (q (w 0x2e03d818c8013 0x84079806f0051 0x9fc37c802f082a 0x940aa4013822a) (w 0x244000801303a6 0x4c04880228027 0x241409481728027 0x161a00dc04d01fa)) (q (w 0x2dba010cad5146e 0x46c13284d30c2a 0x444c683f90042 0x3a2010c0130002) (w 0x110431180a90522 0x3e45a382650966 0x3fc027839d0036 0x840268569174a))) (q (q (w 0x171c000801107f2 0x4405380130262 0x4600080110282 0x2e404e8bf115d9) (w 0x311409b80e901a2 0xfe4059809b0562 0x12414c87a08027 0x62405d401b823a)) (q (w 0x2400988970036 0x31403282170232 0x2e941da803d026a 0xb42e3806101fe) (w 0x1340088001036e 0x1c6c11588708037 0xc5c024808313de 0x47c00d80c3005a)))) (q (q (q (w 0x1401340218022 0x27bc38d822b010e 0x47c061831704f6 0x84008802d0036) (w 0x860308010800b 0x1600880610009 0x504011c0390cd9 0x1600d8001000a)) (q (w 0x9c5d181510b51 0x44c008811f00fa 0x1b2012c00107f2 0x27c2d48e57014a) (w 0x41fc8011004a 0x1600d80050042 0xc5c38d822b1825 0x58400a89b88043))) (q (q (w 0x58200ac27f0cca 0x1bc32880631cca 0x4408f8027025a 0x1f4002811d0036) (w 0x393a012c27f0cca 0x27bc38d822b151e 0x4740b4827f0cca 0xa6012801b000a)) (q (w 0x9c3368651001d 0x1408f802900a6 0x4d2007c01b0022 0x3c002811f00a6) (w 0xc0c00c400f8022 0x44007842d00ee 0x3e012801b088a 0xdc361801f0f19))))) (q (q (q (q (w 0x14c403785b3161e 0x540b085d314ca 0x21744318865143e 0x843f5885b10ae) (w 0x9fc332811d062e 0x1cc447d860f0eae 0xb431787470c62 0x3c004800500ca)) (q (w 0x4008801b004a 0x2040b9899a8003 0x940078001003a 0x4403080050022) (w 0x163ae80308003 0x20ea007c75d104d 0x14007832d0eba 0x3044292400584f6))) (q (q (w 0x79c1b78c2f01aa 0x2a008c12d001f 0x1994002800b8092 0x1607e806b04fe) (w 0x27bc0b6800b04f5 0x3f40358317000a 0x16036800100b6 0x13427380110001)) (q (w 0x1ec019818c8017 0x402d80050016 0x3a9c28d804e800b 0x4a407a800d0422) (w 0x400281190206 0x5ac4f380308017 0x1a40aa83170222 0x2c31686d3000a)))) (q (q (q (w 0x9ec0b689ec8017 0x4a418b8c4f028a 0x4605f80f50232 0x4440b580830fd9) (w 0x5540818317001a 0x1400880690252 0x16000805b0016 0x644292814901a9)) (q (w 0x2e0f3836f185e 0x1f2442a870b130d 0x1bac27f867f10ca 0x145c69b806f0222) (w 0x3618b804f1b3e 0x21546d184630bdd 0x48c006401190ca 0x3603d804d031a))) (q (q (w 0x25dc41584ad0bdd 0x5641c883b0f8a 0x1ec0c68123001a 0x26c41e4400d862e) (w 0x271c008805f05a2 0x4843ff401181e6 0xd8c00887db082a 0x5400681510272)) (q (w 0xc5c03d818d0246 0xbcc1df400d809a 0xfe464285a70a2a 0x4e428a80028033) (w 0xfe44c6801902a2 0x2c096806b001a 0x1402684e70002 0x634005812d0066)))))))) (q (q (q (q (q (w 0x139c03d80050002 0x48c0c64003809a 0x24944fc82ed025a 0x1ec00180091c52) (w 0x86a001c0050002 0x3040b9818b0b02 0x400280fd0252 0x4400a400d8006)) (q (w 0x56001806c8023 0x5cc02781531b3d 0x20aa00dc0690252 0x1e41687e3000e) (w 0x4002801b0029 0x402d800d0006 0x3cc6ad8ab68007 0x21fa002c45903ae))) (q (q (w 0xe2441d800d894e 0x3c096806304f6 0x139c001811d0002 0x347164015809a) (w 0x3c096806304f6 0x134273811d0002 0x2ada006c003002a 0x1c413400f8de6)) (q (w 0x1e4e3800f1072 0x3e03985150b0d 0x10f40c4810f0535 0x13c007826501b6) (w 0x18c05c800707f2 0x1fc005818d025a 0x21403d811d0002 0x134273800300aa)))) (q (q (q (w 0xbb40964007801a 0x38a4492806313f2 0x400680070012 0x1e000805b0006) (w 0x2e03180571199 0x2a40b88b4d01bd 0x3ac0328093020a 0x19441088034801b)) (q (w 0x131c28d89c51d4e 0x594005800d009e 0x1c001800b8002 0x5941c487e4802b) (w 0x6e08e806300ae 0x20ec2b684a70c75 0x9ec1c488351066 0x474000803d0036))) (q (q (w 0x5600a80070006 0x15c06e81a302b9 0x59408e814500c6 0x3ec083401b8002) (w 0x33407280130312 0x594672889707f2 0x4400180070002 0xf400d800d062e)) (q (w 0x3600380150006 0xc5c0088019009d 0x5401e800d012a 0x4003816501ba) (w 0x1406840138006 0x441fc898d001e 0x13a002c11d062e 0x2a44e280df0a3e))))) (q (q (w 0x57400b8005020a 0x59401e80131cae 0x1c00a8003023a 0x2f2002c00d0002) (w 0x2c33680c70046 0x1c001800102ca 0x18c4cd400b800a 0x240a78e2913f2)) (q (w 0x1c00180050016 0x401f800100b6 0x10056 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h95 h96 h97 h103 h107 h109 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2452350 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1087 18),Z2052,Z3071⟩,⟨⟨(R u103 Z342 103),Z4139,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u18 Z1302 18),Z2267,Z3462⟩,⟨(R (R Z564 u79 79) u107 107),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3737⟩,⟨Z814,(R u98 Z1826 98),Z2783,Z3895⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4032 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1176 u95 95),Z2117,(R Z3122 u128 128)⟩,⟨⟨Z402,Z4155,Z402,Z402⟩,Z1344,(R u45 Z2333 45),Z3524⟩,⟨(R u45 (R u15 Z622 15) 45),Z1506,(R Z2641 u119 119),Z3787⟩,⟨(R u82 Z902 82),(R (R Z1903 u97 97) u109 109),Z2904,Z3921⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4056,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1229 u84 84) u96 96),(R u98 Z2160 98),(R u63 Z3268 63)⟩,⟨(R u65 Z446 65),(R Z1390 u95 95),Z2448,Z3595⟩,⟨Z694,(R Z1628 u31 31),Z2679,Z3830⟩,⟨(R Z966 u84 84),(R u98 Z1944 98),Z2952,Z3942⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4076 u96 96),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1267,(R u43 Z2228 43),Z3333⟩,⟨(R u15 Z517 15),Z1418,Z2499,Z3642⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,Z3864⟩,⟨Z1053,Z2026,Z2990,(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4016 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1095 18),Z2056,Z3091⟩,⟨⟨Z356,Z4143,Z356,Z356⟩,(R u82 Z1316 82),(R Z2273 u107 107),Z3467⟩,⟨Z590,Z1490,(R (R Z2615 u55 55) u59 59),Z3756⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1836 98),(R Z2805 u126 126),Z3901⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2128 34),Z3196⟩,⟨⟨(R u1 Z408 1),Z4159,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R Z1366 u31 31) u59 59),Z2341,Z3559⟩,⟨(R u15 Z632 15),Z1513,(R Z2646 u119 119),Z3797⟩,⟨(R u82 Z914 82),(R u34 Z1911 34),(R (R Z2910 u119 119) u128 128),(R Z3925 u96 96)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4060,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1239,(R u43 Z2172 43),(R u63 Z3272 63)⟩,⟨(R u65 Z452 65),Z1395,(R Z2458 u47 47),Z3614⟩,⟨Z711,(R u34 (R u1 Z1663 1) 34),(R Z2697 u84 84),Z3840⟩,⟨(R u18 Z974 18),(R u103 Z1991 103),(R Z2960 u125 125),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4088,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1274,(R u43 Z2232 43),Z3341⟩,⟨(R u43 Z522 43),Z1430,Z2525,Z3670⟩,⟨(R u15 Z778 15),(R Z1769 u39 39),(R (R Z2752 u119 119) u125 125),Z3874⟩,⟨Z1063,(R Z2033 u39 39),Z3001,Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4020 u23 23),Z88,Z88⟩,(R u82 Z1113 82),(R u45 (R u43 Z2065 43) 45),(R Z3096 u59 59)⟩,⟨⟨Z384,Z4147,Z384,Z384⟩,(R u82 Z1325 82),(R (R (R u45 Z2297 45) u47 47) u61 61),Z3493⟩,⟨Z612,(R (R Z1497 u95 95) u125 125),Z2623,Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),Z1850,Z2875,Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1199,(R u34 Z2137 34),(R Z3200 u61 61)⟩,⟨⟨(R u1 Z421 1),Z4163,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1371,Z2355,Z3574⟩,⟨(R u45 Z638 45),Z1521,Z2655,Z3806⟩,⟨Z937,(R u34 Z1922 34),Z2922,Z3933⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4064 u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1251,(R (R (R u43 Z2191 43) u47 47) u59 59),Z3318⟩,⟨Z486,Z1401,Z2472,Z3618⟩,⟨Z719,(R u34 Z1719 34),Z2710,Z3848⟩,⟨(R u18 Z985 18),(R u103 Z2002 103),Z2965,Z3954⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4099,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1285,Z2240,Z3432⟩,⟨(R u43 (R u15 Z530 15) 43),(R (R Z1445 u84 84) u96 96),Z2541,Z3716⟩,⟨(R u15 Z782 15),(R (R Z1796 u97 97) u107 107),Z2761,Z3879⟩,⟨Z1070,(R u103 Z2041 103),(R Z3017 u126 126),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4028 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1121 82),(R u43 Z2080 43),Z3113⟩,⟨⟨Z398,(R Z4151 u126 126),Z398,Z398⟩,(R u82 Z1332 82),Z2329,Z3500⟩,⟨Z616,Z1501,Z2630,Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1875 u39 39),(R Z2883 u55 55),Z3916⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),Z4048,(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,Z1211,(R u98 Z2152 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u65 Z437 65),(R Z4167 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1383,(R (R Z2380 u109 109) u126 126),Z3582⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1552 u96 96) u126 126),Z2670,Z3823⟩,⟨Z961,(R u98 Z1937 98),(R (R Z2938 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4072 u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1260,Z2223,Z3324⟩,⟨Z501,Z1407,(R Z2485 u128 128),Z3633⟩,⟨Z723,(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3859⟩,⟨(R Z1044 u23 23),(R (R u103 Z2009 103) u119 119),Z2972,Z3958⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4135,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u18 Z1293 18),Z2261,Z3451⟩,⟨Z546,Z1453,(R u34 (R u18 Z2561 18) 34),Z3722⟩,⟨(R u15 Z786 15),(R u34 Z1802 34),Z2776,Z3883⟩,⟨(R u18 Z1077 18),(R u103 Z2045 103),(R u127 Z3055 127),Z4007⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1088 18),Z2053,Z3085⟩,⟨⟨(R u103 Z345 103),(R Z4140 u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u18 Z1303 18),Z2268,Z3463⟩,⟨Z565,(R (R Z1473 u31 31) u61 61),Z2594,Z3739⟩,⟨Z816,(R u98 Z1827 98),Z2789,Z3896⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4033 u23 23) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨⟨Z403,Z4156,Z403,Z403⟩,Z1355,(R u45 Z2335 45),Z3525⟩,⟨(R u45 Z628 45),Z1507,(R Z2642 u119 119),Z3789⟩,⟨(R u82 Z903 82),Z1905,(R (R Z2906 u119 119) u128 128),(R Z3922 u23 23)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1234 u84 84) u96 96),(R u98 Z2161 98),(R u63 Z3269 63)⟩,⟨(R u65 Z447 65),(R Z1392 u95 95),Z2450,Z3596⟩,⟨Z695,(R Z1629 u31 31),Z2681,Z3831⟩,⟨(R Z967 u84 84),(R u98 Z1948 98),Z2953,(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z275,(R Z4077 u96 96),Z275,Z275⟩,Z1268,(R u43 Z2229 43),Z3335⟩,⟨(R u15 Z518 15),Z1420,Z2511,Z3644⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1746,(R (R Z2747 u119 119) u125 125),Z3866⟩,⟨Z1057,Z2028,Z2991,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4017 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1103 82),Z2057,(R Z3092 u59 59)⟩,⟨⟨Z363,Z4144,Z363,Z363⟩,(R u82 Z1319 82),(R u45 Z2283 45),Z3488⟩,⟨Z597,(R Z1494 u95 95),(R (R Z2616 u55 55) u59 59),Z3758⟩,⟨(R (R Z827 u79 79) u96 96),(R u98 Z1837 98),Z2859,Z3902⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u34 Z2131 34),Z3197⟩,⟨⟨(R u1 Z411 1),Z4160,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1367 u31 31) u59 59),Z2343,Z3560⟩,⟨(R u45 (R u15 Z633 15) 45),Z1515,Z2647,Z3799⟩,⟨(R (R u82 (R Z916 u66 66) 82) u84 84),(R u34 Z1916 34),(R Z2911 u128 128),Z3926⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4061,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,(R u43 Z2174 43),(R u63 Z3273 63)⟩,⟨Z455,Z1398,(R Z2459 u47 47),Z3615⟩,⟨Z713,(R u34 (R u1 Z1666 1) 34),(R Z2699 u84 84),Z3841⟩,⟨(R u18 Z981 18),(R u103 Z1993 103),(R Z2961 u125 125),Z3947⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4091,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1277,(R u43 Z2233 43),Z3375⟩,⟨(R u15 Z524 15),Z1436,(R Z2537 u97 97),Z3690⟩,⟨(R u15 Z779 15),(R u103 Z1778 103),Z2753,Z3875⟩,⟨Z1064,(R Z2034 u39 39),Z3007,(R Z3987 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4025 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1115 82),(R u43 Z2067 43),Z3099⟩,⟨⟨Z387,Z4148,Z387,Z387⟩,(R u82 Z1328 82),(R (R (R u45 Z2299 45) u47 47) u61 61),Z3495⟩,⟨Z613,(R Z1498 u125 125),Z2624,Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),Z1852,Z2878,Z3912⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,Z1200,(R u98 Z2145 98),(R Z3201 u61 61)⟩,⟨⟨(R u1 Z423 1),(R Z4164 u126 126),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1375,Z2368,Z3575⟩,⟨Z650,Z1532,Z2656,Z3813⟩,⟨(R Z938 u23 23),(R u34 Z1924 34),(R (R Z2933 u59 59) u61 61),Z3934⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4065 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1254,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3319⟩,⟨Z488,Z1403,Z2479,Z3619⟩,⟨Z720,(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3849⟩,⟨Z1023,(R (R u103 Z2005 103) u119 119),Z2966,Z3955⟩⟩,⟨⟨⟨(R u15 Z305 15),(R Z4101 u126 126),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1286,Z2241,Z3434⟩,⟨(R u43 (R u15 Z531 15) 43),(R (R Z1446 u84 84) u96 96),(R u34 (R u18 Z2551 18) 34),Z3718⟩,⟨(R u15 Z783 15),Z1799,Z2762,Z3880⟩,⟨Z1072,(R u103 Z2042 103),(R u127 Z3045 127),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4029 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,Z2100,(R Z3118 u128 128)⟩,⟨⟨Z399,(R Z4152 u126 126),Z399,Z399⟩,Z1337,(R u45 Z2330 45),Z3505⟩,⟨Z617,Z1502,Z2635,Z3771⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1881 103),(R Z2884 u55 55),(R Z3917 u126 126)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4049 u126 126),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1212,(R u98 Z2154 98),(R u63 Z3265 63)⟩,⟨(R u65 Z440 65),Z1387,(R u127 (R u103 Z2416 103) 127),Z3589⟩,⟨(R (R Z668 u79 79) u109 109),Z1617,Z2671,Z3826⟩,⟨Z962,(R u98 Z1938 98),Z2940,Z3938⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4073 u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1262,(R u43 Z2224 43),Z3325⟩,⟨(R Z510 u66 66),Z1411,(R Z2486 u128 128),Z3635⟩,⟨(R u15 Z725 15),(R u98 Z1739 98),Z2732,Z3860⟩,⟨(R Z1046 u23 23),(R (R u103 Z2010 103) u119 119),Z2977,Z3959⟩⟩,⟨⟨⟨Z332,Z4136,Z332,Z332⟩,(R u18 Z1296 18),Z2262,Z3456⟩,⟨(R (R Z560 u79 79) u107 107),Z1464,(R u98 (R u82 Z2577 82) 98),Z3724⟩,⟨(R u15 Z787 15),(R u34 Z1810 34),Z2778,Z3884⟩,⟨(R u18 Z1081 18),(R u103 Z2046 103),(R u127 Z3057 127),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1089 18),Z2054,Z3086⟩,⟨⟨(R Z347 u79 79),Z4141,(R Z347 u79 79),(R Z347 u79 79)⟩,(R u18 Z1305 18),Z2269,Z3464⟩,⟨Z575,Z1478,Z2597,Z3741⟩,⟨Z818,(R u98 Z1828 98),Z2795,Z3899⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3194⟩,⟨⟨Z404,(R Z4157 u126 126),Z404,Z404⟩,(R (R Z1363 u31 31) u59 59),(R u45 Z2337 45),Z3546⟩,⟨(R u15 Z630 15),Z1509,(R Z2643 u119 119),Z3793⟩,⟨(R u82 Z910 82),(R u34 Z1906 34),(R (R Z2907 u119 119) u128 128),Z3923⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1235,(R u98 Z2163 98),(R u63 Z3270 63)⟩,⟨(R u65 Z449 65),(R Z1393 u95 95),Z2453,Z3604⟩,⟨Z700,(R Z1630 u31 31),Z2690,Z3835⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),Z2958,Z3944⟩⟩,⟨⟨⟨Z287,(R (R Z4078 u96 96) u126 126),Z287,Z287⟩,Z1271,(R u43 Z2230 43),Z3337⟩,⟨(R u43 (R u15 Z519 15) 43),Z1423,Z2512,Z3651⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u43 Z1754 43),(R (R Z2748 u119 119) u125 125),Z3868⟩,⟨Z1058,Z2029,Z2994,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4018 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1107 82),Z2063,(R Z3093 u59 59)⟩,⟨⟨Z373,Z4145,Z373,Z373⟩,(R u82 Z1322 82),(R u45 Z2285 45),Z3489⟩,⟨Z608,(R (R Z1495 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3759⟩,⟨(R (R Z828 u79 79) u96 96),(R u98 Z1839 98),Z2871,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1196,(R u34 Z2132 34),(R Z3198 u61 61)⟩,⟨⟨(R u1 Z414 1),(R Z4161 u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1369,Z2345,Z3561⟩,⟨(R u45 (R u15 Z634 15) 45),Z1516,Z2652,Z3800⟩,⟨Z917,(R u34 Z1917 34),Z2912,Z3931⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4062,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1247,(R u43 Z2179 43),(R u63 Z3274 63)⟩,⟨Z459,Z1399,(R Z2460 u47 47),Z3616⟩,⟨Z715,(R u34 (R u1 Z1668 1) 34),Z2700,Z3842⟩,⟨(R u18 Z982 18),(R u103 Z1997 103),(R Z2963 u125 125),Z3952⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4095,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1280,Z2235,Z3385⟩,⟨(R u43 (R u15 Z525 15) 43),(R (R Z1441 u84 84) u96 96),(R Z2538 u97 97),Z3691⟩,⟨(R u15 Z780 15),(R u103 Z1779 103),Z2755,Z3876⟩,⟨Z1065,(R u103 Z2039 103),(R Z3012 u126 126),(R Z3988 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4026 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1119 82),(R u45 (R u43 Z2076 43) 45),Z3105⟩,⟨⟨Z392,Z4149,Z392,Z392⟩,(R u82 Z1329 82),(R (R (R u45 Z2300 45) u47 47) u61 61),Z3496⟩,⟨Z614,(R (R Z1499 u95 95) u125 125),Z2628,Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u45 Z1860 45),(R Z2880 u55 55),Z3914⟩⟩,⟨⟨⟨Z172,Z4046,Z172,Z172⟩,Z1202,(R u98 Z2148 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1381,Z2370,Z3578⟩,⟨Z652,Z1534,Z2664,Z3816⟩,⟨(R Z940 u23 23),(R u98 Z1932 98),(R (R Z2934 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4070 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1256,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3321⟩,⟨Z497,Z1404,(R Z2482 u128 128),Z3620⟩,⟨Z721,(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3854⟩,⟨Z1032,(R (R u103 Z2007 103) u119 119),Z2969,Z3956⟩⟩,⟨⟨⟨(R (R Z323 u23 23) u39 39),Z4133,(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,Z1288,Z2242,Z3437⟩,⟨(R u43 Z532 43),Z1447,(R u34 (R u18 Z2557 18) 34),Z3719⟩,⟨(R u15 Z784 15),(R u34 Z1800 34),Z2767,Z3881⟩,⟨Z1074,(R u103 Z2043 103),(R u127 Z3049 127),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4030 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1158,(R (R (R Z2112 u97 97) u107 107) u109 109),(R Z3119 u128 128)⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,Z1341,(R u45 Z2331 45),Z3517⟩,⟨Z618,Z1503,Z2636,Z3773⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1882 103),Z2898,Z3918⟩⟩,⟨⟨⟨Z194,(R Z4050 u96 96),Z194,Z194⟩,Z1218,(R u98 Z2157 98),(R u63 Z3266 63)⟩,⟨(R u65 Z441 65),(R Z1388 u95 95),Z2435,Z3591⟩,⟨(R (R Z670 u79 79) u109 109),Z1618,Z2673,Z3828⟩,⟨Z963,(R u98 Z1942 98),Z2946,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4074 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1264,(R u43 Z2226 43),Z3327⟩,⟨Z512,Z1412,(R Z2487 u128 128),Z3639⟩,⟨(R u15 Z735 15),(R u98 Z1740 98),Z2733,Z3861⟩,⟨Z1051,Z2011,Z2978,(R Z3960 u126 126)⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4137,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u18 Z1297 18),Z2265,Z3458⟩,⟨(R (R Z561 u79 79) u107 107),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3733⟩,⟨Z796,(R u34 Z1811 34),Z2779,Z3885⟩,⟨(R u18 Z1082 18),(R u103 Z2047 103),(R u127 Z3062 127),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4015 u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1094 18),Z2055,Z3087⟩,⟨⟨Z353,Z4142,Z353,Z353⟩,(R u18 Z1306 18),(R Z2271 u107 107),Z3465⟩,⟨Z588,Z1481,Z2604,Z3742⟩,⟨Z821,(R u98 Z1829 98),(R Z2804 u126 126),(R Z3900 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4035 u96 96),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3195⟩,⟨⟨Z406,Z4158,Z406,Z406⟩,(R (R Z1364 u31 31) u59 59),(R u45 Z2339 45),Z3553⟩,⟨(R u45 (R u15 Z631 15) 45),Z1510,(R Z2645 u119 119),Z3794⟩,⟨(R u82 Z912 82),(R u34 Z1910 34),(R (R Z2909 u119 119) u128 128),Z3924⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4059,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1236,Z2166,(R u63 Z3271 63)⟩,⟨(R u65 Z450 65),Z1394,(R Z2456 u47 47),Z3613⟩,⟨Z701,(R Z1631 u31 31),(R Z2696 u84 84),Z3837⟩,⟨(R u18 Z972 18),(R u103 Z1989 103),(R Z2959 u125 125),Z3945⟩⟩,⟨⟨⟨Z288,Z4085,Z288,Z288⟩,Z1273,(R u43 Z2231 43),Z3339⟩,⟨(R u43 Z521 43),Z1424,Z2513,Z3661⟩,⟨Z777,(R u43 Z1766 43),(R (R Z2750 u119 119) u125 125),Z3873⟩,⟨Z1059,Z2031,Z2995,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z4019 u23 23) u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1109 82),Z2064,(R Z3094 u59 59)⟩,⟨⟨Z380,Z4146,Z380,Z380⟩,(R u82 Z1323 82),(R u45 Z2294 45),Z3491⟩,⟨Z610,(R (R Z1496 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1840 98),Z2872,Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1197,(R u34 Z2134 34),(R Z3199 u61 61)⟩,⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1370,Z2349,Z3572⟩,⟨(R u45 Z637 45),Z1519,Z2653,Z3803⟩,⟨Z926,(R u34 Z1918 34),Z2921,Z3932⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4063,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1248,(R u43 Z2185 43),Z3317⟩,⟨(R Z483 u2 2),Z1400,Z2465,Z3617⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),Z2706,Z3847⟩,⟨(R u18 Z983 18),(R u103 Z1999 103),(R Z2964 u125 125),Z3953⟩⟩,⟨⟨⟨Z300,Z4097,Z300,Z300⟩,Z1282,Z2236,Z3415⟩,⟨(R u15 Z529 15),(R (R Z1442 u84 84) u96 96),(R Z2539 u97 97),Z3692⟩,⟨(R u15 Z781 15),(R u103 Z1791 103),Z2756,Z3878⟩,⟨Z1069,(R u103 Z2040 103),(R Z3016 u126 126),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4027 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1120 82),(R u45 (R u43 Z2077 43) 45),Z3106⟩,⟨⟨Z395,Z4150,Z395,Z395⟩,(R u82 Z1331 82),(R (R (R u45 Z2302 45) u47 47) u61 61),Z3498⟩,⟨Z615,Z1500,Z2629,Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),(R u45 Z1872 45),(R Z2881 u55 55),Z3915⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,(R Z1205 u23 23),(R u98 Z2151 98),(R u127 Z3258 127)⟩,⟨⟨(R u65 Z434 65),(R Z4166 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1382,(R (R Z2376 u109 109) u126 126),Z3579⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1548 u96 96) u126 126),Z2665,Z3817⟩,⟨Z960,(R u98 Z1936 98),(R (R Z2935 u59 59) u61 61),Z3936⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4071 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1259,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3323⟩,⟨Z498,Z1406,(R Z2484 u128 128),Z3632⟩,⟨Z722,(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3858⟩,⟨Z1043,(R (R u103 Z2008 103) u119 119),Z2971,Z3957⟩⟩,⟨⟨⟨Z329,Z4134,Z329,Z329⟩,(R u18 Z1290 18),Z2243,Z3439⟩,⟨Z541,Z1452,(R u34 (R u18 Z2560 18) 34),Z3721⟩,⟨(R u15 Z785 15),(R u34 Z1801 34),Z2768,Z3882⟩,⟨Z1076,(R u103 Z2044 103),(R u127 Z3051 127),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4031 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1167,(R (R (R Z2116 u97 97) u107 107) u109 109),(R Z3120 u128 128)⟩,⟨⟨Z401,Z4154,Z401,Z401⟩,Z1343,(R u45 Z2332 45),Z3521⟩,⟨(R u15 Z621 15),Z1504,Z2640,Z3774⟩,⟨(R u18 (R Z900 u2 2) 18),(R u103 Z1894 103),Z2901,Z3920⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4051,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1224,(R u98 Z2158 98),(R u63 Z3267 63)⟩,⟨(R u65 Z443 65),(R Z1389 u95 95),Z2446,Z3593⟩,⟨Z674,Z1623,Z2678,Z3829⟩,⟨(R Z964 u84 84),(R u98 Z1943 98),Z2947,Z3941⟩⟩,⟨⟨⟨Z244,(R Z4075 u96 96),Z244,Z244⟩,Z1265,(R u43 Z2227 43),Z3328⟩,⟨(R u15 Z513 15),Z1413,Z2488,Z3641⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u98 Z1742 98),Z2736,Z3862⟩,⟨Z1052,Z2025,Z2989,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4138,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u18 Z1299 18),Z2266,Z3460⟩,⟨(R (R Z563 u79 79) u107 107),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3735⟩,⟨Z797,(R u34 Z1813 34),Z2782,Z3886⟩,⟨(R u18 Z1083 18),Z2051,(R Z3068 u107 107),Z4011⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
