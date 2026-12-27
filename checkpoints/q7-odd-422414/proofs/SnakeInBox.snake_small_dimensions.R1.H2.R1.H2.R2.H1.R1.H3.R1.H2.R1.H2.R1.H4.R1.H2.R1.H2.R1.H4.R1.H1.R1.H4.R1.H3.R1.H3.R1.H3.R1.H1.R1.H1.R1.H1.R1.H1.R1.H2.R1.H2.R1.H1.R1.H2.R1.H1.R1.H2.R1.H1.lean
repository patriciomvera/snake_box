import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2494784 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131956831289446) (lf 90119) (lf 90119)) (lf 11879653513) (lf 14832771277) (lf 62129386946608)) (node (lf 918828892453707914) (lf 1450033) (lf 8855378520966094717072) (lf 3227941)) (node (lf 954862087519248530) (lf 100617327796375) (lf 68725987057741) (lf 9664225296)) (node (lf 1812127759) (lf 1679561) (lf 66528037642313) (lf 113261375242286))) (node (node (lf 4764917767) (lf 96218878664843) (lf 114912858300559) (lf 8121131061)) (node (lf 113809185431691) (lf 132503030849681) (lf 9003002018649834406036) (lf 3211577)) (node (lf 83573018345606) (lf 8120639513) (lf 6510313552) (lf 10201096216)) (node (lf 811043) (lf 127007486189767) (lf 8855486620552901755048) (lf 128655075131446))) (node (node (lf 92919001391241) (lf 7315267629) (lf 62127843434569) (lf 66528238829624)) (node (lf 114910844559503) (lf 3959840787) (lf 66526963769429) (lf 3162443)) (node (lf 972865490711134344) (lf 138001260044443) (lf 126459139874978) (lf 113260167282716)) (node (lf 1026919682631073954) (lf 15638012103) (lf 129207851638955) (lf 1876035))) (node (node (lf 10403045515) (lf 26941189316623) (lf 132505178595533) (lf 68726725247036)) (node (lf 10134659219) (lf 12685058227) (lf 1117012018828214424) (lf 3178861)) (node (lf 102265051635858) (lf 8389107757) (lf 57181517430822) (lf 15033172003)) (node (lf 127005875364007) (lf 113813212455051) (lf 110016824868412175078228012) (lf 126458870415456)))) (node (node (node (node (lf 1335431) (lf 136355146301546) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 14832738445) (lf 132506990739664)) (node (lf 3154255887) (lf 7583703087) (lf 1744981) (lf 3162407)) (node (lf 3691192343) (lf 12282282134) (lf 123709890928797) (lf 15369109520)) (node (lf 1745010702) (lf 1876173) (lf 108807751488355205353373736) (lf 126455514972206))) (node (node (lf 11208302727) (lf 102816082649227) (lf 122609439694991) (lf 68727597867061)) (node (lf 113811198697611) (lf 1080961229026328744) (lf 5906153494) (lf 3277117)) (node (lf 1253401) (lf 33539064487963) (lf 123710025212065) (lf 15369175064)) (node (lf 1859747) (lf 126457260597382) (lf 59930565173323) (lf 12482797626))) (node (node (lf 1138699) (lf 11611234445) (lf 62127843434513) (lf 16712106200)) (node (lf 114910844690577) (lf 102816485367955) (lf 53332287234073) (lf 3244369)) (node (lf 237595) (lf 1126003273486385306) (lf 860261) (lf 126454307012636)) (node (lf 56628540153895) (lf 14027399305) (lf 1062978719843958954) (lf 16643981379))) (node (node (lf 13624369291) (lf 26391433527310) (lf 114912858284177) (lf 3187075)) (node (lf 12013723795) (lf 16443220149) (lf 6174621722) (lf 3285391)) (node (lf 88521223397525) (lf 103916399599773) (lf 127008828350631) (lf 15436374118)) (node (lf 8486285992611741450374) (lf 1679437) (lf 132507057627309) (lf 15033401440)))) (node (node (node (node (lf 89070240874630) (lf 16644014200) (lf 89070240874630) (lf 89070240874630)) (lf 32438747488267) (lf 44535523139655) (lf 1085497268139327664)) (node (lf 5301723147) (lf 3288670225) (lf 14564368595) (lf 3244331)) (node (lf 188435) (lf 3825655849) (lf 123160135041180) (lf 136349106503696)) (node (lf 123705863905425) (lf 5302198343) (lf 136904835915977) (lf 11677958190))) (node (node (lf 13355835527) (lf 8633913991695816810658) (lf 999913480378728590) (lf 136355885383860)) (node (lf 44533509398543) (lf 1466419) (lf 8120901717) (lf 3227973)) (node (lf 119307817394327) (lf 32989308600346) (lf 1013431976714764496) (lf 136349643374616)) (node (lf 1417379) (lf 7047028807) (lf 59380809351210) (lf 15369453626))) (node (node (lf 5033287691) (lf 15906250925) (lf 62128917192777) (lf 16846241978)) (node (lf 7674638256168252850316) (lf 1482805) (lf 123709622493337) (lf 3260771)) (node (lf 3959644171) (lf 4094124077) (lf 1908965) (lf 10469998620)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 68727060930667) (lf 15369617486))) (node (node (lf 112709673787531) (lf 97318524510351) (lf 132506252353741) (lf 3293443)) (node (lf 86321931657363) (lf 31339772796967) (lf 6510321741) (lf 3219847)) (node (lf 121508719763613) (lf 4026990640) (lf 127558852591782) (lf 16107462768)) (node (lf 3825541159) (lf 6241787981) (lf 1974385) (lf 15705350250)))) (node (node (node (lf 1543626759) (lf 90067113590792198824411146) (lf 43985767317518) (lf 802866)) (node (lf 43433863536647) (lf 97318524526737) (lf 14564368533) (lf 3162419)) (node (lf 450583) (lf 3825639449) (lf 1843297) (lf 10939990040)) (node (lf 123156108083344) (lf 5302181895) (lf 132506789159081) (lf 123157516910646))) (node (node (lf 7305658333200028598407) (lf 3288703019) (lf 53331750412365) (lf 66528305946681)) (node (lf 360314359609655304) (lf 3557187603) (lf 6510288921) (lf 3162439)) (node (lf 720660063086346376) (lf 138001394393259) (lf 1013430876934635680) (lf 95667980976156)) (node (lf 1876137) (lf 7047159881) (lf 138004616011979) (lf 136351925076026))) (node (node (lf 9597722763) (lf 8707709976289488486540) (lf 101553901350691461298487368) (lf 68726792364093)) (node (lf 1812111379) (lf 4094107701) (lf 136904298930329) (lf 3211625)) (node (lf 3959644171) (lf 68723570860077) (lf 57731273482311) (lf 12482723875)) (node (lf 127005338443943) (lf 5302214667) (lf 68727060930637) (lf 136353267253326))) (node (node (lf 112710479126669) (lf 96768768688294) (lf 123709085524113) (lf 3162383)) (node (lf 117108525703317) (lf 30790016974886) (lf 6241820701) (lf 10939924496)) (node (lf 8117414157133615939732) (lf 581699) (lf 62129454243913) (lf 1335420)) (node (lf 7046897705) (lf 14027432139) (lf 62129454063665) (lf 16644874360))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136354877866086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637815465) (lf 15906513101) (lf 132507057856721)) (node (lf 1171471) (lf 3288719405) (lf 8855446076609772716176) (lf 3260709)) (node (lf 1237015) (lf 100617260679318) (lf 68725987057693) (lf 113259361976336)) (node (lf 213014) (lf 1745097) (lf 66528037642281) (lf 123156980039726))) (node (node (lf 4765048839) (lf 129204361732267) (lf 114912858267791) (lf 8389566549)) (node (lf 96216999387271) (lf 132503030833297) (lf 5973270551) (lf 3277113)) (node (lf 100065759912082) (lf 94300641405253634983526424) (lf 6510280784) (lf 113259898847256)) (node (lf 1368227) (lf 113812943986823) (lf 9150634525732254580904) (lf 131953610063926))) (node (node (lf 110511187435657) (lf 7315365933) (lf 44535523123217) (lf 66527433523256)) (node (lf 114908697043081) (lf 92484965266054652776169490) (lf 53332287332377) (lf 3342667)) (node (lf 972865490711117960) (lf 846779546229620890) (lf 128658163130530) (lf 123155772080156)) (node (lf 1368103) (lf 13490512009) (lf 138004481532075) (lf 15435874371))) (node (node (lf 11476787339) (lf 25841409253391) (lf 114912858316945) (lf 2056415)) (node (lf 10403094675) (lf 12148170901) (lf 6241738779) (lf 3244397)) (node (lf 102265051635850) (lf 8389107741) (lf 56631426072614) (lf 15033720928)) (node (lf 127005338427527) (lf 129206509461643) (lf 110016824881924623227781164) (lf 128657893703776)))) (node (node (node (node (lf 1204363) (lf 15704490090) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 15906480269) (lf 132506990739632)) (node (lf 5301739535) (lf 62125695688721) (lf 6241853525) (lf 3211559)) (node (lf 204823) (lf 100617260679318) (lf 123709890863261) (lf 126453501706256)) (node (lf 88521223381137) (lf 1876181) (lf 136905372803303) (lf 128654538260526))) (node (node (lf 13355786375) (lf 129205167055019) (lf 999913480378728646) (lf 112434676557187076642734132)) (node (lf 113811198697607) (lf 1080961229026328720) (lf 573462) (lf 3350935)) (node (lf 48932092846103) (lf 33539064422427) (lf 123710025179345) (lf 126454038577176)) (node (lf 368681) (lf 1646665) (lf 59930565173291) (lf 113262180548666))) (node (node (lf 1812045835) (lf 15906218155) (lf 62128917192781) (lf 16712007896)) (node (lf 6493974569610265067656) (lf 102816619585683) (lf 66526963769369) (lf 3342673)) (node (lf 3959660571) (lf 1126002723126591642) (lf 893029) (lf 128653330300956)) (node (lf 56628540203047) (lf 15638143177) (lf 1126029664986939562) (lf 1015875))) (node (node (lf 13624500363) (lf 26391433494542) (lf 132506252353743) (lf 3195139)) (node (lf 12013756563) (lf 16443154581) (lf 606234) (lf 3277173)) (node (lf 121506840682651) (lf 103916332548268) (lf 127558852821190) (lf 15704342563)) (node (lf 8486322021408760414342) (lf 5436448843) (lf 1080994218402152620) (lf 15435874405)))) (node (node (node (lf 1105927) (lf 58827831894059) (lf 44535523139599) (lf 950370)) (node (lf 43433863536651) (lf 7583703081) (lf 14832804051) (lf 3309867)) (node (lf 3691175955) (lf 3825655833) (lf 121510263619740) (lf 9664692240)) (node (lf 88521156264080) (lf 56630151028807) (lf 136904835915945) (lf 102266795671606))) (node (node (lf 11208417415) (lf 8633859947400709554314) (lf 999913480378695822) (lf 134705476960436)) (node (lf 216182128902242312) (lf 32439284441139) (lf 5973385241) (lf 3260741)) (node (lf 119307280507017) (lf 32438948806682) (lf 1013431976714764448) (lf 10201563160)) (node (lf 1482915) (lf 5973352521) (lf 59380809154602) (lf 126456320278586))) (node (node (lf 2885902347) (lf 12684992653) (lf 53331750363153) (lf 68727329366109)) (node (lf 7674638256168252850312) (lf 3825639475) (lf 136903762026649) (lf 3309923)) (node (lf 221195) (lf 4094124061) (lf 1941733) (lf 11677319203)) (node (lf 88859811120682653817520134) (lf 5302231115) (lf 62129722712141) (lf 126457662455886))) (node (node (lf 95118293049483) (lf 97318524477583) (lf 123709085556881) (lf 3326211)) (node (lf 99516071190675) (lf 31339772796951) (lf 8389402717) (lf 83572547584016)) (node (lf 121506572181645) (lf 491576) (lf 127008761233574) (lf 16643981347)) (node (lf 3825606697) (lf 7315529805) (lf 62129722695761) (lf 16107044965)))) (node (node (node (lf 2617368583) (lf 90068884478223274941366282) (lf 43985767284750) (lf 2007157)) (node (lf 5301985295) (lf 132503030849709) (lf 16443482325) (lf 3277107)) (node (lf 3691175943) (lf 8120639541) (lf 53332555800657) (lf 95667712540696)) (node (lf 319523) (lf 56630151012359) (lf 136904835670185) (lf 12214640694))) (node (node (lf 9740205152083657170950) (lf 4094009387) (lf 62127843434573) (lf 66527500640313)) (node (lf 114908697059465) (lf 32439284424723) (lf 8120901705) (lf 3211591)) (node (lf 7969714099905612644488) (lf 102816351084699) (lf 1859683) (lf 100066027552796)) (node (lf 1482925) (lf 7047028745) (lf 138004616011947) (lf 12483264570))) (node (node (lf 10403029131) (lf 1433647) (lf 101553310987325458780586000) (lf 68727262249052)) (node (lf 1812127763) (lf 7852204085) (lf 136903761928345) (lf 3260777)) (node (lf 102814874558611) (lf 68723570860061) (lf 56631493189671) (lf 12483584058)) (node (lf 100616656707719) (lf 7181262859) (lf 68727060930605) (lf 13825441870))) (node (node (lf 112711552868493) (lf 96768768688270) (lf 132505178546321) (lf 3244303)) (node (lf 117110136316053) (lf 30790016974870) (lf 8389369933) (lf 95667175669776)) (node (lf 8117414157133615939724) (lf 614467) (lf 62129454243881) (lf 100067235512366)) (node (lf 11879653543) (lf 14832738507) (lf 62129655578704) (lf 1015909))))) (node (node (node (node (node (lf 1138823) (lf 15436054630) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 14027432077) (lf 132507057856689)) (node (lf 1140973579) (lf 3288719401) (lf 1736915) (lf 3309861)) (node (lf 1677910035) (lf 12282380454) (lf 68725718556701) (lf 123154966773776)) (node (lf 213006) (lf 1876169) (lf 108807456308923179341512744) (lf 11677769774))) (node (node (lf 9597689991) (lf 102815948431499) (lf 122609573945487) (lf 8389566517)) (node (lf 113809185431687) (lf 132503030800529) (lf 720966) (lf 3309881)) (node (lf 100065759912070) (lf 1531963) (lf 123710025212121) (lf 123155503644696)) (node (lf 1400995) (lf 127007486173319) (lf 9150666052578913616040) (lf 136351656640566))) (node (node (lf 900812294115631238) (lf 11879686315) (lf 62128917192783) (lf 136905574121688)) (node (lf 114910844559501) (lf 102816619602099) (lf 66526426865689) (lf 3178833)) (node (lf 1269787) (lf 1126003273486450858) (lf 1876069) (lf 10469810204)) (node (lf 30239724216359) (lf 14564335817) (lf 1126029664987136202) (lf 15704342595))) (node (node (lf 13624270987) (lf 216198623455920142) (lf 123709085573321) (lf 2048222)) (node (lf 12013707411) (lf 16443154611) (lf 753738) (lf 3309933)) (node (lf 102264984453258) (lf 95509714816837451367415836) (lf 128108608643239) (lf 1876003)) (node (lf 127005875298439) (lf 113263389532298) (lf 132507057873101) (lf 131956428636256)))) (node (node (node (node (lf 1335435) (lf 136355548954736) (lf 1335435) (lf 1335435)) (lf 58827026571307) (lf 8707854109071898132620) (lf 132506990543024)) (node (lf 43433863553039) (lf 3288702993) (lf 7852466261) (lf 3309863)) (node (lf 3691192343) (lf 3825655861) (lf 123160135106764) (lf 128652524994576)) (node (lf 123705863938201) (lf 125358554317000) (lf 132506789404873) (lf 131953073193006))) (node (node (lf 10134610055) (lf 129204361715851) (lf 8191291231262545068174) (lf 136905641074869)) (node (lf 927820697673220230) (lf 1080961229026295952) (lf 1777753) (lf 3178821)) (node (lf 396347555212083220) (lf 32989308665898) (lf 123710025179297) (lf 128653061865496)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 58830516477995) (lf 123157785346106))) (node (node (lf 1812062219) (lf 12685025453) (lf 53331750395921) (lf 136905574121688)) (node (lf 7674566190327676371080) (lf 819754100241744018) (lf 66526426767385) (lf 3318163)) (node (lf 3959644179) (lf 1548349) (lf 958565) (lf 131951865233436)) (node (lf 56628003266567) (lf 14564270217) (lf 1126029114627145898) (lf 123159127523406))) (node (node (lf 7453250302387237781643) (lf 25841342136334) (lf 123709085573265) (lf 3227907)) (node (lf 14161240211) (lf 1098981675319574676) (lf 1810525) (lf 3252619)) (node (lf 86322065875085) (lf 103915929829532) (lf 127558852821158) (lf 15704809578)) (node (lf 1384489) (lf 6241755211) (lf 1067481769849749676) (lf 15436914790)))) (node (node (node (lf 1006706695) (lf 58827026554891) (lf 43435743043599) (lf 7785431090)) (node (lf 3154239495) (lf 7583703057) (lf 14832836821) (lf 3326251)) (node (lf 3691175943) (lf 8120639543) (lf 15101321423) (lf 85772107743256)) (node (lf 123156108116120) (lf 6912811079) (lf 136905372803273) (lf 12214362166))) (node (node (lf 13355901063) (lf 8633913990596238000266) (lf 999912930287337614) (lf 2039929)) (node (lf 360314359609671692) (lf 3691421747) (lf 6510288969) (lf 3293509)) (node (lf 119307817394325) (lf 103916399648939) (lf 1013431976714698912) (lf 10469269532)) (node (lf 1417385) (lf 7047094345) (lf 58830449360938) (lf 128655343566906))) (node (node (lf 5033385995) (lf 15906349229) (lf 62127843385361) (lf 68727329366077)) (node (lf 7674638256168252833928) (lf 4094074931) (lf 136904298930377) (lf 3342691)) (node (lf 483355) (lf 8389107771) (lf 2007269) (lf 12214255651)) (node (lf 100617059377319) (lf 7181279307) (lf 62129722712109) (lf 128656685744206))) (node (node (lf 112711552835723) (lf 96218744414351) (lf 132505178579089) (lf 3350935)) (node (lf 99516339626131) (lf 31339772698647) (lf 6510321693) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 491568) (lf 1908841) (lf 16644333688)) (node (lf 3288670217) (lf 7315628109) (lf 62129722695729) (lf 16108003440)))) (node (node (node (lf 4764852231) (lf 90068884532266470469812234) (lf 43435675926542) (lf 8389599349)) (node (lf 81605370723237347941498886) (lf 97318524493969) (lf 14832803989) (lf 3309875)) (node (lf 100615582834835) (lf 3825541145) (lf 53332488683600) (lf 100065759117336)) (node (lf 352291) (lf 6912794631) (lf 9150666052579048063176) (lf 15369420854))) (node (node (lf 84122371432583) (lf 7315234859) (lf 44535523155985) (lf 66528238960728)) (node (lf 97317584773263) (lf 3959873587) (lf 5973286937) (lf 3293511)) (node (lf 972865490711134356) (lf 138001260109995) (lf 7181492323) (lf 102265050841116)) (node (lf 1876141) (lf 14027399367) (lf 130307900137643) (lf 13825065027))) (node (node (lf 11476770955) (lf 26941189349415) (lf 101553901283135817486237712) (lf 68727262249020)) (node (lf 3422740499) (lf 4094074901) (lf 1117015867454554312) (lf 3309929)) (node (lf 102814874558603) (lf 8389107765) (lf 57181517660230) (lf 13825064995)) (node (lf 127005875314855) (lf 99740291179273090748661770) (lf 68726792233005) (lf 15033213024))) (node (node (lf 112711552966797) (lf 96768768655502) (lf 132506252353681) (lf 3178789)) (node (lf 117110136348821) (lf 30790016876566) (lf 8389369885) (lf 100065222246416)) (node (lf 8117414155484147122316) (lf 811075) (lf 66527500755017) (lf 102266258800686)) (node (lf 11342766217) (lf 15906480331) (lf 62129655578672) (lf 1876092))))) (node (node (node (node (node (lf 1204359) (lf 131957099724906) (lf 1204359) (lf 1204359)) (lf 1044931881915957384) (lf 15906611405) (lf 132506789224625)) (node (lf 1140973575) (lf 3288719377) (lf 1728658) (lf 3326245)) (node (lf 1677910023) (lf 12282380438) (lf 68725718491165) (lf 9664503824)) (node (lf 180238) (lf 1745101) (lf 108807751456828358694338600) (lf 15369355310))) (node (node (lf 10134560903) (lf 129205167038635) (lf 113813078204559) (lf 68727597867093)) (node (lf 113811198713999) (lf 797232803100295312) (lf 720918) (lf 3178813)) (node (lf 100065692762246) (lf 33539064487979) (lf 123710025212113) (lf 10201374744)) (node (lf 1466531) (lf 113263121064070) (lf 1925227) (lf 12214829110))) (node (node (lf 900812294652502150) (lf 12684992683) (lf 53331750412305) (lf 16712106216)) (node (lf 114910844559497) (lf 100617462112403) (lf 66526963769417) (lf 3211601)) (node (lf 3959660571) (lf 1126003273486450842) (lf 827491) (lf 15369207836)) (node (lf 56628003282983) (lf 15638077641) (lf 1126029664987136170) (lf 16107044931))) (node (node (lf 11476885643) (lf 26391433527334) (lf 132505178595529) (lf 3162371)) (node (lf 10403111059) (lf 12685058197) (lf 753690) (lf 3342701)) (node (lf 1286173) (lf 103916399665309) (lf 128108608413863) (lf 15435874339)) (node (lf 6715398561535624495238) (lf 128656552321162) (lf 132507057873069) (lf 136354475212896)))) (node (node (node (node (lf 1335443) (lf 16107143280) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 1695823) (lf 132506722107568)) (node (lf 3154239499) (lf 7583703085) (lf 7852499029) (lf 3162411)) (node (lf 3691175955) (lf 66524279136309) (lf 123160135106716) (lf 131951059927056)) (node (lf 123705863938193) (lf 1630279) (lf 132506789404841) (lf 136351119769646))) (node (node (lf 11208351879) (lf 129205167022219) (lf 936862535504150670) (lf 136355885383892)) (node (lf 1187857) (lf 1080961228892078224) (lf 6510288981) (lf 3195205)) (node (lf 396347555212083208) (lf 32989308665882) (lf 123710025113761) (lf 131951596797976)) (node (lf 1384611) (lf 5973286983) (lf 59380809351242) (lf 12483076154))) (node (node (lf 2885804043) (lf 11879686285) (lf 62127843418129) (lf 16846250171)) (node (lf 7674638247921714299016) (lf 837768498751226002) (lf 136904298930389) (lf 3162467)) (node (lf 221203) (lf 4094124085) (lf 1876195) (lf 136349911810076)) (node (lf 56628540137479) (lf 15638012041) (lf 1941613) (lf 13825253454))) (node (node (lf 86321394720907) (lf 97318524510375) (lf 132505178595473) (lf 3260675)) (node (lf 7748434236364146507923) (lf 1499191) (lf 6510321749) (lf 3187075)) (node (lf 121506572230805) (lf 4094107697) (lf 1044962122311188646) (lf 16107044899)) (node (lf 3288670247) (lf 7315497035) (lf 1080994217999302828) (lf 15704342629)))) (node (node (node (lf 1543577607) (lf 58827831861259) (lf 43985767317574) (lf 950322)) (node (lf 5301723143) (lf 91882494582086001678942224) (lf 16443449557) (lf 3211569)) (node (lf 188423) (lf 66524279136281) (lf 15034212558) (lf 10200834072)) (node (lf 123156108116112) (lf 6912860231) (lf 136905372803241) (lf 113261912113206))) (node (node (lf 13356032135) (lf 1417261) (lf 1712209) (lf 66528306077753)) (node (lf 360314359609671688) (lf 3959857203) (lf 8120967257) (lf 3342661)) (node (lf 119307280490633) (lf 138001394393267) (lf 1013431976446263456) (lf 10940022812)) (node (lf 1482921) (lf 5436416009) (lf 130307900334251) (lf 131953878499386))) (node (node (lf 5033517067) (lf 15906218125) (lf 62128917192721) (lf 68727329235005)) (node (lf 1204243) (lf 7852171315) (lf 123709622395033) (lf 3178857)) (node (lf 3959644179) (lf 33539064504349) (lf 1892455) (lf 12215148598)) (node (lf 96218610196615) (lf 7181295691) (lf 68726792478765) (lf 131955220676686))) (node (node (lf 95118293082253) (lf 792729753094504590) (lf 132506252353737) (lf 3293449)) (node (lf 99516339658901) (lf 30239992635415) (lf 8389369941) (lf 9663963152)) (node (lf 8117288054694580748428) (lf 458800) (lf 66528037642343) (lf 1015843)) (node (lf 7046832169) (lf 6241755149) (lf 62129722499121) (lf 16643981413)))) (node (node (node (lf 2617434119) (lf 102816082665643) (lf 122609573945547) (lf 8121131093)) (node (lf 96216999387275) (lf 132503030849705) (lf 16443416725) (lf 3326259)) (node (lf 100615582834823) (lf 8120639529) (lf 6510313560) (lf 102264782405656)) (node (lf 417827) (lf 98531217785703672605851654) (lf 9150666052579048063144) (lf 126456051843126))) (node (node (lf 92919001325703) (lf 4094042157) (lf 53331750412361) (lf 66528238960696)) (node (lf 114909770817679) (lf 3691405331) (lf 8120901657) (lf 3342663)) (node (lf 972861642219094152) (lf 138001260109979) (lf 106993846205060452603936802) (lf 10469531676)) (node (lf 1876149) (lf 14564270279) (lf 138004481728683) (lf 15033172035))) (node (node (lf 13624254603) (lf 26941189349391) (lf 123709085573325) (lf 68727262117948)) (node (lf 3422773267) (lf 7852236853) (lf 1008925627771322520) (lf 3342697)) (node (lf 85772310036618) (lf 4094009373) (lf 57181517660198) (lf 13825761358)) (node (lf 100617059360903) (lf 129206509478091) (lf 110016382146554406048989228) (lf 15369764960))) (node (node (lf 918828891648401546) (lf 96218677297294) (lf 8265082710607389065360) (lf 3195173)) (node (lf 954862087250813074) (lf 30239925518358) (lf 68725987057749) (lf 102264245534736)) (node (lf 8117414157133615890572) (lf 11953940565911115726914) (lf 66527500754985) (lf 11677491246)) (node (lf 15637749927) (lf 13758980237) (lf 62129655382064) (lf 128658296356966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x204e14a82890df5 0x20561bc837d0ab9 0x205e0cd81a10abd 0x10c240cc3c50719) (w 0x180240dc435077a 0x224134481d9026 0x1f842bb87e6903f 0x208e265872a9043)) (q (w 0x20343f284cb0e5d 0x209e0aa8182904b 0x118c21848298f72 0x1f82416c0a71057) (w 0xd1a411c8031046 0xa541bb482f828a 0x20ce0aa87ac9063 0x1eca41ac5770c79))) (q (q (w 0x115c385483782aa 0x7fc2d248399002 0x10cc1fc88189077 0x118c234838c907b) (w 0x1a0437686e2907f 0x8ac13f45e18bc2 0x210e0e582669083 0x21160a282090691)) (q (w 0x47c423c1df0611 0x212e14483769093 0x1d32426c119104d 0x474183484f86a6) (w 0x214e081830690a3 0x10d242ac1550309 0x18ec300483d907a 0x21661bb852310af)))) (q (q (q (w 0x1a6242dc46d0865 0xc5417c46998dde 0xf042b385a290bb 0xdc61aa837090bf) (w 0x218630784030c15 0x172a431c029008d 0x179c432c27b00ca 0x20ba433c2230536)) (q (w 0x1bb4358482f869a 0x21ae0f0856c90d3 0x14da436c4d90c95 0x11dc29b486f88d6) (w 0x21ce3bc801090e3 0x423b1c7630021 0x19d435b475b8eb6 0x58243ac68706fe))) (q (q (w 0xe320b0c1630016 0x39c093416388be 0x1d5e3ab8010824f 0xbfa43bc1e10615) (w 0x12dc3d24879857a 0xc543f3487b8f32 0x1bc433f487d8f32 0xdfa43fc1ad0d42)) (q (w 0x1de40e048818d5a 0x19d434347798ffa 0x18413f4675835a 0xd1c03383448d0f) (w 0x1e0c11487629107 0x193c11585ca910b 0x17862f081ac910f 0x1992444c2bd065d))))) (q (q (q (q (w 0x162c407488b8a2a 0xb84182488d900a 0x22460f0827e911f 0x10cc21883a900d6) (w 0xd4c3a848938152 0xd8c1ba489586aa 0x2266114827e912f 0x226e39c83630f21)) (q (w 0x22763a583631015 0xc8a44fc5770ac1 0x22863fb887f90fe 0x198c11486870691) (w 0x12740b781008d0f 0x1d7c008416f81c6 0x228e29e87e28ebf 0x1d0a452c2e30201))) (q (q (w 0x8a413d48a78292 0x7a2455c0a91153 0xf1c2d141e98346 0xb3a456c60d0c16) (w 0x51c3a448af85ca 0x155432348b18f66 0xe2c26e48b38aa2 0xb2c18348b5870a)) (q (w 0x183a45cc11d116f 0x150a45dc3c50796 0x1e3a45ec0690b96 0x13f43f448bf896e) (w 0x9542e548c18e86 0x100c2f748c3848e 0xe9421948c58aa6 0x23261438376918f)))) (q (q (q (w 0x10cc21a83f907cd 0x17403180ca9197 0x233e30e865e919b 0x199a468c5530bd9) (w 0xc33e88d38dde 0x83410a88d5835a 0x2366109826c91af 0xa46dc3151011)) (q (w 0xea2333c6690cce 0xd42194669877a 0x237e30e861691bb 0x19a621a86690861) (w 0x8d2470c53d0b69 0xaf417d48e3848a 0x239e1a6837291cb 0x23a618983150e61))) (q (q (w 0x23ae3dc82130f1d 0xcca476c4670719 0x72c2b148ef857a 0x6a42a7854091e3) (w 0xaf41a587ac8a83 0x1a42e648f38562 0x1942e648f580ce 0xc541bb48f780c6)) (q (w 0x23ee15e861891f3 0x23f6123824d04f5 0x10ca47fc1fb04f5 0x1bbc360490188ce) (w 0x240e30e87da8d83 0x1c3a482c46b0a61 0xa24483c78d050e 0x204c483490984b6)))))) (q (q (q (q (q (w 0x242e2e88660920f 0x17fa486c2b1060d 0x12541c6490f8ba2 0xbc01b842c9223) (w 0x244e0dd82ae885b 0x182430682030b45 0x245e26a838c922b 0x190248cc2b10615)) (q (w 0x6d4155491b897e 0x15d432542ab855a 0x2476101864a855b 0x17120b1c46502c5) (w 0x1c64008491f8c9e 0xc46986ac8e33 0xaec46a46ad86fe 0x6bc00842b38566))) (q (q (w 0x234e23b838c835f 0x248629b84010a65 0x14ca43ac8750359 0xe9a491c535078a) (w 0xe1c2884925877e 0x115c291450f8a1e 0x249e04486fc8a23 0x42c0c149298ef6)) (q (w 0x24b616383069257 0x1392497c61d0c81 0xf64356493189e6 0xef42b8493387a6) (w 0xd8c1b94935878e 0x14cc0c78480926f 0x24e61c383830a62 0x16ba2f6c4070bd9)))) (q (q (q (w 0x162c307493b8ba2 0xdfc43486c8927b 0x13441c6486988b6 0x15d4307493f89ae) (w 0xddc32182811283 0x133c48b49438642 0x234e23888d2922f 0x25161eb814909d1)) (q (w 0x183c30482510bd9 0xb941748344928f 0x252e04581849293 0x9fa4a6c1470305) (w 0x18421848ff91fe 0x26c0c2494f80d2 0x19cc35586c292a3 0x190a4a9c00307ba))) (q (q (w 0x11442fd49558642 0x11142fd49578af2 0x256e08c818292b3 0x25760ee858f0ad9) (w 0x147a4afc43f0a45 0x76c18449618a06 0x2596279851e92c7 0x157235bc6b706fd)) (q (w 0x10dc29049678aee 0x25ae12585cc92d3 0x10aa4b6c1190951 0x10d24b7c4310062) (w 0x11ac4b74971806a 0x25d61a2877c92e7 0x25de215896f0751 0x7a24bcc3a9085d))))) (q (q (q (q (w 0x25ee18283070066 0x25d61a6835512e9 0x25f620384030a61 0x192a4bfc1910e35) (w 0x1ac41bf49818b26 0x15b401b83a68d63 0x26162ba89838ad6 0x15ca4c3c3a50ae5)) (q (w 0x191241dc56b1076 0xbc21949898b16 0x26360aa83329317 0x25da4c7c4f30a41) (w 0xe340b1899187be 0x26560ff85a09327 0x112429c818f0df5 0x1ad41bf4997886e))) (q (q (w 0x266619083728d6b 0x1e324cdc11905f5 0x12824cec789106a 0x1ac1f2499f81f2) (w 0x14da4d0c5c70b8a 0x182a4d1c535092a 0xe5c20b49a58aea 0x241628a8904934f)) (q (w 0x139a4d4c58b0c11 0x26b639c89ab8292 0x26be18380330609 0x106c4d8c08b0df5) (w 0x218a4d9c43708fa 0x394452486383fa 0xb3e0d382ce914b 0x18ba0f3c1a303cd)))) (q (q (q (w 0x1554319462f8aaa 0x150e0d485428c67 0x8c2166c1a70599 0x69411a4231834a) (w 0x8ce0d28232846b 0x217a0f5c1a303d5 0x1554318485f8aa2 0x167e2a8859e8c63)) (q (w 0x16822cec5510b39 0x15442d245a18aa2 0x17be2a985ee8b4b 0x168a2f5c5530bd5) (w 0x69c45745a38aa2 0x238e0d288e2915f 0x161210dc19d0435 0xdec1ee45858a92))) (q (q (w 0x8760ce821c87bb 0x16222c3c5490b0d 0x153431545898a92 0xb0e0cf82c28c57) (w 0x178a0e8c19b03a1 0x152c2ef45e38a96 0x8660ce82188bbf 0xe7a0e9c19b03a5)) (q (w 0x68429f439f86f2 0x25ce28a89728a7f 0x22824b1c11f12c5 0x142449c48a18ee6) (w 0x254e1bd89529273 0x235a45ec1a91179 0xdec49948d7833a 0x19c633880029267))))))) (q (q (q (q (q (q (w 0xa339c6730005 0x19b4001466b8cd6 0xe33780028cdb 0x6b2337c67d0359) (w 0x1a040d6467d8cfe 0x1a0634181ac8cff 0xdfa0d6c6850359 0x1acc1bf46838d5e)) (q (w 0x1a1637786ce86ff 0x19e2357c6ef0d71 0x1bbc34446798dde 0x1a3e377868e8d13) (w 0x19f2335c6f10cd5 0x1bc4341467d8de2 0x19b6376866c8d07 0x1ac233fc6ed0cfd))) (q (q (w 0x1ba436846b18dda 0x1ae637486da8d67 0x1a02001c6e90005 0x1ba41bf46818dd2) (w 0x19de366867686ff 0x19c235ec6cd0d79 0x1b3435a46718d9a 0x1a5635586948d6b)) (q (w 0x19ca34fc6ab0d3d 0x68c00846738d56 0x6ce0d980108347 0x420d4c1a90021) (w 0x69c00841a5834a 0x6c60d88010834f 0x42355c7690021 0x1cdc00846cd8ee2)))) (q (q (q (w 0x1b463ba80108d9f 0x4236dc76d0021 0x240e040118df2 0x3600681c08013) (w 0x14fa007c00f0381 0x150a0e0c54706fa 0x7fc42f453f8a9e 0x1ba600288928a87)) (q (w 0x1ad2376c0671179 0x1294377c4bb0962 0x12ac0c0841c8de3 0xf5c4d346f989d6) (w 0x6d42d1860e8e6f 0x24543b4c8d104a2 0x1dc61b7863e8edb 0x7a23bac5fd0cba))) (q (q (w 0x240d3485f8052 0x5544954893801a 0x269e0c6871b117b 0xdca4dac90706e9) (w 0x52c39c49b786a6 0x26e6276850b09ce 0x26724ddc3b310e9 0xc841bb49bd88e2)) (q (w 0x15f42bf8874937f 0xd1c12382329383 0x20bc27349c38696 0x70c184482f8cbe) (w 0x271e37781ac938b 0xf9a4e4c14912b5 0x272e219842b00ca 0x23424e6c1570431))))) (q (q (q (q (w 0x273e304860f04a2 0x220434989cd0ccd 0xe4411e83f50d6a 0x1394275804f0732) (w 0x106420b85af0b6a 0xf5c3a9877f0f0a 0x274640985fe939b 0x19ca4e9c43708da)) (q (w 0x27560c381170222 0xdd24ebc3610ce9 0x1ab24ecc8131136 0x10624edc3990722) (w 0x26c621b847d1362 0x1ce44eec4fd1289 0x27864cb873893bf 0x1b524c2c53b1309))) (q (q (w 0x63c29a49e38ce6 0x279e285847313cb 0xdda4f4c28106e9 0x10624f5c60d0502) (w 0x6124f6c08b0892 0x162c4a349ef8106 0x27ce08c818693e3 0x1424276889b0cbd)) (q (w 0x1e1c1c687910c3a 0x26843c549f58f1e 0x126c24a864893ef 0x27d64fa8787071a) (w 0xa0433085cf0c19 0xd6c32f49f9912e 0x27ee2e8865a86b7 0x139430985a90cb5)))) (q (q (q (w 0x141d4843293fb 0x28061f389ff80ca 0x1df4501c14b09cd 0x281e1588616940b) (w 0x28263be882f905e 0x282e30e84e702aa 0x12fc506c10b094d 0x28460c6871b141f)) (q (w 0x2684509c5cf0bf5 0x1e343c485410aee 0x1b4c1c786f0942b 0x184c29d81c11076) (w 0x145421b8a150aae 0x1ce450885330a72 0x187450584fd09f6 0x1dfc3c287870f22))) (q (q (w 0x1bc62d3878f13ea 0x105449984bb0949 0x60c0c28111022e 0x1ce40a48a1589d6) (w 0x13f41b1865e942f 0x40c0c14a198c3a 0x92c4ba865c9437 0x14ec4d085cf0bde)) (q (w 0x1e4430b86130562 0x287612585ee92eb 0xe3c50fc83b0f11 0xf5c4e686f90a7a) (w 0x14e428a84370f02 0x1e1c1c684890a66 0x1bc429f878b13ea 0x1ce450c87908de3)))))) (q (q (q (q (q (w 0x1e3c3788a219422 0x288e08684a68de3 0x214a512c02f0345 0xc844974a278562) (w 0x28ae2568a0c9453 0x28be2688a2d8e36 0x1bc63788787071a 0x24ca518c3170c81)) (q (w 0x28d61cc8a338722 0x173c29d85a913ed 0x1e0432e86131362 0x186c30945a98c3a) (w 0x12840dd863093ef 0x56c0ae848700fe 0x3e43be817902fe 0x16a41a6889b06aa))) (q (q (w 0x1e1c1c68a0f0e36 0x27d429c847d120a 0x16a63c8878f0de2 0x261630989850c79) (w 0x1e1c1c68a2f0b51 0x285e0c68a168b53 0x1d4c3c284bf0e36 0x1d4c3c28a16946f)) (q (w 0x28e6506871a942f 0x1e0450bca37142e 0x5240c24a37920a 0x177c35a86e49477) (w 0x28da51fc243147b 0x1e1c1c689f50912 0x19f436c8584946f 0x278e4f181c08db3)))) (q (q (q (w 0x290638d8a290f21 0x16a451b84ad09a2 0x1e3c3c3838d0de2 0x1bc608f813a8b53) (w 0x1e1c1c78397143d 0x198c5108532943f 0x16a64fa878f0b52 0xd6a510c35506e9)) (q (w 0x14ec50f435b89fa 0xe3451785a8943f 0x176443a45a98f0e 0x186c3244a2f8bb6) (w 0x622521c613146f 0x128c522c933029e 0x26c44d983990722 0x1bec04587530f0a))) (q (q (w 0x162c32549b388fa 0x292651b8974948f 0x292e01081111465 0x26c44d98187094a) (w 0x1bec04587530f0a 0x14e42448a4908fa 0x27d429985150f02 0x1e1c1c685a9099e)) (q (w 0x29362e885fa9367 0x1e242b585750f22 0x1be429e878d071e 0x14fc1eb89cd1362) (w 0x10dc3c089b30f16 0x122429985390a2a 0xe342d484cf13ea 0x13f44fc49b38f0e))))) (q (q (q (q (w 0x27363c887391136 0x22c4fcc10b030d 0x63c0c686fb0e36 0x19942978a49139a) (w 0x1e1c1c685a9099e 0x277a4e6c7811366 0xe3426787811272 0x20724efc5a90f0e)) (q (w 0x22040c7878d0876 0x199c39c85750b16 0x54c0a781491306 0xe5c1c884eb0f12) (w 0x14fc1eb86f90732 0x1dfc3c289cd0f16 0x1e1c1c684890ea6 0x20763c089b30b52))) (q (q (w 0x26ce33986bf073d 0x20724e6c1450305 0x5144ad481d9116 0x293e2c589829493) (w 0x1e2c27e864f1409 0x198c49c89df0e72 0x20743c3838d099e 0x269c39c49df8b52)) (q (w 0x186c32f84fd134f 0x198c29983550c92 0x27d43c3838d099e 0x193c3be85a9103a) (w 0x28dc32f4a05903a 0x1e2c1eb89b094a3 0x14c43c089df140a 0x1e1c1c684cf0cc6)))) (q (q (q (w 0x1e442d4881d13ea 0x1e344098a209363 0x1e2c2e889d293bf 0x11b44ef877d0c9e) (w 0x26c448287910f1a 0x27d440e86630a62 0x16a43c3838d099e 0x20761cb855c8b53)) (q (w 0x16a4276850b1359 0x274e27e84e69363 0x18743c849df8292 0x184c50f841a93eb) (w 0x11c437d808b13ea 0x26c429c843708e6 0x1bee3c787810b52 0x63440989bf0e35))) (q (q (w 0x1ce427e89ac9363 0x285427c84e6935b 0x1e1450887390292 0x1bec3c787810ea6) (w 0x1bee0c789b089f3 0x26c60a282b1068d 0x1e2c4dfc3d709c9 0x1e041ad877d0c9e)) (q (w 0xd6c50449f58c3a 0x142c39c84ed0c3a 0x2826514871a940b 0x16a425689851379) (w 0x281430e8535137b 0x26144ce4a058b52 0x18242ba863c933b 0x1e2250ac61d0bca)))))))) (q (q (q (q (q (q (q (w 0xf5c37c8397130a 0x14ac4ce8a150f16 0x12b43c085a9140a 0x1ce24c2c78f0c3a) (w 0x14d4276850b13ea 0x198c30e85a9137a 0x13e43c8878f130a 0x1394208851c930b)) (q (w 0x7e42c24411894a 0x14824cec6410c7a 0x19d437349bd888a 0x12b428f878293eb) (w 0x287e0aa84ea940b 0x187432d4a2987ae 0x197c12185de94a7 0x1b8c2ef4a558cb6))) (q (q (w 0x295e2c6856a8dc7 0xd1a52cc8bf0a3d 0x14ec30a4a5b85ca 0x297e327866494bb) (w 0x1e42530c08b10a9 0x299652c8a6389e6 0x299e1e083bd0c11 0x105a534c1dd0611)) (q (w 0x19ca535c3f107da 0x106c20b80510032 0x29be18f81ac94db 0x2972538c2f30585) (w 0x1b4c0e04a5d8562 0x29d61ff80cc94e7 0x29de1fa83ed0b5d 0x295253cc6750dbd)))) (q (q (q (w 0x27ea52ac6b50dca 0x1041034a7b8c3a 0x29fe1e8841894fb 0x2a062b983c10ad9) (w 0xb32541c28101a5 0xd2c1a48a8585c2 0x2a260ae8348950f 0x12b450a4a8b845e)) (q (w 0x1e3c207847109f2 0x285653287830b52 0x28e2546c8d30a69 0x12aa51cc4ad09ae) (w 0x24cc1cb8a8f822e 0x185c27581c10582 0x13dc35a86d30c26 0xeac0aa84e709f6))) (q (q (w 0x1d4c3bf8785130a 0x1ce450885a7081e 0x1e0c3c8861d06b6 0x1e2a1adc78f14ca) (w 0xd6e3be835b1452 0x2a46149831f06e1 0xa0432e85cf0c21 0x15d439c889706de)) (q (w 0x138431e8641031a 0x1e1c5468531095a 0x11c41c3878f0c3a 0x13b44df4a938b52) (w 0x1e0c50a878b1526 0x135c5204a1594ca 0x11dc3c78531095a 0x20ba520ca650f06))))) (q (q (q (q (w 0x193c5208a9389da 0xd6c50a878f0c3a 0x285c5464a418f22 0x1e2c4df84ed09ee) (w 0x1e1c50a83831482 0x1e4453287830f1e 0x261429684f8942b 0x1e3c50889ac89f3)) (q (w 0x24ca508ca650f06 0x2a4c29c4a17822e 0x13e423b8a391422 0x103c30e8a150cc6) (w 0x1e0c1ad87910f1e 0xe5c2524a1594ca 0x290631c865e9473 0x12ac272814f142d))) (q (q (w 0x28444c24a9389ce 0x1e445328783081e 0x5143278346930b 0x197c273878b069a) (w 0x284449184ed14f6 0x1e0c4c286170562 0x28543c6835b14ca 0x248e3c787910c3a)) (q (w 0x261625684d71411 0x27462e8847913a1 0x27644bf889b1331 0x25fe11385ee9137) (w 0x274237dc6fb1135 0x25d429c878b086e 0x1e343c8861d130a 0x198c50a878f0702)))) (q (q (q (w 0x1e0c491840f09f2 0x187441744f994ca 0x1e443c784f909da 0x1bec491866306b6) (w 0x1e0c3c78a150f1a 0x25fc48f435b94ca 0x17642fd44f98b9a 0x16a221dc43b0df7)) (q (w 0x11de298847708e2 0x16361c0858d139d 0x180244dc1c10c25 0x2872491c449052a) (w 0x25d62e285cd080e 0x86a4bfc61b0c8d 0x79a4c2c67f0d22 0x26662b6856b006e))) (q (q (w 0x19224e8c1e50611 0x282628f89d9895a 0x1712508c1110955 0x16541c64a158bca) (w 0x29962c8856a943b 0x29ee2b583bf1305 0x2a5626d84d30719 0x147a54bc2e50c65)) (q (w 0x100440c4a99895a 0x16543254819892a 0x2a762f286089537 0x192254fc5910c95) (w 0x11142914aa18c66 0x2a961aa83729547 0x1a32553c5670611 0xb32346c1d10ce2)))))) (q (q (q (q (q (w 0x2aa61a2834901d6 0xd8c44b85f70cc1 0x19bc34782189557 0x2abe29e8612955b) (w 0x263a558c08b030d 0xc2a559c78d088a 0x291c1ad4ab58596 0xd9c1628346956f)) (q (w 0x2aee17486329573 0x1e0c3c88ab71565 0x295651b8a549567 0xe5c25a84af1525) (w 0x1e243a987850822 0x1e0c3c884f31566 0x2a4e2cb864a8823 0xa9a559c0410281))) (q (q (w 0x198c0c785c7048a 0x13f423b85390e72 0x11da55bc60d09da 0x247c331877d1372) (w 0x2adc27283d10b8a 0x192c2c585970a82 0x2a6c2d485e508e2 0x11de3c8835b0822)) (q (w 0x26e61c183870b51 0xe4425580dd14d9 0x2ade36986d50d6a 0x7c17b83d90d19) (w 0x158420b80dd03de 0x2adc0e083970956 0x17ec32986130c2e 0x13f439c89970c02)))) (q (q (q (w 0x1dfc3c284ed09ee 0x1ce221dc43b0ea6 0x101c2fd89971556 0x14ec521468d8b9e) (w 0x265e27283d10b8a 0x24843be8a03134d 0x1a344cb86630c9e 0x15d421d8a9f0b52)) (q (w 0x1e4423b878d0c96 0x1a362d3841106b6 0x17ec31184411265 0x5543be44418cb6) (w 0x7c22085cf123e 0xe5c255856101b6 0xf4434687890a82 0x15d421d84e709ca))) (q (q (w 0x1e1423b864b0f1a 0x10441ad85a70ea6 0x6dc319443b8f22 0x13f44f044418b42) (w 0x10442fd89bf09da 0x10ec3c5878d0ba2 0xd6c32585750b16 0xab42ae44118f22)) (q (w 0x10443c4853d072e 0x10461ad843b0f16 0x104421dc4ad12c9 0x2a7223bc7830f22) (w 0x1364516468d91a6 0xd6e208835b08ee 0x60a208c53b0c25 0x17941c644778212))))) (q (q (q (q (w 0x10ac1df89768efb 0x24860418854923f 0x1a5a4cbc15509cd 0xf7214bc2970cfa) (w 0x196a34bc8810d82 0xfbc3c889a7946e 0x1dfc3c285a70d2e 0x162c0f449e180aa)) (q (w 0x20c4ea4a038b2e 0x1e043a9877f0862 0x29343c64a9d86b6 0x2aae32585750b16) (w 0x199c2ba839d0ab9 0x186430d80df0c8a 0x1e4255bc53d0c26 0x10dc55b87891556))) (q (q (w 0xf5444086b7153a 0x1dfc3c289e10f16 0x12bc25a835b0ea6 0x139c02a83d10a3e) (w 0x2adc44049e189ca 0x1dfc3c28a54953b 0x179c151860c94ab 0x28144f087829557)) (q (w 0x281625c8a2293c3 0x162c3c685d1134d 0xd1a4d3c78b0c96 0x2afe1728abd85d2) (w 0xe7a560c103030d 0x2b0e25384a50042 0x10c2562c1550311 0xf7c50a4ac780c6)))) (q (q (q (w 0x278452c8782942b 0xa3c149867493c3 0x15fc0e4855e94b3 0x2b260a281848393) (w 0x2442565c38f0ab9 0xf04215491187f6 0x20ae1ef882a959b 0x10aa567c3fd0c11)) (q (w 0x11844764ad187be 0x26461c0899091db 0x13761c0838709b9 0x1da2569c0290089) (w 0x2b3c4e7476987fa 0x1da63b48914959f 0x112c27381530d2d 0x263c49884b5095e))) (q (q (w 0x1e0c3bf87850a3e 0x169c3c6835b0f22 0x282e505878e95ab 0x139c4408ab70f11) (w 0x12bc22583db134e 0x263c49884ad096a 0x1e1456a878b0a3e 0x1e3450587530efe)) (q (w 0x1e0c4f086630f22 0x278634d82c2934f 0x263c49883eb14a9 0x259425684b5095e) (w 0x17c43c887830b4e 0x2a742734a0b934e 0x1e2449883d507b6 0x12b425a84af148e))))))) (q (q (q (q (q (q (w 0x1e14505878b12ca 0x1e443c187530efe 0x22fc4b24753934e 0x1d4e3c887830ea6) (w 0x1d4a3bfc6310941 0x261a3a9c78314c6 0xe942b8478383ca 0xd341ba478583ca)) (q (w 0x1e2e30d86168f13 0x129245fc4510a45 0xe8453249a7871e 0x190c2fc83769417) (w 0xf442754a558a46 0x27e2532c43114c7 0x1c6c21989f98106 0x28b254ec93f077e))) (q (q (w 0x14542988535031a 0x1e043a989b902c6 0x14da516c78706b6 0x28b428585a9153a) (w 0x1d4c4dc81630a2a 0x2a763c3835b0f02 0x10c455bc3d109c9 0x26e40b1851515ab)) (q (w 0x1d4c3c3835b0f02 0x2a740c6871b13f2 0x26b43a98a2d09da 0x1a7c35b435b8f22) (w 0x126c1c6469f8586 0xe3420386088e37 0x1e1e24d86488ea7 0x245a4d6c58b0ad5)))) (q (q (q (w 0x125c31949b988be 0x28ba516c64713f3 0x1fa313c6290c4e 0x1a3c10e462987fe) (w 0x13cc3d34a9d8cde 0x2b66114834895af 0x6b256dc3210f49 0x2b76121831f05b2)) (q (w 0x1e9a56fc22b0695 0x160c5174ae186c6 0x18743d24ae38b02 0xc6c1ae837295cb) (w 0xdcc16d865e95cf 0xa143374ae986ba 0x54c3384aeb8506 0x14241c64aed829e))) (q (q (w 0x2bc62988aef8a16 0x2bce1a7831906e5 0x2bd614182850359 0xd2a416c3df1059) (w 0xdd257bc34905c2 0x343ab4af986a6 0x1cea57dc79d001e 0x18743094ae195c2)) (q (w 0x2bee0048afa95fb 0x15aa57fc0a304f9 0xa8413d4b018a76 0x193c11583489607) (w 0x2c1e14d827a960b 0x9fa584c0a90869 0x254a585c8ff03d6 0xdc13f4b0d80a2))))) (q (q (q (q (w 0x9f4471827e961f 0x133c346891691c7 0x2c4e150827c9623 0x15b258ac4f30cb5) (w 0xff41f24b1783b2 0x2bea58cc5cd0b8e 0x11b429a4afb8f3a 0x2c764f3893e9637)) (q (w 0x2c7e07a815b02f1 0x38e0bd80e302fd 0x1d5a590c1ff03d5 0x9e2591c0a50142) (w 0x3ac1a24b2583b2 0x94c03f4b278692 0x15ca594c17702f2 0x70c1354b2b8a7e))) (q (q (w 0x192c2208648965b 0x2cbe17282cc8883 0x2cc60da829b1159 0xdb2599c93b0fd1) (w 0x3a40d34b3585c2 0x2ce62eb865c966f 0x2a1a59dc23b11a9 0x7841844b3d8452)) (q (w 0x6940d1827e967f 0x2d0e125860a9683 0x1c125a2c2bd05f1 0xa1c3f28b4788de) (w 0x71c46a4b498512 0x22cc3fc41c7839a 0x2d362a085c89697 0x2352241c4010905)))) (q (q (q (w 0xcb25a7c37d0a8e 0x17ba5a8c2f904ba 0xc42b94b5384aa 0x187431f4b55805e) (w 0x2d66104806c96af 0x10ca480c3a31201 0x2d6e23389cf0782 0x25025aec58b0ad9)) (q (w 0x14240b14941886e 0xc3446a4b5f8a6e 0x2d8e488853496c3 0x116634186c708b1) (w 0xf9a341c8bb0ef9 0xf041d446c787f6 0x2d9612c800c8efb 0xea25b3c2e1059d))) (q (q (w 0x14f430a4b69877e 0x2db62ca860896d7 0x2dbe2e383fd0b99 0x2dc604d80890e05) (w 0x61a5b9c3970835 0x4642534b758136 0x2de61b1874296ef 0x2dee3d581470e81)) (q (w 0x2df63db81470e99 0x1d325bfc5e70b8d 0x111420c4b818292 0x2e1614485fc9707) (w 0x2dbc2e38b530691 0x2e1e1aa832c96a7 0x2e2610c86710d25 0x1ec400680090eb5)))))) (q (q (q (q (q (w 0x6940d182789717 0x28925c6c00d0012 0x289613d827900c2 0xd0a5c5c00f1715) (w 0x8a40d24b8f859a 0x2e4e5938a249723 0xd225c6c00f1719 0x2e5610f8b939726)) (q (w 0xc2a5cbc29b1449 0x23425ccc1df023e 0x2e6e305860f0806 0x2e761a58247068d) (w 0xe9a5cfc3a50071 0xe3c2b94ba19502 0x9fc11188e29747 0x87c47e8348974b))) (q (q (w 0x111c22b87d6974f 0x13cc27a87509753 0x2eb6469860e9757 0x1cf25d7c53f0ad9) (w 0x10625d8c7ad09ea 0x193c58c4bb387ae 0x2ede2b38644976b 0x18843bb89c11009)) (q (w 0x1c4a5dcc5490c3a 0x193c1194bbb8c3a 0x2efe1cb8796977b 0x2f061a180e9171d) (w 0x2025e1c53d0f3d 0x2f1606580d3080a 0x2ed25e3c40900fd 0x8ac2e64bb58456)))) (q (q (q (w 0xe041c185129793 0x23065d588c08a27 0x2f2e13c822b1735 0x2f365aa81e304f9) (w 0xe325e7c64f175d 0x9f25e8c47308f2 0x2cdc5e9c02d0066 0x2f5e184830517ab)) (q (w 0x26525ecc22316fd 0x2f6e32386490796 0x125c1c189950c95 0x26ea5eecbdb0c66) (w 0x8fc0f982d907e2 0x17f432e865b0bf6 0x2f7e1c3847e9377 0xd1a580c38f1601))) (q (q (w 0xb94174894900ce 0x94413c4be18cc6 0x18c11a4be38496 0x15dc2fe4be584fa) (w 0x29c25f4c28917cf 0x1632538c2d301ba 0x182a2c6c38311a6 0x234c2984beb8b16)) (q (w 0x2fbe1eb84e897db 0x16c223dc47b0719 0x164c2b64bf18426 0x28c625f8a3097e7) (w 0x10c25fac06902c9 0x2fde28a846d014e 0x25dc1d483fb1395 0x14f42b14bf98cc6))))) (q (q (q (q (w 0x1ee425f871e97f7 0x1e9425f871c97fb 0x30061e385a497ff 0x300e0de82551159) (w 0x2d2e3ef84b71695 0x301625b84bf0e49 0x301439884b90fcd 0x1684303827a980b)) (q (w 0xe1c2404c07878e 0xf5c4054c098706 0x303617283049817 0xb3a607c06304f1) (w 0x3046184830501d2 0x9f2432c22d10c9 0x24fc4384c0f981e 0x11f45b848718702))) (q (q (w 0x125c3414c1388d6 0x1a0e3258b9b0c8e 0x305660883370609 0x305e10181ff04f9) (w 0x301e3be8c070865 0x206a5adc38116b5 0x2e6a60cc38107ce 0xa542ff4c1b8b2e)) (q (w 0xd241148b36983b 0x11143cb4c1f868e 0x17c0404c218f46 0x3096316838c9847) (w 0x50a613c0270089 0x26c3cb4c2981ee 0x30b654a8c289857 0x17b2314c05f0c51)))) (q (q (q (w 0x15444ca45ed8aa6 0x2a2e3278a8a932b 0x224a58fc367163d 0x119c5b64893801e) (w 0x30be1118b0696db 0x2d3a376c54f0dd9 0xdec34b4b4f8342 0x13e632784f886f7)) (q (w 0x2f6a34bc19d1711 0x6d460d4b899166 0x306e0df8c2c97b7 0x28ba4c9c5151325) (w 0x15245714a2f8a96 0x189e2a5862695c7 0x27020e3c19b038d 0x187c5dc49c18a92))) (q (q (w 0x48c00381249773 0x4960de8b308247 0x301a598c00b1679 0x23420d4b3d91fe) (w 0x272046c397088e 0x2e2a33dc66d0cf6 0x14f42af4b8b8f62 0xdc2b38b20980f)) (q (w 0x1f6c2238712985b 0x30ce1c088d09863 0x9f261ac3970ac1 0xf9261bc0830386) (w 0x15d45cd4c3987f2 0xe242a989a09877 0x7a261fc54f187b 0x182a620c2cf000e))))))))) (q (q (q (q (q (q (q (q (w 0x2012621c5510aa6 0xc1a622c7db072e 0x108c2b94c4785c2 0x7840ea88ac9893) (w 0x30ce61985a29897 0x2d9a626c1e11711 0x2d9e184830501d2 0x14fa627cc4d0611)) (q (w 0x2a042d245bf8b7e 0x15dc4084c518ada 0x187c35b4c53900a 0x315e0e18c0698ab) (w 0x161a62cc68b03a1 0x7ec6084a7994f2 0xba43234c5b836e 0x1c1422487cc98bb))) (q (q (w 0x237605588dc98bf 0x318632382e5060d 0x318e2e38b6f0bdd 0x31963ff85771011) (w 0x1b42633c00f1681 0x31a6004800d001e 0x2e842b94c6b8ff2 0x141f186689743)) (q (w 0x31be1eb85b498db 0x9e2638c00702bd 0x102c0404c738446 0x31de2ba8c0698eb) (w 0xd1a516ca2d0c95 0x2c0738343177a 0x31e62db860a977b 0x31ee3fc861d0ff9)))) (q (q (q (w 0x3c368861d10e5 0x31ee63d8009001a 0x24006800f0351 0xb144494c7d8a9e) (w 0x320600781a298ff 0x1d3a641c61d101d 0x8ec5564c8589fa 0x1aa634086a8990f)) (q (w 0x2b3240ec53d1039 0x18fa566c5a1078e 0x8ac5c94c898aee 0x125c3174c8b8c9e) (w 0x323e22b8520991b 0xd2c1a4836918fd 0xd9c16283429923 0x3256051827e9927))) (q (q (w 0xc1a64bc0350611 0xcc0ed8c9998fe 0x327652c86b69937 0x4fa64fc64f0b8d) (w 0xb41844ca1823e 0xf143254ca3805e 0x136409043c5878e 0x329e1628632994b)) (q (w 0x324a654c1df04fd 0x9346074c9382ba 0xd0c07383069957 0x9442e34cad8596) (w 0x19f462c4caf98c6 0x30ce6198b9a98b3 0x31fa658c1e10609 0x32ce183830903ba))))) (q (q (q (q (w 0x18f265ac5971459 0x32de5178ae30976 0xc5e18b810d05f9 0x1ca4006800f0e31) (w 0x1b6a65cc7290012 0x1fc4007800d0012 0x32ee0ea83088db7 0x32f600780090349)) (q (w 0x3c00680090ebd 0xb1c1824cbf8fa2 0x26662c58998858f 0x1f324bfc57512fd) (w 0x243b14cc187ae 0x1fa661c00d001e 0x33160bf817900b6 0x1cf2663c15508ed))) (q (q (w 0x332e0aa8cc98292 0x1c72666c10b0e3d 0x1e5a667c1190216 0x42668c7a11766) (w 0x1f7c6614cd3801a 0x3c00486aa9987 0x9aa66ac7ed001a 0x72c4014cd78396)) (q (w 0x11bc3074cd98f4a 0x3376143837499b7 0x26c20e4cdf8e0a 0xbf2671c39719c3) (w 0x13c59d4ce58232 0xdd2673c26b04ce 0xc4c1b94ce98512 0x33b664d830899d7)))) (q (q (q (w 0x6b215dc2bb05fd 0x33be2a681f105b6 0x6ec5f08bbd0345 0xc14183803305d2) (w 0x40c4134cf185ca 0x2b1604d8ac499e7 0x5e40ba80790a19 0x33de047867099eb)) (q (w 0x276267cc089030d 0x276632f851f0c36 0x2ec0224cfb8a06 0x15443224cfd8792) (w 0x1645b24cff8aaa 0xf5c3ff405980c6 0x2d9620d8419072e 0x34406682010551))) (q (q (w 0x95c12880d08403 0x340e276817a9a03 0x6120ebc1d704f9 0x341e0aa8d058112) (w 0x1ad2684c213103d 0x187432e4d0b89fe 0x275e1ae89d69a1b 0x1bea687c61d1069)) (q (w 0x13c10e46fb8896 0x140427f86b69a23 0x99c688826a9a27 0x3456263895e9a23) (w 0xc22685c5011a15 0x34660f28d17823e 0x74a4c3c1e3130d 0x346e13382690036)))))) (q (q (q (q (q (w 0x34762b68c1718a1 0x346e33786891a35 0x4f268fc0a5118d 0x8b413d4d21823e) (w 0xb1e1638c109a47 0x9ea692c09f1151 0x2d545d04d278152 0x13042638a2e9a53)) (q (w 0x34b60ef827c9a57 0x29061b98a410a3d 0x191a697c1510ccd 0x13643244d318b16) (w 0x2fce0ec8bf29a67 0x2e6a33fc67f0dc5 0x16c2371cbeb0496 0x11f43064d358ba2))) (q (q (w 0x17941ef85ca9a6f 0x145423685369a73 0x34f60aa832e9a77 0x2c7469d4d3f86aa) (w 0x14245e84b1d8a2a 0x24fc6a0c5370a66 0x13b44824d4393ce 0x351e15e8d3c9a8b)) (q (w 0x9e26a4c1c305fd 0x70c13b4d4b8386 0x353e22b898e9a9b 0x199a6a8c5030a41) (w 0x117c49f4d53822a 0x32762258c9c88bf 0x3072590c02f1641 0x2a543254d5588ae)))) (q (q (q (w 0xcba6acc5971aaf 0x2eb26adc353028e 0x2f4429c4d5d8b2a 0x2a3426785329abf) (w 0x358e22b85fe9ac3 0x14cc29a84d117a1 0x206c24184309acb 0x206e27a85208907)) (q (w 0x28826b3c115030d 0xec42c44d698512 0xe326b5c55f0ac6 0x35b630688bb080e) (w 0xbfa6b7c2f5030d 0x34ba6b8c26d0302 0x17442fe4d2f829a 0x35d6697866e9ae7))) (q (q (w 0x23926a9c10f1aa5 0x14544374d77999e 0x35e627988ce90df 0xcb26bdc4f30cbd) (w 0x245c29b4d7d8426 0x142428581631aff 0x14dc28589169b03 0x19542ff4d838a6a)) (q (w 0x70430c46558c2a 0x139a6c2c66f0d0a 0x188430a4d87891e 0x362636981ad0382) (w 0x99a67bc09519ed 0xed42c34d8b8416 0x8fc12185ff0bfa 0x279623e89e48b0f))))) (q (q (q (q (w 0x183a6b6c4951ad9 0xd546bc4d8d88d6 0x183c2f48a1c9af3 0x11d423d4a1d8c1a) (w 0x2cb4184447b943a 0x363e03b80d0965b 0x2cfc1828c0f17a9 0x14f469a4bd583c2)) (q (w 0x364627989d89a6b 0x364e5c482e517b9 0x18625ebcc0f17ad 0x289c0c14d958a7a) (w 0x3666276851e9b2f 0x1482679ccf3167d 0x70c2b04d9b89da 0x27d64fa85e29b3b))) (q (q (w 0x367e2da83ef0bc5 0x18026d0c3d1085d 0x136c3254da38aee 0x7546084da58b22) (w 0x36a636f8d6a9b4f 0xab43004dab8cea 0x36b604d8854855b 0x2bd26d7c2130661)) (q (w 0x16641c64db199ee 0x36d608183089b67 0x36de2bb877117cd 0x36d60f08db50305) (w 0x34f26dcc06507c9 0x245c2994d979b2e 0x35960c88d649b77 0x5fa6dec0f706d5)))) (q (q (q (w 0x804066824d026e 0x1a0e341860a826f 0x33926dfc3150e75 0x370627987a7062a) (w 0x37046e1c4f31021 0x370613e81c30a3e 0xd1a6e2c08b13e5 0x371e33188e791ce)) (q (w 0x20426e4c029027d 0xa541ba4dcb92ca 0x305c5cd880d1b9b 0x87c1a6836718d2) (w 0xbfa634c27b0456 0xd1a6e7c1c30562 0x4646348dcf139a 0x370425b8b4b10f6))) (q (q (w 0x31a60cb866304fa 0x37061b3836915f5 0x20c4b289f30f4d 0x37464f987a49b9f) (w 0xc34188828d0359 0x21ea6e9c37306ea 0x31a40418dcf13e6 0x375604489f29b9f)) (q (w 0x21ea6ebc9650f4e 0x373c1ad8dd71baa 0x375e47c87a69b9f 0x6b26ecc28112ca) (w 0x376e4ad831115da 0x256a6e5cdd91b95 0x113435b8673029e 0x21c2798dd98a42))))))) (q (q (q (q (q (q (w 0x1dcc40889f3010a 0x12bc43d87c90fee 0x373c6e584b7096a 0x8240e182649b9f) (w 0x51408183490612 0xdd40c28187069a 0x77c5eb42658cc6 0x303c0ea8c909bbb)) (q (w 0x3774439822902ba 0x9926efc7fd0cc6 0xd6c6f0c089050e 0x22e44b28ddf1bc7) (w 0x198c1148a889bbf 0x379608184a69513 0x21cc6f3c7891511 0xa0445c884912ca))) (q (q (w 0xd6c14082649bd3 0x37a4132c35b0112 0x5746484ddf9bbe 0x1b440ea82291bd3) (w 0x37ae3318ddd17ae 0x378a1bdc05506f5 0x378e25b8b4b1bd6 0x22e44248de70da1)) (q (w 0x9966f182650502 0x373c45c8ddf096e 0xac44734dcf832e 0x4644ad82fb028a) (w 0x239e33186fd062a 0x1c446f1c4b712c9 0x373e6e78de78e26 0x5f2473c8e70e21)))) (q (q (q (w 0xda43318c910492 0xd2c123836c9bd7 0x37be3318ded868e 0x37c63d389c90ea1) (w 0x37c26f9c083030d 0xfcc3304df19bc6 0x37d61868af50d6a 0x1d3c6fbc9c90f49)) (q (w 0x37c66e7818b1be2 0x20c183833b04f5 0x5140c181850206 0x12dc460851e8677) (w 0x37ee4f4827a9bf3 0x1b441b18229013e 0x21246fc88110e9e 0x2b041834dfd9172))) (q (q (w 0x95412583489bff 0xa0c57488a09c03 0x4a444b8373050a 0x140c6fe835b05de) (w 0x37e4408874f06c6 0x140e6e78df10316 0x4646e382b105f5 0x373e27d86b69b8f)) (q (w 0x371a6f8c0ab04f9 0x371e3cc887d1492 0x70c143808904d5 0x258c45c8305110a) (w 0xd1c1b383691986 0xea6fec6630696 0x12c05980b5076e 0x61c08b81110ce2))))) (q (q (q (q (w 0x2212025c677030a 0x2241ad80b39092 0xdbc1a481ad0096 0x233c05ac34d06c2) (w 0x1d843ee81290cc6 0xc6c6fe82cb0f7e 0x312c5eb43b7863e 0x17d41ad82810fca)) (q (w 0x197466f83750b9e 0x4a433180b50fbe 0xb2c3df87610fba 0xc6c3828dfd0c3a) (w 0x190431e87e7063e 0x271a05ac7e70c3a 0x19741ba83f50482 0xec05c4cdf95ce))) (q (q (w 0x12c1f883f7010e 0xdbc0d686770dde 0xc7c1db8cdf06c2 0x1efc3b087dd0252) (w 0xee30e8ae70976 0xd341ad80b30691 0x198c01d83731192 0x1f9c05a8dfd0596)) (q (w 0xac446f403b8e0a 0x56c3b1811f060e 0x1f9c6e3803b02ba 0x12e0cb85030fd2) (w 0x337c3f289a50c79 0xa0428285cf196e 0xdd432f865d063e 0x1f7430e893715ce)))) (q (q (q (w 0x1d0c1b187bf0ec2 0x12c0c580b38fd2 0x1e8a025c5030fce 0x12aa05acafb0b2e) (w 0x9f41ad40b986f2 0x20c0e18261076f 0xd346c843f78502 0x35c2281c663068e)) (q (w 0x4640c1818707ee 0x19de6c8804a8a0b 0x305c41c81cb06b5 0xbfc32589810b2e) (w 0x24de4b2898f095a 0x24da4d2c38f085d 0x62c44989f30106 0x464158804b1166))) (q (q (w 0x10bc1c784a8926f 0x101428b89f30106 0x18a402e807f095a 0x3dc172817d0c92) (w 0xd240c5804b126e 0x101608c8663069a 0x9240be80f10599 0x12c28184050376)) (q (w 0x198c33b834d0692 0xd6c1158bda880b 0xa0414a88c90f46 0x1a04351832306ee) (w 0x1e6c31a812903da 0xa1c13444a98eaa 0x224c10f835b1252 0x12a421d864905ca)))))) (q (q (q (q (q (w 0xd2410484050dfa 0x19dc1a6836106ba 0x22cc0c586630a06 0xa441bb44058096) (w 0x139a254c3110877 0x10140a2850389e6 0x1ad44eb8dd2880b 0x12bc22684a90d6e)) (q (w 0x13cc4b28521096a 0x19de35483648c53 0x129a351ca490f4d 0x355440746a9895a) (w 0x90c13e8893053e 0x19bc3c881c3046e 0xbfc33386711ba6 0xc3404180870112))) (q (q (w 0x61c0a9814f0622 0x1fec3e5818305f6 0x62c38987770ffa 0x2dda3c8c2b10232) (w 0xb943248937895a 0x2bb46e947918f22 0x27cc4ad8cdf810e 0x198c3c88347069a)) (q (w 0x1c4c3bb87fb0f96 0x101435187a70316 0xa6c63f44058096 0xcec59f81d51b26) (w 0x224081835b0612 0x51445981850306 0x12b46e483088677 0xcec0088965023e)))) (q (q (q (w 0x286c18346a39172 0x5740b486a30f23 0x23fa351c18b028a 0x37ac63f4d918152) (w 0x4c409a830903fe 0x372645986490c8e 0x374e4b18deb0011 0x198c1a4805d02f9)) (q (w 0x165c13c89b49bd7 0xcd463f81ff0406 0x26d66f5834d06d2 0x3e43258dd3034e) (w 0xb146e48ca713f2 0x380e45c88b30316 0x192c0ff800d0349 0xd9c1b48131023e))) (q (q (w 0xd2c1a38307060a 0x22cc33186a31c06 0x1a8e202804b1172 0xc1a701c1ff0c95) (w 0x574439811f0676 0x26d4439433b9172 0x27e407c864b1ba6 0x22cc1628dc9194e)) (q (w 0x1de24dac18b1172 0xd9c1b481311c06 0x26d41a38307060a 0x101435187130676) (w 0xcee02586630316 0x1d02202c30d15e9 0x256c39d46a386c6 0x374e144880e936b))))) (q (q (q (q (w 0x37ba701c30d0cdd 0x186c30b82b1157a 0x198c25384ad0c92 0x2e9c1ad4abd8232) (w 0x32561158c949bdf 0x33ee39d836319f5 0x381612a824d17d5 0x139a703c78b0c91)) (q (w 0x381a704c1451182 0xac44b28e07895a 0x2764331834d068e 0x69c01e8ca09c17) (w 0x22e43248ca7093e 0x38244608e0a9943 0x3836029826c9c13 0x5142734e0f8386))) (q (q (w 0x384e4d587509c23 0x12c19d8e091182 0x3826055827e8677 0x464703ce07094d) (w 0x385e15887991c2b 0xd340c38cdf0305 0x1f7433189cd068e 0x46470b87bf0ec2)) (q (w 0xcec38287990096 0x62c4e4874299bf 0x337e19d879919be 0xc1c0ae811f0ec5) (w 0x2f5a6fec8b91bfa 0x37240ea89f9123a 0x1d8c442815d1922 0xb146f0835b1092)))) (q (q (q (w 0xcec3ef86631bfa 0x65c66f804b1172 0x1fa2025c33b0e0a 0x62c48ec74313be) (w 0x12e19d804b19bf 0x27244f980890de9 0x372643d851e8677 0x1c3a6fec4b70a3d)) (q (w 0x385e5d48703088a 0xbb25f0cbe10019 0x198c4414e19826a 0x386e2c985709107) (w 0x2a64324849b152d 0x27ca54bc04b09da 0x1dcc6ec4e1d87ee 0x12d425787c90fee))) (q (q (w 0x2146348dcb096e 0x12c2768083010e 0x266c18a8dd098d3 0x37541ad4c6998d2) (w 0xac42768dc918d2 0xbea634ca970096 0x239a6e4c119062a 0x143a473ca9718d2)) (q (w 0x239e02588e70316 0x198c0b8816b068d 0x12c4738c698a1e 0x372e24d8ca691cf) (w 0x1c426e8c4b71bbd 0x62c4b284b704ca 0x3744408426591ce 0x62c47382650e26)))))))) (q (q (q (q (q (q (q (w 0x143c47382cb152e 0x9960258c690096 0x239e08c82b11c0d 0xd241ad81df1109) (w 0x5c40b58de10612 0x19240cb87050262 0x1e641658dcb19be 0x12c132866311ce)) (q (w 0x22161328dc682e3 0x2cc0c5816b0075 0x1fa40b887e7110a 0x12c634804b04ca) (w 0x12541e584de8077 0x183a025c6490c8e 0x2ce2378597054a 0x87c0b5c29904f5))) (q (q (w 0x23a456d871c82e3 0x22161138b7e84cb 0x9f2473c10b16e9 0x32f254bc29d03aa) (w 0x13b42734adb801a 0x32f630d8a0698d3 0x1c3a66fcde10e09 0x220c0d24dc78112)) (q (w 0x254a6e8c9af068a 0x13d4273495387da 0xe7a6efc1491bb3 0xa944494e1f8d76) (w 0x377c39d4e218546 0x38966ef874e9c47 0x389e47c83f7030d 0x19d270ece1d06ed)))) (q (q (q (w 0x112c356435f86be 0x1c4418a86fc9c53 0x38b60d183049c57 0x33b2717c009001a) (w 0x1802676c8b3023e 0x25143f14e318512 0x1c4a719c7cd0e86 0x26c51d4e3589e6)) (q (w 0x229271cc74d1c6f 0x198c70048a5893e 0x198c1b38a5a9c03 0x23246b7826a94b7) (w 0x1ad457a4d6f850e 0x38f6223898e9c77 0xc7c18d823b0ced 0xa1c464837504d2))) (q (q (w 0x28ec39d4e3f8f4a 0x390e2a4863e9c83 0x39160ce819b04d9 0x38ea723c31506e5) (w 0x70c1364e3b8636 0x18a43dd4e498412 0x1d643d487af0dfe 0x209c37f46298f26)) (q (w 0xd6c49480890232 0x21544f987928f53 0x1cf2494c03b0f52 0x13d44da4e4b9bbe) (w 0x26d6725899702aa 0x39363cc884d0f59 0xec494818b136a 0x26d64ea86b69253))))) (q (q (q (q (w 0x61c727c1031659 0xa1c729c0891ca3 0xd6c49486ff1cab 0x26ac39e4e578076) (w 0x1a841914bb19762 0x395c0c58bb08d43 0x38d44cb4bb18076 0x394272cc0891caf)) (q (w 0x396472b8e5b850e 0x2ec44948e5786b6 0x397e46089969cbb 0x397a730c2130665) (w 0x2ec65d88e5d0316 0x198272ec09b1ca1 0x18340c585cf1182 0xa2414387e50e0a))) (q (q (w 0xd541ba82811692 0x2ec43d6835b0fd2 0x396c3824b498076 0x398e0a381849cb7) (w 0x26c72d818b0e86 0x24a41ad8b490f9a 0xee01d8bb10f5a 0x2152494c203054d)) (q (w 0x33dc5374b499cb2 0xd3c1a8885506ee 0x29be0c183750222 0x21525d8c36f0661) (w 0xd54510833104be 0xcac1344e5982aa 0x15342a4863c9cb7 0xc7c1a881ac9ccb)))) (q (q (q (w 0x1cf2733c6b50636 0x21fa734c7ab1c6e 0x7c4133487f8f36 0x82416c83231cd7) (w 0x198c1a6834906ee 0x1e5457686a506ea 0x51408c81170eaa 0x61414386351cdb)) (q (w 0x39be0448129030e 0xdd433783610e25 0xbec2828311061a 0xd2433382b10412) (w 0x60c0a2814f068e 0x1c1c37b87010cc6 0x25473786fd0232 0x2762282c35b011e))) (q (q (w 0x39c61a687131c6a 0x4647388505030d 0x14161ad8e6f0dfa 0x12bc737c14f0d59) (w 0x24c427383b307d6 0x38d4739c98f12ca 0x1c1c37b87010e26 0xd2273ac095011e)) (q (w 0x40c0a283091c92 0x198c73a8187030a 0xd6c2828e551ce2 0x25946b7887a8a0b) (w 0x1d5471f4d6f8112 0x59c1928dd50f36 0x39546f38d6f0112 0x14162828de706b6)))))) (q (q (q (q (q (w 0x33ec27381451579 0x37547204abd9756 0x33ee282835b0112 0xd6c67d833b0df9) (w 0x27cc3cb433b8a0a 0x35be72a835a99f7 0xcec6b78ddf0de9 0xfcc51f433b8a0a)) (q (w 0x355a282c65b0cbe 0x202c23786090bca 0x28fe3fe880f111a 0x60c133834d1089) (w 0xa24422c66306ea 0xdbc6724d6f8396 0x38a26eac9d9108a 0x12d42738521029e))) (q (q (w 0x1d543cd8ddf895e 0x2546b784a70f2a 0x35bc3d34de7811e 0x35be0c38de709e6) (w 0x1adc6f3c4b5117d 0x19cc27384f109de 0x45c088808f0302 0x4643ca87550f36)) (q (w 0x38a473681849c53 0x18d409482891ade 0x38fe1b38ada9adf 0x10403b83470696) (w 0x33fc06980d10562 0x12b421b828105fe 0x147c2908845028a 0x363a724c66309ce)))) (q (q (q (w 0x1fec57a4d8f8546 0x2e40cf82d315da 0x60c42282ff19ca 0x72c72484f31ce3) (w 0x1922724c0950106 0x12b40a28e7594b6 0x2b5e56b84a709ce 0x11bc0598d8f15f6)) (q (w 0x35bc0418e490f46 0x25943d34e49830e 0x3dc09e84ad1cef 0x39e62378d8f15f6) (w 0x336c1688e010169 0x2bb41408af50c1a 0x1e6c08b86351cda 0x1e8c23787950eaa))) (q (q (w 0x2c8c0ad81850232 0x1e8c0598e790106 0x35bc72481030232 0x152c58a4b238252) (w 0x161c6ed836519de 0x19c418686a70dae 0x38740e280b90cce 0x21141ba814f0336)) (q (w 0x23c04a83250306 0x2c8c0b386350512 0x7c4191436586b6 0x2bb442586a505b2) (w 0xa240c1884506ea 0x4a41b287550f2a 0xd961ad80950c6a 0x33bc353c54b0cb5))))) (q (q (q (q (w 0x66c70e8aed1bb6 0x27641ae83611baa 0x2c5605c818309e6 0x223440285a7175d) (w 0x2c5473881c3147e 0x28fe1ad80951646 0x26646c78ad718f9 0x1e8c3cf846f0166)) (q (w 0x2c8c0418365147e 0x14fa1b2c18706b6 0x31f469889490b6e 0x2cc4cc89a91b1e) (w 0x20c71487a308de 0x2c8c08c879f0cc6 0x8ec43f45b786b6 0x9ac13482d903e2))) (q (q (w 0x21fe3aa837506ee 0xa243d1846f1279 0x1e7c2db887f0502 0x4a459183650232) (w 0x2a521b2c63506b6 0x5e40ba86490812 0x102607b836714b6 0x464422840519c9)) (q (w 0x21161d7839e8b6f 0x256c0a48abd0ea1 0xcec01d83651c46 0x21fe10180d286cb) (w 0x1afc0e5839f0955 0x53c57686730b6e 0x23c04a81190306 0x12d43b987f70f92)))) (q (q (q (w 0x61c1ad8b77096e 0x21ec73b45b78232 0xbf21b2c3650b6e 0xfac27445b79c4e) (w 0x145a51fc4f10a42 0x13cc439436586ca 0x2f7425681e50a3e 0xc1c18482c51942)) (q (w 0x22cc45c81830206 0x2bb252dc15d028a 0x40c35281830172 0x66c0f883090646) (w 0xb6410482670386 0xdd41a6884b0692 0xc8e14482ef0cc6 0x1f1c40784f31ce5))) (q (q (w 0xc8e191876f0fe6 0x2cc0818d8f1931 0x51452d818308de 0x38fc1a346a59166) (w 0x2cc6c78c7f1922 0x198c352832308de 0x25445986350252 0x332352c083011e)) (q (w 0x50403b8a9508c6 0x22cc01e811f19da 0x1a96352835a94b7 0xc8a52dc0a514b5) (w 0x8240298c910166 0x61418481c304da 0x198c0c38103022e 0x2b2409488b30c6a))))))) (q (q (q (q (q (q (w 0x224a191c35b0d4a 0x1a9623780b31b1e 0x51455ecbab09cd 0x2b5c7058e1295af) (w 0xcec1b283231756 0x8941a443238076 0x2940f28b9e95af 0x2ae258ac03d023e)) (q (w 0x10dc0664ab98cc6 0x4e4256816d0a46 0x140c4394b238282 0xf45914b9f828a) (w 0x40c0c28083173e 0x56c0ae81450306 0xda403b817a9647 0x137407c8c9b0a1a))) (q (q (w 0x50409c8309116a 0x69a45ac03d023e 0xda46488347044a 0x2e7e33181b5037a) (w 0x2ebe3bc8de318d5 0x32863688de310e5 0xc14276833502f5 0x107c0fd852100da)) (q (w 0x28406680cb086e 0x2ebc0208ca100de 0x2ae445c88b5173e 0x1463843359646) (w 0x22d611385c6883f 0x1d3a591c6631c02 0xcd455e81491bf2 0xec19d83650646)))) (q (q (q (w 0x9240ba43238a2e 0xcd633183690692 0xcee331836915ad 0x334a1b2c9d71a25) (w 0x224a55ec009001e 0x80c5164ad785ca 0x3402088cd173f 0x145a5d7c8b3044a)) (q (w 0xc8e1918c71881e 0x3286002800702c9 0x592669c46f1b1d 0x612676c00f001a) (w 0x366409b47a98f52 0x12b454a846301a2 0x3404206413780ee 0x5bc1c68bf508c6))) (q (q (w 0x4f402180f901e2 0x49c03b81370282 0x27bc66988b31942 0x2841004137828a) (w 0x5b454a816508c6 0x10409c814101e2 0x49c09b8ced0166 0x39da09bc8b31942)) (q (w 0x5140b6c1830232 0x4dc07b813d095a 0x5143d48ca1024e 0x1ec472c87fc824f) (w 0xec0938516826f 0x309432441278646 0x5be60d8a950086 0x18a63d481550c51))))) (q (q (q (q (w 0x14341fd806d0361 0x9340ba817b01f2 0x334068803d048a 0x396443947a980ee) (w 0x2840528c1b8eb6 0x27646e947a98f52 0x5d4276834d06ea 0x1dc3d480f102ee)) (q (w 0x30966cd817693b3 0x3094669c0f90719 0x276421b846908c6 0x1e4a4ecc077037a) (w 0x9540ba4c2582aa 0xa8c3d4860d01e2 0x1ea603b89d908de 0x33d40bc84d30f0d))) (q (q (w 0x1de472c8b8a93b3 0x13b44cb875a9adf 0x8040bd80a1014a 0x29443f8d569b1f) (w 0x363c03c806f1836 0x4dc3148d6f0082 0x276243fc36b06b6 0x2cc43f4c1b81e2)) (q (w 0x35bc4ec80f9107e 0x18a43d4836b1836 0xd6c19181370076 0x276603c816e90ff) (w 0x5da60dc0f702ea 0x3dc50484ed13b2 0x4dc43f8c1b05d2 0xc8c1ad803b0c52)))) (q (q (q (w 0x23c0a68b60826f 0xdcc1418285012a 0x28841aa81870306 0x1f3c3cb87db0232) (w 0x4dc3d587bd0eba 0x49e191835b024e 0xe3209bc2e902fd 0x5da314ca951536)) (q (w 0x49a43fc17b1b7a 0x353c37f412798e2 0x395c4ecc7bb0f6e 0x3e402281429413) (w 0x22cc54a86290706 0x10340718bf496c3 0xfec030897881c7 0x25ec18480e3166e))) (q (q (w 0x28744d48a03049a 0x118403e85e90c12 0x6d45b08381070e 0x2d82071cca11166) (w 0x31c64598a951526 0x316e49e8c5b054d 0x25e2428c0eb10a1 0x31c41c0846118b6)) (q (w 0x2fd46508a0901c6 0x38e428816500c2 0x9341e08cd302fd 0x4f262dc0d1085e) (w 0x11a41c680f91436 0x126c2864469952a 0x192c324846918b6 0x103262dc8b3152a)))))) (q (q (q (q (q (w 0x316c2318d0118d2 0x804231846898b7 0x4dc69844699166 0x5bc4bc8d3913e2) (w 0x334676804301ee 0x316c234846f0166 0x19c02d806101c6 0x3284428816517ea)) (q (w 0xc8c01d8663028a 0x3482071c1271166 0x2a543148b6101f2 0x394c37f41379166) (w 0x118450e82811cae 0x22cc1ad8137070e 0x4da234c1b51412 0x182209bcc7112c6))) (q (q (w 0x21fa314c60d1252 0x118431484070816 0x4de5048469026e 0x25ea234c7a906b5) (w 0x22cc6d2859b1126 0x3e424d81788c53 0x192c3248629071a 0x22cc0b78a9506d6)) (q (w 0x363c0d9836a82df 0xdaa314c2010142 0x47467a830705c2 0x328c31447a981e2) (w 0xb8460d42018402 0x2cc4d4897b1126 0x21fc20387a90402 0x5bc1c3846300f2)))) (q (q (q (w 0xec071813708d2 0x38e09388b30646 0x145a093c0f902ed 0xa1c68440e381c6) (w 0x5be4498e2e826f 0xc22100c1a71c59 0x397c72542e183fa 0x1ee2071c32301c6)) (q (w 0x1e9a203c7bb1bc6 0xc542db44639cb2 0x1b2422e44698232 0x13cc4cb46298d62) (w 0x29ba428c8110f53 0x1ddc3fd87cb02aa 0x97c5d8487f9442 0x336c2ba88550c86))) (q (q (w 0xa244b28155101e 0x214425b887f0502 0x2022203c4071692 0x101c1ad487f91d6) (w 0x19c2071c32301c6 0x45c08883091c1e 0xc8e0c281870206 0x145a203c1110305)) (q (w 0xfac1bd40e381c6 0x24a62c7860e91d7 0x6b2202c40506e5 0xb640e589f18b0e) (w 0xbec6b887e50622 0x1b7410482b10d4a 0x1c142048349068e 0x2540a288a715da))))) (q (q (q (q (w 0x61c0c180830112 0x1d843ee835b0cc6 0xd343f387df0f7e 0xec3cc81190f32) (w 0xd22352c0e30a2e 0x220c0ae82c5175e 0x22e43318a5b0ec6 0x1c141a687e916f2)) (q (w 0xd6c071803b1bc2 0x38c3f385170d4a 0x25457684048d4b 0xd6c0c3818306ea) (w 0x4643df87610fba 0x101607187990d4a 0x1041ba82810195 0xcec03784091986))) (q (q (w 0x296c3b180a102ba 0x337c48e88b90fbe 0x1f9c352835b0076 0xee28b840501c6) (w 0x16da202c28911f1 0x38c3cc887d0232 0x2bb420344098c6a 0x37422dbc09519ee)) (q (w 0x18743f446a58cc6 0x22e435282b10c2e 0x16dc19146a5869a 0xa0c142831b035a) (w 0xd6c352837506e6 0x10243df87610fba 0x1d8a01dc0e30076 0x1fa2191c15d02b6)))) (q (q (q (w 0xec3d6835b1cb2 0x5546cb403b81c6 0x1026105826881c7 0x2c622dbc445121d) (w 0x70c13346a58cc6 0x24761cb85629107 0x28263ea85d10fad 0x28763a08367197d)) (q (w 0x1f6252dcdbf0e9d 0x31aa537c797062a 0x50a58ccafb062a 0x3c3674b4981f2) (w 0x4f2367c00d0012 0x26a25b0c4d301f2 0x12d44af4b798bca 0x2400786cc92bf))) (q (q (w 0x1f1c43a4baf801a 0x217a5d8c76f0fe6 0x9545cd485f83fa 0x13cc4054bf58c16) (w 0x2d4615e8b509837 0x4cc54a80710195 0xb8617081408267 0x147a4bfc97f0c25)) (q (w 0x70c5d14c5b9bbe 0x31a625b84a49747 0x269a4c6c2131319 0x23b45bc49a7895a) (w 0x162c32584d3152a 0x31c627a894496f3 0x334e0a983db09d5 0x301a66fc24515b5)))))))))) (q (q (q (q (q (q (w 0x14f46374ced8396 0x1e9c4ee873a99eb 0x27b2680c7970f42 0x341c38649ed87ae) (w 0x84c4034d078f6a 0x21543dd4d098f6e 0x5be007816e9a43 0xc2269cc09b0f55)) (q (w 0x27b43824d6f83f6 0x35c60aa833093db 0x198c3528c3d15b5 0x4740d14c3d98fa) (w 0x363e1838305135e 0x2eba6ccc4b91419 0x132c3ec4baf8fea 0x132c3dc4d9b8e46))) (q (q (w 0x1c4426586f29b4b 0x147c2908d9b088e 0x2af63848abc9b37 0x36f639984cb1021) (w 0x1cca6d2cda50e3d 0x2dc40c34dbf91ce 0x147c2798c309ba3 0x13cc6de4c318a46)) (q (w 0x12e43994d9b9b36 0x30c66cd8c309bab 0x364a6cdcdbf0fb5 0x5243a04dbf9966) (w 0x376e0c381830136 0x1f6a6efc4b90e55 0x28243304de19412 0x127407f4df98fb6)))) (q (q (q (w 0x18f224ec17502f6 0x1eea2f9c65b0be6 0x55437f4e0b82aa 0x383e0c381830112) (w 0x28b2709c4f30ef1 0x24bc4074e1d8b16 0x1eec109880a9c47 0x38a65ba87d69c4f)) (q (w 0x38b613680530309 0x16841c183cb1541 0x1fb2550c2c5145a 0x31ac63f8c7b106a) (w 0x20d2717c2c5175e 0x1c4441c870f1776 0x2eee11785cc9073 0x320600680091901))) (q (q (w 0x61c0c181551a71 0x39262bb86429c7f 0x1472725c58f1735 0xd449245f38be6) (w 0x394e4418304924b 0x7a2496c11d1259 0x31046084e57806e 0x320c5b54c4192f6)) (q (w 0x115c4874e5f900e 0x1c660ad87189cdb 0x15b2681c06f1a05 0x1b3a738c1dd0406) (w 0x358c40646cf8e8e 0x12e43974d638e22 0x39e625c871e9ce7 0x11a73dc4b90e29))))) (q (q (q (q (w 0x39f606580d10792 0x33f263ac25718e9 0x66c6774025804a 0xcee0ae833a99df) (w 0x2f822c6c3850b19 0xe243464be18aaa 0x3a60748bbc8d1b 0x29e2456cc431159)) (q (w 0x6745564a798a92 0x2ef60ce8c86955b 0x19fa51ec54b1479 0x62c58e467f8a96) (w 0x321e1c18d5c963b 0x27d267ec18b1a85 0x193c5a949f58a96 0x350e28a8d8096a7))) (q (q (w 0xaca0d5c1ab0b0d 0x6f423d42b3833e 0x161e4598bdc88f7 0x1a0a5eec8b31b25) (w 0xe1443846839886 0x35766218d6c90e3 0x4ca23dc2a308f5 0xe0c5ef41318262)) (q (w 0x2f7e48188348267 0x20026b6c7d70fa6 0x20e26c0c80d1cbe 0x1744386483988ae) (w 0xde42524d938bfa 0x2034641891a9cbf 0x69c1a5491b8e5e 0x3a061258ada9cff)))) (q (q (q (w 0x1f8a741c2450465 0x19cc62a4e858ba2 0x3a1e453818298ab 0x1382744c10b1299) (w 0x233a745c5371346 0x13f439e4e8d89fa 0x190c4978c529d1f 0x14cc2688a8c9d23)) (q (w 0x3a4e2248b7289a3 0x2e8274ac25518c5 0x24006800f0346 0xb2c0d34e9798fa) (w 0x388e7488e229d33 0x1eb2748c1e118a1 0xc4f04e9b896e 0x3a7625f872a93c3))) (q (q (w 0x22b274fcbd506b5 0x2a46364c339866 0x3a8622a86b498db 0x30ca751c4b70fd1) (w 0x15c5564c039806 0x3a9e22b8e349d4b 0x3a860d6844f1d41 0x10c2754c2090661)) (q (w 0x3ab65a68eab84e2 0x233a746ce8d0e99 0x88c13d4eaf9d1e 0x3ace0db8da69d63) (w 0xb0a75aca2f1375 0x398c3a84eb78c4a 0x1d42064eb98f76 0x2f965f282789d77)))))) (q (q (w 0x3af663584b71985 0x3afe40684b70fc9 0x3a4274dce9b0f71 0x39c60f4ec19d66) (w 0x358a60fc3070242 0x203440888090ba2 0x20e641c85229ac7 0x1eec3db8d0f0f65)) (w 0x303e0ea8c0e9d87 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(18,114910240563337),(29,123160269013145),(37,1121530462668038296),(44,584376614251204040031361687691),(70,463924093235093521),(89,1121528812259319953),(90,75264229273503114548084790),(92,548886),(113,12281413691),(116,6936818040514165268627),(145,12215058583),(146,9150670557827942441133),(147,66498779112442267255906444),(152,5050884557557899726109563908374667),(153,1008923428546789520),(155,58827831894033),(176,12483526811),(177,1026944424327389391),(181,788225053955334286),(182,100062068408346),(183,1026921332435419304),(184,842269349196734606),(209,91819019944070),(210,94018043199622),(211,98416089710726),(212,124804368777350),(213,13282196227155414196269),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,194620672491619),(227,2089335797133173826439968242941962),(228,544992186337779753),(232,10846928735012546469894),(233,10847144912192706764806),(235,792729753027199111),(243,819750800968704134),(244,1035923583082487942),(245,1035927981128999046),(256,100615112966278),(268,10994520702001000833034),(269,10994736874783114616842),(270,10994736881380184383498),(280,1053944579064430763),(281,1053937981860438154),(282,1053944578930204810),(306,136351656902713),(331,2271877479334687806636249575604240),(341,131953275027600),(342,1121515062055010352),(345,2028404386284037923462673126735878),(349,265742617134940179),(353,11289668611578937106450),(355,102266863665299),(358,100067639189650),(359,102266662445202),(368,7969817691493806317718),(395,66524144779289),(401,8264983604474263158880),(410,67404514305009850864844948),(413,1004405532851937419),(429,1425454),(431,123616354679158742280585245),(434,2535548817784198423396314847182882),(440,68723436617776),(445,262473514573395310948597170203),(447,14794739153262386675778),(463,12027736546106405347334),(475,96768164479022),(482,16711819465),(494,12175328513094859710474),(507,3288653839),(514,66528037232687),(515,213011),(516,265738769448411150),(520,1859700),(527,10470252679),(534,8191291231262544814215),(541,3758432273),(544,9187559539076260069576),(556,2271877492634163252127011237855298),(559,8412728726838752960665),(561,100059517993007),(564,991287),(571,3691200537),(573,1121528812594897041),(577,594278926894230729243063615630),(590,465519862336850895076083253388),(596,3691323409),(616,72846193360510996045889689),(622,136354476007629),(636,8855495625551522644155),(641,8389402650),(642,20771540470983943131799324541116284994),(647,15034196124),(648,62128917250065),(649,14832705692),(671,1917155),(672,1884387),(673,136355079839911),(706,13282160193960348811304),(707,1121528264047100071),(708,13282196226605859799080),(710,1085496168560730313),(718,1117024664621465800),(719,1117024664621465768),(720,1080992019110232232),(721,1117020816129196200),(722,1117024664621220008),(724,1013422079767593006),(731,4612194984015663063088),(735,16846184619),(751,13429734148749316948012),(752,2515288693821595256373964144181282),(753,13429788193594314162220),(757,131957302050988),(758,130307833176236),(759,131957301805228),(761,37783396497502685113319512),(787,2535600817311215543840439949131810),(788,2271877489007275099306782794203152),(789,13724936103172250435636),(791,16645005524),(792,16645005492),(793,16443408564),(810,37783101268514568109703216),(819,14351864145614343323654),(820,8486502186836680622214),(821,14499438098204019736582),(822,14647012050793696149510),(823,14315123789751604543522),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,2515266397298923014271456770277404),(828,3186959),(829,1582191371073917348503010435743750),(830,14499591230488700059682),(831,277331515939561726010775109666),(832,14794739135668052885538),(833,1121528813937098924),(834,3187043),(835,8228094636420488282251),(836,3186983),(838,8892389116998885998797),(839,3186987),(842,3350827),(843,163425616307353245215308726278),(844,3186995),(847,16617053857906804222975521130776256530),(848,118479157797546218477649944),(849,927827293534535741),(850,8670987650768647307402),(851,68727262191708),(852,1777686),(853,1035908187906162790),(854,2028448957264014187361744988487686),(855,3187015),(856,14647165200672710262850),(857,3285347),(858,14942313105852063088706),(859,15052993570294320398402),(860,3285353),(862,3318087),(864,3187019),(867,128657693171850),(870,1080944184179867760),(871,810742502202245148),(872,1116972981198831736),(876,2271889873848535090615370251567138),(877,1053941280395296874),(881,75264524655624065786445995),(884,67103057766501668680491147),(886,1126029664449683595),(887,14942407690241203339330),(888,65288746488181016082055303),(892,5302206534),(893,563012082808397901),(908,56523075042764573104979992),(909,1103507267864068296),(923,58830784954447),(937,72846340947973834312122568),(939,819735405792378934),(941,837749804301860922),(943,927821796849270862),(945,1008886590141939808),(948,614091105900292577526392905928),(950,614091105900292577526392914120),(952,544999333566062641),(954,4612231017761558331496),(956,98967590600828),(958,128108541304966),(959,74961518356394072629215380),(961,1040455772629557383),(962,1044962121035997319),(963,136904030486741),(964,1548336),(965,2007090),(968,12282380314),(980,8389402683),(1033,95667176218673),(1034,6980165699),(1035,6980165667),(1036,125359158403281),(1037,6510215197),(1038,58830852251727),(1039,26391433527313),(1040,9150621011627119288416),(1041,9150621011629736509529),(1042,9150666047626010296409),(1043,483350),(1044,136351925075990),(1045,8670969627573977489550),(1046,8670969627573977735313),(1047,1126002719569379420),(1048,7583760401),(1049,123157785346075),(1050,544999334170386520),(1051,126456320278555),(1052,74962256289169476133068888),(1053,74962256293719262832951494),(1054,68916963049800271264268430),(1055,1026937277300465809),(1056,1058448728514674830),(1057,463901001410535466),(1058,12027736552154121953286),(1059,100617059221639),(1060,100617059246215),(1061,7583760431),(1062,483383),(1063,1080949679992578107),(1064,136347495702587),(1065,12282380311),(1066,483342),(1067,4464621021529240969264),(1068,544997683829014576),(1069,8302034746099316695182),(1070,66524144877606),(1071,126455515504777),(1072,132506722082992),(1073,109962371203209),(1074,9224435015571264102539),(1075,9224457533569333829771),(1076,2028478670243140771177216585777168),(1077,1044962122311065775),(1078,136904768757913),(1079,1085491219751624864),(1080,8892344075503443116185),(1081,80273610948732),(1082,2028448957264014187371642338213922),(1083,1040432131183337622),(1084,32439284318230),(1085,1117015865104736310),(1086,1117015865104793657),(1087,9150639005139001606187),(1088,14315123807345938333762),(1089,91812442529834),(1090,9224457533572756496557),(1091,1062978718233223343),(1092,32989308706842),(1093,16779059407),(1094,1121524408642306150),(1095,103916131229862),(1096,1040432130981970062),(1097,1026919683100868776),(1098,10469482555),(1099,8389001245),(1100,842269348726947979),(1101,194621343613030),(1102,128653330300989),(1103,544997684231585830),(1104,614054529363309102598229131288),(1105,1053965465020031072),(1106,134702188167317),(1107,123155772080155),(1108,842269899086741643),(1109,932347939015483531),(1110,9150670557827942449320),(1111,134702658117778),(1112,1035930179346415643),(1113,2040037),(1114,9224435015574619644077),(1115,102816619348115),(1116,102816619372691),(1117,132505715417264),(1118,483353),(1119,62128917250121),(1120,15033663581),(1121,1126029113016426669),(1122,131957301846188),(1123,8523395675534191083655),(1124,3758481425),(1125,8634076139426088599690),(1126,6494024117452704669832),(1127,68727597662268),(1128,130307833036972),(1129,1085492869623087313),(1130,2028404384168011861222355525255174),(1131,2170465435547780508135207559380998),(1132,481917598876090382),(1133,1117021357562339383),(1134,8191291231260732743815),(1135,8389599282),(1136,58830784905258),(1137,8633913992245169733770),(1138,32439351566358),(1139,5301985305),(1140,136349642858551),(1141,262473514573408822846990909467),(1142,1085492868750647503),(1143,32439284351002),(1144,463924642386993199),(1145,75566128632955950789484595),(1146,1126029114626760843),(1147,1126029114626662539),(1148,8120623152),(1149,6577152055),(1150,103915594293390),(1151,96218677321870),(1152,8892330556458223648903),(1153,113257818792014),(1154,1085491220020134095),(1155,131953073455153),(1156,131951059410991),(1157,563012083009683516),(1158,12282150963),(1159,563012083009585200),(1160,1026942225639629000),(1161,1080963428250878096),(1162,74962293209726508034818248),(1163,1121521666642092236),(1164,100616455241779),(1165,1117024659184681016),(1166,56631426146342),(1167,8486502192334641946826),(1168,1171515),(1169,62129386938385),(1170,119310837670039),(1171,819734300642893839),(1172,1085494517749383337),(1173,213017),(1174,100617461899411),(1175,68727597629496),(1176,8389402698),(1177,247613398214211335395356065798),(1178,127007620407462),(1179,1777719),(1180,72543851211628798608523421),(1181,563012083009732682),(1182,1121528813870252208),(1183,1026944424662892697),(1184,132502963167313),(1185,1085481867526471705),(1186,58830046748701),(1187,8892384613399460028624),(1188,1126034609567867050),(1189,5301813265),(1190,3959660566),(1191,999913480378343563),(1192,5301985306),(1193,262471398731836522570574807046),(1194,66527433523225),(1195,508966138433773641),(1196,508966138500882511),(1197,450586),(1198,1085494518957400233),(1199,6510207049),(1200,68725987016733),(1201,100616656593031),(1202,8389402712),(1203,544997684231815238),(1204,14026547292),(1205,9224439519174247137453),(1206,5906153527),(1207,999913480378728583),(1208,8191286724910715617415),(1209,1085491219147604103),(1210,9224453029973129404618),(1211,8486502187386772472008),(1212,69520909405732027682111622),(1213,1035928531555958952),(1214,1067476821644869837),(1215,16710967394),(1216,136904701575337),(1217,1044962122311254216),(1218,2150183021712667094620374800023562),(1219,1040455772629491847),(1220,1121530463808970968),(1221,8191291231262276378759),(1222,58827831918639),(1223,8389402704),(1224,8671005664617535496397),(1225,71032878431577794735104200),(1226,1080992019110232231),(1227,753723),(1228,75264524642109965081100456),(1229,3758546994),(1230,108807788399861599707005000),(1231,73752592536779443454320793),(1232,9224435015574619799756),(1233,1013431976244936864),(1234,936862535503691847),(1235,1777863),(1236,1121528814205984976),(1237,753693),(1238,1121528813870399686),(1239,12282380423),(1240,1126003273485410331),(1241,2068998919981883390543564107759622),(1242,247613398103517356855681728522),(1243,3959881757),(1244,9187505493132019638479),(1245,170160459558587824708729868625326983553058),(1246,62128917282895),(1247,7181402191),(1248,2454431560583041301546289728946210),(1249,75566497644411818020651146),(1250,12282150951),(1251,2454419176951112886143465881403426),(1252,450589),(1253,8634076139976448901318),(1254,1269782),(1255,1085496168627699916),(1256,127005875159175),(1257,8388845594),(1258,1842008533760065546),(1259,15089999657227509891106),(1260,1080966174814773306),(1261,2028448958170856148560897942634506),(1262,68726658031645),(1263,1024029),(1264,1338782651207984607975840436797446),(1265,262474119589653374185372729350),(1266,8892344075504718160017),(1267,1013431975707648145),(1268,1450044),(1269,132506990542904),(1270,8264789925497808879695),(1271,1171482),(1272,67133315751735331529476441342675845154),(1273,450574),(1274,307042983687456028022492430370),(1275,2007138),(1276,16443449524),(1277,563013732679901276),(1278,68727262240860),(1279,69521425919072440157798539),(1280,579425459811477041093015068872),(1281,9187564044322335940742),(1282,6510010393),(1283,1466484),(1284,8855491110951476633678),(1285,1121523315976560841),(1286,720921),(1287,991257),(1288,573459),(1289,130299712045136),(1290,9224457533572756660429),(1291,247613398214211335395356106770),(1292,8389599261),(1293,1237018),(1294,62266653421680964301078556),(1295,606267),(1296,8389091376),(1297,5906030617),(1298,792729753094414482),(1299,12281339927),(1300,7181295675),(1301,1777689),(1302,16712007860),(1303,2535581007851665260734022372622370),(1304,66528238559257),(1305,247613398214211334845600251910),(1306,30226244899195719585644562),(1307,16711876725),(1308,6912933967),(1309,237582),(1310,277331515939597768003812868140),(1311,6510190618),(1312,563016480385105980),(1313,16711876706),(1314,2028448958170819259558757159518214),(1315,136905372786904),(1316,1269815),(1317,30226244899195719585644567),(1318,563012083009781840),(1319,9187564043226314293448),(1320,1121515062860415036),(1321,68727597793372),(1322,544997683829080120),(1323,1085494518957547718),(1324,15089945614031377539106),(1325,1116992773615460380),(1326,15235178612),(1327,15772401851),(1328,5302083601),(1329,1663002),(1330,999913480378236954),(1331,132506990485703),(1332,127005875314838),(1333,51132592922694),(1334,1012659133566734209357168435218),(1335,1117005969499996217),(1336,1378133375638200343),(1337,222108463186019),(1338,62871706699349633019265160),(1339,58830449516621),(1340,297137347494716228791800496162),(1341,1044962122311344334),(1342,8560081976655523029137),(1343,111605799575566),(1344,127008761258150),(1345,7674566190327676338225),(1346,103916064104594),(1347,9224214310052061986962),(1348,8228094636420488208523),(1349,1058449279075721355),(1350,72846193360510996046315680),(1351,573447),(1352,563016481458577449),(1353,136905372663977),(1354,1121521666105114777),(1355,824254950418817166),(1356,14563418204),(1357,136905372664009),(1358,2150183023526277184971203076702218),(1359,136904701575369),(1360,75264487744096777625034920),(1361,62128917250127),(1362,8389091384),(1363,1049465720126496918),(1364,9224218816401273946282),(1365,1085496716772614289),(1366,247605539200129040543652315146),(1367,7785504871),(1368,5301780497),(1369,7969754636150751019153),(1370,842273746773524627),(1371,1663068),(1372,8228090130622240235674),(1373,16443408573),(1374,810742502202146832),(1375,1126034609567867034),(1376,1237006),(1377,1468229559522017352),(1378,43434669105174),(1379,8191291231262544846987),(1380,1269774),(1381,109408387129442),(1382,72544146395566073112510632),(1383,1085496168627699915),(1384,8670969628123868012742),(1385,900812295659192457),(1386,999913480378237020),(1387,1103507265045233832),(1388,9224218816400803971211),(1389,1026919682631098536),(1390,122105972384090723415695394),(1391,9224430485583491883162),(1392,100066027610166),(1393,2535600816102142132265419658395682),(1394,1116992771535577142),(1395,8389599285),(1396,8389361717),(1397,14315123789751940145186),(1398,1823994135250690054),(1399,1026944424931295389),(1400,68917073752784910748811421),(1401,3959857177),(1402,14905419600110645796898),(1403,1126002723327918234),(1404,3959816221),(1405,819754099772031030),(1406,8389599330),(1407,792729752825897095),(1408,127558851780679),(1409,1085463728873414798),(1410,1058449279075868826),(1411,1085463729074946190),(1412,8191286724913870004363),(1413,8486322025257252274310),(1414,262466865186225991416331493382),(1415,896312544523829383),(1416,75264524660127665212891353),(1417,1085463728604979342),(1418,8523328107792261324935),(1419,1044962122311000233),(1420,9150404814659709632569),(1421,8302034753246746378385),(1422,8412728721337704718481),(1423,8117409665079062012051),(1424,1049465169229701263),(1425,8670987650767372263578),(1426,1040428282691272873),(1427,1126003273486385299),(1428,544755278406032920444406988938),(1429,128658364219558),(1430,824241198402494478),(1431,134702389682322),(1432,9224214310052397531275),(1433,8264650310610221531210),(1434,103915862720668),(1435,98416425255046),(1436,563013732276863021),(1437,16616688737389691836617105506075492358),(1438,576949579732901759349121204358),(1439,127005875363990),(1440,788210208669253766),(1441,1085495065357689003),(1442,32439351566374),(1443,8892339564757392293904),(1444,7969952794534623781000),(1445,15369764953),(1446,1062978720112394410),(1447,29922832695026112912244742),(1448,2213875032013178019887),(1449,8855495625550381531290),(1450,127008760782983),(1451,68727597760568),(1452,7453178238195995861035),(1453,8892384607900492439694),(1454,1121528813870399654),(1455,564568668182836511250916311197),(1456,9187437903399454187670),(1457,564568668182818492454092210336),(1458,1053968762011246606),(1459,103916332572838),(1460,126458401448070),(1461,63778855903282),(1462,1121528814205788361),(1463,1126029114627170474),(1464,113259361722383),(1465,56630218186766),(1466,5301985302),(1467,720951),(1468,75264524660127115456929945),(1469,927843788289327131),(1470,1080966175620202523),(1471,9224457533572756381866),(1472,131951865233435),(1473,508960089509019662),(1474,62129655578671),(1475,68723436568618),(1476,1121530463741853863),(1477,837768498281513018),(1478,8412526042313250930856),(1479,56826413423925238221193362),(1480,842269349062525062),(1481,9224218816400871252138),(1482,9224218816400871252141),(1483,8892118868581959295122),(1484,824256600088977543),(1485,1085496168627437740),(1486,1126002723126616218),(1487,136901278703785),(1488,1040455772562309254),(1489,127008760193063),(1490,6862977020473640075402),(1491,9224214306203972616334),(1492,1080977166776803345),(1493,10469777501),(1494,8892375604000980631728),(1495,1080962878159519856),(1496,594245071879327059109264850984),(1497,58829241442318),(1498,8670987641421523443850),(1499,9187577554024525258919),(1500,69517699266885901120716844),(1501,9224430507025579335819),(1502,247606446115881703097323814922),(1503,927841585709244470),(1504,56826413423925238221193367),(1505,1035927977034801206),(1506,435806883542358030672054009992),(1507,995390085313699978),(1508,9224430507025579335855),(1509,72846340763301508094984358),(1510,1040455770549117063),(1511,1130531065322496166),(1512,1026944424327389329),(1513,96768768532615),(1514,127005875372207),(1515,100617126535334),(1516,9224457533572756398253),(1517,1121528814071316649),(1518,1121528264047091879),(1519,7600603556052566999118),(1520,9039909001650465210507),(1521,130303873360038),(1522,8633913992795529773222),(1523,544997684567400496),(1524,544997684567400495),(1525,1121528814205984944),(1526,72846193360510996046348500),(1527,58830046748698),(1528,486447590205251631),(1529,1121523315976298665),(1530,1085496168627544240),(1531,1013423729169260689),(1532,621516630368206037593225756806),(1533,58830784872486),(1534,1116994972370542650),(1535,1116992773347287094),(1536,1117024664621293736),(1537,74962293200719306162569384),(1538,136354475475033),(1539,58830852251686),(1540,1080981022584717456),(1541,128651182596171),(1542,134702456807590),(1543,824255500577480843),(1544,102266863780006),(1545,1085491219280551951),(1546,1130507422601216166),(1547,128104850071694),(1548,8634076139426289926282),(1549,128649974784093),(1550,62129655382033),(1551,619026846056118565188234576006),(1552,8855364996965891448886),(1553,918845935957803149),(1554,102266795638811),(1555,900812294585450633),(1556,7969808679346547925128),(1557,927841582420713487),(1558,128106460790951),(1559,1085496714558021774),(1560,1117005967487271009),(1561,74962293200719305290121384),(1562,57181517504550),(1563,96768767614991),(1564,114912791191690),(1565,1085496164869308521),(1566,71032620078056829302931594),(1567,137454725931214),(1568,8486340044054479618216),(1569,16175112368),(1570,126457662636103),(1571,103916131229846),(1572,8523413690482456576143),(1573,614091105974070521880817033383),(1574,9187577558970112794791),(1575,9187577558970112794774),(1576,9150666051479267508390),(1577,1117019159747502185),(1578,20106946725781459927386819431772536838),(1579,91816402419815),(1580,2028374673607142817089751238328326),(1581,279804675603069025608106328070),(1582,136904768463029),(1583,8265069165717538734161),(1584,1121523862846480534),(1585,9224453029973129003178),(1586,9150639029324163661929),(1587,564555066033151200969620537478),(1588,8120967238),(1589,1116991675178483832),(1590,8671005664617468125323),(1591,58830449401898),(1592,58830382293021),(1593,1058442681200779430),(1594,130302598029450),(1595,128100286128166),(1596,8892389116999019921579),(1597,1116991675178483829),(1598,124806650757288),(1599,8412557571359201657000),(1600,1026919682631073959),(1601,131949516464240),(1602,1116978477884440669),(1603,9187564041576979701936),(1604,544999334170386488),(1605,1058449279075877039),(1606,16645005529),(1607,62128917282833),(1608,619038935314314707081465405594),(1609,6899906541816393212043),(1610,8670811983992216232071),(1611,109413689245831),(1612,8412557571358731862166),(1613,8412557571358731853959),(1614,18777373921608059924081185396179214370),(1615,1062978719843836074),(1616,12483518599),(1617,12282093703),(1618,9187491977930661314694),(1619,1103498469489172659),(1620,824254950485901447),(1621,851276548451647627),(1622,846779546565165203),(1623,9224453029973129044138),(1624,127005875388591),(1625,8523422685585472848022),(1626,136905372369065),(1627,20771641892937597656624166709823340578),(1628,810742502202212376),(1629,100617059377302),(1630,2007219),(1631,927840490828922958),(1632,1008919573410086987),(1633,1008905284121591904),(1634,544755279439118145865691332752),(1635,3959873561),(1636,102265050841115),(1637,12483526683),(1638,102264782405655),(1639,12215058455),(1640,8634004068080235757582),(1641,876555),(1642,1035926881885814886),(1643,463901001410535438),(1644,9150620988537844391975),(1645,1085495067438088337),(1646,4026916881),(1647,1026919682966642856),(1648,43435675926575),(1649,56630151036975),(1650,3758546982),(1651,136123914136696357036982884273683326713862),(1652,7583793199),(1653,4026982425),(1654,481942341645951023),(1655,1819518574713471015),(1656,9039909001651203514542),(1657,127005875363899),(1658,58830784946218),(1659,14942159963120948363279),(1660,3154296849),(1661,113261912113166),(1662,8412728729584041926801),(1663,16711983320),(1664,1053955574717448246),(1665,56825417187140971892138077),(1666,3154329617),(1667,1053944577050624047),(1668,8855491099955487432747),(1669,122408351372412926619615298),(1670,68727597793340),(1671,563016481458937944),(1672,90068884532268669761585190),(1673,123315045737123898500644930),(1674,66526963687497),(1675,100616455266439),(1676,127005875183751),(1677,16949685320931284596141119062757670946),(1678,74962256293718159898493070),(1679,8523395675534191108231),(1680,12483264526),(1681,1058442681200525451),(1682,842269899086766219),(1683,932341891634380939),(1684,1040455772562309263),(1685,20771641885508748052392930660361502754),(1686,824255500577259655),(1687,14351864159359312551942),(1688,136905574195431),(1689,136905574064281),(1690,563012083009773610),(1691,1085497267669303441),(1692,927843781712404495),(1693,1013428677307007121),(1694,4027015218),(1695,8389091378),(1696,68917073752784907527233681),(1697,75264044999739703767072925),(1698,1085491219751624797),(1699,4027015223),(1700,91812912316438),(1701,96768768688167),(1702,792729753094307879),(1703,68727060832273),(1704,68725986951197),(1705,14351864157160289263626),(1706,62129655521297),(1707,1121523865866567833),(1708,9187564041575570153625),(1709,3959832605),(1710,1085489020795486384),(1711,68917073743777711762178193),(1712,75264524628598619127906464),(1713,74962256307183875112312880),(1714,8412728729588269785233),(1715,3691102215),(1716,68727060521007),(1717,108807751488354105707266086),(1718,8855473096552698544206),(1719,100617193595030),(1720,4027015210),(1721,563012083009781808),(1722,2028404386283927211470834052063238),(1723,819738699025023031),(1724,68727597703227),(1725,68727262158908),(1726,481918149437308975),(1727,75264044999740253590356128),(1728,9150666053128802926642),(1729,75264044999740253589995677),(1730,262474119626483820735846744098),(1731,7852433434),(1732,8194393093405079719267378466717730),(1733,265738769448411174),(1734,1085495068646301872),(1735,100617260572810),(1736,932341341543014539),(1737,70727473672761117879173136),(1738,7181492274),(1739,100609340956698),(1740,794649),(1741,113259899224111),(1742,91816201084998),(1743,901257829432726517331750387754),(1744,936862535235256395),(1745,544997684231667760),(1746,9150422813660022513722),(1747,837770148085883049),(1748,123314861323729655803740198),(1749,19940691821695221934719340174572306466),(1750,5302083631),(1751,481918149437284378),(1752,247607957051781782249547120655),(1753,8892380107599735521449),(1754,127005875363866),(1755,4464634545524142039101),(1756,113263389532303),(1757,75264044999740254395662496),(1758,1116976278793887833),(1759,5050914271443794542669397123981462),(1760,6973711533059362496566),(1761,136347495702621),(1762,5302050833),(1763,1080943082922696719),(1764,8120623154),(1765,1103503417291497651),(1766,7583793169),(1767,123315045737121698873409602),(1768,113259361722390),(1769,131949717233711),(1770,83571206004825),(1771,100063880618032),(1772,6509797402),(1773,113260167028758),(1774,100617126535303),(1775,1035911484024823897),(1776,1080992567254687822),(1777,8389599329),(1778,1237080),(1779,7584096329),(1780,619038935314314707081465405579),(1781,552187755378176438376726691979),(1782,9224214308953087246490),(1783,9224214305103185821742),(1784,932341891634348167),(1785,1171478),(1786,11419096704145475143537921923629227783118892949538),(1787,136351656640541),(1788,8855491110949261787196),(1789,96218677100604),(1790,8120967260),(1791,12282380302),(1792,1067475719784079514),(1793,117269494108169190139822114),(1794,1121528813870096557),(1795,16710516758),(1796,932341341542989959),(1797,12483264539),(1798,211690075019395083),(1799,102264245444630),(1800,1269852),(1801,810742502201761885),(1802,16710557746),(1803,1080977169931051089),(1804,73752481730196617297141913),(1805,1121523314097201318),(1806,136905372786868),(1807,14462706763836066160646),(1808,8892357563211104788625),(1809,9150666050922464608312),(1810,136349911810145),(1811,1053944575707963435),(1812,1080977167783157782),(1813,1116992772810154000),(1814,25841073504267),(1815,5030631862444605782052764460056664),(1816,62129386946607),(1817,8634085146072768577628),(1818,79171347521552),(1819,5301985309),(1820,1080949679992725551),(1821,20106601885204116591857456178193096738),(1822,68725986942993),(1823,113262180294678),(1824,100066027552782),(1825,66528238936120),(1826,3154403342),(1827,8120664119),(1828,544997684231733304),(1829,8892384612846214152361),(1830,123157786050656),(1831,824185123242172430),(1832,100608535552014),(1833,824256591565283370),(1834,12281307153),(1835,1035937327380496551),(1836,8389091375),(1837,2250768515762013560846),(1838,100610615935023),(1839,720963),(1840,481917599077490714),(1841,3959660558),(1842,8121000024),(1843,20106601885204116591857458377887522850),(1844,927843788289163311),(1845,256731570193645609),(1846,4612194984015662809105),(1847,2028448957264014187361745592467462),(1848,1040455771018895529),(1849,1080947480969617497),(1850,75263860491747876582695066),(1851,100062068408374),(1852,837753100084912186),(1853,702645111263797276),(1854,435805674616520401644369838214),(1855,75564763573894499638788230),(1856,1067478468093370536),(1857,1053939631262097546),(1858,8634085101539662078048),(1859,123155772080150),(1860,3959660569),(1861,74961702850853658038632600),(1862,8855139785650052399164),(1863,837755300987248698),(1864,74962256293718160435437736),(1865,508963388043436046),(1866,75566719230552023475134634),(1867,8523422696030631985320),(1868,842273747645841542),(1869,1117015865373171770),(1870,1035911485299933273),(1871,127005875372078),(1872,18777373889420711654804180977653661713),(1873,123153624801369),(1874,247610677356250354299502420008),(1875,648580475258642513),(1876,94012271190042),(1877,67103057766502767789465771),(1878,4787230567801684267853193982386351),(1879,6862891425689420398650),(1880,1058442681200779406),(1881,102266863739049),(1882,11419275138694105665279225301307527153371190722594),(1883,92487437413490605116776466),(1884,102265051381774),(1885,71334740861516989502693515),(1886,9150593965844059193433),(1887,1117024664016519257),(1888,74962256293718160636829871),(1889,8855473085557582266426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2494784,get4 s2494784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2494784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d5a691c09f1a45 0x208c6de88250aee 0xc844254ec59c46 0x3b2614482669d8f) (w 0x1cbc3998d0f0e55 0x10dc4d24ecb8642 0x14647658ec4934b 0x1cb42e889ba9d97)) (q (w 0x209440a88170e4e 0x132c26088231b7a 0x3b14765863b0c72 0x2312265ca5f0a32) (w 0x9ec5a6843104a2 0x208e11683e30152 0x3b2c6d28d791b79 0x343c43944cb8996))) (q (q (w 0x1f2c43a46ab8d56 0x20d45f3861f0baa 0x25943bb88051016 0x112c2288e6514be) (w 0x388c291831f0636 0x203a412c35b0512 0x2096412887592ca 0xdd44ddc34d0685)) (q (w 0x36440b882811c5e 0x27c6b688ab129e 0x148c41c8aa3086e 0x22e435548398452) (w 0x21d426588251072 0x17dc32e44cb896e 0x20141aa8a210c3a 0x29641a883748d57)))) (q (q (q (w 0x123c35a86b7035a 0x15dc40a8817106a 0x112c2288e650d56 0x148c28f831f0636) (w 0x1aae2658ec31c46 0x19744e0824106e9 0xc6c28084ff0c7a 0x1f1c3b78e23119e)) (q (w 0x203c1aa8c831002 0x12dc2658ec30d56 0x1aae763872a8997 0xd241a382cb0349) (w 0x20e641387aa904b 0xd2a43ac18b02e9 0x19a2687c22b0596 0x20c5604a6394c6))) (q (q (w 0xdd473383769adb 0x13aa058c0b108a6 0xf445ac445380a2 0x1f6449d85b10142) (w 0x1bc2e885b70a7a 0x1d3c5458d631012 0x20446748897069a 0x16de40682891006)) (q (w 0x1e3a5accd951011 0x82472945b78b6e 0xb2c674834d0686 0x1e3c14485b70da2) (w 0x35a440845b7901a 0x16dc3dc880d0f1e 0x29c56a45b78996 0x26f438884370fb2))))) (q (q (q (q (w 0x20442798d4f0a42 0x16de2db84cb101a 0x298a56ac57b1141 0x1ee40aa88550106) (w 0x60c08b8c5a9a9f 0x13d43fb87c90ee6 0x132c406815d0e9e 0x316e2db8049028a)) (q (w 0x45c08884ef0d59 0x1dcc51f8829132e 0x1240a287f70f92 0x16dc62d87b91bce) (w 0x1d3a62dc4cb101a 0x1b440a2815b1bb2 0x358e2db84cb18b6 0x13bc35b84530ce5))) (q (q (w 0x20a42738855022e 0x1f243b98a3f1bce 0x1ee406b81450fee 0x16dc62d86d1101a) (w 0x5f2265c4cb1ac6 0x68430c45b7893e 0x1adc3398c5b833e 0x129408b8111072a)) (q (w 0x173c2d94d63894e 0x13bc7328d629b4b 0x1ab26dec51f09e2 0x129408b8111075a) (w 0x148c6de8767094e 0x147c27884ef1cca 0x36f602484b71cbe 0x2c0a563c06b158d)))) (q (q (q (w 0x188434f4e2f813e 0x35c3098619075a 0x2014439853d094a 0x399427784f11836) (w 0x147c29189651cbe 0xc941778621896e 0x38ec1b9469f9b7a 0x12941a683ad06ea)) (q (w 0x13bc2788777104a 0x148c4b28e5f1cca 0x193c1ad84b70a3e 0x39fa34fcdbd0d3e) (w 0x343e3278d0f0456 0xbbc1928dbd0c42 0x8fc1b946218d3e 0x13c43e58bb906ee))) (q (q (w 0x147c4b286430c82 0x10ee18f843a8d3f 0x2c25dcc19902f1 0x1c4c69084ef09e2) (w 0x1fec3dd87770f96 0x2c64b2851f0a46 0x1022607c29f181d 0x1ad457a86750106)) (q (w 0xc6c18f84330d6e 0x1a7c1c783ad188a 0x1eec3bb87cb094a 0x13bc27884370ff6) (w 0x12dc28f852312ca 0x2452204c62106b6 0x10ac1c0838907fa 0x29c058469f9396)))))) (q (q (q (q (q (w 0x12941c78c450866 0x12dc2918965086e 0x1eea058c6210812 0x85c198440992ca) (w 0xa7c0ea8278842f 0x1f2e56c88248c43 0x121a412c8ed0855 0x114c6b14ad981da)) (q (w 0x25942778e5f100a 0x148c1f88e65030a 0x12dc05881450a3e 0x6660cc8cc48163) (w 0x358e03480610cd1 0x10ca210c42107c9 0x1f64041838f08de 0x36f65ba81870956))) (q (q (w 0x10cc06683c313fd 0xf0e23780a10cd2 0x257c1e984af1101 0xf0c3ec8ce31472) (w 0x36f408881170cce 0x1dcc6cc87310316 0x1bc02487f70f92 0x2dd21e1c8031c4a)) (q (w 0xf0c38849ff8206 0x2c436884cb1caa 0x26ea1e1c0b10f1e 0xa0414d837518fe) (w 0x8a460787f91156 0x26ec71e87d89377 0x8a471788110e22 0x1b440548a629377)))) (q (q (q (w 0x2022531c7b902aa 0x38bc691820919ea 0x1f644a587110542 0x26ec3dc815514c6) (w 0x132c1e186d11006 0x40c45b43c38162 0x132c72a87111b7a 0x22de058878f0786)) (q (w 0x22dc3dc8e591021 0x2a3a3c7c0b10f1e 0xb0c34d8003073a 0x184c669861905ae) (w 0xc9468788090a7a 0x353c3e4877305de 0xf0c06b800b1006 0x12aa001c0b10f1e))) (q (q (w 0xe5c25786f9142e 0xc3ec8a3912be 0x35c40187f70ee6 0x238a001c0b10786) (w 0x2ac47143c3805a 0x2daa45bc1df0f1f 0x1544567495f9206 0x15443b647698ed2)) (q (w 0x154c304476d939e 0xa0413c49bb8aa2 0x298e0e5885c942f 0x2002547c4bf0e45) (w 0x3142531c7a314c6 0x2020d7c1a3035e 0x353e06680d3049e 0x1e8a3c6ca630f19))))) (q (q (q (q (w 0x162c53d4a639246 0x36f62e885b294f7 0x162c2b681fb17b5 0x8a458549999332) (w 0x38ee1f384349c4b 0x1c4a4f1c37d13c5 0x4245584e3d8116 0x6340c7871f0dfe)) (q (w 0xe041c1850c9ca7 0x397e0e5826c8a1b 0x24ea732ce850fc9 0xc6c3374e6787ae) (w 0x3a1613283769cff 0x1f6a761c3630e9d 0x251440546a38d46 0x11da4a2c7db0ea2))) (q (q (w 0x1cc43a787a50292 0x3b2e4ef87409d8b 0x392a766ca090cb5 0x78c57f4e4b836a) (w 0x56c0d28a2495ff 0x1dc1194a2582ba 0x76470d4ecf80de 0x399673287e89c37)) (q (w 0x3b460ae815b0ebd 0x2dd2769c33b0019 0x2dc413441098212 0x20040e587a29dab) (w 0x1f8c4f687e49daf 0x3b6648187d893db 0xbf414080831a99 0x326276dc377030e)))) (q (q (q (w 0xb413f4cbb9976 0x3b761658301034e 0x1a1a654c02d1951 0xff450046879956) (w 0x2806235860d12ee 0x1f52655c27b06b5 0xdc64b4edf872e 0x3b8e01781ea9dc3)) (q (w 0x2682772c9170c95 0x1922773c4710c06 0x2c8413d452d8a5a 0x3b2c3ed4b2184f2) (w 0x60c4138cc89d97 0xe5c4ef87489993 0x3a4a774cecb188a 0xe5c2554eeb8116))) (q (q (w 0x3bbe2ad84aa9ddb 0x1ada778c21f04b1 0x3a7a261c4c30992 0x13261ba8ce90502) (w 0x14da779cc0d0c91 0x1dc0ca4ef59aba 0xfd42ff4195819e 0x106a77bc44b0a42)) (q (w 0x17a475d4ef98136 0x10e427885209d77 0xda403b8ef09df7 0x344c02a86729de3) (w 0x34c277ec5210832 0x2c0904eff981a 0x7c459d4f01800a 0x9a406d8053003e))))))) (q (q (q (q (q (q (w 0xb640c3818504d6 0x6560ca80d29677 0x29f60ee858f14f9 0x3c0e4d482511279) (w 0x29e2782c5e717d5 0x39ac68d4a7983f2 0xddc59d83749a37 0x4b406c81829e0f)) (q (w 0x100c2e540d9820a 0xf361e680469e13 0x644785c93f0a71 0x3c3e1b18ce89e1b) (w 0x207a210c3f90841 0x77c420428b8516 0x382405481a6903f 0xb2c073834a834f))) (q (q (w 0x198c16583071e23 0x2e2417485869e27 0x77c16581a29e2b 0x2b7a78bc309060e) (w 0x31fc1a54adf8c9e 0x3c6e0f085729e33 0x3c0a78ec0371195 0x2e8c2554f1f88d6)) (q (w 0x15047734f2185fe 0x198c5f5860b0c1a 0x14f44044ee78a2a 0x3c9614f835a9e47) (w 0x2622793c3d71011 0xf92794c58b1622 0x193c5dd4f2b87f6 0x3cb6135835a9777)))) (q (q (q (w 0x319e006800918cd 0x2d0c5834c2f985e 0x17c63a4b438536 0x1b2797c431019e) (w 0x3aac1194f3187c2 0x3aae1228ac707ce 0x23b41c689a91321 0x9e41ad48ed96da)) (q (w 0x3cce54f85409323 0xd6a79ac2bd0f6d 0x2c5944f3784fe 0x13ac0c084aa9653) (w 0x3cee69981929e73 0x3a1a79eccff11a5 0x33ac3924e878a42 0x1471d4f3f8f32))) (q (q (w 0x268271dca03006e 0x2e527a0c5c507f2 0x28dc30a4b958536 0x173c4d08a089e87) (w 0x1f5c2ff85410fb6 0x19164fb86449e8b 0x19147a3ced90c25 0x198c7a289830a76)) (q (w 0x11cc23c852b086e 0x15d430046458a2a 0x14543eb84370c8a 0x3d260ea8bd68c8b) (w 0x2ec13e884b06b5 0xa043224f4b840e 0x30243eb8f4b1e9b 0x2d243a04f4b8a2a))))) (q (q (q (q (w 0xc5c0c187230292 0x1e040ea87970232 0x7f40e183770512 0x1f5c295852f1e96) (w 0x1c8a0fec5150fb2 0x3d3410380410642 0x3d12103c5150fb2 0x7740ea835b0512)) (q (w 0x198c0fe820714de 0x30241c387d7086e 0xa2432241dd8a2a 0x1f5c5378bd706b6) (w 0x77410181ff1812 0x20c67d41fd8a2a 0x212c3c0827d17ae 0x7740ff820303fa))) (q (q (w 0x15aa0eec5150fae 0x21020fec983077a 0x15a41de83a70062 0xc5e29d8f46840f) (w 0x17fa2b4c9ef04fd 0x145418b46458512 0x2a9c5378376862f 0x2f445e680351026)) (q (w 0x20ec0ee8203074e 0xc5c0fe83c70b4a 0x77628a87d70fa2 0x1f4c3ea853d1e8d) (w 0x3d0218bc51503ba 0x10dc33183171426 0x1f5c0ee87d30aee 0x7742a085150fb2)))) (q (q (q (w 0xc5e25f895483bb 0x2f7a4aac3950ab9 0x284e28a8539095a 0x61427480510139) (w 0x19e444f839d15da 0x2f5c33781ad0386 0x1ef43e78a6f0636 0x1e0414087d90eba)) (q (w 0x189c3ed409d8526 0x27431f86430976 0x15dc3ae87bd0526 0x13b412085150fb2) (w 0x6445098289015e 0x15dc2fd83170e46 0x339204ec5150fb2 0x70c0f0879714de))) (q (q (w 0x19e608e8cb28c4f 0x129c31f82d7138d 0x1e5c537811905f6 0x174c18b87230cf2) (w 0x6943ea85b10bea 0x824114821f0456 0x1f443ae87bd0f9e 0x14ec14782930fb2)) (q (w 0x1e0457f86271742 0xc5e14085150512 0x9e418b88550f55 0x1e04313827d0106) (w 0x1f4c28a82810512 0x14e204ec515013a 0x2c04252431795de 0x15d431b863b0c26)))))) (q (q (q (q (q (w 0x1e061bb86278c02 0x14543e987d90fae 0x14543eb81dd013a 0x271e101859e913f) (w 0x1f5c04e8da3113d 0x2760ee85150fb2 0x13b43ed8ed9105d 0x1eaa417c5150cc6)) (q (w 0x1454276882f132e 0x54c6c38834905f 0x1b1435786671586 0x45c1d6886908b6) (w 0x12b425384a50222 0x644786853907d2 0x2744178a0f0e46 0x1ef43e78519015e))) (q (q (w 0x1f643eb87d10eba 0x61204ec1dd0a2a 0x220433386c5810a 0x1ef43e784e7091e) (w 0x1c0c22a844f0eba 0x227e25381170222 0x1f3c44f815318a9 0x113c3ec875d0f7a)) (q (w 0x45c088870308aa 0x2dc41354455894e 0x2cfc184835b0386 0x20d431e87d30bf2) (w 0x2ddc3cb87d908aa 0x115628a84a70206 0x15dc4eb86bf1585 0x18041ba85810b06)))) (q (q (q (w 0x1f3c22a87db052a 0x145438187d90eba 0x1f6442b837688ab 0xd7a2fcc2950a2a) (w 0xddc1ba831f05b2 0x1f3c2fc844f0d6e 0x12ec258875d0f7a 0xa540c687410fb2)) (q (w 0x115425685390a2a 0x1c8c41785150e06 0x145404e81dd0fae 0x27628a87d9141e) (w 0x31446948c170ad9 0xd7e28a883883bb 0x1c8c158878b1a65 0xd7c081810b060e))) (q (q (w 0xd7a227c515013a 0x145422787970232 0x5ae111816a889f 0x1c8a22ac92b0e45) (w 0x12b426c84a70216 0x27428a864b0bf3 0x6340a284548d7f 0xac41a68539068e)) (q (w 0x27ec30b865d09da 0x3b2c2fc86490c36 0x1f6c5048a4d086e 0x113c04e87d70cc6) (w 0x14543ea86bf0aea 0x17e62fc86488d7f 0x33c41a38a490f2d 0x18cc55d878b85ca))))) (q (q (q (q (w 0x171c4d0822b070e 0x145422786bf0cc6 0x2aec115878a905f 0x198c1c38b6f0c66) (w 0x1e2e28a844f0d7e 0x17bc1f288f51645 0x198c417878b09f2 0x17e428a844f0d7e)) (q (w 0x2722f7c515013a 0x14ec4fb85150bf2 0x198c5ce409d8bde 0x17e61eb84ea8bdf) (w 0x13dc2758cd31cdd 0x26fc1cc839109f6 0x184a35fc3d70df2 0x16d23c5c54d0a8e))) (q (q (w 0x1afa417c19d0342 0x20bc37c878b06f2 0x26c0c446bf87ae 0x62420a84aa905f) (w 0x2cfc1ad483989d6 0x227e1c7857090af 0x1832504c5411769 0x2bbc7864a1388de)) (q (w 0x344069840b0086 0x21c457784d0954f 0xfc08f813889a3 0x21c60a28a1a807f) (w 0x35250dc14513dd 0xaa206ac07908ea 0xe9a55dc1b70376 0xec26f4aff8062)))) (q (q (q (w 0x2c062e8865c89bf 0x2dbe49d8ea50b61 0x270a5cec3f705f9 0x94464549c38562) (w 0x3b8c13c4bd784aa 0x78c7044bdf84f6 0x361e14a8e6c98ab 0x9f430784230add)) (q (w 0x3a961eb85b29cdf 0x2bfa36cc1f70db1 0x24a413e856f077a 0x36921dec58f03b2) (w 0x634268456f87ae 0x24a61788d6a89a3 0x1e9c3cc887b12c1 0xd9c5c649618e76))) (q (q (w 0x17e43d04aff86d2 0x83c46a45f98f2e 0x614198804f0032 0x12d435b4da58306) (w 0xd4c1984ee3895e 0xb7446a4f458296 0x4b40fa8015047e 0x61c097837701b2)) (q (w 0x3661aa8660802b 0xdcc14682911cfd 0xefc488412d86ea 0x2a7a097c4310866) (w 0x198c67e41f589aa 0xefe30d8aae85bb 0x75446ac7f51931 0xac45ee8d809cff)))))))) (q (q (q (q (q (q (q (w 0x150464f83071e8f 0x78473f8255048e 0x87c7a383429cff 0x7543e5864f11aa) (w 0x235673f81e103be 0x3d1e0ad815d0d99 0xcfc5c98281112d 0x23547a3821f0e9a)) (q (w 0xc1c4078e7f03be 0xc240ea87f51932 0x13400a837291ab 0x1dbc3e381870306) (w 0x27341a540158fe6 0x60a5c9c8d50206 0x27a413c4c999702 0x23541a68b930602))) (q (q (w 0x9fc0308edc9727 0x2e4c1a283490602 0x27341a14b9391aa 0x2354081827f0602) (w 0x1f5c558870e9cff 0x39fc76ec0a9013e 0x32a40818cad0d9a 0x2bfc64c4e7f91aa)) (q (w 0x326646a81030fea 0x9345d783671d19 0xcdc18281d51932 0x2e4c4078e7f069a) (w 0xc8400a4b93901a 0x47c00ac72f097e 0x20340818305166e 0x32665c988d50452)))) (q (q (q (w 0x77c366811d0029 0x8a440681031932 0x200200acb9311aa 0x15cc1588b939b2a) (w 0x23540198035060a 0x200264cc8070a7e 0xc140f08c4d077e 0x5446a8c99166e)) (q (w 0x32a436643bf900e 0x2354115864f1e22 0xba462643bf877e 0x8a46f9827e989b) (w 0x32661df88d50206 0x23541df81031db9 0x235445483be91ab 0x9346268bae9153))) (q (q (w 0x32640ea80151152 0x561df82291cfe 0x11b4053812f1a75 0x145423685350a2a) (w 0x22a618a87b8877f 0x11b428a84d716c5 0x1d1459d48d59a76 0x28ec135819b0e7e)) (q (w 0x2c74140837506ee 0x10c41df835b0106 0xefe46a846d0a2a 0x19fa46ac1550f6d) (w 0x46417f4b1d87ea 0x2d8e14d835a9677 0x1682626c29f1649 0x17944764c998796))))) (q (q (q (q (w 0xd446ba818491db 0xdd408a830d0622 0x19ba73fc18706ee 0x6046a9832f069e) (w 0xbec6978e029d1b 0xace1598e8d0306 0xf8e1f1822d0b99 0xaca58ec2411639)) (q (w 0xd441888091012e 0x380e1ba83771cfe 0xd2253ac3f914e9 0x7ec4204e7f82be) (w 0x2822746c22b04f6 0xa74053809f164a 0x108276ece8d0456 0x2e0c3ed442180ca))) (q (q (w 0x20646ae4f118fd2 0x3d1e69981209abb 0x9e47a5c29b1125 0x137a7a6c2c50c42) (w 0xcf413f4ca5994a 0x2e7c66f4f4f8cca 0x3a641628ddd1952 0x27341a44b9f9166)) (q (w 0x377608186a89953 0xe0c6ee8ca70c91 0x3b564848ed49bbb 0x3d4633188c51e81) (w 0x63c65383870101 0x3d4406980cf0a5a 0x150435282091daa 0x6d410185930b2e)))) (q (q (q (w 0xd6c1628a2d0a2a 0x38744ff809c8103 0x2411386a50a82 0x22cc65180270102) (w 0x2e7c74c835b058a 0x150427c40278a2a 0x1f546ca87d28103 0x15cc1ad8b7513ff)) (q (w 0xac428a80270a7e 0x3a6401a83010206 0x228c3f04027973e 0x186c30a8dd51147) (w 0xac46f284ad0c92 0x3d4e74c811f004e 0xf9c2178437131d 0x329c30a83871146))) (q (q (w 0x379425686490c36 0xd465182b10a2e 0x379674c80271ea6 0x1cca7a9c6a90c91) (w 0x3a6408f87e91b32 0x22140044f55804e 0x366439548858b2e 0x28bc5c24f578fc2)) (q (w 0x14845748e730766 0x1102517c4f312ca 0x259451784ad0912 0x3b247778618945f) (w 0x3d5c40b8a2f0fca 0x7b463180b90412 0x15d44428aa1036a 0xac46f28f55145a)))))) (q (q (q (q (q (w 0x37743318103058a 0x150408f88b3004e 0x9e5cf835b1d32 0x129c517c4ad1485) (w 0x9c2b9853b0206 0x9e74c80350602 0x27fa521c289121d 0x14fc2b98b751196)) (q (w 0xc0408182b114be 0x3a6401380351946 0x2e7c7a7835a973f 0x9c74c8ca30602) (w 0x279c0c78dba804f 0xffc61149e795de 0x33c1248232973f 0x36ee1fc8f089847))) (q (q (w 0x2dfa6eec2291e99 0x2a540904b7f8c9e 0xe1c65286649bcb 0x377400282cb1bca) (w 0x22cc51685950602 0x376a652c027058a 0xec3324e73920a 0xd6c0818e730242)) (q (w 0x32943248dcb1bd2 0x224c11280050596 0x37741628a2d0b2e 0x329618080271166) (w 0x2dae0a48b6b0e95 0x60c5b581490e91 0x19246f4c61b16d7 0x8945bf81030562)))) (q (q (q (w 0x150451685971126 0x9c45982c51c3a 0x61c1f08b709ce7 0x11ec12c86071d76) (w 0xe1c03a85e90a1e 0x39cc4fc8de51e8e 0x89400281030596 0xd6c51685971126)) (q (w 0x305401388b31bba 0x1d61628301194a 0x61c0418f3116e1 0x19246f2838708f6) (w 0x96645980050206 0x16de6e585b7194d 0x305403a807304b2 0x8941ad8ca5067e))) (q (q (w 0xb2c51685971126 0x9c4598ddd058a 0x1cdc40540758602 0x39945c24225911a) (w 0xc0413f42598fca 0x40c6f980270452 0x1f32652c35b182b 0x19242568b750a3e)) (q (w 0x40c2768dcb1bcb 0x126407f4e73994a 0x5f40bd8649026a 0x16de16282cb0b6e) (w 0x5742db806f1ba1 0x9c7398ca50206 0x23046f48de49ba3 0x40c15885931ba2))))) (q (q (q (q (w 0x37461628a2d194a 0x25445c089bd114d 0x379476687da9bcb 0x2494324861b1182) (w 0x16da6f2c53f0ae6 0x2a846f2815d00e6 0xb147398dd11126 0x22cc03a80270602)) (q (w 0x8bc65445b7994a 0x9c08185b70c9e 0x32a64fc8f468b6f 0x1f5c3a08f0f0fb5) (w 0x376e0818dda9ba3 0x32926f2c2890fad 0x5746f54ddb9bb6 0x372c6ed849f1272))) (q (q (w 0xb2c6548649194e 0x1d40138005058a 0x33a471445b78b6e 0x32942db834d0206) (w 0x317c3f245b780ea 0x57446049399c2e 0x329601d812098bf 0x127c0a1818b16d5)) (q (w 0x4c432484410c36 0x22cc00281030242 0x1c4c6c9870e8263 0x4c448481870112) (w 0x2a84101859b040a 0x9c08182cb0562 0xd6c1628a2d0aea 0x35b403a8c1514be)))) (q (q (q (w 0x166e46084e48263 0x15cc5b5c38f0955 0x40c52f853f0262 0x27465241318602) (w 0x16dc2078c150262 0xb2c013800500ea 0x1d60858724804f 0x1cb439982891ae5)) (q (w 0x145412c8d990e5e 0x96647a8b528263 0x15940988663045e 0xd6c2ba83090b0e) (w 0x9c16285150076 0x2a82098c2c5145a 0x8a40548d911122 0x22cc63341318262))) (q (q (w 0x8a40548c0f160e 0x38740f445b7858a 0x1401382c50612 0x4c42db8aa1996a) (w 0xb145504131858a 0x26ec295847e8b6f 0x11fe1c2838919fe 0x10dc550cb6513fd)) (q (w 0x2c1c70080830c1a 0x7845cb829b10ce 0x38bc23f8ddd1976 0xb2c15885b70452) (w 0x11fe0988663004e 0x16de34381e10b0d 0xb142db88b31975 0x9c18445b7804e))))))) (q (q (q (q (q (q (w 0x219c4598dbe90cf 0xa245c04b53804e 0xd6c04d8b2d030a 0x4c4013835b1ba2) (w 0x11fc2db8b530676 0x4c61158c9e804f 0x1eb43928e890e85 0x11b43e8838c88ff)) (q (w 0xa641ad45b788f2 0x2e5e224841a96a7 0x1e5c04e81631b05 0x29e61da8a78982b) (w 0xd6a64fc18f01a5 0x285e521890f142e 0x63c227846d1b05 0xec42fd444f881e))) (q (q (w 0x146b14ca5875a 0x19c4488d62994f 0x10d41fc84329953 0x32d60a2817687f3) (w 0x2654566838107cd 0x7a472b898a959b 0x219e43383049317 0x201a66eccdd06b5)) (q (w 0x36cc5d64b939726 0xe3445d8bec975b 0x358e25b85229177 0x219a6b9c5970c1d) (w 0x154c7404d9383b6 0x1a361c3868c9b67 0x2dfa5e4c64f1791 0x11cc2db4b7f844e)))) (q (q (q (w 0xe161c28c868b6f 0x22d253ec2a514f9 0x6e46ac48b58c9e 0xefe0c883be990f) (w 0x3572098cbd70261 0x26ec4a34bd79886 0x24564dd8914928f 0x1b624c2c19d1309)) (q (w 0x18465446d98a92 0xef614f83bc80c3 0x2a9a60ac79d1829 0xdbc6fa4aa78aa6) (w 0x182c2b285c89953 0x179c5838065169a 0x19614d822304f2 0x9ea492c9250c95))) (q (q (w 0xd45b44d598456 0x35760dd8e1c96d3 0x2a9a030c00500c1 0x18d47114aa78316) (w 0x280628a8a009b7f 0x75a6e5c3a30719 0xa0c36c41d78156 0x376e1fb8ce49ba3)) (q (w 0x1c4a1acc3591671 0x3ac41ad4b3988fa 0xd6a6eec0830136 0x22c55e4de9960e) (w 0x30f461f800c9bd7 0x52446f874e9beb 0x37d63318df49c2f 0x15ca70ec1d506b5))))) (q (q (q (q (w 0x2f741844e238b7e 0x89c3524e29860e 0x395e0db85869c5f 0x148c6ea8d511cf5) (w 0x39ce297860c9aa3 0x38140da81bb1881 0x1f84451855e9883 0x12b45288dd49d03)) (q (w 0x70c74088c10a3a 0xda41a6803b10ce 0x2dc4550451d9c0a 0x11ac238847d0b52) (w 0x150433288850a3a 0x3104433833703d2 0x6f40dd860d086e 0x25ec1588255049a))) (q (q (w 0x16542ba8e05036a 0x2c1a28ec1bb145a 0x16a628e82471ada 0xcdc33280271e2d) (w 0x16a628e85a9060e 0x148427681771aa1 0x11f405f8e810272 0x941298e05015a)) (q (w 0x10dc3058575036a 0x2fe12a824d0c1a 0x2fc21286510cc9 0x9e40ef81c3160e) (w 0x93428e860d048e 0x394075800b04aa 0xc1c2d481bb059e 0x4e62108b4c817f)))) (q (q (q (w 0x183409c8d6d017d 0x91c583824d04aa 0x3a3205fce050a3a 0x172a09ccbb511ee) (w 0x19414d860d1872 0x9ea032c5e70446 0x5fa123c8f7195e 0x16e0b2816100b6)) (q (w 0x58638f83210f71 0x5960f381fb1c95 0x79e58b82031649 0x1eaa167c17106b5) (w 0x91c352451d82aa 0x88413f42478cc6 0x2c05645a991c6 0x39947524885800e))) (q (q (w 0x3c42550c7cd0fc6 0x2c5e3ed880f1816 0x2032454c8a90f25 0x2a92620c7a3062a) (w 0x13cc3ed4d51862a 0x3a2604d87d69c0b 0x61c1ad80831d19 0x1cf41b187ba9d63)) (q (w 0x16c0bc4895912a 0x3aee14f8f4a80b7 0x14e20d3c1a704fd 0x36cc2e64ecd831a) (w 0x1c6c2984eef8b8a 0x1a347948b1103ea 0x1a362c5851508d6 0x150430c82b110ed)))))) (q (q (q (q (q (w 0x26ec268471b8a76 0x24b442482009e13 0x3ca608c879e9e23 0x125624a88190ea5) (w 0x35ca3a9c4450f6d 0x15d46ce4819853e 0x2ddc5df8f289ae7 0x344a5dfc4a7094a)) (q (w 0x367628f8523087e 0x198457482410cdd 0x3cc61ba837303e6 0x14c7a3c2391309) (w 0x3d22196c32f065a 0x18745804f49853e 0x360c23c89e69e97 0x3c342848bac9b07))) (q (q (w 0x356020847d01aa 0x4ae252812b0955 0x2eb63d088f91011 0x1d02758c8e71d61) (w 0x13645234f0d86a6 0x20c04d8caa9eab 0x3d6625f89429eaf 0x61c5cecb9d06ed)) (q (w 0x3a4c42a87b29eb7 0x29843874f5d8116 0xd6a7b0c7b71ebf 0x2dd40418f63982e) (w 0x333c2534f65830e 0x1c20f8a869ecf 0x1f1c4848f069ed3 0x17e27b5c76f0fe6)))) (q (q (q (w 0x283c39145f992b6 0x4647204f6d8fb2 0x1cea720c09b16ea 0x30727b7ca3b13e6) (w 0x26c430b4c1d8892 0x33415549b189ce 0x1afc40342ab849e 0x3dc66e982890fae)) (q (w 0x19ba7b9c3210e29 0xc341888aeb1b16 0x44e08982ba9b17 0xaee1f583f30b5d) (w 0x3dd60fc81f10abd 0x2fae5f584031279 0x1eca476c38711d9 0x1e827bbc7b50a7a))) (q (q (w 0x2f7c01d4bc39786 0x162636f85889ef3 0x24227bdc6930439 0xc2a7bec46d08d6) (w 0x312c13e4f7f98fe 0x13c40c089b49f03 0x139425584b502a6 0x268a4dac4a509d6)) (q (w 0x2b2a7c1c46d031e 0xf4450f4acb8aea 0x207e055881e9f0b 0x16cc47085d11009) (w 0xa1c0448f069f0f 0x1f9475f85229f13 0x1f8c4518b329f17 0x24ac3964b338fca))))) (q (q (q (q (w 0x308e7418c229f1b 0x1d22216c42d0611 0x10b27c7c80506c6 0x14fa7c8c42f006a) (w 0x3e563c18f9394be 0xf9a7cbca5f07cd 0x144b7860d0bd2 0x219c52f8acc9f33)) (q (w 0x3daa566c0051b26 0x8242e385cf0bfa 0x272c041864f04d2 0xf1c1ad89070866) (w 0x271c0eb83810746 0x1504566859f0b3a 0xfe471d41d78aea 0x297c65181df006e))) (q (q (w 0x1fac7c443a390ce 0xf1e38587c30ece 0x129c16b80dd13c1 0x12dc29e8cd30c26) (w 0x1c44382870d1b2a 0xf1c40a88171f12 0xd6c2cec78b05de 0x168c1018c171402)) (q (w 0x15d419280131832 0x147ca81d70746 0x1a7c235859c8b3f 0x167c055803106b6) (w 0xe8c2ba83250026 0x1c4a0ebcf9503ae 0x75a1d1c71111be 0x4ac45041d794be)))) (q (q (q (w 0x167616c861d06c2 0x167440886390949 0xddc17783750c2e 0xd40f683030562) (w 0x232c14082af071e 0x207c13e8867043e 0x1405581df1c12 0x3e44016842c8b3b)) (q (w 0x1c2c6ca870c885b 0x1f143b58f068b3f 0xf1c2cf8d950112 0x16743c5890706b6) (w 0xac44d743c79f2a 0x129a1e3ca5f078e 0x3e5c21a459d980a 0x14016803507f2))) (q (q (w 0x200c6b187e08b3f 0x1efc3b08f888f87 0x1e2c21b85230e0a 0x185a3e2c3c708d6) (w 0x1f9c4648639121a 0x1dcc7c448158e0a 0x205425b87c90e22 0x11ac3c5859f0f8a)) (q (w 0x318451647c5878e 0x1f162cf81d70f8a 0xd240a28d050745 0xc0c1588375069a) (w 0x364c0fd864f0b7a 0x9441fe82a707ce 0x25bc30786090502 0x141ad859f0f8a))))))))) (q (q (q (q (q (q (q (q (w 0xc2a0ebc3c703ae 0x207c46580351e9e 0x140eb80ab03be 0x1bcc6cc8704806b) (w 0xa1c0448b2c83af 0x77c01d81d706b6 0xc0e01a85150612 0xc0e181803310cd)) (q (w 0xd6c01d8e5503ad 0x16720ebc0350a2a 0x1478b83c78206 0x145418181d71092) (w 0x212c3f24035806a 0x1f9c763872483af 0x11b460285231f16 0xd6c01a843708de))) (q (q (w 0x1c9419081d68607 0x1ad456e41d78fce 0x33a45f48a5508a2 0x1c5c390872f09de) (w 0x147c1f88d990e62 0x30143c581d70a46 0x1cac1908a5483af 0x75c40188010fc2)) (q (w 0x1aac40041d7980a 0x3b1c48d459f9006 0x283439846ab8642 0xfcc30f88688f8b) (w 0x368c5f48835072a 0x1c8439784a50512 0x1e2c05787c50d56 0x167c01a81d70a32)))) (q (q (q (w 0xfcc434461f881e 0x12c41448da317d2 0x12fc390872f0976 0x27842ad86188d57) (w 0x4ac026814f19ce 0x24ac78382d9063a 0x20341448ce91096 0x1aac3e487730e62)) (q (w 0x4c177859f0c3e 0x103c3c580af064a 0xd6c01a81d70a32 0x63c0a487148257) (w 0x24041e88e8b09d6 0xd4052851512e6 0xfc4277862883af 0x1294291851f072a))) (q (q (w 0x1c840eb8c050e4a 0x2bc20787270e56 0x250a0ebc5f1006a 0x3c622cfc1d7180a) (w 0x193c5bf85bd054a 0x63c1f3841f1e5e 0x2454745802b07fa 0x25cc48084331376)) (q (w 0xd405280050a2a 0x167c6cc87e68057 0xc0c09581d70056 0x12bc4da402b8a82) (w 0x1f243b987e7094a 0x62c541412b8fee 0x12ac0c088a71e0e 0x31a43df876109d6))))) (q (q (q (q (w 0xe3c1e8812b0f16 0x25bc01e846f0866 0x4ae01a80a508de 0x4aa0ebc4f314a5) (w 0x4ae015835b0076 0x25cc7848a751a9d 0x11bc09585150322 0xac01e80a5000a)) (q (w 0x6e4154412b806a 0x64406983bf0556 0x12646e5430388da 0xfc559803909ba) (w 0xaac15481b903f6 0xf4181811f01a6 0x35bc154403f814a 0x7ee015812b023e))) (q (q (w 0x22d41f38ee107f1 0x10b40fd800504a2 0xf4181803b0a82 0xac01a812b014a) (w 0xec5cf842c83f7 0xaa6052803d0606 0x1ec45a83e712dd 0x7ec0678c750552)) (q (w 0x1504002803f0316 0xf409583030076 0xfe0158035014a 0x368c30082d915a9) (w 0x3e2c1448ce91096 0x191203dc2ef0f86 0x3e2c03d8ce90486 0x4ac181803f086e)))) (q (q (q (w 0x2940158129007a 0x1672015c35b006a 0xc240818b1508da 0xfe01a802b03ca) (w 0xfc46385150b39 0x79458a83090206 0xae01a80a50056 0x1f1416283211971)) (q (w 0x5c46028377060a 0x77c54b827d0502 0xfe01a80a50056 0x3aac46e83891efd) (w 0x3254704846d0a2a 0x5c40ef827d152e 0xac01a803f014a 0x2fdc53a8eaa807f))) (q (q (w 0x1ee23685150322 0x3dfc0df8ebd0949 0xf401c838f00f6 0x9f40b8803f023e) (w 0x77c7048c95152e 0xae01a80a50056 0x4fc0c588a50c91 0x137c41e403f8282)) (q (w 0xfc26c84db09a6 0x3c5c01a803d014a 0x3b8408f8307000a 0xfe01588b30056) (w 0x38847cc85150329 0x2945ee846f16fe 0x326c16280290a82 0x364c01a886712f6)))))) (q (q (q (q (q (w 0x219a01ac03f0056 0xd6015803503ca 0x1ee3948a2b19fd 0xd601f802b006a) (w 0xac01a81df10cd 0x2e9445980088057 0x2ac0ef80050056 0x230428f847e806b)) (q (w 0xac7598034807f 0xc141728646806b 0x5d2094c1df006a 0x3262062c0c9018a) (w 0x10bc2e08ef30f06 0x9f470482af018a 0x3b8444781b70156 0x3160ef830505c6))) (q (q (w 0x314589804b1771 0xb8c172888f174a 0x77c4718ca1060a 0xac00280350156) (w 0x39ec4a68e78806b 0x4a401a803f08fe 0x77c01583090206 0x25ba01ac1df1a2e)) (q (w 0xe3201fc40107f6 0x12e1e28649093e 0xfe44598a95027e 0xd401d811f1316) (w 0xdc0ed81e5005e 0x1fa2062cd170052 0x4a63d687e51ad2 0x2bcc5758d2f1255)))) (q (q (q (w 0x39e466684a68257 0xac062818b8f5a 0x2354495872e832b 0x1fcc3b7812a83b7) (w 0x33a41ba872f0f8e 0x7ee2c587848257 0x18043db8e591119 0xaa62ba835b120e)) (q (w 0x38241118ef318cd 0x15442c981e50156 0xaa43c1853f0f0a 0x15442ab89b908da) (w 0x10dc0fd802b0f0a 0xd6c71881da8553 0xaa401a80c50557 0xac3c28575086e))) (q (q (w 0x40c48c403583f6 0x6540aa81830c32 0x6560f287830a76 0x2bc40fdc49b1e75) (w 0xe3448b89a30a62 0x65428a8ad11a3e 0x16442a8853f006a 0xd61d287850f06)) (q (w 0x34cc457811f060d 0x63c6c14195800e 0xaa60c18ccb1c1e 0x211c47185c312e1) (w 0x2ac0ef8e091116 0x24aa181c515000a 0x3621c4c7331c16 0x264c2e784cf1a8a))))) (q (q (q (q (w 0x3df41c28a010c1a 0xd54510812b0502 0x1ec01a83890026 0xd6181835b032a) (w 0x145401a8ccd0551 0xc0c1ad819500f6 0x22f439940358056 0xaa601a818a8257)) (q (w 0xaa4095cd3f0255 0xac401a80c50056 0x1445b4035935e 0x140548e24818b) (w 0x87c14d82788553 0x2b1c036430383be 0x2844a783e100e2 0x19745488cb680db))) (q (q (w 0x14842fb80d880e3 0x2cd458240a19442 0x6dc48943a595be 0xfe6144885887c3) (w 0x10065aa81e31a39 0x8161e782050b49 0xc6c18f863b1d69 0x107e5d58742879f)) (q (w 0x160c57182d51b11 0x176c30e863f1912 0x294c2ec86b5079e 0x1cfc39a8745119e) (w 0x131c216c61d13f6 0x107c3a1874f0982 0x18743a1841f0be6 0x1b5444d441f8e9e)))) (q (q (q (w 0x294c16c85db0cea 0x27ec39a8745119e 0x190431e81f90c3a 0x11fe3a7861d106a) (w 0xecc31f836f0c01 0x12c421644998b02 0x187423f88cf0932 0x3e4c435442d8e9e)) (q (w 0x30742ba8749013a 0x196439d87751b6e 0x28841ba88f90e7a 0x1bd47c482950e72) (w 0x1cfc39a87450322 0x13dc6e7447f8be2 0x1dd42c0858313ae 0x1cfc39a87450cb2))) (q (q (w 0xe3c41d8ee88933 0x26841e883810df2 0x274309853b0b8a 0x17c43a386630a2a) (w 0xc6c27b8ae28937 0x14cc256892f0c7a 0x19743a585cf0936 0x1cfc39a84991602)) (q (w 0x107c216847f09da 0x24ba20fc74f0c3a 0x107c7b98715097e 0x3a542e3441f8e9e) (w 0x14d422f8532885b 0x1e6c3ca8da488bf 0xb4c0ce80dd05e6 0xcc419781830522))))))) (q (q (q (q (q (q (w 0x11fe1aa8a2106e6 0x2d7224cc2950e19 0x2e8224dcc8118fa 0x133e2df8e23192e) (w 0x24cc36986231135 0x136e1ec83d70ce2 0x356226ecddf0fc1 0x31bc3b544df8106)) (q (w 0x34ba2c0c19d0342 0x160e0c38183010e 0x164e2fb8d2b0a45 0x322a2cecaf31ae9) (w 0x193c115842d195e 0x167e77a8534885b 0xc5e26c8a9b062d 0x359469d83bf17ad))) (q (q (w 0x13aa2dec5150322 0xfcc2f045bf829e 0x76414f8e6e8bc3 0x9bc5cd45f38b1e) (w 0xcc01688408bef 0x8ac4a486468c3f 0x193c55446298cc6 0xa0426f81848c77)) (q (w 0x4bc29b44df86ea 0x7fc5f2412f8a2a 0x44441c4645836a 0x31342c78c788d57) (w 0x10a42e64721877a 0x1c82394c66304f6 0x1ac4654721853e 0x82413b4739886a)))) (q (q (q (w 0x2c0416d837284ef 0x1b8a3a3ca5913ae 0x78405846e38b16 0x30b4219478583be) (w 0x17223dfc60f04fa 0x1594238846b1b72 0x18622e4c60b0c1a 0x27d437086670572)) (q (w 0x9040fb85f50bc6 0x9b41338051003a 0x14f42da83ef180e 0x13f40a584e88573) (w 0x1f1627e8a528f87 0x1bca322c6450c1d 0xac465847c7850e 0x207e14a8a20902b))) (q (q (w 0x399a41cc35514a1 0x17443e248698a7a 0x13bc27888808f8b 0x1bf4045879689e3) (w 0x1c4404587d8911b 0x20c2198b70914b 0x22de2aa8ad6916b 0x10c2463c38f1b41)) (q (w 0x119c34f48c988d6 0x3b9a1e0c5a30782 0xadc19744678bce 0x305c325435786ae) (w 0x2c9c1a684de91bb 0x30641d444df8c9e 0x61404189019196 0x2c003814509be))))) (q (q (q (q (w 0x3c4c6fb44df8aae 0x24564ad87a49227 0x244e0ad89130e9d 0x137c40188771229) (w 0x51407380eb1226 0x1b44030891481d7 0x245226fc14518aa 0x51465386d10056)) (q (w 0x37cc6fd44df89be 0x23d45824913869a 0x317c74349158c9e 0x145454484370f96) (w 0xf44584842f0cc6 0xe3c7ba8bbd0b6a 0x24544048bfb0a7a 0xb6465686d10092))) (q (q (w 0x200c2a0837706ea 0x224414081c303be 0xc943fb827b04fe 0xd0a3e5c91304b6) (w 0x2ac36880eb0596 0x1f2e48987cb0152 0x1e946f98d4904fd 0x244c1a182b10f96)) (q (w 0x2ac78e8e088f97 0x1f2e4e687ca9227 0x16c248acdf311fd 0x17441b0853d155a) (w 0x2044404815305b2 0x193c1bb856906ea 0x7b412d83250fee 0xa7c40688030502)))) (q (q (q (w 0x1e24593456984f2 0x1b4413c82810ad2 0x15a647f8d910156 0x15a459f81190f49) (w 0x2cea2b4c9150206 0x3ac0e1834b0562 0x364447f80ab0da2 0x1e262b481d50f4a)) (q (w 0x10ac21b8295121d 0x2fec1c7893b07a2 0x2e6c404880d0a7a 0x1e24331864f1022) (w 0x76413981ff1006 0x29c38885690386 0x285a215c1b511fe 0x189411b84a91d42))) (q (q (w 0x31ac40687110c46 0xb2475d80a70c2a 0x2f7c58581eb0562 0x1f2465683430f4a) (w 0x10ac3fc87730fee 0x14f42ab8811000e 0x15a6327880901d6 0x1d3c1ba828115fd)) (q (w 0xd343fc80831476 0x10ac2ab85691202 0x193c331800b000e 0x1e2608c87ca8ad3) (w 0xcdc65889018f4a 0x24022b4c5691006 0x24022b4c569195a 0x3ac2b4834b0596)))))) (q (q (q (q (q (w 0x349c05581b081d7 0xd24635824d11fa 0x10ae075842b15ee 0x1e9478b8c5f09cd) (w 0x137c3c481030a2a 0x10ac26fc1450f96 0x244c368442b81d6 0x137e07584de8ad3)) (q (w 0x11ac1e8893b1019 0xe3c3f38b090866 0xaa429e8bfb0006 0x1e2605480051006) (w 0x137c3c481e11201 0x15a4054827f0386 0x2044327880901d6 0x2cfa075c42b0cc6))) (q (q (w 0x2022215c0831582 0x194c4df44df9766 0xf5c2d782b10c2a 0x1f6440885698a7a) (w 0x2ed440480eb1006 0x2d623c4c54101d6 0x30bc21647cb8c9e 0x15a440488f70272)) (q (w 0x3ac3ec87f91022 0x2bdc2a082b10f96 0x1e2440182b10f96 0x26fc32986128ad3) (w 0x14f440883d70b5e 0x200c2b48adf1012 0x197a2b4c0eb0fb2 0x31ac1a68369190a)))) (q (q (q (w 0x194e4088af70692 0x10641f483ad0d69 0xf441f28623083a 0x95412688c310ca) (w 0x1e264df880887d3 0xb6c18881ad07d2 0x1fdc3e482f90ca6 0x8dc07587d90ee6)) (q (w 0x2e9c041834b0562 0x1e940e18369190a 0xd24126827903c2 0x3a345d38c6a84f3) (w 0xb6e115864f15ee 0x15a463582791021 0x9e6327822b15ee 0x221430f8b3f1509))) (q (q (w 0x193c1a4834b015a 0x15a4592829d05b6 0x9e611580eb04f2 0xb6c13c842b1661) (w 0x9e6115864f0ad2 0x27c36842db9436 0x123c55743e98146 0x14fc78d89bf1006)) (q (w 0x199c44081190f4a 0x252c1c7802102a6 0x16fc221843d083a 0x1fdc3e484df1562) (w 0x20c40483d70ee6 0x1f62215c2db0fb2 0x13dc408443d937e 0x199c21e83f11102))))) (q (q (q (q (w 0x6141d6802102a6 0x1f2426f8187083a 0x20241eb87730fee 0x1c441f480d70fb2) (w 0xb6e16d80830856 0x40c08c8ab50f49 0x2ac36880eb04ea 0x20c0c382db0152)) (q (w 0x5d45e38b1e85b7 0x6ec0ad836701ea 0xfa664682ec82eb 0x10ae3db884f06e9) (w 0x25443ed8e590f55 0x110e1118246887b 0x49a329c54d0d4d 0xf9402f8bd100d2))) (q (q (w 0x40c5b0412788e6 0x5140338f570312 0x149c03780f902ee 0xf96297847d013a) (w 0x15d40fe809b16c9 0x14fc21b8e391c62 0x319a239c515013a 0x23340208d330c5a)) (q (w 0x11cc1ad827b0442 0x2f4423e852f07ca 0x34ca353c52b19fe 0xa6463347c98c5a) (w 0x11f423947cb853a 0x33fc06087cb06b6 0x14bc0638b490a56 0xd6a060c7c90a56)))) (q (q (q (w 0x1a9c239809f813e 0x11f45e880c107ca 0x1bd2060c52b19fe 0x894045870d13ba) (w 0x304c6f5835b1686 0x10dc7658b650106 0x5fa112c5150be2 0x92613d88fd0492)) (q (w 0x2e32012c0250285 0x3e2438142498492 0x2d941f2c7bd0eba 0x94124835b16e2) (w 0x293c3c5822501f2 0x33fc29384370a7e 0x302454987c90706 0x96297852b0a2a))) (q (q (w 0x1f2401284671be9 0x14ac28a8c091526 0x14ac303864a804b 0x9628a8c09004a) (w 0x2232233c52b1e79 0xf14220447399ca 0x1a9e012852b08ce 0xbac09e8c270285)) (q (w 0xf1435389810c66 0x94297852b1a66 0x10847778b64804b 0x108621b86630106) (w 0x192c0a180410b41 0x14ac2208649093e 0x9423c847d0a5e 0x173c2fd8e388083)))))))) (q (q (q (q (q (q (w 0x10447778f41024e 0x198c6fa816b06b6 0x33fc29384370a2a 0x1044c0847d013a) (w 0x2ec32585750c36 0x34cc319849f0286 0x2ee29780250a56 0x39c2f781771991)) (q (w 0x2e8459b8c810346 0x30c05d853f0182 0x4f40a18103007a 0x149c28a8633093e) (w 0x26040128cff0a5e 0x1062958d330082 0x34cc020862d17a1 0x96012852b19fe))) (q (q (w 0x30e4034807302f5 0x1a628a8e968083 0x37d43bc86bf0db5 0x1afc40740738a2a) (w 0x9241ad40bb900e 0x14bc29380831826 0x3b9c11281870183 0x333c233862d093e)) (q (w 0x11f4324802519fe 0x181c2cb8603148e 0x5e2073c52b0c96 0x14bc29380c11592) (w 0x33fc0b780bf0096 0x192c2cb860708e2 0x3312025c0e70a56 0x12c0dd82eb05d2)))) (q (q (q (w 0x14ac324852f0a4e 0x892025c47108fa 0x291c23e804b1dce 0x192c30385970c06) (w 0x14ac32484670c5a 0x3dc44a48eee8097 0x1064135820907a2 0x27428a866304da)) (q (w 0x15941ad809d0136 0x70c0ff899503c2 0xf14324843710ce 0x2fe025852b0c96) (w 0xa046678f57030d 0x39e0a285f88183 0x2e3445b82e9068e 0xa0428a866303fe))) (q (q (w 0x20c6948b64824f 0x49a09ec51504fa 0x4f404e80c1043e 0xa242e7835b1e82) (w 0x198c30085fb0502 0x9467f84370a2a 0x14ac32585750c92 0x2fe05f804b013a)) (q (w 0x239c7a8813106b5 0x145405f872f0176 0x1044025809d004a 0x2fe29586490c36) (w 0x1ed2060c5750555 0x15947a0876b0b3a 0x20c04b8a4d04fa 0x3d940c383890b42))))) (q (q (q (q (w 0x198c085892b0172 0xa041e280250a2a 0xa4c2fd82410b9e 0x15d4025809d0c02) (w 0x49e21b852b0c96 0x13ac02b82b71309 0x29340aa8331065e 0x49c38f873306aa)) (q (w 0x9043c580c104b6 0x15d430082930bf6 0x76c21b852b0c96 0x96012804b017e) (w 0x1202025c2410cfd 0x1c202bc07d00ee 0x185c27382b709ee 0x1c0430e835502aa))) (q (q (w 0x1c3c37b87130dfe 0x189c3dc40718e22 0xa547ae885506ee 0x3d840458025086e) (w 0x1c6012809d00e2 0x6e40de80730fa1 0x1c44698077837e 0x145403b40718a2a)) (q (w 0x4644468cd080ef 0x121c0768b2880fb 0x3f466282e90942 0x252a05fc3870376) (w 0x3063ed87131c16 0xb8409d8ad30615 0x114614836a81db 0xd6c0418c0f160e)))) (q (q (q (w 0x2b140c4801100b6 0x3b4081811f023a 0x14bc295852701f2 0xcc41048c090706) (w 0x1bcc1aa832f0562 0x30453081551256 0x1bd2008c51500e2 0x304530801113be)) (q (w 0x199c09640118a2a 0xd5404380850222 0x1f643818855104e 0x443de87cf0eba) (w 0x4628a80250182 0x106c20c8a4b030d 0x1ebc3ac86ff0116 0x10dc28a80110f56))) (q (q (w 0x24ca008c0710912 0x1aac08c87550f36 0x2912076c1550312 0x1e4c3d787590232) (w 0x10641c8839901da 0x256a076c08b0836 0x3b43cb81278a3a 0x14540388489086e)) (q (w 0x213437e40718022 0x4600880710dfe 0xc5423983f711f1 0x9438885150dfa) (w 0x24cc25884a680e3 0xe441cc80ed829e 0x1c420d84190312 0x1c1c0128711086e)))))) (q (q (q (q (q (w 0x46437b85150e06 0x28cc20c40718dfa 0x1e6c46984890836 0x44408c81170eaa) (w 0x37c0c4412d886e 0x122457289330c2e 0x1d543cd87a711a6 0x4c61cc8391025a)) (q (w 0x4f60cf819b05fd 0x1fea0bdc48911a5 0x138c0bd89330ca6 0xe641c88189029e) (w 0x10640968131027a 0x22c09684ab086e 0x145461f802500e2 0x89c31d412d8cc6))) (q (q (w 0x198c0dd88c30263 0xd6c1048ed4827b 0x4f446288870b96 0x4f600885150cc6) (w 0x4f20bdc4b11265 0x22c20c812d07a2 0x3b2096c43700e2 0xe441cc81890fde)) (q (w 0x106403e8bb30b02 0x145409684df0836 0x1c40458025086e 0x1f66ed837680e3) (w 0x1e5c08c8a6f1eb5 0x1c603880250a2a 0xd3450e8f4919b9 0x14bc29380f9198a)))) (q (q (q (w 0x11c403887030022 0x14543e8809d11a6 0x145476540ed82ce 0x56c243877e825b) (w 0x3e40dd836902f2 0x283c391812d01da 0x1f4404e87d911a6 0x14bc29585270a2a)) (q (w 0x1bc2076c011004a 0x56c02b81b10792 0x15e1b4817902fe 0xd6c48382091105) (w 0x198c5cc83450616 0x6c4503812d823e 0x149c28a805701e2 0xda4038852f0a56))) (q (q (w 0x5e209ec0110676 0x59e07c899f15b2 0xac41ba853b0ca9 0x202409682951dde) (w 0x18740d88711101a 0x234c02b813d01e2 0xda419d804102ce 0x149c21b85150cc6)) (q (w 0x1c4008852f0a56 0x940dd8631036a 0x15e20f874c8083 0x10445bf412d93be) (w 0x26aa09ec9df0e96 0x4f430e874f190a 0x940088041025a 0x10607686bf00ee))))) (q (q (q (q (w 0xd6a096c94b01d9 0x4b40a283a51f12 0x1d2c39a87450e7e 0x1afc00889df0dea) (w 0x474243413d81da 0x1cc31884a105c2 0x14ac29380bf01f2 0x3b403880250a5e)) (q (w 0x1dc09e88d3017f 0x40c659413d8082 0x1c34045818716ca 0x3b40388011086e) (w 0xd2c180893482cf 0x8bc6dd84810dda 0x19e4659811f0352 0x23140b38f510a82))) (q (q (w 0x198c35f8041027a 0x3b403880110a2a 0x1e04402404180ee 0x2fa09ece93052a) (w 0x5243a880f9066a 0x203c469812d028a 0x2044389808b027a 0x14bc21b80770082)) (q (w 0x460768011004a 0x22c5608b3f00e1 0x2dcc395404181da 0x10dc02081870216) (w 0x106076808b0022 0x22c5ba82871c9d 0x2fc020835a817f 0x1bca020c07101da)))) (q (q (w 0x940208711141e 0x25ac7a840118022 0x10645b283d11e82 0x27421b85150cc6) (w 0x201a020c01108fa 0x3d5c53f40bf98ca 0x6d412582511dde 0x198c7a08f510376)) (q (w 0x11f404e84370a2a 0xd5440540ed8022 0x8240aa8a290662 0x1f2c0b8827b1eee) (w 0x104210809b06b6 0x6ec0da8c0103fa 0x3b403b80250a2a 0x4b6008847d013a))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,74961887318280648151580769),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,123710025113744),(10,1080966727188471920),(18,136904298979537),(19,9187482954240879911051),(21,113812004331655),(26,136903090692231),(29,123160269013145),(31,999920627204333703),(32,8486520211132204589070),(37,277331515939561726011110653986),(43,1117024659453222940),(44,584376614251204040031361687691),(45,66497856892333821558685842),(48,8191286714466965872779),(50,9224457533571414220973),(52,69823878811474970180681896),(54,8191291231262745960587),(56,1013432525732102288),(57,8302039234853792448591),(58,123155503644695),(59,15369773279),(61,16711983256),(62,3758546959),(64,8855495627750545899707),(70,463924093235093521),(78,131956496654414),(79,79724190720046),(80,563012082338594875),(88,8486502173637977514081),(89,1121528812259319953),(90,75264229273503114548084790),(92,548886),(93,131957099724879),(95,9150666053128802877545),(96,113262181089404),(98,8634008573885799587975),(106,4888625283146538074009786893148305),(108,68726725247035),(113,12281413691),(115,128656686366875),(116,6936818040514165268627),(117,9150517408498885935224),(118,1058470172347326673),(132,43434400669721),(137,32439284318227),(145,12215058583),(146,9150670557827942441133),(147,113262180548663),(148,1080987068354265135),(149,10201030706),(150,8338941753842449358947),(151,68917073748276913007493262),(152,8670816494189987397805),(153,1008923428546789520),(155,58827831894033),(156,75566534713555744942579881),(176,1116994972370288697),(177,1026944424327389391),(178,72846414748439485005226118),(181,1058442131310518414),(182,100062068408346),(183,1026921332435419304),(184,842269349196734606),(186,56523960509000858683441290),(189,2454419176951223607151299230056454),(197,123157785804858),(202,9187491960890378625159),(204,4543804506497413293108400376414352),(209,91819019944070),(210,94018043199622),(211,7637758287067730985106),(212,124804368777350),(213,13282196227155414196269),(214,14905419600110310195234),(215,74962256293718157952106630),(216,95117554827398),(217,99515601338502),(224,194620672491619),(227,2089335797133173826439968242941962),(228,544992186337779753),(232,10846928735012546469894),(233,10847144912192706764806),(235,68727597793377),(237,131953878827120),(238,74962256293718161978941606),(243,1040455770481967273),(244,1035923583082487942),(245,1035927981128999046),(250,136904701649097),(253,75263934301256461866729616),(254,1044962122311278798),(256,100615112966278),(258,136355549880457),(259,581901642305974649086738391215),(267,481918149437112331),(268,10994520702001000833034),(269,10994736874783114616842),(270,10994736881380184383498),(280,1053944579064430763),(281,1053937981860438154),(282,1053944578930204810),(291,72544220164528519129718954),(300,75566719221539873800667275),(306,136351656902713),(315,792729752825872427),(316,9150643509288452178040),(325,62125561430033),(331,2271877479334687806636249575604240),(340,8486434621845811880075),(342,1121515062055010352),(345,16616688732438838410733783525577801734),(348,20605244982263294928746597097901703202),(349,58830449418317),(353,11289668611578937106450),(355,102266863665299),(358,100067639189650),(359,842268247806033966),(365,1116995523670302840),(366,9261292469422830854289),(385,8892172917275381571719),(395,616566985757479880195201802393),(401,8264983604474263158880),(406,2150183024130998385228195511517224),(427,32439150026778),(428,563013732276854829),(429,1425454),(431,1013432524187746326),(434,2535548817784198423396314847182882),(440,68723436617776),(445,262473514573395310948597170203),(447,14794739153262386675778),(450,1121528813467541680),(452,12483494012),(463,12027736546106405347334),(465,136349105930256),(475,96768164479022),(478,8892371099300566261929),(479,8412728721339046895761),(480,614091105900306089425726202024),(481,70729023424472431063023751),(482,16711819465),(483,136354475475095),(486,977373488317800582),(487,170161290386944797283166628070484412407842),(494,12175328513094859710474),(496,131953543487632),(497,9224430507025914781835),(498,927820694787047471),(500,9150562445045318172820),(507,3288653839),(508,544997683829014575),(512,9150666051479267565703),(514,66528037232687),(515,213011),(516,102261091663930),(527,1116978477884383260),(533,1080966175620202544),(534,1080993118353318063),(541,8120508433),(542,113262180294682),(545,72544220164528519129718957),(551,616566683526024975989897142417),(553,1744953355),(554,113259898847258),(556,2271877492634163252127011237855298),(559,68917073752787109704630425),(561,100059517993007),(564,991287),(571,3691200537),(573,1121528812594897041),(575,6715177851611529822225),(577,594278926894230729243063615630),(586,8892375604000712237256),(588,1053921485226065969),(589,75264524642111064458494120),(590,465519862336850895076083253388),(596,3691323409),(609,123314123386405014953541657),(612,127005874855996),(613,74962256289212361784475745),(615,9261305969778097479846),(616,8892357587953001930905),(621,20771256487530769893854578358305832966),(622,1035951069798907993),(632,14315123814493904764994),(636,8855495625551522644155),(641,8389402650),(642,20771540470983943131799324541116284994),(646,15034196169),(647,15034196124),(648,62128917250065),(649,14832705692),(654,113262180548635),(662,1121530462735163553),(671,1917155),(672,1884387),(673,136355079839911),(692,74961887160650264221007992),(695,130299309187114),(704,15704121379),(705,14351864159359312510993),(706,13282160193960348811304),(707,1121528264047100071),(708,15053083657681976754216),(710,1085496168560730313),(713,20771641885508748052289340172149260322),(717,15033663562),(718,2028404386283632045547957185093638),(719,8892344075503913009312),(721,1117020816129196200),(722,1117024664621220008),(724,8633913992245639692430),(731,1013426478417846350),(734,8892357587951995265169),(735,606227),(740,4888645093211510583189242364878991),(751,13429734148749316948012),(752,2515288693821595278891962281033762),(753,13429788193594314162220),(757,131957302050988),(758,130307833176236),(759,1004405533187612826),(761,8892371099300633370793),(763,72846414752939236207714471),(764,128656686366746),(783,1058448728514551943),(784,1085468127255675049),(788,75264303285683031262011567),(789,13724936103172250435636),(791,16645005524),(793,16443408564),(802,72846414644858892733243561),(809,8389435484),(819,14351864145614343323654),(820,8486502186836680622214),(821,14499438098204019736582),(822,14647012050793696149510),(823,14315123789751604543522),(824,14942159955973048975366),(825,15089733908562725388294),(826,15089887040847405711394),(827,2515266397298923014271456770277404),(829,1582191371073917348503010435743750),(830,14499591230488700059682),(831,277331515939561726010775109666),(832,14794739135668052885538),(833,1121528813937098924),(834,3187043),(835,8228090126223656927371),(836,3186983),(838,75264524660127115457077455),(839,3186987),(842,3350827),(843,163425616307353245215308726278),(844,3186995),(847,614091105900292574227858055366),(848,118479157797546218477649944),(849,113260167282749),(850,8670987650768647307402),(852,1777686),(853,5301813267),(854,2028448957264014187361744988487686),(855,3187015),(856,14647165200672710262850),(857,3285347),(858,14942313105852063088706),(859,15052993570294320398402),(860,3285353),(862,3318087),(863,8389484623),(864,3187019),(866,1744969739),(867,128657693171850),(870,1080944184179867760),(871,810742502202245148),(872,1116972981198831736),(876,277330306866150144393750085666),(877,1053941280395296874),(881,9187564044875917033643),(884,67103057766501668680491147),(887,14942407690241203339330),(892,5302206534),(893,563012082808397901),(908,56523075042764573104979992),(909,124806852108438),(912,8892389116447854813353),(916,71032730835097308901007530),(923,58830784954447),(924,8634076139426088837262),(931,1012672735236750122826550542370),(937,8855274878243026100282),(939,819735405792378934),(941,837749804301860922),(943,927821796849270862),(945,1008886590141939808),(948,74962293200719307437859016),(950,74962293200719307437867208),(952,544999333566062641),(954,4612231017761558331496),(956,98967590600828),(958,128108541304966),(961,1040455772629557383),(962,8191178623677325320289),(963,136904030486741),(964,1117021358502150223),(965,101),(966,72544035498902454690250802),(967,70729798237268071574225031),(968,12282380314),(980,8389402683),(991,596754201993319784273983955086),(993,68724443275293),(994,563016481458970653),(995,684626311486234648),(996,1121520016569049241),(997,8412526042863006523534),(1033,95667176218673),(1034,127005875363891),(1035,6980165667),(1036,1121528812326477993),(1037,6510215197),(1038,58830852251727),(1039,68727060520977),(1040,9150621011627119288416),(1041,72544220182542367950495883),(1042,72846193346994698733568198),(1043,483350),(1044,136351925075990),(1045,8670969627573977489550),(1046,8670969627573977735313),(1047,43433863626774),(1048,7583760401),(1049,123157785346075),(1050,544999334170386520),(1051,126456320278555),(1052,1121515062860415035),(1053,74962256293719262832951494),(1054,68916963049800271264268430),(1055,1026937277300465809),(1056,1058448728514674830),(1057,463901001410535466),(1058,12027736552154121953286),(1059,100617059221639),(1060,100617059246215),(1061,7583760431),(1062,483383),(1063,1080949679992578107),(1064,136347495702587),(1065,12282380311),(1066,483342),(1067,127005875159086),(1068,544997683829014576),(1069,8302034746099316695182),(1070,66524144877606),(1071,126455515504777),(1072,132506722082992),(1073,109962371203209),(1075,136901748514982),(1076,563012083009773647),(1077,1044962122311065775),(1078,136904768757913),(1079,1085491219751624864),(1080,1269911),(1081,80273610948732),(1082,56825306493165181198278796),(1083,1040432131183337622),(1084,32439284318230),(1085,1117015865104736310),(1086,1117015865104793657),(1087,9150639005139001606187),(1088,14315123807345938333762),(1089,91812442529834),(1090,113259563843727),(1091,1062978718233223343),(1092,32989308706842),(1093,16779059407),(1094,927841588460568591),(1095,103916131229862),(1096,1040432130981970062),(1097,1026919683100868776),(1098,12483526717),(1099,8389001245),(1100,842269348726947979),(1101,194621343613030),(1102,128653330300989),(1103,127558852329543),(1104,614054529363309102598229131288),(1105,1053968771675086944),(1106,1117005966950203407),(1107,123155772080155),(1108,1116994974383554617),(1109,932347939015483531),(1110,9150670557827942449320),(1111,134702658117778),(1112,1035930179346415643),(1113,2040037),(1114,8191291226310849191951),(1115,134702188298408),(1116,102816619372691),(1117,596756016009306079611418411184),(1118,483353),(1119,62128917250121),(1120,15033663581),(1122,131957301846188),(1123,936862531476611143),(1124,8892344075503846113422),(1125,8634076139426088599690),(1126,6494024117452704669832),(1127,68727597662268),(1128,130307833036972),(1129,1085492869623087313),(1130,131953878499355),(1131,2170465435547780508135207559380998),(1132,481917598876090382),(1133,1117021357562339383),(1134,1121515066216489102),(1135,8389599282),(1136,58830784905258),(1137,8633913992245169733770),(1138,32439351566358),(1139,5301985305),(1140,136349642858551),(1141,262473514573408822846990909467),(1142,75264524660125465786835149),(1143,32439284351002),(1144,463924642386993199),(1145,75566128632955950789484595),(1146,1126029114626760843),(1147,1126029114626662539),(1148,8120623152),(1149,6577152055),(1150,103915594293390),(1151,96218677321870),(1153,113257818792014),(1154,1085491220020134095),(1155,131953073455153),(1156,131951059410991),(1157,563012083009683516),(1158,12282150963),(1159,563012083009585200),(1160,1026942225639629000),(1163,1121521666642092236),(1166,56631426146342),(1167,8486502192334641946826),(1168,1171515),(1169,62129386938385),(1170,1121523864390131863),(1171,819734300642893839),(1172,7301964596777753263759890567290920),(1173,213017),(1174,100617461899411),(1175,68727597629496),(1176,8389402698),(1177,247613398214211335395356065798),(1179,1777719),(1180,1080987069696835665),(1181,563012083009732682),(1182,1121528813870252208),(1183,1026944424662892697),(1184,132502963167313),(1186,1053955572972355676),(1187,1085496168627806416),(1188,1126034609567867050),(1189,5301813265),(1190,3959660566),(1192,5301985306),(1193,262471398731836522570574807046),(1194,57181517660233),(1195,508966138433773641),(1196,508966138500882511),(1197,450586),(1198,1085494518957400233),(1199,7600603552754032033842),(1200,1117015865105285174),(1201,100616656593031),(1202,8389402712),(1203,544997684231815238),(1204,14026547292),(1206,5906153527),(1207,999913480378728583),(1210,9224453029973129404618),(1211,8486502187386772472008),(1212,69520909405732027682111622),(1213,1035928531555958952),(1214,1067476821644869837),(1215,16710967394),(1216,136904701575337),(1217,1044962122311254216),(1218,262473513392659557448776220682),(1219,1040455772629491847),(1220,1121530463808970968),(1222,58827831918639),(1223,8389402704),(1224,96768433111086),(1227,753723),(1228,75264524655623515695136942),(1229,3758546994),(1230,108807788399861599707005000),(1234,932356183070220359),(1235,1777863),(1236,1121528814205984976),(1238,1121528813870399686),(1239,12282380423),(1240,1126003273485942876),(1241,2068998919981883390543564107759622),(1243,3959881757),(1246,62128917282895),(1247,7181402191),(1248,2454431560583041301546289728946210),(1249,75566497644409617655087155),(1250,12282150951),(1252,450589),(1255,1085496168627699916),(1256,127005875159175),(1257,8388845594),(1258,1842008533760065546),(1259,15089999657227509891106),(1260,1080966174814773306),(1261,2028448958170856148560897942634506),(1262,68726658031645),(1263,1024029),(1264,1338782651207984607975840436797446),(1265,32040297801453765893636102),(1266,8892344075504718160017),(1267,75264044999740253053100177),(1268,1450044),(1269,132506990542904),(1270,8855491120848356245583),(1271,1171482),(1272,67133315751735331529476441342675845154),(1273,450574),(1274,307042983687456028022492430370),(1275,2007138),(1276,16443449524),(1277,563013732679901276),(1278,68727262240860),(1279,1053968770466955314),(1280,72846414743959527092715696),(1281,9187564044322335940742),(1282,6510010393),(1284,8671005655820032925834),(1285,1121523315976560841),(1286,720921),(1287,991257),(1288,573459),(1289,1085497266461343889),(1290,9224457533572756660429),(1292,8389599261),(1295,606267),(1296,8389091376),(1297,5906030617),(1298,6899875013319594303622),(1299,12281339927),(1300,7181295675),(1301,1777689),(1302,16712007860),(1303,16710910041),(1304,66528238559257),(1306,30226244899195719585644562),(1307,16711876725),(1308,6912933967),(1309,237582),(1310,277331515939597768003812868140),(1311,6510190618),(1312,563016480385105980),(1313,563012083009585199),(1315,136905372786904),(1316,1269815),(1319,9187564043226314293448),(1321,68727597793372),(1322,544997683829080120),(1323,1085494518957547718),(1324,15089945614031377539106),(1325,1116992773615460380),(1326,15235178612),(1327,15772401851),(1329,8855256867692672892945),(1330,999913480378236954),(1331,132506990485703),(1332,127005875314838),(1333,51132592922694),(1334,1012659133566734209357168435218),(1335,1117005969499996217),(1336,1378133375638200343),(1337,222108463186019),(1339,58830449516621),(1340,297137347494756763937762803746),(1341,9187564043226314383566),(1342,8892371075658583056529),(1344,127008761258150),(1347,9224214310052061986962),(1349,1058449279075721355),(1350,72846193360510996046315680),(1351,927825094242934862),(1353,136905372663977),(1354,1121521666105114777),(1355,824254950418817166),(1356,14563418204),(1357,136905372664009),(1358,2150183023526277184971203076702218),(1359,136904701575369),(1360,8855491120852516995114),(1361,62128917250127),(1362,8389091384),(1363,586851588373261827712784408718),(1365,1085496716772614289),(1366,247605539200129040543652315146),(1367,7785504871),(1368,5301780497),(1370,842273746773524627),(1371,1663068),(1372,8228090130622240235674),(1373,131953543487662),(1374,810742502202146832),(1375,1126034609567867034),(1376,1237006),(1377,1468229559522017352),(1379,999913480378474635),(1381,128106460143714),(1383,1085496168627699915),(1389,1026919682631098536),(1391,1058448728716075162),(1392,100066027610166),(1394,1116992771535577142),(1395,8389599285),(1396,8389361717),(1397,14315123789751940145186),(1398,1823994135250690054),(1399,1026944424931295389),(1400,68917073752784910748811421),(1401,3959857177),(1402,14905419600110645796898),(1403,1126002723327918234),(1404,3959816221),(1405,819754099772031030),(1406,8389599330),(1407,68915745429563624255717533),(1408,563013732679901244),(1409,1085463728873414798),(1410,1058449279075868826),(1411,1085463729074946190),(1412,8191286724913870004363),(1413,8486322025257252274310),(1414,262466865186225991416331493382),(1415,896312544523829383),(1416,75264524660127665212891353),(1417,1085463728604979342),(1419,8855491120852517224462),(1420,9150404814659709632569),(1421,8302034753246746378385),(1422,277331515939638287204775952418),(1424,8597218666330316988586),(1425,8670987650767372263578),(1426,1040428282691272873),(1429,128658364219558),(1430,824241198402494478),(1431,134702389682322),(1432,9224214310052397531275),(1433,8855491124152259838026),(1435,98416425255046),(1436,1085491219281182736),(1437,3691397158),(1438,576949579732901759349121204358),(1439,127005875363990),(1440,788210208669253766),(1441,1085495065290580110),(1442,32439351566374),(1443,8892339564757392293904),(1445,15369764953),(1446,1062978720112394410),(1447,29922832695026112912244742),(1448,2213875032013178019887),(1449,97318390079534),(1450,127008760782983),(1451,68727597760568),(1453,8892384607900492439694),(1454,1121528813870399654),(1455,564568668182836511250916311197),(1457,132503030833198),(1458,1053968762011246606),(1459,103916332572838),(1460,126458401448087),(1461,1630230),(1462,1121528814205788361),(1463,170159960996674880257940860597287334019112),(1464,113259361722383),(1465,56630218186766),(1466,5301985302),(1467,720951),(1468,75264524660127115456929945),(1469,927843788289327131),(1470,1080966175620202523),(1471,1085496717980688557),(1472,131951865233435),(1473,508960089509019662),(1474,62129655578671),(1475,68723436568618),(1476,1121530463741853863),(1477,837768498281513018),(1478,8412526042313250930856),(1479,56826413423925238221193362),(1480,842269349062525062),(1481,1080992568865325106),(1482,9224457507731615899821),(1483,508950193299922958),(1485,1085496168627437740),(1486,30790016745487),(1488,1040455772562309254),(1489,127008760193063),(1490,6862977020473640075402),(1491,9224214306203972616334),(1492,1080977166776803345),(1494,1117021362663014448),(1495,1080962878159519856),(1496,594245071879327059109264850984),(1497,58829241442318),(1498,8670987641421523443850),(1499,9187577554024525258919),(1501,1058470170803527819),(1502,247606446115881703097323814922),(1503,126457663111256),(1504,56826413423925238221193367),(1505,1053968768856514614),(1506,435806883542358030672054009992),(1508,1058470170803527855),(1509,72846340763301508094984358),(1510,1040455770549117063),(1511,1130531065322496166),(1512,1026944424327389329),(1513,96768768532615),(1514,127005875372207),(1516,9224457533572756398253),(1517,1121528814071316649),(1518,1121528264047091879),(1519,8486322025807343861928),(1520,9039909001650465210507),(1521,130303873360038),(1522,8633913992795529773222),(1523,544997684567400496),(1524,544997684567400495),(1525,1121528813870227632),(1526,72846193360510996046348500),(1527,58830046748698),(1528,486447590205251631),(1529,1121523315976298665),(1530,1085496168627544240),(1531,1013423729169260689),(1532,621516630368206037593225756806),(1533,58830784872486),(1534,1116994972370542650),(1535,1116992773347287094),(1536,1117024664621293736),(1537,74962293200719306162569384),(1538,136354475475033),(1539,58830852251686),(1541,128651182596171),(1542,134702456807590),(1544,102266863780006),(1545,1085491219280551951),(1546,5050914270538022510648064725336118),(1548,8634076139426289926282),(1549,128649974784093),(1551,619026846056118565188234576006),(1552,8855364996965891448886),(1553,579418808948415062281202778248),(1554,102266795638811),(1557,927841582420713487),(1559,72846451628415734097707150),(1560,1117005967487271009),(1561,74962293200719305290121384),(1562,57181517504550),(1563,96768767614991),(1565,1085496164869308521),(1566,71032620078056829302931594),(1568,1117024661197946937),(1569,16175112368),(1570,126457662636103),(1571,103916131229846),(1572,8523413690482456576143),(1573,614091105974070521880817033383),(1574,1085494515534741673),(1575,9187577558970112794774),(1576,9150666051479267508390),(1577,1117019159747502185),(1578,1040445325121503367),(1579,91816402419815),(1580,2028374673607142817089751238328326),(1581,35),(1582,136904768463029),(1584,1121523862846480534),(1585,9224453029973129003178),(1586,9150639029324163661929),(1587,8412526041763293757582),(1589,1116991675178483832),(1590,8671005664617468125323),(1591,58830449401898),(1592,58830382293021),(1593,1058442681200779430),(1595,128100286128166),(1597,1116991675178483829),(1598,124806650757288),(1599,8412557571359201657000),(1600,1026919682631073959),(1601,131949516464240),(1603,1121528812057993369),(1604,544999334170386488),(1607,62128917282833),(1608,619038935314314707081465405594),(1609,6899906541816393212043),(1613,8412557571358731853959),(1614,18777373921608059924081185396179214370),(1615,68009751991577410062631048),(1617,12282093703),(1618,62129655324743),(1620,1393932703142758196232656484804509070822596642),(1621,96768432914478),(1622,846779546565165203),(1623,9224453029973129044138),(1624,127005875388591),(1625,8523422685585472848022),(1626,8117288054694178029595),(1627,20771641892937597656624166709823340578),(1628,810742502202212376),(1629,8412557571358933221526),(1630,2007219),(1631,927840490828922958),(1632,1008919573410086987),(1633,1008905284121591904),(1635,3959873561),(1636,12483526678),(1637,12483526683),(1638,102264782405655),(1639,12215058455),(1640,8634004068080235757582),(1641,876555),(1642,1035926881885814886),(1643,463901001410535438),(1644,9150620988537844391975),(1645,1085495067438088337),(1647,1026919682966642856),(1648,43435675926575),(1649,56630151036975),(1650,3758546982),(1651,136123914136696357036982884273683326713862),(1652,7583793199),(1653,4026982425),(1654,481942341645951023),(1655,1819518574713471015),(1656,9039909001651203514542),(1657,127005875363899),(1658,58830784946218),(1659,14942159963120948363279),(1660,3154296849),(1661,113261912113166),(1662,8412728729584041926801),(1664,1053955574717448246),(1665,56825417187140971892138077),(1666,3154329617),(1667,1053944577050624047),(1668,8855491099955487432747),(1669,122408351372412926619615298),(1670,68727597793340),(1671,71031291808897980798419078),(1672,90068884532268669761585190),(1673,123315045737123898500644930),(1674,66526963687497),(1676,127005875183751),(1677,16949685328359529442341665865445228578),(1680,12483264526),(1681,1058442681200550027),(1682,842269899086766219),(1683,932341891634380939),(1686,824255500577259655),(1687,14351864159359312551942),(1688,136905574195431),(1689,136905574064281),(1690,563012083009773610),(1691,1085497267669303441),(1692,927843781712404495),(1693,1013428677307007121),(1694,4027015218),(1696,68917073752784907527233681),(1697,75264044999739703767072925),(1699,4027015223),(1700,91812912316438),(1701,96768768688167),(1702,792729753094307879),(1704,68727597391927),(1705,14351864157160289263626),(1706,62129655521297),(1707,1121523865866567833),(1709,3959832605),(1710,136905372786861),(1711,68917073743777711762178193),(1712,75264524628598619127906464),(1713,8120967248),(1715,3691102215),(1716,68727060521007),(1717,108807751488354105707266086),(1718,1237135),(1720,4027015210),(1721,128104312660038),(1723,819738699025023031),(1724,68727597703227),(1725,68727262158908),(1726,481918149437308975),(1727,75264044999740253590356128),(1728,9150666053128802926642),(1729,75264044999740250368745617),(1730,262474119626483820735846744098),(1731,563012083009724433),(1733,960671695807917995167299452962),(1734,1085495068646301872),(1735,100617260572810),(1737,1121499123834757255),(1738,7181492274),(1739,100609340956698),(1741,113259899224111),(1742,123315045737123898165157954),(1743,901257829432726517331750387754),(1744,936862535235256395),(1745,544997684231667760),(1746,17780452848009836217045239751548026898),(1747,837770148085883049),(1748,123314861323729655803740198),(1749,19940691821695221934719340174572306466),(1750,5302083631),(1751,481918149437284378),(1752,247607957051781782249547120655),(1753,130304208887976),(1754,127005875363866),(1758,563012083009536042),(1759,1080990362527006776),(1760,6973711533059362496566),(1761,136347495702621),(1762,5302050833),(1763,1080943082922696719),(1764,8120623154),(1766,7583793169),(1767,123315045737121698873409602),(1768,277330306866150144393750110242),(1769,131949717233711),(1770,83571206004825),(1771,100063880618032),(1772,6509797402),(1774,1058442681065791503),(1776,1080992567254687822),(1777,8389599329),(1778,1080977165501472815),(1779,7584096329),(1780,1085462629361762350),(1782,9224214308953087246490),(1783,9224214305103185821742),(1784,932341891634348167),(1785,1171478),(1786,8670974130622171545768),(1788,8855491110949261787196),(1790,8120967260),(1791,12282380302),(1792,1067475719784079514),(1793,30226060373199390167662626),(1794,113256207982670),(1795,16710516758),(1797,12483264539),(1798,211690075019395083),(1800,1269852),(1801,810742502201761885),(1802,16710557746),(1803,1116978477883867163),(1804,73752481730196617297141913),(1805,1121523314097250473),(1806,100616656707630),(1807,14462706763836066160646),(1811,1053944575707963435),(1812,1121528264047124630),(1813,1116992772810154000),(1814,25841073504267),(1815,71032730835096759883374730),(1817,8634085146072768577628),(1818,79171347521552),(1819,5301985309),(1820,1080949679992725551),(1822,79173159346191),(1823,113262180294678),(1824,100066027757615),(1825,66528238936120),(1826,3154403342),(1827,8120664119),(1828,544997684231733304),(1829,1085496168560328873),(1830,123157786050656),(1832,100608535552014),(1833,68008940267284168001929271),(1835,1121528264047009959),(1836,8389091375),(1837,2250768515762013560846),(1838,100610615935023),(1839,463901001343385614),(1840,481917599077490714),(1841,3959660558),(1842,1080992568462647392),(1844,927843788289163311),(1845,256731570193645609),(1846,4612194984015662809105),(1848,1040455771018895529),(1849,8892393616750088159393),(1850,75263860491747876582695066),(1851,100062068408374),(1852,837753100084912186),(1854,435805674616520401644369838214),(1855,75564800543952637487366282),(1856,8634112177562647789606),(1857,1053939631262097546),(1858,136351656902704),(1860,1080977167783157775),(1862,1058448728514699406),(1863,837755300987248698),(1864,74962256293718160435437736),(1868,842273747645841542),(1869,1117015865373171770),(1870,1035911485299933273),(1871,127005875372078),(1873,123153624801369),(1874,59380809195562),(1875,648580475258642513),(1876,94012271190042),(1878,4787230567801684267853193982386351),(1879,6862891425689420398650),(1880,8670811980687841894422),(1881,102266863739049),(1883,92487437413490605116776466),(1884,102265051381774),(1885,8892357563211104788655),(1887,1117024664016519257),(1888,74962256293718160636829871),(1889,1116978477884440637),(1890,1116992773616238712),(1892,62125561430054),(1893,13825704014),(1894,8302025743848535466137),(1895,8633859946850014077069),(1896,7600900817820719300686),(1897,68916999808162835058630795),(1898,1080977169930641450),(1899,8855473083357954695207),(1900,136353267228750),(1901,788223397036744726),(1902,1058448728514699409),(1903,1053955569616740423),(1904,13356163207),(1905,15052993577442018426946),(1906,1121523865866739916),(1909,62129319829521),(1910,6912860182),(1911,9224430507025579278504),(1912,71333523232276441975726225),(1913,1121515066753458342),(1915,62128917159984),(1916,43985767284783),(1917,6510207053),(1918,1393932703973444559008054141442573408223215622),(1919,9187564043223428407462),(1920,10201784459),(1921,1121528813870252205),(1922,9187564045425672847533),(1923,3689646078708750237710),(1925,68917073743773313178796185),(1926,927827290380279867),(1927,68727060422685),(1928,824258249356419210),(1930,1121528264047173799),(1931,842273747377504394),(1935,9187564043226247192749),(1936,1040455762427920406),(1937,1117021358502240355),(1938,132503030800430),(1939,1117021358502043723),(1940,126456051843095),(1941,121509860958346),(1942,95660733153294),(1944,14315236406133789261858),(1945,136904433139913),(1946,1080966172666945587),(1947,93469629595694),(1948,4966629391),(1951,1008906382290452540),(1953,136903693975602),(1954,3959767069),(1955,262473513392673069347169959946),(1957,563016481458970684),(1958,596756014607177867081553363110),(1961,16712106006),(1962,1121528813870391449),(1963,96768432398351),(1964,132505110781977),(1967,1080943082922958907),(1969,128104447197230),(1971,12215058520),(1972,9224214310052062003335),(1973,1080943082922696718),(1974,136353267515470),(1975,12215091214),(1976,1080992567254196271),(1978,56631425966121),(1979,1053968769124950074),(1980,569520126145240954462455267481),(1981,14905446625006609326090),(1984,614091105974070521880817033358),(1985,8302034749398455656593),(1986,1663035),(1987,1035890043883438122),(1988,450396249775161361),(1990,128653061865498),(1991,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2494784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f605f8c350ffd 0x18020b3c3d71f0d 0x59c05f813d07ee 0x2ec01284370082) (w 0x4423e809d01da 0x2f140ee8ece827b 0xc410180cb119a 0x16941028543074e)) (q (w 0x82409e81fd1076 0x11f4012852f0a2a 0x3b403b801108f2 0x80c7ab841a8063) (w 0x7f441d85a5071e 0x11e401284370a2a 0x32e008847d013a 0x17fc30085ab18c9))) (q (q (w 0x10409e8f570502 0x2ec09680310196 0x9421b807701da 0xc6008847d013a) (w 0x944048afd1015 0x2bf440240418062 0xa7460081fd1006 0x26c104835b1eae)) (q (w 0x145439b8bb318de 0x11f404e8025086e 0x3b402080310022 0x13ec2ec865a8063) (w 0x54c1ec84ea8083 0x3b60a786aa8197 0x1392096c53b15f9 0x32c49986731b9e)))) (q (q (q (w 0x4b43fb877301da 0x4f61bc83910732 0x1ee40aa83550661 0x221c29d8afd004a) (w 0x5ac46285cb0412 0x106c0418ef906b6 0x4f420b83d10cc6 0xc42a78bd10912)) (q (w 0x94008847d013a 0x205430c413d886e 0x3be20b3c0310a76 0x1e9c0b3835b146a) (w 0x1eec70588fb09d6 0x153c5e884890a76 0x10dc008847d013a 0x59e01887770ff6))) (q (q (w 0x26c77c8a350831 0x2ddc31c82fc82f3 0x15c43d381c30232 0x3b741038c011962) (w 0x184c30c82b102ce 0x5e41ad88110a76 0x3b409e87fb0eee 0x2f442448515004a)) (q (w 0x11f404e80310a9e 0x15720b3c4370022 0x59c6298805188a 0xc429d813d101e) (w 0x1454012801108fa 0xcb2008c0310a7e 0x960f982bd061a 0x3cb2018c29b18e5))))) (q (q (q (q (w 0x1c429c413d9026 0x213c3db40718a66 0x5e627e8bee82cf 0x1e5a0bfc4ad0c85) (w 0x78426741899d4a 0x81629e85b08407 0x15ba103c7d30faa 0x8242dd82070412)) (q (w 0x28dc40442258b9e 0x1f8c60d84b70cb6 0x202c51c84ad12fa 0x81c125866311a2) (w 0x8943ff85cf0412 0x5945d042258b76 0x26c13641658a7e 0xd6c0b283050386))) (q (q (w 0x19442f5833d0452 0x8941258209000a 0x5f2124c5bb0faa 0xc5431f42ab81ea) (w 0xb862ba88090c3a 0x17ac29f856d16ba 0x8cc10187a11016 0x16ec11282490496)) (q (w 0x1b8c1708b9a8603 0x80c3d0830104de 0x92411985eb1016 0x80e2dd82250496) (w 0x9265ae826f0dc5 0x1eaa170c5f70ad9 0x3f40be43019d4a 0x62415e8b3a81fb)))) (q (q (q (w 0x173c0e181e10602 0x8c410182250412 0x14fc5d085bb0496 0x6262dd8005044a) (w 0x25145298ec30cc1 0x59411242319182 0x6242f58229000a 0x2f3a0b2c24b0b76)) (q (w 0x33c14086051106 0x174104819306b6 0x154c546822900c6 0x198c2018531079a) (w 0x14fc0b2895d0bda 0xe1c00285eb044a 0x16ec125818911a2 0x3d5409a83e88603))) (q (q (w 0x198c2988a8d0602 0x17b419e83390aa6 0x36cc4688403070e 0x89429f816512ba) (w 0x92c2dd81890bd6 0x4d42e78230826b 0x17ac4688381149e 0x16ec29f82250496)) (q (w 0x9b42b388b4826b 0x99c1408b9b019e 0xc141ad81c30cc6 0x4d40be80f7008e) (w 0x100c0b2895d1b66 0x17b446885eb0702 0x62419c833d0452 0x14033805d00c6)))))) (q (q (q (q (q (w 0x16ec29f824b0412 0x2a346604063844a 0x198c0678c310326 0x4d413a8ba0826b) (w 0xce41558bcd008e 0xfa429840478682 0x11c07982310cc6 0x8242e785530b66)) (q (w 0xe1c20183810406 0x694155833d0492 0x163c6d98605179a 0x89429f823305c2) (w 0x17b4468840b0bd6 0x18c11a83410672 0x1d2a023c24b0b76 0xe041d440639476))) (q (q (w 0x25bc2a98387104a 0x198c468846107fa 0x4d612585bb008e 0x61c08188771edd) (w 0x4d47258db30556 0x6941a08339067a 0x8d4119808304e2 0x102c563843112de)) (q (w 0x17b4468846107fa 0x11c12585bb0cc6 0x52c1a98888826b 0x92c09a85ea8297) (w 0x15dc60341358b76 0x17fc53c85fc82cb 0x64e2288c9c8313 0x1edc3d68aa30f55)))) (q (q (q (w 0x89655187a28407 0x1e9c25689650f31 0x34bc10b81c08463 0x267210bc6850cce) (w 0x85c36b866f0bb6 0x3d2a10bc3550cba 0x1a040e0899d06c2 0xb0c34d86b30d72)) (q (w 0x237c3098559042e 0x1e543aa879b0762 0xc6c30e863d03f2 0x44408b84ad125e) (w 0x85e25684a5094e 0x85c3d284d91ecd 0x61210bc7a7095a 0x13c4333815308a6))) (q (q (w 0x45c291851f075a 0x8c2119c4a70222 0x5cc6af4231842e 0x30c78540f981f2) (w 0x10e0218aef00f2 0x1e449f80f90275 0x333c5ff84a68187 0x2a6c2c8808081f3)) (q (w 0xd344d840818c96 0x2043d28ae5119e 0x13944cb83d10f26 0x1e842768aef0a16) (w 0x1e5c10b86bf0a72 0x198c28a80110f4e 0x3502040c18f0f3a 0x333c6f94173831e))))) (q (q (q (q (w 0x20410b81728493 0x370458240818f3a 0x14247758c1485c3 0x85c04080710dfa) (w 0x2d7c03843018f46 0x298c3cb809d065b 0x1e8c2bb879d015e 0x2bc04086fc815f)) (q (w 0x1e7c10b83010f4a 0x2f0c2e88b6e815f 0x1e4c1b0842d0f42 0xc7418c877b06ea) (w 0x3e2414a881f06ee 0x6340c7871d0dfa 0x1d543cd87a7015e 0x2be3d185410f2a))) (q (q (w 0xab614a82ad1d09 0x24144468ccf030d 0xcd65e487928603 0x103c0458cd110aa) (w 0x1e5c12488c88677 0xcd43d042498676 0x1e5c44683d710aa 0x11642598a0c866b)) (q (w 0x13941f58335081e 0x3e243bd8ab70492 0x14643ca87550f36 0x1c7437e85f10a82) (w 0x13b457785290756 0x85c3ce818d0602 0x1392124c0af0102 0x28e408b87a502f6)))) (q (q (q (w 0x61c1d58a9b01da 0x1e5c44684ed15de 0x204124886f00e2 0x1d543cd879f015e) (w 0x2bf2057c2170f3a 0xc5c36a87a50382 0x333c35f89d5031a 0x1e543aa80110f4e)) (q (w 0x2ac405785570f3a 0x20437e894b02a6 0x5ec2688cce82f7 0x20437e888d1562) (w 0x27820bdc7970f3a 0x704309861905ae 0x54c0108aed0da6 0x2e5c42a8bb301b6))) (q (q (w 0x1bf44468ab11296 0x11243cb87950eaa 0x1e8c04087970dfa 0x206057855702f6) (w 0x85c299818d0559 0x11b437e84370a2a 0x1194577846b0f46 0x3e20bdc79d0102)) (q (w 0x14dc578818d03ea 0x145405782170f3a 0x295a040c08102f6 0x70c67240af94ce) (w 0x88469340f99742 0x1b7c494861882f7 0x85e18683110cea 0x2f7a124c2851b55))))))) (q (q (q (q (q (q (w 0x1d6a156c1b5043e 0x1e4a180c08310aa 0x12dc724431790aa 0x1254588850c866b) (w 0xd1636e899c8677 0x25521a5c48f0c25 0x2b941a2436b876a 0x1e943ca879b1a16)) (q (w 0xcbc16f862a868b 0x55e16081570c2e 0x12120acc15911dd 0x187451843798922) (w 0x1e5c1128798874b 0xe9e73b8798844b 0x14fa1d5c4930909 0x14fc1de43c98c52))) (q (q (w 0xd446c243bd8e42 0x2e84116853e879b 0x24f449c43d99682 0x370c3f343e9886e) (w 0x293c53d8a9a8807 0x1e9c4e9873a8817 0x106e1aa87fc8823 0xa1c308847d1579)) (q (w 0x6f40dc81bf0502 0xa243fa85530aa2 0x1554699807a8843 0x110611e821c80f7) (w 0x1ff222cca5f0fe1 0x1164233c53d15fa 0x335403d87f900ee 0x1de0dc81bf037a)))) (q (q (q (w 0xf445a684670fe1 0x154c198820909d6 0x1ec40aa841b19aa 0x1dc0dc81bf037a) (w 0x310a03bc07b0ff2 0x11f4153407b8502 0x6f40dc86091886 0x1c2220dc5530aa2)) (q (w 0x1f043b285451f12 0x3be40e1889e88b3 0x11642db809b04d6 0xd6c210838b086e) (w 0xe2e2a7855110d6 0x26c13581c30ad9 0x3ce222cc5510a9e 0x9ac041843107a2))) (q (q (w 0x15b42b581c3071e 0xe2c22c87d1013a 0x21ac1ad84210836 0x1de2a8854f00ee) (w 0x6e40df88b31631 0x1ec47c438b837a 0x1ee45987f90f3a 0x1dc3ce838b19c9)) (q (w 0x32242b687ec8837 0xe2c2a8854f18f6 0x70c0de81bf0372 0x1fd445987f90836) (w 0x18f203bc07700f6 0x314058407b895a 0xc5425b8a548717 0x10860c985208837))))) (q (q (q (q (w 0x1f7a050c4f30141 0x6fc0de80771c26 0x1dc5a541b98372 0x6e403b87df0a3e) (w 0x6e6256896c80ef 0x20420dec84b0f6d 0x38d429041bf9d46 0x13cc70544598e0a)) (q (w 0x1732233c5210306 0x263c7054473956e 0x203c713828a88f3 0x120675982ae8517) (w 0x6fa244c07715e1 0x123e31f86430c3a 0x17a445685e51865 0x1dc1c64491915a))) (q (q (w 0x58e03b8162871b 0x234a249c0771075 0x1dc41e449580ee 0x133e03b8916893f) (w 0x32007c077001d 0x1dc004400d80ee 0x137e03b8a948013 0x224a285c0771621)) (q (w 0x1dc5f6450d80ee 0x14a603b89108a4f 0x31fa295c0771719 0x1dc648452f80ee) (w 0x151603b8c4a8a87 0x1622a7c0771935 0x1dc659405980ee 0x154e03b8d428aa3)))) (q (q (q (w 0x2b6a2aac07719f9 0x1dc5bc455980ee 0x5be03b816e8acb 0x2bba2b7c0771da5) (w 0x1dc617457180ee 0x168603b8cba8b1f 0x2bfa2d2c07718cd 0x1dc26845b380ee)) (q (w 0xb7603b82dc89a3 0x337a1dfc077077d 0x1dc41f45b780ee 0x113e03b844e8b77) (w 0x32022e5c07713cd 0x1dc7a645eb80ee 0x35603b80d48bdb 0x1a322fbc0771dc9))) (q (q (w 0x1dc6c1460580ee 0x18a603b8eba8c4f 0x4ba315c07711d9 0x1dc24d412f80ee) (w 0x18c603b8f808937 0x117a2dec0770b79 0x1dc6ab445f80ee 0x18ee03b8d608c73)) (q (w 0x1a232ac0771175 0x1dc3e5406980ee 0x19e603b8d7e8cc3 0x30a021c0770085) (w 0x1dc0b940c380ee 0xcb603b832c82e7 0x3bc203bc0770675 0x21f44cd433b8532)))))) (q (q (q (q (q (w 0x1a362a788668d03 0xbd41bb469b8376 0x1a9e08c80b885eb 0xd5455280251441) (w 0x1ace08c84aa8d57 0x20e235cc23b1539 0xdf430c46d3895a 0x2e608180b886fb)) (q (w 0x1e5405c890d06f9 0xa2459640b98d4e 0x1a6c6c9855886fb 0x19c02e88748d4f) (w 0x3d5c57b866080bb 0x14fa033c6630106 0x5a40a046d78c9e 0x1c9207fc10101fe))) (q (q (w 0x252c385410188ee 0x543db41698fa6 0x1b8e316838c88ef 0x1bb614182850ce9) (w 0x7aa378c24d055d 0x169237ac8411d1a 0x8ac7468ba715ee 0x165c2858a928e03)) (q (w 0x147c753880e8b2f 0x1082384c52312ca 0xa4c33b84f50172 0x31041b94421851e) (w 0x29bc42544f599d2 0x1e6c78347218fae 0x26c135819b05ea 0xa2439ac0b916ea)))) (q (q (q (w 0x24c33347378e42 0x354a049c0b90132 0x9b405c895100a6 0x37416a8aeb0126) (w 0x310417e82f911f2 0x1dbc3d18ed7101a 0x13d439087370fe6 0x354c67b8e2c8127)) (q (w 0x37416a8aeb15ea 0x13d447c878d05fa 0x1dbc3f9825b1dae 0x2e4620880d0f46) (w 0x1c864f987a28133 0xbe46a982d50cdd 0x1c84130808f05fa 0x13d447c8283050a))) (q (q (w 0x20343d1876f0fe6 0x26ca16ac0b91882 0x12d4026814f003a 0x129c0c381830956) (w 0xebc31e47218172 0x1ab22bec57d0aba 0x1394275804d14d6 0x12ec2588933083a)) (q (w 0x24743b344b18172 0x13c20d0c19b0342 0x147c21f80cb1aa6 0x2cc225dc0b90a46) (w 0x1ab63318bb511ea 0x1f4c39bc6bf1009 0x7fc433473f8ffe 0x2a5c2ac47458c96))))) (q (q (q (q (w 0x26c1ad806702e2 0x13ec44040678106 0x199c26d84e50916 0x32c25583910732) (w 0x1d9c5df8f2901da 0x2e420788050fd6 0xe4605c89da82e3 0x42c2568ecd0e55)) (q (w 0x13ec1c884ab094a 0x1fac3b384ed09ee 0x277c3a480cb01da 0x165c52988028733) (w 0x2ae42e28c3d0b9e 0x1ecc1e88b231776 0x139c4cb84e5028a 0x444ef87490732))) (q (q (w 0x15042078663100a 0x514380417182e2 0xe664f9895b0106 0x2212098c3690261) (w 0x9622cbce8d1dba 0x398a12cc22f0c9e 0x1edc215833104be 0x16120b3c1670e9a)) (q (w 0x1e443a442b8dbe 0x2fec17b84aa80f3 0x23646d8826685ef 0x14f440345858172) (w 0x30e02180c28b8b 0x34226bc4d70ae1 0x11b41df80d30086 0x34626b845e8087)))) (q (q (q (w 0x14dc299850902c5 0xe440dc40d181a2 0x13b427b84fb0a72 0x3460c680d082c7) (w 0x23540dcc3551b2d 0x26c6ff445f8f6e 0x135e00a835b013a 0x12fc0c786271019)) (q (w 0x1dbc7c484a70e1e 0x47439780b90fe6 0x135c00a835b0206 0x5da27bc45f0596) (w 0x3c406180ef0756 0x189c4068a0f0e5e 0x13dc7c4870f031e 0x541ad87f30ede))) (q (q (w 0x117c0ad82cb09ae 0x1e8a0bbc80f0172 0x20321d5c177126e 0x14ec2a08a9f15fa) (w 0x14e42b88f2b12ea 0x4428a80bb0756 0xb740c6800b013a 0xcb216ec555101e)) (q (w 0xeac0bb87d7013a 0x1c3c558818d05ba 0x5dc3d1811905ba 0x154c55887d685bb) (w 0x46440783a5101a 0x1cbc38781770f46 0x28ac038432d85ba 0x5dc16e872f065a)))))))) (q (q (q (q (q (q (q (w 0xcb628a8b1a80e3 0x20321ccc64f0731 0x3cac1d289751e66 0x2ec29c880f0ae2) (w 0x5cc3eb86630022 0x1e8c00583ab1a76 0x1c416e872f02ee 0xe9646a818280e3)) (q (w 0x13ec1d5c3d509c9 0x201c04386671102 0x24ac1cc89f302a6 0x2e43f9876f01ae) (w 0x12cc1d28cf906b6 0x63c38784a7097a 0x5dc3d1811900e2 0x1c640782dd0e5e))) (q (q (w 0x1c43a689df101d 0x32c042845c80e3 0x13c43588d530d92 0x235a043c0b909de) (w 0x2e437741778172 0x117e05c866c85bb 0x19ca26bc0b90ce1 0x2e44ea44ef8172)) (q (w 0x142605c86b089ef 0x1ad21bfc0b906fd 0x2e444045338172 0x154e05c86b68a6f) (w 0x19aa333c0b90ccd 0x2e4536466b8172 0x19c605c8aec8cdb 0x71a339c0b90d2d)))) (q (q (q (w 0x2e44e041c78172 0x1ac605c8a3c8d2f 0x342a35ac0b9196d 0x2e467346b78172) (w 0x1cbe05c8d128ddf 0x354a3b2c0b919ed 0x2e4697477b8172 0x1e0605c8ca88eff)) (q (w 0x3c1a282c0b90a09 0x2e4261478d8172 0x1e5605c8efc8987 0xaca3cec0b91b49) (w 0x2e470142b38172 0x1ef605c8ee28f63 0x64a33dc0b90cf5 0x2e46ce41938172))) (q (q (w 0x1f2e05c8f888f83 0x16721e7c0b9079d 0x2e426d459d8172 0x164e05c859289b7) (w 0x160a3e8c0b913c1 0x2e415c45838172 0xd9605c83648573 0x8ca278c0b909e1)) (q (w 0xbc21740b98172 0x193c3804233806e 0x1c0628a8f82885f 0x4c20bac00b02e9) (w 0x42c75841318376 0x61472d83748fbf 0xdcc14a8e2a8fdb 0xafc17f47f186ea))))) (q (q (q (q (w 0x1fec3ce880a8feb 0x4741ec47f98eee 0xfdc43c43d9967e 0x8fc36c47fd8f62) (w 0xdcc1bb843f05be 0x19066b186410c86 0x31bc2d7823d0ce5 0x78477f423d87ae)) (q (w 0xf445e48c0a9027 0x1504046841706b6 0x2361cb8557088e 0x19b41bf86eb02ad) (w 0x148c3de84b5095e 0x1eec20b83d31ac6 0x111c3bb87fb011a 0x2361cb84ab072e))) (q (q (w 0x34b20abca6b0f79 0xddc1bfc35b0502 0x34a0edc1db1096 0x9ac14089070322) (w 0xc240e1885f0136 0x44424811f06b6 0x4ac0b043d3813a 0xac465183d303b6)) (q (w 0x3aa413f412b935e 0x20bc399835b06aa 0x24ac4e88103023e 0x2740aa81e51946) (w 0x4b40ee41db8256 0x346438f412d8a2a 0x1ee4096835b11ce 0x79404e81db0f76)))) (q (q (q (w 0xd54071412b8256 0x4b60aa843c81c7 0x288406041db8a2a 0x77c13e8b130502) (w 0x328c28a81db06b6 0xc7c337412b8256 0x2b9c1ba837706c2 0x76c575837e83b7)) (q (w 0x4c57380cb0cce 0x1eec3d587b901da 0x145409587af0eb2 0x6560ca812b9946) (w 0x7761438e590dfd 0x1c7a1bfce590711 0xdfc1e9c7ab11ce 0x6561ad8515032a))) (q (q (w 0x22541ba437f908e 0x26bc29282e300b6 0x223c6068ef30a5a 0x2202dc12b000e) (w 0x2f4c140805b1d66 0xcc6518005174a 0x139202dc37f032a 0x278a095c39109f6)) (q (w 0x32c30c87730d7e 0x65630b861d01da 0x7043098eb70c31 0x13bc26b86d50d3a) (w 0x1afc07680cb0e2e 0x4c17781c191ce 0x366c2ab805b064a 0x1a321bfc5151a32)))))) (q (q (q (q (q (w 0x1c8c50787d91e06 0x4468c837f013a 0x2caa1bfc05b0a2a 0x79459f8ee10c3e) (w 0x79602d837f06b6 0x2dd40a289c313fd 0xdfe12d86630306 0x89c3468b751ed9)) (q (w 0x47c1bf85410d4a 0x79402d80050206 0xe46184837f8a2a 0x33227dc05b0a9e) (w 0xd245b8815f031e 0x3a0c126824f04d6 0x198c00380050502 0x145412d805b0022))) (q (q (w 0x327c1298e7e819b 0x8245b8815f819e 0x1c002826704d6 0x145402d80110cc6) (w 0x3dc412b8e7284a7 0x445b880cf01a6 0x140af40cf8a2a 0x16c0088663000e)) (q (w 0x3e3407f813e81a7 0x51460383830796 0x183c70085750b46 0x82406989090c1a) (w 0x33412980cf04da 0xe440e1885f005e 0x16c00880070e7e 0x14540f2837f04b6)))) (q (q (q (w 0x38bc27d81b50376 0x16c28a800509f6 0x308a067c1e50a82 0xc24002885f005e) (w 0x3a0c125860d1daa 0xdfc12d80110412 0x1504067868d1c5e 0x1428a805b03ca)) (q (w 0x301c76f856081ff 0x34c484860f0aea 0x217c01780cd04a6 0x1cfc07f83910386) (w 0x1504067868d1c5e 0x1454008800504b6 0x9fa017c1e500b6 0xd6c0ef821f1946))) (q (q (w 0x3c5a066c05b005e 0x2740028eed0206 0x145439f802f06b6 0x2c4a067c05b03ca) (w 0x21c41a340a38146 0x1694297888f0616 0x77c331827d053e 0x16c06680cf1946)) (q (w 0xd6c504802f06b6 0x145402d81e5005e 0x42c379402f800a 0x1ecc6668eec80b7) (w 0xe2455280cd8f56 0xb60168846819f 0x1ddc0c1831d0b39 0x28841a887330ff6))))) (q (q (q (q (w 0xd8433881ac81a7 0x1eec0c1831d01ff 0x34c3d787590e3e 0x4c1ba837705b2) (w 0x47c081827d0502 0x77c0168841108e 0x34e5be8166805b 0x256a0afc77b0cdd)) (q (w 0x13c4c2416791aa 0x94e333866e83cb 0x3bb212bc2b90409 0x12bc499427f8206) (w 0x28e407686f9096a 0x3cd43d142b9872e 0x162c6ae868286ff 0x91412683488723))) (q (q (w 0x1dec27842458cc6 0x1ddc3fd80cb1a2a 0x1b6431f434989e6 0x13ee0a285ee8797) (w 0x1482292c31305f9 0x14b621c841907da 0x61c41380970fa1 0x2ae43dc454f8196)) (q (w 0x1e322d1c14502aa 0xe6c20e46838512 0x21c273441d812e 0x13c2043c183030a) (w 0x106400e83af0cce 0x32c0a784e3082e 0x12ec2608536882f 0x21a346c0cb0ef6)))) (q (q (q (w 0x21e21c843f088a 0x18d446784fd083d 0x1a9633586ba883f 0x103202bc0570ea1) (w 0xd6a206c4270846 0x19d42a94423814e 0x1b56150835a884f 0x1bae0db8abb1cf9)) (q (w 0x1a32379c02b0189 0x24c240ac8271df6 0x53c0c1482591d6 0x6c00e8bfa905f) (w 0x14c02a85b48037 0x20ee3388af49073 0x19b241ec1f31cd5 0x1c92336c1110946))) (q (q (w 0x6c1ee483f9baa 0x103c27781810e42 0x1c5c28b814f09ee 0x14dc36080550e4a) (w 0x1c9c4c783eb0f7a 0x139c49884b5095e 0xfae41f872509e6 0x33c2013c0271d31)) (q (w 0x1b0633182e9183e 0x32e42b787190bdd 0xb1436086488adf 0x87c1ad469b8d36) (w 0x12e625c83ea8d83 0x24aa38cc8bd07d5 0x1a6c0138cc309f6 0x1c643d68517006a))))))) (q (q (q (q (q (q (w 0x12e41f58c05095a 0x17bc73a855889f7 0x4040a288a711e6 0x1c6470387ad0562) (w 0x43460284ad0cc6 0x12e41f584fb0f32 0x12ac2ad85248203 0x1e644c0810d09ba)) (q (w 0x1c643d686130e8a 0x192430d84b907d6 0x4062568c050202 0x2dd40a280831bdd) (w 0x4363318183030e 0xfae1c480e317f9 0xfac5ff82651aed 0x153c70b43eb97fa))) (q (q (w 0x1f643b985a3029e 0x12fc495810b1022 0x40417782d10a2a 0x153c08b87d08973) (w 0x3b406584dd8c2e 0x1cc439987230c3a 0x145417784b90e2e 0xfac192810105a2)) (q (w 0x333c1328b9c8973 0x12e45ff8ccf030e 0x51403388a48973 0x42c49587d9030e) (w 0x2b9c26e4067897e 0x1c8c30e80ed0196 0x19c38b87310e66 0xc9425c851505de)))) (q (q (q (w 0x1392033c10107d6 0x10540c783eb82c6 0x1dcc76288a501da 0x29ca25cc8110fb2) (w 0x19c457e8eed0d7e 0x12fc38b87330e46 0x12ac026801d0972 0x2ffc66781870306)) (q (w 0x1454008878b00ce 0xd8432e40678202 0x199c29b866f0bba 0x78406781a1063a) (w 0x1474026809706b6 0x1e2c49581871c7e 0x48434d80d70712 0x186c45b83070206))) (q (q (w 0x6ec1688ef30c92 0x19c28a84ad036e 0x12cc25e8101005e 0x19846ee8df4819f) (w 0x1afc37f87b5152e 0x61c0458083104e 0x147428a8e3f06b6 0xe2428a892b0216)) (q (w 0x1ca090c0cf0202 0x9c2f7410d821a 0x42c0a2810d197e 0x1d1401785151256) (w 0x19c25680cf0242 0x9c2b740cf8202 0x38c38f87450d36 0x33c39989df0e2a))))) (q (q (q (q (w 0x19c08084ad005e 0x1d64499812a819f 0x13466380ed0956 0x2040c380971256) (w 0x14544958cc90a3a 0x40466783890f16 0x48606784b3097a 0x4ae3318abf0c91)) (q (w 0x43418ece1b06b5 0x1f6c3d38c450212 0x1ffa084c38f0a2a 0x1afc1ad87df1c36) (w 0xe3c473810d1dda 0xac42f7410d8956 0x2745498e07197e 0x14542558109021a))) (q (q (w 0x48449581450256 0x33c6678067095a 0x10bc39640678202 0x1c7c041814506b6) (w 0x61c0c18b750d7e 0x1ccc391871d109a 0x14540678ccf00ce 0x91430640678202)) (q (w 0x4060338a0c819f 0xd6a084c3511a35 0x10bc1ad410d8802 0x204435f87d88243) (w 0x259439942459012 0xe2608080670e4a 0x28e418382b10329 0x45c080873300ce)))) (q (q (q (w 0x1c8c2538103199e 0x40403383890a2a 0x2e605c84a4832b 0x5ba200c8390309) (w 0x16920b7c86703aa 0x7565e484291d1a 0x102a259c01d0cf5 0x13c21e4c58b0792)) (q (w 0x12941d68ac30d5e 0xd6a25cc51f0a46 0x334c33344bd9032 0x9c43b44bf89e2) (w 0x38c0e0871f06b6 0x333c08c8117005e 0x1ccc0ca84a70206 0x14543918a390e56))) (q (q (w 0x9e080838900ce 0x2264033c8b90401 0x40601381870106 0x3a6c44c8d1900cd) (w 0x7840c388270106 0x2cfa033c0270076 0xec03381958206 0x67c7904067804e)) (q (w 0x10bc35d853f0cd6 0x3a6c1d7801d073e 0x20bc041804d028a 0x27cc4ad884d0956) (w 0xec033887b0232 0x145c2078557004e 0x224468c83d880cf 0x78401381870106)))))) (q (q (q (q (q (w 0x27cc43e807c8383 0xec0ca81c080fb 0x1f43cc4195804e 0x9c59f803a80fb) (w 0x1e2c25c807c8713 0x103c25381030712 0x19e03385570a2e 0xabc171805d1991)) (q (w 0x2d9c0d382211a62 0x2cdc4578eb31822 0x219c0ca8103023a 0x346459f8cb117aa) (w 0x19c013803b03c2 0x4ac5d385a480bb 0x14dc342889a8257 0x19242ba861b0df6))) (q (q (w 0x6563c58e0b0c96 0x186c32d851b0bf5 0x192c32485d10aea 0x12bc25681951c16) (w 0x6560c188d5096a 0x652095c6630255 0x20c0958833148e 0xec0c18187028a)) (q (w 0x19c25689810aae 0x2c340c24195804e 0x3dba1c4ca3f09d6 0x5140c08c2505c2) (w 0x45c08885a70712 0xeaa170c1190eaa 0x13bc33387bd09e2 0x12d417087a119a6)))) (q (q (q (w 0x44408b87550f32 0x103c3c581950232 0xec25689810a2e 0x65602e8067004e) (w 0x291c11242e1894e 0x19c17081190462 0x1e62033c19500ba 0x1e2c25381190972)) (q (w 0x1740ca8067081e 0xdbc012405d8aae 0x380419d402591ca 0x3a6c5bb879280cf) (w 0x8966578728832b 0x2e2a170c0251441 0x1654371433b9b4e 0x137c5c586390c92))) (q (q (w 0x1c2a1d5c027190e 0x27ca1ecc79f1b8a 0x1fac3cf8f290ffa 0x943d8442f8342) (w 0x3a6c20440258232 0x3c447598c6a8813 0x1ddc05c44dd804e 0xcea27dc4b712ca)) (q (w 0x1de219dc0271e22 0x3acc0138873125a 0xcea28dc0271092 0x3acc661433b8f52) (w 0xf8c28d833b1e22 0x1742a08bd90a2e 0xcee33180270076 0x5b228dc84d10f5))))) (q (q (q (q (w 0xcec0ca851b02aa 0x1e9c15e8e1482db 0x3c440ea455b8f52 0x2f6428b83e30676) (w 0x9c01d805d0a82 0x156c1d5433b8cc6 0x2f6428b8a1502da 0x9c01d805d0a82)) (q (w 0xcec726833b0cc6 0x4fc1cc823082db 0x3da430f802901ee 0x75421486f51082) (w 0xcec0b6822b1792 0x9c01d851717b2 0x5b602e85410cc6 0x88e33182230449))) (q (q (w 0x3acc77784290b49 0xf8c0138f1103aa 0x1d541c441d58cc6 0x129c08c8111022e) (w 0x169c0ca851b02aa 0x5b411181d5081e 0xec02e85410a2e 0x13c46474225804e)) (q (w 0x54c19dc6670cf6 0x20bc0c383af073a 0x46425584a70306 0x1ecc3d787590f26) (w 0x9c01d825b0f6e 0x88c0ea855a8757 0x1742a0851702da 0x103c1d580270076)))) (q (q (q (w 0x145c0b6822303aa 0x9c01d805d0a82 0x88c0ea8e4d044a 0x1742a0851702da) (w 0x5b421680270076 0x1742a080270076 0xc1c1588d9482db 0x199a0eac4b71012)) (q (w 0x3bca111c111022e 0x1582112c64b1ae6 0x10a61cb8b731282 0x158404185751685) (w 0x156e14d83970852 0x4442b0c11709dd 0x12e43908a3f0f7a 0x139c27988048adf))) (q (q (w 0x20a22d1c7b302aa 0x75625b81d50206 0x301c140863706ed 0x30cc2018c1b0c2e) (w 0xc1c18482b10386 0x75428f84a70206 0x9c01d8eb30b46 0xc022eec16d00ba)) (q (w 0xec00685a5001e 0x306c4cb400d804e 0x28bc29e8f770bdf 0x15d46038c1a8c3f) (w 0xc2463081c30c6f 0x187c253851f0206 0x168c424800d0bba 0x5b4013803b1d66))))))))) (q (q (q (q (q (q (q (q (w 0x334c2b745a380ba 0x1d9c3ff87b302aa 0x5b402e87eb0bbb 0x202231cc517081e) (w 0x183c2ba8c071bc6 0x2c1c04184251a42 0x4945f1824b0386 0x174013803b0536)) (q (w 0xac46c7466182da 0x1a1601387b51b2a 0x17bc29e897f180d 0x6ec60881c30d0a) (w 0xa6c0bd816d0cc2 0x9c01d85170b46 0xd543f4417b8c72 0x168e3d688331b2e))) (q (q (w 0x6944a4417b82f6 0x954212860c834b 0xa6c10f8b9504f6 0x1b4411480ea84f7) (w 0x5bc5f081a48bdf 0x12dc2f78a930c92 0x168408e8663095a 0x168408184a7004e)) (q (w 0x9c01d85170de6 0xec331851704f6 0x47c080416f804e 0x406013803b0206) (w 0x2ad418186870ec5 0x9c01d81010b42 0x1f4406e882e834b 0x3654669861305ae)))) (q (q (q (w 0x6940e18bfb073a 0x1d843f187e11146 0xbbc0bd832502de 0x1eca0b7c16d00ba) (w 0xf0a0bdc7d3085e 0xa7c32240338066 0x9ee28d8194834b 0x2a6c5f2860712f1)) (q (w 0x9ec54981eb0c96 0x2c2c035816d095a 0x9c01d805d0152 0x7ae0b78517000a) (w 0x7ac29189a50949 0x140548b0b00d6 0x1740b780270076 0x2b0409f406b8a2e))) (q (q (w 0x114041830101e6 0x9c01d8b0b001a 0x7ae0b6823500ba 0x50409f80f7032d) (w 0x1e3c00480330052 0x2f7c54d82a103d6 0xec256827b1526 0x145c02e816f004e)) (q (w 0x260b6806b046a 0x2eb429e88fb062d 0x7aa014c16d032a 0x5bc5ef82a11536) (w 0x174013803b046a 0x464118403382da 0x2c2c04180290066 0x2f7c14084a71e52))))) (q (q (q (q (w 0x242918437034a 0x1ac11a805d02de 0xa6013803b02da 0xf9c1fe86370c11) (w 0xa43c781c30466 0x147c2918f29086e 0x145c0358009094e 0x5b402e80270076)) (q (w 0x301c3ea400982de 0x2dcc67d40298ab6 0xa40e1827d0106 0x10dc305857502f6) (w 0xa6c7bc824b0c1a 0x9c01d8009036a 0xa60b7805d02da 0x119c2d48c571e51))) (q (q (w 0x148401484251836 0x182c3068575086e 0x6d414d8f790496 0x174013803b0012) (w 0x23ea004c16f02da 0xa63d687991146 0x5bc0b6805d0012 0x514041812a8013)) (q (w 0xab2019c183030e 0x3ca4390406b8536 0xf5429b412b8ece 0x6c417866711c2) (w 0x4644f98cd30412 0x21ec07588090ee6 0xb443e8413f8f16 0x1e8457d8d9519a6)))) (q (q (q (w 0x46408881170eaa 0xec09f8a930066 0x5062568325004e 0x5ee25b84af096a) (w 0x4443aa84bf0f41 0x12941ca839d16ee 0x5ec0cac4a70a3e 0x145c207878b0256)) (q (w 0x5bc013803b00d6 0x5ee0b6805d0012 0x18d41d7848d0281 0x1f45bb861305ee) (w 0x1e6445185171b2a 0x5b40bd87e30fc2 0x5bc013803b00d6 0x1f62004c05d0012))) (q (q (w 0x20020a0c4b71dda 0x26f20b7c7d31546 0x1114251866d02ae 0x5043ec87730fee) (w 0x7520a0c4b71d7e 0x103c3c585dd0c3e 0x55e28b816d00ba 0x313c20181651835)) (q (w 0xac417281c31726 0x147c08183070612 0x1bcc0068157094e 0x1774013803b1d66) (w 0x2428b840f0f16 0x2e2006c05d02da 0x1dbc05c417b8ed6 0x20d46778164834b)))))) (q (q (q (q (q (w 0xdac29981a5066a 0xfc40bd853d0696 0x5ee3c5851f0a46 0x6966278cbd060d) (w 0x147c081817b1b86 0x3411b8157094e 0x103c013803b0bba 0x5b400485170f16)) (q (w 0x1d14019400d80ba 0x129c25684b70bde 0x1bcc2d08103023a 0x219a0abc0270076) (w 0x6ec25b80eb0b0e 0x69407541d5843e 0x129c08184b902f6 0x55c11b821f03aa))) (q (q (w 0x145c207878b001a 0x17400480270076 0x289c6ca400d82da 0xc2a0abc7ad104e) (w 0x2e2441041018202 0x186c08081c31d02 0x55c6ca86130562 0x1f8c3f087e51146)) (q (w 0x5b402e8009001a 0x4061bf8b92801b 0x55e3d0884d0f69 0x13c466987550445) (w 0xeac47d8997104e 0x55c095853d0f16 0x240068517081e 0x4046f3805d02da)))) (q (q (q (w 0x340b6805d0012 0x340b6805d0052 0xcc04188dc8013 0x28ba014c11913e6) (w 0xec09f80291786 0x12bc25a84ad004e 0x103c0958009096e 0x174006851702da)) (q (w 0x103c3c5812b032a 0x340b6805d0a2e 0x1f449b802880bb 0x34004805d0f32) (w 0x11da004c0270076 0x40c0e0400d9ebe 0xbc0f08ba10e36 0x2cb2014c0090a2a))) (q (q (w 0x34845ba810303ba 0x179c067403b96e2 0x2dd40a281030aa2 0x4401d805d92a2) (w 0x2428a802906b6 0xa41ad851507ca 0x21d201dc0090f16 0x40c07b80c3188e)) (q (w 0x2dd402e81451996 0x1a40c8835b12a2 0x9c53e80111556 0x1eac1b38a8a80bb) (w 0x3b2c3ed875f1cb2 0x29f4034892d00ba 0x44013803b1556 0xa41ad802f0a2a))))) (q (q (q (q (w 0x24243c6403b8012 0x1b34117854280bb 0x51471c807111aa 0x26c0818a6906fa) (w 0xbc331895116ea 0xec04e802906b6 0x8b426e40298012 0xf4411284b10b9a)) (q (w 0x3bb437c84ad022e 0x28443318bd91472 0x2b7a01dc073072e 0x2ed409c852f11ea) (w 0xea03ec5150cc6 0x3acc3c581710342 0x15043318bd900fa 0x1f6a01dc0090052))) (q (q (w 0xec3d5851d0372 0x14543318bd900fa 0xee01485410012 0x185c1d9848d1265) (w 0x338c08b8b731472 0x36c18382b10342 0x25445ba809b0206 0xa4004878b02e2)) (q (w 0x35203ec03b06b6 0x3b4455c8df5054a 0x396438187ab1556 0x3b2c3ed87cb031a) (w 0xec1ad807d0eba 0xbc28a8011004e 0x1ca01dc0090f16 0x110c1168eb31e22)))) (q (q (q (w 0x14540138247085a 0xdf446a4073813a 0x1f412c8e9880fb 0x26c5ba8103060e) (w 0x274039835b12a2 0xbc01485410076 0x38042a840298012 0x1ce26b8af48077)) (q (w 0x21fc705811715ce 0x674029860d0076 0x9ac13681030502 0x26c5ba814501b6) (w 0x14e201dc35b12a2 0x15c40c6863d095a 0x9c7658ed90fb2 0x1e2c01d85150022))) (q (q (w 0x70c0f089830aea 0x445d0858d0816 0x14fc004802f0a2a 0x302c37c403b8052) (w 0x1afc07187b480fb 0x145439f839700fa 0x156a067c0090052 0x168410f829b1a96)) (q (w 0x1cfc7768103019e 0x2401d80290a2a 0x186c6998ed881ab 0x9c3ea853d0c26) (w 0x271421440e38a2a 0x2dd40818b2d0502 0x38c06a835b0136 0x2428a803b0e7e))))))) (q (q (q (q (q (q (w 0x3dc4135403b8052 0x70c0f0835b0136 0x14fc01785151742 0x2401d809d0052) (w 0x2404e80cf01ab 0xa6451240cf8076 0x277c386874b00ce 0x27405d802f10d2)) (q (w 0xbc13f85a0805f 0xe5c03e80bb1dd6 0xec04e85150e7e 0x33c004802901aa) (w 0x19e04d8682805f 0x68405d802f06b6 0xec04e80d50f16 0x34da014c0090052))) (q (q (w 0xb8437f82a1154e 0x2ac46128e0b0106 0x9c0c181871992 0xa4004878b0022) (w 0x3094208402f84b6 0x2401781190102 0x2bf43d2402f8052 0xf2429d803b8f4e)) (q (w 0x1a401786ad0732 0x145433183bd00ca 0x1962d380090052 0x26c034c9f30101) (w 0x1941ad807d9c82 0x1eea032c0090052 0x1e9a067c7a7109a 0x1afc3d040d588d2)))) (q (q (q (w 0x38c35f88da81c7 0x91406a861d0c7e 0x15d400485150052 0x14fc2c6840b1306) (w 0x196004851500ca 0x741d7866b1c3d 0x54c0a784a70956 0x1e5c08c89f312b6)) (q (w 0x14542ab80650eba 0x3bb2032c0090052 0xba07bc7a70232 0xa400485150d5a) (w 0xbe2d380650a82 0x3bb407b811901c5 0x1f41ad802f0e7e 0x19400480290a2a))) (q (q (w 0xd3476c89b0805f 0x13b42b88f311536 0x12b41ce85390cce 0x53c253835f0956) (w 0x4644ad818d02a6 0x1d743cb8ecb0fb6 0x9c331802f0fa6 0x243c585150022)) (q (w 0x33a017c0650052 0x1cea032c7a70732 0x4e6040810193be 0x12ac0b1841509c9) (w 0x1aac0c6875901da 0x256c1cc80911996 0x19409c811913e6 0x1e2c00880270b4e))))) (q (q (q (q (w 0xbc04e807d06b6 0xca032c0090052 0x46412284d917e6 0x9c3d380cf01aa) (w 0x27403e835b0a2a 0x14fc0048029005e 0x6341f5403380ca 0x3b4255874b082a)) (q (w 0x9c4e485810d7e 0x24408c878b0022 0x27403280e313e6 0x46014802f0012) (w 0x202c07b80330e6d 0x27401480650022 0x1cea004c009005e 0x114c42a40118102))) (q (q (w 0x1e643c98c250ade 0x1c84419402798b6 0x316c013811912b6 0x39b437e40278f16) (w 0xbe14d860c8053 0xce4de8dfd0fb1 0x196290841309d1 0x36d441981550811)) (q (w 0x1e4c68a868c80fb 0x27677d87af0f72 0xddc68a83610795 0x1ee4723861d15ce) (w 0x309470587591152 0x1e9a06ac83302aa 0x19420184f30692 0x1fa2032c1850306)))) (q (q (q (w 0x1eb43f387991aa2 0x17c42ab80d500ca 0x13042a9406580fa 0x13cc4b28a4113ae) (w 0x34543c682851a42 0x20cc3d787b91df6 0x26c722895110aa 0x1eb2032c06506b6)) (q (w 0x133436c409d813a 0xddc497863f06c2 0x1d6438f816106e6 0x3aba06ac7b90c3a) (w 0x2b9c06a84d1112a 0x17c42ab87b90f76 0x3d1a07bc00900ca 0xdcc15b81f30f36))) (q (q (w 0x34f41ba8d471ae2 0x464040413f912a 0x169c07187a682af 0x55c44a813f1a8e) (w 0x2440aa8951104e 0x40c1ad8b3f10aa 0x3dc0aa882712a2 0x63c2cf406580ca)) (q (w 0x316c4a940f788fa 0x254273811109d6 0x5544138855011e 0x15bc5a38430827f) (w 0x1e2c2758c5b07a2 0x2154041808f0112 0x55e00481550aae 0xd6a0b1c557004d)))))) (q (q (q (q (q (w 0x19428e8db5087a 0x130412186b082db 0x75c6bd83b307e6 0x1eb430e898f12ca) (w 0xd6c0ab87b90f76 0x5b403285f100fa 0x2b9c06a41718b4e 0x55470580d10f72)) (q (w 0x17c42ab8db51996 0x16f438f40d58012 0x1ee43e58a0f0dfe 0x316c06a835b027e) (w 0x1942d381710f16 0x13ec3d640d582da 0xd6c0ab87af0f72 0x222c0b6806500fa))) (q (q (w 0x1f60b680d50ca2 0x1f643cb8d510fb5 0x24bc3dd40d58f56 0x2ff20b6c7b91152) (w 0x2ddc426873d01a2 0x9c067813913be 0x1942ab807d01aa 0x33cc1ad40658012)) (q (w 0x2044067ce5900fb 0xd6c20b8db481ab 0x111455183f90a42 0x1eac3dc87ad0f6e) (w 0xd6a0b8c7af0eb2 0xf742df417b9b6a 0x686047856e832b 0x1f20d2c95102f5)))) (q (q (q (w 0x1f60328171025a 0xbec4c782b50841 0x111447c809d06e6 0x22a43d687b70982) (w 0x80c3d587b90f26 0x57a04ec7af0eb2 0xd441a7804f0526 0xccc3d88855104e)) (q (w 0x2034096c2bd065e 0x5543fb87730f4a 0x205426384ba82e3 0x1e8c3b787f3074a) (w 0x358a0dcc06502e2 0x1940b881b9088a 0x1f6420d87968373 0x1f404e81b90fae))) (q (q (w 0xa4c15941b980ca 0x215447c80910383 0x22240c18351022a 0x1d843ee87e70fca) (w 0x5540dc87cd0f32 0x1f603e8065013a 0x106400b83bb09b5 0x112405b8ab11246)) (q (w 0x5e0a7808b052a 0xd6c30a853b1d81 0x53c1778b750a9e 0x297443b409d834a) (w 0x604341835b1d82 0x1874573809d0206 0x1ee43db81a50f76 0x1943d787590f56))))) (q (q (q (q (w 0x2de0aa81a4813b 0x27405b80cf0fb5 0x2de16e81ac813b 0x5b430e835d0082) (w 0xdcc14782930f76 0x1e4c45487b711f2 0x5b63d787590f72 0x2740b3c1670f45)) (q (w 0x70447c41b980ca 0xd543d387770ff6 0x107c3d341c186a2 0x25c0e088890102) (w 0x5c40dc88550122 0x1f404e816d02aa 0x256c3cb407d80ca 0x2740b6815500fa))) (q (q (w 0x115c42c407d80ca 0x155c390409d852a 0x215a0b6c759081e 0x5b408181810d06) (w 0xd6a0b6c7590f5e 0x36d40c281718342 0x1ebc207855702da 0x5b63db87ad0eb2)) (q (w 0x7845ea83e11821 0x1bfc3e581a186b6 0x22420dcc7590f5e 0x3b04053853f0b82) (w 0x10c44a41c197ee 0x212c04181610322 0x6e40e0835b0d06 0x1edc3ac87af0992)))) (q (q (q (w 0x5b603e806502da 0x155c42a8db502e1 0x1fcc0b8c155081e 0x84c0cf8d1a8383) (w 0xc6c1a8878b1cc2 0x212c6748289027e 0x103c2ab8db506b6 0x199209fc15505de)) (q (w 0x63c19641d58012 0x33e067880e83bb 0x5b4067813f01a9 0x59a067c06500fa) (w 0x58a032c0cf00ca 0x33c03e80d5881e 0x1ee442687a4827f 0x332c27681dc82c7))) (q (q (w 0x2fdc1e8895b09ca 0x10141ad88310dfe 0x1940b187931152 0x58e03e80cf027e) (w 0x1fc41a9884d0021 0x21540418a6482db 0x5b4236800902aa 0x33c03e806502c6)) (q (w 0x152c2fe4065827e 0x84c68d407d8a92 0x10e42808520819f 0x58e5b887ec827f) (w 0x1a4a0b6ca211bad 0xd6a0eec21b09ae 0x74c70641eb9d82 0x24404b82b28407)))))))) (q (q (q (q (q (q (w 0x1ec40c3828f0526 0x37f4019880c8437 0x15242a589588067 0x154c26087c0843f) (w 0x18f209fc13f1a2a 0x802111c345076a 0x1dba112c1e1058e 0xd6a0cdc19b1d92)) (q (w 0x8be0418c130c62 0x1d643db8d390d05 0x35a43ed42338f5e 0xb4c06e879c846b) (w 0x356c4a6879b0eaa 0x296c0f981470296 0x52e44a837306ea 0xd6a123cea5040d))) (q (q (w 0x2634477808304ee 0x92e15e815510aa 0xd6a12cc0090715 0xfb458642779a9a) (w 0x642738a1f0222 0x33a13ec82704f7 0x33e3ff87eb0ece 0x197213fc8e306b5)) (q (w 0x23438942998096 0x2405887850146 0x197418f8b1c811b 0x2a945108ae70cbe) (w 0x1f9c3f4861d06aa 0x1ee214dc7ad0ec2 0x131c282429f90a2 0x13cc4c789650982)))) (q (q (q (w 0x169c3d787bb0c3a 0xab63fd84fa854b 0xa6c14f82a51af2 0x18fa14dc5f10b4e) (w 0x20d426084c7079e 0x1eec3d985770c3a 0x1ebc3ac87b90f6e 0xa961568810853f)) (q (w 0xa946bc80a11019 0xa7e14d8065053e 0xa4c245831b0d69 0x1dd451088cf06e6) (w 0x187441a857706aa 0x1f9c3f087e50fd2 0xa6c14f87ad0ec2 0x3ddc57e429b80ca))) (q (q (w 0xa963dc87bb053f 0x201412c808d0fb5 0x1b8414185e2811b 0x254404d877f0fda) (w 0x1f6c237896e84b3 0x1c4c1f783d104b2 0x389c3e58bf10b6a 0x2c4009808d06b6)) (q (w 0x14f43bb87fb0be2 0x23600488051016 0x2d1414081c30495 0x2343d3816d062a) (w 0xa6c15288111016 0x71c2c2408d80ca 0x35f40a8814d056e 0x1fdc1ad887f1b5e))))) (q (q (q (q (w 0xa920b6c8090ee6 0x92e032829b10a2 0x140418d831f0531 0xd545108a4106e6) (w 0x4945f242598ed6 0x94a092c0090f0a 0x35f40a8814d033e 0x964092835b1b5e)) (q (w 0x19742e7854b0482 0xdcc140831b063e 0x17c405880131442 0x109a092c00906aa) (w 0x1e7c3cd87550afa 0xc6c18f83591786 0x96428084ff062a 0x18741aa8a4106e6))) (q (q (w 0x234125861d024a 0x19414d82a50be2 0xf408f8038811b 0xc843ed8733014a) (w 0x2c40df86431546 0xe60048c531022 0x1e9c01ec315091d 0x1c4c0e1838f0072)) (q (w 0x314c04e816512ce 0x2044405880f0a7a 0x255c3974039900a 0x203448587470ba2) (w 0x1fdc3b988031012 0x201c3b58592813b 0x2ec429e857c814b 0x9040528f4b1002)))) (q (q (q (w 0x290432e850109fe 0x7cc04e861d15ce 0xe41aa8a21154a 0xa6c03282a5011a) (w 0x1f9c57e87e88073 0xa6c01c808d9146 0x367c2d8403980ca 0x19d43738619064e)) (q (w 0x16c204ec34f06a2 0x301a052c20f0482 0xddc04e81f703de 0x135a04ec53d06e6) (w 0x6142da801900a2 0xb0419483270306 0xd3c1a881ad0c32 0x1d24268872a823f))) (q (q (w 0x1b1426b41258012 0x160c08381050b3a 0x4160d6866f052e 0x41e38984ad02e5) (w 0x242bf82910c86 0x1f2c07b871282a3 0xddc1408151020a 0xd4426887330642)) (q (w 0x1eec2f88895069e 0x3de00487770ff6 0x3d1412f804f1e8d 0x1ccc26887511d72) (w 0xdd418d8321063e 0x1fec3dd80f706e6 0x1942d388050012 0x8120a8c0391022)))))) (q (q (q (q (w 0x15d42e78c0704ba 0x7be1408d8d1426 0x1fe2107c00913c9 0x1d440a38d5b0582) (w 0xc8418f873309a2 0x201407b83730636 0xe403281510f76 0x178207bc0091022)) (q (w 0xdbc5f386010486 0x5462bb831b063e 0x7967a281e51cc5 0x13c00c82c103b9) (w 0x356c0ce825f0472 0x92e7a2894d1cc6 0x5446df8831020d 0x1ddc3fd8805112a))) (q (q (w 0x41e00485a7101e 0x1ccc389855500ad 0xdd419082950496 0xe42d3810706e6) (w 0x203c3dd80651022 0x116a083c00901ee 0xeb40e889510516 0x1b2c345877f0ba6)) (q (w 0x19f43378be70c02 0xc5418f836f0cea 0x202c40787770ff6 0x1eec1a8834f0046) (w 0xaec2e985fa83a3 0x12341d7855284b3 0xddc6df8c8914b2 0x1fec3dd834f03a2)))) (w 0x14f44b381650eee 0x74640788051016 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,74961887318280648151580769),(4,223),(6,8855261410329325600847),(7,98967590600851),(8,123707272380444),(10,1080966727188471920),(11,309519165739335376431443304465),(13,58830784421895),(18,32040223924419224886689826),(19,1008908583327023182),(20,450653700241579530729233498160),(21,113812004331655),(22,129204898619527),(23,1085497266528444589),(24,1085496714558021798),(25,1117024662808436828),(26,136903090692231),(28,16644833466),(29,136351656460342),(30,1117015861011218487),(31,999920627204333703),(32,68727262289997),(33,68009715026031669142495374),(35,138004615774379),(37,277331515939561726011110653986),(43,136355549249564),(44,71333560143779537324466315),(45,83572547575824),(46,8855085728705661911054),(48,8191286714466965872779),(49,128653330300942),(50,16644890810),(51,508961738776240162),(52,123707273224206),(53,8892366574258851537069),(54,8191291231262745960587),(56,131956496031856),(57,247603725700723652258024210438),(58,123155503644695),(59,9187564045425740325081),(60,61964384938171274156474513),(61,119305132736616),(62,7584129072),(64,123707273224246),(67,30226724523551033238241306),(70,1117021365885206624),(73,9150666050928169631791),(76,9150666050926558445615),(78,307042983613790675306879057954),(79,79724190720046),(80,68727060832315),(81,1085463728604979335),(82,481939040158228525),(87,1085497268072366281),(88,8486502173637977514081),(89,1121528812259319953),(90,75264229273503114548084790),(91,299611715936415139537191501858),(92,54982091669538),(93,131957099724879),(95,9150666053128802877545),(96,113262181089404),(97,68007981018575742337949837),(98,8634008573885799587975),(101,647179),(102,1035941176476368954),(103,38884584083475230939862803614034944044),(104,1013431975841865881),(105,1080966175620202543),(106,1040454673117954230),(108,68726725247035),(113,1053942376752078902),(115,128656686366875),(116,6936818040514165268627),(117,9150517408498885935224),(118,647187),(123,136355616604284),(124,8523413688828289286199),(126,66498779238556251163148428),(127,309515235217572420619851751430),(128,100066028134454),(130,18611220328041829867013665184756809753),(131,136355213951100),(132,138851822291063284518041120235633787617314),(134,9150666051479267237934),(137,32439284318227),(143,32342455464892374880419874),(144,1058448727105191982),(145,12215058583),(146,8892366595144202551320),(147,113262180548663),(148,1080987068354265135),(149,1035927976699240526),(150,34155844108744825942327322),(151,8302030243050049241230),(152,1058448728984494237),(153,1008923428546789520),(154,16846266539),(155,58827831894033),(156,123707272962102),(158,783705507583279118),(159,15053106180627580592207),(160,74962256262181962558218329),(165,9150422830156656500795),(168,2515318406498379772378626652577826),(171,72846304036463582808334383),(172,32439284350987),(175,247604632505755320172889169930),(176,1116994972370288697),(177,927820692035338287),(178,544997684500291622),(179,131953879072880),(180,1035941173657387034),(181,1058442131310518414),(182,5030616993865470442614062817173548),(183,8855473096551423549528),(184,69823103859005064493883426),(185,1013431976445845649),(186,6899897523071393882256),(187,264949393471234821048244518918),(188,563008782595235866),(189,127005874307098),(191,119305132638264),(196,2434168959531839468935591106019362),(197,123157785804858),(201,279804675603033005058632851490),(202,12175328513094859251722),(204,4543804506497413293108400376414352),(205,131944549793827),(208,8855477589161370845230),(209,91819019944070),(210,127005874577434),(211,7637758287067730985106),(212,124804368777350),(213,13282196227155414196269),(214,14905419600110310195234),(215,74962256293718157952106630),(216,95117554827398),(217,99515601338502),(220,8855477589161370845242),(222,1080966169043075119),(223,136354475245657),(224,594281041960841543613143277602),(227,255045873156951779398740230154),(228,544992186337779753),(232,39881586526903368375217945191360593981),(233,10847144912192706764806),(234,250),(235,68727597793377),(237,14315236417679198126114),(238,262457192598933338477446643718),(242,262473513650940997178052902941),(243,1040455770481967273),(244,1035923583082487942),(245,74962256293718160636829742),(247,596755108650511742684962889775),(250,136904701649097),(253,75263934301256461866729616),(254,1044962122311278798),(256,100615112966278),(257,5963280979563838061115823297224710),(258,59380809392170),(259,8634112167667311427626),(263,1085491220019650705),(267,2434166482140530021330793972203554),(268,10994520702001000833034),(269,34155844108744825942327318),(270,10994736881380184383498),(271,62129185759311),(273,2765540150952557605689125569496014815574499382),(274,8523233532201562882182),(279,614091105974057025376055853071),(280,14564114486),(281,1080977172749303855),(282,927803650880266287),(286,264948790004498734957665009670),(290,136355147006072),(291,8634112167667311665194),(292,163354147403327258089220857231943164805154),(293,58278076096541),(297,247603725516224686323537100806),(299,307041472308798060104459272226),(300,508965588745076813),(306,136351656902713),(315,792727002435403815),(316,9150643509288452178040),(317,32039412177594243277316111),(318,3911061056835234775055),(319,8633913987295756763182),(331,2271877479334687806636249575604240),(335,8634112156673336352826),(340,8486434621845811880075),(341,66497856869814173953056908),(345,2028387053914156230609478617219078),(348,3800479692478520508422),(349,58830449418317),(353,11289668611578937106450),(358,100067639189650),(359,842268247806033966),(362,1117024661197946927),(365,1116995523670302840),(366,1824024376250146892),(378,30239791308823),(398,1121523314097201198),(401,8264983604474263158880),(413,153824247165798368896559177243570739429382),(421,6577430613),(427,32439150026778),(429,1425454),(434,309515236545922659105659748386),(440,68723436617776),(444,1777875),(445,262473514573395310948597170203),(450,1121528813467541680),(452,32040113239437437160275974),(454,14228750536),(456,136905372786864),(463,12027736546106405347334),(465,136349105930256),(467,123157516845110),(475,96768164479022),(479,1013423727491358865),(480,614091105900306089425726202024),(482,16711819465),(483,136354475475095),(486,2150187987980487541398178663563298),(489,927843788020727855),(492,1035927979517853775),(496,131953543487632),(497,9224430507025914781835),(500,75264155675692297979297873),(507,3288653839),(512,58830448869387),(513,136354475212893),(514,66528037232687),(515,213011),(517,1121528813870399694),(518,71334740857013389673750668),(523,247617327739696971799891034139),(526,56630151036935),(529,113809185431598),(533,15053047625036465766440),(534,1080993118353318063),(541,8120508433),(542,113262180294682),(544,10994750418568285085706),(551,75264487721589774805606545),(554,113259898847258),(556,123154966642704),(559,1787947744971800582),(561,100059517993007),(569,1126029114626883676),(572,102261091598363),(573,1121528812594897041),(575,6715177851611529822225),(576,72542412189929220768891024),(577,594278926894230729243063615630),(580,8302034751047790559389),(584,9150670554527729844392),(585,9150666051479267770566),(586,132506252378321),(588,1053921485226065969),(589,9187564043223227007144),(590,465519862336850895076083253388),(591,8191331766408306016398),(596,3691323409),(600,299611715936428660231006994438),(601,193140106259071069617402273802),(606,1121528812326428718),(609,15052993577442018426905),(612,127005874855996),(613,74962256289212361784475745),(615,136904298930380),(616,1085491220153868441),(619,1823976541990764550),(623,136903761952921),(631,1841990940500246534),(632,1747451637511462984),(634,1117024661197520943),(635,224852409696266),(636,8855495625551522644155),(641,8389402650),(644,1787984033285242952),(645,9187564045425740357849),(646,98968060395688),(647,15034196124),(648,62128917250065),(649,14832705692),(654,113262180548635),(658,30239120105494),(659,8892344075504718643412),(660,121510599155912),(661,810744701695393960),(662,53331616178190),(663,842273747646120104),(665,1824012830304206920),(667,1747451636638908488),(671,1917155),(672,1884387),(674,74962293209700666021634215),(681,1837523629186318408),(684,98967590625448),(688,1841990940835856394),(690,9187564045425673101465),(692,74961887160650264221007992),(695,30831298185879832955666442),(696,123709890822301),(702,544999333499256905),(704,15704121379),(708,15053083657681976754216),(710,1085496168560730313),(711,8892389088408227872910),(715,8670897558982810214547),(717,15033663562),(719,8892344075503913009312),(721,123157786058848),(722,810744151738220686),(729,6973711529761297465501),(731,98967926169768),(733,116562259992721),(734,1085491219147202705),(735,606227),(738,1080992560946405475),(740,4888645093211510583189242364878991),(741,9187491980682728808593),(751,13429734148749316948012),(757,98967590600871),(758,72844680538322124993282214),(761,8892371099300633370793),(763,136904768757964),(764,128656686366746),(770,9187564045425673248975),(784,1085468127255675049),(787,9187491980680044454033),(788,1085466478256726191),(789,9187564045425069121741),(791,16645005524),(793,16443408564),(797,9187564039927511089312),(800,299615343193583924726896984098),(809,8389435484),(810,72846082666534654858330288),(819,1751918947952836614),(820,8486502186836680622214),(823,14315123789751604543522),(824,222653386547206),(825,17531121683048928624328710),(826,15089887040847405711394),(827,2515266397298923014271456770277404),(828,9187491980683266064544),(829,193132550029904561722414415878),(830,14499591230488700059682),(831,277331515939561726010775109666),(832,9150593966938469621810),(833,508961736628649998),(836,3186983),(839,3186987),(842,3350827),(843,299613227610234533879222730786),(844,3186995),(847,614091105900292574227858055366),(848,118479157797546218477649944),(849,113260167282749),(850,1472695771055865862),(851,9187320822454533054599),(852,1777686),(853,4612163454967430438958),(857,573495),(858,2535600817008984088943378785697826),(859,14942425704640249831496),(860,2150183024433192946639856491315210),(862,3318087),(864,102815948431406),(867,128657693171850),(871,810742502202245148),(872,1116972981198831736),(873,1121465032866734139),(874,132503030603822),(875,16846184635),(877,1053941280395296874),(881,1121531011081502901),(884,67103057766501668680491147),(885,4868226491764799005373677431783558),(886,15089887040847741313058),(887,16616587303057544092882480982233595910),(888,1080967826297389200),(896,1013427028039540881),(900,131951059804248),(912,459420493540507670),(922,100060860121135),(923,126451018678351),(924,8634076139426088837262),(931,1012672735236750122826550542370),(937,8855274878243026100282),(939,819735405792378934),(941,837749804301860922),(943,927821796849270862),(945,1008886590141939808),(946,1823983689890152463),(948,74962293200719307437859016),(950,74962293200719307437867208),(952,544999333566062641),(954,4612231017761558331496),(956,98967590600828),(957,1751930493898776586),(958,128108541304966),(960,170157800676606225126056659271741363052578),(961,1040455772629557383),(962,8191178623677325320289),(963,136904030486741),(964,1117021358502150223),(965,101),(966,450386354170511374),(968,12282380314),(970,170157800778008369019537714943777166180358),(974,2170465433734650055646644197867538),(980,8389402683),(984,3689704631551756992546),(990,1837523630058840140),(991,596754201993319784273983955086),(993,68724443275293),(994,563016481458970653),(995,684626311486234648),(996,1121520016569049241),(997,54978735783953),(1000,143617366974359995321851920390),(1014,32438814629902),(1018,30239120080915),(1033,9187564043223428407471),(1035,6980165667),(1037,6510215197),(1038,58830852251727),(1039,68727060520977),(1041,72544220182542367950495883),(1042,2535563673971511840674618200883227),(1043,483350),(1045,8670969627573977489550),(1046,8670969627573977735313),(1047,180243),(1048,7583760401),(1050,544999334170386520),(1051,126456320278555),(1052,58830448975883),(1053,30225064172451617707352070),(1054,31339235852329),(1057,463901001410535466),(1058,12027736552154121953286),(1061,7583760431),(1062,483383),(1063,1080949679992578107),(1065,12282380311),(1066,483342),(1067,127005875159086),(1069,8302034746099316695182),(1070,66524144877606),(1072,132506722082992),(1073,109962371203209),(1075,136901748514982),(1076,563012083009773647),(1077,1044962122311065775),(1078,136904768757913),(1085,1117015865104736310),(1086,1117015865104793657),(1090,113259563843727),(1092,32989308706842),(1093,16779059407),(1094,927841588460568591),(1096,1040432130981970062),(1098,12483526717),(1099,8389001245),(1102,128653330300989),(1104,614054529363309102598229131288),(1105,1053968771675086944),(1107,123155772080155),(1109,932347939015483531),(1112,1035930179346415643),(1116,102816619372691),(1118,483353),(1119,62128917250121),(1120,15033663581),(1123,936862531476611143),(1124,8892344075503846113422),(1125,8634076139426088599690),(1127,68727597662268),(1130,131953878499355),(1133,1117021357562339383),(1135,8389599282),(1136,58830784905258),(1139,5301985305),(1140,136349642858551),(1143,32439284351002),(1144,463924642386993199),(1146,1126029114626760843),(1147,1126029114626662539),(1148,8120623152),(1150,103915594293390),(1151,96218677321870),(1153,113257818792014),(1154,1085491220020134095),(1156,131951059410991),(1157,563012083009683516),(1159,563012083009585200),(1167,8486502192334641946826),(1168,1171515),(1170,1121523864390131863),(1171,819734300642893839),(1174,100617461899411),(1175,68727597629496),(1176,8389402698),(1181,563012083009732682),(1182,1121528813870252208),(1187,1085496168627806416),(1189,5301813265),(1192,5301985306),(1195,508966138433773641),(1197,450586),(1198,1085494518957400233),(1199,7600603552754032033842),(1200,1117015865105285174),(1201,100616656593031),(1202,8389402712),(1203,544997684231815238),(1204,14026547292),(1206,5906153527),(1211,8486502187386772472008),(1213,1035928531555958952),(1214,1067476821644869837),(1216,136904701575337),(1217,1044962122311254216),(1219,1040455772629491847),(1220,1121530463808970968),(1223,8389402704),(1224,96768433111086),(1228,75264524655623515695136942),(1234,932356183070220359),(1235,1777863),(1236,1121528814205984976),(1238,1121528813870399686),(1243,3959881757),(1246,62128917282895),(1247,7181402191),(1252,450589),(1255,1085496168627699916),(1259,15089999657227509891106),(1260,1080966174814773306),(1262,68726658031645),(1263,1024029),(1268,1450044),(1269,132506990542904),(1270,8855491120848356245583),(1271,1171482),(1272,67133315751735331529476441342675845154),(1273,450574),(1274,307042983687456028022492430370),(1275,2007138),(1276,16443449524),(1277,563013732679901276),(1278,68727262240860),(1279,1053968770466955314),(1280,72846414743959527092715696),(1281,9187564044322335940742),(1282,6510010393),(1285,1121523315976560841),(1288,573459),(1289,1085497266461343889),(1292,8389599261),(1296,8389091376),(1297,5906030617),(1300,7181295675),(1302,16712007860),(1303,16710910041),(1308,6912933967),(1309,237582),(1311,6510190618),(1313,563012083009585199),(1315,136905372786904),(1316,1269815),(1321,68727597793372),(1325,1116992773615460380),(1327,15772401851),(1335,1117005969499996217),(1336,1378133375638200343),(1339,58830449516621),(1344,127008761258150),(1347,9224214310052061986962),(1351,927825094242934862),(1355,824254950418817166),(1356,14563418204),(1357,136905372664009),(1360,8855491120852516995114),(1361,62128917250127),(1362,8389091384),(1366,247605539200129040543652315146),(1367,7785504871),(1368,5301780497),(1370,842273746773524627),(1371,1663068),(1376,1237006),(1379,999913480378474635),(1381,128106460143714),(1383,1085496168627699915),(1391,1058448728716075162),(1392,100066027610166),(1394,1116992771535577142),(1395,8389599285),(1396,8389361717),(1397,14315123789751940145186),(1401,3959857177),(1402,14905419600110645796898),(1403,1126002723327918234),(1404,3959816221),(1405,819754099772031030),(1406,8389599330),(1408,563013732679901244),(1409,1085463728873414798),(1410,1058449279075868826),(1412,8191286724913870004363),(1413,8486322025257252274310),(1415,896312544523829383),(1419,8855491120852517224462),(1424,8597218666330316988586),(1426,1040428282691272873),(1431,134702389682322),(1432,9224214310052397531275),(1433,8855491124152259838026),(1436,1085491219281182736),(1437,3691397158),(1438,576949579732901759349121204358),(1440,788210208669253766),(1442,32439351566374),(1447,29922832695026112912244742),(1448,2213875032013178019887),(1449,97318390079534),(1450,127008760782983),(1451,68727597760568),(1453,8892384607900492439694),(1454,1121528813870399654),(1457,132503030833198),(1458,1053968762011246606),(1460,126458401448087),(1461,1630230),(1462,1121528814205788361),(1464,113259361722383),(1465,56630218186766),(1466,5301985302),(1467,720951),(1469,927843788289327131),(1470,1080966175620202523),(1471,1085496717980688557),(1472,131951865233435),(1473,508960089509019662),(1474,62129655578671),(1475,68723436568618),(1477,837768498281513018),(1479,56826413423925238221193362),(1480,842269349062525062),(1485,1085496168627437740),(1488,1040455772562309254),(1489,127008760193063),(1492,1080977166776803345),(1494,1117021362663014448),(1495,1080962878159519856),(1498,8670987641421523443850),(1499,9187577554024525258919),(1502,247606446115881703097323814922),(1504,56826413423925238221193367),(1505,1053968768856514614),(1509,72846340763301508094984358),(1511,1130531065322496166),(1517,1121528814071316649),(1518,1121528264047091879),(1519,8486322025807343861928),(1524,544997684567400495),(1525,1121528813870227632),(1529,1121523315976298665),(1530,1085496168627544240),(1532,621516630368206037593225756806),(1533,58830784872486),(1537,74962293200719306162569384),(1539,58830852251686),(1541,128651182596171),(1545,1085491219280551951),(1548,8634076139426289926282),(1549,128649974784093),(1552,8855364996965891448886),(1553,579418808948415062281202778248),(1557,927841582420713487),(1561,74962293200719305290121384),(1562,57181517504550),(1563,96768767614991),(1565,1085496164869308521),(1570,126457662636103),(1572,8523413690482456576143),(1574,1085494515534741673),(1576,9150666051479267508390),(1577,1117019159747502185),(1578,1040445325121503367),(1580,2028374673607142817089751238328326),(1581,35),(1582,136904768463029),(1585,9224453029973129003178),(1589,1116991675178483832),(1590,8671005664617468125323),(1592,58830382293021),(1595,128100286128166),(1598,124806650757288),(1601,131949516464240),(1607,62128917282833),(1609,6899906541816393212043),(1618,62129655324743),(1621,96768432914478),(1622,846779546565165203),(1624,127005875388591),(1626,8117288054694178029595),(1631,927840490828922958),(1632,1008919573410086987),(1633,1008905284121591904),(1635,3959873561),(1636,12483526678),(1638,102264782405655),(1639,12215058455),(1640,8634004068080235757582),(1641,876555),(1642,1035926881885814886),(1643,463901001410535438),(1644,9150620988537844391975),(1645,1085495067438088337),(1648,43435675926575),(1650,3758546982),(1652,7583793199),(1653,4026982425),(1654,481942341645951023),(1658,58830784946218),(1664,1053955574717448246),(1665,56825417187140971892138077),(1666,3154329617),(1667,1053944577050624047),(1668,8855491099955487432747),(1670,68727597793340),(1671,71031291808897980798419078),(1672,90068884532268669761585190),(1674,66526963687497),(1676,127005875183751),(1677,16949685328359529442341665865445228578),(1680,12483264526),(1681,1058442681200550027),(1682,842269899086766219),(1688,136905574195431),(1689,136905574064281),(1690,563012083009773610),(1691,1085497267669303441),(1700,91812912316438),(1706,62129655521297),(1713,8120967248),(1715,3691102215),(1716,68727060521007),(1717,108807751488354105707266086),(1718,1237135),(1725,68727262158908),(1728,9150666053128802926642),(1730,262474119626483820735846744098),(1731,563012083009724433),(1733,960671695807917995167299452962),(1734,1085495068646301872),(1738,7181492274),(1739,100609340956698),(1741,113259899224111),(1744,936862535235256395),(1745,544997684231667760),(1748,123314861323729655803740198),(1749,19940691821695221934719340174572306466),(1750,5302083631),(1751,481918149437284378),(1753,130304208887976),(1758,563012083009536042),(1761,136347495702621),(1762,5302050833),(1763,1080943082922696719),(1764,8120623154),(1766,7583793169),(1768,277330306866150144393750110242),(1769,131949717233711),(1772,6509797402),(1776,1080992567254687822),(1778,1080977165501472815),(1780,1085462629361762350),(1782,9224214308953087246490),(1784,932341891634348167),(1788,8855491110949261787196),(1790,8120967260),(1794,113256207982670),(1797,12483264539),(1800,1269852),(1804,73752481730196617297141913),(1806,100616656707630),(1811,1053944575707963435),(1812,1121528264047124630),(1813,1116992772810154000),(1817,8634085146072768577628),(1819,5301985309),(1822,79173159346191),(1823,113262180294678),(1825,66528238936120),(1826,3154403342),(1827,8120664119),(1829,1085496168560328873),(1830,123157786050656),(1832,100608535552014),(1833,68008940267284168001929271),(1835,1121528264047009959),(1836,8389091375),(1838,100610615935023),(1839,463901001343385614),(1841,3959660558),(1842,1080992568462647392),(1844,927843788289163311),(1848,1040455771018895529),(1852,837753100084912186),(1856,8634112177562647789606),(1858,136351656902704),(1860,1080977167783157775),(1863,837755300987248698),(1864,74962256293718160435437736),(1868,842273747645841542),(1870,1035911485299933273),(1871,127005875372078),(1873,123153624801369),(1878,4787230567801684267853193982386351),(1881,102266863739049),(1892,62125561430054),(1893,13825704014),(1896,7600900817820719300686),(1899,8855473083357954695207),(1900,136353267228750),(1901,788223397036744726),(1909,62129319829521),(1910,6912860182),(1915,62128917159984),(1916,43985767284783),(1917,6510207053),(1920,10201784459),(1921,1121528813870252205),(1922,9187564045425672847533),(1926,927827290380279867),(1927,68727060422685),(1930,1121528264047173799),(1931,842273747377504394),(1935,9187564043226247192749),(1937,1117021358502240355),(1938,132503030800430),(1939,1117021358502043723),(1944,14315236406133789261858),(1947,93469629595694),(1951,1008906382290452540),(1953,136903693975602),(1954,3959767069),(1957,563016481458970684),(1961,16712106006),(1964,132505110781977),(1969,128104447197230),(1973,1080943082922696718),(1978,56631425966121),(1979,1053968769124950074),(1981,14905446625006609326090),(1986,1663035),(1991,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2494784 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc6c18f828f18b1 0xdcc1ba8e4719d2 0x259c011825903a2 0x41c405853d02ca) (w 0x1fec3bb880f18a6 0xe428c8065100a 0x412011c0f71022 0x55472c83310472)) (q (w 0x2a9451081f306aa 0x1d3c268873115e6 0x1dcc3dc8a210496 0x3de00485f10fee) (w 0x22c52983ed0831 0x1bfc21b87ab0b9e 0x5cc3078d8d0c16 0x12b426285750d2e))) (q (q (w 0x18fc44a83610502 0x1c7c1b98377125e 0x2b9c30e803902c2 0x1943d987590046) (w 0x141c02541078012 0xdd4467865d063e 0x134444a873d06e6 0x18742f88759020e)) (q (w 0xe42d380f715ce 0x205a025c0090046 0x494305867f0aea 0xc842e7824107ea) (w 0x197414081f30496 0xd545108aa5119e 0x3dc30e8ae70096 0xe42f8802300ca)))) (q (q (q (w 0x24268404b8b4e 0x7cc18c810481ef 0x51c1ab88a0820b 0x13440a5874f05de) (w 0x5b412d81050e62 0x14f41b981f3014a 0x1ee440483551442 0x1943fb87731006)) (q (w 0x12c2f880230072 0xd2c2a940a58012 0x1cac29e86750afa 0x19fa082c72d0e2e) (w 0x15d403d41078ed6 0x1ee00486110a62 0x398c0928b730e81 0x10dc032814b045e))) (q (q (w 0x41c03d84d108d6 0x152c1fa8241020a 0xc84276865d0b9e 0x233c14081f30636) (w 0x18742f88a2106e6 0x12c052829f06aa 0x2401180650072 0x1ee45e87b88097)) (q (w 0x30c19784ed1969 0x47407882b715d2 0x1b4403d87311142 0x1e940c7802d1a46) (w 0x169c12586ab00ae 0x1c446b4835b0fee 0xdcc0f98281103e 0x1ee4510828f06aa))))) (q (q (q (q (w 0x32942ae407b901a 0x29dc31185530af2 0x14f44858b010e8e 0x7cc03d88090ba2) (w 0x20341aa8a2106e6 0x1fdc3b988030f72 0x17642ed80b680f7 0x18fc3ba8ae7063e)) (q (w 0x1ecc3db88350aee 0x29630e87af0eb2 0x17d40d682dd0c79 0x9042a588010ece) (w 0x30e3b7867e816f 0x20d440b848b0d69 0x7cc05b80c30aee 0x233c1fa83730636))) (q (q (w 0x18741aa865d0482 0x200205bca2100f6 0x197405b85d1155e 0x1ec05283550c3a) (w 0x8c032804b0072 0x37415b879c8047 0xaca01cc183065e 0x1ec40488293051e)) (q (w 0x1ee062835a8097 0x2d6c00487691191 0x76a052c00908d6 0x23c3b2866715ea) (w 0x152c32e40b795ce 0xa8450940c38a9a 0x3bb408b84b0818b 0x3c651c839701da)))) (q (q (q (w 0x1eb2082ceed1005 0xa0429180c11442 0xe343258beb095a 0x162c21b83c50266) (w 0x27e417581988183 0x192c698807709be 0x17941ba834d112a 0x3c0c49e89a90502)) (q (w 0x1de011858b0182 0x42c26f8a210e3d 0x10f471f864b1c16 0xa0415085e506b6) (w 0x3062c5893d1352 0x1d2083c9f71311 0x12b426f84a70a46 0x11d40fe853b020e))) (q (q (w 0x162c03b80c1086e 0x14fc20540758046 0x1d6011807500ef 0x21a060ce450f19) (w 0x23543eb876f0fe6 0x215400c804a820f 0x692025c7990436 0x1f9208ec44511aa)) (q (w 0x1d843ee87cd0096 0xd54264404b8f5a 0x1f5c3d587db024b 0x1f9208ec11d0297) (w 0x4963d687e9024a 0x6920b0c29306ed 0x49408e814b08f2 0x41c2228126823b)))))) (q (q (q (q (q (w 0x263c3dd41079842 0x1e9c705812c824b 0x49410f898f0eee 0x49c4c787da824f) (w 0x474025810702ce 0x1d4c3d5404b80ea 0x41e188816080eb 0xae208ec0971acd)) (q (w 0x1ecc3d58eed022e 0xae2093c7af0eb2 0x1fec3bb8855012e 0x140c09387db100a) (w 0x49e025812702aa 0x169203ac0750249 0x168a096c16b152e 0x4d4306414b824e))) (q (q (w 0x52c0938e4c82c3 0x52e1408390824f 0x1ef451c416b9442 0x5ce1188a4682db) (w 0x66633e84c30d41 0x1f620e8cd8b1689 0x2406841db951e 0x10d45878b0a81a3)) (q (w 0x8ec0ee41fd8012 0x23bc087819d009e 0x22fa00cc0191112 0x29c3df41dd898e) (w 0xbfa053c00908de 0x5da10dc187186e 0xbfc04a82bf056a 0x135c7bd422f830e)))) (q (q (q (w 0x397c66b80530472 0x14e08781150302 0x2440c280551705 0x1ecc77687aa80ab) (w 0x2594551880e8123 0xcc7028403096e 0x1f4c4af87d88067 0x9664c787a68483)) (q (w 0x14c2145ca050e65 0x2421942918012 0xa6e00485348533 0x1ba214fc0090861) (w 0x244bb42a18012 0xab6004897c854b 0x20b215bc009123d 0x2424442b98012))) (q (q (w 0xb1e0048a5e8583 0x2d6a16ec0090a4d 0x2460c42e18012 0xc060048b3c85ef) (w 0x20aa181c0090cd1 0x2424143178012 0xca60048eac8633 0x132a058c0090161)) (q (w 0x2434f432d8012 0xcd60048b088667 0xa1a2c0091045 0x2463640038012) (w 0xd2e0048ac68693 0x172a1abc0091195 0x2403043598012 0xd7e004862680c3))))) (q (q (q (q (w 0xfa1b5c0090c55 0x24036403f8012 0xdf6004863a80db 0xf021bfc0090ca9) (w 0x2439c438b8012 0xe56004859e8723 0x23221ccc0090cf1 0x243c2439d8012)) (q (w 0xeae004849e874b 0xe62004c00910b5 0x6ba1d6c46b06d6 0x8b41ad41a98352) (w 0x8ae115835a835f 0xd6a0efc1df06b5 0x78c1ad40ab8156 0x8b612d82a683c7))) (q (q (w 0xd6a114c22906b5 0x9d41ad41e183c2 0x9ce139835a84eb 0xd6a054c0a906b5) (w 0x7641ad427184e2 0xa7614e835a83b3 0xd6a137c26f06b5 0x22ac1ad42218442)) (q (w 0x7a612d81e8854f 0xd6a150c2a106b5 0x23fc1ad43b591fa 0xae615c835a8777) (w 0xd6a1decb0b06b5 0x2cc41ad43c19682 0xf16592835a8787 0xd6a1e4cbcb06b5)))) (q (q (q (w 0x14ac1ad43cb976a 0xf762a2835a879f 0xd6a1f2c25b1405 0x96c07443eb9606) (w 0xfb6448835a81d3 0xd6a180c30106b5 0x96c4bd43ef90d6 0xfce748835a87e3)) (q (w 0xd6a194c32906b5 0x18841ad4335866a 0xd161a2835a87eb 0xd6a1a4c34906b5) (w 0x96c4cc43f99a1e 0x102676d835a87fb 0xd6a205cbf306b5 0x2c841ad44118b1e))) (q (q (w 0x106678b835a882b 0xd6a20dc5a506b5 0x2b7c1ad441f960a 0x10962d9835a8843) (w 0xd6a00ac01506b5 0x2f7c1ad43e387c6 0x10a6626835a884f 0xd6a217cc5506b5)) (q (w 0x32c41ad406180c2 0x10ce2f6835a8863 0xd6a21acd2506b5 0x18a41ad41a7834e) (w 0x79e0f3835a8873 0xd6a221c5f306b5 0x96c61142a98552 0x10b6216835a88a7))))))) (q (q (q (q (q (q (w 0xd6a22dcdf106b5 0x15a41ad427984f2 0xb6e16d835a88cf 0xd6a075c0eb06b5) (w 0x96c09e40318062 0xe961d2835a827b 0xd6a234cb9106b5 0x1ac1ad4475930e)) (q (w 0x11de2cb835a80d7 0xd6a23cc48106b5 0x341ad44819026 0xbe017835a801b) (w 0xd6a051c0a306b5 0x96c375402d805a 0x29e053835a84b7 0xd6a10dc21b06b5))) (q (q (w 0x3acc1ad412d825a 0x896112835a8907 0xd6a0fec1fd06b5 0x19440ea40c5818a) (w 0x122627e890a86b7 0xcea097c12f0535 0x12d40a784ab003a 0x27cc08c804d094e)) (q (w 0x1ebc3d687b712b6 0x1ae214dc40f0eb2 0x1ecc66b8843009e 0x151c30a433b8eb2) (w 0x464048448b8a9a 0x41c186833a891b 0x1edc0de828919d2 0xa6c093433b8f5e)))) (q (q (q (w 0x254159429b909a 0xd443bb8d21011e 0x59c6748d69020e 0xcec15e848b05de) (w 0xa6e14d81678b4e 0x20c2159c18f06bd 0x34437f871f0626 0x464664844f0677)) (q (w 0xa6e01187b70536 0x1c7c14a81910dfd 0x394c44a8ceb06ea 0xa6e14d848c891f) (w 0x348470580190305 0x6615e848b0d56 0x59c14d849f8b4e 0x36633f80d882cf))) (q (q (w 0xecc4ad84af1049 0x1eb43dd812512ca 0x49620785a70f5e 0x72c047877b03a1) (w 0x1ddc4028d21104e 0xaf4245849f1cb2 0x8440ac4125824a 0x362c089811b0cce)) (q (w 0x20140e58b4505fe 0x44e15e848b0eee 0x46e27986d312c9 0x11841ef83290c19) (w 0x39e451141598bca 0x29a0e8c7ad0e3e 0x24c43dd40a78daa 0x1e1c1c6429b8f5a))))) (q (q (q (q (w 0x56426789051536 0xca60118167024a 0x16f408c85250e3d 0x1ecc0e587cb0dfe) (w 0xbfa230c7590f5e 0x9740618d8b0ef6 0xd545a8819d0422 0xaf40898a21170e)) (q (w 0x59c09284610227 0x1aac3ed41258652 0x12320b3c2bd0916 0x122c0124211824a) (w 0x1aac0b38777057a 0x169c10882bd0916 0x44c1084025824a 0x1960328025804a))) (q (q (w 0x44e1aa8b5106e1 0x4961ba87810a41 0x59e18e89a71301 0x1b8a108c2350fad) (w 0x2e2c32586490b22 0x281438f84df02ce 0x127c01280650f5a 0x8d626f864882cf)) (q (w 0x1eb212ec28b0fd1 0xa2e24f807580ea 0xae424f89d90f59 0x9a0b3c28b02ce) (w 0x103c012855705de 0x41c18683cc804f 0x1ddc407884b19d2 0x49215cc2bd0916)))) (q (q (q (w 0x147c2578aa5096a 0x362092c4f306aa 0x1dbc1058285061a 0x2e1c510811309e6) (w 0x84415c8d691df6 0x169c0948075057a 0x1d601380250aae 0x137c52340d982ce)) (q (w 0x3641b581d10227 0x127c0b3c02500ca 0x1c5c09241d1824e 0x97466387250e4e) (w 0x3641b581670226 0x3660e8802500ca 0x12e06c804b0049 0x1d601380750515))) (q (q (w 0xa8c09986331a61 0x9c03a8f031e0a 0x12c0dd802500ca 0x33241ac833a804f) (w 0x19401381f50232 0x181442687b7004a 0x12e0138065004a 0x3cc200bc0171295)) (q (w 0x22547478cc90ef6 0x32c00b86ff06be 0x1edc3dd87ab091e 0x942ab87590f5e) (w 0x5e025802700ca 0xae200cc5a70032 0x169c00c80171cb2 0x291a00bc0250aae)))))) (q (q (q (q (q (w 0x194012858b0a16 0xa7a00bc027002e 0x2ef200cc43707a2 0x1714400402586ba) (w 0x67467a875c804f 0x1960ce819a8097 0x174403ac3610311 0x33a4186807481b3)) (q (w 0x1d620282891096 0x210a089c3a10719 0x1002092c20d0506 0xafc17d4085810a) (w 0x35ac0e784d70ef6 0x275c0d6866f0dbe 0x4ce1b9835d06c2 0x173c32c89690c19))) (q (q (w 0x2f6c2138209040a 0x59e1b983770502 0xdcc1bb835d0491 0x73e1888daa8337) (w 0x58625e8161084d 0xe5208dc11b0fc5 0x10aa0e8c47d0daa 0x2ce41ca41f593ae)) (q (w 0xd6a105c281050e 0x2843d34017802e 0x5c3c987a30f32 0x4b44968e788143) (w 0x27643ad89650846 0xc0a096c0350f76 0xd409689211f0a 0x168c0508023068a)))) (q (q (q (w 0x3dd401c40a18142 0x8467ba811e825b 0x354050c0a106b5 0xfb40d7822481ab) (w 0x8960548224835f 0x35401a81af835e 0x50a050c0230142 0x3ec06380c909a6)) (q (w 0x3c042db84790b76 0x9fc1db82210696 0x784241885707da 0x286050835a818f) (w 0x1e4c1a9824b06e9 0xb4c0f240c9802e 0xcbc1b982390526 0x51c1a98f4506ea))) (q (q (w 0x1cec2d380c881ab 0x32600b80a10102 0x170c26783010c95 0x754016830307be) (w 0x3ee01180c90142 0x28ec66680d10e79 0x3ec0418921030e 0x194444540fb8142)) (q (w 0xea207dc0fb0142 0xe20a1c35705ee 0x1e4c1ba80398526 0x51c00b879b0eaa) (w 0x20439d83530f46 0x3243d087930142 0xb40d740a1802e 0x7aa016c0fb0142))))) (q (q (q (q (w 0xb407d80a10a7e 0x1ec11280c68193 0x3ec06480a1005a 0x1e4c3d487a6805b) (w 0xa9203dc0170f32 0x1e4c28987c307a2 0x11ac39d82910f4e 0xb40118159099e)) (q (w 0x1ee00b807b0102 0x1ec00b81730059 0x55423f407b8046 0x5c3d087930f4e) (w 0x5c01680a70dfa 0x39e428f407b80f6 0x10441a4875b125a 0xb42798483006a))) (q (q (w 0x2e2a050c07b0f76 0x147c0178e79125a 0x1eec27981d50b72 0xadc54d82a4805f) (w 0x2a43ad8969005e 0x1eb43dd84f30142 0xb40118483006a 0x125c1c6402f80f6)) (q (w 0xc045b686470c96 0xd418185c30b72 0x2484050c1d502b2 0xbc016807b0046) (w 0xb040fd838c805f 0x133c1cc8a9b120a 0x284211802f08d6 0x1ec016802302b2)))) (q (q (q (w 0x2867318714805f 0x3c12017c02f06b5 0x2d7424d853f16c6 0xb401184810906) (w 0xb603d802f03c2 0x212a017c46b025d 0x231a03dc4f502a2 0xd3c08440c7886e)) (q (w 0x3261448ce91096 0x1d843f187e50426 0xa6207dc0170fba 0x47a084c49308ca) (w 0x118c0164151907a 0xff20acc0170f26 0xf4449841af8a7e 0x7ae21b829f03cb))) (q (q (w 0x1a0c04187bb131e 0x1d643d787b70f5a 0x382c13e41fb805a 0x103c72c8d210eee) (w 0x7ec110c02d0b4e 0x89604180c083f7 0x1bfc124c44f1129 0x1edc14487cb06ea)) (q (w 0xb401187590f5e 0x6e20fdc1fb0442 0xb43db8ce90492 0x18620dcc02302b2) (w 0x92604a808f0fa2 0x92441780dd0c31 0x6f4674868305b2 0x1d643d787b71eee)))))))) (q (q (q (q (q (q (q (w 0x92e01681fb002e 0x84c19583891d01 0x71c0d682670af6 0x1f404780950eca) (w 0x5360a6840684bb 0xb641a8825d019d 0xa24674884b0fda 0x976016840f002e)) (q (w 0x27441e811f0661 0x3424403802711aa 0x53412e87f31002 0x92c01681fb00ca) (w 0x6b43118532823f 0x83432d89570896 0x33a416c8f7509e6 0x6f469a85d11486))) (q (q (w 0x1ed43db87b31eee 0x47c72c80650f5e 0x47e01681fb0252 0x1c8206cc2d901b1) (w 0x23c094c56f0302 0x1ebc3db87ad0d06 0xb40328557081e 0xa2403e8170829b)) (q (w 0x53407d81c1005a 0x47c01680650aae 0x44a07dc15903f6 0x1b62dd829900da) (w 0xb4683844f0e95 0x44e07d81fb0046 0x47e109853d02a1 0x1e2c03280cf0226)))) (q (q (q (w 0x212c1a9834f06a2 0x7ec00b824b19d2 0x34a067c02d0512 0x201c09b870f089e) (w 0xb40fd80230f6e 0x33e067811381f6 0x288403e8e270191 0x155c14481b900ca)) (q (w 0x7ec00b8113019e 0xa6a067c0fb005a 0x12b454d82a507a2 0x1eec4c78965086e) (w 0x88401180cf0f5a 0x27408f8dae81f7 0x142431189fc813b 0xecc15d845d0d92))) (q (q (w 0x1f2c4c7896509e6 0x1ed43d68f770f76 0xb420787590f5e 0x46e08d880a8227) (w 0x1fec705809d1009 0x396404ec02d0eee 0x33c2f881130236 0x3ee011802d01f6)) (q (w 0x2b3c1408225053d 0x1f2c37f846f19b6 0x44e01687590f5e 0x99c389828119b5) (w 0x1ddc3fd8e270f96 0x2d740e1802d02d6 0x8c2c581130a7e 0x62c20781568237))))) (q (q (q (q (w 0x33c07d802d0aca 0x33c07d811b0046 0x46e567829e81f7 0x332205ec0bd0459) (w 0x16f41d68ccd031e 0x1d643d787cb0dfe 0xb401180cf01f6 0x225c39e411f8442)) (q (w 0x165437f835903de 0x1ecc3dd81130f96 0x3ec3ac87af0f6a 0xb408f8023019e) (w 0x396404e880a8227 0xb408f80cf0be2 0x2f41be409d8226 0x251c29f8e71073a))) (q (q (w 0x3c7c302893d159e 0xb40ac809d0b16 0x33c07d846b0046 0xf445b682a4805b) (w 0x27610288e10b9e 0x49a05ec38f0531 0x76c25340cf805a 0x41474e84a681f7)) (q (w 0x3ee25580fb072e 0x26dc1a9853d0259 0x1e7c39d80d5028e 0x1e4c3aa879b0102) (w 0x2ac43864105802e 0x14f410883748227 0x1c0c3ea82951062 0x38a208fc75d0f9e)))) (q (q (q (w 0x24601680910206 0xacc0aa88951b2d 0x33c0828127819e 0xd5471e412d8046) (w 0x55462d8d9704f6 0x4de41385a710aa 0x47c7758a290e19 0x244096802d026e)) (q (w 0x24601180cf020a 0x1ecc41b812702d1 0xb406781050122 0xacc42740918046) (w 0x1f5c46a800d1b2e 0x5c04887a30f6e 0x36011802d019e 0x58a048c02d0465))) (q (q (w 0x34048802d1212 0x25447868ce8820b 0x414159815501a6 0x8c0168091019e) (w 0x2254674400d801a 0xe457c41058566 0x1cec06a814706a6 0x1d543cd87a30102)) (q (w 0xe606780170f26 0x35606782b31129 0x47e00681a10071 0x8c01c84c901aa) (w 0xacc08f40d5801a 0x33c006817b16fa 0xe606a80230072 0x7c4135810516e1)))))) (q (q (q (q (q (w 0x36144258289005a 0xd3c1a88213064e 0x194674807d0192 0x33c00b82890122) (w 0xe4011800d0aae 0x34c1598f6a801b 0x8c006802d1d12 0x282006c0cf0072)) (q (w 0x28a01cc8e70136 0x1adc57a4091874a 0x24604880b08143 0x7cc169894b052d) (w 0xdcc1ba832f0472 0x1cec0a383531e8a 0x1e4c3aa879b0f2e 0x342f8802d002e))) (q (q (w 0xfdc56083088147 0x30d43d940c98386 0x22c2069c02d0f56 0x34c6cb8b7b186a) (w 0x225401683750192 0x3dc051886d0aea 0x28e01180cf001a 0x3407b802d1cd1)) (q (w 0xb45bd843c8193 0x3246d6800d01ee 0x1152051c0a3019e 0x332064c02d0a3a) (w 0x16c41340cd805a 0x1b540238d3680b7 0x20c045805b07d6 0xb406480cd10aa)))) (q (q (q (w 0x33c051800d03aa 0x1fb415987c680b7 0x32404d803911ce 0x28c011803987a6) (w 0x16e067802d00b6 0xb6011802d0071 0x31f201cc8610bed 0x784241853f0062)) (q (w 0x5c0b983ef0902 0x21b4016800d0b16 0x3402d858b019e 0x111c6b1400d8046) (w 0x5e40487d50e1a 0x8e3918eed0e55 0x20144058c4517f5 0x16e192800c805b))) (q (q (w 0x28e4018d351021 0x202c05f88db16ad 0x203205fc7a11012 0x399410240a38146) (w 0x391c3d340c98fc2 0x19646aa40cd9e96 0x12643868375191e 0x32606487e2819f)) (q (w 0x32069c2c50019 0xd9c00640d58592 0x47e327800c820b 0x32093c2270019) (w 0xcfc006412d8456 0x51e0ae800c826f 0x320a6c3410019 0xd1c006415182b6))))) (q (q (q (q (w 0x55e1a1800c82ab 0xb0a0acc05b0439 0x16c10c415b80b6 0x58e19c800c82bb) (w 0x320b4c6c10019 0xcf4006416b8452 0x5ce165800c82e3 0x320bdc3370019)) (q (w 0x22e4006418b86d2 0x6e6153800c8343 0x320dec2c70019 0xf0c00641c189f2) (w 0x7be02d867283b7 0x320f8c3c90019 0x2e3c00641f39782 0x8461e5800c83f7))) (q (q (w 0x32109c05b14e1 0x2f3c0064219956a 0x886297800c843b 0x2ab2074c0e90019) (w 0x16c5de422580b6 0x8a602d8d10844f 0x32115ccad0019 0x16c33b422d9926)) (q (w 0x8e6167800c8467 0x32125c3230019 0x3b44006425d87f2 0x9f66f6800c84f7) (w 0x3213fc4190019 0x1084006428b883e 0xa5e212800c8527 0x3200ac0150019)))) (q (q (q (w 0x10cc006429b90ce 0xade543800c854f 0x3215ccb7f0019 0xaa400642bd886a) (w 0xb0e02d87d08553 0x32162c42d0019 0x9e4006402b8056 0x5d60ba800c84f3)) (q (w 0x32163c4670019 0xb6c00642c995ee 0x3ae075800c8597 0x1102167c4690019) (w 0x1ac00642db80b6 0xbde74c800c80d7 0x3217dc6a70019 0x48400643098dae))) (q (q (w 0x4c6098800c8243 0x8f2006c4770019 0x16c029423d80b6 0x9602d802480a7) (w 0x106a02dc05b0491 0x373437e42498776 0x8ec1ba431d8f46 0x3745e186188647)) (q (w 0x36f44084325821e 0x20c13b43279012 0x46413bc9f305fe 0xcae70e829a8653) (w 0xdca197cbdd0535 0x2f0c01d433190fa 0xcde79188028077 0x2ac22d803706ad))))))) (q (q (q (q (q (q (w 0x33472387a28673 0x59442e879e819b 0x1e7c69a87a68677 0x174467a8804867b) (w 0x87e10f87ce867f 0x1f6212ccc2104b1 0x2a82193c3271e4e 0x7521a0c209025a)) (q (w 0x33d43cb414d829a 0x33d43eb43438f3e 0x23d410843459002 0x46418e4347823e) (w 0x20c211831d830e 0x2dac1ab4349869a 0x4644f9834b8106 0x28fc3de8510869f))) (q (q (w 0x1d543d1867b09de 0x6140288111022e 0x1e2c275818312b6 0xd1c0ed821086a3) (w 0x26f42c0841683b7 0x14da1a9c4451546 0xb5c0ad83d50d32 0x24ec30984b5095e)) (q (w 0x2f0c3d383a71b2a 0xd3c0a787a30f42 0x103c3c583510256 0x4ae2a082c50552) (w 0x47416bc5bf0479 0x1f6c605853d00aa 0xb1440788051016 0x3784103434f8a82)))) (q (q (q (w 0x11141a28806840f 0x104c2594351840e 0x53c0a984e50956 0x6742fc811913e6) (w 0x263c2798ba906a2 0x15041628259069e 0x1504162412b8256 0x242c2718184869f)) (q (w 0xf6c0fe80250106 0x324599820907a2 0x1fa43f187dd0fca 0x1e641a787e5020e) (w 0x228c11e41fd8256 0x3304065811d0b7e 0x1f8c0fe87cd06a3 0x4ae0958799069e))) (q (q (w 0x76e08f854103b5 0x8ca0fec28d06e9 0x187416f8a3b0eee 0x7b431f80830a9a) (w 0x2e6c61985751ec6 0x391c140823f051b 0x89216fc31511f2 0x1ac16f43558bae)) (q (w 0x263c00c85b485bf 0x204419b88090412 0x6616f82cb01d6 0xd6603584151735) (w 0x660de80190255 0x154c573843b0ce9 0x11342eb84c70982 0x1bf40eb8965131e))))) (q (q (q (q (w 0x1e6c3d087a50f4e 0x4ac05380190eaa 0x20c1ab4019837a 0xb443bc41d7871e) (w 0x90c14089f517b6 0x1ddc2f8837306ee 0x85c12181fc86b7 0x8142da83d506b6)) (q (w 0x1fec3bb86350be2 0x7f6254880b0a7a 0xdd41bb830d044d 0x7f410483590502) (w 0x1c4c29e84a9010a 0x1ac3fd88051016 0x85e0b081d483fb 0xbcc0a98b4f1e85))) (q (q (w 0x61c0c28325022a 0xc440f2829f0106 0xa041ba837706c2 0x12b45748437042e) (w 0x7f44b284f3131e 0x4ac0de8019014e 0xd844eb819883fb 0x10dc10b828106ea)) (q (w 0x263c2268f7515d2 0x1bf40b3896509e6 0x1e7c3d08bc30f4e 0x29c0fe87550f36) (w 0x4ac0de80190c6a 0xd84140828c8033 0x1f9c198887d11f2 0x6663f4879900d6)))) (q (q (q (w 0x61c36e801d0ce1 0xbcc6b585630306 0x2140998d9505e2 0x12a40cc86351146) (w 0x1d843f487e30e0a 0x643cc87e10fba 0x4ac0de80a70be2 0x370c3c487d88033)) (q (w 0x1a540ae401d85be 0x32c09f8d7b0476 0x1e5c3d38ae50686 0x743cd87a10f4a) (w 0x760de80190256 0x32c11f81ef19e9 0x33042df88f9023a 0x1f343f187e70662))) (q (q (w 0x6400e87990fc2 0x6c277401d837a 0x27cc3de8839029e 0x25944c782bb0bf2) (w 0x1f3c3ed87d50a7a 0xb5a053c7d30eba 0x20144058c0b0a7a 0x26fc2ef41338196)) (q (w 0x3cc431183610cb6 0x13bc33386e50aa6 0x10fc043814f0ce2 0x4cc279898f0ca6) (w 0x16040658efb023a 0xd52043c5f1014e 0x13cc7ba85af15d2 0xd0c0b383d70196)))))) (q (q (q (q (q (w 0x1e845e187970f4e 0x21e043879b0f3e 0x1e643e683510fc5 0x64095801d010e) (w 0x2c40754019837a 0x14001401d8056 0x4b400e8211068e 0x92c4608472800b)) (q (w 0x6401583e304ba 0x21e2a0812d023e 0x8441a388f70241 0x642a08005010e) (w 0xb2c0a14005823e 0xac00e80b102d6 0x7600c8005011a 0x87c02581410171))) (q (q (w 0x12dc0b7404b802a 0x15416b404b8096 0x12c3ec833707ae 0x12e1968013002a) (w 0x12c3ea8c1b1379 0x12dc05c404b802a 0x26fa043c75d00ab 0x34542df866709e2)) (q (w 0x21c1eb85810196 0x244009878b002e 0x5440d940178162 0x37a463581df028e) (w 0x1d3c1fa8f37058e 0x202467a8c710412 0x5c16588030fb2 0x7400280190096)))) (q (q (q (w 0x12e20e823c802f 0x33043e685bf0196 0x21e3f087e31146 0x16002801d002e) (w 0x33c290842303d5 0x6f400a8c1b1016 0x3dd416c8232802f 0x20c41ba881b0baa)) (q (w 0x1c4c14a84571aaa 0xc0462e401d8eee 0x8840b5806102ae 0x108c11c841b0286) (w 0x55a030c0350656 0x139c104834d028a 0x13cc69a890b0562 0x1e2c030801d1b2a))) (q (q (w 0x5c0de80150a7a 0x64c0c48376803b 0x27ec57483610c46 0x13cc4c785d11216) (w 0x743b387eb100a 0x5e00a8635002e 0x32aa00ec4230471 0x1b5421180c5026a)) (q (w 0x10dc55b829e811b 0xbdc42940918a42 0x24404180a9030e 0x9d414d4091806a) (w 0x6f460d8090814f 0xa62048c019000a 0x14f405cc11b1596 0x33e5178522818b))))) (q (q (q (q (w 0x70c1398c7717e9 0x40c0a2830b02ae 0x4760418187030a 0x31410480a905ee) (w 0x14f40678437013a 0x27600b8035037a 0x1ef4669818109ed 0x113439080cf89ce)) (q (w 0x1c2c2798965131e 0x1e2c04e8767100a 0x5c0ea808d081e 0x5e00c80050122) (w 0x20c41ba8f750049 0x6f40304025852a 0x5401280c8811b 0x228c04287dd0fd2))) (q (q (w 0x330a012c7e10fc6 0xb3c0dc822d16c6 0x29c08e40858ec6 0x1d0c042800b0286) (w 0x946ca82b113be 0x1f843f1808d0e0a 0xcac01a80170fd2 0x5e00c8005037a)) (q (w 0x660b482fb059d 0x961eb853d0095 0x1f6c29e8a2f12c9 0x5b2025c7d30faa) (w 0x1ffc77680ed0ac2 0x9439b40858196 0x3bec04283d70b7e 0x1e2c02585810196)))) (q (q (q (w 0x21c00b8005037a 0x3632002c1bd002e 0xb241628439082a 0x47c09681db0526) (w 0x27cc01d40178a82 0x28ea012c1430106 0x5ac01240878106 0x12aa012c005002e)) (q (w 0x4e43d3408d999e 0x2fc05188f90123 0x5c01283390502 0x960b58209000a) (w 0x9d4138877d03e1 0x11ac05283330156 0x5a40028017004a 0x2fc19f8246804b))) (q (q (w 0x94104820700e2 0x2761678005002e 0x2e6c61981ff076d 0x9940bf82ac8157) (w 0x34dc0e881910eda 0x1664165888508fa 0x2e6c61980ab0aea 0x37141a140c9800a)) (q (w 0xddc5d68a6f1c56 0x27406482810daa 0x940b48209059e 0xd1204ec005002e) (w 0x81c05f8247067e 0x3e3a064c0170412 0x2eb407b8a6f19ea 0x3b6742837706ea))))))))) (q (q (q (q (q (q (q (q (w 0x9f41a68e470101 0x464668411d82aa 0x474023860d086e 0x20c16582cd030e) (w 0xa0461980ab036e 0x27400380c901da 0x5c1048169004a 0x225c3d34025800a)) (q (w 0x23e40688a5b008f 0x26441408e8506ee 0xac46c0833b0386 0x2fc066834d02ae) (w 0x5c01282c7000a 0x21a43d3409d800a 0x264414088f90f3e 0x3604120833b0386))) (q (q (w 0x3341a681570562 0x1400b809d017e 0x8c204ec025058e 0xe2c4a3890511f2) (w 0x223451d40c988d6 0x32447c80810e76 0xd6414086d51e4a 0x5c01282c7013a)) (q (w 0x11c39d4017800a 0x52400840258102 0x3402023c18513e6 0xcf43d1409d8102) (w 0x53400b40c98f42 0x1e9c7a587a2819b 0x3cda076c7a50f42 0xaa41de8357006e)))) (q (q (q (w 0x5140de89ef006f 0x5a066c0cd002e 0x5e06681db01ce 0x11a066c95b0139) (w 0x4641a5411d8106 0x82415480c9008e 0xda095c005069e 0xd3c002812b023a)) (q (w 0x4ae39b87fe806f 0xdd2099c2071dda 0xa041868311044e 0x4cc1048cab0812) (w 0x11c08c804d0106 0xdc3c5809d019a 0xf9a01bc34f000a 0x24145fc82a5007e))) (q (q (w 0x25b201fc46b1536 0x12b4154804703ae 0xaa4445803f0462 0x6f401b8005002e) (w 0x106c316864c8283 0x33920a7cf250c0e 0x1f240e180230626 0x53c5ed83cf076e)) (q (w 0x12b40358005092a 0x44a011c1db094e 0x3b2c2ba83d9103a 0x584160864b0daa) (w 0x20c04e8a9b0046 0x3340c084a7095a 0x5c01b81db008e 0x5e0ea8141000a))))) (q (q (q (q (w 0x2e043a889fb0e95 0x32fc43487788047 0xde66a86db175e 0x6e470e82f70609) (w 0x62c1ba8281079e 0x1ae015834d020a 0x9d40c381030431 0x5ac16781430106)) (q (w 0x33600b802b037a 0xc843958d950e59 0xbdc0dc828106ee 0x33407581570562) (w 0xac002806b01a2 0x50a035c1bd002e 0xac0b58a3b0106 0x5c0358057037a))) (q (q (w 0xc1c6b68caa819b 0x55c1a683750502 0xc7c11288e08227 0xf4416c889d1f1e) (w 0xc0c1ba8377046e 0x6e405482810492 0x44c06982f70092 0x1ac06680eb0f16)) (q (w 0x1260de80170056 0xac0b580a70285 0x40c13f406b802e 0xac0a18083030e) (w 0x6e2053c017037a 0xcac0ab80a70de2 0x1240de806100d6 0x2f740d34061802e)))) (q (q (q (w 0x124035806102e6 0x183a024c017037a 0x5ac0a1877d04e2 0x11ac19980170056) (w 0x2da41854061800a 0x251c052890504e6 0xe2c3078b630442 0x5c199806107ea)) (q (w 0xa6a030c00508d6 0xfc26a8a0104e6 0x140ea802b0286 0xb84150403f802e) (w 0x11ac030803f0152 0x6f400b80050092 0x22c2248b64807f 0x9fc08180fa8093))) (q (q (w 0x182035c01700c3 0x68a030c017125a 0x387401b806103be 0xfc0b58169060a) (w 0x1aa01bc1bd002e 0xdc11082f712c6 0x5c01f816902d6 0x32ac0438056806f)) (q (w 0xdd470e8281052e 0x1860ab834d060a 0x1ae14e8b530441 0xaf44c881df05ed) (w 0x27fc02483a300d6 0xfc01b80610562 0x5600b8015037a 0x88418381030265)))))) (q (q (q (q (q (w 0xcac0de820902d2 0x3c541824037802e 0x5401b832f02ae 0x30ca00ac03f002e) (w 0xde0b48e1d04de 0x91c3b580f10ffd 0x2d9421b860d0b9e 0x2ac04182cb13fe)) (q (w 0xac406984390916 0x8240b48037060a 0x6f401f8017002a 0xdd41408c02806f) (w 0x294c0164049869a 0x1db41c1837f09da 0x20c4ff8b65086e 0xf742488cab0b9e))) (q (q (w 0x34c15384390386 0xfd402481570562 0x6f401f8037058e 0xb600b8005002a) (w 0x1834176862d0929 0xa6c183826f01c2 0x156409a817102c6 0xcac00281690032)) (q (w 0x5a00cc01703aa 0x5401680190226 0xe343c38290806f 0x1642f48603099e) (w 0xe1465580390362 0x10e4110817b03be 0xdc0698173054e 0xb419581d50032)))) (q (q (q (w 0x1600b8005002a 0x75409b81450f21 0x21ea002c017000a 0x15ca00ac4a50d66) (w 0x541c7839104ea 0x5e00282930a7e 0x1e9a00cc9c901d9 0x15c00c83631392)) (q (w 0x2345d182fc8033 0x2040688ccf04ca 0xa4c29f80050032 0x4341674017802e) (w 0xb6149853f000a 0xde00b80330681 0x274193831501f1 0x824002803700e2))) (q (q (w 0x1c14980170a7e 0xb2c6554007805a 0xdcc1ba83150502 0x1c0ab834d01da) (w 0x1a043cc40078526 0x1c0b881d4802f 0x5e0198016805b 0x1e9a019c4b70e11)) (q (w 0xefc04640379432 0xe0c249838f002a 0x6e405483e100da 0x14fc00281a9059a) (w 0x1f9443e88308073 0xdc39d403f8e0a 0xcc01f8b3b0102 0xe406a800f003a))))) (q (q (q (q (w 0x3ac0f38c510386 0x1c1588005085e 0xce0de853f005a 0x6400b8b3b0101) (w 0xac40028c510386 0x6f4019853f000e 0x3cdc14e8884802f 0x6dc0ec83c5059a)) (q (w 0x1c0028033002e 0x159c1c84007805a 0x312200bc12d076e 0x2e6c306801704ea) (w 0x138200cc169025a 0x166c09782dd1c32 0xe1c1fd862f0556 0xa7c1e883e707fe))) (q (q (w 0x9c4137821d0c0e 0x4d40b180af0032 0x110c2ac816b03aa 0x14fc23a82cf02d2) (w 0x3540028007025a 0x110c2ac8475059e 0x14fc0b48007000a 0x3c947254019825a)) (q (w 0xce0718796805b 0x1543f440378f4e 0xfe3bb87fb0073 0x11c424a807f01f9) (w 0x15c4132820f13d6 0xf4019404981ee 0x11a019c049007e 0xf447c8ce507ee)))) (q (q (q (w 0x9140198d01062a 0x58c05789830aea 0xb42ac81d5026a 0x5ac0b48007000a) (w 0x6600c812d0a7e 0x2582016cdc9006d 0xc42f385c91c8e 0xd3428684390262)) (q (w 0x484149828b0592 0x1c214811f04f2 0xa5a018c019000a 0x1e9a019c34d13d2) (w 0x91201ece470202 0xd34019803d01d6 0x14003842902ae 0x1e6201fc0310032))) (q (q (w 0x11e3aa879b00aa 0x37a4041806913e6 0x3ac00284290a1a 0x2cec04080468093) (w 0x12406a81a70386 0x2b82024c0eb0562 0x3ac024803d1b92 0xb4122403d8562)) (q (w 0x1c01f82b1007a 0x534003c0310032 0x1cec6ec87988033 0x1e92016c1830232) (w 0x1d5a018c95b008e 0x5440a3842f12b6 0x1f143d3403d828a 0x15c4ad87a30f42))))))) (q (q (q (q (q (q (w 0x51400280eb007a 0xf60de8019000e 0x6f401e80e7000d 0xfe05683c0807b) (w 0x640a289ef1955 0x159c08d4047800e 0x11ac4f78f370532 0xf400381450062)) (q (w 0xc60de80050032 0x20243ec81790e9d 0x12668088f91022 0xfc0f189ef1e6d) (w 0x1b540248151028e 0x6f401880470502 0x1c0a28005007a 0x39c474f40078032))) (q (q (w 0xc240ea401987e6 0x1400380190063 0x257411084308033 0x6409681690a7e) (w 0x10c201ec005000e 0x640f0803d054e 0x1292003c005000e 0xf63258019895a)) (q (w 0x5ac00b8357071e 0x5e0968005000e 0xbb4077862d0909 0x333c079803f81aa) (w 0x5c04181870206 0x102c2ac81d502c6 0x5a4002812d0a7e 0x333c7a94017800e)))) (q (q (q (w 0x156401f80f305d6 0x5a4096853f0816 0x1400381d502c6 0x11640458e04808f) (w 0x63455083e90a42 0xdd2024c07902ea 0x1b7c0d681ab051e 0x3b2c04b84ef09ae)) (q (w 0x1e2c18880491702 0x61c0cf804d05fa 0x48c01b821b0306 0x155c2b58591071a) (w 0x35c16882090c6a 0x40c00b81d502c6 0x102c2ac862d01c2 0x5a4002812d0a7e))) (q (q (w 0x159c4924049800e 0x11c07082ed0092 0x15640ea816301aa 0x5a4002853f0816) (w 0x70c0968017000e 0x14fc16780171742 0xf8200bc005025a 0x48c316838d00f2)) (q (w 0x3d406a803f05da 0x524011403f82c6 0x129425686490c36 0x8e09688c1005a) (w 0x10dc14f86c70521 0x1c42528601095a 0x5ac0ea803f0046 0x5a42058559059e))))) (q (q (q (q (w 0x15b42ba8a810502 0x14fc1378573071e 0x5c1388007025a 0x5c1378ba1000a) (w 0x5e002812d0a7e 0x15cc1c786b3006d 0x14fc00281e308ea 0x5e0a68017025a)) (q (w 0x8e1da80a90361 0x1b6c3bc84890d9d 0xd340198023175e 0xc240f3811f03f6) (w 0x8e0028017056e 0xeac02f852901f9 0x191c3248567066a 0x79c0198157165e))) (q (q (w 0x3cdc15b83091416 0x2a64250403f8152 0x11e1a682e71e7e 0x55c17186a90941) (w 0x18b428788c1008e 0x133c5db4047999e 0x18b411a80470012 0xfc157806d070e)) (q (w 0x6cc0dc80a91e6e 0x79c24380230376 0x1400382b70612 0x361c37e4009802e) (w 0x1e8c3d087a70f32 0xa43cc40238652 0x4643d187a10f4e 0x1b1c18c8083030e)))) (q (q (q (w 0x8c140824f02fa 0xcc0ab82b1003a 0xa60de853f03ce 0x333c0be824f04ed) (w 0xa406880810ae2 0xcc0ab82b101ca 0x14fc0f38a0b001e 0x5c0028007037a)) (q (w 0xc72014c0090016 0xac4011403f869a 0x32ac041803f02ae 0xe3c2b3803c8047) (w 0x4ea01ecf3706ae 0x61c1c68ccf09a6 0x20c1398573081a 0x55c0f980e5007a))) (q (q (w 0x9341278251032e 0x74505800b0046 0x5c29f81e7001e 0x8e00280070a1e) (w 0xf201fc11d1955 0x740228023023a 0x14fc0f38a0b001e 0x140038029037a)) (q (w 0x76004800b002e 0x641c783490755 0xde4077812309a6 0x55c17382e90c92) (w 0x1c004801d01aa 0x342864009802e 0x47c1498131056e 0x7601981fa801b)))))) (q (q (q (q (q (w 0x70c011cb3b006d 0xa60ab82b11742 0x79c00e800f0316 0x5c002800d0a7e) (w 0x14844f6400d8012 0x9341da809f07d2 0xd346fc836d0362 0x7600280071182)) (q (w 0x30c45383531701 0xed40418b17030a 0xd346fc801d001e 0x147c719400f9182) (w 0x3c126803e803b 0x345d085eb02ae 0x6f429f81e70012 0x8a006c017000a))) (q (q (w 0x2e840e1800d0562 0x2400281bd0a7e 0x140828028801b 0x34164811f0612) (w 0x27ca007c009002e 0xa0465580238106 0xa6680834d06ea 0x352200ec8c10039)) (q (w 0x746998ba1199e 0xac41728649095a 0xc24680802902ae 0x3400782c9023e) (w 0x5c00280070012 0x1d5c01183c08013 0x360048151028e 0x34016895b0121)))) (q (q (q (w 0x2d52004c009028a 0x240f18f370062 0x291a004c005002e 0x14fc4d6838f0032) (w 0x140038009037a 0x240f0829a8013 0x33b2002c005000e 0x1e9c402880b18a6)) (q (w 0xc5403d879e800f 0x194425807d19b2 0x652004c2891d92 0x187436187650082) (w 0x336433a81ad011e 0xd841ae807d04d2 0x19400482891d92 0x24c20782d509ea))) (q (q (w 0x169c093855903da 0xb52004c209000a 0x2fc05180c9080a 0x8240028009001b) (w 0x61c02981848013 0x5e0fc8b84801f 0x318c11b85cf035a 0xa2403e811f0b8e)) (q (w 0x174400b81768033 0x6405f800d000e 0x7ec04a80d70eca 0xd3416c807d0f1a) (w 0x13d4425828900ca 0x26400480050a82 0x35c3774007800a 0x26104826303f6))))) (q (q (q (q (w 0xbd440280ff0305 0x41c67482671086 0x1a0c04a884b061a 0x5e032828900fa) (w 0xc3434180950012 0x194083807d069a 0x261448ce91096 0xc5c3cc81e50381)) (q (w 0x1bf40418c2b004a 0x1e9c3e586830512 0x150400487550f36 0x6634781588013) (w 0x763ff80d91009 0x1bbc10480d703f5 0x25400e81cb1086 0x1f43c6834d061a))) (q (q (w 0x33a44258065020e 0x31c61540238512 0x24ec1318bfb0106 0x3243d086831486) (w 0x1e7c012c7a71786 0x2401187550f36 0xc3417c40098c6a 0xd841144023856a)) (q (w 0x1d943488af506ea 0x7041e885bf08be 0x3a2404a808f062e 0x203c2d3800f0106) (w 0x1fcc3b787cb0e1e 0x4940e7819a8053 0xa4016c027100e 0x20044078ed70046)))) (q (q (q (w 0x243b787f30f46 0x1c31a80050a82 0x301c2a48176800f 0x3c1928115050a) (w 0x674011818719ae 0xc623782988013 0xbf2007ce45001d 0x8c47c8aeb0ef6)) (q (w 0x26c53787cf0eba 0xee40fa4023811e 0xc54723892f0c7e 0xad418782f88067) (w 0x8340af822e806f 0x2fec0e48257042a 0x1ddc3fd880b0a7a 0x6b201ec1cb006e))) (q (q (w 0x33b426b81c90a92 0x45410a820d0a7a 0x391472f800f064a 0xde0e58037030e) (w 0x36a201fc46f08b1 0x4540fb821509de 0x61c66b8e5f064a 0x2da020c1cb0abe)) (q (w 0x187419283151c86 0x2f201bc037012a 0x67c01b404588de 0xf418a82fd05f2) (w 0xc43ec40378396 0x1c441c780830136 0x20243e588f10082 0xdc3fb8773066e)))))))) (q (q (q (q (q (q (w 0xa1401940318be2 0x200c402861d11f2 0x17c401887670fd6 0x1441294031800a) (w 0x8142da801b0bae 0xc401d401b9cbe 0x2cea019c007037a 0x339201bc0050396)) (q (w 0x72c2af8d6b03f2 0x10dc609803e807b 0x1f4c059870a807f 0x102023c09b0112) (w 0x3e722800f0a7a 0x14f438680450955 0xafc3b286dd007a 0x17c408c8037033e))) (q (q (w 0x1404480830c6a 0x3dd40bb801a806f 0xbf417f80df05a6 0x1d7429e81190306) (w 0xdc3ea87db0f9e 0x72c00780950136 0x6e00286350be2 0x36cc0fd800b07cd)) (q (w 0xa7c306838704aa 0x335423782a308f6 0x22402387d30e16 0x6c4f980830136) (w 0x1c01981bd000a 0xe4c01087948037 0x10dc23e8ef90f32 0x36c06082810c1e)))) (q (q (q (w 0x1f2c37e8187030a 0x1e5c61587550f36 0x2d43e586fd0166 0x1d542f882b915f6) (w 0x189430940378f36 0x1063cd8237038e 0xec40fb84ef0b11 0x2fec603826b0042)) (q (w 0x10405a864a808b 0x6141928839008a 0x1d5431a85f1030e 0x2f0c3cf82310f4e) (w 0x11bc06240418f42 0x11e0418c2b124e 0x1e9c01b87a10082 0x14019801b0f3e))) (q (q (w 0xb22003c0070a82 0x72c014401b823e 0x6c10480171002 0x1400382d10a82) (w 0x6600c866e802f 0xf4476485bf038d 0x6c0e083610412 0x30ac49383170f4e)) (q (w 0x33a43418083011e 0x1d543cd879f0f46 0x1c1688541002e 0x4641174017800a) (w 0x72c67685490af6 0x2fc00682d50037 0x6c0478018801b 0x3b24004807d0476))))) (q (q (q (q (w 0x33a442580650622 0x203a004c1cb0512 0x243b787f3005a 0xb440e5800d0c6a) (w 0x212c18a801c8013 0x1d9c400828919d2 0x36842da40098012 0x368c131838f086e)) (q (w 0x36041816512ce 0x1e6c3cf80250f45 0x1400b80090eaa 0x43c3fa4009800e) (w 0x8540e2815e802f 0x9a41358187041a 0x6b450887648033 0xddc1ba831106c2))) (q (q (w 0x1c2c2378299071e 0x20c04d80890fa6 0x1d9c16880050032 0x1d9200cc8050fd6) (w 0x2bd44f98261002e 0x2400382d10032 0x1ffc3f58767000a 0xc8c0ac4019837a)) (q (w 0x1a4436f803d0a7a 0x5c04a845f09de 0x67431a81cb0be2 0x644218cd7009e) (w 0x240de8031000a 0x2d3c61d855e8037 0x25404782850506 0xb440dd8017001e)))) (q (q (q (w 0x6c14081cb0be2 0x2400380310c6a 0x3e0028019037a 0x8541068325038d) (w 0x5e134826b030e 0x71a00cc0470f41 0xb4431a80450506 0xec3cd87550be2)) (q (w 0x61400b83251072 0x1e6c1688019030e 0x3c3d08bc30f3e 0x1c0028009037a) (w 0x1c1c05b8710800f 0x1a004c0890dee 0x26942b1400f9492 0x98c12f85ff07a2))) (q (q (w 0x1e8c06485d11276 0x20c3d0879f1786 0x11bc05c40178f4e 0x1bf43cb8083002e) (w 0x1e7c6828951030a 0x6f40a2800f1786 0x27c2003c005000e 0x98447c400f8dba)) (q (w 0x5e04d87d90046 0x2dda00cc26105f9 0x1af43b28a11108a 0xc34032807d001e) (w 0xa244258ce90622 0x3a12007c405012a 0x1d200cc8e90032 0x3a243ae87db1bc2)))))) (q (q (q (q (w 0x1c2ab89f30136 0x9b200dc1bd000a 0x5c4f9401d82ee 0x14fc003801b07fa) (w 0x3a00bc1bd000a 0x1f92007c005081e 0x2e0416a87210566 0x604032800f1b8e)) (q (w 0x103c2ab800512b6 0x3e003801713e6 0x20bc1cf8c5b0d49 0x562538015075e) (w 0x1438985bd0031 0x46420780148037 0x2200ac095011e 0x6c00c8191105e))) (q (q (w 0x2540448015005e 0xff42ab81870106 0x6f429f8119001e 0x3e0028007002e) (w 0x9643cc8a3b0021 0x1cd457386ec8023 0x1e943cd8755027e 0x1e9c3cb853f07fa)) (q (w 0x5404e8798802b 0x1461581bd0022 0x1392008c00f000e 0x112c27384af06f6) (w 0x263c27989650766 0x1e9c008840f0f36 0x1e6200ac5a7001e 0x3c3d380150272)))) (q (q (q (w 0x1c8422580ce802b 0x1e644c783a709e6 0x103c3cd87550aae 0x4e43d087a70f46) (w 0x443d387a3002a 0x37f2008c00f000e 0x1e6443d8d630446 0x6bc09c8ae50f4a)) (q (w 0x1e9c00885f1037a 0x140038557001e 0x3e1448e5c800f 0x45c4068ae71075) (w 0x69403380119ba6 0x560328e5d16ea 0x19a00bc2b31701 0x4f200cc28900fa))) (q (q (w 0xa6c15981c316e2 0x364674401b800a 0x1f6c6f287d51096 0x1c2ab800f0eba) (w 0x8e31a81bd000a 0x275c4fd86230aa5 0x3bdc2288f7506ca 0x212c674890f0a7a)) (q (w 0x1d743ed87cd0faa 0xa2400787d30f9e 0x6f400280070046 0x27ec18f83648047) (w 0x1f544258ce903ba 0x1f6c3e687d91db2 0x8c00787cf0eba 0x8e0de8005000e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,9150620989089882620001),(2,46),(3,182),(4,74958714041376030335295494),(6,4198758403601505311053295544295439),(7,100612897890351),(8,5030631826778083766397451246985239),(10,74962256293694515364618287),(11,9187559536322715451419),(12,62127708954658),(13,9187491971885494935665),(14,2170465431316355640515320705302534),(17,131956429406321),(19,1080992568865325155),(21,13893034119),(26,136903090692231),(28,1008874494372904994),(31,8892272009652732035087),(33,68009715026031669142495374),(34,163354147484464308729742474721605424627722),(37,9187532517477823815758),(43,136355549249564),(45,29620675063131396840243215),(46,8855085728705661911054),(49,128653330300942),(50,16106512419),(54,8523350638984000815243),(57,247603725700723652258024210438),(59,1121528814071767246),(66,579425455531345966751113904162),(80,2535548817784198423388617460539426),(88,1035928528602734689),(91,309521583516948913874618408966),(93,131957099724879),(97,8389435452),(101,647179),(105,12282405043),(108,2535598340221989761005131152097314),(116,846771298080284719),(120,544992186472194082),(132,614090803558139193378997846158),(141,8892384613398117736590),(148,30831298185879832955576330),(149,128658296324175),(151,1013424279260496014),(163,10537361547),(165,136905372786737),(172,1342130966025822218),(173,1378131176279400466),(196,2434168959531839468935591106019362),(208,12282175635),(212,9150666051473898553478),(222,235),(223,136354475245657),(227,255045873156951779398740230154),(233,10847144912192706764806),(244,1035920284480225327),(256,100615112966278),(257,5963280979563838061115823297224710),(261,8892344041413414363183),(263,1085491220019650705),(265,168229104672791),(277,103366375325843),(290,136355147006072),(301,4868226487533263457290449174183983),(317,927827845304074318),(333,16711606438),(345,136904298438801),(353,16322417255883433553510406),(365,1342132619454013450),(379,100617327558790),(406,9150666050926625734753),(409,74962293200719307437891782),(411,1117021365884354659),(458,1085491219214500000),(465,136349105930256),(483,136354475475095),(498,9187564044321865908271),(504,1035928531555909679),(513,136354475212893),(553,579418808837617502599097942063),(581,827442),(585,9150666051479267770566),(590,465519862336850895076083253388),(619,1823976541990764550),(662,53331616178190),(671,1917155),(695,30831298185879832955666442),(696,123709890822301),(710,1085496168560730313),(734,1085491219147202705),(800,299615343193583924726896984098),(833,508961736628649998),(836,3186983),(839,3186987),(842,3350827),(844,3186995),(849,113260167282749),(896,1013427028039540881),(912,459420493540507670),(943,927821796849270862),(946,1823983689890152463),(952,544999333566062641),(958,128108541304966),(961,1040455772629557383),(965,101),(966,450386354170511374),(990,1837523630058840140),(997,54978735783953),(1047,180243),(1052,58830448975883),(1061,7583760431),(1073,109962371203209),(1102,128653330300989),(1105,1053968771675086944),(1127,68727597662268),(1135,8389599282),(1153,113257818792014),(1192,5301985306),(1255,1085496168627699916),(1262,68726658031645),(1263,1024029),(1277,563013732679901276),(1288,573459),(1302,16712007860),(1321,68727597793372),(1367,7785504871),(1395,8389599285),(1396,8389361717),(1397,14315123789751940145186),(1402,14905419600110645796898),(1406,8389599330),(1466,5301985302),(1474,62129655578671),(1517,1121528814071316649),(1524,544997684567400495),(1539,58830852251686),(1581,35),(1595,128100286128166),(1601,131949516464240),(1641,876555),(1648,43435675926575),(1652,7583793199),(1665,56825417187140971892138077),(1670,68727597793340),(1674,66526963687497),(1676,127005875183751),(1677,16949685328359529442341665865445228578),(1691,1085497267669303441),(1741,113259899224111),(1768,277330306866150144393750110242),(1769,131949717233711),(1776,1080992567254687822),(1800,1269852),(1819,5301985309),(1826,3154403342),(1832,100608535552014),(1835,1121528264047009959),(1838,100610615935023),(1842,1080992568462647392),(1860,1080977167783157775),(1873,123153624801369),(1892,62125561430054),(1893,13825704014),(1900,136353267228750),(1927,68727060422685),(1964,132505110781977),(1973,1080943082922696718),(1991,126454307012669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2494784 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x6f401180bb0fad 0x397400d8eca8047 0x8c00280070512 0x27ec13d8d028037) (w 0x240c3ed86a30ebe 0x1c8c0d081911a32 0x33a43818321069a 0x1f643ea87cb1096)) (q (w 0x1c00787cf0eba 0x6c01181bd000a 0x1f646f08be8801f 0x3c03280190fa6) (w 0x3e0de80050036 0x1402e801712a1 0x543eb876f0fe6 0x563eb87f3000a))) (q (q (w 0x203400ccc830c25 0x9c02e8951002e 0x1dbc74487d7002a 0x1c011800f0fe6) (w 0x1da007c1bd000a 0xa6a00ac00f037a 0x6e41c80450386 0x8e3f1852d0109)) (q (w 0x6a012c1bd0255 0x31dc011401b8a7a 0x34c0e1848b145a 0x94183829b0562) (w 0x6f45ba81031c8a 0x74c00e40238136 0x761428aeb0d12 0x6f4011804b0f99)))) (q (q (q (w 0xacc4ee87488047 0x6f440287ff0e16 0x1c341598062804b 0x9400d80050136) (w 0x397406d82871c8a 0x26c31a8b7512a2 0x6e00285f1037a 0x1f2c38182b31d95)) (q (w 0x8c00d87cf0eba 0x3c0038005002a 0x135c3448202802b 0x39141428af515d6) (w 0x233c06180a08037 0x34546e8863f06de 0x1852011c61d15ce 0x56c670826d0b5a))) (q (q (w 0x7434c8021003e 0xc6c00e402195d6 0x202c7518641022e 0x39143fd87e91022) (w 0x45c00e40258136 0x8c3ee87e30053 0x3974012824515ce 0x2dd44a880db1c8a)) (q (w 0x542f882ef037a 0x26c003800f0aae 0x5641364023800a 0x1a3c000801f004b) (w 0xa0c06d8aeb0036 0xb600a82448003 0x1c4c10581911b35 0x140118e5d050e))))) (q (q (q (q (w 0x2011c007001e 0x82017ce450fde 0x30a010c09b1c8a 0xbc01085490ee2) (w 0xb40118ae70c3a 0x2dd44a88e5d01b6 0x1404d855705de 0x237a011c007037a)) (q (w 0x61c04a80b701be 0x16ac529402d8306 0x7c30a84f304da 0x60406d801d02b6) (w 0x185a00fcaeb0d32 0x1d940c2402f81ba 0xb40178af5003e 0xc604a80b6803f))) (q (q (w 0xbc00f80338f1a 0x6f43ea8ae7005a 0x1f3c2ab82ef000a 0x543ec89030eba) (w 0x7e00380230fb6 0x173c0c786a31a19 0x11f43ed8d37072a 0xdc1408032806f)) (q (w 0x1f2c0168703005e 0x240c3ed801f0f9a 0x8c3e7875d0fb2 0x7e00a800f000a) (w 0x20143fd877701e1 0x7c00a87db1022 0x1e3457380008047 0x672287eb1006)))) (q (q (q (w 0xc574801300e5 0x4e3fb87e70806 0x4c23e818f0729 0xa0471b80cb0e9e) (w 0x1fdc3e5878d0e22 0x254406d81451c8a 0x4e002809b16ea 0x2bac0e3868f0049)) (q (w 0x96722878d0506 0x122c2ae839b0585 0x32c01285490a8e 0x36c000801315ce) (w 0x26c5ba89511c8a 0x62d3800505de 0x2b9c0c281530049 0xc4009c02d005e))) (q (q (w 0x1f6476c802d005e 0x43e987cf0eba 0xdca000c0050b4e 0xd7434e86150426) (w 0x7340e384d70c4a 0x1e3441c8283008a 0x1fdc4048803066e 0x254406d809b1c8a)) (q (w 0x843c6402596ea 0x26c72287eb0ffe 0x865ba895101b6 0x18747228aaf0025) (w 0x20e40e682c28027 0x151c3f7848b180e 0x2b9c01080130a92 0x391406d80250c3a)))))) (q (q (q (q (q (w 0x8604d8b7512a2 0x4c016802f0061 0x1f3c3ae87d91db2 0x8c00080210fa6) (w 0xbbc0028015003e 0x600785f1000e 0x1fca007c1290fc9 0x4e2a4854b170a)) (q (w 0x155c2798ae90051 0x61c0c280db0026 0x374c40380170fca 0x61472886831ed6) (w 0x14009806505de 0x5e088882e802b 0x8340c485ab00b6 0xb6414d81c31d92))) (q (q (w 0x202c6e9884b19d2 0x19431a82ef101e 0x147c34a87bc803f 0x176432c82db1cca) (w 0x1c340c48d1b0566 0xb6406c8361113a 0x18d44258ce90512 0x1d32010c0050026)) (q (w 0x1c3c00782b313be 0x54047801f0042 0x1403280130f96 0x562ab840f05de) (w 0x46a00fc14b1ca1 0x7c0418089007e 0x6f400280150b16 0x7a200ac0070002)))) (q (q (q (w 0xd4002829b1cae 0x2f6c0f4829a803f 0x860028e510502 0xfc08d83e50535) (w 0x7c01080830112 0x401a8005002a 0x1e3200ac1bd000e 0x6143c586830022)) (q (w 0x460028065030e 0xbdc0d083c7060d 0x195c273401f8352 0x12ac2528181037e) (w 0x1b41c18493071e 0x8604183a30c2e 0x7c01080170585 0x3c4258ce905b2))) (q (q (w 0x254047840f05de 0x1e0c008878b0112 0x1429f80650aae 0xc144318452801f) (w 0x6a417b81a10456 0x42c399401f800a 0x15c0c88f0f0956 0x7c0368701025e)) (q (w 0xd3416183a308da 0xbbc4258ce905b2 0x28441d08095011e 0x20c0078109071e) (w 0x1943c180110112 0x203a00fc0050a7e 0x284400f880d016e 0x1e2c0078109071e))))) (q (q (q (q (w 0x1940088083012a 0x400281bd0a7e 0x32007c015000e 0x1f9c45186830512) (w 0x4c3f087e50fc6 0x63c021872a8023 0x200c3858f8f0642 0x202c29e800c8027)) (q (w 0x6d4074400d9022 0xbdc100830707e2 0x96c24e401f800a 0x140c7806f0086) (w 0x22005c1470016 0x7a004c095002e 0x3c3c02b80090016 0x20c1a68013001a))) (q (q (w 0x1a0c4258ce90512 0x19419680110f96 0x2600281bd0f16 0x2440680270031) (w 0x400a800f037a 0x1c000802b000e 0x20443bb80388013 0x61400d878c8017)) (q (w 0xb40888117016e 0x743c6400d95ce 0x2ba408881170302 0x1f9c20187210ade) (w 0x3e66988110ee6 0x3c2c68571041d 0x1f2c38889df0e9e 0x143b988091022)))) (q (q (q (w 0x2a007c78b0aae 0x4662d878b001a 0x1c4c7ac85bd0e65 0x1f2c008800d08d6) (w 0x143c5800f18b6 0x6f42ab840f05de 0x40048015000e 0x100c7088002800b)) (q (w 0x228c57e40038fce 0xac00580030162 0xe044e740038f16 0x11ac199877d0752) (w 0x140de802b0006 0x5400080070012 0x0 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h16 h31 h32 h43 h45 h55 h57 h59 h61 h64 h79 h92 h95 h96 h97 h107 h109 h119 h123 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u41 := (R u57 (R u45 (R u43 Z2076 43) 45) 57)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2494784 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4154,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1008 82),(R u98 Z1942 98),(R (R (R Z2884 u55 55) u64 64) u184 184)⟩,⟨(R Z298 u66 66),Z1182,Z2060,Z3491⟩,⟨(R Z510 u66 66),Z1381,Z2343,Z3904⟩,⟨(R u15 Z735 15),(R u98 Z1735 98),Z2664,Z4022⟩⟩,⟨⟨(R u1 Z103 1),Z1052,Z1988,(R u57 Z2969 57)⟩,⟨Z330,Z1218,Z2166,Z3582⟩,⟨(R (R Z560 u79 79) u107 107),(R u32 Z1413 32),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3926⟩,⟨(R u18 (R u1 Z840 1) 18),Z1778,Z2696,Z4045⟩⟩,⟨⟨Z184,(R u18 Z1089 18),Z2017,(R (R (R Z3094 u59 59) u64 64) u188 188)⟩,⟨Z389,(R u57 Z1254 57),Z2235,Z3661⟩,⟨(R Z616 u92 92),Z1493,(R (R Z2538 u97 97) u121 121),Z3949⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),Z2745,Z4088⟩⟩,⟨⟨(R u65 Z231 65),Z1135,Z2040,(R (R (R Z3201 u61 61) u64 64) u190 190)⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),(R Z2273 u107 107),Z3810⟩,⟨(R (R Z667 u79 79) u109 109),(R u32 Z1515 32),(R (R (R Z2619 u55 55) u59 59) u179 179),Z3999⟩,⟨Z961,Z1882,Z2778,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4160,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,(R u98 Z1949 98),(R (R Z2906 u119 119) u128 128)⟩,⟨(R u15 Z308 15),(R u32 Z1191 32),Z2117,Z3498⟩,⟨(R u15 Z518 15),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2368,Z3911⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1740 98),Z2673,Z4028⟩⟩,⟨⟨(R u65 Z117 65),Z1063,Z1999,Z2978⟩,⟨Z342,(R Z1230 u96 96),(R (R (R (R u43 Z2195 43) u47 47) u59 59) u171 171),Z3602⟩,⟨Z565,Z1453,Z2465,Z3933⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1796 u97 97) u107 107),Z2706,Z4051⟩⟩,⟨⟨Z194,(R u82 Z1108 82),Z2021,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨Z399,Z1267,Z2241,Z3691⟩,⟨(R u45 (R u15 Z622 15) 45),(R Z1497 u95 95),(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨Z926,(R u98 Z1838 98),(R Z2749 u119 119),Z4099⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2044,Z3318⟩,⟨(R u65 Z446 65),(R u82 Z1332 82),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3823⟩,⟨Z698,Z1534,Z2636,Z4006⟩,⟨Z966,Z1905,Z2795,(R Z4140 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4167 u126 126),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1037,Z1959,(R Z2911 u128 128)⟩,⟨(R u15 Z315 15),(R u32 Z1199 32),(R u98 Z2145 98),Z3521⟩,⟨(R u43 (R u15 Z525 15) 43),(R u32 Z1399 32),(R (R Z2379 u109 109) u126 126),Z3916⟩,⟨Z821,(R u43 Z1751 43),Z2681,(R Z4033 u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z1071,(R Z2008 u119 119),(R (R Z3013 u121 121) u126 126)⟩,⟨Z363,Z1235,(R u43 Z2226 43),Z3635⟩,⟨Z598,(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2482 u128 128),Z3938⟩,⟨(R u82 Z902 82),(R u34 Z1802 34),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4058⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1115 82),Z2028,(R (R (R Z3175 u109 109) u121 121) u126 126)⟩,⟨Z403,Z1288,Z2262,Z3771⟩,⟨(R u15 Z632 15),(R u32 Z1502 32),(R u98 (R u82 Z2583 82) 98),(R Z3960 u126 126)⟩,⟨Z938,Z1852,Z2755,Z4107⟩⟩,⟨⟨Z277,Z1158,Z2051,Z3325⟩,⟨Z486,Z1343,(R u45 Z2331 45),Z3868⟩,⟨Z713,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R Z2645 u119 119) u123 123),Z4010⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),Z2859,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1044,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R (R (R u57 (R Z2938 u41 41) 57) u59 59) u61 61) u185 185)⟩,⟨Z319,Z1211,(R u98 Z2158 98),Z3553⟩,⟨(R u43 (R u15 Z531 15) 43),(R u32 Z1406 32),Z2435,Z3921⟩,⟨(R (R Z828 u79 79) u96 96),(R u43 Z1764 43),Z2692,Z4041⟩⟩,⟨⟨Z139,(R u18 Z1077 18),Z2013,Z3087⟩,⟨(R (R Z379 u16 16) u136 136),(R u57 Z1245 57),(R u43 Z2230 43),Z3642⟩,⟨(R Z612 u92 92),Z1482,(R Z2487 u128 128),Z3943⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),Z2734,Z4063⟩⟩,⟨⟨(R u65 Z221 65),Z1126,Z2032,Z3197⟩,⟨(R u1 Z411 1),(R u18 Z1299 18),Z2268,Z3794⟩,⟨(R u45 Z638 45),Z1509,Z2597,Z3985⟩,⟨Z950,(R u45 Z1867 45),Z2767,Z4112⟩⟩,⟨⟨Z288,(R (R Z1177 u95 95) u119 119),Z2055,Z3382⟩,⟨Z498,(R (R (R Z1363 u31 31) u59 59) u155 155),(R u45 Z2336 45),Z3899⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),Z2653,(R Z4016 u126 126)⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2878,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4156,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1009 82),(R u98 Z1943 98),Z2897⟩,⟨Z300,(R u32 Z1184 32),Z2063,Z3493⟩,⟨Z512,(R (R Z1388 u92 92) u95 95),Z2345,Z3906⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1736 98),Z2665,Z4025⟩⟩,⟨⟨(R u1 Z104 1),Z1053,Z1991,(R u57 Z2971 57)⟩,⟨Z332,Z1224,(R u43 Z2179 43),Z3585⟩,⟨(R (R Z561 u79 79) u107 107),Z1418,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3928⟩,⟨(R u82 (R u65 Z859 65) 82),Z1779,Z2697,Z4046⟩⟩,⟨⟨Z185,(R u18 Z1094 18),Z2018,(R (R (R Z3096 u59 59) u64 64) u188 188)⟩,⟨Z392,Z1256,Z2236,Z3670⟩,⟨(R Z617 u92 92),(R Z1494 u95 95),(R (R Z2539 u97 97) u121 121),Z3952⟩,⟨Z917,(R u98 Z1829 98),Z2746,Z4091⟩⟩,⟨⟨(R u65 Z232 65),Z1141,Z2041,(R u127 Z3255 127)⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),(R u45 Z2285 45),Z3813⟩,⟨(R (R Z668 u79 79) u109 109),(R u32 Z1516 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4000⟩,⟨Z962,Z1894,Z2779,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4161 u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,(R u98 Z1950 98),(R (R Z2907 u119 119) u128 128)⟩,⟨(R u15 Z309 15),Z1192,(R u34 Z2128 34),Z3500⟩,⟨(R u43 (R u15 Z519 15) 43),(R (R Z1393 u95 95) u123 123),Z2370,Z3912⟩,⟨Z814,(R u98 Z1742 98),Z2678,Z4029⟩⟩,⟨⟨(R u65 Z118 65),Z1064,(R Z2005 u119 119),Z2991⟩,⟨Z345,(R Z1232 u96 96),(R (R (R (R u43 (R Z2196 u41 41) 43) u47 47) u59 59) u171 171),Z3613⟩,⟨Z575,Z1455,Z2466,Z3934⟩,⟨(R u18 Z890 18),Z1799,Z2707,Z4053⟩⟩,⟨⟨(R u1 Z199 1),(R u82 Z1109 82),Z2025,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨Z400,Z1273,Z2242,Z3696⟩,⟨(R u45 Z628 45),(R Z1499 u95 95),(R u34 (R u18 Z2560 18) 34),Z3956⟩,⟨Z935,(R u98 Z1839 98),(R Z2750 u119 119),(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2045,Z3319⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),(R (R (R (R u45 (R Z2302 u41 41) 45) u47 47) u61 61) u173 173),Z3847⟩,⟨Z701,(R (R Z1548 u96 96) u126 126),(R (R Z2641 u119 119) u123 123),Z4007⟩,⟨Z967,(R u34 Z1906 34),(R Z2801 u126 126),Z4141⟩⟩⟩,⟨⟨⟨Z88,Z1038,Z1962,(R (R (R (R u57 (R Z2933 u41 41) 57) u59 59) u61 61) u185 185)⟩,⟨Z316,(R u32 Z1200 32),(R u98 Z2148 98),Z3524⟩,⟨(R u43 Z528 43),(R u32 Z1400 32),(R (R Z2380 u109 109) u126 126),(R Z3917 u126 126)⟩,⟨(R (R Z824 u79 79) u96 96),Z1752,Z2682,Z4034⟩⟩,⟨⟨(R u65 Z128 65),Z1072,(R Z2009 u119 119),(R (R Z3016 u121 121) u126 126)⟩,⟨(R (R Z374 u16 16) u136 136),Z1236,(R u43 Z2227 43),Z3637⟩,⟨Z600,(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2484 u128 128),(R Z3939 u126 126)⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4059⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1119 82),Z2029,Z3194⟩,⟨Z404,(R u18 Z1290 18),Z2265,Z3773⟩,⟨(R u45 (R u15 Z633 15) 45),(R u32 Z1503 32),(R u98 (R u82 Z2586 82) 98),Z3981⟩,⟨Z941,(R u45 Z1854 45),Z2756,Z4108⟩⟩,⟨⟨Z281,Z1161,Z2052,Z3327⟩,⟨Z488,Z1344,(R u45 Z2332 45),Z3895⟩,⟨Z715,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R Z2646 u119 119) u123 123),Z4013⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z2871,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1046,(R (R (R Z1983 u47 47) u55 55) u167 167),Z2965⟩,⟨(R u15 Z320 15),Z1212,(R u98 Z2160 98),Z3559⟩,⟨(R u43 Z532 43),(R u32 Z1407 32),Z2446,Z3922⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,Z2693,Z4042⟩⟩,⟨⟨(R Z165 u2 2),(R u18 Z1081 18),Z2014,Z3091⟩,⟨Z386,Z1247,(R u43 Z2231 43),Z3644⟩,⟨Z613,Z1490,Z2488,Z3944⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),Z2735,(R Z4064 u126 126)⟩⟩,⟨⟨(R u65 Z225 65),Z1129,Z2033,(R (R (R Z3198 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z417 1),(R u18 Z1303 18),Z2269,Z3797⟩,⟨Z650,Z1510,Z2610,Z3986⟩,⟨Z951,(R u45 Z1872 45),Z2768,(R Z4113 u126 126)⟩⟩,⟨⟨Z289,(R (R Z1179 u95 95) u119 119),Z2056,Z3385⟩,⟨Z501,(R (R (R Z1364 u31 31) u59 59) u155 155),(R u45 Z2337 45),Z3900⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),Z2654,Z4017⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),(R (R (R Z2880 u55 55) u64 64) u184 184),(R Z4151 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4157 u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),(R u98 Z1944 98),Z2898⟩,⟨(R u15 Z302 15),(R u32 Z1187 32),(R (R (R (R Z2111 u97 97) u107 107) u109 109) u121 121),Z3495⟩,⟨(R u15 Z513 15),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2348,Z3909⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1737 98),Z2670,Z4026⟩⟩,⟨⟨(R u65 Z115 65),Z1057,Z1993,(R u57 Z2972 57)⟩,⟨Z333,Z1227,(R (R (R (R u43 (R Z2191 u41 41) 43) u47 47) u59 59) u171 171),Z3586⟩,⟨(R (R Z563 u79 79) u107 107),Z1447,Z2462,Z3931⟩,⟨(R u82 (R u65 Z862 65) 82),Z1791,Z2699,Z4048⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1103 82),Z2019,(R (R Z3118 u123 123) u128 128)⟩,⟨Z395,Z1262,Z2239,Z3689⟩,⟨Z618,(R Z1495 u95 95),Z2541,Z3953⟩,⟨Z922,(R u98 Z1836 98),(R Z2747 u119 119),Z4093⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1150 u31 31) u151 151),Z2042,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),(R (R (R (R u45 (R Z2297 u41 41) 45) u47 47) u61 61) u173 173),Z3816⟩,⟨(R (R Z670 u79 79) u109 109),Z1525,Z2624,Z4002⟩,⟨Z963,(R (R Z1900 u97 97) u109 109),Z2782,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4163,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1027,Z1955,(R (R Z2909 u119 119) u128 128)⟩,⟨Z310,(R u32 Z1196 32),(R u34 Z2131 34),Z3505⟩,⟨(R u43 Z522 43),(R u32 Z1395 32),(R (R Z2376 u109 109) u126 126),Z3913⟩,⟨Z816,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2679,Z4030⟩⟩,⟨⟨(R u65 Z125 65),Z1065,Z2006,Z3007⟩,⟨(R Z348 u79 79),(R Z1233 u96 96),Z2223,Z3632⟩,⟨(R (R Z588 u16 16) u140 140),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2468,Z3935⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2719,Z4056⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1113 82),Z2026,(R (R Z3123 u92 92) u128 128)⟩,⟨Z401,(R Z1285 u121 121),Z2243,Z3756⟩,⟨(R u15 Z630 15),Z1500,(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨Z936,(R u98 Z1840 98),(R Z2752 u119 119),Z4105⟩⟩,⟨⟨Z244,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2046,Z3321⟩,⟨(R u65 Z450 65),(R Z1337 u92 92),Z2329,Z3854⟩,⟨Z702,(R (R Z1552 u96 96) u126 126),(R (R Z2642 u119 119) u123 123),Z4008⟩,⟨Z970,(R u34 Z1910 34),(R Z2804 u126 126),Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1039,Z1971,(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185)⟩,⟨(R u15 Z317 15),(R u32 Z1202 32),(R u98 Z2154 98),Z3525⟩,⟨(R u15 Z529 15),(R u32 Z1401 32),(R u127 Z2416 127),Z3918⟩,⟨(R (R Z826 u79 79) u96 96),(R u43 Z1754 43),Z2690,Z4036⟩⟩,⟨⟨(R u65 Z129 65),Z1074,(R Z2010 u119 119),Z3071⟩,⟨(R (R Z377 u16 16) u136 136),(R u57 Z1239 57),(R u43 Z2228 43),Z3639⟩,⟨Z604,Z1478,(R Z2485 u128 128),Z3941⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4060⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1120 82),Z2030,Z3195⟩,⟨Z405,(R u18 Z1293 18),Z2266,Z3774⟩,⟨(R u45 (R u15 Z634 15) 45),(R u32 Z1504 32),(R u98 (R u82 Z2587 82) 98),Z3983⟩,⟨Z948,(R u45 Z1860 45),Z2757,Z4109⟩⟩,⟨⟨Z283,Z1167,Z2053,Z3328⟩,⟨Z491,Z1349,(R u45 Z2333 45),Z3896⟩,⟨Z718,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2647,Z4014⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),Z2872,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1048,(R (R (R Z1984 u47 47) u55 55) u167 167),(R u57 Z2966 57)⟩,⟨Z323,Z1214,(R u98 Z2161 98),Z3560⟩,⟨Z541,(R u32 Z1411 32),(R (R (R Z2456 u47 47) u64 64) u176 176),Z3923⟩,⟨(R u18 (R u1 Z836 1) 18),(R u43 Z1766 43),Z2694,Z4043⟩⟩,⟨⟨Z172,(R u18 Z1083 18),Z2015,(R (R (R Z3092 u59 59) u64 64) u188 188)⟩,⟨Z387,(R u57 Z1248 57),(R u43 Z2232 43),Z3649⟩,⟨(R Z614 u92 92),Z1491,(R u57 Z2499 57),Z3945⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),Z2736,Z4079⟩⟩,⟨⟨(R u65 Z226 65),Z1130,Z2034,(R (R (R Z3199 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z420 1),(R u18 Z1305 18),(R Z2270 u107 107),Z3799⟩,⟨Z652,(R u32 Z1513 32),(R (R (R Z2615 u55 55) u59 59) u179 179),Z3993⟩,⟨Z952,Z1875,Z2773,Z4133⟩⟩,⟨⟨Z293,(R (R Z1180 u95 95) u119 119),Z2057,Z3488⟩,⟨Z504,(R (R (R Z1366 u31 31) u59 59) u155 155),(R u45 Z2339 45),Z3901⟩,⟨Z722,(R u34 (R u1 Z1669 1) 34),Z2655,Z4018⟩,⟨(R u82 Z999 82),(R u98 Z1937 98),(R (R (R Z2881 u55 55) u64 64) u184 184),(R Z4152 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4158,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1021 u92 92),(R u98 Z1948 98),Z2904⟩,⟨(R u15 Z305 15),(R u32 Z1190 32),(R (R (R (R Z2116 u97 97) u107 107) u109 109) u121 121),Z3496⟩,⟨(R u15 Z517 15),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2349,Z3910⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1739 98),Z2671,Z4027⟩⟩,⟨⟨(R u65 Z116 65),Z1058,Z1997,Z2977⟩,⟨Z336,(R Z1229 u96 96),(R (R (R (R u43 (R Z2193 u41 41) 43) u47 47) u59 59) u171 171),Z3598⟩,⟨(R (R Z564 u79 79) u107 107),Z1452,Z2463,Z3932⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1794 u97 97) u107 107),Z2700,(R Z4049 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1107 82),Z2020,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨Z398,Z1264,Z2240,Z3690⟩,⟨(R u15 Z621 15),(R Z1496 u95 95),(R u34 (R u18 Z2551 18) 34),Z3954⟩,⟨Z924,(R u98 Z1837 98),(R Z2748 u119 119),Z4095⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2043,Z3317⟩,⟨(R u65 Z443 65),(R u82 Z1331 82),(R (R (R (R u45 (R Z2299 u41 41) 45) u47 47) u61 61) u173 173),Z3817⟩,⟨Z671,Z1532,Z2630,Z4005⟩,⟨Z964,(R (R Z1903 u97 97) u109 109),Z2783,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4164 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z1958,(R (R Z2910 u119 119) u128 128)⟩,⟨(R u15 Z314 15),(R u32 Z1197 32),(R u34 Z2134 34),Z3517⟩,⟨(R u15 Z524 15),Z1398,(R (R Z2378 u109 109) u126 126),Z3914⟩,⟨Z818,Z1746,Z2680,Z4032⟩⟩,⟨⟨(R u65 Z126 65),Z1069,(R Z2007 u119 119),(R (R Z3012 u121 121) u126 126)⟩,⟨Z353,(R Z1234 u96 96),(R u43 Z2224 43),Z3633⟩,⟨(R (R Z590 u16 16) u140 140),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2470,Z3936⟩,⟨(R u82 Z901 82),(R u34 Z1801 34),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4057⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1114 82),Z2027,(R u127 Z3165 127)⟩,⟨Z402,(R Z1286 u121 121),Z2261,Z3765⟩,⟨(R u45 (R u15 Z631 15) 45),(R u32 Z1501 32),(R u98 (R u82 Z2577 82) 98),Z3959⟩,⟨Z937,(R u98 Z1841 98),Z2753,Z4106⟩⟩,⟨⟨Z275,Z1156,Z2047,Z3323⟩,⟨Z455,Z1341,(R u45 Z2330 45),Z3866⟩,⟨Z704,(R u32 Z1617 32),(R Z2643 u119 119),Z4009⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),(R Z2805 u126 126),Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1043,(R (R (R Z1979 u47 47) u55 55) u167 167),(R (R (R (R u57 (R Z2935 u41 41) 57) u59 59) u61 61) u185 185)⟩,⟨(R u15 Z318 15),Z1205,(R u98 Z2157 98),Z3546⟩,⟨(R u43 (R u15 Z530 15) 43),Z1404,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3920⟩,⟨(R (R Z827 u79 79) u96 96),(R u43 Z1763 43),Z2691,Z4038⟩⟩,⟨⟨(R u65 Z130 65),Z1076,Z2011,Z3086⟩,⟨(R (R Z378 u16 16) u136 136),(R u57 Z1242 57),(R u43 Z2229 43),Z3641⟩,⟨Z606,Z1480,(R Z2486 u128 128),Z3942⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),Z2733,Z4061⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1121 82),Z2031,Z3196⟩,⟨Z406,(R u18 Z1297 18),Z2267,Z3793⟩,⟨(R u45 Z637 45),Z1506,Z2594,Z3984⟩,⟨Z949,(R u45 Z1866 45),Z2762,Z4110⟩⟩,⟨⟨Z287,(R Z1176 u95 95),Z2054,Z3357⟩,⟨Z497,Z1355,(R u45 Z2335 45),Z3898⟩,⟨Z719,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2652,(R Z4015 u126 126)⟩,⟨(R u18 Z983 18),(R u34 Z1923 34),Z2875,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1051,Z1986,(R u57 Z2968 57)⟩,⟨Z329,Z1215,(R u98 Z2163 98),Z3561⟩,⟨Z546,(R u32 Z1412 32),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3924⟩,⟨(R u18 (R u1 Z838 1) 18),Z1769,Z2695,Z4044⟩⟩,⟨⟨Z175,(R u18 Z1087 18),Z2016,(R (R (R Z3093 u59 59) u64 64) u188 188)⟩,⟨Z388,(R u57 Z1251 57),(R u43 Z2233 43),Z3651⟩,⟨(R Z615 u92 92),Z1492,Z2511,Z3947⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2744,Z4085⟩⟩,⟨⟨(R u65 Z227 65),Z1132,Z2039,(R (R (R Z3200 u61 61) u64 64) u190 190)⟩,⟨(R u1 Z423 1),(R u18 Z1306 18),(R Z2271 u107 107),Z3800⟩,⟨(R (R Z666 u79 79) u109 109),(R u32 Z1514 32),(R (R (R Z2616 u55 55) u59 59) u179 179),Z3994⟩,⟨Z960,Z1881,Z2776,Z4134⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1181 u95 95) u119 119),Z2059,Z3489⟩,⟨(R Z509 u66 66),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2341,Z3902⟩,⟨Z723,(R u34 (R Z1729 u2 2) 34),Z2656,Z4020⟩,⟨(R u82 Z1000 82),(R u98 Z1938 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
