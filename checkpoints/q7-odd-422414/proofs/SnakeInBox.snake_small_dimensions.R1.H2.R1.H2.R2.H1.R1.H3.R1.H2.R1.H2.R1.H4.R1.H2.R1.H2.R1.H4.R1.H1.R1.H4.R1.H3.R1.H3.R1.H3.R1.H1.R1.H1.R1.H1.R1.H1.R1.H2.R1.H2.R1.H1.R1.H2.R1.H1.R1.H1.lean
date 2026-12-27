import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2494784 : Store4 := (node (node (node (node (node (lf 90119) (lf 11611234445) (lf 1728658) (lf 3162407)) (node (lf 918828892453707914) (lf 4094107701) (lf 15034212558) (lf 102266795671606)) (node (lf 10256632912558071889926) (lf 8389107765) (lf 59380809351210) (lf 10256632912558071889926)) (node (lf 56628003282983) (lf 6241787981) (lf 8389566549) (lf 56628003282983))) (node (node (lf 11208302727) (lf 26391433527310) (lf 1777753) (lf 3342661)) (node (lf 96216999387271) (lf 30790016974886) (lf 1013431976446263456) (lf 1884262)) (node (lf 972865490711134344) (lf 458800) (lf 62129722712109) (lf 972865490711134344)) (node (lf 819750800968704134) (lf 43985767317518) (lf 66528238960696) (lf 819750800968704134))) (node (node (lf 110511187435657) (lf 7583703087) (lf 1117015867454554312) (lf 3342709)) (node (lf 6493974569610265067656) (lf 8120639541) (lf 1044962122311188646) (lf 6493974569610265067656)) (node (lf 414364153013288972) (lf 1646665) (lf 139104127393965) (lf 414364153013288972)) (node (lf 1044931881915957384) (lf 999912930287337614) (lf 68727262249052) (lf 1044931881915957384))) (node (node (lf 10403045515) (lf 1080961228892078224) (lf 53332555767837) (lf 113259898847256)) (node (lf 12013723795) (lf 102816351084699) (lf 132506789404841) (lf 12013723795)) (node (lf 213006) (lf 8560262142083443769480) (lf 132506990739664) (lf 213006)) (node (lf 129204361715851) (lf 132505178595529) (lf 2048222) (lf 129204361715851)))) (node (node (node (lf 1204363) (lf 15906250925) (lf 7852433491) (lf 3162419)) (node (lf 3154255887) (lf 12685058227) (lf 6510313552) (lf 126456320278586)) (node (lf 100065692762246) (lf 95509714816837451367415836) (lf 138004616011979) (lf 100065692762246)) (node (lf 56628003266567) (lf 7315496973) (lf 139104933028021) (lf 56628003266567))) (node (node (lf 13355835527) (lf 97318524510351) (lf 66526963769417) (lf 3211609)) (node (lf 113811198697607) (lf 100617327796375) (lf 194620672491619) (lf 2064508)) (node (lf 3959644179) (lf 1745101) (lf 68727060930605) (lf 3959644179)) (node (lf 1384489) (lf 114912858300559) (lf 16712106216) (lf 1384489))) (node (node (lf 900812294115631238) (lf 7583703057) (lf 6174687306) (lf 83572547584016)) (node (lf 7674638256168252850312) (lf 94300641405253634983526424) (lf 1908841) (lf 7674638256168252850312)) (node (lf 121506572230805) (lf 5973352521) (lf 1135039063399170220) (lf 121506572230805)) (node (lf 32438747488267) (lf 62128917192783) (lf 139105067245789) (lf 32438747488267))) (node (node (lf 13624369291) (lf 3959873587) (lf 139103322218709) (lf 100066027552796)) (node (lf 99516339626131) (lf 846779546229620890) (lf 136905372803273) (lf 99516339626131)) (node (lf 123705863938193) (lf 7181295691) (lf 1085497268139327664) (lf 123705863938193)) (node (lf 1053937981860438154) (lf 132505178595473) (lf 3293443) (lf 1053937981860438154)))) (node (node (node (lf 1543626759) (lf 8707709976289488486540) (lf 7852433429) (lf 3211577)) (node (lf 5301723147) (lf 16443220149) (lf 123710025212065) (lf 1687630)) (node (lf 119307817394327) (lf 139100906021037) (lf 129207851638955) (lf 119307817394327)) (node (lf 96218610196615) (lf 13758980237) (lf 138555110105268) (lf 96218610196615))) (node (node (lf 7305658333200028598407) (lf 96768768688294) (lf 12691900403601361141784) (lf 3211625)) (node (lf 927837190347636870) (lf 12282282134) (lf 57181517660230) (lf 138553498501216)) (node (lf 483355) (lf 56630151012359) (lf 139104396091627) (lf 483355)) (node (lf 7046832169) (lf 122609439695047) (lf 16980599019) (lf 7046832169))) (node (node (lf 5033287691) (lf 132503030849705) (lf 1810525) (lf 113259361976336)) (node (lf 3422740499) (lf 32989308665898) (lf 66527500755017) (lf 3422740499)) (node (lf 6936696433977169445004) (lf 14564270279) (lf 62129454063665) (lf 6936696433977169445004)) (node (lf 10994736881380184383498) (lf 53331750395921) (lf 139104664395965) (lf 10994736881380184383498))) (node (node (lf 95117487743115) (lf 102816619602099) (lf 139103322218653) (lf 123155772080156)) (node (lf 810733705035423890) (lf 9224218816401005428890) (lf 1080992019110232232) (lf 810733705035423890)) (node (lf 123156108083344) (lf 113813212455051) (lf 7785431122) (lf 123156108083344)) (node (lf 7315234859) (lf 132506252353737) (lf 3162391) (lf 7315234859)))) (node (node (node (lf 4764917767) (lf 26941189316623) (lf 16443482325) (lf 3195205)) (node (lf 43433863536647) (lf 31339772796967) (lf 123709890896033) (lf 131955220676686)) (node (lf 720660063086346376) (lf 1135011022027194524) (lf 1126029664986939562) (lf 720660063086346376)) (node (lf 100617059360903) (lf 14832738445) (lf 66528306077753) (lf 100617059360903))) (node (node (lf 110510650499207) (lf 1450033) (lf 136904298930377) (lf 3244397)) (node (lf 114908697059465) (lf 3825655833) (lf 128108608643239) (lf 136355146301546)) (node (lf 102814874558603) (lf 127007486173319) (lf 139104127639725) (lf 102814874558603)) (node (lf 15637749927) (lf 8191291231262545068174) (lf 2072701) (lf 15637749927))) (node (node (lf 9597722763) (lf 797232803100295312) (lf 6510321693) (lf 128652524994576)) (node (lf 5570453523) (lf 103916399648939) (lf 13282196222757367775272) (lf 5570453523)) (node (lf 8117414155484147122316) (lf 14027399305) (lf 62129386946608) (lf 8117414155484147122316)) (node (lf 102815948431499) (lf 123709085573325) (lf 1139548161054572732) (lf 102815948431499))) (node (node (lf 95118293082253) (lf 102266662445202) (lf 1008927826794610844) (lf 136349911810076)) (node (lf 1677910023) (lf 4094124077) (lf 59930565173323) (lf 1677910023)) (node (lf 1482925) (lf 128656552321162) (lf 2007157) (lf 1482925)) (node (lf 7315365933) (lf 8855378520966094717072) (lf 3227941) (lf 7315365933))))) (node (node (node (node (lf 141838208024582) (lf 15906218155) (lf 1744981) (lf 3211559)) (node (lf 1171471) (lf 3825639445) (lf 1843297) (lf 1490998)) (node (lf 100615582834835) (lf 4094009373) (lf 59380809154602) (lf 100615582834835)) (node (lf 56628540153895) (lf 7315529805) (lf 8389566517) (lf 56628540153895))) (node (node (lf 13355786375) (lf 26391433494542) (lf 66526963769429) (lf 3162439)) (node (lf 113809185431687) (lf 30790016974870) (lf 1013430876934635680) (lf 1917034)) (node (lf 972865490711117960) (lf 178126521466952) (lf 68726792478797) (lf 972865490711117960)) (node (lf 1035927981531660455) (lf 43985767284750) (lf 66528238829624) (lf 1035927981531660455))) (node (node (lf 110512261177481) (lf 7583703085) (lf 1008925627771322520) (lf 3252619)) (node (lf 7674566190327676371080) (lf 3825541145) (lf 1044962122311188646) (lf 7674566190327676371080)) (node (lf 121506840682651) (lf 5436416071) (lf 1135039063399415980) (lf 121506840682651)) (node (lf 1400875) (lf 1712209) (lf 68727262249020) (lf 1400875))) (node (node (lf 11476787339) (lf 1466419) (lf 68725987057741) (lf 1245208)) (node (lf 12013756563) (lf 138001260109995) (lf 136904835915977) (lf 12013756563)) (node (lf 180238) (lf 1663051) (lf 132506990739632) (lf 180238)) (node (lf 129205167022219) (lf 114912858284177) (lf 3162371) (lf 129205167022219)))) (node (node (node (lf 9799024774) (lf 12684992653) (lf 6241853525) (lf 3277107)) (node (lf 5301739535) (lf 12148170901) (lf 6510280784) (lf 128655343566906)) (node (lf 1253401) (lf 103916399665309) (lf 138004616011947) (lf 1253401)) (node (lf 10846928735012546469894) (lf 14027432139) (lf 136905641074869) (lf 10846928735012546469894))) (node (node (lf 11208417415) (lf 97318524477583) (lf 53332287234073) (lf 3318163)) (node (lf 927820697673220230) (lf 100617260679318) (lf 1884387) (lf 126458870415456)) (node (lf 221203) (lf 14228750536) (lf 13429734148749316948012) (lf 221203)) (node (lf 3288670247) (lf 122609573945543) (lf 16712106200) (lf 3288670247))) (node (node (lf 900812294652502150) (lf 97318524526737) (lf 6174687258) (lf 85771570872336)) (node (lf 7674638256168252833928) (lf 1531963) (lf 66528037642343) (lf 7674638256168252833928)) (node (lf 121506572230797) (lf 7047094345) (lf 1974385) (lf 121506572230797)) (node (lf 58827831894059) (lf 53331750412305) (lf 139105067180253) (lf 58827831894059))) (node (node (lf 13624500363) (lf 3691405331) (lf 123709890928797) (lf 102265050841116)) (node (lf 99516339658901) (lf 1126003273486450858) (lf 136905372803241) (lf 99516339658901)) (node (lf 123705863905425) (lf 5302214667) (lf 7852548179) (lf 123705863905425)) (node (lf 1053944578930204810) (lf 132506252353741) (lf 3326211) (lf 1053944578930204810)))) (node (node (node (lf 2617368583) (lf 1433647) (lf 14832836821) (lf 3277117)) (node (lf 43433863536651) (lf 16443154581) (lf 123710025179345) (lf 123159127523406)) (node (lf 119307280507017) (lf 139100906021021) (lf 1126029664987136202) (lf 119307280507017)) (node (lf 127005338443943) (lf 14832771277) (lf 136355885252788) (lf 127005338443943))) (node (node (lf 9740205152083657170950) (lf 96768768688270) (lf 136904298930389) (lf 3309929)) (node (lf 360314359609671688) (lf 100617260679318) (lf 57181517660198) (lf 128658296356966)) (node (lf 3959644179) (lf 1468216364308684806) (lf 132507057873101) (lf 3959644179)) (node (lf 7046897705) (lf 122609439694991) (lf 16980598971) (lf 7046897705))) (node (node (lf 2885902347) (lf 132503030849681) (lf 6510321749) (lf 1179664)) (node (lf 5570224147) (lf 32989308665882) (lf 66527500754985) (lf 5570224147)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 62129655578704) (lf 8117288054694580748428)) (node (lf 102816082665643) (lf 62128917192777) (lf 139104127525053) (lf 102816082665643))) (node (node (lf 112709673787531) (lf 102816485367955) (lf 139103053717661) (lf 126454307012636)) (node (lf 954862087250813074) (lf 1126002723126591642) (lf 1117020816129196200) (lf 954862087250813074)) (node (lf 160532187676712) (lf 129206375243915) (lf 7785431090) (lf 160532187676712)) (node (lf 4094042157) (lf 123709085524113) (lf 3277079) (lf 4094042157)))) (node (node (node (lf 4765048839) (lf 25841409253391) (lf 14832803989) (lf 3227973)) (node (lf 5301985295) (lf 31339772796951) (lf 1013431976714764496) (lf 136353267253326)) (node (lf 7969714099905612644488) (lf 4094107697) (lf 1126029114627145898) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 15906480269) (lf 66528305946681) (lf 127005875364007))) (node (node (lf 92919001325703) (lf 3288719405) (lf 123709622395033) (lf 3309933)) (node (lf 114909770817679) (lf 8120639543) (lf 128108608413863) (lf 138554169589866)) (node (lf 85772310036618) (lf 126457663258823) (lf 139104396091597) (lf 85772310036618)) (node (lf 11879653513) (lf 936862535504150670) (lf 68727329366109) (lf 11879653513))) (node (node (lf 10403029131) (lf 1080961229026328744) (lf 8389369933) (lf 131951059927056)) (node (lf 10134659219) (lf 103916399648923) (lf 13282196226605859799080) (lf 10134659219)) (node (lf 8117414157133615890572) (lf 15638143177) (lf 132507057856721) (lf 8117414157133615890572)) (node (lf 129205167038635) (lf 132505178595533) (lf 1139548160517701820) (lf 129205167038635))) (node (node (lf 112710479126669) (lf 1482805) (lf 1135030266232471708) (lf 138548935098396)) (node (lf 3691192343) (lf 4094124061) (lf 59930565173291) (lf 3691192343)) (node (lf 12081004712) (lf 5436448843) (lf 8389599349) (lf 12081004712)) (node (lf 7315234829) (lf 696403) (lf 3260709) (lf 7315234829))))) (node (node (node (node (lf 1138823) (lf 12685025453) (lf 5973385299) (lf 3162411)) (node (lf 1140973579) (lf 7852204085) (lf 53332488683600) (lf 128655075131446)) (node (lf 100615582834823) (lf 8389107757) (lf 58830449360938) (lf 100615582834823)) (node (lf 30239724199943) (lf 5436448781) (lf 13724936103172250435636) (lf 30239724199943))) (node (node (lf 10134610055) (lf 25841342136334) (lf 53332287332377) (lf 3211591)) (node (lf 113811198713999) (lf 30790016876566) (lf 1859683) (lf 1966192)) (node (lf 1269787) (lf 1679561) (lf 68726792478765) (lf 1269787)) (node (lf 1035923583082487942) (lf 43435675926542) (lf 66527433523256) (lf 1035923583082487942))) (node (node (lf 110512261243017) (lf 3288670225) (lf 1117012018828214424) (lf 3187075)) (node (lf 7674638247921714299016) (lf 8120639529) (lf 127558852591782) (lf 7674638247921714299016)) (node (lf 86322065875085) (lf 5973286983) (lf 1080994218401956012) (lf 86322065875085)) (node (lf 58827026571307) (lf 53331750412365) (lf 68727262117948) (lf 58827026571307))) (node (node (lf 13624270987) (lf 3959857203) (lf 53332555702301) (lf 123155503644696)) (node (lf 86321931657363) (lf 138001260109979) (lf 136904835915945) (lf 86321931657363)) (node (lf 88521223381137) (lf 5302231115) (lf 132506990543024) (lf 88521223381137)) (node (lf 837765199746654346) (lf 132506252353743) (lf 3187075) (lf 837765199746654346)))) (node (node (node (lf 1105927) (lf 15906349229) (lf 5973385237) (lf 3309875)) (node (lf 43433863553039) (lf 16443154611) (lf 123710025212121) (lf 131953878499386)) (node (lf 48932092846103) (lf 139100906021045) (lf 130307900137643) (lf 48932092846103)) (node (lf 10847144912192706764806) (lf 14832738507) (lf 139104664330421) (lf 10847144912192706764806))) (node (node (lf 13355901063) (lf 96218744414351) (lf 66526963769369) (lf 3162467)) (node (lf 927837190414786698) (lf 12282380454) (lf 1917155) (lf 128657893703776)) (node (lf 3959644171) (lf 1630279) (lf 13429788191944845393964) (lf 3959644171)) (node (lf 3825541159) (lf 114912858267791) (lf 16712007896) (lf 3825541159))) (node (node (lf 1138699) (lf 132503030849709) (lf 6174621722) (lf 95667175669776)) (node (lf 1204243) (lf 33539064487979) (lf 62129454243913) (lf 1204243)) (node (lf 121508719763613) (lf 5973286921) (lf 62129722695729) (lf 121508719763613)) (node (lf 58827026554891) (lf 62127843434513) (lf 139104664527069) (lf 58827026554891))) (node (node (lf 7453250302387237781643) (lf 3959840787) (lf 139103322218701) (lf 113260167282716)) (node (lf 117108525703317) (lf 1126003273486450842) (lf 136904835670185) (lf 117108525703317)) (node (lf 88521156264080) (lf 7181262859) (lf 7852548147) (lf 88521156264080)) (node (lf 1417261) (lf 123709085556881) (lf 3350935) (lf 1417261)))) (node (node (node (lf 4764852231) (lf 26941189349415) (lf 16443449557) (lf 3350935)) (node (lf 3154239495) (lf 1098981675319574676) (lf 123710025179297) (lf 126457662455886)) (node (lf 119307817394325) (lf 139100905971869) (lf 1126029664987136170) (lf 119307817394325)) (node (lf 100616656707719) (lf 15906513101) (lf 138554908508340) (lf 100616656707719))) (node (node (lf 84122371432583) (lf 96768768655502) (lf 123709622493337) (lf 3342697)) (node (lf 79724190736521) (lf 3825655861) (lf 57181517430822) (lf 136354877866086)) (node (lf 3959644171) (lf 1468229558448218118) (lf 132507057873069) (lf 3959644171)) (node (lf 11879653543) (lf 122609439662223) (lf 16846250171) (lf 11879653543))) (node (node (lf 5033385995) (lf 132503030833297) (lf 6510321741) (lf 123154966773776)) (node (lf 3422773267) (lf 32989308600346) (lf 66528037642281) (lf 3422773267)) (node (lf 8117414157133615939732) (lf 14564335817) (lf 62129655578672) (lf 8117414157133615939732)) (node (lf 96218878664843) (lf 53331750363153) (lf 1139548161054703836) (lf 96218878664843))) (node (node (lf 95118293049483) (lf 102816619585683) (lf 139103053652125) (lf 128653330300956)) (node (lf 954862087519248530) (lf 1548349) (lf 1117024664621220008) (lf 954862087519248530)) (node (lf 1417385) (lf 129206509461643) (lf 7785300018) (lf 1417385)) (node (lf 3288702989) (lf 132505178546321) (lf 3178789) (lf 3288702989)))) (node (node (node (lf 9597689991) (lf 216198623455920142) (lf 16443416725) (lf 3260741)) (node (lf 96216999387275) (lf 31339772698647) (lf 1013431976714764448) (lf 138552290541646)) (node (lf 972865490711134356) (lf 491576) (lf 1941613) (lf 972865490711134356)) (node (lf 127005338427527) (lf 8707854109071898132620) (lf 66527500640313) (lf 127005338427527))) (node (node (lf 110511187370119) (lf 3288719401) (lf 136904298930329) (lf 3342701)) (node (lf 114908697043081) (lf 66524279136297) (lf 127558852821190) (lf 138555109113976)) (node (lf 1286173) (lf 113263121064070) (lf 139104396091565) (lf 1286173)) (node (lf 15637815465) (lf 999913480378728590) (lf 68727329366077) (lf 15637815465))) (node (node (lf 11476770955) (lf 1080961229026328720) (lf 8389369885) (lf 136349106503696)) (node (lf 12013707411) (lf 138001394393267) (lf 136905372803303) (lf 12013707411)) (node (lf 1812127759) (lf 14564270217) (lf 132507057856689) (lf 1812127759)) (node (lf 102816082649227) (lf 114912858316945) (lf 1139544861982818492) (lf 102816082649227))) (node (node (lf 112711552868493) (lf 3825639475) (lf 1135030266232406172) (lf 1425454)) (node (lf 3691175955) (lf 8389107771) (lf 58830516477995) (lf 3691175955)) (node (lf 1368103) (lf 6241755211) (lf 8121131093) (lf 1368103)) (node (lf 11879686315) (lf 5704933395) (lf 3309861) (lf 11879686315))))) (node (node (node (node (lf 1204359) (lf 11879686285) (lf 6241820755) (lf 3309867)) (node (lf 1140973575) (lf 7852236853) (lf 6510313560) (lf 1523770)) (node (lf 83573018345606) (lf 8389107741) (lf 130307900334251) (lf 83573018345606)) (node (lf 56628540203047) (lf 7315628109) (lf 139104933028053) (lf 56628540203047))) (node (node (lf 11208351879) (lf 97318524510375) (lf 66526426865689) (lf 3342663)) (node (lf 113811198697611) (lf 30239925518358) (lf 7181492323) (lf 2031736)) (node (lf 237595) (lf 1745097) (lf 68727060930637) (lf 237595)) (node (lf 1035927981128999046) (lf 122609573945547) (lf 136905574121688) (lf 1035927981128999046))) (node (node (lf 900803498022609030) (lf 7583703081) (lf 6241804315) (lf 3219847)) (node (lf 7674638256168252850316) (lf 8120639513) (lf 127008761233574) (lf 7674638256168252850316)) (node (lf 103914386186389) (lf 7047028807) (lf 1135037413930401964) (lf 103914386186389)) (node (lf 58827831877675) (lf 53331750412361) (lf 68726725247036) (lf 58827831877675))) (node (node (lf 11476885643) (lf 3557187603) (lf 68725987057693) (lf 138548666662936)) (node (lf 99516071190675) (lf 138001260044443) (lf 128108608430249) (lf 99516071190675)) (node (lf 123705863938201) (lf 7181279307) (lf 132506722107568) (lf 123705863938201)) (node (lf 1053944579064430763) (lf 123709085573265) (lf 3260675) (lf 1053944579064430763)))) (node (node (node (lf 4764803079) (lf 15906218125) (lf 7852499029) (lf 3326259)) (node (lf 3154239499) (lf 12685058197) (lf 123710025212113) (lf 138550948364346)) (node (lf 84122774184073) (lf 103916399599773) (lf 138004481728683) (lf 84122774184073)) (node (lf 100617059377319) (lf 15906480331) (lf 138555110105300) (lf 100617059377319))) (node (node (lf 13356032135) (lf 792729753094504590) (lf 66526426767385) (lf 3342691)) (node (lf 927837190414786694) (lf 12282380438) (lf 1892455) (lf 136354475212896)) (node (lf 221195) (lf 56630151028807) (lf 13429788193594314162220) (lf 221195)) (node (lf 3825606697) (lf 122609573945487) (lf 136905574121688) (lf 3825606697))) (node (node (lf 2885804043) (lf 97318524493969) (lf 5503533082) (lf 102264245534736)) (node (lf 1812127763) (lf 33539064422427) (lf 62129454243881) (lf 1812127763)) (node (lf 121506572181645) (lf 14027399367) (lf 62129722499121) (lf 121506572181645)) (node (lf 10994520702001000833034) (lf 62128917192781) (lf 139104664527037) (lf 10994520702001000833034))) (node (node (lf 86321394720907) (lf 11289668611578937106450) (lf 123709890863261) (lf 1277980)) (node (lf 117110136316053) (lf 1126003273486385306) (lf 1117024664621465800) (lf 117110136316053)) (node (lf 123156108116120) (lf 129206509478091) (lf 6644457523) (lf 123156108116120)) (node (lf 4094009387) (lf 132505178579089) (lf 3326217) (lf 4094009387)))) (node (node (node (lf 2617434119) (lf 26941189349391) (lf 14564368533) (lf 3178821)) (node (lf 5301723143) (lf 1499191) (lf 123710025113761) (lf 128656685744206)) (node (lf 119307280490633) (lf 139100905906333) (lf 1062978719843958954) (lf 119307280490633)) (node (lf 127005875314855) (lf 15906611405) (lf 2039929) (lf 127005875314855))) (node (node (lf 92918464454791) (lf 96218677297294) (lf 136903762026649) (lf 3178861)) (node (lf 114908697059469) (lf 3825655849) (lf 56631426072614) (lf 138553901154406)) (node (lf 102814874558611) (lf 113812943986823) (lf 139104127639757) (lf 102814874558611)) (node (lf 11342766217) (lf 999913480378728646) (lf 138555311341754) (lf 11342766217))) (node (node (lf 5033517067) (lf 132503030800529) (lf 8389402717) (lf 126453501706256)) (node (lf 5570256915) (lf 32438948806682) (lf 13282160193960348811304) (lf 5570256915)) (node (lf 8117414157133615939724) (lf 15638077641) (lf 62129655382064) (lf 8117414157133615939724)) (node (lf 129204361732267) (lf 62128917192721) (lf 1139548161054703804) (lf 129204361732267))) (node (node (lf 112711552835723) (lf 100067639189650) (lf 1135030266232471756) (lf 131951865233436)) (node (lf 1237015) (lf 4094124085) (lf 1925227) (lf 1237015)) (node (lf 1482921) (lf 113263389532298) (lf 6577340466) (lf 1482921)) (node (lf 7315267629) (lf 132506252353681) (lf 3195173) (lf 7315267629)))) (node (node (node (lf 10134560903) (lf 26391433527334) (lf 9003002018649834406036) (lf 3293509)) (node (lf 113809185431691) (lf 30239992635415) (lf 1013431976714698912) (lf 1835104)) (node (lf 972861642219094152) (lf 491568) (lf 68727060930667) (lf 972861642219094152)) (node (lf 127005875298439) (lf 1695823) (lf 66528238960728) (lf 127005875298439))) (node (node (lf 92919001391241) (lf 3288719377) (lf 136903761928345) (lf 3285391)) (node (lf 114910844690577) (lf 3825639449) (lf 127558852821158) (lf 114910844690577)) (node (lf 414364153013288980) (lf 126457260597382) (lf 132507057627309) (lf 414364153013288980)) (node (lf 15637749897) (lf 999913480378695822) (lf 68726792364093) (lf 15637749897))) (node (node (lf 13624254603) (lf 1080961229026295952) (lf 68725987057749) (lf 138548129792016)) (node (lf 10403111059) (lf 138001394393259) (lf 132506789404873) (lf 10403111059)) (node (lf 213014) (lf 15638012041) (lf 132506789224625) (lf 213014)) (node (lf 129205167055019) (lf 123709085573321) (lf 2056415) (lf 129205167055019))) (node (node (lf 918828891648401546) (lf 4094074931) (lf 15101321423) (lf 131953073193006)) (node (lf 3691175943) (lf 4094074909) (lf 59380809351242) (lf 3691175943)) (node (lf 30239724216359) (lf 7315497035) (lf 8121131061) (lf 30239724216359)) (node (lf 12684992683) (lf 679955) (lf 3326245) (lf 12684992683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193612482410c99 0xef235fc3550655 0x57a360c3c1069e 0x92419046c38262) (w 0x1b1e265859e8d8b 0x1afa364c0890cad 0x1b361df86cb8716 0x1b3e1ee83e30655)) (q (w 0x17e4368c6430c71 0x1b4430d45f98a5a 0x8da296c3230a5a 0x70c17746d183be) (w 0x66415846d3824a 0x90419046d5820a 0x1b6607b82ae8daf 0x84236dc13102c1))) (q (q (w 0x29c04f805904be 0x1b341e046dd80c6 0x1b7636e817a8d9b 0x156236fc1cb0441) (w 0x1676190848b0b3a 0xa82304c6450c11 0x12ec27946e18576 0xe542b146e386a6)) (q (w 0x19428c46e58ace 0x93429a86e78466 0x14c42b046e983ae 0x1bb60cd84be8dd7) (w 0x1882377c3f10941 0x1bc62ff83230bda 0x11b423483df0655 0x127a379c49d0942)))) (q (q (q (w 0x10d4195846d07b2 0x1bd623f86f30876 0x1bde23684690655 0x1a9a37cc3d90655) (w 0x17da37dc6830576 0x18460b986110c8e 0x17fa37ec6170645 0x18842f6c1730bda)) (q (w 0x8da141c3230506 0x16cc2f045ff80c2 0xbb403382ea8dff 0x17e62fc81728e03) (w 0x1a82381c47f0bc1 0xab2382c6a509ba 0x66c26247078512 0x1c2e0cd82368e13))) (q (q (w 0xefc1de833f00d6 0xc1c18f470d814e 0x1c460ee82368e1f 0x1c4e33a83070d75) (w 0xbba164c6110591 0x17fe2ef81dd0bfe 0x3d2308c4a70d59 0x49c33847158516)) (q (w 0x1c660ee82328e2f 0x6e42b3471b814e 0x158c1ab84f28e3b 0x9d4157471f8aca) (w 0xd6c2b347218206 0x1174358472386aa 0xe542a446718ce2 0x1c9e19c83be8e4b))))) (q (q (q (q (w 0xde2394c23f0641 0x1cae1df83c10716 0x1cb602e80630181 0x178a397c57b0b89) (w 0xc2fa87318c8a 0x7140e6873382e6 0x17942f18002838b 0x178e1a7833e839b)) (q (w 0xef22f2c57b0ae9 0x14122f1c3c10bc6 0x7f40f54735894e 0x1ce61f0832a8e6f) (w 0x146a39dc26905ad 0x146a39ec06700d2 0xc8239fc06300ca 0x14c428a47418576))) (q (q (w 0x1d162bc85728e87 0x1d1e2bc82f50bb1 0x17623a4c5310ba9 0x8ca3a5c4510af2) (w 0x8ca3a6c1ff040a 0x14742ea474f836a 0x1d4e1f083be8ea3 0x15823aac51d0bb5)) (q (w 0x5f4260475789be 0x1d6e20c85da8eb3 0x126a3aec57b0d39 0x161c2ec475f87ca) (w 0x19fc11f865a8ec3 0x1d8e10982410cff 0x171a326c64d0cfd 0x147c2ab467f8a3e)))) (q (q (q (w 0x1d9e209832a8ecb 0xee6013802f0771 0x15842b281bd09e5 0x10541ae832a8ed3) (w 0x1db603483788ed7 0x9723b7c4390655 0x16b212ec25f02ea 0xf7c37c425f8992)) (q (w 0x1be61f283b687bf 0x185a3b8c5b50a25 0x185e19180030e62 0xcaa1f8c3f10655) (w 0x1bc40b9473186ae 0x127c1aa849c8de3 0x1dd620a85d48ee7 0x11f23bbc3510679))) (q (q (w 0x122a23dc47b0652 0xe64062447d87ae 0x7ec37847798726 0xb0416284110712) (w 0x4fc0a085c50b8e 0x15ec2d141fb863a 0x104622b84488713 0xd961b2836b0c2d)) (q (w 0x7ee183812703f5 0xdae1ab834f0989 0xfe23bdc3070639 0xc9c24d849d02d2) (w 0xe5c2a3477d8652 0x1e0628f84fe8eff 0xcaa37cc47f0df1 0x159a3c1c43b086a)))))) (q (q (q (q (q (w 0xc842d282390992 0x10cc3b74785858e 0xfc61f583f08edf 0x1e1e1b481270899) (w 0x159c2b082090efd 0xa3414882ea8f13 0x1e3604581608f17 0x8da3c7c4570899)) (q (w 0x26c0b0474f8e9e 0x13341e985528f23 0x1e5617a82ee8f27 0x12fa3cbc3c90aa5) (w 0x122a3ccc19709c2 0x6d40d2479b878e 0x1e7e23384868f3b 0x121a3d0c1950561))) (q (q (w 0x188419147a388ae 0x1e9601a81188c43 0x12223d3c4cb0961 0x156c2d347a98786) (w 0x1eb61e185528f57 0x1ebe1de8029076d 0x10842d647b187ca 0xedc3d7833e8f67)) (q (w 0x1ede19f83ba8f6b 0xab4157802b0349 0x1eee27285ac8f73 0x1ef62728197097d) (w 0xcf230dc61b0645 0x1efe25e84bf005e 0x12223e0c339098d 0xdbc3da47c388ae)))) (q (q (q (w 0x1f1e0dc84f08f8b 0x14b230fc61f0645 0x1ac1bb452d83ee 0x12823e4c5150a26) (w 0x1d7a3e5c49f0826 0x13742b0475f88fe 0x1f3e093844a8f9b 0xab23e8c2b90641)) (q (w 0x1c523e9c2af0056 0x11fc3d8471581ba 0x1e8608287a08f63 0x1df2379c47f0de5) (w 0x17a4001477d88d6 0x17ae2f580028bd3 0x5ca001c5e70005 0x17dc0b945e78bea))) (q (q (w 0x17de2fd81728beb 0xc8a0b9c5fd02e5 0x187419145fb8c32 0x17f6322862c8647) (w 0x17c230cc6450c45 0x191430045f18c8a 0x181632286048c03 0x17ea2fac6470be9)) (q (w 0x190c30d45fb8c8e 0xe31f80028c37 0xc8a2fbc63f0bed 0x18ac2f443238c7e) (w 0x1876315861e8bd3 0x183a2f7c6150bdd 0x18542f5460f8c2a 0x18560dc86e28bd7))))) (q (q (q (q (w 0x159a30fc0050e19 0x151c104817509e6 0x1682315c7690c47 0x15542e1862d8636) (w 0x190e01081a48c7f 0x7a2322c64d063d 0x1941bc464780ce 0x151a326c3bf076e)) (q (w 0x1b8e2b085670412 0x1c362ec820d0a89 0x1e1a3eac3050bd9 0x5a424f47d788ba) (w 0x7a23ecc46f07da 0x8e418f47db80c6 0x159411c83208fbb 0x1f8604181608fbf))) (q (q (w 0x1f8e26e87dd0acd 0xd923f2c1b50559 0x104c2d5436587fe 0x1fa628f85c08fcf) (w 0x11242b884f90b81 0x1419f83be89f3 0x57a3f5c37900ca 0x9c00547ed81ee)) (q (w 0x1fc613186d88fdf 0x5823f9c5310f91 0x187431d47f5824e 0x135a295c1f90a56) (w 0xc7a26bc5f50c62 0x149c378463185fa 0x15e42d545298a52 0x1fde26e85ac8c77)))) (q (q (q (w 0x57a3fcc5870b55 0x1c342ea47fb824a 0x1ff626e87be8e1b 0x17123ffc5350ac5) (w 0xa442ed463b8c76 0x200e14885929003 0x2016092826305d9 0x176a403c3690891)) (q (w 0x144a401c5d51006 0x17ac3134809871a 0x11cc23a832a8c4f 0x202e1e4848888e7) (w 0x1dd2406c5ed0c79 0x203e40187758826 0x1682408c57b0b81 0x135626a8559035e))) (q (q (w 0xbb2409c1ab02e5 0x16d42f04815851a 0x122c1e18784902f 0xd4c1a785609033) (w 0x15941ab85629037 0x207e1628172903b 0x30a14dc29b04dd 0xe1c29648218722)) (q (w 0x14b626585530ab2 0x702411c5ed0c69 0xd8c1d04825807e 0x131c1a984be904f) (w 0xbcc18881e89053 0xbbc14482769057 0xd6c375482d85e6 0x4e4177482f86aa))))))) (q (q (q (q (q (q (w 0x127a419c1e31063 0x166c2e2483587e2 0x7ee22e81fa8b37 0x156241bc1db05dd) (w 0x3d241cc3cd0492 0x20ee090812301b6 0x1d1e2d187470639 0x1f8a41ec5790b51)) (q (w 0x10842d547e38f52 0x21062998512907f 0x1efa421c4e90655 0xcaa422c4bd06a2) (w 0x121a423c43f086e 0xe4c35f48498842 0x13a42d6484b8826 0x213e2998560909b))) (q (q (w 0xcaa428c5950b55 0xf2424548538a6e 0x215e1e1848a90ab 0x188242cc5890b51) (w 0xc442ed485b880e 0xc342ec485d8a72 0x38c13b485f8b12 0x73a430c2eb05de)) (q (w 0x58a431c5e70c0a 0x9d415948658116 0xc2c13882ec90cf 0x21ae148859490d3) (w 0x16b2436c5b10bc1 0xfc090486f89d6 0x13c40bb859490e3 0x21d62c485aa90e7)))) (q (q (q (w 0xc5618a831702f5 0x213a1b2c3fb06c9 0x3ec0af484f87e2 0x21e629e85d690ef) (w 0xcaa43dc5330655 0x129c258487d86de 0x22063fc832a90ff 0x220e27584dd0349)) (q (w 0x1592442c07902a1 0xbb2443c53504aa 0x3dc0b1488981c2 0xcac29b88029117) (w 0x16c43a4488d8b62 0x224603183bc911f 0x18921b7c36f1081 0xc9c23c46258bf6))) (q (q (w 0x90c12385ec9083 0x225609281609127 0x1d9a44bc32d0961 0xe3c2b04899871a) (w 0x1ce61ed87389137 0xcaa3e2c3250f89 0x1dd6298882f0eea 0x110619283290881)) (q (w 0x1b8a311c38f0c45 0x188c3b4482f9136 0x226e305826e8c47 0xc7a3e0c19f0f81) (w 0x14ec401489d85ea 0x6d40d048038652 0x22861ca832a913f 0xc82451c3290a89))))) (q (q (q (q (w 0x154624585a50aa2 0x2232452c2870b41 0x183c310488d8dee 0x212c2d3460f84de) (w 0x10e437b45a78baa 0x2202453c4a1093e 0x16aa454c3db07c2 0xf643b748ab8832)) (q (w 0x22be20a8594915b 0x103414148b18b52 0x4fc0d781f5070a 0x70c119413f8282) (w 0xb04180831c8283 0xc7414285c4835f 0x8f42f341f58602 0x4bc2f442838476))) (q (q (w 0x11ac19543858256 0x8f40b9440d88de 0xa2417948b38476 0xbec18f48b585de) (w 0x22e616285ec916f 0x227e013822b113d 0xbba45dc2530465 0x93411948bd83be)) (q (w 0x230614485d8917f 0x1cde11a8737046d 0x1dba461c5b30bb5 0xdda427c433109e) (w 0x231628d8515071e 0x8c2463c1b9034d 0x38c17548c98326 0x8142b248cb85de)))) (q (q (q (w 0x233e25684c6919b 0x16aa468c17d0445 0x1402439c5ad10e6 0x93438f48d38a3a) (w 0x38400548d582ea 0x23660f7873291af 0xa8246dc19b0561 0x72c10f48dd84d2)) (q (w 0x6240c0873291bf 0x16b4264855491c3 0x145e255851691c7 0x21aa312c6250665) (w 0x8342a445d18ba2 0x9c01484c690d7 0x20ae41582ec91cb 0xefa3a9c3370ea5))) (q (q (w 0x239e1f086e306a6 0xf7a474c4dd097d 0x226424f48eb88d6 0x23be2a085da91db) (w 0x233a453c8ad114d 0x1c8c43d48ad8672 0x23c61a9833e90f7 0xcfa479c21102f5)) (q (w 0x129c2b948f586a2 0x23e6274856091ef 0x23ee28a838f0a35 0x194247ec2410441) (w 0x58a47fc09b0112 0x14d428a49018136 0x241609386769207 0xbba483c2410aa9)))))) (q (q (q (q (q (w 0x21ae47d851510d6 0x73e0e785e90c0d 0x8cc11880610fdd 0x1fbe13b82e88c0f) (w 0x181a484c1dd0015 0x74c485c2ef1196 0x175c20c8592921b 0x181a488c5db121f)) (q (w 0xe542a34607849a 0xbb2489c5630ace 0xc248ac2f303fe 0x20a419e49178672) (w 0x16c4487885c9233 0x2182487c3110a72 0x1d6c2c9491b8622 0x235629e88d48eb7))) (q (q (w 0x75c48ec5390a29 0x1d34177491f8b62 0x1d6c2c8492183a6 0x115c22c867a8b23) (w 0x248e1f885668eb7 0x158a492c4ad097d 0xda41d049278a62 0x24ae2da88c49253)) (q (w 0xbba496c5b503d1 0xe5c2a2492f83fa 0x24ae0ef892a9263 0x1762338c75b0ce1) (w 0x24ce2eb89319262 0x676472819d0469 0xcaa492c5b51249 0x8d249ac3ed07e6)))) (q (q (q (w 0x235c49bc0250056 0x24ee15882ad1273 0x11cc1c986f708f1 0x75c481493d8832) (w 0x16ac1ad87c6927f 0x1f1c2d649418b52 0x25042ca8415064e 0x1e2c03382ec9287)) (q (w 0x25162ef828d0522 0xa6a4a3c4cb0aa9 0xca13ec27d01a2 0x122c1d1834d001e) (w 0x1d22007c3cb0166 0x176a019c5311002 0x158a059c5d7127a 0x20c119429b89ba))) (q (q (w 0x162418685d6869b 0xfc424d47498b66 0x24f61b4844c9003 0x14024a4c3f50655) (w 0x139425f494b8396 0xcfc1c6864c929b 0x17724a7c5df0f6a 0x12da4a8c473062e)) (q (w 0x83438f4953894e 0x1a7c216866292ab 0x13c42af823292af 0xca41fc495986ae) (w 0x255c353495b864e 0x257e1b486ba92bb 0x8c24b0c35f0189 0x38413c496380c6))))) (q (q (q (q (w 0x1b9a4b2c2b1055a 0x258c11a46e783c2 0xc943c186ee92c7 0xf941fb88fe8ddf) (w 0x16a420a887a92cf 0xab243dc5ad1226 0xefa4b4c96505ba 0x239a4acc8f112b2)) (q (w 0xde436048e7864a 0x13ac48946c1864a 0x25b6124855692d7 0x25be21085ad12b9) (w 0xbb417781dd11ad 0x11443aa855692e3 0x25ce02f80808eab 0x48a4bac01f0091))) (q (q (w 0x23c2f5497781d6 0x211c4bb49798c42 0x174620c85d092f7 0x20ca42fc5b310bd) (w 0x16c442e48338b6a 0x23e61f088f890bb 0x243a019c5b10065 0x16c43ba490f82f2)) (q (w 0x25ae0ba896a8eeb 0x2b60568005015d 0x1512057c74f12b1 0x7e437849598406) (w 0x25f625384b28de3 0x197a0c5c01b0315 0x7aa4bfc69d0796 0x260611889630406)))) (q (q (q (w 0x6924c1c3250a8d 0xaba4c2c279000e 0x63c38f49878512 0x260c27949898336) (w 0x262e0cd89409307 0xac24c6c06b0bc5 0x143c256498b9316 0x12fc41484f48a1f)) (q (w 0x144c03581e489eb 0x13624c8c515131f 0x6d44b248239046 0x26562db85e09327) (w 0x17624cbc2910b51 0x23ec2a4499988e2 0x246426345498a2a 0x266e2bd86a89233))) (q (q (w 0x4ea4cec3690a09 0xd7c025499f800e 0x268e1cd80809343 0x25f2155c18f0555) (w 0x22c42d649a58992 0xba449682ec9163 0x2442496c00901be 0x164443c49118b66)) (q (w 0x80c17548798a7a 0x26a6138817a934f 0x15c4d5c1ef10c5 0x184e2fb861280af) (w 0x232c17780690275 0x16d40ef890a935b 0x163e20a858e935f 0x26a24d8c3d70911)))))))) (q (q (q (q (q (q (q (w 0x26ce17982ef061e 0xac2050c0a1046d 0x26a415749b5805a 0x26e60158195136f) (w 0x175a4ddc8930c41 0x16462c889bd8b66 0x4ea498c9311379 0x16cc49849bf88e2)) (q (w 0x164445185929263 0x1f9a451c9310b66 0x41408f47e78b0e 0x9c01282b09383) (w 0xd5c1aa85ac9387 0x271e19b83ba938b 0x16524e4c43d020d 0x66411b49cb84e2))) (q (q (w 0x273e1028962939b 0x14524e8c0df055d 0x13d24e9c5490412 0x260c48949d5837a) (w 0x275e0cd82ac9307 0xabc15881971351 0x276e13888a293b3 0x16b24eec4eb1161)) (q (w 0xc3417649df915e 0x63c15849e18b66 0x1d0e2d8874293c7 0x1a4a4f2c8470b5d) (w 0x3ec33149e786d2 0x55402d807e81f7 0x49c335405b82b6 0x1a0a4f5c13113d3)))) (q (q (q (w 0x61c46e40fb81f6 0x27be0c3822293db 0xe924f8c3e90acd 0x13c46c49f38136) (w 0x24724fac223043e 0x70c10f491d83b6 0x27e6120831e93ef 0x2a4fdc9b90561)) (q (w 0xa440bc8945125a 0xa3415682af0056 0x27fe07b86c293fb 0x5540a8807b08ed) (w 0x280604785e888ef 0x17142438579107d 0x280e34f8467107f 0x1261ac80b90091))) (q (q (w 0x166031805911e5 0x1b7c34281870d65 0x6ec12d43598446 0x1d920ddc0c70186) (w 0x266433748f3879a 0x177c17e82fb0d52 0x281645b866e9333 0x64411a4a0782ae)) (q (w 0x4c404481608323 0x159c11c86309413 0xfc419586f906a6 0x282e2bd85c28df3) (w 0x1bc23eac3010fa9 0x1bc62ac8555079e 0x18841e7852d0911 0x5ea296c4230852))))) (q (q (q (q (w 0x1882506c24b049e 0x1e6a22fc46308be 0x414158479b8852 0x66c4ea4a0f833e) (w 0x4c0c649d58dda 0xbb2508c21f0442 0x15f42cf4a1384e6 0x22e2378c6f10846)) (q (w 0xc7c36b82f905ee 0x63c0bd48b98482 0x285e09b800a942b 0x28662f386011421) (w 0x121c508840f0d8d 0x18842f384230c02 0xc7c0e588b905f2 0x284636b82c50582))) (q (q (w 0x132c3d3818b0965 0x1c6604e87188317 0x121a472c8e51231 0x7322cdc31d0b36) (w 0x13742d4412d825a 0x287621e85aa9437 0x244a4a6c1931299 0x140250fc29b0406)) (q (w 0xfdc2b24a218a3e 0x2896126817a9447 0xc9c37c4a2784a2 0x1be623f83e50f6a) (w 0x28a623f83e70941 0xbf4169c13105a5 0x24d2515c68304d2 0x1e0c250849d08d6)))) (q (q (q (w 0x9a4169446b8fb2 0xb54041814085a7 0xf5c3e1414182c2 0x28b623384888fb3) (w 0x1e0a517c0ff0399 0x138449343d987b2 0x176c40e84729463 0xed42634a338a7a)) (q (w 0x1e343484a35846a 0x48c0728108946f 0xf3c4dd4a398242 0x28ee29c817a9377) (w 0x194a463c027118d 0x10242c24a37946e 0x28f630085e68813 0x3f407f804f0399))) (q (q (w 0x4c436186db05ae 0x25b61eb896c809f 0xc8415b804f0bcd 0xbe411c868304d2) (w 0x5ea027c7dd05ee 0xb4c3414a3f8b12 0xd3436d42d38d0e 0xd3609882d70386)) (q (w 0xd32520c8470b59 0x13c343868304d2 0x13a4491404f8d0e 0x291649a84a29487) (w 0xb5a523c43d0b0e 0xf5c2ab4a49826a 0x127c21a89349497 0x5043434a4d893a)))))) (q (q (q (q (q (w 0x294622c8488949f 0x1aa2529c2410c61 0x136a515c6871456 0x12de25984b7068e) (w 0x159439183970655 0x295e14e816294ab 0xaf615e817f0541 0x1552094c1290259)) (q (w 0x3f4517412d8a3e 0x296622b872e945f 0xb4252dc4570b89 0x11bc3b742d18396) (w 0x1ce2237c49f0942 0x10242bb4a5d8b0e 0x190425484098ae6 0xad42f385ed0bfa))) (q (q (w 0x7245244a5f856e 0x29262bb80d30bd2 0x12a40e5812905ad 0x5cc2f385fd1492) (w 0xa8c46e82bd030a 0x19f434189ed04d2 0xb4c17b82f9009e 0xaf637d86a70d0e)) (q (w 0x15d42c2840f0895 0xb3c00885e901a6 0x87c11186410392 0xadc18d81730bda) (w 0x61c13488dd054e 0x165c17b82f90b72 0xc6c46f8a5e8393 0xb3e13482f90542)))) (q (q (q (w 0xb5c09a81330bd1 0x190420484a90396 0x5cc2f385ed0bfa 0x9a4167818502fe) (w 0xbdc17c85b90392 0x1a1c16982bd0b2e 0x28ac027867d0d06 0x4ce04a8a00809f)) (q (w 0x155c2aa834b09b1 0x159209ac1f303f2 0x194c1fb81858a62 0x8e4120823f0d4a) (w 0x9a62098a548393 0x1d0c2eb84a50e89 0x72c35185b10a62 0x159a15ec2d70386))) (q (q (w 0x3ec15142cf87ca 0x1a7c17e8a5885a7 0x136635386870d52 0x10c22c2c4eb02f5) (w 0x210a218c5fb0c52 0x17ee2b285670a7e 0x17ec2fec3ef1291 0x18a646882b08bf7)) (q (w 0x1d1612b825502f5 0x8e4110808d0ca6 0x234609881409087 0x24e246ec079018d) (w 0x66c46d82ad12c6 0x24e62538a2091bf 0xbf434f8457107d 0x136626c86870d52))))) (q (q (q (q (w 0x250a4a4c0890ca5 0x24ea4f6c941051a 0x8c2373c9890dce 0x280612681d71312) (w 0x1a9c331895d1031 0x207c19048198d3e 0x108c17c861d103f 0x121c18f83d107aa)) (q (w 0x9ec01984510912 0x944129817b0ca6 0x14c43738a010472 0x13c34f86870b62) (w 0x258c49d43d18d4e 0x34c253857687ab 0x236c0e682630d42 0x3dc0428087055e))) (q (q (w 0xb142f386c30db6 0xc84329827b05f2 0x8e41298a27063e 0x4a2043c687009e) (w 0x179c0b181610032 0x12cc11984d30106 0x5f40e181c712a6 0x1c7c28e89810a02)) (q (w 0x4a6253817704f6 0x4a40e3ca1512c9 0x21c46f86a111aa 0x13c34383d10d46) (w 0x2ca043c6a50d4e 0x1362094c565103a 0xbd42ee4087810e 0x1084243831f08a2)))) (q (q (q (w 0x21642c4855d0b56 0x94e3528239144e 0x4c41a687f102bd 0x21c027868704a6) (w 0x121a043c4d90d3e 0x17b4296425388a2 0x1694123824305ee 0x40e081800a869b)) (q (w 0x90c17b8a3d0315 0xc8418e84a7048e 0x1a9c02782970d42 0xb142fc43d18d0e) (w 0xbdc1908947079e 0x134e18f859d05f2 0xc72296c4f70d0e 0x23421a6c4cb069a))) (q (q (w 0x8e427b834d0636 0x1a8429686a10d4e 0xd36353867d0d0e 0x1a1c1a689ff11b5) (w 0x16e4027867d0d3e 0x16741e986f0869b 0x129c0c5452d863e 0xa5c12185f50c06)) (q (w 0x14b416082c5009e 0xf4426582c50582 0x62e353869f0d42 0x152c46f84ad13a9) (w 0xd34351818b009e 0x62e33e808709b2 0x162436180f71315 0x1a1c1eb8653141a))))))) (q (q (q (q (q (q (w 0x12221a6c54b009e 0xc7c17a834d0eaa 0x28fa1a6c2390b62 0x8cc0c7894103ae) (w 0x28ec28a43d1846a 0x63c4a0822d0b12 0xf442d8873f1276 0x13c2a5834d0956)) (q (w 0x1f9c2398478869b 0x138c2eb85d90a6e 0x259442c85890512 0x16c41a6819b13ae) (w 0x16aa1a6c04f0d3e 0x21642c484f106b6 0x121c1e7885a87a3 0x99421085ed0916))) (q (q (w 0x7b42b985710b5a 0x15e426484cd099e 0x63c4a084b302f6 0x13c2a5896502fa) (w 0xf4223cc6870d42 0x129c23c83d182ee 0x11e62a5869f0d42 0x187c05f884b140d)) (q (w 0x19c02e89330bbe 0x16ac46b80a50e16 0xa24016833d04c2 0x20a426381790b12) (w 0x8e425689650f7a 0x66c46d88df055a 0x62c1a686a308f2 0x1a1c33e80870a96)))) (q (q (q (w 0x21e2043c4d9009e 0x1d0a05fc17b040a 0x84c0bc84ab131e 0x21c26c85310b62) (w 0x7940ff88788317 0x12ac3a1851300d6 0x16c404382130316 0x28120c5c4d90a62)) (q (w 0xfd43ab428988e6 0x14c411c82590512 0xd343d48184869b 0x5dc0bc803308a2) (w 0x21c109869f0d0e 0x264c027434d89b2 0x1a4205fc5b1017e 0x12e44b244798f22))) (q (q (w 0x5ec05981ff0e86 0x6144938a31103a 0x14c40c5834d017e 0x2fe26c85b1009e) (w 0x16e427b824109a5 0x1a9435386a10d0e 0x1a7c26c8087017e 0x15c420384868317)) (q (w 0x1884254857d0846 0x22e41e783d30c5e 0x9040c584af0b3a 0x1a1c27b80bf0d4a) (w 0x2fe35380870d3e 0xb140c5c80d0a5d 0xc7c19082f905ee 0x100c197861a869b))))) (q (q (q (q (w 0xcac31c84b10d22 0x14bc26483e907de 0x158c2b2881d0ca6 0xd3411c823f0476) (w 0x252c282851d06fe 0x1a9c2dc854b094e 0xd3634386a10396 0x16741e783d31421)) (q (w 0xd34254c6a50482 0x1a9c34f804f052e 0x14ba1a6c6a30d0e 0x13364a5850506fe) (w 0xbdc19082c51431 0x13c14b831f05f2 0x12bc34381cb0d4e 0xcf401b81c089a7))) (q (q (w 0x159c4f884c506d6 0x159a01bc4e1032e 0x5521b5c4df07ea 0xc54239816501d6) (w 0xb540bd812513d6 0x1a1c0e5804f006e 0x163414a43f586d6 0x1ec15e832b04c6)) (q (w 0x3ac0aa815b024a 0xaf60b284730d0e 0xbd418a89eb05a9 0x5940ab43158d0e) (w 0x4944f5807908e6 0x1a1c0e582d507ea 0x10742c943f586d6 0x14f403c895102b6)))) (q (q (q (w 0x11cc0b282bd02f6 0xc541fa82fb0cde 0xdac25688190f32 0x134c11c823f0ca6) (w 0x1a1c35181cb009e 0x2fc35184a9069a 0x13c14b86870d4e 0x2fe04384d90d3e)) (q (w 0x79433781fd1465 0xc7c03582f505f6 0x1a1c25587430a26 0x22020f2c5310b62) (w 0x207432983ef0eea 0x79411c823f030a 0x62a0f2c2130a62 0x141410f837f0302))) (q (q (w 0xbe417b84a71296 0x72c2a585b9063e 0x18f429741818d0e 0x252c28285ed06fe) (w 0x16e425382d104ca 0x8f434381cb0a96 0x133215ec1810476 0xbdc2f6863d094e)) (q (w 0x60411e823b057a 0x1a840f286a30396 0x6062a585b90d0e 0x70c2d686cb0a31) (w 0x161c39c86911086 0x14c437589270b4e 0x60426e88590b62 0x14f401b817a83cb)))))) (q (q (q (q (q (w 0x8e411f829b0ca6 0x13c26e8859063e 0x1efc52e8950806f 0x5ec29e87cd1036) (w 0x19bc25687bd097a 0x21640f2803705f6 0x13c343818109ba 0x796120889c8303)) (q (w 0x21c05f81810d4a 0x114c24342d189b2 0x16b42f684210c42 0x155c26484cf079e) (w 0x264428e85550f26 0xc7c17c82f70956 0x1a842d8869f0d0e 0x20c4b085ac862b))) (q (q (w 0xf5c21082210ca6 0x70c0fe82010786 0xa2428a8489090e 0x14e42ed84ab08a2) (w 0x84c34f8687062a 0x16c40c086a50482 0xd361a884c4862b 0x5ec27181970f76)) (q (w 0x175c2ed85890512 0xdae343804f0b62 0x211c0cb834d0885 0x16a42d6817b0b0e) (w 0x11cc3b0434d90b2 0x14dc1a684e30656 0xc7c17d866f06d6 0xd362d8804f0d0e)))) (q (q (q (w 0xa2427187b3090d 0xd3429c85db08a2 0x1a1c2d882d1062a 0x60435282410d3e) (w 0xa2604384d9017e 0x17b413686410811 0x87c0d6805111c2 0x129c19085050dbe)) (q (w 0xc7c17c82f70396 0x9042cb85b90d42 0x1a42168c6a30d4a 0xe541c78083077a) (w 0x14742a288fd0f2e 0x24cc23985df0bba 0x21642c484c909c6 0x19bc25687bd02f6))) (q (q (w 0x1a8c0e589f905f6 0x60435281e505a2 0xb46343869f009e 0x5e410f817d12c9) (w 0xa2435181cb05a2 0x2fc0c086a50482 0x13640278687010e 0x2fe2658558810f)) (q (w 0xbf4318823911a1 0x19f40c0c6870d52 0x159428e8a0a8513 0x8fc352865307ee) (w 0x21c31882390482 0xb46353868705fa 0x11fc18ac13108f1 0xa2416886a8869b))))) (q (q (q (q (w 0xb4631886a88513 0x1f142b285090df1 0xb4411c831507ca 0x1aa434380870bc2) (w 0x21c1a681810cfa 0xb460c0867d0d0e 0xb4426e884f0b59 0x11ba144c289010e)) (q (w 0x194c34883e702d2 0x4c40b08a090136 0xa2452986a485a3 0x1a1c35481810cfa) (w 0x50611c81408303 0xa2634382fd0c62 0xa2433e81cb05a9 0x1a1c35482fd0262))) (q (q (w 0xfe20c0c1810d46 0x1dcc23585310a6e 0x59c2ed86f5093e 0xb1c337866308e2) (w 0xc7c19082f505f6 0x21b40c042898b62 0x1bd42358a36862b 0xb1c337866302ce)) (q (w 0x1a421b5c321116e 0x1cd41b183690bc6 0x8d411981990386 0x1b6c041836b0472) (w 0x4c435380870d42 0xfd602781810d0e 0x27542ae828d0bb9 0xbd446f82ad12ca)))) (q (q (q (w 0xfe6376819b063e 0x1bdc1fc823911bd 0xfd4256819b1052 0x21c02783150d46) (w 0x72414443f58302 0x19f43538181010e 0x22ca0e4c68707ea 0x9b436d836b0266)) (q (w 0x4c40e582d704ca 0x7243518687010e 0x60435383f50cfa 0x72e07b82b08393) (w 0x14f42b142658d86 0x132442c8a2702f6 0x63c35084a70966 0xc7a136c17d0336))) (q (q (w 0xa2634381418282 0x10241b482cd0e69 0x17b430c86410666 0x12cc26783470bce) (w 0x1a8435284a712a6 0x440be819b04da 0x16e40af86db04ca 0x4c402786a30b2e)) (q (w 0xbe417b82658d0e 0x60434381310512 0x1a82136c1c9062a 0x90435282bd006e) (w 0x19ba01bc6a3063e 0x21c01b82fb05a2 0x1a1c136867d0302 0x19f201bc1c9062a))))))))) (q (q (q (q (q (q (q (q (w 0x8e452781c9869a 0x21c3438131063e 0x70c45d426d806e 0x1e3428180830ca6) (w 0x14c435183690db6 0x251a144c51d0d0e 0x57a15ec4cb0c5a 0xaf4350819b0396)) (q (w 0x1a4402782890d4a 0x15e423f81310d4e 0x11c42ed851d1332 0x21c34382fb0cde) (w 0x177c13682f50302 0x21c01b81c9006e 0x4c40a041c98d0e 0x71c02741418d0e))) (q (q (w 0x71c29c8264838f 0x19bc2c484710bb6 0xbe417d82f71332 0x604343814105ea) (w 0x72404380370bbe 0x6063c8867c8283 0x11fc09886910282 0xde0438687006e)) (q (w 0x158a043c16b1499 0xaec334414190f6 0x72622b86bc838f 0x1d02132c249063d) (w 0x214399426d847e 0x70c0be821c810b 0x49407b82ef0562 0xc7c0b0816305ea)))) (q (q (q (w 0x6641ea421d8bbe 0x22411f821c8513 0xb360ee8830857b 0x4e44d942d18bbe) (w 0xbde27089f085af 0xc62151c8050545 0x177c17682f303fe 0xbee093815e85f3)) (q (w 0x121a18ac08302c5 0x222c15743198ce2 0xd362f488b28667 0x8341b5c20305dd) (w 0xfd611a867c87ab 0x8e4041817d0432 0xadc122832087f3 0xc263098308848b))) (q (q (w 0x1d3a23cc7ed055d 0x1740ac44a9814e 0x19b2266c5df05de 0x248433e44d3860e) (w 0x2860ef80a089b3 0x142619584ed0b59 0x14b610682050535 0x107400580351381)) (q (w 0x15f639085ab1396 0xabc14881110b55 0xbe62ef82f905da 0x8da2cec0530449) (w 0x49c32545a78152 0x17e64a2817a8beb 0xbb2301c5df0e01 0x5362ef814d0286))))) (q (q (q (q (w 0x16aa309c4191395 0x95c2b345d18ba2 0x8ca30cc3e909d6 0x18be0e9862d8496) (w 0x240a31ec28d115d 0x63c11a466983b6 0x217c13b4687849e 0x882365c1370286)) (q (w 0x13b419546e78386 0x14dc42385088ddb 0x80c2c381e902f6 0x180c42f85db0bb2) (w 0x177c189814d05d6 0x142643e8770829b 0x14e4378c9ad0a31 0x142229cc5df03b6))) (q (q (w 0xc440bd450990a6 0xc340bd46f58c06 0x18f42d646f98622 0x1a9435087051436) (w 0x8fc34187d913de 0x874354867d0112 0x18f633e8089047e 0x177c36586e705dd)) (q (w 0x8741898089047e 0x194c11f80890c7a 0x280a10ec67d02ca 0x1bf231ec66f060e) (w 0x10141bd808f145e 0xd24225844d0fea 0x11640af8489090e 0x2544bc46cb824e)))) (q (q (q (w 0x1fd41ff840506f6 0x121c1a4844b089a 0x1b9e09384590912 0x19f410e87018cde) (w 0x2254176421d8d3e 0x1a9435087e305ea 0x8fc04487d913de 0x115c2ef81650ca6)) (q (w 0xbe231ec69f0c7a 0x5ec187815f024a 0x16b430189fd0372 0x3dc088800b0b56) (w 0x1c8415782ad0fa6 0x19f4354863d0d06 0x1b9c33e42f9843a 0x1a7c0a6863d8cde))) (q (q (w 0x58a0a6c21d05f2 0x269a10ec74107f2 0x14e217cc5df0622 0x266c2e245398622) (w 0x1d8613686528eaf 0x1d843b8c1650e01 0x53434f86a70d06 0xaf4329414d8cfa)) (q (w 0x1a7c3b8814d0cfa 0xc4441b414d8cfa 0xc441b542bd8bbe 0x121a1b5c5910bbe) (w 0x16462ef85a30e96 0x5ea3a5c10513f5 0xc441b5c5df06d6 0x78c451477182ea)))))) (q (q (q (q (q (w 0x21823b9c5df05de 0xc1c52d47938bbe 0x1ea622b865e8f2f 0x19dc3d9c09b0fe9) (w 0x1f1620e87148f7b 0x18da1eac5df07a9 0xc2c40a47cd839a 0x295c11147d98bbe)) (q (w 0x7423f1c23f0e52 0x118431047f180a6 0xbfc2f6446188ca 0x201615d831c88cb) (w 0xac2406c0190749 0xda38ec2570e3a 0xa744fa414d829a 0x205607b8628853b))) (q (q (w 0x8fc044881982c6 0x20c604d88189037 0x18c416a82170db5 0x1a0a16ac13105fa) (w 0x19f432980890fc6 0x18c640d865285fb 0x1a9a17ec67d05fa 0xe0c295426d84da)) (q (w 0x1b4a295c5c10b8a 0xc7c0af821f05ea 0x95446e46d38bbe 0x4d415a81728fc7) (w 0x61c0bf86d70c66 0xc7c0af86d3070a 0xadc14e41358482 0xc7c07e86d7056a)))) (q (q (q (w 0x211a09ac241026a 0x5540a885ab0732 0x5fe075830b0fb2 0x57c00580f70f49) (w 0x5fc0928139026e 0x18643f1817b01d6 0x165c09a86a507d2 0x1a0c33e80950106)) (q (w 0x5ec1ea8564853b 0x5fc1f486190e8a 0x58409a81250d4a 0xa742cb816301fe) (w 0x534380867d0d06 0xa9209ac2fd0cfa 0xc0410c8283145e 0x23c22b859b0e82))) (q (q (w 0x87610e82a4853b 0x1154244837b0899 0x57451786fd06f7 0x23c2148423043a) (w 0xa7435483130b22 0x22cc1c28160843b 0x115c2cd87410602 0xc744528308853b)) (q (w 0x8f435289f10992 0xc8411c82410476 0x8740b180ff053a 0x4f434186a70df6) (w 0x4d417e82cb0cfa 0x1a0c365866e826b 0x4d6240867d026a 0x1e442383dd0185))))) (q (q (q (q (w 0xd4082874b0242 0x31c49781ba843b 0x1f0c41f83c305ea 0x26ca14ec4570bbe) (w 0x4e42ef817b03b2 0xf7430c829c87bb 0x2c09c806f02fe 0x1c8404186a9043a)) (q (w 0x876051821c82ff 0x15f430c83d50bf1 0x108435285650b56 0x1e8c11c82410786) (w 0x1aa419988190f86 0x5fe33e817f112a 0xa7639081390015 0xcce0dd83e308e5))) (q (q (w 0xfa430c87e302f5 0x27c0ec81570666 0xbbc138800b00de 0xc4c10e829d05da) (w 0x5fe39085df02fe 0x1c0210ec1d905dd 0xbf433e814d02fe 0x67c48b417f826a)) (q (w 0xa7601a81050146 0x285a199c5df10d1 0xf0c06143dd8272 0x46421081450916) (w 0xd408280a30242 0x22cc40f43e387ba 0x10a421183830c3a 0x12242e08301060a)))) (q (q (q (w 0x266c22b8a5b090e 0x30a2bec6a70d52 0x1bc04f877307d2 0x1e8413a800b0626) (w 0xdac3b882ed007e 0xf8c199857d0626 0x267a04fc67d0bbe 0x27c31e4333800a)) (q (w 0x53417e813502fe 0x4d60ed8514813f 0x5360bd89a913c1 0x54204fc09f0901) (w 0x177c18782ef0402 0x177c187821c82ff 0xf8e1cf848086d7 0x1eda2bec07b02a5))) (q (q (w 0x3b40a9459180c2 0x177c23a88ee8b37 0x6e44b24317862e 0x6dc15845f98b5a) (w 0x19ac04487f48c33 0x27c01b46338c9e 0x19ae2708566813f 0xbda365c2410e81)) (q (w 0x27c34f42f784ae 0xa1614285c2813f 0xd9622683650895 0x87a369c5df1189) (w 0x147c34c474b82fa 0x212c0a947718d2e 0x1e86185817a8ee7 0x48a0e3c1c70cf1))))))) (q (q (q (q (q (q (w 0x6dc32147d981da 0x158c1068912836f 0x1f8e22b86ba8c87 0x44c42380730181) (w 0x206e10480c080e7 0x5ea30cc6190241 0x20de0de881f83fa 0x267241fc18712f9)) (q (w 0x282432c4843894e 0x1b6c347484f8d16 0x1b6e04d82208d1f 0x194a429c1b50561) (w 0x180c09d485b811a 0x10b434d460385da 0x10b432446618cc2 0x122433083cb0cba))) (q (q (w 0x10b435e43cb890e 0x120c18c46618cce 0x199e47f81628633 0x122c243845712fd) (w 0xf2c22b86608d7b 0x49c33643cb8d7a 0x19860b1815f0136 0x1a9a35ec7710d39)) (q (w 0x3ca3abc6a90eae 0x21a60a881570836 0x57c04481310c9d 0x1374458486d82c6) (w 0x1a66480869890f7 0xf3c1e984250c41 0xc9c1ad885090fb 0x214613888b109e2)))) (q (q (q (w 0x244a452c4cb0b49 0xb43bb48b789c2 0x1ee44c289649173 0x23161eb87649177) (w 0x12fa373c6e70ced 0x19da468c197037a 0x1db233bc64b07ae 0x6fc4d0476d871a)) (q (w 0x237610789a291ab 0xdaa00ec01d0091 0x38449640498272 0xdae2d9882a81c3) (w 0x290a415c17910f1 0x5942354879864e 0x21ae2da886a88d7 0x17ea2fcc1770bf1))) (q (q (w 0x44403945fb84aa 0x155428f865880e7 0x23be101817a8223 0x7a233bc4590ced) (w 0x1f2c22248fd83fa 0x10d441a47cb8942 0x8342a44917893a 0x249e13a800a9243)) (q (w 0x226a27ac19b09e9 0x237c33e492d8006 0x24be4c1871e91bf 0x6c312493b92aa) (w 0x63c156401b8966 0x1f963f287b88c4b 0x25c24a2c0770739 0x252e157810701be))))) (q (q (q (q (w 0x1b5a4a8c18f12c5 0x1c840054955858e 0x132c28f863e92c3 0x1aa42bd86a10d46) (w 0x18fe01b86a5102e 0x16cc17783110299 0x25e40ec814c92f3 0x78c0ec89da829b)) (q (w 0x25e62d982ef05da 0x25fe33e81e50c7e 0x16cc4c0c92705d9 0x25fc33e8241113a) (w 0x4e4380497f8c7e 0x4dc38049838cfa 0x19f44bf89830016 0x1b9c189897892ff))) (q (q (w 0x25e64bf863f0cfa 0x25e44c083130dcd 0x25fc31f85b30cfa 0x19f409c86e692f3) (w 0x2c09b86e69307 0x25fc33e89791306 0x17cc08046e7806e 0x116440545f38006)) (q (w 0x11824bcc6910cde 0x19b41e9897f9126 0x19b642a848b090e 0x1a44337897f1015) (w 0xc74160866d0852 0xc4c18f82390e36 0x16cc0ee82ef05ea 0xc7c0fc89468cdb)))) (q (q (q (w 0x103c31088930bda 0x229436382c50582 0x18fc3368036881f 0xf4c207466d8dce) (w 0x103e2458487079e 0x1a409c85e312f1 0x19b6336803700c2 0x278418882ab02f5)) (q (w 0x198c13a89810206 0xaae21685b30016 0x542363c6a1081e 0x1b1c01b485582ca) (w 0x18fe33686e70c7e 0x1b1e0ef827505e5 0x1bf400885f10201 0x19bc1bd87f502be))) (q (q (w 0x103c21684230852 0x49409b86a1052e 0x18fc336800b019a 0xc4c4c04101806e) (w 0x20c445440f8b66 0x8e411782b1085b 0x53417a818f063e 0x17c62d981dd05de)) (q (w 0xb22080c1010d49 0x34c22742c9899e 0xa16142831c8c7f 0x562080c1010d4d) (w 0x17c43ad466d883a 0x7ec2f886a88dcf 0x1b9c24384290cde 0x147428141fb8c7a)))))) (q (q (q (q (q (w 0x18f60e188d28be3 0x16cc18982ef0bb6 0x1a8435186a9094e 0x1b9e24387a308a2) (w 0x15cc1ff83830c1d 0x266c18084f90b82 0x24421c1c7570d52 0xc4c17781770c7a)) (q (w 0x1f0a27cc5b3029a 0x13e435484570706 0x10a435086a3094e 0xb2c14b86e70846) (w 0x183e3d186a889f3 0xbd435484570ead 0x13e40f188330e86 0x7ee255810103f6))) (q (q (w 0xe0a035c06b1121 0x10a435086a3094e 0x19c424384890846 0x2c13a836b0906) (w 0x12221b5c2cb052e 0x1a8c22b84a70706 0x108c21486a90d42 0x103c14b83838c1e)) (q (w 0xdae0fd82cb06d6 0x266c22b852b0911 0x120e21184290d52 0x103c38044f98c1e) (w 0x152c1b584f709f2 0xdae0fd867d0202 0x13e62da86c70015 0x121c307c4590cdd)))) (q (q (q (w 0x7ec27c8383081e 0xaac1b582970596 0x13e416582970706 0x7ee01b81fb06d6) (w 0x1da2155c25112a1 0x19341db8325071e 0x9440c7823086d7 0x18f60b2811c89f3)) (q (w 0xeda326c28d1181 0x4dc18c43b78e72 0xb2c1c141378016 0x4da1c1c995052e) (w 0x120c25585b50e7a 0xe0c08084f70a96 0xdc37f803703f6 0x1a403085e28203))) (q (q (w 0x7ee1d48376826f 0x22b21c1c1010d4d 0x2a439b4483833e 0x81c04046c78332) (w 0x19fa373c0c30192 0x13744224737860e 0x1a9439b86a88eaf 0x8923adc66f0d46)) (q (w 0xda43c0488b830e 0xfcc0b584a09123 0x2076298881c914b 0x19e2420c3251081) (w 0x134c34e48ad860e 0x19ec3c386ba89a7 0x1dc42e0467b8d3a 0x1e1e0ba88b68ee3))))) (q (q (q (q (w 0x242a45bc04902f5 0x230618e823905ea 0xc82469c23913ed 0x1d7434d48c19182) (w 0x137429e89de928f 0x26da4a8c29b1436 0x9411b497993c6 0x25fe13a82a90016)) (q (w 0x17fa4c0c0251399 0xe3c3f54983939e 0x1fae1f285650f6a 0x26d24c2c2330cf9) (w 0x9c0d3402f805e 0x262e3b785ac834f 0x263e1f5855b0f91 0x231e11888c70465))) (q (q (w 0x26461d083690d45 0x27a22e8c5d10935 0x5ea361c15f0d86 0x16cc48d499383a6) (w 0x109421586209237 0x27e411c88de932b 0x1ddc2614999863e 0x1282261c4e50f76)) (q (w 0x1e40b7477784d2 0x26c1d1499f818a 0x251629f89449343 0x268e1e284550911) (w 0x269e0028009020d 0x101e20380d70c2d 0x14c00b81ad11b1 0x5841118221019e)))) (q (q (q (w 0xa1230bc28102c6 0xa1622f85ed0faa 0x32222fc53d1199 0x4944d948cd933e) (w 0x65c270882491b3 0x208e0d98822904b 0x185e1908617063d 0x43c07685fd0185)) (q (w 0x54c08b80ca821f 0x14742ab411780f6 0xa2c08a80f2933f 0x1740ac8157082e) (w 0x4e400482ef05da 0x27361ae804a9383 0x5ac4e7c7830945 0x7ee1c581fa93ab))) (q (q (w 0xc8418e81ab0fa9 0xab44bf82b093b7 0x1b424bfc1df031e 0x27431749df8332) (w 0x169c053800a93d3 0x9d406f82f28b4f 0x27c62ef8275055e 0x27d64a082911285)) (q (w 0xac41578199124d 0x27ee4d482f293ef 0x130a4ffc5b31195 0x12641df44c3832e) (w 0x1594255898e8933 0x11fc2ef829b0ac6 0x280627585a88537 0x1ae24d0c32d1341)))))))) (q (q (q (q (q (q (q (w 0x1f342974a03894e 0x31402f88dc8f9b 0xdc40364a05877a 0x1f6c002898c940f) (w 0x8c433e47db83d2 0x282618888ba931b 0x22022eec7ab0bb9 0x1eae2d684e90a76)) (q (w 0x213a440c5850b59 0x20c17886330dbe 0xbbc13c837100da 0xe7423985c90b22) (w 0x16ac2c3832b06e2 0x19f410382550472 0x7f42558743049a 0x220422f800b0aca))) (q (q (w 0xe762d684e90f56 0x15943ce89ff12c9 0x1a244f786808b23 0x23c41df435986b2) (w 0x19f41ac80830bbe 0x16b4126839d0b22 0x7f422f84ab0e86 0x1eac2b282391102)) (q (w 0xcac1c687b68b93 0x17242eb85db0b0e 0x8e427483590106 0x16b41ce85910cfa) (w 0x117c2558743049a 0x1eac2b2888103fa 0x7f41ce85911236 0x220422f8565049a)))) (q (q (q (w 0x1db43d7439d8f56 0x16cc3c982f10bb6 0x21b2178c00704ee 0xe343d7809f01f6) (w 0x176c2c386f70656 0x1b222c8c67d0bae 0xefc196884f10fe 0xd6404185910bbe)) (q (w 0x13a4264867d05e2 0x93412a82390b5a 0x15940fe84ab0e86 0x1eac440845f073a) (w 0x159412687e484ab 0x176c239833285e3 0xbc413c85b305de 0x7f41ce800704aa))) (q (q (w 0x1eac2b2888108be 0x1fdc43a85ad09d2 0x11cc2c385dc84ab 0x952178c3e10e72) (w 0xe2c3e443599152 0x934486439d8a26 0x16461ac869088bf 0x17263df834f0979)) (q (w 0x20ea2eec2410aad 0x1a42319c6f70082 0x75c316468188fe 0x1a262ef89148c5b) (w 0x26fc2ed46c993a2 0x1aa418886f505f2 0xbe634485df0d92 0x8843b180390195))))) (q (q (q (q (w 0x7f4100867d0136 0x4ec17781c303a6 0x24f435140398016 0x1bdc01c814d024a) (w 0x1144247849108e2 0x9d42ef83110d02 0x5d40bc85b905f2 0x1a0448581808073)) (q (w 0x5e40ba88ef0412 0xbe62ed83d5024a 0x5ea364c4ab1255 0x8c446484b90ffe) (w 0x284a36fc1df144e 0x25da37ac00b07ba 0x1aa23c9c07b0f06 0x221407043898712))) (q (q (w 0x12342be878281c3 0x46c01280c28afb 0x1bbc20689168f3b 0xec08281188ddf) (w 0x1ede3f681188f57 0xc2c0a3817b0076 0x51e1ee8125061e 0x1b123dfc1250fd9)) (q (w 0x10f432986a50df6 0x1e8c34f846b0dde 0xec09087c98842 0x1f9601b87bf07ba) (w 0x1ffe35287450195 0x1a7c29d847d0d49 0x213e210843d108e 0x213c35386fb0b45)))) (q (q (q (w 0x21b609287e0909f 0x4843298421109d 0x5242ec85791186 0xf7401d87bf0232) (w 0x1f9435481470b66 0xd54450484f806e 0x230c436884f0186 0x48407681450292)) (q (w 0x1efc3f286a90232 0xdc0a383dd0076 0x51440d817a8077 0x1afc065435581d6) (w 0x5140bd82090a82 0x49420a87b701d6 0x51412985d8828b 0x1a7c1ee80350b66))) (q (q (w 0x1f2435441458842 0xec0a3814504a7 0xd520a2c46b006e 0x5140908123004a) (w 0xdc1ee80350076 0x4943f681208077 0x94a0a2c3dd006a 0x1efc08c81491186)) (q (w 0xf7401a8147028a 0x30a01dc03b006e 0x4242518025029e 0x59407680e5126a) (w 0x48401f81650246 0x1a920a2c03f02ca 0x93c12b867d0d96 0x10f43c186a7022e)))))) (q (q (q (q (q (w 0x1a0c0a2848d0926 0xc3c0bd411782ca 0x5942be815701d6 0x1e0c03d846b091a) (w 0x51e3f080c2828b 0x51409283dd006a 0x594249878300f6 0x24d20a2c46b009e)) (q (w 0xd40b284a30fb2 0x524247879c84a7 0xf7401a82530296 0x207a0a4c46b02ca) (w 0xbbc17681510516 0xc3c3d0414b8bbe 0x52e0a580ca84a7 0x52c03c879302f5))) (q (q (w 0x594206848f0082 0x24d20a5c25308d6 0x52c0aa84a301da 0x5940a2814904a6) (w 0x1ec0a34145809e 0x4940a484930f06 0x11ac0a2803f022e 0x64208bc04f02ca)) (q (w 0x120404f80a5141a 0x59402783dd0076 0x1dca0a2c177022e 0xfc51c40b7816e) (w 0x94090414782ca 0x51e01f8165028e 0x52603d83ef0195 0x59405b80ed0bf9)))) (q (q (q (w 0x159c26485a4816f 0x211c35386fb016e 0x51401f81650292 0x154205bc1470842) (w 0x1ec42386a70df6 0x108408b869f028b 0x2de05b86a5028e 0x59405b88570195)) (q (w 0x108401f81170d3e 0x185c33e40b7828e 0x20c05b8239049e 0xf0c0a280c2816f) (w 0x45c34f81650916 0x1bea0a2c0b7007e 0x5140a3c6d70b5a 0x51612781bd0cfa))) (q (q (w 0x5140a4c8570191 0xfc08b869f02ca 0x1d140a44145816e 0x1a7c0b281450d4a) (w 0x2dc01f8177022e 0xfc0b28122828b 0x1cc20a4c1450842 0x30606081c100f6)) (q (w 0x93c0de81470cf9 0x484084802b0182 0xfc0b285fd0d4a 0x3b40a28421016e) (w 0xd82060c14901ca 0x484005832b005a 0x30c0de806f00f6 0x3b407280c10192))))) (q (q (q (q (w 0x2dc0a284210292 0x212205bc03f02ca 0x554060c97708a2 0x516075804f04a6) (w 0x45c34f80350ff6 0x13c317817b02ca 0x25c20a3c0f7016e 0x2dc129814707ba)) (q (w 0x1bd20a3c5df009e 0x5ec07581470f4a 0x5942ef82d10c5e 0x51e02780b704a6) (w 0x1a7c176814504ed 0x2dc1298165022e 0x51601a8007009e 0x24dc0a4c2390e81))) (q (q (w 0x104c4bd811b0d4e 0x5540a884770732 0x16cc317817b01d6 0x45c3418035028a) (w 0xec02780b704a6 0xa520a2c165028e 0x1bc20c800b04e6 0x3ac0aa815108ee)) (q (w 0x45c2d9862f02f6 0xec02780b704a6 0x52e0a28165028e 0xb3417786f51325) (w 0x51c01d81450296 0x13c05b825302ca 0x39410e800a828b 0x2dc129807902a2)))) (q (q (q (w 0x51404f803b009e 0x1bd20a3c165022e 0x5ec075815100de 0x59408b809f0076) (w 0x51c02780b704a6 0x3040bd4147828a 0x1a7c0aa815100f2 0xec02780b704a6)) (q (w 0x59408b8145013e 0x1a42060c147006a 0x114436786a51016 0x1e40ab80c3021e) (w 0x30407680eb02f6 0x13c05b82530d3e 0x45c0a2809f0076 0x3060a3803502ca))) (q (q (w 0x55c061884b0241 0x594075817b00f2 0xd40608119021f 0x13c05b8253028e) (w 0x45c0a2809f0076 0x76400540c182ca 0x43c3f7817b006a 0x94c31e80e501d6)) (q (w 0x108404f803b016e 0x115c0b28145090e 0x1a7c02785b30d52 0x382087c0c1022e) (w 0xefc016810901ca 0x43c07b89010d22 0x16cc35487c30786 0x19f404f803b0182))))))) (q (q (q (q (q (q (w 0x45c34f8165028a 0x30602780b704a6 0x2d408c40e1885a 0x2dc129816502a2) (w 0x2d607080c1009e 0xf7401d80a30901 0x304027811702ca 0xf0c1e487fe8077)) (q (w 0xd405186910912 0x2c03187ee81c3 0x1e40ab845101c2 0x2d407280eb02f6) (w 0x2dc12980c10076 0x13c0b281170d3e 0x1e620d80f48077 0xcf205ac03b0cc5))) (q (q (w 0x3061da80b78052 0x117a070c09f0885 0x147c2e140e58a5a 0x8cc0d3823081eb) (w 0x45e04d8680821f 0x11ba0a2c87d0911 0xae405a414782ce 0x1a0c38783210cde)) (q (w 0x52e33e8241016b 0x13c0a586ff0d51 0x5463e886628297 0x185a0c8c683013e) (w 0x52c33e8191022e 0x185a08bc67d0482 0x19f412081171292 0x1bdc21d88a4822f)))) (q (q (q (w 0x25244f7414b810e 0x69e0ef88c08323 0x1eec2d5878b02f5 0x8762da85490956) (w 0x43c28a84b90b59 0x2184102820d0462 0x77c10e817902ea 0x13c08b854b0b6a)) (q (w 0xc6c471421d8df6 0x147c2d585790b86 0x1aa437d821d0d46 0x10f43d1869e843b) (w 0x1bec354821d0842 0x87634182b90cc6 0x11f4329803b0c1d 0x108421e869f090e))) (q (q (w 0x10c420287ce84e7 0x122424383d3079e 0xaec15c869f08b2 0x1fd213bc66f0d06) (w 0x3fc07e8303010a 0x49c124815f063e 0x216379816b0ca6 0x291a07fc25f1071)) (q (w 0x21d42d585870c66 0x132441c425f82d6 0xa2e38185ad0d22 0x194c07f80850d21) (w 0xadc337827704be 0x198c10e8273056a 0x21637d86830572 0x7e41458a4b0d3d))))) (q (q (q (q (w 0x194c124831f0612 0x9cc042813d0076 0x198c10e85b90b66 0x1bec15c82b7056a) (w 0x21602782cb0d06 0x91c184827f0541 0x4f418e832103e6 0x187207fc5b90596)) (q (w 0x122422583d307f6 0x113a09ec45906f6 0x1a041b4899d0ade 0x3ec09e869f0296) (w 0xbb417581250386 0x194c15082a504c6 0x91c12486a302e6 0x69c17a81f305fe))) (q (q (w 0x19bc2d9831d0642 0x1a0c08b808501fe 0x16d40d340ff809e 0xa9401d80fa827b) (w 0x1dec124866f0ca6 0x21407f86a90642 0x11743ad40858d06 0x10f412f86a901ff)) (q (w 0x119c3ad414b8cde 0x10220d3c66f0d52 0x5ec3dd86a1094e 0x16e4188830d04e6) (w 0xec0a5869f034e 0x224c33186530c82 0xaec15a82990492 0xc7418f86fb0572)))) (q (q (q (w 0x152c341804f05ea 0x23da10ec4f7010a 0x1eec49986a10af2 0x178212fc4f702ea) (w 0x131c50682350182 0x129c35088751052 0x1222060c4f7095a 0xa6422883210a9e)) (q (w 0x5ec28e825f1186 0x21840e181d30a02 0x21408b854b0d06 0x97e139804f0b66) (w 0x9de0bc85891265 0x5f408b80c104bd 0x16cc13b8273010a 0x3062a584f7009e))) (q (q (w 0x187423083cf0911 0x10a417f81730bda 0xc7412382430846 0x1a9c37d87410aa2) (w 0x514243425f8d06 0xf4c215848a828b 0x17b40a2846104ef 0xc74123824305fe)) (q (w 0x30433182b90fa2 0x30610e868304be 0x90c184827f05a5 0xae43e8831d048e) (w 0x304337803b0cc6 0x16e402782cb0d06 0xf5c3aa89b08183 0x16cc06086530492)))))) (q (q (q (q (q (w 0x2312060c21d009e 0x9dc142425f8492 0x276c1238243028a 0xec33182b90fa2) (w 0x69c28f825f0ca6 0x152c34180c10d52 0xe12060c4f7010a 0x3ec0b1815f0026)) (q (w 0xae418e830102e6 0x91c04286830cc6 0x3fc33740138486 0x3fe354854b0076) (w 0x3fc33180130fa1 0x4e35484f70d06 0x1a0433181470cdd 0x1bec15c83070786))) (q (q (w 0xc8418f876511e6 0x1aa400986530492 0x4e060869f0d06 0xae433182730515) (w 0x1a0c12483210df6 0x4c2d980c10d3e 0xec0a540ff809e 0x1a0c37d82b90cc6)) (q (w 0xfe43fa41458a96 0x51e042803b0cde 0x1a0c07d82a310ed 0x51c331804f0b66) (w 0x3fc32981450642 0x874060869f0026 0x8e444e401389ee 0x13c0ef82310183)))) (q (q (q (w 0x4c351808502fa 0x28413040ff822e 0x184005817702f2 0x152c45e88cb10c2) (w 0x77c11886d10b6a 0x1a8c042817d009e 0x4e07f81170026 0x8d42b383ad0981)) (q (w 0x5ec51384e10326 0xc343c589bc810b 0x1d0434140a18b66 0x45e0ef874281ff) (w 0x159a0a2c3690a05 0x2ca0a3c6150756 0x52e2d9855b0df2 0xeec186822d1215))) (q (q (w 0x14ec29e8379010a 0x12f426f814b0aca 0x178451a8193028e 0x1a9438d81170b66) (w 0x8e42cb804f0026 0x137c491408581fe 0x20020a3c6f708d2 0x1d1c2ec84210b1a)) (q (w 0x52e18e82f5028e 0x1b820b9c1b109ad 0xf142b6861d1026 0x114428e84890a02) (w 0x108c2bc85d90bae 0x1e6c0b985a50b42 0x1a9413d814b0d3e 0x7cc17a84af0472))))) (q (q (w 0xd3c05b414b863a 0x64c33582350982 0xda42f840b789c2 0x12040a385db02e7) (w 0x74c05b817b0296 0xc7446082f50386 0x16cc34180850d22 0x4c35281170d46)) (q (w 0x1bec07f8239009e 0x147409440858b2e 0x230417a81c30a02 0x21435084a7063a) (w 0x165c07f82390df6 0x1a9408b86a30b66 0x42c04f0026 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(7,653661660108608198324290461710),(9,1491057),(13,257522661627154357582092107847),(14,114910240563337),(23,13356163207),(25,1139543212648267957),(27,186),(28,5132043911673192086503807662874797),(29,100066095472785),(36,1004405532851937419),(39,1523894),(43,22669609881788658368208936),(44,71333560143779537324466315),(45,544755279439118145865691332752),(53,999913480378474635),(57,616559730283776518244101374091),(60,995394484165582994),(66,1139534962753921145),(67,1013431976714248337),(79,123160269013145),(80,1139540460647653546),(86,113261375783055),(87,576949579732901759349121204358),(89,9335178530960275210428),(90,100065289936944),(95,544997684231667760),(96,1548465),(112,8265145767050023076014),(114,75567051289957547115929773),(122,563013732679901244),(125,12215058455),(128,74961887318280646809296993),(129,824242854582894726),(135,8486322025807343861928),(136,70727473672761117879173136),(139,9335137998015013806255),(150,563012083009781808),(153,222654258888719),(154,9224435015574619644077),(155,8486502186833526481030),(158,129205167054904),(159,1866202061346350925282251137851418),(160,9298280541963551113388),(162,59380809195562),(163,9335137995815923720368),(164,11879260215),(166,9334894775043940892811),(168,10200997936),(185,130299309187114),(191,67404514305009850864844948),(192,11677589530),(194,1139543212648169648),(197,37480832969660159670714408),(200,648574974881562671),(206,1040455770549117063),(215,8389599285),(219,126455515504777),(221,594274089419844137426158207116),(226,32340684347767820887670790),(227,1116992773615460380),(228,1135043453593067613),(229,12282282007),(230,213856219643910),(231,17531121683048928624328710),(242,12684501039),(250,8389361717),(253,114912589373578),(290,3691323409),(297,103916399558813),(298,9335174030109896736975),(302,131953275027600),(306,7583793169),(308,1085489020795486384),(310,136343133216785),(318,1378133375638200343),(321,213308745850927),(324,100617126535303),(333,75264524664632913906360496),(334,8523328107792261324935),(341,1085468127255666827),(350,9335110969817562456218),(356,2434168958625181997713866424156184),(359,1085495068646301872),(362,8389091375),(363,75564763632450092364177547),(376,626472924402976965725456400541),(379,1085494517682217105),(380,626473226044167590267474895021),(381,237590),(382,1425552),(388,37478951172067865624117276),(394,1171478),(395,1139533315029967005),(396,138548934877272),(401,220457719136328),(409,10470252679),(422,1918682085887265816582),(428,1139547611097399503),(434,414374601259433990),(437,614091105900292574227858055366),(439,9224457533572756660429),(445,6510190618),(449,9150621010532305518689),(450,27179311110),(452,138546585993272),(462,9224435015574619824334),(475,8892330559207405863110),(476,8191291231262544814215),(485,9298276019117101285473),(488,1139547611030405301),(490,1067475719784079514),(492,1013429227197423769),(494,102814874558598),(495,123709286916303),(497,15034212431),(504,132506252378321),(506,96768164479022),(508,3288653839),(515,28110587807869520008265734),(518,123709890822301),(519,76471457997153916479946886),(520,68725986967626),(534,1237135),(544,136354476007629),(559,9224457507731615899821),(560,1837521980522823709),(562,1842005785652297757),(569,139103053611165),(572,12282380314),(573,138553499295900),(574,62128917250065),(577,1053969320290738311),(588,68010268703100948509368462),(596,932341341543014539),(603,108807751488354105707266086),(609,75264155684699497704005766),(614,552187755378176438376726691979),(617,1135020366264647741),(618,544999334170198057),(620,9224214305103185821742),(634,74962256293718160435437736),(636,1085468127255675049),(644,76473229078270016700874939),(647,16846184619),(651,1062978720112394410),(660,37783101318056363772248104),(661,309520072802661997625461055560),(662,1121528813870096557),(668,9335110969817562456220),(706,1121528814004240556),(711,138555110105305),(712,1139547611097399374),(717,66498779112442267255906444),(718,211690075019395083),(723,7637740269920173834383),(740,1044962122311278798),(744,9187491980683802968253),(750,62129655382063),(753,8486502186836680622214),(754,68727597580338),(755,213308745809960),(756,222652312666118),(757,224851335921670),(758,224853617901608),(759,3350793),(761,1992356458997280227334),(762,85771570864144),(763,220455571390504),(764,1121515066954801321),(765,1121528812594897041),(766,132505379938449),(767,8228094636420488282251),(768,3186983),(769,75566091820550744108662930),(770,3186987),(771,8892118868581959295122),(772,3186995),(776,1053965465020031072),(777,9298262516566905512115),(779,3221610510),(780,7969817691493806317718),(781,218258695880776),(782,222656742391880),(783,67103057766501668680491147),(784,224306009833544),(785,623996742093032377856596467912),(786,100617260753065),(787,179771359182854),(788,824241198402494478),(789,623996742093032377856596476104),(790,1058442131310518414),(791,842269349196734606),(792,12282101807),(797,1121515062860415036),(799,40683675246611),(801,9298244509318241558704),(802,131953073455164),(803,1053937981860438171),(806,1139548159443640499),(816,113260167028758),(819,113259361722390),(820,9224457533572756496557),(821,1085494517749383337),(822,74054823978158554413744268),(824,138553498763357),(827,8855139796093802094673),(829,9298212968722586370140),(831,563012083009683516),(832,15101321294),(835,824254950418817166),(836,1004405533187612826),(839,138550948364302),(844,1080977167783157782),(862,9298240005716868702286),(864,8634076139426289926282),(865,12483526678),(866,7583760401),(867,70729798237272470224715911),(868,8671005655820032925834),(870,8191331766408306016398),(871,116562259992721),(872,1058448728514674830),(873,8670987650768647307402),(874,100617059246215),(875,7583760431),(876,12282380311),(877,43433930907690),(878,594282553118138617285909274763),(879,72846451641952372308476079),(881,9298244509318241714380),(882,132506722082992),(883,515044717463179285298995609736),(884,9224457533569333829771),(885,1139543212648366288),(886,1121524414548639913),(887,8892344075500691628185),(888,75566571647566393403326620),(889,1139534415280070816),(891,139103322218696),(893,16644489273),(894,213310893555784),(895,16980361403),(896,10469777455),(897,16779059407),(898,136904834941030),(899,103916131229862),(900,1044962120432017583),(901,1040432130981970062),(902,76473782561672416254984396),(904,842269348726947979),(905,1135035759427665981),(906,116560246309013),(907,123155772080155),(908,842269899086766219),(909,932347939015483531),(910,8892267492867153510545),(911,9150670557827942449320),(912,102816619372691),(913,132505715417264),(914,1135039063399211180),(915,8523395675534191083655),(916,3758481425),(917,8634076139426088599690),(918,6494024117452704669832),(919,68727597662268),(921,1918659564040838266886),(922,58830784905258),(923,563012083009683485),(924,132505379938511),(925,32439284351002),(926,1126029114626760843),(927,1126029114626662539),(928,8120623152),(929,1139543212648317098),(930,132503232192657),(931,9335178522158275690552),(932,1139547610761617589),(933,91812442529834),(934,103915594293390),(935,96218677321870),(936,1139548161054572653),(937,8892330556458223648903),(939,9187564043226314383566),(940,1044962122311188519),(942,1135020363916157006),(943,1085491220020134095),(944,79172957823023),(945,131951059410991),(946,563012083009585200),(947,121510599164104),(948,9150670557827942711496),(949,134704738697353),(950,128657693171867),(951,136904298930380),(952,72544183180914497052966990),(954,1139543212648243404),(955,72846082666535204345479328),(956,8154384215269987958920),(958,72543851211628798608523421),(959,1135037413930541228),(960,563012083009732682),(961,123709622419609),(962,1085481867526471705),(963,9298244509318174343337),(964,9298244509318241820880),(965,1126034609567867050),(966,5301813265),(967,68725986902042),(968,5301985306),(970,1126002722589589565),(971,68727262158877),(972,1085494518957400233),(973,66526963687497),(975,68725987016733),(977,8389402712),(979,544997684231815238),(980,1134986277444886544),(981,6752269527285920596103),(982,114906549289064),(983,999913480378728583),(984,1085491219147604103),(985,5301985309),(986,8486502187386772472008),(988,1035928531555958952),(989,136904701575337),(990,1080949679992725551),(991,1269911),(992,1040455772629557383),(993,8389402704),(994,134702188167317),(995,1080992019110232231),(997,74961702850853658038632600),(998,307042983687456023622700843014),(1000,3691380761),(1001,12282380423),(1002,224858516987944),(1003,68726658031645),(1004,7969952794534623781000),(1005,70730646949642641522131115),(1006,1450044),(1007,132506990542904),(1009,1135035756072149085),(1011,139104932831445),(1012,563013732679901276),(1013,596757829582516454190334148784),(1014,1237018),(1016,10994736881380184383515),(1017,76473782548158868056817868),(1018,237582),(1019,136905372786904),(1020,139104932790485),(1021,1269782),(1022,9187564043226314293448),(1024,8892344075504718643412),(1025,9335178537559492624589),(1026,8120664119),(1027,58830046773327),(1028,9224435015574619922637),(1029,62128917282895),(1030,355825054036115463),(1031,9335178537559157080281),(1032,68727597793372),(1034,824185123242172430),(1035,15772401851),(1036,100608535552014),(1038,1139543212648112304),(1039,98967926169768),(1040,62871706699349633019265160),(1041,36271648864101102483046444),(1042,72846303851798961763590289),(1043,111605799575566),(1045,9335178537559492362413),(1046,9224214310052061986962),(1047,9298244509318241714379),(1048,100610615935023),(1049,1058449279075721355),(1050,8892344075504718610592),(1051,128105185681579),(1053,65289816489413132611166344),(1054,16712007797),(1055,481942341645951023),(1056,123160135016604),(1057,58830784946218),(1058,1044962122311344334),(1059,136903761952921),(1061,14832836817),(1062,136905372664009),(1064,623997044287575755326783643816),(1065,100617193595030),(1066,56825306493165181198278796),(1068,139104932921525),(1069,79170139185167),(1070,1139539913106481325),(1071,1139547609687875765),(1072,9224218816401273946282),(1073,17531343052985563827470346),(1074,5301780497),(1075,842273746773524627),(1076,465519862336850895076083253388),(1077,76171182131347188388020378),(1079,136905372663977),(1080,7969754636150751019153),(1081,76171514195260714266558664),(1084,1121528813467541680),(1085,1135044011470151860),(1089,9187564044322335940742),(1091,1085496716772614289),(1092,9224218816399394660499),(1093,463901001343385614),(1094,9335169523212338495688),(1095,1139544862318485724),(1096,563012083009732687),(1098,1269774),(1099,109408387129442),(1100,121510599155912),(1101,14757656497436332810258),(1102,1548336),(1103,100067437764751),(1105,626472622134709627167821955244),(1107,76473745582605979170234528),(1109,136904030486741),(1110,1116978477884440637),(1111,138554908549300),(1112,138555177107636),(1113,222104838873135),(1114,1126002723327918234),(1115,8228090128972100378763),(1116,119310837670039),(1117,8486340044054479618216),(1119,1085463729074946190),(1120,1126002722925264952),(1121,1139540462862303419),(1123,8597218666330316988586),(1124,1040428282691272873),(1125,1126003273486385299),(1126,554660008236503444125805297800),(1127,128658364219558),(1128,1040455771018895529),(1129,97318255058982),(1130,128103306305670),(1131,98416425255046),(1132,75564763632450092364177435),(1133,127005875363990),(1134,130302598029450),(1135,127005875372078),(1136,31131758528153741401669642),(1138,1040455772562309263),(1139,76171219020329538498928782),(1140,1121528813870399654),(1141,1013431426220679325),(1142,68010268685087100091564192),(1143,130304208887976),(1144,128108541304966),(1146,126458401448070),(1147,63778855903282),(1148,1121528814205788361),(1149,1126029114627170474),(1150,1053939631262097546),(1151,113259361722383),(1152,5301985302),(1153,9224457533572756381866),(1154,131951865233435),(1155,62129655578671),(1156,842269349062525062),(1157,9224218816400871252138),(1159,1139547060938694829),(1160,9335169523759611076788),(1161,9298244509318241452204),(1164,1040455772562309254),(1165,9334894774494990540970),(1166,9335178530411660140717),(1167,1139539913509036205),(1168,623997346519062210572633743530),(1170,1130531065322496166),(1171,842273747645841542),(1172,58829241442318),(1173,8670987641421523443850),(1174,17531416866987303042629638),(1175,623996742093032377854448730280),(1176,76473561182725831608721580),(1178,123709286916241),(1180,563012083009773610),(1181,623996742093032377855321178280),(1183,9224457533572756398253),(1184,1121530463741853863),(1185,9298280541413661114535),(1186,72845898136035275971076235),(1187,1135043459364593742),(1188,9664061455),(1189,619026846056118565188234576006),(1190,1121523315976298665),(1191,621516630368206037593225756806),(1192,9187564043223227039917),(1193,58830784872486),(1194,66528037167129),(1195,123155503849561),(1196,1080994218401956011),(1197,1080981022584717456),(1198,136354475475033),(1199,1135035757279961163),(1200,842273745901011078),(1201,96768768655499),(1203,1085491219280551951),(1204,1130507422601216166),(1205,9298280541963685331113),(1206,62129655521297),(1207,127558382452825),(1209,918845935957803149),(1210,900812294585450633),(1212,842273747377684630),(1214,58830852251686),(1215,8670811988390866919562),(1216,824254950485975175),(1217,8228090126223656927371),(1218,96768432914478),(1219,103916131229846),(1220,74962293209700666021634215),(1221,136904768757964),(1222,96768433111086),(1223,619042866094341096473919889614),(1224,128648229806094),(1226,1837521980254421017),(1227,136904768463029),(1228,127005874855996),(1229,16912425077),(1230,58830449401898),(1231,130299711848496),(1232,109406776320047),(1233,6510207053),(1234,128100286128166),(1235,10201784459),(1236,842273747646120104),(1237,18438258805648117498970122),(1238,9224286370945775779996),(1239,1058449279075877039),(1240,62128917282833),(1241,75564763632450092364177562),(1242,109413689245831),(1243,842273747176325270),(1244,842273747176317063),(1245,34155733450810477590773809),(1246,1139544861982556347),(1248,75565981270691241404899467),(1249,12282093703),(1250,16711819465),(1251,7674777890850203615367),(1252,9187491977930661314694),(1253,9298262511619103187123),(1254,977373488317800582),(1255,8302025739450220544153),(1257,76171551088751611135533226),(1258,8302025739450220486801),(1259,127005875388591),(1260,1040434330542112918),(1262,1135044011469734057),(1263,8670811988390866698375),(1264,1139513522210095258),(1265,100617059377302),(1266,1121530463204769945),(1267,1008919573410086987),(1268,842269349196734603),(1269,12483526683),(1270,9298280541413661106343),(1271,463901001410535438),(1272,1004405533523132563),(1273,43435675926575),(1274,9298280541413661188263),(1275,842273747377504394),(1276,7583793199),(1277,75564763632451192010113178),(1278,9039909001651203514542),(1280,136905574195369),(1281,1117021358502240355),(1282,4807480784314668964044092661153928),(1283,62569475095823889286135947),(1284,626467180086723777838246633640),(1285,68727597793340),(1286,98967926202513),(1287,127005875183751),(1293,136905574195431),(1294,136905574064281),(1295,623997044324487282614945054891),(1297,1085497267669303441),(1298,1085466478122492072),(1299,132503232192687),(1300,1013428677307007121),(1302,68725986951197),(1304,9335137998015349260457),(1312,136904768585881),(1314,8302025743848803926161),(1320,6510215197),(1325,68727262158908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2494784,get4 s2494784 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2494784 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14743a485850ac5 0x2de0e181d30a02 0x173c07fc9e50cc5 0x23042b182b90a76) (w 0x1a0c05b890b118e 0x4c352804f0b66 0x14ec2ae80fe816f 0xc842c487490572)) (q (w 0x129c05b8239144e 0x1a8c341804f0d42 0x5ea05bc0130d4a 0x253426e80e510b2) (w 0x45c04286a7016e 0x4c352804f0b66 0x2de50d86a6810b 0x227c1de85df05d5))) (q (q (w 0x1ce40a0882f044e 0x10540bc8291051a 0x2dc3fb8845115e 0x137425f8085009e) (w 0x2de00986a50d4e 0x77c0bd878b1435 0x253405b85b5127e 0x13c00986a50d4e)) (q (w 0x8e437d8320816f 0x4c352856701cb 0x45e37d85a081ff 0x1722094c5970992) (w 0x178425e80ff0762 0x13c0ef85b50a36 0x1a0a07fc5970252 0x165c08b414b8292)))) (q (q (q (w 0x12f41d685c8822f 0x8cc08b84c90ace 0x1a0c0a480130d4a 0x8760b386ee834f) (w 0x52c121c1291225 0x266c07f81a703a6 0x4c352804f016e 0x74c12140b7810a)) (q (w 0x4c352804f03be 0x5d409e891281ff 0x13c07f810f118e 0x165c37d80130d4a) (w 0x2dc04286830292 0x16bc423815081ff 0x23ec28a878b0aba 0x52651382390b6a))) (q (q (w 0x15cc31a8299096d 0xc8418f82b70faa 0x52e35086a3094e 0x8e40a581df0291) (w 0x1a420a8c6a70d4a 0xf0c1d483630742 0x159c04185b50a36 0x43c463823312d6)) (q (w 0x43e00986a5009e 0x15cc1fc829f02c5 0x52c25384c90966 0x77c0e986a31226) (w 0x13c3418151021e 0x21435480130d4a 0x3fc35380b70d42 0x1a441f2869e81ff))))) (q (q (q (q (w 0x18841e1832f0912 0x16ec29185650bda 0x14040c1851d0a4a 0x129c26484b10966) (w 0x77c0e986a31226 0x1a0c027810f0386 0x160c35080130d4a 0x1aa42bd86a70b02)) (q (w 0xc7c2de8500821f 0x70c0ef86a3094e 0x15c280414b8d42 0xc7c15b85bd09fe) (w 0x52435184a70642 0x1a9c08782390296 0x1a8407f857b0b06 0x1a0c04286a9016e))) (q (q (w 0x4c352804f0596 0x11742e240578426 0x242c17a82530cde 0x5dc354899b01ca) (w 0x16d43c58a1b0d4e 0x4c35284ab0dbe 0x13c02b84ad03be 0x21429880a0810b)) (q (w 0x12b425586df03be 0x4c352804f00ae 0x2160608a3080af 0x28448d817b10c2) (w 0x14c402785b50956 0x28600986a5095a 0x2cc2fe82591039 0x5ec2c486fb0fbe)))) (q (q (q (w 0x26f42da85db0832 0x13c00986a50a62 0x244442587ba8167 0x5dc29885b50bb6) (w 0x12b425584e10dd6 0x2ca05bc239113a 0x2ce027817b061a 0x15c05980b71461)) (q (w 0x76c25580130d4a 0x286256804f0142 0x201405bc87b0d4d 0x1d82060c4ab05ea) (w 0x19f42d189570076 0x266c34182bb00ae 0x194a072c66f0142 0x39207fc3f70e52))) (q (q (w 0x1a9407f869f0f2e 0x1aa402b867d0026 0x2844cd86830576 0x1f7c283886081cb) (w 0x12b42da82bb01ca 0x4c35280a10182 0x1a9405b804f0d06 0x2de05084ab0026)) (q (w 0x4c35284dd0281 0x5dc12c80a10956 0x9b402b80b702f2 0x15c33e86830ca6) (w 0x159c11c80b48183 0x1a9c4cd80e50252 0x28435480130d4a 0x2d435440e58182)))))) (q (q (q (q (q (w 0x502060c0c10142 0x39426e80c10472 0x12ac05080b702f2 0xc72050c0130d4a) (w 0x198c15c89950faa 0x118c233866f0076 0x119423040b78d06 0x1e6c18e803b0cde)) (q (w 0x1fe435386fb12ba 0x8f411d80b70d52 0xfdc34f85fd0cfa 0x2de21080130d4a) (w 0x1d0435487f90d4d 0x17f434180b7016a 0x1a7c24584210912 0xf0c00986a507ee))) (q (q (w 0x1d6435040b780ae 0x263c0e1888b044a 0xda435185b50a36 0xd8c3488653011a) (w 0x9143e8800e8183 0xd1431085ef047e 0x1224245840b06fa 0xe8c19680c10d3e)) (q (w 0x2dc329808d0742 0x1a94341804f0d22 0x28402b867d0026 0xbc4136400f8786) (w 0x1164354866f0626 0x1a7c1f4865308ae 0x1224245842107ca 0x15c33e8683009e)))) (q (q (q (w 0x3c1f2869f0786 0x2ca007c0130d4a 0x61437581db037a 0x4c352804f0e86) (w 0x882059c0570142 0x266c08b40b790b6 0x198c01a80308183 0xa8415382b901ee)) (q (w 0x1ccc066826b0016 0x23411e823b0ca6 0x87c04180930132 0x222c19d81a304f6) (w 0x1374274817b030e 0x30435384eb0e0a 0x4c35286830992 0x24e02b867d0d22))) (q (q (w 0x8e404cc0b5016d 0x78c0ed80930ace 0x4c352804f0386 0x15c33e80b30d52) (w 0x19f205bc00f0d22 0x107a04cc0570132 0x5ac077858b08f6 0x5ec195803b108e)) (q (w 0x31c27584e911aa 0x17c3538401018a 0x30400280090e7e 0x159c32984c90126) (w 0x1aa404c8239047e 0x1a4402b867d0166 0x4c3528903001e 0x28405b88fb0a36))))) (q (q (q (q (w 0xa8201dc04f0b6a 0x17042e3856d0636 0x22cc1d0861d0702 0x216c4f74093842e) (w 0x100c1978093016a 0xcac13d84b50966 0x1c14274817b030e 0x132406086a709d6)) (q (w 0x19f400986a50d06 0x185a049c6a900ae 0x8e405a8653011a 0xec04980998ace) (w 0x15c33e80b30d52 0x1a94481800f0d22 0x146c1b188fb0026 0x28405b85150a3a))) (q (q (w 0x279201dc04f0b6a 0x16243a483970aba 0x1c1425f409390be 0x88c4f7817d0d42) (w 0x24c3a28653011a 0xc8435382b90cc6 0x23635282390e82 0xda4403856b09fd)) (q (w 0xc342c685d908a2 0x1a9c0bd832b022e 0x1a84382866b09be 0x147429d853d107e) (w 0x2342b385650992 0x1a94341804f0b66 0x1a8c00780a10026 0x15c33e86910076)))) (q (q (q (w 0x20fc38286a6811b 0x4c34184c90182 0x1aa404c80570cfa 0x1a4401d86a3011a) (w 0x15c33e80130d4a 0x1654500403b801e 0x2d4353825902ee 0x82402b86830e82)) (q (w 0x1a942b382390ac2 0xca4354800f0026 0x3c00986a50dc6 0x211c331408d89ee) (w 0xc8435382b904aa 0x1a0c046853b0e82 0x159c11c85610076 0x23600780130d4a))) (q (q (w 0xc8415c8a410cc5 0xdbc2b382390d06 0xec050804f0b6a 0x23435180130d4a) (w 0x1d04353403b801e 0x159c11c86830076 0xee00780130d4a 0x51c23987010d3d)) (q (w 0x5ec186858d0bb2 0x30433e85b30a7a 0x13c37d87df0aba 0x1384264800f00ae) (w 0xec26e86a709be 0x302046c0130d4a 0xcac37d87df0a76 0x137c26e86a7011a))))))) (q (q (q (q (q (q (w 0x132400780130d4a 0x20fc351408d8076 0x61446987428127 0x1a0c05a81908133) (w 0x1fc40b040b38cfa 0x3f40af40b59116 0x2d404a8133070a 0x9ec45982830c0a)) (q (w 0x8ec2b2853502f6 0x1a9c27580b30472 0x13dc02782cb0182 0x132404980990d52) (w 0x1a8434181870076 0x19f4050800f011a 0x3e00986a500ae 0x4e176864705d5))) (q (q (w 0xef41df83511131 0x11fc1f380a51452 0xee23f83e7093e 0xf9c23f843b11d9) (w 0x8e430b404f9452 0xef401d867d0106 0xee02783e708fe 0x1dfa027c1310d19)) (q (w 0x19f202bc20d0ba6 0xa24005408d849a 0x22742ff409392c6 0xab413a80930472) (w 0x20f432e4099831e 0x129c19082c70ae6 0x192438486590cae 0x2c36a802d12fe)))) (q (q (q (w 0x24c11c81bd0132 0xab4158826304ea 0x78428d4093831e 0xe2c410409986ea) (w 0x2ce06f88888143 0x1b4205ac13b05dd 0x2de0ef8233036a 0x1b22060c1050205)) (q (w 0x93c052809d1192 0x1d9a063c0b703be 0x39608c811d06ba 0x9a2077c06503f5) (w 0x287408340fd9096 0x13e4512823081ff 0x2724070410384e2 0x17841718236821f))) (q (q (w 0x230c1e6899e822f 0x46622186f70d02 0x5c443488411185 0xc9421c807f12b2) (w 0x22c435284150232 0x94404985ad0b52 0xb840e98687037a 0x260411c881f05b2)) (q (w 0x9c413a86d10512 0x249c08289c30552 0x4663fd82ee80ff 0x114417a88c30a1a) (w 0xde434f8487063e 0x70411c8481138e 0x271419285df1386 0x5ba094c35b0842))))) (q (q (q (q (w 0xbbc46180c30286 0x233440f8209040e 0x12020a1c2710622 0x21020a3c76d138e) (w 0xf520a3c14702fe 0x5c40a388c30ff6 0x50e48e83110286 0x22c4255812902f6)) (q (w 0xaa407b835b098a 0x177c016801f1386 0x41419380f3138a 0x4a61388275124e) (w 0x138c0bd84ab0285 0x16ac2d689cb09da 0x7c4e180f70252 0xc9c07989c50bbe))) (q (q (w 0x9c413a8927020a 0x1a04480867c803f 0x1fc07b801f0253 0x4a607b8128803f) (w 0x50e2ef87250739 0xf8c094c07f0251 0x57c2238574828f 0xca422185ab0af2)) (q (w 0x122c1e183bb06f2 0x3dc131869f090e 0x41400f802d1386 0x52649381290902) (w 0x5d44fc81e90f29 0x164409284f10d4a 0x52e21085df02be 0x1aa20a8c6110d55)))) (q (q (q (w 0x3dc0a4896f0296 0x414094801f00fe 0x1f0a0a3c147124e 0x5441bc83bb0786) (w 0x15e44e585730652 0x12040a484210b56 0x16e401689c304c6 0x51e4938129028e)) (q (w 0x1a7c2458677090d 0x5bc46e83a70376 0x108416c83130a36 0x16ac44785d90baa) (w 0x142448e87e70b0e 0x1aa424084ab0bbe 0x41400f807f1386 0x5260948927028e))) (q (q (w 0x52e275866902f5 0x1a941a48529120d 0x115c3d1848903ea 0x1084201887282df) (w 0x1a7c2dc87a302de 0x13240a588510352 0x51c0a485b91162 0x4a400f85df04e2)) (q (w 0x1fe03f867d0956 0x217415e84730275 0x4944d98318828f 0x5262ef869f02be) (w 0x49417782f514b5 0xeec1b1878e82df 0x115c0b784890786 0x16ac2bc869f0d52)))))) (q (q (q (q (q (w 0x3dc24081490842 0x51c2ef802d1386 0x1394256817b03b6 0x4a403f84c7098a) (w 0xaa41388275003e 0x1d9200fc927005a 0x1cac348407f8482 0x270c07b88171202)) (q (w 0x4a6493801f005a 0xaa409481170cf9 0x7e00f89271386 0x7a2094c39112e5) (w 0x1bca0a3c0c50402 0x1fec0a64149914e 0x23dc32b416f82ea 0x95c0b180890cb2))) (q (q (w 0x14ec1f7856882e3 0xd74089876b008e 0x5c433e40478382 0x16a42bc804704a2) (w 0x5bc0bd84eb10de 0xaa407b827104c6 0x40a023c01f000a 0x23a4023411383ba)) (q (w 0x1fda023c2a9095a 0x146425583730eea 0x11c0f187430a62 0x240a023c01f0b66) (w 0x211c083416f8b6a 0xca408785e082e3 0x1413a8171021f 0x22c427482a90226)))) (q (q (q (w 0x5fe00f8271008e 0x17820c1c75f0cc1 0x3dc0c18107013e 0x16ac30982d70cfa) (w 0x764002827502fe 0x11c45884eb02f6 0xaa400f811304e2 0x49c47b867482ff)) (q (w 0x60c09386728307 0x6162bc818382be 0x5bc07b82630b56 0x22c4275817b03b2) (w 0x9c4023887b0956 0xdc447f4187803e 0x8442af894502c6 0x1dc29f847b0bf6))) (q (q (w 0x22bc0b880ff0652 0x1407b8275030e 0x22c4275817b03b2 0x7c08980470cfa) (w 0x9c4154817f12d2 0x20c50388fe80ef 0x5c419485fb02c6 0x61e00280f70b56)) (q (w 0x646309866d1395 0x25a403b8075030e 0x76433e817f05ca 0x11c45884eb02f6) (w 0x7c089827104ea 0x1d40c840478552 0x1cdc3374077861e 0x44e38286a30d52))))) (q (q (q (q (w 0x7c0ee82a9046d 0x5fe33e80f7062a 0x1c2c11781bd10a1 0xaa413888b1085a) (w 0x61e00f81dd008e 0x17840ac809f01e5 0x68e2d684ed08e6 0x68c0b884751381)) (q (w 0x5d402e89310b0e 0x20cc09c814d05de 0x43a0d1c5b3000a 0x16cc0028171064a) (w 0x5ec3dd8182821f 0x3dc13882630a82 0x4620d3c5ab0af2 0x16cc07b81a712b2))) (q (q (w 0x84c13881a3021e 0x9d400f804702fe 0x14dc376817a8347 0x16b446181a310ba) (w 0x9c408785ab0b0e 0x9d400f817f0426 0x69e0f186f08347 0x16cc0d4c7bf05dd)) (q (w 0xcac3bc86668383 0x5340de84ed037e 0x68c0e0806305c2 0x43c2d585ad0b0e) (w 0x84c00f80f704ea 0x121c349410f82fe 0x68e2d584211202 0x5fc07b84510c26)))) (q (q (q (w 0x105c07941c1821e 0x5640ab85ab022a 0x64613882750322 0x4e40c8806f0ccd) (w 0x7c0e0817f01ee 0x6140d1406f821e 0x98c272806f0ce2 0x9c4458817f01ee)) (q (w 0x202c38b406f821e 0x1a720c2c791120a 0x15e433881850ee2 0x12b426388b90b56) (w 0x4e403a8190830b 0x1bc0bd8851030a 0x7c15482710382 0x1be087817f008e))) (q (q (w 0x1bc2da81e30231 0x3fa037c01f01ee 0x3dc3304075915e 0x4e4266410f82fe) (w 0x184c087841d0efa 0x9d403a85ab1396 0x11c00f800504e2 0x59c079407580de)) (q (w 0xbbc02e815902ae 0x130c0c140f38272 0x98c0f188ef095a 0x15e4461800501ee) (w 0x16cc2ec858701e6 0x9c400f806f00ea 0x1d42d981a904ea 0x5ec01c85e081e7)))))))) (q (q (q (q (q (q (q (w 0x16b42e684ed034e 0x11c437b84390b56 0x1bc03a85b301e6 0x1be023801f04e2) (w 0xbd407b89f90d31 0x1be023817f00de 0x126203ac4330ff1 0x1bdc27683530dba)) (q (w 0xf7c2e8849b0b9a 0x272403a81490b5a 0x1d6002847f01fe 0x17fc079c09f020d) (w 0x11c03a86ff000a 0xaa400f806f04e2 0x3cc37f40ff84ea 0xb6416d814d0952))) (q (q (w 0x1bc03a800501fe 0x9d4138801f008e 0x48c0b2818280eb 0x16ac4398579083a) (w 0x1407b810700e6 0x197c088865a80e7 0x1cc3b181630112 0x21440de84ed037e)) (q (w 0x7c07b827504c6 0x19f413888b10992 0x11c03a8187102e 0x25240b14047885a) (w 0x21c338811280e7 0xcac2d5841900ee 0x1c4036837102e2 0x41c17182e500e6)))) (q (q (q (w 0x139427185e102f6 0x205c2168047095e 0x7c00280f704ea 0x19f413888b100de) (w 0x3ca023c075030e 0x1d40c380470d02 0x7c002806f073e 0x904096401f84ea)) (q (w 0x11e35486a50d46 0x78c036c73d10d5 0x250c25c80470bbe 0x9c433e84c90562) (w 0x11e13888b1003e 0x29c254870b10a1 0x5ea037c04703ba 0x77405382ab117e))) (q (q (w 0x21ec0d2407184e2 0x1400f82710562 0x1bc038807393ba 0x9c4039406f84e2) (w 0x1ce4c8869080e3 0xf5404185650786 0x181c12686e9117e 0x9d403881dd12f2)) (q (w 0x1be03785df003e 0x25e44c1819b1285 0xac2038c01f04e2 0x1c4023401f803e) (w 0xf24348404780de 0x92c33e406f8d4a 0x1d61e683a280e3 0x32203bc34b1045))))) (q (q (q (q (w 0x1409b40f382d2 0x19c385813681ff 0xf041c583be820f 0x7e00f82ac821f) (w 0x44619587231001 0x5ba089c195003d 0x95c412412d83b6 0x4e62da891c826f)) (q (w 0xea09ac5b50269 0x16c43f9403b82d6 0x41e03081068293 0x4020a6c02d11e9) (w 0x5e44a841018b2e 0x41e002810682af 0xcaa0b7c47f0fd5 0x63c33e4171866e))) (q (q (w 0x60e28784c682ff 0x250a0c2c1db0da5 0x28b4337417782ee 0x125c2b241878d52) (w 0x5d40bc88ba8323 0x54425941a38a5a 0x18ec35441a78d56 0x69c33884850842)) (q (w 0xc3c17a801f02fa 0x23fc03941a98a5a 0xf941fb80738cfa 0xb74255814b0352) (w 0x5e42b283c30346 0x5d43dc820d040a 0x5e445884c90a5a 0x14b40ba81791412)))) (q (q (q (w 0x7fc21688be8297 0x11c4fb41a38296 0x68c15782dd0bc2 0x61a0d1c14b0622) (w 0x11442d581530b0e 0x69c24584890842 0x2ac1fb85fb0176 0x158c264820b0a5a)) (q (w 0x83410285650786 0x10841ac85b68177 0xebc0d385e10916 0x22fc29680bb07ca) (w 0x7fc118819902fa 0x15941e185630992 0x2410682050296 0x5e413c80dd01c6))) (q (q (w 0x145a05dc2af0346 0x10b405d40dd81de 0x814106856501ba 0x14b40a581ff117e) (w 0x24ac39f80b68177 0x159441b856081bb 0x38e47d8533073a 0x3be0d081b50f0d)) (q (w 0x2aa0a5c62f0cf9 0x522055c0070012 0x177c30140e381c6 0x6862d38236830f) (w 0x146a0d1c2c30641 0x4fa0d3c51311de 0x70c0a2413f8692 0x3d62bd80f48353)))))) (q (q (q (q (q (w 0x7062b085cb0f11 0x61a0ecc0f70d85 0x20ec091871501ce 0x76e091883b051e) (w 0x123424881d90241 0x124423481db08e2 0x24420ecc471091a 0xc4446588ef0b5a)) (q (w 0x2c1af848d02f6 0xdc37b8045007a 0x4720edc5df03b2 0x76c18680e70166) (w 0x123424885df0016 0x76437b803d006e 0x26a408480e48167 0x5e418681870e2a))) (q (q (w 0x20ac4878038830f 0x123407285ad0212 0x5ec188807906be 0x124401e8009030e) (w 0x1142ef846908da 0x76401b86f708e2 0xbec33740398166 0xd041b2403d88e2)) (q (w 0x198c37b812701f2 0x114423f866f0d22 0xe601e84710072 0x26c01ec7f50cdd) (w 0x1e621e87f6808b 0x2ce041809b1309 0x6e4072c01f001d 0x5ec01b85ad0213)))) (q (q (q (w 0x61e01c803710be 0x3c00f890102fd 0x2c4e0804483b3 0x7c13a818f0cfa) (w 0x3dc07d82af0226 0x173c01c85df03b2 0xdc21e81090b52 0x76e022867c8213)) (q (w 0x76407d801f031e 0xe408485db0626 0x1a0421e80370bbe 0xe442f817b030e) (w 0x1d40494109806e 0x2c030882d0d4a 0x6f4262832d0052 0x20c05581931192))) (q (q (w 0x31c06e80b70956 0x2762014c5df03be 0x270c0584061934e 0x14dc25589d500c2) (w 0xf0c1b185190a36 0x177c01c83a3074a 0x1a0401480ad0106 0x275203ac47f006e)) (q (w 0x131403084c90f5a 0x12ac28e8537032e 0x2c4032873f0a32 0x2b403a832d1386) (w 0x1a0401485df0072 0x1d42030c47f006e 0x48c3ec85530f8a 0xe44ea816b0786))))) (q (q (q (q (w 0x199c21a83290bbe 0xab444680f7134e 0x132427381bf13b2 0x65c084803708fe) (w 0x164c0f285d880cb 0x11fc2ef833d064e 0x27c400540758072 0xdc0cb84c500ca)) (q (w 0xd5c062876280cb 0x6f40df84ef0aaa 0x12541b040938992 0xc7a021c0430186) (w 0xfcc02140ab8ec6 0x3c424a841e8087 0x1772056c9d50376 0x10c44680ad0786))) (q (q (w 0xc4c2e780930156 0x17c20082ef05ea 0x146c28e80090e7a 0x12ac28a88fb0da6) (w 0x19f42ef807500ca 0x42423f86810052 0xe401b817b00c2 0x13244d084c48013)) (q (w 0x5a404040438aa6 0x194c032c0c50192 0x14011802d10a6 0x1943b140758786) (w 0x13240de81bf0aaa 0xf0c1e68075098a 0xddc28c851d0086 0x12ac0ca86810bbe)))) (q (q (q (w 0x10e23f80050da6 0x10c19283291119 0xa433e80610012 0x11fc01b868102f6) (w 0x26352800f0212 0x1a04021c2410db5 0x5ec014867d0d4a 0x240e180370d02)) (q (w 0x10c352400988fe 0xbac0e181df0cfa 0xe4004864d061a 0x2634080370bbe) (w 0x1e2c0e181450d45 0x176c2ec88a30a3a 0x189433e40298bbe 0xabc09387ec8087))) (q (q (w 0xc4c030c00f0cde 0x2401c80370052 0x32a032c1090d02 0x194a03ac03f0fba) (w 0x1912040c6a504ca 0x24e07b800f13c6 0xe6c22280750101 0x203c2a283250652)) (q (w 0x5ec2ef8493092a 0xdc01482f5061a 0x42434080090072 0x57c43285f480eb) (w 0x2ca040c6810126 0x1140b1867d049e 0x3ec4bc81da808b 0x5ac02280f70127))))))) (q (q (q (q (q (q (w 0xc4c04940ab8d02 0xfc08d409381ee 0x107402280f70126 0x128c49a83ed0e1a) (w 0xb6403a80810156 0xc34189817b00ca 0x1a0401b802905ea 0x177c01c81090012)) (q (w 0x13e409281808013 0x1e2c43082ef02f6 0x177c01c85d9006e 0x176c28e81a90012) (w 0x1a442ef80390d46 0x1c74325402988fe 0xc7c3fa80f7047e 0x26441e1809b1202))) (q (q (w 0x11627c867d0136 0x71c11c80b30fe9 0xb64022831d063e 0x18423f869105ea) (w 0xa4186831302f6 0xa60848009006e 0x176c0bd80850955 0xa429881490066)) (q (w 0xe423f80091006 0xbe2004c1090bbe 0xe401b80090622 0xa637f80098bbe) (w 0xe610380c304b9 0x1a9200dc01b0961 0x6b425940458482 0x18d426d40618366)))) (q (q (q (w 0x14c4404814880cb 0x132444b40758b62 0x21605489de8103 0x24e11f80890c2d) (w 0xac2055c8fd028d 0xc1c33940ad8772 0xb405640b18d6e 0x14fc1bc40b78776)) (q (w 0x31e00287af0aca 0x2b605b80250159 0x2de4ae848b0d3d 0x1cac01681170565) (w 0xbf40548199010a 0x224314402d800a 0x664329867d047e 0xac00f40858562))) (q (q (w 0x18c433e4085810a 0x11f451386a48197 0x1f4c34f82710ca6 0x1b540cc823512ba) (w 0x11fc04280cb0152 0x2554332402d805a 0x257424586a50d5e 0xb41e183e907ce)) (q (w 0x255435240858cfa 0x2a633e86a70cc6 0x32e331895d0f09 0x4b4286825713f5) (w 0xde41998a050b6a 0x1f2c011838f02d2 0x1ec43a983bf0ed2 0xb4051800508fe))))) (q (q (q (q (w 0x8c06586a68047 0x8e25580850152 0x14c435484571021 0x1da428e838f06f2) (w 0x1d4c3d786a70d3e 0x8c0518005013e 0x1b9a042c02d07d2 0x5ac3d8821d0142)) (q (w 0x141f4808508fe 0xb401180350146 0x5ac01d80c8810b 0x105c0b840a187ce) (w 0x1eac43880310882 0x32401c825b036a 0x28c01a80a1020a 0x414429825a8063))) (q (q (w 0x43a01cc023010a 0x82409a8379005e 0x12ac0568039000a 0x28c01a80a1013e) (w 0x2b201cc023005a 0xd4050809f0252 0xde43d740a98146 0x2374054807d026a)) (q (w 0xc40b28039018a 0x28404f84ab000a 0xb40518035010a 0xa0416440318046) (w 0x27e436b80bf0ab2 0xa5c35086a50482 0x27e40fc85dc8073 0xc41e186a50072)))) (q (q (q (w 0x19f4011810b010a 0xf0c1f380b68047 0xc60168023053a 0xe64fc82f50231) (w 0x221c03ec9a90559 0x144401c86a505ee 0x1c9c1dd85df0906 0x1f0415880f70062)) (q (w 0x19f4011819f0672 0x1f2011c02d0146 0x8c0cc86870c5e 0x16aa011c02d0146) (w 0x48408f81650f8a 0x10dc07086cc8063 0x28c018843d087e 0x144fb802d006a))) (q (q (w 0x8c0178105055e 0xde418b89ac8063 0x177c09c83110156 0x17ec1dd83bf13da) (w 0x12ac05180050d9e 0x161c4a040398042 0x11fc466407d93da 0xfa40968745018e)) (q (w 0x12ac051803900fa 0xbc4dc82710042 0x44c016801f0f72 0x7a010c0310046) (w 0x860118021033e 0x8c0108199003d 0xe4c1c687ae8043 0x16ac20e832a8047)))))) (q (q (q (q (q (w 0x8401b402d938a 0xe600286c68063 0x6640e9824d0461 0x216490851480fb) (w 0x28624f83d90939 0x2462051c2490cb1 0x2a62878183136a 0x77c04289d3135d)) (q (w 0xf1c31040858b6a 0x2654243848b08a6 0x8f40d140ab9346 0x2de3bb849e815b) (w 0x21c514803b01f9 0x57a01dc47f02d6 0xc72043c12b0c7e 0x119c3cf8a2d027e))) (q (q (w 0x31e1138912817f 0x9601580250da1 0x177c11983b30a35 0x32e26e8a1e8057) (w 0x15da070c19b10cd 0x73430d826707fa 0x14bc0c586370c72 0x540fb81b10a9a)) (q (w 0x89410f834700a2 0x129c282837f12fa 0x1462538890802b 0x3c622984550df9) (w 0x3f604183bf11fd 0xdaa082c3e50779 0x426279835307c2 0x121a085c5350535)))) (q (q (q (w 0x3c437e8807080a 0x163c14a40f1839a 0x24d4034859a821f 0x17e1f6837700be) (w 0x1a041e1809b1321 0x28742c5817a80d3 0x8cc0ea872d007e 0x24d424b80690cfa)) (q (w 0x45e2c58a1c8227 0x45c50680690cf9 0x1a404e867c8233 0x1a649a81190226) (w 0x22c32c87d70c95 0xf0c34889910d52 0x56a04ec00908fe 0x44e119874d0402))) (q (q (w 0x5ea00ec01d0245 0x24c32841138226 0x7408980728233 0x123c1e1809d01da) (w 0x11fc4ad886f022e 0x5ea00ec4970926 0x21bc08b801d0216 0x76249847f12b6)) (q (w 0x74249855f0b59 0x21ca00ec47f12b6 0x124c1f889c50012 0x25d40914073803a) (w 0x1eec2ca8293023a 0x2450e89c500e6 0x7600e84970926 0x16b4091803f09e1))))) (q (q (q (q (w 0x2443985ab083a 0xfcc1fb84970926 0x39401b403f803a 0x154c3de40738972) (w 0x69c1ce805f0a3a 0x5ec316867d00e6 0x123c1e1847f0bbe 0xfc3dd83f70d02)) (q (w 0x48c05c85ad0992 0x28740048595083a 0x17e24b801d0926 0x37c34481530d85) (w 0x1a446b817b0016 0x3dc01a80bd00be 0x165420e811d0246 0x7424b848f0012))) (q (q (w 0x124c50e803f0f76 0xd42c58934806b 0x239200ec01d143a 0x44c33e4035895a) (w 0x125c247808312ce 0xa6c04e8163007f 0x3ec1f8858b083a 0x156c1fb85ab003a)) (q (w 0x124c2d6855f09d6 0xfc44a8154803b 0x2ec0168497091e 0x13ac2af83eb02f6) (w 0x7600e84930b5a 0x5e4149829100b5 0x16ac24b848f003a 0x761f583f70926)))) (q (q (q (w 0xfdc00e829b0139 0x124c2d6855f0ab6 0x26c0228222803b 0x1f1c0cd867d0d02) (w 0x16b44e2801f02fa 0xdc007801d0926 0x77c30c88d8803b 0x19bc33e80f70f1a)) (q (w 0x1a8c3fa809302c6 0x177c329808b1252 0xdc24b84930786 0x2052016c681001e) (w 0xfe0458901047e 0x198c163813d1321 0x22c01f867d0d4e 0x740078681006e))) (q (q (w 0xb6329802d0786 0x8240d380b3104d 0x50c0bc81750406 0x2423f85df073a) (w 0xb41fb86810786 0x2444d58502807f 0x24a407a807f0a3e 0x135401f86a306d2)) (q (w 0x1a94165899b035e 0x2401b86a90d4e 0xfdc340801d0786 0x149c2e0403f805a) (w 0x6ac294405b88b6 0x12cc2ac8553065e 0x226a02fc4cb0f4e 0x15c42b985f707fe))))))))) (q (q (q (q (q (q (q (q (w 0x26644cd830509aa 0xa5c0d7805f0d42 0x1aa435386a50596 0x100c2528037001e) (w 0xfdc340803f126a 0x241e1801d005a 0xb60e1873a803b 0x140201fc19b0151)) (q (w 0x1a5434b805f894e 0x1a40e1817280d3 0x1a8c28e81c30a16 0xb434540738a16) (w 0x1a2c098850b0b66 0x79c039803f0d0a 0xb628582030b66 0x1fe25680ef1231))) (q (q (w 0xab40be809b0449 0xb8c0ee867d00fe 0x1401685b70a86 0x1a5c03982030386) (w 0x3a40ac402d8a16 0x15ec15d85a0813b 0x23a4054c4c90d72 0x1aec2a184ad097e)) (q (w 0x7ac01f86850b66 0x1cc016820303d2 0x2a448940b38a16 0x1a1405982270196) (w 0x16cc2a186bb007e 0x80c01681eb03d2 0x32a016c50b00e6 0x12fa01fc8e9044e)))) (q (q (q (w 0x22b42e340a9818e 0x2ce338867b1022 0x774002807f00e5 0x142c01b85b30a86) (w 0x1d2c492407f8406 0x19f406282390aba 0x18c02e81c302da 0x126c4e6883503ba)) (q (w 0x1e643bf85df072a 0x150c03984ad00fe 0x16cc2a38329000a 0x2e62858203006e) (w 0x2e403c8115021d 0xb7c2ef849b106a 0xe54194877f05c6 0x1fc3cc88ef0a8e))) (q (q (w 0x16cc2a18073095a 0x1e6101850b006e 0x1e42d9851d0165 0x150c2a383250ffa) (w 0x1cc01b82030b66 0x3f203cc50b095a 0x244c06282250976 0x5f42ef821f0472)) (q (w 0x12c15685b30cfa 0x23bc03c815901d6 0xc941ca807f0f32 0x7743bf85470a86) (w 0xdc2d982df05c6 0x14033805d00c6 0x142c25682030386 0x20d44f3405d80e6))))) (q (q (q (q (w 0x177c06283cb02da 0x18c116891880c7 0x2740ce85b30096 0x126a025c2e705be) (w 0x39c05985df021e 0x70c28e85030096 0xca41ca8325005a 0x2c04e82e3007e)) (q (w 0x1384477855d033a 0x1cc25681e90152 0x1dfc2a3839b0a86 0x7ac17382df0b66) (w 0xb6101850b00ba 0xca41db8325067d 0x151c1ed838f0f5e 0x80c285802d0bbe))) (q (q (w 0x23bc04e803c807f 0xb9c16f803f0f0e 0x7a404182290016 0x1ac1de87af03d6) (w 0x151c1ed838f0736 0x80c28585df0efe 0x16cc01b403d805a 0x7aa01ec03d007f)) (q (w 0x150c1ca85b300d6 0x80c016803d12b2 0x1552016c5df0a16 0x26ea01ec55700ee) (w 0x53c522404b87a6 0x2f44e7405d81da 0x106020840d00f6 0x1ec3c1805d0235)))) (q (q (q (w 0x8d40ef803480bb 0x72435740358462 0x1ff43ab884c80c7 0x19543d4848880cf) (w 0x1c7c299892e80d7 0x7a039c71f0a7e 0x1e60bc80779372 0x58203dc2410c51)) (q (w 0x12b203fc091025e 0x81413040918b6a 0x90411e818a813b 0x2b42f640a983ee) (w 0xd142cf40ad8156 0xca059c4d10962 0x6e400f403380ea 0xcc07140758b5a))) (q (q (w 0x78c2da806c8067 0x106020805c80db 0x176050843b0819 0x17425088eb0939) (w 0xf7401b405d82ce 0x2e612980368143 0x73a019c5b10065 0xda44ce84ff03e2)) (q (w 0xc1416285e68177 0x2f60d7831f0642 0x31e11f82d50c9d 0x11fc34881cb1201) (w 0x233a06fc19f0197 0x67c46d802f004a 0x9601b80df0cfa 0xbe01b89b90195)))))) (q (q (q (q (q (w 0x23fc09d81690185 0x814103822305de 0x1c002823911fa 0x84c01b801d0bbe) (w 0x82c05a40c388fe 0x23fc05ac0c501e6 0x1410f82230386 0xdc00e85df000e)) (q (w 0x83c0c840df88fe 0x23fc06280c9008a 0x2d2022c47f003a 0x742ef8007000a) (w 0x25f43514007806e 0x1d8c2b380b58992 0x11411281c3000e 0x6dc01380c301be))) (q (q (w 0x7435080cb02fa 0x61401780250426 0xdc23f8005005e 0x8da003c0250956) (w 0x19f40cc81d31386 0x1a8a013c037000e 0xbe35286a900a2 0x2401286a10d02)) (q (w 0xacc3df82ec808b 0x9440bd89a90e0e 0x270c0cc85df046a 0x19f401b8027008a) (w 0x1c33e86c9000e 0x1423f8037004a 0x9628f8144800f 0xc7a00ac01500bd)))) (q (q (q (w 0x502013c307017e 0xbba022c4dd02ae 0x1462ef81fd040a 0xffc310836d0bd5) (w 0x112c1bd844d0022 0x4609387f502be 0xc7205fc4510e8d 0x30e13782bf04fe)) (q (w 0xe92062c2410c2d 0x17e204bc0970662 0x29433e40c980ea 0xe60108038814b) (w 0x14e02980550a09 0x27f2023c047124d 0x16ac2ef82911296 0x19f202ac07904e2))) (q (q (w 0x154007407983a6 0x28429c4055806e 0x103a065c037057a 0xdc00780a1116e) (w 0x19bc22c801081bf 0xc406586a301be 0x3c212842b0902 0x2574331805502f6)) (q (w 0x19ba008c6a90842 0x1a2409280a1004e 0x16e40078037008e 0x2b403e867c804f) (w 0x9c018869100de 0x4422b87c303ea 0x3c01b817b03da 0x198c210895d00aa))))) (q (q (q (q (w 0x1084007803700ea 0x1362008c69f12ba 0x58c48081250106 0x1a92013c5df02be) (w 0x17b42b3862100b6 0x8e40f981b10992 0x6bc190831d0b42 0x10bc213899b058e)) (q (w 0x7435386630d52 0xc7202dc0110012 0x19bc1838027021a 0x11c0bd86890142) (w 0x15434886a900ea 0x2421080370cc6 0x44003805b08fe 0x1442b24011801e))) (q (q (w 0xb1c05f86a8804f 0x1a9c34f87a3090e 0xe22028c0110bbe 0x14435382c70012) (w 0x322028c6630022 0x103c18980df1382 0x116442f866f0142 0x1204243803108a2)) (q (w 0x3c02880110bbe 0x156004869f006e 0xbb433786870171 0x49c041867d0ca6) (w 0x58c4808865024a 0xdc00785df02be 0x1c34880470db2 0x443d1869f08fe)))) (q (q (q (w 0x1aa401b800f00a2 0x1c444b0401180aa 0x11e00881630106 0x25e407089830015) (w 0x840cd804701ee 0x1204010c00f006e 0x249a023c011013e 0xbd450782ad0bfe)) (q (w 0x66c01a8239063e 0x84008800f006e 0xdc06089788043 0x274c01540358022) (w 0xd4007402b923e 0x120404c893f006b 0x12ac2ef8011013e 0x75c0154051808e))) (q (q (w 0x26401a402b8bbe 0x1204028802b0bbe 0x4404f80470956 0x3dc3fd88b48057) (w 0x25e40ee84a902f6 0x1592023c5df006a 0x117c119820d075e 0x177c023824d03a6)) (q (w 0xdc008809f0902 0xf5c5284051801e 0x27a402486530cde 0x4402387210016) (w 0x120401c80370d4a 0xac0288011013e 0x18a2015c00f0d3e 0x1a3c48080f7018e))))))) (q (q (q (q (q (q (w 0x14d4013403991fe 0x240409280f713b2 0x7401c80278f22 0x11fc010867d0012) (w 0x19f423f81190056 0x215201cc02b0042 0x3dc0758041130e 0x2404013812513d6)) (q (w 0x5ec0b5867d0f22 0x4409b801d110e 0x8423f80390d22 0x1ec35240118056) (w 0x19f4480809b01ee 0x44010c6810042 0x1cf445a40118056 0xd40ef80dd02f6))) (q (q (w 0x24fc23f85df006e 0xac00884ab0bbe 0x26dc38e8652804f 0x3dc01b812d0126) (w 0xac255801d1202 0x1a44013867d0022 0xda013c02b08fe 0x13a01ac009010a)) (q (w 0x1b4493403980f6 0x240407b82af0072 0xd433e87910136 0x4425580270d02) (w 0x4601580070012 0x159401b83d513b1 0x49411180f70472 0x19f43c8809b1202)))) (q (q (q (w 0x24640be819b0d02 0xac003847f003a 0x26ca013c011095a 0x70c33784f90142) (w 0x1a8c35488430fae 0x1c00485df006e 0xac01380110d42 0xf5438e817a800f)) (q (w 0x159401b865304e2 0xabc3148239047e 0x26c480812501ee 0x1a04003867d0f22) (w 0x84003c02b003a 0xbc350401d8056 0x440038681003a 0x1e007802b0012))) (q (q (w 0x6342ce40098bc2 0x760a280688023 0x122424383490a55 0x1c31181048043) (w 0x9e00383e511ce 0x4cc0e688b30179 0x19a015c1af011e 0xfc2f0402f895a)) (q (w 0x8e40224035800e 0x106003805c8073 0xefa022c0070935 0x1c1de4047800e) (w 0x13e003861e8093 0x205a028c0070f69 0x1c4734055800e 0x17600386c080b7))))) (q (q (q (q (w 0x178a033c007015d 0x1c080406d800e 0x1d6003836a80df 0x1f6a03dc0070705) (w 0x1c395407d800e 0x23e0038106810b 0x8a04cc00701fd 0x1c0884023800e)) (q (w 0x2860038108813f 0x19f2003c007016d 0x66433e40ad83be 0x2de0ee867c815f) (w 0x19f205cc19b0cf9 0x8ac33e40bd845a 0x29e053867c817f 0x19f2060c2290cf9))) (q (q (w 0x89c33e40c7849e 0x32e38d867c8193 0x19f206ec2130349 0x1d3c33e404f809e) (w 0x386495867c81bf 0x220a071c9890cf9 0x19c33e40e58426 0x39e27a867c80cf)) (q (w 0x1f2074c4f90cf9 0x27dc33e407d8426 0x4e109801281d7 0x19f2047c08f0cf9) (w 0x40c33e40ed93ae 0x3ce38c867c81df 0x19f207ac1a10cf9 0x242433e40fb944e)))) (q (q (q (w 0x147c182803c81fb 0x21402e833e81ff 0x21614080fe80bb 0x14207fc82f0091) (w 0x1cd428e836311f2 0x1b944c5410180be 0x2a616080a88207 0x25b2082c2cb006d)) (q (w 0x196418f89b10b7e 0x9c401b40a38146 0x4261858036820f 0xda056c0ad006d) (w 0xbbc01b410b85ca 0x43e1898036821b 0xda088c2f3006d 0x4140e8411385d2))) (q (q (w 0x45e082826e822b 0xda08cc2df006d 0x2dc01b407980f2 0x46e1718036816f) (w 0xda08ec275006d 0xb7401b411f85b2 0x48e18780368243 0xda065c0cb006d)) (q (w 0x232c01b405580aa 0x3860708036824f 0xda094c10504f9 0x26a401b412b90ce) (w 0x4c60828862825b 0xda09ac911006d 0x278401b41379146 0x4f608283088273)))))) (q (q (q (q (q (w 0xda09fc14b006d 0x4c01b40eb81d6 0x7e00f80368027 0xda077c0ef006d) (w 0xa401b40f381e6 0x506082892c8053 0xda07ec0fd006d 0x1dc01b4143924e)) (q (w 0xde048803680ef 0x30a048c1050175 0x37c0bd40bb820a 0x37e0bf801e8187) (w 0x1ad2082c9ed003d 0x21c04841459406 0x1a635e8068828f 0x160409884cf0035))) (q (q (w 0x1a8a00dc1ef050e 0x51a00ec51d003a 0x1adc35d895f094e 0xc403d414780fe) (w 0x384002807a8293 0x3c255869f0292 0x116c2918810800b 0xffc08b860b0646)) (q (w 0x15c42b980b307f6 0xd4358857b035e 0x54435686ab052e 0x3c00281490d5e) (w 0x1e6c04380f081c3 0x1a441b489a300fe 0x1a9c037800d0d46 0x3c60708005001e)))) (q (q (q (w 0x1fc048c0970121 0x5444f38693010e 0x38407886ab0d5a 0x1f5418f4005800a) (w 0x12d4310804b099e 0x7c208817d07f6 0x1240238363065a 0x2941e183cf07a6)) (q (w 0x1aec051848903ea 0xd435286b30fc6 0xa0409e409780aa 0xc7c528852100c2) (w 0x9241eb896d0d8a 0xf4c00d40618cbe 0x19fc3f4836d06ce 0x115c3c087c31272))) (q (q (w 0x265a00dc4a700c2 0x2dc047811300ce 0x4fc0bd805d025a 0x18601880df014a) (w 0xd4352839f0036 0xc8200dc09700aa 0xc142c0804b007a 0x147c33f87e903ea)) (q (w 0x6c35b84570f86 0x1a9401a8597012e 0xfec2b580208037 0xd8c19684490962) (w 0x3fc02480470992 0x12241e186bb0a96 0x58c0a186d88043 0xc40108083014e))))) (q (q (q (q (w 0x2f400f4021806a 0x1acc3f18020807b 0x1402a801b006a 0x2040234021801e) (w 0x1aa2023c4a701fe 0x269432140498f86 0xacc089817d017e 0x58c0b080f7024a)) (q (w 0x70c05381430106 0x1241e18101008e 0x6c01a803100aa 0x3c00280210d42) (w 0x1dc07e40058d3e 0x129c048401b80f2 0x11e350802186d2 0x1fc3518369010e))) (q (q (w 0x1600280550d22 0x4da010c07f0041 0x6e41fa4049823e 0xde2025c913125e) (w 0x1d7c4a780510046 0x432011c3e5109a 0x50c15640518386 0x8e40bd80cb02fe)) (q (w 0xbd40848123063e 0x3dc09540678062 0x17404180bd02c6 0xc402a80b701fa) (w 0xb1c3314077801e 0x50c06582390642 0x10403b86a70226 0x3c018800500ce)))) (q (q (q (w 0x19e38180048083 0x2dc3fa808300b9 0x10433780550062 0x10b44c24077801e) (w 0xbd418f8239055e 0x4c439a40818226 0xa0438980b1058a 0xc7c19081ed06c6)) (q (w 0x29c11c80c300da 0x41c0a1804d0196 0xfc03b86a70102 0x3c018804100ce) (w 0xf402e404180aa 0xf60078031016e 0x20c0b180f701d5 0x3c02a803100ba))) (q (q (w 0x13404e80ca809b 0x18401e80df0226 0x136007804100aa 0x13408e89ed01e9) (w 0x1540208035007a 0x3042b3403d801e 0xc405b805d11e2 0x141f28075001e)) (q (w 0x2fc0a682b28083 0xfc0e080270ebe 0x159c046812d0222 0x1d402080e90142) (w 0x9e00283e5001e 0x10e40b780bf003d 0x24018805d0046 0x13a011c00f000a)))))))) (q (q (q (q (q (q (w 0xd401180a700b6 0x1401e83e5004e 0x122011c055001e 0x10c0bd4027820e) (w 0x15400780270272 0xf344c8402780f2 0x94351403d8116 0x1a8a012c055028e)) (q (w 0x15403f80cd008e 0x104057800a8083 0x9c03480b7055a 0x15400780230386) (w 0x50c00680248083 0x2dc01380690082 0x1a9402a80230386 0x1c40964025801e))) (q (q (w 0x2bc0a14027818e 0x194c01380f3131a 0x940408691007a 0x3c35280550046) (w 0x1a8c01086a0804b 0x5ec06683d100d2 0x1540e180790036 0xab2010c00f01be)) (q (w 0xa4082811313ea 0x3c00280250042 0x32449740218046 0x1592012c07902fe) (w 0x1a444c883c3003a 0x41c07d804b0106 0x1e401a8025055a 0x8c00780210386)))) (q (q (q (w 0x8e449d401d80aa 0x1aa2012c2f5063e 0xc9c04f84511022 0x1a444c883c30c56) (w 0x1cc4c2851d0106 0x41c07780fb01c6 0x3a401480250226 0x154011801d0d4e)) (q (w 0x7600780050042 0x159414a858b07e1 0x7c15780c901b6 0x5ec016811b0232) (w 0x37c00280790036 0x3a00dc00f0012 0x8400e801b0102 0xcac45580448047))) (q (q (w 0x16429f855b0ede 0x21e44c281030016 0x3ec0968121015e 0x8c083811d01de) (w 0x7406f80090036 0x1600780050042 0x24085812508f1 0x237a002c00f000a)) (q (w 0x22005c0e711a2 0x14007800b006e 0x1e6409680ec8013 0x240568079095a) (w 0x3b2005c005001e 0x2405c800b01de 0x7a004c005001e 0x14004800f0172))))) (q (q (q (q (w 0x2600a8952800b 0xbd418f80a90639 0x141428e837f026a 0x185a005c5b900be) (w 0x15ca00ac21b042a 0x17cc2bf860b0176 0x1f32001c1c50006 0x17c282818906fe)) (q (w 0xfa4035401b844a 0x170c1c38406803b 0x3640a0827f0e5e 0x62400c89528043) (w 0x58c0b080530042 0x72010c0b30ae6 0x19200ec3c312ce 0x641a381b10bd6))) (q (q (w 0x8e4a9897d0446 0x1fc1a186270669 0x964af89f30742 0x17ca013c1c50449) (w 0x33c09785eb0156 0x9044188690805b 0x15c201bc005001e 0xdc35240218042)) (q (w 0xdc02a802e806f 0x6c10a8022805f 0xf606784a700a6 0x41c0be80b51161) (w 0x3dc35082af003e 0x9a020c0551202 0x8f41418601031a 0xd40208690804f)))) (q (q (q (w 0xbe0078005005e 0xa0c2f486010021 0x92008c23d1166 0x9604d895f101a) (w 0x27cc11284fd0ae5 0x182400c8017022e 0x892020c283004e 0x400b8043822a)) (q (w 0x33c14180110c0a 0xbc35340018476 0x33c25780248023 0x1402a89010f22) (w 0x26c0204025806a 0x6bc2bd80010083 0x20c40678011004a 0x12bc14b89010f22))) (q (q (w 0x4600780050136 0xac06b80d50bc9 0x960af8163012a 0x115c11284fb1021) (w 0x9c08b80170ae6 0xa0c304815d019e 0x3440698574802f 0x5c0998160808b)) (q (w 0x5e01280451166 0x185c023c0950055 0x9402280170093 0x1402a8697035e) (w 0x1a6c3ae84af052e 0xd4008869d005e 0x134c505404b801e 0x288c003851d02d2)))))) (w 0x26c3f70d3a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150187974077508529397869786095630),(1,164714446001987692454644901651789306216454),(2,46),(3,1085491219214500000),(4,4575274472068100735014),(5,5132063702389484642540946668773418),(7,182),(8,15503835215),(9,9224425982533620301871),(10,3154468903),(11,20771641892935784009698867932213682223),(13,168798665355199339559292754966804099612682),(14,76171218907731290738524175),(15,16711606438),(16,2535600817008762701000593222524942),(17,19940691831599647061736135886140194826),(18,68727597293590),(19,2170470383681160199821816433328134),(20,2072801),(21,4612230979822031069190),(22,3579024164358841360390),(23,2040014),(24,13893034119),(25,1139543212648317134),(26,253),(27,1966286),(28,1135044011470151729),(29,1085491219147202705),(30,168799994684617077524969368942280133763086),(31,2072827),(32,19275976409272517177478103818018414610),(33,90068884482726874233028618),(34,7784816659),(35,563016477029056527),(36,563016477096402962),(37,15503835233),(38,623994625882426111416226226254),(40,137451571200043),(41,58830448975883),(42,235),(43,130307833176253),(49,1135043460572577885),(55,1035928528602734689),(58,74962293200719307437891782),(61,1117019163707097185),(62,8634112168221362970671),(63,647179),(66,309521281765379609497696673840),(73,385041),(76,126457729998987),(98,7583686670),(110,1035920284480225327),(114,9187564044321865908271),(127,76171219020335036124225678),(131,12282405043),(134,137451571331226),(135,16980091037),(136,137450900242586),(147,137451571331219),(148,168229104672791),(162,1117021365884354659),(187,9298280541413661024423),(215,8389599285),(224,9261351021170822717648),(226,32340684347767820887670790),(250,8389361717),(321,213308745850927),(359,1085495068646301872),(422,1918682085887265816582),(756,222652312666118),(770,3186987),(779,3221610510),(875,7583760431),(881,9298244509318241714380),(907,123155772080155),(942,1135020363916157006),(943,1085491220020134095),(968,5301985306),(985,5301985309),(1036,100608535552014),(1045,9335178537559492362413),(1057,58830784946218),(1136,31131758528153741401669642),(1144,128108541304966),(1146,126458401448070),(1152,5301985302),(1187,1135043459364593742),(1193,58830784872486),(1205,9298280541963685331113),(1214,58830852251686),(1229,16912425077),(1276,7583793199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2494784 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x11402682390091 0x1a4c04980250ca2 0x1a6c3ae869d0096 0xdc00280350022) (w 0xcc3544011805e 0xce00880370956 0x1ad430b823b0079 0x26c3c889010d72)) (q (w 0x1bc006802c807b 0xb63c88901052e 0x1c5c08780511085 0x49401686ad0d56) (w 0xa401f803d0f22 0xa014c0050a96 0x6c10a89530662 0x129c11d823d00a6))) (q (q (w 0xa435b86bb0c2e 0x24043c880cf007a 0x142a582970136 0x15cc2bf81c48007) (w 0x4444a982630032 0x8f400d81c3042a 0x49406780530476 0x129c0b181610c2e)) (q (w 0x85c10c80088033 0x166400a897c8013 0x98c08385730016 0xc8417a882b0026) (w 0x129c00c8009063e 0x1a6c34e8697007e 0x3c01980030d2a 0x4400280370a96)))) (q (q (q (w 0x6bc0004003805e 0xd32000c6b50c2e 0x18c03d81f5001a 0x1a004c5b90d5e) (w 0x19e400483f702d2 0x197411c87b300fe 0x1e4406780930c2e 0x1e002809b1202)) (q (w 0xa0c47086050085 0x1fc004c6170476 0x33c0008007035e 0xa5c04d89010f22) (w 0x22000c4f7000a 0x1140d78161025e 0x1140238007804a 0x1a5434d8947004a))) (q (q (w 0x16e400284f70002 0x15cc094831c8003 0x17a42c183010c1a 0x8ec011818911c2) (w 0x1ad40a2861700a6 0x1e44067809b0d72 0x10430b40099202 0x1e44067809b0d66)) (q (w 0x129c010400b9202 0x2c003c57b000e 0x26c004857b035e 0x9402280468013) (w 0x1a5434d8947000e 0xc2dc80010012 0xa5c002802f0022 0x601b854b001e))))) (q (q (q (q (w 0xe00280c50d49 0x27e412080850d45 0x1a9400285970dae 0x2062003c4af0d52) (w 0x7407f40098072 0x137400480830112 0x402a8005000e 0x372003c035001e)) (q (w 0xc4002801f02ee 0x25ac06e801e8013 0x2e00288190472 0x7407f80e5003d) (w 0x2400580830112 0xc40028035000e 0x1e02a800f0002 0x266c01280450055))) (q (q (w 0x2604a86a70d52 0x1c0028003006a 0x2400b86168007 0x15ec0d786a30d3e) (w 0x3e4331400b8d52 0x11430b803b004e 0x9435180090ca6 0x2c35481af0af6)) (q (w 0xa5c00286a70126 0x3c02a8035095e 0x260008003000e 0xc4353806f0d3d) (w 0x43404c813a8017 0x15c238807d024e 0x1d7c10486e30382 0x23d41678561064a)))) (q (w 0xf9403a88f1067e 0x2402a80310016 0x400780050006 0xe) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h32 h43 h45 h55 h57 h59 h61 h64 h79 h92 h95 h96 h97 h107 h109 h119 h123 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3995 u43 43) u107 107)
  have u81 := (R (R Z3996 u43 43) u107 107)
  have u33 := (R (R Z4081 u43 43) u107 107)
  have u50 := (R (R Z4116 u43 43) u107 107)
  have u114 := (R (R Z4117 u43 43) u107 107)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2494784 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1108 82),(R (R (R (R Z2116 u97 97) u107 107) u109 109) u121 121),Z3498⟩,⟨(R Z298 u66 66),(R u18 Z1299 18),(R (R (R Z2430 u79 79) u107 107) u109 109),Z4034⟩,⟨(R Z536 u43 43),(R u32 Z1513 32),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z536 u43 43)⟩,⟨Z924,(R u34 Z1916 34),(R u57 Z2971 57),Z924⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1153 u31 31) u55 55) u151 151),Z2223,Z3641⟩,⟨Z332,(R (R (R Z1363 u31 31) u59 59) u155 155),(R Z2486 u128 128),(R (R Z4118 u43 43) u107 107)⟩,⟨(R Z616 u92 92),(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),Z2757,(R Z616 u92 92)⟩,⟨(R Z964 u81 81),(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R (R Z3093 u59 59) u64 64) u188 188),(R Z964 u81 81)⟩⟩,⟨⟨Z185,(R u32 Z1191 32),(R Z2270 u107 107),Z3849⟩,⟨Z400,(R u32 Z1407 32),(R Z2643 u119 119),Z400⟩,⟨(R (R Z695 u16 16) u142 142),Z1799,Z2799,(R (R Z695 u16 16) u142 142)⟩,⟨(R Z1021 u92 92),(R Z2010 u119 119),(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z1021 u92 92)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1234 u96 96),Z2342,Z3928⟩,⟨(R u65 Z446 65),Z1490,Z2680,(R u65 Z446 65)⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1850,(R (R Z2906 u119 119) u128 128),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1065,Z2043,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1115 82),(R u34 Z2125 34),Z3553⟩,⟨(R u15 Z308 15),(R u82 Z1319 82),(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4059⟩,⟨(R (R Z564 u79 79) u107 107),Z1525,Z2734,(R (R Z564 u79 79) u107 107)⟩,⟨Z936,(R u34 Z1924 34),Z3004,Z936⟩⟩,⟨⟨(R u65 Z127 65),Z1158,Z2240,Z3726⟩,⟨Z345,Z1381,(R (R (R Z2511 u17 17) u33 33) u50 50),(R (R Z4123 u43 43) u107 107)⟩,⟨(R u15 Z630 15),(R u98 Z1739 98),Z2768,(R u15 Z630 15)⟩,⟨Z970,Z1988,(R (R (R Z3119 u92 92) u123 123) u128 128),Z970⟩⟩,⟨⟨(R Z190 u66 66),(R u32 Z1202 32),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),Z3895⟩,⟨Z404,Z1418,Z2647,Z404⟩,⟨Z704,(R u34 Z1810 34),(R Z2805 u114 114),Z704⟩,⟨Z1037,Z2019,Z3209,Z1037⟩⟩,⟨⟨(R u65 Z238 65),(R u57 Z1248 57),Z2367,Z3944⟩,⟨Z491,(R Z1494 u95 95),Z2690,Z491⟩,⟨Z818,(R u45 Z1866 45),(R Z2911 u128 128),Z818⟩,⟨(R Z1072 u81 81),Z2047,Z3325,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1126,(R u34 Z2137 34),Z3582⟩,⟨(R u15 Z315 15),(R u82 Z1332 82),Z2465,(R (R Z4103 u43 43) u107 107)⟩,⟨Z598,Z1535,Z2745,Z598⟩,⟨Z949,(R u98 Z1938 98),(R (R Z3013 u114 114) u121 121),Z949⟩⟩,⟨⟨Z139,(R (R Z1177 u95 95) u119 119),(R Z2247 u43 43),Z3794⟩,⟨(R Z352 u79 79),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4140⟩,⟨(R u45 (R u15 Z634 15) 45),Z1765,Z2781,(R u45 (R u15 Z634 15) 45)⟩,⟨(R u18 Z983 18),Z1995,(R u127 Z3152 127),(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1215,Z2329,Z3906⟩,⟨(R u1 Z420 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2655,(R u1 Z420 1)⟩,⟨Z718,(R u98 Z1827 98),Z2878,Z718⟩,⟨(R Z1048 u17 17),Z2026,Z3222,(R Z1048 u17 17)⟩⟩,⟨⟨Z276,Z1262,Z2371,Z3952⟩,⟨(R Z506 u66 66),Z1498,(R Z2696 u114 114),(R Z506 u66 66)⟩,⟨(R (R Z828 u79 79) u96 96),Z1882,(R (R (R (R u57 Z2933 57) u59 59) u61 61) u185 185),(R (R Z828 u79 79) u96 96)⟩,⟨(R u18 Z1083 18),Z2054,Z3422,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1135,(R u98 Z2160 98),Z3633⟩,⟨Z319,Z1343,Z2476,Z4110⟩,⟨(R Z612 u92 92),(R Z1552 u96 96),(R Z2750 u119 119),(R Z612 u92 92)⟩,⟨Z960,(R u98 Z1949 98),Z3086,Z960⟩⟩,⟨⟨Z174,Z1182,Z2266,Z3813⟩,⟨Z386,(R u32 Z1400 32),Z2624,Z4160⟩,⟨Z652,Z1791,Z2788,Z652⟩,⟨(R u82 Z1000 82),Z2006,Z3177,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1229 u96 96),(R u45 Z2333 45),Z3913⟩,⟨(R u1 Z426 1),Z1478,(R Z2671 u50 50),(R u1 Z426 1)⟩,⟨Z722,(R u98 Z1838 98),(R (R (R Z2884 u55 55) u64 64) u184 184),Z722⟩,⟨Z1057,Z2039,(R Z3226 u128 128),Z1057⟩⟩,⟨⟨Z287,(R (R Z1286 u81 81) u121 121),(R Z2377 u109 109),Z3959⟩,⟨(R u15 Z517 15),(R u32 Z1502 32),Z2706,(R u15 Z517 15)⟩,⟨(R u82 Z910 82),(R (R Z1903 u97 97) u109 109),Z2965,(R u82 Z910 82)⟩,⟨(R u18 Z1094 18),Z2060,Z3491,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1109 82),Z2117,Z3500⟩,⟨Z300,(R u18 Z1302 18),Z2435,(R (R Z4039 u43 43) u107 107)⟩,⟨Z541,(R u32 Z1514 32),(R (R (R Z2724 u55 55) u61 61) u181 181),Z541⟩,⟨Z926,(R u34 Z1917 34),(R u57 Z2972 57),Z926⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1154 u31 31) u55 55) u151 151),Z2235,Z3642⟩,⟨Z333,(R (R (R Z1364 u31 31) u59 59) u155 155),(R Z2487 u128 128),(R (R Z4119 u43 43) u107 107)⟩,⟨(R Z617 u92 92),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2761,(R Z617 u92 92)⟩,⟨(R Z965 u81 81),(R (R (R Z1983 u47 47) u55 55) u167 167),(R (R (R Z3094 u59 59) u64 64) u188 188),(R Z965 u81 81)⟩⟩,⟨⟨Z186,(R u32 Z1197 32),(R Z2271 u107 107),Z3854⟩,⟨Z401,(R u32 Z1411 32),(R Z2644 u123 123),Z401⟩,⟨Z701,(R u34 Z1800 34),(R Z2801 u114 114),Z701⟩,⟨Z1023,Z2011,(R (R (R Z3199 u61 61) u64 64) u190 190),Z1023⟩⟩,⟨⟨(R u65 Z232 65),Z1235,Z2343,(R (R Z3929 u43 43) u107 107)⟩,⟨(R u65 Z449 65),Z1491,Z2681,(R u65 Z449 65)⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),Z1852,(R (R Z2907 u119 119) u128 128),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1069,Z2044,Z3317,Z1069⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1119 82),(R u34 Z2128 34),Z3559⟩,⟨(R u15 Z309 15),(R u82 Z1322 82),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4060⟩,⟨Z565,Z1532,Z2735,Z565⟩,⟨(R Z938 u17 17),(R u98 Z1932 98),Z3007,(R Z938 u17 17)⟩⟩,⟨⟨(R u65 Z128 65),Z1161,Z2241,Z3756⟩,⟨(R Z348 u79 79),(R (R Z1388 u92 92) u95 95),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z4135⟩,⟨(R u45 (R u15 Z631 15) 45),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2776 u50 50),(R u45 (R u15 Z631 15) 45)⟩,⟨(R u18 Z971 18),Z1989,(R (R (R Z3120 u92 92) u123 123) u128 128),(R u18 Z971 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1211,(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),Z3896⟩,⟨Z405,Z1447,Z2652,Z405⟩,⟨Z706,(R u34 Z1811 34),Z2859,Z706⟩,⟨Z1038,Z2020,Z3211,Z1038⟩⟩,⟨⟨(R u65 Z239 65),(R u57 Z1251 57),Z2368,Z3945⟩,⟨Z497,(R Z1495 u95 95),Z2691,Z497⟩,⟨Z821,(R u45 Z1867 45),(R u57 Z2920 57),Z821⟩,⟨(R Z1074 u81 81),Z2051,Z3327,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1129,(R u98 Z2154 98),Z3602⟩,⟨Z316,(R u82 Z1334 82),Z2466,Z4105⟩,⟨Z600,Z1536,(R Z2747 u119 119),Z600⟩,⟨Z950,(R u98 Z1942 98),(R (R Z3015 u114 114) u121 121),Z950⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1179 u95 95) u119 119),Z2261,Z3799⟩,⟨(R (R Z378 u16 16) u136 136),(R (R Z1393 u95 95) u123 123),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4153⟩,⟨(R u45 Z637 45),(R (R Z1768 u33 33) u43 43),Z2782,(R u45 Z637 45)⟩,⟨(R u18 Z985 18),Z1999,(R u127 Z3154 127),(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1218,(R u45 Z2330 45),(R (R Z3907 u43 43) u107 107)⟩,⟨(R u1 Z421 1),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2656,(R u1 Z421 1)⟩,⟨Z719,(R u98 Z1828 98),(R (R (R Z2880 u55 55) u64 64) u184 184),Z719⟩,⟨Z1051,Z2028,Z3223,Z1051⟩⟩,⟨⟨Z277,Z1267,Z2374,Z3955⟩,⟨(R Z509 u66 66),(R Z1499 u95 95),(R Z2697 u114 114),(R Z509 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1888,(R (R (R (R u57 Z2934 57) u59 59) u61 61) u185 185),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1087 18),Z2055,Z3427,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1141,(R u98 Z2161 98),Z3635⟩,⟨(R u15 Z320 15),Z1344,(R Z2482 u128 128),Z4112⟩,⟨Z613,(R u32 Z1617 32),(R Z2752 u119 119),Z613⟩,⟨Z961,(R u98 Z1950 98),Z3087,Z961⟩⟩,⟨⟨Z175,(R u32 Z1184 32),Z2267,Z3816⟩,⟨Z388,(R u32 Z1401 32),Z2630,Z4161⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1793 u97 97) u107 107),Z2793,(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),(R Z2007 u119 119),Z3194,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1230 u96 96),(R u45 Z2337 45),Z3914⟩,⟨(R u65 Z434 65),Z1479,(R Z2673 u50 50),(R u65 Z434 65)⟩,⟨Z723,(R u98 Z1839 98),Z2897,Z723⟩,⟨Z1058,Z2040,(R Z3227 u128 128),Z1058⟩⟩,⟨⟨Z288,Z1288,(R Z2378 u109 109),Z3960⟩,⟨(R u15 Z518 15),(R u32 Z1503 32),Z2707,(R u15 Z518 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1906 34),(R u57 Z2966 57),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u18 Z1095 18),(R u57 (R u45 Z2070 45) 57),Z3493,(R u18 Z1095 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1113 82),(R u34 Z2119 34),Z3517⟩,⟨(R u15 Z302 15),(R u18 Z1303 18),(R (R (R Z2456 u47 47) u64 64) u176 176),Z4045⟩,⟨Z546,(R u32 Z1515 32),(R (R (R Z2726 u55 55) u61 61) u181 181),Z546⟩,⟨Z934,(R u34 Z1918 34),(R Z2991 u50 50),Z934⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1155 u31 31) u55 55) u151 151),Z2236,Z3644⟩,⟨Z336,(R (R (R Z1366 u31 31) u59 59) u155 155),Z2488,(R (R Z4120 u43 43) u107 107)⟩,⟨Z618,(R u98 Z1735 98),Z2762,Z618⟩,⟨(R Z966 u81 81),(R (R (R Z1984 u47 47) u55 55) u167 167),(R (R (R Z3096 u59 59) u64 64) u188 188),(R Z966 u81 81)⟩⟩,⟨⟨Z187,(R u32 Z1199 32),(R Z2273 u107 107),Z3866⟩,⟨Z402,(R u32 Z1412 32),(R (R Z2645 u119 119) u123 123),Z402⟩,⟨Z702,(R u34 Z1801 34),(R Z2802 u114 114),Z702⟩,⟨Z1027,Z2013,(R (R (R Z3200 u61 61) u64 64) u190 190),Z1027⟩⟩,⟨⟨(R u65 Z233 65),(R u57 Z1242 57),Z2344,Z3931⟩,⟨Z486,Z1492,Z2682,Z486⟩,⟨Z814,(R u45 Z1854 45),(R (R Z2909 u119 119) u128 128),Z814⟩,⟨(R Z1070 u81 81),Z2045,Z3318,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1120 82),(R u34 Z2132 34),Z3560⟩,⟨Z310,(R u82 Z1323 82),Z2462,Z4061⟩,⟨Z575,Z1533,Z2736,Z575⟩,⟨(R Z941 u17 17),(R u98 Z1936 98),Z3010,(R Z941 u17 17)⟩⟩,⟨⟨(R u65 Z129 65),Z1167,Z2242,Z3765⟩,⟨(R Z350 u79 79),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z4136⟩,⟨(R u15 Z632 15),Z1746,(R Z2778 u50 50),(R u15 Z632 15)⟩,⟨(R u18 Z972 18),Z1991,(R (R (R Z3122 u92 92) u123 123) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨Z194,Z1212,(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),Z3900⟩,⟨Z406,Z1452,Z2653,Z406⟩,⟨Z713,(R u34 Z1814 34),Z2872,Z713⟩,⟨Z1039,Z2021,Z3220,Z1039⟩⟩,⟨⟨Z244,(R u57 Z1254 57),Z2369,Z3949⟩,⟨Z498,(R Z1496 u95 95),Z2693,Z498⟩,⟨(R (R Z824 u79 79) u96 96),(R u45 Z1872 45),(R u57 Z2921 57),(R (R Z824 u79 79) u96 96)⟩,⟨Z1076,Z2052,Z3328,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1130,(R u98 Z2157 98),Z3613⟩,⟨(R u15 Z317 15),(R Z1337 u92 92),Z2468,Z4108⟩,⟨Z604,Z1545,(R Z2748 u119 119),Z604⟩,⟨Z951,(R u98 Z1943 98),(R (R Z3016 u114 114) u121 121),Z951⟩⟩,⟨⟨Z172,(R (R Z1180 u95 95) u119 119),Z2262,Z3800⟩,⟨Z380,(R u32 Z1395 32),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4156⟩,⟨(R u45 Z638 45),(R (R Z1770 u33 33) u43 43),Z2783,(R u45 Z638 45)⟩,⟨(R u82 Z997 82),Z2002,(R u127 Z3165 127),(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1224,(R u45 Z2331 45),Z3909⟩,⟨(R u1 Z423 1),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2665,(R u1 Z423 1)⟩,⟨Z720,(R u98 Z1836 98),(R (R (R Z2881 u55 55) u64 64) u184 184),Z720⟩,⟨Z1052,Z2029,(R Z3224 u128 128),Z1052⟩⟩,⟨⟨Z281,Z1273,Z2375,Z3956⟩,⟨(R Z510 u66 66),Z1500,(R Z2699 u114 114),(R Z510 u66 66)⟩,⟨(R u82 Z906 82),Z1894,(R (R (R (R u57 Z2935 57) u59 59) u61 61) u185 185),(R u82 Z906 82)⟩,⟨(R u18 Z1088 18),Z2056,Z3488,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1150 u31 31) u151 151),(R u98 Z2163 98),Z3637⟩,⟨Z329,Z1349,(R Z2484 u128 128),Z4113⟩,⟨(R Z614 u92 92),(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),Z2753,(R Z614 u92 92)⟩,⟨Z962,Z1955,Z3091,Z962⟩⟩,⟨⟨Z176,(R u32 Z1187 32),Z2268,Z3817⟩,⟨Z392,Z1403,(R (R Z2641 u119 119) u123 123),Z4167⟩,⟨Z671,(R (R Z1794 u97 97) u107 107),Z2794,Z671⟩,⟨(R u82 Z1009 82),(R Z2008 u119 119),Z3195,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1232 u96 96),(R u45 Z2339 45),Z3916⟩,⟨(R u65 Z440 65),Z1480,Z2678,(R u65 Z440 65)⟩,⟨(R u15 Z735 15),(R u98 Z1840 98),Z2898,(R u15 Z735 15)⟩,⟨Z1063,Z2041,(R Z3229 u128 128),Z1063⟩⟩,⟨⟨Z289,(R u18 Z1290 18),(R Z2379 u109 109),(R (R Z4023 u43 43) u107 107)⟩,⟨(R u15 Z524 15),(R u32 Z1504 32),Z2719,(R u15 Z524 15)⟩,⟨Z917,(R u34 Z1910 34),(R u57 Z2968 57),Z917⟩,⟨(R u82 Z1103 82),(R u57 Z2074 57),Z3495,(R u82 Z1103 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1114 82),(R u34 Z2122 34),Z3524⟩,⟨(R u15 Z305 15),(R u18 Z1306 18),(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),(R (R Z4054 u43 43) u107 107)⟩,⟨(R (R Z560 u79 79) u107 107),(R u32 Z1516 32),Z2733,(R (R Z560 u79 79) u107 107)⟩,⟨Z935,(R u34 Z1922 34),Z3003,Z935⟩⟩,⟨⟨(R u65 Z126 65),Z1156,Z2239,Z3651⟩,⟨Z342,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u57 Z2499 57),(R (R Z4122 u43 43) u107 107)⟩,⟨(R u45 (R u15 Z622 15) 45),(R u98 Z1736 98),Z2767,(R u45 (R u15 Z622 15) 45)⟩,⟨(R Z967 u81 81),Z1986,(R (R Z3118 u123 123) u128 128),(R Z967 u81 81)⟩⟩,⟨⟨(R Z189 u66 66),(R u32 Z1200 32),(R u45 Z2283 45),Z3868⟩,⟨Z403,(R u32 Z1413 32),(R (R Z2646 u119 119) u123 123),Z403⟩,⟨Z703,(R u34 Z1802 34),(R Z2804 u114 114),Z703⟩,⟨Z1032,Z2016,(R (R (R Z3201 u61 61) u64 64) u190 190),Z1032⟩⟩,⟨⟨(R u65 Z237 65),(R u57 Z1245 57),Z2345,Z3939⟩,⟨Z488,Z1493,Z2683,Z488⟩,⟨Z816,(R u45 Z1860 45),(R (R Z2910 u119 119) u128 128),Z816⟩,⟨(R Z1071 u81 81),Z2046,Z3323,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1121 82),(R u34 Z2134 34),Z3561⟩,⟨(R u15 Z314 15),(R u82 Z1331 82),Z2463,Z4064⟩,⟨Z593,Z1534,Z2744,Z593⟩,⟨Z948,(R u98 Z1937 98),(R (R Z3012 u114 114) u121 121),Z948⟩⟩,⟨⟨(R u65 Z130 65),(R Z1176 u95 95),Z2243,Z3774⟩,⟨(R Z351 u79 79),(R (R (R Z1390 u92 92) u95 95) u123 123),Z2594,Z4139⟩,⟨(R u45 (R u15 Z633 15) 45),Z1752,(R Z2779 u50 50),(R u45 (R u15 Z633 15) 45)⟩,⟨(R u18 Z981 18),Z1993,(R (R Z3123 u92 92) u128 128),(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1214,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3902⟩,⟨(R u1 Z417 1),Z1455,Z2654,(R u1 Z417 1)⟩,⟨Z715,(R u98 Z1826 98),Z2875,Z715⟩,⟨(R Z1044 u17 17),Z2025,Z3221,(R Z1044 u17 17)⟩⟩,⟨⟨Z275,(R Z1256 u17 17),Z2370,(R (R Z3950 u43 43) u107 107)⟩,⟨Z501,(R Z1497 u95 95),(R Z2694 u114 114),Z501⟩,⟨(R (R Z826 u79 79) u96 96),Z1881,(R u57 Z2932 57),(R (R Z826 u79 79) u96 96)⟩,⟨(R u18 Z1081 18),Z2053,Z3359,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1132,(R u98 Z2158 98),Z3632⟩,⟨(R u15 Z318 15),Z1341,Z2470,Z4109⟩,⟨Z606,Z1546,(R Z2749 u119 119),Z606⟩,⟨Z952,(R u98 Z1948 98),Z3071,Z952⟩⟩,⟨⟨Z173,(R (R Z1181 u95 95) u119 119),Z2265,Z3810⟩,⟨Z383,(R u32 Z1399 32),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4157⟩,⟨Z650,Z1779,Z2787,Z650⟩,⟨(R u82 Z999 82),(R Z2005 u119 119),(R (R Z3175 u109 109) u121 121),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1227,(R u45 Z2332 45),Z3912⟩,⟨(R u1 Z424 1),(R (R (R Z1473 u31 31) u61 61) u157 157),(R Z2670 u50 50),(R u1 Z424 1)⟩,⟨Z721,(R u98 Z1837 98),(R (R (R Z2883 u55 55) u64 64) u184 184),Z721⟩,⟨Z1053,Z2031,(R Z3225 u128 128),Z1053⟩⟩,⟨⟨Z283,(R (R Z1285 u81 81) u121 121),(R Z2376 u109 109),Z3957⟩,⟨Z512,(R u32 Z1501 32),Z2700,Z512⟩,⟨(R u82 Z907 82),(R (R Z1900 u97 97) u109 109),(R (R (R (R u57 Z2938 57) u59 59) u61 61) u185 185),(R u82 Z907 82)⟩,⟨(R u18 Z1089 18),Z2057,Z3489,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z1151 u31 31) u55 55) u151 151),Z2166,Z3639⟩,⟨Z330,Z1355,(R Z2485 u128 128),(R (R Z4115 u43 43) u107 107)⟩,⟨(R Z615 u92 92),(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2755,(R Z615 u92 92)⟩,⟨Z963,Z1958,(R (R (R Z3092 u59 59) u64 64) u188 188),Z963⟩⟩,⟨⟨Z184,(R u32 Z1190 32),Z2269,Z3823⟩,⟨Z399,(R u32 Z1406 32),(R (R Z2642 u119 119) u123 123),Z399⟩,⟨(R (R Z694 u16 16) u142 142),(R (R Z1796 u97 97) u107 107),Z2795,(R (R Z694 u16 16) u142 142)⟩,⟨(R u82 Z1012 82),(R Z2009 u119 119),Z3197,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1233 u96 96),Z2341,Z3917⟩,⟨(R u65 Z443 65),Z1482,Z2679,(R u65 Z443 65)⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1841 98),Z2904,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1064,Z2042,(R u127 Z3255 127),Z1064⟩⟩,⟨⟨(R Z296 u66 66),(R u18 Z1293 18),(R u127 Z2416 127),Z4030⟩,⟨(R u15 Z529 15),(R u32 Z1512 32),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u15 Z529 15)⟩,⟨Z922,(R u34 Z1911 34),(R u57 Z2969 57),Z922⟩,⟨(R u82 Z1107 82),(R u57 (R u45 Z2083 45) 57),Z3496,(R u82 Z1107 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
