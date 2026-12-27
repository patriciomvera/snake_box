import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s2087246 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 128655343566906) (lf 155655) (lf 155655)) (lf 1360113478899417126) (lf 16443482325) (lf 8658067553)) (node (node (lf 96216999387275) (lf 136355548954736) (lf 96216999387275) (lf 96216999387275)) (lf 100617260679318) (lf 105181121531399715324264476) (lf 3178813)) (node (lf 5972893719) (lf 1745097) (lf 136355549880550) (lf 3342701)) (node (lf 4362280977) (lf 14832738445) (lf 134706483716307) (lf 136349643374616))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (lf 62126769446953) (lf 14430134423) (lf 3482023)) (node (lf 936845489248256136) (lf 12416630936) (lf 6510321753) (lf 3359055)) (node (lf 6107144219) (lf 126457260597382) (lf 129758144512170) (lf 3424633)) (node (lf 88858040197222780681601030) (lf 7584096337) (lf 68727597867061) (lf 136349911810076))) (node (node (node (lf 2885902347) (lf 138552827412566) (lf 2885902347) (lf 2885902347)) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3260709)) (node (lf 12013756563) (lf 103366643826842) (lf 860261) (lf 3391835)) (node (lf 1286173) (lf 15638143177) (lf 16980484331) (lf 83572547584016)) (node (lf 1400875) (lf 1080987069898621072) (lf 66527500640313) (lf 102266258800686))) (node (node (node (lf 9731940491) (lf 15435874405) (lf 9731940491) (lf 9731940491)) (lf 31339772796967) (lf 51133398278219) (lf 3211569)) (node (lf 5838659603) (lf 16980091037) (lf 127558852591782) (lf 3408231)) (node (lf 188431) (lf 1679437) (lf 132507057856689) (lf 136349106503696)) (node (lf 129204361715851) (lf 133055135768722) (lf 68727329366077) (lf 117659958689846)))) (node (node (node (node (lf 1204363) (lf 138550948364346) (lf 1204363) (lf 1204363)) (lf 97318524477583) (lf 1761367) (lf 8658034753)) (node (node (lf 95667176464518) (lf 138555109113976) (lf 95667176464518) (lf 95667176464518)) (lf 66524279136309) (lf 123709890863261) (lf 3522881)) (node (lf 101715094446217) (lf 5839069255) (lf 1925227) (lf 3457393)) (node (lf 319523) (lf 5436432399) (lf 134156727894226) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 13355901063) (lf 13355901063)) (lf 16174686383) (lf 66526426882133) (lf 3244301)) (node (lf 3422740499) (lf 33539064487979) (lf 15101272273) (lf 3490127)) (node (lf 3959644171) (lf 5973286983) (lf 1941613) (lf 3375485)) (node (lf 127005338427527) (lf 101553901350691461164236816) (lf 139104933028083) (lf 12482723875))) (node (node (node (lf 10403029131) (lf 15704342618) (lf 10403029131) (lf 10403029131)) (lf 133602945163411) (lf 136903762043081) (lf 3211559)) (node (lf 86321931657363) (lf 35738222026805) (lf 57731273482311) (lf 3539291)) (node (lf 121506572230805) (lf 1663051) (lf 16175177933) (lf 100065222246416)) (node (lf 58827831861259) (lf 63228026200147) (lf 13872528070709319761976) (lf 11677679662))) (node (node (node (lf 10537279629) (lf 16643981413) (lf 10537279629) (lf 10537279629)) (lf 1396146674501828646) (lf 1558296054712582170) (lf 3359031)) (node (lf 84023517546404981246148614) (lf 4362575921) (lf 62129454243913) (lf 3539303)) (node (lf 237585) (lf 6241787981) (lf 132506990739632) (lf 95667712540696)) (node (lf 1548459) (lf 6241820755) (lf 14020102025498824769596) (lf 126456051843126)))) (node (node (node (node (lf 2617368583) (lf 15033172032) (lf 2617368583) (lf 2617368583)) (lf 96768768688270) (lf 1540279456911474758) (lf 3162371)) (node (lf 114908697059465) (lf 31339772715033) (lf 1135030266232471756) (lf 3227973)) (node (lf 828746454143238280) (lf 5839052807) (lf 1630362445917470794) (lf 3424627)) (node (lf 1315106070263562274) (lf 183623811121166) (lf 133605831098546) (lf 117658213859356))) (node (node (node (lf 110510650499207) (lf 14362034262) (lf 110510650499207) (lf 110510650499207)) (lf 1466419) (lf 48934106505241) (lf 3440927)) (node (lf 5570453523) (lf 1414163272303001642) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 50031738707979) (lf 7047159881) (lf 68727060930637) (lf 3539325)) (node (lf 126455515504774) (lf 132506252353737) (lf 138555110105330) (lf 15033172003))) (node (node (node (lf 11476787339) (lf 16912449626) (lf 11476787339) (lf 11476787339)) (lf 133053390676114) (lf 123709622493337) (lf 3309867)) (node (lf 116558434312338) (lf 68723570860061) (lf 1612345848116297766) (lf 3318163)) (node (lf 846763051944411276) (lf 6107521035) (lf 62129722695761) (lf 117657408552976)) (node (lf 12550791339) (lf 63228026183699) (lf 136904835801273) (lf 128654538260526))) (node (node (node (lf 1171471) (lf 133056342933606) (lf 1171471) (lf 1171471)) (lf 101717107957927) (lf 53332555817037) (lf 3506487)) (node (lf 118207768879239) (lf 11806492703664571351088) (lf 66528037642313) (lf 3359083)) (node (lf 532505) (lf 14027432139) (lf 64329148555347) (lf 117657945423896)) (node (lf 1450125) (lf 7852499029) (lf 139104664395965) (lf 136351656640566)))) (node (node (node (node (lf 4765048839) (lf 16107044928) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 14564384979) (lf 3293443)) (node (lf 792713258540826760) (lf 66524816023593) (lf 1135028616360984732) (lf 3342663)) (node (lf 972878684850667656) (lf 118210990497927) (lf 130307900334283) (lf 3309941)) (node (lf 56628540153895) (lf 7583965261) (lf 66528306159669) (lf 126454307012636))) (node (node (node (lf 1138699) (lf 128657222615126) (lf 1138699) (lf 1138699)) (lf 32439284424723) (lf 66526963769369) (lf 3326241)) (node (lf 14161191059) (lf 103916399648939) (lf 15705358563) (lf 3473751)) (node (lf 85772310036618) (lf 13490512009) (lf 139104396091627) (lf 3441023)) (node (lf 7046766631) (lf 1080987069898653896) (lf 2039929) (lf 16241279011))) (node (node (node (lf 13624500363) (lf 131956428636256) (lf 13624500363) (lf 13624500363)) (lf 4094107701) (lf 136904298930329) (lf 3440943)) (node (lf 5838675991) (lf 11658900734477227950108) (lf 128108608413863) (lf 3162467)) (node (lf 8117414155484147122316) (lf 129206375243915) (lf 13577380161132188991536) (lf 126453501706256)) (node (lf 15772115115) (lf 118211795902611) (lf 136904768684216) (lf 138550143057966))) (node (node (node (lf 122891) (lf 133056611369066) (lf 122891) (lf 122891)) (lf 101167352135846) (lf 68725718605901) (lf 3440955)) (node (lf 963853893275631750) (lf 811075) (lf 136905372803303) (lf 3506539)) (node (lf 794689) (lf 14832771277) (lf 1666395641519816786) (lf 126454038577176)) (node (lf 1941645) (lf 14295916693) (lf 139104060407996) (lf 12482986042))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 131953878499386) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417102) (lf 14832803989) (lf 8658067521)) (node (node (lf 96216999387271) (lf 138554572243056) (lf 96216999387271) (lf 96216999387271)) (lf 1515577) (lf 139103322218709) (lf 3277117)) (node (lf 5973155865) (lf 1745101) (lf 131957033582792) (lf 3285391)) (node (lf 6510092313) (lf 15906480269) (lf 134706483716275) (lf 138548666662936))) (node (node (node (lf 11208351879) (lf 737347) (lf 11208351879) (lf 11208351879)) (lf 62126769446929) (lf 14430036119) (lf 3514795)) (node (lf 936845489248239752) (lf 16644513974) (lf 12987084341976316444752) (lf 3408207)) (node (lf 50031738724379) (lf 126458200121478) (lf 129758144315562) (lf 3449251)) (node (lf 88859811120682653817520134) (lf 6510223377) (lf 112434528969722038816768052) (lf 138548935098396))) (node (node (node (lf 5033385995) (lf 15033172058) (lf 5033385995) (lf 5033385995)) (lf 92487031319405306755432466) (lf 123709622509769) (lf 3309861)) (node (lf 14161240211) (lf 103366643761306) (lf 893029) (lf 3440987)) (node (lf 6241624093) (lf 14564270217) (lf 15906726093) (lf 85771570872336)) (node (lf 32438747488267) (lf 1728595) (lf 13872528070710125199448) (lf 11677466670))) (node (node (node (lf 10537246859) (lf 15704342629) (lf 10537246859) (lf 10537246859)) (lf 31339772796951) (lf 50033349713947) (lf 3162419)) (node (lf 3691175943) (lf 138551150198940) (lf 127008761233574) (lf 3424615)) (node (lf 1812127759) (lf 5436448843) (lf 132507057660081) (lf 138548129792016)) (node (lf 129205167022219) (lf 133055269986450) (lf 68726792364093) (lf 12214550582)))) (node (node (node (node (lf 9799024774) (lf 548928) (lf 9799024774) (lf 9799024774)) (lf 96218744414351) (lf 48934106587207) (lf 8657969249)) (node (lf 95667109314694) (lf 35737953558569) (lf 139103322218653) (lf 3547567)) (node (lf 119307280490633) (lf 6912811079) (lf 59930565173291) (lf 3482023)) (node (lf 352291) (lf 5033746447) (lf 134156727894194) (lf 102265050841116))) (node (node (node (lf 13356032135) (lf 16241279043) (lf 13356032135) (lf 13356032135)) (lf 132503030849681) (lf 48934106603545) (lf 3211543)) (node (lf 5570224147) (lf 33539064487963) (lf 123709823844560) (lf 3539279)) (node (lf 6107127819) (lf 7047028807) (lf 68727060930667) (lf 3391869)) (node (lf 127005875298439) (lf 132506252353741) (lf 136905641320661) (lf 524323))) (node (node (node (lf 11476770955) (lf 16107044954) (lf 11476770955) (lf 11476770955)) (lf 133603213598867) (lf 119311441666201) (lf 3309863)) (node (lf 117108257235091) (lf 35738222026781) (lf 57731273482279) (lf 3178845)) (node (lf 121506572230797) (lf 6107537483) (lf 16980484301) (lf 102264245534736)) (node (lf 10994520702000933650442) (lf 63228026216531) (lf 136905641238745) (lf 123156980039726))) (node (node (node (lf 112710479126669) (lf 16912449637) (lf 112710479126669) (lf 112710479126669)) (lf 1396146674501828630) (lf 1558295504352788506) (lf 3408183)) (node (lf 100615582834835) (lf 8657575997) (lf 62129454243881) (lf 3228009)) (node (lf 532509) (lf 7315529805) (lf 132506990543024) (lf 100065759117336)) (node (lf 1400973) (lf 7852433491) (lf 14020102025498287898684) (lf 128655075131446)))) (node (node (node (node (lf 4764852231) (lf 827456) (lf 4764852231) (lf 4764852231)) (lf 96768768655502) (lf 1540279456911474710) (lf 3187075)) (node (lf 114908697043081) (lf 66524279136297) (lf 1008927826794610844) (lf 3293509)) (node (lf 972861642219094152) (lf 6912794631) (lf 1630362445917470762) (lf 3506547)) (node (lf 1368103) (lf 183623408467982) (lf 2007157) (lf 10469720092))) (node (node (node (lf 110511187435657) (lf 123159664394326) (lf 110511187435657) (lf 110511187435657)) (lf 32439284441139) (lf 66526426882073) (lf 3473695)) (node (lf 10134659219) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 3359063)) (node (lf 85232590957988797898440714) (lf 14027399367) (lf 13429734148749317144652) (lf 3359103)) (node (lf 126456052375686) (lf 123709085524113) (lf 136355885498580) (lf 15435874339))) (node (node (node (lf 13624270987) (lf 15033213024) (lf 13624270987) (lf 13624270987)) (lf 3825639475) (lf 136903762026649) (lf 3326251)) (node (lf 116558702747794) (lf 68723839311925) (lf 1612345848116068390) (lf 3375457)) (node (lf 990878240020267148) (lf 7181262859) (lf 62129722695729) (lf 9664413712)) (node (lf 11745452171) (lf 102157552558725185994768402) (lf 136905574121688) (lf 131953073193006))) (node (node (node (lf 139279) (lf 136354877866086) (lf 139279) (lf 139279)) (lf 101717107957911) (lf 68725987057755) (lf 3522871)) (node (lf 118209782161559) (lf 581699) (lf 66528037642281) (lf 3391851)) (node (lf 794649) (lf 14832738507) (lf 64329148555315) (lf 10201284632)) (node (lf 1941681) (lf 14564368595) (lf 139104597410012) (lf 138550679928886)))) (node (node (node (node (lf 9597689991) (lf 16241279040) (lf 9597689991) (lf 9597689991)) (lf 35737416622097) (lf 14564384967) (lf 3326211)) (node (lf 936828446616682632) (lf 66524816023577) (lf 1843415) (lf 3293515)) (node (lf 972878684850651272) (lf 127008023044231) (lf 130307900334251) (lf 3342709)) (node (lf 30239724199943) (lf 6510223433) (lf 68727329415253) (lf 128653330300956))) (node (node (node (lf 1812062219) (lf 131955757547606) (lf 1812062219) (lf 1812062219)) (lf 63225878470707) (lf 103972048137830297449857048) (lf 3178789)) (node (lf 10403111059) (lf 103916399648923) (lf 16242229475) (lf 3490135)) (node (lf 102265051635858) (lf 14564335817) (lf 132507057873101) (lf 3473791)) (node (lf 3825606697) (lf 1008921229187940496) (lf 66528306077785) (lf 16643981347))) (node (node (node (lf 7453250302387237781643) (lf 133055940280416) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852204085) (lf 136903761928345) (lf 3457327)) (node (lf 47830433718279) (lf 12685107357) (lf 127008828350631) (lf 3309923)) (node (lf 990895282651824268) (lf 15705145547) (lf 13577380161132188794928) (lf 128652524994576)) (node (lf 15771984011) (lf 133604958691475) (lf 2072701) (lf 102266795671606))) (node (node (node (lf 3154239495) (lf 136355146301546) (lf 3154239495) (lf 3154239495)) (lf 101167352135830) (lf 68725718605853) (lf 3473723)) (node (lf 963870385950048390) (lf 630857) (lf 132506789404873) (lf 3539307)) (node (lf 4362313753) (lf 15906513101) (lf 1666395641519816754) (lf 128653061865496)) (node (lf 1062952877965000844) (lf 14832836821) (lf 3129472) (lf 123157785346106))))) (node (node (node (node (node (lf 1138823) (lf 133053390143546) (lf 1138823) (lf 1138823)) (lf 1360113478899384334) (lf 16443416725) (lf 8658034801)) (node (node (lf 79174434898054) (lf 136355683172466) (lf 79174434898054) (lf 79174434898054)) (lf 35737953558581) (lf 123709890928797) (lf 3350935)) (node (lf 119307280507017) (lf 14228750536) (lf 136355080093896) (lf 3375473)) (node (lf 6510092305) (lf 8707854109071898132620) (lf 134706483585203) (lf 10469269532))) (node (node (node (lf 13355835527) (lf 15033172035) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681310224) (lf 972895731106496662) (lf 3547567)) (node (lf 1204243) (lf 16644513944) (lf 15101305049) (lf 3440975)) (node (lf 3959644179) (lf 1646665) (lf 1062978719843958954) (lf 3187075)) (node (lf 100617059360903) (lf 7583965201) (lf 112434676543674628493180980) (lf 11677319203))) (node (node (node (lf 5033517067) (lf 827482) (lf 5033517067) (lf 5033517067)) (lf 102816619585683) (lf 136904298930391) (lf 3326245)) (node (lf 14161436819) (lf 102816283967642) (lf 958565) (lf 3473755)) (node (lf 86322065875085) (lf 15638012041) (lf 139104396091597) (lf 9663963152)) (node (lf 58827831894059) (lf 50033618231379) (lf 13872528070710125199416) (lf 11677491246))) (node (node (node (lf 112710479093899) (lf 16107044965) (lf 112710479093899) (lf 112710479093899)) (lf 31339772698647) (lf 1558296054712647754) (lf 3277107)) (node (lf 5838659591) (lf 35738222010417) (lf 1908841) (lf 3457383)) (node (lf 157231907782670) (lf 6241755211) (lf 132506789224625) (lf 85772107743256)) (node (lf 1053944579064422538) (lf 1744981) (lf 14020102025498824900700) (lf 123157516910646)))) (node (node (node (node (lf 1105927) (lf 14362001472) (lf 1105927) (lf 1105927)) (lf 792729753094504590) (lf 48934106587159) (lf 8657969217)) (node (lf 1187857) (lf 35737953558553) (lf 139103053717661) (lf 3178821)) (node (lf 119309428007061) (lf 56630687899719) (lf 59930564976683) (lf 3539313)) (node (lf 417827) (lf 183623811153990) (lf 134156727763122) (lf 10469507100))) (node (node (node (lf 7305658333200028598407) (lf 16643981379) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16174686353) (lf 66526963769431) (lf 3244315)) (node (lf 3422773267) (lf 33539064422427) (lf 1859683) (lf 3178833)) (node (lf 6107389979) (lf 5973352521) (lf 62129722712141) (lf 3416479)) (node (lf 100067236438150) (lf 123709085556881) (lf 139104664576213) (lf 14362001443))) (node (node (node (lf 13624254603) (lf 16241279066) (lf 13624254603) (lf 13624254603)) (lf 102266796662930) (lf 136903762043033) (lf 3326247)) (node (lf 117108525670547) (lf 68723839311931) (lf 56631493189671) (lf 3244381)) (node (lf 121506572181645) (lf 7181279307) (lf 1135039063399416012) (lf 9664200720)) (node (lf 10994736874783047434250) (lf 50033618214931) (lf 136905641238713) (lf 11677769774))) (node (node (node (lf 13758505101) (lf 128658296356966) (lf 13758505101) (lf 13758505101)) (lf 1396146674501730326) (lf 1810525) (lf 3424567)) (node (lf 118207768879251) (lf 4362543153) (lf 66527500755017) (lf 3309929)) (node (lf 794653) (lf 7315628109) (lf 132506722107568) (lf 102264782405656)) (node (lf 1941675) (lf 6241853525) (lf 139104664527069) (lf 131953610063926)))) (node (node (node (node (lf 2617434119) (lf 15435874368) (lf 2617434119) (lf 2617434119)) (lf 96218677297294) (lf 1540279456911376406) (lf 3195139)) (node (lf 114910844559501) (lf 66524279136281) (lf 1135030266232471708) (lf 3342661)) (node (lf 972878684850667668) (lf 98531217821732469624815622) (lf 1630362445917274154) (lf 3539315)) (node (lf 30239724216359) (lf 1712209) (lf 68727597867123) (lf 123155772080156))) (node (node (node (lf 109960827576454) (lf 14362124374) (lf 109960827576454) (lf 109960827576454)) (lf 63225610018867) (lf 66526963769429) (lf 3490079)) (node (lf 10403094675) (lf 1414163272302936090) (lf 106994141370980030466244642) (lf 3408215)) (node (lf 102814874558611) (lf 14564270279) (lf 13429788191944845590604) (lf 3383707)) (node (lf 3288670247) (lf 132505178546321) (lf 138554908754132) (lf 15704342563))) (node (node (node (lf 11476885643) (lf 126458870415456) (lf 11476885643) (lf 11476885643)) (lf 4094074931) (lf 136904298930377) (lf 3359023)) (node (lf 1237015) (lf 68723839311901) (lf 1612345298024710182) (lf 3490145)) (node (lf 990895282651873428) (lf 58829979607051) (lf 62129454063665) (lf 123154966773776)) (node (lf 15772016811) (lf 102158438002440724053245970) (lf 136905574121656) (lf 133052584837166))) (node (node (node (lf 3154255887) (lf 138553901154406) (lf 3154255887) (lf 3154255887)) (lf 101717107859607) (lf 53332555816989) (lf 3359035)) (node (lf 118209782145171) (lf 614467) (lf 108807751456828358694338600) (lf 3441003)) (node (lf 532497) (lf 15906480331) (lf 64329148424243) (lf 123155503644696)) (node (lf 1548429) (lf 14832804051) (lf 139104597409980) (lf 12482773050)))) (node (node (node (node (lf 10134560903) (lf 16643981376) (lf 10134560903) (lf 10134560903)) (lf 62126769446959) (lf 14564384919) (lf 3350935)) (node (lf 7674638247921714299016) (lf 66524279021593) (lf 1835222) (lf 3342667)) (node (lf 1269787) (lf 126458200129735) (lf 130307900137643) (lf 3252619)) (node (lf 56628540203047) (lf 7583965257) (lf 68727329415221) (lf 131951865233436))) (node (node (node (lf 2885804043) (lf 133055269191766) (lf 2885804043) (lf 2885804043)) (lf 63225878437907) (lf 123709622509781) (lf 3195173)) (node (lf 12013723795) (lf 102816351084699) (lf 16242262243) (lf 3178841)) (node (lf 102265051635850) (lf 15638077641) (lf 16175177963) (lf 3506559)) (node (lf 7046832169) (lf 1080978823225868432) (lf 66528306077753) (lf 16912449571))) (node (node (node (lf 1206980094371930122) (lf 136354475212896) (lf 1206980094371930122) (lf 1206980094371930122)) (lf 7852236853) (lf 8265118743802991411352) (lf 3506479)) (node (lf 47832447000599) (lf 16980091067) (lf 127558852821190) (lf 3342691)) (node (lf 221207) (lf 13691871370) (lf 13577380161131920359472) (lf 131951059927056)) (node (lf 102816082649227) (lf 133605092909203) (lf 70926889492573) (lf 12214337590))) (node (node (node (lf 122887) (lf 138554169589866) (lf 122887) (lf 122887)) (lf 828762948696850582) (lf 68725987057693) (lf 3506491)) (node (lf 1253401) (lf 11953940565911115726914) (lf 136904835915977) (lf 3244397)) (node (lf 6509797401) (lf 14027432077) (lf 1666395641519685682) (lf 131951596797976)) (node (lf 1433647) (lf 16443449557) (lf 8658067577) (lf 12483076154))))) (node (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 1360112928808026126) (lf 9003002018649834406036) (lf 8658034785)) (node (node (lf 95667176464522) (lf 138554706460786) (lf 95667176464522) (lf 95667176464522)) (lf 31339772813337) (lf 139103322218701) (lf 3375425)) (node (lf 119309428007063) (lf 1630279) (lf 136355549880520) (lf 3408241)) (node (lf 10625756967207180632080) (lf 5436432455) (lf 133605898215603) (lf 95667980976156))) (node (node (node (lf 11208417415) (lf 15704342595) (lf 11208417415) (lf 11208417415)) (lf 11879702673) (lf 1777753) (lf 3383707)) (node (lf 1812127763) (lf 1531963) (lf 15101305041) (lf 3457359)) (node (lf 6107127827) (lf 5436416071) (lf 129207784521898) (lf 3219847)) (node (lf 127005875364007) (lf 62128917192777) (lf 112434676557187076642734132) (lf 12214255651))) (node (node (node (lf 9597722763) (lf 15435874394) (lf 9597722763) (lf 9597722763)) (lf 133603213631667) (lf 123709622509721) (lf 3162407)) (node (lf 7748434236364146507923) (lf 1548349) (lf 1892455) (lf 3490139)) (node (lf 103914386186389) (lf 8560262142083443769480) (lf 16980517101) (lf 95667175669776)) (node (lf 58827026554891) (lf 63227757764691) (lf 13872528070710125068344) (lf 117659421818926))) (node (node (node (lf 13758472331) (lf 16241279077) (lf 13758472331) (lf 13758472331)) (lf 30239992635415) (lf 1558296054712647706) (lf 3309875)) (node (lf 5838921751) (lf 4362575929) (lf 66528037642343) (lf 3506535)) (node (lf 237593) (lf 7315497035) (lf 132506990739664) (lf 10200834072)) (node (lf 1450155) (lf 5973385299) (lf 14020102025498824900668) (lf 12214640694)))) (node (node (node (node (lf 1543626759) (lf 737344) (lf 1543626759) (lf 1543626759)) (lf 96768768688294) (lf 47834326425623) (lf 8657838145)) (node (lf 114908697059469) (lf 66524816023607) (lf 139103053652125) (lf 3195205)) (node (lf 119309428007049) (lf 6912925767) (lf 58830516477995) (lf 3391859)) (node (lf 811043) (lf 183623811153934) (lf 1099011914909499570) (lf 10469531676))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 131953275027600) (lf 66526426882121) (lf 3408159)) (node (lf 5570256915) (lf 32439015923739) (lf 63229100089443) (lf 3162451)) (node (lf 50031738707987) (lf 7047094345) (lf 68726792478797) (lf 3473789)) (node (lf 126456052433063) (lf 132505178579089) (lf 139104933028053) (lf 737315))) (node (node (node (lf 10403045515) (lf 16643981402) (lf 10403045515) (lf 10403045515)) (lf 133053122240658) (lf 136904298930389) (lf 3244331)) (node (lf 117108525703317) (lf 68723570860085) (lf 1612345848116297798) (lf 3342685)) (node (lf 121508719730837) (lf 7181393995) (lf 1974385) (lf 9664225296)) (node (lf 10994736881380117200906) (lf 63227757748243) (lf 136905641107641) (lf 126455514972206))) (node (node (node (lf 13758603405) (lf 131956831289446) (lf 13758603405) (lf 13758603405)) (lf 1396146124410372118) (lf 53332555817045) (lf 3473719)) (node (lf 100615582834823) (lf 8657575993) (lf 66527500754985) (lf 3342697)) (node (lf 204817) (lf 100344827939109294114947084) (lf 1990771) (lf 10201071640)) (node (lf 1548465) (lf 7852466261) (lf 139104664527037) (lf 133053121708086)))) (node (node (node (node (lf 4764917767) (lf 15704342592) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 1540278906820018198) (lf 3227907)) (node (lf 114910844559497) (lf 66524816023605) (lf 1135030266232406172) (lf 3293511)) (node (lf 7969822186296669536392) (lf 127008023060679) (lf 1630361895557480490) (lf 3178869)) (node (lf 56628003282983) (lf 6510223437) (lf 66528306159701) (lf 10469810204))) (node (node (node (lf 109961364447366) (lf 126458199326806) (lf 109961364447366) (lf 109961364447366)) (lf 63225878454323) (lf 66526963769417) (lf 3522847)) (node (lf 12013707411) (lf 1414162721943142426) (lf 133606435250403) (lf 3424599)) (node (lf 102814874558603) (lf 15638012103) (lf 13429788193594314358860) (lf 3408255)) (node (lf 3825541159) (lf 132506252353681) (lf 138555110105300) (lf 16107044899))) (node (node (node (lf 13624369291) (lf 128657893703776) (lf 13624369291) (lf 13624369291)) (lf 7852171315) (lf 123709622395033) (lf 3408175)) (node (lf 3691192343) (lf 68723570810909) (lf 128108608643239) (lf 3514795)) (node (lf 990895282651873420) (lf 99740291233316286277107722) (lf 13577380161132188991568) (lf 9664503824)) (node (lf 12550758539) (lf 133605092925651) (lf 136905573990584) (lf 136351119769646))) (node (node (node (lf 3154239499) (lf 131957099724906) (lf 3154239499) (lf 3154239499)) (lf 100617327796375) (lf 68725718605909) (lf 3391803)) (node (lf 118209782145159) (lf 680003) (lf 108807751488355205353373736) (lf 3457387)) (node (lf 794641) (lf 13758980237) (lf 63228563054643) (lf 10201374744)) (node (lf 1941693) (lf 16443416787) (lf 139104597278908) (lf 117660227125306)))) (node (node (node (node (lf 11208302727) (lf 16912449600) (lf 11208302727) (lf 11208302727)) (lf 62125695688721) (lf 14430134471) (lf 3449251)) (node (lf 936845489248256140) (lf 136901614297241) (lf 1843297) (lf 3490125)) (node (lf 3959660571) (lf 117661167575174) (lf 129758144512202) (lf 3375481)) (node (lf 56628003266567) (lf 5436416017) (lf 68727597867093) (lf 133051376877596))) (node (node (node (lf 5033287691) (lf 136353804124246) (lf 5033287691) (lf 5033287691)) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3227941)) (node (lf 14161207443) (lf 103366643826858) (lf 827491) (lf 3359067)) (node (lf 102264984453258) (lf 14027399305) (lf 139104127639757) (lf 3539327)) (node (lf 7046897705) (lf 1080987069898653840) (lf 66528305946681) (lf 100067235512366))) (node (node (node (lf 86321394720907) (lf 138553498501216) (lf 86321394720907) (lf 86321394720907)) (lf 1499191) (lf 9150593986187708924056) (lf 3522863)) (node (lf 3691175955) (lf 139100906021021) (lf 127558852821158) (lf 3359079)) (node (lf 221199) (lf 15705137290) (lf 132507057856721) (lf 133050571571216)) (node (lf 129205167055019) (lf 117661972979858) (lf 68727329366109) (lf 12214362166))) (node (node (node (lf 385039) (lf 133057014022256) (lf 385039) (lf 385039)) (lf 101167352037526) (lf 105180088500219139439820828) (lf 3522875)) (node (lf 3825410071) (lf 1679561) (lf 136905372803273) (lf 3309933)) (node (lf 4362313745) (lf 15906611405) (lf 1666395090623021106) (lf 133051108442136)) (node (lf 26941189316623) (lf 14564368533) (lf 8658067569) (lf 126456320278586))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x222e10f82230f85 0x222c3a3821d0e99 0x22361d0838c9117 0x1572447c33b0609) (w 0x1cd436f48919116 0x224e39186588dbf 0x225642a84e710b9 0xb0244bc7350d0d)) (q (w 0x189434448998176 0x226e08e82c08d13 0x1372390c7230e41 0x112c182489d896e) (w 0x228639a8654913f 0x17ea451c4e70b85 0x229e31188a58e7a 0x1ccc2fd48a98c6a))) (q (q (w 0x22ae38f86278c4e 0x1cca456c29b0b8d 0x22be2fd86d30e6a 0x190a33ac7350ce9) (w 0xbf40c886930da2 0x22ce45585c69163 0x228a45ac6210dc9 0x225c32a48b79156)) (q (w 0x225e1b8888e8cab 0x1ccc45cc7350e09 0xc1245dc5fb0aba 0x189431b48bd870a) (w 0x1a4438e86fc917f 0x85229ac2fd0a6a 0x69413f48c183be 0x47416148c381de)))) (q (q (q (w 0x231e12382be918b 0x23262fd86250e7d 0x232e32d870b0c65 0x170a466c0d504f5) (w 0x1ce42fd48cf9156 0x234e371861f11a3 0x80a448c4e71121 0x5d43aa48d5838a)) (q (w 0x6a427048d782f2 0x236e125800a91b3 0x90431d87250cc5 0xa3c13442418322) (w 0x237616682f08cc7 0x17f42d082cf0bcd 0x238600f803691bf 0x238e01583170361))) (q (q (w 0x14ac42582290ad1 0x14c29148e58a52 0x8a429e88e78422 0xb1c44d48e983aa) (w 0x7a40f685f491d7 0x23be29c856691db 0xbf4366871d0d21 0x11342ec48f188fe)) (q (w 0x23d622c85d891e7 0x1fd247bc5a90b19 0x1b5247cc81f05be 0x1c2c35348fb8dae) (w 0x23fe36b86a891fb 0x187c33649018cba 0x4d409b800a8c3f 0x241639a86be9207))))) (q (q (q (q (w 0x19da483c6230cf9 0x241c36349098e5a 0x1fec16f885e920f 0x2436301885e9217) (w 0x19ca487c9050e51 0x120c18248c99192 0x110444f4911890e 0x244e0d3820e913f)) (q (w 0x4ea48ac6210cb5 0x19a209dc13d0012 0x8c4159413d8e6a 0x245e39186b68cd3) (w 0x187c31849198c62 0x246e05d80fa8c63 0x17ec32d870b0e75 0x197a48ec2050cb7))) (q (q (w 0x245c352465f8c4a 0x24860e98210923f 0x20343f0828f107d 0x24960d382809247) (w 0x18d2493c72d0e55 0xa3c42e46238c46 0x9ea494c7e51022 0x1a3417e492b853e)) (q (w 0x64430e8644925b 0x191602782148c3b 0x1164497c5a90bad 0xb0402a82be9263) (w 0x24d60ef820e9267 0x19aa49bc1df0a45 0x16a42c549399212 0x24f625b85209277)))) (q (q (q (w 0x1b0249fc7350d41 0x250e35a89418e5a 0x251630185fd1039 0x20724a3c5a90ba5) (w 0x20da4a4c6050c1a 0x21724a5c83b09f2 0x21724a6c6010bfa 0x20724a7c6050c16)) (q (w 0x21724a8c8110c0e 0x25464a8860f0c12 0x1f0a4a9c8b50d71 0x224c33649558c12) (w 0x34a449c2050cdb 0x1a920a7c403029e 0x69c27046a58e46 0x25660d3821492af))) (q (q (w 0x256e43883cb108d 0x257616682cb0f45 0x257e40e84e71031 0x258640783cb1035) (w 0x258e3c382d50fb1 0xb0a4b2c4e709a5 0x215a322c1dd0c8a 0xcf42824967895e)) (q (w 0x1cf24b4c56b0ad2 0x181c440473d8dae 0x9ea4a7c94f10b2 0x15b24b5c0eb048a) (w 0x1c224b6c33b0682 0x148c25e496f8c42 0x11ec421497180ae 0x148a4b9c79510be)))))) (q (q (q (q (q (w 0x1bc24bac1e903ee 0x1c8c38846f18e6a 0x15a24bcc67912ef 0x1cb4335497b8a52) (w 0x8c415f497d8e1e 0x1c7c2e4497f8382 0x260e33682069303 0x18ec4c2c7250c21)) (q (w 0x1c3a4c3c1910006 0x1cb437049898e5a 0xa3c40b46e18e1e 0x184c30880028e1f) (w 0x184e49387068c23 0x195a383c5950af9 0x263633b898b8e5a 0x263e146828f0f01))) (q (q (w 0x26463df828f0f85 0x19fa4c9c19d040d 0x16542f446258c4a 0x2656256851e8cff) (w 0x19ba4cbc19d09a9 0x15c29346218c42 0x14c293499980aa 0x139c4c0499b80a2)) (q (w 0x267629c85209303 0x1a824cfc5930af5 0x24e413448b99172 0x268e29c85f29343) (w 0x1bda49cc9390561 0x19ee33d89a58e16 0x269e0f481ef0421 0xaca310c6210dc9)))) (q (q (q (w 0x71428a46e58476 0x145433d82b49353 0x1cb4379467b838a 0x17d24d6c66b1357) (w 0x26c629489af8b26 0x1c4638887230de9 0x1bca4d9c6250561 0x67413446f39316)) (q (w 0x26d629485669317 0x1abe34687250d5d 0x1d724dbc4e5099d 0x8744dcc7d30436) (w 0x222c4dc49bb83fa 0x26f629585ea9373 0x207a4dfc2951039 0x14ac2ad49c18bf2))) (q (q (w 0x271639186e29387 0x20724e3c3fb0609 0x27262c985950ba6 0xc124e5c5050acd) (w 0x8024e6c43d0886 0x1154182466d8cda 0x27462918816939f 0x174a4e9c3f50609)) (q (w 0x10cc2e349d58b6a 0x2766257881693af 0x1886269862104d9 0x14524edc5030ba5) (w 0x6c414049dd934a 0xc4c2868c93bf 0x8e44c3498585fa 0xec418249e18466))))) (q (q (q (q (w 0x2796123828093c7 0x207a4f3c2470589 0xc7a4f4c6010c1e 0xc0c24b49eb866a) (w 0x7641624495892a 0x10042c44497848e 0x3d407b800a93db 0x27c6123859093df)) (q (w 0x1cda4f9c5951165 0x17ec23289f59282 0x27e6300847313ef 0x27ee1a583511309) (w 0x27f619e833309c1 0x17ca4ffc4b70b11 0xabc2bf4a0183ee 0x164c2e14a038a2e))) (q (q (w 0x281e2958510940b 0x2612504c4f90ad9 0x682505c3cd078a 0x13ae26a84cf09d6) (w 0x1c2c506c73b0bf5 0x192c46984ea941f 0x39400186190da2 0x105c0708351061e)) (q (w 0xe4400884e91416 0x1b8c35384d5099e 0x1cec391870b0d6e 0xd2c1a8830f0e72) (w 0x115c22883048023 0x85c272856c89d7 0x273e22789ce9423 0x11a24f1c3ab13c5)))) (q (q (q (w 0x159a509c34f0242 0x1b1a50ac56d03e6 0x1c2c36248a7914e 0x2a37bc6f7142f) (w 0x286e0d48a1983a6 0x28c04f801b006d 0x287e2398468943b 0x1c4a510c7370bf5)) (q (w 0x288e36385790dae 0x162a455c8ab0b91 0x15042db4a25848e 0x6b413885d9144f) (w 0xf7c26f85890b22 0xc7c4f58301066e 0x141a514c4b70a42 0x28b62d58a2b8a7a))) (q (q (w 0xfcc13885d71455 0xc1451685890b16 0x1c2450b846a9457 0xe843e08557025a) (w 0xf7c24d87cb092e 0x162224bc7c90786 0x1f5c3028497144e 0xc0427d84fd0fa6)) (q (w 0x138c27281ad1456 0x125e29484b709ba 0x287c09081530f0d 0x179439487350d7e) (w 0x1f5c3ec860708e6 0x16ac2d684050802 0x16243e583050b26 0x28a420f849b062e))))))) (q (q (q (q (q (q (w 0x15c29487c9092e 0x14841a48359009a 0x125e00484b70a4e 0x125c2c881e30499) (w 0x163250bc009096e 0x23241354a278462 0x28ae0bc87c29453 0x76c02d4a2f8f96)) (q (w 0x100c25580910126 0x1a9a518c451022a 0x28d61c98a33941e 0x28de24d81730f95) (w 0x171c1358593144d 0x1cd436b871f0ce2 0x10cc20a86b30d76 0x35c51b87c7061e))) (q (q (w 0x1da414a8a170f9e 0xb043e04a278f7e 0x28e624d8a2e946f 0x28c251dc1770e8d) (w 0x5d43e14a318546 0x28c65188a3d8e8e 0x1e1a51fc63104d5 0x44c06787c302d6)) (q (w 0x290e29c87d89483 0x3ec2288a311481 0x289c2dc8009093a 0x14f44ed4a279472) (w 0x1754141826a9463 0x19c437384cf09ca 0x19c620a86bb0dae 0x1da2520c2310f7e)))) (q (q (q (w 0xc3c520845301ba 0x28c4213843f0f8e 0x16ac2c4858d095a 0x1f4a520c7cf0f7e) (w 0x18142fe8a439486 0x29043eb8a27148b 0x18045214a27942e 0x10fc5184a418c16)) (q (w 0xe842ab4a438b56 0x1da406e8670948f 0x8c4518842708a6 0x1efc3e785ab0b1a) (w 0x292624f849c8ce3 0x27ec1c6836908d1 0x10bc1e68a4b9416 0x59420a841700fa))) (q (q (w 0x1aa435d86c7149b 0x39c45286d70c6a 0xc3c33887d70f92 0x1e943e28a390f8e) (w 0x1efc01c83e50f9a 0x15429384ad023a 0x293e50b87cf144e 0x290c3e3830f0ce1)) (q (w 0x12b45278a450fae 0x1f3c51380550a4e 0x27fc5214671942e 0x78c4f34a178b56) (w 0x3cc2208424944f 0x19c419081730ed2 0x125a521c49b0f96 0x290e5218a4f83b6))))) (q (q (q (q (w 0x16ac51889cf0939 0x29465278a430606 0x12d44fd84ed099d 0x294e30c86d10db6) (w 0x295636d84b5099d 0x5840018a530725 0x294e18780e501c2 0x1adc37186a7149a)) (q (w 0x1c8c38586370d82 0x1ce439d868b0e5a 0x17ec096873f0e6e 0xc3c52887d70f92) (w 0x1e943e28a270f82 0xf94284856f0f9a 0x1f3c52187c70072 0x1da2526c671149e))) (q (q (w 0x114c3e58a5182e6 0xc0c2d58a31139e 0xafa52cca4f14af 0x29761238a5b92ea) (w 0x1cc25583b70e8d 0x10540b287d3084e 0x1b8c2678a5309ce 0x18d435486bb0e46)) (q (w 0x17ec24286d70e72 0x29743e4813b114a 0x29643eb8a490f96 0x15429384ad061e) (w 0x290c3e38a4d023a 0x15bc3e687a50f8a 0x1f3c01c83e50a12 0x1f2a01cc671149e)))) (q (q (q (w 0x16ac51889cf1482 0xe4338ca450fae 0x288201cc303149e 0x290e3958a418e5a) (w 0x5643c34a498bce 0x179c23d82c7149b 0x1cd43948a4f8bca 0x1f6452285fb0e66)) (q (w 0x16b420284010fae 0x1f242c485930b56 0xe402680570a32 0x1cf435d40398a52) (w 0x1cf620a85198bf6 0x1da406e8a53861e 0x28c43e7842708a6 0x285c2c487c7096e))) (q (q (w 0x146c1624a178b56 0x109252cc8db0b22 0x1f2c528844101da 0xe4005849b0642) (w 0x1f42178a4a94bb 0x59420a841700f2 0x18dc36086b70d4e 0x1a2c39687230e16)) (q (w 0x1cfc39b87390e76 0x1f242fd80e7025a 0x1f1452c87c1061e 0x2941f287cd0f4a) (w 0x1f1c3e787d70016 0x179423c8a0a8c6f 0x1ca403c807d085e 0x1cd40b28415082e)))))) (q (q (q (q (q (w 0x1b5c39986350d76 0x1f2407388a50bf6 0x164c2d687d9061e 0x18dc08e80c10b1a) (w 0x1f143e78a5d0f8e 0x2c29487cd0f4a 0x18d650b87d70072 0x19c231bc1ed0a4d)) (q (w 0xc8421246718606 0x10524f7c9ef142f 0x1da436b84330d76 0x31c06a80eb114a) (w 0x277a525c00b0492 0x1f1c1878a4b0176 0x16ac20287d713de 0x1efc124858d07fa))) (q (q (w 0x12dc3e786710c6a 0xd7401c800b0c6e 0x1e1a01cc3030072 0x11d43ec863585be) (w 0x290c2f249ef88e6 0x1cda52cc4731497 0x296a395c72b0e5a 0x29764f882470a36)) (q (w 0x1f4a34ac69505f9 0x297e26784e70a7a 0x7e42f382d11499 0x101420087d912ea) (w 0x293629485930b5a 0x29342c484ad14bd 0x1cd439187290dc6 0x4fc2fd87330e72)))) (q (q (q (w 0x1c0028a5d0f82 0xbc0fc809a949b 0xe5403880730e8e 0x1da44fd838d0726) (w 0x105c2178433079a 0x1b5c35486bb082a 0x29343df80e7114a 0x28e43e3830f0f92)) (q (w 0x1e943e28a570fae 0xe400683e50f9a 0xc0c1ae46a98f9e 0x1aa601c80050d52) (w 0x28b426e802b09bd 0x1aa2516c4b70b12 0xe601c8a2d0ce2 0x133a338c4ad0a4d))) (q (q (w 0x1f4c27386a991a6 0x29362af85d2945b 0x155c384ca0f0e11 0x1aee36b86ba941f) (w 0x59252bc0e70e79 0x297e0728a5d80fa 0x1cae2fd872b0bd5 0x28b43e74a61859a)) (q (w 0xadc312873e945b 0x22dc3e94a638bf6 0x19ce345867294cb 0x1a2e06e82951451) (w 0x128a516c30f1459 0xb4415948af915e 0x29a6073826a94cf 0x9ba535c2bf0f81))))) (q (q (q (q (w 0x273c3e54a6d8ce6 0x29be3e989db0c16 0x9e413d80270361 0x29ce21384aa94e3) (w 0x4b45314a7594ae 0x29e62a1830494ef 0xb3453540398072 0xfdc4ed4a6b858e)) (q (w 0x104253dc305139e 0x1c943464a7d8a32 0x133a346c2fd0db2 0x2a062568a7f89ce) (w 0x109c4ed858b0fae 0x1b8c52784110b26 0x1cd439187290d6e 0x2e42fd87330e72))) (q (q (w 0xf7c3ec80c3018a 0xc0c29f837f0706 0x1f4c01c83c30a52 0x126c3e3830f0f92) (w 0x293e3e78a2b0f96 0x155c541c3950955 0x1a84541838c950b 0x27ec54287050e6a)) (q (w 0x105c21780e501c2 0x1f5c27385190822 0x29ec1f283f307ea 0x1e943e28a4f060a) (w 0xe41e185290f9a 0x1f1c18787c90fa6 0x1f3c51587cb0936 0x1f6429f8a7a949f)))) (q (q (q (w 0x293c52285ff0fae 0xe43e98a2b0f96 0xe4c0b1846a948b 0x105c07280e113f6) (w 0x1c2c36086b70d4e 0x1ce439d872d0e46 0x10bc2fd8a4f8e6e 0xc3c51887d714fa)) (q (w 0xf0c3e687a50f8a 0x1f241fb83f307ca 0x14ec18283d70f8e 0x28c63e78039148a) (w 0x28c453dc6030f85 0x28c652285390fb2 0xa02522c3490a4d 0x29e253ec4e30052))) (q (q (w 0x28042fb4a7987ee 0x1a4634882fc950b 0x12dc0628a790b15 0xd74002849694f3) (w 0xf7c18181ed0a4e 0x28ac3e5849b14f2 0xe601c8a31096e 0x125e2ab86130bc9)) (q (w 0x28c626f802b063d 0x2a1e2728a7989ba 0x19da544c50709b9 0x290615a86779482) (w 0x141c53c4a8b825a 0x2a3e27c85d2951b 0xada548c5a90be5 0xa7c13f4a93825a)))))))) (q (q (q (q (q (q (q (w 0x1f2c4888a90952b 0x2a5e2ff860b0fb2 0x258e2f489630f85 0x186427486d114a9) (w 0xf3400780031416 0xe44208841506a2 0x1b9c35086b3111a 0x1b5436986d70e6a)) (q (w 0x1a861d0830f0946 0x1f2a359c0730e8d 0x121c21387c90d42 0x16a454889db08da) (w 0x164c2f246a18fb2 0x133c213855113b6 0x1ccc39a872914ae 0x17ec39c87230dc6))) (q (q (w 0x295625684ce8dab 0xd244fd851f0662 0x2a661c8838d00fa 0x12d436a846d14e9) (w 0xbf434986d10db6 0xf1454c8395073a 0x1b8c3538417079a 0x1cec391870b0d6e)) (q (w 0x39c52b85fb0e72 0x1da236ac30f0a12 0x2a6620a8a7581b2 0x11a254dc42708b2) (w 0xd243e08a9d825a 0xe3254fc51f13e2 0x12b426785510022 0x1e943e285e5153e)))) (q (q (q (w 0x1ca43df830f0f9a 0x1cb436087330e6a 0x1ce439186e30e6e 0x2a7e39d870b0d4e) (w 0xe341a489950021 0x164c54f846d1506 0x1adc3538a9b13b6 0x1ce439d87230e16)) (q (w 0xc3c24e86d50bf6 0x15bc3e687a50f8a 0x28e43e3830506c2 0x1f3c01c87d3152e) (w 0x28e43e386a10f92 0x1f343d287c5152e 0x1f3c01c85090ade 0x463e9830506c2))) (q (q (w 0x1da2350c69305f9 0x12b42c446a78536 0x228c26785930dab 0x1cd4391871f0dc6) (w 0x139c30287330e72 0x1cce2db85888e17 0x17ea39dc30f0d51 0x1aa2385c6050e16)) (q (w 0x1a4c36886db096a 0x1c2c217842905fa 0x1f343d287c5061e 0x18141b085090ade) (w 0x1f3c3e987d709ce 0xc140088a390f8e 0x1a4e1d7856a8023 0x133c26a81b909ed))))) (q (q (q (q (w 0x1aa61d589ca8373 0x2a442fa837312e9 0x79c290470b8b52 0x1b8c4cac4cf095a) (w 0x180c2fd87390e46 0x15ac18784e50f86 0x126c1d587c70ace 0xe438587d9145e)) (q (w 0x1c2e00883050f9e 0x4b409086350f81 0xebc51d87ca8c6b 0xe438589cb13c6) (w 0xbf2008c011060a 0x1b5c36346af8d5e 0x174c272873a8d8f 0xc0c51587cb139e))) (q (q (w 0x442d58589095a 0x1c2e3e78a390f8e 0x1cee3e5860f0f85 0x29ec3ec8a910906) (w 0x1c2e00880390e16 0x101a51dca650f9d 0x19dc1594a65819e 0x2a6e02c835c8cef)) (q (w 0x1f4a54fc5210a3e 0x1b8a550c7cf14fe 0x120c2f946a58d4a 0x1f2c552c5ad1547) (w 0x2a9e2fe86070fb2 0x1f3a554c5f30fb1 0x28cc1c84a2d945a 0xe543a380731557)))) (q (q (q (w 0x12b451689cb076e 0x1f3c3eb8a9f061e 0x1f5c55387c7145e 0x1c2c01c80110606) (w 0xc1c06a84248023 0x4651c80108e17 0x27d62fd89f508cd 0xe32553c9110be5)) (q (w 0xc0c54d4aad861e 0x29e42e584aa9537 0xdc42fc87330936 0x162454d830506e6) (w 0x24f425b851f03d2 0x4651780390022 0x119a54dc4f90acd 0x1cdc39686c10242))) (q (q (w 0x1ca44b146c18bf6 0x1afe23386bf0e6a 0x1cb613d802704f1 0x1cd654b86050fad) (w 0x2a7a39bc05706b9 0x258e00880390b0e 0x1b8c2088331099d 0x293c39c87230d6e)) (q (w 0x162c256830f0bf6 0xc141f283f712c6 0xf0c3e687a50f8a 0x1f243e787c70022) (w 0x1b8e05b80d28d6f 0x228a0e6c18b0399 0x13142d247238c0a 0xc5617983148b4b)))))) (q (q (q (q (q (w 0x73a1abc2f506ad 0x130427a41cf8316 0x13de26084f689eb 0x168a2d3c4c50b4d) (w 0x63412145a3898a 0x8fe0c6823e8487 0x14da0d0c1890341 0x130c29945378986)) (q (w 0xf4e17b83d28a67 0x72a1eac2f707a9 0x6240d141cb8316 0x12ce0c784b28347) (w 0x12d2258c18f0961 0x63412044b5831e 0x1ce617a89fa8483 0xa451c2f71415))) (q (q (w 0x186c00146198c32 0x185630a80028c37 0x642001c6170005 0x18f40c846178c76) (w 0x18f631f81908c77 0x64231fc6410321 0x1a3c17e41918c86 0xdbe34f836e85fb)) (q (w 0xdba2fdc73f0bf5 0x1c9436c436f8dae 0x190e39286468c83 0x18ea30ac7270c29) (w 0x1c9c17e463b8e4e 0x191e38e86ea85fb 0x18f2001c71d0005 0x1c74348463d8e3a)))) (q (q (q (w 0x18fe381863e8d1f 0x1a6a348c6d10d2d 0x1b4430c46978da2 0x1a6e36886a08c33) (w 0x193231cc6850c71 0x1a14329464d8d0a 0x186e342861a8ca7 0x12c2259c2f90965)) (q (w 0xbe425a44b185f2 0x12ce25f84b2896b 0x12d2258c4bf0961 0x180c46e44b5897e) (w 0x1a7e30288908d0b 0x133a350c05512e1 0x29ec35b46d192a6 0xfdc55387d907ae))) (q (q (w 0x1ade01c8011060a 0x174c3eb86a91541 0x1044267842709ca 0x12b44688917138a) (w 0x1adc1e180390b16 0x1a6a354c7cf0022 0x104436bc42f0852 0x1bae53d87d88db3)) (q (w 0xe4a13ec27d0f7d 0x1c0e235841702c6 0x28344a0891711fa 0xd2438eca2111a2) (w 0xe435485810a3e 0xf7c06287c90786 0xc3c00886b70606 0x1aa63e7849b0f8e))))) (q (q (q (q (w 0x105c35c88b51329 0x6c414087bf01ce 0xeac2b5856709ca 0xc3c35487350fa6) (w 0xf7c00380bf018a 0xf0c01c849b0f8e 0x1adc18187cf0022 0x2c18d83de8d53)) (q (w 0x25543eb46b7818a 0x16dc0f485f88e4b 0x138c0d6827b0b9a 0x2fc062831f0b16) (w 0xc0c1b983df000e 0x16424d8a7906ba 0x1aa425b893d0a3e 0x2ab201cc0390022))) (q (q (w 0x283447e86a9869e 0x1cfe4a086a28e4f 0x932448c12314cd 0x7c0d848dd84e6) (w 0x258e06b8a2892a7 0xd3c2354971852a 0x15aa4fdc12d132b 0x3142c54a0b86fe)) (q (w 0x13bc4584a4f87be 0x2fc4ef44ed89da 0x7a41604a67800e 0x2a860618a97858a) (w 0x119a557c6270d0d 0x1ca44a085e911d6 0x156a475c6271442 0xab428a4ab18e12)))) (q (q (q (w 0x2ad62d486ea9567 0x9fa55bc6190ccd 0x47c1594ab98326 0x2af618784109577) (w 0x2afe28c80d90825 0x109c22c8ac18ed2 0xeac39a87d29587 0x247c1c9473586f6)) (q (w 0x1f4c2a289ca923f 0x27b61fa89ec958b 0x2b1e2c583f70b21 0x162435483fd1505) (w 0x1c7450683c311fa 0x2b26187834f13da 0x11b42448a130f0d 0x2a841ef4acb8f92))) (q (q (w 0x1f5c54a8768959b 0x1efc06a80d90326 0x295c20a84d30b86 0x1f4451832d065e) (w 0x1aa41c9859300f2 0x23f445a86bb0b12 0x283445283c30e3e 0xc141b0871d0c4e)) (q (w 0x12e43d287cd1592 0x126c3e3830f069e 0xe43e887c90f9e 0x1f642fe87d69593) (w 0x2a8a567c5ad0b56 0x1f0c30187d90a8e 0x2b3c4aa87d714de 0x1cca537cac9060a))))))) (q (q (q (q (q (q (w 0xc0c2dc8605158a 0x2b1455a87d6958b 0x1cd401c84b90b12 0x11aa55acac914de) (w 0x39c09684171286 0x299c55087bf0f82 0x2ad41e183df018a 0xd3c1878a6f0606)) (q (w 0x1f3c24d87c70f92 0x284a533c0390fa2 0x72a537c8a50d8e 0x2694506412f825e) (w 0x1f443e98a071543 0x19440978610956b 0xc241b6869b125a 0x1194235803d0622))) (q (q (w 0xe3c1c685110a2e 0x229447e89a50d8e 0x1e943e287cd141a 0x7dc2fb403d869e) (w 0x12c0a9412f9546 0x2b26445855a958b 0x12b41c683071511 0x2b464528ab511fe)) (q (w 0x2612569c5ab151d 0x281a56ac3110612 0x1e1c2568a130dee 0xd3c236848513da) (w 0x174c2728a0e95af 0x1f4c2958ad10b56 0x1f4c56b8a830fa2 0x1f241a7830514ce)))) (q (q (q (w 0x1e1a568c0390fa2 0x29be236848514de 0xedc359c6b3071d 0x11ec5094ad7872a) (w 0x23fc56b84aa95b3 0xc145688a6f114a 0xe43e887c9069e 0x1b561e186d494df)) (q (w 0x25044d5846b0a22 0x2a8c31a85291442 0x1f6448885ad0bee 0x1f241a7830514de) (w 0x11a2537c0390fa2 0x4b415987d90bc6 0x91c29487c11546 0x25044d587bf0a22))) (q (q (w 0x8c4510868b1212 0x16343b487d7095a 0x11444e783fd0b12 0x1f241a78a6f07e6) (w 0x1f44182849b0f8e 0x229c565468b8072 0x2a1e2568a8694df 0x26ac3828a070aae)) (q (w 0x2a8e29586a3127e 0x1cc3a383ad0955 0x29bc5418aa3071e 0xd3c24d868b14ce) (w 0x1f42551c0390fa2 0x1f4c1d584ab14de 0x29be01c868b1546 0x1b72551c5b70b19))))) (q (q (q (q (w 0x28cc1c74acb8c36 0x184e30985e695a3 0x11643b481710f85 0x2b761e1858c95b7) (w 0xc1c272819309c1 0x39c52b85c904da 0x228a4c8c7bf1322 0x2b345514adf8612)) (q (w 0xf0c5514acd848e 0xb34159846b0462 0x264456687c1025a 0x24244a0871f0c3e) (w 0x1f5c510862711a2 0x26463e187c70bb6 0x1164566c1710ed1 0x126c1a787c31322))) (q (q (w 0xc0c5338a6f084e 0x264601c87d10d16 0x1ace1ca83ad0d65 0xa5c27883e91161) (w 0x170c234846b0532 0x17e42c986351166 0x1e943e287cd154e 0x1f5c1a7848706c2)) (q (w 0x189c38f8a211282 0x1f4434589910fb2 0x2a32537c7c30072 0x29bc2948511095a) (w 0x26ac1a78a67084e 0xe43e8849b1442 0x1acc24384ab0fa6 0x26443ec88a511fe)))) (q (q (q (w 0x1a2c01c87d1069e 0x2a360f7856a94df 0x29bc2a28ae18bf2 0x121c45288ff0d66) (w 0x26443ec87d1069e 0x12aa01cc0390d16 0xe4548837b15b6 0x26443ec868b090e)) (q (w 0x1f4c295872a8073 0x229c234468b8fa2 0x264626b82788d67 0x2ac2537c4f91429) (w 0xe43e44ab18a56 0x1f4c56987d68073 0x120c3ec85ff0bfa 0x113c5694adb87f6))) (q (q (w 0x17f43e987d715a7 0x2b6c0974ae38bfe 0xc1457187d9159e 0x1f0a567ca670072) (w 0x2b8e01c8adb8c1a 0x13e42b385450dd5 0x25543eb8ae30fa6 0xe4567873514ce)) (q (w 0x1cd61e887388073 0x17924aaca430bd1 0x250c2094acf8a52 0x12b42948a9e95c7) (w 0x25dc39485790bca 0x2b9623386c3120a 0x126c3e383cb0d81 0x1f24242878708da)))))) (q (q (q (q (q (w 0x1b0601c87d5060a 0x119a573c49b0f8d 0x22462f488910aea 0x22e62ab88b90719) (w 0x23ac4c482310af9 0x4b43e088eb9442 0x1f542ca83cb15ca 0x291445c4ae98072)) (q (w 0x2a7c45cc52903da 0x1f3c25d84e7061e 0xc1c36c4a458fa6 0x12b42588a890db6) (w 0x22944c486bb0af2 0xe5452284c71442 0x165457484790956 0x1b043e287cd0fb2))) (q (q (w 0x1f541e585090fae 0xf2c4fa46d98072 0x1e1c2028154948b 0x47431a81210bee) (w 0x2bae0b587c295d3 0x1a3c21783090821 0x2bac1a584810d9a 0x22944a086bb08d6)) (q (w 0x1f345748a451442 0xf2c1f2849f0f8a 0x1b0418286d90bb6 0x1a3e01c87d50fae) (w 0x2b9a366c5290a3d 0x29ac2f3468f8d1e 0x12b454f852903da 0x1f642be85790462)))) (q (q (q (w 0x29ae54487ce8db3 0xf438e84af060e 0xe543e383cb069e 0xc141f284ab0936) (w 0x12f43e887d50d82 0x1e1a347c68f0072 0x8c0054aeb8242 0x233611888cc95db)) (q (w 0x2afa577c6bb0825 0x11443b48abf884e 0xc1421e87c70796 0x1a3e34780390faa) (w 0xc44578c3090e71 0x1bb634d86ec95e7 0x1b0425583b71479 0x2a1c2e1468f8d1e))) (q (q (w 0xf2c55f4a3d8af2 0x1da401c87d50f8e 0xc14347843d08a2 0x14cc34d86fe887b) (w 0x1bfe56584b08d1f 0x29aa543c0ef0225 0x1f22535c307061e 0x23fc56b443d887a)) (q (w 0x12b45354abf914a 0x2b5e29888b09597 0x105a57ac9270bcd 0x119c34a815d0612) (w 0x88429885df0c3a 0x174c272855d0aae 0x1b1c36c85930b3a 0x1c14394891712ee))))) (q (q (q (q (w 0x1f4c31388d1114a 0xf2c3d287c50f9a 0x5d43a34af78bb6 0xf943e18af7076e) (w 0x1f1c3e484ab072a 0x1b0401c87d50936 0x2bde182843d089e 0x1f4c2728529141d)) (q (w 0x16bc4d185d30be6 0x12ac1ca8af70fb2 0xc1421e844f0d82 0x2bde29585569347) (w 0x137457484e50fb2 0x1f4c18387cf08d6 0x1c7425787050d8e 0xf431388a5157e))) (q (q (w 0x268c3e884bd069e 0xe543e387c90796 0xe43ea84ab0936 0x10f422786c107ca) (w 0x16bc542403d860a 0x1b0627c8a78887b 0x22424d1c53d0ad1 0x133a448c47b0246)) (q (w 0x165435f4abf861e 0x24443c387d90242 0xf2c01e846d0912 0x119a35fc0390faa) (w 0x2aa2574c12108f6 0xe42554c5930b2a 0x25dc47f85791596 0x1cc55488d1114a)))) (q (q (q (w 0xeb41bd83ab0e8e 0xf2c35f84ab072a 0x1f5c01e849b0f8e 0x1afe3e480390faa) (w 0x474554c2310581 0x2be64bb86c29597 0x342511ca2308c9 0x2bee0ad8157016a)) (q (w 0x23444bb87211479 0x13944674a3b9476 0x2bf62ca853b0ace 0x1c841878a3d0f9d) (w 0xd3c468871d12ee 0xf2c51d8afd0fa2 0xf424d84a90f8e 0xe43ea8595084e))) (q (q (w 0xd3c4fb4a3b8fae 0x245c535841093ef 0x14fc2a284bd11a2 0x17ca51ec03d0072) (w 0xf2c51e4a6b8b66 0xe43ea849b0f8e 0x121c01c830314d6 0x1f2451d87d9007a)) (q (w 0x147a35fc6bf084e 0xf5251dca9f06e6 0x27bc2fc43d58d5e 0x4c18a46af88da) (w 0xe841c7888d13df 0x2bf603e8984947b 0x1a6257fc3a1115d 0xf4401d80130c36))))))))) (q (q (q (q (q (q (q (q (w 0x11a4446838f147a 0xc1201dc3a108ca 0x17e451ec48d091e 0x18d609086350f0e) (w 0x57c1c74b0188d2 0x2c161e184649607 0x2c1e28f834908c9 0x2c2600884b70786)) (q (w 0x2992585c1ef0bf1 0x1c02586c5ad07ae 0x48c51b47018c3a 0x280c2354a37823a) (w 0x15740dd85c49407 0x14ac2f241bb89e6 0x14ce37e8532961f 0x2a7a588c31709b9))) (q (q (w 0xcf42b44b1385fe 0x27bc1c64b158ad6 0x2c4c58449ef871e 0x12dc3994b09896e) (w 0x105400783929627 0x12dc28f4b178622 0x172412d85a49633 0x16b41eb858884b7)) (q (w 0x96e12d85c28b4b 0x2c6e1b483650719 0xe3401f800f0c35 0xc1c26e4b1d8722) (w 0x1c5c272825a963f 0x1f3c259864109ba 0x5841c8425b895a 0x2c860f785688e2f)))) (q (q (q (w 0xe441c6803f06ad 0xdb41b2851086af 0x191e32386fc9647 0x42377c61d0ddd) (w 0xe3a008cb130602 0x18dc58c46fd8692 0xcdc26f4b25896e 0x1e44c24b2789c6)) (q (w 0x2c641b98a9e9653 0xd044774b2b896e 0x8c41354b2d8676 0x2cc62c085f4965f) (w 0x78c599c1370585 0x2cc65988a9e966b 0x2b0621384571581 0x1ce418780e5082d))) (q (q (w 0x15f423584b1047a 0x245c4bb89410af2 0x1a6c36d88d11442 0x4b4572847908ee) (w 0x1f3435f82ff064a 0x165428487a50f8a 0x1f1c3e483cb0fb2 0x1f543eb8a2b0f96)) (q (w 0x2b961e589fa847b 0x1f4451089410f92 0x1f043ea87c7047a 0x88414c8684847b) (w 0x12dc29e8a9e966f 0x115c54c4b3985fe 0x12ac3e54a99884e 0x297c4514b3b9456))))) (q (q (q (q (w 0x11a4233834b06a2 0x2a6459d846d14bf 0x288445f89171282 0x1f3c18785fb11a2) (w 0x1e943e6812d1672 0x1f2419287c10f8e 0x8f401c830113c6 0x1cca59cca2b0f96)) (q (w 0x12e42358b3b8786 0x250450a84fb025a 0x2ce43e8834f1442 0xe418087c113c6) (w 0x1f2451587cb047a 0x441a48b049673 0xd2c36b4b05964a 0x1ccc1e1841108ca))) (q (q (w 0xc3c25684b50db6 0x142458287cf145a 0x1f1c3eb87c50f9a 0x8f401c83010ade) (w 0x245c3e48a2b0f96 0x2ce4510894111a2 0x14ac5598468967b 0x2cf43e8868b069e)) (q (w 0x25043e487c10fb2 0x2ce43e98a211356 0xd7400483de8d17 0x12d45168b250022) (w 0x15bc3e387d70a12 0x1b6c59c830105fe 0x1f143e684770d36 0x1f243ec868b08f2)))) (q (q (q (w 0x1f2c11e8039064a 0x237c0c840119456 0x2cdc00887d10a56 0x1f043eb87a50f86) (w 0x288449385fb0d12 0x11dc34d8b390fa6 0x1a2c23c87c50f9a 0xe419287c90fb2)) (q (w 0x4651587cb047a 0x23aa11ec4ad1675 0x39439c468b88da 0x2b0434584aa91bf) (w 0x1f241e586bf0762 0x1f643eb87d50b2a 0x28ac3e580110f8e 0xf0c1238aa28d17))) (q (q (w 0x1f1c52b84110f7e 0x119409388de9567 0x159a46fc467082e 0x133c27285bb159e) (w 0x237c1e18733095a 0x12ac2368ab30852 0x27144a089271532 0xc3c4688a21122e)) (q (w 0x1f5c3d287cd0f9e 0xc0400887c70fb2 0x1a2c01c83b1064a 0x2ace51587cb0f92) (w 0x2acc560c4fb1429 0x1f2c34580390762 0x1a9c4f9468b9456 0x2b22353c42708ae)))))) (q (q (q (q (q (w 0x2b262958ab38766 0x1f3a567c52b0fa1 0x22745674b39913a 0x1a7c44587cf0ab6) (w 0xe541d9833d0666 0x884178469f8072 0x16842cf8ad70532 0x281a567c5eb0bd2)) (q (w 0x26ac1a789f7047a 0x764293423d9442 0x2cd4516835d095a 0x8f611e87d1160a) (w 0x12ac3e883951591 0x16541e586a70db2 0x23444bb87d30fb2 0x28344b78a21124e))) (q (q (w 0x2b32353c7c305fe 0x1f5434f84ab08ae 0x1f1c3ec87d70d4e 0x1a2c3e98a0d12de) (w 0x28ac3e587c90d7e 0xf2c475469f8f86 0x8f43ea46a78b2a 0x126456782c70d4e)) (q (w 0x1f343e1869f08da 0x1f643eb87a50f8a 0x17ec34480110f8e 0x1f4c51089271282) (w 0xc0417f87c90d16 0x28ac3e586bf064a 0xc3c59c87d08023 0x1cc1c78391069e)))) (q (q (q (w 0xecc19e83330e8e 0x764161423d872a 0xe6429885568d17 0x1f2c24d80108d3f) (w 0x164c45940119456 0x2a7c27d84ba8d4f 0x137236cc53911de 0xc3c25587cf0682)) (q (w 0x27dc38e846d060e 0x1b643e884bd069e 0x4435f82ff0762 0x1f2424d87c70796) (w 0x1b663ea8a2b0f96 0x104a3a3c3951565 0x23ae213845714ea 0x29ac25585290e8d))) (q (q (w 0x2bac23347478602 0x23ac3a3846d0916 0x283435d86c712de 0x1afc36c87d3114a) (w 0x126c3e383cb0022 0x1f5451587cb0f92 0x36c32681a08d7f 0x105436e829d052a)) (q (w 0xc3c25a85c909a6 0x22743e78a2d09ce 0x1afc2b787d70a12 0x234439089c5122e) (w 0x91c13c40db8fa6 0x1f3c1888a54852b 0x2c2439c851f09ca 0xf341a4853911de))))) (q (q (q (q (w 0x119c23487d1078a 0x122c3c381211426 0xc943d287cd08da 0xec43e4849b0f8e) (w 0x96c288429d8072 0xf141878529069e 0x23ac54c85670fa2 0x109c19a8341165a)) (q (w 0x25044d5829d0956 0x288448b89c50e42 0x15bc2ed87d711a2 0xec43e4849b0f8e) (w 0x28ac3e586bf0072 0x8f401c429d8022 0x4ac03c8164847b 0x1f44288852d1146))) (q (q (w 0xc4406d825b0e72 0xf141e6840f061e 0xd044758a990ed2 0x1f342138457066a) (w 0x442ed87d70f4a 0x1afc01c83250ade 0x1c8448b87c90f8e 0x188c51089ab11a2)) (q (w 0x126c14e87d3114a 0x297a06dca2b0f96 0x11b424587870242 0x188c11e80db0956) (w 0x2834452894111fa 0x443d287cd1442 0x1f1c35f8039064a 0x28ac3e587c90936)))) (q (q (q (w 0x46c05980d28023 0x70415840db8232 0xa7631b851e84b7 0x18f4326c64f0399) (w 0x1b6637684f48d7f 0x137c26e802b0359 0x1da612882808e8f 0x15a42b3822d0775)) (q (w 0xf3c07084168faf 0x28ae27f830491d7 0x28b6224843f0609 0x29e252ac4fd1621) (w 0xc1252fc4dd066a 0x2bf253ac45b08a6 0x10044ea4a9980f2 0x2b2627c8a8f1567))) (q (q (w 0x223e1fd8379111d 0x2b3618084ff13a9 0x2752575c53b0acd 0x25d42fc4afd89fa) (w 0x6f436c4b058a82 0x68430c864a8db3 0x150416e85f88343 0xb0c060824e8c97)) (q (w 0xcf44ea4b11857e 0x25dc2bc4b358602 0x12bc4db4b3b91a2 0x139426e4b3d861e) (w 0x2d060938738967f 0xa025a1c3490d99 0x13642124b45848a 0x17642eb827f07ee))))))) (q (q (q (q (q (q (w 0x10921fbc29f01e6 0xb842fc4b478786 0x15aa5a5c5411693 0x2a7c290837103ce) (w 0x12aa5a6c5390a3e 0x1b1c5838b4f88da 0x275427c84bb114a 0xf4181853b0756)) (q (w 0xf2c0088a2f159a 0xf2583c7c90faa 0x2c725a8c3010606 0x1a6c18484170152) (w 0x68258ec6db0dba 0x6d400a826706a2 0x105c269838d0152 0x15f458e84b1061e))) (q (q (w 0x15742ab85df0af2 0x1f3423684771506 0x1a7c1e587a50f8a 0x6861bd84aa8153) (w 0xe1c46f45df86fe 0x11943d287cd073a 0x3c1c848df8796 0x2b5c3088309082e)) (q (w 0x15742ab82210c2e 0x167405687c311be 0x12b42bc857f0b36 0x1e943e287cd0a3e) (w 0x11941a484670086 0x2bf401e85df0796 0x27144bb80a90d8e 0x229447f86bb11a2)))) (q (q (q (w 0x275427286270e0a 0x1f6458387d316a2 0x1f242848a2f0022 0xe7439c45df8faa) (w 0x1b342f285570b36 0x105c26980a7002a 0x177c3e784bb061e 0x2a423384650692)) (q (w 0x1aec36389c512ee 0x2344382872911fe 0x1f4c2728627114a 0x1e943e68b0713aa) (w 0x28bc5a880110a12 0x1f243ea83cb0fb2 0x148200aca2f15ce 0x164c2bc81e9095a))) (q (q (w 0x244429f85f90be6 0x12b454f40a9807a 0x164c2bc85410bbf 0x2a417f84fd0ba6) (w 0x4451788d112ee 0x1f243ea83cb002a 0x8c4133827c8153 0x3542c985cd0afa)) (q (w 0xd2429242678326 0x17cc236846511da 0x134c1e5854104ce 0xd24235426789ca) (w 0x1e1c3e085250246 0x17e45a5864b03d2 0x28dc3c3427d8a82 0x11b424585f108ce))))) (q (q (q (q (w 0x164c2be823104fa 0x105c13383cb0ba6 0x1aec36389c512ee 0x12ec18788a511a2) (w 0x1f241e580a90f9e 0x540088a2f0faa 0x125a00aca2f15ce 0x2ad41d0852b0ae2)) (q (w 0x11cc4fb834f0fa6 0x2a63e887d50f92 0xc2c020852f1309 0x133c28b85110626) (w 0x2a427c87cf095e 0x1b1c4e289ab143e 0x234451083c907a2 0x1f143e689f7114a))) (q (q (w 0xd3c3ea80110f4a 0x13943e484730fa2 0x14ac3eb87d28153 0xc0c2c985e50a52) (w 0x1ca44ea85d30602 0x11cc3e880110c4e 0x1f2c3ec80a90f92 0x2d243c340a9802a)) (q (w 0xea133c46d08ea 0x27dc57f83cb0652 0x22342ab852904ce 0x131c27c87d30742) (w 0xd3c00887a50f8a 0x1c1427280a90f96 0x229436388ff0c4e 0x1f543e480150fa2)))) (q (q (q (w 0x7241e8861a8077 0x1abc34a87c11406 0x1f143e6847108de 0x144429485170f4a) (w 0x194409681ca84fb 0x11a41e880410c32 0xc4c185827d13ee 0x1f3c25784cf0a2e)) (q (w 0x27144bb89ab0076 0x22944688a210d8e 0xd3c3ea87a50f8a 0x1f2c3e480150fa2) (w 0x1b6201dc4e50152 0x22342ad85570656 0x14a42a387d30742 0x131c2dc87c50f9a))) (q (q (w 0x11bc238826704fb 0x1efc14f8a5084cf 0x17642c9857b0476 0x14a435787c10ba6) (w 0x99c3e784af0a22 0x1c1447f89771356 0x189c45288d11442 0x543e8834f0faa)) (q (w 0x4405487cb0f92 0x9f458042678076 0x1f1c52a830506c2 0x23fc36383cb0792) (w 0x189c45289f70e0a 0x1f441a784bd0faa 0x99c3e587c9002a 0x4401d85d30b5e)))))) (q (q (q (q (q (w 0xb143e040a98152 0x164c2bd8231055e 0x145c08e81c10ba6 0x1b1c4bb89ab08d2) (w 0x12bc45288d11442 0xec13380a90f9e 0x1f441a787d50022 0x2a0a01dc7c9002a)) (q (w 0x15c42f240a988da 0x1ca42ab80a913ee 0x1f543138ab50e0a 0x14ac01d87c9069e) (w 0x13e400a87d10fa6 0x2d4400889d509ca 0x2b9a133c7d90076 0x13944ea427d861e))) (q (q (w 0x23444e2827d099e 0x1f5413387cf095e 0x2d4400880150fa2 0x18d423542678076) (w 0x1f441a787d50796 0x2b9c13387c9002a 0xf445286c70342 0x13f401d82671222)) (q (w 0x2c7c1c641a18022 0xf2c4fb846d1506 0x6843ea88a511fe 0x1f443e4834f0076) (w 0xec5738015097a 0x6e432385368343 0x1444197836b0aa2 0x27144d5838d099e)))) (q (q (q (w 0x22944688a2111fe 0x6843e784af04fa 0xd3c01d82670bb6 0x16e43e680150fa2) (w 0x563ea87c90022 0x288201dc3c90e69 0xf2c55e41a19312 0x99e4f18aea8373)) (q (w 0x11143e383cb1585 0x1f5400a8011145e 0x14640dc40158f92 0x91c0ec82be84fb) (w 0xdae34684b2855f 0xf260f781f102b5 0x2bda238c2470581 0xc3c59c44978742))) (q (q (w 0x1a404c4525860e 0x18d62a385f48ae3 0x191e18285451521 0x12b4346ca4f0b11) (w 0x126c3e3830f099e 0x13945a888d1138a 0xe4357c4fd0f9e 0x1b360088015145e)) (q (w 0x14ac2568a9f0fa1 0x27142f284cf0a52 0xc3c31388d10e52 0x1f6417f849b0f8e) (w 0xe427e87cf09ca 0x164c0088015145e 0x91c53846cd8d9a 0x1cd625b8a548db3))))) (q (q (q (q (w 0x228c20b816308cd 0xe341c8835100fa 0x1f4451c87c70a4a 0x1b1c2f285310a56) (w 0x229439488ff0d76 0x1e943e687c90c4e 0x174c2c987d9064a 0x28bc01c84550d9a)) (q (w 0x133a0b1c011002a 0x149458487cf0bbe 0x14a429585510fa2 0x1ca436389c50bca) (w 0x1f1c31388a511a2 0x1f6417f87c90936 0x115436685d30b26 0x4400a8a2f0072))) (q (q (w 0x13fc50a416382c6 0x2d440b187d313c6 0x4451780150072 0x1f1c11e84aa82c7) (w 0x1f2445288ff0936 0xe422a816308da 0x58e0088015145e 0x58c2d486af0ba5)) (q (w 0x54517803908aa 0xb4444840118022 0x58e25784ce802b 0xc1211ec4f90361) (w 0x1a40a845258b5e 0x177e116856a8aa3 0xa7c3a346af8a7a 0x10f418246cd8bb2)))) (q (q (q (w 0x1e1e0968164887b 0x18723d2c3010925 0x66426847c18442 0x1c642d1419989de) (w 0xdcc4e344ef8d36 0x9741f784ee8e33 0x1f3614581908f8b 0xf5c3ebc5ab0b11)) (q (w 0x17ac3e285e4911b 0x224625c89ec8f8b 0xb1246fc01f0069 0xdcc4e94a038496) (w 0x28be27c86cc93a7 0x145a326c0030c99 0xd045444a378392 0xf2c2094a3989ba))) (q (q (w 0x29461e58410949f 0x2b3a541c8db0581 0x2ad631386870e52 0xad24c0c6271301) (w 0x223c2e94ac3920e 0x29ec0084ae78be6 0x1bae375801094f7 0x17ca575cadb0021)) (q (w 0x23fc37c4af78a7e 0x159c2e585f295fb 0x1f4c53d87d90a8a 0x12a425289cf15b6) (w 0x4439280110e76 0x29ee0f985f48e77 0x23fc35d86c70e05 0xd3c25784cf0dce)))))))) (q (q (q (q (q (q (q (w 0x1f545a683cb0fa2 0x1f3c53384bb061e 0x1f1c27284f909fe 0x183c3e587c90936) (w 0x2bac3e986eb0f86 0x151c2b347038022 0x1c0c2e985af13c6 0x1bac3e1860f0f96)) (q (w 0x1cec0088aeb0fa6 0x16d2008c0110e4a 0x1c0e2ea86eb87fa 0x2b5a392c3410a0d) (w 0x119a39dc5a10b3e 0x12dc54447cb8246 0x1f4e49485c48f9f 0x80a533c1dd0585))) (q (q (w 0xa6c3f84a898382 0x2bae25b852695b7 0x2b5a580caaf0d09 0x186a583c4f109e6) (w 0x185a584c1250252 0x4ac30c4b1d8432 0x5e43ee4b1f824e 0x122424283049673)) (q (w 0x2d5610c819096a7 0x2d5e01182090359 0x162259fc4ad167d 0x84a5acc3fd07e6) (w 0x77c1614b5b8106 0x2d7e114821096bb 0x2d8610981e70429 0x2d8e2278267139d)))) (q (q (q (w 0x6e6187891f0371 0x149c290837506b9 0x55c05a815a923f 0x7bc0f985f896cb) (w 0x2da62dd85e496cf 0xafa36ac6d5140d 0x5525b5c2c30182 0xad25b6c15303ea)) (q (w 0x2acc2e94b6f858e 0x2dc611d857a9567 0x15e25b9c50313a9 0x25f413646e18dc2) (w 0x17642c982830af2 0x8a44b4497d8ba6 0x2dde1b883ba96eb 0x16425bcc0bd0015))) (q (q (w 0x69c13f4b7b849a 0x2dfe0f6856896fb 0xad25c0c1ad09c5 0x2684159498d931a) (w 0x1bce37985149343 0x17e25c1c34109c1 0x65c4c34b6f96de 0x87c3a54197833e)) (q (w 0x2e1611d857c833f 0x13942c986130ab1 0x802309c5d90bae 0x8ec1344b878cbe) (w 0x195632a82009713 0x2e2e343813d04d1 0x138a2f8c5f10b69 0x22b25c6c023004a))))) (q (q (q (q (w 0xb3c15848ad8866 0x152c2fc4b8f8466 0x71425785129723 0x2e5626c81b09727) (w 0x159a5cbc4af0af5 0xb742fa4b9989fe 0x1624062824d0a82 0x149a5cdc5a90b16)) (q (w 0xe421bac52106ea 0xe942ae4b9d861e 0x2e8632d8206973f 0x4e25d1c0e70825) (w 0x5dc3a64ba582b6 0x2ea646b8811174f 0x1fc1c74bab8146 0x1de40c18814975b))) (q (q (w 0x14f42904baf90aa 0x149c39b82c29763 0x7641ba852103ee 0x162c062824d0e6f) (w 0xc7c5c04bb38b12 0x220a5dac35d000a 0xe841c74bb78c1a 0x291e3058a469773)) (q (w 0x2eee29081f70585 0xb344d9c9b30bf5 0x83c0278aec977b 0xb0c5b58aed8422) (w 0xf825e0c1d1177f 0x10042d943e187ea 0x2f162fc8bc38bea 0xa025e3c22915d9)))) (q (q (q (w 0x16da5e4c1a501de 0x203a5e5c58b158e 0xd40894bcd869e 0x2f4613882a2979f) (w 0x138a5e9cb27063d 0xc3c4064bd5896e 0x12dc26f4bd7902a 0x15045e1864a97b3)) (q (w 0xb745884bc385ba 0x2f761fa83de97b7 0xb0a5efc5410a41 0x1e8a5f0c1d1134e) (w 0x15b25f1c47308ea 0x14e42b44be593c6 0x2fa61a7838c97cf 0xe4a5f5c34f071d))) (q (q (w 0x6941404bed860e 0x1e4c23e885097df 0x16543af447d97c6 0x16a42fa4be38ec6) (w 0xd441a588a297e3 0x2fd60ef891e97e7 0x126256ec59315b9 0x25ca5fbc2ff0602)) (q (w 0x126c1ef447d88fa 0x2e340d4821292e7 0x2fee041820c97f3 0xc125c5cb8b05e1) (w 0x84a5fec3ad0766 0x2de45ffc021004e 0x300e13f82791803 0x28f41bc89110925)))))) (q (q (q (q (q (w 0x140c2ec4c058802 0xefc17f83c0980f 0xf0618183ba877f 0x30260f681f3041d) (w 0x302e10e84e70ab1 0x2b02606c0330225 0x17e2607c30113c6 0x15a2602c5f5180a)) (q (w 0xd3c5684c1189f2 0x30561a489749827 0xc1260bc34f08d1 0x1a942674c19876a) (w 0x1b8637084ce8d4b 0x283e2ff852b141d 0x144a60dc5d10e49 0xcd444e4c1d838a))) (q (q (w 0x1c1ef4c1f8682 0x24041024c21863e 0x309613f824c9847 0x13f459382710bb1) (w 0x14ec27d8304984f 0x30ae23685f89853 0x4fa616c4fd0609 0x181c4444c2f80ae)) (q (w 0x20424a6c94d10be 0x1db2486c9e9121a 0x1daa4f4c8070866 0x1f2a618c7f10866) (w 0xcf428347cb8796 0x161406282509867 0x140c2b28210986b 0xc0c1de4c37867a)))) (q (q (q (w 0xd3c43e4c398602 0x30f638285569877 0x94261fc051041d 0x310613f8279017a) (w 0x239a4d8c9b10b89 0x30fc10948e783c2 0x17c620085f0987f 0x270a1f0c0c307c1)) (q (w 0x17f433f49c38bfe 0x26f62ff89bc8cff 0x2fba621c1d516bd 0x11045864bef81ee) (w 0x302e3028c0a961b 0x13ba1eac2f707a9 0x182c24b44ef898a 0x22de30288b6892f))) (q (q (w 0x2bfa4f9c5fd13e5 0x18140dd4aff8c16 0xfde21f83f68377 0x2c1a21fc4c315ad) (w 0x130c39d4ad78982 0x65e0c481968e77 0x184a276c4c109d9 0x1404446138bfe)) (q (w 0x12345864087810e 0x1a7e2ff869e8113 0xe42583c6031779 0x2c3618783a300ea) (w 0x28c644e84b71461 0x13421ddc37b0775 0x7b41074bbd895e 0x311e18784d2988b))))) (q (q (q (q (w 0x12d2624c1930425 0xdc41ae4c4b8dba 0x94400381b0989b 0x31461878874989f) (w 0x2862629c0c30b21 0x1545764a198492 0x137c593850698ab 0x21d4273888898af)) (q (w 0x316e0f3893c98b3 0x2a27ac6ef09e9 0x139c43d46ef834a 0x1f2c4074c5d90da) (w 0x2f4c27147cb88da 0xd241a789d097a7 0x20f42ca884093a3 0x31861a7851698bf))) (q (q (w 0x83a631c0bb0271 0xd1401b4c6583aa 0x31a6079827a98cf 0x2f2a635c6a10271) (w 0x1bdc28b4c6d848e 0x31be2a385f88def 0xafa638c3cb0af1 0x12244e64c7383da)) (q (w 0x31d61d2875e939b 0x1a0a63bc52d1309 0x15c09c46838c7e 0x1f8263ccb6b0586) (w 0x139c2e24c319862 0x14ac49b87ea98f7 0x77c5df4c7d8a52 0x320635d841698ff)))) (q (q (q (w 0x842641c2db0585 0x9c13d4c858456 0x1272643c247052a 0x122c09c4c89884a) (w 0x8c010827e9917 0xcf419d85d8991b 0x324622c80f8991f 0x269a649c2470b69)) (q (w 0x85264ac2c5009e 0x325415f4c97834a 0x32660f78c3e992b 0x148264dc0bb0589) (w 0x69c13c4c9d83e6 0x17f4521867e993f 0x119c56e85e89943 0x189c363872915bb))) (q (q (w 0x10bc2e14ca3914a 0x32962fe843f15ae 0x175a653c23b04d5 0x17f455a4ca98542) (w 0x32b60d0857c9957 0x1e4a657c1d116d5 0x1bcc46a4cb1823e 0x1c442bd46f3838a)) (q (w 0x1c4611d84af183a 0x13da659c4f90e8d 0x12bc4234cb58dda 0x32e61a78842996f) (w 0x9a2658c12d1961 0x12bc0ce8c1d135a 0xfac37649ad8476 0xcac0de84f706ce))))))) (q (q (q (q (q (q (w 0x135428b857f0af6 0x7144d6820109a2 0x269445a8915095e 0x9a433589890cde) (w 0x1dc227bc19d0476 0x1882335c0e701ae 0x7143f54621833a 0x3643f046ed8fb6)) (q (w 0x1de2335c66b0ed6 0x1faa06bc19d01ae 0x5cc3aa49ad97d6 0x24041c74cbb82de) (w 0x2e1c2fd49018406 0x32f62ff8a0c970f 0xc3c65fc07f0725 0x330e073826c9983))) (q (q (w 0x2f7a32ac65505e1 0x7bc1074bdf83b2 0xacc02081cc998b 0x3c400542b18562) (w 0x1fc3c34cc781da 0x332e0b887749993 0x2e1203bc0770c31 0x24401a4b858796)) (q (w 0x11c0fd4ccd867e 0xd3c436405180a2 0x333e1c8838f061e 0x222e4dd888b1031) (w 0x22024ddc6031601 0x13aa580c60d0c12 0x334622387910912 0x1632669c1710ef1)))) (q (q (q (w 0x2b0c2344cd5848e 0x335e0d38c089587 0x33660fc81f3013d 0x203266dc46d02ad) (w 0xd3c4184cdd8c06 0x33860bc883299bf 0x1452671c2d30c39 0x3bc13f4ce58382)) (q (w 0x15bc6204ce78356 0x2da65b484a299d3 0x33ae14982890c39 0x2a64ac1dd1929) (w 0xd2454e4ced826a 0x15642de85e699df 0x17142f085588b7b 0x33ce593830499e3))) (q (q (w 0x20c2469c8d309a1 0xda42ab4cf5825a 0x1f0439d8acf0d2a 0x17242d0859f0652) (w 0x249c3908a7f0b8a 0x23444b788b50d12 0x88465e85fb1442 0x14d239dc4e7059a)) (q (w 0x7841084cf786da 0x33ee4d2851299f3 0x84a67ecb8d17a5 0x2a2c4184cff834a) (w 0x4a609486109a03 0x203416686031a01 0x175a680c7f70382 0x334408a4d0388b2))))) (q (q (q (q (w 0x14ca682c14102a6 0x33ec65e45338c7a 0xedc2b54cfb8a56 0x15b410b86849a0f) (w 0x227439883330d12 0x164c1828c290bce 0x14a429d858b158e 0xb34301893d096e)) (q (w 0x11dc27684d08e63 0x328c0c9823308f2 0x85c096820f0cee 0x28344dd8831116a) (w 0x1eb4410858b095a 0xb343988837107e 0x13944bd47318c06 0x85c4bdc5c50bce))) (q (q (w 0x189c4dd871f0e52 0xb3430187310b26 0x1cec4dd4731907e 0x12b425b88370c06) (w 0x248c398883b1796 0x1eb441a8821107e 0x1cc640685db0fc2 0x1d441db853d0ad5)) (q (w 0x20cc4dd821702ea 0x1164670473b82f2 0x148c1b8856a9853 0x13fc182853d0452) (w 0x30a42eb85d90b56 0x1cec141828d0ee2 0x342603480a28e77 0x276c2e9833d0066)))) (q (q (q (w 0x1dc40b584590f22 0x85c11181710ea2 0x5e4419883b1376 0x2ff422c84aa9a17) (w 0x17a43a8877108da 0x26ec394822302e2 0x342c2c985ab0c4e 0xb3430181791066)) (q (w 0x9841584d0b9076 0x18f4256864f09a2 0x22d42f385290a42 0x17ec50687290c4a) (w 0xa2c16686030c4e 0x17642c984e5050a 0xa343b88c290bae 0x20dc39d8d0b0506))) (q (q (w 0x20e40fe87ad106a 0x2ecc2c98a488e77 0x1cec49e84b70a52 0xb3430187e10e62) (w 0x28a2398c839101a 0x180c39dc67702ba 0x20f411d880d059a 0x25e41584c298fc2)) (q (w 0x18f4256864f0af6 0x1ca42f385290a42 0x11642eb85930c4e 0xa14146877119c2) (w 0x30a414189230516 0xb3430187ad106a 0x20f411d8839101a 0xac60fe87310fc2)))))) (q (q (w 0x27ea31ec427169d 0x25042c888310786 0x142425c86031442 0xc9c1ea464f901a) (w 0xe4c1c780df0e63 0x11e423b826d08d6 0x1c4096834f153a 0x83c10888310326)) (w 0x19cc47e8941042e 0x17ec5068a211376 0x1f842b78603106a 0x12f3))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(8,1425454),(10,7708172398800220013494626989596701),(28,1094498417932353582),(29,284756435538809090376894529542),(30,8301953677456122576942),(40,1062952877964779659),(59,122406174417886808991981574),(67,11678122127),(68,9335146994218279608473),(84,123709554401361),(107,8486186851289478258711),(109,7969948304129068834952),(148,117570471193471488425607174),(151,1139544861244621013),(157,12483526811),(158,3383607),(167,121508719665298),(177,13208386729564038815814),(200,1819509228529057826),(203,255045873673483133110011969546),(204,13208413748962376736809),(207,6862837375892594237487),(208,3039360),(209,10847144912192706764806),(220,34760417753075723381850126),(221,113652604392412726822567977),(229,1342104577880973322),(230,1342130966160039946),(231,1342130966965346314),(286,9187564044322335940742),(287,11289668611578937106450),(288,34458075451054643992657938),(289,11289920815357093109778),(301,1414224295265525810),(307,8892389116998885998797),(318,4722884453457749278807),(330,1094477526137757862),(334,15772434634),(343,1094503914685292727),(344,4340886319159413448102234917879867),(382,14499591248083033849922),(394,12027736550504451858438),(427,100957481266341228285886534),(437,282281160255261593010564563010),(439,129661279064764051601571852),(442,129207784546474),(477,1067476271016509584),(479,131956429430928),(480,1008923428546740368),(484,120958158610580),(489,12470404365078758055954),(490,282280555275775397087943393298),(496,133055739748507),(507,9187518998433074962585),(542,1139547609688015048),(543,2535581007851665260734022372622370),(568,1094478076094898330),(574,138553498763357),(586,138553499295900),(587,13577366650333239771233),(600,194620672491619),(601,194621209362531),(602,194621209395299),(629,123709622419609),(630,299613227610234533880162320418),(631,297140974714950986839901093940),(634,297137347494842340577020018722),(635,163354646046384696539016463816118745096239),(652,2809984),(658,1139547611365736648),(665,277331515939669825596508405794),(666,307042076882518956593744773186),(667,1639378441600868428),(680,846763051944411281),(696,792719855811936392),(721,13724918087124272185396),(722,1139544311555875029),(723,13724936103172250435636),(734,63145794043468081231188187460934246448),(751,132506990542993),(760,134706416558269),(765,3539072),(776,14351864145614343323654),(777,616559428347343398083389521968),(778,14499438098204019736582),(779,1747451634491129890),(780,14942159955973048975366),(781,15089733908562725388294),(782,1842027226665910306),(783,3449143),(784,31435871654542306642878486),(785,3514655),(786,3547451),(787,3383424),(792,2547999),(794,139104597450940),(795,130307900326090),(796,3350817),(797,1769969632627982370),(798,123709017530457),(799,1805998429646946338),(800,3187043),(801,3186983),(802,846779546028261515),(803,76473745663681218024734920),(805,139103993299131),(806,262463237301818387918158381062),(807,601708380223330827786538106939),(809,3350827),(810,316932297315487604913977245734),(813,2482304),(815,3547439),(817,11437526296992653131814),(820,1414228693312036890),(821,117659959230487),(822,1400645875545751590),(824,129206173646947),(825,3547447),(826,3383611),(827,576493741612089370),(829,32644945066126123295170586),(831,14020088512500852293692),(833,1427696060947824674),(834,11806479192865622130736),(836,3547457),(837,129205234262170),(838,1099011914909532372),(839,277331515939669829996165791810),(840,3318087),(841,1085497266327126161),(842,15052993570294320398402),(843,3318091),(845,14942313105852063088706),(847,1657393389933232205),(848,1090000867430719627),(850,1508763056686776390),(851,1103452285570842680),(852,12322906983029065572432),(855,132506923434129),(857,576511335945814042),(859,8523350641186648252554),(861,3514711),(863,262473513392659556898819031050),(864,9187564043226314358984),(867,3514715),(870,75264192600716640590872729),(872,1544791853705740358),(874,896342341883292443312474710090),(875,122408203798455938494070850),(876,8966153550553824026798),(879,3383655),(880,35063091988392191936053318),(881,116560246309013),(882,11585073225236054728730),(885,138554908754137),(886,8633913996085943459883),(887,824254950284607626),(888,3383659),(889,32644945066125572801159182),(891,1562807901146923050),(894,183632065593358),(895,262474119589653374185372729350),(896,1643868843061608482),(897,9298280542513307263160),(899,13651153631026661179442),(900,3022976),(901,972895731105456151),(903,1053908840372183095),(904,287236849716500806075570118703),(907,183623811121175),(908,121510599155912),(910,4722776358269995270214),(912,3449209),(913,13872496542763753201752),(914,136355549880537),(915,4722848424660730306640),(917,576529479028670524),(918,101167352135815),(920,2312442308819152052947181325836306),(921,9298276039463033012434),(922,9187573052624927908041),(923,15772434619),(924,247615514018863101733507317766),(925,4722636731286639009842),(926,576509136654090262),(927,2842959),(931,1044962122311057582),(948,8929061901822569136274),(963,1288079525166628878),(978,1008927826257715356),(992,123616834470152191827386402),(994,4237315833064303522959802078134545244209348674),(997,104580237375507793432764445),(998,122105197422657604107534370),(999,74962367014719950362837190),(1001,7626800096939074717809861051875424),(1003,1121529913046376658),(1093,1080959577744613423),(1094,1121529913046393045),(1095,14832836817),(1096,1094503367748329685),(1097,1400645875545718798),(1098,9150621011627119288416),(1099,119311240405195),(1100,846779546229465235),(1101,103366643826715),(1102,1094503917638443206),(1103,119311441690777),(1104,3383599),(1105,2028466291749516060052333485178886),(1106,3506304),(1107,2842752),(1108,2351232),(1109,576527279736946744),(1110,113643749955257344492838937),(1111,576514084792107088),(1112,247613398103517356856889901090),(1113,576527280542253112),(1114,3481959),(1115,544999334170386520),(1116,586854611351677453964606570566),(1117,576522881690370096),(1118,71334740879533037279838348),(1119,3547423),(1120,1058448728514674830),(1121,828762948495417479),(1122,103366643761179),(1123,1094478076094898346),(1124,2547840),(1125,2482463),(1126,101167351095319),(1127,576527280542384216),(1128,3440768),(1129,576517933821083686),(1130,11142315338119512449038),(1131,15033565249),(1132,1044962120431952007),(1133,1094477525801844870),(1134,837771247530205330),(1135,109962371137673),(1136,109962371203209),(1137,968384434159337639),(1138,8560077448862814265434),(1139,1062978716488294539),(1140,132506923163787),(1141,1540294300318351379),(1142,16980541611),(1143,1139543212648366288),(1144,2028478672963555933725056765018140),(1145,1121523864993988761),(1146,1121523865665077401),(1147,1139547611231568050),(1148,851266649557827642),(1149,3514721),(1150,3481935),(1151,3514703),(1152,2951812344557387202574),(1153,102814874558598),(1154,3383643),(1155,2842939),(1156,3416379),(1157,8264992611671437213754),(1158,16913268865),(1159,3121499),(1160,139103322218696),(1161,1040432131049119914),(1162,3481903),(1163,3449175),(1164,2810143),(1165,963870386218524806),(1166,576487143736918030),(1167,129207784259722),(1168,96768768458891),(1169,1117010367546572857),(1170,1040432131183337622),(1171,3416445),(1172,1117015865104793657),(1173,1121496924475826326),(1174,14315123807345938333762),(1175,1139547611231617208),(1176,9335174031210012147865),(1177,103366643826827),(1178,1058448728581857446),(1179,1062978718233223343),(1180,1400652473420890154),(1181,1139547611231699122),(1182,1094504467595583658),(1183,3383631),(1184,3416411),(1185,2842967),(1186,16644055165),(1187,1139547611231748312),(1188,16644055153),(1189,9187528005075795230806),(1190,138555109933185),(1191,136355549806721),(1192,16644833409),(1193,126455515504777),(1194,576529479565541436),(1195,1044962120432017583),(1196,1040432130981970062),(1197,1089997560506671187),(1198,1134992872366907451),(1199,1117024656030490688),(1200,133046746112064),(1201,576491542320398361),(1202,13208413754460270542886),(1203,8634085096041432768608),(1204,1117025214578606256),(1205,842274297670213779),(1206,132505715417264),(1207,3481969),(1208,576527276448301081),(1209,123709286932626),(1210,15772238013),(1211,3449203),(1212,330790021187871311248313697089766432399416),(1213,63145956582534773385556075066169983032),(1214,5050894460773731803735194545209366),(1215,103366642786347),(1216,4722911480553876947000),(1217,1400645325454360590),(1218,2028448957264014187361744988487686),(1219,247607957051741242705001398278),(1220,3416435),(1221,11437445227251558137903),(1222,1364623676401860634),(1223,1116976274834137143),(1224,8597223194669492920498),(1225,11142297321521912561678),(1226,1558304301049856026),(1227,13208332681418425950255),(1228,129207784136843),(1229,129207784038539),(1230,1139543212648317098),(1231,1666466560019808306),(1232,18136064262251954405949466),(1233,132506923630768),(1234,3481963),(1235,12685009038),(1236,13355929156954310008879),(1237,3416427),(1238,100953939833753197487767566),(1239,139104060145781),(1240,931007381037248891014305611832),(1241,576493741612089386),(1242,132506722107501),(1243,1612416766616289350),(1244,1080959577744744497),(1245,562985691509096496),(1246,14020088508102268911676),(1247,1116927895785627673),(1248,1062970470955974720),(1249,13577366650333239574576),(1250,3449191),(1251,121510599164104),(1252,8560262096448073392192),(1253,9150670557827942711496),(1254,1013431426757615773),(1255,136904298930380),(1256,1062942976655319104),(1257,121510196502728),(1258,9298280542513307254996),(1259,113643749955257344492765209),(1260,1053905541636317248),(1261,9187577558973267247304),(1262,1914089222441615402),(1263,8486326530506415587462),(1264,2028404386284037923460473700827142),(1265,132506252378321),(1266,1094477526070509718),(1267,1094477526070542490),(1268,9150422813659485626426),(1269,119311374540934),(1270,133605831188693),(1271,100957333674372041076719688),(1272,1094498968359362743),(1273,563016481593032760),(1274,576511335945879578),(1275,576519582350270546),(1276,563003285842837578),(1277,1558304301049856059),(1278,127007620407462),(1279,1099011915513651410),(1280,139104597278909),(1281,1094477525197996179),(1282,13873054995715153789016),(1283,13356005721448725102666),(1284,1121528813870252208),(1285,1085489020191482032),(1286,3473536),(1287,563012083009781840),(1288,132505110650929),(1289,1558304301117038621),(1290,16175136976),(1291,69521204589670402100478086),(1292,8965941876972687024262),(1293,1040427732666998930),(1294,7674746351355872551052),(1295,12765709902292852490266),(1296,3408000),(1297,35063091961364546388115530),(1298,1099011914909311159),(1299,8966176068551893532811),(1300,576491542320398358),(1301,1121528814004502732),(1302,136903762043084),(1303,75264524642109967362801817),(1304,8966176093294126874824),(1305,2744448),(1306,70373710807054),(1307,13355924648406880313355),(1308,9150666051479267909830),(1309,129758144512221),(1310,139103053611165),(1311,1292563883072307222),(1312,576493741612023834),(1313,3121280),(1314,4722884447410435317786),(1315,1657386792527921249),(1316,576529479565672508),(1317,576529479565672540),(1318,9187577559523492823249),(1319,12618090910408166268950),(1320,12618090910408166268998),(1321,576517383058546710),(1322,1121523315976626377),(1323,576509136654090295),(1324,4722929496601989488731),(1325,1058456975657287850),(1326,157231907782663),(1327,1044962122311344342),(1328,4722929492202868973627),(1329,576493191252230170),(1330,73752592536779443454320793),(1331,846779546028163211),(1332,1396163716999209010),(1333,9335169527061367455956),(1334,1950088878576943126),(1335,136905372786896),(1336,1035929081647349934),(1337,123709823778905),(1338,136903761952921),(1339,576510784042319914),(1340,1044962122311319752),(1341,139104597016753),(1342,8523413676186859257991),(1343,13208413754460270772294),(1344,13208891140419489685574),(1345,8965964399367460831366),(1346,16980541660),(1347,7969817682696907849863),(1348,1360181098931675150),(1349,576510784109502506),(1350,132506990543037),(1351,1121530463808970968),(1352,1139547611231781084),(1353,1414180314733232170),(1354,1121496923670519958),(1355,12550815898),(1356,247613398103517356855681761295),(1357,1121528814205984976),(1358,1558296054712582203),(1359,129758144512204),(1360,2973824),(1361,9298276039462093471922),(1362,1139544312227045589),(1363,1139544861982859464),(1364,103366643630131),(1365,70374113460238),(1366,1504258906229702730),(1367,2629760),(1368,4722929494952654798896),(1369,9298280542513307295960),(1370,174245343505405999321032553800880154443810),(1371,11326598117525976858630),(1372,101167351906343),(1373,1414163272303001629),(1374,1540287703315832914),(1375,1612345848116297815),(1376,132506654998729),(1377,27808651491857247890653210),(1378,8117337594290481823883),(1379,133605831123122),(1380,76171514204273961841959128),(1381,103366642786331),(1382,9298280542513911234761),(1383,34714232180086052712446159812967899255549509206050),(1384,70374113493006),(1385,9187573055923462873301),(1386,2028456387322249135360833805762570),(1387,2535600816102142132265419658395682),(1388,1558314197728321565),(1389,9150404751430072582169),(1390,63145348115199028455494669118218928154),(1391,2028466291749516060051783729364998),(1392,1139543212715376848),(1393,1562797455048327190),(1394,12765664871794137030715),(1395,9335174031760506552529),(1396,1558314196654506013),(1397,1094503917571096746),(1398,792729753094414482),(1399,1932092624492707862),(1400,2028466291749552949036331521163270),(1401,247615514129584100224161562642),(1402,15385161086953331720252),(1403,1139544861915709645),(1404,3039579),(1405,8117522258917835604108),(1406,2974031),(1407,62128917282904),(1408,136355549028417),(1409,183623811153947),(1410,139103993299146),(1411,562985691509047338),(1412,15089733922307694616582),(1413,139104060407985),(1414,12322888965331752443921),(1415,114852675792886373922201692),(1416,1089974476467519658),(1417,76171477315286115515269330),(1418,132506990485680),(1419,12619077197077225750535),(1420,1094504467595583690),(1421,183624683593798),(1422,117269494144196338226946082),(1423,14942272563556993163270),(1424,132506990739645),(1425,1630361895557636173),(1426,133606435250378),(1427,127008761258150),(1428,2028448957264014187361744988528646),(1429,1094504467595583709),(1430,1139543212648243401),(1431,1396214294534086678),(1432,76473524271223836979593404),(1433,846779545692643467),(1434,9298280542512233455817),(1435,96718677800186443045756969),(1436,12214607926),(1437,576524531696156754),(1438,13208918158718316372055),(1439,127006881423459),(1440,247615514018863101733507391494),(1441,129207783759947),(1442,842273746773524627),(1443,972895730300797011),(1444,139104060407965),(1445,139103993299101),(1446,139104396075234),(1448,1013427025824710702),(1449,123709890822301),(1450,122105197422654854925770786),(1451,100067437764751),(1452,133605831155925),(1453,792729752825897095),(1454,1058449279075868826),(1455,132502896590990),(1456,11745411214),(1457,9187564045425740357849),(1458,990895282651816076),(1459,16980345009),(1460,63145469524914422804438884659992690768),(1461,103366643761299),(1462,120956816408724),(1463,94910011955220149545811994),(1464,13651113095330338922551),(1465,623997044361407791259610415304),(1466,1117025214578606255),(1467,1008921229120831632),(1468,98416425255046),(1469,8966135548799832473746),(1470,1040432681274695830),(1471,132506721845419),(1472,8523413684433464967302),(1473,1040450824424702118),(1474,111829918476942290041921591),(1475,576487143736950822),(1476,11437499272096421175334),(1477,316932297315487608762469318694),(1478,127008760782983),(1479,11585118260682304167978),(1480,139102986543292),(1481,109412029912708484048576559),(1482,1049448126262599814),(1483,13651113095330943262770),(1484,1121528814205796553),(1485,9335174031210683580598),(1486,1504258906229702670),(1487,13577380161131920097297),(1488,576486593645559822),(1489,1540279456911474743),(1490,66497856752715635302170762),(1491,9664471104),(1492,1835152),(1493,1008920677552586888),(1494,183623811153967),(1495,126458870825062),(1496,132506923581610),(1497,1099011915513610422),(1498,571996610354779223037291446446),(1499,1135039056150757441),(1500,1504264404458881038),(1501,1058470169796755610),(1502,13208386729564038815782),(1503,846779546095444138),(1504,103366643810479),(1505,1139547061408850107),(1506,1139547061408858300),(1507,1085463728873496722),(1508,824256600088977543),(1509,1135043461848514738),(1510,7181262912),(1511,65289373645952675547840646),(1512,136351858450599),(1513,1040455773099180166),(1514,1094503917571063974),(1515,126458199072832),(1516,1094503917638443174),(1517,1139543759182545066),(1518,121510397894802),(1519,139103993348283),(1520,102816082509966),(1521,9298248963432396005392),(1522,1085495068646342832),(1523,1139543212648366256),(1524,1504261105521393734),(1525,1504261105521393678),(1526,183631797108750),(1527,968374537145409671),(1528,1139547611231781052),(1529,247615514129579596624601300998),(1530,1058470169796796554),(1531,138553297805468),(1532,1040455770549117063),(1533,6494042137350181625991),(1534,123709286916241),(1535,96768768532615),(1536,806241102067851402),(1537,6789226074625692450954),(1538,1139540462124204220),(1539,9187559539076259971256),(1540,15906234534),(1541,111225640025577860217970735),(1542,7969898747490334834833),(1543,132506655137993),(1544,1121528814205984944),(1545,576519582283071502),(1546,15772131403),(1547,1558304301117038618),(1548,1085484072456257681),(1549,131957033476281),(1550,13355929156955920621615),(1551,1094503917571219657),(1552,963886882651439303),(1553,1508732266602610702),(1554,6863017556168821358738),(1555,75264155684704996470218931),(1557,139104060145757),(1558,1121524415823773900),(1559,111612913737874),(1560,9150548930945954291766),(1561,136355549880529),(1562,134704335896755),(1563,8597218681173656813710),(1564,131955691233424),(1565,1135035757280059467),(1566,15200693639618629533776),(1567,96768768655499),(1568,1089973376754573478),(1569,132506923163790),(1570,130303940485286),(1571,1612345848116207654),(1572,96768768458791),(1573,224308023345251),(1574,14027415690),(1575,8929260061856313491623),(1576,1135033558256771143),(1577,1094498966211616915),(1578,792729752087707787),(1579,1117024664487215270),(1580,9298276032309361516649),(1581,1094504467595583665),(1582,9150639029324163661929),(1583,9298249001915302977622),(1584,1630361895557619754),(1585,85772310077578),(1586,129204428857510),(1587,128103306305670),(1588,968375087236792473),(1589,8929287105992522424466),(1590,9298276039463032807607),(1591,139104395952316),(1592,13651113095330339184727),(1593,130304745889970),(1594,1089950282312196177),(1595,153825742750172195952898288657786420150278),(1596,914334090999971996),(1597,113643749955257346237980728),(1598,500184299868763656465291255862),(1599,1058449279075877039),(1600,1932092074401251350),(1601,102815746990234),(1602,1085463728873414798),(1603,1094477526137757831),(1604,1008925077881274518),(1605,9335065932719629418634),(1606,101167351849095),(1607,136903225057464),(1608,75263934283242612441890950),(1609,9298262511619103187123),(1610,102816284008587),(1611,824254950485901447),(1612,103915594236043),(1613,842270998262898835),(1614,129207784317098),(1615,1040432681274720431),(1616,563016481593065532),(1617,601692661014597148005957599258),(1618,4192710258614144095408718211193115768867061794),(1619,11437499272096421175318),(1620,1121530462130847896),(1621,20771641885506027784754795814830178338),(1622,576524531696025650),(1623,103366643802259),(1624,10469466139),(1625,9187564043226314096814),(1626,2434166482744992868098160277864488),(1627,1035891143395270746),(1628,123152483745867),(1629,15033565209),(1630,28455182449),(1631,183623408468015),(1632,1504258906229653551),(1633,1396163716999208998),(1634,103915594268838),(1635,118207768879242),(1636,1288079525166833686),(1637,123155503644737),(1638,114908562792582),(1639,100953940049925980071526414),(1640,8302030247994227081244),(1641,126454038577217),(1642,1099011913835569335),(1643,130307631538351),(1644,130306087723150),(1645,846763051944345693),(1646,117656402239574),(1647,117654925525067),(1648,123159664312385),(1649,123617277192009961460531234),(1650,1630397080600928330),(1651,1040432681274515591),(1652,837770698042949747),(1653,15089981642828732096546),(1654,842259452384067718),(1655,1558357077675171899),(1656,62481180045575623294736281731837919280),(1657,1040455772965273766),(1658,117653516017691),(1659,307042076882518961542083969090),(1660,1058442681200525451),(1661,563012083009732650),(1662,1040455773099180175),(1663,824255500577259655),(1664,963872586315309142),(1665,1121530462734844057),(1666,4563997770212103571511408359211094),(1667,1085497267669303441),(1668,936845490053587080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2087246,get4 s2087246 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2087246 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc42598cdf140d 0x179c3e087290dba 0x164c4a5852b0c26 0x338422c85d70bb2) (w 0x248c142828d0ee2 0x193c26389790506 0x1f843d688350ade 0xac440682cd0c06)) (q (w 0x193e67a86768563 0x20f411d82cd0c06 0x340415887e1101a 0x4b433b42b18fee) (w 0x88e1118b9e92f3 0xf7a5a7c0550015 0x2d3a614c591158e 0x337e05d821117fe))) (q (q (w 0x14362f5850d08d1 0x2b72680cad313c5 0x83a56ec9271282 0x5c43b84d0b8326) (w 0x343e07186109a1b 0x180c15882310c9d 0xac63fb880d059a 0x151c2fc8b151479)) (q (w 0xd1419f856c9a23 0x46c06480fa9a27 0x2d945764d158232 0x17e40f681f902ae) (w 0xad268bc2b11082 0x278c2b54d198392 0x347601181b29a37 0x12aa2d3c3eb0b4d)))) (q (q (q (w 0x151c5484d1f876e 0x13fc5f24d21907e 0x241e4838a9c97cb 0x19361a783510c99) (w 0xe4c1f483690e61 0x193454e846b071e 0x23fc3638625056a 0x38c0b088a50bf6)) (q (w 0xfa611c823b025a 0x1c410881c11481 0x20d441083e902ca 0x20c409681fd0f5a) (w 0x5d43a887e1044e 0xa0c498892287d3 0x229431183e88c9b 0x1834690883a87d3))) (q (q (w 0x8ec41e83e90c12 0x1e4424587e10fee 0x20cc158884102d6 0x1f821f4c80d02f2) (w 0xfa63fb83e90e76 0x16bc398cbfd0955 0x248c681893188b2 0x116468f4d218506)) (q (w 0x1824306883f1076 0xb1c1138d169a3f 0x122c6908d1f07d2 0x5d43a8816b0f22) (w 0x5e441981710ee2 0xac61588841101a 0x19cc0e08d0b1711 0x20ce2d485f687d3))))) (q (q (q (q (w 0x2032685c23b0ced 0x18f42e44d1799c2 0x15b429484e50bd6 0x20ec3a883b70ad6) (w 0x1ca410b821d0436 0x180c31389bb0e3e 0x70c308463d859a 0x188c13181649a3f)) (q (w 0x180c4dd88a50c9e 0x98e418812d059a 0x14ac33dc34f0cf5 0x2c740718d1e9a43) (w 0x8cc11c8165056a 0x193c13186230c4a 0x20d441088a50bf6 0x4b416686030f5a))) (q (q (w 0x20343f0807f1062 0xac43fb87c71082 0x193e1bf830484c7 0x9a268fc56b12da) (w 0x65413449399272 0x71441c42938526 0x49609281289a47 0x2782094c0df1a1d)) (q (w 0x343e0e1819b032a 0x26ca692c4370945 0x6544c349b3838a 0x186c6258198930f) (w 0x26ca693c23913c2 0x2e6c49d88390462 0x34ae5f3883a9a53 0x85c10e8c111075)))) (q (q (q (w 0x71428982010a52 0x34a425684b71072 0x28842fd89ab0cbe 0x169c2bf4d29906e) (w 0x190438d84b10af6 0x2e6a2d3c6170c3a 0x19b43314b9b896e 0x4c609888308cdb)) (q (w 0x85c27284e71a55 0x3c00b820509a6 0x34b610b82049a57 0x1da697c00f13c1) (w 0x314126407780f6 0x20c401f846a80f7 0xf0c2e281bd13c2 0x12dc2c585910b26))) (q (q (w 0x1b1c3d688351042 0x8c44688721114a 0x19cc136800f0402 0xac43e382070fc2) (w 0x6f63fb85fb0cbe 0xedc698c5390ad5 0x87410d883b0ea2 0x34ac1364d33842e)) (q (w 0x228409e86df1a4e 0xbc432a86870386 0x20d441088391a66 0x4f60ce86090f5a) (w 0x1b7e3d6882100ed 0x187c15a815d04d9 0x264c32b86591212 0x71432a8b550dbe)))))) (q (q (q (q (q (w 0x20d41198239027a 0x4f60ce86090f5a 0x2e2c49c8d331a45 0x195411d813c8cab) (w 0x302a09ec19d0c12 0x80441d88a10e0a 0x19562948d330a72 0x9b401f82191a5d)) (q (w 0x19cc28a8201040e 0x28842fd89ab0cbe 0x14a432a88390403 0x20d441082a90bf2) (w 0xb1c0ce86090f5a 0x4f416587910916 0x19564648662827b 0x4f6304819d027a))) (q (q (w 0x15aa32ccaaf05e1 0x1d441db86df8a8e 0x85c10e821b1076 0x203449186090cb2) (w 0x1f1c1318d17107e 0x64c0de48a18562 0x12dc29f8305164e 0x20dc15482ab0c12)) (q (w 0x1f1c41f8923027a 0x17dc2d685f90562 0x203416587910916 0x20f445082c71a2e) (w 0x98c3fb87e10476 0x20d44108200837b 0x3072100c6090f5a 0x185c32084b31542)))) (q (q (q (w 0x6f441c8201032a 0x8ec15485f90a52 0x4f430487ad106a 0xac43e3883f1246) (w 0x122c16482c70fc2 0x1fdc45082cb0f22 0x6f668b8263101a 0x80625b85ad19e5)) (q (w 0x80441e81a10af5 0x65430b86410962 0x1eb441a866d0326 0x164c41c88370c12) (w 0x80609486168343 0x70c464829304d6 0x17e42fb853f0342 0x20d441088391a66))) (q (q (w 0x122c09e86090f5a 0x6863048654827b 0x298c05381310c31 0x6443d688211452) (w 0x7140d0819b032a 0xb243c881bd027a 0x182445082c70596 0x1eb441a880d1246)) (q (w 0xac43e387e10fee 0x29e41f8d1704c6 0x592098c3fb1a3d 0x12b44cf413d9152) (w 0x4f40e182008343 0x1eb441a882114c6 0x234c69441bd80fe 0x16a422c85d309ca))))) (q (q (q (q (w 0x122c3c842a99a1a 0xaae16382cb1066 0x20841548d0f1481 0x33d43f087ad106a) (w 0x8c449d84ad0556 0x151c27f8aa68553 0x19562d484590ba6 0xaa4306883b1a1a)) (q (w 0xa3432687708553 0x20ea326c80d0fc2 0x5c410e87710caa 0x1954335466d85e2) (w 0x19b4306826b1076 0x19e433a861f0d0e 0xaac32682a90566 0xaa640687e119ea))) (q (q (w 0x6f2155c23b0e75 0x20c45c4812d032a 0xb2411d85fb0ce6 0x2a3a155c7e10556) (w 0x20dc4a584df0342 0x19e40c9819d12ee 0x116467a86e51342 0x3434175883b0476)) (q (w 0x6863f082ab0c1a 0x1f8441e823b0379 0xa2c14282ef19ea 0x1fdc154883d0342) (w 0x98c15887c70fc2 0x29e40680a71a2e 0x2b720d0c8931711 0x4b43348473025a)))) (q (q (q (w 0x98e1a78a9c837b 0xaa60f381f30a45 0x15ac2b685491455 0xac61d78c188557) (w 0x1a404f42eb8556 0x9e461f8c008c9b 0x300a32ac1a716fa 0x12bc2bf4669987e)) (q (w 0x19d658a8c048cdb 0x14da33cc0eb0015 0xed42b645378e02 0x116c2ec470189f6) (w 0x145a22dc29f09fa 0x12bc39dca211356 0x228618584ce9127 0x26a2491c46d1539))) (q (q (w 0x19542824939869e 0x8ac2b680a3021e 0x316c62f88ce9297 0x99c4e5856b09ca) (w 0x2352467c83f0a76 0x20e44c6c1c5131a 0x252c3e3807f119e 0x1144275845700d6)) (q (w 0x180c053842708b2 0x1fdc67a8841059a 0x5c43b8816b0f22 0x20340ba8751076e) (w 0x14a439548cf9a2e 0xc14116872b962a 0x12ac23684850912 0x1e443a883b7119e))))))) (q (q (q (q (q (q (w 0x180c68b816b02ea 0x20343fb8841059a 0x20e433d87c6919f 0x13ac035853b1296) (w 0x29c3fb845912da 0xedc2b585291062 0x1cac182467b9a2e 0x12ac23684850912)) (q (w 0x1d443b883b70cf6 0x5ac0ba81710f22 0xb34467821719ea 0x345c3fb88410c06) (w 0x15145a4467b901a 0x122c1db84ab09d6 0x5c43c887510ee2 0x203433d816b02ea))) (q (q (w 0x304005467b9a2e 0x42c040827b1a0a 0x27c087802f020a 0x13ac03582270146) (w 0xa0c4dd472b8956 0x337c0a948cf8fee 0x45408d80910126 0x33c11388cf1297)) (q (w 0x29c39584a917fa 0x1d440b587911082 0x345c0b8877102ea 0x7bc0ad48cf901a) (w 0xaa24cfc10d12db 0x323404589a980a6 0x7bc085815a9457 0x267e4cf8a2b0136)))) (q (q (q (w 0x42c045804f1a09 0x27c087802f020a 0x13ac035899f0146 0xa0c31e41058956) (w 0x20343fb8841107e 0x35409e463d9a2e 0x2ff4067863d022a 0x348441c81050952)) (q (w 0x29c46787c700fe 0x33d442082cd0c1a 0x19ec41d88310fee 0x5d43a8816b0f22) (w 0x203468b81710ee2 0x140c26b8a9e820b 0x14a42958c411072 0xecc1d68bfd0b56))) (q (q (w 0x12ac68185d90c26 0x29c0828459053e 0x20ec3fb8841059a 0x1dc40ba87510cf6) (w 0x4164068d1702e2 0x333410782750225 0x56c4d381e90106 0x2ff4067894b00d2)) (q (w 0x8743e3872b0952 0x20ec0538105042e 0x1d440b587910cf6 0x345c0b8877102ea) (w 0x32ac41f4105901a 0xb343d688351042 0x26a404d463d9082 0x3bc41c800b0146))))) (q (q (q (q (w 0x46429580c9029a 0x18f414f86130236 0x20ec3fb8841059a 0xc94253846d0cf6) (w 0x122424283050066 0x41425281750ea2 0x5ac3c881710ee2 0x184e053880d1a2e)) (q (w 0xcc30982171a11 0x129c2428489060a 0x1e443a88771020a 0x20340b5817502e2) (w 0x14a45b741059a2e 0xd3c32b86f31212 0x2d2c41c81c511aa 0x29c39587c700fe))) (q (q (w 0x5ac3c887f71a2e 0x5c43b881750ea2 0x1a40ad4613901a 0x18f65fe80cf05c2) (w 0x1cac3e3821d0c25 0x1e443a887710c7a 0x20c40b5817502e2 0x203405387f719ea)) (q (w 0x41433d883b1a2e 0x184e0b58790814f 0x203408280a70916 0xa3c3c440a79a2e) (w 0x90e55b8242820b 0x19a231ec01f022d 0x774599467b834a 0x1eb609b8c828e57)))) (q (q (q (w 0x4ca41fc30709c1 0xb0a099c0030c5a 0x233e0fb862d83da 0x424a5c1a717a5) (w 0x64c0ff899f8426 0x90a0ffc21700e2 0xb62056c18d015a 0x12dc1ba46838d06)) (q (w 0x28ae2a185229353 0x2eca4cbc30f132d 0x3042550c5850b0e 0x28aa553c1f703de) (w 0x142c2bd4aaf83b2 0xd240e08670956f 0xc3c660820709aa 0x1fc0084671833a))) (q (q (w 0x1c0e38185d89667 0x21625b7c4011925 0x11cc4aa4b7d8bfe 0x2e2e113821092ab) (w 0x1fc1034c0183a2 0x306603f82029807 0x2b6e4c78adb0ed5 0x263e4c789bf0edd)) (q (w 0x2ec2099c7af0265 0xb7449949bf83b2 0x317e0ce891c98b7 0x1a2a639c2dd18e5) (w 0xb743164cab85ba 0x16bc33a82aa99bf 0x337c161863503ce 0xb7463742ab85ba)))))) (q (q (q (q (q (w 0x1d8414787488ceb 0x33ce03a874c99bf 0x1b8a67ac07f0721 0x13c09c4d05880a) (w 0x15ac1d784929a1b 0x18d42a386750802 0x18f40d843af845a 0x9fc22683f7019e)) (q (w 0x2f2a31ec29f01e6 0x2e7268fc247096e 0x2782611c19d1846 0x8c433b49e18386) (w 0xeee1dd8c109a43 0x170a637c2e118dd 0x177a691c4c50982 0x2c545bb45df8a8e))) (q (q (w 0x349e29c85231a62 0x2e6c16485a710b5 0x65468788550566 0x1ec442987e5033a) (w 0x16e442f8857104a 0x169c0798a948b4f 0x13e42ec45a78326 0x20c407387e2952b)) (q (w 0x261609389849a53 0x2c42695ca890585 0x34c65cd8d2f83b2 0xb0a699c22d0c99) (w 0x1c09c4d3583ae 0x7642904d37800a 0xffc3714d39919e 0x54269dc1190222)))) (q (q (q (w 0x34f616d82c303d6 0x34ea69ac2db1a69 0x3bc396827f003e 0x14003813e9a77) (w 0x268e11689a29a7f 0x30ba6a0c0350235 0x54a6a1c38516ca 0x123c5c84d45819e)) (q (w 0xc9c18a4d4785c2 0x109400283209a93 0x25fc1034d4b86ba 0x34441d7497f84d2) (w 0x73c4c98314875f 0x2c7c30d86510d32 0x264e17981270256 0x81a074c62b01d1))) (q (q (w 0x1092315c18b0312 0x46461a801f172a 0x23cc63485d704fe 0xb845f84b95853e) (w 0x11345ca4d4d8a82 0x190c0d14b9581e6 0xb1c1748d2a8c87 0x260e4c1826e9a57)) (q (w 0x59403b87cd04d9 0x19cc11c82331a1e 0x17ec52086770c46 0x1de1668603114a) (w 0x8e613d80eb1851 0x215444a89b11815 0x23340b247cd90ba 0x233645286230cee))))) (q (q (q (q (w 0x7140fd853d10ad 0x35241c949b18382 0x5940948351071e 0x185c08e86990253) (w 0x1fc1698d2b19c6 0x59458f81909817 0x302c178828504ca 0x197c102819b032a)) (q (w 0x17ec31188ff0d12 0x20943d88853114a 0x317c42f88430812 0x12743f2890d00fe) (w 0x13ba605c1790022 0x11e423b84af04ae 0x17ac2f3851104d2 0x15ac42a8529033a))) (q (q (w 0xe4c1ca83271412 0x210c4128cb9071e 0x17ec33988a511fe 0x28344d286270e52) (w 0x13e44d144ef8b72 0x25fe16d897e9413 0x215c5048855033a 0x17ec339865f09de)) (q (w 0x1fc4bf44ef8022 0x7ea4bfc16b0f2a 0x282603481d90a7a 0x2c743488b1f0251) (w 0x25ea094c07f16aa 0x66c0ce81290b42 0x1e54277885d12fe 0x1ca40b582e905da)))) (q (q (q (w 0x23fc32f86730e3e 0x22942fd86270c46 0x87410d88590eaa 0x243442f8c0b042e) (w 0x102441287b110a6 0x4424e807f1086 0x3012094c1790fca 0x113421244ef93fa)) (q (w 0x93c2e2858710ba 0xbc4272868304ba 0xc6c13284e109c6 0x474481816501e2) (w 0x6541618b6b057e 0x80c10281c10326 0x188c344865f0e3e 0x22942fd862710aa))) (q (q (w 0x1fc3d8885318be 0x1e5448587e50ff6 0x177c1da8a3c832b 0x99642c85470bf2) (w 0x1e5448581950c1a 0x6562ed816b11ae 0x21643aa82dd075d 0x65410b821d0436)) (q (w 0x1fec008849d0252 0x324c2eb412982f2 0x132c26f8854832b 0x17142bd84e5095a) (w 0xa0c14f885d0b2a 0xa0413f885b0462 0x25dc102819313ca 0x189c468865f0e3e)))))))) (q (q (q (q (q (q (q (w 0x324c63443af8bf6 0x113414f863d0bae 0x24341d7885e876b 0x3cc008817900fe) (w 0x7c11e43af893a 0x2164265c11904fe 0x1834226829f11e6 0x304a2efc0f312a2)) (q (w 0x215c5d5863d872a 0x2f142a081f303f2 0x9fc481829f005e 0x7040c988c70586) (w 0x196c03f8203040a 0x5ac46b87951216 0x4442183af0bb6 0x4a42ef80f30ff6))) (q (q (w 0x22a1d7c179093a 0x27c467801b026e 0x18f4034856b0146 0x1e5416d8a0910ae) (w 0x177c03f884302d6 0x216410d8755042e 0x127400883af043a 0x4a60bc87fb0252)) (q (w 0x55a10dc35d0a45 0x2cac1b883af9a86 0xc142a1806f1632 0x18f625b8735111a) (w 0x1e5232dc9291375 0x216c31e868382d6 0x317c42a865b1a16 0x215c48682a70fca)))) (q (q (q (w 0x1fc42f82cd131a 0x12744218129025a 0x233231ec1790022 0x217c16689bb0506) (w 0x44421812d00fe 0xc140f483748d23 0x216c39a84b7111a 0x18f462f8d0b10aa)) (q (w 0x215c34887e50cb6 0x4b4008807f131a 0xb34486849d1086 0x18f6094817910be) (w 0x290433b80e313c1 0x20943d8885300ee 0x25a203bc219059a 0x26c442b81f9127a))) (q (q (w 0x196e52081c1038a 0x71411b85330bcd 0x290433b84790e52 0x14ce2ca8ca10c4e) (w 0x25a40e2893d10ad 0x196c0fb81e91482 0x2e5442e853310b6 0x86442c80770fca)) (q (w 0xb3431e8217043a 0x1ec4429890d10be 0x4a409682a70022 0x1de0bc849d1086) (w 0x215c2948cb90de5 0x261a10ccb9b17e2 0x37c07182c90386 0x5941788203040a))))) (q (q (q (q (w 0x17ec31186890cbe 0x1ec44298929114a 0x812164c7e5104a 0x18944bb81c50b4e) (w 0x17ec4688a630cbe 0xb2410c885b0476 0x4b403f8c5f10aa 0x8663f285db1086)) (q (w 0x2a6a0d0c2ef0341 0x64c0ce885509de 0x151c5f8885b0342 0x8644a8860d10b2) (w 0x1a0a0d0c7e500fe 0x6860d0821985c2 0x9fc14187cd04c9 0x235c10287950326))) (q (q (w 0x197c382871f02d6 0x99603f85fb0c4e 0x14a44a089230bf1 0x32e446a86f30cae) (w 0x17e2164c07f1086 0x3cc13285411656 0xbbe060855084cb 0x64c14087690192)) (q (w 0x5ac46b82050f2a 0x215c13285fb0cbe 0x3cc153807f0592 0x6845ca85df0432) (w 0x127409482a70022 0x1e52094c07702f2 0x87442c816b1a22 0x1dc0948219042e)))) (q (q (q (w 0x26a03bc01102f2 0x15045f841298702 0x8661878a7e8343 0x2a132c193170d) (w 0x13be25c82c98356 0x11b425086a70bed 0x15461cd8d248a67 0xee234803b08cd)) (q (w 0x175c08a8d0518d1 0x3cc226829f076a 0x169e29d8692876b 0x177e1fd84030225) (w 0x1e8231ec30f09a9 0x33c08a4105820a 0xf2c2bf445388a6 0x208c458465b8476))) (q (q (w 0x1482348c8450f5e 0x1ec2c5469383d2 0xdcc2fc407b8b12 0xb1c12d46a78a3e) (w 0x323c44b8c050a46 0x96e57385af0bb2 0x18d2353c6930d4d 0x2a7a379c5a9154e)) (q (w 0x2b9c47746a78d4e 0x1e323e6c4f90a72 0x11d42fb88cd91f2 0x2dda46bc5db08da) (w 0x64c4d182a913fa 0x8ec12d82831712 0x14e454d8c1109f2 0x23be16e8d3084b7)))))) (q (q (q (q (q (w 0x197c0ce81c51805 0xe5436f490b8bf6 0x2ee41c782171032 0x1fc407834f18be) (w 0x25524bdc8a511fe 0xb0c49682c707d6 0x2bc08e83970c22 0xc9c18981c1038e)) (q (w 0x81c4fc8a1f071e 0x1fc407834f0726 0x242c3fa897b103e 0x17ec47f86c70cbe) (w 0x202c3d58813114a 0x205440b87c3033a 0x23fc03f8670872f 0x22d42fd865f114a))) (q (q (w 0xfae40a87dd141a 0x26741a48bb91031 0x11344a346718a4e 0x242c5f3895e9217) (w 0x12b425d84d109ca 0x264a496c8150ce2 0xe4c54e839b0626 0xc4e2398a1f071e)) (q (w 0xe1c2518b690f89 0x134426a856f0656 0x148c25684bb0a52 0xc4c1a4834b0a4e) (w 0x704496881f08e6 0x203c62f8207042e 0x22d41f5880d00fe 0x1b1c47d865f0e52)))) (q (q (q (w 0x17ec3138a0d11fe 0x202c3d58813114a 0x1f7440a819d1022 0xb740d043138a12) (w 0x204418983968737 0xc4e03b87dd0f86 0xe8c2b5822d0e99 0xb746024397872a)) (q (w 0x7142b58b150fea 0x197c1028207042e 0x151c1cb838f0d56 0x1fc408880f069e) (w 0x20644868815033a 0x1f7440b88110c16 0x23dc11889a087d7 0xb1c4ba89d3025a))) (q (q (w 0x2a443fa84ff0506 0xe6c485892f0342 0x127422686a70976 0x1f0c3ee8815033a) (w 0x2544486880f0a72 0xfac408860b1032 0x68603b87c30626 0x64c189cd2d0141)) (q (w 0x2e042718b8d003e 0xc1c1ca83a30e9a 0xe6e3e18393071e 0x17ec47f865f179a) (w 0x1fc0d08811114a 0xe5a1d1c0770f86 0x144440c83eb8a52 0x26945dc838f0d57))))) (q (q (q (q (w 0xd3c4528a0d11fe 0x203c256807f1022 0x1dc3e188170746 0xe6c5a18a468747) (w 0x189c47f865f0e0a 0x139440c88a50bf6 0x127422686cd145e 0x1fc1d181a11022)) (q (w 0x1fd2366c0770f86 0x242e3ee88ef04b6 0x7642c98b710fe9 0x2ee41a4852311da) (w 0x20442a0890b1032 0x34bc3fa490b8fba 0x25542bd82c70476 0x206c46889771392))) (q (q (w 0x264a4a3c44d0fba 0x81c0cd803b025a 0xca429485230382 0x2bfc52383910692) (w 0x13e440c83a11772 0x207c239894709ca 0x204c24e84091216 0x1fc28488110f56)) (q (w 0x1b1c47f84ad0f86 0x1894339865f114a 0x25dc31387050bf6 0x1b3425b881b11a2) (w 0x1dc3ee83a30342 0xa72366c077101e 0x229447f839b0692 0x17d21cdc5fb0cbe)))) (q (q (q (w 0x15ec6858593058e 0x1fd2485c23b025a 0x23444bb890b1786 0x242e40785391036) (w 0x15ec0b285990401 0x80611d812d0526 0x1e342bf88f91551 0x5940b6811d08c6)) (q (w 0x229431187c300fe 0xa4e3fa88d112ee 0x15441958a0511ad 0x186c34c8315086e) (w 0x80414980df01c6 0x204c1a8849d0812 0x1fc408880b0f56 0x229447d86230f86))) (q (q (w 0x189c38f85fb0ce6 0x203c2ed88d112ee 0x20641d08bb90722 0x1fc26388111216) (w 0x229447f881d0f86 0x38c01d40df9036 0xb1c160811d02ca 0x188c23989550aa2)) (q (w 0x165445288fb0d8e 0x8c411d87f5101e 0x37c40f85950af6 0xe6c25684b71036) (w 0x1eac40988d112ee 0x1f0c03f87dd1022 0x68403b86cd103a 0x189412d40df8746))))))) (q (q (q (q (q (q (w 0x8ec2bd87150ce6 0x1f342c98cb3095a 0x38c47787f481c7 0x1bcc40d8cb3097a) (w 0x24344a8860b1032 0x20443ee81a101be 0x1fc3e140df80ee 0x304c5dc86aa81c7)) (q (w 0x23f44d2880f069e 0x1f0c257807f141a 0x24e446387f48343 0xe5c29481f703da) (w 0x26941c78bb91032 0x203c1a78a0d11fa 0x68440d80e30f86 0x37c40a88171022))) (q (q (w 0x14f440c41a180ee 0xe441a483a10a3e 0x96e18782019982 0x1dc3e188111466) (w 0x2e545ef83b48527 0x37c0718293101a 0x12ec03b81a1102a 0x283447e820081c7)) (q (w 0x1f0c03f830f0f86 0x2962100c4bb102a 0x148440f85290b2a 0xa4e45288ff0ce2) (w 0x8c40ec8a770fe9 0x70410381930502 0x203c2fd865f0526 0x80440680f300fe)))) (q (q (q (w 0x206c25d80e3103a 0x6843e180df1022 0x160c2ea40e380ee 0x133c0c984e504f2) (w 0x22d412d84ad09aa 0x2834187829f11fa 0x24bc1da42019022 0x804406844d172a)) (q (w 0x1dc3e1829f00fe 0x1abc40c420181be 0x2e743a683950742 0x1f0c50688fd161a) (w 0x68403f8811102a 0x292a12dc0770f86 0x148c1ea85290b3e 0x119c1a4834b0156))) (q (q (w 0x207c2398a1f0aa2 0x85c0e08165125a 0x1fd41028207025a 0x31a413f82470326) (w 0x203c079856f1026 0x245431386d3101a 0x250450688b511fa 0xc5645286231442)) (q (w 0x160c21288e30501 0x17d444f8b31060a 0x2241708d470d4e 0x22ca044c0f30a82) (w 0x2ac1ea83e70b3e 0x287c2a884670696 0x1e34044881f08e6 0x204c096816502da))))) (q (q (q (q (w 0x189c369880f0ade 0x22943118a211282 0x34dc1624089901a 0xabc0ec89df05b6) (w 0xa0c04487f5048e 0x203407987c3062a 0x80440e807f04b6 0x37c3e1881101c6)) (q (w 0x2260d08077102a 0x23ca055c16d0f19 0xa7c22680f30996 0x20443058819093a) (w 0x37c044895100ee 0x38e0e28a928113 0x4544b58d4701a5 0x11340798b95060a))) (q (q (w 0x127422d829f07ee 0x2e520d0c0df0112 0x37c0d0849d076a 0x151c59086348343) (w 0x11b450085328403 0x1394100881915fe 0x22cc38f85930b92 0x151c1cb42018c4e)) (q (w 0x284a12dc3a11032 0x96c609431588ea 0x2544408807f101e 0x1dc3e188170342) (w 0x25dc55b8206872f 0x1654468865f1496 0xe6e40e881b0bf6 0x1fd41d1c90701c5)))) (q (q (q (w 0x8c40c9839b048e 0x203c0798c6904fe 0xc1c2138b468737 0x206c51a89f313f2) (w 0x8c41d143b5903a 0xe8e6368bcb0fea 0xfde0e286f71539 0x85c15f81f70ad1)) (q (w 0x11d610382050382 0x23fc28883eb071d 0x11d432b865d1356 0x2ee457e8a0687d7) (w 0x64c26b83eb1032 0xfdc3fa824713ca 0xa0c1da83a3095a 0x203c1a784730736))) (q (q (w 0x204424e80f300fe 0x6844a8808901be 0x205c1cb881f0f86 0x574233439780ee) (w 0x11aa1cdc3cb149e 0x148a1aac12b06aa 0x112c29f8a6b0e32 0x109440f889f0882)) (q (w 0x15fc2bd83c30b2a 0x70414984ad09b6 0x9fc1188193040e 0x17ec32f80f318d2) (w 0x203c4688977103a 0x5c01d42939036 0xe4409681650942 0x2f0c12d84370fea)))))) (q (q (q (q (q (w 0x188c3d588130402 0x206c45286c711fe 0x154c544403b903a 0xd2c294868f0a46) (w 0x10d42e28a4b0692 0x27cc2ca83b50aa2 0xa0c01d881f08e6 0x23ec32f871f0526)) (q (w 0x203c45285fb0c4e 0x206c24e80f300fe 0x1f0c408880b1026 0x20744a8808901be) (w 0x1dc1cb85090342 0x806124800a8077 0x96e25b85410d4d 0x206450f873f1771))) (q (q (w 0x12dc5758bb10692 0xd243638a1e8527 0x7b415b8b190cfa 0x8c409682930382) (w 0x207c68f8bcb0fea 0x12dc03f880f04b6 0x37c3e188110076 0x1dc1cb81a10112)) (q (w 0x1de48785e48077 0x452044c0270225 0x220a06fc4210832 0x21da0d0c60b0c02) (w 0x200a12dc803038a 0x5a43ca419f833e 0x9ec39686788527 0xe8e0738b2e872f)))) (q (q (q (w 0xed616089330271 0xfae3be81831031 0x5e421bc1730edd 0x5cc0b687648897) (w 0x11d601d844a82db 0x14ce24f84cb83fa 0x14fe43e86af1105 0x5ce0bb81730e81)) (q (w 0xd241a78b25102d 0x18d60f581568aa7 0x5440ab840301a1 0x19c601089e48cbb) (w 0x19f6404812d10a1 0x1a3e40481c510f9 0x1fe2353c5411855 0x27a355c78b0242))) (q (q (w 0x1c245cf46cd8116 0x310237bc21f0de7 0x292a384ca71189e 0x26f4425473f8a56) (w 0x15341bd8cd88f9b 0x238e01a811891af 0x26404f833f006d 0x23ce00d8ccc91df)) (q (w 0x34d2445c1fd1115 0x18341114907826e 0x226605e88988447 0x28222a8c6070aa1) (w 0x120c097490b845a 0x130626084f4825f 0x33da27ac30117c9 0x208c099490f8986))))) (q (q (q (q (w 0x14de26185368267 0x2b3a496c60112a9 0xb6c48549338c1a 0x4be2d6812e9217) (w 0x2ac219dc33b1669 0x8b417549478bfe 0x6f630081bc85d7 0x215a1e0c3010781)) (q (w 0x87c3ad46018a56 0x1fda4aac1c504b6 0x5bc3b9495f93d2 0x5a43d1497b8ea6) (w 0xc3c423497f8ec6 0x263620a8a4f130f 0x1dea4c9c3a51739 0x211a4d0c8390866))) (q (q (w 0x2a4d1c7990246 0x69c62b49b1848a 0x20dc21987789377 0x27a6689803493c3) (w 0xad2149c2930ea9 0x75410849f98382 0x28161688aba9403 0x68a2cec59d047d)) (q (w 0x18ec12086490002 0x130c60e4001831a 0x9540da8001097e 0x235407182b5040e) (w 0x26ac48a8001838a 0x4b431786331212 0x38e11880e28347 0x23ba0dac08119f1)))) (q (q (q (w 0x1632120c21103d6 0x5e440c42558802 0x18ee0d88b448c67 0x19260eb82dd0585) (w 0x442504c9b10581 0x5e40554a2f8192 0x29660bc88148157 0x29ae40b8995101d)) (q (w 0x29de0c6818f0afd 0x19b2549c0811909 0xd3c65f466d8796 0x14f45ba4aa9861e) (w 0x28265338a089563 0x20543fa8b931035 0x3046294a67902e 0x6140c18740956f))) (q (q (w 0x2aee25c8732830b 0x205c567c4af18c1 0x1242573c81b101e 0xd8c2764b0d93da) (w 0x16842cf84a3143e 0x22cc45586d31282 0xd8e23986271442 0x6f648482cd0379)) (q (w 0x852369c8ff1981 0x33c41784a1f83a2 0x2cc61ee8590965f 0xa9413f4b358492) (w 0x2d1e19d83bc9687 0x2825aac4af0dc1 0x1fb25b4c09b03e2 0x297a5b8c7490446))))))))) (q (q (q (q (q (q (q (q (w 0x14ac4004a5f89f2 0xfd4200858e96ef 0x34e06981128b1f 0x1f7237fc2f90dfd) (w 0x17f4441498f931e 0x305c4284b898c0a 0xdcc1ad4b9390fa 0x2e6e4538c16972b)) (q (w 0x15aa3e6c7cd1091 0x17fc4404b9f988a 0x5ac3a148818bfa 0x4b4233474382ea) (w 0x2f160968b9a9787 0x1dd25f2c8a71785 0x205a0b9c1731976 0x302e42b8be782f2))) (q (q (w 0x204260ec179101d 0x241460b4c2b9996 0x44115874c989f 0x31b60b5879298a7) (w 0x1e34642c1670edd 0x32ee0b887649967 0x332e09182d11585 0x145460b82ad1379)) (q (w 0x189c4d286c70e52 0x14ac2ff8cbd114a 0x203c16687cc855b 0x98e131884a8f9b) (w 0x1262666cd211945 0x2cac25b837f13da 0x33e60918ccc99ef 0xb34687c12d1999)))) (q (q (q (w 0x31b6636880e9a23 0x344e17f83010921 0x6143ba81810ea9 0x6161e18be48303) (w 0x343a5f2c49b1751 0x126c166890d08da 0x2e860ce8ba09a3f 0x12425e2cbc5102d)) (q (w 0x15ac2c6837907ea 0x8ac11885930a52 0x4415985e90bd6 0x24140e286250e52) (w 0xd3c60b8ac30d92 0x24342368c0b025a 0x2f14166849b17ca 0x241624d890d08da))) (q (q (w 0x2414561cc1d1085 0xdfc58649058936 0x310a586cb2b096e 0x1634124800b0106) (w 0x6d424883f50802 0x298a5e2c22b0b4e 0x1a540588653039a 0x169c24883e507aa)) (q (w 0xd2c01d81fd0456 0x2a745e1855106a2 0x2884452894111f6 0x14242b7846d0812) (w 0xf520e6c12d0936 0x93426780a50616 0x174c2c684ad09ca 0x12441f2840113da))))) (q (q (q (q (w 0xec1158bc50b4e 0x2a745e1834b0786 0x28844688941138a 0xa9c2b7846d0812) (w 0x112c0e6881d0936 0x202c40888151752 0x2c344868d1f1026 0x282a052c49b120a)) (q (w 0x29456141cd86f2 0xdfc4e540a58936 0xaa40e6490586f2 0x2f450b4a0b86e6) (w 0x5e440f4bc5800e 0x126c68fc85f1887 0x205a052c0a51a43 0x25046668c17059a))) (q (q (w 0xd3c1564ccd9442 0x33360968ccc855b 0x2944408d2588da 0x34b452187cc9a5b) (w 0x290e052888108da 0x283a168c2d119f1 0xe8457f873f0b76 0x10fc2f081ba99f3)) (q (w 0x2bfc2a88a47086a 0x205440884e70742 0xb3c3d5880b1032 0x1c1438f8d0f059a) (w 0x2204452862711f6 0x20740de8a209a5b 0x126c5868d2d10ba 0x290c052888108da)))) (q (q (q (w 0x1a5c1858356837b 0x16845958191108e 0x17a417d839d0a52 0x23fc59b89330bd6) (w 0x28844528689124e 0x208c284846d0bf6 0x220416687af108a 0x6f4407884f1096)) (q (w 0x2c320dec0a51486 0x349439a8cf716a6 0xcc4450430b837a 0x298c1f380b107aa) (w 0x7040968bc315fe 0x206440a8811095a 0xd841b9851f0a46 0x124429484c3059a))) (q (q (w 0x164c2008a4b0bd2 0x349424d8d1313b6 0x23444a08927138a 0x11b4204830b1442) (w 0x6f60de80a50ade 0x144424b8307167d 0x24fc378896f17d2 0x14ac1d087290e5e)) (q (w 0x2372185c34f137a 0x1dc60b43d5817a 0xa7c63440778a56 0x17fc301881887cf) (w 0x29605281bd0d2f 0x12b431280e30b15 0xd3c60b83f70d92 0x126c56140e3825a)))))) (q (q (q (q (q (w 0x1d8a052c0a5037b 0x29469043f782ea 0x1cbe5c48888814b 0x1dcc407817b0f25) (w 0x2514168878c8e6b 0x23760b58cba9143 0x11144a28d111141 0x294223846d0e6a)) (q (w 0x217239ac0a5139a 0x3332450c81d02f2 0x2c342368a43921a 0x2cfe39a8ac30e6a) (w 0x2b0a300c60110b1 0x24346874a439486 0x1f7413084d49713 0x2a742518c69070e))) (q (q (w 0x250447d89c50462 0x22944688a630506 0x205409683631442 0xb343d5880b1022) (w 0x12b40e0890d1712 0x11b4450851f0a46 0x117c1b9837f084e 0x11b45218ac307f6)) (q (w 0x2941fd84911a26 0x210a130cb3f0e6a 0xd8e3b9880f0306 0x1134225844d1855) (w 0x986052873504c2 0x281a131c26310ed 0x5ec3d1445f869e 0x111c4e68783103e)))) (q (q (q (w 0x347a052c261014a 0x2062052c0a504c2 0x2042130c9491602 0x2a72251c0ab0d06) (w 0x84a341c8571972 0x33142fa47358456 0xa042c18cd711da 0xec07981a71376)) (q (w 0x229c34149498936 0x1c0611587008d07 0x17c04082270131 0x109407680f10016) (w 0x28844a08bc30786 0xcc01d84a3062e 0x2ea44a886830896 0x8ac58a49bb8936))) (q (q (w 0x3240768112939b 0x89c61f800a9487 0x4642128bd10632 0x16445218b7b01e6) (w 0x28844a08bc30786 0xec01989bb0972 0x11b4341844b147a 0x2ea44a882a7014a)) (q (w 0x126c561849b0946 0xdfc2d284929377 0x27fa249cb2b096e 0x11b459585ed030a) (w 0xbfc3d24185814a 0x2c0610e82f08f4b 0x14d259fc0810015 0x10d45238a9d0696))))) (q (q (q (q (w 0x2bfc27387050d8e 0x207440c8627114a 0x29640bc88131016 0x273629c89cc8a6b) (w 0xc6404181930059 0x78400584d1198e 0xcc54f8523095a 0x16241c38a808633)) (q (w 0xc6429485ed0aae 0xd244e68859112a 0x27145e18a9d0786 0xcc52187050d8e) (w 0x189c45288d10076 0x6140b888550eea 0x11b4421885d1022 0x26ec1828ba912a2))) (q (q (w 0x126c251848f091a 0x17b403d4185814a 0x14d459584b71292 0x3074225803b139a) (w 0x12341828325030a 0x25445d484a3091e 0x11b44dd85090936 0x61605285db054e)) (q (w 0xc66305860f1031 0xe1e21083d511ed 0x210a246c49b0945 0x44299885701c6) (w 0xb844768a7b041e 0x12e42c5807b04e2 0x11b42468a3d09fa 0x16a42e9892f054e)))) (q (q (q (w 0x38e24d80a5030a 0x25d41b989d31a95 0x124c4ed853917e2 0x353424d85a90f4a) (w 0x614497838701c6 0x21da071c0a5054e 0xaca0c2c87b0c0a 0x110c4884387825a)) (q (w 0x110e05280e30946 0x307c42c898110a9 0x1dd414d8683165a 0x2544213885d1022) (w 0x28f4247889f0896 0x29407184a50886 0x123c44f836308da 0x38c05284a50886))) (q (q (w 0x29451e844286c7 0x29607183630892 0x25144448609103d 0xd8e24d849481c7) (w 0x1b52221c8dd1965 0x1cfc4fb89ab0b26 0x207a224c34f1442 0x1cba247c7a302d6)) (q (w 0x284c43e44939102 0x1d41c944958f46 0x14d640b874d069e 0x1a0e4288603101d) (w 0x11941a78ae90f35 0x1cbe0b4874c8dab 0x1fc40a8ba10fb9 0x23763958a828f4b))))))) (q (q (q (q (q (q (w 0x1fea12ac3f504a9 0x126c476c7f502f2 0x74416148f7814a 0x25260d48b5a928b) (w 0x26ee48182db11b9 0x23dc5d4822b1292 0x27924e6c3630936 0x33b24e9c1ab01ee)) (q (w 0x290e463847100aa 0x20440b8803b0ee9 0x29ee24d84750936 0x27dc60549cd939a) (w 0x38c39983c30936 0x273425c89ed08da 0x2a0e1758ba89503 0x12e44f68a810936))) (q (q (w 0x23724e6c1bd139a 0x216246ec72b19da 0x2a0642f88570892 0x207c40b84491031) (w 0x11b4540817901c6 0x2a064e6849b01c6 0x270a596c42113c9 0xe84378870505d2)) (q (w 0x104627870496b7 0x194c3e081cb1386 0x281c28a84b30dba 0x14ac1d082d316b6) (w 0x200c3fd834f0616 0x20043fe88090fea 0x72e0fe84c70f52 0x6a42128021143d)))) (q (q (q (w 0xafa185c9bb0636 0xc2c2c382db03a2 0x161e1138ba88617 0xe0416d81d103f6) (w 0x72c1858a2d06fe 0xc2e236856f0936 0xc6e18d81a909c5 0x11b40e5830b1376)) (q (w 0x126c4e680a50ade 0x217a0e5c3631502 0x112c615430b8c02 0x72c329c03b0703) (w 0x5c43b941cb8936 0x210c67c884e9377 0x72c0de49c38936 0x21244e1884a837b))) (q (q (w 0x11b42498a8110a2 0x2edc40f41cb939a 0xfac42c44938d2e 0x270e319885887d7) (w 0x124c68f8c0b0892 0x112623689cd0936 0x283c49384e90f89 0x21144118a2115fe)) (q (w 0xd841d0852b0bfe 0x11b424d84911086 0x21442dc89ed0ade 0x211c4e6884b1092) (w 0x6f425c81cb0892 0xbf43308224837b 0x8960bc87f48397 0xbf61bf8373126d))))) (q (q (q (q (w 0x24a453f870b04d5 0x1572224c8550fca 0x6640bb869f0396 0x1f742a883a109ce) (w 0x207c409880b102a 0x23ec0fe844902f2 0x187c3138705114a 0x228407188d1138a)) (q (w 0x12b41188ab11386 0x27b41fd8cd50b1a 0x12441f283f50802 0x11b424d8b0d05fa) (w 0x1d620ccc8f7037a 0x35c13441cb82ea 0x35e468861f1452 0x35c3f281830ed5))) (q (q (w 0x263c4c540d795b6 0x187c06b88150fba 0x163411880d791a2 0x241424883f50802) (w 0x344c0cc80110076 0x6f424d8b0d129a 0x2c41a882428893 0x119c234800d05ee)) (q (w 0xb4c160811d1206 0x8c40c6856f058e 0xbc410e83ea8163 0x2042058cadb0162) (w 0x1a1c68f80b1086e 0x288431380d71282 0x11b4008803b129a 0x66447b8363014a)))) (q (q (q (w 0x11240de849b161a 0xfd42008cd48163 0x12441b98aae81af 0x2c40de819981ae) (w 0x1d2a058c8f70936 0x2df442f424382ea 0x2f1c69e43eb8342 0x100c200858d0496)) (q (w 0x77c17e849107ea 0x11262008ca8886f 0x85c2fd865f1831 0xdcc29181c1039a) (w 0x2434224849106fe 0x1c645578a2c8893 0x10dc01d80110892 0x126c4768d1306c6))) (q (q (w 0xd8e05281bd0162 0x1244516840113b5 0x5e461544379a26 0x70448687a50893) (w 0xbf4291803b0022 0xd8c21b837f06e6 0x2c3405880a511da 0x23da052c49b037a)) (q (w 0x2940de849b0332 0x1d4a052c49b1586 0x5ac3ee40b182ea 0x1fc10241998f12) (w 0x23740418c00837b 0xec22442df85be 0x23dc2458ba905be 0x11d217ec0a5091a)))))) (q (q (q (q (q (w 0x20440bb874d05be 0x23dc246848b05fa 0x15446340a5814a 0x5ac3fa417788e2) (w 0xbf604c8ba885bf 0x2a1b1c3b70e85 0x3d61408bef01ea 0x9dc00580210429)) (q (w 0x8464b4437848a 0x13a664c86448893 0x154644386031035 0x13d627a81f31731) (w 0x13d4488854715c1 0x84400846618aa2 0x1d603880750e17 0x24442d78a4d0be5))) (q (q (w 0x19844f1844f0762 0x29b437445518aa2 0x2054267819d01ba 0x2f5c3b7880d0fba) (w 0x37414686208cc3 0x1e0c62887f310ea 0x37633086031082 0x34461781590885)) (q (w 0xe406e86d90492 0x7bc0f882a90452 0x11543238459088a 0x174425c84ad0462) (w 0x15ac54d856709ca 0x16244f189cf0a92 0x337442040398b1a 0xa36368841081bb)))) (q (q (q (w 0x2052310cc5110ea 0x18843018bd7051a 0x12e45b184e501ba 0xa362568445084e) (w 0x273c14685491535 0xf0c22a864713c6 0x180c3ee40398072 0x180c3c1428d8fe6)) (q (w 0x180c40a46218ede 0xe4346464790ea 0x11ec6654039888a 0x1b460b7874c8cc3) (w 0x15242b346e98ede 0xe42e589e3139e 0xe44f184aa8073 0xc3c35283928073))) (q (q (w 0x1a944748b328d4b 0x1a96256834906ba 0x1c6629e82a90ad5 0x1882352c4b90d4a) (w 0x39c06c828d053e 0xe422784aa8f4b 0x18840b886d08f8b 0x163405b824d053e)) (q (w 0x18862d585d7080e 0x1c403f8193133d 0x23f445a8b9d09a6 0xa32368c30f072a) (w 0x18841188cd514d2 0x1ae420b83c30b1a 0xc3c3d286d10cde 0x159454880dd0c8e))))) (q (q (q (q (w 0x126c3e283b7149a 0x174c2eb84e50506 0xe42d58ad3089e 0x1a944f640398aa2) (w 0x284c3c6428d8932 0x125624a8603102e 0x4429a860312fd 0x1b14175822911fa)) (q (w 0x191c1878683092a 0xc0c0e68a0b01ba 0x374323846d051a 0x159c2d5864e81bb) (w 0x13e406e428d8ba6 0x13d45a9828d09ca 0x154424d84a7094a 0x246420b40dd8072))) (q (q (w 0x278c27a8910851b 0xe601c80dd0906 0x6cc61f80850425 0xeac2af8a9e892b) (w 0x83c68e821089eb 0xd3c66788388a6b 0xc3c57487988aa3 0x149a310c3cb18a2)) (q (w 0x7ea323c1df18f2 0x17c0a9464f83a2 0xd3c0e289008cdf 0x11be237890e8d07) (w 0x83c5e981d50979 0x206a352c2271292 0x1a432746d182f2 0x151c546464f85b6)))) (q (q (q (w 0x23de08e8c8291db 0x10b6303842d115d 0x181e089888f0145 0x2ad2457c3070829) (w 0x1d7a47dc603059a 0x2a22480c81b02ea 0x7dc0ad490580fe 0x2462a490f83f2)) (q (w 0x24a64a489029233 0x60e0c1803b0efd 0x12ea4bfc4eb0955 0x60c42d498b834e) (w 0x267e527880e8307 0x326a4e6c0811801 0x25042354a6d848a 0x2a261388c949503))) (q (q (w 0x26c2558caf908d5 0x2ad613f827b034a 0x2f5c586c1a709c5 0x14cc4084b5b860e) (w 0x2a7c24385f88a67 0x2fd4395864696fb 0x29f60d58a7c8c8f 0x13d2146c28d02c9)) (q (w 0x30442b4856b0976 0x11b42ee89c089eb 0xd3c28a84650a52 0x203c1e5868b102e) (w 0x1bd440d849b101a 0x177616181c10d86 0x159c2e682290e11 0x2352345c56b1536)))))))) (q (q (q (q (q (q (w 0x85c114801119e6 0x1a2c1588c05162a 0x17d42d788110632 0x1bd63fa8951121a) (w 0x323c15082290075 0x14da4e0cc05162a 0xa1e3b782870522 0x4401d84f714ce)) (q (w 0xd845058229102e 0x2a6c5cc8815060a 0x16e43ee89c10ad6 0x202c3d588130bb6) (w 0x204418c860b1036 0x24342fa85af0bf2 0x2052148c7f512a2 0x205c26e81c515ce))) (q (q (w 0xcf419987f5097a 0x301458a82290022 0x25442fa82910d16 0x14de4088319121a) (w 0xf0c1e584251019 0xd242708a2304ea 0xaa425684bb101e 0x323c0f38537133a)) (q (w 0xccc4478b15067a 0x206c148868b180a 0x17d42c988110632 0x24342fc846d12a2) (w 0xd24679838e8523 0x205c11482a90022 0x197c47f8b150dea 0x1be41ca82b1180a)))) (q (q (q (w 0xc64148868b0df6 0x17d42d78bf11022 0xd72148c951121a 0x32ac5ef82a90d42) (w 0x2fc46028379162a 0x12ec5ef45378bf2 0x14de5f885371536 0x15ec38986c7182d)) (q (w 0xaac15f811d0462 0x2054257880f03ce 0x2fc440d856b1536 0x17e423685f50b26) (w 0xc641488537102e 0x14de4a8890d1022 0xafc1f082731911 0x2c5464781e70556))) (q (q (w 0x14dc6028333111e 0x2fc440883190522 0xa464a8890d0bf2 0x1fd427b82870e21) (w 0x2c44008803b102e 0xd840f382291416 0x2a6c5cc8815060a 0xa443ee89c10ad6)) (q (w 0x17e440d85930b5e 0x25442dc8bf10bea 0x1eac409890d0bb6 0x204418c860b1016) (w 0x189408f86e4850f 0x205c257857b0e2a 0xac440d8d270476 0x25442c985af0b52))))) (q (q (q (q (w 0x47e4088319121a 0xec5af8d1d041d 0x17cc44785d70542 0x7a4163825f023e) (w 0x205416e87f503de 0x25444088319154e 0x243414382e10f1a 0xa7c0be876e823f)) (q (w 0x20442f9888f0bae 0xa1c170878d12a2 0x5f608f87dd121a 0x1b9c47f8bcd071d) (w 0x1d440b84af09a2 0x31043a68d270326 0x16a42e682b11036 0x47c3ee817d0b5e))) (q (q (w 0x2a9c2b4881509ca 0xc640f481ef05ba 0x243414383951022 0xc6414388ed12a2) (w 0x128a03ac90d1022 0x2e6448685f3147a 0x1d4307860d10b2 0x5fc3ca411f92a2)) (q (w 0xc141758d470eaa 0x25445cc811f0b5e 0x183c3068859121a 0xac45d4411f80ea) (w 0x183442c85af02fb 0x183c4a8890d023e 0xb84251407580ea 0x243403a85f5023f)))) (q (q (q (w 0x18342a3885880eb 0x5fe48680751022 0xa1e18384dd17ad 0x1d40bf85470631) (w 0x12b41434075921a 0x2f5c5aa417f882e 0x12ac03a4291902a 0x4b409088cc8557)) (q (w 0xf8666080108633 0x1b7a27bc3cb08d5 0x2b8229bc0750952 0x12a425285370ac2) (w 0x1cc629453780ea 0x147c1a481b91982 0x12bc40b853b09ea 0x1ae447e88b5099e))) (q (q (w 0x20545eb84bb0822 0x13e44e787c50796 0x203429b80e301ba 0x109c272880f0936) (w 0x6e603a84a9094a 0x172c4e7854b0be5 0x12940dc82610926 0xf2c14841b980ea)) (q (w 0x10f440d859309fa 0x152c41985f7102e 0x126c40681f70a82 0x9842728075101e) (w 0x28c39742918926 0x1e341a281f303f2 0xa442458911094e 0x28a148c49300ea)))))) (q (q (q (q (w 0x1b8229bc1ef03ea 0x12ec1e58a9f13b2 0x17d45f885931036 0x2f5c0b4874d0a6e) (w 0x1e3427e8345102a 0x122c4888487094e 0x1d4407849b101a 0x984249829109ca)) (q (w 0x158660a846a82d3 0x1f0a305c80f14d6 0x205c20b81c516b6 0x12b413d852101aa) (w 0xad42bc87dd0462 0x245c4bb86e5070e 0x182c36486c30c4a 0x173440d87f50796))) (q (q (w 0xb740f483190b26 0x17e42f98a91058e 0x124c34b829102d2 0x203c24d880d04c2) (w 0x1cbc3c6416980ea 0x23b417083b70523 0x1cba18cc0750bf2 0x244458a878d045a)) (q (w 0xc6603a83190916 0x58c40d438782d2 0x12e4362868d116a 0x13ec509881517ae) (w 0x120c48885ed0f1a 0x203c24d846d0916 0x14e440b84e500ea 0xaaa0b1c169070e)))) (q (w 0x5a41c381630abe 0x34e440b41638372 0x13942c986e1095e 0x2f5c40a880d0796) (w 0x3742b784bb0936 0x5a40b180e309f2 0x203c09687f5023a 0x2ab80ea))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4036862325767564787853464871448049601174781966),(1,14647012050793696149510),(8,1425454),(10,7708172398800220013494626989596701),(28,1121528813466951794),(29,15033811097),(30,8301953677456122576942),(40,1062952877964779659),(58,1835137),(59,316950433269073898224441057306),(61,1099011914909302966),(67,11678122127),(68,7969745625102869921927),(82,16309264599),(83,14362820694),(84,123709554401361),(85,1278049),(86,282270278373146871828672757766),(88,9664413761),(105,65289816381322892860866696),(107,1094496219781619895),(109,7969948304129068834952),(110,9298280541963080966258),(111,968389930710671508),(113,16913465473),(116,118477903405421912725274630),(122,7932924208295196278922),(130,9150404801458388541468),(143,16980377789),(146,14351864159359312551942),(148,8154397742011788673160),(151,139104530211029),(152,1085489020795486384),(153,27202970889757340920266758),(157,12483526811),(158,70370489188366),(167,121508719665298),(177,139103858335808),(180,131957032755264),(182,10470228065),(185,15033630864),(187,1094478076094898315),(190,132506185269457),(191,846821112464390124268190957590),(192,123155504037953),(193,1089994266803847233),(194,1117024664687747178),(200,1819509228529057826),(202,623997043402050974995499638963),(203,255045873673483133110011969546),(204,12215091254),(207,8855274904080005603375),(208,138554572284001),(209,5821333838919515698717910599327758),(218,1058442681200550027),(220,128107668316224),(221,113652604392412726822567977),(222,166029477404710),(229,126453501706305),(230,132505983885488),(231,1342130966965346314),(255,3288653839),(256,1094475326778589318),(268,13208413754460270772311),(269,1062978718367301770),(273,1657386792259166225),(274,12483043386),(284,73450582433781526690152601),(286,9187564044322335940742),(287,11289668611578937106450),(288,6494042127453167665286),(289,102264245592122),(298,133605495578802),(301,8855491099955487432747),(304,16644964481),(305,12766227891567956033595),(306,752171509736661034),(307,8892389116998885998797),(318,4722884453457749278807),(323,1044959372725772352),(326,3210102802479558344718),(328,10470162496),(329,123155772473440),(330,1094477526137757862),(334,15772434634),(340,15772238001),(341,1103510010467975195),(342,4612194984015327617083),(343,1094503914685292727),(344,132505379938449),(356,1040432130444902538),(360,73446966471072129072193565),(367,12482723869),(373,136905372631185),(375,6936782002369686823057),(382,1008903083084841096),(389,9298240005718076661856),(393,747778653221185014048957448206),(394,1558304301452582941),(396,1139543212714631232),(397,1040455773166362759),(413,1135044011537080521),(426,1558304301049856011),(427,100957481266341228285886534),(433,1085491219281444929),(437,282281160255261593010564563010),(439,129661279064764051601571852),(442,129207784546474),(448,1835160),(459,828762948696744074),(461,104584701487576381735501911),(465,1396214296614469687),(471,584374197137547170310356443276),(474,846779546229506194),(477,616566985868155841590272065680),(479,131956429430928),(480,123159598211216),(484,120958158610580),(489,12470404365078758055954),(490,102266997989527),(496,1504297939966287946),(499,1121514516997619865),(500,1072109273214080733941170888747),(501,138554573062273),(507,138548129792065),(534,544988887400505424),(539,56524034381555443589898378),(542,1139547609688015048),(543,2535581007851665260734022372622370),(545,1278104),(548,824254950485975175),(549,1245281),(553,9187437916593593720982),(557,1121523314298642585),(559,13356005721448725102683),(567,307042076882505450743671619650),(568,1094478076094898330),(570,15033811041),(574,138553498763357),(582,1761436),(583,16912711804),(585,16913399937),(586,8486322025807343648902),(587,13577366650333239771233),(593,1835164),(600,194620672491619),(601,194621209362531),(602,194621209395299),(608,36271648864101102147403810),(613,15033180207),(628,102816082608267),(629,123709622419609),(630,299613227610234533880162320418),(631,8634098644228005576842),(634,75264561580639609889235120),(635,12765664862997775466522),(646,63145347830456800377835441619514777626),(652,2809984),(658,1139547611365736648),(665,15032909871),(666,1035927981665935530),(667,114361894051976),(671,9298095841595022508138),(680,827014676889547573699134709774),(681,1094501709151559744),(688,12766205348829398188058),(696,792719855811936392),(707,15033835695),(711,1094498969097773234),(718,757657087291571744494617780242),(721,13724918087124272185396),(722,1139544311555875029),(723,1085496716571312273),(734,63145794043468081231188187460934246448),(750,1039942781313687728694250971200),(751,995412625906122888),(760,134706416558269),(765,3539072),(768,8855491120847081283680),(771,547222695745580433061920735368),(773,1558349380422467610),(776,14351864145614343323654),(777,117658213859393),(778,14499438098204019736582),(779,1747451634491129890),(780,14942159955973048975366),(781,15089733908562725388294),(782,1842027226665910306),(783,3449143),(784,856730677998323770544490209351),(785,3514655),(786,3547451),(787,3383424),(789,166029410197518),(790,130304745889946),(792,2547999),(793,16107044961),(794,990895283591422106),(795,130307900326090),(796,3350817),(797,69520134534379144305860742),(798,1612345298024849446),(799,1805998429646946338),(800,3187043),(801,14352026286197521571846),(802,846779546028261515),(803,1058470169864003759),(804,139100771532939),(805,139103993299131),(806,936845490053587086),(807,8707705472689995227281),(809,1835182),(810,1040432681274704047),(812,576496490458316848),(813,111829881506892948957519927),(814,6936682921528885657740),(815,3547439),(816,4612095886679368613917),(817,11437526296992653131814),(820,828762948562706598),(821,117659959230487),(822,111829881547431942942285874),(823,8117274542246028517515),(824,8965959893569615552647),(825,3547447),(826,139104395952315),(827,576493741612089370),(828,824242854582894726),(829,828762948562706567),(830,138550948364315),(831,14020088512500852293692),(833,32342123342433154566053902),(834,11806479192865622130736),(836,3547457),(838,1099011914909532372),(839,9298212957725321977899),(840,3320792277422692532264),(841,129758144512189),(842,15052993570294320398402),(845,14942313105852063088706),(847,1657393389933232205),(848,1090000867430719627),(850,8929264580848835149969),(851,139103993036893),(852,12322906983029065572432),(853,102265050841115),(855,132506923434129),(857,576511335945814042),(859,8523350641186648252554),(861,3514711),(863,262473513392659556898819031050),(864,9187564043226314358984),(867,3514715),(870,62870636657580721998741638),(872,16241279073),(873,1932100870829850671),(874,104580717175522187203534930),(875,122408203798455938494070850),(876,8966153550553824026798),(881,116560246309013),(882,11585073225236054728730),(884,10201727040),(885,138554908754137),(886,8633913996085943459883),(887,824254950284607626),(888,3383659),(889,576522881690107921),(891,576522881690099729),(894,183632065593358),(895,32040297801453765893636102),(896,1085494517279613073),(897,1135044011537268920),(899,13651153631026661179442),(900,8929260061856649109678),(901,96768432914478),(903,1053908840372183095),(907,183623811121175),(908,132506923434186),(910,4722776358269995270214),(912,3449209),(913,13872496542763753201752),(914,136355549880537),(915,4722848424660730306640),(917,846779546028187787),(918,101167352135815),(920,1013430876934668433),(921,9298276039463033012434),(922,1085463728604979342),(923,15772434619),(924,247615514018863101733507317766),(925,576519582752784426),(926,576509136654090262),(927,4722929496602325114972),(929,10470162497),(931,1044962122311057582),(948,8929061901822569136274),(963,1288079525166628878),(978,9298280511170312593431),(982,102815746990219),(992,123616834470152191827386402),(997,104580237375507793432764445),(998,114856808354456190638047291),(999,74962367014719950362837190),(1001,7626800096939074717809861051875424),(1003,1121529913046376658),(1049,1139547611231649980),(1055,127558852329543),(1088,136355549028477),(1093,131951059410991),(1094,1121529913046393045),(1095,14832836817),(1096,1094503367748329685),(1097,4722884455657577725994),(1098,9150621011627119288416),(1099,119311240405195),(1100,103366643605651),(1101,103366643826715),(1102,1094503917638443206),(1103,119311441690777),(1104,16644833400),(1105,2028466291749516060052333485178886),(1106,3506304),(1107,2842752),(1108,2351232),(1109,576527279736946744),(1110,113643749955257344492838937),(1111,1540340479873966102),(1112,247613398103517356856889901090),(1113,576527280542253112),(1114,3481959),(1115,544999334170386520),(1116,586854611351677453964606570566),(1117,576522881690370096),(1118,71334740879533037279838348),(1119,3547423),(1120,1058448728514674830),(1121,828762948495417479),(1122,103366643761179),(1123,1094478076094898346),(1124,2547840),(1125,2482463),(1127,15906332826),(1128,3440768),(1129,576517933821083686),(1130,11142315338119512449038),(1131,9298240007368015487118),(1132,1044962120431952007),(1133,1094477525801844870),(1134,8965964399368870273158),(1135,109962371137673),(1136,109962371203209),(1137,65289373785565913397985414),(1138,8560077448862814265434),(1139,1062978716488294539),(1140,132506923163787),(1141,1540294300318351379),(1142,139104395854013),(1143,6493938540813246103686),(1144,2028478672963555933725056765018140),(1145,14026924169),(1146,1121523865665077401),(1147,102815746990107),(1148,851266649557827642),(1149,20771641885506027784754795814830170146),(1150,3481935),(1151,3514703),(1152,16241524850),(1153,102814874558598),(1154,166037731803183),(1155,12550643851),(1156,3416379),(1157,1085496715363197073),(1159,130306893127828),(1160,139103322218696),(1161,1040432131049119914),(1162,3481903),(1163,3449175),(1164,96768768565387),(1165,963870386218524806),(1166,576487143736918030),(1167,129207784259722),(1168,96768768458891),(1169,1558366973212573755),(1170,1040432131183337622),(1171,3416445),(1172,69822365957758154433585297),(1173,1121496924475826326),(1174,563013731606028348),(1175,1139547611231617208),(1176,76473745672679621185970321),(1177,4237577169922119083631047376055497164277121058),(1178,1058448728581857446),(1179,1062978718233223343),(1180,13355929156955450859567),(1181,1139547611231699122),(1182,1094504467595583658),(1183,3383631),(1184,3416411),(1185,2842967),(1186,103366643802266),(1187,563012083009585200),(1188,1040428282691068039),(1189,8523413693229625106566),(1190,138555109933185),(1191,136355549806721),(1193,126455515504777),(1194,594281947880267333963476230187),(1195,1044962120432017583),(1196,1040432130981970062),(1197,1089997560506671187),(1198,1134992872366907451),(1199,9150548933144977547322),(1200,133046746112064),(1201,576491542320398361),(1202,13208413754460270542886),(1203,8634085096041432768608),(1204,1117025214578606256),(1205,842274297670213779),(1206,990889235337871500),(1207,3481969),(1208,576527276448301081),(1209,123709286932626),(1210,15772238013),(1211,3449203),(1212,576510784109502514),(1213,10201727066),(1214,5050894460773731803735194545209366),(1215,1013430876397731993),(1216,4722911480553876947000),(1217,16624574905800796888285198),(1218,16617195854582279560451134473835200518),(1219,126449877704775),(1220,3416435),(1221,1089995916675768487),(1222,12618608837559453409302),(1223,1116992773347082297),(1224,8597223194669492920498),(1225,12322934004626560786446),(1226,1558304301049856026),(1227,13208332681419566800943),(1228,129207784136843),(1229,129207784038539),(1231,12618090908758831530006),(1232,8634040080387332194393),(1233,1035913683047768091),(1234,3481963),(1235,12685009038),(1236,1094503917571121322),(1237,3416427),(1238,100953939833753197487767566),(1239,139104060145781),(1240,842273747645841542),(1241,4722848401019082522671),(1242,132506722107501),(1243,1612416766616289350),(1244,1080959577744744497),(1245,10201284673),(1246,14020088508102268911676),(1247,132506923581627),(1249,16107962480),(1250,3449191),(1251,121510599164104),(1252,8560262096448073392192),(1253,9150670557827942711496),(1254,102816082436235),(1255,136904298930380),(1256,1062942976655319104),(1257,8966158069546815512711),(1258,9298280542513307254996),(1259,113643749955257344492765209),(1261,9187577558973267247304),(1262,1914089222441615402),(1263,8486326530506415587462),(1264,8486466127797655748697),(1265,132506252378321),(1266,1094477526070509718),(1267,1094477526070542490),(1268,1085464276884332678),(1269,119311374540934),(1270,133605831188693),(1271,100957333674372041076719688),(1272,1094498968359362743),(1273,563016481593032760),(1274,576511335945879578),(1275,576519582350270546),(1276,1414224295265525786),(1277,1558304301049856059),(1278,127007620407462),(1279,1099011915513651410),(1280,129204428857486),(1281,1094477525197996179),(1282,1414199006430904349),(1283,13356005721448725102666),(1284,6936818045462168944774),(1286,3473536),(1287,563012083009781840),(1288,132505110650929),(1290,16175136976),(1291,69521204589670402100478086),(1292,8965941876972687024262),(1293,1040427732666998930),(1294,7674746351355872551052),(1295,102816082608270),(1296,3408000),(1298,1099011914909311159),(1299,8966176068551893532811),(1300,576491542320398358),(1301,129206375235754),(1302,136903762043084),(1303,6789108968389319221384),(1304,8966176093294126874824),(1305,2744448),(1306,70373710807054),(1307,13355924648406880313355),(1308,9150666051479267909830),(1309,129758144512221),(1310,139103053611165),(1311,1292563883072307222),(1312,576493741612023834),(1313,8965964399369407144070),(1314,4722884447410435317786),(1315,1657386792527921249),(1316,576529479565672508),(1317,576529479565672540),(1318,9187577559523492823249),(1319,12618090910408166268950),(1320,12618090910408166268998),(1321,576517383058546710),(1322,1121523315976626377),(1323,576509136654090295),(1324,15435874401),(1325,1058456975657287850),(1326,157231907782663),(1327,9187564043226314383574),(1328,4722929492202868973627),(1329,576493191252230170),(1330,73752592536779443454320793),(1332,1396163716999209010),(1333,1558374119434092570),(1334,842273747041968275),(1335,136905372786896),(1336,1035929081647349934),(1337,123709823778905),(1338,136903761952921),(1339,203417369329699),(1340,1044962122311319752),(1341,1761454),(1342,1040455771018903687),(1343,13208413754460270772294),(1344,1878051077896093722),(1345,136905372729556),(1346,16980541660),(1347,7969817682696907849863),(1348,6899915550115495207051),(1349,576510784109502506),(1350,132506990543037),(1351,1121530463808970968),(1352,1139547611231781084),(1353,1085463728873414795),(1354,1121528813870317752),(1355,12550815898),(1356,247613398103517356855681761295),(1358,1558296054712582203),(1359,129758144512204),(1360,1094503916228755635),(1361,9298276039462093471922),(1362,1139544312227045589),(1363,136905372786877),(1364,12322906983029065572399),(1365,70374113460238),(1366,1504258906229702730),(1367,129206375235771),(1368,1670885495037050906),(1369,9298280542513307295960),(1370,6899911046515867697290),(1371,133605830647955),(1372,101167351906343),(1373,76171477315285565692346578),(1374,1540287703315832914),(1375,1612345848116297815),(1376,132506654998729),(1377,1835098),(1378,8117337594290481823883),(1379,133605831123122),(1380,76171514204273961841959128),(1381,103366642786331),(1382,9298280542513911234761),(1383,13355960682153648021546),(1384,70374113493006),(1385,9187573055923462873301),(1386,2028456387322249135360833805762570),(1387,2535600816102142132265419658395682),(1388,1558314197728321565),(1389,1116992773347090489),(1390,8458366497383761163934009743867930),(1391,2028466291749516060051783729364998),(1393,1562797455048327190),(1394,12765664871794137030715),(1396,1558314196654506013),(1397,1094503917571096746),(1398,792729753094414482),(1399,1932092624492707862),(1400,2028466291749552949036331521163270),(1401,247615514129584100224161562642),(1402,15385161086953331720252),(1403,1139544861915709645),(1404,3039579),(1405,8117522258917835604108),(1406,2974031),(1407,62128917282904),(1408,96718788444595699669467183),(1409,183623811153947),(1410,139103993299146),(1411,562985691509047338),(1412,15089733922307694616582),(1413,139104060407985),(1414,1040455772025577647),(1415,114852675792886373922201692),(1416,1089974476467519658),(1417,76171477315286115515269330),(1419,12619077197077225750535),(1420,1094504467595583690),(1421,183624683593798),(1422,117269494144196338226946082),(1423,14942272563556993163270),(1424,132506990739645),(1425,1630361895557636173),(1426,133606435250378),(1427,127008761258150),(1428,2028448957264014187361744988528646),(1429,1094504467595583709),(1430,8966086009753754329254),(1431,511845830827585578781057061702583154311216),(1432,1094498968694833299),(1433,1425423),(1434,1094498968694874259),(1435,96718677800186443045756969),(1436,12214607926),(1437,576524531696156754),(1438,13208918158718316372055),(1439,788210208870621318),(1440,247615514018863101733507391494),(1441,1116993324043141270),(1442,842273746773524627),(1443,76171514204273410609610896),(1444,139104060407965),(1445,139103993299101),(1446,139104396075234),(1447,94018647244934),(1448,1013427025824710702),(1449,123709890822301),(1451,100067437764751),(1452,133605831155925),(1454,1058449279075868826),(1455,132502896590990),(1456,11745411214),(1457,9187564045425740357849),(1458,990895282651816076),(1459,16980345009),(1460,114358941237384),(1461,103366643761299),(1462,120956816408724),(1463,9298262516566905512115),(1464,111230030661435568656228406),(1465,623997044361407791259610415304),(1466,1117025214578606255),(1467,8633913964753821999162),(1468,98416425255046),(1469,8966135548799832473746),(1470,9335115480016877265084),(1471,132506721845419),(1472,8523413684433464967302),(1473,1040450824424702118),(1474,111829918476942290041921591),(1475,576487143736950822),(1477,96218677125262),(1478,127008760782983),(1479,11585118260682304167978),(1480,139102986543292),(1481,12766281934764289785882),(1482,15705284811),(1483,13651113095330943262770),(1484,1121528814205796553),(1485,576519582350270490),(1486,1504258906229702670),(1487,1085481871218172070),(1488,4722830383870988599310),(1489,1540279456911474743),(1490,66497856752715635302170762),(1491,9664471104),(1492,1835152),(1493,1008920677552586888),(1494,183623811153967),(1495,126458870825062),(1496,132506923581610),(1497,1099011915513610422),(1498,571996610354779223037291446446),(1500,1504264404458881038),(1501,1058470169796755610),(1502,13208386729564038815782),(1503,846779546095444138),(1504,103366643810479),(1505,1558296054712647739),(1506,69521204589670402100715667),(1508,824256600088977543),(1509,1135043461848514738),(1510,7181262912),(1511,65289373645952675547840646),(1512,136351858450599),(1513,1040455773099180166),(1514,1094503917571063974),(1515,126458199072832),(1516,1094503917638443174),(1517,1139543759182545066),(1518,121510397894802),(1519,139103993348283),(1520,102816082509966),(1521,9298248963432396005392),(1522,1761424),(1523,15704342625),(1524,1504261105521393734),(1525,1504261105521393678),(1526,183631797108750),(1527,968374537145409671),(1528,1139547611231781052),(1529,247615514129579596624601300998),(1530,1058470169796796554),(1531,138553297805468),(1532,1040455770549117063),(1533,6494042137350181625991),(1534,123709286916241),(1535,96768768532615),(1536,102816082436238),(1537,166029410254886),(1539,9187559539076259971256),(1540,15906234534),(1541,15705309290),(1542,7969898747490334834833),(1543,132506655137993),(1544,1121528814205984944),(1545,576519582283071502),(1547,1558304301117038618),(1548,166029477404714),(1549,131957033476281),(1550,794714),(1552,963886882651439303),(1553,31133049948863736691679246),(1554,6863017556168821358738),(1555,75264155684704996470218931),(1556,1094498968627724434),(1557,15033630816),(1558,1121524415823773900),(1559,111612913737874),(1560,9150548930945954291766),(1561,136355549880529),(1562,134704335896755),(1563,8597218681173656813710),(1564,131955691233424),(1565,1135035757280059467),(1566,15200693639618629533776),(1567,96768768655499),(1569,16912449633),(1570,130303940485286),(1571,1612345848116207654),(1572,96768768458791),(1573,224308023345251),(1574,14027415690),(1576,1135033558256771143),(1579,1117024664487215270),(1580,9298276032309361516649),(1581,139100771729547),(1582,9150639029324163661929),(1583,4722830383871055749134),(1584,1630361895557619754),(1585,85772310077578),(1586,129204428857510),(1587,128103306305670),(1589,8929287105992522424466),(1590,1278042),(1591,139104395952285),(1592,13651113095330339184727),(1593,139104127246514),(1594,1089950282312196177),(1595,153825742750172195952898288657786420150278),(1597,113643749955257346237980728),(1598,500184299868763656465291255862),(1599,1058449279075877039),(1600,1932092074401251350),(1601,102815746990234),(1602,10201071645),(1603,1094477526137757831),(1605,9335065932719629418634),(1606,101167351849095),(1607,136903225057464),(1608,75263934283242612441890950),(1609,9298262511619103187123),(1610,102816284008587),(1614,129207784317098),(1615,1040432681274720431),(1616,563016481593065532),(1617,601692661014597148005957599258),(1618,4192710258614144095408718211193115768867061794),(1619,11437499272096421175318),(1622,576524531696025650),(1623,103366643802259),(1624,10469466139),(1626,2434166482744992868098160277864488),(1627,1035891143395270746),(1628,123152483745867),(1630,28455182449),(1631,183623408468015),(1632,1504258906229653551),(1633,1396163716999208998),(1636,1288079525166833686),(1639,100953940049925980071526414),(1640,8302030247994227081244),(1641,126454038577217),(1642,1099011913835569335),(1643,130307631538351),(1644,130306087723150),(1645,846763051944345693),(1647,9150404794861318774800),(1648,123159664312385),(1649,123617277192009961460531234),(1650,1630397080600928330),(1651,1040432681274515591),(1652,837770698042949747),(1653,15089981642828732096546),(1655,1558357077675171899),(1656,62481180045575623294736281731837919280),(1658,183623811121199),(1661,563012083009732650),(1662,1040455773099180175),(1663,824255500577259655),(1664,9187573055923462873297),(1665,1121530462734844057),(1666,134702188167317),(1667,1085497267669303441),(1668,936845490053587080),(1669,4722884429816101527578),(1670,85772310036623),(1674,534854781291855221996496420998),(1675,15034138710),(1676,11585037196439035527179),(1677,1085497267669598384),(1680,16913195132),(1681,1693423836756484184),(1684,117659958722583),(1685,91280799156778150899605518),(1687,1090000315057922230),(1689,1085481869942857870),(1691,10470252679),(1692,129207784399002),(1693,828762947220349063),(1694,102814874550420),(1695,12483518599),(1696,65289373785565913263767686),(1698,8117526745474831425676),(1699,16980222109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2087246 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x105c48b82db0bb9 0x1fd415585d70f4a 0x15bc0dc811d025a 0x203c40680dd0796) (w 0x58c07184f917ae 0xaae03a849b02d2 0x1f0c269822b1891 0x1cc03f88b50e9a)) (q (w 0x105c14686b900e2 0x203406e83cb09ca 0x13e45eb8815101e 0x126c0b4816301c6) (w 0x114c2da428d80ea 0x3643d2876f0bae 0x2034155828d01aa 0x3742b781b90936))) (q (q (w 0x1d40b180e302d2 0x134c55c87dc8373 0x22d406a80e70f4a 0x2ba409086c5051a) (w 0x20545eb81b90f1a 0x38c06e84f90796 0x13940b48163103e 0x1d4407849b101a)) (q (w 0x15e43d2817e82c7 0x1dbc22c89c90bb2 0x1b0c48b897702ce 0x37423d83cb08ce) (w 0x203440f849301c6 0x58c03a880f0936 0x1f7414f8c8482cf 0x173c57b416992fa)))) (q (q (q (w 0x12f40b484a5139e 0x64c14384ad0ade 0x2f5c0b1830709c2 0x2b8a0b4c0750936) (w 0x22742e98a6b084e 0x20340b4881b0b52 0x2f5c183816702c6 0xa820b4c0750936)) (q (w 0x16342e9827108b2 0xf0c1e5881b0b52 0xc1c5eb84e102d2 0x1d4407849b101a) (w 0x110a0b4c16702c6 0x1a9a0bfc07508b2 0x250453584670c16 0x206c1e584170d6a))) (q (q (w 0x5a40bf85d30b52 0x1d4407849b101a 0x5a63c6816702c6 0x39c3b7829f0fb9) (w 0x20340b4817f81b2 0xc620b4c0750936 0xa3613081b98a8e 0x5a63c6816702d2)) (q (w 0xa1c20b894314d5 0x203440d84bd0796 0x58c03a880f0936 0x1e340dc81668557) (w 0x176422c8c8482cf 0x1e340b4816704c2 0x273a0b3c16300ea 0x6e62ec81699a8e))))) (q (q (q (q (w 0x16a45a5817f0555 0x20340dc81690ba6 0x1d424581630936 0x15a20b4c28d02ce) (w 0x2acc202853d0792 0xaac5b185d313aa 0x3742b787030f4a 0x59c0b4849301c6)) (q (w 0x58c03a849b101a 0xb0c0f3856882cf 0x58c24982db119e 0x1e3409687f5023a) (w 0x58e40781670242 0x122c170862d0bf1 0x4843fa878d02c6 0x203c0b3811d025a))) (q (q (w 0x2ac42be416380ea 0xd3c419887f0796 0x21dc130884b1076 0x4741188b4b0a8e) (w 0x183424d82c318e6 0x7b42fb859302c6 0x59e03a848b0bf2 0x443f68cd710dd)) (q (w 0x144449c8b85095e 0x1b1436189a512ee 0x21fc1a783cb08d6 0x200c5a5883310ee) (w 0x14a40b1860d04c2 0x122c2fb85930bf2 0x1d424d8167014e 0x18344258803025a)))) (q (q (q (w 0x17e42a3816702c6 0x1d820b3c0750916 0x5c43be416982ea 0x59e170816682ff) (w 0x18240dcc16b0f41 0x59c1b188ec84c3 0x2442146c07502c6 0xaae2fc84a71732)) (q (w 0x1d414682610a8e 0x1e72130c16702c6 0x59c130828d82d6 0x4520b3c1630c1a) (w 0x5ac3d142619a0a 0xc660b381630c06 0x183444183b707ed 0x2b345a984ab0c06))) (q (q (w 0x183444180dd0ade 0x180c03a816701c6 0x1e0a06ec31902c6 0x37422c831982e2) (w 0x58c301816701c6 0xdcc1ae407580ea 0x8a45bf8b5e81bb 0x20ec1e5884a81c7)) (q (w 0x59e1a484f682c7 0x263a15bc231056d 0x5c440c436395b6 0x1f2c57c8b84870f) (w 0x124e1e584668793 0x189a29cc3cb082d 0xdc454f45cf80ea 0x8a45e045dd8a3e)))))) (q (q (q (q (q (w 0x18262e68a708be7 0x182e53c833309b9 0xccc18f80251181 0xc34267460d89b6) (w 0x183e5a984aa861b 0x1a40518033021e 0x244401980da821f 0xb4623d82d08c5b)) (q (w 0x247c3238053134d 0x191e0ef84b715d6 0x2882345c07514c5 0x1a9e4a0869780ea) (w 0x28a235ac0751149 0x7545c546b980ea 0x146628c84168d87 0x2cea36fc2dd1721))) (q (q (w 0x1aec35a46e180ea 0x47423684668dcf 0xb7463982c10bf2 0x1bd616d848e88cf) (w 0x30ec235471185ba 0x119e54b811d08ce 0x2fc4236818513e9 0x2694630887d0bf2)) (q (w 0x7040f684670d8a 0x2a5c08e8711057e 0x300a0c2c4ad048e 0x31844f287d10326) (w 0x122c0e081d118c6 0x316c63985f9057e 0x197c1238a9705ba 0x119e36289a50d92)))) (q (q (q (w 0x31840e086f5057d 0x1b144d2846710fa 0xe4a233c4ad048e 0x1b2647f8165081e) (w 0x1bec37c807f117e 0x7040e88c610fb2 0x2a5c08e86f5057e 0x126c420887d069e)) (q (w 0x5ac2a946f5895a 0x122c60b84690f36 0xb7463985f908da 0x4740c284670dea) (w 0x61625c8247152e 0x17e4233c48b18d9 0x154e42882dd18e6 0x2adc61446f5848e))) (q (q (w 0x91c54b86f5030a 0x222c5c341858936 0x22c04f80750022 0x129c0e081e703d6) (w 0x31cc2fc8b6b195e 0x64c004800705ba 0x1bd654b80bb0502 0xd3c1e586a708d5)) (q (w 0x210443e88870df3 0x47424d86f50df7 0x126c37d46f5952e 0x17e237dca97023a) (w 0xb7462d8c731916 0x2a5c0c286f50df6 0x25fc3b945538aa6 0x1c142ad8171072a))))) (q (q (q (q (w 0x1d44078627043a 0x7cc0f68bbf0f92 0x122c6a385f90a52 0x1bd616e884b18da) (w 0x80c44580310145 0x79c0f5801100fe 0x4e416181c103a2 0x291443c46fb8016)) (q (w 0x192408e8c171072 0x250432f89110df6 0x129c2458a210bf6 0x126c16e807508da) (w 0x1bd40c28553048a 0x15441c741858bb6 0x23fc25583950aa3 0x309c03f88a50aa7))) (q (q (w 0x2efc2d98011139e 0x12f403a849b0602 0x229453c85528df7 0xff45a8850700fe) (w 0x126c182843d177e 0x7cc2a585f7097a 0x1d416e85f903da 0xd544c2443d8dea)) (q (w 0x250423c847708d6 0x28844fb83110612 0x2cea1aac34f0e3a 0x145a2a9c4c5097e) (w 0xd5228bc18b031e 0xf2c38e855305e6 0xd3c51089ab0a2e 0x145e03f816486ab)))) (q (q (q (w 0x154e0b2838b082d 0xbc05046f588d6 0x7dc2f947118106 0x345a2f9c22b0ad6) (w 0x17ce05385f3076e 0x43a389c1711019 0x1dc42f9803b076e 0x184e40686130e26)) (q (w 0x25fa38ac16b1019 0x2841c1803316a6 0x240c467472f813e 0x4641c184ea8eab) (w 0x1d5401780210146 0xec1db856b0e5e 0x1dc430987150f22 0x8b405385f30e26))) (q (q (w 0x184e46581648be7 0x34f2389c9dd1419 0x1e44053800b0192 0x20340b887710e2a) (w 0x1c543c880a7120e 0x1f8462f88368e5f 0x1d563928c8d09c2 0x17cc2558459021a)) (q (w 0x8c012807100ea 0x20c3e380a3042e 0x33c5fe802f0136 0x1e4440681710ee2) (w 0xb0a3d2c72f0e2a 0x1e940a787c583ce 0xbc00380a70146 0x1dc40678bfd0e5e))))))) (q (q (q (q (q (q (w 0x1c543c8880d02e2 0x1ac0a6897e829f 0x1e440678bfd029e 0x20340b887710e2a) (w 0x1c543c880a71a7a 0x1cbe03f813c829f 0x1cbc3d2ca1f0021 0x44c06a80270042)) (q (w 0xbc08e80750952 0x240c40681710ee2 0x29c38a8791029e 0x1ac16d815a804f) (w 0x5c43b8802712fe 0x29c38a8791101a 0x44c010809a804f 0x9c66884a70296))) (q (q (w 0x20340b88771005e 0x1c543c8814f1206 0x1d543e34027814e 0x8c10b8459021a) (w 0x12ac0388083004a 0x5245fe809b0146 0xbc01380cf028a 0x53c48181710ee2)) (q (w 0x203405380750be6 0x203467087150f22 0x1d440ba880c804f 0x188c35a4027804e) (w 0x51401081128293 0x51601780a30142 0x17620a7c03b08b9 0x17fc524445d8542)))) (q (q (q (w 0x7cc63f45f38a56 0x1d462f471583ee 0x1d56062824e8ea3 0x175c2d7862d1261) (w 0x1e461058bbe8c5b 0x9a2389c34f0e25 0x2adc1ef47c79192 0x17ea3e4c2c10b22)) (q (w 0x12dc30547cb80ea 0x1f665b887dc8fa3 0x5923f0c96114d5 0xf2c4ca48c99a52) (w 0x81c4aa819e9197 0x1d4468419f840a 0x23b62ca8a4a919b 0x247a486c4cf10dd))) (q (q (w 0x5ac40c4939896e 0x250e16d879d8f3a 0x25464a181a51411 0x20624a1c943195d) (w 0x2c0278c010e86 0x6944a889031286 0x834040875c9287 0x1d4178821702ea)) (q (w 0xa0c31386871032 0x5d440c420d858e 0x255604089518eba 0x25864a181dd042a) (w 0x287c04181750eb9 0x20644b082450016 0xe1c3be49619286 0xa024bec29f070f))))) (q (q (q (q (w 0x2a4a1c94312c2 0x1d415280ef041a 0x74415f8a6d12fa 0x8364a1827504e6) (w 0x240c3ce427584f2 0x9d61628275034a 0x9dc10a8955086d 0xe1a13ac94304ea)) (q (w 0x77413c8b7901de 0x83613a8943041a 0x69400580eb070d 0x9d44a181dd041a) (w 0x9d61aa884a841b 0xb163cd816b102d 0x10de5288d290829 0x1e2a48ec1931239))) (q (q (w 0x228a4a1c793153a 0x295c5d1819b0656 0xa5408287891156 0x229435d816b0f16) (w 0x1c8469181890326 0x39c3ee419b91a2 0x1fd4090829502ca 0x66c3d049558f1a)) (q (w 0x64c0e3895502d6 0x22fc102820311aa 0x66e03a85fb0cbe 0xb120dcc1b91039) (w 0x66e63680270336 0x71e425812d1005 0x26ca3d0c0750e75 0x151c4b4495580ea)))) (q (q (q (w 0x25f611d8a6292c3 0x168a4c2c1710e81 0xb3453085e707e2 0x13822d1c6270e52) (w 0xe4442498f835a 0xe62ff85fd10fe 0x19e24cac3f902b1 0x304686467981de)) (q (w 0x4541a189c6933b 0x101408943438222 0x27060298c4c9367 0x31b460e848b1085) (w 0x148c02680dc938f 0x7642a0864b03f6 0x271c49887529393 0x2ee442f493182ea))) (q (q (w 0x4c64478130938f 0x1d8c4ecc175103d 0x111468180f893bb 0x28260408ba893ef) (w 0x140c18083410329 0x83a0cac2470e06 0x9dc2744a0b8452 0x1074648814e9427)) (q (w 0x19ec0f38448883b 0x127233dc2731362 0x29264d88a2381ee 0x12ec5ef81850955) (w 0x176464984ff09fa 0x323c52489cf0bae 0x9cc12382ff0602 0x192c33a843c830b)))))) (q (q (q (q (q (w 0x29264458c18887b 0x22a40b288f70885 0x440ec807500fe 0x3544d880ef0cf6) (w 0x15f45ce895a9153 0x175c2558593072a 0x213247bc98d084e 0x23dc43888791552)) (q (w 0x1fc221802716a6 0x444c4891711fe 0x1d434b88d1114a 0x8c445484bd09c6) (w 0x3bc13b80d5048e 0x9cc4d8802901ee 0x294a0c2c1850cf6 0x614511467b80ea))) (q (q (w 0x259c42a41859362 0x23de0b8877a9153 0x27229cc30f0a71 0x5c440f409d83d6) (w 0x267e4cf880c92cf 0x128a36fc4870dbd 0xb7432481370556 0x282a155c1850a8e)) (q (w 0x29d407c4a2383ba 0xb6c2514a2d945a 0x28b4181841c94cf 0x9dc5118005048a) (w 0x91c155870309fe 0x27a2535c18504e6 0x128c255811b076e 0x47439749e98886)))) (q (q (q (w 0x1eb44f481ef0586 0x175c5b78c93080a 0x1d400280d514d6 0x288c155801103ae) (w 0xaae13b818504e6 0x1cbe4268b971091 0xe022bec57d0796 0x284c0c249e98936)) (q (w 0x1cae39584a29427 0x1bea509ca130021 0x27240fd83050bda 0x18b42eb822f0b5e) (w 0x4dc5168c6d0886 0x19240eb86df0092 0x6140028245048e 0x9cc1558a1303fa))) (q (q (w 0x28b45a384aa8b5f 0x2d4c0ab806500be 0x21fa032c005026e 0x2624382857b0aae) (w 0x12b434b86270a52 0x25c0498bd303f6 0xc0c08d8395077a 0x324c5b78d050956)) (q (w 0x3cc68184590b26 0x75c27e80650886 0x16bc38184e5032a 0x9dc12282470462) (w 0x1d41558185000a 0x284c0fe865304e6 0x56401d80d080cb 0x75e37589f6832b))))) (q (q (q (q (w 0x16be441821d103d 0x17541fd83410839 0xfee00285f10bae 0x107650981fd0ca5) (w 0x16c47f83491759 0x46c04880930d6a 0xe545a3849b01f2 0xae415d83fb0956)) (q (w 0xaac50981fd00ca 0x175c64984050606 0x614002841d03ae 0x19241398247048a) (w 0x1960c280650576 0x128c5d481370cdd 0x6160e5881481f3 0x186002806111dd))) (q (q (w 0x110c681845904c1 0x241c13880650946 0xa7c483844283af 0x75e03281d704fe) (w 0x1a32130c1df0a41 0xd24330427393da 0xaee290851f0382 0x205a15bc1c1056d)) (q (w 0x155c2d7821d0a56 0x29ba1fdc0750aba 0xe941c8441d9a02 0x17b614f88f48bab) (w 0x69c5e98b8d16c1 0xc9c19585568be3 0xe601c8886864f 0x2792032c06504fd)))) (q (q (q (w 0x1962316c02b0052 0x8c338464980ea 0x29b40f488988cc3 0x19c60f489e68cdf) (w 0x11c2375c8990015 0x19b440746718ce2 0x205c40a880d1036 0x22660f68bda8e07)) (q (w 0x9e247ac21d102d 0x87412d406580ca 0xa463a182909393 0x9ca133c30304cd) (w 0x5dc3754273814a 0x18ee003863a8dd7 0x1afa130c71504c1 0x3145e246bf8316))) (q (q (w 0x182627e8608818b 0x1cfa38ac8990a99 0x102421b473f8bfe 0x163e2c787c8886f) (w 0x203a3a1c60519e1 0x18144c047c99262 0x17f62fe88ec8c0b 0x1da301c60314c1)) (q (w 0x89c12040778bfe 0x609680008483 0x31822ffc0870059 0x280400844cd899a) (w 0x20c244cc07100fe 0x23b62a88391130e 0x11ac232811d19b5 0x212c4c988469263)))))))) (q (q (q (q (q (q (q (w 0x81a4c0c8310ea6 0x60e28001099a 0x4840b2840f08d5 0xd3c00087f70f16) (w 0x247a000c34f0726 0x28cc4c941c583b2 0x175c2d589e2899b 0x7bc2b583ab139e)) (q (w 0xac40c047f783ee 0x15ac2d585330076 0x443fb81f703de 0x53a0c0caa70e12) (w 0x53e2c48b590832 0x54c4c3c0571899 0x12e4291889707fe 0xdc41ad414f829e))) (q (q (w 0xffe027806086b7 0x7d40f4888f029d 0xb8c0fb81ef0ad6 0x175c55387090fee) (w 0x234a0a7c4ff0302 0x60642a885b1152 0x1940c980750996 0xb8e55386d90022)) (q (w 0x1ad4265c8ff11d9 0xf4447c07f0fef 0x26fc17183ab0936 0xe540a786d90976) (w 0x7dc0f780750ad6 0xf627f84e5154e 0xf601e81f71641 0x1c2449781311521)))) (q (q (q (w 0x2a9c0f7803d05ba 0x12a40be403d83ee 0x4c60fb81ef0ad6 0xf042c680810401) (w 0x15ac254813107e6 0x7dc0f785690b96 0x7a45af820f034a 0x212098c1ef007a)) (q (w 0x6942eb85ab0562 0x2a4c4f18ba8829f 0x4c42eb85ab029e 0x15ac0f48b5f041e) (w 0x4c60f781f7007a 0x694005896b0885 0x132c452414f841e 0xaac64a814e82fb))) (q (q (w 0xf40f782db03d2 0x9ec0eb8ab4829f 0x112a0a7c03d029e 0x2141db81810222) (w 0x13944798aa700ea 0x7dc0f7856b0ad2 0x83c0d2819316be 0x240f7803d03d2)) (q (w 0x9ec0a78251016e 0x3ac22541118262 0x126c3fb414f8016 0x14845d48201872a) (w 0x2d7c03881310976 0x7bc0f481f70ad6 0x53a128caa7007a 0x8040c082510102))))) (q (q (q (q (w 0x83c0c981a500e2 0x15ac25d85210222 0x139409881e916be 0x7dc0f7803d0ad2) (w 0x256a01ec075154e 0x44665689890afa 0x4c635a88ff1739 0xedc03f80a7030a)) (q (w 0x1b4c35a414f872a 0x15ac053814f175e 0x10941ea858c829f 0x17341a4814f07ae) (w 0x1419085690ba2 0xc04291856b189a 0x53c25d8692829f 0x7dc0f7803d053e))) (q (q (w 0x26fa01ecaa703d2 0x15c01e89e70976 0x2a9c0f48523189a 0x440fb81ef0ad6) (w 0x148c2b589c116be 0xf60fb81e903de 0x15ac0a7cc4d0a45 0x14f40ea88e90452)) (q (w 0x266c64e82108403 0xec01b8baa84a3 0x247c002899b0422 0xee40fc81f303da) (w 0xc041818a9f0936 0xaae0aa8442806f 0xac648f89990585 0xc0c54f853d006d)))) (q (q (q (w 0x1dd44b8885c806f 0x287a1dcc7e505c7 0x3c421280250056 0x3c407c800a81e3) (w 0x3c624d80c50076 0x2dec078844b0771 0x22344a68231014a 0xf5c2c484050936)) (q (w 0xc0456380c50b4a 0xb344bc40c596b2 0x217c42187fb1022 0x2d821e0c94d01e3) (w 0x109419080250056 0xf04225803b01e6 0xc0424d80c5048e 0x2b1c118888d16b2))) (q (q (w 0x315a062c5a507ae 0x69c0058c3f0452 0xec18d888d166a 0x4521e0c0c50936) (w 0xf045bd80bd0546 0x10144468ac716b2 0xf0622583d70b12 0x56a1eac67d1725)) (q (w 0x132e09f813b0092 0x15f63b6829b100d 0x2b1c11883c101e1 0x169424d888d129a) (w 0x2c483879481e3 0xec363831b15b2 0x210c3f282e3114a 0x2534118885f10ae)))))) (q (q (q (q (q (w 0x31401b849b111a 0x2b1c07882470496 0x237425142e38b4a 0x23e21e0c92d058e) (w 0xc543d188dd02f2 0x229436383c110fa 0xc5624d82a7129a 0x2d5c3318c01174d)) (q (w 0x8c43228bbf0326 0x11f20eec1dd048e 0x77416385e9120e 0x189c2fd87290ce6) (w 0xc54428884f0fc6 0x22344a6831b11b6 0xf5c2c485930936 0x3c412380c5006e))) (q (q (w 0x11d417185a5158e 0x109201bc49b05c6 0xc142c283171472 0x1092062c0a5150a) (w 0x2f3a078c5890b96 0x108c4838d05139a 0x126c01d84dd11b6 0x35020eec44d14aa)) (q (w 0xec48389cd1a0a 0x16240ee85cd0016 0x112c2268a550496 0x1b8c5e741dd8936) (w 0x108446d8907139a 0xdc52a844d03ba 0x77624d844b0076 0xb742fc81f31781)))) (q (q (q (w 0x2f4406f873305c7 0x29448384e90dc6 0x236c24d803b006e 0xa4a06fc1dd0896) (w 0x2c01d8907139a 0x37e125849b01be 0x344052849b01f1 0x92c01b800b01be)) (q (w 0x56c034817281bf 0x344052816d05b6 0xec615824b006e 0x37e24d80df0636) (w 0x139462184971385 0x31cc2fc40f99816 0x1c1407c41dd85ba 0x13e40d0849b0c4e))) (q (q (w 0x7742c8841f09ba 0x76449c40f9814a 0x339415f41a19332 0x11f436282db134a) (w 0x215c1a7807708d6 0x210c42f88590c02 0x16dc27c81a101f2 0x137454b811d03ba)) (q (w 0x162c1e1841f0b26 0x29424d80df0b22 0xefc1c240df806e 0x124576822703e6) (w 0x30bc09f8b8103a6 0x161c10840499a7e 0x16a0d0c05301f3 0x19c5c081a11412))))) (q (q (q (q (w 0x54c0b64067800a 0x2a036c17300da 0x12418d8a1b00ce 0x10842c585cd04f6) (w 0x13e401b8a55060a 0xf7420f84e309ba 0x126c05280df0b22 0xec068806c80cf)) (q (w 0x173413d804900ce 0x295418284210b16 0x107c26e84f9006e 0x29406f859107ba) (w 0x6543ca40678936 0xaec1bb81d503d2 0x1b659289a90a86 0x155c22f839d06d5))) (q (q (w 0x11dc362896f134a 0x215c65c807708d6 0x2164096806d0c02 0x209442187fb10be) (w 0xd84024806710a6 0x173418283eb04f6 0x15bc52a893b09f2 0x131c01b80a50936)) (q (w 0xf7421083c301be 0x1374272858b0b26 0x128a024c591083e 0xec15240679a8e) (w 0x2882036c92504f6 0xc144a084fb129e 0x4b465c806708d6 0x137442187fb10ae)))) (q (q (q (w 0x10d4296869080ef 0xe840dd8a470512 0x1f8c42585c50b86 0x291a0b6c9fb109e) (w 0x212443b8bc308de 0x28844a0816d104e 0x189c38288d10e42 0x27bc675869882db)) (q (w 0x200c1a785c50742 0x1ff440088070fb6 0x1c840b687f90f52 0x253c45288d111fe) (w 0x1394263832509f6 0x5b4033830482db 0x137403b85db0812 0x1b424d83c3083e))) (q (q (w 0x17e2033c49b0842 0x2f2c03385410d26 0x16442c585930092 0x12606f8037014a) (w 0x1232033c1f70555 0x2940ad406d82b6 0x2db203bc48d00c6 0x7bc0b6c17307fe)) (q (w 0xdc068848d00ee 0x69c01d81ab0016 0x107c1ee824d09c6 0x126c05280df0092) (w 0x315c13b80c480ef 0x1232062c5470a96 0x3142fc817385c2 0x9fa062c0a50b52))))))) (q (q (q (q (q (q (w 0x137c27185cd0846 0x106c26c85d8832b 0x68407884dc8343 0x16240ca827704e2) (w 0x3c406285b681e3 0x1dc2c48049006e 0x126c5b684a2818b 0x24e20cac0a501e3)) (q (w 0x2dc0ca41a183aa 0x1dc0628b7b156e 0x14d2024c0df0092 0x79c64e407783aa) (w 0x3160248a7b00ee 0x37e1c183770a3d 0x7a40ed813f0555 0x126c01d80d1014a))) (q (q (w 0xdc0628b350e6e 0x14844cc8066832b 0xec0688195123e 0x2cd424d8037014a) (w 0x266409f4067818a 0x754128891e818b 0xaaa033c067032b 0x2cb44f8424b8996)) (q (w 0xa260b6800a84a3 0xa24149cd3f16d9 0xdc068849b014a 0x1ccc14f84a3166a) (w 0x9fc12880370936 0x30fc09f80f08513 0x342424640f1814a 0x1232155c02d010e)))) (q (q (q (w 0x3c4155800b02da 0xa7c1a2833d01a2 0xdc05285d313b6 0x9fc59a849b0092) (w 0xa2461a841f0832 0x22f2078c28104a2 0x7ac00d83bf068e 0x31141af800b0106)) (q (w 0xec61f8213041e 0x107c07882a50a02 0x29424d82890832 0x2cd40338049006e) (w 0x311401d406784fe 0x19c54182a512d2 0x9fc24d8049006e 0x7c40f7806c80cf))) (q (q (w 0x8a401d80d1014a 0x344125406d8936 0x4fa078c1ef014a 0x161c01d4289809e) (w 0x126c03380f10557 0x19e1288b35006e 0x3c6031813f16d9 0x92c0f7816d16f1)) (q (w 0x34412880a50936 0xdc2108591166a 0x123403380f701e6 0x74c50480f880cf) (w 0xec0d28b350016 0x269a07bc0670936 0x3c40ad8b6d0512 0x3c414981b081e3))))) (q (q (q (q (w 0x12340338049014a 0x2cd401b80f701a2 0x3de0f582fc81e3 0x231c330801f03ce) (w 0x3e648382db0016 0x4e469b8c950361 0x3c4123867101f2 0x12424d8b3500ce)) (q (w 0x126c07b853480cf 0x6bc0d9801f0046 0x126c2c3804900ce 0x3c60248067035e) (w 0x1c403f8b610021 0x3e655b828881ef 0x2120b6c05306bd 0x3440d7c0070012))) (q (q (w 0x2dc2c8425196da 0x2cfc0f483dd02b2 0x89c0348083041e 0x2d845d480f9014a) (w 0x3c624680f10936 0xa4e06880b71661 0x319c281833d0135 0x3e45bd841908ba)) (q (w 0xec0248d3f156e 0x16dc175849b01e2 0x1a4033803700f6 0xa4c5b6848d17ca) (w 0x126c24680f10076 0x1e92078c037014a 0x214215dc07100fe 0x89c5f243159876)))) (q (q (q (w 0x27a401d81d10a6a 0x19c024849b01e2 0x220c18a89c680cf 0x305c1a78b0281e3) (w 0x25842a38b0a8637 0x124052807b0b52 0x2a444b4436b80ce 0xdc052854700da)) (q (w 0xdac59a80670092 0x20cc0fb8a9080db 0xdde0ab84a286d7 0xa4c69f81590919) (w 0x126c108803b0362 0x7e40f68049006e 0x2940b985f903e6 0x3e41bb438380ce))) (q (q (w 0x19c0b985f903f2 0x2d0a1dfc49b014a 0xefc10883830076 0x17e40f981ed0936) (w 0x19c052836b02e6 0x3cc149824a8707 0x29459a81730706 0x1f4a01bc067006e)) (q (w 0x253c42c885d112a 0x22dc2508a9c8497 0x302c40c87f5069e 0x296460e88a102f2) (w 0x1c841258a211282 0x1242c9894f11a2 0x19c01b807b0b52 0x128a01bc06d0936)))))) (q (q (q (q (q (w 0xdc03380a51696 0x2941b540378936 0x6743e3406d80ce 0x22ca03dc7790ed6) (w 0x1ec4b187f10872 0x1d41dc807506c6 0xb7400885f70b26 0xec0ee8231048e)) (q (w 0x17e40f9853480f7 0x77416e81d1048e 0x19c01b806d00f6 0xde052849b0092) (w 0x194c24d85871781 0x12624d8a670936 0x16da033c65f1805 0x1104551406d87fa))) (q (q (w 0x12dc03b407b8832 0x3b457683768497 0x160444f84db084a 0x152c0f681f91812) (w 0xec08f85f90bee 0x29401b84b90936 0x2a08fc0a516ce 0x1a45b281571232)) (q (w 0x2945d484a31292 0xdc01d85870972 0x117c42b42938936 0x17ac4e18ac308e6) (w 0x1ca447f89ab01e2 0x1d431388a50d2e 0x270c22f88e48707 0x23fc4d580f117ce)))) (q (q (q (w 0xe0c45286970616 0x83c03884d70ad2 0xb1c0f481f7134e 0x12e408f85870526) (w 0xec03a8037095a 0x161c12540f18936 0xdc24d803b01e2 0x144457e838e81e3)) (q (w 0x126c0788380823f 0x7ac0f4837681e3 0x9241448587041e 0x2940d3892516c2) (w 0x92e079849b0076 0x16dc03d8301142d 0xf74124858d07ce 0x3c44f4824b01e6))) (q (q (w 0x89c0da407b8092 0xa4c377820e8527 0x7541248be5044e 0x126c01d824b0972) (w 0x12401b80f113d2 0x2c1498be48617 0xec1858bef00f6 0x27a412584b90936)) (q (w 0x1ee01b804901e2 0x21406381090a6d 0x269c47389c10016 0x17e413d8bef03de) (w 0x15042c185810276 0x1ec5428b051696 0xec079824b0972 0x126c02480f113d2))))) (q (q (q (q (w 0x28ba01bc037014a 0x146c29a404981da 0xd3c08f407b8ad6 0x7c00d8212814b) (w 0x1e2c16a8808803f 0x132c0aa40c792ba 0x47e51d84aa81e3 0x249209dc07512f9)) (q (w 0x12b425d857f0462 0x39c3f4424b8ade 0xc2e0b8881a85ab 0xb521c1c9cf0bb1) (w 0xee62098411061e 0xefe03a8a531029 0x23c21e0c1c10e25 0x164c39f436d86da))) (q (q (w 0x20c017857087af 0xfae3738a4e87bb 0x340a1fec2311959 0x7042934419853e) (w 0x87c03f8c228837 0x1d246118758843f 0xcf42928c32883f 0x121c2418c2c8843)) (q (w 0x26bc59d442396ce 0x7bc0f980750796 0x268c16187fe886b 0x12bc03a8a45023a) (w 0x11b40f381ef086a 0x10d62118b670916 0x47409182c31001 0x11be03a8a448873)))) (q (q (q (w 0x79c21a879b0872 0x2d9c23681ef0916 0x283221acb6708ce 0x89c1f0443980ea) (w 0x10e447e86a918ea 0x21e4426887f069e 0x7bc0f98bf110e2 0x108c48884ff086a)) (q (w 0x126c01343e196ce 0x10e21f0c3e10847 0x12ec5be4435916a 0x2fc41f0891109fa) (w 0xf865b381ef03e6 0xd241a7852310f1 0x11d4353846888eb 0x213423681e70246))) (q (q (w 0x2fc45b3848b0f3e 0x1dfa091c1ef03e6 0x5ee3f785ed02f6 0x206c0bd825f1621) (w 0x1e7c0f38123100a 0x122c0f781f317e2 0x1962091cb6707c2 0xf8410b85d90506)) (q (w 0xf24407417b8596 0x174c2c9817b0fba 0x5ee5b383e100ea 0x1e241e5823b1959) (w 0x2d9c245817b0f26 0x1d41f085d30b26 0x2d9c245844282f7 0xf840bd82cb8bda))))))))) (q (q (q (q (q (q (q (q (w 0xf8416541238246 0xb2e5ed878a82f7 0x7cc5f881e717b5 0x2fc416582df03de) (w 0x79c5b3848b03e6 0x9c091817b03de 0x12bc53f41238936 0x1f24542417b861e)) (q (w 0x1d44e886b28597 0x5ac5cd879a85bf 0x1e2a1e4c07505be 0x474090812d0586) (w 0x14dc0f585230792 0x11b402380dd03f2 0x1f12023c4a70916 0x484096878b05ba))) (q (q (w 0x267415f43c9823a 0x89c04543e18586 0x11d606980070012 0xf8415483491285) (w 0x250460b879b03ce 0x11d406a81650c5e 0x11b43c682f1058e 0x85c038828300ea)) (q (w 0x14c06e43e18792 0x5ac0f982de80a7 0x28c1e483e103ce 0x120c245846d008e) (w 0x1a1c23384a5094e 0x36c2538b690b9e 0xa4425284830916 0xcc48840478916)))) (q (q (q (w 0x11e023848b0522 0x110a06dccb10d55 0x1e2a023c48b008e 0x2b943cd42df82d6) (w 0x1b1c0b587930f3e 0x232c40043c9914a 0x1f841e487f9100a 0x17e42a088a50d8e)) (q (w 0x29c06d8075008e 0xf2c2b043e18936 0xf240b587930f3e 0xf8416f88a50d8e) (w 0x36c03a849b014e 0x1d445387e085bf 0x229436385608793 0x203c40d83cb0792))) (q (q (w 0x126c05383e105be 0x1b2216fc0db00ea 0xd2445283e18c46 0x29c0f78899160a) (w 0x864427446780ea 0x5ac3cc4475908e 0x1b1c2358c6c88fb 0x119c5828349114a)) (q (w 0x36c03a849b008e 0x2ff41c2897e88cf 0x120e4d3816d0522 0x23d2243c1f703ea) (w 0x31b4073825b0002 0x26940b28205040e 0x23fc363865f0c4a 0x22942fd8a0d0c46))))) (q (q (q (q (w 0x1fc06d8075014e 0x64c243801104b7 0x1faa243c56f18ae 0x35407382810002) (w 0x26940c9816518da 0x23fc363865f0c4a 0x17ec506825b0c46 0x1d4053807f114a)) (q (w 0x120c008400181b6 0x7dc24385830002 0x126c542836b03ea 0x4bc2b78443008e) (w 0x412000c46705be 0x1fc385425b82d6 0xe14275436b80e2 0xa44255809f02da))) (q (q (w 0x23fc1b588ed072a 0x17bc0f481f5114a 0x425c868d03de 0x11c24d8467025e) (w 0x616f844300ea 0xa44097cbfd12fd 0x16b42fc84430a96 0xb7c02380010bee)) (q (w 0x7b40f9836a8003 0x119e1db897e82db 0x11c2a284838522 0x346a243c0010886) (w 0x121c2fc8aa503de 0x602382df0002 0xb7e0968171101d 0x2d22243c4b11675)))) (q (q (q (w 0x36416f816502da 0x11c000849b014e 0xd3c0b683e085bf 0xb843bd85f913f6) (w 0x1dcc09686c71696 0x29c452862305be 0x1d402380010936 0x122e0b8878085bf)) (q (w 0x181440a4497903a 0xc2c3bf44a19032 0x1db40b887f48617 0x7e40ad42df85be) (w 0x107a265c5b3019e 0x2474270441f82ea 0x222c1ca833d02fa 0x44255833300fe))) (q (q (w 0x4240868099060a 0x2d940ad828915da 0x2d2c0f981f902ae 0x126c0f68c6f1a8e) (w 0x17e426585ad00ea 0x11c2fb800105be 0x43631181648213 0x3540c986130409)) (q (w 0xcfc0be811909c2 0x1fc4458395067a 0x4bc00884ab0666 0x47457684eb060a) (w 0x7e40f6815716ca 0x31bc6a38b4b03e6 0x1d400082df0936 0x11c2fb85ad0bf2)))))) (q (q (q (q (q (w 0x17e42fb84cb0212 0x42600082df008e 0x1d426681751029 0x5d440b412f80e6) (w 0x417081088667 0x1f740ba87488213 0x2c6058880e8997 0x154226cc2430fe9)) (q (w 0x23fc210836b0c16 0x48c0f684bd114a 0x20cc1bd8c6f1696 0x1d424d85f90bee) (w 0x116425583950596 0x416f80470212 0x2122000c00105c2 0x20c44268475196e))) (q (q (w 0xc042d98a848213 0x213c45687728247 0xb2e03a8831101e 0xc7a16fc4830885) (w 0xa0c0cd44218c5a 0xc1c3e78bd68337 0xafc2c182b08907 0x1ad41f08a808563)) (q (w 0x136e03f834f0d2e 0x34a4464828f147d 0x1fc26d884f0fc6 0x18c40b244e9804e) (w 0x1fc14780e714d2 0x9c274887b0fd6 0x774123843c89d3 0x221ec0470002)))) (q (q (q (w 0x205a171c04705c6 0x44274880f09b6 0x126c01387151066 0x8c432586750dbe) (w 0x17e4467811d03ba 0xb8c000804705ba 0x2624397884685c7 0x273c61386970df6)) (q (w 0x91c21e84bd0246 0x17e40f981ed05c6 0x1b7c16e85930462 0x4542864b03ba) (w 0x8742ad4001808e 0x20c40bd8846808f 0x32b2091c84f1092 0x5ee1e58a451596))) (q (q (w 0x7760f8809b045d 0x212c43b83551075 0x1d42d7821d10fe 0xb8e14f8ce685bb) (w 0x10f60fa81eb118d 0x2492274c56f1599 0x28d227cc2490176 0x135227dc07517ae)) (q (w 0x12b416780e1032e 0x2f5c48f881f02ca 0x22fc4e281c10386 0x234433b8a630002) (w 0x204c03a85330bf6 0x4b440a880d1016 0x70450541c3901e 0x1d342668a631032))))) (q (q (q (q (w 0x4b40e180110106 0x279414087f50462 0x84002807500e2 0x2f5440a880d101e) (w 0x14620e1c023004a 0xe441c9839f17e6 0x20c3a68bd71466 0x1eac409807500e2)) (q (w 0xb3e406880f001a 0x2c7c0968651039d 0x445d0813d0256 0x70c3ee80e7059e) (w 0x202c03a850900e2 0x2034407800d0f56 0x8c0128bd5102a 0x5240b241c3806e))) (q (q (w 0x205c1a784fa8293 0x23fc5f541cf901e 0x12ac1ca88ba859f 0x1d3403a86f6873f) (w 0x87a266c4e51032 0x206440a87dd074a 0x317c3a4421f8e9a 0x87c26ac1750eb2)) (q (w 0x46401380ef00fe 0x1d41a284fd0936 0xe7a28ccba91116 0xe7e22c84e516a6) (w 0x133414f807f09a9 0x11641cf84fd0a32 0x222c5d4829100ea 0x11cc216439f92a2)))) (q (q (q (w 0x133652b87dc885b 0x2072044c02f0111 0x14ac43a44a18942 0x44a26ac5151126) (w 0x79c04e43f387e6 0x219c6388834813b 0x12fe26284bf108a 0x1d6a088c1111441)) (q (w 0xfca262c7590cda 0x30c33843f387f2 0x145612389f11852 0x2ec31d81df14b5) (w 0xdc28a84b7048e 0x146e03f88ec8a33 0x147e0d281d11415 0x22740ec86a10435))) (q (q (w 0x2cdc652421b8a7a 0x2c8c47845258bce 0x1e6c2568b0f08be 0x13943cc8bd909be) (w 0x171463d842f0852 0x1c843c787971166 0x1f04597452791a2 0x10bc2dd869f0d2a)) (q (w 0x167c2c683c31746 0x64c29385930b42 0x19cc390891704da 0x17ec46889270d12) (w 0x1e5c3c680750d2e 0x8c4073878f0f0a 0x25bc34b89ab14d2 0x1d42fd8673141a))))))) (q (q (q (q (q (q (w 0x22cc1f685e48a4f 0xbc467186950b3e 0x13c431387290d0e 0xfb631387050ab2) (w 0x41614182950209 0x9662f382590c39 0x29a214ac4790d29 0x7dc290452d851e)) (q (w 0x1b6c2cd84868a43 0xd441a786190e72 0x82441f8390890f 0x31843da420980e2) (w 0x168a2a2c18b031e 0x1f042b985478e36 0x14ac5c78513160e 0x17ec3128cbd134a))) (q (q (w 0x151a289c2cd0be6 0x57413545478f82 0x19cc14282330cee 0x11fa119c2cd0bf6) (w 0x1b941d38a05025a 0x151c36786950476 0xb342fd86250f82 0xa16119860306d2)) (q (w 0xa2c1b4832f1161 0x25bc34289470ab2 0xfc42fd8689197a 0x14ac30182cd0be6) (w 0x23fc287838c8517 0xe44007841486d3 0x118405783d30c32 0xcc41b4857f140e)))) (q (q (q (w 0x20b43dd86950656 0x229435d88ff10d2 0x28844c48cbd134a 0x17cc1f8854f1102) (w 0x7242958603059a 0x1302007c6b1100e 0x3c17d8b23095e 0x180c65e89a50aaa)) (q (w 0x220429585470f82 0x1eec0c888070a9e 0x283a007c8690442 0x8ec372800f050a) (w 0x1eec14585130a8e 0x17ec3128869105a 0x17cc1f8854f1102 0x21ec2958603059a))) (q (q (w 0x153c4408233100e 0x85c1b5400f900e 0x305a0c8c94717d6 0x1b6c34d8b1f08ee) (w 0x1ee4188830f0966 0x2a620e4c8671056 0x1c741c983c5079a 0x6441cc839d0392)) (q (w 0xd3c389845f0382 0x20ac3dc849b107a 0x1b1c47f852b10ce 0xe450689a5114a) (w 0x221201cc88710fe 0x12ac21384590b92 0x14a427285eb08da 0x21fc1db8d070ada))))) (q (q (q (q (w 0x1f5410b821d05d2 0x288449388d10e42 0x1d7c000888700ea 0x72640d830b02ea) (w 0x1d0c27986430c2d 0x131c442890b10fe 0x247c13f84bb053e 0x21e406a80e50fde)) (q (w 0x8c426d816514d2 0x34ac15f811d026e 0xb4c40281c10326 0x1a141018205058e) (w 0x1e7c3af81c905e2 0x20f40b5817500fe 0x424d884d110e 0x206c3ea88670f72))) (q (q (w 0x1c8445286230616 0x24544b788d10c3e 0x1d43138687141a 0x170445784e08393) (w 0x11dc499423389ca 0x22ec2ac839d087e 0x20145dd84bb0466 0x3540b2811d025a)) (q (w 0xa5c14787ef04fe 0x206c433882b0f72 0x25bc45286bb0c46 0x189c3438a21124e) (w 0x80c0e088870506 0x1fc10281b70326 0x1d450689150faa 0x2a445d41b790fe)))) (q (q (q (w 0x17642c984e50bd2 0x6dc44284591a06 0x249c43f803910f2 0xb9c14180751442) (w 0x213440d81c905da 0x20f400088870616 0x2b3430740a98936 0x1eb440241b788b2)) (q (w 0x3bc5bc8165025a 0x1fbc13c827f01aa 0xedc0db8885051e 0x8140e081930152) (w 0x1fc3cf875f0406 0x4426816b02ea 0xc2c40d87d505da 0x283448a88a50c46))) (q (q (w 0x60c0e4828300ea 0x170465a40a99036 0x29020c1c1bf0662 0x233c2b541b780ea) (w 0x21e401c83b70456 0x726000884d0152 0x20140e482db16b9 0x2134054811d025a)) (q (w 0x5d43af816b0f3e 0x1c436188788393 0x1d7c0e48165182e 0x250442680a902ea) (w 0x1d445286231442 0xcb4230838c8467 0x1a54184873d082e 0x206c119847708f2)))))) (q (q (q (q (q (w 0x58403e80790c36 0x221c433882b0f72 0x245c24d883d109a 0x1d450688fd11a2) (w 0x262c48f42338002 0x89c0ea8293041e 0x8cc0b280e70fde 0x188c24d883d0152)) (q (w 0x1bd2119c075114a 0xf02142c3cd01c2 0x341c1f0836b0a52 0xd3c01c846b0456) (w 0x2404142823310f2 0x126c41e884d0152 0x28844a088d1122e 0x403a88a50c46))) (q (q (w 0xe40e4881a8073 0xe4368885a8073 0x2a62d58bfc8073 0x69c10781ef057d) (w 0x82627282088393 0x1752119c1510885 0x8242ae428b9466 0x189c506870511fa)) (q (w 0x89c3a68217074a 0x8a40f3881912b2 0x3194104c7c300ea 0x286217dc7c3034e) (w 0xc2e0d3820f17f2 0xe4a196c1f31279 0xc1c17d8817179a 0x283447e87c3161a)))) (q (q (q (w 0xbec25e807100ea 0xda63e181a716c2 0xe6600580eb0549 0xe9e0428229187d) (w 0xd3434a43c18042 0x1cec584842f0852 0xdc4068a631156 0x70450c84ad001a)) (q (w 0x8c4114820f0616 0xf044f289250fea 0x202c3d5807509ca 0xda417d88171026) (w 0xa0c40e87c3034e 0x255c01283a68617 0xc2e3e181a70616 0xeea1d3c2290ca9))) (q (q (w 0x29bc114841d13fa 0x1f0c0d383a70616 0x17d440f430b86d2 0x31142c181e919f6) (w 0x2ffc5fc8925095a 0x83c61f81c10016 0xbec40b87c3034e 0x1bca17dc81906d2)) (q (w 0x1d3440c807509ca 0x255c183828a874f 0x1f0c03a8217074e 0xbec3a6830b1032) (w 0x84a145c30b035e 0xa2c17dc95903ce 0x1d32145c7c3034e 0x8ca145c28b00e6))))) (q (q (q (q (w 0x3ac27c81e903d6 0x2c12489250166 0x69c1078c3f06d2 0x1f0c14582091292) (w 0x68e0d187868167 0xe2104ca3317d1 0x5e43ba423397aa 0x1d22185c76f0517)) (q (w 0x10cc427436980e6 0x105420b83cb0ee6 0xeee2c88038874f 0xf061e184ad0aee) (w 0x2bba1e6c4b70a05 0x1cc4c943d38786 0x21ec609884e87e3 0x280c01c441580ea))) (q (q (w 0x118601b8038882f 0x440f82d1101d 0x11fe03a878d0946 0x24244a0801518d9) (w 0xe43138a210e52 0x1e342518001103e 0x6c200ac47f00ea 0x25ac25b800b139a)) (q (w 0xa7c28a8c8700ca 0x1fc600801088ff 0x1f74073813d00e2 0x250456c881708fe) (w 0x123c63681211442 0x1e3400a80010fea 0x9c25182910886 0xf5c13944c180ea)))) (q (q (q (w 0x6441ca84ab08da 0x117c38984ad0382 0x28344d288fd0a56 0x2afc3cc419180ea) (w 0x174c25684b709ca 0xf5e22c84191766 0x12b400889970f11 0x47c49b847f0f32)) (q (w 0xdfc1b980c71656 0x12ac23684990bd2 0xf5c2c985ab17fa 0x271439481910f36) (w 0x123c63688d10c4e 0x13040b5828d0002 0x128c148844308b2 0x128c24d8075004e))) (q (q (w 0x177c0108b6886e7 0x8409443d7805e 0x129c1eb80d30932 0x149c3c440d3805e) (w 0x2ac0b5828d04b6 0x424783730372 0x10bc5f941298946 0x2f5c5748a57071a)) (q (w 0x1e343d588130fba 0xdcc0dc80270252 0x28844a08a0d11fa 0x1d42518001091e) (w 0x70c5ce847c84b7 0x2f44154802d1132 0xfcc2c4858d0972 0xc7412d80ef1a76)))))))) (q (q (q (q (q (w 0x9c1b98a0d11fa 0xa44017800d18da 0x1e6a016c0750886 0xc760b5828d0322) (w 0xc743c68ad9102d 0x42478a211282 0xc7603a84a318da 0x96c01680ef1365)) (q (w 0xecc626831d164a 0x34c255839517fa 0x126c005800d005e 0x110c1488c6d0002) (w 0x11c40a402d8946 0x445ce852910de 0x76c14988990a46 0x1282069c0750552))) (q (q (w 0x27d42f5840d018e 0x9fc255828308da 0xe5406d81650a52 0xabc44c85230362) (w 0xaa40ed829301a6 0x126c013837312ea 0x1ca4382831d000a 0x188c50688fd0c4e)) (q (w 0x31b4000848f114a 0x34e03a84a30522 0x11a41c481ff0ab9 0x39c09e84e712ca) (w 0x20545eb812108f6 0x4a43c688190fba 0x27141b981b9004e 0x2504313870511a2)))) (q (q (q (w 0x128c000848f1442 0x145c008425b80ea 0x78c0f080db0713 0x5b406d816483c3) (w 0x148c06a81f70dd6 0x1406980d503c2 0x96c4528623063a 0x1d4251849b18da)) (q (w 0x1e641ca8aac81a7 0x11a4236847b0956 0xd2402b8a2701b6 0x23f44a0825b01a6) (w 0x126c0138a0d1442 0x128c6368001091e 0x182a069c075063a 0x5b654f8cd91866))) (q (q (w 0x5b417f831f0f9d 0xc7406984b71336 0x128c148849b06e6 0x146412d40d3800a) (w 0x164416384b70582 0x11a440b83491946 0x28841e1894115b2 0x11ec3fa89f511b6)) (q (w 0x126c3c680150242 0x128c6368001091e 0x1d4069802d000e 0x12dc10c879882db) (w 0x9244e28bcb095a 0xa3418e812911a2 0x34c016816d02d6 0x9c1b981b90002))))) (q (q (q (q (w 0xb603a84a30936 0xe742ae82ed1155 0x1d4313870509e2 0x13cc2f083ec81a7) (w 0xba417387431166 0x189c38288d10e42 0x10fc2de412980ea 0x1d417882970532)) (q (w 0x1f042d088b282db 0x11dc34a816d05da 0x1ca406981291266 0x1e5c31386870e0a) (w 0x5ac14687850f1e 0x120c26640d380ea 0x26f42c9881719aa 0x4a603a88190bd2))) (q (q (w 0xc9c009803f1145 0x1f740738a57027a 0x1eac2c985e119aa 0x4e03a83c31026) (w 0x4c5258ad70b85 0x2504234812905ae 0xf1439087050e52 0x23443138a210786)) (q (w 0x48423d87f513ea 0x1eac40580151032 0xd8463680d30f1a 0x6e400084eb091e) (w 0x109c22b8447004e 0xdcc2518443005a 0x2244175401380ea 0x11642558a6f0d5e)))) (q (q (q (w 0x29a43c4402d876e 0x95406b823101a7 0x17ac18280c705ce 0x1e8c4e5852906fe) (w 0x4a603a846d02d6 0x36c06b810501a5 0x285416284d7182e 0x27b42c689ff0462)) (q (w 0x28844a083f50802 0x1ca45fb812908da 0xb4468861f0c4e 0x126c013816b18da) (w 0xa441db84430002 0x34e03a80130946 0xe4c00c812b15bd 0x1fc1028c17069e))) (q (q (w 0x2cac00882c50daa 0x7341bf82170456 0x4a4069849906c2 0x1e141db846d17ee) (w 0xb424d80270f2e 0x189c39488d10c3e 0x250450688fd122a 0x1e8c0098c6d1442)) (w 0x128c22182910002 0xcc07502d6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072801),(1,14647012050793696149510),(7,614088988508747883508341940279),(8,1425454),(9,16309420188),(10,10469507131),(12,133605495111745),(15,96768768417927),(19,1753174),(22,9187573055923059630225),(27,1990871),(28,1982578),(29,15033811097),(30,9187564045424464994487),(35,111225898279994890608189487),(36,7932928700348475007112),(40,1062952877964779659),(41,14832722063),(48,792717107032866955),(50,1121499123901980838),(51,238047421874214),(54,138555110105305),(58,129),(59,1058472368484516015),(61,596758131813980357348623253679),(67,11678122127),(68,7969745625102869995655),(78,936842740469186696),(82,3984978658963569115150),(83,14362820694),(84,9187582064221826457745),(85,1278049),(86,282270278373146871828672757766),(88,1179738),(89,127005874454574),(98,1058470169729523858),(99,1135009371148263485),(107,1094496219781619895),(109,12483526683),(110,14832722058),(111,129207784546445),(113,132506721837198),(116,118477903405421912725274630),(120,8117414171427267051666),(122,7932924208295196278922),(123,1359887),(124,1094498966748487823),(132,886440030458426484283031822426),(134,235846989168654),(135,68009752032120252874825873),(136,599233709660650307295986245682),(143,8707921672963255632080),(145,886440030163260555902432714842),(146,14351864159359312551942),(151,126451421208593),(152,56630687957006),(153,27202970889757340920266758),(157,517946396431958042),(158,70370489188366),(162,534852967607865303783185719431),(164,1745010702),(167,1062978718702846090),(177,1080981566031528019),(179,12766061192959392145434),(180,136349106503745),(185,16980304061),(187,1094478076094898315),(189,465521976776258930930501771351),(190,8634112172066700132366),(191,131951596798017),(192,599233709661082659456545456166),(193,277330306792439746886575341625),(194,15436218470),(200,73450545549268138234568795),(202,15772434607),(203,255045873673483133110011969546),(204,12215091254),(205,337600488032556655317966019905505385111566),(207,747788327911460538984306098190),(208,1094503917570875530),(209,2312459644815663473045342135697422),(215,9866182799),(218,1058442681200550027),(219,32989308600346),(220,16644276344),(221,113652604392412726822567977),(222,166029477404710),(225,1094503911664967744),(226,129207784398986),(227,131953878499355),(228,8523238035801391882410),(229,126453501706305),(230,132505983885488),(231,1053968771003711502),(235,1121499123834839179),(238,8855374001421535002760),(255,3288653839),(256,16175161519),(260,576519582283071558),(262,1080966727188471920),(268,13208413754460270772311),(269,4888642616424737656740314982342811),(271,72544035498885959733739567),(273,1657386792259166225),(274,12483043386),(281,1058472919313989746),(284,73450582433781526690152601),(286,9187564044322335940742),(287,11289668611578937106450),(288,788213507405496454),(289,102264245592122),(293,111834013960417611940257874),(296,66498742205441671552958607),(300,67964488917103644906019612287985582114),(304,129207784399023),(305,12766227891567956033595),(306,752171509736661034),(307,1085496718383653069),(313,134156727894237),(314,72540272106373802984562775),(318,4722884453457749278807),(322,104584702257691367991099411),(323,1044959372725772352),(324,102264984453263),(325,123155503390744),(326,131951865233473),(328,1278096),(329,129204361502859),(330,1010196854678500961020067512386),(334,15772434634),(340,15772238001),(341,15033835673),(342,4612194984015327617083),(343,1094503914685292727),(344,9039999100032365584554),(347,1414228700761120794),(349,12550717455),(354,15704752234),(356,1040432130444902538),(357,13873068553795116367962),(359,1932103070121590798),(360,8965694149300729634845),(362,1035927976699158551),(366,623994928667409458959724453935),(367,1085491220020035740),(369,1121523313090437255),(373,136905372631185),(375,6936782002369686823057),(381,1040432130981937294),(382,1008903083084841096),(389,15033630744),(390,13208337187768711700553),(393,747778653221185014048957448206),(394,138554169589835),(396,138548666662977),(397,12766651160112598310992),(406,1094503917570891946),(409,15704342545),(413,1135044011537080521),(417,8154379716068944035988),(426,4722929496052166516823),(427,100957481266341228285886534),(429,15705186507),(433,136351656902713),(436,100065222246415),(437,11812552719),(438,2211030263823540322784191168659484),(439,129661279064764051601571852),(442,129207784546474),(443,1008927275427774604),(448,1835160),(449,1121523865665241272),(451,16107372656),(452,157241839927318),(459,828762948696744074),(460,9150418327106449653894),(461,104584701487576381735501911),(463,75264487757588882191867951),(465,1396214296614469687),(467,103372307846721725492936726),(471,584374197137547170310356443276),(474,846779546229506194),(476,12618608874393092939858),(477,124258908258418),(479,1035876298645831702),(480,97863179329587),(484,1089999758523105306),(486,8966198612941665493192),(489,1932160244524965910),(490,12766281934768450797660),(494,6494042130202483630215),(496,15827698274045075341326),(499,1121514516997619865),(500,1072109273214080733941170888747),(501,517963990832963606),(504,1504264404861640721),(507,138548129792065),(509,911200040096166663786538336303),(510,806214709829066834),(511,792718756770095243),(522,1117021358502051854),(523,842266599142613106),(524,1121530462734835865),(525,129207784521771),(526,1121529914053157089),(527,4665404862538723675847114367557646),(528,8966081500107618345143),(529,1843286),(534,4612231007314721300560),(538,359),(539,12618392664777339625542),(540,424),(542,133603213631629),(545,1278104),(548,824254950485975175),(549,1245281),(553,9187437916593593720982),(557,1121523314298642585),(558,1121523865061081240),(559,13356005721448725102683),(560,1761394),(563,8892344074404132757649),(567,517964540790104090),(568,1094478076094898330),(570,108208011476459914353393751),(579,11693407051768969978620065752717767249644155453446),(581,136349643374657),(582,1761436),(583,16912711804),(585,12765664863547799822362),(586,8486322025807343648902),(587,16644243576),(593,1835164),(600,194620672491619),(601,194621209362531),(602,194621209395299),(607,203425893236837),(610,7505070978808051422927532427984912),(613,12214992950),(618,7342856267819662037427588050796586),(620,12483428410),(621,481935193746563098),(628,9298280541962477576307),(629,123709622419609),(630,299613227610234533880162320418),(631,8634098644228005576842),(634,75264561580639609889235120),(635,12765664862997775466522),(637,1035945567005966350),(646,63145347830456800377835441619514777626),(650,1094498968627798199),(651,157233317101590),(653,12323479010008984322095),(655,1085470326815842439),(656,129207784415402),(658,19084694388333093486258842992169239596609037684083387621867554),(662,11437526309087952166962),(665,15032909871),(666,1035927981665935530),(667,114361894051976),(668,12618090917005437362198),(671,9298095841595022508138),(674,199027308847139),(681,103373709506519208892252182),(696,792719855811936392),(702,9150422813657874776121),(707,15033835695),(711,73450582465323217091780786),(718,757657087291571744494617780242),(723,1085496716571312273),(727,1135039055814598703),(743,413),(750,129758144512209),(758,1121523865665069209),(760,1040455773099319471),(761,563013732679901244),(765,3539072),(766,563016481593196636),(767,59848248285541806252294279),(769,563009333223759931),(770,544997684231733304),(771,547222695745580433061920735368),(772,75264672225056010184048814),(773,1044962122311319761),(774,581901642305997168734142685359),(775,1013428677374443677),(776,14351864145614343323654),(778,14499438098204019736582),(779,1747451634491129890),(780,14942159955973048975366),(781,15089733908562725388294),(783,3449143),(784,856730677998323770544490209351),(785,3514655),(786,3547451),(787,3383424),(789,166029410197518),(793,16107044961),(794,990895283591422106),(795,130307900326090),(796,3350817),(798,1612345298024849446),(799,1805998429646946338),(800,3187043),(803,1094503917570973871),(804,35738154893360),(806,936845490053587086),(807,8707705472689995227281),(813,111829881506892948957519927),(814,6936682921528885657740),(815,3547439),(816,1094477526070321287),(820,828762948562706598),(821,117659959230487),(823,102816619356307),(824,133603213631642),(825,3547447),(827,576493741612089370),(828,100615582834826),(829,56630755123222),(830,138550948364315),(831,14020088512500852293692),(833,32342123342433154566053902),(834,11806479192865622130736),(836,3547457),(837,32438948806682),(838,1099011914909532372),(839,9298212957725321977899),(840,3320792277422692532264),(841,129758144512189),(842,15052993570294320398402),(843,416),(847,1657393389933232205),(850,8929264580848835149969),(855,132506923434129),(858,428),(859,8523350641186648252554),(860,30790016974870),(861,3514711),(863,32040223802814887316750346),(864,9187564043226314358984),(865,129204361502862),(867,3514715),(870,62870636657580721998741638),(874,104580717175522187203534930),(875,122408203798455938494070850),(880,63779392733266),(884,10201727040),(886,8633913996085943459883),(888,3383659),(892,517972787127312410),(894,183632065593358),(895,32040297801453765893636102),(896,1085494517279613073),(897,111834567592453645087014962),(899,13651153631026661179442),(903,1053908840372183095),(904,7674638264415126954119),(905,576520133112717354),(907,183623811121175),(908,132506923434186),(910,4722776358269995270214),(912,3449209),(913,13872496542763753201752),(914,136355549880537),(915,4722848424660730306640),(917,1008909683174793355),(918,101167352135815),(920,1013430876934668433),(921,9298276039463033012434),(922,1085463728604979342),(923,15772434619),(924,247615514018863101733507317766),(927,563013732679901276),(929,7627097172625338603273428251639856),(931,1044962122311057582),(936,463901001410535438),(938,133055068422323),(948,8929061901822569136274),(968,6936818041613878354063),(974,16107405424),(976,58830449360938),(997,432),(998,114856808354456190638047291),(1000,8966176093294126874833),(1003,1121529913046376658),(1004,13577884602226021564470),(1019,1053968771003842574),(1093,131951059410991),(1095,1053968771003842607),(1100,15772024847),(1101,103366643826715),(1102,1094503917638443206),(1103,119311441690777),(1104,16644833400),(1105,2028466291749516060052333485178886),(1106,3506304),(1108,8634112177563386011744),(1109,576527279736946744),(1113,576527280542253112),(1114,3481959),(1116,586854611351677453964606570566),(1117,576522881690370096),(1119,3547423),(1120,1058448728514674830),(1121,828762948495417479),(1122,103366643761179),(1123,1094478076094898346),(1126,420),(1127,15906332826),(1128,3440768),(1130,11142315338119512449038),(1131,9298240007368015487118),(1132,1044962120431952007),(1133,1094477525801844870),(1134,8965964399368870273158),(1135,109962371137673),(1136,109962371203209),(1137,65289373785565913397985414),(1139,1062978716488294539),(1141,1540294300318351379),(1142,12323479010008984322062),(1143,6493938540813246103686),(1144,2028478672963555933725056765018140),(1145,14026924169),(1147,128653061865537),(1149,20771641885506027784754795814830170146),(1150,3481935),(1151,3514703),(1153,102814874558598),(1154,166037731803183),(1155,12550643851),(1156,3416379),(1157,1085496715363197073),(1158,108207716328554185647472710),(1159,130306893127828),(1161,1040432131049119914),(1162,3481903),(1163,3449175),(1164,96768768565387),(1165,963870386218524806),(1167,129207784259722),(1168,96768768458891),(1169,1558366973212573755),(1170,1040432131183337622),(1171,3416445),(1172,69822365957758154433585297),(1173,1121496924475826326),(1176,104579020079579251822182474),(1177,4237577169922119083631047376055497164277121058),(1178,1058448728581857446),(1182,1094504467595583658),(1183,3383631),(1184,3416411),(1186,103366643802266),(1187,563012083009585200),(1188,1040428282691068039),(1189,8523413693229625106566),(1192,16107307120),(1193,126455515504777),(1194,481918149437308975),(1195,1044962120432017583),(1196,1040432130981970062),(1199,9150548933144977547322),(1202,13208413754460270542886),(1203,16912449561),(1204,1117025214578606256),(1206,990889235337871500),(1209,123709286932626),(1210,15772238013),(1211,3449203),(1213,10201727066),(1215,1013430876397731993),(1216,100954161410922488376541198),(1217,16624574905800796888285198),(1218,83572547919888),(1219,14027415707),(1220,3416435),(1222,12618608837559453409302),(1223,8560329690579020923014),(1224,8597223194669492920498),(1226,66498779342142890883367052),(1227,13208332681419566800943),(1228,129207784136843),(1229,129207784038539),(1231,12618536779965415292950),(1232,8634040080387332194393),(1234,3481963),(1235,12685009038),(1237,3416427),(1238,100953939833753197487767566),(1240,842273747645841542),(1242,132506722107501),(1243,1612416766616289350),(1244,1080959577744744497),(1245,10201284673),(1247,132506923581627),(1248,14027415695),(1250,3449191),(1252,72544183090809514660061227),(1253,9150670557827942711496),(1256,1062942976655319104),(1257,8966158069546815512711),(1258,9298280542513307254996),(1259,113643749955257344492765209),(1260,16912449553),(1261,9187577558973267247304),(1262,16912613500),(1263,8486326530506415587462),(1264,8486466127797655748697),(1265,132506252378321),(1266,1094477526070509718),(1267,1094477526070542490),(1269,119311374540934),(1270,133605831188693),(1273,563016481593032760),(1274,576511335945879578),(1276,1414224295265525786),(1277,1558304301049856059),(1278,127007620407462),(1279,1099011915513651410),(1286,3473536),(1287,563012083009781840),(1288,132505110650929),(1293,1040427732666998930),(1294,7674746351355872551052),(1295,102816082608270),(1296,3408000),(1298,1099011914909311159),(1300,576491542320398358),(1301,129206375235754),(1304,8966176093294126874824),(1305,2744448),(1306,70373710807054),(1307,13355924648406880313355),(1310,139103053611165),(1312,576493741612023834),(1313,8965964399369407144070),(1314,4722884447410435317786),(1316,1360219038525284394),(1317,576529479565672540),(1318,9187577559523492823249),(1319,12618090910408166268950),(1320,12618090910408166268998),(1323,576509136654090295),(1326,157231907782663),(1327,9187564043226314383574),(1330,73752592536779443454320793),(1332,1396163716999209010),(1335,136905372786896),(1336,1035929081647349934),(1337,123709823778905),(1339,203417369329699),(1340,1044962122311319752),(1342,1040455771018903687),(1343,13208413754460270772294),(1347,7969817682696907849863),(1348,6899915550115495207051),(1349,576510784109502506),(1350,132506990543037),(1351,1121530463808970968),(1354,1121528813870317752),(1355,12550815898),(1358,1558296054712582203),(1359,129758144512204),(1360,1094503916228755635),(1363,136905372786877),(1365,70374113460238),(1367,129206375235771),(1369,9298280542513307295960),(1371,133605830647955),(1373,76171477315285565692346578),(1374,1540287703315832914),(1376,132506654998729),(1378,8117337594290481823883),(1379,133605831123122),(1380,76171514204273961841959128),(1383,13355960682153648021546),(1384,70374113493006),(1385,9187573055923462873301),(1386,2028456387322249135360833805762570),(1387,2535600816102142132265419658395682),(1388,1558314197728321565),(1390,8458366497383761163934009743867930),(1391,2028466291749516060051783729364998),(1396,1558314196654506013),(1397,1094503917571096746),(1400,2028466291749552949036331521163270),(1401,247615514129584100224161562642),(1402,15385161086953331720252),(1405,8117522258917835604108),(1407,62128917282904),(1408,96718788444595699669467183),(1414,1040455772025577647),(1415,114852675792886373922201692),(1416,1089974476467519658),(1417,76171477315286115515269330),(1419,12619077197077225750535),(1420,1094504467595583690),(1421,183624683593798),(1422,117269494144196338226946082),(1423,14942272563556993163270),(1426,133606435250378),(1427,127008761258150),(1428,2028448957264014187361744988528646),(1433,1425423),(1436,12214607926),(1437,576524531696156754),(1438,13208918158718316372055),(1439,788210208870621318),(1440,247615514018863101733507391494),(1442,842273746773524627),(1446,139104396075234),(1447,94018647244934),(1449,123709890822301),(1452,133605831155925),(1455,132502896590990),(1456,11745411214),(1458,990895282651816076),(1462,120956816408724),(1465,623997044361407791259610415304),(1466,1117025214578606255),(1467,8633913964753821999162),(1468,98416425255046),(1469,8966135548799832473746),(1472,8523413684433464967302),(1473,1040450824424702118),(1478,127008760782983),(1482,15705284811),(1486,1504258906229702670),(1487,1085481871218172070),(1489,1540279456911474743),(1490,66497856752715635302170762),(1492,1835152),(1496,132506923581610),(1498,571996610354779223037291446446),(1502,13208386729564038815782),(1503,846779546095444138),(1504,103366643810479),(1505,1558296054712647739),(1508,824256600088977543),(1509,1135043461848514738),(1511,65289373645952675547840646),(1512,136351858450599),(1513,1040455773099180166),(1515,126458199072832),(1518,121510397894802),(1520,102816082509966),(1521,9298248963432396005392),(1525,1504261105521393678),(1526,183631797108750),(1529,247615514129579596624601300998),(1530,1058470169796796554),(1531,138553297805468),(1532,1040455770549117063),(1533,6494042137350181625991),(1534,123709286916241),(1535,96768768532615),(1539,9187559539076259971256),(1540,15906234534),(1541,15705309290),(1542,7969898747490334834833),(1543,132506655137993),(1544,1121528814205984944),(1547,1558304301117038618),(1549,131957033476281),(1550,794714),(1552,963886882651439303),(1554,6863017556168821358738),(1555,75264155684704996470218931),(1556,1094498968627724434),(1560,9150548930945954291766),(1561,136355549880529),(1563,8597218681173656813710),(1564,131955691233424),(1566,15200693639618629533776),(1567,96768768655499),(1569,16912449633),(1571,1612345848116207654),(1573,224308023345251),(1574,14027415690),(1576,1135033558256771143),(1580,9298276032309361516649),(1582,9150639029324163661929),(1586,129204428857510),(1589,8929287105992522424466),(1590,1278042),(1595,153825742750172195952898288657786420150278),(1598,500184299868763656465291255862),(1599,1058449279075877039),(1600,1932092074401251350),(1601,102815746990234),(1603,1094477526137757831),(1606,101167351849095),(1607,136903225057464),(1615,1040432681274720431),(1616,563016481593065532),(1617,601692661014597148005957599258),(1618,4192710258614144095408718211193115768867061794),(1619,11437499272096421175318),(1622,576524531696025650),(1623,103366643802259),(1630,28455182449),(1631,183623408468015),(1632,1504258906229653551),(1633,1396163716999208998),(1636,1288079525166833686),(1639,100953940049925980071526414),(1641,126454038577217),(1642,1099011913835569335),(1644,130306087723150),(1647,9150404794861318774800),(1649,123617277192009961460531234),(1651,1040432681274515591),(1652,837770698042949747),(1655,1558357077675171899),(1658,183623811121199),(1662,1040455773099180175),(1663,824255500577259655),(1664,9187573055923462873297),(1665,1121530462734844057),(1667,1085497267669303441),(1668,936845490053587080),(1669,4722884429816101527578),(1674,534854781291855221996496420998),(1676,11585037196439035527179),(1680,16913195132),(1681,1693423836756484184),(1684,117659958722583),(1687,1090000315057922230),(1689,1085481869942857870),(1691,10470252679),(1692,129207784399002),(1695,12483518599),(1698,8117526745474831425676),(1699,16980222109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2087246 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac58b8adf0725 0x1b5460b834f02be 0x23f44688917058a 0x1d45108941141a) (w 0x22ac03f819a81a7 0x85c11584e50022 0x6e424d8d070ace 0xb7c1b08443005a)) (q (w 0xedc00c84ab084e 0x1d425180130522 0xf0c58f846a820b 0x12b425987330db6) (w 0x2c5c08285290a22 0x131c35782c5069e 0xb43c787850ade 0x269447e88d1122e))) (q (q (w 0x31b45108941141a 0xb7c181816b0002 0xedc00c84ab084e 0x128c009849b004e) (w 0x41603a82910886 0x2af429d83c31575 0x109c08287991396 0xb7c25582ff0606)) (q (w 0xedc46889170032 0xb4000849b004e 0x110c251801302d6 0x73200cc0750522) (w 0x2c4c282402d845a 0x27d406983c304ce 0x123c23d88130f56 0xd8418182ff0002)))) (q (q (q (w 0xb42558459084e 0x31b4013878d0242 0xa441db80190936 0x1d425184430026) (w 0x133c0c18a68805b 0x20545eb823114ae 0x27fc2c684ad0fba 0x27b406b88170696)) (q (w 0x126456c84690802 0x25041e183c508ce 0x27d4016861f138a 0x48423d88d11442) (w 0x1fd42478c6d004e 0x204c00a80010936 0x153c00c878d1016 0xa4422184a30026))) (q (q (w 0x69c17d401380ea 0x66038807f0022 0xb6255814b013d 0x7a40f58b65027d) (w 0x246401684a703a2 0xb610884590026 0x34e25381e90c69 0x54c02d80c90015)) (q (w 0x15c4017806901a6 0x16e009864d094e 0x11ac1fd834f10ed 0x101c2e983c309ca) (w 0xe540a38bfd0b56 0x34e08e83b7094e 0x34c5b28b4f03f5 0x189c38286971282))))) (q (q (q (q (w 0x1d403484a708b2 0x212c10e894681a7 0x34c407884910a2 0xbc02d802d0022) (w 0xedc1ad88d70ae2 0x1274009864d072a 0x2bd4351402d806e 0xde03a8beb0a56)) (q (w 0xedc59280a913b5 0x15c6a2405b8766 0xeb41ae804d17fa 0x7bc01680348153) (w 0x241c06780f10226 0x16ac20c80fb0026 0x425484a70936 0xb61808009000a))) (q (q (w 0xa0c0b280d508a5 0x1a1c31182f106d6 0xf2416e8627114a 0x15448c80a70022) (w 0x54c163811d026e 0x126c02f80cf02b6 0x1d41db8001094e 0xb14295848e81a7)) (q (w 0x1e741e48705008e 0x1d405380db0c4e 0x1394305851a808f 0x1e7438288ff07f6) (w 0xe5424d8627114a 0x35e03a84bd0002 0x34c06b89210021 0x35a06dcbfd076e)))) (q (q (q (w 0x3c61138011076e 0x25407880cf12d9 0x20400840f1894e 0x3c406980db01ae) (w 0x56a069c3b717fa 0x36e10889a703d6 0x46c010829f01f5 0x3ee0d788f30226)) (q (w 0x3ec06d851b0021 0x229447f8291019e 0xe5424d84bd0d82 0x12a461c8301094e) (w 0x223c008410580ea 0x4c06780fb01b6 0xe5424d810515a6 0x4162548c39094e))) (q (q (w 0x229447f8b9d0309 0x44608807f004e 0x126c08282010a7a 0x41603a8c39072a) (w 0x126c25d85dd111d 0xc7c4c74129872a 0xaa41ae8005026f 0x4409486c1097a)) (q (w 0x2d7c24d85650ac6 0x174c2d5840501f6 0x4142b281e70bda 0x126c18083031872) (w 0x9a41b440fb8952 0x23fc47682bb0326 0x8c446888a50c3e 0x126c305859116f6)))))) (q (q (q (q (q (w 0xda2082c075072a 0x330c26541299986 0x51e03a88d10c3e 0xa245b0814b8326) (w 0x4142c182bf02db 0xaa2082c49b004e 0x55c4b98105130e 0x79c0f881ef16ca)) (q (w 0x174c009822f0506 0x42f689d50bb2 0x3ec4f184a9094e 0x1fcc63e80a4820b) (w 0x2963f187eb0fda 0xaec05280e71451 0x12b426b8231049a 0x126c013868d0b1a))) (q (q (w 0x29603a89730002 0x9c0528b1102d9 0x2d45e7416d8936 0xe540b680070176) (w 0xdc429185030952 0x2d619e83bd06f6 0x7bc05a81570521 0x129c2e681e7045e)) (q (w 0x41419e83bd06fa 0x2d8205ac0fb13c6 0x5b61448b7b09ae 0x160c0d48b8d0429) (w 0x25cc0b682bf11ba 0x7bc0098b6502ae 0x411781e70b6a 0xef41be8503094e)))) (q (q (q (w 0x3ec4f18d03067a 0xa0c05a416d820a 0x160c58640b582da 0x8bc18f8c9f0b6a) (w 0x2d420c829f19ce 0x278c082833d0a06 0x2d607d849b0002 0x138a082c5831321)) (q (w 0x25cc082859104ee 0x339c18f88e301d6 0x140c19e84a90936 0x106407d80010b6a) (w 0x278c2f6833d053e 0xe7c008416d81f6 0x60a0cdcbff0307 0x2d40cd8119003e))) (q (q (w 0x3ec25485d913c6 0x7c01a8d14803f 0x323c24d816d0026 0x468185b50952) (w 0x319425e401f81f6 0x2d40c18bf90352 0x425489d513c6 0x330c3ec403581f6)) (q (w 0x189c46887050c3e 0x9c61f81838326 0x84a0cdc0750936 0x9c0cd80850306) (w 0x25420c1c0750936 0x440cdc88b1176 0x13944f180350306 0x12a41ca800113aa))))) (q (q (q (q (w 0xa0c0b680b501f6 0x66a01ac075003e 0x6bc109418380ea 0x135c0c18011014a) (w 0xef43468371096e 0x126c272833d0b9a 0x29620e8283072a 0x64c24d8147004d)) (q (w 0xbfc18f84e1028f 0x51c4fe41838936 0x2aaa0a3c183060a 0x94109801100fe) (w 0x52c03a84e1060e 0xe5401a80a5028e 0x5b401380b501f6 0x7e00f82830936))) (q (q (w 0x1c0e8897316f5 0x1fc00884950a6a 0x12e445288ff11da 0x87a01ac0750936) (w 0x4403f888b083e 0x126c013803500ee 0x2dca01ac39513c6 0x7c01a833b13c6)) (q (w 0x407d80b502da 0x2240d9401f8952 0x84c03888ec806b 0x23b2044c49b00ee) (w 0x126c03889c1053a 0x18841c640a5872a 0xa74487834918da 0x129c1ca80010bba)))) (q (q (q (w 0x3c40448010816b 0xd405a88ed00fe 0x101425d8039072a 0x12a41d98b7313b6) (w 0xedc45286c711fe 0x126c0138001003e 0x12a4603829f00ea 0xd600f83b3076e)) (q (w 0x24401786c3026d 0x54a044c3b30936 0x594636811d00d2 0x2cec311807f0796) (w 0x2d603a80390d6a 0xe459d83cb18d9 0x23c0a980fb80ea 0x89c5ff86c31236))) (q (q (w 0x44c06a80b50022 0x182c25684bd0112 0x7c25385930b9a 0xa7c01384a9006a) (w 0x543fa40898936 0x1e7445d821d002b 0x4de03a84e50022 0x2a2c2ab8b771011)) (q (w 0x1d400a80c7051a 0x704313870518da 0x4dc36180158422 0x44c5b680970122) (w 0x1d5406180bf152e 0x174c20384e507c6 0x129c1ca80010112 0xa7c254801f076e))))))) (q (q (q (q (q (q (w 0x2a044c0750936 0x3c406b801117f2 0x32c06784bd01a6 0xedc01a83050112) (w 0x31e00f83b3075a 0x31345da81f30369 0xecc24d829d0bba 0x7dc63540d7875a)) (q (w 0x1a9409b83b5152e 0x93c06380d709ae 0x33c20280cb0ba6 0x126c14f83050112) (w 0xedc1d683b3072a 0x2262548035003e 0x2d625680b5004d 0x14a43138c3d0f39))) (q (q (w 0x2d414e85dd0152 0xe5424d86c30022 0x13942c983b7094e 0x24408a80d50bb2) (w 0x42da84050236 0x7c04484a91a06 0x54c00a40b580ea 0xe5c05d8b81152e)) (q (w 0x12f40698b790016 0xbc049831f016a 0x45408d80970122 0x424d85b5080a) (w 0xecc1db84a7072a 0x13946818035003e 0x1d425480890bb2 0xa24016813e802b)))) (q (q (q (w 0x54c0ad83db05b6 0x2ff42d580cf080e 0x4c054806900b6 0x12a4253801f002a) (w 0x2c0200fc2a1002b 0x2744407402d80ea 0x1a2449f838f005a 0x41fd870d0e0a)) (q (w 0x4400c802d870e 0xb1c0f781e91226 0x174c2728015072a 0x1d445d40358952) (w 0x200c00c86828113 0x4404488771096 0x34fc0308241042e 0x2d940ab8289027e))) (q (q (w 0x542538395006a 0x276c1d680010a9a 0x174c27283b70766 0x24600980690952) (w 0xb6c66a83f902b5 0x7c00980690122 0x2ff414184a70b56 0x276c19688ee803f)) (q (w 0xc1400280590b56 0x16c62689c1009a 0xedc1d983ad003e 0x4fa00fc0150952) (w 0x2d940fd815703b6 0x7ac031814e80b7 0xf400982af00b6 0x30e42b2853d0542))))) (q (q (q (q (w 0x174c00f8015094e 0x278c1e6403d8952 0x174c19e803d0d1a 0x55a01ec4a90936) (w 0xaa40f88c4d00ae 0x18c0ab405b894e 0x148a031cc4d00ae 0x18c57d81eb03f2)) (q (w 0x2b42031c4a70026 0x3134473801100fe 0x7bc4ba81f70692 0x18e03a839500c6) (w 0xac4048c2db0025 0x54031409783b2 0x2bea01ec03d0b56 0x10f425c8d011872))) (q (q (w 0x126c00982a10a2a 0xf400f8015094e 0x28cc66740638122 0x2b1c13880f70162) (w 0xe5461c8ad30972 0x18c053803d003e 0x1d400a82a10936 0x1dec0b7875a8153)) (q (w 0x1d6a05ac0750e4e 0x6401b40bb8666 0x1d743ac874d059a 0xde000874b0ec6) (w 0xdc0b781750edd 0xdf401a8afa806f 0xcf428183bd06f6 0x5425484a70ba6)))) (q (q (q (w 0x2d401b403593c6 0x2ec01a859312f6 0x4c15080a913c6 0x7c1418015072a) (w 0x126c03180a7007a 0x25ec03f82ce803f 0x17c405d8011114a 0x1d424d83950bba)) (q (w 0x75457d8136806b 0xd425e8a2b12ea 0xef41bd837106fa 0x16d44f189db0542) (w 0x12a4253839513aa 0x7c000833b002a 0x55c066813e806b 0x269c06d81d303d6))) (q (q (w 0x23b403f8011186e 0x129c1ca849b014a 0x229414888ff0aca 0x29342b284bb09ea) (w 0x7c25485d3151e 0xde03a80351872 0x29447680e31665 0x126c1ca88a511fe)) (q (w 0xf603a801f0976 0x12ec01e853d0bb9 0x16c07d403d803e 0x12b425e853d0ad2) (w 0x173401e860b154e 0x29c00f80370b26 0xd601a8c390936 0x8f4305821b0979)))))) (q (q (q (q (q (w 0xc7c54b8b4513be 0x126c00382450cde 0xde1d580010676 0x1b04608853d0979) (w 0x12ec4df888e807b 0xb6c57d403d807a 0xef41be844300c7 0xcec00a84a71872)) (q (w 0x10145d240a98002 0xb0c15f85d303ae 0x79c0f881ef0aca 0x2a401b803d13c6) (w 0x129c1ca849b0022 0xde000833b0952 0x2d7c1078a890109 0xf60e8851f0452))) (q (q (w 0x69c4ac84bd19f9 0xef45b98371155e 0x126c0e8803d1872 0xdc000833b0952) (w 0x7c00a80350542 0x31344e08060806b 0x44272802c806f 0x23fc05289130c16)) (q (w 0xa8414183950936 0xedc1d680010a9a 0x1c40f481ef058e 0x1da416d8442805b) (w 0x26400388e1003a 0x7bc35a802d11de 0xb625e82a103ea 0x11a01eccff0481)))) (q (q (q (w 0x2642b881eb057e 0xe5424d88e104e2 0x401e8011076e 0xa0415e8d3e807b) (w 0x55c0fd88ef003a 0x110c25380690ae2 0xeb4000854d007a 0x29f44ed403d876e)) (q (w 0xa2415e84050016 0x2bec5b2815702b6 0x23c02881fb0886 0xa8425484a7007a) (w 0xedc1d6854d097a 0x419d8035005a 0xe1a01ec015003e 0x174c27280751176))) (q (q (w 0xe5457d815b080a 0x110c00a84a9094e 0xb401e8217012a 0xedc000801f0676) (w 0x110a016c015006a 0xf600a81ef00b6 0x1c142bf855702c5 0x8c434b86271312)) (q (w 0x13940fd82bf0a52 0x101409f85d303b2 0x2d940ab815b07fe 0xe5424d844300d2) (w 0x25d41db8039094e 0xdc14e8bfd095a 0xb400a801f007a 0x7e03a80350952))))) (q (q (q (q (w 0x1c1400883fb070d 0xb603a80010c4e 0x1d443b82751105 0x1fcc1aa87ea806b) (w 0x2f4c0c9826d0fc6 0xd42ae821717f2 0x2344382861f005a 0x9c01c84bd0c4e)) (q (w 0x1d4000849b0cd6 0x1fc06d8010805b 0x23fc47684a700e2 0x101427a8291114a) (w 0xe5424d89e30b56 0x157c54a83b70bae 0x7c25485d90aca 0xa7416e403780ea))) (q (q (w 0x126c1c782050692 0x229447f807f0002 0xf603a85fb0cbe 0x155c1fd85290bb9) (w 0x189c382803d1032 0x140c0d384d70022 0xe5400080650326 0x7c2ec84e5191e)) (q (w 0xf603a80370952 0x2cec40b84ad0e6d 0x207c40783cb06aa 0x7c2eb85930002) (w 0x126c01380390952 0xbb4016404780ea 0x14a42ee84e50a06 0x541ca80890aae)))) (q (q (q (w 0x7c2ec84e5191e 0x11c01e80370952 0x5fc03a86270e0a 0xb60238037002a) (w 0x12b459d83cb1375 0x126c0138047005a 0x7c2eb8593002a 0xb603a80390952)) (q (w 0x1fd440780d91991 0xe1c044821d0ede 0x139400888a50c46 0x154c27b403d80ea) (w 0x203c06c812d0796 0x250401c876f0fea 0x188c46889170d2e 0x1afa023c075114a))) (q (q (w 0x19dc27b8045046e 0xb34507812d056a 0x5c43b687830ee6 0x242401e81fd0072) (w 0x1a5c4c484bf1282 0x139404480470442 0xe54254801f0bb2 0xb40538001070e)) (q (w 0x1d400a80370936 0x7c40f78afa805b 0x1bc03483bc808f 0x3e45fe825080a3) (w 0xf4107821109ae 0x2bec03181e9014e 0x126c281804700a2 0x176400a84a7072a)))))))) (q (q (q (q (q (q (q (w 0x175c2d58037191e 0xb400984a9003e 0x4b40ff8164802b 0x1d8c3a58cc30d0a) (w 0x4073817519be 0x205a00fc49b014e 0x1d340c8812f0fa2 0x29c2548001103e)) (q (w 0x5d44c2402d8936 0x2064016880e806f 0x12dc10c8758805b 0x644468875b138a) (w 0x5d43b0875d0ec6 0x30cc25680b1005a 0x12a42db89e30d1a 0x424d80a7002a))) (q (q (w 0x11dc292402d80ea 0x1a1c38f8729046e 0x4b43138cad148a 0x1d2c3a78595059a) (w 0x1d343ae87450ec6 0xf603a83cb0ec2 0x126c05380b102ea 0xe4202dc001002a)) (q (w 0x23fc2568c33050e 0x20742ca88a51676 0xe54039805b103e 0xe4058803d0796) (w 0x400a849b014e 0xb601689e300ea 0x39c69483691359 0xe3c0728af0807b)))) (q (q (q (w 0x1b1c0b282850722 0x229448b862311fe 0x4b43d5881311a2 0x29c03980b102ea) (w 0x237c140405b80ea 0x1c45af40618226 0x35466481650022 0xc0425480cf00c2)) (q (w 0x8c452081c11872 0x5c43a082cd0cee 0x1d4c09688a50c46 0xf944ee805b0e9a) (w 0x126c0008395005a 0xc0c25382df00ea 0x16e26c802d1872 0x39c3d387e70e71))) (q (q (w 0x18e0968165050a 0x1ea40738b410279 0x203c03187db0ffa 0xe3c184831102ea) (w 0x126c05380730722 0x23fc31188d1122e 0xe5403a88a50d8e 0xb602d802d07ca)) (q (w 0x1d4c3a4801f0e99 0x1a1c30f8623005a 0x16c31388d1114a 0xc6a00fc075002a) (w 0x7043ad87130bc6 0x7fc10a88c105e2 0x9c14781290326 0x1d243a987630936))))) (q (q (q (q (w 0x234430f86270d0e 0x1c445286c711fe 0x1d4000807f0022 0x16e0c88038805b) (w 0x126c01384a906aa 0xb43a6406380ea 0x543b0801f072a 0x1ce42148412805b)) (q (w 0xc442318065824e 0xe441c7813d0612 0x229448b88ff005a 0x543b0839511a2) (w 0x39c3a987450eae 0x1d424d80270e92 0x6340c48982805b 0x1d4555408f8316))) (q (q (w 0x7c4ba8d2e812b 0x1ecc21487388133 0x264592886110e6 0x59423181270826) (w 0x234445289170c46 0xc4418481310692 0x540168073012a 0x1d424d8027072a)) (q (w 0xe54016807315a2 0x2c9401c409580ea 0x103c1a484870133 0x23fc1c8838f0612) (w 0x1f9c3ef87f3114a 0x39c07282d50f4e 0x1cc098809501c2 0xe5424d8027005a)))) (q (q (q (w 0x19204ac0750002 0xd2c0b288631146 0x1514184831106a2 0xe441c7803d17d6) (w 0x245c31188ff134a 0x105446888a5141a 0x126c0138395012a 0x1d40168073002a)) (q (w 0xcfc543402d8162 0x56c09a80510016 0x99201ec2db02aa 0xa0400889b90382) (w 0x1d40778bc9057e 0xf4064800b07fa 0xb6c01684a9094e 0xf603a801f120e))) (q (q (w 0x29940aa80c307c5 0x16540b44051819e 0xb6c02889e3007a 0xe400f84a9094e) (w 0x400a85b10936 0xf601c83cb0522 0xfda028c1750eb5 0x279a01ec001007a)) (q (w 0x3ac0058903158a 0x278c067806101de 0x4c25484a70762 0x186016801f048e) (w 0x4d42db897319a9 0x4c0308c390ce2 0xb400f80150002 0x7c01e80b0803f)))))) (q (q (q (q (q (w 0xef2016c49b004e 0xa1c1bd833d0abe 0x23fc25683910bba 0xf2c1ca88a51676) (w 0x165424d880d101e 0x440f8015103a 0x1cc1aa881700ea 0x20343a6880f103e)) (q (w 0x126c00f8039005a 0x1ba200fc0750002 0x7e00f802d806e 0x1b6c30c8b1f0509) (w 0xdac0e08713096a 0xbe40c7807900fa 0x18dc2ee403780ea 0x126c1c7817d0692))) (q (q (w 0xda01ec075072a 0x188c4688917044e 0xf403f80110d8e 0x1d400f88a511fe) (w 0x21d40c8886e806f 0x12a41ca80010e4e 0x18603a801f076e 0xda032cc5d10ed)) (q (w 0x19401bc5dd0a52 0x126c272860b00c2 0x15bc00f83b7002a 0xde2b78036812b) (w 0xc3c4e281ff09a5 0x21dc43688d10112 0x126c030803702fa 0x25400f83b7072a)))) (q (q (q (w 0x141c305403780ea 0x5424d8037012b 0xde00f83b70766 0xedc1d980150a0d) (w 0x22e42ee40a5803e 0xc3c2738a0f1092 0x212c052860b108e 0x126c01b884f10a2)) (q (w 0xedc00a83950002 0x1bf201bc075003e 0x7b40f9829d06d6 0x21b2054c3950bba) (w 0x135205ac065188e 0x222063c075069e 0x31c03280b503fe 0xe5424d803d0212))) (q (q (w 0x269446889c5002a 0x23fc0548035141a 0x7c1db8039114a 0x254032c0750002) (w 0xedc00a849b0382 0x25205ac01f0766 0xedc1d980150936 0x142c62e4095803e)) (q (w 0xdac10b855b0112 0x2d404a803d00ca 0x1c1447f80a9006a 0xdc01c8627114a) (w 0xedc00a83950002 0x126c0138075003e 0x117c0548838806f 0x1a5c45289ab11fe))))) (q (q (q (q (w 0x126c42088311076 0xdc00f83b70002 0x165459d403d80ea 0xaca032c0750796) (w 0x1faa044c12d059a 0x22440085150a5a 0x2b1c11888171092 0x21f45fe80650072)) (q (w 0x5424d884910f6 0x187c01e8037003e 0x42fd862511a2 0x19401c409580ea) (w 0x182c030887310ea 0xe5424d87271866 0xdc00f83b7002a 0x2a404a8001007a))) (q (q (w 0x182c23a406180ea 0x2714030884b014a 0xedc00a849b11a2 0x1d401e8037003e) (w 0x20c201bc0751466 0xd9c525403d88ea 0x186c34e83571636 0xe341c8803f00fa)) (q (w 0xfe03a88a511fe 0x156c2f382e5101d 0x102c4f98253194a 0x15ec0dd83cf007e) (w 0x12dc01c85951676 0x1ca44e28977007a 0x189c46887050e3e 0x208c3d788511096)))) (q (q (q (w 0xf942568831109e 0x7c1db803717fa 0x424d8395002a 0x11aa01ec0750a12) (w 0xa1201fc12b06a2 0x48402e4061824e 0x11e4298846906de 0x186c00186950c52)) (q (w 0x18439c838f00f2 0x12dc43787b310c2 0x188c47f86c70072 0x23444528065122e) (w 0xc2418782f3095a 0x1192001c0750622 0xfc39c861b052a 0x245c31186c700c2))) (q (q (w 0xe41e588d1114a 0x21a43dd8873096e 0xc3c18483110006 0x42001c07505e6) (w 0xe440388cf50d86 0x2ff41f2803d0006 0x7c04683b7006e 0x1a92001c395002a)) (q (w 0x12dc24d801f034e 0x2bcc67a405d806e 0x13dc3f9805d0022 0x12b4404867d0cb6) (w 0xe5400f8bfd07ca 0xe400087bd10d6 0xe3a02ec037096e 0x1f603f8cf515e6))))))) (q (q (q (q (q (q (w 0x39c5d185bf04d9 0x72427087f30326 0x17430681df1866 0xf2c59d857f0462) (w 0x187c25684b70072 0x1f4008888912ee 0x184001886b0f7a 0x234448b86230d8e)) (q (w 0x126c00a88a511fe 0xdc5fe83e5007a 0x41ca801f076e 0x3144267403d80ea) (w 0x220c01e8c5910ea 0x23444e284ad0006 0xedc01b88a511fe 0x1d40008015003e))) (q (q (w 0x290a001c49b004e 0x30cc27081ab0122 0x5424d84210026 0x12f400f83b3076e) (w 0x1ce201ec0370972 0xe3452b800d085e 0x17603a8307063e 0x64c02e850709c1)) (q (w 0x1b1c030870f1986 0x187c48b862311fe 0x229443d87b510c6 0xecc03187eb11a2) (w 0x7c1db8bfd07ca 0x12e424d8395002a 0x1d421180370006 0x255c5e4831e80bb)))) (q (q (q (w 0x18403e85070022 0x188c363823111ee 0x229433b88fd122e 0xb340968cbd11a2) (w 0x1ed443188171002 0xf40c8807507ca 0x2ff41d984a900ba 0xe5400a801f076e)) (q (w 0xc25c84bd0936 0x61a01ec423006e 0x1cfc4eb814305a6 0x168431c82590be6) (w 0x14441a686910d2a 0x1ca44d284f309e2 0x2834507852b0e3e 0x208c3d788490c4e))) (q (q (w 0x127c01e884f108a 0x2ff41f284ad011a 0xe5400a801f006e 0x5603a84230006) (w 0xe3c030852f1651 0x269418483110a22 0x245c31188ff0d8e 0x22945068209069e)) (q (w 0x1edc432887711a2 0x108c00a884b1052 0xdc5fe83e5095a 0xc1ca801f076e) (w 0x1e463b401580ea 0xc445f580610a22 0x23fc36389a50612 0x283410489170c46))))) (q (q (q (q (w 0x21f418a88d1114a 0x1ef441788511106 0xc00a884110d6 0xdc5fe83e5095a) (w 0x126c1ca801f076e 0xe2001c0750002 0x162401c4015927a 0xde2c68038803f)) (q (w 0xe201ec4b70071 0x15bc25e405d91b6 0x1f62c1803880c7 0x170a046c0750b8d) (w 0x1d42e2409580ea 0x2a61ed8038814b 0x179a05ac5850071 0x1d42f440c780ea))) (q (q (w 0x33612380388197 0xe2069c5ab0071 0x15bc25d40d78492 0x38e2b789d481b7) (w 0xe2075c7330071 0x1d452b40f193ca 0x3e6589803881ef 0x1c7207dc89d0071)) (q (w 0x1d4459410980ea 0x4864f680388237 0x2b22094cac70071 0x2c6401c412f8ade) (w 0x4de34680388263 0xe209ec07504f9 0x15bc3b4414396b2 0x52e2b78ab2828f)))) (q (q (q (w 0x2f8a0a7cbcb0071 0x28c401c41558ade 0x58e643803882b7 0xe20b4ca250071) (w 0x1d4525416d918e 0x5f666a803882df 0x19da0bfcb7b0071 0x328c01c418380ea)) (q (w 0x1d451a418780ea 0x64603a850c8317 0xe20cdcc290071 0xe20d9c07515ba) (w 0x1d469141b995d6 0x72611c80388377 0xe20e6c0751a15 0x274c01c41db956e))) (q (q (w 0x5de0bb803883c3 0x27d20f1ca430071 0x1d416841f380ea 0x2a8401c41f58072) (w 0x8262b786a483ff 0xd5210dc6470071 0x163c01c421f80ea 0x8be23880388443)) (q (w 0xe211cc56f0e05 0x107401c423d84e6 0x91633880388483 0x60603a856f0301) (w 0xe2123c0751959 0x1f5c01c42498cc2 0x6860d08038849f 0xb72128c56f0791)))))) (q (q (q (q (q (w 0x1d458742538ade 0x5ee03a817a84ab 0x4462b780750221 0x121a12cc56f097d) (w 0x145401c407580ea 0x70e0e1803884b7 0xe2009c0130071 0x24401c4105820a)) (q (w 0xe604b80388123 0x67a04bccdf0e99 0x197c3e5419f80fe 0x2d9409f815684cb) (w 0x49468c84b0827f 0xb3430b86410c22 0x8fc31f8664824b 0x1c1c37084c9024a))) (q (q (w 0x1f7c3d387e7081e 0x1f2c31288cd12ee 0x173c38f8095037e 0x109c4f982970b2a) (w 0x9a092c0e101ca 0x338c6504267886e 0x104c1e3869511e2 0x99c1958125149e)) (q (w 0x13ac01383610fba 0x1f7c3d387e7088e 0x1aec24f81990282 0x1c7c04a81bf0d6a) (w 0x109c4f985950b9e 0x19fc1b680c6824b 0x4941b141bf8b2a 0x49621385b913e6)))) (q (q (q (w 0x1ad435d8a4f0fc5 0x111422c80270cd6 0x49621381250fe2 0x99e3b581710fb9) (w 0x49609280010fe5 0x1f92139c28313e5 0x9f600082759672 0xda142c00312fd)) (q (w 0x53439842878182 0x42c398414d819e 0x42e0198b53019e 0x2d4c035809312fd) (w 0x53408940938066 0x8ca089c06b09d6 0x24c418387e90796 0xaa41a483931982))) (q (q (w 0x664034849b004e 0x1b1c47f81ef0996 0x197c10281930d6a 0x9d403f87e30f96) (w 0x231426d414d842e 0x7040a687eb0dda 0x9c3e5865f0406 0x1fc10b87e30936)) (q (w 0x5363df81ef04ea 0x532144c0c312e5 0xa1a0a6c4cb044e 0x11642db800b0512) (w 0x12ac027812508a2 0xbc0858b5302a6 0x1a4051809f0066 0x9d400184cb029a))))) (q (q (q (q (w 0xda027c19904fa 0x15c32e40a38462 0x12ac15480dd0012 0x7a02bc1f103de) (w 0x13c133410b8786 0x4961308746809f 0x13420a6c3cb048d 0x74429a4153886a)) (q (w 0x91e1168d088333 0xeea133c3351705 0x164c05142758172 0x9f6197830c8147) (w 0x1c4404f805f0015 0xa365788464850f 0x2ca148c42707d5 0x18c67e42958a66))) (q (q (w 0x77e107821303be 0x84e27e826708b9 0x13a2133cc810d69 0x38a14bc6c114be) (w 0x252071c30109fa 0x15244b44299884e 0xb9c1d182c08543 0x89c32742af858e)) (q (w 0x5e60bc880a8563 0x2092159c2db18fd 0x424411417982f2 0xbcc0bc849b1042) (w 0x4da084c2f705ea 0xe412641438286 0xc0c1ae829c82f3 0x11840cd8179026e)))) (q (q (q (w 0x1c11981ab007a 0x7fc0cd4179800a 0x682119c03d02fe 0x118410d82330012) (w 0x6860bc803d1702 0x35c0ed827502b1 0x147400580df0d26 0xa7448f835d01ba)) (q (w 0x25cc5ee899481bf 0x2d4c27e85b68437 0x86c00f81570242 0xa7402680590a42) (w 0x4c06f80091332 0x3ec01e84610002 0x3e200fc1a102f2 0x5413883830a82))) (q (q (w 0xf41ba8305164e 0x134092817e809b 0xd74004819b07be 0x6e41828337062e) (w 0x13600f803d06ea 0x31407dc1590025 0x7fc1fc816903f2 0x93c06985210152)) (q (w 0x1340908129002a 0x141c0ad4015807a 0x49601e8bb0818b 0xc0409284610189) (w 0x309200ac015009a 0x1c01580290b9a 0xc7c0ad80390776 0xf424d81371842))))))))) (q (q (q (q (q (q (q (q (w 0x1adc0a74029803e 0x2a7c17f802901f2 0x164000801f007a 0x2a7a00fc0150262) (w 0x7e01e801f0606 0x5400f851d0131 0x79412d81ac802b 0x2d4c22d865c803f)) (q (w 0x6b40f4801302ae 0x12c1ef80eb1436 0xa6002800900aa 0x12e12d81a703c9) (w 0xe14026cb530025 0x1d1c27e8055860a 0x12c00181ed03d6 0xaf415c8945002a))) (q (q (w 0x66c1ef80eb02fe 0x54014804b06be 0x15600180548097 0x3ec02cc1510931) (w 0x262062c0b90133 0xbfc06283bb016e 0x7b40f589a700aa 0x1c0ed801f0416)) (q (w 0x54014835f0096 0xa627e845c803f 0x5fa025c0d7060a 0x6bc10840998592) (w 0x32402c8c0d03e2 0x11742448305094a 0x35c0d6830509fa 0x3ac04c8007017a)))) (q (q (q (w 0xb0c24484a50776 0x45427e836280b3 0x330c183828309ba 0x1f2c073867304ce) (w 0xe1a04ccb53009e 0x250449383d504aa 0x2840cf80bb0cae 0x182426e833903ba)) (q (w 0x53c49580110116 0x2d4c6078099034e 0x64c00f84170026 0x1c00480b917a6) (w 0xf7c05a80bf0512 0xc090846d0786 0x164c2308027094a 0x212045c015047a))) (q (q (w 0x16402589a7181a 0x4c00f848916a6 0x2f406b8bd3035a 0x1c00481db016e) (w 0x22c07583bb08c2 0x152025c4a50242 0x233c00f81eb164e 0x7e04884610586)) (q (w 0x2c9c5e98b531a6d 0x1374015805c80ab 0x1345fb84fd120e 0x5fc00f846100aa) (w 0x22c07583bb172a 0x7e02580150242 0x3ac00f8c270099 0x484252808b0776))))) (q (q (q (q (w 0xae0f78a1c803f 0x1272025c11901a1 0x1fc086404d88c2 0xb6c0b640558d6a) (w 0x176128880c80b3 0x5c43bd86f90ee5 0x2fea045c05d004e 0x8344014099844e)) (q (w 0x2e64dd880e816b 0x50a05dc67b19a5 0xf427740bd88c2 0x8bc12d80f1026a) (w 0x1eca01ec0ef02ee 0x2fe0c4818f0c7a 0xda062c2db03c5 0x87c43a40d181a6))) (q (q (w 0x211c41b849d0002 0x42456a40d390da 0x3e4539841081f3 0x1ecc236847708f2) (w 0x188c35d806110c2 0x3ee35a86c7007e 0x2f0c08e8d390ffd 0x1ad436380fb08de)) (q (w 0xc24d88370796 0x36c5a68875108e 0x43606d829c81f7 0x4443b826511a9) (w 0x24e04981128243 0x12ac07c842701ed 0x44e236847708f2 0x5407b83311219)))) (q (q (q (w 0x98c1c58bf3096a 0x44c5e18469182e 0x297403c861b0dba 0x1edc40181c70292) (w 0x22fc073884b10ca 0x22d435a86c70f96 0x1b5a089c1090872 0x42430c41258212)) (q (w 0x4c6084861a8253 0x185209ac1090c21 0x42449941438212 0x56e0848ad682b3) (w 0x13b20b4c109032d 0x424056416d8212 0x5de08488fa815b 0x6fa03ac10900e9))) (q (q (w 0x28c35c41098212 0x2b423540a38236 0x28c08d83c304ae 0x11840e440ad8d72) (w 0x1ee03d84b882f3 0x1d820bfc1ab028d 0x19f426d415582aa 0x10d45de418990a2)) (q (w 0x58e0b180c4831f 0x12e40f181e10079 0xa7c0a781d903d2 0x4c3c1805902c6) (w 0xf640f80cd02e2 0xa3c046857504d5 0x14242a7853e811b 0x53e4ec8763076e)))))) (q (q (q (q (q (w 0x134c24d8c511081 0x2e7c2b6819309ca 0x10e41db822b116a 0x58e43a89d90ec6) (w 0x214424d84db1081 0x53c0b1801110fa 0x200a01ec03d0cfa 0x1d0c40341218242)) (q (w 0x1924382871f059a 0x4b426d414f8b9e 0x58e3fa880f102e 0x58c0a7818910f9) (w 0x20c10b80110242 0x4860388283021e 0x1d5c3a581770ec1 0x1b1c11183d50e8a))) (q (q (w 0x25442e786b50e0a 0x48404381fd0166 0x141c255832508da 0x29c00180011836) (w 0x9427084e50936 0x51c0098c8d054a 0x48600380210046 0x91c0438229173d)) (q (w 0x4c00d80030242 0x1c0108023028e 0x174427e860e8243 0xc25c84e10242) (w 0x51c0098c8d004a 0x48600380210046 0x53e03485370cb9 0x6260018177805a)))) (q (q (q (w 0xe943b180890e95 0x1ad447f898112a2 0x8f20cbc6971212 0x55c201819b8b6e) (w 0x67e034853702a2 0x2dd40e781970fed 0xa7c0cf80871812 0xc09084e30312)) (q (w 0x1c469f80010936 0xa04118801b004a 0x8c0a38013191a 0x72a012c0070042) (w 0x23fc0538197173a 0x37415441218d6a 0x1a4087853702ae 0x4820abc003000a))) (q (q (w 0x55c043c0870402 0x34fc24d8001054a 0xa04118801b00e2 0x70c00a8013191a) (w 0x840118147004a 0x53c0434121800e 0x540e18121053e 0x126c0018001004a)) (q (w 0x8c400d80711a7e 0x51c0098c8d0502 0x6e00380210046 0x10cc4af80890f05) (w 0x122c05c8cd30c0a 0x1a5c4848387014e 0x96049809a8043 0xbc050822703b9))))) (q (q (q (q (w 0x1d0c3c140878006 0x122c669817109ce 0x173c38f87050c92 0x87467f80108127) (w 0x1812049c093042e 0x20543b7881d0866 0x1d32049c3870126 0x26e40a881907e2)) (q (w 0x1a141188bc91371 0x27743a587530112 0x24242e7868702ea 0x24c043809b0d2e) (w 0x6c24d80a70506 0x24e00086b511fe 0x81410b80a11371 0x9fc0c9895300fe))) (q (q (w 0xc46180ef0022 0x1e0c04487728243 0x15f40c4c17102af 0x6c24d81210042) (w 0x1a5c4848439122a 0x24c39682310002 0x35410a83888043 0x64c345827f0382)) (q (w 0x20744078965025a 0x2f5c3fa88151032 0x24c39682310042 0x1ad421c8623116a) (w 0x3322010c01b0936 0x54311817f01aa 0x203c049c1630d6a 0x29c00387f50166)))) (q (q (q (w 0x42090c0210936 0x2d8434580890d1e 0x5fc14080150462 0x4b40d5801b000e) (w 0x65e00086971212 0x4416689f90429 0x35407785170f06 0x188c4848171032e)) (q (w 0x6c00086b50d2e 0x840cfc12d0356 0x21c3a540218242 0x840b8876d02ea) (w 0x2e2010c1210036 0x840ba8753010e 0x2ca010c1210036 0x126c05380070126))) (q (q (w 0x34cc1214087833e 0x21c3fa816b0f16 0x21e010801b0006 0x8c4049c9551091) (w 0x3bc0bf8281002a 0x6ac00381710ee6 0x4428880f059a 0x1cd405841218ff2)) (q (w 0x21c090801102ff 0x21e010801b0356 0x24a0bfc1a502fd 0x24e14082310e32) (w 0x64c1028a1109a5 0xd243b980ef0126 0x44660807f02e2 0x23fc48a88b502fe))))))) (q (q (q (q (q (q (w 0xb3418786b50872 0x24e428880f108e 0x2842728c470395 0x85c0de417f8ada) (w 0x64c4a9817f033f 0x2220bfc1fd0006 0xa0401e80898462 0x5fc66480d5028e)) (q (w 0x6c0108093000e 0x188c001849b014e 0x10e445a89150d6a 0x404386971212) (w 0x32fc1a48718807b 0x23fc01e8bd702c6 0x29c01080870d6a 0x2d82010c0030936))) (q (q (w 0x84008803d834a 0xbc01240218036 0x5ac0ba878b0e96 0x1fd40b8876d01de) (w 0x8600d80030042 0x9fc46189530231 0xa7c17180ef08b2 0x1fc18940218042)) (q (w 0xc21c8915005a 0x9601081930036 0x110a017c1710ed9 0x254c01240878042) (w 0x8c40c440258022 0x242401780250502 0x9601080010d2e 0x940908197005d)))) (q (q (q (w 0x8400d803d0022 0x740bb80868037 0x34fc00180070036 0xac32e401b8042) (w 0x1c0a780690062 0x12ac5f98922804b 0x99c21384310d8e 0x2f5c40a867b0d6a)) (q (w 0x204c3d5849b0006 0x2ca015c0d9101e 0x4b406c802b00aa 0x6c3fa880f0ede) (w 0x126c00680a70042 0x3e423c84648037 0x267c133842b15e2 0x47409582450796))) (q (q (w 0x6c00680d90a2e 0x1b1c03088130f56 0x188c24d880d0d76 0x440f880f0d6a) (w 0x8c40a640218166 0x207414080f10b2a 0x843b782e301de 0x440f880d101e)) (q (w 0x860d5801b0936 0x15fc3dd821f0dfd 0x25dc2ca8061007e 0x53431186bb0d8e) (w 0xae1e586b5119a 0x1a0458e82d90c91 0x1664030803f026a 0x53431186bb0d8e))))) (q (q (q (q (w 0x1ef4444816b0d6a 0xa0c118802b10d6 0xb8c0778ce70502 0x6c1538001001a) (w 0xf2c01081ab098e 0x15e42ce857e805f 0x4a436e86670962 0x18401f87670262)) (q (w 0x188c1e58171043e 0x25dc35a86c70d76 0xa9c006825f119a 0xbc18c84c70036) (w 0x126c01380010042 0x12b427284de801b 0x1654118857b014a 0x339c42782810506))) (q (q (w 0x5c43b982e301de 0x173c466871f12ee 0x6ac000800d10a2 0x59c058400d8042) (w 0x1ad415486c7004e 0x33f41618063023a 0x287c0f3822703de 0x126c006801103be)) (q (w 0xb2006c1ab0036 0x16400e80ef013a 0x3407882490026 0x3600d80030356) (w 0x7601385390171 0x96c06986b50d76 0x334c40a40218972 0x3bc35a86bb003a)))) (q (q (q (w 0x76402c401d81aa 0x3bc010801d0026 0x3400d849b01aa 0x70403387ca803b) (w 0x3c400980590326 0x552010c01d0036 0x44409c8175021e 0x192416380270586)) (q (w 0xc0008007000a 0x9fc15282830036 0x7414082310472 0x8424d88cd12ee) (w 0x5142ff402f801a 0x13ac09c8337068a 0x15b415088cf0a0a 0xc00380050ad6))) (q (q (w 0x94c482802e8063 0x7f400d80010062 0x9fc15287cb0cbe 0x7414082310472) (w 0x126c01088cd12ee 0x1140b4402f801a 0x33044758203040a 0x444187825d00fe)) (q (w 0xbc10b8649004e 0xa0414182310472 0x1f2c32f801d04fe 0x96435a86bb11fe) (w 0x8406988cd12ee 0x67a017c00d0936 0x6f2018c7cb0cbe 0x28201ec7cb0cbe)))))) (q (q (q (q (q (w 0x12c08b40458006 0xd045e8805d11ee 0xafc08e818f0602 0x7dc46784e50a0a) (w 0x114445856b0ada 0xf403f82070382 0x64c4a980230062 0xc00380d3005e)) (q (w 0x197c00e81fd0036 0x34010849b0f96 0x36c00d8005038a 0x272017c00d0042) (w 0x110a025c9530046 0xa0414f82bd004a 0x15ac524804b04fe 0xc0e081e703da))) (q (q (w 0x1f2c32f801d03fa 0x9600d800d005e 0x110c641811d0115 0x126c00e827f053e) (w 0x8406d802f038a 0x94002801b001a 0x134c1878026803b 0x114445856d09ca)) (q (w 0x254c0118031007a 0x714069801d0326 0x8406d8439116a 0x126c001800503fa) (w 0x9a00ec00d0036 0x23b411883a5098a 0x26403882811302 0x74405a82150892)))) (q (q (q (w 0x440d282a70a3e 0x25dc35a88ff003a 0x6c25c825b119a 0x1cd2010c00d0936) (w 0x36c12440238106 0x6940108bf51182 0x6c006801d0022 0x164c0854005800a)) (q (w 0x28da006c723157a 0x20c59f401b86a6 0x19e414f8114803b 0x228402780a7089a) (w 0x8665081cd08de 0x60c34b82310365 0x112c067849f0042 0x2462184730156))) (q (q (w 0x2a40684025844a 0x10b423080a6805f 0x2ea4177802f1142 0x2ac22580cf093e) (w 0x1c5c653402f8742 0x233402788fd0c3e 0xc841418295197a 0xf642128115060e)) (q (w 0x11bc05380ed0882 0x9416382cd005e 0x33c180849f044a 0x11cc1d080ab0896) (w 0x112a012c0071886 0x2ea400e80ab050e 0x11b42fe401d893e 0xc6236846e805f))))) (q (q (q (q (w 0x13a01ec30f0315 0x7bc161404581ea 0x64c134404b83ce 0x16608e8a9680ab) (w 0x176407812d0fe9 0xdaa033c14301d1 0x1e445f0408783a2 0xd3c5f6408b85b6)) (q (w 0x24d4031885709c6 0xfa409d408b8116 0x4b40e682e70f96 0x210c1c088110076) (w 0x22a049c49b009a 0x1e8447f88a91252 0x302c1a786b5010e 0xec5df8c7f0382))) (q (q (w 0x128c02688430702 0x24c3fd82db1752 0x2282043c49b0946 0x11dc23c83e702da) (w 0x247c0c08231046e 0x21540c981830042 0x3484489820f01b6 0x4b406482e103d2)) (q (w 0x20c04087fb0016 0x1ec416389a705b6 0x210c1c0848d0076 0x21c3f28ba9009a) (w 0x5c03340218936 0x7041b581650726 0x21544548acf0036 0x5e1a7812d0f62)))) (q (q (q (w 0x6e48982b71249 0x302c4fd83d1002d 0x6d40ea891e802f 0x269400d80db002e) (w 0x188c47f86c70c4a 0x3f435a87cb0872 0x2ea402683810076 0x5e421812d0fca)) (q (w 0x8400b8bc10ff5 0x102404387e501e6 0x161c24d83810076 0x5e24d83810076) (w 0x6e24d8caf0075 0x2ea4005822707b9 0x126c010c03b0946 0x126c01d872b0036))) (q (q (w 0x19e24d82aa8037 0x128a041caff0c65 0x21e24d8ba900d2 0x18cc492812f0545) (w 0xd0c21280250642 0x3074026889f0922 0x304061811d000e 0x181c0198a3d02a2)) (q (w 0x2ea4064806701da 0x8400d8087027e 0x126c00b803b0946 0x82c09d8044800f) (w 0xde40fd809f0382 0x474060800706fe 0x3240438151027e 0x2ea4251804d0042)))))))) (q (q (q (q (w 0x5c24d803b044a 0xc12003c0670036 0xddc1bc8033019e 0x246400e82fd02a2) (w 0x1c004805f0102 0x5c2518ba900ce 0x842003c49b0076 0x2ea4040800703d2)) (q (w 0x2ea4113849b0076 0x20a004c49b0076 0x34844798473151a 0x227c6a389a703ee) (w 0x3240248115084e 0x2401d802101da 0x5c00384a3183a 0x5cc00340098936))) (q (q (w 0x3484239867e8037 0xb1c2e787290036 0x5c0268007183a 0x19cc02a401b8936) (w 0x7a43e5823b041e 0xa7c02782db044a 0x24141801b1142 0xec00384a300ce)) (q (w 0xe0400b849b009a 0x14c66c40078936 0x26255811f053a 0x5e14d80b306c5) (w 0x1e8200dc175012d 0x127200ec0410086 0x75c4d84021800e 0x184188828c804b)))) (q (q (w 0x213c3dd83a70796 0xee219842b0202 0x1654163817b12bd 0x1e0c65083cb1786) (w 0x401d87810ee6 0x109c00184ab08da 0x1ad436386bb0c46 0xe0434b898904b2)) (w 0x203a01dc007004e 0x9c236805d08de 0x41800e 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2072801),(1,1843409),(2,15100993671),(3,215),(4,8670987651868830335121),(6,7627032830268672713277070407041111),(7,614088988508747883508341940279),(8,1425454),(9,1278066),(10,129208120254578),(11,74961923896482730284007449),(12,15503646735),(13,1116992772810219577),(14,58830448975883),(15,9298199468923451842674),(16,224),(17,1085463728604979335),(18,1121499123834839174),(19,1753174),(20,9187518998982025461912),(21,614056042660622127660481789958),(22,1245328),(23,995364245246730348),(24,995358745675096090),(26,9298240005710761820247),(27,134154512908402),(28,134705946517618),(29,136349643333721),(30,56630687907854),(31,190221619183627),(32,121508518060096),(35,990908478133608600),(37,12550807706),(39,1490998),(40,128652524994625),(43,71032693910084513913086104),(44,12550815771),(45,68010046909775366771794011),(46,12482773019),(48,12766687287315840819219),(49,15705333875),(50,4612231017210795745367),(54,138555110105305),(58,170160293181962034983775755310433935966214),(59,1058472368484516015),(61,72846267156486791007436975),(62,134705409581170),(68,11585361491348481908795),(70,7626953570371634206016490975977494),(71,247723820377620494),(72,12685107314),(74,1693419988130267224),(75,1116992772810154000),(77,12323506031602050981952),(81,63473070155292609173970966),(82,1693419988130267192),(83,14362820694),(86,3858193634954732394810793207330336714675798022),(88,1179738),(89,127005874454574),(90,1080964527627829306),(92,1245274),(93,8486186869434104684566),(94,134155586969714),(95,196828017123363),(98,842273746169413746),(99,1711436585663037500),(101,1711436585662906428),(102,102816619585650),(105,1053968771004129382),(107,100617327632498),(109,15436898419),(110,14832722058),(111,71032730654925833465020530),(113,9298280536464919437427),(117,9298276030116244635762),(123,48384350666807),(124,247614305093047990154204168202),(125,8892389115899373576294),(130,74055303674590706443673714),(132,517249969361716922252418954640481151582236),(134,129208052957299),(135,68009752032120252874825873),(137,39881403930747573818489364918007422994),(141,66528238829624),(143,8707921672963255632080),(145,886440030163260555902432714842),(146,14942407690241203429452),(148,1823976541990764550),(151,76171514199764863985320051),(152,1841990940500246534),(153,27202970889757340920266758),(154,1751918947952836614),(155,1099002568255373426),(158,517970588104065111),(164,1745010702),(165,9298280537015010918515),(169,57181517660198),(171,94909974683344421276499992),(172,517282369375258677201055587897399489036322),(173,309521583996843522005055995938),(177,1053944573225074735),(183,68727262249052),(188,8338757084265414074482),(190,1098993770350174322),(193,32989308665882),(194,15436218470),(195,53801811172330366824841242),(200,7708172341677700124820318760296474),(202,15772434607),(204,1035930730847666351),(205,9298276030116848631922),(209,2312459644815663473045342135697422),(219,32989308600346),(221,206716307021912),(227,131953878499355),(229,126453501706305),(231,1053968771003711502),(249,50583642456090),(250,563012631691485213),(256,16175161519),(260,8523359628592478822515),(265,9187518990734413054104),(268,13208413754460270772311),(271,563013182521303127),(272,68312463232980814893826162),(286,134155587002482),(287,11289668611578937106450),(288,1121528813870391410),(293,111834013960417611940257874),(297,623994323983048596342249496623),(298,14020088509751939129436),(300,203424013377637),(304,129207784399023),(307,47834259308566),(313,833234658661392472),(318,13208332681419567013961),(322,123709823746201),(325,123155503390744),(328,977344347165614102),(329,129204361502859),(331,76171514199764864320847987),(332,1693472765024043112),(334,15772434634),(340,15772238001),(342,4612194984015327617083),(343,93698650796019504145473591),(344,1062952328141971601),(345,1058448728581857437),(349,12550717455),(357,13873068553795116367962),(373,136905372631185),(389,15033630744),(394,138554169589835),(433,136351656902713),(448,1835160),(459,828762948696744074),(460,9150418327106449653894),(461,104584701487576381735501911),(471,584374197137547170310356443276),(476,12618608874393092939858),(479,1035876298645831702),(480,97863179329587),(489,1932160244524965910),(490,12766281934768450797660),(496,15827698274045075341326),(501,517963990832963606),(524,1121530462734835865),(525,129207784521771),(545,1278104),(558,1121523865061081240),(559,13356005721448725102683),(567,517964540790104090),(583,16912711804),(585,12765664863547799822362),(587,16644243576),(600,194620672491619),(602,194621209395299),(628,9298280541962477576307),(629,123709622419609),(635,12765664862997775466522),(637,1035945567005966350),(651,157233317101590),(668,12618090917005437362198),(674,199027308847139),(723,1085496716571312273),(727,1135039055814598703),(743,413),(758,1121523865665069209),(761,563013732679901244),(766,563016481593196636),(769,563009333223759931),(775,1013428677374443677),(783,3449143),(785,3514655),(789,166029410197518),(815,3547439),(820,828762948562706598),(821,117659959230487),(825,3547447),(829,56630755123222),(834,11806479192865622130736),(836,3547457),(843,416),(847,1657393389933232205),(855,132506923434129),(858,428),(860,30790016974870),(861,3514711),(867,3514715),(870,62870636657580721998741638),(888,3383659),(896,1085494517279613073),(908,132506923434186),(912,3449209),(914,136355549880537),(936,463901001410535438),(997,432),(998,114856808354456190638047291),(1100,15772024847),(1101,103366643826715),(1105,2028466291749516060052333485178886),(1121,828762948495417479),(1126,420),(1132,1044962120431952007),(1151,3514703),(1153,102814874558598),(1155,12550643851),(1156,3416379),(1157,1085496715363197073),(1163,3449175),(1168,96768768458891),(1170,1040432131183337622),(1171,3416445),(1184,3416411),(1186,103366643802266),(1188,1040428282691068039),(1189,8523413693229625106566),(1192,16107307120),(1199,9150548933144977547322),(1203,16912449561),(1220,3416435),(1222,12618608837559453409302),(1227,13208332681419566800943),(1229,129207784038539),(1231,12618536779965415292950),(1232,8634040080387332194393),(1235,12685009038),(1237,3416427),(1242,132506722107501),(1243,1612416766616289350),(1250,3449191),(1252,72544183090809514660061227),(1253,9150670557827942711496),(1262,16912613500),(1264,8486466127797655748697),(1269,119311374540934),(1273,563016481593032760),(1294,7674746351355872551052),(1316,1360219038525284394),(1319,12618090910408166268950),(1320,12618090910408166268998),(1326,157231907782663),(1332,1396163716999209010),(1335,136905372786896),(1336,1035929081647349934),(1339,203417369329699),(1340,1044962122311319752),(1343,13208413754460270772294),(1355,12550815898),(1358,1558296054712582203),(1374,1540287703315832914),(1376,132506654998729),(1388,1558314197728321565),(1396,1558314196654506013),(1400,2028466291749552949036331521163270),(1414,1040455772025577647),(1438,13208918158718316372055),(1449,123709890822301),(1462,120956816408724),(1486,1504258906229702670),(1489,1540279456911474743),(1504,103366643810479),(1505,1558296054712647739),(1513,1040455773099180166),(1515,126458199072832),(1529,247615514129579596624601300998),(1543,132506655137993),(1547,1558304301117038618),(1560,9150548930945954291766),(1567,96768768655499),(1573,224308023345251),(1576,1135033558256771143),(1590,1278042),(1601,102815746990234),(1615,1040432681274720431),(1619,11437499272096421175318),(1632,1504258906229653551),(1633,1396163716999208998),(1636,1288079525166833686),(1644,130306087723150),(1652,837770698042949747),(1655,1558357077675171899),(1665,1121530462734844057),(1668,936845490053587080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2087246 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x203c01280590925 0xc255846d000a 0x9c35a86c7084e 0x9601d8381000e) (w 0x2a5c08e846f0171 0x9402786b90462 0x1c01381710082 0xe0400184ab08da)) (q (w 0x960818101084e 0xd245a980e30219 0x87c23287650ef6 0x1dcc3c183cb15d2) (w 0x1ad4363803b004a 0x11b400380270002 0x109c1c080030956 0xee02d8800804b))) (q (q (w 0x10600088091006 0x3340098903152d 0x8c41e04043800a 0x6744cb826f008b) (w 0x9c21984968093 0x15c44c404d800e 0x16c311881702ca 0x121417588190d6a)) (q (w 0x2e4016805d103e 0xc25580010026 0x941c08101084e 0x2fca029c171009a) (w 0x2a745e1886314ba 0x104089845f025a 0x7c53783d5095a 0x12ac2368001002a)))) (q (q (q (w 0x18434b89ab0006 0x1ad436386230d76 0x4c1098b5280ab 0x14c02180030956) (w 0x109c1c08025009a 0x133c022826680af 0x15c272881517ae 0x2714136819308ba)) (q (w 0x1ae43e588cd0ce6 0x13c081810102e2 0x9402680530086 0x1c01384270702) (w 0x2fcc2068a5c808b 0x1360968a9d1786 0x1344af80250085 0x10bc35a86230d8e))) (q (q (w 0x1ddc3b387730f02 0xc255846d008a 0x1c01384270702 0x1d946078b5280a7) (w 0x12b422f8ad90efa 0x9400a801f1342 0x1dcc21380030956 0x26ac35a86c70f06)) (q (w 0x402280070d2e 0x16dc01b40578702 0xd8c24286b90462 0xc25580250026) (w 0x99c1e18c31084e 0x1e0402b89e1061e 0x1c029866b004e 0x14e1c08001008a))))) (q (q (q (q (w 0x1343b2832516a5 0x1c013802503ea 0x109c00184ab08da 0x1e0c3b987670eee) (w 0x11435a86c70c46 0x1df202bc3810002 0x29bc3bd84ad08be 0xc2558015003e)) (q (w 0x14c3c18773084e 0x11434b89ab004a 0xb2029c3810002 0x440488bc1044e) (w 0x1de418782670092 0x10c335804f00a6 0x19cc4e280570eda 0x9c02287cb119a))) (q (q (w 0x960038381004a 0x28a021ca4f109d 0x2512022c6b507a6 0x1654165404985b6) (w 0xfac2e788510e3e 0x14c07f89f280a7 0x9c000802512ce 0x14e24b8381000e)) (q (w 0x36402bc0bb077d 0x9c029801500b3 0x17e0128381000e 0x58a033c007004d) (w 0x5c0028083818a 0x4c24b829b06c6 0x17c033805700a6 0x2ca00bc0250702)))) (q (q (q (w 0x19c00281710106 0x11402740838026 0x14c02b80170106 0xe0402f8067092e) (w 0x5e03380d9004a 0x19ec3bc83eb0029 0x8c401540458ee6 0x9409e827304f6)) (q (w 0x1e0c00387710f02 0x312c13e402b802e 0x2e741a88bf30262 0x271455e8161007a) (w 0x1ad446688ff0d76 0x39401580150ef2 0x11406a866b01c2 0x943b980210002))) (q (q (w 0x1c3b887670eee 0x104a015c0170a12 0x1c8430f8917011a 0x5c000828a808b) (w 0x1dca029c0170ede 0x1dec0038771043e 0x14c3c180170056 0x2243b64057802e)) (q (w 0x1df202fc17d006e 0x13942f980c7136a 0x9408d809505ce 0x1c7c00187830ede) (w 0x1dec18585cf0e52 0xac00b80530f02 0x1dac1b186b880cf 0xf0c01b805f0462)))))) (q (q (q (q (q (w 0x15c3b780250826 0x1ad435d87730f06 0x1c3b886971212 0x19c2c9801700a6) (w 0x5841f0846a80a7 0x1ad4363805302ba 0x1c3b88773069e 0x5e00b802b0ef6)) (q (w 0x9c01280d907d5 0x1fd2015c0b9000e 0x6405988170346 0x1c013817101b2) (w 0x287200cc25f098e 0x12ac22a844f008e 0x31400c404780d2 0x2d4c0148015000a))) (q (q (w 0xb40018047094a 0xac05c83810886 0x9402c4019802e 0x6600c8007004e) (w 0x11ac528847715e1 0x57435d86c70736 0xfac35a80e101ca 0x1d9c3bb80250796)) (q (w 0x1e0c3b980070ee2 0xa600c83810002 0x1bc42c9872904a9 0x12b427e845f0ba6) (w 0x129400f8b530efa 0xb4023824108da 0x1dcc00180150ef6 0xa400980010f06)))) (q (q (q (w 0xae00b83810032 0x8c4023846d030d 0x4b41668157005a 0x242400280c50eda) (w 0x1de433d86970cd6 0x1dbc01480130056 0x1c3b88017004a 0x43c187730006)) (q (w 0x42200bc0190702 0x1140214019855e 0x9648b899f122e 0x205a014c2290331) (w 0x16bc406880f043e 0xae03f820504a6 0x69c00887cb0cbe 0x14e2016cbd30326))) (q (q (w 0x10e42887f301ce 0x109c0ae80310955 0x1ad435d8a5104ce 0xd9424040318796) (w 0x4b45e1859709ee 0x95c20c823f1112 0x12c42bf85790b26 0x4a436586db0cce)) (q (w 0xc41878311026a 0xf2c0308141007e 0x127c428848f0f7a 0x1ad436386bb0c46) (w 0x11612f86971312 0x11941c784790751 0x23fc09a80750d5a 0x3e2023c6b50d8e))))) (q (q (q (q (w 0x1d4232847908ee 0x14e008807f0c56 0xfc18883090402 0xc1e580610062) (w 0x1ad436386bb0c46 0x262412c87cb0cbe 0x131c00380270d2e 0x15c35780b080af)) (q (w 0x1c0138509008a 0x5c01080030002 0x2c400186ae80af 0x15c07d830f0062) (w 0x840018007004e 0x4d435e843a80af 0x3540c6859b07d6 0x92c032857f0af2))) (q (q (w 0x5c07e8195095a 0xf2c34b8989093e 0xfc188830900a6 0xc1e580610062) (w 0x1ad436386bb0c46 0x262412c87cb0cbe 0x14e00380270d2e 0x16600381a70411)) (q (w 0x1fe4342828319d1 0x17c4818c8280bf 0x81410181930382 0x164008807f043a) (w 0x203c63680b11096 0x173c34384c700a6 0x11400287cb0cbe 0x400380270a12)))) (q (q (q (w 0x8402b80170006 0xc4187805280b3 0x14e00380270006 0x8741a4841b0405) (w 0x203c423884b1982 0x654008807f00a6 0x11402b805901b6 0x400180170a12)) (q (w 0x1f2c32f86b511fe 0x1160108007004e 0x11b40ae82910955 0xc541e5846509ee) (w 0x14e35a86c710a2 0x5d427b815f008d 0xc44184881700ea 0x87c030803f061e))) (q (q (w 0x1b1c35d86230a8a 0xf2c34b89ab0d6a 0x262412c849f0a9e 0x402280530d2e) (w 0xc00380270062 0xac00840478042 0x21b45e98b0d0326 0xc1c023821f061e)) (q (w 0x143e5865f0062 0x9c022805300c6 0x840018001000e 0x12ac2ca82988057) (w 0x29e45a9884f09ca 0xc0038c0f052e 0x15b2023c0630002 0x12bc26784e5045a))))))) (q (q (q (q (q (q (w 0xc02380d3061e 0x23344e285cf0e3e 0xb2023c849000e 0x2c40238063000a) (w 0x4029802b18da 0x1c01380450006 0x26dc2f6402d8042 0x34c091830f095e)) (q (w 0x21240238035005a 0x14c0158c6d0162 0x40018017008a 0x1c01388cd138a) (w 0xfbc578402b8042 0x11b425884650af2 0x109c09484ab0db6 0xfac030803f0622))) (q (q (w 0x1ef402183cb0062 0x1b1c35d862310a2 0x39c34b89890d6a 0xc4403a402d809e) (w 0xca435a86bb0a72 0x26241e58a7707d6 0x11bc23281270d2e 0xfac21384ab08da)) (q (w 0x1ad436383cb0062 0xb402780e70063 0x262412c802b0a12 0x400380270d2e) (w 0xa1201fc0210006 0x8ac38085a716a6 0x4bc2554043802e 0x10bc00c404588b2)))) (q (q (q (w 0xa3c2148ca70ff2 0x474022884f004a 0x5c02180110a2e 0x173c39488cd093e) (w 0x1f2c33986b50c46 0x1424016804f01ce 0x1a5c4c482590056 0xc0008007004e)) (q (w 0x203c0b580b118da 0x213a00cc021007e 0x2d4c29484e90bfa 0x109c255811f08da) (w 0x1aec00c80db131a 0xb402780e70d6a 0x262412c802b0a12 0x400380270d2e))) (q (q (w 0x8401f8c6d0006 0x1164071860e8033 0x10e0008003002e 0x12ac11a815b005d) (w 0x10a42138a69014a 0x213c012828f0b2a 0x19cc2e7871f119a 0x1ebc40780e70f96)) (q (w 0x10c06d8008804b 0x64425802508b2 0xb401f8c6d0162 0x400180170a12) (w 0x8434b898904b2 0xac0278007004e 0x262412c80308033 0x1c01380530d2e))))) (q (q (q (q (w 0x52a016c0030002 0x10c25580d3167a 0x11c01a802508b2 0xb463680b11092) (w 0x13c073801900a6 0x400180170056 0x1c01388cd138a 0x144a540198042)) (q (w 0x8a42b54025800e 0xb611380768057 0x2c1cc80d71249 0x89c61f86691292) (w 0xe5a017c019034e 0x64149800b01ae 0x2482018c0171186 0x29a01ac081044e))) (q (q (w 0x1b6a01fc00702c6 0x12b425a800d024a 0xc3c2738a7f0d3e 0x201c3ff8809016a) (w 0x29c00080190ffa 0x2a006c021000e 0x1400c80d7006a 0x1406240358042)) (q (w 0x12aa021c0190042 0x11b464f8925020e 0x250449381910462 0xb3434b81b70306) (w 0x27743a58051025a 0xc00b802f0162 0x6401080150002 0xbe0fe80b302ea)))) (q (q (q (w 0x10642f6829f0209 0x6400b8025005e 0x130c0ac40258042 0x44c1668603001e) (w 0x642a280610082 0x1ad435d86230006 0x1c01387cb0d12 0x3e010800107aa)) (q (w 0x205a017c7cd0ff1 0x184007811300b6 0xf541928ac1005e 0xc23684a516a6) (w 0x26ac4a080150026 0x1aec3118697124e 0x9c00c804f0d6a 0x3e0108001000e))) (q (q (w 0x93405b80c116d9 0x1b420983c3006e 0x400184ab084e 0x9c01080190026) (w 0x39c0078037800e 0x9c02786b50d76 0x151402a400f800e 0x2d4c1ea8325005e)) (q (w 0x11642558a6f08da 0x25044d58927001e 0x5c02780e70d2e 0x4c00380270006) (w 0x6401080150002 0x15ac0f783ae801f 0x12ac275854900de 0xc00b8ac116a6)))))) (q (q (q (q (q (w 0x11601080190026 0x145c664803b038d 0x2fca01dc0210032 0x305c23481f310c6) (w 0xec0ae80e5008f 0x2d4c1ea8325005e 0x1c013846d094a 0x250400c80150026)) (q (w 0x1ad43118697124e 0x43e5865f0c56 0x94008807f0042 0x27241024051801e) (w 0x1c942708193040e 0x11402884ab13d6 0x1c03f87cb0cbe 0x5401f80050006))) (q (q (w 0x9400880190042 0x41400f4025801e 0x10642f6829f0956 0x5c007802508b2) (w 0x8400080030032 0x21d453f8882801f 0x840008c511112 0x2c2012c007004e)) (q (w 0x754019852319de 0xc00b8501068e 0x180c04d403f8042 0xfc1a385290066) (w 0x4dc25680250a02 0x2d4c100800d0b6e 0x5c23684a5090a 0x6400980270006)))) (q (q (q (w 0x1aec47f86971282 0x173c38f87050d6a 0xc8c00088cd138a 0x840078007000a) (w 0x14ec4e5400d8a12 0x8422b84eb0006 0x43c018403f802e 0xd640f789a7010a)) (q (w 0x150c0378385075e 0xc25584eb000a 0x4c00680170042 0x2a743ff400d8032) (w 0x1c6405883491982 0x9c01080030d5e 0x8643b04045800e 0x26c4a881750eb2))) (q (q (w 0xd1a028c007004e 0x11402880330a02 0x2d4c2db8137095a 0x5c23684a5090a) (w 0x250400c80130006 0x271435a88ff0d2e 0x141918001119a 0x340088021000e)) (q (w 0x7bc3664045801e 0x150c1c283af06b2 0x14403580210006 0xfc03680bd095a) (w 0x3402284ab09d6 0x640098003002e 0x23344e286b511fe 0x840028001001e))))) (q (q (q (q (w 0x64242819a801b 0x2f201fc0210002 0x11601f84ab00da 0x8400080030032) (w 0x14c00684b880a7 0x3600780190026 0x5d400d86850e95 0x13602683be8037)) (q (w 0x277400d88130fea 0x250410b822b0162 0x1a2435a86230d2e 0x3402780e70f96) (w 0x9c46689c5017e 0xc94236800f000e 0x64009800116a6 0x84001807b0042))) (q (q (w 0x14200dc00d001e 0xfc256801b005a 0x23344e286b511fe 0x64009800d001e) (w 0x211c66487fe8037 0x1d441768cc280ab 0x145c02e8055033a 0x1c01380e700fe)) (q (w 0x21cc14780a280ab 0xee41df867b0786 0x4400d84ab084e 0x1aec311800300aa) (w 0x3c3e586730d6a 0x64006804f01ce 0x6e00380270042 0x6c25c803f006d)))) (q (q (q (w 0x1aec006804f01ce 0x4c00380270d6a 0x612006c00f0032 0xc413c819302a6) (w 0x640ca84ad00fa 0x13ec01e81ca8037 0x47c4cd834919b2 0x1fc03e80df053a)) (q (w 0xc00d801114e2 0x1c22c8013004e 0xa7c20c80050032 0x5c01085ed09ca) (w 0x12ac27f8b528037 0x5c2f6800308b2 0xab43a540318042 0x73c0ba875b0ec6))) (q (q (w 0x254413b821500e2 0xd408c81d30162 0xc428183450016 0x12ac23680070026) (w 0x17b4002800308b2 0x6c25c817901ae 0xa7c010800f0002 0x2e00c800d002e)) (q (w 0x188c1ea803b005d 0x1a5c35a8941124e 0x9fc06a8b5309fe 0x6c00580110362) (w 0x6400780010026 0xc22c84ab08da 0xa7c01085ed000a 0x1d2a002c00d002e)))))))) (q (q (q (q (q (w 0x26c1a48175153a 0x80401682a90162 0x12ac236802700ee 0xc00b800d08b2) (w 0x4447f86971282 0x1f2c339804f00aa 0x1c00286b50c46 0x132005c00f0042)) (q (w 0xac0178041059a 0x32c0b785290986 0x12e41ea823d0b26 0x15405f80110016) (w 0x9c02780e708da 0x11642558b53064a 0x4c0018017001a 0x1a5c49389410032))) (q (q (w 0x1f2c33986b50c46 0x1c00288cd138a 0x160108001001e 0x25c3b080ad0161) (w 0x1e4039838b0046 0x47448181490352 0x109c07b83110092 0xc5608b530956)) (q (w 0x1a5c4a080e7054e 0x4c0028043009e 0x1c01380210032 0x3652e80468017) (w 0x1514006811d0091 0x250400a80e70162 0x1ad431186971356 0x4c0028043009e)))) (q (q (q (w 0x1c01380210032 0x2d4c2a682b1064a 0x4c000846d0912 0x640108015000a) (w 0x1c9446c8902801b 0x109c07b83070092 0xc005800d0956 0x4c0028043009e)) (q (w 0x1c01380210032 0x3e0dd88688017 0x4ca00dc12b1145 0x3c00d8849003a) (w 0xf0c05780eb095a 0x2e8c1b083090622 0x109c275845101ee 0x1ad435d8015002e))) (q (q (w 0x8400085cf0e3e 0x3e00380270032 0x29240e080910585 0xc56087cb0cbe) (w 0x342200ac0190042 0xcc01080030096 0x3c2558b53002a 0x1fc0478517023a)) (q (w 0xc00b800b0022 0x188c07382a70282 0x14021804f0d6a 0x9c01080190026) (w 0x2714028400b800e 0x2c35a88cd11fe 0x9842568029005a 0x1400c80130086))))) (q (q (q (q (w 0x12e4022400f8016 0x4c0008003001e 0x3e00580190042 0x99c0a484630079) (w 0x39c0588185061e 0x4c0028043009e 0x1fc00380270032 0x21bc1578158802b)) (q (w 0x265c4398861102a 0x19cc4e2811d004a 0x23340a489270d12 0x23c00586970f96) (w 0x39c007801100fe 0x10c0278007004e 0x12b400c8013000a 0x11b45a98009064a))) (q (q (w 0x5448580030956 0x14005800f0022 0x2600c80210026 0x2184423801b0771) (w 0x19ec35d83090622 0x39c35a814901ee 0x13ac1b08007004e 0x23c00b8009084e)) (q (w 0x1c01380e700fe 0x4c0028043009e 0x3c00880210032 0x2c02984b90016) (w 0x226a004c0190026 0x442e9851700fa 0x188c5a9800d09fa 0x4537801f0d6a)))) (q (q (q (w 0x9c021804f01ce 0xc00b84590956 0x4c00480070122 0x2e00c8021000a) (w 0xacc08780150021 0x37401c82a91a06 0x640098005120e 0x5c00484590956)) (q (w 0x3600580210006 0x32c62883150725 0x64c15d81cf05ce 0x23fc33986b904de) (w 0x1f2c2c98231124e 0x8f411086970d6a 0x4005800d0972 0x9c021804f01ce))) (q (w 0x5c22c84ab08da 0x2400380910006 0x6401080050026 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h59 h61 h79 h84 h86 h95 h96 h97 h103 h109 h114 h119 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2087246 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4060,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),(R u63 Z3267 63)⟩,⟨⟨Z329,Z4163,Z329,Z329⟩,(R (R Z1393 u95 95) u123 123),Z2355,Z3598⟩,⟨(R u16 Z572 16),(R u98 Z1736 98),(R (R Z2695 u84 84) u114 114),Z3817⟩,⟨(R u16 Z794 16),(R u98 Z1949 98),Z2946,Z3938⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4081,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1200,(R u111 Z2209 111),Z3335⟩,⟨(R Z404 u80 80),(R (R (R Z1441 u84 84) u90 90) u96 96),(R u16 Z2448 16),Z3680⟩,⟨(R u15 Z622 15),(R (R Z1795 u97 97) u103 103),(R (R Z2748 u119 119) u125 125),Z3860⟩,⟨Z938,(R u39 Z2019 39),Z2978,Z3959⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4123,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1259,Z2253,Z3493⟩,⟨(R u65 Z449 65),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3735⟩,⟨Z671,(R u98 Z1839 98),(R u86 Z2788 86),Z3895⟩,⟨Z1023,(R Z2062 u103 103),Z3091,Z4018⟩⟩,⟨⟨⟨(R u86 Z276 86),Z4141,(R u86 Z276 86),(R u86 Z276 86)⟩,Z1343,Z2281,Z3546⟩,⟨(R u15 Z525 15),(R u86 Z1546 86),(R (R Z2645 u119 119) u123 123),Z3786⟩,⟨(R u16 (R u15 Z729 15) 16),Z1905,Z2898,Z3916⟩,⟨Z1065,(R (R Z2115 u97 97) u109 109),Z3195,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4064,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1161,Z2170,(R u63 Z3271 63)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4167,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1398,Z2370,Z3619⟩,⟨Z605,(R u39 Z1751 39),Z2700,Z3829⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1962 39),(R (R Z2959 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4095,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u86 Z1212 86),Z2226,Z3375⟩,⟨(R u1 Z420 1),Z1452,(R u111 Z2466 111),Z3686⟩,⟨(R u15 Z632 15),(R u34 Z1801 34),Z2753,Z3873⟩,⟨Z962,Z2037,Z2992,Z3985⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4128 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1277,Z2257,Z3500⟩,⟨Z486,Z1501,Z2597,Z3741⟩,⟨Z704,Z1852,(R u86 Z2795 86),Z3901⟩,⟨Z1043,Z2070,(R Z3096 u59 59),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u86 Z287 86),Z4149,(R u86 Z287 86),(R u86 Z287 86)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2300 u47 47) u61 61),Z3572⟩,⟨Z536,(R u16 Z1620 16),Z2653,Z3792⟩,⟨(R u16 (R u15 Z779 15) 16),(R u34 Z1916 34),(R (R Z2907 u119 119) u128 128),Z3922⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u34 Z2122 34),(R Z3200 u61 61),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4070 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3317⟩,⟨Z386,Z1402,(R Z2376 u109 109),Z3635⟩,⟨(R Z612 u80 80),(R u39 Z1764 39),(R (R Z2721 u55 55) u61 61),Z3837⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),(R (R (R u39 Z1983 39) u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z3950⟩⟩,⟨⟨⟨Z174,(R Z4114 u109 109),Z174,Z174⟩,Z1235,Z2232,Z3463⟩,⟨(R u1 Z426 1),(R (R Z1469 u31 31) u61 61),Z2511,Z3706⟩,⟨Z638,(R u34 Z1813 34),Z2767,Z3879⟩,⟨(R (R Z966 u81 81) u84 84),Z2054,(R (R Z3013 u90 90) u114 114),Z3999⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4132 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1286 u81 81) u90 90),Z2262,Z3524⟩,⟨(R (R Z509 u66 66) u90 90),Z1510,(R (R Z2616 u55 55) u59 59),Z3756⟩,⟨(R Z718 u80 80),(R u39 Z1867 39),Z2871,Z3907⟩,⟨(R u86 Z1051 86),Z2083,Z3117,Z4029⟩⟩,⟨⟨⟨Z300,Z4155,Z300,Z300⟩,Z1369,Z2331,Z3578⟩,⟨Z547,(R Z1628 u31 31),Z2664,Z3801⟩,⟨(R u16 (R u15 Z783 15) 16),(R u98 Z1932 98),Z2920,Z3929⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u34 Z2134 34),Z3222,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4075 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,(R u111 Z2197 111),Z3325⟩,⟨(R Z400 u80 80),Z1412,(R Z2380 u109 109),Z3651⟩,⟨(R Z616 u80 80),Z1781,Z2732,Z3848⟩,⟨Z926,(R u39 Z2014 39),Z2969,Z3955⟩⟩,⟨⟨⟨Z194,Z4119,Z194,Z194⟩,Z1247,Z2242,Z3475⟩,⟨(R u65 Z441 65),Z1478,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3721⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1829 98),Z2781,Z3883⟩,⟨(R u18 Z974 18),(R Z2058 u103 103),Z3071,Z4011⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4137,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1299 18),Z2268,Z3539⟩,⟨(R u15 Z519 15),(R Z1525 u22 22),Z2630,Z3765⟩,⟨Z722,Z1888,(R Z2881 u55 55),Z3912⟩,⟨(R u86 Z1058 86),Z2094,(R (R Z3122 u123 123) u128 128),Z4033⟩⟩,⟨⟨⟨(R u39 (R u15 Z315 15) 39),Z4159,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,(R (R Z1389 u95 95) u123 123),Z2337,Z3593⟩,⟨(R Z560 u79 79),(R u34 (R u1 Z1669 1) 34),Z2678,Z3808⟩,⟨(R u16 (R u15 Z787 15) 16),(R u98 Z1942 98),(R (R Z2933 u59 59) u61 61),Z3934⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128),(R Z4055 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4061,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),(R u63 Z3268 63)⟩,⟨⟨Z332,Z4164,Z332,Z332⟩,Z1394,Z2367,Z3602⟩,⟨(R u16 Z584 16),(R u98 Z1739 98),(R (R Z2696 u84 84) u114 114),Z3823⟩,⟨(R u16 Z796 16),(R u98 Z1950 98),Z2947,Z3939⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4083 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1202,(R u111 Z2214 111),Z3337⟩,⟨(R Z405 u80 80),(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z2456 u47 47),Z3682⟩,⟨Z628,(R (R Z1798 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z3861⟩,⟨Z941,(R u39 Z2020 39),Z2989,Z3960⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4124 u109 109),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1260,Z2254,Z3495⟩,⟨(R u65 Z450 65),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3737⟩,⟨(R u16 Z687 16),(R u98 Z1840 98),(R u86 Z2789 86),Z3896⟩,⟨Z1037,Z2064,(R Z3092 u59 59),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u86 Z281 86),Z4143,(R u86 Z281 86),(R u86 Z281 86)⟩,Z1344,Z2294,Z3553⟩,⟨(R u15 Z529 15),(R (R Z1549 u90 90) u96 96),(R (R Z2646 u119 119) u123 123),Z3787⟩,⟨(R u15 Z735 15),(R u34 Z1906 34),Z2901,Z3917⟩,⟨Z1069,(R (R Z2116 u97 97) u109 109),Z3197,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z4065 u96 96),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1167,Z2172,(R u63 Z3272 63)⟩,⟨(R (R Z352 u79 79) u103 103),Z1399,Z2371,Z3620⟩,⟨Z606,(R u39 Z1752 39),Z2707,Z3830⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1971 39),(R (R Z2960 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4097,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1218,Z2227,Z3424⟩,⟨(R u1 Z421 1),Z1453,(R (R Z2487 u80 80) u128 128),Z3688⟩,⟨(R u15 Z633 15),(R u34 Z1802 34),Z2755,Z3874⟩,⟨Z963,Z2051,Z2994,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4129 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1280,Z2258,Z3505⟩,⟨Z489,Z1503,Z2598,Z3742⟩,⟨Z706,(R u39 Z1854 39),(R u86 Z2799 86),Z3902⟩,⟨(R Z1044 u22 22),Z2076,Z3111,Z4025⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2302 u47 47) u61 61),Z3574⟩,⟨Z541,(R u16 Z1622 16),Z2654,Z3795⟩,⟨(R u16 (R u15 Z780 15) 16),(R u34 Z1917 34),(R (R Z2909 u119 119) u128 128),Z3923⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u34 Z2125 34),(R Z3201 u61 61),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4071 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3318⟩,⟨Z392,Z1403,(R Z2377 u109 109),Z3639⟩,⟨(R Z613 u80 80),(R u39 Z1765 39),(R (R Z2722 u55 55) u61 61),Z3840⟩,⟨Z917,(R (R (R u39 Z1984 39) u47 47) u55 55),Z2965,(R Z3951 u109 109)⟩⟩,⟨⟨⟨Z185,Z4115,Z185,Z185⟩,Z1236,Z2233,Z3464⟩,⟨(R u65 Z434 65),(R (R Z1470 u31 31) u61 61),Z2512,Z3716⟩,⟨Z643,(R u98 Z1826 98),(R Z2776 u22 22),Z3880⟩,⟨(R (R Z967 u81 81) u84 84),Z2055,(R (R Z3015 u90 90) u114 114),Z4005⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4133,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1290 18),Z2265,Z3525⟩,⟨(R (R Z510 u66 66) u90 90),Z1513,(R (R Z2619 u55 55) u59 59),Z3758⟩,⟨(R Z719 u80 80),(R u39 Z1868 39),Z2872,(R Z3908 u109 109)⟩,⟨(R u86 Z1052 86),Z2086,(R (R Z3118 u123 123) u128 128),Z4030⟩⟩,⟨⟨⟨(R u39 (R u15 Z309 15) 39),Z4156,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1370,Z2332,Z3579⟩,⟨Z548,(R u34 (R u1 Z1663 1) 34),Z2665,Z3803⟩,⟨(R u16 (R u15 Z784 15) 16),(R u98 Z1936 98),Z2921,(R Z3930 u109 109)⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R Z4076 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1190,(R u111 Z2201 111),Z3327⟩,⟨(R Z401 u80 80),Z1413,(R u127 (R u111 Z2414 111) 127),Z3668⟩,⟨(R Z617 u80 80),Z1792,Z2733,Z3849⟩,⟨Z934,(R u39 Z2016 39),Z2971,Z3956⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4120,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1248,Z2249,Z3488⟩,⟨(R u65 Z443 65),Z1479,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3722⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1836 98),Z2782,Z3884⟩,⟨(R u18 Z981 18),(R Z2059 u103 103),Z3085,Z4013⟩⟩,⟨⟨⟨Z244,Z4138,Z244,Z244⟩,(R u18 Z1303 18),Z2269,Z3540⟩,⟨Z521,(R u86 Z1534 86),Z2636,Z3773⟩,⟨(R Z723 u80 80),(R (R (R Z1899 u97 97) u103 103) u109 109),(R Z2883 u55 55),Z3913⟩,⟨(R u86 Z1059 86),Z2100,Z3177,Z4034⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4160,(R u15 Z317 15),(R u15 Z317 15)⟩,(R (R Z1390 u95 95) u123 123),Z2339,Z3594⟩,⟨(R Z564 u79 79),(R u34 Z1719 34),Z2679,Z3809⟩,⟨(R u16 Z789 16),(R u98 Z1943 98),(R (R Z2934 u59 59) u61 61),Z3935⟩,⟨(R u86 Z1126 86),(R u98 Z2154 98),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2163 98),(R u63 Z3269 63)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4165,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1395,Z2368,Z3613⟩,⟨Z600,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2697 u84 84) u114 114),Z3826⟩,⟨(R u16 Z797 16),Z1955,Z2948,Z3941⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4085,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1203 u22 22),(R Z2220 u123 123),Z3339⟩,⟨Z406,(R (R (R Z1446 u84 84) u90 90) u96 96),(R u111 Z2462 111),Z3683⟩,⟨(R u15 Z630 15),Z1799,(R Z2751 u125 125),Z3866⟩,⟨Z960,(R u39 Z2021 39),Z2990,Z3981⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4125 u109 109),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1273,Z2255,Z3496⟩,⟨(R u65 Z452 65),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨Z702,(R u98 Z1841 98),Z2793,Z3898⟩,⟨Z1038,Z2065,(R Z3093 u59 59),Z4020⟩⟩,⟨⟨⟨Z282,Z4145,Z282,Z282⟩,Z1349,(R (R Z2297 u47 47) u61 61),Z3559⟩,⟨(R u15 Z530 15),Z1617,Z2647,Z3789⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1910 34),Z2904,Z3918⟩,⟨(R Z1075 u81 81),Z2117,(R Z3198 u61 61),Z4041⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4068 u96 96),Z88,Z88⟩,(R Z1176 u95 95),Z2174,(R u63 Z3273 63)⟩,⟨Z353,Z1400,Z2374,Z3632⟩,⟨Z607,Z1754,Z2710,Z3832⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z2961 u123 123) u125 125),(R Z3946 u96 96)⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,(R u86 Z1224 86),Z2229,Z3445⟩,⟨(R u1 Z423 1),Z1455,Z2488,Z3689⟩,⟨(R u15 Z634 15),(R u34 Z1810 34),Z2756,Z3875⟩,⟨(R (R Z964 u81 81) u84 84),Z2052,Z2997,Z3995⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4130 u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1282 u81 81) u90 90),Z2259,Z3506⟩,⟨Z492,Z1504,Z2610,Z3745⟩,⟨Z715,(R u39 Z1855 39),(R Z2800 u114 114),(R Z3903 u96 96)⟩,⟨(R Z1046 u22 22),Z2077,Z3112,Z4026⟩⟩,⟨⟨⟨(R u86 Z289 86),Z4153,(R u86 Z289 86),(R u86 Z289 86)⟩,(R (R Z1366 u31 31) u59 59),Z2329,Z3575⟩,⟨Z542,(R u16 Z1623 16),Z2655,Z3799⟩,⟨(R u16 (R u15 Z781 15) 16),(R u34 Z1922 34),(R (R Z2910 u119 119) u128 128),Z3924⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u34 Z2128 34),Z3220,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4073 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3319⟩,⟨Z395,Z1404,(R Z2378 u109 109),Z3641⟩,⟨(R Z614 u80 80),Z1770,(R (R Z2724 u55 55) u61 61),Z3841⟩,⟨Z922,Z2011,Z2966,Z3952⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4116,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1239,Z2235,Z3465⟩,⟨(R u65 Z437 65),(R (R Z1471 u31 31) u61 61),Z2513,Z3718⟩,⟨Z650,(R u98 Z1827 98),(R Z2778 u22 22),Z3881⟩,⟨(R u18 Z971 18),Z2056,(R (R Z3016 u90 90) u114 114),Z4007⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4135,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1293 18),Z2266,Z3536⟩,⟨Z512,Z1516,(R (R Z2620 u55 55) u59 59),Z3762⟩,⟨(R Z720 u80 80),Z1872,Z2878,Z3909⟩,⟨(R u86 Z1053 86),Z2088,(R (R Z3119 u123 123) u128 128),Z4031⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4157,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1375,Z2333,Z3589⟩,⟨Z554,(R u34 (R u1 Z1666 1) 34),Z2671,Z3805⟩,⟨(R u16 (R u15 Z785 15) 16),(R u98 Z1937 98),Z2922,Z3931⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4077 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1191,(R u111 Z2203 111),Z3328⟩,⟨Z402,Z1414,(R u111 (R (R (R Z2430 u79 79) u103 103) u109 109) 111),Z3670⟩,⟨Z618,(R (R Z1793 u97 97) u103 103),Z2736,Z3854⟩,⟨Z935,(R u39 Z2017 39),Z2972,Z3957⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4121,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1254,Z2250,Z3489⟩,⟨(R u65 Z446 65),Z1490,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3725⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1837 98),(R u86 Z2783 86),Z3885⟩,⟨(R u18 Z983 18),(R Z2060 u103 103),Z3086,Z4015⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u22 22),Z4139,(R (R Z268 u2 2) u22 22),(R (R Z268 u2 2) u22 22)⟩,(R u18 Z1306 18),Z2271,Z3542⟩,⟨Z522,(R u86 Z1535 86),(R (R Z2641 u119 119) u123 123),Z3774⟩,⟨(R u16 (R u15 Z725 15) 16),(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z2884 u55 55),Z3914⟩,⟨Z1063,Z2106,Z3191,(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u39 (R u15 Z318 15) 39),Z4161,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,(R Z1391 u123 123),Z2345,Z3595⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),Z2681,Z3813⟩,⟨(R u16 Z790 16),(R u98 Z1944 98),(R (R Z2935 u59 59) u61 61),Z3936⟩,⟨Z1129,(R u98 Z2157 98),(R u63 Z3265 63),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1155 u31 31) u55 55),Z2166,(R u63 Z3270 63)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4166,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1397,Z2369,Z3614⟩,⟨Z601,Z1746,(R (R Z2699 u84 84) u114 114),Z3827⟩,⟨(R u16 Z803 16),(R u39 Z1959 39),Z2958,Z3943⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4093,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u86 Z1211 86),Z2223,Z3341⟩,⟨(R u1 Z417 1),Z1447,(R u111 Z2463 111),Z3684⟩,⟨(R u15 Z631 15),(R u34 Z1800 34),(R (R Z2752 u119 119) u125 125),Z3868⟩,⟨Z961,Z2028,Z2991,Z3983⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4127 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1274,Z2256,Z3498⟩,⟨Z455,Z1500,Z2594,Z3739⟩,⟨Z703,Z1850,(R u86 Z2794 86),Z3900⟩,⟨Z1039,Z2067,(R Z3094 u59 59),Z4023⟩⟩,⟨⟨⟨(R u86 Z283 86),Z4147,(R u86 Z283 86),(R u86 Z283 86)⟩,Z1355,(R (R Z2299 u47 47) u61 61),Z3560⟩,⟨(R u15 Z531 15),(R u16 Z1618 16),Z2652,Z3791⟩,⟨(R u16 (R u15 Z778 15) 16),(R u34 Z1911 34),(R (R Z2906 u119 119) u128 128),Z3920⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u34 Z2119 34),(R Z3199 u61 61),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4069 u96 96) u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1177 u95 95) u119 119),Z2185,(R u63 Z3274 63)⟩,⟨Z383,Z1401,Z2375,Z3633⟩,⟨Z611,(R u39 Z1763 39),Z2719,Z3835⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z2962 u123 123),Z3947⟩⟩,⟨⟨⟨Z172,Z4101,Z172,Z172⟩,(R (R Z1233 u84 84) u96 96),Z2231,Z3462⟩,⟨(R u1 Z424 1),Z1464,Z2499,Z3697⟩,⟨Z637,(R u34 Z1811 34),Z2761,Z3877⟩,⟨(R (R Z965 u81 81) u84 84),Z2053,Z3003,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4131 u109 109),(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1285 u81 81) u90 90),Z2261,Z3521⟩,⟨Z498,Z1507,(R (R Z2615 u55 55) u59 59),Z3749⟩,⟨Z716,(R u39 Z1866 39),Z2859,Z3904⟩,⟨(R Z1048 u22 22),Z2080,Z3113,Z4028⟩⟩,⟨⟨⟨(R u86 Z293 86),Z4154,(R u86 Z293 86),(R u86 Z293 86)⟩,(R (R Z1367 u31 31) u59 59),Z2330,Z3577⟩,⟨Z546,(R u16 Z1625 16),Z2656,Z3800⟩,⟨(R u16 (R u15 Z782 15) 16),Z1929,Z2912,(R Z3925 u96 96)⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u34 Z2131 34),Z3221,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4074 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R (R Z2196 u47 47) u59 59),Z3321⟩,⟨Z398,Z1407,(R Z2379 u109 109),Z3649⟩,⟨Z615,Z1780,(R (R Z2726 u55 55) u61 61),Z3842⟩,⟨Z924,(R u39 Z2013 39),Z2968,Z3953⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4118,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1242,Z2240,Z3467⟩,⟨(R u65 Z440 65),(R (R Z1473 u31 31) u61 61),Z2525,Z3719⟩,⟨Z652,(R u98 Z1828 98),(R Z2779 u22 22),Z3882⟩,⟨(R u18 Z972 18),Z2057,(R (R Z3017 u90 90) u114 114),Z4009⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4136,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1297 18),Z2267,Z3538⟩,⟨(R u15 Z518 15),Z1519,Z2624,Z3763⟩,⟨(R Z721 u80 80),Z1877,(R Z2880 u55 55),Z3910⟩,⟨(R u86 Z1057 86),Z2093,(R (R Z3120 u123 123) u128 128),Z4032⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4158,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1381,Z2335,Z3591⟩,⟨Z558,(R u34 (R u1 Z1668 1) 34),Z2673,Z3806⟩,⟨(R u16 (R u15 Z786 15) 16),(R u98 Z1938 98),Z2932,Z3932⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4078 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1192,(R u111 Z2207 111),Z3333⟩,⟨(R Z403 u80 80),Z1430,Z2435,Z3677⟩,⟨(R u15 Z621 15),(R (R Z1794 u97 97) u103 103),(R (R Z2747 u119 119) u125 125),Z3858⟩,⟨Z936,(R u39 Z2018 39),Z2977,Z3958⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4122,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1256,Z2252,Z3491⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3733⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1838 98),Z2787,Z3886⟩,⟨(R u18 Z985 18),(R Z2061 u103 103),Z3087,Z4017⟩⟩,⟨⟨⟨Z275,Z4140,Z275,Z275⟩,Z1341,Z2275,Z3543⟩,⟨(R u15 Z524 15),Z1536,(R (R Z2642 u119 119) u123 123),Z3784⟩,⟨(R u16 (R u15 Z726 15) 16),(R (R (R Z1904 u97 97) u103 103) u109 109),Z2897,Z3915⟩,⟨Z1064,(R (R Z2112 u97 97) u109 109),Z3194,Z4036⟩⟩,⟨⟨⟨(R u39 (R u15 Z320 15) 39),Z4162,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,(R (R Z1392 u95 95) u123 123),Z2351,Z3596⟩,⟨(R u16 Z571 16),(R u98 Z1735 98),Z2690,Z3816⟩,⟨(R u16 Z791 16),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3937⟩,⟨Z1135,(R u98 Z2158 98),(R u63 Z3266 63),Z4059⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
