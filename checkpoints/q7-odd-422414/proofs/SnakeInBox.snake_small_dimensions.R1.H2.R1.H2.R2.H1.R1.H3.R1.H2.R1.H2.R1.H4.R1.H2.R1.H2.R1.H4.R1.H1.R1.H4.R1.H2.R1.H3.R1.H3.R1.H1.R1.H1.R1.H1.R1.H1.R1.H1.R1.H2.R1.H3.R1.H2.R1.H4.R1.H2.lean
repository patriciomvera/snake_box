import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1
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
private def s2483903 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1450033) (lf 123709622395033) (lf 138548666662936)) (node (lf 7674566190327676371080) (lf 100617260679318) (lf 128108608643271) (lf 123159664394326)) (node (lf 102814874558611) (lf 1679561) (lf 133605898215603) (lf 102814874558611)) (node (lf 6715398561535624495238) (lf 12470512450370236071954) (lf 3162407) (lf 6715398561535624495238))) (node (node (lf 10134610055) (lf 32439284424723) (lf 2072801) (lf 12214255651)) (node (lf 14161240211) (lf 136901614297257) (lf 136904835915977) (lf 15436914790)) (node (lf 12684894365) (lf 1646665) (lf 139104664576213) (lf 12684894365)) (node (lf 32438747504683) (lf 1745107) (lf 3342675) (lf 32438747504683))) (node (node (lf 1812062219) (lf 8929061900174174208146) (lf 15101321431) (lf 100067235512366)) (node (lf 3691175943) (lf 103366643826858) (lf 1062978719843958954) (lf 136355683172466)) (node (lf 417827) (lf 15772262603) (lf 1121530463204868280) (lf 417827)) (node (lf 129204361715851) (lf 122609976533143) (lf 83572547584016) (lf 129204361715851))) (node (node (lf 1171471) (lf 16443220149) (lf 1089997568963535010) (lf 138550679928886)) (node (lf 396330512580509704) (lf 139100906021045) (lf 16040911023) (lf 396330512580509704)) (node (lf 1368103) (lf 1712209) (lf 3260675) (lf 1368103)) (node (lf 12684992653) (lf 66526426865689) (lf 138548129792016) (lf 12684992653)))) (node (node (node (lf 1204363) (lf 401455) (lf 1827027) (lf 102265050841116)) (node (lf 1812111379) (lf 3825655833) (lf 1071984270166999238) (lf 128657222615126)) (node (lf 12550643867) (lf 1876173) (lf 133605831098546) (lf 12550643867)) (node (lf 3288670247) (lf 16309215443) (lf 3244331) (lf 3288670247))) (node (node (lf 13355901063) (lf 92487031301390908245950482) (lf 2072781) (lf 14362001443)) (node (lf 86321931657363) (lf 833265998702641304) (lf 1117020815994978472) (lf 16242221170)) (node (lf 1812127759) (lf 7047094345) (lf 9298262528114529304756) (lf 1812127759)) (node (lf 58827026554891) (lf 16443449557) (lf 3342691) (lf 58827026554891))) (node (node (lf 5033385995) (lf 3825639445) (lf 794712) (lf 126455514972206)) (node (lf 84023517546404981246148614) (lf 1548349) (lf 7315742797) (lf 84023517546404981246148614)) (node (lf 1466531) (lf 1679437) (lf 68727262249020) (lf 1466531)) (node (lf 3288703019) (lf 999917878962077846) (lf 95667175669776) (lf 3288703019))) (node (node (lf 3154239499) (lf 31339772698647) (lf 893029) (lf 15369453626)) (node (lf 6789122479188201341064) (lf 139100905971869) (lf 7047094321) (lf 6789122479188201341064)) (node (lf 56628540137479) (lf 794705) (lf 3350935) (lf 56628540137479)) (node (lf 26941189316623) (lf 136903762043093) (lf 95667712540696) (lf 26941189316623)))) (node (node (node (lf 1105927) (lf 401449) (lf 1663131) (lf 10469810204)) (node (lf 3422773267) (lf 8120639541) (lf 1071983720075411622) (lf 15033213024)) (node (lf 1286173) (lf 6912925767) (lf 68727329415221) (lf 1286173)) (node (lf 7046897705) (lf 1089988771796639890) (lf 3309875) (lf 7046897705))) (node (node (lf 92918464454791) (lf 133602945179827) (lf 15101239453) (lf 15435874339)) (node (lf 1237015) (lf 33539064487963) (lf 58830449360938) (lf 16913309820)) (node (lf 1745010702) (lf 13490512009) (lf 66528238960728) (lf 1745010702)) (node (lf 90068884532266470469812234) (lf 48934106587159) (lf 3285391) (lf 90068884532266470469812234))) (node (node (lf 13624270987) (lf 12416622771) (lf 15101321425) (lf 102266795671606)) (node (lf 118207768879239) (lf 8389107771) (lf 110016824868412175078228012) (lf 118207768879239)) (node (lf 1482915) (lf 1679563) (lf 16980484285) (lf 1482915)) (node (lf 3288702989) (lf 66526426882133) (lf 117657408552976) (lf 3288702989))) (node (node (lf 385039) (lf 30239925518358) (lf 1941733) (lf 136351925076026)) (node (lf 7969822190145161576584) (lf 491576) (lf 6979977264) (lf 7969822190145161576584)) (node (lf 96218610196615) (lf 6510223433) (lf 3244315) (lf 96218610196615)) (node (lf 25841342136334) (lf 123709622509721) (lf 117657945423896) (lf 25841342136334)))) (node (node (node (lf 4764852231) (lf 97318323159184) (lf 14161633435) (lf 133051376877596)) (node (lf 10403111059) (lf 94300641405253634983526424) (lf 7047274537) (lf 133055940280416)) (node (lf 103914654638235) (lf 127007083520135) (lf 112434676557187076642734132) (lf 103914654638235)) (node (lf 12416589993) (lf 7852466261) (lf 3178821) (lf 12416589993))) (node (node (lf 92919001391241) (lf 133602945163411) (lf 16980287645) (lf 16643981347)) (node (lf 47832447000599) (lf 32989308665882) (lf 131407411962059) (lf 138553901154406)) (node (lf 123705863905425) (lf 1663051) (lf 136905641107641) (lf 123705863905425)) (node (lf 129205167038635) (lf 48384350666774) (lf 3342709) (lf 129205167038635))) (node (node (lf 86321394720907) (lf 12685090997) (lf 106993846205060452603936802) (lf 15369420854)) (node (lf 819738705199775878) (lf 8389107757) (lf 1067481769849749676) (lf 819738705199775878)) (node (lf 1482925) (lf 5033746447) (lf 3162371) (lf 1482925)) (node (lf 12684992683) (lf 66526426882121) (lf 126453501706256) (lf 12684992683))) (node (node (lf 44533509398543) (lf 828762948696850582) (lf 57181517660198) (lf 15704342595)) (node (lf 3959660571) (lf 614467) (lf 63779392602162) (lf 3959660571)) (node (lf 100617059360903) (lf 1728595) (lf 3227941) (lf 100617059360903)) (node (lf 1071953480082866342) (lf 136904298930389) (lf 126454038577176) (lf 1071953480082866342))))) (node (node (node (node (lf 1138823) (lf 3288719405) (lf 136904298930329) (lf 10469269532)) (node (lf 7674638247921714299016) (lf 1515577) (lf 128108608643239) (lf 14362124374)) (node (lf 10537361555) (lf 1745097) (lf 134156727894226) (lf 10537361555)) (node (lf 8486285992611741450374) (lf 14430150867) (lf 3211559) (lf 8486285992611741450374))) (node (node (lf 11208351879) (lf 63225878470707) (lf 1843357) (lf 12215148598)) (node (lf 14161436819) (lf 136901614297241) (lf 136904835915945) (lf 15704342629)) (node (lf 10537312397) (lf 5973286983) (lf 139104664576181) (lf 10537312397)) (node (lf 58827026571307) (lf 16443416787) (lf 3318163) (lf 58827026571307))) (node (node (lf 2885804043) (lf 3825639475) (lf 1827031) (lf 117659421818926)) (node (lf 5838659591) (lf 103366643826842) (lf 1071985919098699946) (lf 138554706460786)) (node (lf 811043) (lf 129206375243915) (lf 136904768684216) (lf 811043)) (node (lf 6862972516324592599178) (lf 999917878962176198) (lf 85771570872336) (lf 6862972516324592599178))) (node (node (lf 1140973579) (lf 1499191) (lf 1089999767986790562) (lf 117660227125306)) (node (lf 396347555212083220) (lf 103916399599773) (lf 131407344877742) (lf 396347555212083220)) (node (lf 30239724216359) (lf 6510223437) (lf 3285391) (lf 30239724216359)) (node (lf 15906349229) (lf 66526963769417) (lf 85772107743256) (lf 15906349229)))) (node (node (node (lf 1335435) (lf 3288702993) (lf 1827019) (lf 10469531676)) (node (lf 1812127763) (lf 8120639543) (lf 1071984270166999206) (lf 133055269191766)) (node (lf 12550627475) (lf 125358554317000) (lf 2007157) (lf 12550627475)) (node (lf 3825541159) (lf 14430134419) (lf 3309867) (lf 3825541159))) (node (node (lf 13356032135) (lf 92487031319405306755432466) (lf 1679517) (lf 14362632278)) (node (lf 99516339658901) (lf 1116994424494424216) (lf 1925227) (lf 16643981413)) (node (lf 213014) (lf 14027399367) (lf 9298276040562678857908) (lf 213014)) (node (lf 58827831861259) (lf 2007253) (lf 3342697) (lf 58827831861259))) (node (node (lf 5033517067) (lf 7852204085) (lf 794704) (lf 133052584837166)) (node (lf 100615582834835) (lf 4094124085) (lf 68726792478765) (lf 100615582834835)) (node (lf 1859747) (lf 5436448843) (lf 8389558332) (lf 1859747)) (node (lf 4094009387) (lf 999917328870719638) (lf 100065222246416) (lf 4094009387))) (node (node (lf 122891) (lf 30790016974886) (lf 958565) (lf 126456320278586)) (node (lf 7969714099905612644488) (lf 1135011022027194524) (lf 7248609360) (lf 7969714099905612644488)) (node (lf 88858040197222780681601030) (lf 6510223377) (lf 3211529) (lf 88858040197222780681601030)) (node (lf 26391433527334) (lf 119311441764505) (lf 100065759117336) (lf 26391433527334)))) (node (node (node (lf 1006706695) (lf 401425) (lf 14967005387) (lf 15369207836)) (node (lf 5570256915) (lf 3825541145) (lf 1908841) (lf 15369764960)) (node (lf 33537051025421) (lf 5839052807) (lf 68727597867093) (lf 33537051025421)) (node (lf 11879653543) (lf 1744981) (lf 3211577) (lf 11879653543))) (node (node (lf 110510650499207) (lf 133603213615283) (lf 16980385997) (lf 15436374118)) (node (lf 1677910035) (lf 33539064422427) (lf 131407546245347) (lf 128658296356966)) (node (lf 88521223381137) (lf 14564335817) (lf 66528238960696) (lf 88521223381137)) (node (lf 102816082665643) (lf 48934106488855) (lf 3178869) (lf 102816082665643))) (node (node (lf 11476885643) (lf 12685058227) (lf 1013431976446263456) (lf 117659958689846)) (node (lf 118209782161559) (lf 68723570860061) (lf 139104127639757) (lf 118209782161559)) (node (lf 1417385) (lf 15906480331) (lf 139104597409980) (lf 1417385)) (node (lf 7315267629) (lf 53332287348809) (lf 123154966773776) (lf 7315267629))) (node (node (lf 96216999387275) (lf 101717107957927) (lf 2007269) (lf 138550948364346)) (node (lf 7969822190145161560200) (lf 491568) (lf 1990771) (lf 7969822190145161560200)) (node (lf 127005338443943) (lf 6510223377) (lf 3293467) (lf 127005338443943)) (node (lf 131403519221931) (lf 136903762043081) (lf 123155503644696) (lf 131403519221931)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 122059885199514) (lf 136349911810076)) (node (lf 12013723795) (lf 101717107974297) (lf 8121032777) (lf 136354475212896)) (node (lf 103914386186389) (lf 127008023044231) (lf 139104933028083) (lf 103914386186389)) (node (lf 15637815465) (lf 5973385237) (lf 3293509) (lf 15637815465))) (node (node (lf 110511187435657) (lf 133603213598867) (lf 16980222109) (lf 16644333688)) (node (lf 3691175955) (lf 32989308600346) (lf 1071986469458690250) (lf 133056611369066)) (node (lf 88521156264080) (lf 7181279307) (lf 136905574121688) (lf 88521156264080)) (node (lf 129204227498123) (lf 47834259308566) (lf 3252619) (lf 129204227498123))) (node (node (lf 95118293082253) (lf 12416622741) (lf 106994141352965631956762658) (lf 126456051843126)) (node (lf 963853893275631750) (lf 8389107741) (lf 1135037413527748780) (lf 963853893275631750)) (node (lf 1876141) (lf 5369315398) (lf 3187075) (lf 1876141)) (node (lf 15906218155) (lf 66526426882073) (lf 128652524994576) (lf 15906218155))) (node (node (lf 360314359609671692) (lf 101167352135846) (lf 57181517430822) (lf 16241279043)) (node (lf 3959644179) (lf 680003) (lf 63228495937586) (lf 3959644179)) (node (lf 127005875364007) (lf 63227757764691) (lf 3260709) (lf 127005875364007)) (node (lf 1071953480082866318) (lf 123709622493337) (lf 128653061865496) (lf 1071953480082866318))))) (node (node (node (node (lf 1204359) (lf 3288719401) (lf 136903761928345) (lf 95667980976156)) (node (lf 7674638256168252833928) (lf 3825655861) (lf 131407143526599) (lf 15369683030)) (node (lf 102814874558603) (lf 1876169) (lf 134156727894194) (lf 102814874558603)) (node (lf 8486322021408760414342) (lf 133605092925651) (lf 3309863) (lf 8486322021408760414342))) (node (node (lf 13355835527) (lf 63225610002451) (lf 2072789) (lf 12482723875)) (node (lf 7748434236364146507923) (lf 136901614280857) (lf 136904835670185) (lf 15705350250)) (node (lf 12684861589) (lf 7047028807) (lf 139104933028053) (lf 12684861589)) (node (lf 58827831877675) (lf 14295916693) (lf 3162467) (lf 58827831877675))) (node (node (lf 5033287691) (lf 4094074931) (lf 1843297) (lf 123156980039726)) (node (lf 5838921751) (lf 103366643761306) (lf 1941613) (lf 138555109113976)) (node (lf 1368227) (lf 15772246155) (lf 2072701) (lf 1368227)) (node (lf 8633913990596238000266) (lf 999917878962176150) (lf 9663963152) (lf 8633913990596238000266))) (node (node (lf 3154255887) (lf 31339772796967) (lf 827491) (lf 123157785346106)) (node (lf 396347555212083208) (lf 139100906021037) (lf 7315726417) (lf 396347555212083208)) (node (lf 56628540153895) (lf 663629) (lf 3293443) (lf 56628540153895)) (node (lf 1433647) (lf 66526963769369) (lf 10200834072) (lf 1433647)))) (node (node (node (lf 1335443) (lf 401453) (lf 1728715) (lf 117658213859356)) (node (lf 3422740499) (lf 66524279136297) (lf 1044962122311188646) (lf 136353804124246)) (node (lf 12550627467) (lf 1630279) (lf 68727597867123) (lf 12550627467)) (node (lf 3825606697) (lf 133605092909203) (lf 3162419) (lf 3825606697))) (node (node (lf 9740205152083120300038) (lf 102816619602099) (lf 2072733) (lf 15033172003)) (node (lf 117108525703317) (lf 1531963) (lf 59380809351242) (lf 16644874360)) (node (lf 213006) (lf 14564270279) (lf 2039929) (lf 213006)) (node (lf 90067113590792198824411146) (lf 1745045) (lf 3178861) (lf 90067113590792198824411146))) (node (node (lf 10403045515) (lf 4094074901) (lf 6510280784) (lf 136351119769646)) (node (lf 118207768879251) (lf 4094124077) (lf 8389501005) (lf 118207768879251)) (node (lf 10773348927599370633250) (lf 7315529805) (lf 8389492796) (lf 10773348927599370633250)) (node (lf 3020251149) (lf 1777753) (lf 102264245534736) (lf 3020251149))) (node (node (lf 3154239495) (lf 30790016974870) (lf 1876195) (lf 128655343566906)) (node (lf 7969822190145161576596) (lf 4094107697) (lf 7248609328) (lf 7969822190145161576596)) (node (lf 88859811084653856798556166) (lf 663569) (lf 3277077) (lf 88859811084653856798556166)) (node (lf 26391433527310) (lf 123709622509769) (lf 102264782405656) (lf 26391433527310)))) (node (node (node (lf 1543626759) (lf 97318524526737) (lf 14967005339) (lf 126454307012636)) (node (lf 10134659219) (lf 8120639529) (lf 8121032807) (lf 126458870415456)) (node (lf 32987295203348) (lf 127008023060679) (lf 68727597867061) (lf 32987295203348)) (node (lf 12416524455) (lf 5973385299) (lf 3277117) (lf 12416524455))) (node (node (lf 92919001325703) (lf 102816619585683) (lf 15101173917) (lf 15704342563)) (node (lf 3691192343) (lf 32439015923739) (lf 131407546245291) (lf 133056342933606)) (node (lf 123705863938201) (lf 15638077641) (lf 66528238829624) (lf 123705863938201)) (node (lf 96218878664843) (lf 48384350765126) (lf 3277173) (lf 96218878664843))) (node (node (lf 13624500363) (lf 12148170901) (lf 1859683) (lf 123157516910646)) (node (lf 118209782145171) (lf 4094074909) (lf 139104127639725) (lf 118209782145171)) (node (lf 1482921) (lf 1941709) (lf 1958111) (lf 1482921)) (node (lf 7315365933) (lf 66526963769431) (lf 9664503824) (lf 7315365933))) (node (node (lf 96216999387271) (lf 101717107957911) (lf 1892455) (lf 14362001475)) (node (lf 1269787) (lf 458800) (lf 63779392733266) (lf 1269787)) (node (lf 100616656707719) (lf 123709085556881) (lf 3178789) (lf 100616656707719)) (node (lf 131403384971407) (lf 119311441666201) (lf 10201374744) (lf 131403384971407)))) (node (node (node (lf 4765048839) (lf 32439284441139) (lf 1843413) (lf 138548935098396)) (node (lf 14161207443) (lf 136901614297269) (lf 8121032745) (lf 138553498501216)) (node (lf 10537361557) (lf 117661167575174) (lf 136905641320661) (lf 10537361557)) (node (lf 15637881001) (lf 7852433429) (lf 3342661) (lf 15637881001))) (node (node (lf 1138699) (lf 6863008549520194945170) (lf 1135030265628426396) (lf 16912449571)) (node (lf 5838659603) (lf 103916399648939) (lf 1071986469458690218) (lf 136355146301546)) (node (lf 319523) (lf 7181262859) (lf 136905574121656) (lf 319523)) (node (lf 102816082649227) (lf 122610110882003) (lf 3187075) (lf 102816082649227))) (node (node (lf 112710479126669) (lf 16443187381) (lf 133606435250403) (lf 128655075131446)) (node (lf 963870385950048390) (lf 95509714816837451367415836) (lf 16040943847) (lf 963870385950048390)) (node (lf 1876149) (lf 5369282574) (lf 3195139) (lf 1876149)) (node (lf 12685025453) (lf 66526963769429) (lf 133050571571216) (lf 12685025453))) (node (node (lf 88520417992841) (lf 101167352135830) (lf 56631426072614) (lf 16643981379)) (node (lf 3959644171) (lf 811075) (lf 134706483716275) (lf 3959644171)) (node (lf 127005338427527) (lf 63227757748243) (lf 3309861) (lf 127005338427527)) (node (lf 1071953480082833550) (lf 136903762026649) (lf 133051108442136) (lf 1071953480082833550))))) (node (node (node (node (lf 1335431) (lf 3288719377) (lf 8265118743802991411352) (lf 100066027552796)) (node (lf 1204243) (lf 3825655849) (lf 127008828350631) (lf 126458199326806)) (node (lf 10537361547) (lf 1745101) (lf 134156727763122) (lf 10537361547)) (node (lf 1384489) (lf 16309199059) (lf 3162411) (lf 1384489))) (node (node (lf 11208417415) (lf 63225878437907) (lf 1745053) (lf 12483584058)) (node (lf 10182981059645553156114) (lf 136901614182553) (lf 1049465172316979368) (lf 16241279077)) (node (lf 6936696433977169445004) (lf 5973352521) (lf 139104933028021) (lf 6936696433977169445004)) (node (lf 58827831894059) (lf 1777877) (lf 3309923) (lf 58827831894059))) (node (node (lf 2885902347) (lf 4094107701) (lf 6510280784) (lf 15369355310)) (node (lf 47832446984199) (lf 102816283967642) (lf 8389501035) (lf 47832446984199)) (node (lf 1400995) (lf 128656552321162) (lf 8389558380) (lf 1400995)) (node (lf 1417261) (lf 972895731106496662) (lf 10939924496) (lf 1417261))) (node (node (lf 139279) (lf 31339772796951) (lf 860261) (lf 12483076154)) (node (lf 101715631349911) (lf 139100906021021) (lf 7315529777) (lf 101715631349911)) (node (lf 56628540203047) (lf 663625) (lf 3326211) (lf 56628540203047)) (node (lf 26941189349391) (lf 123709622509781) (lf 10939990040) (lf 26941189349391)))) (node (node (node (lf 89070240874630) (lf 3288670225) (lf 1728667) (lf 123155772080156)) (node (lf 5570224147) (lf 3825639449) (lf 1071984270166769830) (lf 138552827412566)) (node (lf 837755303000948874) (lf 5839069255) (lf 66528306159669) (lf 837755303000948874)) (node (lf 3288670217) (lf 16309182611) (lf 3277107) (lf 3288670217))) (node (node (lf 84122371432583) (lf 100617462112403) (lf 16980386005) (lf 15033720928)) (node (lf 954862087519248530) (lf 33539064487979) (lf 59380809351210) (lf 16912449637)) (node (lf 180238) (lf 15638012103) (lf 66527500640313) (lf 180238)) (node (lf 90068884478223274941366282) (lf 16443416725) (lf 3244397) (lf 90068884478223274941366282))) (node (node (lf 11476787339) (lf 7852236853) (lf 15101321433) (lf 138550143057966)) (node (lf 100615582834823) (lf 4094124061) (lf 8389500973) (lf 100615582834823)) (node (lf 1417379) (lf 5436448781) (lf 16980549821) (lf 1417379)) (node (lf 4094042157) (lf 53332287348821) (lf 9664225296) (lf 4094042157))) (node (node (lf 122887) (lf 30790016876566) (lf 1908965) (lf 133053390143546)) (node (lf 7969822186296669536392) (lf 4026990640) (lf 7248412720) (lf 7969822186296669536392)) (node (lf 100617059377319) (lf 6510223437) (lf 3211543) (lf 100617059377319)) (node (lf 26391433494542) (lf 136904298930391) (lf 10201096216) (lf 26391433494542)))) (node (node (node (lf 2617368583) (lf 97318524493969) (lf 14966939803) (lf 128653330300956)) (node (lf 12013707411) (lf 8120639513) (lf 7047274569) (lf 128657893703776)) (node (lf 32987295203340) (lf 118210990497927) (lf 112434528969722038816768052) (lf 32987295203340)) (node (lf 15637749927) (lf 7852433491) (lf 3350935) (lf 15637749927))) (node (node (lf 110512261111943) (lf 133603213631667) (lf 16980385949) (lf 16241279011)) (node (lf 5838675991) (lf 32989308665898) (lf 130307900334283) (lf 136354877866086)) (node (lf 123705863938193) (lf 15638143177) (lf 66527433523256) (lf 123705863938193)) (node (lf 129204361732267) (lf 48384350765078) (lf 3309941) (lf 129204361732267))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 63229100089443) (lf 12214640694)) (node (lf 118209782145159) (lf 8389107765) (lf 130307900154029) (lf 118209782145159)) (node (lf 1876137) (lf 5436399631) (lf 1949918) (lf 1876137)) (node (lf 11879686315) (lf 53332287348761) (lf 15369109520) (lf 11879686315))) (node (node (lf 79174434898054) (lf 100617327796375) (lf 57181517660230) (lf 15033172035)) (node (lf 1946378259) (lf 581699) (lf 63779392733234) (lf 1946378259)) (node (lf 127005875314855) (lf 123709085524113) (lf 3195173) (lf 127005875314855)) (node (lf 792729753094504590) (lf 136903762043033) (lf 15369175064) (lf 792729753094504590)))) (node (node (node (lf 11208302727) (lf 63225878454323) (lf 1843405) (lf 11678277678)) (node (lf 12013756563) (lf 101717107875993) (lf 108807751456828358694338600) (lf 15435874405)) (node (lf 10537361549) (lf 126457260597382) (lf 136905641320629) (lf 10537361549)) (node (lf 1400875) (lf 14564368595) (lf 3244363) (lf 1400875))) (node (node (lf 1812045835) (lf 8929043885775664726162) (lf 1843423) (lf 16912769148)) (node (lf 47832446984211) (lf 102816351084699) (lf 1071986469458493610) (lf 138554169589866)) (node (lf 352291) (lf 12175328511995280900106) (lf 136905573990584) (lf 352291)) (node (lf 129205167055019) (lf 119311441649815) (lf 3219847) (lf 129205167055019))) (node (node (lf 918828892453707914) (lf 12685058197) (lf 1053968771944571042) (lf 136351656640566)) (node (lf 1253401) (lf 103916399665309) (lf 16040943791) (lf 1253401)) (node (lf 1026919682631073954) (lf 4966629390) (lf 3227907) (lf 1026919682631073954)) (node (lf 15906250925) (lf 53332287332377) (lf 136349106503696) (lf 15906250925))) (node (node (lf 6493974569610265067656) (lf 101167352037526) (lf 131407277777123) (lf 16912449603)) (node (lf 10404224881745549475850) (lf 11953940565911115726914) (lf 134706483585203) (lf 10404224881745549475850)) (node (lf 127005875298439) (lf 12470386349580669698066) (lf 3326245) (lf 127005875298439)) (node (lf 1071952929991475342) (lf 136904298930377) (lf 136349643374616) (lf 1071952929991475342))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1342363c3890785 0x8242e444d188d2 0xda41ad45c98426 0x1b2e10985de8d93) (w 0x1b3634a84950d35 0xb0a367c0990585 0x84c17a46d181ea 0x1b5622e84888da7)) (q (w 0x14c21fac3f50615 0x168c2be46d7892a 0xbfc36cc14d0b36 0x1b760ca827c8db7) (w 0x7fa36fc28304f9 0x59c0f546e1837e 0x33c0bc827e8dc7 0x1b9e11b82c08dcb))) (q (q (w 0x9f2374c20905e9 0x58414046eb8162 0x3441e446ed88fa 0x1bc60d381ec8ddf) (w 0x19c4379c3d50899 0x13c237ac6630cca 0x14be17a844d0a5e 0x1bde0a4823b001d)) (q (w 0x8a42ba85bd0b19 0x974295458d829a 0x1b4616486d08df3 0xbc237dc2510479) (w 0x5ec24546fd85a2 0x1c0628d85068dff 0x9c2381c62b001d 0x18bc00742b5856a)))) (q (q (q (w 0x189e313800e8c5f 0x10be219842f0615 0x7e21f5c3eb07e9 0x188c00743f582f6) (w 0x1c160da81fa8c47 0x1c1e329828b0d19 0xc2a384c17b0501 0xf5432f470b8852)) (q (w 0x57a386c6550ca6 0xa2c34d470f832e 0x16fc2bb47118caa 0x9f22c9c14d0b26) (w 0x158c2c747138546 0x57a2b1c57b0456 0x57a315c6850c56 0x15fa31fc6b10c7e))) (q (q (w 0x1b622b4c14d0ad2 0x7fa124c2ff0492 0x9cc007857f809a 0x6cc16282c1013e) (w 0x1c5628d853e8db3 0x150c239851f0e1d 0x1412387c1450a7e 0x1c66236871788e6)) (q (w 0x7e238dc38b0789 0x146c282471d837e 0x1c8622e84bc8e3f 0x2ba391c51b0a75) (w 0x49612f83ad024a 0x97e0bd84e1091d 0x18721d6c17b03fd 0x1852392c2d1059e))))) (q (q (q (q (w 0x193a393c66b059e 0x11ea394c60505b6 0x164c14c472b892a 0x15fc16242998d56) (w 0x1a5a2bfc555037a 0x954057459388ae 0x11b423985028e5b 0x1cc60de81fa8e5f)) (q (w 0x18520c1c1450305 0x14f2399c66b01f2 0x193239ac46f08e6 0x12fa39bc64307aa) (w 0xd1a39cc1d903c6 0xb0a1a3c41b06a2 0x156239dc25104b2 0x42ba873d8b7a))) (q (q (w 0x68c0d4873f829a 0x6a614586bc8347 0x58413cc21b04f1 0x156c2ac80008e83) (w 0x156e28585488ab3 0x7123a1c50d09f1 0xb24178474583ae 0xa2414585fe8e8f)) (q (w 0x1d2e0b381f08e93 0x11f23a6c50d0a95 0x11b4230474f82ce 0xa2c17a44618296) (w 0x1d4e24a85368ea3 0x106a212c4250e15 0xb12385c10b0716 0x7740fd4755881e)))) (q (q (q (w 0x88c15c475783b2 0x1d6e0b3826a8eb3 0xc7a3aec4c70a99 0xf2c1e2875f865a) (w 0x1d8e1c4841a8ec3 0x60a3b2c4c709dd 0x107c18541838dba 0x1d9e1d3830a8dbb)) (q (w 0xc2a3b4c32d0789 0xc2a1f3c3e707da 0x54c155476b87fe 0x150c12e85288557) (w 0x107436e476d8a76 0x14fc0ce84a68edf 0x60c14047718a76 0x179e2f3800e8307))) (q (q (w 0xbfc000873d0b31 0x138426f845e8b33 0x874110873e8e7b 0x153c130852a843b) (w 0x14ec239876c8ee7 0x1dde11b82808eeb 0x14ea3bcc237058d 0x11b422f477b894a)) (q (w 0x1df6196831c88bf 0x1bba3bfc3890789 0xeac28146ef87d6 0x67429f4781870e) (w 0x1da41e547838a76 0x158e2b1814c8ed3 0x3a390c4dd0e41 0x106a3c2c0d501ae)))))) (q (q (q (q (q (w 0x2dc095478786a2 0x1e2e11b85088f13 0x14d23c6c22f04f9 0x1174281478f8a1a) (w 0x1e4e1f783c48f23 0x12b23cac2db05e1 0xfec1854797898e 0xfe43b543fb8802)) (q (w 0x95c13082c087f3 0x1e66033812c8ed7 0x4b23cdc0f90255 0x134c25d479d80e2) (w 0x1e8611b85048f3f 0x125e24b837109d5 0x13aa3d1c51d0951 0xd1426147a586d2))) (q (q (w 0x1ea622e85550f4f 0x4ba3d5c3db0771 0x2e42f447ad80ce 0x1ebe18883b907fa) (w 0x1cdc3d8c0c50771 0xfa43b847b38622 0x2e41dc47b58a3a 0x1ee6062812a8f6f)) (q (w 0x1ed628e87910f69 0x136a02bc05900ad 0x1ea428181bb0a42 0x166183864708ba) (w 0x1dc23d4c3690899 0x1eee323851d074e 0x1cdc224405980b2 0x1cdc21f86448e6f)))) (q (q (q (w 0x16622180590e6f 0x1eba3dec3110771 0x11743b88649079a 0x14743da85030c86) (w 0x110c39b47af8c8e 0x70a3d7c7af0e6f 0x142426186f703b6 0xc7c1e347b58aaa)) (q (w 0x1eac2f443c78f0a 0x8e405280b10196 0x60a3c2c61f001e 0x190c18887850132) (w 0x14741d7864d078e 0x190411c85070752 0x1ed422e86490f5e 0x60e30f8059001e))) (q (q (w 0x192422187b30c85 0x187c00782390c82 0x142428e843f0c8a 0x1640c184b70a06) (w 0x12440cb87a280b3 0x164221831d0912 0x191c0c184b70a06 0xa7c13f40598aaa)) (q (w 0x167417f418382ea 0xf1e07a812a875f 0x122a25bc7bb0e6d 0x54c3d184890056) (w 0x1174281852109b6 0x155402c84b7060e 0x125423b40598c8e 0x140c2598556896f))))) (q (q (q (q (w 0x1676168854c8967 0x19c30fc0c5025d 0x1e1618f83c28e6f 0x1e8e1e180290789) (w 0x12ca3d5c0c504d9 0x20a02cc0590756 0x1e8c3c240318062 0x1e161aa830a8967)) (q (w 0x111a02cc64700b2 0x4e42f447af879a 0x1ed618883b48f67 0x9f23dfc19904fd) (w 0x6542a147c1813a 0x122a3e1c4a30916 0x8c428247c582ee 0xe1c3c247c78a3e))) (q (q (w 0x1f2626e85568f0b 0x1224245802b0639 0x1f3613082c28f97 0x16602c86470f09) (w 0x12ca3c2c3690f5d 0xda422547af87de 0x1f46394854a8f9f 0xc2c3e7841f0c89)) (q (w 0x65c25347d38c8e 0x147c11885068fab 0xbfe2cd82fe8faf 0x140c28482570a55) (w 0x125418884768b37 0x1f6e14b82f08fb3 0x1f4a3eec10d0835 0xc4436447bb8f76)))) (q (q (q (w 0xa5c39482f08fbf 0x1f4a3f1c5e90fc3 0xe9c3e947e58756 0x19243ec86428fa7) (w 0x12cc28184550c9a 0x1f4e3e987e50f76 0x1b2422a83390975 0x155432483110fb2)) (q (w 0x1f4c321843f0c8a 0x110c3dd80590c9a 0x10fc2ab46498fa6 0x192422e87808f77) (w 0x1f6616882b68fa7 0x191c3e983510615 0x137402c845d0976 0xa2417a40598c92))) (q (q (w 0x9f4013827a8c93 0x191c1c386dc8fa7 0x25c396405980b2 0x117e0a5845e8e5b) (w 0x602120c1490481 0x11cc2944181828a 0x118e0a584628a53 0x70a11fc149047d)) (q (w 0x51c0e241c3828e 0x6160a28184838b 0x1be211ec1490479 0x11cc29546f988e6) (w 0x136623884d88a57 0x12a2253c46f094d 0x11c426d44a988de 0x1bee0a486fa89b7))))))) (q (q (q (q (q (q (w 0x1d123b1c4430ec5 0x52c39e4745828e 0x1dce1d587728e7b 0xcfa0d7c13f035d) (w 0x4fc0d8433f85f2 0x127e233849e8363 0x145a28cc46b0a31 0x504115451788d6)) (q (w 0x8a60a082288457 0xe020b5c13d02d5 0xbec1bf438185f6 0x6b609f81ac86ff) (w 0x116a0b6c13d02d9 0x50c22c445b8286 0x60e067818288b3 0xa622c6c1410b19))) (q (q (w 0x4fc0d142998c72 0x1b660a786d88347 0x23dbc3d70f6d 0x159c00045658aca) (w 0x15762ae80008acf 0x22afc55f0001 0x15d40a640018ac2 0x15d62bb814c8ac3)) (q (w 0x5322bbc5790299 0x15f40a645798af6 0x15ee2de85a4829b 0x161a2bec5bd0b01) (w 0x16fc2ae45818b7a 0x15d62df85748abb 0x15da2afc5bb0abd 0x16c400045778b76)))) (q (q (q (w 0x15e62d885788003 0x15922b9c5a30ae5 0x168c17f45658b46 0x159e2cb856685ff) (w 0x3a0a2c145001d 0x52c007415182a2 0x51e0a3800e8297 0x3a0a4c149001d)) (q (w 0x18cc007414f829e 0x165e31d800e8b0f 0x57a007c5c7001d 0x2c0af4007800e) (w 0x36006815e8017 0x11620afc2fd08b5 0x11940af445985fa 0x1166232845882bf))) (q (q (w 0x1cf222dc46d08c5 0x11cc3b9446388da 0xf641e882fe8b47 0x1524176853287b3) (w 0x107418545a589da 0x1c0a445b18c8e 0xb3c17845bb8016 0x16fe0ec82ea8b7b)) (q (w 0x155a2c8c5650b21 0x3e415c44e389c6 0x1ed2319c2cf0b8f 0x164271463b879a) (w 0x14141d1850880b3 0x16621f80588747 0x4bc06180bd0acd 0x191e16c856889c7))))) (q (q (q (q (w 0x17262e4872905e5 0x1682394c20105e9 0x120c13d473d8ace 0x86c36f47738a7a) (w 0x1f9610082f28dbf 0xf2a2d8c41f0b61 0x11043d747e78636 0x1fa6058812a8f5f)) (q (w 0x136a3f5c2c905e5 0xeda3f6c4c303b6 0x8c0a247ef8172 0x1bae10d86ea8fe3) (w 0xeda3f9c50b09e9 0x131c2a447f586f2 0x1fe607c87988fef 0x1b6e26784cd0db5))) (q (q (w 0x14fa3fdc4c709d5 0x1ff62a582830a16 0xb0a3ffc2d105e5 0x200e07a88018436) (w 0xc2a402c0250795 0x14ca21cc4390876 0x201e24e84f1031a 0x1b52404c4c70a8d)) (q (w 0x117425d46d589ba 0xf22406c4dd1017 0x148c282480f81a6 0x204e0bb827e9023) (w 0xd6c02280150acd 0x35c3f3435b86ba 0x20562b485aa8fcf 0x112a40bc3150785)))) (q (q (q (w 0x41c3b1436386c6 0x206e39680ee9033 0xc660bf83190921 0x2076248832f0915) (w 0x8fa40fc2610a55 0xb1c162882184a6 0x209608282c49047 0x1f42052c0a90149)) (q (w 0x10043f147d18846 0x108c2d8864d08a6 0x17223f1c7cf0c8a 0x108c2d887e306ee) (w 0x1eca3f1c7cf0c8a 0x108c3f185c90fc2 0x17263e786450c9a 0x1b6c14a821105dd))) (q (q (w 0x15342a585150a26 0x19360dc84da8a2b 0x1f3c322843f0b91 0x130c32684ba8b93) (w 0x1ece1bc84f88c9b 0x2ba3f0c23704f5 0x25607880f3012a 0x17243e784210c89)) (q (w 0x1f8e14182f08b93 0x10ae21584270615 0x6ba413c50b0a79 0x602414c5770b12) (w 0x20ae24584890056 0xa0413f82510481 0x20be14182f4905b 0x20c61be80bd0775)))))) (q (q (q (q (q (w 0x20ce1f983e90615 0x20d6244832d0f95 0xff620283fd0615 0x9e241bc0f90575) (w 0x1f3c32242798506 0x1e7e1a0879e8c8b 0xb04162809f047d 0xc0c19a876c9073)) (q (w 0x15842c081ac9077 0x20fe11a8280907b 0x14a2420c29d0a7d 0xa842a1484384c2) (w 0x129c0aa8528908b 0x21261b487fa908f 0x2102425c0290ef9 0x1f8c13e48418a3e))) (q (q (w 0x213e1c78508909b 0x2122428c0b50255 0x8dc16148538926 0x147c119850690ab) (w 0x2166214883290af 0x1fa42dc2d705e1 0x1e54302407f80b6 0x14fc141864f0846)) (q (w 0x172432285b107fe 0x16c428587d08b63 0x191421086450c9e 0x17260cd84a68b63) (w 0x1f32322c3d70fdd 0x2c4097464f84ae 0x83410885688f9b 0xbfc2db85168fa3)))) (q (q (q (w 0x1fbe1a887668b6f 0xdbc12783990b6d 0xf12127c54d0a8e 0x140a2dbc38d01aa) (w 0x8ec163485d8a3a 0x6ae0d584b090bf 0x128c430c2a70a85 0x14dc27482f490c7)) (q (w 0x1bdc16144e9889a 0x219e0cf84ae90cb 0x6c2434c7110a65 0xb122c0c5610b02) (w 0xe6c124486b837a 0x4540c681d1069e 0xfc41e441d1822e 0xd3e16782f28493))) (q (q (w 0xb1a1cdc2970cbd 0x67c0fd486d837e 0x126c24e86da90df 0x3ec07e856690e3) (w 0x216e148885a90e7 0xb5c178824b0a95 0x80c102856090eb 0x10d4218830a8407)) (q (w 0xb2c14782f0840b 0xb1412982c6851f 0x34005862290ef 0x42416248798cb2) (w 0x21e6003887890f7 0x21f61d4839f0a05 0x21f243fc07503f9 0xe9c36e488188ba))))) (q (q (q (q (w 0x7f43a281fe8dbb 0x21e632c88788e8b 0x1fb2441c23b0585 0x213a3f6c80b08ba) (w 0x1412405c6230dee 0x7e2442c2330a3e 0x27c160488782e6 0xfdc2f94889858a)) (q (w 0x7ba445c2890e22 0x211c3b8488d82c2 0x142c2a0476d8eda 0x211e12982ea8a83) (w 0x9dc163488f83ba 0x224e04d81489123 0x142428182570479 0x225e1c58760912b))) (q (q (w 0x142244cc3890a11 0x226e1c4850304ae 0x142244ec1cb0e7d 0x227e1c4889b047a) (w 0x1d9a450c1bd1045 0xf143c388a3865a 0x1e1c3b348a58796 0x229e10987fe8ecf)) (q (w 0x7fa454c17b04fd 0x602455c147028a 0x6062448491032e 0x136a244c88b0ca9) (w 0xc54185488b86aa 0x150c24984ec915b 0x22c639a86ac915f 0x22ce28583cd0a75)))) (q (q (q (w 0x192245ac22304d5 0xcbc1e448b78412 0x153c42148b9866e 0xf14012875e9087) (w 0xd54260475f8796 0x22e42a148bb8682 0x8c0128490917b 0x23062868532917f)) (q (w 0xf2c1e283150ecd 0x230e10481ec8ecf 0x13da1c8c3a10721 0x146c3d048c588ae) (w 0x130415e823c8f43 0x134c2a9835104a6 0x103415e84c086a3 0x15443aa440d8aa6))) (q (q (w 0x12d42048556918f 0x14f437d840d118e 0x28c1a8830b066e 0x21f428d85050a06) (w 0x11c4206823c86a3 0x140c051835102ba 0x154a1a8c51b0a0a 0x11bc2dd84d505ca)) (q (w 0x1e0c29d86fb04a2 0x140c05183510a7e 0x130a1a8c51b0a0a 0x230a1a9c4bd06a6) (w 0xc441ae440d80e2 0x230e1b684f0896b 0x67c0df840d0b61 0xcdc2538155047a)))))))) (q (q (q (q (q (q (q (w 0x231e28285030146 0xbca464c071025d 0xdb42e948cb8412 0xcdc45d830a919b) (w 0x232a45dc46f10fa 0x18409648cf85b6 0x22ee46388ba91a3 0x1a140b380b904e1)) (q (w 0x1b7432c86a10bee 0x100c2ab84df00b2 0x141410d83ff087e 0x130202cc5030712) (w 0xa9c2dd84d70372 0xc041848341080e 0x112434943ff84a2 0x1bec1ff83cd0616))) (q (q (w 0x1d6c32148c78146 0xa0c31dc63b0ca6 0x196c32285f88eb7 0x1d6c322c6870d2a) (w 0x86c209855709be 0x18ec322475b86f2 0x10143ad864d09be 0xe2402c83ff118e)) (q (w 0x21f41bc821b06a2 0x22ec29e86fb0506 0x16628285030146 0x6021ffc7a90ca9) (w 0x6060e180030efa 0x124c3d287b10d01 0x70c3d286548387 0x5240be8491061a)))) (q (q (q (w 0x16ec11981810382 0x131426b84930946 0x1fb4261883508e2 0xef4209843f101a) (w 0x28c1a887c909ba 0x1641e685050a06 0x60646485b080b3 0xd7a0e1c0b11191)) (q (w 0x1d1c16243bd8622 0x16ec0dc82830832 0x28c37d846f04a2 0x13040f187548833) (w 0x11bc2dd81b90832 0x1e0c29d86fb04a2 0x140c05180590a7e 0x15942c540598a0a))) (q (q (w 0x1c31341ad835a 0x61220cc6690016 0x13060fd81f709c2 0x1c0a3814503f1) (w 0x1343f844d78016 0x1062026c1fb03f2 0x22240264419801a 0x135e00684d68c77)) (q (w 0x1b6231dc63b0589 0x33c140464583ba 0xe8c37c464d82f2 0xdac22546d98a0a) (w 0xb1c0ec82c28df3 0x1d5640e831c8df7 0x122a3adc45d0921 0x6540fc47a588ba))))) (q (q (q (q (w 0xb9441c47ed8332 0x154c1aa84d88fe3 0x7fc0db874489b3 0x6dc26a84bc901b) (w 0x1d5c16248bb89be 0x137c2ab47578366 0x6640ca81f6918f 0x23560a2828091a7)) (q (w 0x155a46bc4630a09 0x14e428148d989c2 0xe343b04539878a 0x23760bc828091b7) (w 0x196a46fc51b0aa5 0x1443b148e188ae 0x1b8626f86e091c7 0x1f2a472c1bf0985))) (q (q (w 0x1fb23e5c30508de 0x1e8c06c48e7837e 0x5c443f48e9878a 0x23ae03a81f682e3) (w 0xdd61ba83770615 0x23b6010802703f9 0x9fc13d88930aaa 0x14fc19b87d491df)) (q (w 0x1f542a148f18a7a 0x23c429483a90606 0x1dac02982c28753 0x7e2294c25704c2) (w 0x1f562aa81db03be 0x23ce0fe804f0389 0x21ea47ac49509d9 0x110412442e785ce)))) (q (q (q (w 0x149c17085528493 0xcdc19686d48aa7 0x21ee251848a8dab 0x23de245819b03f9) (w 0xc2a3b3c4430ecd 0x115c23e48f98942 0xf541ed85f291f7 0x17fc1eb869a87b7)) (q (w 0xf942f843db87b6 0xf961ed868d0d02 0x23f61e1832f0965 0x902027c04f03f1) (w 0x90613f827b0136 0x7f2027c04f03f9 0x13ba0cbc19b032e 0xcbc2a148ff8426))) (q (q (w 0x150c1f249018786 0x6f44494903879a 0x114a482c2c3058a 0x2ac079490787ce) (w 0x1b761f686dc8157 0xc1e1808307080d 0x1b1a421c3ab1085 0x342dd46c78886)) (q (w 0x221e27088868b77 0x240246ec0d711b9 0x1cbc2cd43f387e6 0x6b609f81ac8b37) (w 0x1b6a397c73511e1 0x119c43846db88d2 0x228600488a090e3 0x141220cc6690831)))))) (q (q (q (q (q (w 0x20121d1c3a30a56 0x5e441648058042 0xc002810e905b 0xeb627083ac821f) (w 0x11ea478c45708f1 0xc4435c49018622 0x242e0bd872e9213 0x9fa050c0a10a11)) (q (w 0x2074254490d9216 0x125436244a98916 0x160c0b5490f8d72 0x205640a849e9223) (w 0x136a489c2610a79 0x1b0226dc4bd06a6 0x1af248ac6b5092a 0x22aa48bc6b3092a))) (q (q (w 0x342cb4919801a 0x246e35680070016 0x9f23aac7550921 0x8dc36c491d81a6) (w 0x247e22185568db3 0x1c005800d0295 0x8b42dd492188da 0x249600681449247)) (q (w 0x1652493c1cb1079 0x143432f45958af2 0xeae1d5876c9253 0x18ea3b6c4950a65) (w 0x140a495c1bf09be 0xe243d1492d8712 0x24c61a287dc925f 0xb1c49182e30589)))) (q (q (q (w 0x24d603a81fe9267 0x8dc3f0802704f9 0x5d4491827c926f 0x1f441d74939804e) (w 0xf1445183ca9277 0x24f61b687649147 0x24fe011802104fd 0x130a4a0c17903fd)) (q (w 0x15d4488494389be 0x251619c841a9223 0x1324a3c1770ea9 0x88c13649498216) (w 0xa7415089209297 0x14c02a8762929b 0xa7c0b7827e80a7 0x253e0d9888880ab))) (q (q (w 0x25460068007028d 0x14f2117c22f04f5 0x2d42f849538a36 0x1c3174955818a) (w 0x198a4abc00b001a 0x194a4acc5ed016e 0x256e4aa85eb016e 0x161a4abc69312ad)) (q (w 0x1a84005800d000e 0x1a860b381ee8b0f 0x229622183891149 0xcbe19783370d8d) (w 0xcae19583330d8d 0x1e04363848111f9 0x1d8c197830b0fde 0xcbe1c484430f0e))))) (q (q (q (q (w 0x9ba3f7c07106bd 0x10c44e495d818a 0xbc24afc1ef03d6 0x88413849618512) (w 0xae402381ae92c7 0x1b3c0a24965856e 0x9f401382610a52 0x97612b825d04f6)) (q (w 0x1592294c2230fb1 0x314340406980d2 0x10b430646cf8886 0x11cc237853a92cf) (w 0x25ae04d83c492d3 0x191a155c1590555 0x1f442dc464785ae 0x85410b862a92db))) (q (q (w 0x92c4b6851692df 0x5fc067827e92db 0x25ce279824092e3 0x5b24bac70705e1) (w 0x40438149778036 0x25ee0e081fa92f3 0x1d52398c0730e61 0x3f42ac497d917e)) (q (w 0x14a6294868a92ff 0xa0c38387850a7d 0xb444ba49818dfa 0x21ee0b9887a9307) (w 0x1cfa4c2c4df08ba 0x4bc0e980fd00de 0x88413385490576 0x1a0c33a87d90ffe)))) (q (q (q (w 0x261e14282d10c52 0x18ac0c3819f0dfa 0x260428589830a3e 0x14a434481b70ca6) (w 0x1eea294c19f0ca6 0x1a04344898189be 0x131c25745298a52 0x141422a819f1313)) (q (w 0x261a294c6630a52 0x194c16882f1050e 0x14a4331850b033e 0x88c0cf87d88a53) (w 0x198c32985290d16 0x261e3d486808a53 0x25924c5c3cd0806 0x11542c4847904ca))) (q (q (w 0x131426784bd0aee 0xa1414382d10a92 0x14fc2a1850b0926 0xa0c14485f11316) (w 0x18a434186870dfa 0x263634484df03ca 0x1174262855b00b1 0x194c4c1898d0e42)) (q (w 0x25924c1c68905a2 0x1ffc0e485770b12 0xb4431486830fb2 0x1bf414382850b13) (w 0x260c329868b0446 0x10c41ba496583ca 0x10d41fd84531307 0x263e28587f6931b))))))) (q (q (q (q (q (q (w 0x152424988b30899 0xb44263884906d2 0x263c29f48498d02 0xa242f888490806) (w 0x194c37e82830e0e 0x198c294896505a2 0xae4133812a8a53 0x230e10988c29167)) (q (w 0x4b415d806110dd 0x259603081fc90df 0x1844c7c16103ed 0x3042ac499184e2) (w 0x26562e3860c9327 0xa1c14288490b11 0x79432982f10e0e 0x14a410d844505a2))) (q (q (w 0x108c4ca45898cc6 0x14a410d85890d02 0x171a294c66305a2 0x84c179458985a6) (w 0x212638382f48b8f 0x265e294842d0d1d 0x198c4cb834f0c19 0xb3c437434f8402)) (q (w 0x146c4ba486f81f2 0x183416785290d1e 0x235c43749998cc6 0xd3c331860d1332) (w 0xac4136434f932e 0x14624cbc12b10df 0x15f42b04519872e 0x266621f86808afb)))) (q (q (q (w 0x86c111834f0d15 0x1eca1a7c6530cc6 0x10b44ca47b38a16 0x259e1678966932b) (w 0x1a3c331834f132a 0x304097434f8a52 0x3f42ac806d0a53 0xbcc459820301f6)) (q (w 0xa14178499585e2 0x8243ff4995932a 0x1a0c33a89949337 0x190c4cac6530c52) (w 0xd3c331868f05a2 0x267e134812e933b 0x15844bfc0fb12fd 0x264e05d89929343))) (q (q (w 0x114a4d1c1a7056d 0x10d41fc49a587f2 0x265433149a788a6 0x7aa1a7c34f0c86) (w 0x146427d41eb8412 0x16e422c851989ee 0x26562b085690af6 0xd3a4d4c45d06a1)) (q (w 0xd3e4ce866312ce 0x53422c850f09ed 0x1b403445a78b4e 0x8f6051823c80d3) (w 0xbba24fc329093d 0x1a40a649678412 0x143e287814c80d3 0x1d524cec95b04d9))))) (q (q (q (q (w 0xb443a649ab88ba 0x137c3ae8688935b 0x75c0ef84be935f 0x26ce46586429363) (w 0x9ec02788ed1125 0xea24dac17b1152 0x23ba4dbc72f04ae 0xa0c39448ef809e)) (q (w 0x26ee06587029373 0x13540db840b097d 0x254c19b85c8937b 0x1f3c34045c98e2a) (w 0x139e273844a937f 0x270624987850a85 0x564293825309b1 0x6760ce87c49387))) (q (q (w 0x1f1622e82311021 0x1362408c209105d 0x1eec4df49c58a4e 0x271e0b782408f77) (w 0x1eec4cd89af0c85 0x1eee347866305a2 0x1d724d7c0b104fd 0x10844df49c985a2)) (q (w 0xa2c17847bb8f76 0x273614586069397 0x23ba115c5910455 0x6f4412459182f2) (w 0x273e1ea87a8904b 0x34003800b11a9 0x42449948d59246 0x200e401826c9267)))) (q (q (q (w 0x16fe16185bf058d 0x15c62af857101fd 0x16c24e8c36b0b95 0x1840b081e903fa) (w 0x24411541e98402 0x131c47f422b8282 0x2744226437386e6 0x274e10782f493a3)) (q (w 0xd4a16ec59505b9 0xa142b0435388ba 0x27560f482708b2b 0x15c24ebc7570b61) (w 0x24d24ecc06b00de 0x12942a14935837e 0xc3c1e983b8894b 0x2776251848e93b7))) (q (q (w 0x277e062828b04d9 0x101a4f0c7ad0ba5 0x14fc29e83a7066e 0x278e10a81fa880f) (w 0xe6c2f549e58366 0x5bc0fe439b8e92 0x2c4a84749842e 0x149c152853e92a3)) (q (w 0xa7c14d88d48a4f 0xd1425f48d584fa 0x279e0a2827a897f 0x7c24f4c0070016) (w 0x9fa0f8c13f027a 0x248c46a488d911a 0x27ae07c812c91ab 0x22324f6c0f90f71)))))) (q (q (q (q (q (w 0x2236038812f0162 0x14c2159c2b303d9 0x25e24f7c46b08ce 0xd840424105820a) (w 0x2044104888c92f3 0x27a62dd89e8911b 0x40c4f3c14913cd 0x15bc0644107820e)) (q (w 0x15be10487508193 0x1952409c29f1025 0x16c446486cf111a 0x266c34e49f18f9e) (w 0x155422e894693e7 0x1bc63788696928f 0x14fa4bec55512f9 0x24024fac2a50a3e))) (q (q (w 0xc4423e490182ce 0x27de16f862a88fb 0x246a4e6c9cd0c35 0x12f24fcc8790516) (w 0xdec2cc49fb83c6 0x27f605881808b33 0x23c20ebc1d712a1 0x98428249ff82ce)) (q (w 0x344f4425384a6 0x34c40d891c8a0b 0x1f4c06581449037 0x170a3e9c27d04f6) (w 0x136248ec5cd01f2 0xf924f4c1590a46 0x382500c4450886 0x16ec38f402d805a)))) (q (q (q (w 0x280e1eb844881c3 0x1d82502c0210eed 0x281e13f83cb0056 0xeba43ec87d0b35) (w 0xdbe1b7837107be 0xdc600580071249 0x1df21efc51b0e5d 0x1e321dfc029077e)) (q (w 0xea4120477d8196 0x131c47a42418e6a 0x122e0cd848a8753 0xcba3c6c443125d) (w 0x10fc367432f88de 0x1bfe27086fe8d9f 0x26d22c8c5550b21 0x1554477492589c2))) (q (q (w 0x20ee182883a91df 0x20f240ac4671029 0x4fc493483d827e 0x24be099898c924f) (w 0x26da10ec1410439 0x137c49a498d8e6a 0xcce199883a926b 0xb1a41dc391068d)) (q (w 0x76c4a849b58292 0x26de263869683b7 0x243a504c0b70f35 0x12d23c7c5370f1e) (w 0x5143aa4a0b86da 0x2836003800b001a 0x1c760b784df0e39 0x12a2507c2350291))))) (q (q (q (q (w 0x1992508c17b09c2 0x2452331c66307aa 0x18023c7c5370f1e 0x137c25e49158a1a) (w 0x17e450486149427 0x1afa504c6870cd6 0x12c41e4a1588ae 0xfb41958452942f)) (q (w 0x107c1f384b29433 0x5544e34a1b8712 0x1b6e36d8546938f 0x7e240bc8170615) (w 0x26448248f391e6 0x6cc4a840db81b6 0x7ec02688e2920b 0x1cc4bd48e380a6))) (q (q (w 0x28760a384da92f7 0x23d238dc0d50e35 0x8d40a3493b9276 0x26ea50fc2c50586) (w 0x7043d349bb81a6 0x35441f47a789be 0x6fc11a82c69443 0x289603087cc9447)) (q (w 0x213a513c42d0c35 0x35444b484f8472 0x25ee26f897a912f 0xbc415c80b10dbd) (w 0x28a616786df8256 0x28ae0a0814309f5 0x26d651181bf1369 0x9f24e9c29513a5)))) (q (q (q (w 0x21ac50f4a2d8536 0x1f0605187c090d7 0x28250fc1c90b19 0xdf42cc409f813e) (w 0x166606a88a48143 0x241236cc6d9126d 0x24160fe81ff0332 0xb1a49bc301085d)) (q (w 0xfbc4b44a2f837a 0x28ce0b0804e9463 0x1dc251ac0e711d1 0x53c50e43ab8756) (w 0xb6c3ae4a1d8296 0x22b645686c6946f 0x19ca51cc8c30b95 0x28dc3474a3b946e))) (q (q (w 0x2ba51ec60d0d12 0x2be07580f104b6 0x96e01280210791 0x1eb251fc0670bc1) (w 0x4dc2f685cd016a 0xa2c37e4135826a 0xa340b2826e9483 0xa364b4877082cb)) (q (w 0x120629d84810a05 0x114a3b8c8cb0b61 0x1bba1bbc3770272 0xa442b04317862e) (w 0x290e2de860e8ddf 0x16ea522c39b05e1 0x23a2523c2330366 0x2094432496b92d6))))))))) (q (q (q (q (q (q (q (q (w 0xb1452382c290cb 0x29264328171148f 0x277243fc17d10fd 0x12424eec4e102e6) (w 0x5f6270831b02fa 0x1bdc08081470581 0x21ea080c82510ca 0x26dc34e431b89c2)) (q (w 0x21960de8146904b 0x18ea43dc19b03f1 0x18ee17882010592 0x12ca4dbc4951471) (w 0xbd21d0c3a1074e 0x248407043a78c76 0x52401081fe81c3 0x250231dc23504ee))) (q (q (w 0x24142d849418042 0x292e0fd85b09473 0x612526c3110775 0x75440a4a4f8046) (w 0x16c2528c4f109de 0xbc41418201124a 0x116a529c2f31196 0x248c0cc819d0e3a)) (q (w 0x138445482810556 0x22440fb419d82f6 0x129a38ec1bd021a 0x110c44b48919172) (w 0x6c0c5889c912f 0x7bc0f6808b008e 0x6e123812f025a 0xbca0f6c1911029)))) (q (q (q (w 0x4aa00dc2f50036 0x22605980e30112 0xbd417881890c8d 0x9ec31d827e902b) (w 0x18ee26f81bf02de 0xd1a44ec07313c9 0x288c45cc10b013a 0xb243ae4a238216)) (q (w 0x5e411a814494ab 0x130252bc27f04fa 0x1306423888f02a6 0x155403080711471) (w 0x28e622b86bc908f 0x246600580071231 0xa9615382a512a1 0x14ea52cc2e50589))) (q (q (w 0x290c3324a5b91fa 0xa840b788ee9487 0x10bc01d809494bb 0x12a44be88f6812b) (w 0x6dc4f144a98aaa 0xd4e2aa835291ef 0x1b4617886d10f11 0x278e2aa81b713f5)) (q (w 0x212e13f884b0a85 0xfec055811f0e75 0x84040405d80ba 0x1f8c07440ab81d6) (w 0x46c31580350fd2 0x3d416482e305be 0x1c1c3694035820a 0x46e035899281d3))))) (q (q (q (q (w 0x20201ac1190069 0xdd406e80210246 0x20609980ad0152 0x3cc0ca8847025d) (w 0x55409980b10102 0x48c04240818072 0x3c4056819906ea 0x4cc1a7808101d6)) (q (w 0xe622780390d0a 0x206342844f125d 0x47c08e84510155 0x24bc0998105005e) (w 0x9540eb40a98d0a 0x2ae16282c3024e 0x212056c2e313ed 0x17431540858156))) (q (q (w 0x114401d808500b6 0x1a144978133040a 0xd3c04080a9015a 0xe6342892f0072) (w 0x19d431486830035 0x206038801a80bb 0x244a01cc039137d 0xb9446f408584b2)) (q (w 0x2a626284c70d1e 0xfe4055c82f0a7d 0x3c6342851b0866 0x2a434785530c55) (w 0x17c2054c4c5098e 0xa0c14485430806 0x96012831c820b 0xb0208cc3fd0551)))) (q (q (q (w 0x2a422a823310ce 0x554442845d0d12 0x219c0fc411d869e 0x232c17985b10402) (w 0xb24042847f0906 0x117434480a9023a 0xd3c0aa888508aa 0x2b41728a3c810b)) (q (w 0x67c44340ad8c56 0x131c1798201095e 0xcb40128904823b 0x474347872312a6) (w 0xc6c0b989dd08aa 0x1a1434480ad0946 0x136a056c4e10592 0x11744d481bf13c6))) (q (q (w 0xd3c27088d9015a 0x2b616489b3010a 0x47e347851b09b1 0x4142a187850d01) (w 0x128c10482f50506 0x1e5c50b84ae820b 0x131c08e82d705b2 0x115408f85b1030e)) (q (w 0x16c44c2831b0d12 0x54c1568683020a 0x4160568653069e 0x20ac1a9851d11f1) (w 0x1f2426e81b900b2 0x16ac24f411d88ba 0xb5c143856909da 0x8243b288cb05ea)))))) (q (q (q (q (q (w 0x1c541fe8406823f 0x2aa091c51b0d0a 0x3c41aa81230232 0x47c347851b11be) (w 0x82408e86890152 0x18a4341834f0c86 0x14b423a86850ca6 0x41431581c7015a)) (q (w 0x24f434740a9810a 0x3c646f86890157 0x8540ef85d10e42 0x253c0d9804d0402) (w 0x18ac05484e1148e 0x1a1404280ad020a 0xb244ba404d869e 0x21fc0804085809a))) (q (q (w 0x16c42e8860d09c2 0x1c1c10482130f2a 0x214100804d069e 0x194c026868d0ea2) (w 0x21fc2e840858d1e 0xbd408582130e06 0x5cc25484fd0586 0x18ac27088d9037a)) (q (w 0xb240d989e909b2 0x14bc17883a70402 0x1a041b484e10d1a 0x15bc2d888d9087e) (w 0x2141a786530d1a 0x1422042c04d0e0e 0x8cc12982c3082a 0x1a342b786528153)))) (q (q (q (w 0x24aa026c643009a 0x221a056c1e303be 0x2b431581730916 0x2a402681bf0e42) (w 0x21422e87c909ba 0x1c1c1d3404d869e 0x6fc26d8351010b 0x2aa080c555069e)) (q (w 0x6642e888490b92 0x112a055c20112de 0x266424b8449049e 0x13cc33a86830a5a) (w 0x29242e84105898e 0xafc10982bd0c1a 0xe8c3a883a70f2a 0x194c082868d0e0e))) (q (q (w 0x1a3c2aa834f0d0a 0x40434480ab0d0e 0x1341a780a902a6 0x1fb41ef81f8820b) (w 0x146c38f84d9057a 0x142c26c411982a6 0xbc4299811d8592 0x4643468707092a)) (q (w 0x40434480ab020a 0x1554026868702a6 0x212055c34f0152 0x2a4055862b0366) (w 0x7e2042c34f0aaa 0x3c2080c1fb149e 0x25bc0ef85d1097a 0x214080820103ba))))) (q (q (q (q (w 0x2a4055862b0366 0x2162aa804d069e 0x7744d88417148d 0xd3c22f85550d0a) (w 0x8cc3f582c08153 0x18aa055c34f037e 0xd42f840a98152 0xb0416482eb12c2)) (q (w 0x254c29e84fd10da 0x54c3f6819b01d2 0x2ac4b785d10152 0x6fc2aa86530402) (w 0xd3c026808508be 0x15544a4886c806b 0x1a3439784fd037e 0x11543438479092a))) (q (q (w 0x117c0df81f902c2 0x4040fc81950aaa 0x21422f81bf006a 0xd60268555069e) (w 0x112a042c3fd0e29 0x82402e40a986de 0x28c11f405d8c86 0x190c038805c8157)) (q (w 0x3a6200837680bb 0x2342b140f1885e 0xbc4135826f048a 0x41617a8211041a) (w 0x41208cc2450ac5 0x194c31486830506 0x41208fc34f055a 0x41615686290d06)))) (q (q (q (w 0x1c5428588090d1d 0x137c344898b0a7e 0x1c1c14485f10aae 0x1a2c01a811f020a) (w 0xd61a7805d0ca6 0x218c29f876b0c55 0x150a082c4db08c2 0x7e408084bd0906)) (q (w 0x54c41c81dd03c6 0x6fc26f810502b2 0x1c1c141834f00ba 0x41632982890be2) (w 0x142c2a482ed115d 0x41434484c70a7e 0x13cc34787070506 0x17c4383898b006a))) (q (q (w 0x25201ac6530512 0x4e4293853f0a4a 0x150c24988c2812b 0x25408fc5d1020b) (w 0x262c1418685137e 0x194c14485f1006a 0xe408f40358e0e 0xa242f8898b006a)) (q (w 0xd632982830e0e 0x84416e824504d5 0x44417882f5039e 0x151415686290d06) (w 0x18a408d812c823f 0x86c16180f50cea 0x8442b0826b04de 0xbd416481cf05aa))))))) (q (q (q (q (q (q (w 0x1834314868305e2 0xd3c3298035023e 0x9bc01c895a8237 0x1e54109860d0ba2) (w 0xd408d868f05ea 0x25451e40358ca6 0x146204ac6850806 0x218c345868708ae)) (q (w 0xb844c5862b0e2a 0xe451e854505ca 0x1f442f885d10b72 0xa2c14282650426) (w 0xbcc14187070512 0x1a0c1a782c905e2 0x12ac01a86530c52 0x1a1c28588c48237))) (q (q (w 0x12ac0a9886309b2 0x25bc01281fc823f 0x149c270881d0922 0x116c34584570d0e) (w 0x139c17a40258956 0x12bc315811f04ca 0x194c41c819f0366 0x262c1a7803500ba)) (q (w 0x5644e2411f8d16 0x174012811e8247 0x48c4c5803502c2 0x103c52340258956) (w 0x146c22f8503054e 0x262c012804d0e2a 0xd3c255805d0d0a 0x5341b182fe804b)))) (q (q (q (w 0x8341ee83e305aa 0x1d4427482f10422 0x18a4341868d0e0e 0x1122026c6530cea) (w 0xb542b480a98152 0x19241788211041a 0x13401285f10512 0x194c33a86290d06)) (q (w 0x9144ce40258236 0xbc4108820d05ba 0xe42f882890c92 0x18a434180250c1a) (w 0x15141a782ad0ca6 0x9437c85d0804b 0xa2440a80a8804b 0xdcc2e880390be2))) (q (q (w 0x1a0c012868f147a 0xd432986750c52 0x10407f40258956 0x4bc136812b0122) (w 0xb5c0a6857312b6 0x17c414482f10f2a 0xab432986290d06 0x1361068211069e)) (q (w 0x1922054c0391479 0x194c05485f1009a 0x24f2026c68f0956 0x1a3c02685d10426) (w 0x17c44c58104809b 0xbd414187070512 0x252054c6530426 0x1c1c14485f10072))))) (q (q (q (q (w 0x3c201cc6530506 0x3c63428095887e 0x194c4ad880310a1 0xe407885f1069e) (w 0x1a0402680a90ba2 0x96255811b004a 0x7e4100899f05e9 0x1b8403084df037e)) (q (w 0xd4012868902c2 0x96329834f00ba 0x1cfa01ac03f0ae1 0xaec0218015034a) (w 0xeba01cc12b025a 0xeba01fc3cf07a6 0x1cfa026c36706ca 0x63c00981cf049a))) (q (q (w 0x39417a808901c6 0x14342a34013825e 0x82c10786ee80bb 0xbc2044c2f305e2) (w 0xa2c33840138026 0x13c2c8800e8153 0x1fac2bf40e38aaa 0x9ec11a80e30402)) (q (w 0x209c2ef40e582de 0x115c17a829709ee 0x170412f85db0bb2 0x3c37280290c76) (w 0x38c100819b01ca 0x9fc10d82350bba 0xa60b7827b0fc2 0xcf42b281d50a1d)))) (q (q (q (w 0x2cc25784f705e2 0x176422b812f0962 0x1ddc0ce821b0bba 0x175400888ed0502) (w 0x17042eb85cf0b8a 0x462ed80610bbe 0x288441f874701b5 0x6f40df8011001e)) (q (w 0xa840cc8905033e 0xa4141829f0fda 0x61c0aa85d70aaa 0xb2c0a6400f82de) (w 0xb344d0812c8023 0xbcc0608285050e 0x1582014c12f05ea 0x4a44c982b90596))) (q (q (w 0x9b44bf85948167 0x2ce10e80b30256 0xb34143806b00de 0xa617982f50052) (w 0x137c0fd81930dc1 0x33c4dd40db837e 0x3bc03e80ec81c7 0x39626f88e480fb)) (q (w 0x75c3a487ad001d 0x2c411685911282 0x1cd42aa8a0f127e 0x1a52007c9fd04ea) (w 0xf5c2e040ed8b26 0x8dc1e3883a81e3 0x3c06b80b1046a 0x9dc0e185b10dc2)))))) (q (q (q (q (q (w 0x3e13a8a0f127e 0x16ec0cd88430a79 0x21ac512871d03ba 0xc1168237021a) (w 0x16c413a8735001e 0xf04248400f8386 0x233207fc5550eaa 0x10fc4f8410586d2)) (q (w 0x47e0df8a128237 0x28b2091c4090a05 0xdb41ae41278462 0x67619481ec831f) (w 0x6e60ca873b12a1 0x1d5400188bf1019 0xae20e1c17b09c2 0x9fa0e7c12b0dd6))) (q (q (w 0x8c50241df801e 0x6e4490871683db 0x65411b877903b2 0x9f4140885504b2) (w 0xcc04141d9846e 0x8760ac87f0840b 0x22c06181130069 0x1e6403387ad00f6)) (q (w 0x1ee0ef827a806b 0x76a089c1750542 0x19c2ef417588e2 0x77e221871a83b7) (w 0x1e92119c51b0a05 0xa6c3be424d89ba 0x94e0028896849f 0x24da12ac4e110fd)))) (q (q (q (w 0xc0418b42598612 0x99600488b884bf 0x2862056c0ad023d 0xc0c1d042778882) (w 0xb7609f88288553 0x241a170c0091445 0xbec05043018882 0xbee4b483aa8143)) (q (w 0x2112184c4411435 0xa8413f848d077e 0x97a18bc4a302ee 0x24471425f860a) (w 0xc76296878e8637 0x28ba194c3f70f19 0x314526432d821a 0x10400b822a869f))) (q (q (w 0x1ee44ae87ab05aa 0x257216ac2f10c3e 0x8044b2435183d2 0xd561cd853486a7) (w 0x12021b7c16f0b61 0xa5c33843738a3a 0x6dc08043778bda 0xe3411d85088203)) (q (w 0xe860c987be871b 0x15543a281b503fd 0x1da1d5c5b1036b 0x17ca004c0050012) (w 0x90c11543bf90a2 0x1a6c36688688783 0x2a60548650878f 0x25821e7c7a90d35))))) (q (q (q (q (w 0x8544bd43d385a2 0x85c2aa817087af 0x10063888a4282e3 0x1c9430482db0ce5) (w 0x3be46980ee8867 0x130a1c8c3910835 0x1c220bac4bb02ea 0x115423084fb0436)) (q (w 0x1b944f3444f89e6 0x196a127c29b049e 0x137c2d84451818a 0x12061a2881888ff) (w 0x5d2241c3f90a85 0x162245c45d0f86 0x114202cc51f0f8e 0xed61db83b50622))) (q (q (w 0x153443a81d30ac1 0x74e17982f1031a 0xadc02381c905b9 0xc9c0e842b78572) (w 0x12364c189a683a3 0x124603a802f00fd 0xc0621a89830601 0x10d61888457096d)) (q (w 0x10ba01ac03505e5 0x1e0a24bc4370c26 0x1c4525449f8a36 0x172a254c55500c2) (w 0x4ac06284bb8f32 0x130e0cb85b0897b 0x130a070c49f01c1 0x155409788c900c2)))) (q (q (q (w 0x186c36b8614893f 0x139e1b688fe8987 0x19c4287c0f91451 0x110c3dd451d8c36) (w 0x3e428e865f0f72 0x236a28ec61b0ce2 0x2352292c0050886 0xa5c2f1452780aa)) (q (w 0x2fe05f89628a5f 0x12b61a5834d0959 0x151e0c8818b08f1 0x158e33684570cd5) (w 0x1b8a2b9c8e10cb9 0x13743ad4591834e 0x110c1c488048b27 0x172637b886c8b57))) (q (q (w 0x101a074c0e90edd 0x146c042871507f2 0x220436a830a8b9f 0x81c032801a8ba3) (w 0x81e14b875280cb 0x1aea075c39f01d5 0x1ad436086c30752 0xea64f98664873f)) (q (w 0x3aa2eac0051059 0x10fc07440eb874a 0x175e03a85b0874b 0x1a22f8c4571311) (w 0xb6416b801b050e 0x1a610488cb05ea 0xbc201ac2130069 0x21f43d146158866)))))))) (q (q (q (q (q (q (q (w 0x18ee1e687528c53 0x190e14882950db5 0x172329c0cf0ba9 0x169a223c44709ca) (w 0x1db424e8871048a 0x190c267850d0a66 0x1d3402e84cd05fe 0x202430586030c22)) (q (w 0xf741f182ff8a1a 0x14c21eec60f0c36 0x143430783dd088e 0xfac40b43dd8c36) (w 0xdec306843f083e 0x16a422c84f506f2 0x133c43885690726 0x184c3a6805d048e))) (q (q (w 0x202430586030c22 0x14c40c8852f0a1a 0x130c28686d70a6a 0xe4e30d850d07ba) (w 0xc9c29982ed09e1 0x125446143278936 0x201c2b0857b08b2 0x114c1d283610b86)) (q (w 0xd8630186110c26 0x194219811f0c09 0x11541b081390b86 0x13e427a8441048a) (w 0xf841ca860d0bc6 0x133c19382ff07a2 0xf343a6805d098a 0x184440486170726)))) (q (q (q (w 0x14342a2860b0c06 0x136a02ec3dd0c36 0x168c1624245815a 0xbfe1c48895125a) (w 0x12ca193c3ef08a5 0x110c18183e9070a 0x19c44e486bc8607 0xc0609b830086c3)) (q (w 0x9160df84df0489 0x19ec31b82090101 0xbc21c2c64b0d4e 0x746224844b03a2) (w 0x21b21c9c0b5132d 0x8437043a59126 0x1f3c34c4021804e 0xd5c1dc43dd887e))) (q (q (w 0x1c221f0c44d025e 0x67c0fb425184a2 0xfa61ee855687c7 0x111e1c283dd11b1) (w 0x126e095886f05e1 0xfec36082070bf9 0x1f3c34c86a907f2 0x81e1e684470d6a)) (q (w 0xfee3e784210d31 0x1f3c34c841f040d 0xe7c26388ae840f 0x19bc14182450d76) (w 0x11841c287ff05ea 0x111c10383fb0d86 0x111e51b8618873f 0x1a641ee8453026e))))) (q (q (q (q (w 0x81c1fd86c30f9e 0x1aec1cf82130bba 0x81e1c283e909be 0x81c1ba8431088d) (w 0x84c26f85dd0d76 0xfec361839f07d2 0x1aa41c287cf0d32 0x53c06582aa840f)) (q (w 0x13744d541c5838a 0x67c52a82c48557 0x1b5a1c2c4c7095e 0xc221cfc42f122a) (w 0x81a1eec5f707da 0xf742ff85f7073e 0xfbc2fc83ed079a 0xe7c22087c8873f))) (q (q (w 0x17bc2f28080873f 0x23642f482090bea 0x69c20640818882 0xfa618085c087bb) (w 0x24ea1fdc50d0fed 0x1b5c1b3824b0a26 0x179426387fb0a6e 0xd241e685f50bde)) (q (w 0xe7c2fd85f707ce 0x17e41f785ff092a 0x10bc30040818102 0x2062fb83ed0102) (w 0x178a1b3c32b0edd 0x73c1cfc30101f2 0x17dc17982130b82 0xb3c21b85e2839f)))) (q (q (q (w 0x17041cf875887cf 0xbcc0e782130bd6 0xe7e2fb828307ce 0xbd42f1821307d1) (w 0x81c1cf85f70b7a 0x1d640e785ea873f 0x178c2de80f90506 0xb4445385c10602)) (q (w 0x81c2fb839f0c02 0x1ff437e41cf8bda 0xe744b6439f85a2 0x152c07c81150a2a) (w 0x178c21987ff0dfa 0xc8421084230c02 0x17b40e784f30ede 0x17dc2fa85ef0bca))) (q (q (w 0x11043f4877e822b 0xa0c45e41cf8102 0x4ac17885ff0162 0x81c04084410e9a) (w 0x18042fb81cf0ede 0x1b8422d817c839f 0x1a412d80270b62 0x17bc2f285eb01b2)) (q (w 0xf0c04e8a530bea 0x9e30083150792 0x16c43ae82450bf5 0x3dc01384611196) (w 0x17dc211876f0bc6 0x180408a80810882 0xcb42f34027839e 0x1a63c685b7046e)))))) (q (q (q (q (q (w 0x23a44b5886d04c9 0x2c446485b100d2 0x3d408a83890efe 0x73c01384410102) (w 0xb6c21185e2804f 0x9e2108601004e 0x81a034c593040d 0x19c2e540819132)) (q (w 0x45605a8026813b 0x920bec509040d 0x1c0410341cf818a 0x45608a895484b7) (w 0x246a190c0671415 0x13841d088a90c8a 0x184001822d0f9a 0xb243f281f8845b))) (q (q (w 0x82c2ca439d858a 0x19f44c982f305e2 0x61c01e86390d56 0x197c16282c90f5a) (w 0x6140c987310bbe 0xf61ce87790006 0x61e23185a31259 0x64e2cd83790775)) (q (w 0x1cc01d83cd01dd 0x1edc2ef83b90bfe 0x1cb448d869b0b8e 0xb9c21282e50842) (w 0x31418887810326 0x1ab40c3868d01ba 0x21dc163885f0d6e 0xb1416487790cbe)))) (q (q (q (w 0xf601e84630006 0x4ba06ec2c91489 0x1d436540ef9322 0xf3a0c3c20103ee) (w 0xac1e48249079a 0x3143468443030e 0xbcc10080ef0162 0x86c06e865f0592)) (q (w 0x1bdc3bc82c5058e 0x1faa015c2c7007a 0xac4108179030e 0x165a01ec2c5000a) (w 0x1da06ec03d1112 0xf3450081ff00fa 0x23ec1dc828302c2 0x1a6c18887ab018a))) (q (q (w 0x1554221843f0d1a 0x81c35b86bd068e 0x28c449821b0056 0x165c11a865f012e) (w 0x1534362403d807a 0xf408f84c50aa2 0x374164802b08c2 0x1f63e7869a807b)) (q (w 0x1d7436240978842 0xb243d386bd012e 0xac230803d058a 0x1d5c48d402b858e) (w 0x6fc43b84df01b6 0x1d9c30f868c807b 0x5ec449865f0156 0x1440fc87210046))))) (q (q (q (q (w 0x246c39c81dd03c6 0xb1401584df0d5a 0x1840df82c710ee 0x22a44104023807a) (w 0xb1c03b80090042 0x137c3f6803d058a 0x85c0b9819b049a 0x6fc011802b110e)) (q (w 0x8411688a08043 0x221c0b9819b049a 0xac163803d0046 0xb6c0e94021837e) (w 0xf642f82068047 0x150a04bc525040d 0x4c206ec2a7032e 0x7e40308161056a))) (q (q (w 0x3be2aa819f03f6 0x155410b82151231 0x61e03985b08263 0xada0c9c55507e9) (w 0x66e0c68223050a 0x81a02bc07300ad 0x117402c41e38e42 0x7ee1c4820680b3)) (q (w 0x81a105c231040d 0x148c103422d8a3e 0x93628182068463 0x81a15ac507040d) (w 0x1bdc10342e588ba 0xe76279845a8713 0x81a1d0c4fd040d 0x13cc11f43c38a02)))) (q (q (q (w 0xf9e28d8206847f 0x81a1f4c521040d 0xe3c1034387870e 0xfb627f8206871f) (w 0x81a11bc237040d 0x8e4103423b8476 0xfd638782068473 0x1182206c763040d)) (q (w 0x13cc3ba442f89e6 0x111e3c58206886f 0x81a22dc781040d 0x1f5c103445d8b36) (w 0x1276363820688c3 0x81a199c4f30665 0x227c10344c39082 0x138644d820689b7))) (q (q (w 0x81a272c7a1040d 0x13cc45044fd910a 0x1406405820689ff 0x81a281c539040d) (w 0x1c7c10345079106 0x144e46b82068a13 0x81a1d1c3a3040d 0x24b410345158f1a)) (q (w 0x147e37382068a37 0x81a290c8df040d 0x215c103452392a6 0x14e02982068a4b) (w 0x81a197c32f040d 0x2294103432b8656 0x14c63e382068a5f 0x81a29bc715040d))))))) (q (q (q (q (q (q (w 0x13cc4c645398f8a 0x15ee27988388a9b 0x81a2c9c947040d 0x13cc18e459593d2) (w 0x9062798240863b 0x81a2cdc791040d 0x9dc10343098612 0xf7e1ef820684ef)) (q (w 0x81a2d1c4f3138d 0x1b6410345a7909e 0xc6e18d82068b6f 0x81a2ccc599040d) (w 0x291c103409f813e 0x170e45682068b83 0x81a17dc4f305f5 0x13cc41d45dd8ef2))) (q (q (w 0x8ce11982068bc7 0x81a2f2c723040d 0x48c1034085810a 0x7660ec82068247) (w 0x81a2f3c4f31045 0x7b410343298652 0x17a638c820683db 0x8721b9c373040d)) (q (w 0x2174103421d89e6 0xe4627983908bd7 0x81a070c0e1040d 0x1204103448b8916) (w 0xe361c682068903 0x81a2e7c5cf040d 0x13cc2ea45d18ba2 0x17be27986528bab)))) (q (q (q (w 0x81a2e4c5c9040d 0x13cc05545f58efe 0x13ce31482068157 0x81a181c303040d) (w 0x16ac10342ff85fe 0xaae15582068b57 0x81a1b3c367040d 0x49c10345f793ea)) (q (w 0x16602c8206824f 0xb12103c6cd1185 0xd1a283c50710ca 0x85400545f983f6) (w 0x115c257400b842e 0x180e24a88f08bfb 0x676277819d09d9 0x19b433589ff0ca1))) (q (q (w 0x16d62da851889df 0x1952302c7a90cc9 0x1eb42e5460b8f0a 0x18461fd86608c1b) (w 0x48a30cc21b0569 0xde4126412385ca 0x194437e8660849b 0x18de45385ca8c53)) (q (w 0x190e136897704d5 0x14ba322c4a10bc9 0x136c040809f0136 0x20cc1aa865e8137) (w 0x146c28583cd07d6 0x7ec3c3845f0cb2 0x28d44d2409f8886 0x1954210845d0906))))) (q (q (q (q (w 0xc2c195809f0f9e 0x110c197845b0f0e 0x26c040823b03f6 0x188c498865908be) (w 0x1e1c41985150b86 0x8ec0fd84430a5e 0x27e32c809b0102 0xf34195c6dd07fd)) (q (w 0x26c08685010a2a 0x1e1428a432f8cb2 0x27c22e84210caa 0xbfa1aac1fb08b6) (w 0x27c1aa862300a6 0x196404d80810476 0x186204fc32f08b6 0x1964195423b8a16))) (q (q (w 0x1e6c30342ff879a 0x188c49884810ca2 0x2c428a80998132 0x7ec22182ff0bea) (w 0x17243cd86508657 0x108c30388c90c82 0x10341a287cf0caa 0x17d405885150656)) (q (w 0x152a195c44305fe 0x1984215860705a6 0x27c22f8315084a 0xb4e32c82ff093a) (w 0x142c15a821b0b11 0x181c0fd865105a6 0xc5421286610856 0xbfc24e809f08be)))) (q (q (q (w 0x1902169c32b0cb2 0x14c02888c903fe 0xb4c13286230fba 0x7ec195845f090e) (w 0x2c424e8515013e 0x14e22182ff0bea 0x117c25c80990819 0x17d40588053090a)) (q (w 0x27c17f8515093a 0x12ea029c44303f6 0x14c4ad865901d2 0x108c30380f9087e) (w 0x2663e786550ca2 0xe7204fc1971231 0x7f40fc897d036e 0x65e0bd84d70aaa))) (q (q (w 0x22ac3aa81c10739 0xbfe23687ca85a7 0xbd424982831205 0x174a18ac2131186) (w 0xbfc0cb40f181e2 0xe744be41978aaa 0x15540fc81fd037e 0x3c618a80f08657)) (q (w 0xa8414e894d1419 0x125c35842ff85fe 0xc1618282d1059e 0x1a9218ac11f0b61) (w 0x1cd44fc432f87f6 0x56c0ab815d0506 0x19a418282f086ab 0x28c43a686ac87d7)))))) (q (q (q (q (q (w 0xc1423684730a36 0x55c210863f0cd2 0xcba242c15d02b6 0xbcc10485b1023e) (w 0x18fc51886ad08e2 0x11cc28d84850842 0x56c0ab815d08da 0xb6c2118612865f)) (q (w 0x55c210863f065e 0xfaa197c15b02ba 0x9b21f5c26306aa 0x184c08480c51002) (w 0x18fc17882c905b6 0x98c1aa83eb0842 0x5740ad832f0c56 0x233c31f435582ae))) (q (q (w 0x5740ad81570842 0x1a921f5c4230c26 0x16c408f84738eba 0x108c30982db07d6) (w 0x11c423684210c7e 0x47e0ab815d02b6 0x58445883110e55 0x161c178828312e6)) (q (w 0x1964237846d0dfe 0x18ac334830506aa 0x55c0ae815b065e 0x19a41828771023e) (w 0xc14179432f823e 0x11ca1aac11f0cd2 0x16c43ec819f1426 0x18fc10d83550412)))) (q (q (q (w 0xc1419784210bd2 0x11c4236811f0cd2 0x47e0ad815d02ae 0x55e14583d509d1) (w 0x1a4a0adc0d70ba9 0x25408fc11f0f9e 0x5760f08082812b 0x10920f0c11f0615)) (q (w 0x47c1fc4305823e 0x3608f800c8617 0x20ca003c11f000d 0x47c42c432f823e) (w 0xfae08f842a86ab 0x10e21fcc11f07f9 0x47c2dd43fd823e 0xdd608f8374884b))) (q (q (w 0x24e2215c11f1245 0x47c4514439823e 0x11be08f852e88db 0x2542238c11f125d) (w 0x47c2824473823e 0xc2608f8308890b 0x1702243c11f0b31 0x47c3b74497823e)) (q (w 0xa9608f82a48973 0x24ca25dc11f1231 0x47c04244d7823e 0x75e08f81d6810b) (w 0x6e21b8c11f06e1 0x47c29341b9823e 0x38608f80e089b7 0x1232241c11f0905))))) (q (q (q (q (w 0x47c180448d823e 0x13a608f85ce8603 0x3a2280c11f0ba1 0x47c09840e9823e) (w 0x141608f89a48263 0x2a1b3c11f06cd 0x47c04d400b823e 0x149e08f86dc8137)) (q (w 0xe0204fc11f013d 0xeec1ca80930e7a 0x10403783110f7a 0x1ea049c12f0256) (w 0x47e0ac829d0872 0x1fba0acc26905e9 0x9a62d882f905ee 0xb4437e819b0ffd))) (q (q (w 0x14be0e585808873 0xbe43cb84210cfd 0x10fc463867905fa 0xbdc364426984d2) (w 0x9a6134867705f2 0xbde17a8353025d 0x1e9c4da810b0289 0x44c23942f982f2)) (q (w 0x21dc09842fd823e 0x1a1a9c0610952 0x85447541138226 0x1d5c43b84ba8a97) (w 0x36e26f81bf01b6 0xf02080c1530201 0x187c138895d0082 0x239a1e0c2690f72)))) (q (q (q (w 0x229c33245818aaa 0x123a2c4c5d30d3a 0x155415081771096 0xb943e141778946) (w 0xfd443d85428b33 0x54c2aa8581037e 0x56432b801a87eb 0x232403881ef027a)) (q (w 0x44a0acc20904d2 0x124c2784113823e 0x41417a82830a86 0x4041008215088a) (w 0x7c03f41018aaa 0x6d439981850266 0x3d42ec87570262 0x4ac04987ad00c2))) (q (q (w 0x942aa80c5025e 0xf342fb844513e2 0x7e134844302a6 0x4f40a1847d0c61) (w 0x18a40d983a680ff 0x214c2a1411f8aaa 0x198408f82830263 0xf3403f801f0cba)) (q (w 0x110c22289f1004a 0xf3422289f10202 0x7c2048232803f 0x11144f8810108be) (w 0x27c430401f879a 0x187c04980610b0e 0x1fc2fb8555018a 0xa9c098409f84d2)))))))))) (q (q (q (q (q (q (w 0x27c32e866110f2 0x110c22289f1004a 0x24a080c5f701c2 0x196c43c83f50132) (w 0x9a422180250c42 0x110c04f8024823f 0x17dc00f8101023e 0x7e1e6844513e2)) (q (w 0x27e2aa840b0915 0x199430787f90ba5 0xda42258101887e 0x3e436f41018202) (w 0x67c25489ea823f 0x3e417982bb0402 0x1d242394131859e 0x1c42d8835313ca))) (q (q (w 0x36a0c2c55500c2 0x187c3dc806101ea 0x46c151890c836b 0xd4e1c989608237) (w 0xf620d1c2690345 0x9a42af439384d2 0x61348000874f 0x159a1ecc2690ac9)) (q (w 0x9a427143f584d2 0xebe13483ae88fb 0x1572245c2690ab1 0x9a41ad44a984d2) (w 0x138e134887286b7 0x257a0d6c2690359 0x9a44bf455984d2 0x157e13485708abb)))) (q (q (q (w 0x2762115c2690455 0x9a400d456584d2 0xe613480388037 0x4a059c2690165) (w 0x9a4014401384d2 0xfe134803e8053 0xb52026c2690099 0x9a403242d584d2)) (q (w 0x74613481d080cb 0x24a01ac2690069 0x8ec136409384d2 0x11043c9423b8a6a) (w 0x110615687ba84d3 0x23da29ac4430be9 0x10fc074456789be 0x15c6221870a81d3))) (q (q (w 0x164a281c4430a05 0x110c2fc45818886 0xaa622182a88b27 0xace09682b305e5) (w 0x16ee32886370cc1 0x19743368a410d79 0xda434e45c18d7e 0x10fc34e844b087e)) (q (w 0xe361c6809a8b87 0x110c22f83c30fcd 0x6441658a508787 0x64627882f505e6) (w 0x6a2e7c3cd07c1 0x17822e8c20900e2 0x9e415c45d58dfa 0x20c42b2427985e2))))) (q (q (q (q (w 0x115437645e98622 0x9322fac5a70472 0x93636b87b50a16 0x8620d5c33d0355) (w 0x15e0e089b100ae 0x3ca10cc04305b9 0x5d2079c2a707f2 0x74417942dd9242)) (q (w 0x70425f41d185b6 0x94612888a88383 0x1bea07fc17b01fe 0x6a19ec12b01ea) (w 0x2754014401b8412 0x12a406444bf8446 0x17e601385f28193 0x26c202ec05d0c39))) (q (q (w 0x5241d143438686 0x117c22e43a38296 0x7fc0cc81d68c27 0x110c407419983fa) (w 0x7f60fb85b083af 0x12220ffc443064d 0xa0c2a183cd0f52 0xe9c2cf833e864f)) (q (w 0x5c00c88fa867f 0x11c02484b0874f 0x12261118270808f 0x97614e825d0a7d) (w 0x167e32a849b0cc9 0x17ca30cc3690be5 0xd6a30cc6190896 0x6621adc0bd0766)))) (q (q (q (w 0x16c40308903032a 0x1554464812f093e 0x6cc2d841958886 0x105439d853e893f) (w 0x170a311c525045a 0x4c4307842d073e 0x110c1f283cd0cca 0x3c407a81848c53)) (q (w 0x186405b812b025e 0xf94340862904ba 0x3c63e783cd0886 0x110c34082890da1) (w 0x12fc097425d8caa 0x18b42aa86650c57 0x110c34080b90d22 0x9b410d825c8c6f))) (q (q (w 0x110c14486810172 0x3c432a86370caa 0xc1205cc7cf0c32 0x18a2078c5e50942) (w 0x1844eb425d8f9e 0x4ac09788c901ea 0x2dc4ab84a18aaa 0x188c3e786810c32)) (q (w 0x110c1f280b904ba 0x15542cc45e5879a 0x188c0ca85e48b33 0xf941e680b704ba) (w 0x1f3c34080b90c32 0x193c29f40b98886 0x10fc05c41958e76 0x97622189868173)))))) (q (q (q (w 0x18b21f2c3e10d35 0x27bc14b80130892 0x1e2409783e50082 0x97605c825d016e) (w 0xdc426a81bb03c5 0x110c29c82ab0b02 0x24c35b41bb8006 0xf9605c87a883c7)) (q (w 0xfa4317831903c1 0x6ec2cd85a70f3e 0x183a0ddc55505ca 0x1fd411d4319885a) (w 0x97621f825c8477 0x10fc1f4c3e50be5 0xf94340425d84ba 0xb21f2c443087e))) (q (w 0x15b42b58293014e 0x1eb41878131051e 0x199400084a90026 0xdec1f0862d0d22) (w 0x6402083b706fa 0x2dc1dc812b025e 0x16c0b907ca 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(4,9866182799),(5,810745251450986635),(6,98967590600851),(7,1121499123834839191),(8,122105197404644304371384354),(9,30226392369542974757060618),(13,54978735783950),(15,616563661026814814204241649753),(16,9150643509288452178040),(17,1747465381607653405),(18,14362787926),(19,123709487775768),(20,450392402021449762),(21,74961887160650264221007992),(22,8265145750003565617177),(24,62870636635062723996123271),(26,391857151938936849),(28,2170465433734650055646644197867538),(30,842266599142613106),(31,15052993577442018517068),(35,58830448975883),(38,224307083640913),(39,1071953480082833547),(41,118209714733110),(42,824254950418882710),(43,4827795378544846515791819202314379),(44,1121525515335147634),(46,1135043456009134108),(50,54978735783953),(52,1058472919313989746),(61,1121499123901980838),(62,16644833400),(63,15435751459),(64,124259243802738),(66,9335174009766783688818),(68,14315218391733132083217),(73,513466988207816726),(74,139103321661585),(75,1035946121862733938),(76,837769593899892759),(77,1017931725769457778),(78,100065222246415),(79,75264303281179433580789874),(80,2332724718724998253256490438705158),(82,63475173277808086433841299),(84,1116994974383554617),(85,950359589014364275),(86,1058470169796796589),(87,534854175943384603354314457224),(89,2028387053914156230609478617219078),(92,14966521945),(95,391845606865551379),(100,212942008510136900825406062598),(109,1058448728514576526),(110,75264413894063489994137742),(112,9335174016363585175666),(113,824242854582894678),(114,1058470170803527855),(116,15100747921),(117,7859263322892843270280),(118,8634112177563386011744),(119,67404108485591896326234134),(120,1139547610426310770),(121,75263159303789047847223432),(127,69823805015469485922312326),(128,122608030023824),(130,15033565265),(131,828762947287474310),(135,102265051635847),(137,1121499123834781831),(138,123705259122711),(140,2312442301262406305528384630046738),(141,9187577549624263778454),(142,1139539360128868413),(143,100609340956701),(145,1099007517198639218),(146,12684796050),(147,824258247879999602),(152,14965760029),(154,8301872591221211742263),(162,91819019944070),(163,94018043199622),(164,98416089710726),(165,124804368777350),(166,14905419600110310195234),(167,95117554827398),(168,99515601338502),(171,66526963753015),(172,1490991),(173,7932937721842857205875),(174,62871116281949231200190600),(175,194621209362531),(178,544992183451983894),(181,10846928735012546469894),(182,10847144907794660253702),(184,1004398935513636999),(186,8781708649256550039720),(187,9187519002831188582569),(190,124258908258418),(192,1425430),(193,100616656593031),(194,67404514350056842053427215),(195,79724190720046),(199,4697759758),(200,36271538084557468557770786),(201,8523400165387843002538),(202,1121515067021893786),(203,4685788804385340815992760294506611),(204,8781483443984602022030),(205,2332739577933629964770504813715502),(206,297138254189013385769539436578),(209,264949393471234821048244518918),(212,1117021357562339383),(213,58830449238027),(214,17531121683048928624328710),(215,10994736874783114616842),(216,10994736881380184383498),(218,1058448728514027575),(220,6899915544067912818842),(221,5132031531366067974495891788546144),(224,1071986469458272395),(225,69823804974938738677637293),(226,5030616993865876554747850454548614),(231,117659958435863),(232,4612136431718720839706),(233,1747465381607866402),(235,972895730301067417),(236,842273745968218226),(237,136349106503695),(239,118761685704851),(240,14228750536),(241,74961886858875548511518742),(244,130845172359183),(245,3154460710),(246,842273745229897842),(248,3154403342),(253,14430134386),(254,792727004046802990),(255,1121520016703488160),(257,14315123789751940145186),(258,62871559003791606865297543),(259,1117019166458249233),(261,100617462112370),(268,262473513392659557448776220687),(270,9334894774494520754291),(276,11289920813158069854226),(277,34456525915544701768908806),(278,136905640812658),(279,828762948898177171),(280,139104664068210),(281,1139547610090717298),(283,102816619585650),(284,100617327632498),(285,36574212297355938035589142),(286,950361788171845811),(287,819754100241612915),(288,623997043918442713819720876147),(290,1135036313881764015),(292,1013428126947156118),(294,8338473319550704877655),(295,824258249356419210),(296,1040432131384664214),(297,126458267099283),(298,1040428282691068039),(300,16980385997),(301,1139547609016713330),(302,16644825240),(303,999917328266371207),(306,1053964371145973907),(308,1121520016703504534),(315,1013428127148540018),(316,6752256010983238492186),(326,1121530463070650568),(332,614054529363309102598229131288),(338,1121498023584948377),(340,15436800213),(341,8671010163816297185394),(345,32438814629902),(346,134154512908402),(347,2150183024130998385228195511517224),(361,39549218641110924383041240562295423091),(362,4206249493862954754077),(366,8781708636060934045864),(368,8191196642474418430099),(370,129208120270962),(371,139100771664029),(379,1071952929722138646),(380,8670987630975894544551),(381,9298280535915163615347),(382,9187320822454533054599),(383,75264413961638925955424428),(384,123709487816849),(385,1121522765482598514),(386,2072776),(387,1008925627905581208),(388,1035951623783383154),(389,136904298930380),(394,1062978719843835950),(395,1121523315976364201),(396,139103254085660),(397,8781618549774399660146),(398,9298194907592080949304),(400,6912925713),(403,9187523506980638867513),(404,1121514514984001650),(405,571995703660337936026660290675),(406,102816284008587),(407,136903762043084),(409,1135044009322422387),(414,102816283992086),(415,32039338462675541940060166),(417,8781708637710000169099),(419,1053964372689502346),(423,56630687973431),(424,8781042023043344769039),(425,32439351566361),(426,139104932798679),(429,15089837520495373991959),(432,1117021362931605624),(433,794701),(435,123709488242802),(439,100616656707630),(440,98967590600871),(441,75264155639667351533183090),(442,123709286916241),(443,1116994972370288697),(447,1522263958689046546),(448,1522279351851835410),(450,842257801103106146),(451,14295916658),(452,842271545871089778),(454,1017931725500735602),(455,14161174642),(456,8191318250108308570227),(457,14942407690241203429452),(461,136351656902713),(462,15705333875),(463,136903694196795),(464,134705409581170),(465,76171477031510404481728626),(466,71031291772857638706036870),(467,517972787932028935),(468,1135030263882711087),(469,70730388533077330768281646),(470,1040432130981970062),(471,1837523629186318408),(474,1035927975759634514),(478,56630687907854),(479,1008889885857603610),(480,34457595853724774448676870),(481,70730536237639808068935794),(483,9150621011631749890144),(487,136354475212888),(489,68723436609561),(491,1058442131310518411),(492,1823976541990764550),(493,1117015863091470423),(494,7181131823),(495,9335174024060434964594),(496,53332220239894),(497,792729752825872427),(498,14966521942),(499,139104933027954),(500,123160268832792),(501,1638557),(502,134704335839346),(505,9187478466036227449016),(506,1841990940500246534),(508,136903761952921),(509,563016481593188412),(510,16980181149),(511,123157516845110),(512,9150593969143265067104),(515,9187577550176100221080),(518,118211057238130),(524,837768498281513018),(530,98968060395688),(533,842273747646120104),(535,15436898419),(537,138550948626493),(538,544998784011919447),(539,9298280537014675341427),(540,37783175091530654948974638),(544,14362001467),(547,1017928977057505394),(551,8375646064413279936594),(552,1035927976699158551),(556,194620672491619),(557,15168348274),(558,9298276030116244635762),(559,15705358563),(560,1121511768218574962),(561,16040878255),(566,999917328870768790),(567,118207835979890),(568,1013431972486389905),(569,98967590625448),(574,1842020078632157194),(575,16040943662),(576,1058464120469282930),(577,1121523865665241272),(578,828762948831117480),(579,968374535534567538),(580,517946396431925270),(581,1751918947952836614),(582,9187491980680044454033),(584,435807790716356108556700885127),(587,6936818041063652671602),(589,32439351566358),(590,118761685827698),(591,102815948431406),(592,122608097271830),(594,1121515067961442473),(595,128108541313192),(596,1769933346462318598),(598,58830449418317),(601,8486502191785355919560),(602,56630687957006),(603,66527366496326),(604,1843400),(605,8781460923237484789902),(606,100065222516762),(607,589294219006769488799532761103),(608,5111635216467800335646038409986182),(609,1121515066753458290),(616,13429788191944845393964),(619,842273747042107549),(620,1139544861848338604),(621,6899906538517992513686),(624,124259243827314),(625,1842004685469474822),(626,9335174021861613166706),(627,884753),(628,9335174015265684258930),(631,579425458483194323611368767535),(633,623996741539576004203577925746),(638,1121520564580032626),(639,6899902034917157068915),(640,1058472920589369458),(641,75263971167721363864731762),(642,9187491980683266064544),(643,6936818041062712983666),(644,1139547610090455154),(647,12281405469),(649,1099009712664731762),(650,118761685311602),(651,13724918087124272185396),(652,112434676557185976996626482),(653,134155586953330),(654,1117015315617906808),(655,846779546565165170),(656,1139547610761625714),(657,1139547610493157490),(658,1121511768487010418),(659,15101272279),(660,3691102215),(661,1135043461982617780),(663,2150183024433192946639856491315210),(664,1121520564311597170),(666,118761685434482),(667,1139547609419415666),(672,1121523865061097589),(675,56631425966121),(677,6457139642003507781767),(678,76171514150199426742018163),(681,1139547610761617589),(684,16616587303057544092882480982233595910),(685,134698563895356),(686,1751932692922064902),(687,17530678889124769464139782),(688,14315123789751604543522),(689,8634112156672665083962),(690,2139975450332613459983),(691,1058442131310518414),(692,15089887040847405711394),(695,8120623151),(696,118211057508499),(697,8634112154473641828406),(698,14499591230488700059682),(699,14647165183078376472610),(700,14794739135668052885538),(701,6936818044912748806259),(702,10884029392041627942946),(703,8228094636420488282251),(707,1035926881885814886),(708,1135030263883104352),(710,282280554095039643588122443794),(712,3948067134974747607087),(713,1053960520640577650),(714,1139539361203134578),(715,1116972981198831736),(716,75264303281179433580699762),(718,8389492795),(719,8264979114614571073558),(721,6863017558368448749683),(722,563016481660305512),(723,124257096065138),(725,118207097659506),(728,1425454),(730,120897157294488381219569714),(731,76171477238698530349047922),(733,1135009372893741110),(734,3959881757),(735,9298001285247925452954),(736,9298276034512546087018),(737,16913260668),(739,491537),(740,71031291772857637833588850),(743,119303521886230),(744,6711271458),(746,1134986274894446608),(747,79724190687278),(750,842273747041992818),(753,70730351765679526212878451),(755,6899902032168378056819),(756,284757342085487236225473667087),(757,1121520566325100658),(759,6863013050369298194547),(760,563013182521401386),(762,6752183951743557361734),(763,1121515066619011186),(764,118207701319704),(766,517973337956999210),(769,544998784011919398),(770,123157785280570),(773,123159866425398),(774,100065222246422),(776,76169041795563252294844470),(777,76171477274750968814780530),(778,138550948626488),(783,5838921742),(787,837749804301860922),(789,71935329468599791113224214),(791,1008886590141939808),(793,3959832605),(797,119305132630072),(801,88859811129698100147765288),(802,9335174024612338540658),(803,15089999657227509891106),(804,3691380761),(806,824256600088977543),(817,8265105217604838694970),(848,463901001410535438),(870,1117019166458323040),(871,122601989398551),(875,66528238952536),(879,100609340956698),(880,1058448728514674830),(881,463901001410535466),(882,828762948495417479),(884,458799),(888,70730425021178831641632782),(889,66526963753040),(890,9150593984536695668794),(893,102816283992218),(894,8389091384),(898,8781442908839042203787),(900,1040432131183337622),(902,9150593984536427307062),(904,1117015865104793657),(905,1121496924475826326),(915,1035930179346415677),(916,1450040),(917,66527366266918),(919,1121530463070388391),(921,1035930179346415643),(923,5838921745),(928,828762946816860199),(929,563016481592983602),(932,8781474434036165386382),(933,463901001343385614),(935,463924642386993199),(936,8120623152),(937,66527366414392),(938,8781690634858845749382),(939,8781492448434943377550),(942,8389484604),(943,8486502191235264069775),(944,8486502191235264069766),(948,999917328870744214),(950,66528238952504),(952,1425468),(953,75264635322574957228515506),(957,1121530462131003561),(963,122059885224090),(971,68726658187338),(972,213009),(973,3959660566),(974,385050),(977,999917878962176135),(979,129207784300683),(980,794712),(981,47832514355250),(982,180241),(983,9187514500331140169928),(984,48384350666807),(985,134704335314994),(986,56630755123282),(988,5838921754),(989,14362820694),(990,56630755123222),(992,116010826260627),(996,15772475614),(999,97),(1000,1842027226665984034),(1001,828762948696744074),(1002,1067475718978773158),(1004,68723436568618),(1005,8120664089),(1007,56631359103050),(1009,1515580),(1010,1450044),(1012,1237018),(1017,134697892724818),(1021,68726658236496),(1023,8389091376),(1028,8389558379),(1032,1515567),(1033,1040432130579177622),(1037,534855084556336815274632355976),(1038,1071983720075436198),(1039,1135043461982617789),(1042,1135035763991093344),(1048,63227757641747),(1050,8781695141208057913558),(1051,32989308600349),(1054,247605539200129040543652315146),(1062,100617260548156),(1069,8389599285),(1073,1121523315305160857),(1074,842269349062525062),(1077,6936818045462168944774),(1083,102816485294234),(1084,819754099772031030),(1092,103366643761299),(1093,16913375404),(1094,1499183),(1095,1135011021960126620),(1096,8597218688323166732438),(1102,8781492448434943303819),(1107,8389091345),(1108,1040432681274695830),(1113,270248417060904986),(1114,517946396499173414),(1115,3691372569),(1117,1139539913509036205),(1120,563016481593163832),(1121,851985),(1123,15772401839),(1124,385046),(1125,491567),(1128,1171482),(1132,15503966383),(1134,968374537145409671),(1143,8228076619823022727334),(1145,71939720181063231424790694),(1146,66527702081584),(1149,517972787932479526),(1150,8597218688323234226386),(1152,468430991934283823),(1156,1135033558256771143),(1157,9187577528183787217063),(1159,1135043460975263849),(1160,2028374673607142817089751238328326),(1163,1117021365884239977),(1166,837755302261776400),(1167,1949911),(1168,124806650757288),(1170,1040432681274704047),(1171,247606446115881703097323814922),(1172,9150404784419448447030),(1176,1058467972317143179),(1178,8670811983992216232071),(1184,8781474434036232544391),(1185,1058470170803429546),(1186,122059884806219),(1188,8781492448984833540251),(1189,517946396499173398),(1195,1008905284121591904),(1196,963872585039691799),(1197,117659959230487),(1200,4026982425),(1203,4026990639),(1205,67103352950441142543343768),(1208,1040432681274515591),(1209,6863017558368784269427),(1212,6493974569610130817105),(1213,1058442681200550027),(1216,15772426415),(1220,68726658187306),(1223,792729753094307879),(1226,168799994745461830155495944966730982686754),(1229,8389091375),(1233,481918149437308975),(1238,68727597850683),(1239,101167352037399),(1243,819734305139646518),(1244,1515697),(1246,9335124487215930269869),(1248,136901546549345),(1249,1139547610627350707),(1252,8389484603),(1253,8120664119),(1254,1116992773615460380),(1255,8120967255),(1256,819734303528910902),(1257,8120508433),(1261,53332153016342),(1262,1121523314097250473),(1263,66526292402226),(1264,123154966773782),(1266,8781492448434943303822),(1267,828762946549137542),(1269,3959660558),(1270,47832715681821),(1272,15034212526),(1281,6510272537),(1283,69521425950599285541626006),(1284,8486466146491702640742),(1287,842273747645841542),(1288,9150625516330956480680),(1289,1062978719843737770),(1290,9298212923639857995875),(1294,9298230999063343480966),(1295,2312442299146564760276648040136722),(1299,139104864895004),(1301,7718191139),(1305,1071953480082612263),(1307,8389484573),(1308,9150638968851158327395),(1309,1135009367859871773),(1311,138548129792015),(1312,68727597391927),(1314,136351656902716),(1320,2434141716387387666637115038695458),(1321,15503646780),(1323,6899911046515867697290),(1324,1139513521673158810),(1325,75264635318068610969821394),(1326,9187482952041386860713)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2483903,get4 s2483903 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2483903 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a54089839d01fd 0x1ef4250818501b6 0x18403889e10b62 0x4ac09783e101ea) (w 0x97405c843f005a 0x4a016c3e5016e 0x18b434886550512 0x4ac09783e10082)) (q (w 0xf94016843f016e 0x82c3b940138172 0xbfc242822d0a62 0x782016c4430aaa) (w 0xc1c29e8387066e 0x130c1168461053a 0x974221802d0b0e 0x280c1f2402d887e))) (q (q (w 0x19941688a52814f 0x29e2e1843f014e 0xb207fc3870bd5 0xb605b80b90f7a) (w 0x6163de83e10d29 0x2e4221802d02ee 0xf9405b843f04ba 0x9cc1d5402d8026)) (q (w 0x96c03881bb080e 0x29c1bc83e107ce 0x4bc0c28061076e 0x10fc12e80b90886) (w 0xb400983e5016e 0x29c11b833c814f 0xf9405b8013005a 0x1954144859e805b)))) (q (q (q (w 0x255a053c0b707c2 0xedc1bc83e10a4a 0x10fc12e80b90377 0x19540b083c084b7) (w 0xc341f08019091e 0x4bc0c284a30772 0x6612e80b90aaa 0x128c17288350b31)) (q (w 0x96a12ec4430aaa 0xab405b80130032 0xf94016843f014e 0x2dc25040138172) (w 0xb421f80a70026 0x9ba009c0b907ca 0x27a00cc2f702c2 0xb940ba83410a02))) (q (q (w 0xfa2016c55504ba 0x283a009c43f0026 0xb244b8827b0afe 0x80417a82f30506) (w 0x943dd817b0656 0xb4a04fc0130886 0xeb44b888a90196 0x4bc17b80610506)) (q (w 0x5ec00984430aaa 0x204c2278a10814f 0x27c405380b10762 0xd4417a40b98026) (w 0x96e30f85550e22 0x27c05c870d0f9e 0x65a05cc9f10886 0x204c45482511372))))) (q (q (q (q (w 0x27c422180a70162 0x3141ff40a78026 0x94605383e1032f 0x94412dc25b0ca9) (w 0x27c404f80b9014e 0x5b41ec8584813f 0x6543ab84ba8173 0x27940ca895682db)) (q (w 0x12fc07a85d30cca 0x187c3dc87ad00c2 0x18b43488655018a 0x944f885550f9e) (w 0xf344318443014e 0x5b20cac013013e 0xd241fc816d8aaa 0x12fc4ee80a10cca))) (q (q (w 0x19541868313061e 0x184020862d0d22 0xf841dc83b701ea 0x27c42aa812b025e) (w 0x29c012809f0026 0x940cb81950886 0x27e0ca8443014e 0x2864a582ed0335)) (q (w 0x110c3dd80e309b5 0xa7c20c40a78026 0x92071c01312e6 0x38a053c443014e) (w 0x1b82071c41902de 0xbe426d894100ee 0x155412780e3037e 0x173203bc7a70026)))) (q (q (q (w 0x179a071c6510e6e 0x39420b80db0012 0x1dc21780e3037e 0x2621787a7014e) (w 0x27c400480ad0de9 0x12d2004c443085e 0x110437986b703b6 0x110c04f81050012)) (q (w 0x1de19085d28013 0x110c00486810d2a 0x198c2244009813e 0x31424440a78ce2) (w 0x105c49a83a481b7 0x2b407282f909b6 0x1992056c7a70026 0x10bc4f880ad014e))) (q (q (w 0x273c01040ad8886 0x27c405380e5082e 0x240568025085e 0x1952010c443013e) (w 0x940108665036a 0x27c4f88443015a 0x6dc50940098012 0x1540b0800d0faa)) (q (w 0x93c18880cb0e56 0x1f3c34d86950c5e 0x27c421787a70bde 0x1f3c12d400d8026) (w 0xab4220800d0043 0x26221809f0012 0x3632d87370bb1 0x168c12088bb0849)))))) (q (q (q (q (q (w 0x4c151824f0fa6 0x28401440a7885e 0x1a443328655018a 0x1eec05387cf0c5a) (w 0x1e9c00484ab03ca 0x27c217844313e2 0x2420580e48013 0x2604f842f13e2)) (q (w 0x18aa050c0c30915 0x1a4433286550d9e 0x1840b640a78c5a 0x2b6095812f01ea) (w 0x9ec29e825712e5 0x1a6c0b084930546 0xc4421a88fb08ee 0x38e22186810026))) (q (q (w 0x1a6c0b082a300f5 0x38c188843511f6 0x1a0434b869501da 0x110c04f80130f9e) (w 0x1f3c05340e38012 0x372053c0e30aaa 0x31430f80ad00c2 0xf34056c0130aaa)) (q (w 0xc4434d80dd8f62 0x110c01289f1086a 0x1a540048697014e 0x38c3e78655013e) (w 0xd61b680348013 0xffa004c43f0011 0xdc43aa409f8e1a 0x1e2218555000e)))) (q (q (q (w 0x5ec14d820b04f5 0x1652053c0090026 0x2417482310246 0x662aa801881c7) (w 0x10ec1fe83f90c89 0x1a5a072c0090026 0x1c22091c69d1392 0x9540a781c50472)) (q (w 0x85402788ef0326 0x15540bd8a111242 0x2484003404f8012 0x27c0ab851c800f) (w 0x23ca0b6c4430f76 0x5cc10b81710556 0x24221855502a6 0x4c4332417193e2))) (q (q (w 0x2742098c7cf0c1e 0xf541f041738e1a 0x31430f81db02f7 0x167a0b9c7bb02e6) (w 0x1f3c32a80c50e22 0x110c3dd89f1014e 0x20942ce85c2814f 0x1994053805901c6)) (q (w 0x16609880090f9e 0x1554172840b02e9 0x229c2ef40a78012 0x170c071c6f30ce2) (w 0x27c40278105085a 0x16405384430f76 0x76c30f41938262 0x55c1b041958cbe))))) (q (q (q (q (w 0x64c21685c3013e 0x16405384430f76 0x2842b041578262 0x83c3d681ab01f6) (w 0x170c3ff885b0f32 0x70c21685d308aa 0x71c3dd89f1009e 0x1a443168697000e)) (q (w 0x29c221869b0cca 0x96c0ab813100b2 0x13e22187bb02ae 0x25e2050c1050895) (w 0x4cc1f5844b0076 0x27c4050805b042a 0x16400381310026 0x1c0918664800f))) (q (q (w 0x164027802d01ca 0x1992003c1310012 0x10b42e180e30ffe 0xa7c49281050402) (w 0x4c4f884430f76 0x5cc12d402d82e2 0x4c422187bb005a 0x16ea016c00702e2)) (q (w 0x148c18683cd0f62 0xa9c25189dd10c6 0x1c0b8802d02ee 0x1eec00989f10012) (w 0x102415a40078886 0xb6004820b0462 0x109416e841302f9 0xee00485551242)))) (q (q (q (w 0x27c42aa802d137a 0x25ec0a381f8805b 0x13e4f88555042e 0x16637987ad0bbd) (w 0x32c027842d0201 0xb402a818302de 0x25ea016c01313e2 0x4c4f8824f0fca)) (q (w 0x8e43f187d2809f 0x159c1eb80750746 0x404219804f0076 0x24016801313e2) (w 0xecc0ed835c809f 0x41402c844d0de6 0xb422187bb0b12 0xd1402b897a80b3))) (q (q (w 0xa6c12786e5020e 0x15e00989f10aaa 0x8e406581030149 0xf5c24883a3071e) (w 0x4cc02b803b042a 0x4c4f8804f00b2 0x702027c009005a 0x60c0658a1d1116)) (q (w 0xb4027815300aa 0xb600989f10aaa 0x5b2027c0c50131 0x27b432a4057805a) (w 0x1eec02b86650c1e 0x15e216802d0886 0x5ec02cc63903c5 0x110c3dd800900b7))))))) (q (q (q (q (q (q (w 0x110c3dd8009009e 0x2960168099800e 0x168415d816909c5 0xf441c080ef04de) (w 0x8ec1dd82210402 0x13c188826d05de 0x1a6c32a871105a2 0x29431686650d2a)) (q (w 0x2401680570b86 0x1c22187bb13e2 0x17642e28092805b 0x110c3dd80090f5a) (w 0x129c29e4057800e 0x554261822d080a 0x29600982a30012 0xf5c0a782390fa5))) (q (q (w 0x29e00986e50012 0x29c01d821714b9 0x4c15189f1014a 0x46c1d087a68077) (w 0x1c4c13f8239028a 0x27c415186e50012 0x2c402b40a58026 0xb4003803b014a)) (q (w 0x15e00f81848077 0x13c003802d0026 0x2422187bb0076 0x1a540278092805b) (w 0x2401d802d0c5a 0xb600384430f76 0xee0c283d500b1 0x12440a78a330e55)))) (q (q (q (w 0x81c2e98133042a 0x2c402a812712ae 0x143c18880930c1e 0x18b433286950d36) (w 0x4c4f885550f9e 0x117c2d384430f76 0x1560048007005a 0x110c3dd825b0132)) (q (w 0x1c1425d405580aa 0x1554039800b0e92 0x272429b85c28017 0x19ac35987a9079a) (w 0xa8c0048007005a 0x11ea02cc01300aa 0x2c413f81611382 0x1fc02c83110126))) (q (q (w 0x4c15184430f76 0x16602a80070012 0x1a54317800b00ed 0x14c42d386e500b2) (w 0x4c4f880090546 0xb422f84430f76 0x1122005c055000e 0x2c0048013003e)) (q (w 0x24a016c055000e 0x18b434a86550d9e 0x24005802d00ab 0x1e00384430f76) (w 0x51c22384150bb9 0x762005c0090296 0x193400580cb0216 0x27c40048237065a))))) (q (q (q (q (w 0xda4528400b8026 0x641798287050a 0xf541e0863903d2 0xf844ed806f0e1a) (w 0x27c40048555025e 0x2c2218025055a 0x31404f4019800e 0x110c01284750032)) (q (w 0x190a00cc0070016 0x6412d402d8afa 0x110c003800b004a 0x9405689f08033) (w 0x173c02cc4430016 0x2c012860d00e7 0x1de00c80070886 0x1d44a483890df5))) (q (q (w 0x6cc44e89e5042a 0x1d64f880090aaa 0x4c2fb886310f1 0xf841e680998012) (w 0x110c005802500ea 0x2c012807700e6 0x1ce00c80070886 0xd8c226835b007d)) (q (w 0x188432b85cb06d6 0x182c04c4077818a 0x1cc062807700ea 0x1c221800b004a) (w 0x27740dd40738032 0x37425083cd061a 0x1cc32a86cf00b2 0x944f880090032)))) (q (q (q (w 0x6622180070016 0x2c22180210049 0x7c1ff4021800e 0x2c00c80090026) (w 0x15a00fc021000e 0x24009801f018a 0x2c2218019004a 0x6402a8021000e)) (q (w 0x1c00580250012 0x7ba003c43f0886 0x1c46340098412 0x4e00387c88017) (w 0x2244e982cd0021 0x16c2008c48b07b2 0x11a427640198016 0xf642c5401f88ce))) (q (q (w 0x155a02ac1af0043 0x8440164057800e 0x2ca02cc2cd0596 0x834108806b00de) (w 0x80a014c029025e 0xbc4061855d0522 0x1c4464879d0566 0x1d63e7866480e7)) (q (w 0x1de03882090565 0x22631686910ba1 0x236202cc0591395 0x22cc2de4099800e) (w 0x16c2052c0f9059e 0x11bc3dd40a78132 0x32e09e81ea815b 0x1dc33386250ba1)))))) (q (q (q (q (q (w 0x184203bc0990b62 0xb3c41b40dd9396 0x39607c831881c7 0x18ba077c98f0b61) (w 0x1342080c25302b6 0x23d416685ad06ca 0x7a413c848b09e2 0x4b405880c300d6)) (q (w 0x1cac0b080e50256 0x4043dd83111062 0x151421784df0f4e 0x1a5424a862d0956) (w 0x10b420041038cca 0x1f404485b10206 0x162081c0770f9e 0x88c3a8828b0ade))) (q (q (w 0x16634f86310cb6 0x13c4258820107c5 0x2241ab83590b62 0x4b40b0808980c2) (w 0x39425b86030d9a 0x1a5c332869b0d2a 0x1dc08187cf01da 0x4162ae85608207)) (q (w 0x199434d89ad0d39 0x12ba081c1030f9e 0x1af2083c1a50996 0x1141ec411b8eba) (w 0x4ac09684b1002a 0x146411382b1055e 0xb342b4814d0b72 0x108436240458596)))) (q (q (q (w 0x108408141278206 0x38c10c89ea8263 0x5411380548267 0x4fc0f381c90086) (w 0x38c3cd89eb0c66 0x51e211843280ab 0x18042f0847100b9 0xbcc14b821300aa)) (q (w 0x40c255814705e2 0x1c0988673024e 0x15743ce816a80ab 0xa542ba85610b06) (w 0x7431e86af0516 0x51e33982cd0596 0x52e25684c909d5 0x1f441cc8323075d))) (q (q (w 0x51c17a831d0eda 0x18f435786730596 0x1afc22b84b70c06 0x83448841478d72) (w 0x272c4658291052a 0x52c0a382f105e6 0x115c30184b7003a 0x18f448780550d7e)) (q (w 0x1dc09886b90d5e 0xfc43dd4055824e 0x266c4c085b0824f 0x19c4168811b0ce2) (w 0x1cac3a087428237 0x75c1e2830d06f2 0x5341c987bb01a6 0xddc14a84cd099e))))) (q (q (q (q (w 0x169442d82830152 0x1b5c24a83cd0a66 0x143433386250cd6 0x40c08d89ad000e) (w 0xe202ac05500ee 0x4ac15c808d043e 0x1f3c21086648073 0x108418c41038ce6)) (q (w 0x4c6062849a8237 0x19520a3c9cd0c0e 0x46a098c7110262 0x52e08187cf01f2) (w 0x54e1de81290125 0x18743e784230d39 0x40e08180f90296 0x2b605880c50159))) (q (q (w 0x237413f820b0331 0x52e06b84df02f2 0x62008c0630021 0xa0c3a940638f3a) (w 0x7ec29a8a07079a 0x1da41824155800e 0x4ac058815783f6 0xcec3ef4169800e)) (q (w 0xfd434d83cf007e 0x76c2ff806b012a 0x1aac31c86b70d7a 0x13410884f082db) (w 0x1cac1e8858302d6 0xc4412683f50952 0x1a54366862d00d6 0x1084131869100e2)))) (q (q (q (w 0x18c22f816d0f9e 0x2f405b812d002a 0x13609581690f76 0x273c30080e90d39) (w 0x28fc0aa87bb016e 0x4ac09680b10d72 0x15403b804d0d8a 0x18ec29a404d8206)) (q (w 0x194405480c50f76 0x15403b86710cd6 0x294513406b8162 0x1c0ab41558cbe) (w 0x195404a85ca82af 0x195c31089cf0022 0x1eec4ad87b9017a 0x154035815502ae))) (q (q (w 0x4ac09680150162 0xfaa008c103009a 0x18743dd81fb0ed2 0x19cc33080a5018a) (w 0x13409580b10022 0x46003810300aa 0xbc2026c5ab0295 0x1852035c65f1166)) (q (w 0x34c33283770846 0x157a081c46f0f9e 0x22c061848b0046 0x54e0a980930092) (w 0x151407a81030f76 0x189433380550022 0x117a081c0770cd6 0x1c427985b10296)))))))) (q (q (q (q (q (q (q (w 0x7ec3b483cb063e 0x17320aac00700c2 0x23d43fd807901d2 0x1f3c33284c7092a) (w 0x5544ac80630cda 0x40c095812d0162 0x19c402a80110a8a 0xcfa031c0770cd6)) (q (w 0x12d41af834b0092 0x109c1a2861280f3 0x17e2081c61b0b2e 0x35c08187cf0fb6) (w 0x121c237840d01a6 0x1e206bc0f503f6 0xec18881290186 0x12ac34d86b70c72))) (q (q (w 0x11f401f407981f6 0xec1b187b50252 0x1a6c35b86390d56 0x117c22d845d06f2) (w 0x35c3dd80fd00f2 0x108c2a282d101f2 0x1a5201fc0f90c36 0xee03f80930076)) (q (w 0x7240a687cf0d21 0xf642c782290fb2 0x1fc01d80c30002 0xa443ff818d04c6) (w 0x3ec07e82d105e2 0x3e406b803f0f76 0x1522000c2d10a8a 0x1cca01dc46b08d2)))) (q (q (q (w 0x1e603f80930846 0x82c2b081c70849 0x9fc13e855d02de 0x16c403c80b10186) (w 0x1ffc0c6807f00e6 0xec17882910506 0x1eec01f800105a2 0x151403b80f901ae)) (q (w 0x4403182d100aa 0x1da41f5810e8003 0x4ac058846f0ec2 0x281a01fc00703f6) (w 0xec2c64073800e 0x63405e82430392 0xbc409582b90576 0x401f87bb0ffe))) (q (q (w 0x1dc131806305a2 0x1592000c01100aa 0x444136812f0122 0x19443128545087a) (w 0x10cc4e5403f8162 0x1e1c154803f0846 0x151403b81fb08de 0x194433880550022)) (q (w 0x1c07a80010152 0x2440b28118807f 0x314178826d05b2 0x154008803f0f76) (w 0x19ac33886250cce 0x4054865100ee 0x1812031c12b007f 0x14d42f683cd07e2))))) (q (q (q (q (w 0x15403180b1016a 0x1eea031c0010ca2 0xfe01f80630f72 0x165a031c0010ca2) (w 0x120423780d1019a 0x22cc22f89cd01ea 0x14c04d80a51482 0x24a03cc2d105e2)) (q (w 0x1adc32f8091818a 0xe6c03c87bb0c72 0x403182d105e2 0x2a602a80770022) (w 0x2a421189cf0261 0x1e43dd80f9028e 0x18c16882f10736 0x1dc02a80110002))) (q (q (w 0xa440468a1e80f3 0x22cc15c82bb0256 0x63401d807900d6 0x18c16887ff05e2) (w 0x602a80110002 0x9fc105816f0849 0x1da4184401184fa 0x19ca02ac00703f6)) (q (w 0x18e2e685ed012a 0x1ae143821105e9 0x25a03cc06f0a51 0xe1c1b9409581aa) (w 0x5fc034881d03c2 0xd1428080f1143a 0x169c29881750682 0x1a626e82e5062e)))) (q (q (q (w 0x213204bc2a10b45 0xde427d821b0562 0x4bc09680b10ec2 0xd5452d40a9800e) (w 0x2d600381fb07ce 0x1c410480130de1 0x199400388d90b62 0xb3c08d40718f9e)) (q (w 0x1f3c33280e50dbe 0x142c48581f6817b 0x15241008283033e 0xb443ff86fd0be2) (w 0x18405e869d104a 0x1e9c34b80ed0152 0x17442d8810102b6 0x199421786910c5a))) (q (q (w 0x43e780710d2a 0x11dc24c80448153 0x39434b80ed0dbe 0xc4429685450016) (w 0x1a5434885d10b62 0x1d7434b40bd8c5a 0x2f434e82d10016 0x2a43dd85d10b62)) (q (w 0x18b4332800100e2 0x16c2005c7cf0d22 0x1a434b809907ba 0xd0c44540698cca) (w 0x120418d81c1087a 0x13602684df0c5e 0x117c412855b0a35 0xb441818095009a)))))) (q (q (q (q (q (w 0x1dc433280b50d3a 0x199405a869d05a2 0xf5c091404d80d2 0x440bc83df028a) (w 0x174c15185f504fe 0x2dc2d883210be6 0xc4404985d10162 0x1a434a804d0f76)) (q (w 0x199431686910016 0x1afa005c0010f9e 0x1ae2008c6a30872 0xde43f9404d8fb2) (w 0x1a600384b3051a 0x22d423c8493064d 0x1c609e81430c62 0x50c31a89890c79))) (q (q (w 0x4f405c4095827e 0x252c07d82710316 0xe5c1bf40998446 0x2322054c4fb09ee) (w 0x2b63ce80f5015a 0x13e41bf83950891 0x6840c6814d0496 0x59c3a586a1116a)) (q (w 0x1684054846508b2 0x7c427183d90b52 0x3f411180c10252 0x12ac0c080c501f6) (w 0x90c11540a98b62 0x59c036827104de 0x2de095812f0082 0x2c402780550f75)))) (q (q (q (w 0x4ac3d6891c809f 0x454062812680ab 0x2f60038a5a8173 0x306284823d0465) (w 0x13ec1bc89450961 0x1c1e440c3800e 0x3460038452819b 0xf1206ac0070835)) (q (w 0x1c3c340d7800e 0x3c600387a281cb 0x1d8207dc0070ebd 0x1c47e4101800e) (w 0x43e00383468207 0xfca08cc0071261 0x1c2364127800e 0x4c6003896a8253))) (q (q (w 0x178a0a2c00704bd 0x1c4484147800e 0x5560038264829b 0xe420abc00705c1) (w 0x1c2464165800e 0x1e003850482d3 0x16c20b5c2770611 0x6fc2d8416d9286)) (q (w 0x5c60bc85b082df 0x16c20b9c1bd0b61 0x7cc2d8417583ea 0x5e623185b082ef) (w 0x16c20bdc4ff0b61 0x144c2d8417f8c9a 0x60e46e85b08303 0x16c20c2c86b0b61))))) (q (q (q (q (w 0x125c2d8418b8f4e 0x65e52b85b08327 0x16c20ccc4c10b61 0xcb42d8415782ae) (w 0x6862e485b08337 0x16c20d2c2450b61 0x21942d8402b8056 0x6be28385b08357)) (q (w 0x2a20d9c54b0b61 0x25c2d840a983ca 0x56e0ad85b0812f 0x40a0a5c14b0b61) (w 0x6d62a1853f0f66 0x2fc09f80c70ab1 0x2fe0b386e304e2 0x1a8437180430a5d))) (q (q (w 0x2652063c6250cd6 0x88c16680bf0c62 0x1ac3748247018e 0x13a205fc2091196) (w 0x13da0dbc6e90506 0x15da0ddc46b08ca 0x134406385af00e2 0x13b423481d5069a)) (q (w 0x98c193849309e2 0x1c612382090a8a 0x2fc23389010d3d 0x1ac3748071004a) (w 0x151429682631196 0xb24269852080e3 0x1c405a88cb036e 0x1c600080190956)))) (q (q (q (w 0x72c0d8808d0041 0x9bc0218015027e 0x1a8437188b504d6 0x58c4ca402182ce) (w 0x88c16688b50596 0x259c010866b0c62 0x4f408240218412 0x187c06d87b9002e)) (q (w 0x22dc0328062820b 0x6d2031c6250cce 0xa0c012806587de 0x12ac13186e9017e) (w 0x40dd85450a5a 0x1c42a280630446 0xa1406340638032 0x1ba410488cb00d6))) (q (q (w 0x204429b40c78cce 0x6403182590616 0x1502031c00100e2 0xde423d84f90926) (w 0x2c406680d7061a 0x1f3c34e407184e2 0x12ac0dd843902c7 0x6c603a822300c6)) (q (w 0x18c1d480a90f39 0x2a625581b1018e 0x1c601283f700e1 0x1ae405f860102ce) (w 0x1ba44cd88b70506 0x88c0dd852d04c6 0x4de09b81688363 0xfbc0ff833305f5))))))) (q (q (q (q (q (q (w 0x84c09c85cc82d3 0x10cc4b082f30bda 0x122c0114135826a 0x1ee402085e901ee) (w 0x4d40b480250c3e 0x199c335867300f2 0x2a403182630c4a 0x108c30e40238002)) (q (w 0x88c0dd8439014a 0x2a403184ab0046 0x31c03181b08047 0x8e25580010046) (w 0x504168803b0051 0x63414282b704ce 0xb4401d86fd0ffe 0x18c25581630077))) (q (q (w 0x1e601180ad00ea 0x4d4049816b0049 0x8c1318063009e 0x2a603c866b0c4a) (w 0xec31e86af0051 0x18c2558263009e 0xee05480790046 0x31405c85350049)) (q (w 0x13e46482630162 0x8e01180790076 0xee300828906a5 0xb2009c0130045) (w 0xb341658189027a 0x6ec17882f5116a 0xe3c0be40238446 0x115c0838518805b)))) (q (q (q (w 0x26414285b30166 0x1ee43d5855d01fa 0x88c0dd80c50c3e 0x1f3c052811a80c7) (w 0x1f3c091407980ea 0x1d603a80790026 0x1ada03cc7cf0d2d 0x108403a405980b2)) (q (w 0x2a616b89268133 0xbcc142820d1079 0x1e5c02580a905e2 0x1ac04c86730be2) (w 0x199c33585630cda 0x414012404b8026 0xf4c0838511004e 0x13dc0dd82630076))) (q (q (w 0x1940e740278446 0x8c02c82830052 0x6ec131814308ae 0x5c03140238446) (w 0x2f4012861f01b6 0x25403580270806 0x142c27d837904c6 0x88c008802309ee)) (q (w 0x1d400980010a5a 0x16d2008c0990096 0xe9c0d18579044a 0xa1400481eb0396) (w 0x59c24a84991196 0x158c277866d0dd2 0x98c31286670cd6 0x1c200bc0110026))))) (q (q (q (q (w 0x17ec05f81670506 0x6ec13186b30042 0x4c00880170446 0x15bc45b86bd0a5a) (w 0x22d2010c0130022 0x268c0b3859105da 0x10b439340238446 0x88c01089a30046)) (q (w 0x5e2a28011002e 0x1d3c3cb83590011 0x158c336867302ce 0x5c00880130cd6) (w 0x98c0d885c08013 0x2400b80110026 0x69c011804c8043 0x5c00480210446))) (q (q (w 0x10cc3ae40098022 0x7fc2e683750862 0x19cc263813509ce 0x4600080130cda) (w 0x32a004c0770011 0xb640ce4017827e 0x14244e180c08043 0x8e004801304c6)) (q (w 0x4011817900ad 0x11241cc85168047 0xb5c32385b91012 0x1994000852d0eba) (w 0x26a013c6670c4a 0x4c22f800904c6 0xa404880248053 0x2431282630cd6)))) (q (q (q (w 0x1ee402480a88053 0x57c0128797095e 0x131c01484750022 0x191c2d48263004e) (w 0x199c33680090eba 0x19cc009806b0c4a 0x10a404240118046 0x1ba432482830bda)) (q (w 0x44004803f0412 0x1b405d8558804f 0x59c05b8285050e 0x19ac37488cb0036) (w 0x6e10486670c4a 0x1ba446582850041 0x6c23a856f0412 0x440138673098e))) (q (q (w 0x4c33686250012 0x18744e486168023 0x4405284230037 0x46009802300ea) (w 0x1d40088009009d 0x462a380388013 0x72410882430265 0x38c17982b905e2)) (q (w 0x1952009c0f9059e 0x2e00580090f9e 0x140c0a583c30305 0x7ec039810101f6) (w 0xb3c22b80108043 0x181c00980f90b7a 0x188432b84230cb6 0x10da008c0090ca2)))))) (q (q (q (q (q (w 0x5341c180238842 0x28ea013c3ef04d2 0x19b418086090842 0x189c3d6818b0b9a) (w 0x2c41f781df085e 0x4404b815b004e 0x185a014c00b0002 0x1872009c6a30026)) (q (w 0xc04210839f0f36 0x108c02a403987de 0x9c05880290072 0x40058011012e) (w 0x10cc0e98672804f 0x1bc088848b0842 0x4ac09785e90082 0x173441880e912b2))) (q (q (w 0x189433380350622 0x108421940298f76 0xe613f828305e2 0xa0c17886fd0089) (w 0x2c43de83cd0a86 0x119c24984990072 0xc4447d847702c2 0x4dc009845700fe)) (q (w 0x4e00880190a5a 0x9fc141842d0ba9 0xc842ed88fb02c2 0x10c4011403b8622) (w 0xec05887bd079a 0x115c23b84930016 0x8e18883210bb6 0x8c01c80b100a9)))) (q (q (q (w 0xc842ed88fb02c2 0x1eec01480130622 0x40088019004e 0x3a450440118016) (w 0xc940c84013826e 0x19c1b688c3031e 0x18c400985d90426 0x14b400580110cd6)) (q (w 0x256a008c001004e 0x24c25e801381d2 0x14c30387bb01f2 0x2432886210846) (w 0x40c13a84828013 0x840fd841f0102 0x8602b817907de 0x8e3dd89590125))) (q (q (w 0x1084219811f0035 0x3a403f80230037 0x2c3dd8009026e 0x189401a85cc8047) (w 0x9c211801a804f 0x1eec00580090046 0x2400080190042 0x1ae2000c00b0022)) (q (w 0x2633589c90842 0x1aca008c17104f5 0x2c00080190012 0x82400f85d08003) (w 0x29c0008009802e 0x5c413f40018012 0xab40004009819e 0x420885e68017))))) (q (q (q (q (w 0x5c2a88888802f 0x4744e540178002 0x1f3c32a869b078e 0x424f80190037) (w 0x410e801a803f 0x1b1200dc019003e 0x2302010c6b70be2 0x1af435f89170352)) (q (w 0x20942fe40238cba 0x8c3e780278d2a 0xb6c0b14029833e 0xb24162810900ba) (w 0x4011802901ba 0x6e00c801b00fa 0xb1c0bd80ab021d 0x1ae2014c00110ee))) (q (q (w 0x9c34b403588ae 0xe616f8000804f 0x201dc16f0001 0x434000403f8712) (w 0x11608580008083 0x2024c1090001 0xb04000404b857e 0x13e1628000809b)) (q (w 0x202ac2c30001 0x8dc0004059858e 0x19624f800080c7 0x2033c1730001) (w 0xaf4000406b846a 0x1be171800080db 0x2038c4470001 0x1394000403d807a)))) (q (q (q (w 0x1d627e800080e7 0x6b203bc17b0001 0x154c000407d8016 0x216173800080ff) (w 0x2049c42b0001 0x147c00040958232 0x2660058564812f 0x204dc5b70001)) (q (w 0x64c00040a5830a 0x2ae2df80008153 0x2056c5dd0001 0x15ec00040b3832e) (w 0x2e60aa8000816f 0x205ec4d70001 0xc5400040bf82ae 0x31e0cd80008183))) (q (q (w 0x2065c00b05a9 0x3c000407b80f6 0x33e0dc8000801f 0x206dc5e70001) (w 0x68400040e383da 0x3e60d2800081ef 0x207dc3850001 0x6ac000402b8056)) (q (w 0x4060d7800081fb 0x2081ca0f0001 0x44c000410585fa 0x4262b88000820f) (w 0x54a000ca590001 0x6403c400b8016 0x153c197877a80f3 0x42e02a8429060a))))))))) (q (q (q (q (q (q (q (w 0x2c4214840f0251 0x8fc08580f50256 0x43a084c07f0212 0xc4407a83bb06f2) (w 0x42401287b9018a 0x131419c807f08e6 0x1a5407685fd0962 0x6c00c87cf0caa)) (q (w 0x1e40338065033e 0x1e43e7802680f3 0x172a013c19f0032 0x15cc27d40798b8e) (w 0x1fe05d808d011e 0x941fb814500d1 0x3b431783bf0f72 0x10407a87cf0caa))) (q (q (w 0x6c0138029008a 0x146c012401b8032 0xf1c307850b0196 0xb2013c6550e22) (w 0x164a016c0fd007e 0x9a034c0810096 0x9404f80c500b6 0x1a7400587b8804f)) (q (w 0x2e34a86910c5a 0x1a4012809f0f9e 0x6c00f845f00ce 0x1b426c401f8032) (w 0x195202dc3e70a12 0x1a401287cf0016 0x117c032805b00ce 0x2e00d8019003e)))) (q (q (q (w 0x2d428587cf078d 0x200fc45f0a36 0xed41e680e1081e 0x9c03a823306f2) (w 0x6422f801f004a 0x7e00580850036 0x14aa013c06101dd 0x16e270851b08b6)) (q (w 0x1274212833101e5 0xcbc0f0806f0242 0xc06c8125087a 0x13c2c9846f01ca) (w 0x1ea41df406983f6 0xfc28a8329079a 0x3fc03480f50082 0xe3404084e100b6))) (q (q (w 0x6c00c845f00a6 0x9c2029c01f0016 0x9e062861f004e 0x1972034c2c90fc9) (w 0x1a401386610eba 0x13c02c82c90436 0x19840e8860680d3 0x1243dc86210cae)) (q (w 0x1a6012806901ea 0x195434a862d0121 0x7c029802500d2 0x2e00d80190016) (w 0x7f200dc7e90501 0x18ea00fc8d10e52 0x2c406480cd052e 0x4b4097808b008e))))) (q (q (q (q (w 0x74340830d0112 0x180c21a84b702c2 0x18b434b86cd01da 0x98c3e7869b0d2a) (w 0x1ed40bf83da803b 0x1f3c34a862f0d02 0x1c4063808106f2 0x117c00e80630b4e)) (q (w 0x1ea00ec0190016 0x1cba023c2a106de 0x11cc14e822f04c2 0x41407e8045014a) (w 0x2c00e804700ca 0x1a63f189e680a7 0x41c0b881b30141 0x31c02282c900d2))) (q (q (w 0x74029804d00b2 0x153403d40698016 0x416482f10506 0x1c60238093009e) (w 0x2cc0b88283003d 0x1c407a80410206 0x74034800f00a6 0x5c40d940698016)) (q (w 0x18bc2e9810700e3 0x31c07a80450f32 0x3ec34e407b80b2 0x1c42e940018002) (w 0x3d402087990206 0x3b403d80930002 0x11c00c80690d2e 0x6005801d00a6)))) (q (q (q (w 0x7740b880e303f9 0x14c406382eb029e 0x18c03985a7012e 0x11c02980bd0002) (w 0x2c00c845f003a 0x198449484f48003 0x28e435b400b8ae6 0x143450a86b8803b)) (q (w 0x17c4330401d803a 0x207c0c040538cb6 0x31403c406380da 0x41407e4069825e) (w 0x1bc239406d80ca 0x43a01cc0bd0072 0x1be01d80fd0716 0x2c01189cb0041))) (q (q (w 0x28c02a82c90842 0xec07e810f06f2 0x2e0008077033e 0x2e00580190051) (w 0x86c06187430069 0x8406e82c900aa 0x43c1bc84210046 0x1406d819f0076)) (q (w 0x2e00080770016 0x117422f809501ed 0x7ec210852701e2 0xb2010c001083a) (w 0x108c0cc402380ce 0x117c01180590842 0x400581010032 0x1840c38068805b)))))) (q (q (q (q (q (w 0xb240108025005a 0x16401e81490202 0x2c00c845f0046 0x187c4db8450805b) (w 0x277c04e4035825e 0x940ca8025006a 0xd41ba8082806b 0x107c25c805f006e)) (q (w 0x86c001841d0846 0x5d40bb80a900aa 0x194210805700c6 0xb40108001083a) (w 0x3a4522402d8016 0x13c10d82c9006a 0x2c010802d00b2 0x14c32e400b8002))) (q (q (w 0x176c2f885d8805b 0x3ac0784035947e 0xd40178139015e 0x1e64058811507e2) (w 0x1ee4012812d0256 0x3f4017c421005a 0x3d40008049008a 0xde01d800b033e)) (q (w 0x76a01ec4210001 0x45407482c91396 0x184432e4053825a 0x14e16480530cbe) (w 0x1f40e581cd022d 0x2dc0a8802f0086 0x4ac03f801500a6 0x10407a8001025a)))) (q (q (q (w 0x17401b8019008a 0x560058049007a 0x4aa017c42100b5 0x3d4009c4bd0026) (w 0x4c0124037804a 0x117c01780368027 0x400580150032 0x7ec09387ae8017)) (q (w 0xbe1f78514802b 0x5b4060801701f1 0x51403740178076 0x941a7800c806f) (w 0x108425c802d006e 0x1dc087837901d2 0x10bc00b8029033e 0xed4012400d8002))) (q (q (w 0x81201bc3cd07de 0xee48f806f02ee 0xc4404c8a370d65 0x51c1dd80871212) (w 0xd41ba803b004a 0x4ac09787ad00c2 0x12e4515800d022a 0x67c210802d083a)) (q (w 0xa4032842300be 0x1dc0878379083e 0x36000842f002e 0xfbc058840f01ad) (w 0x407a80130256 0x4c2006c00d0016 0x541b3800701ce 0x107c0fd846f0102))))) (q (q (q (q (w 0x664080400787de 0x43c001806700a2 0xcd429d83ed01aa 0x11fc21184b90156) (w 0x108402b817900ea 0x11cc02f80308007 0x194033802302ee 0xcc0ae401582f2)) (q (w 0x13c0cc82eb111e 0xfa00ac0ab002a 0x2ac00a81870bae 0xa942528472802b) (w 0x9c03c401780ca 0x13c44782c90436 0x2ac00a813b002e 0x344211841f0972))) (q (q (w 0x9421080750006 0x3402b8179000e 0xda001c0010016 0xc18580e506f2) (w 0x4a001c0010016 0x103c0be803f005e 0x10402b817901ea 0x4005800d0006)) (q (w 0x1e139854c8007 0x86c27d801d09f1 0x1084087818306f2 0x84000806700de) (w 0xe440d400b8006 0x9fc18f836f0662 0x2406983f10492 0xbc414182970bf2)))) (q (q (q (w 0x2c015804f0592 0xc00084450552 0x17841fd85da8013 0x2e06f80e90532) (w 0x2e43e080cf0501 0x19400180fd0206 0x3600c8067021e 0x3400281470135)) (q (w 0x117c0018067007a 0x17ea002c0190012 0x84c005860107f6 0xa5414b8291041a) (w 0xb2421082f105e6 0x14056802b009e 0xc00c82630002 0xa7405f827c800b))) (q (q (w 0x19403684730126 0x10da004c003008e 0x2e1f782a9029a 0x51c028800703f9) (w 0x10840ee800b02ca 0x164035800f0126 0x240568047009e 0x640018001000a)) (q (w 0x3f40b8801a8003 0x402580f5008a 0x444f340058006 0x13416482f10506) (w 0x1040228003000a 0x26bc09540078002 0x260b8801f0506 0x3d400480410205))))))) (q (w 0xc0038001000a 0xe0ac8001814e 0x1888d0001 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h31 h32 h39 h55 h56 h59 h61 h64 h79 h95 h96 h97 h103 h109 h110 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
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
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2483903 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1182,Z2267,Z3939⟩,⟨Z401,(R (R Z1393 u95 95) u123 123),Z2623,Z4115⟩,⟨Z650,(R u98 Z1735 98),Z2958,Z650⟩,⟨Z964,(R Z2089 u45 45),Z3498,Z964⟩⟩,⟨⟨(R u65 Z125 65),Z1247,(R u110 (R u109 Z2358 109) 110),Z3983⟩,⟨(R u65 Z450 65),Z1429,Z2681,Z4142⟩,⟨(R u110 Z713 110),Z1799,Z2997,(R u110 Z713 110)⟩,⟨Z1025,(R u110 (R u98 Z2148 98) 110),Z3706,Z1025⟩⟩,⟨⟨(R u1 Z205 1),Z1286,(R u127 Z2414 127),Z4017⟩,⟨(R u15 Z529 15),(R (R Z1495 u95 95) u125 125),(R Z2751 u125 125),Z4165⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z1886 109),(R Z3121 u123 123),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1065,Z2214,Z3895,Z1065⟩⟩,⟨⟨Z300,(R u82 Z1332 82),(R Z2538 u97 97),Z4049⟩,⟨(R (R Z587 u16 16) u140 140),Z1533,(R u127 Z2850 127),(R (R Z587 u16 16) u140 140)⟩,⟨Z917,Z2011,Z3323,Z917⟩,⟨(R u82 Z1119 82),Z2239,Z3917,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u56 (R u32 Z1191 32) 56),(R u110 (R u109 Z2303 109) 110),Z3945⟩,⟨(R u1 Z411 1),(R u32 Z1400 32),(R Z2641 u123 123),Z4119⟩,⟨(R u109 Z654 109),(R u98 Z1740 98),(R (R Z2964 u123 123) u125 125),(R u109 Z654 109)⟩,⟨(R u18 Z971 18),(R u109 Z2102 109),Z3521,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1259,(R u110 (R u109 Z2363 109) 110),Z3995⟩,⟨Z486,(R Z1441 u96 96),(R Z2699 u120 120),Z4148⟩,⟨(R u15 Z735 15),(R u34 Z1811 34),Z3016,(R u15 Z735 15)⟩,⟨Z1039,(R u98 Z2157 98),Z3774,Z1039⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1302 18),(R (R (R (R (R Z2458 u16 16) u46 46) u47 47) u64 64) u176 176),Z4028⟩,⟨Z536,Z1500,(R u56 Z2756 56),Z536⟩,⟨(R u82 (R u65 Z864 65) 82),Z1905,(R (R (R Z3199 u61 61) u64 64) u190 190),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1077 18),(R Z2221 u123 123),Z3900,(R u18 Z1077 18)⟩⟩,⟨⟨(R u15 Z314 15),Z1349,(R u34 (R u18 Z2560 18) 34),Z4058⟩,⟨Z612,Z1545,(R u56 Z2878 56),Z612⟩,⟨Z937,(R u56 (R u39 Z2019 39) 56),Z3328,Z937⟩,⟨Z1135,Z2252,Z3922,Z1135⟩⟩⟩,⟨⟨⟨Z88,(R u56 (R u32 Z1200 32) 56),(R u110 (R u109 Z2311 109) 110),Z3953⟩,⟨(R u1 Z423 1),(R u32 Z1407 32),(R Z2646 u123 123),Z4133⟩,⟨Z671,(R u39 Z1763 39),Z2972,Z671⟩,⟨(R u18 Z985 18),(R Z2114 u97 97),Z3560,(R u18 Z985 18)⟩⟩,⟨⟨Z173,Z1265,(R u110 Z2368 110),Z4005⟩,⟨Z512,Z1453,(R (R (R Z2726 u55 55) u61 61) u181 181),Z4152⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u98 Z1829 98),(R (R (R Z3092 u59 59) u64 64) u188 188),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1048,Z2174,Z3823,Z1048⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),(R u110 Z2463 110),Z4034⟩,⟨Z547,(R u32 Z1504 32),Z2778,Z547⟩,⟨(R u82 Z903 82),(R u110 (R u98 Z1936 98) 110),(R u110 Z3223 110),(R u82 Z903 82)⟩,⟨(R u18 Z1088 18),Z2226,Z3907,(R u18 Z1088 18)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R (R Z1367 u31 31) u59 59) u155 155),(R u98 (R u82 Z2586 82) 98),Z4063⟩,⟨Z616,(R (R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z616⟩,⟨Z949,(R u56 Z2028 56),Z3445,Z949⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2256,Z3929,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1234 u96 96) u120 120),(R u109 Z2320 109),Z3958⟩,⟨(R u65 Z443 65),Z1418,(R u56 Z2654 56),Z4138⟩,⟨Z700,Z1782,Z2991,Z700⟩,⟨(R u82 Z1007 82),(R u34 Z2131 34),Z3632,(R u82 Z1007 82)⟩⟩,⟨⟨Z184,Z1277,(R u110 Z2374 110),Z4013⟩,⟨Z522,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2738,Z4157⟩,⟨Z821,Z1852,Z3113,Z821⟩,⟨Z1058,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3849,Z1058⟩⟩,⟨⟨Z275,(R u82 Z1325 82),Z2511,Z4043⟩,⟨(R Z559 u79 79),(R u32 Z1515 32),(R Z2802 u120 120),(R Z559 u79 79)⟩,⟨(R u82 Z910 82),(R u39 Z1971 39),Z3317,(R u82 Z910 82)⟩,⟨(R u82 Z1107 82),Z2231,Z3912,(R u82 Z1107 82)⟩⟩,⟨⟨Z363,(R Z1388 u95 95),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4093⟩,⟨(R u15 Z621 15),(R u34 (R u1 Z1666 1) 34),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u15 Z621 15)⟩,⟨Z960,Z2064,Z3491,Z960⟩,⟨(R Z1177 u95 95),Z2261,Z3934,(R Z1177 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u32 Z1184 32),Z2268,Z3941⟩,⟨Z402,Z1394,Z2624,Z4116⟩,⟨(R u109 Z651 109),(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),(R u109 Z651 109)⟩,⟨Z966,(R u109 Z2091 109),Z3500,Z966⟩⟩,⟨⟨(R u65 Z126 65),Z1248,(R u110 (R u109 Z2359 109) 110),Z3984⟩,⟨(R u65 Z452 65),Z1430,Z2682,Z4143⟩,⟨(R u110 Z715 110),(R u34 Z1801 34),Z2998,(R u110 Z715 110)⟩,⟨Z1027,(R u98 Z2151 98),Z3756,Z1027⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1290 18),(R u127 (R u109 Z2420 109) 127),Z4023⟩,⟨(R u15 Z530 15),(R (R Z1496 u95 95) u125 125),(R Z2752 u125 125),Z4166⟩,⟨(R u18 (R u1 Z840 1) 18),Z1888,(R (R Z3122 u123 123) u128 128),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1070,(R Z2217 u123 123),Z3896,Z1070⟩⟩,⟨⟨(R u15 Z302 15),Z1341,(R Z2539 u97 97),Z4054⟩,⟨(R (R Z588 u16 16) u140 140),Z1534,(R (R Z2855 u103 103) u120 120),(R (R Z588 u16 16) u140 140)⟩,⟨Z922,(R u39 Z2013 39),Z3324,Z922⟩,⟨(R u82 Z1120 82),Z2240,Z3918,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u32 Z1196 32),(R u110 (R u109 Z2304 109) 110),Z3947⟩,⟨(R u1 Z417 1),(R u32 Z1401 32),(R Z2642 u123 123),Z4121⟩,⟨(R u109 Z663 109),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2965,(R u109 Z663 109)⟩,⟨(R u18 Z972 18),(R u109 Z2103 109),Z3524,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z130 65),Z1260,(R u110 (R u109 Z2364 109) 110),Z3996⟩,⟨Z497,(R Z1446 u96 96),Z2700,Z4149⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1826 98),Z3017,(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1043,(R u110 (R u98 Z2160 98) 110),Z3800,Z1043⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1303 18),(R (R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64) u176 176),Z4031⟩,⟨Z541,(R u32 Z1501 32),Z2762,Z541⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1906 34),(R (R (R (R Z3200 u46 46) u61 61) u64 64) u190 190),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1081 18),(R Z2222 u123 123),Z3901,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1363 u31 31) u59 59) u155 155),(R u34 (R u18 Z2561 18) 34),Z4059⟩,⟨Z613,(R Z1552 u96 96),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z613⟩,⟨Z938,(R u39 Z2020 39),Z3352,Z938⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2253,Z3923,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u56 (R u32 Z1202 32) 56),(R u109 Z2313 109),Z3954⟩,⟨(R u1 Z424 1),(R u32 Z1411 32),Z2647,Z4134⟩,⟨Z679,(R u39 Z1764 39),Z2977,Z679⟩,⟨(R u82 Z997 82),Z2117,Z3582,(R u82 Z997 82)⟩⟩,⟨⟨Z174,Z1268,(R u110 Z2369 110),Z4006⟩,⟨(R u15 Z513 15),Z1455,Z2727,Z4153⟩,⟨Z814,(R u98 Z1836 98),(R (R (R Z3093 u59 59) u64 64) u188 188),Z814⟩,⟨Z1051,Z2179,Z3842,Z1051⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),(R Z2486 u128 128),Z4039⟩,⟨Z548,Z1510,Z2787,Z548⟩,⟨(R u82 Z906 82),(R u98 Z1937 98),(R (R Z3225 u125 125) u128 128),(R u82 Z906 82)⟩,⟨(R u18 Z1089 18),Z2228,Z3909,(R u18 Z1089 18)⟩⟩,⟨⟨Z329,Z1369,(R u98 (R u82 Z2587 82) 98),Z4064⟩,⟨Z617,(R (R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64) u160 160),Z2912,Z617⟩,⟨Z950,(R u56 Z2031 56),Z3447,Z950⟩,⟨Z1159,Z2257,Z3931,Z1159⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R (R u109 Z2328 109) u125 125),Z3959⟩,⟨(R u65 Z446 65),Z1423,(R u56 Z2664 56),Z4139⟩,⟨Z703,Z1792,Z2992,Z703⟩,⟨(R u82 Z1009 82),(R u34 Z2132 34),Z3639,(R u82 Z1009 82)⟩⟩,⟨⟨Z185,Z1280,(R u110 Z2375 110),Z4014⟩,⟨(R u15 Z524 15),(R (R (R Z1471 u31 31) u61 61) u157 157),(R Z2747 u125 125),Z4159⟩,⟨(R (R Z824 u79 79) u96 96),(R u39 Z1855 39),(R (R Z3118 u123 123) u128 128),(R (R Z824 u79 79) u96 96)⟩,⟨Z1059,(R (R (R Z2196 u47 47) u59 59) u171 171),Z3854,Z1059⟩⟩,⟨⟨Z287,(R u82 Z1328 82),Z2512,Z4044⟩,⟨(R Z560 u79 79),(R u32 Z1516 32),(R Z2805 u120 120),(R Z560 u79 79)⟩,⟨(R u82 Z912 82),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3318,(R u82 Z912 82)⟩,⟨(R u82 Z1109 82),Z2233,Z3913,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R (R Z1389 u95 95) u123 123),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4097⟩,⟨(R u15 Z630 15),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u15 Z630 15)⟩,⟨Z961,Z2067,Z3493,Z961⟩,⟨(R Z1179 u95 95),Z2262,Z3935,(R Z1179 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1187 32),Z2269,Z3943⟩,⟨Z405,(R u32 Z1395 32),Z2632,Z4117⟩,⟨Z652,(R u98 Z1737 98),(R (R Z2960 u123 123) u125 125),Z652⟩,⟨Z967,Z2093,Z3505,Z967⟩⟩,⟨⟨(R u65 Z127 65),Z1251,(R u110 (R u109 Z2361 109) 110),Z3985⟩,⟨Z455,Z1436,Z2693,Z4144⟩,⟨(R u110 Z716 110),(R u34 Z1802 34),Z3003,(R u110 Z716 110)⟩,⟨Z1032,(R u98 Z2152 98),Z3765,Z1032⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1293 18),Z2435,Z4025⟩,⟨(R u15 Z531 15),(R (R Z1497 u95 95) u125 125),Z2753,Z4167⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z1898 109),Z3177,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1074,(R Z2219 u123 123),Z3898,Z1074⟩⟩,⟨⟨(R u15 Z308 15),Z1343,(R u34 (R u18 Z2551 18) 34),Z4056⟩,⟨(R (R Z590 u16 16) u140 140),Z1535,(R u56 Z2871 56),(R (R Z590 u16 16) u140 140)⟩,⟨Z926,(R u56 (R u39 Z2014 39) 56),Z3325,Z926⟩,⟨Z1129,Z2242,Z3920,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u56 (R u32 Z1197 32) 56),(R u110 (R u109 Z2307 109) 110),Z3950⟩,⟨(R u1 Z420 1),Z1403,(R Z2644 u123 123),Z4122⟩,⟨(R u109 Z664 109),Z1746,Z2966,(R u109 Z664 109)⟩,⟨(R u18 Z981 18),Z2106,Z3553,(R u18 Z981 18)⟩⟩,⟨⟨(R Z164 u2 2),Z1262,(R u110 (R u109 Z2365 109) 110),Z3999⟩,⟨Z498,Z1447,(R (R (R Z2721 u55 55) u61 61) u181 181),Z4150⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1827 98),Z3071,(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1044,(R u110 (R u98 Z2161 98) 110),Z3810,Z1044⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1305 18),(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4032⟩,⟨Z542,(R u32 Z1502 32),(R u56 Z2767 56),Z542⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1917 34),(R (R (R (R Z3201 u46 46) u61 61) u64 64) u190 190),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1082 18),Z2223,Z3902,(R u18 Z1082 18)⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1364 u31 31) u59 59) u155 155),(R u98 (R u82 Z2577 82) 98),Z4060⟩,⟨Z614,(R u32 Z1617 32),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z614⟩,⟨Z940,(R u56 (R u39 Z2021 39) 56),Z3417,Z940⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2254,Z3924,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1211,(R u109 Z2315 109),Z3955⟩,⟨(R u65 Z434 65),(R u32 Z1412 32),(R u56 Z2652 56),Z4135⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),Z1780,Z2978,(R (R (R Z694 u16 16) u46 46) u142 142)⟩,⟨(R u82 Z998 82),(R u34 Z2119 34),Z3602,(R u82 Z998 82)⟩⟩,⟨⟨Z175,Z1273,(R u110 Z2370 110),Z4007⟩,⟨(R u15 Z518 15),Z1464,Z2730,Z4155⟩,⟨Z816,(R u98 Z1837 98),(R (R (R Z3094 u59 59) u64 64) u188 188),Z816⟩,⟨Z1052,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3847,Z1052⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),Z2488,Z4041⟩,⟨Z554,(R u32 Z1512 32),Z2788,Z554⟩,⟨(R u82 Z907 82),(R u110 (R u98 Z1948 98) 110),(R u127 Z3260 127),(R u82 Z907 82)⟩,⟨(R u18 Z1094 18),Z2229,Z3910,(R u18 Z1094 18)⟩⟩,⟨⟨Z332,Z1370,Z2594,Z4081⟩,⟨Z618,(R (R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64) u160 160),(R (R (R Z2933 u59 59) u61 61) u185 185),Z618⟩,⟨Z951,Z2052,Z3488,Z951⟩,⟨Z1171,Z2258,Z3932,Z1171⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1236,(R u110 (R u109 Z2356 109) 110),Z3960⟩,⟨(R u65 Z447 65),Z1424,(R u56 Z2665 56),Z4140⟩,⟨(R u110 Z704 110),(R (R Z1794 u97 97) u103 103),Z2994,(R u110 Z704 110)⟩,⟨(R u82 Z1011 82),(R u34 Z2137 34),Z3641,(R u82 Z1011 82)⟩⟩,⟨⟨Z194,Z1282,(R u110 Z2381 110),Z4015⟩,⟨(R u15 Z525 15),Z1478,(R Z2748 u125 125),Z4160⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1868 39),(R (R Z3119 u123 123) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1063,Z2197,Z3866,Z1063⟩⟩,⟨⟨Z288,(R u82 Z1329 82),Z2525,Z4045⟩,⟨(R Z564 u79 79),Z1525,(R u127 Z2843 127),(R Z564 u79 79)⟩,⟨(R u82 Z914 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3319,(R u82 Z914 82)⟩,⟨(R u82 Z1113 82),Z2235,Z3915,(R u82 Z1113 82)⟩⟩,⟨⟨Z384,(R (R Z1390 u95 95) u123 123),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4099⟩,⟨(R u15 Z632 15),(R u34 (R u1 Z1669 1) 34),Z2947,(R u15 Z632 15)⟩,⟨Z962,Z2080,Z3495,Z962⟩,⟨(R Z1180 u95 95),Z2265,Z3937,(R Z1180 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u32 Z1190 32),Z2271,Z3944⟩,⟨Z406,(R u32 Z1399 32),Z2636,Z4118⟩,⟨(R u109 Z653 109),(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),(R u109 Z653 109)⟩,⟨Z970,(R u109 Z2096 109),Z3517,Z970⟩⟩,⟨⟨(R u65 Z128 65),Z1254,(R u110 (R u109 Z2362 109) 110),Z3986⟩,⟨(R Z484 u2 2),Z1440,(R Z2696 u120 120),Z4147⟩,⟨Z718,(R u34 Z1810 34),Z3004,Z718⟩,⟨Z1038,(R u110 (R u98 Z2154 98) 110),Z3773,Z1038⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1299 18),(R (R (R (R Z2456 u46 46) u47 47) u64 64) u176 176),Z4027⟩,⟨Z532,(R (R Z1499 u95 95) u125 125),(R u56 Z2755 56),Z532⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1901 u97 97) u103 103),(R (R (R (R Z3198 u46 46) u61 61) u64 64) u190 190),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1076,(R Z2220 u123 123),Z3899,Z1076⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1344,(R u34 (R u18 Z2557 18) 34),Z4057⟩,⟨Z597,Z1536,(R u56 Z2875 56),Z597⟩,⟨Z935,(R u56 (R u39 Z2017 39) 56),Z3327,Z935⟩,⟨Z1132,Z2250,Z3921,Z1132⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1199 32),(R u110 (R u109 Z2309 109) 110),Z3952⟩,⟨(R u1 Z421 1),(R u32 Z1406 32),(R Z2645 u123 123),Z4123⟩,⟨(R Z665 u79 79),(R u39 Z1751 39),Z2969,(R Z665 u79 79)⟩,⟨(R u18 Z982 18),(R u109 Z2109 109),Z3559,(R u18 Z982 18)⟩⟩,⟨⟨Z172,Z1264,(R u110 Z2367 110),Z4000⟩,⟨(R Z510 u66 66),Z1452,(R (R (R Z2722 u55 55) u61 61) u181 181),Z4151⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u98 Z1828 98),Z3091,(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1046,(R u98 Z2163 98),Z3813,Z1046⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1306 18),(R u110 Z2462 110),Z4033⟩,⟨Z546,(R u32 Z1503 32),(R u56 Z2768 56),Z546⟩,⟨(R u82 Z902 82),(R u34 Z1918 34),(R u110 Z3222 110),(R u82 Z902 82)⟩,⟨(R u18 Z1087 18),Z2224,Z3904,(R u18 Z1087 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u98 (R u82 Z2583 82) 98),Z4062⟩,⟨Z615,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z615⟩,⟨Z948,(R u56 Z2025 56),Z3424,Z948⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2255,Z3926,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1214,(R u109 Z2317 109),Z3956⟩,⟨(R u65 Z440 65),(R u32 Z1413 32),(R u56 Z2653 56),Z4136⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),Z1781,Z2989,(R (R (R Z695 u16 16) u46 46) u142 142)⟩,⟨(R u82 Z1000 82),(R u34 Z2125 34),Z3613,(R u82 Z1000 82)⟩⟩,⟨⟨Z177,Z1274,(R u110 Z2371 110),Z4011⟩,⟨(R u15 Z519 15),(R (R (R Z1469 u31 31) u61 61) u157 157),Z2732,Z4156⟩,⟨Z818,(R u98 Z1839 98),(R (R (R Z3096 u59 59) u64 64) u188 188),Z818⟩,⟨Z1053,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3848,Z1053⟩⟩,⟨⟨Z244,(R u82 Z1323 82),Z2499,Z4042⟩,⟨Z558,(R u32 Z1513 32),Z2789,Z558⟩,⟨(R u82 Z909 82),(R u39 Z1965 39),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z909 82)⟩,⟨(R u82 Z1103 82),Z2230,Z3911,(R u82 Z1103 82)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1381,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4085⟩,⟨(R u15 Z619 15),(R u34 (R u1 Z1663 1) 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u15 Z619 15)⟩,⟨Z952,Z2055,Z3489,Z952⟩,⟨(R Z1176 u95 95),Z2259,Z3933,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1242,(R u110 (R u109 Z2357 109) 110),Z3982⟩,⟨(R u65 Z449 65),Z1428,Z2671,Z4141⟩,⟨(R u110 Z706 110),(R (R Z1795 u97 97) u103 103),Z2995,(R u110 Z706 110)⟩,⟨Z1023,(R u98 Z2145 98),Z3665,Z1023⟩⟩,⟨⟨(R u1 Z199 1),Z1285,(R u127 (R u109 Z2411 109) 127),Z4016⟩,⟨Z528,Z1490,(R Z2750 u125 125),Z4161⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1877 u45 45),(R (R Z3120 u123 123) u128 128),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1064,Z2205,Z3868,Z1064⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1331 82),(R Z2537 u97 97),Z4048⟩,⟨Z565,Z1532,(R u127 Z2847 127),Z565⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3321,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1115 82),Z2236,Z3916,(R u82 Z1115 82)⟩⟩,⟨⟨Z400,(R (R Z1392 u95 95) u123 123),Z2621,Z4101⟩,⟨(R Z643 u45 45),(R u34 (R Z1729 u2 2) 34),Z2948,(R Z643 u45 45)⟩,⟨Z963,(R Z2086 u45 45),Z3496,Z963⟩,⟨(R Z1181 u95 95),Z2266,Z3938,(R Z1181 u95 95)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
