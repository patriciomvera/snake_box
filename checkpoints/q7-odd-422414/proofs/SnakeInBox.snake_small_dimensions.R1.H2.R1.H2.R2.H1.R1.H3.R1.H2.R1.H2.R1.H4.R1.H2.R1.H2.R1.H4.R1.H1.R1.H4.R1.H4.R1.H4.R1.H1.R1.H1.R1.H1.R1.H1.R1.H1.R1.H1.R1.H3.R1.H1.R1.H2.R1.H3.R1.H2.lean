import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s2575812 : Store4 := (node (node (node (node (node (lf 90119) (lf 133603213615283) (lf 53332488683600) (lf 136349911810076)) (node (lf 1812127763) (lf 68723839311931) (lf 15772246187) (lf 128655746220096)) (node (lf 1745010702) (lf 15772246155) (lf 8121122920) (lf 1745010702)) (node (lf 58827026554891) (lf 14161600663) (lf 3342675) (lf 58827026554891))) (node (node (lf 4764852231) (lf 16443154611) (lf 8929260084949279064226) (lf 15436374118)) (node (lf 99516339658901) (lf 4362567728) (lf 1925295) (lf 16912449603)) (node (lf 1008894837687255184) (lf 15906611405) (lf 16980476124) (lf 1008894837687255184)) (node (lf 4094009387) (lf 15101272277) (lf 3187075) (lf 4094009387))) (node (node (lf 5033385995) (lf 12953510041) (lf 57181517660198) (lf 15369355310)) (node (lf 48929945346057) (lf 1679561) (lf 134706483716307) (lf 16644874360)) (node (lf 1876141) (lf 663569) (lf 3195173) (lf 1876141)) (node (lf 792729753094504590) (lf 14832787611) (lf 138548129792016) (lf 792729753094504590))) (node (node (lf 139279) (lf 33539064422427) (lf 136904835915977) (lf 138550679928886)) (node (lf 102814874558603) (lf 5973286983) (lf 112434528969722038816768052) (lf 102814874558603)) (node (lf 6715398561535624495238) (lf 1744981) (lf 3277117) (lf 6715398561535624495238)) (node (lf 106114751733905) (lf 15101305037) (lf 136349643374616) (lf 106114751733905)))) (node (node (node (lf 1335431) (lf 133603213598867) (lf 123709890961569) (lf 12214255651)) (node (lf 5570256915) (lf 68723570860077) (lf 7315742797) (lf 15033172035)) (node (lf 1745010702) (lf 6241755211) (lf 16712016089) (lf 1745010702)) (node (lf 90068884532266470469812234) (lf 118761350283414) (lf 3318163) (lf 90068884532266470469812234))) (node (node (lf 10134610055) (lf 30239992635415) (lf 860261) (lf 16241680498)) (node (lf 1677910035) (lf 581699) (lf 7315726385) (lf 126458870415456)) (node (lf 417827) (lf 5033746447) (lf 3187075) (lf 417827)) (node (lf 7315267629) (lf 16711950553) (lf 10939924496) (lf 7315267629))) (node (node (lf 10403045515) (lf 16711606425) (lf 15504007335) (lf 136351119769646)) (node (lf 10805780631) (lf 1876173) (lf 134156727894194) (lf 133056342933606)) (node (lf 30239724216359) (lf 123709085556881) (lf 3162407) (lf 30239724216359)) (node (lf 35737416622097) (lf 14765605018) (lf 95667712540696) (lf 35737416622097))) (node (node (lf 3154239495) (lf 32989308600346) (lf 59930565173323) (lf 12483076154)) (node (lf 12550627467) (lf 15638012103) (lf 136905641320661) (lf 12550627467)) (node (lf 7046766631) (lf 6241853525) (lf 3227973) (lf 7046766631)) (node (lf 63225610018867) (lf 14832803997) (lf 95667980976156) (lf 63225610018867)))) (node (node (node (lf 1597579) (lf 1482805) (lf 123709555343520) (lf 12885426211)) (node (lf 14161191059) (lf 35738221912093) (lf 8389500973) (lf 15435874371)) (node (lf 106113677893777) (lf 7315628109) (lf 68726792364093) (lf 106113677893777)) (node (lf 129205167038635) (lf 66526963769429) (lf 3309929) (lf 129205167038635))) (node (node (lf 92918464454791) (lf 30239925518358) (lf 1908965) (lf 16912769148)) (node (lf 3691175943) (lf 1630403) (lf 7248609328) (lf 138553498501216)) (node (lf 1466531) (lf 4966629390) (lf 3285391) (lf 1466531)) (node (lf 15906250925) (lf 16711884953) (lf 105562780467216) (lf 15906250925))) (node (node (lf 13624500363) (lf 12953395353) (lf 8121032807) (lf 13087719478)) (node (lf 1946378259) (lf 6912811079) (lf 68727597867123) (lf 136355146301546)) (node (lf 56628540203047) (lf 1522262859110170642) (lf 3162411) (lf 56628540203047)) (node (lf 4362477609) (lf 53332555767837) (lf 10201096216) (lf 4362477609))) (node (node (lf 96216999387271) (lf 12550815914) (lf 59380809351210) (lf 133053390143546)) (node (lf 270231922305826828) (lf 15638143177) (lf 139104933028053) (lf 270231922305826828)) (node (lf 1450153) (lf 14564368595) (lf 3293511) (lf 1450153)) (node (lf 63225878470707) (lf 139103322218709) (lf 10469531676) (lf 63225878470707)))) (node (node (node (lf 1105927) (lf 7852236853) (lf 106994141352965631956762658) (lf 15033720928)) (node (lf 14161240211) (lf 95509714816837451367415836) (lf 139104127393965) (lf 16241279043)) (node (lf 123705863905425) (lf 13758980237) (lf 68726725247036) (lf 123705863905425)) (node (lf 8633859947400709554314) (lf 53332287234073) (lf 3285391) (lf 8633859947400709554314))) (node (node (lf 1812062219) (lf 100617260679318) (lf 57731273482311) (lf 11677491246)) (node (lf 12282175639) (lf 11953940565911115726914) (lf 63779392733266) (lf 15705350250)) (node (lf 1417385) (lf 6510223433) (lf 3178773) (lf 1417385)) (node (lf 26391433527310) (lf 123709622395033) (lf 126453501706256) (lf 26391433527310))) (node (node (lf 95118293082253) (lf 1116992775226982552) (lf 66527500754985) (lf 126456051843126)) (node (lf 3959644171) (lf 13490512007) (lf 68727329415221) (lf 138555109113976)) (node (lf 88859811120682653817520134) (lf 1990867) (lf 3326251) (lf 88859811120682653817520134)) (node (lf 106114751783081) (lf 68725718491165) (lf 15369175064) (lf 106114751783081))) (node (node (lf 7674638247921714299016) (lf 102816283967642) (lf 15906726059) (lf 123158187999296)) (node (lf 990879889489084556) (lf 7181262859) (lf 9298276040562678857908) (lf 990879889489084556)) (node (lf 58827026571307) (lf 16443449557) (lf 3342667) (lf 58827026571307)) (node (lf 92487031319405306755432466) (lf 139103322218653) (lf 15369207836) (lf 92487031319405306755432466))))) (node (node (node (node (lf 9518817198302440800262) (lf 102816619585683) (lf 6510313560) (lf 138548935098396)) (node (lf 3422740499) (lf 33539064504349) (lf 1062978719843958954) (lf 133053792796736)) (node (lf 213014) (lf 1053954476615417994) (lf 8121122904) (lf 213014)) (node (lf 58827831861259) (lf 14497235142) (lf 3211609) (lf 58827831861259))) (node (node (lf 2617434119) (lf 1482901) (lf 8929278099347788546210) (lf 15704342563)) (node (lf 954862087250813074) (lf 532528) (lf 1892527) (lf 16913031292)) (node (lf 1008911880453062808) (lf 5436432455) (lf 139104597410012) (lf 1008911880453062808)) (node (lf 3020251149) (lf 16711885013) (lf 3219847) (lf 3020251149))) (node (node (lf 5033517067) (lf 16711688375) (lf 57181517430822) (lf 126455514972206)) (node (lf 48380189523988) (lf 1745097) (lf 134706483585203) (lf 16912449637)) (node (lf 1876149) (lf 6510223437) (lf 3260709) (lf 1876149)) (node (lf 1450033) (lf 14765670602) (lf 85772107743256) (lf 1450033))) (node (node (lf 3154255887) (lf 32439015923739) (lf 1049465172316979368) (lf 105565599039546)) (node (lf 10537361547) (lf 7047159881) (lf 112434676543674628493180980) (lf 10537361547)) (node (lf 8486285992611741450374) (lf 5973385299) (lf 3350935) (lf 8486285992611741450374)) (node (lf 797232803100295312) (lf 16980386013) (lf 138548666662936) (lf 797232803100295312)))) (node (node (node (lf 1597575) (lf 6863008549520194945170) (lf 123709823844560) (lf 12215148598)) (node (lf 5570453523) (lf 68723570860061) (lf 7315742765) (lf 15033983072)) (node (lf 88521223381137) (lf 7315497035) (lf 136905574121688) (lf 88521223381137)) (node (lf 102816082665643) (lf 14497136790) (lf 3162467) (lf 102816082665643))) (node (node (lf 13355835527) (lf 3691397158) (lf 893029) (lf 16643981347)) (node (lf 1677910023) (lf 614467) (lf 7315529777) (lf 128657893703776)) (node (lf 811043) (lf 5369315398) (lf 3195139) (lf 811043)) (node (lf 11879686315) (lf 15101272217) (lf 95667175669776) (lf 11879686315))) (node (node (lf 11476787339) (lf 12953493657) (lf 15503777959) (lf 138550143057966)) (node (lf 10268893321) (lf 1876181) (lf 134156727763122) (lf 136354877866086)) (node (lf 56628003282983) (lf 123709085524113) (lf 3211559) (lf 56628003282983)) (node (lf 4362477615) (lf 14094516378) (lf 100065759117336) (lf 4362477615))) (node (node (lf 122887) (lf 32438948806682) (lf 59930565173291) (lf 15369453626)) (node (lf 837755303000948874) (lf 14564335817) (lf 136905641320629) (lf 837755303000948874)) (node (lf 3288670217) (lf 7852466261) (lf 3293509) (lf 3288670217)) (node (lf 32439150206995) (lf 16980353229) (lf 100066027552796) (lf 32439150206995)))) (node (node (node (lf 1335443) (lf 4094074931) (lf 1859683) (lf 12886237248)) (node (lf 10403111059) (lf 68723839311917) (lf 110016824868412175078228012) (lf 15436636262)) (node (lf 123705863938193) (lf 14027432139) (lf 68727262249052) (lf 123705863938193)) (node (lf 102816082649227) (lf 53332287332377) (lf 3342697) (lf 102816082649227))) (node (node (lf 110510650499207) (lf 12282388647) (lf 1941733) (lf 100067235512366)) (node (lf 10256632912558071889926) (lf 1663171) (lf 7248412720) (lf 15435874405)) (node (lf 1859747) (lf 1712209) (lf 3293443) (lf 1859747)) (node (lf 1433647) (lf 136904298930389) (lf 13087408144) (lf 1433647))) (node (node (lf 86321394720907) (lf 16711688361) (lf 7047274569) (lf 123157516910646)) (node (lf 1946378251) (lf 6912794631) (lf 66528306159701) (lf 138554169589866)) (node (lf 56628540137479) (lf 1745107) (lf 3195179) (lf 56628540137479)) (node (lf 4362477585) (lf 68725987057741) (lf 13087473688) (lf 4362477585))) (node (node (lf 79174434898054) (lf 12550815898) (lf 59380809154602) (lf 136351925076026)) (node (lf 414364153013288972) (lf 15638012041) (lf 139104933028021) (lf 414364153013288972)) (node (lf 1908905) (lf 14832804051) (lf 3342663) (lf 1908905)) (node (lf 63225610002451) (lf 123709890928797) (lf 13087506460) (lf 63225610002451)))) (node (node (node (lf 1006706695) (lf 522450545680990228) (lf 106994141370980030466244642) (lf 1876003)) (node (lf 14161436819) (lf 1581121) (lf 1067481769849749676) (lf 16241942642)) (node (lf 123708011454617) (lf 14832771277) (lf 139104597410012) (lf 123708011454617)) (node (lf 8633913990596238000266) (lf 66526963769369) (lf 3178869) (lf 8633913990596238000266))) (node (node (lf 2885804043) (lf 12953510069) (lf 57731273482279) (lf 13087653934)) (node (lf 12282159251) (lf 1646787) (lf 63779392733234) (lf 16241279077)) (node (lf 1482921) (lf 663625) (lf 3211543) (lf 1482921)) (node (lf 26391433494542) (lf 136904298930329) (lf 128652524994576) (lf 26391433494542))) (node (node (lf 918828892453707914) (lf 1531963) (lf 8121032777) (lf 128655075131446)) (node (lf 10404224881745549475850) (lf 15503777927) (lf 68727597867093) (lf 10404224881745549475850)) (node (lf 96218610196615) (lf 1728659) (lf 3277107) (lf 96218610196615)) (node (lf 97318524493969) (lf 12839366271999003951132) (lf 126454038577176) (lf 97318524493969))) (node (node (lf 7674638256168252850316) (lf 35738222026805) (lf 130307900137643) (lf 12885729344)) (node (lf 990878240020267148) (lf 12175328511995280900106) (lf 2039929) (lf 990878240020267148)) (node (lf 58827831877675) (lf 14564368533) (lf 3162451) (lf 58827831877675)) (node (lf 102816619602099) (lf 9298167940976408625308) (lf 126454307012636) (lf 102816619602099))))) (node (node (node (node (lf 1138823) (lf 133603213631667) (lf 6510313552) (lf 11677319203)) (node (lf 5570224147) (lf 68723570860085) (lf 1941613) (lf 136352327729216)) (node (lf 213006) (lf 1679437) (lf 8121024600) (lf 213006)) (node (lf 90067113590792198824411146) (lf 118761350283414) (lf 3244381) (lf 90067113590792198824411146))) (node (node (lf 4765048839) (lf 2007221) (lf 1876069) (lf 15704809578)) (node (lf 954862087519248530) (lf 12953460897) (lf 15705358510) (lf 15033213024)) (node (lf 319523) (lf 5436432399) (lf 139104597410012) (lf 319523)) (node (lf 7315234859) (lf 14564368537) (lf 83572547584016) (lf 7315234859))) (node (node (lf 11476770955) (lf 12282306713) (lf 56631426072614) (lf 128654538260526)) (node (lf 48380189523976) (lf 1876169) (lf 133605898215603) (lf 16913309820)) (node (lf 1026919682631073954) (lf 6510223433) (lf 3309861) (lf 1026919682631073954)) (node (lf 3288719405) (lf 120960373571738) (lf 10200834072) (lf 3288719405))) (node (node (lf 3154239499) (lf 32989308665898) (lf 1117020815994978472) (lf 13087752250)) (node (lf 12550643867) (lf 14027399367) (lf 112434676557187076642734132) (lf 12550643867)) (node (lf 8486322021408760414342) (lf 6241820755) (lf 3178821) (lf 8486322021408760414342)) (node (lf 1466419) (lf 15101304989) (lf 10469269532) (lf 1466419)))) (node (node (node (lf 1204363) (lf 8929043885775664726162) (lf 123709823844512) (lf 12482723875)) (node (lf 10403094675) (lf 35738221977629) (lf 68726792478765) (lf 1876035)) (node (lf 106113677893785) (lf 6241787981) (lf 2072701) (lf 106113677893785)) (node (lf 96218878664843) (lf 14094483606) (lf 3309923) (lf 96218878664843))) (node (node (lf 11208417415) (lf 3691397142) (lf 958565) (lf 16644333688)) (node (lf 3691192343) (lf 680003) (lf 7047094321) (lf 133055940280416)) (node (lf 1368227) (lf 5369315342) (lf 3227907) (lf 1368227)) (node (lf 15906218155) (lf 16711885001) (lf 100065222246416) (lf 15906218155))) (node (node (lf 11476885643) (lf 16711688373) (lf 1044962122311188646) (lf 102266795671606)) (node (lf 7969714099905612644488) (lf 1026937276964864194) (lf 133605831098546) (lf 138553901154406)) (node (lf 56628540153895) (lf 114912656949392) (lf 3309863) (lf 56628540153895)) (node (lf 3288719377) (lf 1810525) (lf 102264782405656) (lf 3288719377))) (node (node (lf 385039) (lf 102816351084699) (lf 58830516477995) (lf 126456320278586)) (node (lf 1286173) (lf 15638077641) (lf 139104664576213) (lf 1286173)) (node (lf 7046832169) (lf 7852499029) (lf 3342661) (lf 7046832169)) (node (lf 63225878454323) (lf 14832738461) (lf 102265050841116) (lf 63225878454323)))) (node (node (node (lf 1597587) (lf 7852171315) (lf 63229100089443) (lf 1597603)) (node (lf 12013723795) (lf 68723839311901) (lf 139104127639757) (lf 15704342595)) (node (lf 123708011454621) (lf 14832738507) (lf 68727262249020) (lf 123708011454621)) (node (lf 129205167055019) (lf 66526426865689) (lf 3178861) (lf 129205167055019))) (node (node (lf 900812294652502150) (lf 12282388631) (lf 2007269) (lf 102266258800686)) (node (lf 10268893331) (lf 1728707) (lf 6979977264) (lf 15436914790)) (node (lf 10773348927599370633250) (lf 6510223437) (lf 3326211) (lf 10773348927599370633250)) (node (lf 26941189316623) (lf 123709622493337) (lf 123154966773776) (lf 26941189316623))) (node (node (lf 95117487743115) (lf 16711688345) (lf 7047274537) (lf 12214640694)) (node (lf 3959660571) (lf 12027736542807803314182) (lf 66528306159669) (lf 136355683172466)) (node (lf 88858040197222780681601030) (lf 16309199059) (lf 3244331) (lf 88858040197222780681601030)) (node (lf 106114751783085) (lf 53332555702301) (lf 123155503644696) (lf 106114751783085))) (node (node (lf 360314359609671688) (lf 12550750362) (lf 58830449360938) (lf 138550948364346)) (node (lf 720662262378037388) (lf 1663051) (lf 9150688575524852891828) (lf 720662262378037388)) (node (lf 1400875) (lf 16443416787) (lf 3162443) (lf 1400875)) (node (lf 63225878437907) (lf 139103322218701) (lf 123155772080156) (lf 63225878437907)))) (node (node (node (lf 1543626759) (lf 1482931) (lf 133606435250403) (lf 1876131)) (node (lf 46732801122323) (lf 4362567728) (lf 1135037413527748780) (lf 16643981379)) (node (lf 123708011454609) (lf 15906513101) (lf 16980541676) (lf 123708011454609)) (node (lf 1417261) (lf 66526426767385) (lf 3342709) (lf 1417261))) (node (node (lf 5033287691) (lf 16711606453) (lf 57731273252903) (lf 123156980039726)) (node (lf 12282159239) (lf 1679555) (lf 63779392602162) (lf 16242221170)) (node (lf 1876137) (lf 794705) (lf 3244315) (lf 1876137)) (node (lf 25841342136334) (lf 9150593986187708924056) (lf 133050571571216) (lf 25841342136334))) (node (node (lf 1171471) (lf 33539064487979) (lf 8121032745) (lf 133053121708086)) (node (lf 102814874558611) (lf 1035937878814244998) (lf 68727597867061) (lf 102814874558611)) (node (lf 127005875314855) (lf 16309182611) (lf 3309875) (lf 127005875314855)) (node (lf 106114751783057) (lf 12839492372788570325020) (lf 128653061865496) (lf 106114751783057))) (node (node (lf 7674638256168252850312) (lf 35738222026797) (lf 15772442827) (lf 15369502784)) (node (lf 990879889489035404) (lf 15772262603) (lf 66528306077785) (lf 990879889489035404)) (node (lf 32438747488267) (lf 16443482325) (lf 3277139) (lf 32438747488267)) (node (lf 133602945179827) (lf 1843297) (lf 128653330300956) (lf 133602945179827))))) (node (node (node (node (lf 1204359) (lf 133602945163411) (lf 6510280784) (lf 11678277678)) (node (lf 3422773267) (lf 33539064438813) (lf 8389501035) (lf 138551351017536)) (node (lf 180238) (lf 5436448843) (lf 16712114393) (lf 180238)) (node (lf 90068884478223274941366282) (lf 14497235094) (lf 3342685) (lf 90068884478223274941366282))) (node (node (lf 10134560903) (lf 1499191) (lf 827491) (lf 16241279011)) (node (lf 1237015) (lf 12953452704) (lf 7315726417) (lf 15369764960)) (node (lf 352291) (lf 5436399631) (lf 3162371) (lf 352291)) (node (lf 4094042157) (lf 15101272265) (lf 85771570872336) (lf 4094042157))) (node (node (lf 13624254603) (lf 16711606441) (lf 15504007367) (lf 133052584837166)) (node (lf 10268893333) (lf 1745101) (lf 134156727894226) (lf 128658296356966)) (node (lf 1368103) (lf 6510223377) (lf 3326245) (lf 1368103)) (node (lf 3288719401) (lf 14765670554) (lf 10939990040) (lf 3288719401))) (node (node (lf 122891) (lf 32989308665882) (lf 1925227) (lf 123157785346106)) (node (lf 12550627475) (lf 14564270279) (lf 139104933028083) (lf 12550627475)) (node (lf 3288670247) (lf 7852433491) (lf 3195205) (lf 3288670247)) (node (lf 32439284441139) (lf 16980353237) (lf 10940022812) (lf 32439284441139)))) (node (node (node (lf 1335435) (lf 8929061900174174208146) (lf 123709823778976) (lf 12483584058)) (node (lf 12013707411) (lf 68723839311925) (lf 8389501005) (lf 1876163)) (node (lf 123705863938201) (lf 7315529805) (lf 68727329366109) (lf 123705863938201)) (node (lf 102815948431499) (lf 1777753) (lf 3342691) (lf 102815948431499))) (node (node (lf 13355901063) (lf 3691298838) (lf 1876195) (lf 16912449571)) (node (lf 3691175955) (lf 811075) (lf 7248609360) (lf 136354475212896)) (node (lf 1400995) (lf 5369282574) (lf 3260675) (lf 1400995)) (node (lf 11879686285) (lf 14564270233) (lf 102264245534736) (lf 11879686285))) (node (node (lf 13624369291) (lf 16711590041) (lf 1908841) (lf 105565330604086)) (node (lf 1269787) (lf 1630279) (lf 2007157) (lf 133056611369066)) (node (lf 30239724199943) (lf 1728595) (lf 3326247) (lf 30239724199943)) (node (lf 4362477613) (lf 68725987057749) (lf 105563317338136) (lf 4362477613))) (node (node (lf 96216999387275) (lf 102816283967642) (lf 59380809351242) (lf 128655343566906)) (node (lf 51131384569883) (lf 14027399305) (lf 139104664576181) (lf 51131384569883)) (node (lf 1384615) (lf 6241820693) (lf 3211591) (lf 1384615)) (node (lf 32439284424723) (lf 16980353181) (lf 105563585773596) (lf 32439284424723)))) (node (node (node (lf 873787397950750854) (lf 4094074901) (lf 106993846205060452603936802) (lf 15033172003)) (node (lf 12013756563) (lf 68723570810909) (lf 139104127639725) (lf 15705071722)) (node (lf 106113677861009) (lf 15906480331) (lf 68727262117948) (lf 106113677861009)) (node (lf 129205167022219) (lf 66526963769417) (lf 3244397) (lf 129205167022219))) (node (node (lf 1138699) (lf 12282290327) (lf 1892455) (lf 105564793733166)) (node (lf 10268893319) (lf 1859779) (lf 1990771) (lf 15704342629)) (node (lf 1417379) (lf 663629) (lf 3350935) (lf 1417379)) (node (lf 26391433527334) (lf 136904298930377) (lf 15369109520) (lf 26391433527334))) (node (node (lf 95118293049483) (lf 16711491737) (lf 66527500755017) (lf 15369420854)) (node (lf 3959644179) (lf 15503794375) (lf 68727329415253) (lf 138554706460786)) (node (lf 88859811084653856798556166) (lf 16309199059) (lf 3309867) (lf 88859811084653856798556166)) (node (lf 97318524526737) (lf 68725987057693) (lf 10201374744) (lf 97318524526737))) (node (node (lf 6493974569610265067656) (lf 102816283967642) (lf 15906726115) (lf 13087801408)) (node (lf 990879889489084564) (lf 7181279307) (lf 9298262528114529304756) (lf 990879889489084564)) (node (lf 32438747504683) (lf 14832836821) (lf 3244363) (lf 32438747504683)) (node (lf 92484965266054652776169490) (lf 123709890863261) (lf 10469810204) (lf 92484965266054652776169490)))) (node (node (node (lf 2617368583) (lf 12148170901) (lf 8634112179769926238370) (lf 15435874339)) (node (lf 10182981059645284720658) (lf 532540) (lf 1925351) (lf 16644595832)) (node (lf 864779649611399312) (lf 14027432077) (lf 16980541660) (lf 864779649611399312)) (node (lf 3288703019) (lf 12691900403601361141784) (lf 3252619) (lf 3288703019))) (node (node (lf 2885902347) (lf 12953510057) (lf 57181517660230) (lf 11677769774)) (node (lf 819738705199775878) (lf 1745091) (lf 63228495937586) (lf 16643981413)) (node (lf 1482925) (lf 6510223377) (lf 3178789) (lf 1482925)) (node (lf 11879702699) (lf 14832787659) (lf 136349106503696) (lf 11879702699))) (node (node (lf 3154255887) (lf 33539064487963) (lf 108807751456828358694338600) (lf 136351656640566)) (node (lf 10537361555) (lf 1646665) (lf 66528305913909) (lf 10537361555)) (node (lf 100617059360903) (lf 16309182611) (lf 3326259) (lf 100617059360903)) (node (lf 106114751766673) (lf 15101305045) (lf 133051108442136) (lf 106114751766673))) (node (node (lf 1812111379) (lf 35738222026781) (lf 15772442795) (lf 126456722931776)) (node (lf 1812127759) (lf 13758980235) (lf 66528238960728) (lf 1812127759)) (node (lf 58827831894059) (lf 14832803989) (lf 3293523) (lf 58827831894059)) (node (lf 102816485367955) (lf 53332555800657) (lf 133051376877596) (lf 102816485367955))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f236dc3590705 0x18da36ec5b5039a 0x16c236fc1cd03a6 0x1b7e36f85ab0396) (w 0x124a370c33d0655 0x10ac25784b50352 0xaa4157843e8dc7 0x49409584408dcb)) (q (w 0x1ba617582cc8dcf 0x1aba375c6df0969 0x176a376c6a908a2 0x1bc622886ef8736) (w 0x1bbe36586ef0d51 0xb32379c1d30545 0x114427f43af875e 0x1bde1a385b88deb))) (q (q (w 0x165a374c3130dd1 0xae424985690b3e 0x165e0a881b68927 0x9c237cc17504e9) (w 0x72c15146fb840a 0x1bfe05b838a8dfb 0x6e2375c4510dd5 0x82400b470182fe)) (q (w 0xa0414e47038262 0x1c1611284f8853b 0x1c1e26e82850a29 0x1c260e3845d0961) (w 0x1c2e17282eb0715 0x41a386c4510a09 0x874105470f815a 0x1c4e0d6851c8e23)))) (q (q (q (w 0x19e238ac281053d 0x1a1a38bc10d021e 0x1ba238cc67907c6 0xf1c206840f06e2) (w 0x1a8c00b46e98792 0x184c00b471b8c62 0x1a2c00b46138cee 0x183c00b471d8c32)) (q (w 0x14dc2b6460f8cca 0xb3238fc5470572 0xa9a390c3f507e2 0xe941d747238362) (w 0x10cc21a851c874b 0x4400a80ea875f 0x187630e80168e4b 0xad41e14727859a))) (q (q (w 0x79413347298566 0x10cc21a851a8e57 0x194430580168e5b 0x1cbe0ea82a68c17) (w 0x512398c3eb0599 0x18c4325873383aa 0x14c42ad47358d8a 0x192a298c54303f2)) (q (w 0xae22adc73503b2 0x18c40a247358aca 0x14dc2a346318d8a 0x7643994537826a) (w 0x10bc21a84c88a8f 0x4b409882388e67 0xac415a838c8e6f 0x1cee27384c88e73))))) (q (q (q (q (w 0xa9a39ec4e70a15 0x1864353863d0a8e 0xa0413f86028a8f 0x1cfe14a82a08c33) (w 0x1d06336827f0bf5 0x1d0e2ff827f0ce1 0x1d162f482950c95 0x5a3a3c4510885)) (q (w 0x5a303c6070c76 0x1aaa39bc7390e6e 0x10d42634749882a 0x4b40b1474b885e) (w 0x19b406a85fa82c7 0x1d3e0fd82708e9b 0x1276219831d0939 0x1d46145817f04d1))) (q (q (w 0x1d4e09c813f04b1 0x1da0e4c1c90545 0xe12022c0450096 0x9ca025c2b1056a) (w 0x16842934755843a 0x4d4001853f0eaf 0x5e60bc81810eb3 0x6f20c0c4d30a05)) (q (w 0x149c001475b82fe 0x133c28a45278a52 0x1d7626884bc8a53 0x1d7e339817f0c91) (w 0x10823b0c1510379 0x144a210c133085e 0x133c28d476387ae 0x1d9e0f886668ecb)))) (q (q (q (w 0x1cc23b4c4cf0a3d 0x1cc61e183e787ce 0x1dae073835b0795 0x8b23b6c37909e9) (w 0x88428f476f815a 0x12e424287648ee3 0x1dce1e082748ecb 0x99a3bac0e7078d)) (q (w 0x1214290477783e2 0xacc15a83ca8ef3 0x15ee2d0857a8ef7 0x147a2bac5a10ae9) (w 0x70c259477d89e2 0x1e0624385188eff 0x12ca3c1c3590795 0x10241c34785890e))) (q (q (w 0x1e261f082cc8f0f 0x14023c5c28b0bdd 0xddc166478d88a2 0x1e1e3c383c68f1f) (w 0xb323c8c2e7070d 0xe9c166479386f2 0xedc16647958742 0x1e660f282388f2f)) (q (w 0x13da3cdc17f0cc5 0x1e223cec50b044a 0x1054340479f87be 0x1d9423747a18cfe) (w 0x113c267850a8ecb 0x142c0b984628f47 0x1276391849c8f4b 0x58e11c816f02c5)))))) (q (q (q (q (q (w 0x171e2e985c7002d 0xae400187570ac9 0x128c250841e8acb 0x79c0f787588e47) (w 0x15e02b80f48eaf 0x1e9e28584350f39 0x10323d4c2050471 0x9e218dc4110636)) (q (w 0x1c7c09a47ab840a 0x103c175840c8e3f 0x107e217841e8f5b 0xe1a3d7c347080d) (w 0xe9437f47b186b2 0x1ed61be84c68f67 0x147a3dbc357078e 0x1e441c647b987c6))) (q (q (w 0x14c629881348f23 0xf1a3ddc0cf0205 0x133218ac3cb062a 0xd2420747bd840a) (w 0x134428147bf823a 0x1f0e1d483868f83 0xf1c1e1804f0605 0x1f1e14a829e8f8b)) (q (w 0x1f2611084c309e9 0x102c20681130699 0x12fa3e5c2c70586 0x11ba3e6c47504c6) (w 0xed416647cf890e 0xecc3cb47d18772 0x1f4e03081048f2f 0x4123eac0d50205)))) (q (q (q (w 0x1b7c15147d780da 0x114c1a284ae8fb3 0x1f7619e84b28fb7 0x12ba3efc33d0809) (w 0x18408347e1867a 0x1eae0cb87aa8fc7 0x101a3f2c339080d 0xf5c20147e7867a)) (q (w 0x1fae03c85aa8fd3 0x10fa2b6c56d0571 0x11443f047ed88a2 0x1fc608c84108fdf) (w 0x14623f9c2dd0705 0xbc1c347f58516 0xc403c402f8706 0x1fce01787f28fef))) (q (q (w 0x102a3fcc38f0801 0x113c25747fb8752 0xc8418b83c28ffb 0xc8418e840a8fff) (w 0x200e19984ae9003 0xae2402c2f50655 0x139c28d45698ad2 0x1fe619e87f88a37)) (q (w 0x1fe2403c2cf0711 0xf343ef47f9879a 0xb3417e83c31013 0x18da405c6410c76) (w 0x203608e85170e8a 0x203e17e83e10785 0x18ec166880b0c7a 0xcf4200480b8c82))))) (q (q (q (q (w 0xe3405c83bc9023 0x15ac15c48138706 0x205617e83c28ad7 0x131c266822109f1) (w 0x124e0d48492902f 0xcfc40cc0610659 0x3a41e5481b85ea 0x207e37a8642903b)) (q (w 0xde4410c63b0fe5 0x1d1414f48239016 0x209e24784ae904b 0xddc263847d0785) (w 0x202e41088231016 0x1012410c33d104d 0x127c4054823879a 0xe2c167832e9017))) (q (q (w 0x20ae0838829814e 0xd64405482d80c2 0x108615b8420905f 0x83a20fc133083d) (w 0x4b40b0420f8262 0x13d621a84f482c3 0x108a27bc43509ed 0x4c410644238266)) (q (w 0x66e097819a841b 0x5920ccc12f0331 0xac416e4165825a 0x82e098820a85bb) (w 0x13e2382c4350e09 0x10cc24d44f9886a 0xc0e15983028937 0x1192231c43108c5)))) (q (q (q (w 0x4c438844658862 0x1db621a876c8e23 0x1f22391c1330e45 0x49c0c347c9886a) (w 0x138e21684e2830f 0xbea16ac2a905a9 0x49c0c442fb8556 0x117e214845e8313)) (q (w 0x1382272c42d09c9 0x4a40fc44e1885a 0x7de09481f683f3 0xd420aac12502a9) (w 0x49c0c24351855a 0x5660928158830b 0x10620abc12502ad 0x4ac20b44198256))) (q (q (w 0x106e095841a882f 0x5e23e5c3f30f95 0x14cc0014179824e 0x14d629a80028a67) (w 0xa295c52b0005 0x14bc001452d8a5a 0x14be29f81348007 0x4d229fc5410269)) (q (w 0x151409a45418a86 0xae62b382b8826b 0x15222a1c5a10b15 0x16842a845458b42) (w 0x15462d185528a93 0x14fa295c5a30a55 0x168c15c453f8b46 0x14b62cf852c8573))))))) (q (q (q (q (q (q (w 0xa2a9c59f0ad1 0x16642a040038b32 0x159e2c485708a83 0x14ca2b4c5890afd) (w 0x16242b545338b12 0x153e2b1854e8ad7 0x157a2acc5630ab1 0x158c29a455f8ac6)) (q (w 0x4b609680168a6b 0x5a099c133002d 0x4c400b412f825e 0x4de09b80168263) (w 0x5a2b1c621002d 0x179c00b45718c52 0x162631680168aff 0x5a2c5c625002d))) (q (q (w 0x240a240178b52 0x3e00781448013 0x512009c0130289 0xabc20c41458c2a) (w 0x105e15784168833 0x106220dc2af0835 0x109c20b4419884e 0x106e213841a882f)) (q (w 0x107a2ccc68f0c39 0x10bc211441f856e 0x167e21787228847 0x4ca2d0c3750f91) (w 0x1a3c0a24133856e 0x168e18e849a828b 0x15c22b1c6930ac5 0x17cc2bf45718d36)))) (q (q (q (w 0x162634f85888aff 0x5a2c5c6970b15 0x8d438840178b66 0x3c00481308b53) (w 0x179e1e6840e8b67 0x1c7a30ac27f053d 0x66230ec45708b2 0x2641394621809a)) (q (w 0x1576299855c8c4b 0x1332314c3730f69 0x1f12316c4c906ea 0x18ec32082cd07be) (w 0x1f3c3224723905e 0xe0c167832a8f6b 0xb341ab87228f93 0x14da391c63b0c82))) (q (q (w 0xd0425948318526 0x20d6089840e9067 0x181a41bc3f70692 0x20e600780130012) (w 0x148241dc4e70a3d 0x29c080483d863a 0x205c20987b48203 0xc5c29086410c96)) (q (w 0x20bc1ac83c305ea 0x20be39183e1058e 0xf1a41fc0e50c69 0xc4c1e14841869e) (w 0x20bc1f087fb06b2 0xb6c1c647238e46 0x1d163a28516905f 0xb32421c1c3054d))))) (q (q (q (q (w 0x211631d864107be 0x144a423c0ad0205 0x121c2574849890e 0x21361ba851e9097) (w 0x12e2427c0a70715 0x15ac2c84851899e 0xbc04986068b23 0xf1c0278853870e)) (q (w 0x215e1a988558786 0x211431d8641059a 0x216e243851490b3 0x207e268849f103d) (w 0x1f1440f87b90c95 0xdc41bc838f0c76 0x18ec32082cd10b2 0x1c8c3238649108a))) (q (q (w 0x217641685aa90b3 0x1c7a42fc0d50fa5 0x215a430c491091e 0xb3442288590766) (w 0xf22422c63b0c82 0xf0a42cc2f5019e 0xd3c1c3486385ea 0x219e243864490cb)) (q (w 0x44c08a87d90c6d 0x21a60f282728fb3 0x234051486b819e 0xf3428f408d81f2) (w 0x21be2b782d490db 0xb5241cc6411071 0xcac2b788718042 0xe5c1ff82b9065a)))) (q (q (q (w 0x21d6268851290e7 0x4d243bc45d0a01 0x21c4195487982ce 0xc8c21f4871865a) (w 0x1bfe16d86fe8647 0x21ee2768355098d 0x132243ec0b90715 0xc24195487f89de)) (q (w 0x7429a4881861a 0x220e197832b007a 0xf72442c3170605 0xd422c2c5530b0a) (w 0x221e25d84b90116 0xc0417e83a510a5 0x190431d83c3078e 0xd6c07186069113))) (q (q (w 0xbea445c3c30792 0x2236197832b007a 0x1eca417c0bd105d 0xc04166860705ae) (w 0x223e320863b05fa 0x21cc17a86ff1115 0xe4431c863f0c86 0xf341c7839b0b92)) (q (w 0x1ecc1ad86068dff 0xbf4320863b1112 0x2dc44548918602 0x2234167838b1122) (w 0xffc37f84150c8a 0x18e431f85530aee 0xe6c2e483970722 0x17a41e983cd071e)))))) (q (q (q (q (q (w 0x1cd42bd888707ae 0x18e431f83d309a2 0xb5237fc391072e 0x15dc17d888d0002) (w 0xae42a988730ade 0x61ff8391072e 0x17a416787b31115 0x418283d51102)) (q (w 0x119c444835b111e 0x18e431f86410c76 0x190c42b839b0b92 0x40a000c3cd071e) (w 0x11b413542d5814e 0x40c44181f5097e 0xb6c30380e90c6a 0x33c16a838b059e))) (q (q (w 0xf0c1e4834f06b6 0x18fc2b6887305ea 0xe3c1e686050c72 0x190c1ff8391072e) (w 0x4d40f6818483eb 0xec0cf84bd0aa2 0x13f422e856f0ace 0xcb44388473069e)) (q (w 0xc243e284af0966 0x19140fa83050622 0x181431f863b0002 0x19243f383ff072e) (w 0xc442494001879a 0x11440fac4af096a 0x18e431f846708db 0xb3c1c544938c92)))) (q (q (q (w 0x11ba2b3c43f0aa3 0x21e2188c3110612 0x110425784b50916 0x15ec44384d509fa) (w 0x1054188856b0e6a 0x1bfc00084930c8a 0xe5c30286390c7e 0x19243f383ff0722)) (q (w 0x124e1ac88548003 0xe3c24980010c8d 0x164a000c3cd0fce 0x38c1fd456f8a6e) (w 0xc0416082c30f06 0x21222c9c3591016 0xf9c43146ff89a2 0xe0c16782d70dc2))) (q (q (w 0x218e071878290ab 0xcb2000c0010fbd 0x394139487385ea 0x220e16d838a90f3) (w 0x41403383d50ac9 0x38607082749113 0x223e05b80b50c0d 0x1caa3bfc77f054d)) (q (w 0x1cae1e384cb019e 0x1892449c38f0f81 0x121c3bf46258136 0x209641286368eff) (w 0x190c259849f10cd 0xccc1a586eb0dbe 0x73c09a46eb8e46 0x1f663ec8824912b))))) (q (q (q (q (w 0x209a412c19104e9 0x1f642064827866e 0x191c000863d1126 0x1d12449c6490c96) (w 0x18f444983cd07ca 0x191c26886370002 0x10423a2c6490c96 0x1c8c1d386490dd6)) (q (w 0x192c000863d0e8a 0x1d1605388648dd7 0x431e87d90dd5 0x1f661a784bc8dd7) (w 0x7943ec4865878e 0x225e17a83c89127 0x1843e988590659 0x1efc42cc5ab0682))) (q (q (w 0x431e88450dd6 0x431e884507c2 0x1eb408e88589133 0x2264000863d0dd6) (w 0x163c20b84b890b3 0x218429b845106c6 0x70c43b84b50f82 0x134420882a70666)) (q (w 0x21dc430489b8922 0x46c2e4881f072a 0xf942f482971136 0x1bac30286390c7e) (w 0x18f444c83a705be 0x1bfc32285130002 0x134442c83cd0a2e 0x207e32586470c92)))) (q (q (q (w 0x1b6a42cc8430969 0x22661d3841105ca 0x431e881f0e46 0x227605381069137) (w 0x16ac0308359070e 0x1c8c1d3889b023a 0x431e86eb103e 0x103c41e88448dd7)) (q (w 0x18f437583e30f5a 0x135444a481f8002 0x60428182a30ad6 0x18dc282845d08b6) (w 0x60630286390c7e 0x60408e87d30b55 0xf2420580cf071e 0x1bac2908317063a))) (q (q (w 0x192432380010c7a 0x18f44228305103e 0x133c3dc41818002 0x18f43248503060b) (w 0x1ee61c786eb0002 0x16ac40fc3331059 0x6041d3840b0696 0x1bac1f180010c7a)) (q (w 0x1ee424980010c7a 0x1bac000863d07c6 0x6061eb84048003 0xfa61f683e90599) (w 0x117a375c2d90715 0xb8c1e783d30b22 0x12cc202840702da 0xbd43b24591895e)))))))) (q (q (q (q (q (q (q (w 0x1d961e383c9069e 0x1ee611c821d041d 0x20f61d683a30599 0x1cd425e81f30a4d) (w 0x2f41c9850f0c66 0xd6c3038407080a 0xe0c1c585c9069e 0xb4c16880671122)) (q (w 0xe3c203450f859e 0x226e05e8882912b 0xcaa44fc38f0fcd 0xbd4180832d0a1e) (w 0x143e30286390c7e 0x14442f48269107d 0x5d420280cf07ae 0x121428783c90906))) (q (q (w 0x1e7422784af104e 0xcf4323864b0c82 0xcf444a800110ae 0x127c32184210c7a) (w 0x20fe1e984048a1f 0x1e7244ac37d0f39 0xefc3e448a188c2 0x1f7c31e43bf85ea)) (q (w 0x143e28783cd0f93 0x142a451c4970a41 0x7d4227843910a2 0xd3c20384050726) (w 0xb4444883830b92 0x18fc17a832b059e 0x7d619e84670c72 0x165417186e30fb5)))) (q (q (q (w 0x22342bb85750aa6 0xda41c582cf1102 0x101c0818405014e 0x7d41e480cf067a) (w 0x143423386390c7e 0x127c321889f0002 0x2024287863d0c8e 0x37c1e341f58c7a)) (q (w 0x222c17f860706b6 0xcf424385908a1f 0x13ec31c863f086e 0x154e32586450002) (w 0x40c04380670a4d 0x12ea2bac735020e 0x14dc0c284d903da 0x15de302863f0ab2))) (q (q (w 0x15b41e784d70a25 0x12cc0cf84550aee 0xbdc3ed8471095e 0x1ed419e848705f2) (w 0x191420a86390c7e 0x191c32585530c86 0x10fa2a9c1f50c7a 0xd3c16784b90f46)) (q (w 0x40c05383870716 0x10540008765019e 0x1de425745778c86 0x14822cac44f0b23) (w 0x8dc0b046078932 0xe2c226802d02de 0x33c1718888805b 0xf2425785e903e6))))) (q (q (q (q (w 0xbd4234850f0c66 0xe0437082cd0472 0xb3c16d82d70896 0x12e425e81e5005a) (w 0xd3c2ca850b099e 0x215c415885500d6 0x1904203840506d2 0xcf430286390c7e)) (q (w 0x191431d84230aa6 0x431e864703ea 0x7d432286470aee 0x58631e889f0aa6) (w 0x582016c2d70059 0x147a0b0c63d1012 0x1254290416f89e6 0x9d404b820c83eb))) (q (q (w 0xe0623c823784e2 0x174030805b0fd5 0x70c0838191032e 0x121425a80a70906) (w 0xbcc17687fd0716 0x1082179c44f05d2 0xbb43ce444b893e 0xd2442244798586)) (q (w 0x190441684790b56 0x584000840b0666 0x1cfc2558518892b 0x16ac08e8637052a) (w 0x1f5431a450f8682 0xe2c1df80a705e6 0x1e7420882e90a1e 0x17a41e6864b08f2)))) (q (q (q (w 0x2114450842107ca 0x58424a83df07c2 0x612179c6410002 0x1ff2210c52f0a92) (w 0x1e74208850f090e 0xf34325864508f2 0xf8442283e50bd2 0x40b0849507be)) (q (w 0x2172179c2f30c82 0xf8c20583330692 0x217224ac16105e6 0xccc24a88450696) (w 0x58417983e30816 0x5860b080010752 0x9ca179c34f0711 0x7d4166438983f6))) (q (q (w 0x118c09d84f683eb 0x125619e884a8277 0x1e9a27bc44f0c8a 0x1f9c31e450f889e) (w 0xba41c14549871e 0x64413845539016 0xa0431a8191840a 0x91c31b88390a2e)) (q (w 0xd642a945778486 0x16561af84cc8aa7 0x20f228dc3eb0a35 0x192a31dc3590ffe) (w 0x18ec28d44f789ee 0x154c27b451b907a 0xe4c0a9857489ef 0x1724116822f066a)))))) (q (q (q (q (q (w 0x190c3198403080a 0x127c2bb888f05be 0x18e431f85931016 0x29c249864b0c0a) (w 0x13ac2678359070e 0x18f42a484f70a16 0x144c433800102c2 0x427b850b099e)) (q (w 0x58432585490c7a 0x13de147829e82a7 0x54c289c3cd0925 0x1f220a9c54902c2) (w 0x5840a984e710da 0xba436d41538002 0x5840a98723076e 0xa2c31a45498002))) (q (q (w 0xf9442980e90bd2 0xd6424983bf0796 0x142c267864b0a2e 0x54c39183b70a92) (w 0x20321dfc00102c2 0xd042d584110226 0x133c32583bf0666 0x1c8c1db85490a16)) (q (w 0x144c000816102a6 0x54c0b08723076e 0xf8c20543bf8002 0xedc273850b05da) (w 0x54c00081610e46 0x1405f4001877e 0xb0c27887a482a7 0x12fc10a84e482c3)))) (q (q (q (w 0x125c28e42158972 0x124e3be82cc877f 0x148a272c2ed0a15 0x134428b45138b42) (w 0x73c0e885368a93 0x11640a684408aa7 0x15d60678104829b 0x15de1ae80bb070d)) (q (w 0x126a2c9c4e9098d 0x12b415145ab858e 0x12d2302c4070a0a 0x1c840fa463388a2) (w 0x18d6279851c83eb 0x218231dc33d0969 0x9d231ec4dd09b6 0xeac1c5463f8326))) (q (q (w 0x9e60ca82788c83 0x190e22d845d10c1 0x191606b80d90a69 0x192e1fb83f30599) (w 0x9d2371c27b053d 0xdc4263472381ca 0xddc3c4437186f2 0x1df60ef82a68e7f)) (q (w 0x16523c4c20904e5 0x1e8e328860b0e06 0x80610084eb0991 0x9c2015c02b0715) (w 0x142a275c275012e 0x4ec3d247b5912a 0x884106413b8f3a 0x1f263e786b08f3b))))) (q (q (q (q (w 0x1fae1668377078d 0x82a3fec0950261 0x202e26684c70442 0xb72246c48d0a29) (w 0x20361c6838705ce 0xd64266482b86b6 0x131c11084cc9073 0xd64405484586b2)) (q (w 0x1fae18a87ea90a7 0x1aba42ac2d70599 0x7c411548578dea 0xbc4174838a90bb) (w 0x219e03181ba90c3 0x1d722a8c38f0aa1 0xb5c3f5486d83ca 0x1fae39c838d070e))) (q (q (w 0x1aa2444c2d70715 0xa14132488b82a2 0x51c3cc488f83ce 0x14ac2a581588f33) (w 0x225620a84ba9123 0x1752450c4330a39 0x12d2452c6530e1e 0x1b408348a78682)) (q (w 0x6ea455c0ad1153 0x222c32948ad82a2 0x22be1a085b49117 0xa54458c1cb0541) (w 0x22d602e81049167 0xcb245bc7e70ca5 0xa0413248b9867a 0x61429985569177)))) (q (q (q (w 0x16f40ee8682917b 0x3c0048570917f 0x75400448c18d7a 0x2430748c383b2) (w 0x592462c66b001e 0x23120b2c1c10946 0xd043c248c58026 0x14741be84f4918f)) (q (w 0x184a465c5211193 0x19f4004800f0026 0x13243168704919b 0xe161ad8384919f) (w 0x125e24b88c91145 0x23261e583150605 0x1474468c3210935 0x1c4e38988d38a3e))) (q (q (w 0x148446ac1ad0935 0x235e38982c706fa 0x23662d083c10a3d 0x132246dc21d04e1) (w 0xe6c2e148dd8b3e 0x141c26348df8c02 0xc7c07e4507870e 0x2032470c3f7081e)) (q (w 0x57c11c48e386ba 0x1d54106827291cb 0x23a626886ce91cf 0x23ae2e084d10b79) (w 0x16a476c4150cb1 0x1f603b807d063e 0x147c28e819511a1 0x103218fc22511b6))))))) (q (q (q (q (q (q (w 0x2fa468c3cd071e 0x70246dc387005e 0x76c0ad88ef80e2 0xd241a582cc82b7) (w 0x23ce22884b091e3 0x3aa47ac3e70a41 0x5fc23848f7809e 0x23ee07283c691f3)) (q (w 0x14240b982f108c9 0x119620a844485e3 0x884261809b041d 0xb0c163834c841f) (w 0xe0c17487f28443 0x1426199840a85d3 0xb1c1f8849b0a49 0x23fe0e984b291fb))) (q (q (w 0x9cc13a81930ff9 0x1ba61f286e89203 0x1cfa481c7950821 0xadc211473f874e) (w 0x167e15b859e8847 0x16ca2d1c1b10b45 0x2f447245b38026 0x125e09f849691cb)) (q (w 0x1f123d9c00b0f65 0x1d2c40b49058e52 0x5861658160902f 0xc7a45ec1271179) (w 0x10a4321431f827e 0x18f6215863c8c87 0x16ca30ec4290c39 0x19ac46245b3828a)))) (q (q (q (w 0x18b427c84c8918b 0x241e0af87b88c5b 0x184a484c4150881 0x1332485c011002a) (w 0x63409b490d8132 0x242c0fe8207119a 0x1b3422886d8831b 0x243e2a581549217)) (q (w 0x16c222fc56f08bd 0xa2c2a4456f8682 0x1b2422886d49223 0x3c00985629227) (w 0x230e0ec81d51186 0x2400780130b11 0x8ec12189158d82 0xe1a48bc17103aa))) (q (q (w 0x24c139491986ea 0x188631082729237 0x14823a7c13f0e9e 0x814467491d87c6) (w 0x1af426886c4923f 0x134446049218d82 0x3c00985890e36 0x9c2491c9210012)) (q (w 0x4ca492c1c10466 0x10bc004800f0026 0x24a60fd85b2924f 0x1082495c3410b79) (w 0x15042b0492d8342 0x158618983028a83 0x131a497c37d0275 0xd64017493186b2))))) (q (q (q (q (w 0x34c06885349267 0x24d6055853481a3 0x207249bc0e50791 0x112c241481d8602) (w 0x374137444b85ea 0x9be2a9856c81bb 0xe3439c82e70f1d 0x16ac27a478f870e)) (q (w 0x8942d5c8d31196 0x16ac0d888ca9273 0x24f617a83ca9277 0x1e0a49fc1f10459) (w 0x171a4a0c04d00a2 0x242ec800f0026 0x242c549438bb2 0x251635c8013001e))) (q (q (w 0x4ba4a3c18b09d5 0x18b24a4c0130012 0x252e121823f124e 0x2536326817f0cb5) (w 0x3c00980090e39 0x25460078016929f 0x158a4a7c6a7129d 0x1ad400780130012)) (q (w 0x25560a8885c92a7 0x23024abc17f0b2d 0xbd423948c18026 0x1e3c1e34959890a) (w 0x1b6a4adc359062a 0xcc24aec2e505d6 0x354423495f80da 0x2d405b812e92c3)))) (q (q (q (w 0x259605388a892c7 0x14ca4b3c0ad0ba9 0x354133406580ca 0x10d4218850a92d3) (w 0x25b624388f892d7 0x4744b7c1dd054d 0xad415f881692e3 0x63c37d4973856e)) (q (w 0x25de02f810492eb 0x20c24bcc3cf0ad5 0x154c2ce4831851e 0x25f619e878492f7) (w 0x25fe1e983cf0ad9 0x25e23f2c3970fc9 0x8c0ab497987a6 0x26060c9827082af))) (q (q (w 0x11c24c1c0d90a4d 0xfcc4784985890e 0x1f444c3c411081a 0x25e409a4989906e) (w 0x263606786e89317 0x149a4c7c0b10a4d 0x264606b80d900d6 0xa8a4b4c28b12d1)) (q (w 0xd0c13749938386 0x40c12f822c932b 0x15162a2852e932f 0x27a432c0cf10c9) (w 0xdec07e409f86de 0x103c1da88f081fb 0x2c4083436f881a 0xed60a4822a86f7)))))) (q (q (q (q (q (w 0x26660de80ff0461 0x14bc4c1c0d71305 0x2664144814f0292 0x5261358265111e) (w 0x11020a7c0af131d 0x474153441b8836 0x263e0e3863c911f 0x1e5a4cdc7970821)) (q (w 0x2676207841107ee 0x267e2978543082d 0x12ea4d0c08506a1 0x163409a841709aa) (w 0x26961f3851e9347 0x82a032c06900c9 0x1942c649a78136 0x14cc4d149a98832))) (q (q (w 0x127c211844c9357 0xae42c1839e935b 0xb4419c832a873f 0x160e2bc856d05f6) (w 0x21fa4d7c4151309 0xdac27141fd83fa 0x20d2271c5010a0a 0x1b40dc483587ca)) (q (w 0x26ce1e688969363 0x1e5c4dac7cb11e1 0x1e5a4cec837133a 0x4641b749b78692) (w 0x1144182850086df 0x17fc26886029373 0x7e62ae81f89377 0x3822aec6f90371)))) (q (q (q (w 0x14f406d40e18326 0x33c3eb40db8a5a 0x4a404381f88a7b 0x26f6454800083f3) (w 0x214cc5410531 0x1ac06d45418396 0x3c4a449bf80ce 0x1da425e4949828a)) (q (w 0x1d2e3a586bc9383 0x2302310c62104e1 0x18c2de48c18d7a 0x271637e80009387) (w 0x146028847b1109 0x1f7a23dc06d065d 0x2524138488587ae 0x15b24e4c5b3138f))) (q (q (w 0x6f21e8c3d507a2 0x6f24e5c127024a 0x35408249cd828e 0x6e24e8c06d139f) (w 0xa84036810504c2 0x27564e785ee93a7 0x25424ebc83112fd 0x1b424a8c0090026)) (q (w 0x274c000475f8ebe 0x14ec05945418a82 0x14ee32184b48167 0x15fa084c0cf0211) (w 0x4e00780090026 0x9d22bfc3ef0a41 0xe3c17949d381d2 0x27660d5894885e7))))) (q (q (q (q (w 0x1e324edc1511211 0x1b1c36989dd89a2 0x1e3436849df8da2 0x1e3433949e18d8e) (w 0x22bc3c249e38cda 0x16d436e88c693cb 0x43442f85f493cf 0x16bc06a85a693d3)) (q (w 0x234a4f6c1cd13d7 0x1f52277c13f09de 0x8ec48a49ef814e 0x78615381df03c2) (w 0x22424f8c1110ef9 0x12d40dd845d024a 0xe6c3394891839a 0xebc49489c693e7))) (q (q (w 0x25462db8950938f 0x27d62f1839b0db1 0x18024f9c9f30b99 0x170a4fbc6d907ae) (w 0x1f0446049f9910a 0x3e41bf80a293f7 0xdc440b49fd81ea 0x1c141bc86da93ff)) (q (w 0xd6446784cb088e 0xb1c1be89049403 0x20241e342c78e0a 0x8ec2d9894a86fb) (w 0x27cc3ea88de9407 0x64411d894a940b 0x247c224841e9297 0x4ca3d4c7a90486)))) (q (q (q (w 0x1d42503c0bb017a 0x1eec18a475181aa 0x18c44fd89149413 0x8e404d87ea93f7) (w 0x1ee411c80970f72 0x1b443af89ae8fd7 0x1d7e36c86d50d96 0x11323a7c1fb0e9d)) (q (w 0x1cdc16d888305e2 0x9d41018233031e 0x22a20c7c0cf04e6 0xe3c036833d1052) (w 0x240b148298fce 0x21ec1de48838b66 0xe1c1c682e7088e 0x11de23b852090f7))) (q (q (w 0xe1c1c682e70779 0x12641ba8904877b 0xdd628f852109ea 0x24663b6891909e9) (w 0x11fc0fe823f1291 0x1bec1d784a50322 0x7f61e085208323 0x11fe48c878f0a3d)) (q (w 0x1ef413981ad03f9 0x78a0fec2050df6 0x14ec25947bd8362 0x282e24388f28a77) (w 0x216a474c48711d1 0x1b243638a0d89a2 0x10543b24a0f8d9a 0x27de4fb87de9423))))))))) (q (q (q (q (q (q (q (q (w 0x9d2009c5f90025 0x134437a4a138f76 0x8e422488ce942b 0xd6416389308893) (w 0x25cc09b8a02942f 0x16662cc823f0486 0x1dc03d82ef0069 0x1de0d986de806b)) (q (w 0x246a03dc6b51185 0xfc428f48c3812a 0x11e6162847887e3 0x108222fc42908bd) (w 0x49c4964421824e 0x24b608589889237 0xfc23abc1290ead 0xbac23c43f189da))) (q (q (w 0x11e608d89e885d7 0x12924c4c1ad1291 0x228444149e98366 0x1aaa450c919047e) (w 0x27943554919890e 0x1bfc077851493cb 0x6b42d54a19890e 0x1aa250dc8cb04ea)) (q (w 0x247250ec6ab093e 0x81c47b4a1f835a 0x23de26683c70786 0x1b3a284c3cd0a11) (w 0x1f02510c6710e02 0x80c06e48d191a2 0x14143e0890a81bb 0xfcc07e840c9447)))) (q (q (q (w 0x28963ea860281fb 0x147a513c7d10821 0x15aa514c40d0eda 0x28ae3fa813507b2) (w 0x1bec15381ab138d 0xf8c2074a2d8476 0x28c61f1872c945f 0x4c2519c4a30001)) (q (w 0x1c40904a358406 0x9d407480e5026e 0x28de0c58947124a 0x28e62828a231225) (w 0x283e366828b141d 0x1d3451dc7d30b71 0x177c48885e2947b 0x12840004a3f8b86))) (q (q (w 0x169442f85c29483 0x29162cf891e9487 0x1fa437b81110bf5 0x14243c046f7880e) (w 0x1bdc35445099096 0x1f9c35746f78d9a 0x1ac450586aa948f 0x1032524c6a90d5e)) (q (w 0x28343554a4b87ca 0x1402526c6ad0d62 0x1ac42688a4f8dda 0x17c50c810494a3) (w 0x13f436385b90bf6 0x1402529c91308a2 0x294e52984b111d2 0x294c48588a70b81))))) (q (q (q (q (w 0x16f448988a694a7 0x294652886ae94ab 0x114435a4a578d5a 0x245449188830a02) (w 0x41c06780a7104a 0x8ec11f806d020a 0x18b2412c001094a 0x252c102841f0e9e)) (q (w 0x204a412c825040a 0x482409c2b1057e 0x4860c582a70e46 0x70c03d8a0b1289) (w 0x254a03dc1d503b2 0x766491850108a2 0x4841cd811113f1 0x7641538a3914ae))) (q (q (w 0x209411d807b047e 0x8d401580728243 0x62c13a82710092 0xa9c4928121023a) (w 0x62c51c838f00f6 0x209411d823f03b2 0x41c167884e8057 0x242c02e8415087e)) (q (w 0x249436b86d30d9a 0x7640c5802b03aa 0x8ec4128a39071e 0x2ac296402b847e) (w 0x155408281070102 0x2494021818500ba 0x6740c587cf08e2 0x245c48a8415090e)))) (q (q (q (w 0x1b6436585e10da2 0xac36a862b0d3a 0x6cc12d823b047e 0x128420f891f104a) (w 0x1144484402b904a 0xae120802a80e7 0x1ee0d9807b0ab5 0x17ea090c6ef0ded)) (q (w 0x294a296c66d141e 0xe3c0ec8a4b03be 0x44148a491472 0x70c11f823b00f6) (w 0x245c3af407b854a 0x292a03dc02b00f6 0xa2c4dd4555822a 0x295c20881150a12))) (q (q (w 0x19c4257839b0666 0x134447485df0d9e 0x14262808a39071e 0xb3c4dd89ef0715) (w 0x105452b87ed0aaa 0x1b5c369867513ea 0x90422885010a12 0x14260158a39071e)) (q (w 0xe3c37785550a59 0x9040158a390a12 0xdb426c871e8a13 0xa2c3fa85150622) (w 0x15ec26c888686db 0xc444bc8735026a 0x1ebc1a38393080a 0xa9c2df81150d5e)))))) (q (q (q (q (q (w 0x114c1b6860113e2 0x1afc34e862b08aa 0xd1e0ce8415090e 0x11bc1a383231095) (w 0x1b4448a8487082a 0x1b6436585e10ce6 0x8fc03d85090daa 0x1ee015823b0482)) (q (w 0x17d2191c4cf1261 0x1842e0434791be 0x136608a812086db 0x1ee03d841f142d) (w 0x142633884d113c5 0x134447581cd14a9 0x1d344bb85b88a5b 0x474296850108a2))) (q (q (w 0x1ec520882914ae 0x263c257452d8056 0x1b943738501096a 0x24442fd455588a2) (w 0x28fc1ce85550d92 0x10442068333079a 0xe3c120882914ae 0xac29685091472)) (q (w 0x142439780008a13 0x8fc11d852d03b2 0x142642f85c083b3 0xccc42c452d823a) (w 0x1ac4296855b8822 0x1b5c511838f13ea 0x76448586750c06 0x106a0ecc2410056)))) (q (q (q (w 0x15ac29b858d0296 0xe741ca84dd0ada 0x1c340ce8501104e 0x175437686890c2e) (w 0x4840a5c6a5129e 0xd6406787868243 0x1b40838105014e 0x48623384b70242)) (q (w 0xe7420883330aa9 0x199c20dc70d071e 0x1aa234ec66d0b9a 0xd54166414b8296) (w 0xccc2aa82df0fe6 0xe3c2ec84110636 0x28aa1aac70d0836 0x116c26d84dd0c7a))) (q (q (w 0x106e282850308ba 0x137431e81c70a75 0xccc1e685170fea 0xe741ca8411081a) (w 0xa2c0ce841b071e 0x1acc2fd89530bb6 0x106e1aa861f0d22 0xd6440787950fe5)) (q (w 0x1a7420d814a89bb 0x90411d84670242 0x20a44b984b7047e 0x1ec0ec84a10002) (w 0x226426e41218056 0x19d430186b10a5a 0x25cc41481210d8a 0xac0ec84a10002))))) (q (q (q (q (w 0x13442ef412180f6 0x28e452b85010736 0x45408684d908a2 0xe6c397894283b3) (w 0x106e41480011472 0x295c26cc38f1495 0x4840ec841b1472 0x76611f82410476)) (q (w 0x27d452b81150ab5 0x242c1208505071e 0x27f20ecc12103b2 0x238220dc5770aea) (w 0x106c3ca83f7011a 0x16e40d7806301fa 0x1ad44a989f1054e 0x8ec000897306aa))) (q (q (w 0x454250823f0482 0x8ec120823f0296 0x20a425b812108ce 0x1ec0ec84a10002) (w 0x17040e188a680c7 0x8fc50189f1054e 0x1b1448586b1022a 0x1284000882900c6)) (q (w 0x18e03d812103b2 0x180425089d10001 0x18c015867300f6 0x20a425086488057) (w 0x412046c1150d5e 0x20a4357805f131a 0x27c439785bf0002 0x23411d823f122a)))) (q (q (q (w 0x1a7c360807b0056 0xa5c29b402b80c6 0xf642b68709149a 0x674424839d072a) (w 0x253c24384d10f82 0x1a9434486170baa 0x17e35585f50d5a 0x16ec4758a190b4d)) (q (w 0x7342ae40638b7a 0x1b408280cf00c6 0x20a402f811d00f7 0x17e11f82410476) (w 0x2a405580d31121 0x170408387d30682 0x180c2f1811d00da 0x20a402f86b10d42))) (q (q (w 0x10dc11382410002 0xac251802b093e 0x199c1458a4c80bf 0x23624f86b10bea) (w 0x1f0403a80c10bb9 0x18c5108341118e 0x18e036810513da 0x22a203ac1cd118d)) (q (w 0x1424301406380c6 0x127c031c0630cea 0x20a4120808d023a 0x128c02f802b0002) (w 0x25d42cc405f8056 0x2f405d862d124e 0x128c3d4823f0e9e 0xf0a046c49f040a))))))) (q (q (q (q (q (q (w 0x111c1c640c186b2 0x28041638235098e 0x17c069c49f06b2 0x29c0c7405f8056) (w 0x18c42e087e30fa6 0x411f823b00f6 0x1ee015849f0846 0x10341e688490c61)) (q (w 0x248c4a2894f071e 0x20a403d877d13f6 0x17c015849f0002 0x231203dc23f0476) (w 0x77c00989450ea2 0x411f823b054e 0x4843be86308243 0x90411d805f00c6))) (q (q (w 0x127c03d8001047e 0x231c2d7405f8056 0x34c02f40638cde 0x17e01584a30056) (w 0x20a435889e70d55 0x1ee08a81110002 0x6ac06e80e513f9 0x8ec12081e3035e)) (q (w 0x127c03d82a7047e 0x27ec26c894e81a7 0x20a406989f101bb 0x1ec11d823f0002) (w 0x17c015849f011a 0x98c22e89aa80f7 0x414280817d02ee 0x2ac05487010372)))) (q (q (q (w 0x2792046c4d1020e 0x44435886dd093e 0x20a402f802b022a 0x2342ee40ab8002) (w 0x188c34a86b70d9e 0x210c03680630e02 0x73438040638002 0x23636986750b82)) (q (w 0x421b806d00c6 0xac03d80ab0482 0x372031c02b093e 0x2ac11f88290476) (w 0x17c03189f10002 0x1e5444482cc80c7 0xd7411a80a311c2 0x1c144b984c7119e))) (q (q (w 0x2ec08489fc81a7 0x131422440dd814e 0x34c22380dd071a 0x78c0d7814101fa) (w 0x8fc03682410476 0x127c41489e5054e 0x23442180010056 0x4015849f00da)) (q (w 0x1b44218700811b 0x27c411d88c5128a 0x18c24f808d047e 0xac03d80010156) (w 0x17e01584a300be 0x474031c0750b7d 0x127c03186d080f7 0x1b4403d81e10c92))))) (q (q (q (q (w 0x20a43578649093e 0x17c01586d90c92 0x11fa015c02b0946 0x2624138823511b2) (w 0x16ac46581390932 0x17e1d7874f1436 0x8ec031c23f138d 0x17e015805f092e)) (q (w 0x1c7203dc02b0322 0x2362b185890fde 0x251c046800b146d 0xf8c1ba408d8092) (w 0x2624492808d0157 0x232c4e38a1b090a 0xa9411d8241047e 0x23603d802b075e))) (q (q (w 0x234153823b1275 0x236015807b0942 0x107c43f818b00c5 0x23425082050df6) (w 0x2282031c02b00f6 0x129424b823b12ca 0x4a03dc02b0002 0xf8c47b401393a2)) (q (w 0x133c280408d86b2 0x1abc4a786ed077e 0x10cc2d984c881a7 0x3761df851d124e) (w 0x4261f184770119 0x8ec11f80d3022a 0x18c0008829094a 0x23c2090c02b00f6)))) (q (q (q (w 0x103c45187bd028a 0x34c08483f90a42 0xa9c06e843509da 0x8fc252823b1052) (w 0x18c000807b0242 0xc1437a407b8056 0x376120894281a7 0x291c3f3870d0d51)) (q (w 0x48612085cc8213 0x1f5420a80a70acd 0xe3c1a385df0bba 0xb3c0a38746828b) (w 0x5de05387e28297 0x10fc2d282cf0716 0x17740a284150222 0xe3c22882410bbe))) (q (q (w 0x90437741458736 0x4241cd8121028a 0x486031807b0942 0x51606783ef0ec9) (w 0x29c3ea81030bea 0x105421f82cf0716 0x1aa435586ed0d5a 0x4241c781210cce)) (q (w 0x18c015807b0942 0x12fc3cc84448243 0xe1c1c5834f059e 0x40c0a28a0482fb) (w 0x10540be80a70172 0x1b2c36a86d10d5e 0x1ec25080630242 0x486084838f0056)))))) (q (q (q (q (q (w 0xd6441c8235070d 0x1ec250841f0242 0x372090c109071e 0x8fc2a389150736) (w 0x424090823b0e5e 0xaa06ec07b0366 0x47408a8a3d01a6 0x16fa069c06301ba)) (q (w 0x34c339860110be 0x37408e811500c6 0x102c199859081a7 0xe3c06e845107c6) (w 0x5f2084c02b01a6 0x105406a8103014e 0x1b5436886730c02 0x12840318a3d0212))) (q (q (w 0x37408e811500f6 0x45404680d3071e 0x1ec250841f00c6 0x1032031c0dd0056) (w 0x1144282838f07c6 0x1cbc11f8953122a 0xac03d80630476 0x13041c6406381ba)) (q (w 0x1c4c0fe8447140e 0x1bec139804d0332 0x18c24f805f040a 0x51c3f5405f8056) (w 0x1b445481bd014e 0x20a4333817f0d4e 0x227443d407b8002 0x1ec120806d06b2)))) (q (q (q (w 0x17c0008829143a 0x1ee0158063086e 0xa9c49d823f1459 0x2ac46240d38476) (w 0x4144f681b88157 0x376000806d02fe 0x3742fe885f0b75 0x127c11f80ab01bb)) (q (w 0x47411d811500c6 0x42602f807b0056 0x111c0278a070719 0xf8c04683c70786) (w 0x17c084808d86b2 0x1ec0158063022a 0x4261fc8a2880bf 0x424009877d01b9))) (q (q (w 0x8ec03d823f0156 0x127c02f80d30002 0x1e52009c02b00c6 0x1482055c521063a) (w 0xfe420782a70b46 0x17c0698013011a 0xac031849f00f6 0x2402009c0630946)) (q (w 0xad4409402b8126 0x10540be405f8576 0x27d44ee85de80c7 0x1ee51c839b0dde) (w 0x2ec26583790779 0x2361ae8577040e 0x18b2069c6fd0c25 0x8143d5841f0712))))) (q (q (q (q (w 0x1ee1fe807a81bb 0x406987bb01b9 0x29140468163014e 0x4c1fe807b040a) (w 0xa7427b855280f7 0x17442e788210ada 0x27d437885d70b8a 0xe6c1c8839713e6)) (q (w 0x1ee009807b0fce 0x2e41c3889302c5 0x1bf4343868309a2 0x1cda046c001071e) (w 0x4c04640d38172 0x1a0a046c7e700f6 0x37633f868713ba 0x1a64364826f11e5))) (q (q (w 0x134447488210c4e 0xe5c1c8842d09fa 0x48648985008213 0x27842a9897f0dfd) (w 0x4ac15784270546 0xe1c1a781210972 0xe3c27b81090172 0x2e40314109872e)) (q (w 0x42436686d70da6 0xe3c00984a101ba 0x18e03d87e7011a 0x23611c809b0f71) (w 0x1ec206ec469087d 0x18c3f3838f0172 0xe6c3f3406380f6 0xcf423d407b8b9e)))) (q (q (q (w 0x4ba084c38b059e 0x48613a82730406 0x400986fd00f5 0xe3c084407b8172) (w 0x1ee000807b0fce 0x1f9c084c38f070d 0x171a04cc0930132 0x4220a2c0930172)) (q (w 0x52c3dc416386b6 0x2e44ad817d8716 0x1f9c1c7839b0b9e 0x63e006867d0cfe) (w 0x64605380b91409 0xa8c10c897b09c5 0x1ee425b8501053e 0x1d1c3f68147084e))) (q (q (w 0x1f320d5c4510dce 0xd642ee85df082a 0xf1c17a8301069e 0x27cc1f781030792) (w 0x64605380b90322 0x6ae1c582cf0355 0xe3c006850d0322 0x26cc37041918736)) (q (w 0x2e41c582cf0fbe 0x1f9c1c781910dde 0x18fc009818f07fa 0x5f203dc07b00c6) (w 0x1f9c1c7810906b2 0x3433f8103014e 0xe3c16a81aa82fb 0x1d0414f418f8e1a)))))))) (q (q (q (q (q (q (q (w 0x33c0be818f01c6 0x14340748013001a 0x482031c07b00c6 0x23202fc3fd00be) (w 0x15dc084838b0296 0x34c2e3407b8176 0x1c341c7839b00f6 0x1bbc05c816280f7)) (q (w 0x17c03d85630fce 0x1cda02fc06307fa 0x158c386839b028a 0x17e031805f0132) (w 0x1922031c3ef078d 0x17c00986850dfa 0x1a7c090407b8c7e 0x1a1203dc05f00f6))) (q (q (w 0x23633980130e2a 0xd643688a110da9 0x1b641e483c70602 0x1b2c3ef83cd011a) (w 0xd203dc05f00f6 0x81c2ca408d8246 0x34e05d882a8133 0x1ee02f807b0b12)) (q (w 0x1854300412181d2 0x4c34281458ce6 0x1ec02f812101c6 0x48407385888243) (w 0x5120a5c07b00be 0x4842c4814b01be 0x1ec009805f0d0a 0x4a409584be80bf)))) (q (q (q (w 0x1a1c1eb85ee80f7 0x48604b890c81bf 0x25aa094c3770fe5 0xbfc1e141458752) (w 0xad415883828297 0x5f6175834c82c7 0x24120c7c35b0ee9 0x32446d414b8296)) (q (w 0x64649787a48193 0x6ae1d0872d03e9 0x1e020d7c1d31065 0x58c42a41bd852a) (w 0x6f433a41d98db6 0x786172838283bf 0xadc15a80151015 0x24604880a283c7))) (q (q (w 0x2920fec8410eb9 0x47a052c0cd0446 0x2b42ec40b98172 0x2b43f140cd8cae) (w 0x44c2e685af0407 0x13f44254207821e 0x88e19e88111092 0x16a211dc34b0821)) (q (w 0x25ac3d2423f812a 0x9be45880008483 0x1eca145c34b0fe1 0x8b432742a585b2) (w 0xb1e05e86ea856f 0x175211dc11d0475 0xc7632982ff908e 0x1c821a3c11112dd))))) (q (q (q (q (w 0x7342594355874e 0x1b43b043758682 0xde61a7880686ef 0x66602980590331) (w 0x26c21c1c9190d61 0x64c097438980ee 0x4a61b981288737 0x26c21b9c7df0ccd)) (q (w 0x128c4de43bd8396 0x239405d812e877f 0x1c943bd43f78472 0x111609f82368837) (w 0xe4e1c983990ad9 0x17fa224c3e30ff5 0x118a23bc6d7052a 0x74c2de446390c2))) (q (q (w 0x125e054853488ff 0xcb44bf80410a69 0x2242b24499880a 0x20c414f408986ca) (w 0x130612388c08967 0x2a4061807f0205 0x94412588c080ff 0xf6e2c383da8993)) (q (w 0x1a1a26cc17f04d5 0xb3c23d44e389a2 0x13f620a86d089db 0x2522284c1bb0001) (w 0x290228bc257049e 0x44c206452d80da 0x21cc1e1453b87f2 0x4400a80168a8f)))) (q (q (q (w 0x5e3a284bc8023 0x19e433386150be9 0xa2e1dc828a8aab 0x14c21dcc36f0e42) (w 0x8ac11782130106 0xa8c0e881cf053e 0x4fc27988d28a63 0xd0e1a1840489e7)) (q (w 0x41408380b101a1 0x16b442f85ea8ab7 0x10322aec11d022a 0x1fb433f45658f3e) (w 0x740bd87588aef 0x40c08282690076 0x197c386865884d3 0xcec19b856c8b13))) (q (q (w 0xa9c0b889d8866f 0x69c10b87588677 0x1fc061816b0036 0x6e08380c50546) (w 0x6aa03fc2810a31 0x168413940c3874e 0x3161f1851f078e 0xa7a0b5c4a300bd)) (q (w 0x284a00dc0390036 0x64c50941ab814e 0x14660f8826a842f 0xaac157846f0d29) (w 0x99c13d852e8b23 0x1d5c11680ff029e 0x39c31288c88b2b 0x1d243544599801a)))))) (q (q (q (q (q (w 0x16ce1fa86068b53 0xd22e2c33d115d 0x19f201ac00500aa 0x105423845c78dfa) (w 0x17461a0832e88e3 0x1f3a2ebc0610b59 0x2644081460785ea 0x22543414625820e)) (q (w 0x1e231ec6810cfe 0x111424d40338066 0x13c44d2464991aa 0x2ac51744f18586) (w 0xd4c3e240ab881a 0x131e27384c68cfb 0x13c2069c00701a5 0xb0415244f18596))) (q (q (w 0xd609c8034854b 0x1ed234ac1630fe5 0x58c174469d92d6 0x1a861d788f485d3) (w 0x222094c2c30251 0x25ac09d4089855a 0x6464b581908277 0x13c2156c3e70a8d)) (q (w 0x13ec02f44f1857e 0xa9616282a48a8f 0x28e2094c2bf0251 0xec449946dd89f6) (w 0xe400f81f88dcb 0x92c086833a8073 0xa26144848c83f3 0x2722246c06112a1)))) (q (q (q (w 0x90c00946eb875e 0x1ab42d484408027 0x8fc26542438d52 0x1bc613a880a847f) (w 0x1bde329876f0ba9 0x1332382c10d0e5d 0x9d21aec35d0412 0x1aba384c1410676)) (q (w 0x1bbc3f3471f949e 0x16d445788188e6f 0x17b414a86748e8b 0xb1c09b46198c32) (w 0xb1e1808862826f 0x1ff404981330999 0xbc1808387078e 0x25fa180c0c106b2))) (q (q (w 0x1d2620184070672 0x24ca3a7c2e312fd 0x1e544da4751871e 0x1e4a3abc8371206) (w 0x14ee1fc853b0f5a 0x1a02225c1750895 0x18cc34247598546 0xa8c34146338cfe)) (q (w 0x17e42f987208ebf 0x1f542f5476587f2 0x124c3cb81368eeb 0x16cc0a0872901d2) (w 0x14840d6827509d6 0x228c2d987c4826f 0x14840d682710b42 0x147c09b84f5057e))))) (q (q (q (q (w 0x1bea09bc3e3027e 0x231a09bc137143e 0x238a0d6c5b100ee 0xc3c23742bf800e) (w 0x10543364307860e 0x23b432d430f8cde 0x1e1e10185bc8927 0x9e20c4c5570311)) (q (w 0xa2c3cf42798e06 0x101c42b86a88f27 0x1aac2d487c88f33 0x1b3414a85fa8f4b) (w 0x1b5c50586ce8f53 0x241a3d5c6c90daa 0x1c400047ad800e 0x1ebe4ff802e80e3))) (q (q (w 0x100620084a710e9 0x8b23d9c7c10c01 0x84c2f5875d1342 0x69c2f785370026) (w 0x105c42d87851062 0x14043c6845d110e 0x25e439a858d0af6 0x1ecc1cb83ff12fe)) (q (w 0x17942fb83cf07a6 0x17d430084d10be2 0x190c10989a287a7 0x1344280878d08ba) (w 0x21d4247856b0922 0x17c42f285f70a92 0xe5c1ffc4d11092 0xf4c2fa86010722)))) (q (q (q (w 0x123c20084fe891f 0x180426885f507a6 0x100622d850087a7 0x14bc2a1878d082d) (w 0x84c2f285f710ee 0xffc1b184bd0972 0x152443a84910802 0x180426888490f66)) (q (w 0xa8428881ae8427 0x46c2d385ef03a6 0x84c1e988d10232 0x80c2d342a18c02) (w 0xc244384363823a 0x13dc2a985730ada 0x17dc1b185ef0546 0xe741ca85f10bca))) (q (q (w 0xccc20684d10f1a 0x84c1e685c30816 0x180415087c1071e 0x128c2f4421387a6) (w 0x17ac00985ef0dfa 0x13443c685fb0426 0x165c4d442138c02 0x1062150c17f0e02)) (q (w 0x4d42a180650ec2 0xa840e281c70a5e 0x1bc2032c17f12da 0x74c34041c586b2) (w 0xea420841c78b76 0x7860f086948543 0x1d5a1b1c7150ce5 0x264c0e043958226))))))) (q (q (q (q (q (q (w 0x6e64e181b8873b 0x14ec07e805911f9 0xfe4207883711e2 0x44c23f868280b3) (w 0x22ac2ef40fd822a 0x4c32e811b07a7 0x1ab440d83ca87ff 0x26c04b864707fe)) (q (w 0x1dbc2ef409b8b7a 0x4c32e87090992 0x25c04d81ff03ca 0x45c3be84c8812f) (w 0x2b445486468137 0x26c009865d0bbe 0x8741064097812e 0x25e1398013012e))) (q (q (w 0x191c4bb809b0b79 0x26c06780968137 0x4c387865c812f 0x1efc3cb409b8bbe) (w 0x25c04d41ff881a 0x26e126833a812f 0x25e323806d012d 0xda418482e10e69)) (q (w 0x1f9c45c87df08f6 0x4144c1806d067a 0x189c03681070162 0x4c32e86bb0d32) (w 0x25e32380970ce2 0xcee08d83ab0819 0x1b3c0dc844b0659 0x24ac03a849d039a)))) (q (q (q (w 0x1b5c20885bd1386 0x1e7c1f187d10516 0x1a6c08d833b07c2 0x25c35683d30d7a) (w 0x25e32380130cba 0x3ea0dcc3ef126d 0x225c45c405380a6 0x1bf432340fb879a)) (q (w 0xf2a04bc0970d06 0x25a145c57510e6 0x144290433b8942 0xffe056899687a7) (w 0x85e0538217012d 0x25c34d802b0ae1 0x1de4239402b842e 0x1f7c1e683c905ea))) (q (q (w 0x1b3c0538103019e 0x11ca10bc1ab02ea 0xf2436b82f5090e 0x1f7c06783cd042e) (w 0x5d436780a70206 0xc4c03c41ab8356 0x6aa03cc3030632 0x40a0d5c0970942)) (q (w 0xe634c81070072 0x4741a3877d00f9 0xa6c04b85bd117e 0x14013802902ee) (w 0xa60d586ad0056 0x9d438982350f39 0x40c067800704e6 0x1e19d802b014e))))) (q (q (q (q (w 0xea442583530a1d 0x121c23983251192 0x1437c86cf0dae 0x29c08180cf020e) (w 0xcec0d586ad0056 0xdac19b402b800e 0x1b7442585010aa6 0x1b543d5891309ee)) (q (w 0x1c36b84a30056 0xcec36780290d06 0x25c35d86990c4e 0x1af407e8058800f) (w 0x4dc22240298d36 0x13042d5402b8316 0x8b20d5c8d3044a 0x197429880ad0072))) (q (q (w 0x9fc146802b0356 0xa42ef85ff0e86 0xa8c0e985bd0772 0x1af435d86270676) (w 0x702014c0970d36 0x125c1c9403982ea 0xb8c06e87da8357 0x1ac08181ab073e)) (q (w 0xbd417c83c9019e 0xb3c370832f1102 0xf3435d86990c4e 0x13ec203840506d2) (w 0x10e43f040dd8d92 0x85e24488810622 0x189c17086250e69 0x29c1b486bb0d32)))) (q (q (q (w 0xf2218cc0070ce2 0xc6437082f50f76 0xe3c06e838b014e 0x1b2410b83cd080e) (w 0x101436780970946 0xca444e838a81bb 0xc66234843f059e 0x29c00386250ce1)) (q (w 0xc6437082cf0716 0x244c10b87e10e6a 0x1aec34c86270d92 0xe5c2028369071e) (w 0x25c25184070daa 0x1e19d80dd0d9e 0x1a06ec4a3012d 0x192c23b4007867a))) (q (q (w 0x1ab434d86bd0e42 0x1a8436b4217800e 0x1a6c0e185a30f0a 0x177a18cc3330d9e) (w 0xc9608d811d0f0e 0xc6415380070d5a 0x103410b829e8633 0x85e34180070d5a)) (q (w 0x74c48989b70b79 0x1a6c35e87851096 0xccc06e80070d5a 0x1a0c3678217068f) (w 0x244c28242178632 0x1c35683b30daa 0x16f21d9c38f01ba 0x112e47884018de6)))))) (q (q (q (q (q (w 0x1b5c390840d0766 0x1ab434d86bd042e 0x85e18c8683000e 0x1ab434d86bd0895) (w 0xc643418221000e 0x8b443586708633 0x177c056884712c2 0x1ab408981190bfe)) (q (w 0x85e10b8319000e 0x1a6c35e879f0815 0xc6610b80070d5a 0x1a0c4b7892b0efd) (w 0x192c36b85ff037a 0x1af41e687210812 0x1c35680970d36 0x103a1d9c3190d9e))) (q (q (w 0x1ab410b83b3064a 0x6c0834325800e 0x4642ef80ad108e 0x1a0c15181d30b7a) (w 0xe3c1d9840f064a 0x1aec34c86270632 0x6e10b80070d5a 0x1b5c3e383950bfd)) (q (w 0x1a6c35e829f0052 0x85e20080070d5a 0xe3c18cc23b0f0d 0x1b2400386ad0e1a) (w 0x85c341801b01ba 0xece08d8a26864b 0x1a0c1d983190bbd 0x1ab400d82c1042e)))) (q (q (q (w 0xc6635e869b000e 0xecc2ef83250da9 0x6c16082170d06 0x1af434d80070d5a) (w 0x85c3cb8318842f 0x1c356801b0582 0x244a10bc6bd0d36 0x85c199884b05d6)) (q (w 0x6c36780dd0dae 0x16f40bb870a842f 0x1c356801b0696 0x1c1f186ac8583) (w 0xb041d3840a8633 0xc6400386ad0036 0x1b5200dc33b042e 0x1a6c35e87970e1a))) (q (q (w 0x37436480070d5a 0x4c3af4217871e 0xa7a160c01b0cba 0x1c35686830052) (w 0xa600d865d0026 0xa8c3e380fd0bfd 0x4c34180070d5a 0xa436b801b0cba)) (q (w 0x3f600386ad081e 0x1ab407e83e1042d 0x128436740fd800e 0x4c3418097068e) (w 0xa436b801b0cba 0x6f42ff40fd81fa 0x102c20883cd0226 0xa436b80070d5a))))) (q (q (q (q (w 0xb040e985bd01fa 0x6c32e80130d06 0x85e04b84a10d9e 0x17fc2b683d90379) (w 0x212c1b087cb08a6 0x12cc10b833311e2 0x74425085bd0d9e 0x1b5c07e82c103a6)) (q (w 0x197400986830052 0x1ab406e86c90036 0x1af434d8097000e 0x1e31386990d76) (w 0x6e00984a30c6d 0x184a014c2cf0ba1 0x25e00980bd0176 0xd3c1e482f50f99))) (q (q (w 0x6da06ec06307de 0x219a07ec9090952 0x13720dbc151039a 0x85e2ec85d3074e) (w 0x1c0fa8a150bc5 0x85c2f085d30bb2 0x176c1d083a7071e 0x169210bc49f0752)) (q (w 0x17643cf87bf00ea 0xdd42d240758ba6 0x1c8429087bf090a 0x174c2ec80750bc6) (w 0x173a03ac5c90bba 0x128c03a85c90dfa 0x17642e98795042e 0xd643954075874e)))) (q (q (q (w 0xc8c37a42c1800e 0x178410b841f071e 0xc6603a85db0752 0x13442f185b311a5) (w 0x1e541c786f5099e 0xea42f085d90ba6 0x1d42ed8319000e 0xd4c1564075842e)) (q (w 0xab64ae879e842f 0x170a18cc29f0b9d 0x178c18c829507ca 0x85a18cc3e30b9e) (w 0x78210bc5d30bb2 0x1b400084a3109a 0x1764478834b042e 0xc6420583330ba6))) (w 0x21780ea 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1425454),(1,14794586003383372562438),(3,1982578),(4,1026919682631073927),(7,1026919682631073931),(8,107212048482320),(9,1581239),(11,972841298904367127),(13,127005874454574),(20,13354803214),(21,9335142496114465693869),(22,8560329705974465634478),(23,14497235079),(25,62871559003791606865297543),(26,53199119357152700186869899),(28,792729752825872427),(34,6494024117452704669832),(37,14497112214),(40,15906463915),(41,8117274542246028517515),(43,6383294111765882896523),(44,626468390451578589096757665937),(47,1117019163707097185),(49,139102315061402),(50,170160127129874602330914981552477884923922),(56,79724190687278),(57,544998784011919398),(58,123709621993496),(59,105562780344367),(60,70729650618262991339077768),(61,7718191139),(62,435806883542358030672054009992),(63,563009333223759931),(68,2028471242300489109506482273075206),(70,37222278540427220030974444614789988486),(72,954879131560116373),(75,100615448510528),(76,133605830877331),(77,1121521664494231712),(79,10183021592041931055122),(82,534854175943384603354314457224),(85,9335079445721897255072),(89,14462490561363849658374),(92,7084373971557432877200),(96,16309256394),(97,9335110970919289036994),(98,1139547060267606170),(100,7969939295830637994130),(102,125906296438807),(104,15089733908563463725062),(105,15436538003),(109,163425615864559321056148537350),(110,626445115898937440784202817563),(111,9298023790046486437952),(112,102816082534539),(125,84668905660430),(126,34760639186070445586989094),(128,10133651470),(132,14094090329),(144,133605830647955),(148,15436849365),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(154,14905419600110310195234),(155,1139534413333717165),(157,76171514204267913521299656),(162,16711983329),(164,2535548808413768866215935795871778),(165,128657626120331),(166,544992186337779753),(167,14351864157160289263626),(169,819738705199775883),(170,10846928735012546469894),(171,10847144907794660253719),(172,10847144912192706764806),(173,788223404620783751),(176,1139547610359202005),(177,1769667),(178,55012618834602977764950150),(181,1116993324646973537),(183,139104932823221),(187,1237009),(188,2170465435547780508135207559380998),(190,9298280542511763652752),(192,68725986951197),(194,10994520702001000833034),(195,10994736874783114616842),(196,14905446625006609326090),(198,4929100957977402469016370397888576),(199,14765482131),(200,76171514204267913856876744),(204,8633859946850014077069),(205,1053944578930204810),(213,16617317561419301641822431885672923142),(214,7084198311377467080751),(215,7248289809),(219,56628540203025),(220,139101778436253),(222,563008783467946013),(226,8966135533405595713682),(227,1053947875585507377),(228,4362461201),(236,8966158076695587487948),(239,76169189306452799985762333),(240,126458334429393),(241,133603750527158),(250,76473229087284363116740802),(251,11289668611578937106450),(252,1026926829389455513),(254,8117261015502415618098),(255,616563056637863142515623067793),(256,1121529913046163637),(257,3691192337),(259,8301872591221211742263),(261,837769598330101906),(262,1089971177462849682),(263,134704335896755),(265,1116978477884399644),(266,112434676557185976996888658),(267,9335065916776509480984),(272,14295900304),(273,563016481056235612),(283,1089973926376145066),(285,1013428676904624273),(287,1099011913835561111),(288,1121530463070650568),(289,73148646198862627717513254),(308,17780452848009836217045239751548026898),(311,11677474876),(316,601709890642776143012215996550),(324,563013732276854829),(325,14093516814),(332,2515266397298923014271456770277404),(334,68723839295536),(336,136904298856608),(338,13490135175),(342,8966144564247773454530),(347,864791188308639766),(348,14499591248083033849922),(351,133606099042451),(352,1098999263008358459),(355,133606434644107),(362,1237018),(366,126457260597382),(372,128108541444306),(373,1135044011537080521),(376,1908953),(377,108861718208595),(381,1486246156249423882),(383,1008889885857603610),(384,1094503916833013954),(385,128656552321162),(386,16980385909),(387,58830449418317),(391,8634112156672665083962),(392,58830449516621),(394,14094540954),(396,1013431425079377944),(397,123709555318944),(398,1008906382290452506),(399,139100771754159),(411,1837523629186359362),(417,6510313549),(424,185823102918674),(426,9335079445721964552386),(430,133605830910099),(433,1116994970558857281),(438,138548129792015),(439,8412728728487013326993),(440,133605831155925),(441,123157785313338),(443,56628540203050),(444,118757322809415),(445,3691102215),(446,14094123105),(448,8929291613992276902068),(449,1135035763991093344),(450,118760544583827),(452,105562780327978),(457,123314123386405014953541657),(458,1026944423119003793),(461,7158178969948368552070),(462,788223404419432513),(463,297135835857880420980431011864),(466,1026940025743884441),(471,2072805),(474,30239925592105),(476,9335079445720152088721),(478,4362461226),(479,1892374),(488,123314123386407213708361757),(489,139102986526891),(493,15052975560844150145052),(499,1139536064882999490),(500,1026942224498704541),(504,139104530211029),(507,58639654561377445085495434),(511,33539064520729),(523,194620672491619),(524,194621209362531),(525,13087752348),(527,15705358563),(528,247605539200129040543652315146),(529,16242262243),(546,1089973926376087722),(548,139104932864208),(559,297137347494716228791800496162),(561,128108541051030),(562,517972787932479526),(566,20605488368702659740253697723727413314),(568,517973337956999210),(572,7121168376110976032785),(573,5369282607),(582,810742502202146831),(585,8634112154473641828406),(586,68726658236513),(588,170157800778008366903696169689291595825158),(589,130307833036972),(601,15089999657227778326562),(611,1139547611231699154),(620,481917599077490714),(622,73450914547256639574573250),(624,13724918087124272185396),(625,9298023770806375309376),(626,1121530462131069129),(629,12550750355),(630,13355319343),(631,139104530284725),(632,16980582613),(633,139104932937909),(634,1117027414004367540),(635,8389140533),(636,1135043461982617780),(638,9150638968851158327395),(643,1121529913046352022),(644,95660733153294),(649,9335169523761758757043),(651,1121521663084945561),(652,517946396431958042),(653,9335174031210213744834),(659,14351864145614343323654),(660,134698563895356),(661,14499438098204019736582),(662,1925135),(663,14315123789751604543522),(665,14942159955973048975366),(666,15089733908562725388294),(667,15089887040847405711394),(670,1269807),(671,14499591230488700059682),(672,11677474875),(674,10884029392041627942946),(675,1035928528602734689),(676,563016481593065532),(679,3350823),(680,10067058759),(681,15089887047994768236578),(682,1008911882130784352),(684,3350827),(685,15089733920108671377422),(686,8301904127963743871030),(687,3350835),(688,128656887865482),(689,1035908187906162790),(690,8412728726288393060512),(691,972859989864276066),(692,3318099),(693,14942313105852063088706),(694,15052993570294320398402),(695,105562780606528),(699,8486367031561879601216),(703,16980476061),(705,8275485592711739674375548742156298),(706,307039356319737415769300418588),(708,1117019163639611446),(709,1053922586415644778),(712,15704358979),(713,1121529913046376658),(714,136123914217843328727649065152279419633670),(716,15705006227),(719,1859759),(720,136355885244595),(724,8634112177563386011744),(738,15033565265),(739,15369502767),(744,4697759758),(747,100065222246415),(755,123709018079325),(770,66526963761217),(771,111608819703906),(773,819735405792378934),(775,837749804301860922),(777,864771402066083904),(778,4362559517),(780,1135009371148263485),(782,2454431560583041301546289728946210),(784,1053945129088696492),(788,133605831188693),(790,9298276039463032750258),(792,1135006073687965820),(793,9150620994032718315568),(794,139104932954293),(797,6980116528),(798,73148646198845036336513074),(799,102816082509963),(800,123708346933398),(801,309521583849251543470790049826),(802,15089733922307694616582),(804,8929291613443661979830),(830,1053963273379610818),(842,126458334429384),(846,9298280542513307295960),(877,16309223622),(878,1135040162440355928),(879,105564794388529),(880,6510166086),(881,4362559541),(882,136905506365575),(883,6980165667),(884,8412728714191080497306),(885,1139513522142937256),(886,1117019166458323040),(887,9150621011629736509529),(889,532497),(891,1008906382290452530),(893,133603213631658),(894,532527),(895,563016481593188444),(896,481917598943272974),(897,8965991420966902775942),(898,869290946961055897),(899,563016481123033141),(901,14027399318),(902,8121016408),(903,3691192334),(904,102266796662930),(905,139104597393579),(906,8389140539),(907,725165861937872960),(908,995401079087431744),(909,1134987379708313724),(910,1008886590141939808),(911,1117019166458413152),(912,9335079445721964413122),(913,12550750365),(914,107214867234971),(915,64080595611984007657504902),(916,1802435),(918,16980418780),(919,106114617548960),(920,9335079437474352136386),(921,16309330098),(922,14315123807345938333762),(923,9150621011629736509537),(924,1597590),(925,1139547611231699122),(926,1139547611231748312),(927,1026944424931434690),(928,8486340029205837258813),(930,123154966773834),(931,66527366266918),(932,15053106169082507100226),(933,15369650290),(934,1035930179346415643),(935,1010196854862999930253693624386),(936,16308559961),(937,136351657074840),(938,12550840474),(940,128655746220080),(941,481917598876090382),(942,563016481592983602),(944,463901001343385614),(945,563013732344274973),(946,1139534415615557660),(947,8264979077780931534899),(948,16980344949),(949,13557522579),(950,1117027414004408500),(952,139102986346675),(953,121510196371626),(954,819740898048262166),(955,517946946456313882),(956,16980344941),(957,1597594),(958,106114483224721),(960,68726658138172),(961,16309108890),(962,68726658039856),(964,133603213394067),(965,7084252354570109820987),(966,8121122919),(967,1026942225169875094),(968,14094508182),(969,8412728729036769140881),(970,1026944424662892738),(972,9150621011627320475728),(973,7084387452663326171179),(974,1103514961828012178),(975,1026944424931295426),(976,8634112159971199967296),(977,73450582312183234219262006),(978,76170960747899201392476234),(979,9298280542513307254996),(980,9298194926832661831741),(982,8929061901823173116039),(983,9298276039463032995975),(984,16309223574),(987,133605831123098),(989,1269782),(992,68727597850712),(993,136904298872982),(999,68726658187338),(1001,213009),(1002,3959660566),(1003,385050),(1004,116006262300722),(1005,59380540907593),(1006,7248551984),(1007,794716),(1008,7248609377),(1009,180241),(1010,8120967241),(1011,794712),(1012,68725987016733),(1014,66527366496326),(1018,563009333223710749),(1019,62870636635062723996123271),(1020,14832836705),(1021,136904298954960),(1023,15906521293),(1024,130307229155533),(1025,14026637416),(1026,13623754822),(1028,1810529),(1030,126457931284614),(1031,129207717478605),(1034,129207381934285),(1035,9298276039463033012434),(1038,129206710657163),(1039,14497226769),(1041,14831853648),(1044,794671),(1046,14496170001),(1047,127007687368839),(1048,123617277192009961460531234),(1050,123709018054801),(1052,16309305522),(1053,139104933011676),(1054,1121521666105114818),(1055,68725986951245),(1057,12953321521),(1058,16309305525),(1059,3691200537),(1060,68727262240860),(1061,68726658236496),(1064,134697892724818),(1065,1094498966748709010),(1069,68727262240828),(1070,63225878470694),(1072,15638012054),(1074,990855697413849115),(1076,12550619187),(1078,806213060897169490),(1079,1765467133854670854),(1082,563016481593196636),(1083,8121122857),(1084,12550815901),(1086,118760544854169),(1090,8389402653),(1091,1522280453443960916),(1093,8486511180284925698087),(1094,1486246156517867590),(1095,123708011577489),(1099,14765211723),(1100,133605763915936),(1101,127008090022023),(1103,1777761),(1106,1008906382290452494),(1108,385046),(1109,3691372569),(1110,463901001410535438),(1113,68723839197213),(1114,1171482),(1115,123157516845110),(1116,6510166030),(1117,562985691509047338),(1118,163425616307353245215308726278),(1121,12550594707),(1123,68726657777681),(1124,128656954572938),(1126,864790096045736000),(1129,139104597393580),(1130,130307833036971),(1131,139103926132907),(1133,972892980448002194),(1134,1099011912761753775),(1138,100617260753031),(1139,1089973926375932050),(1143,6494042137350181625991),(1144,8412728724089973784721),(1145,66527702081584),(1148,486447590205251631),(1149,120960373448861),(1151,59378997141521),(1153,8412728721890614984864),(1154,128657626120396),(1156,517972787999858726),(1159,14462490573459618586630),(1165,247606446115881703097323814922),(1166,16980476129),(1168,1135043461781430389),(1169,76171477310752275358351477),(1172,8412557571359201657000),(1174,8412728714190879137937),(1176,16376553698),(1177,16309223559),(1178,123615100178949695544115210),(1179,120959836577949),(1180,9335169528711037665452),(1181,9335169527061232910513),(1182,14094123083),(1183,63225878470678),(1184,16308854923),(1185,810742502202212376),(1186,1053941280395296874),(1188,1026919682631098536),(1190,8633913996085943459883),(1191,1008905284121591904),(1192,810742502202146832),(1193,1035926881885814886),(1194,517970585956311087),(1195,3948067134974747607087),(1196,130305751867434),(1197,133605964857494),(1198,16309166281),(1199,4966629423),(1200,32439284244505),(1201,873792346222944394),(1203,1008889885857603607),(1204,68723436568605),(1205,16711983320),(1207,106114617442449),(1208,123708011569297),(1209,138555110088899),(1211,3154329617),(1214,68726658179120),(1215,123315045737123898500644930),(1216,102816284008587),(1217,14351864159359312551942),(1218,68726658187306),(1219,68917073725751215135105169),(1221,20771215915288153484462606280588328994),(1222,8412728714191080497179),(1225,1450049),(1226,16617317549041412627748213487919570978),(1228,2029367053930761338907),(1229,75264044999732556740444320),(1230,75264044999724857205956753),(1231,262474119626695491017844785186),(1235,950361788171845811),(1238,1089998668676251814),(1239,563013182521401386),(1244,139103321399399),(1247,19949415999091713996111887),(1248,1139531659721982002),(1250,1425473),(1253,3154403342),(1254,91812375379982),(1255,3959660558),(1257,12550750347),(1258,864776894657552398),(1259,20771215915288153484462613428554760226),(1261,4243233079294842822703),(1262,68727597850727),(1263,9298276034515498328170),(1265,1117019163908276282),(1268,15705358383),(1269,837755302261776400),(1274,9298275989428407902297),(1275,1135043456009175137),(1284,14094540822),(1286,563016481593188412),(1298,1134992876326314006),(1304,16980418785),(1305,1892398),(1306,7158178974346951868550),(1309,126453501706266),(1312,1925166),(1313,702645114417668120),(1315,136354475212888),(1317,123709554950301),(1320,9298276032316072419424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575812,get4 s2575812 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575812 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1694199877911fd 0xc642e782170816 0x12842ee421780ea 0x74c0e487850002) (w 0x4250867c8393 0x23c41a485c31166 0x17640e485a5072a 0x85c2f185cf0ba6)) (q (w 0xc6403a840b0666 0x114424f85da8393 0x85e3c284b50bba 0x12842ed81b70b91) (w 0x72400985cb093e 0x25dc06780c48633 0x7342ee87850bc6 0x126a062c3190682))) (q (q (w 0x178c48e88010ea6 0x176c22883411096 0x1d406280010946 0xc642ee81c90026) (w 0x210c10b40c58bc2 0x104439083330bc6 0x176408e823b081a 0x85e0e480750ba6)) (q (w 0x178410b80c50b49 0x20041c08648818b 0x4c290883b02de 0x3140e4807507c6) (w 0x1e7c0bb8860842f 0x3142e985d90d3a 0x4742d2821700ea 0x230c46d41778392)))) (q (q (q (w 0x4c03a83590f62 0x250a0bbc1770392 0xab40be824d0efa 0x5dc208831b04a6) (w 0x72403a85d30bb2 0x102a062c217018a 0x103408e85a5103e 0x3160e48075018a)) (q (w 0x15920bbc11d1485 0x17641618221023a 0x5f60e480750ba6 0x5f4478882d0b49) (w 0xccc03a85d30bb2 0x104408a817682fb 0x72406285cd02fa 0x21c25f407580ea))) (q (q (w 0x5260bf8148818b 0x7c40f381ef00c9 0x20e400340658292 0x7c4432851882ef) (w 0x72649c88d282fb 0x79e0f981e902f1 0x7be15482ab12bd 0xf1a03ac0ad00e9)) (q (w 0x6cc310421787c6 0xb0e2668006855b 0x1a5218cc3e30e51 0xc8e15a82bb0752) (w 0xa0e14181ed04cd 0xbe60c182f908e9 0x1a192c62d000d 0x283434042bf857e))))) (q (q (q (q (w 0x1bc000433b8d0e 0xd262768000868f 0x1a1acc359000d 0x107400343618996) (w 0xe0625b84f486eb 0x108a1d0c703000d 0x131400343a7896e 0x83625b820c8767)) (q (w 0x1a1ecc4e7000d 0xd7c003435786ae 0x1006261800686bf 0x1a102c205000d) (w 0x824003440989d2 0x10763c180068413 0x1e9a211c4b70ed9 0x1edc003444b896e))) (q (q (w 0x11de40b800688d3 0x1a1f8c3f1000d 0x1b6c003447f8c52 0x124628d8006891f) (w 0x1a175c4b705d5 0x214c003437186e2 0x12764228006892f 0x1a09dc4b70275)) (q (w 0x1e8c00342018402 0x130e28380068983 0x239a262c789000d 0x1cec00344c9896e) (w 0x133646e80068997 0x1a0c6c18d000d 0x24c400344e79266 0x13b625b892089d3)))) (q (q (q (w 0x1a27ac4b71245 0x25cc00345078df6 0x144625b893a8a1f 0x1a28dc941000d) (w 0x256c003453192ba 0x150e41d80068a77 0x1b72277c4ef000d 0x13740034565896e)) (q (w 0x15c644c800689bb 0x1a04cc099000d 0x30400341218242 0x7660ec80068183) (w 0x6420f1c1e3000d 0x12dc4d64191896e 0x8de25b82368ae7 0x1a263c4c7000d))) (q (q (w 0x12dc3ce45758e7a 0x163625b86488af7 0x90a2cbc4b70c79 0x1b940034243896e) (w 0x169639980068b47 0x1a222c4b70889 0xc0400345938b26 0x16ae3a880068603)) (q (w 0x1a163c2c7000d 0x12dc3d6435d86ba 0x8fe11f80068b67 0x1a13cc279000d) (w 0x1ebc00345bd8f62 0x1e0e280068b87 0x722015c4b70055 0x1b7c28441c5896e)))))) (q (q (q (q (q (w 0xdbe3c9836e8393 0x9d225bc9f50d61 0x2322262c4c50736 0x75c007450986b2) (w 0x46c03a41db83b6 0x19b44ed864c8b93 0xd144ca45d38cde 0x193c0f885968bb3)) (q (w 0x17864ed864e8bbf 0x1a022f4c7e70ccd 0x13622f0c67f0bc2 0x100c32944d983e2) (w 0xe3c1e683a90be3 0xd543fc86528bff 0x19821aac6510cae 0x197c1aa86218f82))) (q (q (w 0x108a1aac38f0bfe 0xe3c310851f044a 0x194a1aac65f06aa 0xd561aa83a9113e) (w 0x261a211c6150bd5 0x19441ca45ff8226 0x1c5433046218cae 0xd5420546258c9a)) (q (w 0x20b42d6462787ca 0x189c19983550c42 0x195c4c687d28c4f 0x18a631085ad0ca2) (w 0x18a408a86f30c9d 0x14922d6c6210b5a 0xa7c33146218eca 0x8b40ab822a8c53)))) (q (q (q (w 0x92c128800e82af 0x10f42b9867e8457 0x12d422781c90ba2 0x16c41a0863700ee) (w 0x48404a853a8393 0x197a04ac49702ee 0x19441c7883d0a06 0x107c32b84e9099e)) (q (w 0x266a090c359062a 0x194c1f184770192 0xf3429881210fbe 0x11a41e38315059a) (w 0x5dc10483590ca2 0x32632b841f012a 0xf84090c7ff0a41 0xd641d4879508ee))) (q (q (w 0x207406442cd86e2 0x20f427381d90c16 0xd64328853b062a 0x195c04a81770412) (w 0xe3c16685f08193 0x194407484c109ce 0xdc61e68657012a 0xf8c32987f909cd)) (q (w 0xd6423f80c908ee 0x182c28d80068193 0x2540bb82090192 0x22da003c3710cae) (w 0x1304273838f059a 0x25400383c701d2 0x1e1ac86570ca2 0xb6c20f84dd116d))))) (q (q (q (q (w 0x195c328838d05b2 0x139c1c7800706b2 0xd641e380cf05aa 0xb9c22382dc8193) (w 0x182c049838d0b7a 0x3041e3804f0192 0x22da064c00706b2 0x194432b80c90e7e)) (q (w 0x1dd432640c9871e 0x24c305881d058e 0x111c20f847d083a 0x139c24785bd014e) (w 0x1e1ac80070192 0x3dc10f808f0419 0xcec342408f84e6 0x18643c586868127))) (q (q (w 0x9fc31086c48193 0x10cc21a82c50502 0x4f4466866b053e 0x24da07bc1410286) (w 0x128407083e50606 0x72c14a80010bf2 0x233416482a3053e 0x50c07b8a310c62)) (q (w 0x23ea070c141027a 0x269c3a540f787ca 0x16ca0e5c1430b4a 0x87e02f8209817a) (w 0x1cb2163c5d90809 0xb3607086a71012 0x12540e884b30e9d 0x10944be87e70fbe)))) (q (q (q (w 0x4f4466868d0c36 0x38435381410286 0x128435c82cd0c62 0x3860a08143027a) (w 0x2166c6fd1199 0x954070c0e10b8e 0x43404784e885ab 0x3940098435085e)) (q (w 0x334116408f81c2 0x17e443c81e5011e 0x195c3ef83cd07ae 0xebc31880e10026) (w 0x23e0a18141027a 0x1c1c22d82891315 0x109436084ed0446 0x25f40b6868d0c36))) (q (q (w 0x23c0e5866b0fc2 0x18c424380e10026 0x50c0a0813d075e 0xb54066893e8447) (w 0x72c33586570446 0x3360708013011e 0x1ad2111c89f12d5 0x1b04276878d093e)) (q (w 0x72c06686b90446 0xebc0708013011e 0x10bc48484e8811f 0x4c32b8151086a) (w 0x51436040cd81c2 0x21d20e5c08f0d4e 0x13a408e86c10bce 0xccc2558951028a))))))) (q (q (q (q (q (q (w 0x120c17a832d036e 0x22b42198435085e 0x127c4a9876102ea 0x50c0a0813d00da) (w 0x195c04786a70002 0x11ea0dbc0e10026 0x22b40a88443095a 0x4c000806d0cae)) (q (w 0x6dc318422381c2 0x50409e81431462 0x12ea0dbc08f0d4e 0x116421c84f503ce) (w 0x10bc0a180cd09d2 0x10940a08435027a 0x38400986570d1a 0x1a9c0a286c105a6))) (q (q (w 0x1d6c33586eb011e 0x195c0a887610446 0x50c0a0813d00da 0x1ae407080130002) (w 0x223c4a840cd836e 0x51c0dd81c3039a 0x40a1814100da 0x4f4070808f0d4e)) (q (w 0xf3437f84e8839b 0x474518840f0c62 0x11ec2e8833312a2 0x72c0e6844d059e) (w 0x6dc35c80cd0d6a 0x1b42188435085e 0x40a18141027a 0x336070808f0d4e)))) (q (q (q (w 0x25bc06641b78946 0x17442db41cb81c2 0x14120e5c2cf0396 0xb141a68411071e) (w 0x1a9c0a286c10592 0x1140b241cd811e 0x2dc065872700de 0x77412c8641016a)) (q (w 0xb1422881cb039a 0x4c34782cb0592 0x51436080e1019a 0x6dc4a9808f0d4e) (w 0x1160a1813d0282 0x11408d8075020d 0x1a9c07080130cae 0x25bc2464045811e))) (q (q (w 0x3840a0813d0286 0x1232037c045019a 0x50c022806f023a 0x1a9c0708141027a) (w 0xf943944045811e 0xc641dc406f8e4a 0x1bf4331408f808a 0x32430c86628197)) (q (w 0x13e438883608193 0x3e407a837f0142 0x43402b822a8143 0x1140098005017e) (w 0x4c00280bf018e 0x15c067810080af 0x5940ea822a818f 0x33602280050026))))) (q (q (q (q (w 0x334000806d018d 0x15c024804d04a2 0x1260098005017e 0xe9202bc0450729) (w 0x1141f340c7808a 0x3860228794819b 0x22007c045001d 0x11441e4009808a)) (q (w 0x406022849081eb 0x7d209ec04507d1 0x1143984141808a 0x51602288f08287) (w 0x1e3a0b2c0451251 0x11429d41b7808a 0x736022892c8397 0x13720eac0451291))) (q (q (w 0x1140ec41e7808a 0x7d6022879e83b3 0x240a111c0450a2d 0x1141dc422b808a) (w 0x7e602281f884b3 0x2aa144c0450dd1 0x1144ce40ab808a 0x1660228058858b)) (q (w 0x7fa04dc0450135 0x1141b741ff808a 0x76e02281da8593 0x252165c0450bfd) (w 0x11439f4095808a 0xb4e06a831c808b 0x94c16ac72f129d 0xc7c3b342db849a)))) (q (q (q (w 0xb9e009865309de 0x1f043c684a30ddd 0xb9c35884cd09a2 0x92c112821d0dee) (w 0xb6c35780130d16 0x5c4153421d85aa 0xb4c2fa4171843a 0x4460098111022e)) (q (w 0x16d43f1847912cd 0x4c32986670222 0x18400988a48223 0x134c357421d8b6a) (w 0xe3c1d8856d0f32 0x20b40e582f705a2 0x33c06887450ba2 0x1f8c3e980a70162))) (q (q (w 0x18410e87170bea 0x1a2430b85b50b8a 0x5c4329829b0d4a 0x4c25186a90d56) (w 0xd3c43484be843b 0x44431f85a91192 0x1422112c4a302e2 0x8941ae81cb02a6)) (q (w 0x4442cf831d019e 0x5c410e81170026 0x54e0f786388223 0xcac25384a10b21) (w 0xabc15582a9087e 0x54c251869102a6 0x8f412381d482a7 0x54c054893482e3)))))) (q (q (q (q (q (w 0x119c3d084748153 0x26123800883df 0x12fa0ebc1d711dd 0xf1a10ec43f06f2) (w 0x512094c3530252 0x1dc4106422586a6 0xa9e0a982c68537 0xd64180880f01c1)) (q (w 0x10fc17084fe81c3 0x8f400442a988ae 0x14ac19c886e8013 0x41c058832d0662) (w 0xffc14f42ab82a6 0x8ac1fa840e855f 0x5e60a981788457 0x14ca001c1530005))) (q (q (w 0x54c29a42c782a6 0xb560a9846c85a7 0x15aa16dc1530b09 0x54c39a42e782a6) (w 0xc7e0a9856c863b 0x149a15cc1530571 0x54c295432b82a6 0xce60a986428663)) (q (w 0x22f21b0c1530c89 0x54c30e436f82a6 0x3460a980d086e3 0x160a1bcc15312fd) (w 0x54c0a7437f82a6 0xe360a98982829f 0x36a1cac15307a1 0x54c4df40db82a6)))) (q (q (q (w 0xe4e0a98392874b 0x9a21d7c1530931 0x54c2ca426982a6 0xf460a9855a8773) (w 0xcda1cfc153073d 0x54c3a4433782a6 0x1960a9806487cf 0x6aa1f4c15313ad)) (q (w 0x54c0a441ab82a6 0x54e26280008293 0x30a006c00d0091 0x4c2ae4049808a) (w 0x636009818c8187 0xee21fac9d50cc5 0xd641e343ff839e 0xd761ae8094884b))) (q (q (w 0x1d1a217c551065d 0xdba218c70d0aa2 0xecc41741a5834a 0x7ac10d43b3883e) (w 0x14fc13d84df013a 0x5542a583310572 0x5563cd8680813b 0x58a0f5c32b0a5d)) (q (w 0x2734158844d05e2 0x128c000817500da 0xa2a10dc133025e 0x29c39c42b1867a) (w 0x1dea15cc1510462 0x4cc15a82c304da 0x3f423842f1825e 0x158c0ba837681fb))))) (q (q (q (q (w 0x184a1bbc0010436 0x19441dec013077a 0x5d4097800106ee 0x10ce3ef871c86ef) (w 0x1a8c3948319079a 0xddc250858b135e 0x158c097817505e2 0xf8c21942f18436)) (q (w 0x26bc3518521079a 0x162c10d856302ea 0x128409782bd11aa 0x5ac3b2868a86ef) (w 0x994263852104fe 0x79415d88bb0d46 0xb0c0c682b50586 0x235409c837703c6))) (q (q (w 0x4cc0ba84a10336 0x183c09782bd056a 0xc64345413985e2 0x22ec35184c700be) (w 0xb0c00981e50c26 0x183c15a813303c6 0x182c0f882b882d7 0x4e4000816b077a)) (q (w 0x4bc0ba82f10c1e 0x12a097c21b0ac6 0x40c20180a7071e 0x1dec39480cf079a) (w 0x1be037877a8273 0x5ae39483ef0835 0xfdc4728015025d 0xcb41848404802b)))) (q (q (q (w 0x5cc2b9418d866a 0xcc4059415d82ba 0x5ce1d58a4a8167 0x15220cdc2130c05) (w 0x29c117421b852e 0xc92117c1510862 0x2099c1330262 0x342c541c18382)) (q (w 0x361c3802f016a 0x14bc2ab83b5030d 0xec143814f058e 0x2bc28c87770506) (w 0x1f544e780d50162 0x8bc4cf418783e2 0x6743978001076a 0x12f425f894509aa))) (q (q (w 0x341a782510496 0x7c40c385fd021a 0x196c35b86230cde 0x43612a86d10026) (w 0x133c28f81f90ee5 0xd3c3ae84bd0da6 0x7940fc8270830f 0x954368800d030e)) (q (w 0xce42804187821a 0x13443f487630722 0x92c1c0419d8c46 0x1b4c138871311ae) (w 0x196c0f281e9033a 0x43412a86d10026 0xe1a0fcc1870bfa 0x1c4c4b184cf0fb2)))))))) (q (q (q (q (q (q (q (w 0x1361388273009a 0x16842bd88c3070d 0x147c190858c845f 0x4c026822f0a3a) (w 0xf5c10d819c809b 0x17f40fc804d0da6 0x1b4434b810d030e 0x3aa026c89f04aa)) (q (w 0x10940a5800d016a 0x1f7c1e683590b7a 0x363f3804d071e 0x2d42c5851b13a5) (w 0x36026800d016e 0x134006889f0b79 0x140138078801b 0x1b84167838b017e))) (q (q (w 0xf241e382f506b6 0x1742dd80cf03ba 0x2b438782030206 0x196c19e8405079a) (w 0x342ee838f0026 0x1360358360804f 0x196a013c0270fcd 0x342ee80131156)) (q (w 0x1b4a006c0270002 0xf3426784d10a3e 0x217421d8416804f 0x163c1ca8299110e) (w 0x1e609a85370ad2 0x1e40f480170459 0x9c280816d07d2 0xe5c1c786b70c46)))) (q (q (q (w 0x69c00686810722 0x9e2568500802f 0x101401384d5054d 0x1a043ac829f002e) (w 0x1adc311800d0722 0x7c0108464802f 0xfc0208474803f 0x9e404851e8043)) (q (w 0x33203cc18b0001 0x2de2a1857508c2 0x164a05fc3ef0be9 0xfa414f40eb86ae) (w 0x3600686aa821b 0x7220b6c2c70a99 0x51c15185b10052 0xa600080770376))) (q (q (w 0xa7a03bc7150d61 0x15140ab41878192 0x6761c7882c8317 0x69e33987c10ce9) (w 0x103a0ddc7d71465 0xfc41fc81e3028a 0x77619a883e8393 0x62a0cec19d080d)) (q (w 0x7e613e827b03a2 0x744033806b0771 0x80e1518107039e 0x59c011816d02b1) (w 0x56619f819c8047 0x1f820b6c4a31389 0xa7a0cec4290856 0x7e615181f103f2))))) (q (q (q (q (w 0x35c38080230eb5 0x6ec03688a901b2 0x184421b82270036 0xc7c1c883e68047) (w 0x55a10dc1dd0fca 0x153c280885d02d2 0x7c426881490436 0x1f54033814e82af)) (q (w 0x5a616d831d139e 0x5a40c6806d1465 0x55c3f387df0722 0x10dc3f280230c9e) (w 0x1a14331867b0c22 0x127c0b686790d02 0x8be0a4800082af 0xa2a132c16b0a1d))) (q (q (w 0x19e40ab833d06b2 0xa1e0b6801b00da 0x136083804d0205 0x13405880af05a5) (w 0xe4418881688517 0xa2c10d87e70fbe 0x184404a841305f2 0x193c34086630cf6)) (q (w 0x127c34281570fca 0x55e0b682870cf2 0x5b433180230d01 0x1140ec4023893e) (w 0x2aa143c3df07c2 0x1982055c3e30632 0xeac2de4297941a 0xa9e03a82b68533)))) (q (q (q (w 0x1f4c2e781190b61 0x193a08cc0d512c2 0x43c2f742a7854e 0x29c08441198232) (w 0x1d741a7893f0f82 0xa9c08c80ab0d0e 0x1a14331815703e2 0x4260b680230c9e)) (q (w 0x1f4c2e7808f0b61 0x722047c0d512c2 0x33c21241198226 0x17bc08c85b10fa6) (w 0x193c33183e3011e 0xf3426782c0811f 0x17bc06487f510b6 0x46634384870cc6))) (q (q (w 0x98c2c784191309 0x1d41538103009a 0x181a0e4c64f0c22 0x33c2c783c90832) (w 0xa62153c103009a 0xf940e482a7014e 0x42404786870232 0x5b430886630d02)) (q (w 0x8c0ab849f086e 0x23e3ea85ee8047 0x12e2084c2090a8d 0xd0a0abc34f0ed2) (w 0x4d429b82e7072a 0xd3c4e04135851a 0xa3601c80008393 0x33c06a80dd0be9)))))) (q (q (q (q (q (w 0xe3403381048533 0xa7c13d852f029e 0x80c0e781d10162 0x410f865f0546) (w 0x19cc31586bf0dfa 0xe5c16a42b78d5e 0xdcc3f382b98722 0x143415dc33d0cd2)) (q (w 0x8c33682b708ce 0x187c0fc8658857b 0xae43ef41f98d66 0xae60ce833d0fce) (w 0x1bf4000810903f2 0xaf415b84670a1a 0x82438e42bd8046 0xcdc25742c181a6))) (q (q (w 0x134c2918553090a 0xa8c1f784cf09aa 0x1a9430b85550e3e 0xaf415b86a908a2) (w 0x87c00042b78046 0xb6a10fc0230dfa 0x5341c881cf026a 0x1f9418882a3053e)) (q (w 0xc3c1b9864d0bd2 0x1834339866f0cda 0xa2c2c341358cd2 0x185417c831107ba) (w 0x197c20a87df06d2 0x18ac36586d1148e 0x744012809c857b 0x1fb417c8311039e)))) (q (q (q (w 0x1f9419e87df096a 0x196c32a849300e6 0x87204ec4510dce 0x29c1c78017082a) (w 0x2740f8822d0c0a 0x4d415e81f908a2 0xadc286821f0dfa 0x70c01c40178046)) (q (w 0xca400084b508ea 0xe602e86fd064e 0x1cc3768105028e 0x1abc35482990fda) (w 0x5c2d486ab0cce 0x19b200bc023056e 0x19cc33a809d93ba 0x1b3415c86d8826b))) (q (q (w 0x8c09a871508ce 0x5c0118a51002e 0x7e62af821a826b 0xe441b883070809) (w 0x69c280829307d2 0x7e40fb829f029a 0x13dc15484bb0116 0x19b418784d10972)) (q (w 0x1834339866f0cea 0x21f425b408b8cd2 0xbca0a6c7e7071e 0x8b425f8605014e) (w 0xb3c0a6866103e2 0x1b6436984150fda 0x1f6c1bc414d8d9a 0x22c38a814c834f))))) (q (q (q (q (w 0x22e09a80170046 0x5c04580770ccd 0x16fc02b8600802f 0x19cc34f86f30c2a) (w 0xe3c165408b802e 0x1d449f41358b82 0x7de12c85a6829b 0x8c00b830513c5)) (q (w 0x87e37e8a4083f3 0x7de2f986f303ed 0x2aa12cc4851005 0x9448740ab821e) (w 0x1cc20a853f087e 0x17dc22886fd03a2 0xa4e3a085fd0bca 0x1a4c2dc811300b1))) (q (q (w 0x102c12c852480b3 0x1c343c6838f099e 0xfe4379805908a2 0x9ec13f814d0526) (w 0x7da02cc2a304fa 0xa7c13f80590156 0x22c00b81f9043e 0x1bcc09a40598046)) (q (w 0xa7c35180c90aca 0x164011808b002e 0xc1c24484ae802f 0xd8c38a809c80b3) (w 0x148200bc0170046 0x19e2045c6870e32 0x8c33f86850572 0xfd204ec01708ce)))) (q (q (q (w 0xc9c11585b10226 0x5c34386770682 0x2902055c333013a 0x15ba09ac105036a) (w 0x4d406a85ef106a 0x12bc19980ab0e8e 0x1a14228866311e6 0x5c04e80230cfe)) (q (w 0x12141fe808a8157 0x27600b809d0156 0x33c06a80dd0bdd 0x5a432740ab8cc6) (w 0x1f9400081090722 0x184403687e70fbe 0x114402c86630cf6 0x1a0405581050cfe))) (q (q (w 0xa3202cc6870f42 0x23cc47c84710386 0x374242808a81bb 0x2ac082805d00b2) (w 0x1e843408441028e 0x198c3438451013a 0x8c00b867f0d0a 0xf3412f81fc80b3)) (q (w 0x33c26888750a2a 0x13443c6867e8117 0x8c00b868500b2 0x1664048424802f) (w 0x19b402c89b90ccd 0x5c01186730cea 0x3761f78424813b 0x35406786d90c02))))))) (q (q (q (q (q (q (w 0x85c03185f48213 0x2fe1f180be826b 0x5c02cc0cf00b1 0x4d400b8358829b) (w 0x2740a680cf01aa 0x11c0504135819e 0x2d402f871b0216 0x17041ac81cb083a)) (q (w 0x1c3437984b70b56 0x1092023c6cd07fa 0x180c02386b107ca 0x27406a8109026a) (w 0x11e06780170046 0x2760e580bd0a8d 0xffa050c0a70395 0x2d6151806703a2))) (q (q (w 0x1c3205ec7d71481 0x42e2de8109871e 0x33405e81210605 0xd643c88143009e) (w 0x13e08180a70396 0x486161814b0261 0x1b32027c265009d 0x1b6408180a70216)) (q (w 0x11c00b8023009e 0xe3c1e68300808f 0xb4a027c7e70fbe 0x662a3821b0032) (w 0x199c098c3e5030d 0x33c3398425013a 0x8c00b80470a1a 0x136c2a98336813b)))) (q (q (q (w 0x114428088f31096 0x27405e866f090e 0x1834334804709ee 0x276011866d0ce6) (w 0x27205ec3e5054d 0xe9204ec0470e2a 0x21e1168107010e 0x183428683fb01da)) (q (w 0x4a409880a70c9a 0xd640e58425062a 0x5c023850d0046 0x3b608180cf013a) (w 0x1fa406083ed0bd9 0xeac063866705fa 0x2b42de85cd071e 0x25420f80ed014e))) (q (q (w 0x199402380170046 0x11c38a809d0c9a 0x64145864e808f 0x38200cc6870436) (w 0x19dc06a85ef07ca 0x1e440f3409d8cc6 0x37400c40e186b2 0x35406c80d70bde)) (q (w 0x198c33d8611019e 0x40c053810a8033 0x19fc342801901bb 0x660118047002e) (w 0x3541e383e50bdd 0x198c1ac80dd019e 0x1a1400c86790cfe 0x5e0118017008e))))) (q (q (q (q (w 0xc7c244830d095d 0x161c0c683dc8033 0x11e0e882a28047 0xafa06ec06b06f5) (w 0x67405a40bb8176 0x42e1e683c481db 0x2da016c3ad0059 0x9a05bc16b0202)) (q (w 0xe8c34a402787b2 0x314169413186a6 0x41c081806b0112 0xc3c18883930152) (w 0xdc25083990cde 0x824124860f0b9a 0x1014306866901a6 0x1bf4000833d080e))) (q (q (w 0x38c0294037802e 0x62044c12300a7 0xe64363855308be 0x9242ed84a10dc6) (w 0xda40e881cf0002 0x1f9c15186fd0fbe 0x6627d86b30c3e 0x105428f83ef0bf9)) (q (w 0x97c25e84bf099e 0x29c406834f053e 0x8240838105139e 0x24402940c58942) (w 0x76c044803480a7 0x133c25c84150b76 0x3c0a5851f069e 0x4b41ce400f8942)))) (q (q (q (w 0x584051800f025e 0x17440487e7071e 0x34c11e8249018a 0x5b401b801902b2) (w 0x3e00b82470412 0x29c19e842f0fcd 0x154c1bc4035820e 0x1b4c3718399053a)) (q (w 0xe4a044c6230bba 0x18bc2f181ab009a 0x22420a87150622 0x1f7c3f3819d0492) (w 0xd403580670942 0x5b401b8019001e 0x5b401b8541002e 0x12fc12f829e801f))) (q (q (w 0x414053880d069e 0x4e40074019820e 0x107c2738120801f 0x1f7c027838f079a) (w 0x2ec01ac3590fce 0x3e09c800f02da 0x40401bc2e90a15 0x14a035c35907b2)) (q (w 0x23440684f1017e 0x15412480a704fe 0x253c0ed8103053e 0x1aac123823d0532) (w 0x6403085b500ba 0x82416084a10b52 0x5b433386fd0002 0x199c03b800f002e)))))) (q (q (q (q (q (w 0x2dc03b4019801e 0x14a427440538cce 0xa04250841f0706 0x199c345806b0d62) (w 0x1ac358828104de 0x64029868b0cce 0x40a007c017001e 0x1c543694019810e)) (q (w 0x2d41b0810480a7 0xd3c428405581ba 0x132043c6950482 0xc7c026c39f0152) (w 0xc4417c808705be 0xda4250865b0926 0x22dc37e87df0002 0x1954326860906aa))) (q (q (w 0x344423408989f6 0xb7c18f82db073e 0x19bc1878311010e 0x1f7c00083690942) (w 0x17a437e80dd071e 0x143427d86690c1a 0x5c007816d0112 0x246092885c811b)) (q (w 0x154011c3690045 0x6743f387df016a 0x1434051c0dd0c2a 0x2d63b484ba8153) (w 0x22404680910151 0x22600b816d001e 0x23638a862f0145 0x4ac31189850c5d)))) (q (q (q (w 0x4c409d4091824e 0x11c3ef810d05be 0x183433a85e9071e 0x236312808d0cd2) (w 0x3c00b808902da 0x102450481d88113 0xd642de80a7047e 0xc5405687ba8147)) (q (w 0x28c1d880f50b9a 0x28e003835903c6 0x374158809101d9 0x28c1ba80b706b2) (w 0x2240078007012a 0xb5c0fa40a3802e 0x172403a8641081a 0x2a61df8163014e))) (q (q (w 0x2a41d58075077d 0x103411d81f48153 0x273c06185d7016f 0x194432680bb8bd6) (w 0x4c054862706aa 0xa1c29e83c68153 0x128c000806f06b2 0x45414440a98152)) (q (w 0x2de08e80b6818b 0x2068c96f0001 0xd241c540d38222 0x8bc35540e38946) (w 0x4f406388150222 0xd3c2fa83870f22 0x185c345875d12d2 0x18a063c1f10d4a))))) (q (q (q (q (w 0x33c2fa80bf0392 0x403687d7139e 0x29c06386b10946 0x1bdc49f866703e2) (w 0x4c357866703e2 0xda41ee40c78152 0x67403287e70fbe 0x15e42c382ab05f6)) (q (w 0x6344e7836101b2 0x28cc03689cb0fae 0x2c405780ed886e 0x19a419e83ae81eb) (w 0x225a080c7e50c1a 0xb3c16b895f019a 0xe2c1c785e8819b 0x33c0808675019a))) (q (q (w 0x128c000806d0fae 0x1ce405880af0152 0x31c07a8673014e 0x33c0dd40c7877e) (w 0xefc05380c70396 0x3d612a85d4818f 0x1732076c0dd01d9 0x3d4076810184aa)) (q (w 0x31c05480af015a 0xcf407140c7877e 0x2a43298355014e 0x1c1df80c70026) (w 0x7d2054c013018e 0x31e05b81ff076e 0x196c4a689850cc1 0x52436640e38926)))) (q (q (q (w 0x266409281510d66 0x5fc07181f109b2 0x12142bf85ea81c7 0x19640368471139e) (w 0x8a076c17f0026 0xa2c3f387df00da 0x35406c81251116 0x3b40f884d91332)) (q (w 0x34071850d02fe 0x82a011c0130152 0x38e26384cb06be 0xfbc2bf89590791) (w 0x4011809481db 0x8e0548013083e 0x12fc3c0834f0215 0x1f3c131826105ea))) (q (q (w 0x33c32c8493135e 0x2a420f800d012a 0x197a07ac0130cc2 0x6ac22885cb04aa) (w 0x60c45b849503ba 0x8c088800d135e 0x4c30486550cb2 0x41404a801d0152)) (q (w 0x107c33080f50206 0x5da07ac0a90026 0x98c267820f097a 0x18c076851f069e) (w 0x33c06a85eb07de 0x6ac201410b8026 0xf429080b3079a 0x11d4242830b0106))))))))) (q (q (q (q (q (q (q (q (w 0x182432a847104d6 0x40c082801d0026 0x86422a81ea807b 0x12fc25d821d010a) (w 0x159a059c0a704ce 0x7b412e826908aa 0x60c0bd80b30106 0x19642498355007a)) (q (w 0x4c30486550152 0x40c082801d014e 0x107c07a810b012a 0x2a40118111001a) (w 0x954365403d8026 0x176c243808b0167 0xd42045c0a90d9a 0x3d625f84bb06ce))) (q (q (w 0xd842c0808b082a 0x7c406b80b1015a 0x4c04a893f0122 0x2a401e800d083e) (w 0x2461bc87de8117 0x14bc05984d110ed 0x1acc36685db050a 0xc2be80f5082a)) (q (w 0x68409381830656 0x2543bb81f10a32 0xb4c04840d78026 0x2c405680d68123) (w 0x107c0458103015e 0x22e054803d001a 0x12f426587050ea5 0xc5c267820f0936)))) (q (q (q (w 0x98c1a783c90a3e 0x3b403183ef0afe 0x2a420f80130e9a 0xd3c1be40d7819e) (w 0x2540f88415097e 0x107c06b80cf0026 0x9444a940d78152 0x12c2076c24b0e0a)) (q (w 0x14bc22e885d02ce 0x2cc07685fb0506 0x109c20a846b0bb6 0xcac001857d01ea) (w 0x14640d081270306 0x4c04a877703e2 0xc2be80f48167 0x146420a81270306))) (q (q (w 0x40c05880af03e2 0x2c405680b28007 0x22c06b8103015e 0x34054841f007a) (w 0x1284011c0230222 0x15e417d88b8807b 0x2c44e5818d06c2 0x22a423380d901fe)) (q (w 0x1f5c01e80010046 0x22a2011c03d0002 0x22e3eb80cf0142 0x4c000888b10b9) (w 0x22c01e80230152 0x1f7a011c03d0002 0x4067806d01f6 0xf432980010fae))))) (q (q (q (q (w 0xe52011c0130046 0x1f7c06d832f05c2 0x199c334833d0bd2 0x2bc05882d301fe) (w 0x19bc18780210c9a 0x7cc0d2403d8c1a 0xbd425f847508de 0xf341e383c9069e)) (q (w 0xc3c333864d0fbe 0x19bc0098107003e 0xf405480230cda 0x4c337830f0042) (w 0x33c0d980230152 0x7e011866700b2 0x95418e87e50ce5 0x19c1b48311029e))) (q (q (w 0x183433485e90fbe 0x1734082866f0cce 0x193400f8103015a 0x8c054830f0026) (w 0x2a4009841f012a 0x7cc0f48178803f 0xf6083823100d2 0x3f401e80ad0201)) (q (w 0x174c03984550ce6 0x19340a8866f0cd2 0xf6054866d0026 0x4c054841f0129) (w 0x8c00f8001007a 0x67c1638188803f 0x3fc3b088ad007e 0xf63eb80af0162)))) (q (q (q (w 0xda402082d306fd 0x17a43ef88b9031a 0x19b4306866901fe 0x2a400f84670cce) (w 0x8c32680af0162 0x86c15d403f8026 0x19c16982550ce6 0x1834334803f020a)) (q (w 0x7c23386670cda 0x173405780b10152 0x8c009864d015a 0x41402088b88047) (w 0x14b4083403f80ce 0x7e00f80230083 0x119c250803d0001 0x1934054866d0c1a))) (q (q (w 0x25c42d740238026 0x8c45487e30002 0xe140524023803e 0x8841a682ef05ca) (w 0xeac0b984110636 0x7c03a85c90592 0x189c05d403d814e 0x4c037803d06aa)) (q (w 0x382011c023003e 0x8c02cc0a700de 0x8e02080a9003e 0xf408180cf0189) (w 0x106009801f0b5a 0x41c030897113d5 0x8c252801f0206 0x1622011c0410152)))))) (q (q (q (q (q (w 0x175c05b80c7071e 0x19342f580c3139e 0x7c0208023007a 0x27aa011c0a90026) (w 0x1d201ec1030fc6 0xf941e240418756 0xad406780d50be6 0x10402540618566)) (q (w 0x19940308103014e 0x4c00f80230ca2 0xd3c49e8474803f 0x15c40f34023897e) (w 0x1860ca80008097 0x2033c15f0001 0x6fc00040698326 0x2962cf80008143))) (q (q (w 0x2054c63f0001 0x239400040b182b6 0x2de0d981988167 0x200ac0150001) (w 0x9e400040bb9302 0xae01580008187 0x2062c39b0001 0x6cc01440c783ae)) (q (w 0xb60d9802c8053 0x5a000c2090001 0x255433f40d7803e 0x12ea06cc01f0cc6) (w 0x36206dc42d084e 0x78c03540d98dfa 0x35c520822701b2 0x16bc0a2844881b3)))) (q (q (q (w 0x3b61a0882c81c3 0x32a070c3a901c2 0x22433340cb803e 0xdfa07ac01f0cc6) (w 0x1f7c01f83cf0516 0x19fc33c868703ba 0x119c00f861101f7 0x3d40f880db01b2)) (q (w 0x1c5404486b081fb 0x3d406c801f01fa 0x15c07685b081fb 0xb12076c6770752) (w 0x3b42f740ff8226 0x198c0f880fd12d2 0x35c00f80d90d0e 0x103417581908203))) (q (q (w 0x61a085c3a90542 0x42c088c01f040e 0x40406b80fd01b2 0x74c16585c0822b) (w 0x80c15186030082 0x36c38a862f0c2a 0x36408a81f100de 0x199a037c10101fa)) (q (w 0x1bc11381e3009e 0x184433d80fa81fb 0x3ee06c8467003e 0x36438a804f0d61) (w 0x3ec037822703c6 0x444025404f81fa 0x1bc11381e301b2 0x12e027801f0cc6))))) (q (q (q (q (w 0x80a04ec01f0139 0x27438a862f0d86 0x1bc06c80590206 0x16f2025c04b009e) (w 0x10645480a70082 0x12a027c2af0bc5 0x4940c5404b893e 0x217413e827b02ce)) (q (w 0x7c406d829f0546 0xc7c170888c80b3 0xfc145406f8af2 0x1e840558002813b) (w 0x12c00f867f0d02 0x2fc2d480b48007 0x7c00180890c2a 0xe02580f503e2))) (q (q (w 0x121c04e81a70fbd 0x19fc33c86870d02 0xd941ed40bf8c22 0x1fc02a84bf05ee) (w 0xe0c35885a90f4a 0x89c04686150c2e 0x35c02581f101b6 0x7c406d8003017e)) (q (w 0x14c00f804b01ea 0x7c406d8003017e 0xe025801f01ea 0x1aac36882b90d8d) (w 0xea40b080e080ab 0xc332801f002e 0x18a4147891a80ff 0x19d44d787cf0086)))) (q (q (q (w 0x19bc331804700fe 0x7c334866d061e 0x73403a40438096 0xa8c10185fd038e) (w 0x105402c407f8c2a 0x7c406d807f00b3 0x12c00f87a10256 0xc18c83e3016a)) (q (w 0x13a03fc04303e2 0x114c425404f8e2a 0xbdc145831f066e 0x177c3e782f909ae) (w 0x19fc34386810f42 0x7c406d82270c22 0x13c1dd8036811b 0x12ec26784bf069e))) (q (q (w 0x7c4046805300b2 0xc025801f01ae 0x32c001c07f0086 0x255c25488f8806f) (w 0x19fc34087a10bc2 0xc01b86fd044e 0xe519801f0096 0xf341f980c90f01)) (q (w 0xa8420685af028a 0x19941d48111035e 0x19bc33a84870cc6 0xde00f80170096) (w 0xfbc28f84cf02f9 0x136406a86870bde 0x19ec340806502fe 0xc00f86630c22))))))) (q (q (q (q (q (q (w 0xe00186fd0096 0x12c11384f301c5 0x28cc20f40438006 0x10e02580d70086) (w 0x2124201836b09c1 0x101c171884a80a7 0x167402983e9068a 0x13ec14f828f1062)) (q (w 0x19a4306866701ae 0x252029c01f0cc6 0x12c20f8003044e 0xc01b805280b3) (w 0x198c02580470cde 0x1bf40218675003e 0x28a01bc01f0cc6 0x9c06b4053803e))) (q (q (w 0x1bf433c40278006 0x9e021801f004e 0x2741e782e3063d 0x1f9c3ef849503ba) (w 0x1a0433d8611006e 0x12c01386790d0e 0x14c02c4065803e 0x9c01b807700ca)) (q (w 0xc08c402780ca 0x14e00f804b0d02 0xeec02987171495 0x9c06b804307fa) (w 0x14c03a80bc80cb 0x1a1c3408611006e 0x7c02580270006 0x10c02c843700ca)))) (q (q (q (w 0xeec0878a4a8097 0x14c38a860280a7 0x12c01380370c2a 0x10c027804301ae) (w 0x10201bc0370096 0xe01380370006 0x9e34284e30b2d 0x194a01bc01f02a9)) (q (w 0xc00f864f0112 0x10e00180068083 0x1f9c23d80a70aa1 0x20a433c404b9152) (w 0x3c520801f009f 0x166020801f00a7 0x7c02c80530085 0x6ac12485ce80a7))) (q (q (w 0x2ac0818105003a 0x7c00b867b0c22 0x1f6c026837880b3 0xfc02c8687090e) (w 0x101c202831106d2 0x184400d867f0f42 0x13ec19e86810cf6 0xb200bc01f002e)) (q (w 0x12c00b402d88c2 0x10400f8679067a 0x104007805301ea 0x26401a4017803e) (w 0x3c20f86790cee 0x5c021801f00a6 0x10c00f800f0036 0x3c027401b802e))))) (q (q (q (q (w 0x6c00b8043003e 0x29041d980b2801f 0x5e1ac880d0986 0x193c32685ad0845) (w 0x112a001c003003e 0xd4c16e82e50892 0xea43e184630716 0x198c076808e8037)) (q (w 0xf8c0ef4041803e 0x17b41a587fb079a 0x19bc1878057010e 0xc8c3f18a410b5e) (w 0x6c05380410752 0x35c00182470002 0x18542fe404b801e 0xf8c38a8a24809b))) (q (q (w 0x1054043834b0ff6 0xc8c1d48057009a 0x14e3f185ba809b 0x102c175815703c1) (w 0xf202cc3a9010e 0x14c20a805907ca 0x29c020804b009a 0x290412380010036)) (q (w 0xf606b800f0006 0x1f8c3a680570b71 0xf400783230206 0x4123801b014e) (w 0x600780d70006 0x29400b823502ed 0x6000804301ae 0x7c331806d13a9)))) (q (q (q (w 0x3c00f80ed0007 0x406b86fd0002 0xd640f087fa8003 0x28cc00040178752) (w 0xe2424f80368037 0x4007800301fe 0x1bf400d80d7003e 0x5b433b40038036)) (q (w 0x600f80010006 0x1e40e2400384b6 0x15ec469400f8002 0x111413884eb0037) (w 0xe52007c001001e 0x7e3ef832907a2 0x7bc2f785770fca 0x184433d86790f42))) (q (q (w 0x144a01bc6850c9e 0x21e41f7806300a2 0xf600080e50372 0x612007ca41001d) (w 0x12bc1ca81a90ab2 0x1f9422887df0c66 0xcf401b85ef007e 0x1a1433d86790cfe)) (q (w 0xbd449b40378006 0x121c43a8473079a 0x8c20a86cb0d9a 0x4072887903ca) (w 0x1b2c4d786d88083 0x1984317801e8087 0x26bc23a87ed0856 0x7e3f2841508e2)))))) (q (q (q (q (q (w 0x7c025c8850d99 0x1040cd8043009b 0x1060ba800d01a6 0x1cc00c82290045) (w 0xc33086cd082a 0x1acc02383e88033 0x26bc37f8a0d0cfe 0xd3c03d87e50032)) (q (w 0x1340cd80e51192 0x6600089df0086 0x146354838308e1 0x1a402089df0032) (w 0x200cc00102ea 0x841b740418e46 0x17408281070102 0x940e1819f0382))) (q (q (w 0x1cc3f6863b028e 0x12c001841508a2 0x1040cd89f7009a 0x3c00c800d01a6) (w 0xa7c19d40219482 0x11c01f8420804b 0xa543d486b1003e 0x66c01b80db0522)) (q (w 0x8dc07281e50422 0x64012827504e2 0x7e000800313be 0x1b6407288850335) (w 0x6400f82750d5e 0x290400780210002 0x93412986ea801f 0xd6c26440198002)))) (q (q (q (w 0x403480e51192 0xdb408b85e2803f 0x33c08288470136 0xf3423a82f50792) (w 0x198436687df082a 0x22142fd402182ea 0x5d40108025935e 0x3403c8019003e)) (q (w 0x40078a4101a6 0x42228018803f 0x8540a7859a8033 0xf0c067834f0206) (w 0xda423a82f50792 0x1f7c01f8415079a 0x198431786cd0fce 0x2012c0250043))) (q (q (w 0x9542f1403784ea 0x242025c661015a 0x742f585f7015e 0x6042fd404d910a) (w 0x121c02687db068a 0x12c01281270076 0xdc06781050206 0x34c00f80410032)) (q (w 0x3c27d8a41001a 0x7e20a86cc801b 0x2025c0510d55 0x65c000404d83f6) (w 0x14e030800080a3 0x202bc3a10001 0x39c000405981d2 0x18e072800080c3))))) (q (q (q (q (w 0x2032c26d0001 0x9dc000407784e2 0x1fe139800080f7 0x2040c2050001) (w 0x1a4000407980f2 0x226275800080d3 0x2046c2010001 0xc1b7408f8152)) (q (w 0x24626480008007 0x204ac7550001 0x2074000409982ca 0x27628380008137) (w 0x2051c9370001 0xab400040a9846e 0x2f62cc80008157 0x205fc58d0001))) (q (q (w 0x2ec00040c9831e 0x32e43c80008177 0x2069c4450001 0x30c00040d5826e) (w 0xae01580008187 0x2062c0c50001 0x3dc00040d782a6 0x36e51a800081b3)) (q (w 0x48a000c76b0001 0x284018807d04ae 0x5bc14d81d50196 0x324097807100f2) (w 0xb44402403180d2 0x6042fe810d0146 0x5642dd80310da6 0x11c3ef833d079a)))) (q (q (q (w 0x1aac31186c70d6e 0x340078a410d02 0xfac1e081b6808f 0x33c0818521014e) (w 0x18d4000820d00fe 0x11c423a848505ea 0x3260ba841500fb 0xa8c0e980310b71)) (q (w 0x32433f87df079a 0x360078047001a 0x3435485a900f9 0x11c0ba800f1482) (w 0xbd41e680a2801b 0x8424384730fbe 0x340258021804a 0x3c27d8a41008e))) (q (q (w 0xb4c037400d82ea 0x40c1b483d5015e 0x1f7c19e80dd007e 0x17f401b80cf0fce) (w 0x196c35586230d6e 0x8a405a40258082 0x1f7c19483cd08ca 0x40c082841508ea)) (q (w 0x254a018c037019e 0x28ec2ed80b1049e 0x34c05680310ac6 0x33c081806100b2) (w 0xb640434031806e 0xd54249860b0716 0x29c03080590062 0xc601b80cf0206)))))))) (q (q (q (q (q (q (w 0xfe245819f0fb9 0x20c0428493097d 0xfc0014047815e 0x94018803f8076) (w 0x40c0238105003a 0x21a012c037019e 0x1c7417f83b1054a 0x94018c6530b52)) (q (w 0xdc0308059019e 0x1b4c44285fc804b 0x12c01f80208097 0x18c01284fb0062) (w 0x41400e806100b2 0xdc0678103008e 0x36520800f001a 0x31402b835f0585))) (q (q (w 0x5dc0328508801f 0x107c00680690043 0x94c0ea40259482 0x12742e181328063) (w 0x1c7a01fc35906ba 0x13a403584cf006a 0x34520841f06ba 0x13e423f814a806b)) (q (w 0x12742748359007e 0xe3c3f382fe807f 0x16402b84e70b46 0x5dc01f8037019e) (w 0x34520841f000e 0x1cda006c035004a 0x26425f8245082a 0x2324059834f03ca)))) (q (q (q (w 0x9602f806900f2 0xd3c02a886d0da1 0x1a446480250166 0x194059402580be) (w 0x107c010805f004a 0x194011402580d2 0x90c0a3801503ca 0x1aac03481750b52)) (q (w 0x107c01286ed0042 0x56034800d1482 0x9a010c5110381 0x70401081c30546) (w 0xdc0678021916a 0x19c03b81e5009a 0xe2a012c01300be 0xe408380a70212))) (q (q (w 0x1cc3f68147059e 0x1aac37686790b52 0x4c01286af0d52 0x940408176804b) (w 0x2904006841f002a 0x9603c8170802b 0x1dc013c00d002a 0xa8c29080de806b)) (q (w 0x7041e681c30362 0x31c2e288b5080a 0x33c02c80db00ce 0x9c0208013006e) (w 0x5412380350132 0x19c0634035801a 0x1c742da80090073 0x2ec06780610fa6))))) (q (q (q (q (w 0xe42da400980f6 0x33c02c87d301b6 0xd40048099006e 0x3400a8027048e) (w 0x3627e86ca8013 0x5632c89af0cc1 0x6e044801b00ed 0x14c062835b1191)) (q (w 0xf8c1e983c8804f 0x8c3ae801e806b 0x277c021807f03ca 0x14c464834f006a) (w 0x24047803702ea 0xf7c1ab83c6803f 0x107c04d80c28047 0x85c022802f08ee))) (q (q (w 0x240118359084a 0x3e034800e8047 0xbe1e485610815 0x1fa00fc01f0045) (w 0x5432d4023841a 0x12e4281800c802b 0x1ffc400834f071e 0x234c29084cf017e)) (q (w 0x26bc2dc400d87c6 0xb2401ac36d0b76 0x41408187d300ea 0x360068039802a) (w 0x1e40ba80cf0012 0x1da021c053003e 0x18400483e30536 0x196a022c01f0086)))) (q (q (q (w 0x27a025c65f052e 0x12c07980f1108e 0xc29c81a10346 0x34093803b0656) (w 0x74054813f0422 0x240828103008e 0x66c0218a41019e 0xe00f8063008a)) (q (w 0x342006c02b0035 0xc5c482401b823a 0xfc1f185210182 0xc520841f06b2) (w 0x93401840038012 0xdc00ec00300f2 0x6408580088057 0x175a00cc01d0006))) (q (q (w 0x46c081810500ea 0x33c0048019023a 0x1d400340198056 0xea427340078206) (w 0x33c12a8006803b 0x2400180190056 0x7d41528026800f 0xdc04783bb005e)) (q (w 0xca00cc0091482 0xd40a280270142 0x1d408387e300ba 0x541ef81f50032) (w 0xf9402d817507c6 0xbc1f0803700f2 0xc520808f0752 0xea440040158012)))))) (q (q (q (q (q (w 0x247401c4019817e 0x290406781750032 0x660048003002a 0x640048a410019) (w 0x1fec175813a801b 0x29c1c383c106a6 0x3406781030752 0x3600a80030012)) (q (w 0x2ec1a6840109c9 0xf1c1e4802f0626 0x1406b40159482 0xbb428584011192) (w 0x51400a81f500fe 0x1605280eb1482 0x2840ea805b0fed 0x29403c8069001e))) (q (q (w 0x1c402b400f806e 0x3e03f800f068e 0x47c01b80790445 0x10441f283e1001e) (w 0x23400380050816 0x24001800d014a 0x1600480030752 0xf04161801d00ad)) (q (w 0x1402c80a5002e 0xe0048003001a 0x118c2254005804a 0xda003c3a90252) (w 0x8e2002c01f000a 0x3140338103014e 0x1403280cf00c2 0x3e03b800d8006)))) (q (q (q (w 0x5600980670041 0x41402e89930381 0x5402c80da802f 0x14026800d019e) (w 0xc520800f03ca 0x560068003013a 0x1a0434388c70b61 0x22d40e080170386)) (q (w 0x4c02c80db018e 0x140068a41019e 0x91c04c80d50466 0x3c0018009002a) (w 0x401140039466 0x2a400189e90902 0x1f5c0014001812a 0xa000c001019e))) (q (q (w 0x127c0004005819a 0x33c05e80908003 0xc0368001020a 0x3e405b80368003) (w 0x3601e80408013 0x3e02c8051006d 0xc00986fd009d 0x35416640158002)) (q (w 0xc1238013047a 0x1f5c0678006802f 0x3c37e8247012e 0x1c2a003c003002e) (w 0xd4c0a081450172 0xf8c205840d03c2 0x1c009800d0092 0x3624f8001002a))))) (q (q (q (w 0x19fc34389dd0d09 0x1bf4001400f8026 0x54003800d001e 0x2aa003c001093e) (w 0x52a006c0d50132 0x7d430987fb044a 0xb444d81ad017a 0x91c00686870752)) (q (w 0xe9c00986810006 0x1bf40008007002a 0x1c00189e90006 0x34002815c801f) (w 0x43eb80cf002a 0x22002c0070006 0xf3407782130226 0x1434380930dfe))) (q (w 0x1a143eb8029019e 0xc009806d0d02 0x40078015000e 0xc4f480030dfa) (w 0x6001808b000e 0x38016 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,194),(1,135),(8,107212048482320),(13,123708011323438),(108,15101214877),(222,563008783467946013),(396,16980385987),(670,1269807),(916,1802435),(1001,213009),(1041,14831853648),(1312,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2575812 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0x2002c2b50001 0x14f41e540078566 0x1ca2004c007000a 0xcf4000868b1046) (w 0x19da005c0010d16 0x1f4c0de80110036 0x33c2f986a3079a 0xf2c06c83190e52)) (w 0xc0008a410d2e 0x240058007000a 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h15 h16 h31 h39 h55 h56 h59 h61 h64 h79 h92 h94 h95 h107 h109 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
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
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2575812 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1268,(R (R (R Z2456 u47 47) u64 64) u176 176),Z3959⟩,⟨(R u1 Z417 1),Z1504,(R u119 Z2742 119),Z4074⟩,⟨(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143),(R u109 Z1898 109),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R (R (R (R u15 Z746 15) u16 16) u47 47) u143 143)⟩,⟨Z1039,(R u107 Z2211 107),Z3706,Z1039⟩⟩,⟨⟨(R u1 Z101 1),(R u82 Z1323 82),Z2538,Z4006⟩,⟨Z497,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),(R u127 (R u119 Z2847 119) 127),Z4101⟩,⟨(R Z825 u79 79),(R u98 Z1948 98),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z825 u79 79)⟩,⟨(R u18 Z1081 18),(R u107 Z2250 107),Z3866,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u92 Z1426 92),(R (R (R Z2616 u55 55) u59 59) u179 179),Z4027⟩,⟨Z574,(R u98 Z1735 98),Z2946,Z4150⟩,⟨(R u82 Z912 82),(R u56 (R u39 Z2021 39) 56),Z3489,(R u82 Z912 82)⟩,⟨(R Z1176 u95 95),(R u109 Z2309 109),Z3917,(R Z1176 u95 95)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1455,Z2681,Z4049⟩,⟨Z652,(R u34 Z1801 34),Z2989,Z652⟩,⟨Z964,Z2117,Z3602,Z964⟩,⟨Z1225,(R u109 Z2357 109),Z3938,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1280,Z2474,Z3983⟩,⟨(R u1 Z424 1),Z1509,(R u56 Z2756 56),Z4085⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R u34 Z1910 34),(R u92 Z3117 92),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨Z1048,(R (R u107 Z2220 107) u123 123),Z3756,Z1048⟩⟩,⟨⟨(R u65 Z125 65),Z1355,(R u34 (R u18 Z2557 18) 34),Z4012⟩,⟨(R u15 Z513 15),(R u34 (R u1 Z1663 1) 34),(R u56 Z2872 56),Z4135⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1971 39),Z3318,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1089 18),(R u107 Z2255 107),Z3899,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 Z1430 92),(R u119 Z2633 119),Z4032⟩,⟨(R u92 Z597 92),(R u98 Z1740 98),(R (R Z2960 u123 123) u125 125),Z4155⟩,⟨Z922,Z2052,Z3498,Z922⟩,⟨Z1190,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3922,Z1190⟩⟩,⟨⟨(R u15 Z317 15),(R (R (R Z1471 u31 31) u61 61) u157 157),Z2706,Z4057⟩,⟨(R u109 Z664 109),(R u98 Z1828 98),Z2994,(R u109 Z664 109)⟩,⟨(R u18 Z974 18),(R u34 Z2128 34),Z3635,(R u18 Z974 18)⟩,⟨Z1239,(R u109 Z2362 109),Z3943,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1288,(R (R Z2486 u111 111) u128 128),Z3987⟩,⟨(R u65 Z441 65),Z1514,(R u56 Z2768 56),Z4091⟩,⟨Z817,(R u34 Z1922 34),Z3197,Z817⟩,⟨Z1058,Z2235,Z3799,Z1058⟩⟩,⟨⟨Z173,(R (R (R Z1367 u31 31) u59 59) u155 155),(R u98 (R u82 Z2583 82) 98),Z4016⟩,⟨(R u15 Z529 15),(R u98 (R u65 Z1689 65) 98),(R (R (R u56 (R Z2881 u55 55) 56) u64 64) u184 184),Z4140⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z3324,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1115 82),(R u107 Z2259 107),Z3903,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 Z1437 92),(R u56 Z2652 56),Z4037⟩,⟨(R u15 Z619 15),(R u39 Z1752 39),Z2966,Z4160⟩,⟨Z935,(R (R Z2086 u43 43) u45 45),Z3517,Z935⟩,⟨(R u56 Z1200 56),Z2342,Z3926,(R u56 Z1200 56)⟩⟩,⟨⟨Z332,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4062⟩,⟨(R (R Z692 u16 16) u142 142),(R u98 Z1839 98),Z3003,(R (R Z692 u16 16) u142 142)⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z2145 98),Z3649,(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1248,Z2367,Z3947,Z1248⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1306 18),Z2512,Z4000⟩,⟨(R u65 Z450 65),Z1525,Z2799,Z4097⟩,⟨Z821,(R u98 Z1938 98),(R (R (R Z3201 u61 61) u64 64) u190 190),Z821⟩,⟨Z1072,Z2241,Z3823,Z1072⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1393 u95 95) u123 123),Z2597,Z4020⟩,⟨(R u107 Z548 107),(R u34 (R Z1729 u2 2) 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4144⟩,⟨(R u82 Z906 82),(R u39 Z2016 39),Z3412,(R u82 Z906 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2267,Z3912,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z287,(R u92 Z1444 92),Z2656,Z4044⟩,⟨(R u15 Z632 15),(R u107 Z1781 107),Z2972,Z4167⟩,⟨Z941,(R u109 (R u107 Z2102 107) 109),Z3525,Z941⟩,⟨Z1213,Z2349,Z3933,Z1213⟩⟩,⟨⟨Z402,(R (R Z1499 u95 95) u125 125),(R u119 Z2730 119),Z4070⟩,⟨(R Z721 u94 94),(R u39 Z1868 39),Z3017,(R Z721 u94 94)⟩,⟨Z1027,(R u98 Z2157 98),Z3670,Z1027⟩,⟨Z1260,Z2371,Z3954,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1273,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z3960⟩,⟨(R u1 Z420 1),Z1506,(R Z2751 u125 125),Z4076⟩,⟨(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143),(R Z1901 u103 103),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),(R (R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1043,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3726,Z1043⟩⟩,⟨⟨(R u1 Z102 1),(R u92 (R u82 Z1328 82) 92),Z2539,Z4007⟩,⟨(R Z509 u66 66),(R (R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64) u160 160),(R u127 (R u119 Z2850 119) 127),Z4102⟩,⟨(R Z826 u79 79),(R u39 Z1959 39),(R (R Z3228 u94 94) u125 125),(R Z826 u79 79)⟩,⟨(R u18 Z1082 18),(R u107 Z2252 107),Z3868,(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u92 Z1427 92),(R (R (R Z2619 u55 55) u59 59) u179 179),Z4028⟩,⟨(R (R (R Z588 u16 16) u28 28) u140 140),(R u98 Z1736 98),Z2948,Z4151⟩,⟨(R u82 Z914 82),(R u56 Z2025 56),Z3493,(R u82 Z914 82)⟩,⟨Z1182,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3918,Z1182⟩⟩,⟨⟨(R u39 Z310 39),Z1464,(R Z2696 u120 120),Z4050⟩,⟨(R u109 Z653 109),(R u34 Z1813 34),Z2990,(R u109 Z653 109)⟩,⟨Z966,(R u34 Z2119 34),Z3613,Z966⟩,⟨(R Z1231 u120 120),(R u109 Z2358 109),Z3939,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1282,(R (R Z2482 u111 111) u128 128),Z3984⟩,⟨(R u1 Z426 1),Z1510,(R u56 Z2757 56),Z4086⟩,⟨Z814,(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128),Z814⟩,⟨Z1051,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3765,Z1051⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R u34 (R u18 Z2560 18) 34),Z4013⟩,⟨(R u15 Z517 15),(R u34 (R u1 Z1666 1) 34),(R u56 Z2875 56),Z4136⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R (R u39 Z1979 39) u47 47) u55 55) u167 167),Z3319,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1103 82),(R u107 Z2256 107),Z3900,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u92 Z1432 92),(R u119 Z2639 119),Z4033⟩,⟨(R u92 Z599 92),(R u98 Z1742 98),(R (R Z2961 u123 123) u125 125),Z4156⟩,⟨Z924,Z2055,Z3500,Z924⟩,⟨(R u56 Z1191 56),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3923,(R u56 Z1191 56)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R (R Z1473 u31 31) u61 61) u157 157),Z2707,Z4058⟩,⟨(R Z665 u79 79),(R u98 Z1836 98),Z2995,(R Z665 u79 79)⟩,⟨(R u18 Z982 18),(R u34 Z2131 34),Z3639,(R u18 Z982 18)⟩,⟨Z1241,(R u109 Z2363 109),Z3944,Z1241⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1293 18),Z2488,Z3988⟩,⟨(R u65 Z443 65),Z1515,Z2778,Z4092⟩,⟨Z818,(R u98 Z1932 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z818⟩,⟨Z1063,Z2236,Z3800,Z1063⟩⟩,⟨⟨Z174,(R u92 Z1369 92),(R u98 (R u82 Z2586 82) 98),Z4017⟩,⟨(R Z536 u43 43),(R u98 (R u65 Z1692 65) 98),(R (R (R u56 (R Z2883 u55 55) 56) u64 64) u184 184),Z4141⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,Z3325,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1129,Z2261,Z3905,Z1129⟩⟩,⟨⟨Z275,(R u92 Z1438 92),(R u56 Z2653 56),Z4041⟩,⟨(R u15 Z620 15),(R u39 Z1765 39),Z2968,Z4161⟩,⟨Z937,(R u109 (R u107 Z2091 107) 109),Z3519,Z937⟩,⟨(R u56 Z1202 56),Z2343,Z3927,(R u56 Z1202 56)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4063⟩,⟨(R (R Z695 u16 16) u142 142),(R u98 Z1841 98),Z3004,(R (R Z695 u16 16) u142 142)⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z2148 98),Z3651,(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1251,Z2368,Z3948,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1311 u28 28) u154 154),Z2513,Z4002⟩,⟨(R u65 Z452 65),Z1606,(R Z2802 u120 120),Z4098⟩,⟨Z822,(R u98 Z1942 98),(R (R Z3224 u125 125) u128 128),Z822⟩,⟨Z1074,Z2242,Z3842,Z1074⟩⟩,⟨⟨(R u1 Z206 1),(R u92 Z1421 92),Z2598,Z4021⟩,⟨(R u107 Z554 107),(R u98 Z1730 98),(R (R (R Z2934 u59 59) u61 61) u185 185),Z4147⟩,⟨(R u82 Z907 82),(R u56 (R u39 Z2017 39) 56),Z3424,(R u82 Z907 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2268,Z3913,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R Z298 u66 66),Z1447,(R u56 Z2664 56),Z4045⟩,⟨(R Z643 u45 45),(R u107 Z1792 107),Z2977,(R Z643 u45 45)⟩,⟨Z949,(R u109 (R u107 Z2103 107) 109),Z3559,Z949⟩,⟨Z1214,(R Z2351 u45 45),Z3934,Z1214⟩⟩,⟨⟨Z403,Z1501,Z2736,Z4071⟩,⟨(R Z722 u94 94),(R Z1877 u45 45),Z3071,(R Z722 u94 94)⟩,⟨Z1032,(R u98 Z2158 98),Z3697,Z1032⟩,⟨Z1262,Z2381,Z3955,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1274,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z3981⟩,⟨(R u1 Z421 1),Z1507,Z2753,Z4077⟩,⟨(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143),Z1905,(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),(R (R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1044,(R (R u107 Z2218 107) u111 111),Z3745,Z1044⟩⟩,⟨⟨(R u1 Z104 1),(R u92 (R u82 Z1329 82) 92),Z2541,Z4008⟩,⟨(R Z510 u66 66),(R u92 Z1649 92),(R (R u119 (R Z2855 u103 103) 119) u120 120),Z4133⟩,⟨(R u18 (R u1 Z833 1) 18),(R u39 Z1962 39),(R (R Z3229 u94 94) u128 128),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u18 Z1083 18),(R u107 Z2253 107),Z3895,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 Z1428 92),(R (R (R Z2620 u55 55) u59 59) u179 179),Z4029⟩,⟨(R (R (R Z590 u16 16) u28 28) u140 140),(R u98 Z1737 98),Z2958,Z4152⟩,⟨(R u82 (R Z916 u66 66) 82),(R u56 Z2028 56),Z3495,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u56 Z1186 56),(R (R u109 Z2324 109) u111 111),Z3920,(R u56 Z1186 56)⟩⟩,⟨⟨(R u15 Z314 15),(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2699 u120 120),Z4052⟩,⟨(R u109 Z654 109),(R u98 Z1826 98),Z2991,(R u109 Z654 109)⟩,⟨Z967,(R u34 Z2122 34),Z3632,Z967⟩,⟨Z1235,(R u109 Z2359 109),Z3941,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1285,(R (R Z2484 u111 111) u128 128),Z3985⟩,⟨(R u65 Z437 65),Z1512,Z2762,Z4088⟩,⟨Z815,(R u34 Z1916 34),Z3177,Z815⟩,⟨Z1052,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3773,Z1052⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R u34 (R u18 Z2561 18) 34),Z4014⟩,⟨(R u15 Z518 15),(R u34 (R u1 Z1668 1) 34),(R u56 Z2878 56),Z4138⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),Z3321,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1109 82),(R u107 Z2257 107),Z3901,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u92 Z1433 92),(R Z2644 u123 123),Z4034⟩,⟨Z613,(R u98 (R Z1745 u66 66) 98),(R (R Z2964 u123 123) u125 125),Z4157⟩,⟨Z926,(R (R Z2060 u103 103) u120 120),Z3505,Z926⟩,⟨(R u56 Z1192 56),Z2329,Z3924,(R u56 Z1192 56)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1490,Z2719,Z4059⟩,⟨Z671,(R u98 Z1837 98),Z2997,Z671⟩,⟨(R u18 Z983 18),(R u34 Z2134 34),Z3641,(R u18 Z983 18)⟩,⟨Z1242,(R u109 Z2364 109),Z3945,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u18 Z1297 18),Z2499,Z3992⟩,⟨(R u65 Z446 65),Z1516,Z2787,Z4093⟩,⟨Z819,(R u98 Z1936 98),(R (R (R Z3199 u61 61) u64 64) u190 190),Z819⟩,⟨Z1064,Z2239,Z3810,Z1064⟩⟩,⟨⟨(R Z191 u66 66),(R u92 Z1370 92),(R u98 (R u82 Z2587 82) 98),Z4018⟩,⟨(R u107 Z542 107),(R u98 (R u65 Z1694 65) 98),(R (R (R u56 (R Z2884 u55 55) 56) u64 64) u184 184),Z4142⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z2013 39),Z3327,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1135,Z2262,Z3909,Z1135⟩⟩,⟨⟨Z276,(R u92 Z1439 92),(R u56 Z2654 56),Z4042⟩,⟨(R u15 Z621 15),(R Z1770 u43 43),Z2969,Z4165⟩,⟨Z938,(R u107 Z2093 107),Z3521,Z938⟩,⟨Z1210,Z2344,Z3931,Z1210⟩⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z2726 u55 55) u61 61) u181 181),Z4064⟩,⟨(R Z718 u94 94),Z1852,Z3015,(R Z718 u94 94)⟩,⟨Z1023,(R u98 Z2151 98),Z3661,Z1023⟩,⟨Z1254,Z2369,Z3952,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u92 (R u82 Z1316 82) 92),Z2525,Z4004⟩,⟨Z469,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),(R Z2805 u120 120),Z4099⟩,⟨Z823,(R u98 Z1943 98),(R (R (R Z3225 u94 94) u125 125) u128 128),Z823⟩,⟨Z1076,Z2243,Z3849,Z1076⟩⟩,⟨⟨(R u1 Z207 1),(R u92 Z1424 92),Z2604,Z4025⟩,⟨(R u107 Z558 107),(R u98 Z1731 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4148⟩,⟨(R u82 Z909 82),(R u56 (R u39 Z2019 39) 56),Z3445,(R u82 Z909 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2275,Z3915,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z300,Z1452,(R u56 Z2665 56),Z4047⟩,⟨Z650,(R Z1795 u103 103),Z2978,Z650⟩,⟨Z952,(R u107 Z2106 107),Z3560,Z952⟩,⟨Z1216,(R Z2354 u45 45),Z3935,Z1216⟩⟩,⟨⟨Z404,Z1502,(R u119 Z2738 119),Z4072⟩,⟨(R Z723 u94 94),(R u109 Z1886 109),Z3085,(R Z723 u94 94)⟩,⟨Z1037,(R u98 Z2160 98),Z3703,Z1037⟩,⟨Z1265,Z2435,Z3956,Z1265⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1277,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z3982⟩,⟨(R u1 Z423 1),Z1508,(R u56 Z2755 56),Z4078⟩,⟨(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143),(R u34 Z1906 34),(R u92 Z3113 92),(R (R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47) u143 143)⟩,⟨Z1046,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3749,Z1046⟩⟩,⟨⟨(R u65 Z116 65),Z1341,(R u34 (R u18 Z2551 18) 34),Z4011⟩,⟨Z512,(R (R (R Z1656 u94 94) u95 95) u128 128),(R u56 Z2871 56),Z4134⟩,⟨(R u18 (R u1 Z836 1) 18),(R u39 Z1965 39),Z3317,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u18 Z1087 18),(R u107 Z2254 107),Z3896,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 Z1429 92),(R u119 Z2632 119),Z4031⟩,⟨(R u92 Z594 92),(R u98 Z1739 98),(R (R Z2959 u123 123) u125 125),Z4153⟩,⟨Z917,(R u56 Z2031 56),Z3496,Z917⟩,⟨(R u56 Z1189 56),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3921,(R u56 Z1189 56)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R (R (R Z1470 u31 31) u61 61) u157 157),Z2700,Z4056⟩,⟨(R u109 Z663 109),(R u98 Z1827 98),Z2992,(R u109 Z663 109)⟩,⟨(R u18 Z971 18),(R u34 Z2125 34),Z3633,(R u18 Z971 18)⟩,⟨Z1236,(R u109 Z2361 109),Z3942,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1286,(R (R Z2485 u111 111) u128 128),Z3986⟩,⟨(R u65 Z440 65),Z1513,(R u56 Z2767 56),Z4090⟩,⟨Z816,(R u34 Z1917 34),Z3194,Z816⟩,⟨Z1057,Z2223,Z3774,Z1057⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R u98 (R u82 Z2577 82) 98),Z4015⟩,⟨(R u15 Z524 15),(R u34 (R u1 Z1669 1) 34),(R (R (R u56 (R Z2880 u55 55) 56) u64 64) u184 184),Z4139⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z3323,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1114 82),(R u107 Z2258 107),Z3902,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u92 Z1436 92),Z2647,Z4035⟩,⟨Z618,Z1746,Z2965,Z4159⟩,⟨Z934,Z2064,Z3506,Z934⟩,⟨(R u56 Z1197 56),Z2341,Z3925,(R u56 Z1197 56)⟩⟩,⟨⟨Z329,(R (R Z1494 u94 94) u95 95),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4060⟩,⟨Z681,(R u98 Z1838 98),Z2998,Z681⟩,⟨(R u92 (R u82 Z998 82) 92),(R u34 Z2135 34),Z3644,(R u92 (R u82 Z998 82) 92)⟩,⟨Z1247,(R u109 Z2365 109),Z3946,Z1247⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u18 Z1305 18),Z2511,Z3999⟩,⟨(R u65 Z449 65),Z1519,Z2788,Z4094⟩,⟨Z820,(R u98 Z1937 98),(R (R (R Z3200 u61 61) u64 64) u190 190),Z820⟩,⟨Z1069,Z2240,Z3813,Z1069⟩⟩,⟨⟨Z194,(R u92 Z1375 92),Z2594,Z4019⟩,⟨(R u107 Z547 107),(R u98 (R u65 Z1695 65) 98),Z2912,Z4143⟩,⟨(R u82 Z902 82),(R u56 (R u39 Z2014 39) 56),Z3328,(R u82 Z902 82)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2266,Z3911,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z281,(R u92 Z1440 92),Z2655,Z4043⟩,⟨(R u15 Z630 15),(R u107 Z1780 107),Z2971,Z4166⟩,⟨Z940,(R u109 Z2096 109),Z3524,Z940⟩,⟨Z1211,Z2345,Z3932,Z1211⟩⟩,⟨⟨Z400,(R (R Z1498 u94 94) u125 125),(R u119 Z2727 119),Z4066⟩,⟨(R Z720 u94 94),(R u39 Z1855 39),Z3016,(R Z720 u94 94)⟩,⟨Z1025,(R u98 Z2154 98),Z3665,Z1025⟩,⟨Z1256,Z2370,Z3953,Z1256⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1322 82),Z2537,Z4005⟩,⟨(R Z483 u2 2),(R (R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64) u160 160),(R u127 (R u119 Z2843 119) 127),Z4100⟩,⟨(R Z824 u79 79),(R u98 Z1944 98),(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z824 u79 79)⟩,⟨(R u18 Z1077 18),(R Z2247 u43 43),Z3854,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z211 1),(R u92 Z1425 92),(R (R (R Z2615 u55 55) u59 59) u179 179),Z4026⟩,⟨(R Z559 u79 79),(R u98 Z1732 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4149⟩,⟨(R u82 Z910 82),(R u39 Z2020 39),Z3488,(R u82 Z910 82)⟩,⟨(R u119 Z1159 119),(R u109 Z2307 109),Z3916,(R u119 Z1159 119)⟩⟩,⟨⟨(R u15 Z308 15),Z1453,Z2671,Z4048⟩,⟨(R u109 Z651 109),Z1799,Z2981,(R u109 Z651 109)⟩,⟨Z960,(R u109 Z2109 109),Z3561,Z960⟩,⟨Z1222,(R u109 Z2356 109),Z3937,Z1222⟩⟩,⟨⟨(R u1 Z411 1),Z1503,(R u119 Z2739 119),Z4073⟩,⟨(R u15 Z735 15),(R u109 Z1887 109),(R (R (R Z3092 u59 59) u64 64) u188 188),(R u15 Z735 15)⟩,⟨Z1038,(R u98 Z2161 98),Z3704,Z1038⟩,⟨Z1267,Z2446,Z3958,Z1267⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
