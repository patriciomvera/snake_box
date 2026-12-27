import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2404506 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213631667) (lf 190221686226970) (lf 3244369)) (node (lf 114908697059465) (lf 12416589985) (lf 1108013067185733798) (lf 3441023)) (node (lf 3959660571) (lf 6241787981) (lf 1666395641519685682) (lf 15033811040)) (node (lf 10847144904496058220550) (lf 8855378520966094717072) (lf 3162371) (lf 133057014022256))) (node (node (lf 11208351879) (lf 1396146674501828646) (lf 123709890928797) (lf 3408225)) (node (lf 10403111059) (lf 1630279) (lf 131957033582792) (lf 128652524994576)) (node (lf 85835946946058649289785356) (lf 44535523106831) (lf 68727597867123) (lf 133053121708086)) (node (lf 12550791339) (lf 14832804051) (lf 3391773) (lf 12550791339))) (node (node (lf 5033385995) (lf 66524279136281) (lf 123710025113761) (lf 3457387)) (node (lf 3691192343) (lf 7047028807) (lf 129758144512170) (lf 133051108442136)) (node (lf 157232310468622) (lf 999912930287337614) (lf 2039929) (lf 16241279043)) (node (lf 1450125) (lf 188022394503190) (lf 3277107) (lf 1450125))) (node (node (lf 43431850270727) (lf 102816351084699) (lf 16242262243) (lf 3375481)) (node (lf 84628054144109948558278664) (lf 58829174317131) (lf 13577380161132188991536) (lf 10469998620)) (node (lf 123705863938193) (lf 62127843385361) (lf 68727329366109) (lf 15033401440)) (node (lf 11879702673) (lf 66526963769369) (lf 3227973) (lf 11879702673)))) (node (node (node (lf 9799024774) (lf 133053390700723) (lf 6510321741) (lf 3424599)) (node (lf 7674638247921714299016) (lf 12617908384) (lf 62129454243913) (lf 3277185)) (node (lf 221195) (lf 14027432139) (lf 134706483716275) (lf 16107552880)) (node (lf 100067236438150) (lf 942163) (lf 3293443) (lf 16241361010))) (node (node (lf 13356032135) (lf 101717107957927) (lf 15034212558) (lf 3514795)) (node (lf 14161240211) (lf 6912860231) (lf 59930565173323) (lf 9664692240)) (node (lf 6936696433977169445004) (lf 1504246261309030414) (lf 68727597867061) (lf 123157785346106)) (node (lf 15772115115) (lf 16443449557) (lf 3440927) (lf 15772115115))) (node (node (lf 11476787339) (lf 16711622839) (lf 1013431976714764448) (lf 3375473)) (node (lf 188435) (lf 14027399367) (lf 68727060930667) (lf 11678220316)) (node (lf 2214830105) (lf 44535523155985) (lf 13872528070710125068344) (lf 13825253454)) (node (lf 1941645) (lf 8120901717) (lf 3473719) (lf 1941645))) (node (node (lf 9961593089371192508422) (lf 102816283967642) (lf 958565) (lf 3473785)) (node (lf 101715631349897) (lf 58829174300683) (lf 132507057856689) (lf 13825064995)) (node (lf 15100813465) (lf 132505178595533) (lf 14020102025498824769596) (lf 16241279077)) (node (lf 1974449) (lf 136903762026649) (lf 3162439) (lf 1974449)))) (node (node (node (lf 4764852231) (lf 4094074931) (lf 6241820701) (lf 3359067)) (node (lf 3422740499) (lf 614467) (lf 66528037642313) (lf 9663963152)) (node (lf 102814874558603) (lf 15906513101) (lf 133605898215603) (lf 102266795671606)) (node (lf 3825541159) (lf 14228807826) (lf 3482023) (lf 3825541159))) (node (node (lf 109960827576454) (lf 1107986675685277862) (lf 12987084341976316444704) (lf 3342691)) (node (lf 46731190542357) (lf 98531217785703672605851654) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 114912858300559) (lf 16443654356) (lf 131953878499386)) (node (lf 129204361715851) (lf 16443416725) (lf 3178789) (lf 129204361715851))) (node (node (lf 13624500363) (lf 33539064487979) (lf 1859683) (lf 3506545)) (node (lf 3691175943) (lf 14564335817) (lf 13429734148749317144652) (lf 113260167282716)) (node (lf 6509830169) (lf 62128917192783) (lf 136905641238745) (lf 133054732320846)) (node (lf 96768768688294) (lf 6510288921) (lf 3391803) (lf 96768768688294))) (node (node (lf 113809185431687) (lf 68723570810909) (lf 1612345848116068390) (lf 3375485)) (node (lf 7969822190145161576596) (lf 129206375243915) (lf 132506990543024) (lf 16107044899)) (node (lf 352291) (lf 123709085573265) (lf 2015454) (lf 131956831289446)) (node (lf 32439284441139) (lf 136903761928345) (lf 3359055) (lf 32439284441139)))) (node (node (node (lf 79187223900077411688054791) (lf 7852236853) (lf 68725987057749) (lf 3490139)) (node (lf 10134659219) (lf 1679561) (lf 132506789404873) (lf 113259361976336)) (node (lf 102264984453258) (lf 15906480269) (lf 9076897096180008894642) (lf 12214640694)) (node (lf 1400875) (lf 6241853525) (lf 3424519) (lf 1400875))) (node (node (lf 1812062219) (lf 1515577) (lf 123710025212113) (lf 3506535)) (node (lf 116558702747794) (lf 126457260597382) (lf 130307900334283) (lf 10201374744)) (node (lf 2214780943) (lf 999913480378728646) (lf 16712130743) (lf 13825065027)) (node (lf 1548459) (lf 5973270551) (lf 3309863) (lf 1548459))) (node (node (lf 86321394720907) (lf 1414163272303001626) (lf 106994141370980030466244642) (lf 3506547)) (node (lf 1253401) (lf 15638012041) (lf 16175177933) (lf 128653330300956)) (node (lf 53328528777233) (lf 53331750395921) (lf 1121531563521933496) (lf 128657893703776)) (node (lf 1450033) (lf 66526963769429) (lf 3350935) (lf 1450033))) (node (node (lf 927820697673220230) (lf 1548445) (lf 128108608413863) (lf 3506557)) (node (lf 1269787) (lf 1679437) (lf 64329148424243) (lf 12215238710)) (node (lf 1368103) (lf 132506252353737) (lf 8658034801) (lf 131957099724906)) (node (lf 63225878437907) (lf 6241738779) (lf 3490127) (lf 63225878437907))))) (node (node (node (node (lf 1138823) (lf 133602945163411) (lf 190221015138330) (lf 3293521)) (node (lf 114909770817679) (lf 103366442483872) (lf 1108012517094375590) (lf 3473791)) (node (lf 3959644179) (lf 7315529805) (lf 1666395090623021106) (lf 1425509)) (node (lf 100617059360903) (lf 1728595) (lf 3187075) (lf 136355548954736))) (node (node (lf 13355835527) (lf 1396146674501828630) (lf 123709890863261) (lf 3440993)) (node (lf 12013723795) (lf 5302198343) (lf 136355080093896) (lf 131951059927056)) (node (lf 85837127537679366701088780) (lf 43435743043599) (lf 66528306159669) (lf 136351656640566)) (node (lf 11745452171) (lf 16443416787) (lf 3522845) (lf 11745452171))) (node (node (lf 5033517067) (lf 66524279119897) (lf 123709890961569) (lf 3539307)) (node (lf 204823) (lf 5973352521) (lf 129758144315562) (lf 136349643374616)) (node (lf 157232310435854) (lf 1712209) (lf 66528306077785) (lf 16643981379)) (node (lf 1941681) (lf 188021991850006) (lf 3309875) (lf 1941681))) (node (node (lf 5301739535) (lf 103366643826858) (lf 827491) (lf 3408249)) (node (lf 101715094462601) (lf 7181279307) (lf 13577380161132188794928) (lf 1425443)) (node (lf 15100813469) (lf 62128917192721) (lf 68726792364093) (lf 15435874405)) (node (lf 16174686383) (lf 66526426767385) (lf 3260741) (lf 16174686383)))) (node (node (node (lf 1105927) (lf 133053122240658) (lf 8389402717) (lf 3473751)) (node (lf 7674638256168252850316) (lf 12349472928) (lf 62129454243881) (lf 3309953)) (node (lf 483355) (lf 14832738507) (lf 134706483585203) (lf 16241770610)) (node (lf 126455515504774) (lf 679955) (lf 3326211) (lf 16644014200))) (node (node (lf 13745036271623) (lf 101717107957911) (lf 1843297) (lf 3539297)) (node (lf 14161436819) (lf 5302181895) (lf 59930565173291) (lf 85772107743256)) (node (lf 8117288054694580748428) (lf 1504245711217672206) (lf 112434528969722038816768052) (lf 12483076154)) (node (lf 15771984011) (lf 14564368533) (lf 3473695) (lf 15771984011))) (node (node (lf 13624270987) (lf 136901614297241) (lf 1013431976714698912) (lf 3441009)) (node (lf 3691175943) (lf 14564270279) (lf 62129722712141) (lf 100066027552796)) (node (lf 2214830097) (lf 53331750412361) (lf 13872528070709319761976) (lf 126457662455886)) (node (lf 97318524510375) (lf 5973385241) (lf 3506487) (lf 97318524510375))) (node (node (lf 96216999387275) (lf 1548349) (lf 1892455) (lf 3506553)) (node (lf 119309428007049) (lf 7181262859) (lf 132506789224625) (lf 15033172003)) (node (lf 15100813457) (lf 123709085573321) (lf 14020102025498287898684) (lf 16643981413)) (node (lf 16174686353) (lf 136904298930377) (lf 3342663) (lf 16174686353)))) (node (node (node (lf 2617434119) (lf 7852171315) (lf 8389369933) (lf 3391835)) (node (lf 5570224147) (lf 680003) (lf 66528037642281) (lf 11678122000)) (node (lf 85772310036618) (lf 14027432077) (lf 1108019665061036242) (lf 12214362166)) (node (lf 7046766631) (lf 1744981) (lf 3514795) (lf 7046766631))) (node (node (lf 109961364447366) (lf 1107986675685277846) (lf 12987084341976316379168) (lf 3359079)) (node (lf 117108525703317) (lf 127007486189767) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 8117414157133615890572) (lf 122609573945487) (lf 16645005524) (lf 133053390143546)) (node (lf 129205167022219) (lf 9003002018649834406036) (lf 3195173) (lf 129205167022219))) (node (node (lf 7453250302387237781643) (lf 33539064487963) (lf 63229100089443) (lf 3391859)) (node (lf 100615582834835) (lf 15638077641) (lf 132507057873101) (lf 123155772080156)) (node (lf 6509830161) (lf 53331750412305) (lf 136905641238713) (lf 136353267253326)) (node (lf 96768768688270) (lf 8120901705) (lf 3440955) (lf 96768768688270))) (node (node (lf 113811198713999) (lf 1548475) (lf 1612345298024710182) (lf 3391869)) (node (lf 7969822186296669536392) (lf 129206509461643) (lf 132506722107568) (lf 16241279011)) (node (lf 417827) (lf 132505178595473) (lf 8658067577) (lf 133056342933606)) (node (lf 32439284424723) (lf 1008925627771322520) (lf 3408207) (lf 32439284424723)))) (node (node (node (lf 9597689991) (lf 1499191) (lf 68725987057741) (lf 3539291)) (node (lf 10403094675) (lf 1745097) (lf 136904835915977) (lf 123154966773776)) (node (lf 1286173) (lf 1695823) (lf 1099011914909499570) (lf 126456051843126)) (node (lf 58827831861259) (lf 7852466261) (lf 3244301) (lf 58827831861259))) (node (node (lf 2885804043) (lf 66524279136309) (lf 123710025212065) (lf 3211625)) (node (lf 1237015) (lf 1646665) (lf 130307900334251) (lf 126454038577176)) (node (lf 1812127759) (lf 936862535504150670) (lf 16577880295) (lf 15033172035)) (node (lf 1400973) (lf 5570617367) (lf 3162411) (lf 1400973))) (node (node (lf 13758603405) (lf 1414163272302936090) (lf 133606435250403) (lf 3539315)) (node (lf 31338296188951) (lf 8560262142083443769480) (lf 1974385) (lf 131951865233436)) (node (lf 10805813401) (lf 62127843418129) (lf 1121531563521802424) (lf 131956428636256)) (node (lf 1450159) (lf 53332287332377) (lf 3547567) (lf 1450159))) (node (node (lf 1187857) (lf 12685090993) (lf 135805189808295) (lf 3359103)) (node (lf 1946378251) (lf 5436448843) (lf 63228563054643) (lf 12483674170)) (node (lf 56628540153895) (lf 123709085524113) (lf 8658034785) (lf 133056611369066)) (node (lf 92484965266054652776169490) (lf 5570650139) (lf 3539279) (lf 92484965266054652776169490))))) (node (node (node (node (lf 1204359) (lf 133603213598867) (lf 1810525) (lf 3359063)) (node (lf 6493974569610265067656) (lf 12617973936) (lf 1908841) (lf 3506559)) (node (lf 221203) (lf 7315628109) (lf 135806129692899) (lf 15436464230)) (node (lf 127005875364007) (lf 696403) (lf 3227907) (lf 16107143280))) (node (node (lf 11208417415) (lf 1396146674501730326) (lf 121510263619740) (lf 3473761)) (node (lf 14161207443) (lf 56630151028807) (lf 136355549880520) (lf 133050571571216)) (node (lf 85837127663781805736280076) (lf 1504246261309063238) (lf 68727329415253) (lf 12214829110)) (node (lf 15772016811) (lf 14295916693) (lf 3359007) (lf 15772016811))) (node (node (lf 13624254603) (lf 11511025036863824265240) (lf 123709622460577) (lf 3309933)) (node (lf 3691192343) (lf 7047094345) (lf 129207784521898) (lf 10201563160)) (node (lf 157231907782670) (lf 53331750412365) (lf 13872528070710125199448) (lf 1015875)) (node (lf 1548429) (lf 1777753) (lf 3408183) (lf 1548429))) (node (node (lf 5301723147) (lf 103366643826842) (lf 860261) (lf 3424633)) (node (lf 119309428007063) (lf 7181295691) (lf 13577380161131920359472) (lf 12214255651)) (node (lf 10805780625) (lf 101553901350691461298487368) (lf 14020102025498824900700) (lf 15704342629)) (node (lf 132503030849681) (lf 136904298930389) (lf 3293509) (lf 132503030849681)))) (node (node (node (lf 1543626759) (lf 133053390676114) (lf 6510321693) (lf 3490135)) (node (lf 7674638256168252833928) (lf 103366442483872) (lf 66527500755017) (lf 83572547584016)) (node (lf 3959644179) (lf 15906480331) (lf 135805995344083) (lf 16644423800)) (node (lf 126456052375686) (lf 7718199315) (lf 3350935) (lf 126456052375686))) (node (node (lf 84122371432583) (lf 135802102669479) (lf 53332287299617) (lf 3162467)) (node (lf 7748434236364146507923) (lf 56630151012359) (lf 59930564976683) (lf 10200834072)) (node (lf 8117414157133615939732) (lf 114912858300615) (lf 112434676543674628493180980) (lf 126456320278586)) (node (lf 102816082649227) (lf 16443482325) (lf 3490079) (lf 102816082649227))) (node (node (lf 11476885643) (lf 16711622809) (lf 1013431976446263456) (lf 3457393)) (node (lf 188423) (lf 15638012103) (lf 68726792478797) (lf 102265050841116)) (node (lf 6509830173) (lf 62127843434569) (lf 136905775456473) (lf 128656685744206)) (node (lf 96218744414351) (lf 6510288969) (lf 3522871) (lf 96218744414351))) (node (node (lf 113809185431691) (lf 68723570860085) (lf 1612345848116297798) (lf 3187075)) (node (lf 6789122479188201341064) (lf 99740291179273090748661770) (lf 132506990739664) (lf 15435874339)) (node (lf 1008894837687255184) (lf 132505178595529) (lf 3129472) (lf 1015909)) (node (lf 16174686353) (lf 123709622395033) (lf 3162443) (lf 16174686353)))) (node (node (node (lf 4764917767) (lf 4094107701) (lf 6241755165) (lf 3440987)) (node (lf 3422773267) (lf 811075) (lf 108807751488355205353373736) (lf 100065222246416)) (node (lf 102265051635858) (lf 15906611405) (lf 1108019665061036210) (lf 113261912113206)) (node (lf 3825606697) (lf 5973385299) (lf 3547567) (lf 3825606697))) (node (node (lf 1138699) (lf 1107986675685179542) (lf 12987084341976047943712) (lf 3424615)) (node (lf 85772108734610) (lf 127007486173319) (lf 1630362445917274154) (lf 113259898847256)) (node (lf 2214813719) (lf 113813078204559) (lf 16712130803) (lf 136351925076026)) (node (lf 1053944579064422538) (lf 5973368903) (lf 3309861) (lf 1053944579064422538))) (node (node (lf 15944059559947) (lf 33539064422427) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 100615582834823) (lf 14027399305) (lf 16175177963) (lf 10469810204)) (node (lf 18143888220177) (lf 62127843434513) (lf 136904835801273) (lf 13825441870)) (node (lf 96768768655502) (lf 5973286937) (lf 3506491) (lf 96768768655502))) (node (node (lf 113811198697611) (lf 12685107357) (lf 128108608643239) (lf 3416479)) (node (lf 7969822190145161576584) (lf 113263389532298) (lf 1990771) (lf 16643981347)) (node (lf 811043) (lf 132506252353741) (lf 8658067569) (lf 136354877866086)) (node (lf 63225878470707) (lf 1117012018828214424) (lf 3440975) (lf 63225878470707)))) (node (node (node (lf 11208302727) (lf 31339772796951) (lf 68725987057693) (lf 3318163)) (node (lf 12013707411) (lf 1745101) (lf 136905372803273) (lf 9664503824)) (node (lf 33537319477275) (lf 44535523139655) (lf 1108019114164240562) (lf 128655075131446)) (node (lf 1342104577679573002) (lf 7852499029) (lf 3244303) (lf 1342104577679573002))) (node (node (lf 5033287691) (lf 31339772715033) (lf 123710025179345) (lf 3309929)) (node (lf 1677910035) (lf 5436416071) (lf 130307900137643) (lf 128653061865496)) (node (lf 1288047087359016974) (lf 999913480378728590) (lf 16577880247) (lf 15435874371)) (node (lf 1941675) (lf 188022394601542) (lf 3309867) (lf 1941675))) (node (node (lf 1171471) (lf 1414162721943142426) (lf 15705358563) (lf 3309941)) (node (lf 48930482233367) (lf 1663051) (lf 62129722695761) (lf 133051376877596)) (node (lf 123705863938201) (lf 62128917192777) (lf 1121531562716496056) (lf 133055940280416)) (node (lf 11879702673) (lf 66526963769417) (lf 3178821) (lf 11879702673))) (node (node (lf 44531361882121) (lf 12685090977) (lf 1108013067185963206) (lf 3383707)) (node (lf 3959660571) (lf 6241755211) (lf 1666395641519816786) (lf 1425475)) (node (lf 56628540137479) (lf 132506252353681) (lf 8657969249) (lf 136355146301546)) (node (lf 92487031319405306755432466) (lf 190221686292554) (lf 3178833) (lf 92487031319405306755432466))))) (node (node (node (node (lf 1204363) (lf 102266796662930) (lf 6510321749) (lf 3408215)) (node (lf 7674566190327676371080) (lf 12617973920) (lf 66528037642343) (lf 3539327)) (node (lf 3959644171) (lf 7315496973) (lf 134706483716307) (lf 15704899690)) (node (lf 127005338427527) (lf 7718215763) (lf 3260675) (lf 136355683172466))) (node (node (lf 13355901063) (lf 1396146124410372118) (lf 15101321423) (lf 3490145)) (node (lf 12013756563) (lf 6912811079) (lf 1925227) (lf 136349106503696)) (node (lf 121508719730837) (lf 1504246261309063182) (lf 68727597867093) (lf 113262180548666)) (node (lf 12550758539) (lf 14832836821) (lf 3408159) (lf 12550758539))) (node (node (lf 10403045515) (lf 12416639129) (lf 1013431976714764496) (lf 3285391)) (node (lf 3691175955) (lf 7047159881) (lf 1941613) (lf 10469269532)) (node (lf 1318945) (lf 62127843434573) (lf 13872528070710125199416) (lf 123159127523406)) (node (lf 1941693) (lf 6510288981) (lf 3424567) (lf 1941693))) (node (node (lf 5301723143) (lf 103366643761306) (lf 893029) (lf 3449251)) (node (lf 119309428007061) (lf 5302214667) (lf 132507057856721) (lf 12482723875)) (node (lf 123705863905425) (lf 123709085573325) (lf 14020102025498824900668) (lf 16107044965)) (node (lf 1450129) (lf 123709622493337) (lf 3342661) (lf 1450129)))) (node (node (node (lf 2617368583) (lf 3825639475) (lf 8389369941) (lf 3539287)) (node (lf 1812127763) (lf 581699) (lf 66527500754985) (lf 85771570872336)) (node (lf 102814874558611) (lf 14832771277) (lf 135805995344051) (lf 1425532)) (node (lf 3288670247) (lf 133604958691475) (lf 3449251) (lf 3288670247))) (node (node (lf 83572548509830) (lf 100617327796375) (lf 12987084341976316444752) (lf 3309923)) (node (lf 15944596496403) (lf 6912794631) (lf 58830516477995) (lf 11678187544)) (node (lf 8117414157133615939724) (lf 122609573945547) (lf 136905641320661) (lf 128655343566906)) (node (lf 129205167055019) (lf 14832803989) (lf 3522847) (lf 129205167055019))) (node (node (lf 13624369291) (lf 136351858475160) (lf 1013430876934635680) (lf 3482023)) (node (lf 450583) (lf 13490512009) (lf 68727060930637) (lf 10469531676)) (node (lf 2214797329) (lf 44535523123217) (lf 136905775456441) (lf 131955220676686)) (node (lf 792729753094504590) (lf 8120967257) (lf 3211577) (lf 792729753094504590))) (node (node (lf 96216999387271) (lf 68723570860061) (lf 1612345848116297766) (lf 3219847)) (node (lf 7969714099905612644488) (lf 129206509478091) (lf 132506990739632) (lf 15704342563)) (node (lf 319523) (lf 132506252353743) (lf 2023647) (lf 128658296356966)) (node (lf 1466419) (lf 136904298930329) (lf 3342667) (lf 1466419)))) (node (node (node (lf 4765048839) (lf 7852204085) (lf 8389369885) (lf 3473755)) (node (lf 5570256915) (lf 11953940565911115726914) (lf 136905372803303) (lf 102264245534736)) (node (lf 102265051635850) (lf 14832738445) (lf 1108019665060905138) (lf 123157516910646)) (node (lf 7046897705) (lf 6241820755) (lf 3383707) (lf 7046897705))) (node (node (lf 2885787659) (lf 1107986125593821334) (lf 123710025212121) (lf 3457383)) (node (lf 116558434312338) (lf 113263121064070) (lf 1630361895557480490) (lf 123155503644696)) (node (lf 2214813711) (lf 122609439694991) (lf 16712130791) (lf 12483264570)) (node (lf 1450155) (lf 5973368855) (lf 3326245) (lf 1450155))) (node (node (lf 1207006482650996746) (lf 1414163272303001642) (lf 106994141352965631956762658) (lf 3473779)) (node (lf 83573018345606) (lf 15638143177) (lf 15906726093) (lf 126454307012636)) (node (lf 53328528777241) (lf 62128917192781) (lf 1121531563521933528) (lf 126458870415456)) (node (lf 96218677297294) (lf 8120901657) (lf 3522875) (lf 96218677297294))) (node (node (lf 783705509597364358) (lf 12685107357) (lf 135805324288167) (lf 3441021)) (node (lf 7969822190145161560200) (lf 128656552321162) (lf 64329148555347) (lf 1015843)) (node (lf 1315106070263562274) (lf 123709085556881) (lf 8658067553) (lf 15436054630)) (node (lf 63225610002451) (lf 6241804315) (lf 3457359) (lf 63225610002451)))) (node (node (node (lf 10134610055) (lf 30239992635415) (lf 68725718556701) (lf 3375457)) (node (lf 14161191059) (lf 14228750536) (lf 1117024664621465800) (lf 126453501706256)) (node (lf 51129505521691) (lf 44535523139599) (lf 2007157) (lf 131953610063926)) (node (lf 1342130965958639626) (lf 14564368595) (lf 3424537) (lf 1342130965958639626))) (node (node (lf 2885902347) (lf 66524279136297) (lf 123710025179297) (lf 3391851)) (node (lf 1677910023) (lf 5973286983) (lf 129758144512202) (lf 131951596797976)) (node (lf 157232310468630) (lf 999913480378695822) (lf 16577781943) (lf 16107044931)) (node (lf 1548465) (lf 188022394601494) (lf 3326251) (lf 1548465))) (node (node (lf 43431850270731) (lf 103916399648939) (lf 16242229475) (lf 3252619)) (node (lf 48932092911641) (lf 5302231115) (lf 13577380161132188991568) (lf 136349911810076)) (node (lf 10805813393) (lf 53331750363153) (lf 70926889361469) (lf 136354475212896)) (node (lf 16174686383) (lf 53332287234073) (lf 3195205) (lf 16174686383))) (node (node (lf 88520417992841) (lf 12685025441) (lf 1108013067185963174) (lf 3408255)) (node (lf 237595) (lf 7315497035) (lf 1666395641519816754) (lf 13825851470)) (node (lf 10846928731713944436742) (lf 8265082710607389065360) (lf 14167680481138641338464) (lf 15704490090)) (node (lf 102816619585683) (lf 190221686292506) (lf 3211601) (lf 102816619585683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ba3c6c3510649 0xa7a3c7c16f02ea 0x19f4319479185a2 0x169633e85a48f27) (w 0x1e563ab84870ebd 0x1e0c3ad83e10d7d 0x1e66085813e8f2f 0x19923cdc0f904c9)) (q (w 0x199c325479d8cce 0x1ca23cfc6650c97 0x116c23e47a18216 0x1e9624387048f47) (w 0x15123d3c6670c45 0x169430f47a9890e 0x165c33d856c8f57 0x1eb633e86608b2f))) (q (q (w 0x187c3d7c67d0cf5 0x10d43d9c56d0f63 0x11b43c986608f6b 0x1a7a3c9c4870f52) (w 0x16d23dbc77106c6 0xa5c0bb85e50c3a 0x1eee2c886368f73 0x1ebc33047bd88e6)) (q (w 0x1ea43dfc56d0f5f 0x1f0e18487908f83 0x19ec3e2c67d0c91 0x16ba3e3c56d09ca) (w 0x6bc0eb47c98b2a 0x1f3610082328f97 0x1a1a3e7c6850ad9 0x16bc3e8c56d0b2a)))) (q (q (q (w 0x1f5606787988fa7 0x5023ebc0bb0465 0x81400447d98216 0x14a413685668fb7) (w 0x1f14319426d8ae6 0x12c26147dd89be 0x9ac3cd47df83a6 0x54406081428f37)) (q (w 0x1f8e24b84ee8fc3 0x18823f2c2750e6d 0x11323f3c6730cea 0x18a431347e986de) (w 0x1fb632785f68fd7 0x1fbe2b683290d06 0x17e23f8c3790899 0x163c2e347f38c52))) (q (q (w 0x171e3d584328b1f 0x43e08781110011 0x187c3fac67d0c21 0x17562c985d48fef) (w 0x169c2e8c6750ba1 0x17562ea86188ff3 0xa2a3fdc7f50ce1 0x1ffe14387fd837e)) (q (w 0x1732400c6810ad9 0x70c14447d18fa2 0x20160c281d09007 0x45608b80070229) (w 0x172a08bc367053d 0x201e2d682250b26 0x16a4404c6670c11 0x1812406c3c11017))))) (q (q (q (q (w 0x163c2d4480f8cfa 0x204e0ed82889023 0x19ca40ac80f0c3d 0x164c2d648178cea) (w 0x2066406813c8b27 0x16da40dc5dd052d 0x15c22c6c1770b1a 0x11c0eb45b78a7a)) (q (w 0x207e0f18284903b 0x1302410c5d10b89 0x109c2b8482388b6 0x209e33e85f0904b) (w 0x181c414c6750c25 0x20b63f685aa9057 0x15cc3af482f8652 0x15f43af48318aee))) (q (q (w 0x1eec30548338af2 0x20de0f48288906b 0x20e636285750d7d 0x91c41dc1690ffd) (w 0xebc09380b8907b 0x1bfc4178142824f 0xce4185829e907f 0x20340a148418896)) (q (w 0x21061b388409087 0x74204cc099024d 0x21162788127837a 0x11c2423c36f03be) (w 0x20741334849890e 0xb4c251481d835a 0x1b5a425c4f109de 0x1a12426c72d01fa)))) (q (q (q (w 0x1f4c0a146858c52 0x1d6c2bd8782909f 0xb5c27948339066 0x1644326485185a2) (w 0x214e1e7870c8b23 0x215636984170ec1 0x215e0dc81c70985 0x174c32ac6670ca9)) (q (w 0xd0418482f68ba7 0x19b42c04859867e 0x5dc00085b110b7 0x194e33a86528b63) (w 0x16062c185810001 0x160e0eb81b703a9 0x15a22cac5950bad 0x114425f45d78a42))) (q (q (w 0x13402784c490bb 0x1f163e285f090bf 0x882430c1af03a5 0x14d422f42219042) (w 0x193c32048218a6e 0x6e40df81d290c7 0x219e0fa825890cb 0x13b231fc6750c7d)) (q (w 0x19b42f64869898e 0x21ae29087548bdb 0x152a436c36f088d 0x764271486f890a) (w 0x21ce264856a90e3 0x138a43ac80f0c91 0x199c31a48778992 0x21ee1d3829e90f3)))))) (q (q (q (q (q (w 0x1eb62a487ad0be1 0xa7a43ec4a309d9 0x14c42ab487f87d6 0x220e33a86069103) (w 0x155a442c3d70a91 0x218c25a48878942 0x222e0c4847e9113 0x200a08bc36b022d)) (q (w 0xdbc19c488d838e 0x22460c58236911f 0x1772449c1d90515 0x216e14b800110b6) (w 0x16c60f881f30b61 0xa7a44ac2750849 0xc3c224489786f2 0x8041344899889a))) (q (q (w 0x227613982669137 0x227e22582d10891 0x10d2450c2cb056d 0x16dc37c48a386c6) (w 0x229e3148650914b 0x10c2454c3ad0a25 0x4fa455c13f0f56 0x80428e48ad8186)) (q (w 0x22c633a85a6915f 0x22ce0b583770895 0x22d62b687af0a91 0x1ecc21848b78a42) (w 0x22ee414867e9173 0x102c45ec56d07fa 0xb9c42d48bf8aee 0x1fe412d48c185be)))) (q (q (q (w 0x50a461c0fd115a 0x12c2462c2231022 0x109c44748c78992 0x232624b84f2911f) (w 0x232e1e088150869 0x184a466c15b050d 0x10043cc88b19162 0xc7c20048cf8216)) (q (w 0x19d42d78613028a 0xc7e343867f0bb6 0x23461c5838510b5 0x11cc236848b02fd) (w 0x2356341856c91a7 0x18de31b88d78c9e 0x162430e85b911a6 0xb9c15480cd0002))) (q (q (w 0x122446883c30192 0x11cc2368329001e 0x193c30486350bee 0xaa434086830cce) (w 0xa7a469c2df05ce 0x13ca46cc3ed07ce 0xf9443f48db890a 0x225e1ba889690ff)) (q (w 0x237617280ff0801 0x237e27981c309d9 0x1906320864f0c2d 0x68e0c381a30011) (w 0x4fa3d5c7ab0869 0xf4440648e181fa 0x1aaa471c8ad0186 0xca472c68d0296))))) (q (q (q (q (w 0xce046808b0036 0x10c2045c40b0801 0x17ba3fbc3ff0fee 0x4176858b0bb2) (w 0x23a6453862691cf 0x23ae244835d09bd 0x624114855d0a65 0xe4423f85130a3a)) (q (w 0xadc450829b059a 0x1292450c45b0ade 0x23be29788ed89aa 0xe7c114855b11d9) (w 0xa7c47785130a2a 0x14cc28948ed8ade 0xa6c24d839111e3 0x11f4241818911da))) (q (q (w 0xbc4450845b0ade 0x116c26284c105e6 0x6cc10342f1800e 0x15bc22d82f10a3a) (w 0x7bc28b48a1800e 0x23ce42b828691db 0x17da3e8c7d10445 0x215c40148f591ae)) (q (w 0x88c28f88ec9007 0x18a433085cb0a92 0xf04302860d0cfa 0x15bc06082a907ae) (w 0x1abc12088a10e0a 0x2cc36448ed8df2 0x23e63e9813e91ef 0xd0c1aa84f30e11)))) (q (q (q (w 0x4fc408822291f7 0x23f6031884e9023 0x200c0a381670d26 0x23b437c8429019e) (w 0x135444348ed8dfe 0x88a480c56f11ff 0x11b424285590472 0x183431485cb0c72)) (q (w 0x7bc37c856f0782 0xfa406286ae9207 0x24041e282a91206 0x14bc289851708a2) (w 0x240e38286f90ade 0x10c2482c5730e1d 0x23b23d3c6090f4e 0x1bfc481870d120a))) (q (q (w 0x17419d48ed9142 0x1c0446588430686 0x1f2445648cb884e 0x1b2421a80ff0c56) (w 0x14c19d80590686 0x109c380815100da 0x240e205870e80b3 0x5443d989078862)) (q (w 0xf141f489098d5e 0x109c380852f1202 0x121c45384de9217 0xdcc21a87090c4e) (w 0x1c14036833b0686 0x50a453c4270e02 0x174486c3bf1016 0xd0c1ac833b11a2))))))) (q (q (q (q (q (q (w 0x243e13486fa86b3 0x229c34983590f69 0x1bf446582a7055e 0xd426387030dc6) (w 0x33c21387010e0a 0x200e0a388029223 0x242c38688531222 0x1c3a485c4270e02)) (q (w 0x1c0448589118aee 0x1be447684270572 0x5443da48a19142 0x24041e283e90d5e) (w 0x1eac09f48ed8a5e 0x242e0a3888c8f57 0x10a2406c80d027d 0xc0420049138856))) (q (q (w 0x23444608325122b 0xf0c03383d30716 0x226a48bc1450782 0x6ac17841b38366) (w 0x24661a584348357 0xd6615382af06b1 0x54447187ab0d26 0xfa435780c300b2)) (q (w 0x144c25d8901078a 0x1c0c37186fd0a5e 0x1c0438280350ade 0xd7c21a4059884e) (w 0x102433e82970c3e 0x179c2b688b90cf6 0x324000858b0bb2 0x1c0c37186fd019a)))) (q (q (q (w 0x232c1ac87aa86bf 0x1bf4453869306be 0xd426387030dc6 0x42c21387010e0a) (w 0x1abc12388f286b3 0x214c1ac814702a2 0x1c0408580590e1a 0x6cc37d8393084e)) (q (w 0x240443f842880b3 0xae402c829d0a5e 0x11b21afc8a10356 0x18bc22c88c1091a) (w 0x5fa453c5890c3a 0x11642368473091e 0x162430e862f0b72 0x4fc06680c90002))) (q (q (w 0x176c33385af0c6a 0x15b408586870d02 0x13d438186e30dfa 0xaa437d8035094e) (w 0x11b2247c70d0dfe 0xcaa465c62f08b2 0x32409c8001114e 0x245c09cc2a9019a)) (q (w 0x184c30486350bee 0x19d4333864f0b5e 0x19fc34086830bb6 0x123c2b6810b0d0e) (w 0x1bfc154835f0e1a 0x1bf40d986fb00b2 0x129c27a87030dc6 0xae410d80350726))))) (q (q (q (q (w 0x16645081ab0e0a 0x1abc0a880c30f55 0x14bc48083c507d2 0xd6437d41b381f2) (w 0x159428f85170402 0x18a438786790816 0xe4c26384350c4e 0xd0c21387010ade)) (q (w 0x6cc38688531216 0x109c19d87010686 0x54447141b3808e 0x21fc1f487010d5e) (w 0x3e414e852f1202 0xd660d587050552 0x8041afc85704c5 0x162430e85b8891f))) (q (q (w 0x11b4000819302fe 0x18d406680c908e6 0x1a042d686670f32 0x1bec3e7856d0c52) (w 0xd437186fd091e 0x13426284510436 0x6ac38286ff0552 0x113c1be86928f57)) (q (w 0x51438483c500c6 0x11b409c84870782 0x17e430686670c6a 0x108431486810b5a) (w 0x123c08a87cf0ada 0x1eac0a389130e02 0x1bfc15483590e1a 0x13426284510366)))) (q (q (q (w 0x1bf415c805901f2 0x129c27a87030dc6 0x6ac38280350726 0x244438040359142) (w 0x14bc480887f009b 0xd402cc9050e1a 0x15b201ac29d0356 0x19cc33a81398cfe)) (q (w 0x1aba0d9c5670357 0x4c4364435982a2 0x159c20b826b091f 0x19f433887ab8aca) (w 0x1c3c482856d0cf6 0x14bc1d883ad0e1a 0x13c25c85130a3e 0x15bc2638035008a))) (q (q (w 0x228602e884e806b 0x54447683430676 0x31414e887f0e02 0x116c48083e90d5e) (w 0x229e2b7852f0a26 0x1a162b686850c19 0x23b615488e38782 0x1abc06288a70dfe)) (q (w 0x1c1415c83c507d2 0x14bc289845b1202 0x12ec13448a78ade 0x242e2b787db0a3a) (w 0x200c48bc7d30f31 0x242c37d891b819e 0x19d431084309217 0x15943648673029a)))))) (q (q (q (q (q (w 0x1bec429840b021e 0x131c213891b0e02 0x246e20e88b8821f 0xf4c2b2841311a1) (w 0xf0c338806500ce 0x183433e81450782 0x15b4314867b0b5a 0x1bfc15480cf0f9e)) (q (w 0x145c28f870f021e 0x1c1448580f9014e 0x131c38186e30dfa 0x1c3401a80090ade) (w 0x6f4262410f914e 0x16614e8058914f 0x152411c818b0461 0x159433986750cc6))) (q (q (w 0x1c34429856f0816 0xf5c30683c09217 0x34c3e786af0c52 0x2410180ad0176) (w 0x24740508890923b 0x1c0421386ff0552 0xec4386870f1216 0x80c28b851f0a5e)) (q (w 0x1c1402c810f0df2 0x15bc26388a708b6 0x22a050c0350012 0x102c08585650ff6) (w 0x241417a84270e02 0x1f6c37d852f0e1a 0x144c28f870f0a3a 0x131c16e856f0972)))) (q (q (q (w 0xd601a829d0142 0x1c02050c9170df5 0xf1443f83e91212 0x43e14e852f1202) (w 0x22bc10084bb06bd 0x24060d5856486bf 0x242628f870f0816 0x2332485c40b1171)) (q (w 0x200c45c491d84ea 0x109c38088531206 0x19cc33a867e9007 0x179e2f38296923f) (w 0x36c0a380f10d5d 0x152421883c10472 0x19d433186210c0e 0x1c3c20585650ce6))) (q (q (w 0x36e28f83a90762 0x1ea4078c4d50e11 0x19cc44183c09243 0x102c06d85650176) (w 0x238a06dc51f0e1e 0x121c0784883819e 0x9bc24740f188da 0x1c3c42b81c90ace)) (q (w 0x131c28f83b1075a 0x144c22880f0891f 0x199c3388635091e 0x15b433d86810cfa) (w 0xc1af86fb0232 0x72404340f1800a 0x18c3498167005a 0xc94195834300ba))))) (q (q (q (q (w 0xf5c1c586af1182 0x18341e083c307a6 0x33c3e786290bf2 0x244c38080f10df2) (w 0x1c3440186ff0552 0x1c0c37186fd021e 0xd4005856f0726 0x242438040878e0a)) (q (w 0x144c14e82f5084e 0x15bc26380870972 0x11fa043c0350006 0x144c477847d0052) (w 0x16404340f188b6 0xd62b7803501e2 0x121c02cc63708d9 0xd42b840878e12))) (q (q (w 0x43e3ee846c81e3 0x155a08cc5350ae1 0xd408c41c989ce 0x123e314867886bf) (w 0x102c21787e70ac9 0x22e231bc51f0e1e 0x143c453467982a6 0x11c13480a08fbb)) (q (w 0x286349807702a6 0x5141df83f7085d 0x193c2d5860b0c4a 0x1c2424384df0c9a) (w 0x131c06780a106e6 0x12ec1a1805d0e0a 0x14f437c87dd0a36 0x131c429863701e2)))) (q (q (q (w 0xae419c83430682 0x2861af870d006a 0x1932312c505114d 0x1f7626f863791ae) (w 0x1c044478709090e 0xd0c1af870d0142 0xd426382b90672 0xf9447f40a18e0a)) (q (w 0xd4408748038e02 0x18a430648d7890e 0x23fe033814491df 0x247c2b54909819a) (w 0x220c37c49138ada 0x214c2b8853d123f 0x59c22649238552 0x137c1a183550d26))) (q (q (w 0x11b4319867d0c92 0xeca492c3c5090e 0x23de202841711ee 0x220a493c3430649) (w 0xaa448f49298552 0x14f438280a10dfe 0x33c41f492b81e2 0x59c1a1869300c6)) (q (w 0x1bfc2248447028e 0x229c2288924925b 0x249601a84c70e12 0x2302497c5950d0d) (w 0xc941e180670716 0x16b42fc860d028a 0x15b43e7831f0c52 0x1b8c37e80cf01fe)))))))) (q (q (q (q (q (q (q (w 0x108436482a90e06 0x1abc18fc92d080a 0x24ac1e283d307ae 0x1c04078853d0df2) (w 0xaa41af870d1246 0xd41c980a10dfe 0x198c49040a18e0a 0x102c2b286730cea)) (q (w 0xd7e387851f098e 0x121c3d4879f09bd 0x1eaa2d6c7050e12 0x217c02285f9091e) (w 0x1bfc17a82a9064a 0x111c1a185ad06de 0xa74263835f0e02 0x1c3425c82dd0e0a))) (q (q (w 0xec41d4851f0a6a 0x1122022c70f075a 0xf5c38086af02d2 0xea41d6804510a6) (w 0x22a022c5350e1a 0x19fc33a86130216 0xd7e3ed86fb0ada 0xbcc247c9290dfd)) (q (w 0xb74382835f0b5b 0x11428d853d0df2 0x3c438787010972 0x17321afc0a1006a) (w 0x9043e845cd8bb6 0x9bc36445f9818a 0xecc20284210ad6 0x17e435783e70cc7)))) (q (q (q (w 0x243ed809d0df6 0x19ec33e86710b5a 0x14d438686f90ada 0x1c1429e851b03de) (w 0x114263835f0e1e 0x28425c803501e2 0x100407f86c886bf 0xaa449684050842)) (q (w 0x198c37d45ad8dfe 0xbcc00487db013a 0x19d433886130b5a 0x15b433d867f0cfa) (w 0x1c04357870f05ba 0xd7c1e2885307ae 0xd426380450a36 0x1be405084b90e0a))) (q (q (w 0x3c429a870d0a7a 0xd7e49686ae8143 0xf1442983d70e02 0xcf401183388b5b) (w 0x19ce3d9842e8cc7 0x9623d9c6630686 0x114312492184de 0x137c474842e808b)) (q (w 0x1c143d9848e8c4b 0x1c3c205853d0df2 0x284078853510a6 0x220a3d9c701006a) (w 0x1a4c038833f0542 0x1c2437c834306c6 0x23a4243862491d3 0x23a638284c70e12))))) (q (q (q (q (w 0x23a2491c2390515 0x1ecc17a890309aa 0xc14e870110a6 0x28429a870d0a7a) (w 0x1f723d9c0f1006a 0xaa437f86630686 0x131c384891f090e 0x14d4386853d0e0a)) (q (w 0x247e07880350142 0x123c495c36f0cc5 0x14f437c8705123e 0x1ecc07880350142) (w 0x3e4085890e891f 0xee41a0805d028a 0x16ac319846d0542 0x1934324864f0cfa))) (q (q (w 0x121c331834309be 0x1bfc15489248c67 0x114428784bb0c66 0x1c142638709114e) (w 0x1abc3d980350142 0x14d4386848f07ae 0x5a414344bb81e2 0x1bfc154831e8a1f)) (q (w 0xf4c35784bb1256 0xe4c24783c507ae 0x1c3429e86f90e0a 0x3c401a80a10a6a) (w 0x8e4466431f8f66 0x33c2fc87d10d5e 0x71c13386f90226 0x81c0f780050006)))) (q (q (q (w 0x14d4386853d000a 0xc7c25c84bd0a36 0xd405080f1008a 0xf141eb835e806b) (w 0xd429d80f0808b 0x15f443f8700806b 0x200a050c709110e 0x144c22d870f0aee)) (q (w 0x241438685350a5e 0x198c15c4035806a 0x940c540f18672 0xf0a15cc2310466) (w 0x18242b2813f07ee 0x199c0a386710b5e 0x1a04227867d0bb6 0x15b41e2867b0d0e))) (q (q (w 0x238a18fc0cf1106 0xf141f786af0186 0x123e022888286bf 0xd425cc4d7053d) (w 0x12ee1e2842e806b 0xef225ec3a3110d 0xd4415484df10ea 0x4b436444d78afa)) (q (w 0x51c13580f9023a 0x241c2b583ff025b 0x199c30f86710c2a 0xef430286090cfa) (w 0x23a2319c6ff0552 0x121c26b86ff0afa 0x1ece26387050e12 0x12f2401c0cf027d)))))) (q (q (q (q (q (w 0x177225ec29f10fe 0x116414b862d0cda 0x1ea4236834d0a4e 0x1924330863909be) (w 0x1814306867d0c52 0x17761548487077a 0x51c0a6812b0d91 0x214c28f88868257)) (q (w 0x19c445c8565078a 0x15b433d867d0256 0xe4420580a9013e 0x1c242be8035098e) (w 0x1c3c18c8315053a 0x18360a382888257 0x102c0e181c71172 0x197243ac7090afa))) (q (q (w 0xa5c29685e50c3a 0x15142a58357042e 0x192433088eb09be 0x21d42cb84870afa) (w 0xe8c443870d10a6 0x4ac14f8393073e 0x13d438186fd0afa 0x1c243828035098e)) (q (w 0x14b6243846c8257 0x221c28a870d08a2 0x1eac1de851f078a 0x199c33886090c6a) (w 0x15b433d86810cfa 0x1c3c05480ab013e 0xa7418a83190722 0x1c2401a8383098e)))) (q (q (q (w 0x1c0421386ff0552 0x21d638285710256 0xd1c304864b09bd 0x121c15485dd077a) (w 0x113c0b386928bbb 0x109c37f834311f6 0x17c416e83248c97 0x1924228867d098a)) (q (w 0x1abc32584df021e 0x70c0de85dd07ae 0x129c38186e30dfa 0x109c37f82a9098e) (w 0x127c3878709090e 0x12f41cf83a10e1a 0xe0c27a8875053e 0x15c40958701006a))) (q (q (w 0x15d4387410f8e0a 0x43e384810f0257 0x43a24fc809077d 0x4ec201410f89aa) (w 0x33406488c10656 0x184c30485f70786 0x1a0c33a86670c9e 0x8ca25ec67f0d02)) (q (w 0xb74262464b814a 0x12e61d184b890eb 0x178414b48e98ab6 0x23ae25c80348bc3) (w 0x19f430f860d0861 0x131416e83fd0c22 0xe0c0e181bd038e 0x1c3c205810f08b6))))) (q (q (q (q (w 0x33c1114611806a 0x172c12586f911f7 0x18641e886290d5e 0x6f426282dd07fa) (w 0x23a428a823903de 0x102c30883c511d6 0x1c3c087845b0706 0x12e428a4611806a)) (q (w 0xbc225cc45b0156 0x6f426282f50006 0x109c25c8391053a 0x43c22d86110e02) (w 0xada178c571006a 0x11fc014800905e6 0x6f425284c508fa 0x11fc01482b68973))) (q (q (w 0x1214474c47d0c23 0x241e252847c91d7 0x1c3c28a851f0f55 0xc6405480ab013e) (w 0x131c14f8391062a 0xc66087845b006a 0x19c418c838f0971 0x214c1de86050cfa)) (q (w 0x241c15080350706 0xc66087845b05e2 0x15c421384a511d1 0x1c04087845b05e2) (w 0x125c2ab42f18632 0xbc626a82f08633 0x21fc14f83a30aad 0x1c2438084d3092e)))) (q (q (q (w 0x1c3438785750aee 0xd408782f1120a 0xaa42d685dc821f 0xc44078870f0dfe) (w 0x1b8c37e830d062a 0x1c1426384a70e06 0xbc6384870d120a 0xbcc20587b30011)) (q (w 0x1bfc0de84c50e1e 0x121c263885309ae 0x12e6382870d0e12 0x90426bc1690d5d) (w 0xf5c26b45ad8df2 0x19a42d6854b09af 0xd0c26f864d0c9e 0x12e43808449088e))) (q (q (w 0xa7c1c7839f0742 0x13d4384848705e2 0x14342b78383098e 0x1be429d8705006a) (w 0x14d438689050a7a 0xb7407842f1821e 0x185421783fd0686 0x182433e86670c3e)) (q (w 0x33c1df438f8c0a 0x1be42b7838f0973 0x214c20586330816 0x1c344828705098e) (w 0x1bfc154848e871f 0xe841c7870110da 0x1c3c14f83a5073e 0x1c3448282f109a6))))))) (q (q (q (q (q (q (w 0x14f429a87050df2 0xe0c087856f0a76 0x92c11a4035806a 0x9343fe88cc821f) (w 0x5440a686af0d92 0x187c21982f1828e 0x102c2b6867b0cfa 0x45c17780f0871f)) (q (w 0x187446543a5853e 0x446885890912 0xf04173838b001a 0x18143c68329077a) (w 0x18a433e86390be2 0xaa421786270c3e 0x12842ae448986a2 0x17760b08692891f))) (q (q (w 0x1374443851f0ac9 0x19c4441846d078a 0x199c31a867b0cfa 0xefa319c56d0d02) (w 0x514216810911a2 0xabc19d805d0286 0x16bc30486330542 0xd0c1ae85db0cce)) (q (w 0x15b41c786870d02 0x1c0c37186fd019e 0x10b620587050e12 0x221c2ac824b07e5) (w 0x121426e85650a3e 0x34c1ac814287e7 0x2410182370176 0xcec02e807100da)))) (q (q (q (w 0x11b423782a102f2 0x19c42d7863507e6 0x19f42ed86670d26 0x1a1c340834306c6) (w 0x1c242b6838f0cf6 0x10b437c840b0e0a 0x114414f82f90e02 0xa7c21382ef097e)) (q (w 0x1b601a87090256 0x12fc163845108d9 0xc9403382dd1182 0x137418f40718652) (w 0x1164319846d080a 0xa5c2f2861d0c5e 0xe140388343069a 0x18d42fb83c30716))) (q (q (w 0x199c327851f0c12 0xf143408683110e 0x129c06788830ada 0x30c35740718552) (w 0xf141f7831f8782 0xd6608584008677 0x12fc45782dd0df6 0x1374469832487e7)) (q (w 0x15941f9845108da 0xaa438186e30dfa 0x19ec33e86710df2 0x18d433f86750c26) (w 0x193c2fb86810cce 0x177422743f38d06 0x234a216c34306aa 0x10b419282dd10ba))))) (q (q (q (q (w 0xfcc20284170d92 0x17dc19d88870a3e 0x1a0c333864f0c12 0x10a4038856d0d02) (w 0x1bf403686ff0552 0xbe427a87030dc6 0xd4384812b053e 0x10ba036c5710e0a)) (q (w 0x1c3a038c3c1102a 0x179414b406d80da 0x11b430e82a507e7 0x144c0bb84510b6a) (w 0x147c2938529032a 0x19443d4854b09ca 0x189c314866b0c72 0xd442438579085e))) (q (q (w 0x15b43d7854a8b5f 0x144a319c2410bbb 0x1ea4236851f08a2 0x19f433386610c6a) (w 0x121c2bc867b0d02 0x152c11c88f28c9b 0x19ec0a3867d0cc2 0x121c2bc856d1172)) (q (w 0x102c2d786ff05de 0x1bf4371870305f2 0x214c387870d0e0a 0x19342b646518e12) (w 0x116402c464d8af2 0xa5c2f2861d0c5e 0xaa432683d30792 0x194438084270dfe)))) (q (q (q (w 0x13d438186e30dfa 0x121c2bc82f9094e 0x15c438287090e1a 0x1252036c29f00da) (w 0x64e23684730326 0x13c2326c37510f9 0xda42618651836e 0xd414f806d05de)) (q (w 0x1eae12587cc8cd3 0x19a62b886690851 0xdd43d7c1e909e1 0x1b414f80350cd2) (w 0xe2c1c288c080db 0xc941de848d0026 0x17c4302846d08e6 0x187c314867d0c72))) (q (q (w 0x15ec21780710c4e 0x123648180718552 0x17dc32785ab0281 0x18e603183290c0b) (w 0x19a60a981ed0d25 0x15b230cc6290c31 0x54445c47b3925e 0xfa43578887078a)) (q (w 0x1f36205852f110e 0xe3e1c783430ca1 0x13b42ab83430975 0x187c31a846d090a) (w 0x19ec340867d0cce 0x15b445f88b9076a 0xcbc27886690816 0xe3c261842905ba)))))) (q (q (q (q (q (w 0x144c22880350f9a 0x1c142b8806d0a5e 0xaa402c438f8856 0x109c2ab86ff090a) (w 0xa741c7870110fe 0x1b4297851308a2 0x16638787050ae2 0xa2404e82790169)) (q (w 0x13c421c84410766 0x21fc2ad81e9049a 0x145c14e85770e02 0xa74050870f0a5e) (w 0xd42b880590a5e 0x1f04384405980da 0x102c2678488816b 0x21e0438704871f))) (q (q (w 0x135c05ac0b50e09 0x189225dc86d0767 0x42446844d7899e 0x3c416e88bf0116) (w 0x184c217834306ae 0x19fc33e86750c3e 0x15b415382af0cf6 0x1b8c37e8709010e)) (q (w 0xa9e20587050e06 0xbd2312c36f10f9 0x130425f87cd80a2 0x187432284d0902b) (w 0xd142f2c2970bca 0xe3c22880710696 0x1b8c37e86ff102a 0x1c620584a70e06)))) (q (q (q (w 0x10c4045812d0ad1 0x102c31186150cee 0xe3e3d98258825b 0x14b6382852d0e11) (w 0x121c2d7835109ad 0x235c2b0879289af 0xca226bc2a909ae 0xd0c34985f700c6)) (q (w 0x1a0c43e837d0c9e 0x1c34482856d010e 0x1c2426b870e8b5f 0x241438186e30dfa) (w 0x135e382851308a2 0x1c0c37186fd0919 0xdfc0f5884a891b 0x1c0442984d710fa))) (q (q (w 0xa7437f82a90b5e 0x144c228870d0e0a 0x8e40f3828a83d7 0x19f434986610a96) (w 0x242c33d814702a6 0x1c24243870f0ada 0x19e226bc9050e0a 0x1a4c38785af8816)) (q (w 0x214c26b887d06e6 0x15c40f584270e02 0x1b402c870d120a 0xaa404341eb806a) (w 0x193e38286ff0bef 0x1fba33bc1e909dd 0xd0c349867980c6 0x1144327887d06fa))))) (q (q (q (q (w 0x109c37f88150552 0x36a327c7050e1a 0xe4c14e84f500e2 0x1bfc154870f120a) (w 0x193c38088530e0a 0x1c34482857103d6 0x16401a806d053a 0x12140db84ee80e3)) (q (w 0x189c314866b0a8a 0xd0c197842f0986 0x1c420580b510fa 0x1c3c327870110a6) (w 0x15c414e81eb0a3e 0x1b402c870d120a 0x19a44254059806a 0x15b43d8843280db))) (q (q (w 0x21a06dc40b00e3 0xa7440a81eb88a2 0x1c3438286ff0552 0x189e02c80350a6a) (w 0x1a4c37f82a90cf1 0x189c43e837d0686 0xd402c85350e0a 0x162408480008c4f)) (q (w 0x23dc16e861d0802 0x5f435784bf0c5e 0xf5c22884590716 0x21c1e18471078a) (w 0x1c0c37186fd1106 0x1c143848487094e 0x19fc33a8613019e 0x1a0433386350c12)))) (q (q (q (w 0x6a426140878ada 0xff408582dd0df6 0xed435788f707fe 0x1392314c3c507ae) (w 0xa2c22681d90686 0x1abc11c85ad07ce 0x21c31486330a96 0x19d432486610c26)) (q (w 0x15b433d867f0cfa 0x1c1438484870df2 0x15b445d83fe810f 0x112c1d3844c8c53) (w 0x13d4043464f8ade 0xd4387853d0ade 0x189402c85350e1a 0x16429a80350c4e))) (q (q (w 0x1236228848c810f 0xa9e22882a70e1d 0x21c380885309ad 0x135e02c85350e1a) (w 0x189637f848d1029 0x18941b985af0d25 0x21c38088530686 0x21f4382870d053a)) (q (w 0x135c01a80590a6a 0x7ac25f40878e1e 0x1bfc15480450616 0x24a438241eb8e0a) (w 0x1bfc37c81eb09af 0x16bc44b887c8b5f 0x14f42b78035074a 0xa7c02c85350e1a))))))))) (q (q (q (q (q (q (q (q (w 0xa9c25f45af810e 0x240c24486ff05de 0x129c38186e30dfa 0xa9e382870905f2) (w 0xc2437f848d097d 0xa9c43e834306d2 0xa7c2d7870110a6 0x1c1401a84f5010e)) (q (w 0x16429a870d0ade 0xa9e1548324810f 0x199c2fa84bb0dfe 0xd0c2d685470cca) (w 0xea41d684470892 0x1c1438484870a3e 0xe940f587c086d3 0x1c143848369053e))) (q (q (w 0x1c3429e86f90ade 0x12fc16e851f0a6a 0x16401a80870a0a 0x1143d6832483d7) (w 0x1bfc22482a90b5a 0x225c1b783a9075a 0x1c140f5887d0686 0x1c3429e86f90ade)) (q (w 0x12fc16e851f0a6a 0x16401a80870a0a 0xda6154878c83d7 0xec41d6812d0e1d) (w 0xda437f82ef053e 0x1ea433286670bea 0x19da1b4c2dd0a3e 0x199c3328545090a)))) (q (q (q (w 0xec41d6870f025a 0x1c2443e8309053e 0x7ac380885306d2 0x147c28284bf05ba) (w 0x1c343828035010e 0x1c3448280590a6a 0x222a02cc0590a6a 0xad40048203094a)) (q (w 0x14bc48387cd010f 0x14ec28e8513053a 0x109c436412d80a2 0xeb409687cd03d7) (w 0x14ec289829d0752 0xad60db8284825b 0xda647888e90aa6 0x144c096829f05de))) (q (q (w 0x14ec22d84bf0372 0xec601a80591046 0x23a442984850a89 0x19f433084898e1a) (w 0xb7437f878d0be2 0x21c48382a10e12 0x21e028853b120e 0x10d2246c53b0ae1)) (q (w 0x188c30684f10686 0x12243328667036e 0x14bc04381b910a6 0x1474289851f0e02) (w 0xcbc3d744898a76 0x14bc0438489091a 0x144c28e851f1046 0xd422d84bf0a76))))) (q (q (q (q (w 0x21e1d8870100b2 0x14ec0dc83690a25 0x21c14f82ef1046 0x16401a845b097e) (w 0xcbe24b84ec810f 0x1c3c47885750e12 0x14ec096829f0612 0x208c25f8087009a)) (q (w 0x16601a805908b6 0x18c043c16b0d25 0x184c33a85a70282 0x51c36480ff07fe) (w 0xda60318140825b 0xec611980250461 0x130c134804f05e9 0x12ee03186928913))) (q (q (w 0x14161a1837d0652 0x20522d6c2490ab5 0x16401a8511104a 0xef4163846c8b5f) (w 0x1a0433386090c6a 0x1bfc154856d097a 0x14542288571084e 0xa7c1c983a30b5e)) (q (w 0xe0c38186e30dfa 0x2e225ec70500b2 0x14f445740b9813a 0xc6629b83188b5f) (w 0x1ea20cfc171033d 0xa4417645f18af2 0x1256232849485db 0x7f2295c4690a55)))) (q (q (q (w 0x5cc0fd41fd82e6 0x5fe0b7817e83f7 0x672233c46709a1 0x5bc0c0419d82e2) (w 0xac614782b08303 0x115222bc17508ad 0x5d422c445582ea 0x13462be88a288b3)) (q (w 0x2302304c29111cd 0xa4c46846138522 0x189614c88408c47 0x22c4c5890001) (w 0x1614000458b8b16 0x62c380008b0b 0x5da00cc5990031 0x16d40bb45878b66))) (q (q (w 0x16662ef829682ef 0x15b214bc5e3052d 0x1a242bf456d8d0e 0x15fe345857e8b67) (w 0x167a2d0c6750b41 0x199c00c459f8cce 0x168e2ed85a28033 0x17a22dac66d0c59)) (q (w 0x19b42dd45db8cda 0x161e33785868b77 0x16122ccc66f0b31 0x197c2f045858cbe) (w 0x632380008bbf 0x180a14bc647052d 0x18742c445e18c3a 0xfce30e83f28b13)))))) (q (q (q (q (q (w 0x162a2dfc5d90b7d 0xa5422b458b8bb2 0x115614a845488af 0x115a22cc29508b1) (w 0x118c22a445788c6 0x1166231845888ab 0x242a2ecc1491185 0x15dc06d45e38aee)) (q (w 0xf0c41a846c81b7 0x1be41548451018a 0x92437f88150d5e 0x156c0f58485049a) (w 0x15d438687090aae 0xe841c184bd0ae6 0xe8c3878705073e 0x12f601a8059053e))) (q (q (w 0x16441fe856109bd 0x4e446a83b31052 0xb740f58709090e 0x12fc40a83430ae6) (w 0x143422384490e1a 0x1c3c25e856f0a6a 0xd414f83a1073e 0x12f638280590706)) (q (w 0x155c386864d0a59 0xef423683c5090a 0x1144400880910f2 0x12f41c180350a2a) (w 0xfca296c70500b2 0xef42f4c3d30792 0xf0c09d832a8c07 0x20a440487ed0806)))) (q (q (q (w 0x187609c880111aa 0x14b428384bf05ba 0xe440558383006a 0xaa402c84bd053a) (w 0x1c142b884270dfe 0x11440db84c08a5b 0xf0c30587bb08da 0x62c11b86f9019e)) (q (w 0xdd427884ed090a 0xaa4296812b0e12 0x1bfc00280a50156 0xd42b884270722) (w 0xa7438280590706 0x11426b418b897a 0x1bfc2b9830b0552 0xe9438684bf0e1e))) (q (q (w 0x14f429a850d0df2 0x12f414e818b0ade 0x11602c80350e0a 0x154c299418b891a) (w 0x145424181890466 0x1405280ab056e 0x23a417a829d0722 0x12fc028818b084e)) (q (w 0x11422d88230a76 0xa9a022c03500b2 0x1324387418b85ca 0x1c1c24382a789be) (w 0x20a42f943a5808a 0x135e0c586fe897b 0x13ca286c34306de 0x1be2251c1c30946))))) (q (q (q (q (w 0x404490452d8492 0x1fb428683b28c4f 0x15cc382844911aa 0x22b21d9c4470e1e) (w 0x574357862d8216 0xe943844635828e 0xd0c1b384d6874b 0x191e414813889af)) (q (w 0x13c2326c2e51179 0x18c462465f862a 0xe4405585148ccb 0x19ae1ba80b48ccf) (w 0x29600280a51121 0x19b613481b904c9 0x1e6c1ff466f8152 0x19c441486758ad2))) (q (q (w 0x138a33bc5970272 0x95425a46378c6e 0x237445888ac84ab 0x50233cc6af01fe) (w 0x16242e1467b9162 0xdd409587088b87 0xd0c28683a48cfb 0x14d438680450e0e)) (q (w 0xe940b4864e874b 0x17e432487ed0d5e 0x146c0f7859711aa 0x1c1422e83a1075a) (w 0x14d4386853d0df2 0x193e0228571053e 0x1c1c28f83a90765 0x15c429a870d008a)))) (q (q (q (w 0x1abc0f785f88767 0x111c1cf83e70a36 0x19243f683b3074a 0x1174327859711aa) (w 0x1c3429e86f90e0a 0x1142b8829f0a6a 0x15c429a870d120a 0xece01c8622874b)) (q (w 0x10041fe817d069a 0x186423884df0656 0x1f3c43c86490fda 0xaa4400859711aa) (w 0x1bfc264848705ca 0x21f4078870f0e12 0x101418a830b061e 0x1be438286e30e06))) (q (q (w 0xbe429a870d0a7a 0x1143838571074a 0x193e07f88028a37 0xfd40ae867f8d92) (w 0x135c2258447028e 0x15b446a87c90fda 0x14f437c87050a36 0x15c41d2829d0a6a)) (q (w 0x1c321d2c0450e0e 0x15c429a84d7920a 0xe8445443a5874a 0x14541d1851c8a37) (w 0x18c043844e8747 0x62c19583a90686 0x23541c187ed0a26 0xaa4172851b0c3a))))))) (q (q (q (q (q (q (w 0x108c46e86c88d03 0x1a0e21386ff080a 0x5e4386810f0d5d 0x151437c80bb0186) (w 0xb1444183c108e2 0x19403386230586 0x144c0c5832b0a3e 0x19843f687bb11de)) (q (w 0x165c46a87cf0706 0x1a0414f82f90c3a 0x15bc22e86e30e06 0x109c37f82a905ca) (w 0x11438383a50e0a 0xb1629784d6821f 0x20241e180cf0a59 0xb142ad85050bea))) (q (q (w 0x1a4c06786648a0b 0x8e4124816b0df2 0x156c282844f028e 0xe7c482870d0142) (w 0x7bc16285130706 0x117414f851b0746 0x109c37f82a90ade 0x43c02283a50e0a)) (q (w 0xcac0f684ba8143 0x1c243f684f1058b 0xc54341812b0c2e 0xaa4022870705ca) (w 0x1c141d284270dfe 0x141608780a10cfa 0x14b614e854111e1 0x3fc2fac6050655)))) (q (q (q (w 0x58c34986c900c6 0xb12332c14702d6 0x154430584f30fda 0x1c24332844f0676) (w 0x14b4386870f0aea 0xb942b7845d0a26 0x1bfc15480450e0e 0x19f438283a5084e)) (q (w 0x43e282810f0142 0x42c1e1882b0805 0x19bc37c86fb019e 0xe0c1c880ab014a) (w 0xaa4050829d021e 0x15bc21386ff05ca 0x1143838705074a 0x1f3c30c88dc8143))) (q (q (w 0xce402582f6814b 0x1234050410f867e 0x436086819c858b 0x1c24463886311a9) (w 0x4342c042f78e0e 0xc141f9881b0b7a 0x100c01d82ab0546 0xc9425884b707fa)) (q (w 0x1fb44318619064e 0x1bf438188d50f9e 0x162a086c2e50dc6 0xe960a180cd0192) (w 0x4042b587fb0801 0x241a282c26f082e 0x1fcc22883250542 0xc62296c7cf05ee))))) (q (q (q (q (w 0xa8c42d46658a5e 0xa22340c2ab0cdf 0x1904463468784f2 0x146c364845111ba) (w 0x190617284050842 0x14bc2ab84850fb9 0x1c24264853b0a5a 0x105c33c452d8e0e)) (q (w 0x1a4c364814702ce 0xd0c1aa842d089e 0x14ec38486410a5a 0x1bfc172829f0142) (w 0x11438382c5084e 0x108405286c88a5b 0x12ec1934641880a 0x237225dc34306fa))) (q (q (w 0x58c3644679882e 0x1fcc25d844f0cf2 0x190409c87cf1052 0x1bfc172829f0a5a) (w 0x11438382c5084e 0x158c200452d8e1e 0x1bec08582590e1e 0x18fc37c84b10402)) (q (w 0x4e42fc85d11052 0x1abc386845103de 0x21fc1d485130a2e 0xb94296839f07ce) (w 0xa7c16284270dfe 0x28429d80450e0e 0x190621686c88a5b 0x292341c6470d05)))) (q (q (q (w 0x114447540a5882e 0x192446384df0d13 0x13242f988270c7e 0xddc0b0844e8d17) (w 0x1a2c19380630d26 0x1a0c05286c9085a 0xb9429680a10a76 0x1c1c16284270dfe)) (q (w 0x1a0c383468b808a 0x1e3606188fc8d07 0x58435787938d26 0x294364879b82ba) (w 0xdd4341844f028e 0x109c37f868b0e12 0x114383852d058a 0xddc0b0844a8d07))) (q (q (w 0x9ac2b5468b8846 0x8e440b82870f53 0x1be406287d10272 0x18723d6c1ef0402) (w 0x23c448383830542 0xb9429d82f708a2 0x114417b47af8e0e 0x138a3d8c55511d2)) (q (w 0x19240a2833b0642 0x1f3c2cb859311de 0x42c1f786af0186 0xa1c0ec82750df6) (w 0x10fc29d87b10516 0x132405286c905ca 0x1bfc3d787070e12 0x284296829d084e)))))) (q (q (q (q (q (w 0xc861628683008a 0x7bc19dc3830a2d 0x14cc08582590806 0x20dc13582750df6) (w 0x1ebe09c85d11052 0x18c32187c90285 0x1a4c06184b1029e 0x7b435784c708a2)) (q (w 0x23241f784ed11d2 0x10fc29d87af092e 0x1bfc05286c905ca 0xdd414e8683084e) (w 0x28419082c50a5a 0x1202022c0450e0e 0x181419342c582f2 0x14b612088b48643))) (q (q (w 0x181603183550641 0x1b24321c0ff1159 0x51c0b481630d5e 0x116022870e8d07) (w 0x1c1c38484c91225 0x1ec60a786048f5f 0x210a3d9c49711bd 0x132438447cd8186)) (q (w 0x16a41eb849e904f 0x20d631f84b0893f 0x22b231bc4c90c6d 0xf9433248418fa6) (w 0x15cc384870d0ccb 0x11414f870f0aea 0x1ecc386485d8142 0x4ac38787090ae6)))) (q (q (q (w 0x11442e867d0142 0x19f621c8570808b 0x21b603082ad0651 0xffc200838d0c25) (w 0x143425e83fc871b 0xdbc37f82e50712 0x1592286c707097b 0x1fec1ff488b898e)) (q (w 0xffc41583be9123 0x20ae1c483d70186 0x1b2420280ff0c51 0x1c2c14f84210712) (w 0x205438348a3808a 0x114426384c91153 0x22ee2638814915f 0x19c427e856508a2))) (q (q (w 0xffc30a87f50caa 0x230611c8286917b 0x62c17288350be5 0x205438384530992) (w 0x14dc2b845f38dfe 0x230e45883fe906b 0x5a435780ff115a 0x22442b448cb828e)) (q (w 0x1592448c26f0202 0x205c1fe84fd0952 0x189c27c83fe91a3 0x1f1419248d38ad2) (w 0x7bc28047c589be 0x19de09c86770ca6 0x109c45e810b0df6 0x1c2c29083890ae2))))) (q (q (q (q (w 0x21d43e248d7808a 0xaa440a84c7037a 0x1c24382845f090e 0xa8430147c58dfe) (w 0x114422a89070c5e 0x1f3c32988ef09fa 0xd0c3e2846b0272 0x58c224844f084e)) (q (w 0x235c20b84130d92 0x1bf4381870f0a42 0xe24253870d1146 0x18a2301c0450e16) (w 0x131c43847c58712 0x184c1e983bc90eb 0x50406480cd0646 0x1f3c477859311f2))) (q (q (w 0x235e09c88290806 0x235a46ec80b0279 0x239e0b186c901fe 0x1c12475c4c7097d) (w 0x114c15088f3920e 0xe24172810d0c3a 0x113c21383430dfe 0x228c14f83930892)) (q (w 0x11423087070e16 0xe2447346038c06 0x51c2b884270dfe 0xe4c37187030c06) (w 0x114385870d053e 0x1a0c061849e8c07 0x127e0b486af0712 0x1c2a473c0c5077d)))) (q (q (q (w 0x112447bc045093e 0x1c3445186030ade 0x23f601080088c07 0xefa3ebc1ef0fad) (w 0x30c3e7890591de 0x1abc487c3c51217 0xa7c1c483e71227 0x180e30180450e16)) (q (w 0x184a48fc0c3077d 0x12a445449218546 0x13f425d84c708a2 0x19c432987f30ace) (w 0x1bfc2cb81390f9e 0x147c27e48a98a42 0x22a4387492588a2 0x113c0f5838904d6))) (q (q (w 0x22a6022870b1146 0xf5c061814f1219 0x180c45488369253 0x1a242a246038e1a) (w 0xe24487468989fa 0xf9c35780450e16 0x15c2301c29f0c06 0x18c0a148a98a7e)) (q (w 0x12c4431860a921f 0xb941548453077a 0x23dc301460b8712 0x18c40c46038e1a) (w 0x242c35748198552 0xa8415488f291ef 0x242e3e9836891e7 0x24a635780631251)))))))) (q (q (q (q (q (q (w 0x12ee3e787f30975 0x2d429688a90df1 0x53c456492b8a42 0x1b2407e8368925b) (w 0x51c0b581630d26 0x224620b8890925f 0x1ee2479c45111e5 0x6a424447b9899e)) (q (w 0x114432a850303de 0x122644688151002 0x7a4498c2730511 0x147c2d686f89267) (w 0x195428184fd03ea 0x223440a880108a2 0x1fba244c4890df6 0x109c24449358552))) (q (q (w 0x15bc022870b0712 0x180c1f288a30892 0x131c3ee4489853e 0x24e626484de926f) (w 0x1c1423e8485054d 0x114c32487090542 0x4342cb84bb0c3a 0x1224383846105ca)) (q (w 0x109c1a186ff0712 0x1c2c224844f0ade 0xf944518393008a 0x1a0a086c29f0c06) (w 0x232a153c56d0f92 0x12260b186c9082e 0x43225dc0c3109d 0x17ac158410d854e)))) (q (q (q (w 0x40446942a78b16 0x20dc41345eb882e 0x114413584bf0e0e 0x19c427e85650ad2) (w 0xffc30a87f50caa 0x1b2438780ff0a42 0x101418a830b0846 0x1143858389021a)) (q (w 0x3fc20b83fe8c07 0x228e290870e904f 0x1fcc27e88f30651 0x228c40087cf0caa) (w 0xddc1ba869300c6 0xe24301844f0686 0x1c2c38686ff021a 0x24a43494603808a))) (q (q (w 0x4b2451c16102ba 0xffa096c6c9082e 0x4e446b88290822 0xe2445186c901fe) (w 0x1c3437f86e30e06 0x180c0a380450e16 0x15bc24f88988823 0x114385810d0e1a)) (q (w 0x7bc13244118822 0x91c466460381f2 0x26c05b489984ea 0x13b204dc133025e) (w 0x1e742a280b7890a 0x10dc2b848d38c2a 0x19ac1c4868891af 0x20043ce8655078a))))) (q (q (q (q (w 0x112c022870b021a 0x11438588d70a42 0x19543ce86888cd7 0x151246bc0b51002) (w 0x134c27684850f7e 0x1a2438248f38a42 0x187432a879d0552 0x23cc38382e51002)) (q (w 0x19ac21e838911ae 0x14841e286ff021a 0x19ae38680450e16 0x19541df821d0a01) (w 0x200445b86f91012 0x1a2629080b50a7e 0xc5417288d307f9 0x23cc2258707080a))) (q (q (w 0x4341c4868906ea 0x1c34022870b0a42 0x1bfc33583c50ade 0xa1a335c4110e1e) (w 0xc742174689848e 0x20a43f583bd07fa 0x200409c87cf1012 0x235e033885a91a7)) (q (w 0x234a339c3510ce5 0xe0c1fe49298712 0x24f616e83fc9277 0x116c1c1893f897e) (w 0x42c201494180b2 0x13940ca85469287 0x121c22a49458926 0x84410a84ff0a8e)))) (q (q (q (w 0xfcc317894502ee 0xf642b28569099e 0x1e7440b859107ba 0x4e446a86730caa) (w 0x25161a885211002 0x25144a3c4c90ac9 0x4e440b840b0a42 0x25261c484fc928b)) (q (w 0x1b8c38689450e1d 0x15924a2c7030dfa 0x1214434446788ce 0x1c3c29085450aca) (w 0x4e440b88010f3a 0x1f3c3f5842f0686 0x2514384870d10a6 0x252e13c86c8928b))) (q (q (w 0x25124a6c1ed0511 0xa6440a49459206 0x13c416984ee929f 0x116c4a7894092a3) (w 0x253e0f684f29283 0x254e29d845b11e1 0x160420080390655 0xf0423980130c26)) (q (w 0xfcc40d862f08b2 0x1fcc3f5842f068a 0x1f3c40488791052 0xe141c588010272) (w 0x1c144aac2a911a6 0xa6c15d895312af 0x1bf438184a7006a 0xe0c4a2870b0dc6)))))) (q (q (q (q (q (w 0xcaa4acc85311a6 0x256e15583c1001a 0xfc1a583450c46 0x1fac20084b5085e) (w 0x2024414863f0fe6 0xb9440081390f9e 0x1c0c26389590e0e 0x256642988d30dc6)) (q (w 0x20544aa845b0e09 0x129c02c82990576 0xc6c37186fd0e06 0x255646983830e16) (w 0xcac25b82a908ad 0x160401c803f12bb 0xfcc40d862f12b6 0x1004217834b068a))) (q (q (w 0x20a431f87f30fd6 0x200409c87cf1012 0x25644aa870705ca 0x1c0c469838b070a) (w 0x214c4a286e30dfa 0x255622d84be928b 0x162a4a2c9031289 0xca4192803d001a)) (q (w 0x257e0af828892b3 0x87437c853f0465 0x8e405d850103de 0x25863178454843b) (w 0x57c4b1c1ed0515 0x87610e83be92cb 0x1f9e2b487e70861 0x259e4a9829b00b1)))) (q (q (q (w 0x119e1f9864508cd 0xc9a322c521128d 0x229c4aa494785ba 0xb3423f496988b6) (w 0x2dc236496b8906 0x25b6032885a816f 0x116c4aa830b1029 0x171e2e3813e92df)) (q (w 0x23ca4b8c11104cd 0xc6c1ba8411078a 0x2514380810d0e1a 0x25ce44b844a91e7) (w 0x23de1e283ed11ed 0x184c15480cd0785 0x1404201845503f2 0x202432a882909fa))) (q (q (w 0xfcc31788010272 0x42c45e8413081e 0x1c0c33582990576 0x129c18d86e30dfa) (w 0x148444886c91146 0x251438083890e1e 0x94c2b441f98e1a 0x20a440b850107fe)) (q (w 0x94e40081390caa 0x250a0fcc1f90e15 0x4e4414838905ca 0x7e638581f90e0e) (w 0x111c45ec2d711bd 0x21c643882889287 0x1c020fcc1f90df5 0x25ca4bac945125e))))) (q (q (w 0xa6c4a28701125e 0x17de2fb870492ef 0x116c4bcc4d51029 0xfb418f497b8532) (w 0x24bc227431f878a 0x188a497c9450e02 0xffc16f82e71212 0xc7c49784050802)) (q (w 0x4e43e488091052 0x1c14154856d1002 0x1b8c381810b12f6 0x225c15d86fb0636) (w 0x1c040fc80450536 0x909928a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(12,127242025229758921382625287),(25,62871522110311706454532236),(26,1094505017351143598),(34,133605763907758),(38,15033811073),(44,1094503916161794222),(54,74962293209726504410030113),(56,576514084792041504),(67,123706736386064),(69,1558314197057093658),(76,121508719681685),(77,66498742345056558871937164),(80,1094501168389357742),(82,576529478961455133),(90,72544035462848368903880792),(91,108207753249116707321823302),(92,116560246309013),(109,68725986951200),(120,8486502187386772472008),(134,1013422079767593088),(135,8634076139976448901318),(138,12483526811),(139,123709286916303),(140,16712098014),(147,130303940485286),(149,11677999217),(150,68008497545425852304080975),(156,3408000),(187,1819509228529057826),(191,1324087979945549830),(192,1324114368224616454),(197,1504261106326700111),(201,7302553858654636807934968194465862),(206,163831125205002),(207,163834346430474),(209,1040427732666998930),(213,3121280),(217,576529479565672508),(228,75264709168105747360973009),(245,1085491220020134095),(252,9150675033936020635727),(253,11289668611578937106450),(254,11289920815357093109778),(270,7505338374159875329131784339865657),(272,1418664672638681126),(297,38690238436167345846763579),(298,109411771653769707727052827),(310,14020088512500382261301),(331,14794739153262386675778),(339,2068998919981883390543564107759622),(344,12027736546106405347334),(346,12617973931),(348,9076834013346746745006),(354,1108013067185733671),(374,12175328513094859710474),(376,136900875395105),(379,72544183036800958848581706),(396,1121530463808970968),(399,12618586375643993587782),(400,2951834876848168452110),(407,1121528814205984976),(413,1108019665060642899),(428,190221686227003),(431,9187491977932204671046),(436,1288072926284955665),(454,57491443542417847695524429080333336582),(455,576493741612089370),(465,1108019114164265138),(466,123623216890462264228954122),(472,1107986675685277831),(473,247613095872062435605732253702),(505,14942313105852063088706),(520,74961702823830960762896512),(534,557139516568277080806150250575),(554,194620672491619),(555,194621209362531),(556,194621209395299),(563,4237315833064222388369022851401518292241285186),(580,1013405584475529298),(582,16309346526),(583,75264709150085300128121016),(586,13282196226605859799080),(591,1013405584475496563),(593,9150670558377698525384),(604,188022394601527),(605,70370891866126),(606,596755108724429327767310229596),(616,12987016787981636993041),(619,16644423809),(642,4722929492201660964893),(646,596757829397976929464746827868),(647,123707676098713),(653,1108019114164330709),(661,13724918087124272185396),(662,4722911482202137485337),(694,3539072),(703,14905550244087023403104),(704,14351864145614343323654),(705,11745411214),(706,14647012050793696149510),(707,1769969632627982370),(708,14942159955973048975366),(709,15089733908562725388294),(710,1842027226665910306),(711,3449143),(712,3481969),(713,3514655),(714,3547451),(715,3383424),(716,14499591248083033849922),(719,3449113),(720,3416349),(721,3547421),(722,3383583),(726,1121531563521802423),(727,1094498968359362743),(728,2028404386284037923460473700827142),(729,14757976291497346990176),(730,3187043),(731,16309272759),(733,3186987),(735,3350827),(737,11326598117525976858630),(739,38689205310393581574504470),(742,3547447),(744,3416379),(745,3039547),(746,2842939),(747,114852675792889122835365948),(748,270248416054059033),(749,3187015),(750,576527279736946744),(751,14647165200672710262850),(752,3318097),(753,68725987016736),(754,277331515939669829996165791810),(755,15052993570294320398402),(756,14942407690241203339330),(757,7708172398800220013494624909221917),(758,3187019),(760,13872496542763753201752),(761,39216810210318401350585090537258016848),(762,2914918868503589240846),(763,72544035462848368903733327),(764,576527276448301081),(769,103366642786331),(770,4169319985712998858769),(772,262466865186225991416331452422),(773,4243237584543737905231),(774,12617908257),(776,74357498236005668038967495),(777,247613398214211335395356065798),(780,3514715),(782,576505837582368838),(785,30226207992195121533763590),(786,68010268662568552333099168),(787,1414199006430904349),(788,70374918864922),(790,157234122457113),(793,4722911475605067718681),(794,10552551015746339315771),(795,4722929494952654798896),(796,2951834874649145196561),(799,3416427),(800,557139516568277056614746939420),(801,157232310493209),(802,940873120095347694268727517276),(803,2842752),(805,9076748444953826705555),(806,576519582350196815),(807,157233854021661),(808,132506990543019),(809,3416435),(810,3449203),(815,1085489020191482032),(817,999913480378728583),(818,9187573055923462873301),(819,9076897096180008911059),(820,1085464828653084705),(821,74961702778791664209363072),(822,12550815898),(823,16617053865335653569010875946061873158),(825,4722875442960026763343),(826,7708172360418669928653819766079570),(827,56522004996480516376723538),(828,1558314197728223261),(829,190767415115790),(830,135255031521489),(831,1288125161409011744),(832,2028448958170856148560897942634506),(833,157245263691937),(834,2809984),(835,11812470941),(836,103366375243929),(837,1013431975707648145),(966,576504185160409105),(967,196819561537571),(968,119311240405196),(969,6420115526371311353881),(970,9150621011627119288416),(971,9150666047626010296409),(972,157234122457110),(973,68008497545426402261196832),(974,3449209),(975,3088753),(976,123157785346075),(977,9076892588182737838278),(978,1035923579927928937),(979,12655042948649544515616),(980,14020376746725965922396),(981,75264709163572457295257750),(982,40379093625797830742676425441077329945),(983,72544183036800958848532540),(984,4169319985712596197393),(985,136905372786896),(986,576514084523606048),(987,8855473062466563088465),(988,20771479616325677961960456857401491490),(989,3481959),(990,1914086473058533414),(991,3088512),(992,4722911482203815600216),(993,119311240405195),(994,70376462450714),(995,576522881690370096),(996,3547423),(997,1058448728514674830),(998,396355252263264270),(999,3506304),(1000,576491542320398358),(1001,2351232),(1002,157234122645536),(1003,1107986675684237335),(1004,157234122457102),(1005,1094477525801844870),(1006,576522881959002192),(1007,8707921645472109117579),(1008,1288082823433101326),(1009,1121528814205984944),(1010,103914385932346),(1011,316950433269001832383797231648),(1012,8892344075504450134176),(1013,3514721),(1014,3481935),(1015,576504738070708238),(1016,8892344075504450085024),(1017,3514703),(1018,3383643),(1019,38689205310397982976507930),(1020,2580767),(1021,3121499),(1022,12685082784),(1023,1507488),(1024,3440768),(1025,157233854021658),(1026,1040432131049119914),(1027,1292563883072208918),(1028,3449175),(1029,2810143),(1030,396355252263272470),(1031,3383639),(1032,2066283061724913549334),(1033,12617900192),(1034,1062978719843991756),(1035,3416445),(1036,31133086837835638623092753),(1037,14315123807345938333762),(1038,846779546028261515),(1039,132503769120943),(1040,16712130787),(1041,1094504467595583658),(1042,16510623951),(1043,190223900885021),(1044,3416411),(1045,544998783004655641),(1046,2744607),(1047,1292577078822617102),(1048,136354475286653),(1049,136355549806721),(1050,16711999710),(1051,16174776480),(1052,131951596937240),(1053,15101001881),(1054,15100993689),(1055,62266099537417508665606158),(1056,70370891874329),(1057,396355252263239694),(1058,1085481871218172070),(1059,1085491219147382950),(1060,13208413754460270542886),(1061,1117025214578606256),(1062,1035930179346415643),(1063,70370891841550),(1064,132505715417264),(1065,136351119581273),(1066,123155772080221),(1067,15772238013),(1068,8634076139426088599690),(1069,2028448957264014187361744988487686),(1070,1094498418201002158),(1071,129207784136843),(1072,1058448728581857422),(1073,3481963),(1074,12685009038),(1075,11585073225236054728730),(1076,132506722107501),(1077,927808051544481870),(1078,12322888955985366491143),(1079,13873000952519625211960),(1080,111228112100963915572019280),(1081,114852675792884724251983932),(1082,13577871088677286715472),(1083,111225898334040836727767088),(1084,3449191),(1085,121510599164104),(1086,9150670557827942711496),(1087,136904298930380),(1088,9187586567272167833812),(1089,70374650331191),(1090,13872528070710124806169),(1091,75264709168105197135397064),(1092,1914089222441615402),(1093,14020592919508079771740),(1094,1941664),(1095,1085491219147604166),(1096,4722929496600244346909),(1097,12349341745),(1098,995412079573180603),(1099,132506252378321),(1100,102816619405465),(1101,1094477526070542490),(1102,12550750362),(1103,1013431976714641568),(1104,78623671582742),(1105,68008497545426401791459407),(1106,133605562368054),(1107,130307900326090),(1108,15503966391),(1109,38689205310397979621015574),(1110,157232310468633),(1111,62267206765430538217824355),(1112,2842911),(1113,1013431976714674321),(1114,576527280542253112),(1115,4722929499351238246456),(1116,576514084792107040),(1117,1058470171072102509),(1118,132505715474633),(1119,68725986967626),(1120,12617777209),(1121,157786093273114),(1122,2066283061724913516558),(1123,13356005721448725102666),(1124,1121528813870252208),(1125,8301818548021321416733),(1126,103366442328217),(1127,414371851607998486),(1128,69293514628535288417087121077136228434),(1129,4722803382616941281359),(1130,3473536),(1131,16617053865335653605904364093481017354),(1132,123709622419609),(1133,132505111232617),(1134,1544752266119135246),(1135,16175136976),(1136,1288061931168702486),(1137,70374650331158),(1138,702645114417455128),(1139,1540279456575709209),(1140,9076843046387410649288),(1141,129207784521837),(1142,576517383058481174),(1143,3514711),(1144,9150693079674101858514),(1145,5030634339836321202117079827636303),(1146,2744448),(1147,8302012224801034207314),(1148,70370891874326),(1149,170428060852274),(1150,91819019985034),(1151,1288072925882269703),(1152,576529479565672540),(1153,11677737053),(1154,235851150409750),(1155,74962477695182193261347014),(1156,74962293205198715527102543),(1157,576504185160417297),(1158,396361849333006350),(1159,1288072926284922897),(1160,11677999201),(1161,977376786852610130),(1162,1558290006459105306),(1163,70372703862806),(1164,106390194929467784688115744),(1165,4722929486155286315037),(1166,102816686514329),(1167,188022394601497),(1168,247613398214211334845600251910),(1169,11812470841),(1170,1666466567536140370),(1171,1504317179809054790),(1172,4722884450159281504335),(1173,4868328002846839693325115857764377),(1174,157231907807249),(1176,12550799520),(1177,16174768288),(1178,576517382521610254),(1179,1067423488015138896),(1180,111225898334040836727963728),(1181,190229672329290),(1182,190229135458386),(1183,12766209877726852776018),(1184,856727958136946414663316652124),(1185,8892344075504718577865),(1186,1116988373690228815),(1187,1504313881341321230),(1188,203417436708962),(1189,12685000732),(1190,132503768924305),(1191,132506722107537),(1192,132506990485680),(1193,9150679564477508780242),(1194,1094504467595583690),(1195,21011026375707517126034746737002830988590625341474),(1196,8296332496021207130562548075782162),(1197,12619077197076688879623),(1198,7343108839019231020102471215562766),(1199,103365905457297),(1200,222108463186019),(1201,132503500488849),(1202,132503500464273),(1203,9150679564477508763822),(1204,133606435250378),(1205,1108012517094400166),(1206,16617053865335653605904364093481017350),(1207,8966180598543021744334),(1208,846779545692643467),(1209,8892344075504718610592),(1210,86447346471221400368177211),(1211,47524931483646650506590857367321698363),(1212,1085496717980844236)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404506,get4 s2404506 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404506 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109431a88bd0899 0x225c14c86fb12ee 0x1c040fc80450536 0x18d62b687c9128a) (w 0x100c497c38311e1 0x237c24c810b08ba 0x4e441486350ade 0x225c484870705ca)) (q (w 0x7e4022829b0df6 0x24ea31ac9450e02 0x24264b4896705ba 0x9b4270818f0b19) (w 0x11c43188815098e 0xaa4243845108b2 0x129c48487050bee 0x1c3418d86e30e06))) (q (q (w 0xa6427a86fb0e1e 0x251438081f9008a 0x205c414880110f2 0x1c2446a85910272) (w 0x954200426d8c6a 0x1c1c3d782e50992 0x20a437d870f04da 0x18d438481390c7e)) (q (w 0xbd4003839084ab 0x11642fb896912ce 0x13d4386831b094e 0x18bc31a829b0532) (w 0x1bf4381840f07e6 0xaec38782550826 0x251438081f9008a 0x24be228892e84db)))) (q (q (q (w 0x42c17288c70806 0x227c2b7826d0e0e 0x18fc4ba8255080a 0x15b409c87c91052) (w 0x11414d86350e12 0x251438086fb03f2 0x23cc38541f98e1e 0x111c0b483f484ab)) (q (w 0x4341ba829d12e6 0x18d61c4864c84db 0x954383826d080a 0x95638589450e02) (w 0xa6c386849f12e5 0x19da136c9450e02 0xe2413688f3880a 0x954386870b0a42))) (q (q (w 0x243a12ac70f03f2 0x10fc208426d8186 0x228c09644118cd6 0xe244a287010e1a) (w 0x228e0668612825b 0x23dc09688f3089d 0x9541c4841106f2 0x1c3418d870b0a42)) (q (w 0x251438081f90e1e 0x23ce15483bc84ab 0x1c0402283791285 0x1e3435748f7928a) (w 0x11340a3879a8f1b 0xa6447b8425117a 0x95402283790536 0x145a3cdc9450e02))))) (q (q (q (q (w 0x1be41c182010a66 0x22f62b78883077a 0xf0c1fe81051145 0x222c27648a387fe) (w 0x114423684850a86 0xf24451838311e2 0x1a0c2278405117a 0x21e44148817063e)) (q (w 0x200409c87c91012 0x1c0c38282a90ada 0x7e4387870d0dc6 0x1141bc82bb0536) (w 0x1c043cd856f04aa 0x126446f4543928a 0x1141bc85430f37 0x9564a2870104aa))) (q (q (w 0x1c0418d812d0cd5 0x4b6385870f128a 0x2514380849f0e19 0x2d410e88b6893f) (w 0x200432a8809078a 0x101433a421d8a42 0x14040f7849f113e 0x2514380812d0712)) (q (w 0x20a4400865503f2 0x1c2c2908139102e 0x1e4a096c70d0e1e 0x1c041f686af02d6) (w 0x1e3224fc147128a 0x111c1bd869302d2 0x11444f8147093e 0x127e4a28701025a)))) (q (q (q (w 0x98c2a1c1b70511 0x132413587ad0cd7 0x19d638487070f5e 0x1ebc264826b10e1) (w 0x23542c887090e0e 0x1e4e29d87a28f1b 0x121c33a87ad8e0a 0xb2c16b854b0d5e)) (q (w 0x1e7438483c507da 0x1e9233ac0451002 0x22343c684e51282 0x8e433a844d0686) (w 0x9d4144828703b2 0x7e4387870d0636 0x23542c881391052 0x109420282550e12))) (q (q (w 0x11414c829b093e 0x58c4a28701025a 0xa6c14c849f084a 0x2514380812d008a) (w 0x193449788c6825b 0x127e09c863f05ca 0x19d629083890ced 0x223423e85f30e09)) (q (w 0x113c1a182d30592 0xe2427e821d08a2 0x1954384870f0a42 0x231a10ec2991002) (w 0xe2c38384510c26 0xefc3d1847d070a 0xaa415580c30e0a 0xb2c16b831f0d5e)))))) (q (q (q (q (q (w 0x1b8c38183c507da 0x1eb4383431f8576 0xc9c19482e50552 0xb4c164869300c6) (w 0x113c2f9c34306f6 0x1c3410e870b063e 0x18fc40088090e1e 0x1c243e787f30272)) (q (w 0xc6c208856f04aa 0x8764a28701025a 0x121c22888bb09c1 0x1c1c48487050bee) (w 0xa2438581d9093e 0x87420288950cea 0x20a40fc870f0e1a 0x1c2446a85910272))) (q (q (w 0xa6c14c856f04aa 0x2514380812d0822 0x15b43e486830636 0x1312096c9450e02) (w 0x26407b41f98352 0x99a04cc28701ea 0x137a07bc2730352 0x8c210ec347099e)) (q (w 0x11212ac53d0402 0x20b4193431f8be6 0x1abc12689628823 0x51c0ac81570d26) (w 0x56645384be82af 0x62224fc2490509 0x17ce23f847d0052 0x12fa2fbc3c50ab5)))) (q (q (q (w 0x127414f467789a6 0x3dc0fa86fa8f1b 0x23a207bc2490df2 0xa7a3d1c47d0596) (w 0xa2a1f4c3f107d2 0x19446b43f1849a 0xc641d688808f4b 0x1e423d7c4970a6e)) (q (w 0x22023c8c3a7061e 0x13b2438c29b093a 0x126c440488b89a6 0x227e126855c912b) (w 0x5fe0bf85890b71 0x98c13380a70415 0x225629b88948417 0x13f2043c355010d))) (q (q (w 0x184a45dc8010caa 0xffc15588bd820a 0x22fc47786191146 0xe2437187030f9e) (w 0x102c49483c7079a 0x228e380870b0e1e 0x24fc2028683089d 0x117c3e785930c32)) (q (w 0x134c1ba8881092e 0x228c438810d053a 0x1a0e3858389025a 0x235e14d829d0219) (w 0xa8c1e1809112b1 0x23de317863107e6 0x4c10f82e702fd 0x11c41928091031e))))) (q (q (q (q (w 0x23dc22a82a90786 0x137c2b084fd0a02 0x105c364842d09ca 0x1bf43818405081e) (w 0x24610e83890dc6 0xc4426f8087089d 0x165c32484c7062a 0x147c07b855a810f)) (q (w 0x12fc22884fd0a06 0xff416e83ff01f2 0x225408680870712 0x21e432a80910c32) (w 0x1f3c3f988ef1002 0x220424285970c92 0x1c3c341870911ae 0x1c2c25388a3025a))) (q (q (w 0x14941a68612810f 0x4c475856509be 0xaa41e18471011e 0xb74043870508be) (w 0x195404883ff07fa 0x1fcc477861910f2 0x1f3c40086490ce2 0x220438484850b2e)) (q (w 0x129c37187030d06 0x1c3c45188d7025a 0xf0a009c70b0712 0xaa43e788ef019e) (w 0x14dc29c87050df2 0x4b438583890026 0x21e22888148027 0x102c38386350e15)))) (q (q (q (w 0x24600987010e1e 0x3de20284170c81 0x3dc32684f70ac9 0xbdc324867109be) (w 0x244172870b0b2e 0x4c38387090992 0x14dc4408485092e 0x1c3c04888d7025a)) (q (w 0x131c15480b681ef 0x21e431f88970962 0x114c400813905ee 0x1c2c38780f70e0a) (w 0x235c009870705ca 0xe2447940138122 0x222a048c7cf11de 0xfbc48940b7912e))) (q (q (w 0x4c09688a30712 0x116c3d140138e16 0x5fe060813e81ef 0xeca0c7c20104c9) (w 0x22c195834b068a 0xaa4172842f12b6 0x187c3f988ef0c32 0x165c3e787050e0e)) (q (w 0x1c0c16b849700b2 0x1c24009812d0dc6 0x102c46983830ce6 0x255a10ec3c50e02) (w 0x129c02c80f70576 0xc6c37186fd0e06 0x4b4009853509ea 0xf1438088d30706))))))) (q (q (q (q (q (q (w 0xe4317895c81ef 0xd1431183f3007e 0x10bc4ad808b0696 0x1fcc47786190c7e) (w 0x165c3e781390c3e 0x87407b870705ca 0x1c0c20588d3070a 0x4c27a86e30dfa)) (q (w 0x24e207bc3c50e02 0x3dc387421d86a2 0x15941a1886881ef 0x102c30f8671085e) (w 0x1c1c2638940843f 0x18641a8821d09be 0x165c3e787090c92 0x4b418d8485092e))) (q (q (w 0x876380840b0026 0x10cc0ec81470519 0xbde135835109ca 0x1641c18507127d) (w 0xecc0f489508767 0xfca216c0130816 0xff41e683c705be 0x144c3178383077a)) (q (w 0x114427a84a708b2 0xe4007885a89bf 0xe141c5834b068a 0x19340c5808b0656) (w 0x18643f9840b05ca 0xeca007c2a90f9e 0xbdc384408b893a 0x15942b484c70116)))) (q (q (q (w 0x1c1c26f851f0aa6 0xaa42368471001e 0x19c4477861910f2 0x2004382861f0c92) (w 0x121410e85970f9e 0x14d437186fd0e06 0x1c04205812d0026 0x4c29a8556801f)) (q (w 0x1aba045c0f7025a 0x1c2433983d1049a 0x4b429a855d085a 0x1594263801301ee) (w 0x19c4007808b0a3e 0x1864380840b0b2e 0xed449340f78f9e 0x1594263821f09da))) (q (q (w 0x1324384840b0ce2 0x3dc38382e50c9a 0x1fcc045851f0aca 0x102c2cb87cf0ce2) (w 0x3e387800f0e02 0x22e15082a90f59 0x144a07bc4d509d9 0x11b4228821d8cce)) (q (w 0x235c40088790552 0x11424d8705090a 0x4b40098535001e 0x1594457846c843f) (w 0x165c400867110f2 0x1c3c14c831b0552 0x11424d8705090a 0x147c0968013001e))))) (q (q (q (q (w 0x9cc142421f843e 0xf0c09d83fe85ef 0xca417380670c46 0x1324383808b064a) (w 0x23bc30c8565099e 0x165c3e786710fe6 0x1c3c15d86e30e06 0xfac10f85570a3e)) (q (w 0x4c29a800f008a 0x21c236413b825a 0x1c1c04589410e0a 0x159426384c909ba) (w 0x2004338861910f2 0xa6418d85970f9e 0x87c2ab851f0e1e 0x14d4007804507d6))) (q (q (w 0x21e09d812d0026 0x225c045c49d11bd 0x11446b80870e12 0x21e096800f0026) (w 0x58c22788f5063d 0x1b24202812d07d6 0x4c0078045082e 0x17aa007c0870e1e)) (q (w 0x4d41ff401384de 0x21e4778619077e 0x4b619c82cb01e1 0x21e3e780871171) (w 0x17b4176413b8712 0x4d41e1421f9036 0x11b218fc3390542 0x155c2c08485055e)))) (q (q (q (w 0x13f4281851f012a 0x10b640d83b388a6 0x137e28f824d0ab5 0x119e37e870308ce) (w 0x17ca27bc3d111cd 0x15922b0c55d0496 0x125c38484c909be 0x19c41e886af0ac2)) (q (w 0x87a26fc7070b2e 0xc7c020843306ae 0x87a18fc2dd07fe 0xc7c1fe45eb8082) (w 0x20a41e683c70c3e 0x4e409d85971012 0x1bf438187091002 0xc7e1c4800f0dfe))) (q (q (w 0x1274024894f00ed 0x3c4262833d0cc6 0x19fa03bc00f0dfe 0x6e426045ed919a) (w 0x17b4135856b098e 0x19c427b86af049a 0x18543fa87c91012 0x1dc16e83fd0c36)) (q (w 0xe2429c86f91042 0x1c3c29b84a7063e 0x18d613c883680ef 0x1dc0ab86c9028e) (w 0xa2a03bc4a7063e 0x9340a384bf10ea 0xff4357843305ba 0x20a42c883d10c3e)))))) (q (q (q (q (q (w 0x4e446a813b0b2e 0x1c3a0abc3890e12 0x17b4263826b0ad6 0x1abc16e824d097e) (w 0x1fd440b84f707fa 0x187c31087c9101e 0x20840a984330c56 0xdcc34985390df2)) (q (w 0x1bfc03b834302ae 0x1de1c48821001e 0x160415780d10785 0x7dc17182eb1036) (w 0xf341e3850307fa 0x4ec40486551052 0x1c1c22988010272 0x1bf4381838900ee))) (q (q (w 0x1be429b87050dc6 0x1c2c38085710a72 0xef400a82b080ef 0xbbc33b40d1877e) (w 0xac6067814282af 0x1dc429813b0e15 0x76427040778e02 0xc7e12482868277)) (q (w 0x13de1f9865d0a55 0x13da295c30b10f5 0xd5c10cc2190736 0x144a1cdc56b0aca) (w 0x8642b244f78a5e 0xc3427642198ad6 0x19062a8821c8bdb 0xa2232ec36d0115)))) (q (q (q (w 0x7a42788663838e 0xa36135828c8ccf 0x9a2251c4a310f9 0x7644914205840a) (w 0x192433084e10a96 0x4ea33bc4c90b2e 0x8e411f828b0f72 0x192433082bb0a96)) (q (w 0x165c1c280590a52 0x1c1c0438383016a 0x121c45c81470cee 0x1b8c37e87030e12) (w 0x128a043c7050df2 0x165c30f842f0686 0x214c386870f010e 0x2d629e853b0a6a))) (q (q (w 0x1b42a584e91245 0x22e42cb81470cc2 0x2d41b688df090a 0x3c37f870f010e) (w 0x1c04429853b0a7a 0x1dc2b885350e1a 0x1de42988b880db 0xd5c043c5eb07fd)) (q (w 0x22fc1e683c70c32 0xe2445c87cf01b6 0x1c3c38086fd0e06 0x129c384800f0e16) (w 0x19d412986fa816b 0x4ee1c4870d0a42 0xffc40d83b30e09 0x21e41ab82eb09be))))) (q (q (q (q (w 0xf341e386190ca6 0x200406d88bf078a 0x118445c87cf0272 0x1bf438180b50e0e) (w 0x4ec1c4856f0dc6 0x1b4387870b0e12 0x1c0409d82f10e02 0x7ea05ac70b0e1e)) (q (w 0xbec233413b8b82 0x165c06d88bf0ce2 0xff416e815883f7 0x1aba129c61f0fea) (w 0xf341e383d103f6 0x1c0425385e3078a 0x1c2c1c4870f0ade 0x7ee05a84db00da))) (q (q (w 0xbc62b784970ac1 0xb8c175842d07fd 0x22fc30c865310f2 0x1c143e781391002) (w 0xf1c1e886af05e2 0x11842f183c5079a 0x1bf438181fb0e0e 0x1c3c2b787010dc6)) (q (w 0x2d4036870b0712 0x7ec42985e283f7 0x18320fdc70f0e02 0x7ec334814d1296) (w 0x1c3a05ac701016a 0xe0c02c41fb8bc6 0x158416e849b117e 0xbc6387845b12d2)))) (q (q (q (w 0x11b41da808707f9 0xfcc26e862f08b2 0x205c43c83570432 0x4e440080db1052) (w 0xf4435782f10e0a 0x7ec1e283cd078e 0x15bc37e8703094e 0x1c2427a800f0e1e)) (q (w 0x19c41cd40878a82 0x22e41e6859701b6 0x150404387070992 0x13d438786fd0e06) (w 0x3da043c0770e12 0x7ee02c836d093a 0x1bec37c87ab0d5d 0x42c05d80cf0186))) (q (q (w 0x7ec1c187f7077e 0x1bfc218861f101e 0xbfc3d442f1801e 0x144410f86fb04ca) (w 0x94c07c81090216 0x205c1c183fd07fe 0x187c31081fb0fea 0x129c37f86fd0e06)) (q (w 0x141c0ab829e83f7 0x164126855b0a5e 0x10cc1a180f7093a 0xf1c1e886af03f6) (w 0x1bfc17883c5079a 0x1c0202cc70f001e 0x5f431140f79172 0x1be42b28227099a)))))))) (q (q (q (q (q (q (q (w 0x14742d7851f03de 0xe408586fb0a26 0xe0c1db884f11f2 0x165c33886e30e06) (w 0x64a0abc8010b1e 0x12a431e858b055e 0x41410c83f30bce 0xff41ff82e305d6)) (q (w 0x1ecc382845d02ae 0x19c430c88790686 0x165c3e7880101b6 0x1c1c07b83cd078e) (w 0x1bf4381854100b2 0x13d4387856f0dc6 0x1b405a808709b6 0x16638080770e02))) (q (q (w 0x54c34981e70c19 0x1640a686c904f2 0x240c38040598e02 0x19842a2405980b2) (w 0x1de3e9880280db 0x100a043c389077d 0xe241de40b58712 0x164213892a81ef)) (q (w 0x22920abc00f0dfe 0x1e4c38284870c66 0x253c38481570e16 0xb2c38686af021e) (w 0x43443f88d905ae 0x109c226868b078a 0x3c37f88d7022e 0x55e02c81610e1e)))) (q (q (q (w 0x109c19f82cb07e9 0x1bfc02c88d7022e 0xcfc150835f001e 0x16446b8117084e) (w 0x24320fdc00f0dfe 0x12ea10cc0c30712 0x1abc0fd825380ba 0x30c150884283f7)) (q (w 0x51c0ae81fa85c7 0x45c21384470896 0x3c37f805911ae 0x236425d86ae83f7) (w 0x1134165833f00ba 0x109c0fd8423021a 0x1bfc02c88d7022e 0x2364357814f001e))) (q (q (w 0x235c08b8427089a 0x55c349800f0dfe 0x58c02c81fb0846 0x20a4413410d80b2) (w 0xa841c480f70c0e 0x112c1e284250c4a 0x235c08b8427089a 0x1c3c00786ff00b2)) (q (w 0x232a0abc10d0d92 0x105c02c81fb8712 0x55c08686c90e1e 0xbc62ea825a82af) (w 0x51c3578253067d 0x111c22583ed0596 0x235c08b8427084a 0xa64086800f0dfe))))) (q (q (q (q (w 0x1640ab870b008a 0x16629d8824801f 0x3c2ba81e90e11 0x10140fd86c8821b) (w 0x182c383415782c6 0x1c241e2887f09a6 0x131c2b9870d0aea 0xbfe1c483fe83f7)) (q (w 0x3fc1b485a71052 0x5ac20286c90d26 0x1134223814702c6 0x1c2c08684f103f6) (w 0x125c24e87050142 0x1c342ba87090dfe 0x13446f800f0ae6 0x3c38785750e12))) (q (q (w 0xa94414838c821b 0xda431c85a7055a 0x58c364841701fe 0xab63718703028e) (w 0x112420288150a19 0x125c382845f055a 0xe4c1a186ff09ce 0x15cc386889707ca)) (q (w 0x2174385837d0d26 0x134086837906ea 0x3c38785750e12 0x1c1423085f286bf) (w 0x112427782ad09aa 0x155c12483ad03d2 0xe4c2ba87090aba 0x3c2b9870d07ca)))) (q (q (q (w 0x25e4383436d8e16 0xab42248405097a 0xdb429b88210e0a 0x2174349870b06be) (w 0xdf41bc839307ca 0x4341a1889706ea 0x15d42b987090e1a 0x3c02686ff0e1e)) (q (w 0xab606088c4821b 0x96a1afc67b0cf1 0x2444007436d8b2a 0xe361c4848886eb) (w 0x1c341f580450e16 0x4b21cdc00f0ae6 0xc2c1d9c315065e 0x1c3443f839b0896))) (q (q (w 0x15d4384836f0ae6 0xdd4380810d001e 0x11340ab81ea8737 0x15d4384836f0736) (w 0x1c04007870f021a 0x1974022415786ea 0x1c2438681570e16 0x3c38785750ae6)) (q (w 0x4361ba8701021a 0x21fa0abc0630f99 0xaa441f437586ce 0xa2a1cdc6ff0186) (w 0x10b62aa83f583d2 0x7ec23087a30e09 0x15bc21684ed016e 0xf9443f843d0dfe)))))) (q (q (q (q (q (w 0x114385812b0e12 0x434026843f07d6 0x3c26b870f001e 0x114213804c808b) (w 0x3a022c10d001e 0x53c1cd404d8256 0xfc434986af00c6 0x113c1a184eb06fa)) (q (w 0xe3424b87050dfe 0x125c24e80a10e16 0x109c0268709008a 0x43400785770e02) (w 0x13bc2208662808b 0x14c2050c1e909e6 0x199a095c55b075a 0x28402284390876))) (q (q (w 0x3c38785770e02 0x135c0268709021a 0xea4298400f801e 0x14e42b840458ab2) (w 0x28608083fe809b 0x241a086c5390ab9 0x6bc13441fb88b6 0xe6e22d84c4871b)) (q (w 0x1ee2216c26f0ad5 0x1622233c4910926 0xa7a244c1050212 0x111c251c4230842) (w 0x11de23b81d08953 0xe7c28944bd8ae2 0x1bc0ea439f8752 0x135e0d7826680df)))) (q (q (q (w 0x74a26fc45b073d 0x6340eb44e783be 0x137e29d84de89d3 0x2de1f280b710fd) (w 0xbd2283c1e503a9 0x143626284c1061a 0x1a1a294c3710895 0x11ec0c6456183ce)) (q (w 0x99c053826288f7 0x175624b84808b83 0x212a2f5c0ff0281 0xc241bf41df83be) (w 0x181e051800886ff 0x8d2305c2070a39 0x624241460d830a 0x88611082588c67))) (q (q (w 0x140232ec1f50a01 0x166c02b46638ca6 0x9f42ad40578b0a 0x8401184828b37) (w 0x19a61b187808047 0x113433ac421022d 0x16642ff83648cef 0x19fe26485668cf7)) (q (w 0x1312276c49d09d9 0x1392341c4c1061a 0x6bc007469386aa 0x14d41cf821c8d5f) (w 0x1c9c07e86d08d93 0x1cc407e86da8dc7 0x1bf626a84c08df7 0x2401181d30069))))) (q (q (q (q (w 0x71c2628267009e 0x1bf444384c10386 0x145405582070352 0xd629a85130d92) (w 0x14d401a829b0439 0x13040e38266806b 0x6742c485bc8d93 0x16f60f086a4833b)) (q (w 0x23f2380c1b903a1 0x6840e981d1008e 0x1c0e13381a10b82 0x35411b47058342) (w 0xe8c29947078306 0x1484448470d8a2a 0x25ac15b470f8712 0x1ea622d84828f47))) (q (q (w 0x99a3d5c3891121 0x1b823d6c1a110ca 0x75a3dcc40b081a 0x225c27947f58306) (w 0x208617283248fef 0x4ca41bc2e5064d 0xc4e211844b0626 0x1dea41fc86b0ea1)) (q (w 0x148435248438a42 0x1e9c04348538d52 0xb9c16f86228f4f 0x21a60d7850c90bb) (w 0xcea435c1af0989 0xa6c212433b8a3e 0x1ee442a48758532 0xddc1bd829e90ab)))) (q (q (q (w 0x7c01281d490f7 0x8d411880258c0e 0x69437e46078ade 0x156c16b84a090fb) (w 0xa6c247488b8ab2 0xea644585310752 0x22460de81c303a1 0x138244ac3510865)) (q (w 0x11d40e844e1890e 0x1f3c3f983269147 0x74a457c2e5114b 0xb9420048bf80ba) (w 0x15d426487dc918b 0xb5c16587928fbb 0x233625285f29197 0x234e15b80050721))) (q (q (w 0xbd246bc235040d 0x92417b48df853a 0x1d842bd878a91cf 0x92411848319062) (w 0x114c3de88d491d7 0x1cd41eb86b28f7b 0x1c8c1eb86b091e7 0x23f616984a491ef)) (q (w 0x1ada086c2490219 0x1d7a481c3cf07ae 0x241e48186c307a2 0xe0614d829d0701) (w 0x1af2484c2e50efd 0x1240e8490d87a2 0x8c4051820c8093 0x61442540a3846a))))))) (q (q (q (q (q (q (w 0x6e40e381d11223 0x6c60d887de9227 0x1fc2024c04903a9 0x14723efc29911b2) (w 0x5240bf49238a6a 0x249e126850e82ff 0xa1a2dfc5bf0bdd 0xeca2f7c24d04ea)) (q (w 0xa423d43b38a56 0x17be0ad85ee88f7 0x175a43bc57510ed 0x15d443945d78ae6) (w 0x16b629c85ac9253 0x2252321c1490c85 0xa7431248958afa 0x87e148821e8c4b))) (q (q (w 0x1f020cec1710339 0x15cc45b42918af2 0x19ce2be86728f83 0x119a0fdc53b03f5) (w 0x109c312446788ca 0x19162bc86448c4b 0x1a62c2859d00d1 0x18422aac55509dd)) (q (w 0x16163c9853b08b6 0x6322cec45308dd 0x1b4223cc02908f2 0x8ca308c68f06a6) (w 0xaa4238479381ae 0x1740bc81d4916f 0x24be18482f49257 0x24e63aa82a90eed)))) (q (q (q (w 0x222a49dc43f0ae1 0x1292445c539030a 0x91223fc47f12d6 0x1e2a49fc5870b9e) (w 0x8724a0c777090e 0x8b42b849438a36 0x183629f860c845b 0x1e1a4a2c26f0bad)) (q (w 0x1df24a5c773090e 0x120a4abc76f090e 0xb9420147a38f46 0x257617284b692b3) (w 0x7424b1c1af0e05 0xb942084967834a 0xdcc1b7816c8823 0x239e0f488e686e7))) (q (q (w 0x204a4bac4171055 0x8b40e8497784e6 0x25ee0d784c092f3 0x25f629f818508fd) (w 0x1e024bfc1db05ed 0x216a4c0c7850a42 0x105c36f44cb8996 0x261629087229307)) (q (w 0x13c08949878e42 0x151a027c5c104ce 0x14f428b4989890e 0x263613582629317) (w 0x8d24c7c3d7010d 0x15724c8c021003e 0x14c2168c2d305a2 0x11c43242d38402))))) (q (q (q (q (w 0x122023c26304d2 0x70c2604269837e 0x26560c282309327 0x265e2b981ab0bad) (w 0xcee1ff833b0ad1 0x1f3c2cb86190ce2 0x116022810c9333 0xa2a4cdc3cf1171)) (q (w 0x7d4111499d82d2 0x267e3e987d88447 0x3a2e0c1a10b81 0xf8445c49a1903e) (w 0x268e3ae86c10af6 0x1aca4d2c0ff0d99 0x30c35849a78186 0x20dc38a49a9819e))) (q (q (w 0x54434d49ab8e3a 0x33c38849ad829e 0x26c60678224935f 0x95c12c803f033d) (w 0x26562b78994807f 0x17da32ec3890cb9 0x17de2b484310a3e 0x20616a80810061)) (q (w 0xc9c15482e50edd 0x108c46c42d58652 0x26d600382069367 0x7424dbc1e10511) (w 0x262a4dcc2630452 0x79c144498b8402 0x26f615483289377 0x2242178c2f10801)))) (q (q (q (w 0x10641f94891830a 0x106c20c85e6937f 0x24661ee89189383 0x16324dfc41b137d) (w 0x11a11fc23f0476 0xb741ac4047835a 0x271620584329387 0x16024e3c0230f45)) (q (w 0xfbc2ad49c9820e 0x27361be84f09397 0x113a1b6c36d0ad9 0x21ea4e7c3c5080a) (w 0x274622684490842 0x274e28e83a30721 0x10024eac179044d 0x225a256c56b095a))) (q (q (w 0x20a419d49d78cca 0xdbc464433b902e 0x73e0bc81ce93b3 0x276e12d87f90289) (w 0x27162ba83631389 0x23624eec0cb0b01 0x7844af49df86ce 0x2786010818c92bf)) (q (w 0x1fda4f1c117088d 0xf94224449d893a 0xf9c43d47f792e6 0x26224f2c4490896) (w 0xb0424a49e78af2 0xa7a239c46f08e6 0x12562788851062a 0x1572428c1031391)))))) (q (q (q (q (q (w 0x31c4ee40b7816e 0x1fa621387e8818f 0x108c08b887f0899 0x108c43f49c98842) (w 0x13fa211c44b089a 0x18bc0bb84550a46 0x13fe055820682ef 0x14a2291c03d0805)) (q (w 0xe9c24a452982d6 0x12561728358874f 0x27760db81c30985 0x13c427984d90f19) (w 0x8c4024802489b3 0x181a012c1850c1a 0x18fc25b42318092 0x1122303c4530272))) (q (q (w 0x59c4f2478d90fe 0xc1c01b805693cb 0x96c2b580bd017e 0x165440b88e1024a) (w 0x18ac31087c90b46 0x1b8201bc0fd04de 0x7f202bc6dd0a42 0x60c11840bd8b86)) (q (w 0x4960d68970817f 0x60e0e381bd04cd 0x169c40b856f0bed 0x3a0fec5a50c3e) (w 0x76402e817903aa 0x5cc04a80bc860f 0x2f60678810812b 0xd22d1c1af0735)))) (q (q (q (w 0x1f8a01ac50b0a22 0xc2285c1c7037e 0x6dc44e42d985b2 0xe2441342f785ee) (w 0x170e07f88aa8a23 0x74a2fbc5750eb5 0x15bc1d8462183ba 0x18641db83fe8763)) (q (w 0x204645c87cf11f2 0xefa2e1c40d0b85 0x22e447c88ef07ee 0x102c354489d8f9e) (w 0x25c607f86da9157 0x20424f4c7c90bd5 0x7bc1c748118216 0x11a4232854493d7))) (q (q (w 0x27be082885a93db 0x17924f8c5930bd5 0x1002181c5650606 0x4e4038882905f6) (w 0x69c13345658812 0xc0028112834f 0x60c0d484c08227 0x3b41d580b88307)) (q (w 0x9dc0d340ed81ea 0x69e20e86dc81eb 0xec411a801d01d9 0x1c4200ec56f01aa) (w 0x34c4e940d58216 0x156a069c56f0466 0x7d41c740ed85a6 0xeae0bc87a285a7))))) (q (q (q (q (w 0x1d3a1d8c56f138d 0x1ed22f2c74d0992 0x140a4e3c3cd0696 0x13ba4f9c1f50712) (w 0x102c3bf49f5838e 0x144c27f851493ef 0x130228ac56f09ff 0xbac20149f9838e)) (q (w 0x53436642eb8212 0x27f607e814093f7 0x18124f4c9e90c35 0x1a3a4ffc2e501fe) (w 0x1e12500c14d02a6 0x1cda501c57d0aee 0x56c1444a058fb2 0x9cc1434a0784ea))) (q (q (w 0x282e0a586d29413 0x22724ddc2731375 0x1ed244ec3d10186 0x5343554a0d86c6) (w 0x42c39a4a0f82a2 0x1b141f0878a9423 0x1ad437188ac9427 0x285e20e86de942b)) (q (w 0x28663c2841d0db5 0x1e2a50dc3d10d89 0xdcc2784a17942e 0x1b1432186e086e7) (w 0x54c0a8868c943b 0x28862f28754943f 0x288e3aa85e50ad5 0x1cda512c3510f69)))) (q (q (q (w 0x57c2b04a278216 0x1d441a986a48ac3 0x1e143e087809453 0x15c20e89409457) (w 0x20043ce88b50a96 0x15c2f886d6945b 0x285c5168a2a945f 0x28ac3c14a2d8862)) (q (w 0x1a8c42985f09463 0x17723dbc6a70f6e 0x9e41434853890e 0x28d60ec82829467) (w 0x19fa421c4c91085 0x1ddc3b9876f0a42 0x1324480467f8ee2 0x1edc1b18a18946f))) (q (q (w 0x165c33088b90f6a 0x1aca50cc541079e 0x28343c24a3987a2 0x27d41444a0d8d52) (w 0x236c2a549f583d2 0x4c3c3454b8686 0x236e39a878b0dbe 0x23aa040c01b0101)) (q (w 0x44407a48eb8a72 0x446213852881eb 0x1272270c57909c1 0x52c4ff449d8536) (w 0x272621389c88a53 0x7f22d8c1730b61 0x14ec28941fd8aee 0x15ec48c49ff88b6))))))))) (q (q (q (q (q (q (q (q (w 0x9629f80248af7 0x170a31bc5750c6d 0xd8c3db45c3829a 0x1e0c4c088848f6f) (w 0x119c2b348858d7e 0x1e7440b841f0a8a 0x200409c89970486 0x90e290826f0f82)) (q (w 0x2346414865311a1 0x1ddc36b89750d75 0xf5c362484d909a 0x25d606188e09233) (w 0x1aaa4c0c26f0bb1 0x14841eb88f30f56 0xe2432380a08f57 0x1b7c3c589830e6a))) (q (q (w 0x17743e089408c8f 0x1b0432186dc9307 0x28f60a7868e9477 0x1b6a51fc1490dc1) (w 0x5244704a418292 0x23940a48a3c9487 0x11241f3897291cb 0x28f61aa89bc92e7)) (q (w 0x1e5648187950bb9 0x17c2481c3d70d79 0x23723cfc4e10f3e 0x7fc00448dd81fe) (w 0x1324290879e83ff 0x28ac33087b68f3f 0x8e40a385970f6a 0x187c51647b7920e)))) (q (q (q (w 0x51c3db815f0b2e 0x1ede12389070472 0x28ae3b087c10eb9 0x91c48382390f6e) (w 0x22e42058a0c8f6f 0x1ca2506c907028e 0x1c3c3694a2d879e 0x28643b0875d0e52)) (q (w 0x28660ed82848e1f 0x1e2a3dbc00f0f6e 0x241c3db875f0bc6 0x3c0a38a19048e) (w 0x409d47b79152 0x4ee1eb86be8003 0x252e2ee89831295 0x28ea4c1c3d70d75))) (q (q (w 0x1b1250eca1d0a42 0x151c1eb86c10a42 0x22144a58983090e 0x76c1428239110b) (w 0x5a400785970cc2 0x68445f4a3b8f6e 0x30c4bf8281109e 0x51c0078a3b0d86)) (q (w 0x1e7a45fc7b702d2 0x1ccc398872d07ae 0x1e7e39786b30e6e 0x132451dc9750d89) (w 0x9bc33f4a4589c2 0x210c3bf467f8eee 0x19fc2708291148a 0x132448c467f945e))))) (q (q (q (q (w 0x19fc481898309c2 0x1afc37d88ac89c3 0x19c42c984e10cff 0x165c3e786490cc2) (w 0x198444244e18f3e 0x76414282390b2e 0x3f447c44e189c2 0x210e36f80c30f3f)) (q (w 0x22fc27086c30e6a 0x1edc0b48163028e 0x3c0ed896289c3 0x19844078086910b) (w 0x269c1eb85210be2 0x1cdc39987310e5a 0x2872407c7350d66 0x22fe14887cf0b26))) (q (q (w 0x213645f884d0ee5 0x174441488170025 0x1bec36d892d0b4e 0x1e043c286a30d7e) (w 0x2514362484d909a 0x22fe1eb86ab0d82 0x13941a18447080a 0x121c2cb86490ce2)) (q (w 0x21344c1813b078a 0x6944bc413b901e 0x3c09d81d9050a 0x210e42186c2909b) (w 0x1384442880f109a 0x5ac0b48163028e 0x1ca2270c8a90f6e 0x1d6c35b86d30486)))) (q (q (q (w 0x1cec37587610eba 0x1ada3dbc907141a 0x1cec375875d0486 0x164c5178a3b1236) (w 0x1bae2cb87cf0cc2 0x1b6c20e80370861 0x1bc439f87850d7e 0x1ec40786eb0eb6)) (q (w 0xde0a389070f6e 0x51c01b81650e1d 0x191c3c3403784f2 0x22a4139803704f2) (w 0x25d4122403789c2 0x65410b85870b9e 0x252c14889ed145e 0x1f3c2c985970cc2))) (q (q (w 0x200443c84870f1e 0x1dcc12186ba832b 0x654376873d0eee 0x6562cb8661145e) (w 0xf5c36087ab0d89 0x21020cac80f032a 0x4ec0ca86bf0df6 0x4ee139880f1086)) (q (w 0x4ec0cac025001d 0xdc0b1816902d6 0x86c270827d04fe 0x91c4d04037828e) (w 0xd0c3da8a2a8277 0x85e2ee848509e6 0x17410b84bb0d85 0x8e442581bd03a6)))))) (q (q (q (q (q (w 0x51c007881f03c6 0x22a401b813b120e 0x85e40b842c8277 0x86e45481c71095) (w 0x4ee01b813b04fe 0x77c230853f0045 0x211c0de81a500f2 0x8b40e881d50092)) (q (w 0x3c0f1816b103e 0x15a011c0370276 0x1262b58567082e 0x1b143aa893902ad) (w 0x15e36283d70d52 0x3c0f1821b0045 0x25dc0074023806e 0x1a6a09dc023006f))) (q (q (w 0x21ca0abca011416 0x1d7c3c5877d142e 0x165c51886711296 0x71c135845f0982) (w 0x6e440289070372 0xa241458239048e 0x76c343421b83b6 0x8c007821b0487)) (q (w 0x9160ed800e8437 0x23ca13fc94b1461 0x112420281ab117e 0x25d20d5c27f078a) (w 0x1b7c3e785930292 0x9e40d586c30e6a 0x8e4144813b0436 0x8c122828b048e)))) (q (q (q (w 0x244c007413b9152 0x4ec0d5c1e90512 0x1afa011c5b70046 0x1c04144413b9482) (w 0x12ee0ed81850437 0x74a270c1490da5 0x9e450c453f834a 0x1b040a486dc8ad7)) (q (w 0x1cdc4fe86e08b0f 0x1adc123828a8b9f 0x191e0a388f88bbb 0x1cd2343c8dd131d) (w 0x5e42c146eb945a 0x1c3e0ed80248e03 0xff239dc9170e4d 0xaa43a8473d8712))) (q (q (w 0x5cc0ba85028f1f 0x1e3e3c787728f57 0x148a055c0ab0c95 0x2a428e45238712) (w 0xcc417a40a7814e 0x1c9c20b842c8663 0x1c9a216c5e50da2 0x219a325c6d10c4e)) (q (w 0x26342b345d38ba6 0x13c26247b78332 0x6b60d684e8809f 0x13162bc85730f09) (w 0x20163bf88c50ea9 0x203e2b985750f05 0x10b621685750e9d 0x1aa2420c10b07fd))))) (q (q (q (q (w 0x22c4420484380c6 0x26b435b484d8f32 0x9bc1784867943e 0x2662178c2e50202) (w 0x22c4462487393d6 0xc3e187865e910b 0x197e137810110e5 0x1fee49487fb1189)) (q (w 0x1e2a45fc1630845 0x81c28b48dd898a 0x24660ad82429227 0x231a24ac4950ef1) (w 0x201c09f48c785ca 0x24a63fc825c900f 0x25163a985790e9d 0x252e0a389b710cd))) (q (q (w 0x23724bac9e9104d 0x52435a48dd901e 0x90442949778da2 0x1d4c35a874b0e2a) (w 0x1c8c07f817e92f3 0x1b424c1c6c30dbe 0x209c36c498d904e 0x26661fe898d05ca)) (q (w 0xd7e3bc897106bd 0x68413349a180c6 0x1be0c3806e935b 0x1d52442c8850281) (w 0x12ca4f4c7470aee 0x27b63aa874d0bca 0x17de50185f70ec1 0x1fd241fc83f0ea5)))) (q (q (q (w 0x9a440e401f803e 0x1fd64f887ce84d3 0x1c2a40ec5770f11 0x282e24e89f183c6) (w 0x193c506c8b10801 0x1b743f4814701fe 0xb7420284a30a56 0x21fc2a685ec942f)) (q (w 0x285c0f5454d86de 0x1c8450580f10a9a 0xdbc21385390a6e 0x190c16e8a0c8a9b) (w 0x1b04078c0ff01e2 0x1fa425186dd02d2 0x1ebc213836f080a 0x17b41d9887e8bdb))) (q (q (w 0x1f321d9c36f084e 0xce419e82a100ba 0x51c1b78427061a 0x1b7420b80f0861b) (w 0xc3419781630f12 0x112c1e283ef0d82 0xecc0f5887f084e 0xfac43840f186de)) (q (w 0x2032078c54d01e2 0xa0405b430d8186 0x125c23e84f308c2 0x206415087730a6e) (w 0x5ac35280630f9a 0x1b0406180f10ea2 0xed441340b782d2 0x12022a6c7890767))))))) (q (q (q (q (q (q (w 0x14dc24b8871056e 0x64c00c877302f2 0x217422c800b0056 0x1da42a084db0cf2) (w 0x1d4403187890de6 0x202406183c310f2 0x166440d863b0b6a 0x153419583290692)) (q (w 0x1da41e283d50796 0x5ac35280630e82 0x5a436080f10ea2 0x153407f80b68a9b) (w 0x16a42d588290fda 0x1b0406181430b4e 0x5ac352806302d2 0x2de0a380f10ea2))) (q (q (w 0x113422589f1074d 0xfbc18686c08a9b 0x5e409345b5878a 0x7a440384f1001e) (w 0x92412687211352 0x16d4227812b0472 0x15bc07887510552 0x125c4fa41278a9a)) (q (w 0x3fc09387730a9b 0xfbc2c34127816e 0x9342c345b58236 0x113c226856f0256) (w 0x46c05b81270b6a 0x49e0b18634816f 0x3a05bc0b70dba 0x1dea095c05d03a6)))) (q (q (q (w 0x52c442845f0982 0x71c0dc841701fe 0x1a9407887510a16 0x2dc09386dd06fa) (w 0x51c15844c18f12 0xa842ea878e8b6b 0x1fb4112832902f2 0x50c2d485ab0b1e)) (q (w 0x127c11c87210182 0x1b040aa81e9050a 0x3c43a88343124e 0x1b741be86a50982) (w 0x16d20aac0b7024e 0x27c42fd82890f92 0x14dc3908773137a 0x1d4426081550a72))) (q (q (w 0x18c05b834301e2 0x1d4405b837d0d4a 0xfbc44f40b781e2 0x5560f1800e81e3) (w 0x130644b81e909b1 0x117428a8703001d 0x9f427881bd09aa 0x111c22785ad0502)) (q (w 0x14d4297855b0cca 0x3a13ec4c107ca 0x130c17a81b18362 0xa2428a81b908ba) (w 0x7ac14e84411266 0x13ac33285ad0ae2 0x14bc13e81c90aae 0x2dc29a84c107ca))))) (q (q (q (q (w 0x9f640583c28393 0xa060e4812710e9 0x117426a867d09e1 0x14d40f486650a36) (w 0xc3c14f81c9016e 0x2de0e4828103d2 0x1c9a0e4c9e103a5 0x1d5436886b51302)) (q (w 0x135423088e883d3 0x14dc24b87e313b2 0x153c2b84281893a 0xa2427884ef0882) (w 0xc3e0dc81bd050a 0xa040c6802103a6 0x8418781d08043 0x15bc21f855a8043))) (q (q (w 0xc3e1c483c28503 0x6940e4c1c903a1 0x2dc27a80208983 0x1d541c4898c8043) (w 0x1c10687928987 0x84432899100f2 0x3c0f1881f12fe 0x7ac27a816b02d2)) (q (w 0x13d42ad8531075a 0x13661248539016e 0x136626c843f1151 0x153e09f87991349) (w 0xa8418c892508f9 0x202404383c3078a 0x153c2d385a90ca6 0x14dc24b84d91352)))) (q (q (q (w 0xe240a3816302d2 0x209c36b4319816e 0xe2426189390552 0x223c202893c89b3) (w 0xf1415084d903d6 0x20a440480870786 0xc642a785a70b52 0x51c0b180b70712)) (q (w 0x186c2ca86268633 0x1b14119882703de 0x30c29c82490d56 0xc6405d89a9134e) (w 0x2dc0b481630712 0x3c0f180208633 0x25d2010c31911ce 0x13662ba86db0712))) (q (q (w 0x16d60d082730415 0x1dfc16e85a31271 0x3fc29486050c72 0x1b84354875506aa) (w 0x9cc4b145a38f0a 0x1a8c4d0874e8bab 0x168c2f6c5750db6 0x16d429a88250baa)) (q (w 0x840b58163028e 0x13e0d7804e8b47 0x179a2d1c1db0b45 0x6521edc3db07be) (w 0x694230419583b2 0x77403781d10f46 0xe9e1d3844c80df 0x1924219830509c5)))))) (q (q (q (q (q (w 0x10ca182c3570c3e 0x162a1a2c3450812 0x10cc19389c10082 0xc00380d68083) (w 0xe5c04b885a81af 0x3bc3c8808c812f 0x1a942b086dc811b 0x1c2a1abc153029a)) (q (w 0xf7e13c8147136e 0x5122dac0f90289 0x217420045d58fa6 0xf7c0a786a48bf7) (w 0x13c21efc5870d82 0x112c46c831513e2 0xd5c3ae8147089a 0x52c36e458787be))) (q (q (w 0xf9c22484a30c0b 0x161c1be88970d4a 0xd5c3ae81470fbe 0x76c385458787be) (w 0x1ffa31cc2890c6b 0x1814352467d828e 0x51c13d81e70626 0x39c1ab875d11b2)) (q (w 0x2344f2427b87be 0x9e436e814b0d4a 0x3ac13d8289038a 0xd5c3ae814701ce) (w 0x14a13dc3df0cfa 0xb400486191386 0x3bc05687cf0102 0x21ec1d783a1022a)))) (q (q (q (w 0x82436e814b0d4a 0x7140dc82790e66 0x18e4202814704e6 0x15e413d8449089a) (w 0x19f4123824d0f0e 0xf7c1ab875d028e 0x1752016c5870f02 0x52c352808500ba)) (q (w 0x9e439986dd01fa 0x18d41448273038a 0x93407187870af2 0x161c3c083df028e) (w 0x51c3ff802d0176 0x59c46c844e805b 0x206184833080a7 0x28f2042c2470a1d))) (q (q (w 0x1f2409e40ad905a 0x3fc33c814b0c36 0x49402740e380c6 0x512027c42710d2) (w 0x22c40bf40ef84fa 0x49607e80bc822b 0x744007413d83ea 0x5fe2fd83fe82cf)) (q (w 0x1972104c7c90c85 0x66c311427b8ba6 0x1744414825b0806 0x169c15582a3082a) (w 0x18c1b485f5110a 0x243a0cdc2e501fe 0x3a13ec063105e 0x61400743138392))))) (q (q (q (q (w 0xebe30c88c48663 0x9f21efc1f50441 0x20521ffc2a90186 0x22ea184c4bf0612) (w 0x10563a88389107e 0xb2647482c908f9 0x114420ac45b0829 0x33c25d8714897f)) (q (w 0x143e0eb805d028a 0x164c287819913d9 0x251409c863f0f9e 0x246421687548a1f) (w 0x1c544d882410d6a 0x12fc2878179030a 0x1c9c08584510ea6 0x4e440b88010b1e))) (q (q (w 0x2882216c00f128a 0x9cc38144bf884e 0x138c25981d90332 0x235431f8591097e) (w 0x25143a7874d0272 0x110421684510686 0x114420a84270dfe 0xb2220ac427128a)) (q (w 0x109c2b7841511fa 0x1d343ee8754882b 0x10543a584870686 0x10b621387530e9e) (w 0x251421689370611 0x10543a584870686 0x10b621387530e9e 0x139437f81d912cd)))) (q (q (q (w 0x21e42c8846f02f2 0x114422e880111aa 0x10543a58487085a 0x25143a9874f0686) (w 0x197c3a84415884e 0x1c9c36884c3082e 0xa2413982790eaa 0x10b63e7861902d6)) (q (w 0x105c32f87c50ea1 0x1d5439386d10dc6 0x10b2259c27304f2 0x113a216c4270ade) (w 0x251421644bf8946 0x774007442d884e 0xb144d8442d885a 0xf5c38a89790482))) (q (q (w 0x247a162c7530d6a 0x12cc143450f87ae 0x176c06888530472 0x1d24314839d1036) (w 0x1a641b0835b0e72 0x206c2938754873b 0x15bc1ce81090b02 0x1d4c37487390e92)) (q (w 0x32434c836106b6 0x3a1adc3bf019a 0x22d43a582390c1a 0x26343aa43618522) (w 0x1d4c1b0835b02ba 0xefc05d84b90e2a 0xd6e3e78619084e 0x182440d82c10fb9)))))))) (q (q (q (q (q (q (q (w 0x9ac34442c18b02 0x103c160804306da 0x1d2408588410806 0x1f3c30c86e90e72) (w 0xb0444c87268583 0x57422788d905f2 0x1f3c30c8755131a 0xd6c38a80c9019a)) (q (w 0x1a1425c83bf077a 0x5a422742c1884e 0x18a2160c2c1078a 0xc21adc7270216) (w 0x226400e809910ea 0x7621d8437048e 0x263437f81db140d 0xd6c3aa87cf0c32))) (q (q (w 0xc61608427080a 0x193a04cc919001d 0x26438a86d10296 0x1a643e78593003a) (w 0x762138945085a 0x145c06781ef0fa1 0xa1c29987150472 0x1b441358421010a)) (q (w 0x42c3aa865f10e6 0x101421d801d0e4e 0xe243a883830ade 0x105421686b50062) (w 0x76213874f128a 0x109c35a89190dfd 0xb0620b865e8133 0x15bc3aa80990da2)))) (q (q (q (w 0x1ad401883890ea2 0x1d3c4a28415085a 0x247204cc4270e4e 0x9dc02d813301ce) (w 0x16e0ae844f11b2 0x1c1c00488650b81 0x17410086ff008e 0x164c06785eb0e2a)) (q (w 0x52c2b787cf11f2 0x16c36880ff0d32 0xe243a8801d0132 0x25143a786b50062) (w 0x76213842d082a 0x147c22d85f10e95 0x288a018c98b0b5e 0x1d3c0c7803104d6))) (q (q (w 0x21ba018c9450ea6 0xc438a82c50482 0xe0c1fb87510542 0x3e4287898f0782) (w 0x23bc3ce858f102e 0x1f3c400813911f2 0x53c1eb80c30e76 0x10b434c801d01b2)) (q (w 0x25143a9874f0ade 0x12c432401d884e 0x116c1cd850d009e 0x273a018c1af084e) (w 0x4fc0438841028e 0x42c2c988ef0c32 0x16fc0cf40478712 0x100c02182fd05da))))) (q (q (q (q (w 0x165430c825d1082 0x42c281865b0cb2 0x75c00f80788087 0x92c0d2806f01ae) (w 0x11842b78237132a 0x13c0fa8714809f 0x1184253804303de 0x10e3a8838908a2)) (q (w 0x7402183b10b05 0x87a021c4270e4e 0xe6415f82fd095e 0x100c12e89f30076) (w 0x51425c83c31082 0x23bc30c85d10ca6 0x89c2e585c50b26 0x61438a80cf03ea))) (q (q (w 0x42c3a4804302f2 0x109c3a883890e4e 0xbf4229821e8087 0x27cc01d8399057e) (w 0xf0c420840304ba 0x174432981450972 0x17142c988ef0c32 0x33c0fa82270b96)) (q (w 0xc7a01dc3890216 0x9ac28f82490502 0x165432a82590a02 0x1572027c61b0c2a) (w 0x1214124831f087e 0x1eec12c846f04d6 0x140c32d86570b2a 0xb740ac874d08a6)))) (q (q (q (w 0x742b7804f0806 0xec38a83890216 0x109c3a4872702f2 0x16e2ba8754809f) (w 0x15bc21e82d1091d 0x11c02d87ce80df 0x924119806f0176 0xec38a804f03de)) (q (w 0x743a4856f02f2 0x109c3a5874f0e4e 0x15641f584a08077 0x1be2b780a2809f) (w 0x13e2b7804f0ab5 0x19640238441050d 0x42c13d865d04d6 0x13a023c4270e4e))) (q (q (w 0x33c00e80470a3e 0x117c01d806f0e2a 0xee21387510086 0x33c0fa805b0fa1) (w 0xec11c82490e2a 0x1d44393801d0e9e 0x1d3a01dc00f084e 0x11e213804380b6)) (q (w 0x13e12284b30511 0x1d5413784170675 0x2f436885a703de 0x13c0a381631006) (w 0x742b782490e2a 0x8e421387270216 0x1882023c03b008e 0x58c519404f834a)))))) (q (q (q (q (q (w 0x7bc128833a80df 0x1c9c08585d10c96 0x285204cc6d1082e 0x7a404c89770b4e) (w 0x15bc06c875500de 0xee023803b084e 0x28e0b487fd124d 0x28c35a805b0075)) (q (w 0x11c00e84270e9e 0x11e45686b48077 0x9d4051c2450511 0x109c32186d102c6) (w 0x3c435a40bd8076 0x74213856f017a 0x1d3c02d856d0f92 0x30c35a40d7884e))) (q (q (w 0x3661e283ef010e 0xf0a078c7b713d9 0x1f2405e419f91de 0xec21f8a0883af) (w 0x18fc40b80f0843f 0x1d542ba85e50272 0x1742da40f18e9e 0x33c37f87cb071a)) (q (w 0x11bc0bc82550e2a 0x15b440087c910f2 0x15d4078845b0e96 0x156c28f85090eaa) (w 0x743a7856f043e 0xec06b8451090a 0xf9432040f1884e 0x217c286421f8ade)))) (q (q (q (w 0xec21386af0d92 0x51c227423781e2 0x28dc47c8343080a 0x80438a80cf0fba) (w 0x15bc07c80a713a6 0x6ca125c575084e 0x191a0d9c26704d6 0x101425a844f07f2)) (q (w 0x1f7451b863f0686 0x9462ba80cf0272 0x1c542d780ab0721 0x92c0d9819904a2) (w 0x15d411b874d0bca 0x156c28f852f0eaa 0x1d3c2b780f1043e 0x121401d801d084e))) (q (q (w 0x3e402340ab81ae 0x113c132814702ba 0x159c20281ef04d6 0x156c28f8a370a02) (w 0x164c47784c301b2 0xd0c4148653102e 0x17943ee81390f9e 0x1d3c2b787550aea)) (q (w 0x35c242803b003a 0x1d3405587510712 0x1abc3414047884e 0x60a078c03b008e) (w 0x3c40fc82f510be 0x3c6213803b008e 0x36435a81d70c1d 0x742b7855b1396))))) (q (q (q (q (w 0x36621380ab0ea2 0x14c407a88df13b9 0x1bfc26181af03a2 0x147c27e86590c32) (w 0x1d441c4803b01b2 0x11d42288047084e 0x3c406b80ab08be 0x93405e86b48077)) (q (w 0xec00e87cf0b26 0x109c3a7805b084e 0x5141dd832a803b 0x198c09c403b8fe6) (w 0x100c17589ee808f 0xa8c4148413081e 0x187409c864d0556 0x6944fc405b85ca))) (q (q (w 0x11a423188ba8157 0x5c40ba84b6817b 0x2f4147805a81af 0x18fc06b83890c3a) (w 0x1aaa02dc2e50272 0x5ac0b4868f04da 0xc8c1e140bd828e 0x10a206bc403028a)) (q (w 0x13ac45140d99076 0x60e44488d481e3 0x6ce3ef84a312e5 0x99a0ebc40b0861) (w 0x76c381421f84ea 0xe4211bc1a104e6 0x70c4b1424b8152 0xd8c2194251838e)))) (q (q (q (w 0x96600e844684ab 0x60a0d9c15d0365 0xe244ac418385ca 0xce212ec7150e3a) (w 0xf442d42658616 0x2841ac8093072a 0x50400686190aca 0x3f447c87cf0b26)) (q (w 0x3603888b90586 0xf61e383cd0bcd 0x179a050c8f50315 0x1c20c5c34d068e) (w 0x2402136c577083a 0x188c1de427b8a42 0xb16165852a8503 0x26da165c33d067e))) (q (q (w 0x18c351870910ca 0xb1422642d180ba 0x7419e833f0896 0xb1602e82d10e9e) (w 0xf5c168c9710619 0x233c39842eb8f06 0xbac08685a305db 0x58c0a382cd0186)) (q (w 0x101415081690d7e 0x26a417642eb8886 0xeb446e85ad0b46 0x110c18582eb053e) (w 0xb740b48147080a 0x111c1e282d085d7 0xcf419f82a105d6 0x18c384874f003a))))))) (q (q (w 0x58c0b486a30d7e 0xd0c162814702d6 0x108c46e42c580ba 0x4ec171862485a3) (w 0xf141f7887f0d7e 0x109c22682d111ba 0x10144b8840085a3 0xbae236877085c7)) (w 0xb744ee88570511 0xd7c2d388290802 0x25c435f813b0c86 0x176c6db082e)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(6,2596396046595116514154561315012637),(7,174),(9,940939013525417482116043071517),(12,127242025229758921382625287),(14,131956496654414),(15,824254950485975175),(16,136905372737697),(17,136354341511296),(18,1040432681274704047),(22,133055806062625),(24,73450914551758589800177839),(25,62871522110311706454532236),(26,9187573052623585460403),(27,1532064),(29,129667846065121345598078990),(30,15052993577442018426946),(31,11585897409256698110002),(32,17678365996683880259305353872605144617234569127132264407351302),(33,131955220815950),(34,9187586567272167571639),(35,576524531696025650),(36,940907575624936374465685454908),(38,16711925943),(39,129204361502862),(41,8302025739450220486801),(43,69520835371025862400876576),(44,133606166765775),(45,576529479498555471),(52,193138594659002634868287946758),(54,15200693644017212915800),(55,15101001885),(56,576514084792041504),(59,70372435427354),(64,114912589373578),(66,123707676090521),(67,188024206589974),(69,136905372598473),(70,4482848325663525781442146834940040),(72,576523981134954575),(74,282270278373146871828672757766),(75,16617236416925606785221221818539524102),(76,69290999354752363821331628383357485099),(77,66498742345056558871937164),(80,576519583088377935),(81,1540256),(82,576529478961455133),(83,1108019114163789971),(85,129207784415407),(86,10588940061697326063630),(90,190223229730842),(91,136905372737650),(92,116560246309013),(94,10552551008599177551900),(95,8228076619823022727303),(99,14351864157160289263626),(104,103375185313602399072010312),(105,73450582474313923336487065),(106,102266795638811),(107,104584702257686419651903510),(108,122609372430489),(109,68725986951200),(113,4612167947020172181521),(118,616568496471973982374223863987),(119,369333654096363534),(120,72846377854976078946623658),(122,12550643851),(123,188024206590022),(134,136904768684215),(135,8634076139976448901318),(136,123709823770769),(137,10470252679),(138,1562779309213696025),(139,123709286916303),(140,16712098014),(146,2176968032516785307677),(147,16175079581),(149,11812552719),(150,8486502192334641946826),(156,3408000),(157,1080949682677350433),(158,4243016880121228558365),(170,1974449),(171,123155772473377),(172,15772434634),(179,11812552870),(187,67133518578307852735244229908847984674),(191,856684733725530249477381898246),(192,1324114368224616454),(193,576520133112619050),(197,123314603015258981840576578),(199,1094478076094898330),(201,7302553858654636807934968194465862),(202,127005942538289),(205,2170465439477084623826178919342097),(206,2435231450148756340742),(207,235850747658262),(209,1040427732666998930),(211,8928926761944420720733),(213,136355616579744),(214,69520134529876093897367686),(216,129758144102539),(217,1085491220153868441),(228,1035927981665935530),(231,792729753094307879),(235,12987084357369814777888),(239,1117025214578606255),(244,7600896313671134330922),(245,1085491220020134095),(252,129207784521915),(253,74962367014719950362837190),(254,5821668117791996939387748397580320),(255,842273747645841542),(258,1094477525197996179),(260,29058375705),(261,1089974476467519658),(267,126035239624317294332043293),(268,517962337806917646),(269,96768768655520),(270,1108019665061036244),(271,102815746990234),(272,18136064262251954405949466),(273,11437499272096421175318),(278,122058207322279),(280,8228076619823022727334),(283,1532079),(287,15089981642828732096546),(289,11745362077),(290,177),(293,14228807835),(296,130307900006575),(297,78623671582745),(298,106390195001530327400448017),(300,8855450586257519411278),(302,104580717400733506196652058),(306,8191349778607792300230),(308,102816082608267),(310,563003285104230429),(317,4722929499351238410332),(318,2951834874649145163793),(319,614091408353108355086780399672),(320,6936831699055900621963643819474950),(326,101166882226237),(328,544999334170386520),(331,14794739153262386675778),(339,2068998919981883390543564107759622),(342,2066283061724913541134),(344,157233854021646),(346,12617973931),(348,9076834013346746745006),(352,9076892529351683694621),(354,8855450536222759985167),(356,9076843046387410673870),(357,8191349783555661750414),(360,594279228609113722598284197902),(361,4722884429816101527578),(362,12323479009999991726094),(364,128102769434758),(369,12766227884424083406922),(373,108207716328554185647472710),(374,594259581645835883986301870094),(376,37782879880563535940763677),(379,12550865050),(383,190223229878298),(385,4237315833064222388369022851401518292576829506),(386,124524082295749764014538784),(387,3288653839),(388,1062978719844016334),(390,396355252263272473),(391,188024206442518),(393,126456052449450),(396,1121528813467418785),(399,136901815623840),(400,2951834876848168452110),(407,1121528814205984976),(408,15503646887),(418,12987084341975443939360),(427,133048558166049),(428,190221686227003),(431,4868357707967505615151549422739470),(436,1288072926284955665),(438,576493741612023834),(441,72846488427326089379152024),(442,1121520016837714127),(447,8265082710607321956496),(448,1080981022584717456),(455,576493741612089370),(461,1094503917571096746),(463,1108019114164297941),(465,1108019114164265138),(466,123623216890462264228954122),(467,72846082666535204345479328),(468,9187586567272704819384),(469,9076838540037661442087),(471,1932103070188691482),(473,1558314196520198173),(493,123314123386405014953541657),(495,34758831188952601950732314),(500,136903761952921),(504,136901010129049),(505,14942313105852063088706),(506,16174743712),(511,3800389610587214258193),(520,1292591922296774670),(529,9187491980683265704093),(554,194620672491619),(555,194621209362531),(556,194621209395299),(563,2535600816102142132265419658395682),(569,891425031574052344718489354278),(571,9113741038131101425834),(572,128106460790951),(573,135803042185383),(575,9150693078025170075814),(580,1823994135250690054),(582,16309346526),(586,104580938887724695827374139),(590,1121528813467541680),(591,136901815623856),(593,123709890822301),(596,8302034751047790559389),(598,7708172342585058639872488351555610),(604,188022394601527),(605,127005875364000),(606,8597223191920176914602),(607,8302007725051442626717),(608,1058472368484516015),(610,16107184249),(613,153825742750172195952898288657786420150278),(616,12987016787981636993041),(619,1058449279075868826),(620,72541305142061826987786254),(623,1094503917571219669),(624,1008892084880678937),(627,132502896590990),(628,8486322025257252274310),(630,1121528814205796553),(635,9187586567821520969938),(639,9076897096180008698038),(642,4722929492201660964893),(643,1085463728604979342),(645,136905372786877),(646,1058470171071824010),(648,190223901155357),(650,9003105606939492958390),(653,1108019114164330709),(657,1558308694733742091),(660,508965587066789905),(662,4722911482202137485337),(671,129204428857486),(673,12617867424),(677,931003753817068189356342779960),(678,136905372786848),(679,1288131758478589974),(682,9187564045974489211056),(688,1286289),(690,576514083785015322),(693,12349464733),(694,3539072),(701,12987052816778052313120),(703,14905550244087023403104),(704,14351864145614343323654),(705,11745411214),(706,8966176093294126809288),(708,14942159955973048975366),(709,15089733908562725388294),(710,1842027226665910306),(711,3449143),(713,3514655),(714,3547451),(715,3383424),(716,14499591248083033849922),(717,9187586568370605498529),(718,13208386729564038815782),(719,3449113),(720,3416349),(721,75263934148117033045467265),(722,3383583),(726,136905573990583),(727,1094498968359362743),(728,247607957310063223078670909446),(729,14757976291497346990176),(731,16309272759),(733,3186987),(734,1089968428347703312),(737,576514084523188246),(739,38689205310393581574504470),(742,3547447),(743,10552375365462783164430),(744,3416379),(746,70370489188366),(747,14020088512500852293692),(748,270248416054059033),(749,3187015),(750,8264965600521449373720),(751,14647165200672710262850),(752,3318097),(753,68725987016736),(755,15052993570294320398402),(756,14942407690241203339330),(757,157232310493198),(758,594281948618191186842000269344),(759,136901748301977),(761,9076843046387410452654),(762,2914918868503589240846),(763,16107962497),(764,576527276448301081),(769,103366642786331),(771,4722884455657577725994),(773,74357904041848494076903570),(776,7600761199081552486428),(777,247613398214211335395356065798),(780,3514715),(782,576505837582368838),(785,30226207992195121533763590),(787,1414199006430904349),(790,157234122457113),(793,74357461319984127709397126),(794,16241795186),(795,563012083009585200),(799,3416427),(801,19193372697),(802,114852565094406983399596124),(806,576519582350196815),(807,157233854021661),(808,132506990543019),(809,3416435),(810,3449203),(818,9187573055923462873301),(819,16174940320),(820,8929305058264664907793),(821,103366643826848),(822,12550815898),(823,16617053865335653569010875946061873158),(825,508960090381549647),(826,1013431426220679325),(827,68010268703105896915665053),(828,1558314197728223261),(829,2271877492634163252127011237855298),(831,86447051377356669375610912),(832,2028448958170856148560897942634506),(833,129207784546474),(835,36574248938610618404093966),(837,1013431975707648145),(841,111225898279992691517685777),(885,1117015865373171770),(893,1080966175620202523),(894,132506923581610),(896,11745214503),(898,103366643810479),(902,1117027963827404978),(903,127005942538415),(926,190223229878346),(966,9187491980684071370912),(968,14832836817),(969,74355727132375417904840838),(970,5030607101829139825210293744304184),(971,9150666047626010296409),(973,132506654998729),(974,3449209),(975,576493190044164118),(976,123157785346075),(977,9076838540037661704326),(978,2028448958170856153064497570005007),(979,38689869415704834083127318),(980,9076892588182670459046),(981,203417369329699),(982,102816082509966),(984,4169319985712596197393),(985,136905372786896),(986,576514084523606048),(988,10469777501),(989,3481959),(990,4722884455657577693222),(991,3088512),(992,563016481593032760),(993,119311240405195),(994,70376462450714),(995,576522881690370096),(996,3547423),(998,396355252263264270),(999,3506304),(1000,576491542320398358),(1001,2351232),(1002,157234122645536),(1003,1107986675684237335),(1004,157234122457102),(1005,1094477525801844870),(1008,1288082823433101326),(1009,1121528814205984944),(1010,103914385932346),(1011,316950433269001832383797231648),(1012,1085491219751624864),(1013,3514721),(1014,3481935),(1015,576504738070708238),(1016,8892344075504450085024),(1017,3514703),(1018,70370891898894),(1019,9187564039927511089312),(1020,2580767),(1021,37783101309053563033845786),(1022,12685082784),(1023,1507488),(1024,3440768),(1025,157233854021658),(1026,12766200854577834328090),(1027,2066283055127843782678),(1028,3449175),(1031,136355549028477),(1032,576514084791869472),(1033,12617900192),(1034,1062978719843991756),(1035,3416445),(1037,14315123807345938333762),(1038,133049564938337),(1039,132503769120943),(1040,1504261104783188038),(1041,1094504467595583658),(1042,16510623951),(1043,190223900885021),(1044,3416411),(1045,544998783004655641),(1048,16644833409),(1049,136355549806721),(1050,16711999710),(1051,1504261104783187982),(1052,131951596937240),(1054,15100993689),(1055,1117025762320228430),(1056,190221686292539),(1057,79173159346191),(1058,1085481871218172070),(1059,1085491219147382950),(1060,13208413754460270542886),(1061,1117025214578606256),(1062,414376249654509590),(1063,70370891841550),(1064,14351864159359312551942),(1065,4722911480553876947000),(1066,15033663581),(1067,15772238013),(1068,8634076139426088599690),(1070,30226208005707572233650182),(1071,129207784136843),(1072,1058448728581857422),(1073,3481963),(1074,12685009038),(1075,123155504037921),(1077,1058470170803527855),(1078,12322888955985366491143),(1080,9187586567272771813577),(1082,14832705692),(1083,13577366650333239574576),(1084,3449191),(1085,123709286916241),(1086,132506923581615),(1087,136904298930380),(1088,9187586567272167833812),(1089,70374650331191),(1091,75264709168105197135397064),(1093,75264635363083714307678375),(1094,1941664),(1096,130307631538351),(1097,12349341745),(1098,12987016787981905813536),(1099,132506252378321),(1101,1094477526070542490),(1102,70375253999641),(1103,1121531562716496025),(1104,78623671582742),(1106,576504738070741006),(1107,130307900326090),(1109,79171347521552),(1110,157232310468633),(1111,576519581544865806),(1113,1013431976714674321),(1114,576527280542253112),(1115,1612345848116142118),(1116,576514084792107040),(1117,576524531696156754),(1118,247613398214211335395356139526),(1119,1121520017173250205),(1120,12617777209),(1121,157786093273114),(1122,1558304301116940314),(1123,13356005721448725102671),(1124,1121528813870252208),(1125,1094503917571219657),(1126,614092617278932527196954607790),(1128,1032480683002443316612723081298),(1129,954879133305340103),(1130,3473536),(1131,74355800923855863065788562),(1132,123709622419609),(1133,7708172398804647759032510709760120),(1134,16644964481),(1136,1288061931168702486),(1137,70374650331158),(1138,85772108693537),(1140,9076843046387410649288),(1141,136901480038566),(1142,576517383058481174),(1143,3514711),(1144,9150693079674101858514),(1145,1116994972370542650),(1146,2744448),(1147,1116992773347287094),(1148,70370891874326),(1149,170428060852274),(1150,136355549880529),(1151,1288072925882269703),(1153,1053925883809448025),(1154,235851150409750),(1155,136354475475033),(1156,128651182596171),(1157,576504185160417297),(1158,1053925882802741337),(1159,1288072926284922897),(1160,74962293209700666021634215),(1161,74357941011897835161305234),(1162,1558290006459105306),(1163,70372703862806),(1164,11745337497),(1165,4722929486155286315037),(1168,247613398214211334845600251910),(1169,1121529913046352050),(1171,136904298692761),(1172,1292565532004139034),(1173,96768767614991),(1174,157231907807249),(1175,114912791191690),(1176,12550799520),(1177,16174768288),(1178,576517382521610254),(1181,135255031488673),(1183,30225248662413102121500696),(1184,1117019159747502185),(1185,1108019665061036253),(1187,1504313881341321230),(1188,203417436708962),(1189,1008909682369298465),(1190,132503768924305),(1191,132506722107537),(1192,132506990485680),(1193,9150679564477508780242),(1194,1094504467595583690),(1195,9150639029324163661929),(1197,12619077197076688879623),(1198,1630361895557521450),(1199,103365838348433),(1200,222108463186019),(1202,132503500464273),(1204,133606435250378),(1205,1108012517094400166),(1206,16617053865335653605904364093481017350),(1207,8966180598543021744334),(1208,131951865233435),(1211,927827295346475041),(1213,1062978719843836079),(1214,9150666051479267631279),(1215,12550865071),(1217,10552654602935479763064),(1218,9150404784419448447030),(1219,9150675031733708955702),(1220,113643749955257346237980728),(1224,1107986675684991111),(1225,129207784317098),(1227,563016481593065532),(1228,104580717400719213216890962),(1229,576527279267217440),(1230,123707407597721),(1231,70372703862798),(1233,73148276912643758413807648),(1234,102265050841115),(1235,102264782405655),(1236,12215058455),(1237,100953939941889616323723278),(1238,103366643802266),(1239,102266795671575),(1240,170428060852262),(1241,1013431426757140633),(1242,102266796662923),(1243,103365838373009),(1244,56826413437437686773571754),(1245,12550668433),(1246,1504258905759932430),(1247,122408351372412926619615298),(1248,123315045737123898500644930),(1250,12987070839973862440977),(1251,576514083919568928),(1252,9187491980133442781341),(1254,1085497267669303441),(1256,8302034751044568981649),(1257,1108019114163978386),(1258,1396207697397170198),(1259,9187573055923462873297),(1261,2213875024314650247182),(1263,1013429227197423769),(1265,8302034753247350784207),(1266,1013431976714248337),(1267,13872496542763753201720),(1268,123159127793742),(1269,806214706070511642),(1274,16175136928),(1275,128649974784093),(1277,837755299107913761),(1278,1288061931168702478),(1279,1099011915513651410),(1280,85771571437601),(1281,16107184225),(1282,1288131756331106318),(1287,85772108308513),(1288,136351925075995),(1289,1116976278793887833),(1290,86445796998759657125822496),(1293,83571206004825),(1298,4722875442959758254112),(1299,12483264539),(1300,8929151952371149709393),(1306,103366442352689),(1307,4722929496602325114972),(1308,837753100084912186),(1310,12322934004626023915534),(1311,85770228736025),(1313,1288061930967343126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404506 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e14176824d01b1 0xb14168874f11ba 0x25bc3b842ed8686 0xd7c3e687810552) (w 0x1afc09d831509b2 0x11341e283ef10fe 0x1b6c3c282ed0896 0xd0c16282d10e9e)) (q (w 0x76c38442d191ba 0x1d6c16882790512 0xbb622d850c85a3 0xbf605883970245) (w 0x1b6c07d84170801 0x169c414878502c6 0x51c16280fb0282 0x1d6c16881630db6))) (q (q (w 0xb0c15e87cc81f7 0xd2443f8258862b 0xbf212cc34305f2 0xf2c07083bf00fa) (w 0xc5412c83f30162 0x1cfc2bf82e30186 0x1b6c0b586a30ece 0x15040b486bf02c6)) (q (w 0x169c41485a111ba 0x5042d488090b3e 0x1d6c16882c5028e 0x30c1e580e084b3) (w 0x2c4091807d05c7 0x1b6c0b586a3083e 0x16840b486bf02c6 0x5042d4859f0b4e)))) (q (q (q (w 0x38219dc2c5028e 0x482070c0c30766 0x38403e81230abe 0x17d41558581015e) (w 0x166440d85ff06ca 0x1a8c3b386f10e7e 0x1afc0b186db02d6 0x20a42d080fb02d2)) (q (w 0x5042d4859f0b4e 0x96419d82c5028e 0xc5448a875b05a2 0xb140a085a71052) (w 0xb440b486bf028e 0x2c4171407d8eb6 0x18042c085df0056 0x25c403e40af8bfa))) (q (q (w 0x1f63ad82d102c6 0x1d6c168816312e1 0x116425385ec8163 0x16cc31d862f0326) (w 0xf2c14b859907e6 0x13d43b3873f061a 0x3ba070c7710a82 0x3843c080c30712)) (q (w 0x58c18d834f063a 0x5a435f816b0d46 0x21e403e82fb11ba 0x51c05881410b52) (w 0x3863ad82d1058a 0x2bc2bf838b104d 0x2be18a83650bc2 0x1d9c378873f01c2))))) (q (q (q (q (w 0x58c36d816b0d46 0x23742a081690d7e 0x169c414807d05f6 0x2c40a085a90b3e) (w 0x1d6c16882c5028e 0x1bc439f80ae81c3 0x1b6c0b586a30ece 0x15040b486bf02c6)) (q (w 0x20a403e82fb11ba 0x5042d4859f0b4e 0xb4416281470162 0x116c1d540af8eb6) (w 0x2c01580190f02 0x1bc4311838906be 0x30c18d86db0ece 0x3bc1e582970b66))) (q (q (w 0x1d9c39f80c3061a 0x2bc18e81410b52 0x1a8c0708537062a 0x5a435f816302d6) (w 0x1f417d88dd0a82 0xb4416281470162 0xf2c1df40198eb6 0x30c18a867b05fa)) (q (w 0x5a435f87670e7e 0x169c2d0807d05f6 0x2c40a085a91012 0x6402a82c5028e) (w 0x5ac35181630db6 0x1f4173875b05a2 0x3a401740198032 0xb6c19f807f0036)))) (q (q (q (w 0x126c159844d0aba 0x6e213853707d6 0xac2015c8dd0045 0x1cc2017c721005a) (w 0x1ff418f40558216 0x1fe4313407d8492 0x2be2ba87ce80ff 0x76c0d082731371)) (q (w 0x2dc3c340b192fe 0x3862ba85730f02 0x202074c0c1122d 0x2ec3cf404b8096) (w 0x8ca040c6e10e6e 0x3f429e808113d6 0x9e413986e10e6e 0x112040c26b048e))) (q (q (w 0xb5c07640458a72 0x14e402284a10536 0x8bc13440458402 0x2fc0db801e81db) (w 0x7e007822b03fe 0x3be3ab81510d75 0x1d5200fc01f0099 0x1e1436286a90f62)) (q (w 0x1a2c0b0878c81f7 0xaa418741218946 0x64e11b87088247 0x7a0ffc8ed0d3d) (w 0x3a00fc00f01da 0x15bc4a140ed8162 0x18ac3e4862c8457 0x56c36189070862)))))) (q (q (q (q (q (w 0x1cd42058243028e 0x8ce3c5883101da 0x1d0c3b588310019 0x1b7c3c5840b0dea) (w 0x1b7c0a680ed0e6a 0x78450042338466 0x283c0a382470516 0x3c12cc1470486)) (q (w 0x69422e870c84d3 0x160c0e981850452 0x1af214bc1db0ade 0x19c420586c10c8a) (w 0x165c50983e10f2e 0x91c14b891104fe 0x6140de81a50472 0x21942c181d3050a))) (q (q (w 0xa5e0ed82331062 0xb1611988311335 0x134421a854b0f09 0x22ac509879d0c3e) (w 0x56c2d485a50472 0x2154502856b0ac2 0x20c407682c50816 0xa5c02e81db0466)) (q (w 0x90c3dc82c48467 0x8ce00782690466 0x9a60a381490bb9 0x20214bc8310f9d) (w 0x13c40fe83a91406 0x1cc199885502da 0x9ac145856b0ade 0x92412c8865038e)))) (q (q (q (w 0x127c0dc81d1030a 0x12bc3bf408183b6 0x11bc193885704b6 0xd0c041837f01fa) (w 0x1cdc3708777090a 0x15dc4a884ef09e2 0x2043e985f713d2 0x74402e8179030a)) (q (w 0x9ac0dc81c710ca 0x92424f856b0516 0x174443c87ed052e 0x169c2d485ab0b26) (w 0x27f2040c1db01da 0x9b2041c86500ba 0x269c0b2869706a6 0xa2c04187270286))) (q (q (w 0x219402e85cf03b6 0x59430840838ad6 0x1fb430f80410d56 0x165c4e380c3019a) (w 0x5040a1810311aa 0x1b3c36386d50da2 0x76c14580830d9a 0x219402e85cf0aee)) (q (w 0xb6408640418ad6 0x2e411783c501e6 0x147c29780d30fce 0x215c44583a908ba) (w 0xcdc42a816d09e2 0x15dc02080730666 0x74402e81850b9e 0x6e40e3886504b2))))) (q (q (q (q (w 0x15ac14580bf04d6 0x3b42b78249093e 0x2442020c08103b6 0x2062c181d3037a) (w 0x1d1a020c0410465 0x1741a18333137a 0x13c4057875a8107 0x16ac2c987ed0106)) (q (w 0x51c3ab805d13fa 0x71c43287610da6 0x127c2b5828b004a 0x10439481db0492) (w 0x1f4c4fe402581da 0x51c432808380ba 0x15ac14582850da6 0x20cc076872903b6))) (q (q (w 0x27f205cc041004a 0x174057859304d2 0x9e443287610da6 0x1d6c076872903b6) (w 0x1e543af40bf8082 0x614129858281a7 0x2fc144814701a6 0x2e411c82470d6e)) (q (w 0x1040ed88330eb6 0x76c04040b9804a 0x1d6417283208103 0x69412387471296) (w 0x8c41a183330372 0x76c48884f103a2 0x9405c808100ba 0x3b402087290216)))) (q (q (q (w 0xa240a3899e817f 0x3b439480bf038e 0x2e4418808100ba 0x3c0ed8041004a) (w 0x1062058810804b 0xca2040c9d70f65 0x45c21140b986aa 0xa2a05fc715003a)) (q (w 0x1572069c16b03c2 0x14e401140f390fe 0x7f62b8816d8ade 0x19242c984e50cfd) (w 0x2382117c5970f9e 0x13446e407f80fe 0x2ec03f423183fa 0x14e4475823503de))) (q (q (w 0x3843c4407f8492 0x14e4418816c8177 0x5b6418802281c3 0x8c119c5730ea5) (w 0x96612483f484a7 0xe3a0fec9e903f9 0x1d52134c8f90fae 0xa2c18c825384a6)) (q (w 0x7f4118800f03c6 0x7f4124825283fb 0x20c4116884683fb 0xcfa011c2490046) (w 0x3842b8422d80e6 0xdbc0e384f081c3 0x7f4011881f01c2 0x8e118800f03c6))))))) (q (q (q (q (q (q (w 0x20ac2d380990ea1 0x15cc35a81e9142a 0xa2c0a58753048e 0xdf4220869904b2) (w 0x105c393810b0ade 0x9421386d10eaa 0x85c2d340998046 0x1d4c0a38a150ae6)) (q (w 0x71c24f8289010a 0x105c04c84f1098e 0x49c36887270eaa 0x5540118025084e) (w 0x26400e80248133 0xae2011c0ed0046 0x25fa022c249008a 0x7c11a40998492))) (q (q (w 0x226a00fc53911d6 0x6a070c18f0372 0x15f412a401b86d6 0x63e2bb81d681db) (w 0xc120ebc41705e1 0x9444bd41e98afa 0x85e09d867e83fb 0x2272118c14f07fd)) (q (w 0x15d451b423582a2 0x94e2bb891a84a3 0x25a12ac0c30d0d 0x15cc02440978526) (w 0x966262827e8093 0x214a0cdc14b0335 0x15cc13d426d8af2 0x9560a4825484f7)))) (q (q (q (w 0x96213fc57d1449 0x940b642598a82 0xa5e0de884a82db 0x5a40b5857300ad) (w 0x58c05e4057828e 0x1a3c104856c8573 0x17ac15c42098d1a 0x82403187d3028e)) (q (w 0x5ac0b181690046 0x30c071420982da 0x1b0c36f86a70efa 0x224426a80570f16) (w 0x58c0b480230636 0x11040f184f102d6 0x3c10488dd02da 0x1b1412a86e080af))) (q (q (w 0x14fc00740e38f16 0x1c3c007425580ba 0x1aa42b986a68573 0x2ec4148510858b) (w 0x1b7c2f585b70b4e 0x15c0b181470ae6 0x5ac10482c500c6 0x2ea168c02302da)) (q (w 0x18c16880e30b6e 0x8c1048057058a 0x5b40b5816302d2 0x76c432828880af) (w 0x15c104c00f01c7 0xf5c13642d180ba 0x1cd42b9873685af 0x6ae02b81aa85b3))))) (q (q (q (q (w 0x90a16dc057006d 0x15c25d42e380ae 0xb040a5869685e3 0xbf63e785930bd6) (w 0x1b6c3478a3d0dad 0x235417e87ed060b 0x15bc168802305e2 0xb8c16d81ab101e)) (q (w 0x52c3fa42fd801e 0x1a5c00986a4861b 0x205c3f68305061a 0x4e446a85d11052) (w 0x3c17182fd0976 0xb6c16880570046 0x240a17ec1ab101e 0x2ac02482590992))) (q (q (w 0x1744135845f11b6 0x203c09c88171052 0xbd414c80328093 0x1c3422e88570096) (w 0x1f3c2c982170092 0x74403581850452 0x8e412381b901c6 0x26dc06982e3038a)) (q (w 0x15bc011831b03c2 0xb6c0d5880f02da 0xce007805705fa 0x1e2c3c282d70d89) (w 0xcc0d582f10eee 0x5b406982470472 0x52c4cf4049801e 0x237439b86e10d52)))) (q (q (q (w 0xcc16d81ab05a2 0x9e404240498092 0x289c485814f0d8a 0x6ac01188dd0d52) (w 0x5b4024803305b6 0x6ac01580490ac2 0x1aa41aa82308057 0x1d8441e816b0d8a)) (q (w 0xce2ba857d0046 0x96012804d0055 0xac12480330ffd 0xcc15c87768067) (w 0xce2ba802b0492 0x502024c9bd0ee1 0x1a8c031814712e2 0x122025c02302d6))) (q (q (w 0x280c00c8023030a 0x64c398807f001e 0x18c02585ab0fda 0x17dc3c2816b0d46) (w 0x46c0158023028e 0xac12487ff0066 0x1b842ba86da8033 0x64012806f0067)) (q (w 0xaa00cc02b0492 0x3f405e404980fa 0x8c3e782690b26 0x51c01582490a72) (w 0xa12025c26b02c6 0x92400c804b048a 0x9a2025c0490056 0x2b4487404d84de)))))) (q (q (q (q (q (w 0x1a5c3968063134e 0x51c41e80230096 0x132025c04902d6 0x1b6c39887850df6) (w 0xac12485390096 0x1240b181470032 0x136198807e8097 0xac36d87310f0a)) (q (w 0x12c0248163028e 0x43421f883480af 0x20f400c822f090a 0x6540b181470056) (w 0x12c024802b0492 0x66011805706aa 0x1a3c34b804d0d51 0x51c015804b0032))) (q (q (w 0x66024816302d6 0x92400c8331003d 0x264022401f8056 0x7c00c802b0a72) (w 0x23d451e4019804a 0x11647a82d4803f 0x111444b852f0b59 0x9410681c709e2)) (q (w 0x78c14580b1103e 0x1e4c01582490032 0xc6c0698079000e 0x2644012883d0046) (w 0x8e01582490a72 0x139a012c1550031 0x127c0dc80190046 0x13c200cc02b004a)))) (q (q (q (w 0x6400740238882 0x283c27086b68033 0xbb44da870c804b 0x21f44be81a503fa) (w 0x217c133402b88b6 0x17e43af40498a1a 0x2012025c7170d6e 0x42c393404d944e)) (q (w 0x1ae0d282ec80af 0x1c5c35b80e90e51 0x1f644d2814080fb 0x1742c1800e80ff) (w 0x140038078810b 0x26607f86ca80f3 0x32055c20f0129 0x9cc335400d881a))) (q (q (w 0x2c6121800e815b 0x33c38d40bd828e 0x46e1f4889e821b 0x60a0aac383077d) (w 0xdec090416d8332 0x147c12841218846 0x6562a885188327 0x5620d5c535110d)) (q (w 0xc9423682dd08a2 0x1c720e2c7ed0f76 0x1c7c36586950a52 0x85e08589a4841b) (w 0x8be350814b0db1 0xea09fc8c3027d 0xda434a403b8b26 0x1f3c06785930e2a))))) (q (q (q (q (w 0x115445d423191f2 0x98c2848048848f 0x1f1430180468093 0x8401940478712) (w 0x90400c86ca8493 0x15dc05242598d56 0x13d443842638d36 0x15d449986a284d3)) (q (w 0x45433c40a5814a 0x2940b4868d01fe 0x29600c869504c6 0x72428284970589) (w 0xd0c27884f3098e 0x1fb40e9805d106e 0x3c351861703c6 0x4040cc87fb118a))) (q (q (w 0x29434b81d704de 0x29620b82e50032 0x4563f183111191 0x1ea20ebc53509fd) (w 0x232c14f42638a76 0x13243bb42b989be 0x1da2168c4b50c0e 0xb5623484631292)) (q (w 0xb5e3628a271159 0x16bc4e980a901c1 0x1dfa054c2010a7a 0x1d40d640e18aee) (w 0x8fc4e040758006 0x19842a284910ce6 0x137413d41ad8b2e 0x8062cb861f085e)))) (q (q (q (w 0xb6e2b382150b19 0x1324233820f02ed 0x12444e089bf05b6 0x1b541488545032e) (w 0x106429086cf0d8e 0x19542cb86710cc2 0x1b2a16dc5791002 0x270411fc019047e)) (q (w 0x1b1c36a82db07ba 0x1b5411f42db8d9e 0x1f0436f423f8d8e 0x1b4c36f82db079e) (w 0x119c108817685b7 0x15e42a389890926 0x179c1f9823f0a42 0x265c13d8655099e))) (q (q (w 0x1b3c36386d51002 0x5de29082510af2 0xf641ee85970cc2 0xb6c36986df0af2) (w 0x165c100806c8423 0x15e436982db0422 0x22ea036c6df0a42 0x16343188455070e)) (q (w 0x265c13d821508ce 0x15e436786c70daa 0x15140cb852104a2 0x148414885790a92) (w 0x80636f85790f7e 0x8e40ec81690505 0xb0c355854709ca 0x9ac2bc83e30922)))))))) (q (q (q (q (q (q (q (w 0x8441e481768423 0x165c4cb86490cc2 0x1b7c29085790402 0x103c233417780da) (w 0x28d2100c6cf0d8e 0x8042b384e304d6 0x1f042a282390476 0x112422583c50686)) (q (w 0x19c43308649080a 0x14840b485790b2e 0x2582100c0190d96 0xf0c45d85e90552) (w 0x104c02d8389010e 0x1b2c100801d019e 0x136c36786d50032 0x23bc0bb806d0a42))) (q (q (w 0x1b636f85790f9e 0x96435583d70f81 0x1122036c6df00da 0x1b7a0bbc44b13be) (w 0x15dc2b986d3016e 0x6560ca847c816f 0x91a052c0a50d1d 0x1624309862f0a4a)) (q (w 0x2182100c2e705ca 0x142c0e4421183b6 0x5d44ae86ee842b 0x5e4403417182e2) (w 0xa5c0e4423f83a2 0x20dc0ec812a848f 0x103c46242518c6e 0x115c31783f30912)))) (q (q (q (w 0x1d0437982ab0552 0xe2c3d242598ed2 0x96430e832b070a 0x6641288347069a) (w 0x741728183118e 0x13243b487410de6 0x218c3e786190fe6 0x1e243c080bb11aa)) (q (w 0x103c1c2864c84b3 0xa0e41a877284f7 0x1e1a148c26b1181 0xd2c2f34297879e) (w 0xf6c45c87b5080e 0xb0e3e787eb068a 0x12fa16dc3a70895 0x100a171c3ef10e2))) (q (q (w 0x186408288f90126 0xa9422b40938f9e 0x16042c4881b0c5e 0x1a941c9805f00c2) (w 0xdf444b88371042 0x1da43a086f30686 0x207405d875c80bf 0x74c0cc836c80c3)) (q (w 0x1b7407e826f0e16 0x18d4399878900c2 0x1b7403081470106 0x2ee13980838e66) (w 0xa9621382cb0899 0x18400c80770e41 0xba40bd85b080ef 0x1c2c02e804e82f7))))) (q (q (q (q (w 0xb2e00c8720809f 0x164c0278145019e 0x1b72027c0610f9e 0x1c2c352814b0486) (w 0x32406b42ed828e 0x131c0b640d78716 0x7944e6803b0256 0x1dec17282590806)) (q (w 0x1d4438582ed009e 0x1f3c09c8829084e 0x9d42a1403b80c2 0x1b74399804f843e) (w 0xec07c80ff0216 0x17c328403b828e 0x60c4ae84c7099a 0x6640d7877b04b2))) (q (q (w 0x109c3a887890e16 0x18446a88630fda 0x87c0858733020a 0x3fc08586dd0e66) (w 0x200c165405f81f2 0x1f3c2c9803b00be 0x42c399403b80c2 0x16f40f1866880bf)) (q (w 0x9dc39940618e16 0x1dc07f810b0dba 0x5b601d875d06ae 0x5b4385870500bd) (w 0xec3ae835700ee 0x216201dc70b03b6 0xba028c34100a2 0x14dc14b405f80ba)))) (q (q (q (w 0x122c141878680ef 0xfc0f8858d08ce 0x6411b87210e66 0x1d0437984e30ac6) (w 0x192401d870b0ed2 0x129c09c85d10b2e 0x214404a403f8f12 0x26c4113800b041e)) (q (w 0xe40ea8179031a 0xbc067880300ba 0x14e41e687211036 0x1da43a086f300ee) (w 0x15c401d802d0e16 0x164c3da83990836 0x1e24400858f0f9e 0x207401d802d00e2))) (q (q (w 0xec01687b5052e 0x21dc3bd4077903a 0x179c2dd8789007e 0x13940f482c71036) (w 0x1da43a081e30f02 0xe642cb86490e16 0xb440e87b500e2 0xfe03b81d90076)) (q (w 0xd8c3a8822d0d49 0xd0c01d870b06a2 0x13c40de81c880e3 0x6438580779192) (w 0x75423d857082db 0xd44038875100e6 0x1c2c352816d0f02 0xfc03083430076)))))) (q (q (q (q (q (w 0x1dc3c040718032 0xd0c385807106c6 0x1c600c803f00c2 0x5940af81a71345) (w 0x1e1c215803b005a 0x71c4a6407780e2 0x13c4514878900ee 0x1843a883510f02)) (q (w 0x220a03bc03f0686 0x1cc19f82a1079e 0xd0c40e803b0e16 0x1c43c380190e42) (w 0xcfa038c077007e 0x17c0afc1d508f2 0x1a941b1878109e6 0x18400c807700e2))) (q (q (w 0x1f3c2c9803f0686 0xfe40e803b0e16 0x26c202fc15f09e5 0x20c144406182f2) (w 0xa140b180ba80e3 0x1de01f875d0516 0x1c2c07e81a10e65 0x2ee0b182428107)) (q (w 0x1740e980830dba 0x201c2e58593005e 0x5e403b82391362 0x1d74385803b005a) (w 0x6439080cf007e 0xfc05d875c805b 0x684038402f8e16 0x1c2c01681d10372)))) (q (q (q (w 0x9b2016c635005e 0x53c487402f8482 0xfe08581448077 0x1c608f811d0bad) (w 0x208202cc0590059 0x98c016407791ea 0x101c204881a8107 0x4762bb86c48177)) (q (w 0x47e34a80630e29 0x12a08ec11d0d6d 0x8cc3aa404b9172 0x1aa42ba86a282bf) (w 0x1c942ba871e82db 0x15d43b6418d8032 0x15dc3bb41a78ece 0x123401641e58eae))) (q (q (w 0x1b142b986c283d3 0x386070875883e3 0x6438b85770e49 0x1c942b98722841f) (w 0x4ec2ba86c4843f 0x1dc209dc0330292 0x87a116c7770aea 0x15dc39b421f8032)) (q (w 0x2dc37042338e52 0x9661b7833c816f 0x98e3bf85730ef9 0x93a13ac51d0059) (w 0x64144828502d2 0x1dfc2ba87788507 0x13ec491802c852f 0x24a2165c38308a2))))) (q (q (q (q (w 0x15d439b42ed81fa 0x93c3ff42f18e62 0xe0c482424f8032 0xc164b7802c85fb) (w 0xc363b685730ed5 0x17a18ac0631479 0x18c0af836f084e 0x78c418801900ba)) (q (w 0xa0a18cc00f11ba 0x57c1b9831d838e 0x58c00788dd03c6 0x20c20afc831049e) (w 0x3c46e81e3063a 0x6425e81c8863b 0xc7e00788dd03c6 0x95c07e81f5016d))) (q (q (w 0x17440b188dd13b6 0xb1418c81430b4e 0x87c41880cf02d6 0x19ba05bc24f028e) (w 0x8940b981f7002e 0x8e417482e1055a 0x123440f8263005a 0x7c41868273035e)) (q (w 0x8c42585a90b1e 0x50c2d587ed064e 0xa3c44b83930632 0xc74278834304fa) (w 0xb1400788dd03c6 0x87c41880cf02d6 0x57e127814702be 0xb6405b826b0505)))) (q (q (q (w 0x23740f1819902be 0x8c18f8831001e 0x20c4127831d09de 0x8e00788dd03c6) (w 0x7d405bc3a30059 0x5e403c8221040e 0x3c423b836f112e 0x199c4e6810b03a2)) (q (w 0x6e44fa81df01c6 0x8e416c826b063a 0x5a44ce89310512 0x87c41880190046) (w 0x8e00788dd03c6 0xa22078c1190059 0x640e4415f842a 0x77e00781e3035f))) (q (q (w 0x89411c850b0509 0x3040a185a90b1e 0x125c08a811b023a 0x8c0a381df0a6e) (w 0x74c02e81d102f2 0x57c107800f03c6 0x3c0f180230032 0x454010815e822b)) (q (w 0x8c007801903c6 0xbc407e823e822b 0x90c13980330276 0xa241f88239019e) (w 0x634011800f0516 0x6bc007411b822a 0xce418589e28277 0x66c021801d06ce))))))) (q (q (q (q (q (q (w 0x71c14f8823052e 0x9240d3859b0a5e 0x5cc0b5816d02c6 0xbc40fa802d04d6) (w 0x8e4142822704e6 0x50c2d4858f044a 0x5e40a381d300ba 0x46c29b818d019e)) (q (w 0x8c24d81150bee 0x4ec0e8801908f2 0x5540ca415f801e 0x11e423a815f078a) (w 0x7d401681ef1012 0xa14113827305e2 0x16a42c782250472 0x51c0e9805d0286))) (q (q (w 0x7440c680cf02f2 0x3c09d80230a6e 0x55600c81150236 0x8e40aa893b0ab9) (w 0x50c2d4858f044a 0x7440e9817900ba 0x51c067813b0a6e 0x17dc011800f0236)) (q (w 0x3c0ed8115031a 0x290a08dc1b9022b 0x4540cc81f505da 0x46c15a81148277) (w 0x8b4436817a82ab 0x2094246804301f6 0x5b40d384470686 0x8e4403812502d6)))) (q (q (q (w 0x14d42d587ed028e 0x9bc3a2813b005a 0x290c2d385d104b6 0x63449380cf1072) (w 0x6640d2829701fa 0x46c2a181630492 0x68417885f70046 0x10e007811502aa)) (q (w 0x109c00e890901f5 0x20a440240fb8bee 0x9bc07d8043080a 0x290c2d385d104b6) (w 0x6640c680cf1072 0x9240d082f101fa 0x150c0b581a502c6 0x17dc08d8927022a))) (q (q (w 0x14d4412800f0046 0x684178813b005a 0x20e40b18249019e 0x63408d89270a86) (w 0x454011800f0bee 0x4540dc82888087 0x75a07dc00f03c6 0x13bc2a981a10032)) (q (w 0x1f8c22e81b9103e 0x8c02181e3037a 0x46e08a800f034a 0x1eec02e87010b39) (w 0x88c0fa85c9055a 0x3840d08233028e 0x13bc2428239034a 0x78c0de87e303ca))))) (q (q (q (q (w 0x207c126811d0182 0x83c00781150372 0x8601180fb0042 0x10c010811b0059) (w 0x6f42aa881e8043 0x454011800f0372 0x176417840438042 0x9ac0b185a30066)) (q (w 0x66400782850516 0xfbc41c8019022a 0x38601180210bee 0x6e42a1843f0231) (w 0x8408a80230bee 0xca010c2450086 0xbc40a38163027a 0x8e40dc81a10a86))) (q (q (w 0x10c2fb818d01c2 0x840168115001e 0x1f4c010c00f03b6 0x2282019c8030047) (w 0x22bc3be40438042 0x81401640e18042 0x10140c9822a81f7 0x6641288343089e)) (q (w 0x1324463818308a2 0x8446a88630fda 0x46610b8144822b 0x92015c56f0055) (w 0x219a08dc1470486 0x4762158a0f0ac2 0x4ca092c1e107e1 0x4ce0e988650376)))) (q (q (q (w 0x36209dc9b1023d 0x26c209ec24d084e 0x55601088010b1e 0x59a0afc187001d) (w 0xa2428a81b908ea 0x155c22081e71376 0x15bc1be837b110e 0x21ec2978019087a)) (q (w 0x28e22080a282cf 0x215c0e381b1125d 0x28e21380a3037e 0x109c0d482730091) (w 0xde22080368093 0x642b783911225 0xa240e0809a82db 0x554106409b84f2))) (q (q (w 0xa240dc81d102f2 0x7404d800f03b6 0x4f42208439112e 0x117428a409b8032) (w 0x26c1c0852f0cca 0x59c11c84270032 0x104201bc0370146 0x82a04dc03b00c6)) (q (w 0x55600c82730a86 0x239400788a101c5 0x1104122828904f2 0x8400c813d1352) (w 0x82402e811882cf 0x5542b087cf0b26 0x4f422080191352 0xde0108167006e)))))) (q (q (q (q (q (w 0x1e1208cc0210f9d 0x4f6010877900b6 0x213a0aac0210f8d 0x11043ff41678042) (w 0x82201bc03702f7 0x1104299816d00f2 0x1c4203cc037084e 0xfe112813b007e)) (q (w 0x5e424082a1061d 0x163c213856f007e 0x1f3c2c988011012 0x261c45d413b8042) (w 0x4ec06787250712 0x117c0bd823911fa 0x1e4016889708a2 0x4ee01080370032))) (q (q (w 0x5b6067811f1355 0x5e423f80850089 0x742b78239007e 0x5b42c988010b1e) (w 0x225c446813b0612 0xdc3e787f30882 0x8421383430032 0x250402d8956807f)) (q (w 0x76427284850592 0xc2409e803f0516 0x15bc2cb86490276 0x7401b8343084e) (w 0xb42208897111a 0x35201fc02100f2 0x1f3c2c982310562 0x1c6430940798042)))) (q (q (q (w 0x51406b80cf0dca 0x22f42ea40858216 0x1c4439586e7019e 0xc9c15182ab010a) (w 0x200440480630652 0x1f3c30c87f30b26 0x78c09940858042 0x174368800f0166)) (q (w 0x24b42ea814b0d6a 0x1c9c02b80cf0faa 0x10e41a180850e2a 0xfc1c083930882) (w 0x643e78593084e 0x174104403f8042 0x42c06785d5010b 0x6401f86970d2a))) (q (q (w 0xb201fc0210882 0x10f402d80b3822a 0x1a82099c0210882 0x24cc35181330422) (w 0xfc220805d001e 0x4ee35484270d32 0x41430983c9077d 0xa8c15583fb02f7)) (q (w 0x4ec19483270baa 0x20043e788090fe6 0x1a7401b86a70686 0x33c34884270d32) (w 0x24d209dc0210d2a 0x843f741878042 0x215c0d4820a831b 0xf243094193807e))))) (q (q (q (q (w 0x1d8c3ba86ed032b 0x4141df819312d2 0x20242c9814507f6 0x61c16e88010f9e) (w 0x18c0c682ab0546 0x841a180370276 0xd0c09d8063114a 0x25a4016418d8042)) (q (w 0xeec16e82010327 0x1fcc19483270546 0x1c6438987250f9e 0x33c066810d0dca) (w 0x18c0c3818d0192 0x43601083430276 0x5143b2862302f5 0xa8c15582e705be))) (q (q (w 0xc9c0b6883702e2 0x164c3f988630652 0x20043e788d51012 0xd0c213810d01c2) (w 0x8409d8063006e 0xfc220893281c3 0x6401fc0e1003a 0x1b603686da81c3)) (q (w 0x18bc2c4848901ad 0x4ac0cc818308b2 0xa540ba806500ce 0x229c184410d8042) (w 0x109c193804505ba 0x3841be801d0686 0x774086413b8042 0x18642c988011012)))) (q (q (q (w 0x1f3c3f9813b001e 0x84070837d003a 0x1ddc08a8770821b 0x110421e83430142) (w 0x84070837d003a 0x5164ab8778822b 0x43618484c70219 0x12141648115028a)) (q (w 0xdf401b84270ade 0x4320bac4f501c2 0x11c2086c4f5084e 0x5541548879060e) (w 0x1143bc876f1002 0x741a18115021a 0x840ba80e106fa 0x43625282c8808b))) (q (q (w 0xdc213856f008a 0x116070837d06f6 0x70c0ac812b128d 0xd0c2138309037a) (w 0x566070837d003a 0x5d60a288b70edd 0x5ee01082e505a1 0x5140ba830702a9)) (q (w 0xdc1a1813b02f6 0x2354431880110f2 0x1f3c3f98159027a 0x3841be801d005a) (w 0x66408681458042 0xdf401b84270ade 0x4320bac0e106f6 0xdec01b84270ade))))))))) (q (q (q (q (q (q (q (q (w 0x255a086c0e106fa 0x76427181550956 0x43409d81450256 0x1fcc0ac813d02ea) (w 0xb42cb87cf0c92 0x7401b8343008a 0x11601080e106fa 0x841c485211175)) (q (w 0x1af411c80d8821b 0x6438e85f911f6 0x43401683a303de 0x15bc3be877f10f6) (w 0x1140708037084e 0x36601088010b1e 0x1dd43bb810d0059 0x28447e82c9022a))) (q (q (w 0xdc1a184270ade 0x114070837d003a 0x23d4010815901b2 0x41406b40458042) (w 0x35e11c80d28143 0x220c00583d30c25 0x8415082b7064a 0x2c25284808017)) (q (w 0x3c06b89b102f2 0x164c3f986190142 0x1bbc3b2858f1012 0x1c7440087cf0efa) (w 0xe4c1bd856f0266 0x3841be801d10f6 0x11742138343006e 0x6401080450146)))) (q (q (q (w 0x284266896c8017 0xa8c15584b1064e 0x164c3f9861910c6 0x235403b82e51012) (w 0x1d9c3bc88010f9e 0x1144005873f0de2 0x74022887b0726 0x28c1a180e106fa)) (q (w 0x194265400b8042 0xaac41b80a10962 0x1fcc30c88630546 0x235403b88090b26) (w 0x1dfc48488010f9e 0x1db437b87450f0a 0xe4c22880a30016 0xdf400e804510f6))) (q (q (w 0x2e010834301c2 0xde37687630c25 0xb2022c5350059 0x145c01640778a26) (w 0x35e22d802c8147 0x10d206cc7db0059 0x842a240e18042 0x4ae0108568822b)) (q (w 0xb2099c53b0059 0x13d422f413b8406 0x51627a8880827b 0xb20aac0211171) (w 0x843e8415991e2 0x5ee010888282eb 0x165a0c1c9530059 0x8445a418d8042))))) (q (q (q (q (w 0x696010856c8337 0x4e20d3c0211001 0x8446a41398042 0x6be010864c8353) (w 0x23e20d8c51b0059 0x8400941bf8042 0x71e4aa802c8027 0x2420ebc21d0059)) (q (w 0x7ec01640918042 0x7761cf802c83b3 0x1ef20efc0210f69 0x8434941e58042) (w 0x7ee2c2802c83e3 0xb2101c0210b8d 0x8425642058c16 0x8264e9802c840f))) (q (q (w 0x170a107c39b0059 0x8418142118042 0x8760108564842b 0x1e9a10fc02106d9) (w 0x8411a42218042 0x82e27a820a845b 0x267a119c02105a5 0x27fc01642358042)) (q (w 0x91601088d0847f 0xb2124c021122d 0x8416040a7814e 0xd4016424f805a) (w 0x94627a883e806b 0x1f1212bc0210689 0xc401642638042 0x3a601080e88063)))) (q (q (q (w 0x16a13ec02111d9 0x84006405b8042 0xa0e01085d4801b 0x7fa14ac02111c5) (w 0x8402041ff8042 0x8ae115802c8083 0x7a040c0810059 0x13dc016401f8042)) (q (w 0x1ae035802c852f 0x14b2118c0210461 0x8403e42ad8042 0x6ae0d5802c80fb) (w 0xb2023c021008d 0x13d416a42b58572 0xb0601082c28573 0x802161c4f505c5))) (q (q (w 0x840d642018042 0x2a6054802c835b 0x24a13dc02104f5 0x8402540938042) (w 0xae015802c8043 0x113a016c0490059 0x46201fc449007e 0x96a024c417075e)) (q (w 0x40420b826f040e 0x1ca413f87268097 0x3a438b41018e62 0x96e0a686d8840f) (w 0x26a20b4c1691351 0x23bc043426f87de 0xb261e282c58232 0xf1438b814d04a5)))))) (q (q (q (q (q (w 0xb2413787250d96 0x9be20b85d684a7 0x30c1378271127d 0x19c436586e50e32) (w 0x6343308115032e 0x94c39187c1130a 0x23bc04383c50e4a 0x1ba08ac3c50232)) (q (w 0x4541e287c10472 0xfbc4d482c480df 0x1c941e2806f0e46 0x93c4dd871080df) (w 0x22cc227856f00de 0x51c0a5869506ee 0x1c5a08ac6cb0e4a 0x1b2c08a8197829a))) (q (q (w 0x14c00589e4822b 0x52c35887170d2a 0x1b2c08a8149029a 0x4560cb86ca80a7) (w 0xaa439184870389 0x1c7411f871b0356 0x3fc02481a904c6 0xe841d687150e3e)) (q (w 0xdec43d837106fa 0x101439283430f22 0x93a0cbc14b0d2a 0x26ec388856f04c6) (w 0x3fc2028725089a 0x52c34a8053032e 0x65e3658147022a 0x52c34a80d30df1)))) (q (q (q (w 0x2320d5c1150d96 0x39407380eb03ce 0x65c46c83170356 0x5240a586b10d2a) (w 0x1b2c0a38053022a 0x2360a3824280a7 0x396007805380a6 0x257a073c1ef0145)) (q (w 0x2742075c6f904f2 0x26a40b3411582c2 0x3944d4824882c3 0x10e4d48042832f) (w 0x7a4150807510b1 0x23bc02e86f90782 0x39408c82c502ce 0x3e413b84d680eb))) (q (q (w 0x1d407281bf0df2 0x23dc4d481970e22 0x3940b04075884e 0x3ac0cbc69500c6) (w 0x71603a81ab8e2a 0x7c38d81c71355 0x108418a80be83cf 0x1bc075803f0d2a)) (q (w 0x224c0f8423f8e3e 0x19dc01f41f18e3e 0x7c438a801d04a7 0x8e4243864900f6) (w 0x1c7c0c6866113ce 0x1ec075869480f7 0x1bc11f8723130a 0x1c6c38f80af0fe6))))) (q (q (q (q (w 0x58203dc72502c6 0x3940f58161823e 0x8fe435871083e3 0xc6c03189ab046a) (w 0x10c12c426f81ca 0x1fcc072826f0e2a 0xb7439e40438232 0x46430c873c84df)) (q (w 0x8d411f871c84e3 0x39438a811f05ca 0x1741e58218847f 0x8fc18d82590cf6) (w 0x9bc021827105f6 0x1c6408c86190df2 0x4f421580e50e26 0xaec358869509b6))) (q (q (w 0x7c420284a30876 0x1ec075806f02ba 0x1c8c0ca83fc8087 0x2841c48091019a) (w 0x164c477861904d2 0xaec3f881190ade 0x47c20284a302ce 0x10c3f4803f0e2a)) (q (w 0x1c6438d807b01d6 0x10e03780e50dca 0x18c439184550219 0x16c1d2815d0586) (w 0x15bc00587251352 0x10c23587130dca 0x1a541b48109121e 0x39408c859301d6)))) (q (q (q (w 0x1ec0d989a880f7 0x3ac34a811f121e 0x4642c9871501ca 0x140c109800080f7) (w 0x1224317845509fa 0x23c084801507f6 0x2e411a8837064e 0x1a5408f890f06d2)) (q (w 0x1c5407287130dca 0x195408c87f30b26 0x1c5434a8355034e 0x11ac03d871f01d6) (w 0x20d403a40018086 0x10c037844902ba 0x41b584a3084e 0x57400d8074802b))) (q (q (w 0x10c037844d0952 0x60008015084e 0x58c45f837504a5 0x6e0758015884e) (w 0x6c021c11f0469 0x6e075871101ca 0x3ac08f80e500f1 0x5dc4d9825280df)) (q (w 0x109c075807502ba 0x6e037801b00eb 0xd0c3e1831103cd 0x1a540d9844b0e3e) (w 0x1d408f871507ce 0x23640d487ed07de 0x1be075803f0002 0x5b438d82a103b1))))))) (q (q (q (q (q (q (w 0x136c1aa801f0172 0x7e08f87150d2a 0x13c413b81c1025d 0x206a03cc00b0036) (w 0x1c744d5827b069e 0x7c38f807909a6 0x3e4084858100de 0x8c404780cd0fda)) (q (w 0x47c39281670352 0x236403a82f90e2a 0x1c6401f83ef07da 0x1a5407287130dca) (w 0x56200fc00101d6 0x1e6c0d7845d0706 0xf242f3406f8e3a 0x2024084858b0502))) (q (q (w 0x8c41a4808f019a 0x61c1548167034e 0xc406b85f280f3 0x1bc03c871b0932) (w 0x1c4c37287190e46 0xaec202869501ca 0x47c38a856f112e 0x12740e184ec80df)) (q (w 0x6cc3f4889700de 0x1084000801b01d6 0x7e00f84a307da 0x64a037c5ef0035) (w 0x26ac193807985ba 0x6a40c387ed0e36 0x1d438a811f06aa 0x1a5400f871f00de)))) (q (q (q (w 0x71400fc00101d6 0x1ee0fe85f280df 0x23e07289c902c1 0x28f419380790e35) (w 0x16ac04d87ed0e3a 0x2fc487806306aa 0x23c01f83e51352 0x1a54072871f00de)) (q (w 0x7c358800101d6 0x109c08f816680df 0x22a03cc0e50fee 0x26a403c84a306f2) (w 0x714037801f01d6 0x5740cb401f803e 0x3ac03a8715003e 0x7c0ae81aa80df))) (q (q (w 0x40378045104a 0x1be1e7826c803f 0x34203ac51f01cd 0x24841fe40798712) (w 0x23e3dc82628117 0x512048c19f0231 0xbfa04dc29b0936 0xf140bd40b9882e)) (q (w 0x34610b81be817f 0x86a073c1db0515 0x163c11c806103b6 0x1ffc00c8717034e) (w 0x3ae067824880c3 0x1ca40a380190e2e 0x242030c061046e 0x436149828f019e))))) (q (q (q (q (w 0x43608680190e25 0xaa041c15f0105 0x35c1028209006a 0x1c035402b8266) (w 0x7a421380310056 0x20c06b81330c66 0x3cc0c1402b8032 0x1a0c14f896b0452)) (q (w 0x812018c0d70266 0x8241c8803100f6 0xacc16682f5000e 0x1a0c1078133053e) (w 0xd2018c02b01ae 0xc405b82970032 0x7ea01ac0d70266 0x1294014800905e6))) (q (q (w 0x2606b813308fe 0x83c00480d70df9 0xd4018829b0056 0x264c0e988cc8013) (w 0x4ec17a833503d6 0xad41078009000e 0x2dc14d802b0d06 0x35c09980310362)) (q (w 0x45c1844009806a 0xacc177829e8063 0x60c2a881fa806b 0x35c09988d300ee) (w 0x154c46b406b8056 0x9d40028029004e 0x234c15b81fb005a 0x35c099844703ae)))) (q (q (q (w 0x60a013c06b0056 0xc1414c802711a6 0x35c0188035102a 0x111a013c1c70056) (w 0x6c440a8427065a 0x71c013829d03ba 0x6f401580d70266 0x2a40c440098012)) (q (w 0x640c44027836a 0x1e00180070346 0xae05481850369 0x75c2f9855305ed) (w 0x26b4004802b0266 0x564102826104be 0xac09982090722 0xa12016c009000e))) (q (q (w 0xc609988e90aa6 0xd621d81290849 0xd401f81690121 0x832035c383013e) (w 0xfc098816902ea 0x9d40f7809d006a 0xb3c11c808900d6 0x126c23e855d0542)) (q (w 0x74018829907d6 0x6ec4328533065e 0x9c0e581cd037a 0xac0168005014e) (w 0x16400381e90016 0x1e09981d70012 0x6942e688c11361 0x154c47440278036)))))) (q (q (q (q (q (w 0x4cc43a87ff0a66 0xae115843b084e 0x205c135812b0099 0x46409c80270c32) (w 0x3ec0158331080a 0x143d18179000e 0x4cc0d883910496 0x8ac28f843b084e)) (q (w 0x90c01540278012 0x1409d87a30312 0x9c13a843b084e 0xc2002c1330362) (w 0x99c00381b712d6 0x1e13984270266 0x25ac3d184a30225 0x23a42a982868057))) (q (q (w 0x8ac21d84270266 0x11f401480d8805b 0xb443a849b01ea 0x9cc21381330056) (w 0x8ac13a8205000e 0x4cc0d8802702b2 0x502002c019000a 0x6fa003c0650212)) (q (w 0x2aa013c6b70182 0xac411389b10072 0x4343e485cd1006 0x41400882a68053) (w 0x6fc04883cd0072 0x4341c482c502ce 0xb61e880e08057 0x2ea018c1650249)))) (q (q (q (w 0x164c1a58007018e 0x43408c81df02aa 0xfe0868680806b 0x1eb202cc13d03f1) (w 0xac4401805d01f2 0x1de2b7809a80d7 0x112203dc9b302ed 0x1ec041c44d0cea)) (q (w 0x113c01f80be80f7 0x226202840f0826 0x240bd82c705d5 0x1254191885d08b2) (w 0x2244208401118a 0x51c032858b0c62 0x1543ea828311fe 0x33c3b386f10e62))) (q (q (w 0x46430c81a50f92 0x15608681a90f76 0x5fa032c15d00f5 0x105c30c82a30556) (w 0x1e1438f811902f6 0x1d9c378801d0032 0x130203dc9710db6 0x4342c4408983b6)) (q (w 0x276086858a8137 0x160204fc10d1035 0x43424440a7821a 0x2ae086819c8153) (w 0x85205bc10d018d 0x43404a40bf821a 0xf6086803c812b 0x32060c10d0315))))) (q (q (q (q (w 0x434034400d821a 0x31e08682c080d3 0x6b206bc10d0401 0x43405d40d9821a) (w 0x66c03a81748177 0x360a6800c80eb 0x2412055c0ab12b9 0xab40ba811909f2)) (q (w 0x25a070c241018a 0xe400882bd0602 0x1f84401802d02aa 0x164c0c6861f02a2) (w 0x46447780c5077e 0xfc20983fc805b 0x25e2028262807f 0x2ea079c42710b1))) (q (q (w 0xc9c00882bf014e 0x1c08283f9064a 0x27c1ec815481eb 0xd41ec809e81f7) (w 0x4642c98007016e 0x27e0a38812806b 0x5e44fd810b07bd 0x8e413c81b903a2)) (q (w 0x51c13589310516 0x3c0ed801900a6 0x8cc148817480a7 0x257c00740b783ea) (w 0x1b603686e0821b 0x44e3ad814d0db5 0x96c2b081530d41 0x200c07c804e822f)))) (q (q (q (w 0x1dfc0c7862b0f92 0x84436c815b022e 0x49600c871d019e 0x2fa094c2490e5d) (w 0x164c1018817015e 0x1b6432780ff0b4e 0x1142ad85ef0a3e 0xf3c1e6877d049a)) (q (w 0x1dfc4fb83c5078e 0x33c08b8765024a 0x45c09480190e3a 0x11600c871d019e) (w 0x3fc3be85ef0db1 0x27dc110813f079e 0x6438e80cf022e 0x2132057c0450712))) (q (q (w 0xe24057872f13ee 0x1c740678117008a 0x2be48680458032 0x173402e8701044d) (w 0xa5205fc1a502ce 0x2bc3b286ef005a 0x1c7402286bd018a 0x4140df402d8032)) (q (w 0x2be0fa8226808b 0x3a08bca1b0d6d 0x49607c805d0f5a 0x26a4094c1bf02ce) (w 0x10451c812b8032 0x3a08bc1170d6e 0x47408b412f846e 0x47435b41178d6e)))))))) (q (q (q (q (q (q (w 0x4c61e88116823b 0x81a012c0bd0049 0x4c408b87290032 0x9c09282b0822f) (w 0x9e38b81190b26 0x9409881170032 0x643ea88f6822f 0x4c608c859311e6)) (q (w 0x4ce12480191351 0x2443738613007d 0x23bc1c480e90142 0x164c45680390c32) (w 0x6c0b380670232 0x109c456854f00ae 0x194c15c81190b26 0x164c4d482d70272))) (q (q (w 0xf2c1ea81170232 0x644d481290032 0x6fc09286b28037 0x6c35887d502ce) (w 0x644d481190b26 0xfe155808a8037 0x1bd418783890142 0xf5c1e580dd0ea6)) (q (w 0x9ac02388f28117 0x265c1c488410a42 0x109c04586c30d8a 0x2c0a3844f080a) (w 0x18644778593078a 0x4e432982b90232 0x1a5a023c01b022e 0x88c045c6cd0ac2)))) (q (q (q (w 0x6942e6801901ca 0x19b407c826281d3 0x64072817503de 0x10140a4814f01d2) (w 0x45c0058147089e 0x6c06f80dd078a 0x128c03b805881d3 0x1aac35986bd05ba)) (q (w 0x209c420805b07fa 0x3a436286b50712 0x109c08c8619008e 0x6c0a3844f080a) (w 0x6e1e281170016 0x4642c9806b001d 0x11e098801911ee 0x1cba02cc057037d))) (q (q (w 0x16e39b87310166 0x1ae1e2843b0492 0x1ac227816301a1 0x2c1e287b30012) (w 0x141c060873080d7 0x184c04e8179064a 0x19c15486970052 0x424007805d00c6)) (q (w 0x1b9c395872d0e22 0x6fc02281670fe6 0x1ac08c81a50492 0x1ac213805880d7) (w 0xf2c1ea80c30032 0x11e02381170036 0xb2a02cc0c30251 0x164023406b83de))))) (q (q (q (q (w 0x11c09986b2808f 0xfc04840478256 0x186405180a10706 0x14cc0f7859311de) (w 0x23dc21081750232 0x1bd40a480190dbe 0x109c2b7876b0ea6 0x51c22784050036)) (q (w 0x3741e281170016 0x11c1e583d701be 0x1d9447f885c807f 0x231c08583591082) (w 0x134228805b00aa 0x109c00480050f66 0x18fc005844f080a 0x164c47780a10272))) (q (q (w 0x11b2002c1190c32 0x1ac309803708ca 0xd6442088ff076a 0x113c20280050216) (w 0x164c0b983c50016 0x69c43c81190c32 0x154c4a7400583e6 0x25dc34c80a312ca)) (q (w 0x21040028383003a 0x4640f786190116 0x53c00c80e502ea 0x1014213856f0292) (w 0xf140058147089e 0xf2c1ea80df01ba 0xfc00d8117008e 0x5d40f780ac800b)))) (q (q (q (w 0x39406f80dd028e 0x1602380050032 0x210442e83b711fd 0x128a01bc10b06b2) (w 0x93c01b86ab0576 0x113c202801b0ade 0xf140058047028e 0x1ad436286ad0d72)) (q (w 0x46430c8593084e 0x1aca00dc117000a 0x16002801b025e 0x46447780c3010e) (w 0x46417e80748037 0x90406280378ade 0x14116875f0e2e 0xda01fc0190036))) (q (q (w 0x1416240478482 0x1c5413e871a809b 0x11c0724055884e 0xec2b086a680b3) (w 0x6408c85931306 0xfc21387530186 0x7c04c81be8077 0x1401d801b008e)) (q (w 0x16401f80191352 0x6c01d80191352 0x3643e0403b800a 0x1b1400285e2807f) (w 0x92422b80aa808f 0x4e431f809304fa 0x1fcc4ad8593000e 0x166172811911de)))))) (q (q (q (w 0x13600c89a90099 0xfdc02781630041 0x8ec25c86ab012a 0x3e407f81090022) (w 0x5ec01b86b311de 0x92408c81bf02ce 0xec35886c3000a 0x8600c89a9009a)) (q (w 0x1401b82390ffd 0xec02686b10d86 0x644d48021028e 0x1e42ed80ba8043) (w 0x77c47780f7057a 0x1f201bc11902aa 0x9e00c822d004e 0x2a4397862f00b1))) (w 0xaac12481bf0252 0x5c40d388090782 0x1dc1390c7e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013409982253522998),(2,14966521945),(3,157235464634379),(4,129208120254578),(5,15101321425),(6,450413293010698269),(7,174),(9,114860719424487788795879453),(10,9187491972435183640720),(12,183),(13,122605747986457),(14,131956496654414),(15,123707273224246),(16,16644825240),(17,287),(18,15033630753),(19,123155503120409),(20,1072090530547068366416802660358),(21,34760380886603672611717142),(22,15704342625),(23,4464621029226359218201),(24,136900942962833),(25,3691249690),(26,20106601917391464455243027384373608471),(27,34760380900124920478548000),(29,8633589685237403877398),(30,1837523630058840140),(31,170161290386949752972738570264342558072866),(32,68725986779168),(33,7600878292669313761312),(34,2147663891),(35,1004386286297153560),(36,563008782595235866),(37,114860719424487788259008541),(38,14966521971),(40,8634076139426088837262),(41,103911567138849),(42,69521536667077125211602966),(43,113262180548635),(47,596754201993319784273983955086),(48,15033819232),(50,1013431975841865881),(52,23575307942155871548686342),(53,136895842115635),(54,1117024659453141020),(55,544997684231807032),(56,114852565094406978030247963),(61,8855450587902759534680),(63,1288131758478589966),(64,1121528813870391410),(65,8302034751047723122845),(66,1310735),(68,129208052793519),(70,11745337377),(71,85769625280538),(72,5503500310),(75,14832001050),(77,1823976541990764550),(78,1841990940500246534),(79,12617900065),(82,5756032738070379487248),(83,1751918947952836614),(87,11437499272096353927190),(88,1310877),(90,190223229730842),(91,5903476049983488344086),(92,1558314198264684570),(93,1747451637511462984),(94,1286177),(95,788160174715306006),(99,15052993577441346977817),(105,123707407589521),(106,102266795638811),(107,170160293181962032263581980713076035567622),(109,68725986951200),(112,544998782736457753),(113,11745362062),(114,12214255649),(115,12349464736),(117,3959873568),(118,12987016787981905428497),(119,1035951069798907937),(120,16711925874),(121,8634089650224970711178),(122,454664764135704246773122379615954704531483),(123,188024206590022),(125,960678044181284150342656262176),(128,72543814246066556087255072),(134,12617752721),(135,8634076139976448901318),(136,123709823770769),(137,1080987066341130273),(138,1013431976445845649),(140,428),(141,123157047607329),(142,123155503128600),(143,927841588460568591),(144,9187491980680044454033),(145,1540294301392166934),(147,16175079581),(148,12549619734),(150,8486502192334641946826),(151,187),(156,416),(171,123155772473377),(179,2147663886),(186,30790016974870),(189,5906153527),(192,1324114368224616454),(198,413),(210,432),(211,420),(223,2147696662),(228,1035927981665935530),(231,792729753094307879),(239,53332220182560),(242,517972787932479526),(244,15503966322),(255,8486150840636548497424),(261,846779546498056307),(267,12483526683),(270,53331481591834),(271,32989308600346),(273,11437499272096421175318),(278,794649),(279,1053928084376207393),(280,927841588460388378),(282,3959685134),(283,1532079),(289,11745362077),(290,126035128903324304725999698),(291,9150670554526186340527),(292,3959685142),(295,1107954235460771869),(296,1117005965138223182),(298,15772024847),(299,1585320400450592800),(302,104580717400733506196652058),(305,7718273050),(306,8191349778607792300230),(308,9187586566721338155123),(318,56630755057686),(319,508960090113040416),(321,1745010702),(326,101166882226237),(330,5906153494),(338,8302030243050049241230),(348,24831221861),(354,7718240278),(356,14563565590),(365,8892344075503913009312),(391,188024206442518),(393,126456052449450),(569,891425031574052344718489354278),(593,123709890822301),(604,188022394601527),(628,8486322025257252274310),(643,1085463728604979342),(648,190223901155357),(657,1558308694733742091),(678,136905372786848),(679,1288131758478589974),(688,1286289),(701,12987052816778052313120),(711,3449143),(713,3514655),(714,3547451),(742,3547447),(744,3416379),(780,3514715),(799,3416427),(801,19193372697),(809,3416435),(819,16174940320),(828,1558314197728223261),(885,1117015865373171770),(976,123157785346075),(981,203417369329699),(996,3547423),(1002,157234122645536),(1010,103914385932346),(1012,1085491219751624864),(1013,3514721),(1017,3514703),(1025,157233854021658),(1028,3449175),(1035,3416445),(1039,132503769120943),(1044,3416411),(1050,16711999710),(1057,79173159346191),(1058,1085481871218172070),(1060,13208413754460270542886),(1074,12685009038),(1084,3449191),(1098,12987016787981905813536),(1123,13356005721448725102671),(1143,3514711),(1156,128651182596171),(1159,1288072926284922897),(1164,11745337497),(1173,96768767614991),(1228,104580717400719213216890962),(1236,12215058455),(1239,102266795671575),(1243,103365838373009),(1250,12987070839973862440977),(1258,1396207697397170198),(1277,837755299107913761),(1288,136351925075995),(1308,837753100084912186),(1311,85770228736025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404506 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x114403589d50905 0xec00e404f8ade 0x26a400280090102 0x84013801b0032) (w 0x4a4124872c8077 0x49c36840598552 0x1f2402c801d0c86 0x26a402a81a502f6)) (q (w 0x109c00c803b000a 0xb43ac4027804e 0x960128026805b 0x3c01dc0190111) (w 0x1ec46386d880ab 0x16600e8149147e 0x1a8435488c70d45 0x13c0a780590ac2))) (q (q (w 0x20241e083bf0542 0x6940d3863f0b9a 0x242a6801d0272 0x3940628147000a) (w 0x9400d8019004e 0x9f436b401b8042 0x199c00e81ff0ac2 0x2c00d8149029e)) (q (w 0x51c07280c5004a 0x6e0028019004e 0x47400d80470d6d 0x153435f40258036) (w 0x1aac0278163118e 0x18fc2e686790972 0x1af415088ef0c32 0x5ec08c8139034a)))) (q (q (q (w 0x9f435d804d0012 0x1ad400c86b11352 0x6c01284270d8a 0x16e2002c0050042) (w 0x2ba004c1810136 0x2ec076401b819e 0x272010c0a700d2 0x87401e80c9019a)) (q (w 0x77a012c0370056 0x1f5439b402786ba 0x144436540378e4a 0x25c227403d803e) (w 0x3dc04883c5026a 0xe2408c88ef028e 0x4d4164844e808f 0xe241fe80b5080a))) (q (q (w 0x18640a387551212 0xaac06b404d8232 0xafc08c88ef0246 0x194c1c487ab058a) (w 0x9a4128404f8272 0x743a684a3048a 0x98c1fe8105009e 0xf1422784051332)) (q (w 0x15bc1c48047058a 0xae408c8619028e 0x109c02681390ca6 0x1c405c400b8016) (w 0x942918234803b 0x186438b871101aa 0x4e432987ab0232 0xac3d040258712))))) (q (q (q (q (w 0x1eac01280cf1006 0x4e42c986530572 0x12012c3890232 0x24640ab402b9232) (w 0x8c03f4047800a 0x8e01581db04aa 0x33c0ed82550505 0x8dc10b802301ca)) (q (w 0x82a011c0190056 0x92026c2730342 0x10a418d846b0032 0x13600c804c809f) (w 0x14c04f404f809e 0x972027c061009e 0x33c00540539006 0x13410b825d00a6))) (q (q (w 0xac08c85930c32 0x64011804f084e 0x23c38b4023801e 0x85c00c81bf019e) (w 0x13e002800f1232 0x26dc029c1b90625 0x640a3804703c2 0x1340274047801e)) (q (w 0x11e0078023008e 0xf406789190a9d 0x4642c98619006e 0x3c02380050032) (w 0x8c01d800a800b 0x1407280cf008e 0x3c026800f0032 0x1c4400686ca800b)))) (q (q (q (w 0x2e38c86e50e2e 0x1b2a006c0410e49 0x85c4018711049e 0x164c01b80050ade) (w 0x3a002c0190232 0x4bc00280238056 0xae0428282800b 0x3940678147042e)) (q (w 0x4bc01180050032 0x1c442bd8034800b 0x1fac12b872b0e6a 0x43a011c7290232) (w 0x50a01ac00504ca 0x85c13140378196 0xd4407a88948083 0xde0338036808f))) (q (q (w 0x92434b82c90229 0x200c2a78057121e 0x1408c8593019e 0x6440b78008809b) (w 0x165400987248013 0x4640d286710c32 0x6400086cb031a 0x600c804d0e22)) (q (w 0x4e3a6804b0da1 0x6002800103d1 0x1a5c06380310d65 0x114487800f013a) (w 0x164c00386e70e56 0x1c9c01b80cf0232 0x164c00080eb0e52 0x2ec07d404d8232)))))) (q (q (q (q (q (w 0x1c0118045014e 0x1c9c2bd8257006e 0x1cac37387350e52 0x187c2c9804d01d6) (w 0x400c818d0232 0x9e4086811e800f 0x64388800b046a 0x89a000c001000e)) (q (w 0x7d411181030012 0x4407086b3000f 0x194041830f078a 0x163c08c88ef02c6) (w 0x284410b8039034e 0xf3c1624009800a 0x284400481bf0f42 0x42358167037e))) (q (q (w 0x58c0904009819e 0x22005c005002a 0x1c92004c005106a 0x46430c8025007a) (w 0x418d846b0032 0x3540df40018012 0x1400081e88013 0x20a42e880128003)) (q (w 0x1bac1624013902e 0x8e0a380e6802b 0x7d40ba80258472 0xf600c80e5019e) (w 0x163c00a80250445 0x6407280cf034e 0x46a00ac00f0002 0x54012c023049a)))) (q (q (q (w 0x2da00ac00f0002 0x39406781470216 0x1b2026c0190002 0xf140418737003a) (w 0x18640268735058a 0x51c0c681190ce2 0x400c80e5019e 0xa9200ec005002a)) (q (w 0x13e039811106e2 0x52c35980650d99 0x15e0028697029e 0x2dc00c800b042d) (w 0x540278057003a 0x3940678147001e 0xfa00ec0010032 0x1cd437587370a42))) (q (q (w 0x1b9c39387310e52 0x4072803d0e56 0x20d4007801d0032 0x9e4368403d800a) (w 0xf1422683430652 0x1c1438017052a 0x3f408382390036 0x5d43f9858f026e)) (q (w 0x51c08c81a7016e 0x6407281f5019e 0x400e803d000a 0x90c366400788d6) (w 0x10200bc1470296 0xf142248115080a 0x1c00b8697058a 0x33c0a3803d001e))))) (q (q (q (q (w 0x14000801901ca 0x6e05e89fa800f 0x5c16d837d0d2d 0x54026800f03c6) (w 0x140008147000e 0xa32000c00503d2 0x3403040078472 0x360758019001e)) (q (w 0x5607789190dad 0x1bc012808d0dbd 0x760a680230472 0x740a382430225) (w 0x34030814d002a 0x2122006c001001e 0x32c0be81670022 0x1c5a008c1a710f2))) (q (q (w 0xf7401340158066 0x87c0038224803b 0x74c0ea819902f2 0x2fa003c1a70b1e) (w 0x352011c1f5019e 0xee40ef40258032 0x17c0bc834303ca 0x50402e811f03aa)) (q (w 0x4642c98025037e 0x400c80230e36 0x1400681e3005a 0x8e4432881e8047) (w 0x22012c179044a 0x3f436589191352 0x3c412340098032 0x4002801903c6)))) (q (q (q (w 0x141a011c00d0046 0x59c2c7805d004a 0x38a012c0cf034e 0x5044d4805d02ca) (w 0x6fc00c81190b26 0x3401180250012 0x24ac1134009801e 0x8e0d3858f02ce)) (q (w 0x3c000803b0011 0x52012c7a10013 0x2601280090032 0x640f180530511) (w 0x3400781470002 0x644d740098012 0x9fa00ac009001b 0x1b9c3958727008e))) (q (q (w 0x1fcc2c9818d0c3e 0x82012c7310232 0x3c439a8011003a 0x9401c831b008a) (w 0x187c00a81bf02ce 0x1b9c3958731031a 0x6438880010e5a 0x7600280090e52)) (q (w 0x1bac01482af02f5 0x78c07881d502f2 0x6940b3805d001e 0x2438880010e5a) (w 0x1400a801d0032 0x7600487290036 0x1a401880110e69 0x1b9c39b89c50d2e))))))) (q (q (q (q (q (w 0x11430f87290e5a 0x59c0df80390636 0x1c440008731031a 0x4600a80190012) (w 0x1ca4008822d0d65 0x402008c00f0012 0x6fc0088727008e 0x1ca4373872b002a)) (q (w 0x164c0c6861f0e62 0x6c00481190fe6 0x1f92008c0090e52 0x17c2a7834301b6) (w 0x207c08c85930e52 0x7540bc82250472 0x163c0b3805d03c6 0x640048711034e))) (q (q (w 0x860028011002a 0x11cc0358a390971 0x1acc120823d0e6a 0x1a5c04d81650c7a) (w 0x84393890f006e 0x5e411282390516 0x78c01181d503ee 0x1ca4388872d0dce)) (q (w 0x164c00884db003a 0x21e42c7811911de 0x59c01c805d034e 0x640048015037e) (w 0x1ca400d800f0002 0x402a40098012 0xdf40f682da8023 0x5c34b4015800a)))) (q (q (q (w 0x17c0e681c8802f 0x400c81e3108a 0x3c002800906de 0x1acc01787348037) (w 0x13a200ec72d0e62 0x6407980510006 0xa0c02e800f000a 0x5ec150801d0216)) (q (w 0x19404180cf078a 0x6400f81630016 0x1400880010012 0x1b2c02587248007) (w 0x19c400680330e3a 0x6340df86190b2a 0x640088119034a 0xaa005c003042e))) (q (q (w 0x2c0a380e5019e 0xe00c8003042e 0x2c2005c017001d 0xca006c00902c6) (w 0x1c9200ec00d042e 0x1c5436580190092 0x4400c801d0e3a 0x7600682170006)) (q (w 0x8e411281b9039d 0x3c06989b703c2 0x1740d285cd028e 0x39410b80cf0506) (w 0x7400680090032 0x4e0098754803f 0x4c03180a51085 0xa0c00f822f0016))))) (q (q (q (w 0x7407280cf0272 0x44001800d042e 0x1c00b40038032 0x22003c00f03c6) (w 0x4b2005c003002a 0x112c01a82a5066a 0x16002836f0fd2 0x3410b80190461)) (q (w 0x440048003000a 0x1c42000c00b0002 0x5400340058086 0x394067828300ba) (w 0xc00480190002 0xa000c00d042e 0xcc00240038036 0x40a3816b0006))) (w 0x2400c800d042e 0x25e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h15 h23 h31 h43 h45 h55 h59 h61 h79 h84 h86 h95 h96 h97 h107 h109 h119 h125 h126 h128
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
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have good : Claims4 f s2404506 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1274,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3691⟩,⟨Z386,(R u96 Z1649 96),(R Z2645 u119 119),Z3883⟩,⟨(R u45 Z628 45),(R u34 Z1916 34),(R (R Z2935 u59 59) u61 61),(R Z4025 u23 23)⟩,⟨(R Z940 u23 23),Z2060,Z3317,Z4162⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1363 u31 31) u59 59),Z2368,Z3759⟩,⟨(R u65 Z443 65),Z1746,(R (R Z2696 u84 84) u114 114),Z3913⟩,⟨Z692,Z1965,Z2966,Z4047⟩,⟨(R u86 Z1051 86),(R u98 Z2148 98),Z3452,(R u86 Z1051 86)⟩⟩,⟨⟨(R u1 Z212 1),Z1404,Z2470,Z3806⟩,⟨(R u15 Z518 15),(R u34 Z1802 34),(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R Z2010 u119 119),Z3071,Z4097⟩,⟨(R u86 (R u82 Z1114 82) 86),(R (R (R u43 Z2195 43) u47 47) u59 59),Z3559,(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨Z307,Z1490,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3858⟩,⟨Z587,Z1855,(R Z2881 u55 55),(R Z3960 u126 126)⟩,⟨Z818,Z2030,Z3194,(R Z4140 u126 126)⟩,⟨(R u96 Z1216 96),Z2242,Z3635,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z1283 u81 81) u90 90),(R u45 Z2331 45),Z3719⟩,⟨Z402,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2653,Z3890⟩,⟨(R u45 (R u15 Z633 15) 45),(R u98 Z1932 98),Z2947,(R Z4030 u23 23)⟩,⟨(R (R Z964 u81 81) u84 84),(R u45 (R u43 Z2076 43) 45),Z3325,(R Z4166 u126 126)⟩⟩,⟨⟨(R u65 Z130 65),Z1369,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3763⟩,⟨(R u65 Z450 65),(R u43 Z1763 43),Z2706,(R Z3917 u126 126)⟩,⟨Z718,(R (R Z1983 u47 47) u55 55),Z2978,Z4056⟩,⟨(R u86 Z1058 86),(R u98 Z2157 98),Z3463,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z232 65),(R u96 Z1427 96),(R Z2484 u128 128),Z3826⟩,⟨(R u43 (R u15 Z525 15) 43),(R u98 Z1826 98),Z2755,(R Z3943 u23 23)⟩,⟨(R u15 Z778 15),Z2015,(R Z3094 u59 59),Z4106⟩,⟨(R u86 (R u82 Z1121 82) 86),(R u43 Z2226 43),Z3577,(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3862⟩,⟨Z608,Z1868,Z2898,Z3993⟩,⟨(R u96 Z822 96),Z2040,(R Z3200 u61 61),Z4147⟩,⟨(R u96 (R u86 Z1223 86) 96),Z2265,Z3642,(R u96 (R u86 Z1223 86) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1293 18),(R u45 Z2336 45),Z3733⟩,⟨(R u1 Z420 1),(R u34 (R u1 Z1666 1) 34),Z2664,Z3898⟩,⟨Z652,(R u98 Z1943 98),Z2958,Z4034⟩,⟨(R u18 Z972 18),(R (R (R Z2112 u97 97) u107 107) u109 109),Z3335,(R u18 Z972 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1389 u95 95),(R Z2458 u47 47),Z3774⟩,⟨Z472,Z1769,(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨Z722,Z1988,(R (R (R Z3016 u90 90) u114 114) u126 126),Z4061⟩,⟨Z1065,(R u98 Z2163 98),Z3488,Z1065⟩⟩,⟨⟨(R u65 Z239 65),Z1452,Z2488,Z3831⟩,⟨(R u43 Z532 43),(R u98 Z1836 98),(R Z2776 u22 22),Z3949⟩,⟨(R u15 Z784 15),Z2019,Z3111,Z4111⟩,⟨(R (R Z1177 u95 95) u119 119),(R u43 Z2230 43),Z3591,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z333,Z1519,(R (R Z2619 u55 55) u59 59),Z3873⟩,⟨Z614,Z1888,(R (R Z2909 u119 119) u128 128),Z4009⟩,⟨(R u18 (R u1 Z836 1) 18),Z2046,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u125 125) 127) u128 128),Z4154⟩,⟨Z1236,Z2269,Z3680,Z1236⟩⟩⟩,⟨⟨⟨Z113,(R u18 Z1306 18),Z2341,Z3739⟩,⟨(R u65 Z434 65),(R u98 Z1735 98),Z2679,Z3906⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1950 98),Z2962,Z4042⟩,⟨Z1023,(R u34 Z2128 34),Z3343,Z1023⟩⟩,⟨⟨(R u1 Z205 1),Z1394,Z2463,Z3791⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1796 u97 97) u107 107),Z2732,Z3932⟩,⟨(R u15 Z729 15),(R Z2005 u119 119),(R u127 Z3051 127),Z4079⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u43 Z2179 43),Z3505,(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨Z275,(R (R Z1470 u31 31) u61 61),Z2513,Z3840⟩,⟨Z565,(R u98 Z1841 98),(R u86 Z2795 86),Z3956⟩,⟨Z792,Z2026,(R Z3119 u128 128),Z4136⟩,⟨Z1182,Z2235,Z3613,Z1182⟩⟩,⟨⟨(R Z348 u79 79),(R u96 (R u86 Z1540 86) 96),Z2630,Z3878⟩,⟨Z618,Z1905,Z2922,(R Z4017 u23 23)⟩,⟨Z917,Z2054,(R u63 Z3269 63),Z4158⟩,⟨Z1254,(R u45 Z2285 45),Z3686,Z1254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1277,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3694⟩,⟨Z388,(R u96 (R Z1653 u95 95) 96),(R Z2646 u119 119),Z3884⟩,⟨(R u15 Z630 15),(R u34 Z1917 34),(R (R Z2938 u59 59) u61 61),(R Z4026 u23 23)⟩,⟨Z960,Z2064,Z3318,Z4163⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1364 u31 31) u59 59),Z2370,Z3760⟩,⟨(R u65 Z446 65),(R u43 Z1751 43),(R (R Z2697 u84 84) u114 114),Z3914⟩,⟨Z693,Z1971,Z2969,Z4048⟩,⟨(R u86 Z1052 86),(R u98 Z2151 98),Z3458,(R u86 Z1052 86)⟩⟩,⟨⟨(R u1 Z213 1),Z1410,Z2474,Z3809⟩,⟨(R u43 (R u15 Z519 15) 43),(R u34 Z1810 34),(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z2011,Z3085,Z4099⟩,⟨(R u86 (R u82 Z1115 82) 86),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3560,(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨Z599,(R u45 Z1860 45),(R Z2883 u55 55),(R Z3981 u23 23)⟩,⟨(R u96 Z819 96),Z2031,Z3197,Z4141⟩,⟨(R u96 Z1217 96),Z2243,Z3637,(R u96 Z1217 96)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1285 u81 81) u90 90),(R u45 Z2332 45),Z3721⟩,⟨Z403,(R (R u96 (R Z1657 u95 95) 96) u128 128),Z2654,Z3891⟩,⟨(R u45 (R u15 Z634 15) 45),(R u98 Z1936 98),Z2948,(R Z4031 u23 23)⟩,⟨(R (R Z966 u81 81) u84 84),(R u45 (R u43 Z2077 43) 45),Z3327,(R Z4167 u126 126)⟩⟩,⟨⟨Z146,Z1370,Z2435,Z3764⟩,⟨(R u65 Z452 65),(R u43 Z1764 43),Z2707,Z3918⟩,⟨Z719,(R (R Z1984 u47 47) u55 55),Z2989,Z4057⟩,⟨(R u86 Z1059 86),(R u98 Z2158 98),Z3464,(R u86 Z1059 86)⟩⟩,⟨⟨(R u65 Z233 65),Z1430,(R Z2485 u128 128),Z3828⟩,⟨(R u15 Z529 15),(R u98 Z1827 98),Z2756,Z3944⟩,⟨(R u15 Z779 15),Z2016,(R Z3096 u59 59),Z4108⟩,⟨Z1156,(R u43 Z2227 43),Z3578,Z1156⟩⟩,⟨⟨Z329,Z1500,Z2594,Z3863⟩,⟨Z611,(R u45 Z1872 45),Z2904,Z3999⟩,⟨(R u96 Z823 96),Z2042,(R Z3201 u61 61),Z4149⟩,⟨(R u86 Z1224 86),Z2266,Z3651,(R u86 Z1224 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1297 18),(R u45 Z2337 45),Z3735⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),Z2665,(R Z3900 u23 23)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1944 98),(R Z2959 u125 125),Z4036⟩,⟨(R u18 Z974 18),Z2117,Z3337,(R u18 Z974 18)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1390 u95 95),(R Z2459 u47 47),Z3784⟩,⟨Z498,Z1778,(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨Z723,Z1993,(R (R (R Z3017 u90 90) u114 114) u126 126),Z4062⟩,⟨Z1069,Z2166,Z3489,Z1069⟩⟩,⟨⟨Z244,Z1453,Z2499,Z3835⟩,⟨Z541,(R u98 Z1837 98),Z2782,Z3952⟩,⟨(R u15 Z786 15),Z2020,Z3112,Z4112⟩,⟨(R (R Z1179 u95 95) u119 119),(R u43 Z2231 43),Z3593,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R u96 (R u86 Z1528 86) 96),(R (R Z2620 u55 55) u59 59),Z3874⟩,⟨Z615,Z1894,(R (R Z2910 u119 119) u128 128),Z4011⟩,⟨(R u18 (R u1 Z838 1) 18),Z2047,(R u63 Z3265 63),Z4155⟩,⟨Z1247,(R Z2271 u107 107),Z3682,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1341,Z2343,Z3741⟩,⟨(R u65 Z437 65),(R u98 Z1736 98),Z2681,Z3909⟩,⟨Z671,Z1958,(R Z2963 u125 125),Z4044⟩,⟨Z1043,(R u34 Z2131 34),Z3375,Z1043⟩⟩,⟨⟨(R u1 Z206 1),Z1398,Z2465,Z3794⟩,⟨Z512,Z1799,Z2733,Z3934⟩,⟨(R u15 Z735 15),(R Z2007 u119 119),(R u127 Z3055 127),Z4085⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u43 Z2185 43),Z3517,(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z1471 u31 31) u61 61),Z2525,Z3841⟩,⟨Z571,Z1850,Z2859,Z3957⟩,⟨(R u96 Z815 96),Z2027,(R Z3120 u128 128),Z4137⟩,⟨(R u96 (R u86 Z1210 86) 96),Z2236,Z3620,(R u96 (R u86 Z1210 86) 96)⟩⟩,⟨⟨Z353,(R u96 Z1643 96),Z2640,Z3880⟩,⟨(R u15 Z620 15),(R u34 Z1906 34),Z2932,(R Z4018 u23 23)⟩,⟨Z926,Z2055,(R u63 Z3270 63),Z4159⟩,⟨Z1256,(R u45 Z2294 45),Z3688,Z1256⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1280,Z2329,Z3716⟩,⟨Z400,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2647,Z3885⟩,⟨(R u45 (R u15 Z631 15) 45),(R u34 Z1922 34),Z2940,(R Z4028 u23 23)⟩,⟨Z961,(R u45 (R u43 Z2065 43) 45),Z3321,(R Z4164 u126 126)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1366 u31 31) u59 59),(R (R Z2380 u109 109) u126 126),Z3761⟩,⟨(R u65 Z447 65),Z1752,(R (R Z2699 u84 84) u114 114),Z3915⟩,⟨Z695,(R (R Z1979 u47 47) u55 55),Z2971,(R Z4049 u126 126)⟩,⟨(R u86 Z1053 86),(R u98 Z2152 98),Z3460,(R u86 Z1053 86)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1415 u32 32),Z2479,Z3816⟩,⟨(R u43 Z522 43),(R u34 Z1811 34),(R (R Z2752 u119 119) u125 125),(R Z3939 u126 126)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2013,(R Z3092 u59 59),(R Z4101 u126 126)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z2223,Z3574,(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨Z601,(R u45 Z1866 45),(R Z2884 u55 55),Z3983⟩,⟨(R u96 Z820 96),Z2032,(R Z3198 u61 61),Z4143⟩,⟨Z1218,Z2261,Z3639,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1286 u81 81) u90 90),(R u45 Z2333 45),Z3722⟩,⟨Z405,(R (R u96 Z1658 96) u128 128),Z2655,Z3895⟩,⟨(R u45 Z637 45),(R u98 Z1937 98),Z2952,(R Z4032 u23 23)⟩,⟨(R (R Z967 u81 81) u84 84),(R u45 Z2083 45),Z3328,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨Z172,Z1376,Z2453,Z3765⟩,⟨Z455,Z1765,Z2710,Z3920⟩,⟨Z720,Z1985,Z2990,Z4059⟩,⟨Z1063,(R u98 Z2160 98),Z3465,Z1063⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1439 96),(R Z2486 u128 128),Z3829⟩,⟨(R u43 (R u15 Z530 15) 43),(R u98 Z1828 98),Z2761,Z3945⟩,⟨(R u15 Z781 15),Z2017,Z3105,Z4109⟩,⟨Z1167,(R u43 Z2228 43),Z3579,Z1167⟩⟩,⟨⟨Z330,Z1507,(R (R Z2615 u55 55) u59 59),Z3866⟩,⟨Z612,Z1875,(R (R Z2906 u119 119) u128 128),Z4005⟩,⟨(R Z825 u79 79),Z2043,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R Z4151 u126 126)⟩,⟨(R u96 Z1228 96),Z2267,Z3661,(R u96 Z1228 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u18 Z1299 18),(R u45 Z2338 45),Z3737⟩,⟨(R u1 Z423 1),(R u34 (R u1 Z1669 1) 34),Z2673,Z3901⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1948 98),(R Z2960 u125 125),Z4038⟩,⟨(R u18 Z981 18),(R u34 Z2119 34),Z3339,(R u18 Z981 18)⟩⟩,⟨⟨Z194,(R Z1392 u95 95),(R Z2460 u47 47),Z3787⟩,⟨(R (R Z506 u66 66) u90 90),Z1791,(R (R Z2724 u55 55) u61 61),Z3928⟩,⟨(R u15 Z725 15),Z1997,(R u127 Z3045 127),Z4063⟩,⟨(R Z1075 u81 81),(R u43 Z2172 43),Z3495,(R Z1075 u81 81)⟩⟩,⟨⟨Z249,Z1455,Z2511,Z3837⟩,⟨Z546,(R u98 Z1838 98),(R u86 Z2783 86),Z3953⟩,⟨Z788,Z2021,Z3117,(R Z4113 u126 126)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u43 Z2232 43),Z3595,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z342,(R u96 Z1529 96),Z2624,Z3875⟩,⟨Z616,(R (R Z1900 u97 97) u109 109),Z2912,Z4013⟩,⟨(R u18 (R u1 Z840 1) 18),Z2051,(R u63 Z3266 63),Z4156⟩,⟨Z1248,(R Z2273 u107 107),Z3683,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1344,Z2345,Z3756⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),Z2690,Z3910⟩,⟨Z674,Z1959,(R Z2964 u125 125),Z4045⟩,⟨(R (R Z1044 u22 22) u23 23),(R u34 Z2134 34),Z3385,(R (R Z1044 u22 22) u23 23)⟩⟩,⟨⟨(R u1 Z207 1),Z1402,Z2466,Z3799⟩,⟨(R u15 Z513 15),(R u34 Z1800 34),Z2736,Z3935⟩,⟨(R (R u15 Z746 15) u47 47),(R Z2008 u119 119),(R u127 Z3057 127),Z4091⟩,⟨(R u86 (R u82 Z1109 82) 86),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3524,(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨Z300,(R (R Z1473 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3848⟩,⟨Z572,Z1852,Z2871,Z3958⟩,⟨Z816,Z2028,(R Z3122 u128 128),Z4138⟩,⟨(R u86 Z1211 86),Z2240,Z3632,(R u86 Z1211 86)⟩⟩,⟨⟨Z366,(R u96 Z1644 96),(R Z2641 u119 119),Z3881⟩,⟨(R u15 Z621 15),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),(R Z4020 u23 23)⟩,⟨Z937,Z2057,(R u63 Z3272 63),Z4160⟩,⟨Z1260,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3689,Z1260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1282 u81 81) u90 90),(R u45 Z2330 45),Z3718⟩,⟨Z401,(R (R u96 (R Z1655 u95 95) 96) u128 128),Z2652,Z3886⟩,⟨(R u15 Z632 15),(R u34 Z1924 34),Z2946,(R Z4029 u23 23)⟩,⟨Z962,(R u43 Z2067 43),Z3323,Z4165⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1367 u31 31) u59 59),(R u127 Z2416 127),Z3762⟩,⟨(R u65 Z449 65),(R u43 Z1754 43),Z2700,Z3916⟩,⟨Z716,(R (R Z1982 u47 47) u55 55),Z2977,Z4053⟩,⟨(R u86 Z1057 86),(R u98 Z2154 98),Z3462,(R u86 Z1057 86)⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1426 96),(R Z2482 u128 128),Z3823⟩,⟨(R u15 Z524 15),(R u34 Z1813 34),Z2753,Z3941⟩,⟨Z777,Z2014,(R Z3093 u59 59),Z4105⟩,⟨(R u86 (R u82 Z1120 82) 86),(R u43 Z2224 43),Z3575,(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨Z607,(R u45 Z1867 45),Z2897,Z3985⟩,⟨Z821,Z2039,(R Z3199 u61 61),Z4145⟩,⟨(R u96 (R u86 Z1222 86) 96),Z2262,Z3641,(R u96 (R u86 Z1222 86) 96)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1290 18),(R u45 Z2335 45),Z3724⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1663 1) 34),Z2656,Z3896⟩,⟨Z650,(R u98 Z1942 98),Z2953,(R (R Z4033 u23 23) u126 126)⟩,⟨(R u18 Z971 18),Z2100,Z3333,(R u18 Z971 18)⟩⟩,⟨⟨(R (R Z188 u66 66) u84 84),Z1381,(R Z2456 u47 47),Z3773⟩,⟨Z460,(R u43 Z1766 43),Z2719,(R Z3922 u23 23)⟩,⟨Z721,Z1986,Z2994,Z4060⟩,⟨Z1064,(R u98 Z2161 98),Z3467,Z1064⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1444 u84 84) u90 90),(R Z2487 u128 128),Z3830⟩,⟨(R u43 (R u15 Z531 15) 43),(R u98 Z1829 98),Z2767,Z3947⟩,⟨(R u15 Z782 15),Z2018,Z3106,Z4110⟩,⟨(R Z1176 u95 95),(R u43 Z2229 43),Z3582,(R Z1176 u95 95)⟩⟩,⟨⟨Z332,Z1510,(R (R Z2616 u55 55) u59 59),Z3868⟩,⟨Z613,Z1881,(R (R Z2907 u119 119) u128 128),Z4007⟩,⟨(R u18 (R u1 Z833 1) 18),Z2045,(R u127 Z3258 127),Z4153⟩,⟨Z1235,Z2268,Z3670,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1303 18),(R u45 Z2339 45),Z3738⟩,⟨(R u1 Z424 1),(R u34 (R Z1729 u2 2) 34),Z2678,Z3902⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1949 98),(R Z2961 u125 125),Z4041⟩,⟨(R u18 Z985 18),(R u34 Z2122 34),Z3341,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z200 1),(R Z1393 u95 95),Z2462,Z3789⟩,⟨(R (R Z509 u66 66) u90 90),(R (R Z1794 u97 97) u107 107),(R (R Z2726 u55 55) u61 61),Z3931⟩,⟨(R u15 Z726 15),Z1999,(R u127 Z3049 127),(R Z4064 u126 126)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u43 Z2174 43),Z3496,(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R (R Z1469 u31 31) u61 61),Z2512,Z3839⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1839 98),(R u86 Z2789 86),Z3955⟩,⟨Z790,Z2025,(R Z3118 u128 128),Z4135⟩,⟨(R (R Z1181 u95 95) u119 119),(R u43 Z2233 43),Z3596,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R Z347 u79 79),(R u86 Z1534 86),Z2629,Z3876⟩,⟨Z617,(R (R Z1903 u97 97) u109 109),Z2920,(R Z4015 u126 126)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2052,(R u63 Z3267 63),(R Z4157 u126 126)⟩,⟨Z1251,(R u45 Z2283 45),Z3684,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1355,Z2348,Z3758⟩,⟨(R u65 Z441 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2694 u114 114),Z3912⟩,⟨Z675,Z1962,Z2965,Z4046⟩,⟨(R (R Z1046 u22 22) u23 23),(R u98 Z2145 98),Z3434,(R (R Z1046 u22 22) u23 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1403,Z2468,Z3803⟩,⟨(R u15 Z517 15),(R u34 Z1801 34),(R (R Z2747 u119 119) u125 125),Z3936⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R Z2009 u119 119),(R u127 Z3062 127),Z4095⟩,⟨(R u86 (R u82 Z1113 82) 86),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3525,(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨Z304,Z1478,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3854⟩,⟨Z584,(R u45 Z1854 45),(R Z2880 u55 55),Z3959⟩,⟨(R u96 Z817 96),Z2029,Z3193,Z4139⟩,⟨(R u86 Z1212 86),Z2241,Z3633,(R u86 Z1212 86)⟩⟩,⟨⟨Z384,(R u96 Z1646 96),(R Z2642 u119 119),Z3882⟩,⟨(R u45 (R u15 Z622 15) 45),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),(R Z4022 u23 23)⟩,⟨(R Z938 u23 23),Z2059,(R Z3290 u32 32),(R Z4161 u126 126)⟩,⟨Z1273,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3690,Z1273⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
