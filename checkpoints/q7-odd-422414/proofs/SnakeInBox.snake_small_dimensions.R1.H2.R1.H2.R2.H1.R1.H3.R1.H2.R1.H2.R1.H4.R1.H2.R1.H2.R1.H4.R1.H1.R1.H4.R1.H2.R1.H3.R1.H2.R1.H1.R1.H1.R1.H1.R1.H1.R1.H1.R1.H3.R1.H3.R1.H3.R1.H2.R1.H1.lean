import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s2048713 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 102265050841116) (lf 155655) (lf 155655)) (lf 90067113590792198824411146) (lf 15906480331) (lf 112434528969722038816768052)) (node (node (lf 1171471) (lf 119859250413626) (lf 1171471) (lf 1171471)) (lf 12953460905) (lf 48934106587207) (lf 3547567)) (node (lf 5838921751) (lf 66524279136309) (lf 139103053766861) (lf 3522881)) (node (lf 434217) (lf 614467) (lf 9150634525732254580904) (lf 3424627))) (node (node (node (lf 4764852231) (lf 12482723875) (lf 4764852231) (lf 4764852231)) (lf 4094009387) (lf 183623408467982) (lf 9298276040562678857908)) (node (node (lf 95667176464522) (lf 136352327729216) (lf 95667176464522) (lf 95667176464522)) (lf 133602945179827) (lf 1777753) (lf 3408159)) (node (lf 6107127827) (lf 136902151184567) (lf 193522637144144) (lf 3162451)) (node (lf 1368103) (lf 6912794631) (lf 1941613) (lf 3391869))) (node (node (node (lf 92918464454791) (lf 16643981347) (lf 92918464454791) (lf 92918464454791)) (lf 26941189316623) (lf 102157552558725185994768402) (lf 1121530463204868280)) (node (node (lf 1204243) (lf 138552827412566) (lf 1204243) (lf 1204243)) (lf 3825639445) (lf 119311374647496) (lf 3326251)) (node (lf 981886983818403978) (lf 1414163272302936090) (lf 1941733) (lf 3244381)) (node (lf 127005875364007) (lf 15638012103) (lf 15906709713) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 138550143057966) (lf 13624254603) (lf 13624254603)) (lf 35737416572945) (lf 7852466261) (lf 8658067577)) (node (node (lf 7748434236364146507923) (lf 16912449637) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437233557518980268054) (lf 14698569931) (lf 3473719)) (node (lf 19193315342) (lf 68723839311901) (lf 127008761233574) (lf 3211625)) (node (lf 12416524455) (lf 58829979607051) (lf 134706483716307) (lf 12482723864)))) (node (node (node (node (lf 1138823) (lf 119857237147676) (lf 1138823) (lf 1138823)) (lf 129204361732267) (lf 14027432077) (lf 136905641320661)) (node (node (lf 139279) (lf 128655343566906) (lf 139279) (lf 139279)) (lf 1466419) (lf 1540279456911474710) (lf 3375377)) (node (lf 117657878806662) (lf 31339772715033) (lf 1135028616763703500) (lf 3227973)) (node (lf 827445) (lf 1679561) (lf 1630362445917470762) (lf 3178869))) (node (node (node (lf 9597689991) (lf 1335363) (lf 9597689991) (lf 9597689991)) (lf 7315267629) (lf 663569) (lf 13872528070710125199448)) (node (node (lf 10035389090457605750796) (lf 15435874371) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133603213631667) (lf 8120901719) (lf 3522847)) (node (lf 50031738707987) (lf 864792845495992488) (lf 106994141352965631956762658) (lf 3359063)) (node (lf 30239724199943) (lf 127008023044231) (lf 13429788191944442740780) (lf 3408255))) (node (node (node (lf 109960827576454) (lf 100067235512366) (lf 109960827576454) (lf 109960827576454)) (lf 1360112928808026126) (lf 133605361361107) (lf 68727329235005)) (node (node (lf 5570224147) (lf 128657491050586) (lf 5570224147) (lf 5570224147)) (lf 12416622771) (lf 51133398278171) (lf 3457327)) (node (lf 10478164998020038606868) (lf 12550815898) (lf 1612345848116297798) (lf 3440993)) (node (lf 8486322024707362447522) (lf 14027399305) (lf 15839592656) (lf 9664503824))) (node (node (node (lf 11476885643) (lf 117659958689846) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 7852433429) (lf 8658034753)) (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (lf 1396146124410372118) (lf 1810525) (lf 3359035)) (node (lf 12886220956) (lf 35738222010417) (lf 13282128667113555558440) (lf 3441003)) (node (lf 15637815465) (lf 129207314768011) (lf 134156727894226) (lf 14630469656)))) (node (node (node (node (lf 1335435) (lf 128653330300956) (lf 1335435) (lf 1335435)) (lf 102816082649227) (lf 5436432455) (lf 134706483601589)) (node (node (lf 3154239499) (lf 12885450816) (lf 3154239499) (lf 3154239499)) (lf 32439284424723) (lf 119311441748167) (lf 3424537)) (node (lf 10330573028832560988168) (lf 66524816023605) (lf 1794263) (lf 3162439)) (node (lf 1482915) (lf 1876173) (lf 130307900334251) (lf 3252619))) (node (node (node (lf 11208351879) (lf 14631067738) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 1728595) (lf 136905641238745)) (node (node (lf 114909770817679) (lf 16912449603) (lf 114909770817679) (lf 114909770817679)) (lf 8929061901273753084066) (lf 8120901717) (lf 3260709)) (node (lf 120407060603027) (lf 1116998273120764072) (lf 1089997568963535010) (lf 3490135)) (node (lf 88859811120682653817520134) (lf 5973286983) (lf 139104127639757) (lf 3539327))) (node (node (node (lf 1812062219) (lf 117659421818926) (lf 1812062219) (lf 1812062219)) (lf 96768768688270) (lf 981902380739747986) (lf 14020102025498287898684)) (node (node (lf 10403094675) (lf 15435874405) (lf 10403094675) (lf 10403094675)) (lf 16443187381) (lf 1558296054712647706) (lf 3244337)) (node (lf 990879889489084564) (lf 35738222026797) (lf 128108608643271) (lf 3162467)) (node (lf 3288670247) (lf 8560262142083443769480) (lf 129757943038128) (lf 133050571571216))) (node (node (node (lf 9887797121271134789642) (lf 126456051843126) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11879702697) (lf 14295916693) (lf 3227907)) (node (node (lf 1677910023) (lf 138554169589866) (lf 1677910023) (lf 1677910023)) (lf 100617327796375) (lf 6241869853) (lf 3522875)) (node (lf 352291) (lf 1441222253865271344) (lf 15638257833) (lf 3178861)) (node (lf 8560118009301034123400) (lf 5436448843) (lf 133605831098546) (lf 15704342552)))) (node (node (node (node (lf 1006706695) (lf 11677319203) (lf 1006706695) (lf 1006706695)) (lf 6862972516324592599178) (lf 183623811153990) (lf 139104664330421)) (node (node (lf 385039) (lf 15369502784) (lf 385039) (lf 385039)) (lf 92487031301390908245950482) (lf 14430134471) (lf 3326235)) (node (lf 6107144219) (lf 94300641405253634983526424) (lf 1585337443753328720) (lf 3359055)) (node (lf 1482925) (lf 5839069255) (lf 129758144512170) (lf 3539321))) (node (node (node (lf 13356032135) (lf 15704342563) (lf 13356032135) (lf 13356032135)) (lf 1062946280693907596) (lf 63228026216531) (lf 136905574121688)) (node (node (lf 6493974569610265067656) (lf 126458199326806) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 3825639475) (lf 8120901657) (lf 3309863)) (node (lf 120409073868947) (lf 33539064422427) (lf 893029) (lf 3391835)) (node (lf 100616656707719) (lf 5436416009) (lf 16980484269) (lf 10939924496))) (node (node (node (lf 5033385995) (lf 126455514972206) (lf 5033385995) (lf 5033385995)) (lf 35737416622125) (lf 5973385299) (lf 16980541660)) (node (node (lf 14161207443) (lf 16241279077) (lf 14161207443) (lf 14161207443)) (lf 31339772796967) (lf 14832853195) (lf 3326259)) (node (lf 1812127759) (lf 35738221977629) (lf 127558852821190) (lf 3424615)) (node (lf 3288670217) (lf 58829979623499) (lf 1666395641519816786) (lf 286744))) (node (node (node (lf 112711552835723) (lf 138550679928886) (lf 112711552835723) (lf 112711552835723)) (lf 106114751766673) (lf 14832803989) (lf 3350935)) (node (lf 3691175955) (lf 100617260679318) (lf 8389369885) (lf 3375425)) (node (lf 1400995) (lf 12953452704) (lf 16712016073) (lf 3285391)) (node (lf 58827831877675) (lf 7315529805) (lf 66528306159669) (lf 10469269532))))) (node (node (node (node (node (lf 286727) (lf 105563585773596) (lf 286727) (lf 286727)) (lf 90068884478223274941366282) (lf 13758980237) (lf 112434676543674628493180980)) (node (node (lf 25839664226315) (lf 12483076154) (lf 25839664226315) (lf 25839664226315)) (lf 11879653521) (lf 48934106587159) (lf 3383707)) (node (lf 118209782145171) (lf 35737953558569) (lf 139103053766813) (lf 3547567)) (node (lf 827433) (lf 680003) (lf 1925227) (lf 3473779))) (node (node (node (lf 2617434119) (lf 12483584058) (lf 2617434119) (lf 2617434119)) (lf 7315234859) (lf 1712209) (lf 2039929)) (node (node (lf 95667176464518) (lf 138551351017536) (lf 95667176464518) (lf 95667176464518)) (lf 133603213615283) (lf 5973401685) (lf 3440927)) (node (lf 3959644171) (lf 136901614297257) (lf 1859683) (lf 3277139)) (node (lf 30239724216359) (lf 98531217821732469624815622) (lf 68726792478797) (lf 3416479))) (node (node (node (lf 110512261111943) (lf 16644333688) (lf 110512261111943) (lf 110512261111943)) (lf 1360113478899417126) (lf 102158438002440724053245970) (lf 2072701)) (node (node (lf 1543675923) (lf 14630559834) (lf 1543675923) (lf 1543675923)) (lf 7852204085) (lf 136354006204616) (lf 3359023)) (node (lf 981886983751221386) (lf 1414162721943142426) (lf 2007269) (lf 3318163)) (node (lf 127005338427527) (lf 13490512009) (lf 15906709681) (lf 9664225296))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 11215841098488869093392) (lf 5973385237) (lf 1056893)) (node (node (lf 1220629) (lf 16913309820) (lf 1220629) (lf 1220629)) (lf 1396146674501828646) (lf 14698569883) (lf 3506487)) (node (lf 157231907782670) (lf 95509714816837451367415836) (lf 1908841) (lf 3309929)) (node (lf 15637749927) (lf 99740291233316286277107722) (lf 134706483716275) (lf 12885426200)))) (node (node (node (node (lf 1204359) (lf 10469810204) (lf 1204359) (lf 1204359)) (lf 102815948431499) (lf 15906611405) (lf 136905641320629)) (node (node (lf 3154255887) (lf 133053390143546) (lf 3154255887) (lf 3154255887)) (lf 32439284441139) (lf 1540279456911376406) (lf 3457297)) (node (lf 48932092846103) (lf 66524279136297) (lf 995415378645057692) (lf 3260741)) (node (lf 10773348927599370633250) (lf 1745097) (lf 1630362445917274154) (lf 3277173))) (node (node (node (lf 10134560903) (lf 14362001443) (lf 10134560903) (lf 10134560903)) (lf 7315365933) (lf 14027432081) (lf 13872528070710125199416)) (node (node (lf 10035389090457605750792) (lf 15704342595) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 133602945163411) (lf 5973401625) (lf 3178789)) (node (lf 50031738707979) (lf 1116998273120780468) (lf 106994141370980030466244642) (lf 3408215)) (node (lf 56628540203047) (lf 117661167575174) (lf 16980484331) (lf 3441023))) (node (node (node (lf 109962438189190) (lf 102266258800686) (lf 109962438189190) (lf 109962438189190)) (lf 97318524510375) (lf 133605361377491) (lf 14020102025498824900700)) (node (node (lf 3422773267) (lf 133055537627226) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 51133398212635) (lf 3506479)) (node (lf 10478164998020038606860) (lf 12550750362) (lf 1612345848116297766) (lf 3490145)) (node (lf 8486285992611741450374) (lf 15638143177) (lf 15839592624) (lf 15369109520))) (node (node (node (lf 13624369291) (lf 119858981978166) (lf 13624369291) (lf 13624369291)) (lf 11879702701) (lf 14564368595) (lf 1056833)) (node (node (lf 116560313360530) (lf 138553901154406) (lf 116560313360530) (lf 116560313360530)) (lf 101717107957927) (lf 6241869909) (lf 3391803)) (node (lf 12886220944) (lf 1441187618913452080) (lf 13282196222757233557544) (lf 3457387)) (node (lf 12416524425) (lf 119860459298954) (lf 134156727894194) (lf 827416)))) (node (node (node (node (lf 1335443) (lf 133051376877596) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 5436432399) (lf 139104933028053)) (node (node (lf 3154239495) (lf 117660629778496) (lf 3154239495) (lf 3154239495)) (lf 63225878470707) (lf 119311441748119) (lf 3490073)) (node (lf 1269787) (lf 35737953443865) (lf 1786070) (lf 3162443)) (node (lf 1417385) (lf 1876181) (lf 130307900137643) (lf 3375481))) (node (node (node (lf 13355835527) (lf 827427) (lf 13355835527) (lf 13355835527)) (lf 11879686285) (lf 50033618231379) (lf 136905641238713)) (node (node (lf 97317584773261) (lf 119861129461846) (lf 97317584773261) (lf 97317584773261)) (lf 8929043885775664726162) (lf 5973385241) (lf 3309861)) (node (lf 102814874558603) (lf 1531963) (lf 1089999767986790562) (lf 3539287)) (node (lf 100617059377319) (lf 7047028807) (lf 139104127639725) (lf 9663873040))) (node (node (node (lf 2885804043) (lf 119858445107246) (lf 2885804043) (lf 2885804043)) (lf 96768768655502) (lf 1089988771796639890) (lf 139104664527069)) (node (node (lf 12013707411) (lf 15436914790) (lf 12013707411) (lf 12013707411)) (lf 16443154581) (lf 1558296054712582170) (lf 3162419)) (node (lf 990879889489084556) (lf 35738222026781) (lf 128108608643239) (lf 3309923)) (node (lf 3825541159) (lf 1663051) (lf 1990771) (lf 136349106503696))) (node (node (node (lf 86321394720907) (lf 128655075131446) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783057) (lf 14832836821) (lf 3260675)) (node (node (lf 3691192343) (lf 136355683172466) (lf 3691192343) (lf 3691192343)) (lf 101167352135846) (lf 68725718605853) (lf 3277117)) (node (lf 417827) (lf 106115288670369) (lf 136904835915977) (lf 3244397)) (node (lf 1400875) (lf 6241755211) (lf 2007157) (lf 16241279000)))) (node (node (node (node (lf 4764803079) (lf 11678277678) (lf 4764803079) (lf 4764803079)) (lf 8633859947400709554314) (lf 1504246260973486094) (lf 9298276040563618513076)) (node (node (lf 96216999387275) (lf 126456722931776) (lf 96216999387275) (lf 96216999387275)) (lf 92487031319405306755432466) (lf 14430134423) (lf 3391773)) (node (lf 32437539397643) (lf 106115288719541) (lf 193520221225040) (lf 3457359)) (node (lf 1876141) (lf 6912811079) (lf 1062978719843958954) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 15704809578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 50033618214931) (lf 136905574121656)) (node (node (lf 7674638247921714299016) (lf 128657222615126) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074931) (lf 103972048106303450790821912) (lf 3326247)) (node (lf 120409073868939) (lf 32439015923739) (lf 958565) (lf 3473755)) (node (lf 127005875314855) (lf 5973286921) (lf 15906480301) (lf 95667175669776))) (node (node (node (lf 9597722763) (lf 128654538260526) (lf 9597722763) (lf 9597722763)) (lf 26941189365777) (lf 6241820755) (lf 16980476124)) (node (node (lf 12013756563) (lf 16242221170) (lf 12013756563) (lf 12013756563)) (lf 31339772796951) (lf 14832853147) (lf 3359031)) (node (lf 157231907782670) (lf 68723839311925) (lf 127558852821158) (lf 3457383)) (node (lf 7046832169) (lf 7181393995) (lf 1666395641519816754) (lf 1335320))) (node (node (node (lf 95118293082253) (lf 105565599039546) (lf 95118293082253) (lf 95118293082253)) (lf 12953460909) (lf 16443416725) (lf 3449251)) (node (lf 5838659603) (lf 1515577) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 1466531) (lf 106115221553312) (lf 16712016041) (lf 3482023)) (node (lf 32438747488267) (lf 5436448781) (lf 68727329415253) (lf 10940022812))))) (node (node (node (node (node (lf 286739) (lf 10469531676) (lf 286739) (lf 286739)) (lf 102816082665643) (lf 14832771277) (lf 112434676557187076642734132)) (node (node (lf 1140973575) (lf 15369453626) (lf 1140973575) (lf 1140973575)) (lf 12953460881) (lf 48934106488855) (lf 3326217)) (node (lf 118209782145159) (lf 35737953558553) (lf 139103053717661) (lf 3178821)) (node (lf 434221) (lf 811075) (lf 59930565173323) (lf 3506547))) (node (node (node (lf 4764917767) (lf 12885426211) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 663629) (lf 66528306077753)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 133602810945683) (lf 66526426882133) (lf 3473695)) (node (lf 6107127819) (lf 136902151184565) (lf 63229100089443) (lf 3293523)) (node (lf 56628003282983) (lf 127008023060679) (lf 68726792478765) (lf 3359103))) (node (node (node (lf 110512261177481) (lf 16912449571) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899417102) (lf 102158438020455122562727954) (lf 68727329366109)) (node (node (lf 1812111379) (lf 15369715802) (lf 1812111379) (lf 1812111379)) (lf 4094074901) (lf 1794139) (lf 3408175)) (node (lf 1286173) (lf 102816351084699) (lf 1892455) (lf 3375457)) (node (lf 127005875298439) (lf 14564335817) (lf 15906513073) (lf 117657408552976))) (node (node (node (lf 11476787339) (lf 105565330604086) (lf 11476787339) (lf 11476787339)) (lf 11215908654132547092496) (lf 7852499029) (lf 8658067521)) (node (node (lf 10182981059645553156114) (lf 128658296356966) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1396146674501828630) (lf 14698504347) (lf 3522871)) (node (lf 106113677893777) (lf 95509714830349899516968988) (lf 66527500755017) (lf 3342697)) (node (lf 12416589993) (lf 129207314784459) (lf 134706483585203) (lf 548888)))) (node (node (node (node (lf 1335431) (lf 15369207836) (lf 1335431) (lf 1335431)) (lf 129205167038635) (lf 14832738445) (lf 139104664576213)) (node (node (lf 3154239499) (lf 136351925076026) (lf 3154239499) (lf 3154239499)) (lf 63225610018867) (lf 1540278906820018198) (lf 3178773)) (node (lf 10330428896601853558792) (lf 66524279136281) (lf 1135028616763703452) (lf 3293509)) (node (lf 1384611) (lf 1876169) (lf 1630361895557480490) (lf 3309941))) (node (node (node (lf 11208302727) (lf 14362632278) (lf 11208302727) (lf 11208302727)) (lf 11879686315) (lf 14027399313) (lf 13872528070710125068344)) (node (node (lf 88520417992845) (lf 16241279043) (lf 88520417992845) (lf 88520417992845)) (lf 133603213598867) (lf 66526426882121) (lf 3195173)) (node (lf 85232590957988797898440714) (lf 1116994424628740264) (lf 133606435250403) (lf 3424599)) (node (lf 88858040197222780681601030) (lf 126457260597382) (lf 15906726093) (lf 3473791))) (node (node (node (lf 1138699) (lf 105564793733166) (lf 1138699) (lf 1138699)) (lf 97318524477583) (lf 133605092909203) (lf 14020102025498824900668)) (node (node (lf 5570256915) (lf 136354072559706) (lf 5570256915) (lf 5570256915)) (lf 16443154611) (lf 50033349713947) (lf 3522863)) (node (lf 121506840682651) (lf 102816283967642) (lf 1612345848116068390) (lf 3514795)) (node (lf 8486322021408760414342) (lf 14564270217) (lf 15839396016) (lf 126453501706256))) (node (node (node (lf 13624500363) (lf 12214640694) (lf 13624500363) (lf 13624500363)) (lf 106114751783081) (lf 14832804051) (lf 3162371)) (node (node (lf 1237015) (lf 133056611369066) (lf 1237015) (lf 1237015)) (lf 101717107957911) (lf 6241869901) (lf 3473723)) (node (lf 105563922071696) (lf 1441222253865304120) (lf 16712016103) (lf 3506539)) (node (lf 15637881001) (lf 128656552321162) (lf 134156727763122) (lf 1875992)))) (node (node (node (node (lf 89070240874630) (lf 136349911810076) (lf 89070240874630) (lf 89070240874630)) (lf 129204361715851) (lf 5436399631) (lf 139104933028021)) (node (node (lf 122887) (lf 119859653066816) (lf 122887) (lf 122887)) (lf 63225610002451) (lf 14564384967) (lf 3522841)) (node (lf 1946378259) (lf 66524816023593) (lf 6241853521) (lf 3244363)) (node (lf 1482921) (lf 125358554317000) (lf 129207851638955) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1335397) (lf 11208417415) (lf 11208417415)) (lf 15906250925) (lf 63227757764691) (lf 136905641107641)) (node (node (lf 114909770817677) (lf 14362124374) (lf 114909770817677) (lf 114909770817677)) (lf 8929061900174174208146) (lf 8120901705) (lf 3326245)) (node (lf 120407060603019) (lf 33539064487979) (lf 827491) (lf 3211609)) (node (lf 96218610196615) (lf 5973352521) (lf 130307900154029) (lf 85771570872336))) (node (node (node (lf 5033287691) (lf 11677769774) (lf 5033287691) (lf 5033287691)) (lf 96218677297294) (lf 1089990970819895442) (lf 139104597410012)) (node (node (lf 10403111059) (lf 15704342629) (lf 10403111059) (lf 10403111059)) (lf 1098979476296319124) (lf 1558295504352788506) (lf 3277107)) (node (lf 990878240020267148) (lf 68723839311931) (lf 128108608413863) (lf 3342691)) (node (lf 7046766631) (lf 6107537483) (lf 64329148555347) (lf 138548129792016))) (node (node (node (lf 95117487743115) (lf 133053121708086) (lf 95117487743115) (lf 95117487743115)) (lf 12953460911) (lf 16443449557) (lf 3293443)) (node (node (lf 5838675991) (lf 138554706460786) (lf 5838675991) (lf 5838675991)) (lf 101167352135830) (lf 8389369941) (lf 3326269)) (node (lf 811043) (lf 12953518256) (lf 136904835915945) (lf 3309933)) (node (lf 32438747504683) (lf 7315497035) (lf 68727597867123) (lf 16643981336)))) (node (node (node (node (lf 1543626759) (lf 12214255651) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 183623811153934) (lf 9150688575524852891828)) (node (node (lf 96216999387271) (lf 128655746220096) (lf 96216999387271) (lf 96216999387271)) (lf 102816619602099) (lf 14430036119) (lf 3490077)) (node (lf 50031738724379) (lf 136901614297269) (lf 193522637176920) (lf 3490127)) (node (lf 1876149) (lf 6912925767) (lf 129758144315562) (lf 3219847))) (node (node (node (lf 13745036271623) (lf 16241279011) (lf 13745036271623) (lf 13745036271623)) (lf 26941189349415) (lf 63227757748243) (lf 136905573990584)) (node (node (lf 7674638256168252850316) (lf 133055269191766) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852171315) (lf 136903762043093) (lf 3244331)) (node (lf 981870491076804746) (lf 1414163272303001642) (lf 1876195) (lf 3490139)) (node (lf 127004935774343) (lf 14027399367) (lf 139104127393965) (lf 100065222246416))) (node (node (node (lf 10403029131) (lf 133052584837166) (lf 10403029131) (lf 10403029131)) (lf 35737416622121) (lf 7852433491) (lf 139104597410012)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 31339772698647) (lf 121510733439131) (lf 3408183)) (node (lf 19193348118) (lf 35738221912093) (lf 1044962122311188646) (lf 3506535)) (node (lf 7046897705) (lf 6107521035) (lf 1666395641519685682) (lf 11677319192))) (node (node (node (lf 918828891648401546) (lf 12482797626) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686289) (lf 9003002018649834406036) (lf 3482023)) (node (lf 3691175943) (lf 35737953558581) (lf 139103053766869) (lf 3440961)) (node (lf 1859747) (lf 106115221553312) (lf 15638012073) (lf 3359091)) (node (lf 58827831894059) (lf 14027432139) (lf 68727329415221) (lf 95667980976156))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117658213859356) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 96218878664843) (lf 15906513101) (lf 139104933028083)) (node (node (lf 3154255887) (lf 126456320278586) (lf 3154255887) (lf 3154255887)) (lf 7084346957107568115856) (lf 1540279456911474758) (lf 3326221)) (node (lf 100065692762246) (lf 66524816023607) (lf 139103053652125) (lf 3195205)) (node (lf 827437) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3539315))) (node (node (node (lf 4765048839) (lf 12886237248) (lf 4765048839) (lf 4765048839)) (lf 3288702989) (lf 663625) (lf 66528305946681)) (node (node (lf 10035389073414974177288) (lf 14630469699) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 102816619585683) (lf 5973401673) (lf 3490079)) (node (lf 6107389979) (lf 136902151184553) (lf 106993846205060452603936802) (lf 3342675)) (node (lf 56628540153895) (lf 118210990497927) (lf 13429720636300764741676) (lf 3383707))) (node (node (node (lf 92368641532038) (lf 16912769148) (lf 92368641532038) (lf 92368641532038)) (lf 1360113478899384334) (lf 133605092925651) (lf 68727329366077)) (node (node (lf 1812127763) (lf 126458467762266) (lf 1812127763) (lf 1812127763)) (lf 7852236853) (lf 51133398278219) (lf 3440943)) (node (lf 51131384569883) (lf 12550815914) (lf 57731273482311) (lf 3408225)) (node (lf 6715398561535624495238) (lf 15638077641) (lf 15638077617) (lf 119856431841296))) (node (node (node (lf 13624270987) (lf 12214362166) (lf 13624270987) (lf 13624270987)) (lf 106114751783085) (lf 6241820693) (lf 1056889)) (node (node (lf 99516339626131) (lf 133056342933606) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674501730326) (lf 990912328639266970) (lf 3326265)) (node (lf 10805805200) (lf 1581121) (lf 66527500754985) (lf 3391851)) (node (lf 11879653513) (lf 129206375243915) (lf 133605898215603) (lf 14362001432)))) (node (node (node (node (lf 1204363) (lf 126454307012636) (lf 1204363) (lf 1204363)) (lf 129204227498123) (lf 15906480269) (lf 139104664576181)) (node (node (lf 122891) (lf 138550948364346) (lf 122891) (lf 122891)) (lf 63225878454323) (lf 14564384979) (lf 3375385)) (node (lf 10330573028832560988180) (lf 35737953542169) (lf 1135028616763637916) (lf 3342661)) (node (lf 1417379) (lf 1745101) (lf 130307900334283) (lf 3342709))) (node (node (node (lf 10134610055) (lf 14630469667) (lf 10134610055) (lf 10134610055)) (lf 11611234445) (lf 114912656949392) (lf 13872528070709319761976)) (node (node (lf 97317584773263) (lf 16643981379) (lf 97317584773263) (lf 97317584773263)) (lf 6863008549520194945170) (lf 66526426882073) (lf 3227941)) (node (lf 102814874558611) (lf 1116998273120780456) (lf 1053968771944571042) (lf 3473751)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 15906726061) (lf 3506559))) (node (node (node (lf 1006739467) (lf 11677491246) (lf 1006739467) (lf 1006739467)) (lf 96768768688294) (lf 133605361344659) (lf 14020102025498824769596)) (node (node (lf 5570453523) (lf 138553095848026) (lf 5570453523) (lf 5570453523)) (lf 12416622741) (lf 1558296054712647754) (lf 3178801)) (node (lf 720662262378037388) (lf 35738222026805) (lf 1612345298024710182) (lf 3539297)) (node (lf 1384489) (lf 15638012041) (lf 15570960560) (lf 128652524994576))) (node (node (node (lf 7453250302387237781643) (lf 15369420854) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524493969) (lf 16443416787) (lf 3187075)) (node (node (lf 1677910035) (lf 136355146301546) (lf 1677910035) (lf 1677910035)) (lf 101717107859607) (lf 8389369947) (lf 3506491)) (node (lf 319523) (lf 1441222253865304112) (lf 15638257865) (lf 3539307)) (node (lf 15637749897) (lf 1679437) (lf 1099011914909499570) (lf 15435874328)))) (node (node (node (node (lf 1105927) (lf 138548935098396) (lf 1105927) (lf 1105927)) (lf 129205167022219) (lf 5033746447) (lf 136905641074869)) (node (node (lf 3154239495) (lf 12885729344) (lf 3154239495) (lf 3154239495)) (lf 92484965266054652776169490) (lf 14564384919) (lf 3244315)) (node (lf 3959660571) (lf 66524816023577) (lf 8657805393) (lf 3342667)) (node (lf 1876137) (lf 1630279) (lf 129758144512202) (lf 3449251))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 63228026200147) (lf 136904835801273)) (node (node (lf 114910844559501) (lf 15369683030) (lf 114910844559501) (lf 114910844559501)) (lf 1482805) (lf 5973286937) (lf 3211559)) (node (lf 120409073885339) (lf 33539064487963) (lf 860261) (lf 3359067)) (node (lf 127005338443943) (lf 7047094345) (lf 16980484301) (lf 9663963152))) (node (node (node (lf 2885902347) (lf 15369355310) (lf 2885902347) (lf 2885902347)) (lf 1450033) (lf 1744981) (lf 16980541676)) (node (node (lf 12013723795) (lf 15705350250) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 14832853203) (lf 3309875)) (node (lf 990879889489035404) (lf 68723570860061) (lf 127008828350631) (lf 3359079)) (node (lf 3825606697) (lf 7181279307) (lf 64329148555315) (lf 10469212184))) (node (node (node (lf 95118293049483) (lf 136351656640566) (lf 95118293049483) (lf 95118293049483)) (lf 11879702673) (lf 16443482325) (lf 3326211)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 101167352037526) (lf 8389369933) (lf 3350935)) (node (lf 1368227) (lf 12953518240) (lf 128108608430249) (lf 3342701)) (node (lf 58827026571307) (lf 6241787981) (lf 66528306159701) (lf 16912449560)))) (node (node (node (node (lf 2617368583) (lf 12215148598) (lf 2617368583) (lf 2617368583)) (lf 1417261) (lf 183623811121166) (lf 9298262528114529304756)) (node (node (lf 79174434898054) (lf 133053792796736) (lf 79174434898054) (lf 79174434898054)) (lf 100617462112403) (lf 972895731106496662) (lf 3359007)) (node (lf 3959644179) (lf 106115288719529) (lf 193522637176912) (lf 3539279)) (node (lf 1026919682631073954) (lf 5839052807) (lf 129207784521898) (lf 3375485))) (node (node (node (lf 9740205152083657170950) (lf 16241680498) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 26941189349391) (lf 63228026183699) (lf 136904768684216)) (node (node (lf 7674638256168252833928) (lf 136353804124246) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094107701) (lf 136903762043081) (lf 3309867)) (node (lf 981886983818403986) (lf 1414163272303001626) (lf 1908965) (lf 3539291)) (node (lf 100617059360903) (lf 14564270279) (lf 9298226494919463764140) (lf 102264245534736))) (node (node (node (lf 11476770955) (lf 136351119769646) (lf 11476770955) (lf 11476770955)) (lf 35737416622097) (lf 6241853525) (lf 3129472)) (node (node (lf 14161436819) (lf 16644874360) (lf 14161436819) (lf 14161436819)) (lf 30239992635415) (lf 121510733373595) (lf 3424567)) (node (lf 19193348110) (lf 68723839311917) (lf 127558852591782) (lf 3539303)) (node (lf 11879653543) (lf 7181262859) (lf 1666395090623021106) (lf 12214255640))) (node (node (node (lf 918828892453707914) (lf 117660227125306) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751733905) (lf 1761367) (lf 3514795)) (node (lf 5838659591) (lf 31339772813337) (lf 121510733455517) (lf 3506497)) (node (lf 434211) (lf 581699) (lf 136904835670185) (lf 3391859)) (node (lf 58827026554891) (lf 14832738507) (lf 68727597867061) (lf 100066027552796))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x152247cc3c50729 0x1e9c34f48fb872e 0x1b1a47ec6f90d3f 0x24063ac88ff8f2e) (w 0x1be2481c4b90fdd 0x49c0ae49058f4e 0x2426466888d120f 0xdc4380c6810e01)) (q (w 0x240e48188e89217 0x1a9c1b8867f0dfd 0x243e0898348921b 0x1bf4488c7970f29) (w 0x24561b8862b1227 0x1b0a48bc52d0ab1 0x1e5c3a449198f4e 0x148448ec7951237))) (q (q (w 0x1a7c3a2491f8c5a 0x197a491c1611243 0x1e4a341c6830f4a 0x1e9c3a249258f4e) (w 0x24a63d387a4924f 0x1484495c65f0e8a 0x1ba63d386e8925b 0x153c497c67d0eb5)) (q (w 0x24ce0f082f49263 0x24a43c9493585f2 0x1b0a49bc65f1253 0x249436d46c3920a) (w 0x24e625c87e6924b 0x23e249dc2fb05e9 0xc5c3f8493d87fa 0x1aa634086a8927f)))) (q (q (q (w 0x1ec44a0c12702be 0x6ac12149438cbe 0x251e0f9834a928b 0x165a4a4c2450226) (w 0xaa41a3494b8bc2 0x253e3d7865e929b 0x1a924a8c6a70cfe 0x121a4a9c6c90ef6)) (q (w 0x3b417a4955872e 0x25660d082f892af 0x49c0af495b8a9e 0x257e0fe824492bb) (w 0x524b0c4a91259 0x1b4a4b1c17b055a 0x62c14c86ab0f36 0x259618382e28da7))) (q (q (w 0xeb24b3c2d10c41 0x9ac2e54969877a 0x944033859c92d7 0x25b6104826b0b5e) (w 0x57a4b7c95302bd 0x19f4352890f921e 0x3cc0b049718d92 0x25d616482ae92e7)) (q (w 0xdb419e86e90df1 0x25e6331835512ef 0x156a4bdc5ab0b91 0x181c2f6497d8382) (w 0x26062d5859692ff 0x23f61b788fd02c1 0x260e3d087a30e8d 0x524c2c5790c71))))) (q (q (q (q (w 0x1d343a54987905a 0x147c4c5c6ff1313 0x263e3bd871a931b 0x1c724c8c28106f5) (w 0x264e365871d8e9a 0x147a4cac67b0dbd 0x1e8c37d49979242 0x4d400a49998f42)) (q (w 0x1e9c39b41318262 0x1bba4cdc745026b 0x1e8c375499d8cfe 0x1cf24d0c6a1133f) (w 0x19ac43d499d933a 0x20c641880149347 0x524d2c8470029 0x208c00a4827904e))) (q (q (w 0xe1c33c870e9047 0x1eac32f49a78d6a 0x26ae0e0824e9353 0x1b224d6c98b06dd) (w 0x3c09f49af8cfa 0x1e9c36d413f8282 0xcfa4d8c6f90283 0x19fc37149b38512)) (q (w 0x26de35382e7136b 0x26e62a085430ca9 0x1a8c4ddc7970e59 0x1ca24dfc48b137b) (w 0x270e3c989c18f4e 0xba24e2c9950d45 0x1cca4e3c6a7136a 0x207c00a49c98d02)))) (q (q (q (w 0x1b243bd87ac903f 0x273612389cb8cbe 0xde2366c6810d99 0xc1c45f49cf84ce) (w 0xbe24e8c89310d2 0x14041ca49d38382 0x275e254887693ab 0x1e824ecc9c10e89)) (q (w 0x19fc35349db8f46 0x27760f1819e8cff 0x20b645b882d033d 0x195a4efc705070d) (w 0x278e2a089e18a86 0x211e4718847033d 0x19e60c586790d69 0xb061c382c10e1e))) (q (q (w 0x18f235ac06304a9 0x8b41a349e58c0e 0x182c4ee49e786ea 0x5dc31e863f0a86) (w 0x14f42a185ea93bb 0xd24034834693d3 0x27b6109824e93d7 0x122a4f7c2130b39)) (q (w 0x9d41ba49f19376 0x27d630385ea93e7 0x1c624fbc52d0b31 0x27ee3a289f98f4e) (w 0x27fe28f89fd883e 0x17c2500c7a30e71 0x15b44754a038a5a 0x281e3ac854c940b)))))) (q (q (q (q (q (w 0x18e2504c27510c1 0x263c3524a0b8c0e 0x19ee33d8a06941b 0x2282503c56d1171) (w 0x157a507c66b0cce 0x284e0db8a118ae2 0x272637289c90915 0x1b7a50ac66710ed)) (q (w 0x9ec1bc46df91fe 0x19f4352816091ff 0x26fc0b0467d8d92 0x285e0e0855e8d93) (w 0x205a50cc1c104a9 0x1e9250dc35506a6 0x241632f836f120a 0x287640983531115))) (q (q (w 0x287e3fe836110c1 0x2886408836111e1 0xd2a486c90d02c1 0x5235ac2110d6a) (w 0x199c4744a239036 0x14f42a185e8944b 0x19f633e8246944f 0x72a4b4c9690b9d)) (q (w 0xf1c2c041cb82ee 0x1eba514c5cd0b96 0x1a9e35387af8e9a 0xd1a515c95102c1) (w 0x150c31d4a2d853a 0xf2c2e74a2f8a7e 0x16742994a31878a 0x12a442f4a3380d6)))) (q (q (q (w 0x6541954a3590a2 0x664196432b865e 0x97c1b8432f8326 0x28e63cb8780946f) (w 0xa1a3bec7a70ef9 0x7840e44a3b83ca 0x193c4cc836c947b 0x29061448346947f)) (q (w 0xd22521c5410b7d 0xd2443f4a458592 0x29263cd866c948f 0x292e0c580070d56) (w 0x18aa0ffc1f703fe 0x17dc3164a4d8ac6 0x294625c862c949f 0x1f9a529c7a30efd))) (q (q (w 0x1b0c1b74a55860a 0x97c1aa8a57848a 0x19bc336800694b3 0x19be2fa85dc8cdb) (w 0x249617389250c5d 0x1b1252dc22d0439 0x29541b64a5d8f46 0xc1418387f494bf)) (q (w 0x7260bb81c894c3 0x298e44681fd10bd 0x2942340c6810de1 0x14f429846f1861a) (w 0x1ba43cf453182fa 0x1a4035859e94a3 0x7cc2d0859894cb 0xf1c2174a678c9a))))) (q (q (q (q (w 0x167a534c5cb0b9a 0xdc2535c06500ce 0x16ac2cc4a6d860e 0x29c62f9865894df) (w 0x1f9a539c5ab0ca9 0xa4c2ef4a75861a 0x275627e89d494ef 0x1dfa53cc2cd0cb1)) (q (w 0x13a4538477f94ba 0x29f63bd876a94f7 0x77c12846ed8dda 0x2a06149833e94ff) (w 0x1d9a541c1fd0b15 0x2a1e36e8a858f46 0x196a544c31f06e9 0x1e5c3b44a8b8b42))) (q (q (w 0xf340f847818f02 0x2a3e340833c951b 0x1572548c56f0b91 0x29743b34a938342) (w 0x29760d582e28ecf 0x173a54ac5a10b91 0x11dc32d4a9784ae 0x1c863cd87209533)) (q (w 0x158c2a44a9b8e0a 0x1c4e3cd8712953b 0x7c254fc6130cb1 0x22821e1c3c30782) (w 0x1e5c3ac4aa1861a 0x2a9623983949547 0x2a9e44d85250a9d 0x17242e681e90b01)))) (q (q (q (w 0x11d41e683949553 0xc3417b88649557 0x1b7c1214aad85f6 0x2abe1df83948dbf) (w 0x187a558c1930661 0x2ace31c863f05a2 0xca255ac34910f5 0x29f42c54ab783ca)) (q (w 0xbd40f081ca9573 0x5255ec2f91577 0x292438247db8fb6 0x292a382c387000e) (w 0x52524c28b0522 0x294419e418d831a 0x7941964a518c9e 0x18ea55fc37906ee))) (q (q (w 0xaa41a64ac18ac6 0x269e4d3818a9587 0x1952562c4750ca9 0x6ac45c4ac78c0e) (w 0x1b7e36f82e89593 0xe52297c53d0a5d 0x228a022c197008a 0xeaa565c6630cd6)) (q (w 0x26b428e4acd877e 0x14341c7850e935b 0x143e15482f88a1b 0x17a2567c2a90691) (w 0x12fc31c4ad188ee 0x7b431e4ad38afe 0x41400a4ad58c72 0x248428e4ad78206))))))) (q (q (q (q (q (q (w 0x57256dc15d15b3 0xaa42f84add81ea 0x2b863d186a095bf 0xd5419f89a102bd) (w 0x197c494862c95c7 0x1472572c5f51253 0x28043d44ae79256 0x2bae32f84cf15d3)) (q (w 0x1c12576c66309de 0x157a577c3d507ba 0x17a2578c3c7077a 0x26841a04af38a5a) (w 0x2bd64e281609343 0xd841b64af785ca 0x179430e4af98cca 0x102c2df4afb859a))) (q (q (w 0x2bf614085ca8b7f 0x148257fc56d0b9d 0x1ce2580c48b13b2 0x134c483873995c2) (w 0x10cc3824ae1824e 0x1eb432f4b038876 0x1d6c582c77b0f5b 0x2c1e2b185ce8eb7)) (q (w 0xc5c1b8862f04ae 0xf6c08c84d29613 0x172411a85be9617 0x1dec39d45bf8b9e) (w 0x16ec1ca476b8ed6 0x2c3e51885cb161b 0x1482588c2cd068d 0x10a40af8b139242)))) (q (q (q (w 0x45c0ae4b158112 0x3d425589be962f 0xa402549bf95ba 0x134a014c0bf017a) (w 0x29fc12a4b1989de 0x13444cd851c94ff 0x197c353815e9637 0x1e1258ec0990d4f)) (q (w 0x2c7e39e85d90e9a 0x17aa590c5b10b2d 0xd2c1574b238552 0x1882593c2cd164b) (w 0xbac0cf863f0b66 0x17c41668b270376 0xf04228855b0bd2 0x16641d58acd0716))) (q (q (w 0x16bc0cf4b278a5a 0x2ca2595c6111653 0xe5459585eb0542 0x78c0e3856f03c6) (w 0x215c40d85590ac2 0xd2c4254b2d8a5a 0x1e9c39b8b19024e 0x199c277864b0f3e)) (q (w 0x1824306885f10c2 0xe942f483950be6 0x214c5968b270932 0xfa41f3806b0b42) (w 0x206c2cf859907a6 0x1cde007852d10ae 0x17c410b8611055d 0x206c29687370bd2))))) (q (q (q (q (w 0x3cc3ee4b27801e 0x2cbe14485ec965b 0x2cc629089fb0831 0x26d617289b50e61) (w 0x1cc28e84f10ff9 0x1e9c03787bb0e8a 0x2bdc36d80810112 0x17b42c8828905ca)) (q (w 0x127c25084750bd2 0x17cc59746db81e6 0x1e4c371862d05ca 0x1ca439887a70e9a) (w 0x21441ce84af0916 0x3c08380f30db6 0x1f741868b2710b2 0x271417246db9092))) (q (q (w 0x2cbe2d58860938b 0x1b6a599c2851099 0x1b6e4298b27075a 0x18f456a82c91651) (w 0x18ec17d82e4966b 0x1b8c3ae85490ac6 0x2cde24587310e9a 0x1f7259cc2891092)) (q (w 0x21441ce8b3901ee 0x148c59a84a1097a 0x206c30485e90bda 0x2ce642c884910ae) (w 0x147259dc661165d 0x404245872d1236 0x2144274839d146a 0x2cec36d851109ce)))) (q (q (q (w 0x2c9c42c8b3910be 0x26f40b046db9092 0x212a59cc4891237 0x198c5974b3d869a) (w 0x2d06250892c967f 0x17b2589cb1302b9 0x2d0e30484bd166a 0x2cb45a2c95102b9)) (q (w 0x1f7407b8b36968f 0x17b41448b350942 0x216442b881b0c12 0x2d1c4244b379092) (w 0x2cda5a3c6db0226 0x217c5a18851073a 0x167c2918b471676 0x2c9c42c86db00d2))) (q (q (w 0x1ba36dc8571036 0x1eec04087fd00e6 0x2b9c58a815f09e2 0x17a409389510b22) (w 0x127c56784751096 0x2b0a037c51110a6 0x12840374b27842e 0x49c0ae80ed093e)) (q (w 0x214c59389511096 0x1be36d83ad0a22 0x6ec59bc5710ab5 0x83c308819f168f) (w 0x206c29687370bd2 0x109c290473790ae 0x1e9c1c387451693 0x1bdc3d284ed0e1e)))))) (q (q (q (q (q (w 0x1c33b865f15ce 0x12843ee80f101de 0x206442780ed093e 0x1444429845710aa) (w 0x2d3625c851c9697 0x1bc0898b4b1689 0x1b6c39b804d075a 0x2b9c2778b2e80df)) (q (w 0x11cc2738512965f 0x206c30485ed166a 0x144a5a5c06f10ae 0x13a45734b4f898a) (w 0x2d3c5a8c85309ce 0x2d2e0378b4b146a 0xe7408989bf0fb9 0x21445a5873710b2))) (q (q (w 0x1be59f86db00de 0x1e8c36dc7a90cbd 0x2d123d0c7a10e6f 0x5543fe47a9824e) (w 0x1e9c3cf864b09e6 0x218459d865f0f4a 0x183423d847710be 0x214c2f485f30c12)) (q (w 0xfa4030806b0b1e 0x28aa037c5a100de 0x1ebc39843e98102 0x2d2e24587af8cbe) (w 0x1f7407b8b53873a 0x14b459a88590942 0x2d0c2f485ed10a2 0x2d5640d88570c12)))) (q (q (q (w 0x258c2f885910699 0x241c0ae884b0226 0x14444298b2d12a2 0x2cbc5a84b2d80de) (w 0x13e45734b51946a 0x214c09887fd16af 0x218440d8a35169e 0x2d4406d85ed0c1a)) (q (w 0x206c0378015165a 0x8c410c413196aa 0x2d462f8859f12c6 0x2b5c5aac3ad093d) (w 0x12bc398848a95af 0x3b44a787dd0e9a 0x206c00a82ab01c2 0x38406a8abc81c3))) (q (q (w 0x217c56b8851073a 0x17b423a860908f6 0x2cfc09888490556 0x545a8852d10b2) (w 0x27c2070c81b00de 0x197c3d58a350202 0x21645968851073a 0x206c00a82ab1092)) (q (w 0x17c4304885f1676 0x1bc070858f0bd2 0x15840f18b2a8263 0x4c428883ab0ab2) (w 0x3842c785e907d6 0xe3c42b881b00de 0x139c08989be80df 0x21441ce8b4f10a6))))) (q (q (q (q (w 0x17b459a84730fba 0x215c40d86091686 0x3d43ee40e190b2 0x27c659788528263) (w 0x27c456bc4b90fb9 0x1e8432549f18a22 0xe1a597c4ef165b 0x6e40cf470f8e1e)) (q (w 0xbec07682f70b5e 0x1e4c396862d0916 0x1e943d587a70f2e 0x206c2f986110cbe) (w 0x4c42454b4390ae 0x197c3d587970e5a 0x2d3e25787dc8e5b 0x27c4428839d0e5a))) (q (q (w 0x38642c80e110be 0x217a4f8c38f07d5 0x2c942f486091686 0x1394428839d146a) (w 0x184430489f10a22 0x163c2c985e90be2 0x2440d885901c2 0x2cda070c06f0016)) (q (w 0x2caa272c19f037a 0x17a430884e50326 0x2cfc07044e58a5a 0x215c40d806f09ca) (w 0x3863ad854880df 0x18f2272cad51651 0x266432849f192ea 0x2c9604081609333)))) (q (q (q (w 0x1f724c1c9830c95 0x1d343984b298956 0x2cde0808b4a9657 0x1ec259fc4230831) (w 0x2d0e32f83430d02 0x2be63a7870115f1 0x1ec4372c7030dc9 0x21325a8c65f05ca)) (q (w 0xb2431e4b599612 0x2d761a3884a96b7 0x18fa5afc28106e9 0xe743964b618646) (w 0x72a5b1c4a10e5b 0x2d9617982f5006a 0x1bc5b3c5ad0729 0x128428c406f90ae))) (q (q (w 0x2d761aa8b5c96d3 0x18ba5b5c10102b9 0xc5c3ee4b6d926e 0x2d3e5a7848696df) (w 0x2d3a5b8c1e505ed 0x3823d7c85f0f5e 0x2cd42b185eb0a46 0x206c1ce87af0c72)) (q (w 0x2144237846b0862 0x215c2d68395088e 0x13923d7c85900de 0x217c426863d064a) (w 0x11bc3d78b3b0cca 0x16b4430839508d6 0x1bc42b881b0b56 0x1ebe0f0863e89cb)))))))) (q (q (q (q (q (q (q (w 0x167a59ac5750ab6 0x6ec2ad4b3b8432 0x17aa5b9c575169f 0xe1a5bac60b0542) (w 0xe41d547098e12 0x2de62ac8b778ab6 0xd04375c7370dd5 0x2dee2b686388e6f)) (q (w 0x158259dc3eb1675 0x2cec00483ab038e 0x15c40cf82a10546 0x11bc2f5852d16f2) (w 0x16b41ca8449088e 0x1bc42b881b0b5e 0xbd2037c4e50a5a 0x49c1a144e58c6a))) (q (q (w 0x1e9c3a2851e9677 0x2dfe1cb849e96fb 0x2df632f8b7d0f49 0x12845734b8189de) (w 0x193a5c2c4e91707 0xa842f64b878be6 0x49c2694b898c16 0x122c4ec85189717)) (q (w 0x1c36386838693b3 0x17a42f882cd0c41 0x2e3e2748654971b 0x15aa5c8c42b0b99) (w 0x2e4e2a4854f03aa 0x27c25cac6070cad 0x198c57349f18942 0x2e544308b9789de)))) (q (q (q (w 0x27ec28f4b9980de 0x27ee2148089083a 0x9f42ce87bb07a6 0x17342bd819f045a) (w 0x2e6e42b881b0b92 0x2e6c3058b5b0bd9 0x2e642508b810846 0x2e5443084ef0cc6)) (q (w 0x199c5c04b5b80de 0x196c4304b9990be 0x2bba5cccb99173b 0x1594011843b0866) (w 0x15242a78419090e 0x1e9c3ae87190e52 0x27643a587450e9a 0x1c661ce86670a32))) (q (q (w 0x2aa421184051731 0x215c1ca806f16b6 0x3862b180e08e53 0x1a940af474b8b92) (w 0x107c4ecc71b0ef6 0x1eec0898b5b8112 0x108c202842b09ce 0x21441ce86630e96)) (q (w 0x148c5ca88610a22 0xe1a3a5c3e50b2e 0x27f42904a9b9536 0x199c1ce87bb0112) (w 0x2144211842b0952 0x1d2c42f85111552 0x215c1ca872910a6 0x1cf2394c85900de))))) (q (q (q (q (w 0x108c5c0473d8e9a 0x1bc2778b9b0e97 0x17b425e863d0592 0x195a4fec7290c12) (w 0x2e66394860900de 0x2e64430866313f9 0xa8c15289f093fb 0x8b40cf8ae71712)) (q (w 0x108c2e485cd0af6 0x17b442b881b1702 0x108c5b442a589de 0x15242b185c90c72) (w 0x1e9c3cb87450eb2 0x2b9c24087a50f56 0xf4c277865f15da 0x148c03782a50b3a))) (q (q (w 0x214439486090bd2 0x2182152c85913fa 0x1bc15287598cae 0x1d62152c7290c12) (w 0x2c023acc6090cc6 0x1d7454e47a581ea 0x1cc4211874d0b92 0x1f7407a848b1602)) (q (w 0x38431c47318942 0x1444428839d0e62 0x148c3ac82a510a6 0x216403786090bd2) (w 0x13f432a40e18e52 0x1cc657c851c854b 0x16642cb806d07d5 0x1d765b7884c8eb3)))) (q (q (q (w 0x2182375c6eb067d 0x1e9e27484ef0caa 0x215440c884f0e32 0x148449387568e33) (w 0x21642e585630a92 0xa8408088488eaf 0xa0c13e819f1602 0x2aa4211842f0eae)) (q (w 0x215c40d839d146a 0x217c3338859071e 0x17a429185ed10a2 0x1eae037872901c2) (w 0x2cc238dcb050e35 0x67a493c59707a6 0x148c3ab828304fa 0x2aa4211842f124e))) (q (q (w 0x216442b881b073a 0x21443d58611146a 0x1ca41c7885f0cce 0x2df2308c0e100de) (w 0x218432a875789d2 0x215c55484231702 0x2aa23d5c85f0cce 0x1eac30688610e96)) (q (w 0x199c308851110a6 0x215c39480e110be 0x2ba426840e180de 0x7b41ba46118cbe) (w 0x1d2e2b185ca8e53 0x18a23d5c39d0831 0x217c5bc8a350ac6 0x17342118520924f)))))) (q (q (q (q (q (w 0x1e5c11689f18e92 0x249c2b88795033e 0xfac2888b79146a 0x206c03682cd10ae) (w 0x17a42f9838f0c12 0x14b42cb89f70be2 0x29423cac0e100de 0xdd4425884d06aa)) (q (w 0x18cc0cf822d041a 0x7cc42b881b0aea 0x27f616682890be6 0x5459a82ab038d) (w 0x156c5bc8039092a 0x2e3427789fd0ab2 0x1b42f4865b10c2 0xffc40d89f70be2))) (q (q (w 0x1e541ca83e510a6 0x1bc296859710ae 0x15b42e4479581c2 0x217c30388609037) (w 0x17a43ca86670cc6 0x28aa070c0e10a5a 0x2240af47958112 0xbd401a82f293fb)) (q (w 0x2566076895894a3 0x14ba54ec3210c79 0x5ec15a452f82fa 0x71e0bb81c6856b) (w 0x187a30ec5430c39 0x5f4299461f8a86 0xace0bd82b28a67 0x87210cc1790431)))) (q (q (q (w 0x5e410d421d82f2 0x7360bb81cc8437 0xac230dc5430c35 0x5ec15742b182f6) (w 0x259e2a18966855f 0x1602310c5430c41 0x5ec4ba45818a7e 0x28f60bb8a3c92eb)) (q (w 0x296a555c5431555 0x150c57d4a5b82f2 0x80e0b8820295d3 0x180a2b4c5370ad1) (w 0x19ac29046038a76 0xe8e1bf83a295f3 0x15aa1f1c38107c5 0x14ec302456b8a6e))) (q (q (w 0x180629d86008c0b 0xa6214dc1730535 0x5cc14b429982e6 0x6b60b781ac852f) (w 0x169a2d4c5390b51 0xe0c22245a78a72 0x11061c18440888b 0x802221c3830885)) (q (w 0x5bc0d8420182e2 0x6be0b781ae8363 0x149a294c1750a51 0x5d4295452782ea) (w 0x1bc633386f08a57 0x1b4a57dca75117d 0xc5c55646d382e6 0x28ce0be8a32955b))))) (q (q (q (q (w 0x2bba0ffc17103fd 0x19ac4d64aef8702 0x2c0e1c18b02935b 0x1a33ac675000d) (w 0x19c400346778cee 0x1e33980068ce3 0x62a339c6ab0315 0x1abc0c546ab8d5a)) (q (w 0x1abe358818a8d5b 0xe1a0c5c6b30315 0x1c2c1c346b18e0e 0x197e3d8865e870f) (w 0x1a4234dc7a30d35 0x1dec34546918f2e 0x1a4e3a686928d17 0x1a5234ec74d0d39))) (q (q (w 0x1e6c3a846958e06 0x1c0e3cd87108d67 0x1ac2355c79d0d55 0x1e4433846b18f3a) (w 0x1ab63c886ac8ce3 0x1a383c7910e11 0x1de435740078ef2 0xe1e3bc83868d5f)) (q (w 0x19d2384c7430e49 0x1d0c38646758e86 0x1a1637b86848e17 0x1a62343c6f70d0d) (w 0x1bdc35d46998dee 0x1b0637b86c08d77 0x1b9a36cc6f70db1 0x1bdc37a46e78dee)))) (q (q (q (w 0x19de37b86768deb 0x520bbc1770029 0x5f400a41918322 0x5e60bc801482fb) (w 0x520bdc17b0029 0x20a400a418f831e 0x1c3641a80148def 0x52388c8370029)) (q (w 0x1fec00a4725907e 0x1d3642180148e87 0x523a8c83b0029 0x340cf40158f72) (w 0x46008819e801b 0x14a2009c013033d 0xe14293419f870a 0x14a61c2852a8a4f))) (q (q (w 0x149a0cfc535033d 0x14d429445278a6a 0x14ae29e85328a53 0x28ca299c46f15d1) (w 0x198c5c0477980d2 0x1e461ed87aa8ef7 0x8d40c985810b9d 0x25d23cbcaa91486)) (q (w 0x37c2f5479b85da 0x44006817a8f3b 0x17a43ce84508f47 0x1eae0798b508f3b) (w 0x1ec609383db09a9 0x2baa3dcca010db5 0x102c2e647fb87b6 0x15942b389a69053))))))) (q (q (q (q (q (q (w 0x20d631983748acb 0x1be241bc0690435 0x1ce40af483b8d06 0x210e33a86d6907f) (w 0x582519c75d0c5d 0x2c1607a8ae98112 0x2b42598c5b71551 0x11bc2f84ad188da)) (q (w 0x1cf45854b698bd6 0x8d45214b6f929e 0x13525ccc5c90b9e 0x3ec33b4b9b8e72) (w 0x19e25cfc16101fe 0x18245bd4ba186be 0xe7c1cc87049747 0x2e9e2918586974b))) (q (q (w 0xdba5d4c83b06e1 0x36422849999332 0x67c33b87549757 0x2ebe38d841c975b) (w 0x18ba4aac43112a9 0x95c2b183711226 0x1c9a489c5cd0b92 0x345114bb18cee)) (q (w 0x17b25d9c0110026 0x1aa40b04bb58862 0x2ede2c380890ede 0x143c17a81bb0661) (w 0x27664ec841c9773 0xc344944bbb8112 0x2efe3dc84d2977b 0x2f0631d855305e5)))) (q (q (q (w 0x24ea5e1c56d0b7d 0x95c4cc493b8512 0x15b42e485cf0b42 0x2f1617d83749333) (w 0x2b725e3c1df05e5 0x107a5e4c7dd0226 0x2bba042c0850742 0x13442698bcb887e)) (q (w 0x2f3e3d0864e979b 0x2d125e8c5a10c95 0xc9c5d94bd381e6 0xdb25eac857064a) (w 0x2dc1bc4bd79076 0x11ec0a840b782a6 0x44c08c86590ffa 0x2f6e4de815a97b3))) (q (q (w 0x5da5eec0ed1689 0x1c2c3b14bdf8062 0x2f8e2d5875897c3 0x2f962d3870b0ee9) (w 0x2243534be78456 0x1aac3b0856897d3 0x244437c8b0897d7 0x2de25f6c6a30d3e)) (q (w 0x16bc2e54bef8ada 0x2fce2f9863c97e3 0x24125fac64f05f6 0x13cc2684bf786aa) (w 0x2c7c2674bf98232 0x2fee2748658963f 0x196a5fec3ff0b2d 0x30062db8bff89d2))))) (q (q (q (q (w 0x2b9a601c0810841 0x15142b44c059802 0x1ac42f487610a5e 0x133c1db84250862) (w 0x115c3068bfb0a32 0x18a40ee8c05072a 0x24a44888a011312 0xf6c4d486db129e)) (q (w 0x213c42a885710b6 0x2baa602c85d10a6 0x108c38c4aeb87a6 0x14b42f088591552) (w 0x1bc42f88570a46 0x2ffc575471981c2 0x38421887190b2e 0x214c42f8c0500de))) (q (q (w 0x16a2602c85110ba 0x1634603c5870446 0x1c1c29187731813 0x10cc21384250bd2) (w 0x29ec26785190862 0x253c5008a851312 0x213c42a83db0db6 0x1d62605c5f310c2)) (q (w 0x1bc38c8a7317fa 0x30142f98c0b10b6 0x2174430885310a2 0x30162db865a8e33) (w 0x1e9c2f485a1174d 0x30041ca860d088e 0xa143ae4c0d90ae 0x18342f44c0f8ba2)))) (q (q (q (w 0x16dc2c383950a46 0x10a43dd8c0f0b42 0x133c28c84310846 0x26243148563181a) (w 0x24a44888a01150a 0x215c4d486db129e 0x215c5d94c0d87b6 0xe5430686589767)) (q (w 0x215c2748c01181f 0x30462db86569803 0x1094221ca9b0885 0x134c28c80cd084e) (w 0x1db439e8989099e 0x2172609c5a10b0e 0x10145394c0d981a 0x305629685e11552))) (q (q (w 0x2ffc60a8aeb0b2d 0x3842188447072a 0x215c606885b00de 0x195a575c85d10be) (w 0x216c29183db1826 0x115c22380e10bd2 0x17cc6008c11072a 0x215c38c847f15d6)) (q (w 0x2184429884f10aa 0x31c33b471990ba 0xf6c2c584d500ae 0x133c208851895d7) (w 0x26ec5008989090e 0x30364d486db129e 0x14c608c0950e09 0xe5c20c8421084e)))))) (q (q (q (q (q (w 0x175431485630ab2 0x21645ec84d5087e 0x161c2c583950a4a 0x215442b85a10b6e) (w 0x14ac1ed8819109e 0x16ac42d85d30b06 0x2804542871d17fe 0x26a436d894f1222)) (q (w 0x13ac27684e910be 0x18a40ee856897b3 0x175460ac9291827 0x30244d489110a4a) (w 0x1ac438387610ee6 0x2a141ed87fb086e 0x158c5194c098db6 0x16ac2e685c9050a))) (q (q (w 0x10a43dd8c0910b6 0x14642118427084a 0x26a44a789111312 0x217c430884f10aa) (w 0x161a519c86117b2 0x16ac42d83db0a4a 0x10e46064bd98b42 0x214c51987189813)) (q (w 0x141428383948e33 0x4643fe865b1467 0xf4c2674c0d90ae 0x14b42188c178b2e) (w 0x2b5c38c4c1981c2 0x19e43bb471990be 0x2b162398ac49837 0x62a60ec27d1765)))) (q (q (q (w 0x8ac2d34c1f83a2 0x2f32610c64b0c9e 0x169a5e6c15f003a 0x15bc2ac47738ee6) (w 0x19da612c3a51847 0x2b5c42f4c27812a 0xd22615cae71853 0x10c42684c2d859a)) (q (w 0x49c5e68906985f 0x30c61428378979b 0x1eec0b28b590fb9 0x1c6429084230852) (w 0x2f642958859184a 0x21842e984c50b56 0x1c6642f894f1312 0x2cce2e68b091665))) (q (q (w 0x1c6643087190cb5 0x16842d58aeb10b5 0x1f72575c819109e 0x108c21487bb1666) (w 0xe643878aeb0a42 0x10e42448487073e 0x2444542871910a2 0x2cac39e89890e02)) (q (w 0x253c32f89a90db6 0x13a442f884f10aa 0x13c43fe84eb09da 0x30a461584ef10c2) (w 0x2bae1d285588e33 0x3092599c3890eb1 0xef42e44b598a5a 0xf1c2e54bd98782))))) (q (q (q (q (w 0x2d640374c338b9a 0x30d61b8884c96b3 0xdc261bc257050a 0x2ccc60c4c3984ae) (w 0x173a599c4c50a5a 0x16dc4304c19850a 0x115c22e83950c96 0x2e3261dc5a110ae)) (q (w 0x742104c3d8a5a 0x165a1cfc39f0916 0xb0c3014c3f8a5a 0x111c2f44c418c5e) (w 0x148c6128c009887 0x2d6442d83db0b0e 0x2d6627788610b42 0x196a600c1bb0abd))) (q (q (w 0x13a436d8a8516b2 0x1c6442e84ef10c2 0x18346214b599856 0x310662086289887) (w 0x2184622ca711251 0x594142837c988f 0x311c17d875d06fb 0x151c20c84290f76)) (q (w 0xebc1c3878b1882 0xf6c2c38c43072a 0x16ac2db885b0a5e 0x213c42a88570b42) (w 0x13ac27684e910ba 0x13bc43084f10ffa 0x1b6c54289a91222 0x196c42c894f0e3a)))) (q (q (q (w 0x2184274885f16b2 0x30a438c8c2b09de 0xebc60589268a8f 0x148c0cf87530e16) (w 0x16ac42d83db0b0e 0x13b442788550b42 0x2174277886109d6 0x30a42a3885110b2)) (q (w 0x26a448887191856 0x13a432d86db150a 0xebe61584ef10c2 0x16842d5858b10b5) (w 0x109c58180530cb6 0x131c1cf84190842 0x26ec542871d090e 0xe744d486db129e))) (q (q (w 0x21542a38851075e 0x218427684e91032 0xebe6148c2b09de 0x1062263c60f0bd5) (w 0x19da2a3c3f707e6 0x107c20c8055003a 0x28d439688508e33 0x77430189288e5b)) (q (w 0x1e3462085690302 0x2444358870b0ec2 0x2e9c2ac475d9352 0x121c2b783970822) (w 0x1d7422b845b072a 0x2164427885510ae 0x1b6c54289a91376 0xd7418a818a8f17))))))))) (q (q (q (q (q (q (q (q (w 0x2ecc1b78371056e 0x95c1428283109a 0x18a23fec81910aa 0x1ff42e7856314e2) (w 0x1c1c385874109f6 0x1eec274884f10aa 0xe5c2ac47fd8c86 0x116c1ca84870ade)) (q (w 0x174c29587fd08ae 0x16ac2db885b0f16 0x216442b86430b72 0x24444dd865f0e02) (w 0x116e21185a11352 0x2e6461e8955122d 0x1e2e1c4838b0ade 0x121c24580c90889))) (q (q (w 0x216c2c384110ffb 0x21740cf878b00de 0x108c2d0885910ae 0x17d46098ae48f17) (w 0x1d843a987210f16 0x13d4358870b13be 0x1094214845b10c2 0x217c4278855084e)) (q (w 0x1cb451a8851075e 0x2a144d489111376 0x1c64393445b8db6 0x121c24580c9088a) (w 0x1bc2b789168f17 0x28d422d8520924f 0x216a22dc94f1312 0xe5c20889270b0e)))) (q (q (q (w 0x1d4c390819f0ffa 0x2154213870b13be 0x21742d08859109e 0x2556213870a924f) (w 0x2d6621383990f15 0x18a4426864906dd 0x17342b18257050a 0x108c21487bb0b92)) (q (w 0x26a4488865f0e02 0x26a44888c14974f 0x1d745d385209817 0x1c745ac898910aa) (w 0x20644d489bb129e 0xfdc290475d909e 0x1d764a789890eba 0x2d2435887611815))) (q (q (w 0x196c43084f70bea 0x217c42788550eba 0x28d442884e9075e 0x116c4a789890e5a) (w 0x1cb427a8b9c8e5b 0x1ff222dc4e908b6 0x1124070472d9536 0xde23aec857072a)) (q (w 0x1d0427d4a3582ca 0x10c42f444fb8e0e 0x176406784408e0f 0xf942cb47418bb6) (w 0x1541f14a9b8b5a 0x214a5acc41f0832 0x116c1d78b9d8a22 0x116e209815e875f))))) (q (q (q (q (w 0x14721d7c3af15cd 0x30825d3c36d1316 0xeba3bac70b0eea 0x10721d7c85f15ae) (w 0xf042ad4ad787a6 0xd4c4d64c0b8ac2 0x304e27c851c935b 0x252e2d5894b14e5)) (q (w 0x1d6260ac08f0e09 0x30862968c3f07fe 0x30a61e283cb12f5 0x85c615c1330695) (w 0x310609384d4987b 0x121a623c39d090d 0x189c3274c498862 0x3136106834a9897))) (q (q (w 0x313e1c4856f1731 0x31463508a0117f1 0xbca629c5f31251 0x2ca42904c558552) (w 0x316617d836c98af 0xbec62dc5f30c75 0x1c044ed836d0c9e 0x108c28f874f0e8e)) (q (w 0x196a4ccc56d1332 0xc841ba4c5d8b56 0x1916322858698bf 0x71a630c2850b99) (w 0x318e2ad85590072 0xbe417b82c90569 0xbec250863c98cb 0x1742633c36d15ce)))) (q (q (q (w 0x18fc32982fb186e 0xbec1b84c378c72 0x1eec2bc8c3698d3 0x2b9c21184290942) (w 0x26241d784e90a3e 0x30de32f8701129e 0x17240f28c1d085d 0x12842904c6b8b96)) (q (w 0x10f407d848c98db 0x31c62bc839498df 0x109c60ac4251829 0x121c20c8421086a) (w 0xe7e1ce839f18de 0x31ce25f84bd0729 0x26fa575c57315d5 0x44c3ee855f072e))) (q (q (w 0x163c5d984e703c2 0x11bc5bc8c6b0b5e 0x18fc30b838b071e 0x215c2b68b7b1566) (w 0x128c28c47dd90a2 0xa4c4254c7589ea 0xc845ea8849189a 0x14443ee83ae98ef)) (q (w 0xefc5bc47dd90a6 0x1c046344c798ab2 0xa143a7863b109a 0x24f4217852108ea) (w 0x172412b8423078a 0x215c1f2858f0b96 0x2c4a634c4a1075e 0x18ea63dc4e70226)))))) (q (q (q (q (q (w 0x2be42f9884d18ee 0x294c3a485d90bbe 0x138c244872b1376 0x21440988c7b0862) (w 0x15b4250885d0a22 0x2d74166863a8263 0x21341b8836f05f6 0xa142c887011766)) (q (w 0x197c12b827d0506 0x10a457f85c90f76 0x148c63481310846 0xebc430856d18f2) (w 0x4c642987dd0a22 0x1084251808f1821 0x109c1ce8c6f073e 0x1c5c1f1439f884a))) (q (q (w 0x104c0af8059173e 0x213c42a8425073e 0x144442885831032 0x13dc28f472b90a6) (w 0x254338871516b2 0x213c395841f011e 0xe7463785831032 0x2624429851110a2)) (q (w 0x253c4dd898f0cfe 0x1c5642c89a90f5a 0x4c6430885d0262 0x287c27f8b831565) (w 0x1eec142884d1332 0x215c21184290b9e 0xebc2b684e910c2 0x2dec23b8ab289ff)))) (q (q (q (w 0x2f5461a472b8ada 0x28c431d825705f6 0x16bc32583950be6 0x13a442b85a10816) (w 0x101447c47dd88e6 0x1f742e448f988e6 0x1d1c38089db11f2 0x1cac25085190e9e)) (q (w 0x218442b856d09fe 0x2aca27fc3af09d2 0x1c523eec38b0af2 0x2174430813109fe) (w 0x16cc32d413190a6 0x1c562d8839489ff 0x213250fcc5d0261 0x7941b88bb304f6))) (q (q (w 0x2d7617d8c3304ae 0x287c608cc3713a9 0x4c642988570262 0x15b43ee851116f1) (w 0x30d61aa836c943f 0x287e1d78857143d 0x31e261bc35506dd 0x31a61d7856d0a22)) (q (w 0x212a50fc52b143e 0x16243268347066a 0xa242d08a430462 0x185c2f985db18d6) (w 0x2acc31c863f071e 0x1f74430885b10ba 0x14444284c7790ae 0x158c2a4839d18f7))))) (q (q (q (q (w 0x1e7c29283af18ee 0x26a451c8aa30d06 0x287c42c86db150a 0x1d0263bc85b10ba) (w 0x2e4c1ce84110c8a 0x1c2c4ef87630e42 0x2b9c213842509ea 0x1a0c3a285250a42)) (q (w 0x2a144d48a391546 0x216463b84a10db6 0x213c42a8861143e 0x214c42e83af0c46) (w 0x2de2322c13110b6 0x2ecc2dc851116ba 0x2dec59a863f0c2a 0xe7c20c47418ada))) (q (q (w 0xe7e1ce8b2b0e3a 0xe7c1e98bc909cd 0x18e42f985d90862 0x21541ce85490ac6) (w 0x31ec33f8819109e 0x28e4551894f075e 0x1d0442c85251352 0x191434186f9075e)) (q (w 0x214c098885b0a56 0xc7431d464590ba 0x19d435c47418c2a 0xf7c0ea8023035a) (w 0x153c6378b370916 0x21541ce839f0a92 0x2cac2928819109e 0x253c4d48aa318f6)))) (q (q (q (w 0x19142508c6910b2 0x216c295885310ba 0x2e0c63b41ad8262 0x4c40d68c1109d2) (w 0x2c82098c85310ae 0x185432c41ad87ca 0xe7e2d8865a83ab 0xd1c1a580db0565)) (q (w 0xe2c1e38ab28c8b 0x26a451c85d8943f 0x21745948c089643 0x2cde098886109de) (w 0x185c1c78bd118d5 0x2acc31f8bc98be6 0x218442b856d16f6 0x302615382f897a3))) (q (q (w 0x1e845e84c118206 0x218427788570fba 0x18f23d0c3af0262 0xa741a44bd1863a) (w 0x31be0898b4498d3 0xb24424834901e6 0x2b5425d8bb3063a 0x17cc39a884b0c7a)) (q (w 0x1dd43588bcd0b5e 0x21541c784570eb2 0xebc3118819109e 0x1a0c3cf8583098a) (w 0x4c44a7873d0cfe 0x2fcc3ba484b90ba 0x2bb41b8843705f6 0x95c14283d3109a))))))) (q (q (q (q (q (q (w 0xe542d685cd0b2e 0x215442b8b971096 0x108c2778583109e 0x1e7c37c8425084e) (w 0x10a43dd885d0d06 0x1f7409883af1702 0x215c59b87a10a62 0x2eca3bac861075e)) (q (w 0x262c5ae47a1966a 0x108c2028c6b0a3e 0x1724274863f0c2a 0x16ac62e856d16f6) (w 0x2d82425c775075e 0x79431f4b378aea 0x2f362d5857b0b96 0x8b45f9c6151765))) (q (q (w 0xff41ff85cd14e6 0x2f342cb87590b32 0x1dd442585310b56 0x1dd609884c5075e) (w 0xe6c02b85a30e09 0x15242c685870742 0x2c642b688590a4a 0x10fc39e8aa3150a)) (q (w 0x253c4d486db086e 0x206442788550ff6 0x216c1ed885d075e 0x212e2b1813109de) (w 0x18e431f838b1791 0x215c341879f1566 0x212c09884ef075e 0xeba559c77510c2)))) (q (q (q (w 0x16845ff4bc98ada 0x49c1004c6b8b0e 0x10fc02b86750d7e 0x88c63587fb09a6) (w 0x15242c685870742 0x2a145e488590a4a 0x26a436d873d1546 0x217440c884f129e)) (q (w 0x4c43ba885b07b6 0x134a111c5631566 0x16e43d04c0d981a 0x18e430a8bff0f43) (w 0x21642928c6a97ff 0x217436d8a8517fe 0x1dd442d83db0a56 0x88c1d78ab30262))) (q (q (w 0x2bac3d08c0c97ff 0x1fec39e843910a2 0xf6c295885d129e 0x2ffc098877510b6) (w 0xebc11186390c2a 0xcec59e47a19566 0x18e42f985db0512 0x134c2c6811303e6)) (q (w 0x1b6c39e8a39150a 0x2164292894f1352 0xebc1118bff0f42 0x1dd442d83db10ba) (w 0x10dc5e542238262 0x10de2508b968677 0x31723bac1310446 0x88c42b897b11f2))))) (q (q (q (q (w 0x1e863ba88611792 0x173a559c42312f5 0xdc5664b3d8846 0x2f2e24a8558959b) (w 0x2f243d0852b18f2 0x1e9c28e47a18446 0x128442b8c730b62 0x18c409886830e8a)) (q (w 0xebc111877510c2 0x1e9e21c8c468b63 0x14944308c6b0a39 0x16c442d884b07b6) (w 0x1b6c54286830e8a 0x253c59587a710a2 0x4c425087a110b2 0x14822d8c22310ba))) (q (q (w 0x1d143ba88611566 0x16c411184a10d06 0x31ac5c182228b63 0xf6c292877510c2) (w 0x1b6c54285b110b6 0x217409887a110b2 0x88e51c89a88263 0xefc63c849101c1)) (q (w 0x17aa248c9170a5a 0x108c2e644e589ca 0x1dd63058bd08b63 0xaa43d0c20d068d) (w 0x212e1aa89988f4f 0x572559c3c5189d 0xe3c2604bff81e6 0x313e0758154981b)))) (q (q (q (w 0x165a635c4371739 0x1cbc49785490a46 0x30fc42c839d090e 0x1bc3ae843107ca) (w 0x17a23aec85301c2 0x2164297839d1892 0x1d744a78b2b0ada 0xebc2b183cb0c62)) (q (w 0x214409884370942 0xa8c2f6475d98d6 0x2d8c42c4c498c16 0x31ac42881310922) (w 0x30ec24344918eba 0x249c2c384f50822 0x108c21285c90b42 0x2acc63c852318da))) (q (q (w 0x214425085d310b2 0x1e2a559c85b10c2 0x13d43964b6398ea 0x2d8c213842515ce) (w 0x2cac5428ab3073a 0x1b6c3a2879f0e3a 0x1d742488683129e 0x218421b8c6b10a2)) (q (w 0x174c40c884f10aa 0x2e0a21bc4a10262 0x4c421b860717f6 0x108c54a4437875e) (w 0x1d143cf85190c96 0x17cc341849189de 0x10dc1d7856d16f6 0x109c1d884188ebb)))))) (q (q (q (q (q (w 0x2c6422c80cd0886 0x216c1ed87fb0b46 0x17cc32585a11666 0x1e7c38e873d0c72) (w 0x213c42a8683129e 0x10dc1d781310ba6 0x1d765e4875d09de 0x1c1e29787070ff5)) (q (w 0x104428f4a9590b6 0xf4c2cb85230a92 0x3840378431099e 0xebc0988579152a) (w 0x1cf4341874509de 0x21644d48aa3129e 0x1be2b188610eba 0x38421885e1182d))) (q (q (w 0x110c2138b8081c3 0x1fec58c8459019a 0xfbc070885b07b6 0x192c2d08579072a) (w 0x215c03785f30c12 0x4c42e9884f10aa 0x1a0c3cf84ef075e 0x21845cb894f0e7a)) (q (w 0x13bc5ae80e080df 0x1d7609883af0c16 0x106422c83b10885 0x79460e4ab38a32) (w 0x108c21485d10f76 0x168c58c80cd1566 0x1d7442d83db0ff6 0x17cc305864b0b42)))) (q (q (q (w 0x1cf403786390c7e 0x1be43a2879f0e3a 0x213c42a8683129e 0x10dc1d781310ba6) (w 0x1c2a037c86109de 0x133c25384a307aa 0x17a43a98431090e 0x148c2e985830a52)) (q (w 0x14400f87048f77 0x10cc21d8427084a 0x1fec3c88b190842 0x1cf438e84ef07b6) (w 0x382219c39d129e 0x17cc32585a10af2 0x1534219885b0f76 0x1cf4551839d0a92))) (q (q (w 0x26a442c879f1656 0x158c5e48683129e 0x4c440c884f10aa 0xeba070c4ef075e) (w 0x18fa219c4370c72 0x1be421b83af0eba 0x10cc2f9864b0b42 0x13bc341879f01c2)) (q (w 0x2cfa21dc94f0e7a 0x168424885c90902 0x1fec277879f0c96 0x17cc21d885b07b6) (w 0x1a0c4a7871d0866 0x218403780e109de 0x1472070cb9d00df 0x214434187451652))))) (q (q (q (q (w 0x2ca43c540e181c2 0x13d42e98819109e 0x15b442c839d10c2 0x2cac070851110a2) (w 0x1bc429894f0e3a 0x1cb2219c3af0262 0xe7421984270a2a 0x213c42a856d10b2)) (q (w 0x13d44a78b2b0ba6 0x1444428886109ee 0x1bc42983af01c2 0x1d1462b44338262) (w 0x214c28888510d06 0x249c2e4443b80de 0xe1c39187fd073a 0x10ec21184270a2a))) (q (q (w 0x13dc28888510866 0x3845958a8509ea 0x213c42a894f0db6 0x1bc42988610ba6) (w 0x16e432b406f8262 0x18e42b68a9481c3 0x1bc09884370c0e 0x16ac32b4433875e)) (q (w 0xe542db8ac68877 0x124622489d50903 0x17a4248843310a5 0x15b42bc843b0a5e) (w 0x1bc303863910ae 0x2fec1d78131086e 0xebc098806f0c0e 0x4c6063867480df)))) (q (q (q (w 0x41a1d7c2a916c9 0x44c0af44338012 0x1cb630b863c886f 0x195a3aec6130729) (w 0x9f42e6478b8b66 0x247428e47918b5e 0x20661c5850a8f77 0x21562b381a70a95)) (q (w 0x180242cc10102c1 0x2a9242dc70b0f1a 0x118442d491d87fe 0x18242f44927858e) (w 0x249c3254a95888e 0x2b141ca49278ca2 0x1d3a552c5ab1852 0x7942e7490b9216))) (q (q (w 0x2b1613d85cc9567 0x58a594c57115f9 0x1b5414b41638e72 0x1b562b98638852f) (w 0x1482599c2890bd5 0x17cc2ee4b3f8952 0x2d8e211892c96bb 0x12225c0c1df038d)) (q (w 0x258c1a44b838872 0x3d421c8b38973b 0x26764ce83409673 0x18f25e4c0f705cd) (w 0x18c432c4c178c2a 0xa040ea8bb2983b 0x30742e485cf0b72 0xe542058656983b)))))))) (q (q (q (q (q (q (q (w 0x11cc42b83cb0c62 0x16e45ea863a9877 0x307461d85c90ca6 0x199c42f866b109a) (w 0x1d7260ec66310c2 0x15e432d86590b6e 0x1854320475d90ae 0x16e41408bd51766)) (q (w 0x2fca61dc5c90b9e 0x17345f9c65704f6 0x31ae5ea837498af 0x15ec62b85b90b86) (w 0x19ac4268c1d1876 0x198c430866710be 0x195c23b8394983b 0xf1c2e0875d080a))) (q (q (w 0x185432b475d90ae 0x172c57e8bf29877 0x17142dc8c6a95fb 0x213460e875d15fa) (w 0x2184333885f0cd6 0x185431d475d8cc6 0x9ec1408bd51766 0x21860798af690bf)) (q (w 0x195a57ec60f0cb1 0x1c743b64bf38c1e 0x46441f8b0a983b 0x315e06f8452907f) (w 0x1ba635c3270c7d 0x95c1ba406f8eba 0x31b623a861e8ebb 0x4742684c758c76)))) (q (q (q (w 0xd406c817698ef 0x31f62af887098f7 0xb0263fc2110695 0x75c11383fb08c6) (w 0x1cc2113c14b0292 0xc5c43b42c189f2 0x1cc6109834c88c7 0x942640c52d0b3d)) (q (w 0x12e443b4c8383e6 0x321e25c8ae6990b 0x2e9e25c8317174d 0x322608f81230ced) (w 0xc46188835b06d9 0xd6c1b682c30c9d 0x96412e86729917 0x4840928674991b))) (q (q (w 0xd3c187836c991f 0x96412e818a9923 0x4c008881e9927 0x4dc1a54c9590de) (w 0xc41268b80992f 0x2e060068c94849b 0x325623a846b0bd1 0x1f7a64cc09d04a5)) (q (w 0x9dc1284c9b81ea 0x327e109834a993b 0x32862a985c704a5 0x1142651c26b04a1) (w 0x296c12a4ca588d6 0x3d43644a5b84a6 0x329e13b82528d93 0x16c2654c1b70ab5))))) (q (q (q (q (w 0x11ac5d54cab8b42 0x166420083ea88d7 0x21bc5c04bab8b3e 0x32b613c83789703) (w 0x253a657c2ad0691 0x3440ab4cb18cd6 0xf3c01440d182a6 0x196a014c0bf03de)) (q (w 0x78c0e640bf846a 0x32d61e583949967 0x32de151860b0bd5 0xd1a65cc1b7049d) (w 0x57a65dc34b01b6 0x6841234cbd8232 0x3306551854a997f 0x32fa661c5a10b11))) (q (q (w 0x8c41284cc58d9a 0x28a2663ca430b8a 0x10ba664c19304d6 0x35c0bd4ccb87fa) (w 0x5b613a816c999b 0x17c42f482cd055d 0x334622585f0999f 0xbda669c2211495)) (q (w 0xd545234cd58382 0x5e40bb8254948f 0x336611885ca99af 0x15642b081e3038d) (w 0x33760fe824299b7 0x142a66fc503100d 0x196432b8ce18816 0x339651788de99c7)))) (q (q (q (w 0xb8a673c6cd0485 0x1b0c1214ce98526 0xe1429a8a4a8d87 0x33b613d837499d7) (w 0x33be01880330ac1 0x2c1a678c56d0ab5 0x16f432d4b078846 0x7f429285888b7b)) (q (w 0x2d9e5188b6699e7 0x172267ac6071645 0x32d431d4cf78af2 0x32d61578975033a) (w 0x10062cc84010b3d 0x107a67cc0f31455 0x272c1244cfb873a 0x33f604c8a2a9397))) (q (q (w 0x22524e6c1ab1399 0x3cc4864cff972e 0x340e0f2863a9a03 0x1e8c1ca857f1462) (w 0x167c65b820d0a82 0x2a6c2708cb50b2e 0x37c64a848f0f3a 0x16622bfc5eb0bd2)) (q (w 0x40457b4cb58b5e 0x34161068cb495ef 0x25d4164853f0f46 0x15fc31e8ad50c72) (w 0x15fe2f585e901be 0x1afa547ca8f0cbd 0x1c92100c2010cea 0x341e46d8011001a)))))) (q (q (q (q (q (w 0x342613682670019 0x2214008800d1045 0x5e40bb824e9a17 0x2f7a686c011001a) (w 0x2f7e128824f00c6 0x2f7a685c0131a15 0x4c6864d0f9976 0x343e687834a9a1b)) (q (w 0x11b422a4d11840a 0x11dc30e445589ba 0x209a689c65b0cae 0x8440068d158026) (w 0x345268bc899040a 0x345644c800d0022 0x259a68cc26b17bd 0x290a68dc5eb16d2))) (q (q (w 0x34762e585cf080e 0x18b268fc3db1129 0x302c1d547bb8f76 0x226c1ce88929a43) (w 0x3496296855a9a47 0x349e0f281e1049d 0x1142694c3970ac1 0x2a6430e4d2b88da)) (q (w 0x9541048a5a9533 0x34be2dc8cc89a5b 0xd2a698c5b30b31 0x27e456b4d33840a) (w 0x34d6164834695af 0x205a30dca990c35 0x1f5a54cc4ef09e2 0x1fa269bc8150972)))) (q (q (q (w 0x200269cc8cd0972 0x27e420e4d3b89e2 0x34fe2d585ca9a7b 0x10626a0c755033d) (w 0xf6c20e4d4387b6 0x351e0df82f89a8b 0x352619283270019 0xd2a6a5c2b30691)) (q (w 0x29146a54d4d8416 0x202427c88ce9a97 0x28e42ee4d4f9532 0x354e116834a9aa3) (w 0x2ed26aac2131755 0x14fc5bc4bb58be6 0x2a326abc53d071a 0xc9c1bd4a8d8796))) (q (q (w 0x32bc06e85ec9ab3 0x34ae26e8d2a995f 0x356e67781c304a5 0x94a6aec1b51931) (w 0x33346afc02f006a 0x358e17b82f31ac3 0x28cc20289d50a15 0x82465a4d6588ee)) (q (w 0x35a61c7842e9acf 0xb3458880690691 0x8c411a824e9ad7 0x94c032821c9adb) (w 0x7840c98d271adf 0x6c01f4d7183ca 0x2ac290841f0776 0x1014285401b8852))))) (q (q (q (q (w 0x195c6b2865a807f 0xeee2b685ca8157 0x29126b2c3db175d 0x19ac5734d73906e) (w 0x35de24b82f69aeb 0x134a6bcc3270c75 0x10b41ca4d7b87b6 0x35fe0fe85889afb)) (q (w 0xbda6c0c5750ab5 0x199c47b4d8383da 0x28cc32e4d858cc6 0x361e19082f28cbb) (w 0x362633583051751 0x24c629289310f59 0x18fa5dfc11d177d 0x12ac3fa4d8b8642))) (q (q (w 0xc7c1bd4d8d8952 0x37c15a4d8f84da 0x17c26c8c2cd0bca 0x24e445f4d938862) (w 0xf6c4784d8d9b1a 0x365e16682f29b2b 0x1fc26cccd9105e9 0x12ac3f94d9b8956)) (q (w 0x367e13383749b3b 0xad26d0c065049d 0x368e17b82f301ae 0x1f26d0cda104a5) (w 0x55c32d805d081e 0x11d45b3440f82a2 0x2d9e31f8d1d0c76 0x36960f481e304a5)))) (q (q (q (w 0x1d426d3c57b1a39 0x235c6a480110026 0x36326a4c327064a 0x18e26d4c4a10c7e) (w 0x150c1c9853f0982 0x8446664dab871a 0x2e02666c3490696 0xb526d6c28104f6)) (q (w 0x193c07182890be6 0x267c4ed8149067e 0x21a2071c3570d36 0x18641ca42d59936) (w 0x11ae249846a8d37 0x24e222ac0dd08a9 0x183415244938952 0x24e63328c36854b))) (q (q (w 0x34ba3d1c0130f45 0x4146a34c378336 0x1de629e87789937 0xc423eec38d0fb9) (w 0x5d467543118cc2 0x34be335836c99d7 0x110a5c6ca271719 0x14ec42d44438706)) (q (w 0x1e9625587a490b7 0x1972100c1710401 0x78c6c14d478336 0x369e0c98da69b07) (w 0x2c3a572c66115c9 0x199451f4b0f8336 0x2e9e3338ba6947f 0x1592645c6651915))))))) (q (q (q (q (q (q (w 0x19a448945658a6e 0x2fb63348bec9227 0x28a584c6691611 0x32ba050c0a10012) (w 0x14041cf40a3855a 0x14060cd8cc8873f 0x217a05bc165016d 0x19945fb485f84ea)) (q (w 0x212e335884a97ef 0x107a4ccc66b1331 0x32be1ce84290116 0x342a664c2d106e9) (w 0x18842f54d0b910a 0x18dc2e54daf96d2 0x245c2968b768c6f 0x36c6203842e96ef))) (q (q (w 0x32ca6d9c5250a95 0x14726dac0390aaa 0xc6c1ba4db79312 0x36ee21487d49b73) (w 0x8726dec4290f69 0x36fe1278da10462 0x34326e0cdb91a19 0x290a6e1c31f0636)) (q (w 0xe742a64dc58712 0x37260d082529b8f 0x1d542944dcb8102 0x373e1fe83ea9b9b) (w 0x10ba6e8cdbf0b95 0x15043ac4c0d981a 0x14f46eac3911ba7 0xc7c18d8bb29baf)))) (q (q (q (w 0xad400581ca9bb3 0x14fc2a085ca9bb7 0x377e1ce88ea9bbb 0x37860e081b31451) (w 0x16026f1c02f05ed 0x81c0c745819b8a 0x371615082ab1a2a 0x8626f2c06917bd)) (q (w 0x379e2cc859700da 0x37a631d82cd05e9 0x446f5c01319ad 0x3426133826d1a12) (w 0x3400880130e99 0x34842b04ded91be 0x22f42fa88c09a43 0x37c61ed858c9bdf))) (q (q (w 0x343a6f9c4ef1145 0x35409e4df58426 0x37e6104824e9bef 0x59a1e7c3cf0095) (w 0x9ec62f4dfb829a 0x37fe06a83489bfb 0x28b4700c8370691 0xa045444e038332)) (q (w 0x1734306803e9513 0x38161548d1a807f 0x196a3b5c76b0b19 0x186c0704e078b72) (w 0x8c41a34e098b72 0xebc0ef8c549c17 0x370e29e8dc29c1b 0x237c46d85f511c5))))) (q (q (q (q (w 0x26942fa8d069c1f 0x3400880130e9a 0x27c6844e0f9c1e 0x4c0be4e1184e6) (w 0x384e29e800d0022 0x1e8a70ac1f3068d 0x4c0bb4e17853a 0x1abe35786f29c33)) (q (w 0x4f2379c26d06e9 0x1ae65d834b00d6 0x19da225c44b0bd1 0x3541a64e1b81e2) (w 0xd417a4e1d85ea 0xbd270fc2a918aa 0x388601a81b91c2e 0x195a711c49f0a25))) (q (q (w 0xea42af4e258b86 0xc46f14e278a5e 0xf1c1e2863e9bc7 0xaa414e861e9c53) (w 0x38ae0df82548c3f 0x166270ec2a71c39 0x160468e4e2d846a 0x38be08182f48b03)) (q (w 0x422718c1c105e5 0x2ed43274e33892e 0x31d46c54bb589a2 0x29ac04f4c758af6) (w 0x38de636863e9c6b 0x3dc4924e398c76 0xb92492c30d095e 0x2c404f4e3b8526)))) (q (q (q (w 0x16bc2dc8cc706f2 0x173c00785cb080e 0xca40e3810704f6 0x78417780351c26) (w 0x2dec2ac855f05a2 0x15b424b849d0c7e 0x35e41928e12998f 0xc8c7094d798c76)) (q (w 0x1c742104e3d863a 0xca431e4e3f929e 0x4400987da9c83 0x390e3f6800d0fda) (w 0x4c008800d0ea1 0x2244a14e4591ae 0x4c00681789c8f 0x392e7098dae9c93))) (q (q (w 0x393614081b5049d 0x2022727c29f05e5 0x57c4ae8e51822e 0x195c2e1863a9ca7) (w 0x1e042ed4e5586ea 0x36b23c0c5251afe 0xa4c3c04dad85e6 0x395e2b68c628f03)) (q (w 0x1dfe2ed877f0485 0x395c38885250356 0x95c6d682d70526 0x2ecc0fe81771c26) (w 0x39141a3882304f6 0x34683817914de 0x384c3d180130022 0x17cc2a186070c2a)))))) (q (q (q (q (q (w 0x9ec5af89f31caa 0x28e43514dad86ea 0x181c31d4e558bb6 0x396e21583949cb3) (w 0x1962728c1271ca1 0xb8a72ecdad0c66 0x2a1e0d58d7f150e 0xd0a72fc3db15c1)) (q (w 0x2f540fe8d7f0dda 0x20c43a1811d1a1a 0xa4c72e89d51466 0x1c4429283471a16) (w 0x16842e185790ada 0x39140bc83211702 0x4c00687250b56 0x15043d189f50022))) (q (q (w 0xc9419385b91c26 0x217c12746ed9b5a 0x340bc81771766 0x15042dc80130022) (w 0x1bb46d68327064a 0xa4c2928a8690bf 0x2a1c1a38d0a950f 0x217c11d8c630e22)) (q (w 0x27d439281790dda 0x1e8c009800d1c8a 0x16e45c08e130022 0xbec2a085a10b56) (w 0x36b41938321064a 0xfd422e8be08ddb 0x176c1d981db0ad6 0x152c2a7858d0bbe)))) (q (q (q (w 0x14940fe8a870486 0x1b8453e892f135e 0xa4c17186dd14a6 0x29bc6a446dd8356) (w 0x341c1a38d0b0dba 0x1c3437b871113ea 0xbec311817b02f2 0xc9c70983211702)) (q (w 0x32386cdad064a 0xc9c192870d13c2 0x42386c6ed1b5a 0xc9c376870d13c2) (w 0x4a386cdad064a 0xc94376870d13c2 0x8ec72b8dad064e 0xc941938e130642))) (q (q (w 0x3774686470d9b5a 0xc943868bb304ea 0x382386cdad064e 0x36b42e587258c66) (w 0x1bb6376870d04f6 0x1c3608080f30fcd 0x321a42fc66716f9 0x2a1e3f089e18cce)) (q (w 0x20c25eac9e10fe5 0x4c006874309e2 0x17403e4be18022 0x24b26a4c15702a2) (w 0x8741284dad8cce 0x200272ec0090062 0x39740e64e618232 0x1f8407a887e9cbb))))) (q (q (q (q (w 0xb5638682d49cc7 0x1c360d580f30fdd 0x2572732cd4510e5 0x52733c24512a6) (w 0x4c6834e698022 0x21c0d5867c9a0f 0x1f843df888701e6 0x9144c9841c9cd7)) (q (w 0x39be1448b649cdb 0x197a738c0871ccd 0x248a673c1ab19ce 0x2642104e738132) (w 0xb9a73bc39d1ceb 0x45c5ff4e798202 0x39f615184c69cf7 0x90a698c20d1a61))) (q (q (w 0xc141b64e7f83e6 0x31c14882e89d03 0xcfc02b82029d07 0x18545074e85867a) (w 0x37fc0bb4e879596 0xbcc17a80351ad6 0x19f2744c2cd05a2 0x3a3612b8e8b8132)) (q (w 0x57a747c09902c1 0x23433a4e918132 0x180436c878e9d27 0x196215ec2bd0532) (w 0x230445988070a06 0x150c29f86388db3 0x21cc0d588e49d2b 0x2ea274bc24712be)))) (q (q (q (w 0xbac1274e99860e 0xaa42f64e9b868e 0x2ac60cc8ab09d3b 0x134a74fc5ab18c1) (w 0x7046b6499d933a 0x3a8e0da82529d43 0x18aa752c08702bd 0x13d43854937926e)) (q (w 0x3aa618b8d2e9d4f 0x1f9a5d0c35b1741 0x3aae32f87011d52 0x18ba756cde3130d) (w 0x13d43874eaf9b1a 0x17cc5994eb189ee 0x2d2625a8b489667 0x20b2753c4f71d4d))) (q (q (w 0x174c6d14eb38542 0xc2c18086789d6b 0x3ae66f7862a9d6f 0xd1a75dcd8d1251) (w 0x3342214ebd8422 0x3b066c487e69d7f 0x3b0e2ad85631d5d 0x1102762c1ab0a95)) (q (w 0x8541284ec7824e 0x3b2e558821c9d93 0x1622766c6f10fcd 0x33bc6904ecf94fa) (w 0x3b4e27c88069da3 0x297a76ac28912f1 0x27445eb4a5f8df2 0x3b66091866c9daf)))))))))) (q (q (q (w 0x18ea76dc25717ed 0xb545a24edd8ada 0x36060db8d809dbf 0x28aa3b9c6ad0ee5) (w 0x1a0c52f4ee181da 0x224c1aa866510d2 0x3b8e08b880694bf 0x3b96138826b1059)) (q (w 0x3a12773c35517ad 0x2e8a35ec6ad0d7a 0x297c43f4ee98942 0x3bae2148b7c94bf) (w 0x2ed2776c2d505cd 0x320a5dac9db1402 0x320e0af83410102 0x28aa777c08104a5))) (q (q (w 0x1f140448ef185aa 0x28d43e24ef384e6 0xf40534ef58112 0xb5477a8a2a807b) (w 0x21fc08b88071de6 0x198c76f866314be 0x1aa43408c82814f 0x18f2641c65f14bf)) (w 0x76fc60b064a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,58492806812863093263613221748521181198),(20,8597119583838905966732),(30,82209907325445914880999431),(31,626471715551034405981475176604),(34,954875282531164297),(53,981896331747737756),(55,1425454),(66,1504258905759424519),(80,11678122127),(81,134156727574675),(83,7896044233145682206806),(85,1139540463399346376),(91,8117508750867732578449),(95,139102986313901),(104,990879889489027212),(112,16980541613),(113,8458220421365819853772541380501530),(152,122406174359336165880971270),(154,3383643),(159,119859250954395),(160,3383607),(177,190767012429838),(182,797233352117813392),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(207,194621209362531),(214,1139539913509396685),(215,10847144907794660253702),(216,10847144912192706764806),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(230,1035927981128999046),(234,139104932823221),(255,2170465435547780508135207559380998),(256,163425616307353245215308726278),(257,10994736874783114616842),(268,837765199746654346),(269,1053937981860438154),(270,1053944578930204810),(273,3039360),(275,25942769225122153660684405521167855167062856146970),(294,100067437764751),(331,14757656497436332810258),(332,11289920813158069854226),(333,11289920815357093109778),(338,1139544312226996437),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(350,36272091640008663909163026),(352,4722929481205940682781),(362,14362787863),(392,1441220608355999797),(405,136352328261814),(407,136351858475181),(413,284756435538809090376894529542),(446,106115221397649),(451,14794739153262386675778),(463,139103993290957),(465,12027736550504451858438),(471,73450729886136926427529384),(477,136905037242544),(481,7416487435123968778406),(487,128104380047494),(497,12175328519691929477130),(500,9597616150),(512,129207784546474),(519,76472675432724834878128272),(537,100065692762251),(539,19194404878),(541,16980541675),(544,12470404365078758055954),(545,282280555275775397087943393298),(546,12470512453668838203410),(549,1099011914909573335),(554,133055739748507),(557,157235599204378),(561,9150404751430072582169),(565,119861331779735),(576,76473745663674071199154376),(584,76473745663674071132037320),(585,14362288217),(611,1139544311555596466),(626,75264598406563314047271062),(637,2515266406971510306941989988876316),(639,139103993299117),(640,1117022465396433069),(646,138553297944732),(647,1094477526070509718),(659,194620672491619),(660,194621209395299),(661,16242262243),(663,15705358563),(664,16242229475),(665,136355885244595),(675,183624683593798),(690,2454431560583041301546289728946210),(692,1621353597059530792),(693,1621361843598065704),(703,9187577560622870315190),(704,623996741945458425264772317352),(723,1639370194860736556),(724,1639378441399271468),(728,15839133777),(734,139102986543277),(735,9298212983021070164176),(768,13724918087124272185396),(769,13724936101522781667380),(770,13724936103172250435636),(776,576511335945879578),(781,1117027414004564148),(782,1117027414004367540),(783,9298262511619103187123),(784,1135043461982617780),(795,1121526064151470256),(802,1089973926376145066),(814,9335151509363786055837),(815,3539072),(822,14351864145614343323654),(823,13651153631026661179442),(824,14647012050793696149510),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1896072624640409638),(830,216198623187353614),(831,3514655),(832,3547451),(833,3383424),(834,3350793),(835,3350797),(837,3481873),(840,3449113),(841,3514649),(842,3547417),(844,3350811),(845,9335156008563756302517),(846,3514653),(847,3383583),(851,8590147598),(852,3547423),(853,14499591230488700059682),(854,14647165183078376472610),(855,11695686131284848214050),(856,14499591248083033849922),(857,3187043),(858,102816082608267),(861,3350823),(862,427412267152032391248770296310281821028386),(864,3350827),(865,1445681871819456550),(868,396364600662237198),(870,3547439),(873,282280554095039643588122443794),(874,1121530463137759433),(876,9002974946466279899164),(877,3408000),(878,19940752678828459972228400124432670767),(879,16624574910307145563291670),(882,3547447),(883,3350841),(884,3383611),(885,576493741612089370),(886,16980582593),(888,1693419988129865753),(889,106115221545129),(890,3350845),(891,80273610948675),(896,3547457),(897,3187015),(898,2028448957264014187361744988487686),(899,604188190048919287659426971739),(900,3318099),(901,14942313105852063088706),(902,1035858154019414039),(903,15052993570294320398402),(904,1035908187906162790),(905,3187019),(906,9335119983616638746824),(908,1012735900393173226457181380626),(909,2744448),(910,3514703),(912,3187027),(914,1139547610560274605),(916,128106058088617),(917,76171514204268464082493656),(918,1121515068766748853),(920,1058448728716075162),(923,576493741612023834),(924,2842911),(926,3514715),(928,1139547610493149365),(929,702641815480746012),(933,15839133801),(934,1116972981198831736),(936,1053922586415644778),(939,14832107600),(940,1062978719844090060),(941,2941056),(942,12953518129),(947,2973999),(949,1562807901146923050),(953,269902968788123804504984715298),(954,1121529912375042229),(956,1090000867430719627),(957,8389353552),(958,3383667),(959,287236849347309189185243791398),(960,287236849716500806075570118703),(965,139104597401773),(968,129206576324753),(970,8590114833),(971,623996741834759945326641643720),(973,837771247530205330),(974,9003105606939157643476),(976,129205167079597),(977,1026919683100868776),(978,576508586428514329),(979,1094503914618151085),(980,70374851567638),(981,576491542320398361),(982,3473536),(983,1121523865060974759),(984,1558304301049856059),(988,2842752),(989,4722911482202406191160),(1005,80273610948632),(1006,1135044011537137865),(1021,576519582350270546),(1022,846853145309220565352855535686),(1036,995415378108162204),(1037,136905037242576),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1044,121509995192496),(1046,963869287847886934),(1048,981864992377716826),(1050,1121531013027602608),(1051,1053937981860438171),(1053,2629760),(1055,481935743770664974),(1057,11326598117525976858630),(1059,1135006073687965820),(1061,9187518948946930573371),(1066,13208413748962376736809),(1068,157236001693710),(1069,297140974714950986839901093940),(1071,8120926288),(1072,252231819058159630),(1148,125359158403281),(1149,1612398074985767010),(1150,4722659249833994534926),(1151,12953428128),(1152,2941231),(1153,136354877718617),(1154,70373106745392),(1155,157236270161942),(1156,10552654622728702066710),(1157,1589841041568497712),(1158,4722659247634971279374),(1159,157242713587726),(1160,3449209),(1161,8707800018039761018936),(1162,38690090862208707044245552),(1163,1094503917638443206),(1164,3383599),(1165,23018520590),(1166,1026942225639629000),(1167,4722911482202137690168),(1168,2892063),(1169,23689609230),(1170,38690090808156164995727385),(1171,4237315833064303522959802078134545244209348674),(1172,576527280542253112),(1173,2891904),(1174,8590655568),(1175,3481959),(1176,4722884455657577693222),(1177,824256599686439062),(1178,100617260703894),(1179,576527280542384184),(1180,1441220604597854256),(1181,100615380738099),(1182,1026940026280878283),(1183,1053908840372248633),(1184,238050374803470),(1185,70374851567630),(1186,11142297321521979711530),(1187,12550619179),(1188,11142675620042320863246),(1189,9335147005213866090698),(1190,133603213631658),(1191,3506304),(1192,2351232),(1193,2482463),(1194,14942313105852398665794),(1195,101167352135703),(1196,100617259638807),(1197,108205613165563492789141574),(1198,157236270161934),(1199,11142315338119512449038),(1200,70376865062992),(1201,1094477525801844870),(1202,11437526296992653131814),(1203,1135043461982617785),(1204,1044961570743255174),(1205,129757942767789),(1206,129204361732235),(1207,20334198798),(1208,166588562423822),(1209,157233853964302),(1210,837771247731761298),(1211,38688024574646132826062890),(1212,4611978784842518511658),(1213,139103993397456),(1214,1044962122311065775),(1215,1139547611231568050),(1216,139103993348298),(1217,13023977845518509113436),(1218,136905573990601),(1219,963850593868234838),(1220,3514721),(1221,2892097),(1222,176480206946384),(1223,3481935),(1224,106115221495968),(1225,2744623),(1226,3449143),(1227,157788509274192),(1228,9187518948946930573372),(1229,2892123),(1230,27808651491857247890653210),(1231,3416379),(1232,1292566082363932698),(1233,105565599572026),(1234,1134987379708313724),(1235,2028448957264014187371642338213922),(1236,3440768),(1237,1040432131049119914),(1238,3394597262067853819933),(1239,3481903),(1240,2629943),(1241,1414228693312036890),(1242,1544765462205054998),(1243,1292563883072208918),(1244,16980418780),(1245,3449175),(1246,2810143),(1247,47833453641753),(1248,3383639),(1249,3088727),(1250,1292563883072307222),(1251,1292563332980850710),(1252,1400667868462891030),(1253,576486593645559822),(1254,4722830383871055749134),(1255,106114617548960),(1256,9150548936445525671993),(1257,1040432131183337622),(1258,1139536064883155144),(1259,1116992769119412278),(1260,43985431379982),(1261,3416445),(1262,9187573042176412975271),(1263,14315123807345938333762),(1264,8120926233),(1265,2072805),(1266,1139547611231617208),(1267,869297544769192109),(1268,16309330098),(1269,12550815883),(1270,1058448728581857446),(1271,1062978718233223343),(1272,1891641597679894616),(1273,12953518255),(1274,1139547611231699122),(1275,1094504467595583658),(1276,3383631),(1277,70374918799377),(1278,19193348113),(1279,576511335207583758),(1280,3416411),(1281,1094503917571162290),(1282,1135044010932404326),(1283,1121524414682021974),(1284,1135013220848730158),(1285,1139547611231748312),(1286,2744607),(1287,16644571265),(1288,127006881947814),(1289,127006881996969),(1290,136351656714294),(1291,1044962120432017583),(1292,1040432130981970062),(1293,1134992872366907451),(1294,8929061886975671803965),(1295,76171514204266814009647305),(1296,9298212941231439749181),(1297,783706608773414958),(1298,136354877939814),(1299,16309330130),(1300,9150648036531136495784),(1301,8590114830),(1302,102816619602090),(1303,16711983288),(1304,14564270256),(1305,1139536064882999453),(1306,106114684526737),(1307,11806492703664302841873),(1308,3449203),(1309,7084382987553988771984),(1310,1035929631336022183),(1311,4612208486566060326968),(1312,12550750259),(1313,1135037413930401964),(1314,102816753819802),(1315,64684099083895969310842941),(1316,16616688732438838669006218255830958086),(1317,2028404384168011861222355525255174),(1318,13873000952519625441336),(1319,113643749955256794804297784),(1320,101167352135815),(1321,3416435),(1322,963817603619823671),(1323,38688024574640084908064782),(1324,316950431387262775337483902990),(1325,8633913992245169733770),(1326,11437445227251558137903),(1327,15975673097578183352346),(1328,136343804387383),(1329,9150422825756194070571),(1330,129207784136843),(1331,940905462587296219183631007787),(1332,129756063727760),(1333,129207784038539),(1334,11806492734451232464944),(1335,139103993348266),(1336,16980344949),(1337,139104597401820),(1338,963836846482595895),(1339,13651108582383788974135),(1340,139102986346675),(1341,16979501149),(1342,3481963),(1343,96218677321870),(1344,11585073225236054728730),(1345,13355929156954310008879),(1346,3416427),(1347,102262702309434),(1348,12953510057),(1349,16980344941),(1350,8006792252681929171110),(1351,576493741612089386),(1352,129757875929289),(1353,1044962122311188519),(1354,1121529913046393045),(1355,15570960433),(1356,138548934844507),(1357,129207784661197),(1358,1121530462130938039),(1359,139104932823253),(1360,9150449786876590481433),(1361,3449191),(1362,1139539913643598028),(1363,886434588447027815095504207910),(1364,9150648036531136757960),(1365,134704738697353),(1366,7084297404314104045593),(1367,1026940026280837319),(1368,136352328261805),(1369,127557308981417),(1370,864788995325296698),(1371,864792845495992497),(1372,1914089222441615402),(1373,69519986937908557633470598),(1374,8486326530506415587462),(1375,1116998822675251360),(1376,136905573728361),(1377,1094477526070542490),(1378,129756332302509),(1379,1139547611231781084),(1380,8486466091509342396455),(1381,16913006721),(1382,119311374540951),(1383,133603213631642),(1384,133605831188693),(1385,1121530462063894697),(1386,136905573990569),(1387,227062774890510),(1388,157788509274200),(1389,576511335744094230),(1390,157236001456153),(1391,1094498968359362743),(1392,414381198463688726),(1393,4611978784842115661838),(1394,563016481593032760),(1395,8590688344),(1396,19193315345),(1397,1121523315976626377),(1398,68725584314442),(1399,247615514018863101733507317766),(1400,127007620407462),(1401,1099011915513651410),(1402,20871036942),(1403,391843957598208014),(1404,193519952724033),(1405,1117010361103884343),(1406,139104530170037),(1407,136904701509808),(1408,4722762847470978908182),(1409,2028466291749516060052333485178886),(1410,157236001447953),(1411,11812020305),(1412,113650833896797565388070937),(1413,1558304301117038621),(1414,1067478470241091757),(1415,1044954424790089901),(1416,134702725243050),(1417,576509136183967766),(1418,70374649970705),(1419,157234122432534),(1420,1558314196654440474),(1421,4722780864069048614938),(1422,8590319642),(1423,35063091961364546388115530),(1424,576524531696156754),(1425,1099011914909311159),(1426,19194306582),(1427,8966176068551893532811),(1428,129757875806377),(1429,3514711),(1430,576529479565672540),(1431,576529479565672539),(1432,76473708711639127818870984),(1433,133605830336563),(1434,1121523315976634537),(1435,1121523315305275561),(1436,4243161012903637884942),(1437,1414180314733232170),(1438,15570698321),(1439,1585337445699477584),(1440,14563672144),(1441,576493191252230170),(1442,8590147606),(1443,127008761110697),(1444,193522637414473),(1445,576509136654090262),(1446,1585337445699518489),(1447,1044962122311065769),(1448,576491542320398358),(1449,576517383058546710),(1450,69521204589670402100478086),(1451,70377133506589),(1452,100957481266341228285886534),(1453,43985162944529),(1454,1666466560019677234),(1455,12953518249),(1456,1121523865061089449),(1457,14026801240),(1458,8486331036855090659496),(1459,623997044176904320623836528812),(1460,133605831123122),(1461,157236001693722),(1462,576527279736946744),(1463,576519582350270493),(1464,824256049930616982),(1465,1121523315976364201),(1466,1121529913046130869),(1467,8966176093294126874824),(1468,1044962122311319752),(1469,136905574113496),(1470,8590688336),(1471,972895731106103367),(1472,819754099772031030),(1473,12618090910408166268950),(1474,14832836736),(1475,14020628948305098539068),(1476,1121529911972389045),(1477,1558296054712582203),(1478,9298276039463033012434),(1479,139104597409885),(1480,129756130836625),(1481,891425031574011810672575840326),(1482,139104933011692),(1483,8389353560),(1484,1135035764528775372),(1485,1292583126337929242),(1486,1094477524124123270),(1487,123623216985055448723996682),(1488,123617277192009961460531234),(1489,1121529913381945557),(1490,2028456387322249135360833805762570),(1491,544986136809275417),(1492,70373106712624),(1493,1058470171877130378),(1494,282281160218219458583758716934),(1495,70374113493006),(1496,12507189738243388162054),(1497,810743601982406702),(1498,8458366497383761163934009743867930),(1499,3984978658962427789329),(1500,5030639290387257434695406313685142),(1501,43985431379985),(1502,4722911482202137485337),(1503,4722780864068108902429),(1504,75264635322574957228515506),(1505,76171514168239667063529680),(1506,12953452601),(1507,828762948696940713),(1508,11437373169657520111641),(1509,1044962122311344343),(1510,1139547610694746281),(1511,576529479565541436),(1512,1121530462130856117),(1513,70372435378201),(1514,133049028067420),(1515,70373106745400),(1516,15839338695),(1517,188567989174286),(1518,10134487066),(1519,792729753094414482),(1520,68916815309192502525001821),(1521,1139539913509388492),(1522,269902968788159846498022473772),(1523,269902968788159846498022473789),(1524,8590147601),(1525,259998239548003133278107533346),(1526,10589367913558135283737),(1527,1121523315976618184),(1528,129208186962093),(1529,139104530301109),(1530,940909693458729988909940834361),(1531,68723839295536),(1532,1558314196654506013),(1533,16980541533),(1534,1062978719844114637),(1535,157233853972505),(1536,1044962120432017577),(1537,183628039012422),(1538,16980345037),(1539,901329760961706433388141428779),(1540,842273746773524627),(1541,127008761258150),(1542,977398780910960784),(1543,9335147001365575336136),(1544,968376736504135827),(1545,1585337445967921181),(1546,2028448958775171461880031456911366),(1547,1139547609419415733),(1548,127557309046929),(1549,13466573562360965169186),(1550,2974031),(1551,122105197364106410166902818),(1552,8966180598543021744346),(1553,127008761258182),(1554,127008761372873),(1555,15089733908562725429258),(1556,139103993274569),(1557,102815746990219),(1558,134702725243034),(1559,1558361475721682970),(1560,12953321617),(1561,15839338672),(1562,11806492736650255753272),(1563,1139547060603052205),(1564,1441249196128084024),(1565,139104932954293),(1566,129205166907531),(1567,1094504467595583690),(1568,1558295504352788539),(1569,1139544311555875029),(1570,9335043363591919697976),(1571,1540287703315832914),(1572,1121529911972421813),(1573,940873120095347681622732800057),(1574,129205167038618),(1575,66498742309026112384155788),(1576,1292601818639646749),(1577,1103452285570842680),(1578,1094477526137757862),(1579,1089988771796639923),(1580,1441253594174595132),(1581,136904768422005),(1582,16980467932),(1583,136902151168176),(1584,129756332302481),(1585,8560329705972183711912),(1586,8929061901822569136274),(1587,96723253146667725330325564),(1588,102816619602074),(1589,1121523865061171369),(1590,1135041812513890484),(1591,10402922518),(1592,1121524415622447308),(1593,1121521666105204940),(1594,623997044361196096786141708457),(1595,12765561280206010277917),(1596,1044962122311344342),(1597,116009685147786),(1598,8560181062994150342710),(1599,102816082509963),(1600,1094503917571096746),(1601,6494042114253323198490),(1602,1116992769119141913),(1603,70376865103897),(1604,15089733922307694616582),(1605,14020966716625669070901),(1606,117269494144196338226946082),(1607,14942272563556993163270),(1608,11806492703664504217625),(1609,122105197422654854925770786),(1610,133605831155925),(1611,120409073991837),(1612,792729752825897095),(1613,968374537145409671),(1614,96218677125262),(1615,129205167055002),(1616,8597223194671170576526),(1617,96218878656654),(1618,981904030141407378),(1619,96218408689806),(1620,1044962122311000233),(1621,11812053073),(1622,106114483224721),(1623,1504258906229432337),(1624,3506241),(1625,1049465169229701254),(1626,129207784284330),(1627,1121529913046163637),(1628,1040428282691272873),(1629,12550750355),(1630,157236269916174),(1631,1360178899908419598),(1632,1896072624640639014),(1633,1630433364417462314),(1634,1950150451093954574),(1635,136904701567127),(1636,134703127896240),(1637,114912589840528),(1638,842269347921715334),(1639,8966135548799832473746),(1640,1094498968963571890),(1641,16616688737389691836617105506075492358),(1642,1040432681274695830),(1643,788210208669253766),(1644,127555161399467),(1645,8523413684433464967302),(1646,11142315338119512449062),(1647,9335047917225567240220),(1648,1067474622353146012),(1649,1139544860774793372),(1650,15369437304),(1651,4722830383871055749162),(1652,11437499272096421175334),(1653,29922832695026112912244742),(1654,12953518253),(1655,127008760782983),(1656,136904701657254),(1657,109412029912708484048576559),(1658,9335174031210079281335),(1659,136905037054153),(1660,70372435369998),(1661,1504258906229702670),(1662,8590319638),(1663,981890280272363584),(1664,38688024556629534756249614),(1665,1121530463204548777),(1666,129207784399021),(1667,8929251051358054056050),(1668,8412584591307564245134),(1669,837768498281513018),(1670,8412526042313250930856),(1671,102816149790890),(1672,102816149790893),(1673,1139547061408858292),(1674,864790096045736000),(1675,58035339234529919429312576),(1676,788225053955416210),(1677,9298276039463032791218),(1678,1135035764528513196),(1679,981890279064297536),(1680,1040455773099180166),(1681,1035945574924869696),(1682,1094503917638443174),(1683,101716571013289),(1684,127008760971335),(1685,995413179554291858),(1686,6862977020473640075402),(1687,175926223011896),(1688,1139539913509134509),(1689,102816082665626),(1690,102816753819818),(1691,136349911556124),(1692,136354072313945),(1693,837755298839748666),(1694,227054520451086),(1695,139103993397424),(1696,224308023312483),(1697,1504261105521393734),(1698,1504261105521393678),(1699,9335151509361906786461),(1700,66498447125093785481150608),(1701,8929066406522781909138),(1702,102815948292235),(1703,138553096110173),(1704,1896079222515580978),(1705,102816216883354),(1706,8670987648018593210506),(1707,15504023766),(1708,1121502421899878560),(1709,1040455770549117063),(1710,792729753027223687),(1711,96768768532615),(1712,806241102067851402),(1713,6789226074625692450954),(1714,576519582283071502),(1715,129207784300717),(1716,117112015749264),(1717,134702725243019),(1718,130303873360038),(1719,70729023428980979902275750),(1720,1053944579802652841),(1721,70729060363004822636822699),(1722,6174736449),(1723,977399328988913830),(1724,9187577554575019221164),(1725,1558304301117038618),(1726,1026937277300441233),(1727,13355929156955920621615),(1728,1121523315976298665),(1729,128105386942614),(1730,16913465473),(1731,1121502422369714342),(1732,35737819283481),(1733,1121523865061171383),(1734,16644751449),(1735,869295345141883040),(1736,134704335896755),(1737,133605830836307),(1738,1135035757280059467),(1739,1103483076057931942),(1740,9039854957905986379926),(1741,128649974718551),(1742,133048558100567),(1743,106115221545133),(1744,96768768655499),(1745,8929061902373466046630),(1746,128104850071694),(1747,1135044010999939241),(1748,127557711626329),(1749,16711983318),(1750,8120893520),(1751,9298276039463032750258),(1752,130306155282576),(1753,13208386729564038815782),(1754,128106460790951),(1755,235853834846296),(1756,106115154485424),(1757,138548129792081),(1758,85771571306524),(1759,8744810635517526139046),(1760,68915892985501815422681256),(1761,68613661539609205741576364),(1762,4929100957977402469016370397888576),(1763,1612345848116207654),(1764,96768768458791),(1765,96768767614991),(1766,224308023345251),(1767,119860794843274),(1768,8634121163876014088358),(1769,1058471821681836236),(1770,129207986045146),(1771,15772459226),(1772,7121276478999942758446),(1773,599232499111751435999570624679),(1774,1876144),(1775,1135033558256771143),(1776,74962108706231131907154087),(1777,101167351849095),(1778,792729752087707787),(1779,8707921672960638042284),(1780,9187523484988258820246),(1781,564555066033151200969620537478),(1782,1116991675178483832),(1783,9298249001915302977622),(1784,1630361895557619754),(1785,1135012665455501376),(1786,129205167063215),(1787,981870491076845706),(1788,1058442681200779430),(1789,121506840666256),(1790,136902151168173),(1791,102816283811987),(1792,8633918497494601662635),(1793,8633918500243850543278),(1794,76171477315281164759933111),(1795,16980345005),(1796,1139547061408399533),(1797,130304678707373),(1798,73450729886136926427553966),(1799,76171477310752275358351477),(1800,68915892971991566296105094),(1801,124806650757288),(1802,12550815787),(1803,8412557571359201657000),(1804,68915413320611904489603206),(1805,123615100178949695544115210),(1806,842274297670353043),(1807,1094477526137757831),(1808,68915671629080378624761991),(1809,981903480117051542),(1810,139104597385393),(1811,8634121186418619629703),(1812,136903225057464),(1813,824254950485901447),(1814,1058470169125691562),(1815,968375087236792467),(1816,1040432681274720431),(1817,119307146248326),(1818,1058470166910853254),(1819,76171514217785310546690228),(1820,9298280542513306992820),(1821,11437499272096421175318),(1822,1121521114201645228),(1823,70373710807054),(1824,75264635255001721230229672),(1825,98967590600728),(1826,1053941280395296874),(1827,70374851567633),(1828,8412526040113959207050),(1829,76171477315255875388407976),(1830,869290946759827591),(1831,828762948898177171),(1832,119857236893723),(1833,1288149350664855566),(1834,1292596872448065586),(1835,9187519004478308466856),(1836,1139547611231748280),(1837,1026937277300408465),(1838,4746653355894328173782950527434919),(1839,481935743770910742),(1840,837755298705260571),(1841,117660226895895),(1842,100953939833753197487767566),(1843,3357573160184586780686),(1844,564555065922452710034360025104),(1845,69520097465186833368743983),(1846,2951812344557387202574),(1847,8486331036854822174771),(1848,3357573160184586780689),(1849,23689814038),(1850,183623408468015),(1851,1504258906229653551),(1852,1396163716999208998),(1853,1288061932712206361),(1854,1139544311555645621),(1855,1360181098931675174),(1856,11806492703664571342873),(1857,11437247068317056983059),(1858,777516413555760094553181634604),(1859,134703060787329),(1860,134702725259445),(1861,26391433494550),(1862,97309933486102),(1863,19193520150),(1864,19193520154),(1865,122406174417886808991981574),(1866,16711983320),(1867,747786514375139103323181146126),(1868,576527277119430704),(1869,6899915550115562381482),(1870,1099011913835569335),(1871,1139539912301224081),(1872,1067480117562171565),(1873,792729753027199111),(1874,157233317101585),(1875,14942425704639981224002),(1876,1441218405574606873),(1877,7895782990826216890428),(1878,64684320575440791717101654),(1879,113648177592676399482470456),(1880,15053106169082238533698),(1881,73450139572309419695079510),(1882,6863017558368784269427),(1883,123617129618052973334986786),(1884,7626810005900735780738608136896568),(1885,9150548901257060188216),(1886,102816284008587),(1887,282280555275775397087943393307),(1888,963817603619807280),(1889,7626800099056318602948256319086648),(1890,13208337187768711438383),(1891,102157404975764845696868370),(1892,1058442681200525451),(1893,74962034757126900354998410),(1894,13872915380278078914615),(1895,1914089222441812010),(1896,1040455773099180175),(1897,963856090553622614),(1898,6604497364079528575018),(1899,614082944101267448821977718844),(1900,117570471193471488425607174),(1901,97315168198715),(1902,136905574113464),(1903,1121529912375124149),(1904,10134487054),(1905,963856087936098331),(1906,963869288183488598),(1907,576529476142719032),(1908,1121529913381920857),(1909,8590688273),(1910,11437945196079495962662),(1911,96768768655375),(1912,117659959033870)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048713,get4 s2048713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19b2779c4f916f9 0xed43824ef581fa 0x13c23480c3003a 0x147428f864f07f6) (w 0x52c0a4815f02ba 0x1a7433f89890f3e 0x13e419f86ef0dd2 0x13e3318357022e)) (q (w 0x27ca061c2731469 0x110c26841498592 0xfee2b88d3e8297 0x16e432d8c331465) (w 0x1ba62f98a4c88d3 0x28d65008c2f0bd9 0x32ca526cc3313a9 0x1bc445f4c2f8062))) (q (q (w 0x140c32c85f30c0e 0x1a7c48889071166 0x19ac1b886f90dfa 0x21a412b83051182) (w 0x1be434f8bfe9def 0xd4c08b836b1df3 0xc1412b8ef7100e 0x3aec45f436b90d2)) (q (w 0x1a8275dc5f30c0e 0x22cc0938907146a 0x3aec32c84e90a06 0x29c460887f0cd6) (w 0x224c3f3830505aa 0xcdc5a84a3590d2 0x7cc0d0824e9d77 0x267c4ca834105ce)))) (q (q (q (w 0x2ffc18286a10d46 0x28d44038353022e 0x21fc3f382d506d6 0xdae44980a710d2) (w 0x181251ac1db0c55 0x16e44164ef788ba 0xa4c1b588bc9df7 0xdae434887f0512)) (q (w 0xb54182866b16a1 0xdac44988690fce 0x3bf60958b4286d7 0x2ea277fc6070cb1) (w 0x9d41b54f0184ae 0x3c1616886589e07 0x3c1e0f68d3f1ae1 0xdd41978f05105a))) (q (q (w 0x3c261b580a71182 0x3c2277dcf071df5 0x337c4594f039e06 0x1d3c35489071cf6) (w 0x1f9c16a8d8d0a3a 0x22fc33384e910d2 0x3c0c05388c110fe 0x39ee0ea882c99bf)) (q (w 0x29c46086ed19bd 0x13c45be40a786d6 0x337e76d88c086d7 0xd5433282fb17ad) (w 0x18fc23a8b0e9e07 0x281c1dd8edd16ce 0x319a784c8b9116e 0x15aa633c65f0e02))))) (q (q (q (q (w 0x3c2e2a5854f0766 0x1b941488e830dd5 0x102c1ca4e838cbe 0x1742786c5cd1462) (w 0xa143e240298052 0x2644b987e69e1f 0x253c33f885110d2 0xb8a788c8c10cc6)) (q (w 0x3c42185c30b0346 0x47c76c4f11814e 0x3bd2789c6731db3 0x14a42a54ef581f2) (w 0x3c5e2948f0a9e2b 0x7ec0d481a31491 0x12d428c4f1983ea 0x3c6e53a82e68a33))) (q (q (w 0x2a3a78ec32506ed 0x373442a4a8f83fa 0x21561488a490cee 0x29546e6c66b17ad) (w 0x3bdc2ef4f1f90d2 0x1e3c2938ef78bb6 0xbf433986790d66 0x3c7c4494f218606)) (q (w 0x2360468a489e3f 0x924121801d04ba 0x3c8e4b282e7066a 0x6ac32f86cd0dca) (w 0x3c8a792c3510cd6 0xd4441588b5114a 0x17ac374855a9e47 0xfd42d446e98a5a)))) (q (q (q (w 0x22ec2c685891e4f 0x1ddc14483350dd2 0x20ac1a888b50cf2 0x14b47614f29869e) (w 0x274445f88930cd6 0x2d0c02c81309d87 0x3b0c45d81fd0b1a 0x1acc0cf8f2916a2)) (q (w 0x6a40d1818b0ce6 0x1b944888f230342 0x197c4d48a850d9a 0xd4433585d30db6) (w 0x274479288b9069e 0x190c4498f1f117e 0x21a405388511e22 0x229445a882b10fe))) (q (q (w 0x19d40fd8efc8263 0x177c2fb80c90882 0x1c2436d8a530bb6 0x7f476c8b428883) (w 0x19cc35984410a4e 0x33a418581a90316 0xa4c32f8b510dca 0x22947928131117a)) (q (w 0x2144434882b116a 0xd3c1a8866b014e 0x22fc449887f1e3e 0x16ac297413193a2) (w 0x3bfc28285030f3a 0x17de2a28607172a 0x1b6423084651635 0x3242ee85f30c0a)))))) (q (q (q (q (q (w 0x7ec19c801d0cea 0x19e412182470f1e 0xba418183690316 0x17dc45e829319d2) (w 0x197c52986cd0dca 0x22d445281ab0db6 0xd4433586431056 0x188c1a98807069e)) (q (w 0x35fc6db876c8673 0x148c29684a11176 0x140c2b9879d0c72 0x168427485051466) (w 0x22dc3038b951dfe 0x3c82282c8b90cd6 0xd44171836919ba 0x140c54545f78526))) (q (q (w 0x4ac02c88b30b16 0x3345ae86d88257 0x2d0c09586750252 0x1e3c77b852703fa) (w 0x62c33986790d66 0x1b942fb81a90346 0x197c5428a530d9a 0x141445e82930db6)) (q (w 0x20ac45a88a50672 0xd3c1a8866b0c86 0x4c43118353100e 0x21a443f88931e3e) (w 0x4a678880a710a2 0xd0412481591e35 0x34fa19cc1ab0263 0x91c2a682570ac6)))) (q (q (q (w 0x34fa2fbc01d004a 0x158c010824704ae 0x1d54294854b0a9e 0x21542fb82e71d6e) (w 0x22ec19c81fb03ea 0x6ac41588b5114a 0x4c60fe81308673 0x7d418085f71495)) (q (w 0xc2c17182e903f6 0x20ac45a88a5067a 0xa4c19c43018356 0x2a8c09888bb0602) (w 0x3a0c4cf86cd0dca 0x6ac36d865f1352 0x17ac2f98ecc8603 0x14b44d489110512))) (q (q (w 0x267c36681311176 0x22e432f86e50db6 0xb8a098c6670602 0x197c372813114ea) (w 0x2bc454841318cce 0x35fc2d0865b1466 0x4ac33a8753033e 0x1ba41a088bb1dc6)) (q (w 0xa2414882d91e32 0x20ac45b88b5114a 0x6a40d088b90ba6 0x17de2968a6e8673) (w 0x2a3c19e88bb03e6 0xc0445c81310672 0x244436d8a85133e 0x33a2098c6671352))))) (q (q (q (q (w 0x17e42ed433994ea 0x18163a9818b0a4e 0x6a4302811f0ce9 0xc2c0fd81f50672) (w 0xa4c5408a8f067a 0x294c3728131117a 0xc0436d865f133e 0x21fc41588b5114a)) (q (w 0x3c44053885110d2 0x396a098c8bf0cce 0x16ac2e68c33054a 0x95c45b825b0f8a) (w 0x158c1408d3e84b7 0x20b42d58bf28603 0x9ec69f43018602 0x2142180c5630602))) (q (q (w 0x90c12d808d012e 0x20ac45a88a50492 0x29c428886910fe 0x1bb4098408d9e22) (w 0x3a4a098c1291e22 0x7d412140938126 0x199c757425b844a 0x20c132430b917e)) (q (w 0x159c3568a490da2 0x2294173801d0616 0x6ac1b3882b116a 0x95c5e2828b117e) (w 0x244419a82490486 0x3c52041c1ab04b6 0xc062e985830602 0x7f45a181590491)))) (q (q (q (w 0x3adc3aa83011176 0x96c04182e305d2 0x26a436686e51546 0x22d445f86670cbe) (w 0xaba041c1ab1056 0x1bb4041430181be 0x4c40948f1110fe 0x20e053885110d2)) (q (w 0x197c3728afb19d1 0x1bb4185c8bf0cce 0x21fc0d58083117a 0x3c44053885110d2) (w 0x15426a40838252 0x76c0468a491166 0x17c42f984310c56 0x22d4452852d0bd6))) (q (q (w 0x24444a7873d1056 0x7412182891352 0x92443486e505ce 0x197c36680a710a2) (w 0x17cc51a408d90fe 0x168402a86571492 0x1d4a19ccd7f0b1a 0x22ec19c819f0126)) (q (w 0x2f14173801d011a 0xcd4124824304ae 0x22d44528291066e 0x1b9436d8a851056) (w 0x1b3412d89a91222 0x22f445f86670cbe 0x4c404188b90616 0x21a405388510252))))))) (q (q (q (q (q (q (w 0xb8a046cf1110fe 0x1b94434808d15f6 0x23645f86670cbe 0x162c6bf80551759) (w 0x96e112822b12be 0xc2e6bf8f270b19 0x19e43598777033e 0x1ba445d825b0ce6)) (q (w 0xa2c148833505b2 0x20ac45a88a50512 0x6a40d088b90c86 0x303a148c5d30346) (w 0x49c45981ad13aa 0x6b645b852d1816 0x19dc19cc7770b51 0x35fc2c683f500b2))) (q (q (w 0x4ac40345678c86 0x35042b3411b8236 0xb94063825b0cee 0x29d408d882b114a) (w 0x22e45a181ad1176 0x1b9436686db150a 0x22ea095c5d30cbe 0x4ac0f981fd0bee)) (q (w 0x1b6c54288b90522 0x26a4488865f0d9a 0x19d2095c1a90342 0x91411286050246) (w 0x22d44528159018e 0x1b3436d8a531056 0x199c1498b430cbe 0x6b453a8eba835b)))) (q (q (q (w 0x199c1498b430b06 0x17742588ec6835b 0x1c9c33982c71252 0x257c33b866d044a) (w 0x229471d8159018e 0x1b6c529882b116a 0x199c32f86e50d9a 0x22ec08d8a750526)) (q (w 0x1b6c5428b43035a 0x46e45e82930cce 0x17743aa85f90cf1 0x181422080c90a4e) (w 0x2d420d6c6db14a6 0x181433a81ad15f6 0x46c0fe81fb03ea 0x68c09588bd0526))) (q (q (w 0x1b6c529808d0352 0x22d445288bf0cce 0x2144434887f1056 0x20c0988f11014e) (w 0x20e0948f110dda 0x197a046c5ab0b99 0x88c2ed40a78dca 0x4a62398f0c8237)) (q (w 0x21a2095c5f90315 0x254c122413194aa 0x13bc0938bb4835b 0x58404a8c8883f7) (w 0x3b9c460422382ba 0x3aaa12dc66b10fe 0x22fc43f83550cd6 0x26cc0fd42919182))))) (q (q (q (q (w 0xc8c41641fb824e 0x15ec4164441863a 0x20b42248b888a4f 0x16b42bd8579072a) (w 0x22dc2e685cf0b5e 0xf94104859c8acf 0x15ec2e08395105a 0x1dd431e863f0c12)) (q (w 0x1af22eece29116e 0x194464582290da6 0x2d622fbc93906aa 0x1dc41cd85f98e26) (w 0x169e11485a717ca 0x18041cd85f90f11 0x169c32682c310b6 0x47c2fb84f709ea))) (q (q (w 0x1a0452f89f913b6 0x14843a787450e8e 0x159c21185dd0942 0x20ac45a88a50b06) (w 0x8ec2e9862305ae 0x3c240eb84c50106 0x24e412b825b05f6 0x230433583551076)) (q (w 0x2c32161c29110fe 0x169e31e89dd0c12 0xe542f585bb1d65 0x15e42d38c950c62) (w 0x22dc2e685cf1b7e 0xae457145a78106 0xe6c75886791912 0x17760448085083e)))) (q (q (q (w 0x44c0768d9909cd 0x1c7c3548a5f02c2 0x10ac3e280890bba 0x182410f839507fa) (w 0x12843ba863d105a 0x229428f852109d2 0x75c41588b7116a 0x14bc2d38e290846)) (q (w 0xb0c6d38f090a8a 0xd5441d893904ae 0x20c43f88c10cd6 0x17de148825b05f6) (w 0x19d4368808504c5 0x322c2d2818b0d5a 0x325431e40858ca2 0x10ac1ca85f98c12))) (q (q (w 0x20b410f85dd0f8a 0x48c08f808516ea 0x1d1c52f89f913b6 0x38a42fb874f0e8a) (w 0x369c29785a70846 0x3c242a282c31176 0x20ac45b88b5114a 0x95c17d80830476)) (q (w 0xa4441d893903ae 0x21fc460866b06aa 0x1cd425d408584b6 0x214289425b8d62) (w 0x8b411a859c810b 0x117406782bc8587 0x276c19f84d10c9e 0x2574350899f1402)))))) (q (q (q (q (q (w 0x31c215ec4ef024e 0x11762e685cf0b76 0x117425dc42b1af9 0x2dd441685f90b4f) (w 0x177678485450a5e 0x24640b089590491 0x25e437c82890d3e 0x17de1aa866b06da)) (q (w 0x16722fcccdf10fd 0x16bc37c81f315ae 0xbec220836d0bee 0x21fc46083550cd6) (w 0x180604c80830522 0x3b448c8cbf05ed 0x18161b788fd0df2 0x48c08f80f10ce9))) (q (q (w 0x32440af81610316 0x1f9c3a787010d52 0x182431e84a10a42 0x9643e2842b072a) (w 0x38a4302825f04ba 0x22942b384230c02 0x22cc41588b7116a 0x2144288099057a)) (q (w 0xd5414886230ba6 0x20c16b866b1182 0x177215ec5f910fe 0x29642fb87c505f6) (w 0xaf445d8da703fa 0x2144288099116e 0x20c33588c10522 0x20b2042c5f910fe)))) (q (q (q (w 0x20ea15ec28304fa 0x2e1c63345678cd6 0x109c20c45dd8cd6 0x1c5c38783e30736) (w 0xa240c28e8487c7 0x3b407882f50632 0x1b0437382231912 0x177427b84f507c6)) (q (w 0x1a0438e8123024e 0x253c641879f0d52 0x75c78486830cbe 0x159c1b6893905f6) (w 0x22d445285830bf2 0xd5433582d71056 0xa44311887f1182 0x1d8a111c08310a2))) (q (q (w 0x152c78583b31d4e 0x3ab218cc5251262 0x94c6d18da11c9e 0x2a8c2ee83190342) (w 0x3c2434189a90f3e 0xdb449c82fb03ae 0x88c45d85f90ace 0xd5433588b5114a)) (q (w 0xa44311887f1182 0x20c4288085117a 0x21fc78188c08447 0xece33589048633) (w 0x33541798da11ac1 0x17e444945678382 0xcf42fe8a668bef 0xbd41f182890cf2))))) (q (q (q (q (w 0x5840af80ed0246 0x20ac45a88a50132 0x1a0c3cf85830106 0x13bc27b84f510fe) (w 0x1a0412c871d0bba 0x253c3cf81d70d52 0x1a0c5eb865f17ee 0xc6478485450a62)) (q (w 0x23041aa866b0bee 0x21445e829110fe 0x2a3a042c8930446 0x369c78485451cde) (w 0x19ac18c8bf704ae 0x20c14888c106aa 0x88c43f88bb0476 0x3c1a042c893010a))) (q (q (w 0xb4432b422384e2 0x36345b18b088523 0x1e4c37c88bf0fce 0x358a18cc66b0d06) (w 0x30cc055433d9b42 0x224a2eec5cd07c7 0x2fec28f43198632 0xd4c1b686ff1312)) (q (w 0x18cc2118d47100e 0x3bec2e585cd1866 0xbec18e84411dca 0x17de041866b10fe) (w 0x28cc25089ad100d 0x31742bc863d09d2 0x95c77287410c2a 0x17e6041887f116e)))) (q (q (q (w 0x17e4300c3e30119 0x17e62fb88b70b56 0x18f42508b8f15cd 0x3b943a086150b86) (w 0x36fa302c0830cd6 0x2a8c32a854b0342 0x149457389a909d2 0x158c31e88bd0942)) (q (w 0x14bc3a0861516ea 0x22ec04185671172 0x28c424884508c9b 0x27942f48c950556) (w 0x124645b86070bd6 0x20b42a585b90e95 0x26a40d081b31546 0x124445e8da30a4a))) (q (q (w 0x159c45c852f0c9a 0x17e430288bb0106 0x224c18c85f70cd6 0x16cc5ca45f7810a) (w 0x3bfc1e58a328bf3 0x2142302c9e51cb2 0x7b45a745f78bee 0x1af60d0854c8c9b)) (q (w 0x18ac31784610c05 0x16a660d85a88db3 0x3162185ca850615 0x1043b781f10e02) (w 0x2bc41d585231afe 0x173c2ad855f0b42 0x1062b881bb0b96 0x1b9e2b7842d0b9d)))))))) (q (q (q (q (q (q (q (w 0x11a2374c5ab1729 0xd4c10c8807045a 0x29bc2cb890500da 0x21fc45b86e90a62) (w 0x1802384c5ab0cd6 0x22dc2d5870904ae 0x38422046018476 0x181645b86070c0a)) (q (w 0x90c1fa81a50b51 0x2a144d78d7f0b1a 0x22f429286db0f5a 0xd4c1a788070c0a) (w 0x20ac45a890506a2 0x21fc0fe86430106 0xa2417d8976834b 0x20c43f89f50922))) (q (q (w 0x19e41fa83388923 0x2a141478d7f0b1a 0x22f429286db151e 0x190c41588b50922) (w 0x97412b887f03fa 0x1b6a147c1a504b2 0x1ddc45e85250616 0xd3c40386790c0a)) (q (w 0x97412c828f06a6 0x22ec29781fd034a 0x20ac45a88b90c02 0x190c335808310fe) (w 0x147c17d890a834b 0x196c05584e91c52 0x25ec69f842304ae 0x15b433588b70b56)))) (q (q (q (w 0x104416428f834a 0x97c1dd87c50b72 0x1d0443f890504ae 0x10645d80830ada) (w 0x20b42dc8bd916f1 0x14142958b730ab2 0xa3c0208353100e 0x6942a2856d0e82)) (q (w 0xc64041866b10fe 0x10604288930bee 0x69636d8a850b19 0x2572147c1ed0b95) (w 0xf6c541430b8132 0xce60d98da28633 0x172a1fac6a90615 0x9d45b2449196ce))) (q (q (w 0x228a282c3210ada 0x210c14d45f799fe 0x23dc27788cc8537 0x1816214892c8c03) (w 0x29b2384c2051a39 0x248c290471384be 0xd2c1028e168e2f 0x1d2e0df833c8e6b)) (q (w 0x14723bbc2111855 0x1d14316836d0c92 0x1a8c34f89110df2 0x210e1028e9a8f13) (w 0x5dc17c48559a1a 0x385c009800d0022 0x242e117815491fb 0x38142148e0f123d))))) (q (q (q (q (w 0xbec6f68e130952 0x25de214851e92b3 0x19c633886970259 0x1a5e0b089530491) (w 0x1c9a4a9c2310695 0x334222812d0d32 0xdfc1c1848c825b 0x26b6129806e8d33)) (q (w 0x95c04081a10482 0x5cc065829a9367 0xc0c13083708537 0x4044e28b6a84c3) (w 0x242e485834a938b 0x16721b1c6af06c5 0x15ec24845b58b6a 0x19ca4eec2830d5f))) (q (q (w 0x9bc7514a3585fa 0x297e699806e94b3 0x2543384a678132 0x179c2bf4a6d811e) (w 0x109c5804a818bca 0x32721ccc399094e 0x16d2541c09b0422 0x33f40374a8f841a)) (q (w 0x2b8e040885895af 0x25dc28e84a90fa5 0x20546de8b3e92ef 0x23dc6dd8b3e95f7) (w 0x25de4bb8afb09f2 0xdd2357c2810d5d 0x35ac0084afb9aa6 0x1c74242841e961b)))) (q (q (q (w 0x2c6e4a7892d1456 0xd2256dc11915b5 0x10a42904b3f829a 0x11cc1e584c0969f) (w 0x2f3a5acc63d0c76 0xa0c2e74b5d89de 0x9a41284b638af6 0x258c6364b67840a)) (q (w 0x3694751863f0c76 0x2d9c51787a304de 0x2cc05a85cc96e7 0xd1410981551486) (w 0xf2c260838f193a 0xb3431e863b16b2 0x2d9c3bb8b730596 0x2d616a8cfc8167))) (q (q (w 0x290e23f8acb00de 0x5525c3c0990489 0x343416582cd16b2 0x2b405782050af6) (w 0x4dc51780b30696 0x5ea056c47f0a26 0x2be3bb80b3013a 0x18ec1668c6d055a)) (q (w 0x11fc52180ad0c7e 0x26457b40ad82d6 0x3a3a521c7df0167 0x14843a786a905aa) (w 0x108c23f8a430956 0x2bdc3ef4a438b9e 0xe5c1ce8c7c971f 0x2e3c2558af70d92)))))) (q (q (q (q (q (w 0x290c03782530102 0xca40f081e503da 0x2b2c05682fb0592 0x118c3ef40ad8512) (w 0x2a843f1446394c2 0x11fc16a4a4394c2 0x148420a8af694c3 0x1b8c59589890916)) (q (w 0x1b8e5218a6105ca 0x43c24489c10d1d 0x58453680c5019a 0xc5c16a878915ba) (w 0x1f7c432887910ee 0x1314371881d10ce 0x5140568d8d0a26 0xa24565833308fe))) (q (q (w 0x120c6a840ad82d2 0x2bc0378cfd1352 0xa2423f863d0be6 0x16c458d46e38942) (w 0xd2c533822d0462 0x4dc37183230f46 0xa74153816b0a26 0x12ac1548d9d0fda)) (q (w 0x1b8e23f8acb015a 0x299e14e8a8316e5 0x914124825d0361 0x1aec02c80571cee) (w 0x109c0af870f0ce2 0x1c7436684f509ee 0x197c573892d0cfe 0x26407f80fb129e)))) (q (q (q (w 0x215405746bb99fa 0x108c13b85cf0af6 0x1f8c35d806f125a 0xccc3ec87eb0fca) (w 0xa7415382d71596 0x1b8c0a28dab015a 0x11fc28984c502d6 0x215607a8ad6815f)) (q (w 0x33402880210ce1 0x2b740b084890916 0x1d3c3a286a91382 0x42417b467181ea) (w 0xc8c13781b30e96 0x4dc05788550e6a 0xa9c565816b0a26 0x2be23f8dab015a))) (q (q (w 0x26417d8a6700dd 0x1a540b0810f0102 0x119c24487330d52 0x14841fb84fb086a) (w 0x3d433883990a3a 0x11fc0b58513098a 0x23844588acb0666 0xaa447a87f7108a)) (q (w 0x51437180af015a 0xe6607a8e8e815f 0x2b92057c0af02d1 0x1aec3f14467862e) (w 0x1f643f587e50fee 0x253c33f83988ce3 0x1bc42a86708d77 0x36345658513098a))))) (q (q (q (q (w 0x19c60b4814508fe 0x1b8e13781b304a5 0x9bc0d982fb0679 0x1fd43f9873515ca) (w 0x1b8a533c2a90fda 0x1cd407a8789164a 0x23cc44f88db062e 0x119c46f47898552)) (q (w 0x1d345568ae488cf 0x1b8c6d0809d0212 0x119c39a826f0366 0x299c3c482a708fe) (w 0x368404e882688cf 0x1cd413781b30dc6 0x26923c4c2a71132 0x6cc3718da1013a))) (q (q (w 0xa9c471873504de 0x144c09b878908ce 0x3634565816b02d2 0xb5c057867108fe) (w 0x94a056c333015a 0x3922057c1b316e2 0x120c26844678022 0x2b5470944838e7a)) (q (w 0x4c008813c8ce3 0x1e264de8b828e6b 0x299e13e82830f45 0x324a541c5ab11dd) (w 0x120c5a24aa1991e 0x195a241cae7129e 0x13c456d4aad9d12 0x2cac264848895b7)))) (q (q (q (w 0x2c6e4a78ae7168a 0x8c432c84db0695 0x3c10d8cba964b 0x38041a34b738566) (w 0x15ec14185ca975b 0x302e46d8d06979f 0x303e70984670b31 0x295e12f808b14ad)) (q (w 0x8b430983e308b9 0xf8e4a9834b01c2 0x86a60dc4db1c0d 0x254c273806d0b26) (w 0x19641a4865b0a66 0x1b664b8503026e 0x14ce4948a7b15cd 0xbca2c9c57d0b9d))) (q (q (w 0x340088c2b82ee 0x319e04587c098b3 0xe441c9850b1371 0x31f63bd889498e3) (w 0x320e3ea84ef0f8d 0x323e05d80630279 0x1dea65fc70b1925 0x230c27d4cdd8852)) (q (w 0x1734215850a99bf 0x3506278883e99ff 0x1cd623387350699 0x33fa526ca4d0cb5) (w 0x3842dc8e0708ee 0x1fec4554cff84fa 0xbda6a3c383114e 0x6841244cc5998a))))))) (q (q (q (q (q (q (w 0x354e3548cbc9aa3 0x3312241c1270905 0x3316515865f01da 0xeea375c2890dd5) (w 0x7a41434d619b62 0x14ec29b86289ac7 0x35f60ef85ca9ad7 0x2f9a6ccc56d0c7d)) (q (w 0x2f9e325864f07f2 0x16ac046827d181d 0x30b6616863c9b63 0x134a6dbc2a31759) (w 0x1b6c5be8a0107e2 0x385c5b24dbd89da 0x24005813c9c03 0x393e70b83489c93))) (q (q (w 0x53a39ac7a30e69 0x3ac272dc34b045e 0x4c7344e6f9742 0xb343d14e69801a) (w 0x2400581429cef 0x17346b185c89d07 0x3a4e28385bc9ac7 0x18fc4f281e31b45)) (q (w 0x31663d18c589d37 0x1962615c17b1855 0x298c4774eab9cee 0x24e065809294c7) (w 0x32e2e689531c2d 0xd1c4f58a5102f1 0x16cc1f5859c9d5b 0x3ace2888e93041a)))) (q (q (q (w 0x3ade0f681e10ab5 0x134228cc4270a31 0x18f219dc4d30676 0x16b45c84ebb8c16) (w 0x3b0e0d58dc69723 0x4400680130e85 0x277651789dc9d8f 0x230c41788a7134d)) (q (w 0x23c427788c89d9b 0x17ac06f89749dcf 0xc042f54efb8bd2 0x178c32b43018bd2) (w 0x161c0f985a1068e 0x1636291852b0b1a 0x10a42e6827d0f81 0xa241744efd8846))) (q (q (w 0x3c1e305863a9e07 0x3452781cf03068d 0x10d43824f099a62 0x136626c865a886b) (w 0x200a59dc1fd1675 0x16e477e4f0d89e2 0x2c2e2788b0a9e23 0x1dae0fe876b1715)) (q (w 0x7a478ac22d08cd 0x3c6e0d58db29e33 0x57a266c4cd0bbd 0x1bb44774f1f822e) (w 0x2647294f2191e2 0x9ec7094f239102 0x13c44cb8cbc9e4b 0x2c9659286569e4f))))) (q (q (q (q (w 0x223a794ccbd1e45 0x1e8c7254f2b92ba 0x1cd4288882c9c97 0x31660098c589e5b) (w 0x1a944d7875d12bd 0x394c79488008ebb 0x3cbe214885e9e53 0x384c5d58dd508cd)) (q (w 0x3cc604587c49bab 0x4f2771cee310fd 0x1962799c34913d6 0x2f2c59a4f3596b2) (w 0x12ac07a8b1a9797 0x9fc18d8dec9637 0x5941bc837704f2 0x4400688309e6f))) (q (q (w 0x39646d14f398026 0x1fd279dc1bb0aea 0x16ac5944f3d81ea 0xdd414281669e7f) (w 0x3b8c7484f4186ee 0x3d0e2dc8a4c9d23 0x26451585331e79 0x3d041908d8d05f6)) (q (w 0x22fc6298b249e8b 0x13a47034b25905a 0x57c34f87450a3a 0x20b404c8b251dc6) (w 0xc8418f8d8d1e8a 0x144c7a082fb0636 0x23fc67f8166964b 0x2c942888c710e6a)))) (q (q (q (w 0x2f8267fc31f0636 0x1d1428e84e91c0e 0x31c404c8f290d3e 0x2a0c5624be18a22) (w 0x3a7c3d94ac59bda 0x10a456284b90fe2 0x34e45858f270846 0x26479486a11402)) (q (w 0x144467f8be11a6e 0x3d0418f831b164a 0x195c25e8ce0958b 0x316430a8a9d0cb2) (w 0xdd40b3827904fe 0xc842888c7106ee 0x23fa13ccb25158a 0x119c1a34ac5829a))) (q (q (w 0x32b25f0c7a3164b 0x49c4464cad82ca 0x231479c4ce1919a 0x16e413d8a6899ff) (w 0x37b2534ce93195a 0x2232749ca690a66 0x12e46f64e9f8972 0xc7c7498a691c86)) (q (w 0x9e417d831b0642 0x1f4c25c87b284f3 0x29a628e851f0852 0xdd412b80991989) (w 0x227213cc279198b 0x25741ed887b189a 0x224c0898511112a 0x27e41cc815f083a)))))) (q (q (q (q (q (w 0x3a4e3a787450d52 0x22742888d651129 0x13a425584ff1126 0x3c44749851f0a42) (w 0x24b2749c7e31a2a 0x7b445084b9167a 0x2cf63f1832303ca 0x321a771c95d10f5)) (q (w 0xc7432c88a109d2 0x1f8c59e8e9305a2 0x225259ec2790132 0x44c2888c691dc6) (w 0x3a4e1cc815f1126 0x251c43d4ee392a2 0x22540d0895d0492 0x3b4089851105ee))) (q (q (w 0xe640b0815f1126 0x2cf432f86cd0d52 0x9e613c80990fc6 0x196a4a3c31d182d) (w 0x385c592403f807e 0x1f2c7344b3d93c6 0x32041188c3e9cd3 0x13bc6568846987f)) (q (w 0x148428e84291906 0x3c464958c81898a 0x3ca67218cad0f65 0x3ce63fb84b911ed) (w 0x32b479b84b91c85 0x29a279bc3210636 0x13bc79b8f459256 0xc8418d8f111e72)))) (q (q (q (w 0x13146a78ae69e23 0x3a7e74f87e09e8f 0x11840fa8be50ca1 0xed41c083db0a76) (w 0x36f45ae87370f3e 0xd5c3418b7d177e 0x34dc79c8e9f024e 0x3c447a384c51a9e)) (q (w 0x32b43e341f58642 0x32b43e24bbf99fe 0x18145df8511105a 0x3c461cc87f6977f) (w 0x148421486bb1e51 0xc6c0fa8bbf1256 0x36342888d38977f 0x3c8c2888e909e53))) (q (q (w 0x144476988c09d23 0x1aa47484ed39a9e 0x3a46769851d0e9e 0x3c4427c83990fad) (w 0x3d1e27c88149e23 0x3c427a4c79111e1 0x24ac28e8f1192a2 0x7d47948bbf1d22)) (q (w 0x13bc6dd41f58642 0x24ac5dfc5210a3a 0x24ac2778a689d23 0x3162748ce911e72) (w 0x28bc13d8505059a 0x1284282ca9d1b16 0x14b45b24f4b977e 0x1f127a6cb750542))))) (q (q (q (q (w 0x3d3e21487c70a22 0x3a2a0fac1f51989 0xbcc17a81a101da 0x2a240fa4cc5859a) (w 0x316421487ca83eb 0x11fc289813718d2 0x14147944f519e9e 0x9ec7a885210942)) (q (w 0xa141ba450582ce 0xddc0fa85051ea3 0x13bc79c450586ea 0x2efc7a58f5394d2) (w 0x14161ba8505050a 0x3d2e3fb84ab1181 0x23f2065cddd0195 0x32c13d89590f96))) (q (q (w 0x144c09b834905da 0xc6c7a7847f12ee 0x32e29084230642 0x23da4acc1651861) (w 0x3c4476949779e8e 0x3ca428e80cb12b2 0x32e282832103ea 0x2a625dfcf53177d)) (q (w 0x323a640c51d1902 0x8dc7248cbb079e 0x173439a89530462 0xa142118c191bba) (w 0x320479b8a990a3e 0x7d406584c5177e 0x32e28283210636 0x32a0facea50f89)))) (q (q (q (w 0xc2a065ca891256 0xdea282c4ef15b2 0x3ca4573473582ca 0x264618f89909533) (w 0x1f1a640c4ab0fdd 0x392c6834c8f8116 0x1f8c04c8ee29977 0x212683c2790196)) (q (w 0x8ec3f1851110aa 0x2142828894810b 0x1f02042c87b1146 0x227421184290f22) (w 0x28043a28d7b0a3e 0x13bc18586a10d3e 0x224c2888895024e 0x21ec3f180850956))) (q (q (w 0x341c68a40859146 0x21613c80cb010a 0x2254401813718d1 0xe62282c4ef09f2) (w 0x144444984ab15b2 0x2f4445048558fc6 0x1d1428e84a10972 0x141404c8e930d3e)) (q (w 0x32c3f188a31d12 0x8bc0a9450584f2 0x224c1a4834b015a 0x22544018511026e) (w 0x228c27484ef09f2 0x9e406585f6815b 0x57c39c8d7a95b3 0x254c44e81130e73))))))))) (q (q (q (q (q (q (q (q (w 0x10a43e08efd0f22 0x10725e8c51f0846 0x19dc577870f084a 0x57c06380f1024a) (w 0x1d1435489f902c2 0x12cc25b8bd10e9e 0x215444a809915b2 0x1f8c2828d15015a)) (q (w 0x32c44b8891104a 0x3aa042c08504f2 0x2b60a7815308f2 0x9e406586bb0fc5) (w 0x54e2bd8b60829f 0x17dc25084b91142 0x1f8c0a788930a22 0x21604282790196))) (q (q (w 0x2ce2065c6170981 0x664704414f810e 0x14164de890684f3 0x17de1ba823302a9) (w 0x2efc6418d39169d 0x3cac467461794d2 0x2b660ef837490ab 0x2ce64478127119d)) (q (w 0x5525e8c4050a11 0x49c3df4d0780ee 0x40c082817c9c13 0x3a960768cfc9d27) (w 0x23c2771c4290fa1 0x380277ec88f03fa 0x38061908a2f1bfa 0x31d2701c29d1c05)))) (q (q (q (w 0xbda63ac31f032a 0x10a469e4f119d4a 0xd9c0424d3d8e8a 0x3cde2f980e09e57) (w 0x2af63d1800d1579 0x3862738ce710fa5 0x2d9270cc011001a 0x220256cc2f315b2)) (q (w 0x77c70b4d3b9a76 0x278c1ba82f505ee 0x2af618f8abc9e8f 0xa047a7c5711a39) (w 0x4644404f538326 0x362a7abc8011eab 0x376c6d14d8b8ada 0x241c4044ddb96ca))) (q (q (w 0x7a42ad4f59962e 0x25bc1224f5b8376 0x20364068ec69ebb 0x21fe3f084ab10fd) (w 0x3b1e3eb84ab100d 0x3d7e40483191021 0x12a543ca871119 0x2e605c80bd0792)) (q (w 0x298205ec1ef079d 0x4cc6a641ef85ae 0xf3e2a18b0c8793 0x9e2530c5751795) (w 0xc746f442798dda 0x2f2e06b8dfe961b 0x3aca28cc6670a31 0x1bb463a4d4d8792))))) (q (q (q (q (w 0x28a66ee8a2898eb 0x2f9250fc38d143d 0x14e43b94be58a72 0xf8e0cd83e28ee7) (w 0x337a6f4c3231d35 0xc8c79d4cdf914e 0x27760c989dc9bff 0x247a2d4c5390b51)) (q (w 0x5cc524491f8cce 0x11760cd845c9493 0x2d722d3c19b0b4d 0x198c1604b5d8cc6) (w 0x11a60cd84688583 0x1632357c6ed0d5d 0x3774248458d8b06 0x2d263338b488923))) (q (q (w 0x37a250fc3c5143d 0x19a43894de9832a 0x37fe0ca8dfe8e27 0x4a274cc6691d31) (w 0x9f42d341299bba 0x1abe0cb86ae8b4f 0x10720fdc66303f5 0xe2c6b44e9b8852)) (q (w 0x3ace11884669ad3 0x1a6e32c8c050d35 0x3a6a79dc19d13aa 0xdda7b0c7bf0116) (w 0x2af47a34f638636 0x3d458b4abd93c6 0x3d964c78cfa9e8f 0x32f27b3cadd0fe5)))) (q (q (q (w 0x1a644524f69810e 0x3db62578b6c9ed7 0x34827b7c099083d 0x34008801302ee) (w 0xde41168b3c9ee3 0x27b259ecf63129a 0xa9c0bd49ed8366 0x1e00382969ee7)) (q (w 0x1ba14bc5811451 0x9d41bc45819e56 0x1fbc7a3880e9eeb 0x2302407c8b9110e) (w 0x380c6d74f778952 0x1f527bcc2a90a5e 0x8241284f7b8112 0xce60ca83389efb))) (q (q (w 0x3dfe18f826d0acd 0x3e064478f1f102d 0x22044008f690f7d 0x1adc00081b09ed3) (w 0x60b986ab0da6 0x429a85391afd 0x92411282bb03a2 0x7f44af8b3b0682)) (q (w 0x1a944cf8a85135e 0x2d92000c1270d42 0xa2459d41b1978e 0x1ade6b7824e8a73) (w 0xc2a369c31f1a19 0x2cee04c80018002 0x4245e3c0d51999 0x92e12583469adf)))))) (q (q (q (q (q (w 0x8142334d7f85e6 0x3e1670b8d7e9f07 0x38ba7c3c1b31b41 0x26c7644f898556) (w 0x94411780b89d93 0xaa455d850e9f17 0x3e3623b85ec9577 0x393a7c7c4b90fc5)) (q (w 0x5e2727c34b0416 0x3e461a58349054e 0x1fca361c6c306dd 0x111c2f64f93862e) (w 0x3e5e18b89289f2b 0x28da786cf0d1129 0x9ac67f4a379076 0x3e6e04d8c9c9f33))) (q (q (w 0x2e5a7cec3170fd1 0x2cc41ca4f8f9f1e 0x189c64983709663 0x2df41f88be70e16) (w 0x1be4277831115da 0x12d425886830f3e 0x189e1388f8687e3 0x2f9e13881b3049d)) (q (w 0x3e42280c5af0a01 0x1141e84f8798fe 0x5ac6a440458afa 0x21ec679889e9f3f) (w 0x2532679c89d1136 0x3742f84fa180d2 0x14946f84fa381b6 0x3e9644f8895113a)))) (q (q (q (w 0x10d27d3cad10a11 0xa246c94435887a 0x267c1aa81fa887b 0xdb449d833e9b27) (w 0x3e0a377c6ff0dde 0x24ee129825503ca 0x17c27c1c60d1f29 0x3ea61558f95889a)) (q (w 0x1e5e5cc853f0f2d 0x3eae29f85410b91 0x9221e0c3c10759 0x7cc2ce4fad8d9a) (w 0x3ec607987f09f5f 0x165a7d9c27b08cd 0x11a7dac3ff0816 0x11e2e783d103ce))) (q (q (w 0x15b42ad81df1b4d 0x290c4324fb79cae 0x23c46bd88ce9487 0x3eee6df85cc9f73) (w 0x1f1a7dec09900dd 0x3efe3d48a2b0112 0x10727e0c12709a1 0x10c43fd4f7b9ef6)) (q (w 0x1ee63dc8fc09f87 0x2f427c7cf8f1141 0x3bac3e34fc59ad2 0x3f260798e5e9f8f) (w 0x21cc47280991399 0x4741ab899c9f97 0x3cc3d4411d87b6 0x3f360448972933b))))) (q (q (q (q (w 0x374a77ccef91d01 0xe2c2844dd38a7a 0x7f452b4fcf8712 0x34f428f4a578f8e) (w 0x2dea69ec4290116 0x10c45764fd18c16 0x3f561408d589fa7 0x3cbe3e08f2f1141)) (q (w 0x2b9c6e689db1895 0x6ac4e54c4b8db6 0x27415581789397 0x14b42058fa69faf) (w 0x322c42d4fa79842 0x276c2308425084e 0x2d745cb8b7d0e02 0x27f2230c65f0db6))) (q (q (w 0x2e2a5aec429132e 0x3f6e4ae8fd98826 0x1b6c3bd86a91402 0x2b2c7eec4e90cbe) (w 0x3f861cd84429fbf 0x1b6c6e689db17e9 0xa0c13e8cfe9fc7 0x20a620288289fcb)) (q (w 0xd546258fe31199 0x2b2c2748fdf112a 0x2f0c5d18bd09fbf 0x1ee621887b897a3) (w 0x2aa27eec6631fb9 0x27ca7f1c4050816 0x20a42848ad11b86 0x3cac03782750a02)))) (q (q (q (w 0xffc16188289b87 0xdcc75d8e129fcf 0x20a42cb828104f6 0x35c5aa4ebb8816) (w 0x34e45734fe98016 0xa27f6c4e91fd7 0x102c202828502ca 0x3fbe7e38029881a)) (q (w 0x2f442978ad10a12 0x231428684e91fda 0x25d41be8a689fdb 0x11dc4c485ed1fd2) (w 0x3f8c284894f08da 0x3f3c28684e91b86 0x198c7f68fa7118a 0xdf61998fdf1fba))) (q (q (w 0x249c3e385a118c1 0x108c21284270852 0x230c4538b7d15ce 0x188c33186db13b6) (w 0x13a47ef8fdd06fa 0x3f6442a437d8ba6 0x1b6c5be86a91402 0x318646783330cbe)) (q (w 0x370e1be84e91596 0x31824bacfe912e9 0x31861be84e91b0a 0x14240148dbb1ef5) (w 0x1cec297898f15a2 0x23c47dc8bd107b6 0x233c471850d09d2 0x2a411e8f0a8e77))))))) (q (q (q (q (q (q (w 0xd9403882030302 0x14a41a1833f0442 0x1bd43598763019e 0x1c2c57786870d82) (w 0xf5422c870f13be 0x2e2c7e0851b07ba 0x2804551868b0e8a 0x1a8c352869f133e)) (q (w 0x27f41d0839b0d42 0x36ec3ea8b5b0112 0x49c47088b1108a 0x2a744ba863c8153) (w 0x33e23684770bda 0x1424054c0290151 0x160c7d388eb019e 0xd9c63086230e76))) (q (q (w 0xdf446781271b86 0x13a428681451f9e 0x193a0c0c3330ba6 0xaba101c33f1666) (w 0x109c2214343889a 0x1e6a1b2c459084a 0x267c0fd437d81ae 0x17a21eac6a103f7)) (q (w 0x17aa1eec6390aa2 0x1cfc29186810a72 0x49c1ed8d7b0ed6 0x17ac19283428a53) (w 0xd0e54e863d0bd2 0x6042398fcf0985 0x6043318b848a73 0x14bc31885e88d67)))) (q (q (q (w 0x1b065138bc30b92 0x228a37acfc31719 0x1acc25084e91aea 0x123c360473b8302) (w 0x2a447546c18816 0x188c36085831f4e 0x51439d83670a72 0x233c47c850d0a12)) (q (w 0x60423986b311c6 0x1fc2054c5d309d2 0x1fec4c488ef169a 0x14fc6314181929e) (w 0x60229cc53d032e 0x34e46ba418189d2 0x13a40c086b3912a 0xc5c3f64181941e))) (q (q (w 0x147c2098e528d83 0x280433f898909a6 0x1cee09386db129e 0x1b9a3b5c9b702b9) (w 0x12642ac479b84ee 0x238e29e853f144e 0x30ca4bac2771865 0x310c2854aef8b56)) (q (w 0x2cce610852d0816 0x2aa240cc3891031 0x2d6e2d58b4d8156 0x2df433f873d1fb5) (w 0x384a610ca0f129e 0x13a46104c618c1e 0x338a610c4e90d66 0x310c6714dc388da))))) (q (q (q (q (w 0x15e45194f7b8a5e 0x126c1be897e9fb7 0x370c1ee849e86fb 0xccc4f2837d0c0e) (w 0x3a547ed86071ef6 0x2a461086070c72 0xf760548c210dd2 0x2334791866712a1)) (q (w 0x3c8239dc73b0666 0x199c46686670a52 0x308637887e88a53 0x9ec6e1c6671bd9) (w 0x35047224f238502 0x9ec04c880d19fe 0x1a5a406cb291052 0x199c5314f7b81e6))) (q (q (w 0x23327eec3331fb7 0x9ec2e84fdf8cce 0x3f0409381629fdb 0x15442ab8dd082c7) (w 0x52415780d7093e 0x20a42858ad11f06 0x20342854dd184ea 0x203630686530c1e)) (q (w 0x1bc40685290e75 0xccc32184e91ba2 0x333c7f485f08e77 0x2064199873b0a5e) (w 0x3d1440685288e77 0x2cc4142827500de 0x11b428584051052 0xf7432184e90e76)))) (q (q (q (w 0x1cee40c80a918e2 0x1cec6e8cb3316b5 0x1cee40c80a918e2 0x3f027f8c0f30fd1) (w 0x17b43a28431026a 0x594307814914d2 0x11a41bc82231a1a 0x13a413a89f31bba)) (q (w 0xccc05483dd0e76 0x2ca432985ec94d3 0xd408381c701ae 0x15bc1d2849f0abe) (w 0x35c5ec849e9fe7 0x17a466785f10ca6 0x289c5198ff30a5e 0x13a453487b91fe7))) (q (q (w 0xccc39d83dd0152 0x1fd4079876a8f73 0x30cc6df86670342 0x27cc6ee82fb1466) (w 0x49c50a833304ea 0x1cfc3868fac94d3 0x3f040b18a33184a 0x26421885430bc2)) (q (w 0x1bc7f98fdd0a52 0x13a43dc8a1514d2 0x1cec1ee80a90c86 0x199c7f541638666) (w 0x58e2748163119a 0x195c140827b18c1 0x28cc2d58aef0eb2 0x2a43dcc5071ba6)))))) (q (q (q (q (q (w 0x58e1ee873b02c6 0x1e8c6b680ab1f75 0x3e0c2978f7f0382 0x36e4414850b15a2) (w 0x1cee40c8c7104ea 0x2064329880d1699 0x20342948f2a901b 0xccc274873b00de)) (q (w 0x1cee0548c710c86 0x2334406c6671e55 0x31c46e8873a94d3 0xf740b188190152) (w 0x37742348d0c8e77 0x2d3654482751b72 0xf7439d81630b02 0x95c7334c618152))) (q (q (w 0x150c3298a331866 0x31847ee85290132 0x2d34037864309d2 0x2a41ee873b02c6) (w 0x2d3403787b914d2 0x1cec0b183dd0152 0x11b41be849e82c7 0x102c2b98551072a)) (q (w 0x384c3c58b950a5e 0x18e456a8343064a 0x58c30389e51d2a 0x58e054833307ba) (w 0x58c23988190985 0x289c7e188d68687 0x58c5078b8486fb 0x15466e98aa487bb)))) (q (q (q (w 0x3fb239dc46306e1 0x14a4573478b8b72 0x172413a865300de 0x128432184e91462) (w 0x278c51983cb11f2 0x58c1a180a907ba 0xd0c28385508797 0xd0e0b180a90796)) (q (w 0x181c1e5c47319c5 0xf760b183430152 0xf74294c9e31465 0x58c1a184bf0152) (w 0x58e0798ad68153 0xd0e44e8b6f1005 0x2ffa1eec0f30cf9 0x199444a44bf8232))) (q (q (w 0x31447b44551919e 0x194e440888f1002 0x2192534c08b1395 0x2d3604c889b1396) (w 0x1bc3df83db1a79 0xe445e14b859112 0x3f3c23984c30a12 0xa8c10287a298c3)) (q (w 0x53459f834b1a7b 0x399e1ed89fa9ba3 0x15c46e888890f7e 0x13a47e28fab0b7e) (w 0x3d3e0c98f4e9ed3 0x2f427bfc7771739 0x11b47c64fad9d2a 0x10146304f8d872a))))) (q (q (q (q (w 0x35ea630c4730a12 0x1cf421284430242 0x2df43fd84b1096a 0x31ca658cb971962) (w 0x32c44468bd11052 0x11fc4fd87bf04ee 0x221456585d309d2 0xf6c43d888f1106)) (q (w 0x32c25e8c0a91112 0x33743e787d30f92 0xd22658c47f1e5e 0x32c269ec34b1a7a) (w 0x32c656585d309d2 0x32c447b8dbb10bd 0x3eac5e14cb189d2 0x1182658cfc51962))) (q (q (w 0x70c64c4f2f9896 0x4bc0bc8bde9933 0x9dc64c8f7f0266 0x14345e88cb11f77) (w 0x2b2c2748fc697a3 0x2a45e888811f76 0x1d145df4bd18a1a 0x9f41418d0a977f)) (q (w 0x3eee2748a869963 0x23e47d64fc38152 0x10c45bf4bc39786 0x2dfe1ed87fb0842) (w 0xfc47e3c4b10885 0x2dfc41c88d511de 0x19fc076815f0242 0x12841da8425131e)))) (q (q (q (w 0x1eb44a78cfd1a8e 0x174c23f8ae716fa 0xd9428e43f18132 0x263c3a284cf083a) (w 0x1a84352869f1402 0x2b2c1f8806e86cb 0xfc67c784e917a2 0x32425a84250885)) (q (w 0x2b9c5be8cfd08b2 0x238447888f70ff6 0x174c274847f07e2 0xfc65e8806f1596) (w 0x133e0e281050a1d 0x2b3c034812f02f1 0x31847d64fdd929a 0x3b321f8c3f118c3))) (q (q (w 0x10944ed86f91916 0x97412c84b1096a 0x2b9c5be86db0d06 0x3b36466886b1d32) (w 0x3b347d6c4cf1fb9 0x15445e188531102 0xfc446288cf112a 0x2f4428680a909d2)) (q (w 0x2e34218818087e3 0x6061f8852f15a2 0x20a413b89fb0f7d 0x21ec1ed86650a12) (w 0x2a42748889111e 0x2f0e1f8852f15a2 0x4c008809f19ad 0x9c41358277001a)))))))) (q (q (q (q (q (q (w 0x32dc28483911052 0xfc42978ad11786 0xd6c6464bc38302 0x20844e68ef508c2) (w 0x223c332887d1106 0x13a44448739024a 0x2dd4658882897a3 0xd947478bd110c6)) (q (w 0x26439c8b850242 0x1bc1ed86650a12 0x220c447887b110e 0x174c274847f1112) (w 0xfc42978ad10152 0xd965e181810c46 0x1184259822b17c9 0x23c446a87f1124e))) (q (q (w 0x351c3fd89db076a 0x118636d8ae716fa 0x3fa4533816b0159 0x10c46bd85f10226) (w 0x2b9c2308a010942 0x2b2c29785d30db6 0x118656582571f96 0x26444d89cd10c9)) (q (w 0x13a42e6825708c2 0x2b2c7e78cb70c46 0x102c20283ef0722 0x6041b28509081a) (w 0xfc42978ad10a1a 0x1392206cbc300de 0x18cc2df446188d6 0x2c8c2308153075e)))) (q (q (q (w 0x101420682a915be 0x2f0c1b285090722 0xfc42978ad10302 0xd9627486b28303) (w 0x1724414857b1f31 0x32fa206c40b080a 0x35d425b84b31916 0x230c45387e91b12)) (q (w 0x276c37c8895105e 0x1742272c6db0d06 0xebc3198347045a 0x2c8c230815319fe) (w 0x139443582a915be 0x1014205840d10a6 0xd9465b850907de 0x60446788810aa2))) (q (q (w 0x13a41f8852f15a2 0x3da44e741818152 0x3d4c6c28e4b195a 0x17b42978ba30292) (w 0x11b423b8ad108e6 0x9d46ee88290a12 0x168c2c343658152 0x115c56884430a46)) (q (w 0x33414288290a12 0x263c6bd85191ec2 0x1eb45008a850e8a 0x11fc57686db0d06) (w 0x1bc44185d309d2 0xf6c286818106ca 0x2a444786611112 0x392a1d7c0a9111a))))) (q (q (q (q (w 0xcba1f8cbad0546 0x23fc1ba814d159e 0x3d4c47183f104f6 0x26bc4a484d087e3) (w 0x26436d87ad1402 0x102c2e6825700de 0x10c46c28509080a 0xfc42978ad1171a)) (q (w 0x6041b284e9075e 0x1c6c7b043af8a1a 0xf6c28486630052 0x1036444888f00de) (w 0x10a40768b7f0f9d 0x2b9c5be8cfd0942 0x264221c7ad131e 0x1396506897288c3))) (q (q (w 0x36ec3fb83db083a 0x118433188f110f2 0xa4274806f0132 0x31842978ad10a12) (w 0x60428683af06ca 0x11845448e0088c3 0x31842978ad1081a 0x14340548365075e)) (q (w 0x37441bc43658302 0xebe7a983f104ea 0xfc613a88290a11 0x95c1428c8f1399) (w 0x1424202840b0b9a 0xfc44298f7910d6 0xebc29788c715a2 0x233c46288cd0cc2)))) (q (q (q (w 0x60405483651102 0x198c7f743af8a1a 0x31842978ad10a12 0x6041b288cf075e) (w 0x143a0c0c50d09d2 0x70c2b043658936 0x5e41a343af8752 0x1ddc7bf8963025e)) (q (w 0xf261e48010825f 0x1f821f8c0f31d1d 0x95c687440d92e6 0x102c1ff89ee88c3) (w 0x26c7e285ce8aa3 0x9440da81771966 0x14043d18271049e 0x17b415182ad0b7f))) (q (q (w 0x374c23684771d3a 0x84c7d385510a12 0xb8a359cfc30302 0x26a44ca8b510e1a) (w 0x1f7c6428d748e1b 0x2972386c4630e1a 0x1c3444d88651486 0xa24386c9a9132a)) (q (w 0x142423684770bda 0x1acc274806f1fc6 0x6047d38d851f9e 0x3f142c88aa88d67) (w 0x2afc0a681650696 0x11dc56885ed0546 0x1acc7f1850908da 0x3e9c7e78fc30a1a)))))) (q (q (q (q (q (w 0xe4c28446b38302 0x11dc74e47778722 0x3f3c7f1494988da 0x3e9c4a485090eee) (w 0x1ddc3598a5d8302 0x95c73f46b39f86 0xffc20588290b3a 0x17341818c38970b)) (q (w 0xd7c49385a10ee6 0x108c212842706b6 0x2df4797870113b6 0x21ec32f86db15ce) (w 0x220c43e888f10c6 0x396a3b9cacb1042 0xab46e88e131a32 0x2b4462485ed15aa))) (q (q (w 0x31cc236847908ee 0x1ddc10985510a12 0x312456a8e4088f3 0x2e1a5e1c46d08ee) (w 0x20a412b865f0d9a 0x102c1ff859d03e6 0x2f465658bc30a12 0x358c2ce8bcf08cd)) (q (w 0x123c547840b1892 0x2f4448e8c7311f2 0x3f3c286847900de 0x1acc31187730eee) (w 0x174c05481810b06 0x31cc067447989d2 0x3e9c7e786b30a12 0x33e23c87770302)))) (q (q (q (w 0x9d43df8a6900dd 0x16740f988290052 0x198c067840b07fe 0x2a4447888710c6) (w 0x11e40c08fa70a1a 0xa0478e8e128053 0x20a42cb8a8f1d76 0x3132067c40b07fe)) (q (w 0x31243384773958a 0x1424236847715a2 0xa0460740cf819e 0x123c094840b1892) (w 0x1dcc0678c7311f2 0x11e401480cf8eee 0xa60c086b30a1a 0x2642e6842313fd))) (q (q (w 0x34b41f5806f0586 0xe5c1d680330012 0x17b417582ed093e 0x142423684770c7a) (w 0x54c68585af1fce 0x2a47e784e90eea 0x165c2bd8e1288f3 0x102c7f385c91712)) (q (w 0x247463988f9091e 0x3e9c7e786b308f2 0x2b2c01487770302 0x165c71e8e0c88f3) (w 0xffc20588291fce 0x252428486718aa2 0x6043598fa70052 0x27cc037447988f2))))) (q (q (q (q (w 0xc8444786631e56 0x1ddc1548eac8eef 0xa423c83211f12 0x16fa014c0a90d66) (w 0x21843f444798426 0xab423c88530132 0x11dc2f682890546 0x23147f1850908da)) (q (w 0xc1c7d38fcf10d6 0x2a44408181112a 0x16fe01488cd10d6 0x1fa404c82fb10c1) (w 0x11e4140885306ea 0xa2415182ad0f46 0x142423684770bda 0x21ac4628fe30ee6))) (q (q (w 0x14342df8fa71f9e 0xa405488810302 0x148c2b18cc088f3 0x2e142cb85c90d8e) (w 0x6ac1ff840b080a 0x16fe440855110a6 0x16fc2848c731785 0x23140c08fa7118e)) (q (w 0xa443580a91102 0x143423c80cf08f2 0x2a401488810302 0x3e9c3388a5c819f) (w 0x220406789490a12 0xa601481810152 0x2dea067c7071111 0x1b520c0c6070796)))) (q (q (w 0x6042838a3318e6 0x268c7dd8607019e 0x2204442802909d2 0x1cf458540cf8152) (w 0x22244408801129e 0x606054888d0cce 0x6044fd89590f7d 0xf6c274888d0cce)) (q (w 0x33c05488811112 0x60601480cf0dda 0x1bfc4c48e9f0a39 0x199c577825706e2) (w 0x3cb911a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049480241166),(3,1338782651207984607975840436797446),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,58492806812863093263613221748521181198),(20,1135040711592984791),(30,82209907325445914880999431),(31,76473598089725879434739868),(32,117660630597718),(34,534854177714488233604045676689),(35,70125667467947571359645830),(39,37782621509041917975085085),(53,981896331747737756),(54,9335169514413695025309),(55,1425454),(65,117660227911766),(66,100613904400431),(70,139103993200816),(73,122406174435908355400884239),(80,11678122127),(81,134156727574675),(83,2547840),(84,1094496220117393467),(85,1139540463399346376),(86,6641548528797816602764),(87,824254950418858126),(89,391843957598208047),(90,117659959033903),(91,8117508750867732578449),(92,53198934889708114599313542),(94,15637487750),(95,139102986313901),(97,106114617417873),(101,9187582049927437025461),(103,73450877613230597279842490),(104,990879889489027212),(112,16980541613),(113,8458220421365819853772541380501530),(141,576524531696156722),(142,37782879880570133010530333),(148,121510599196848),(149,1000292126065686686834744426530),(150,282277532887434866873424109578),(151,1094477525533565062),(152,963870381587308601),(154,3383643),(159,119859250954395),(160,3383607),(164,106115020251311),(165,470969739345987537323130502859129507495954),(167,34759975017706603029930001),(169,136903694672041),(177,95666102001689),(182,797233352117813392),(187,91819019944070),(188,94018043199622),(189,98416089710726),(190,124804368777350),(192,8966171583646313144506),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(207,194621209362531),(210,576519582752784426),(214,1292559484488859662),(215,10847144907794660253702),(216,8486331036855090684078),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(230,1035927981128999046),(234,139104932823221),(247,5838921751),(250,10552501459652729757722),(253,15385679000908801212475),(255,2170465435547780508135207559380998),(256,163425616307353245215308726278),(257,63144699078106218711876478354193866778),(268,837765199746654346),(269,1053937981860438154),(270,1053944578930204810),(273,1139512972722692265),(275,25942769225122153660684405521167855167062856146970),(293,842270998732857511),(294,100067437764751),(301,2434136767347830231678982132613144),(304,11806492703664235683857),(316,139104462839981),(327,129754788659369),(328,139104060121269),(331,76171477274750966398550184),(332,11289920813158069854226),(333,282270278373146871828672757766),(338,1139544312226996437),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(350,963869288183242838),(352,562998336295469085),(353,129206173704365),(362,14362787863),(384,9003105606937009897652),(389,157236270161967),(392,1441220608355999797),(396,13355929156955450859567),(405,136352328261814),(407,136351858475181),(412,8929061902373466005673),(413,7017998479299053705291418459914246),(414,828762948562706598),(417,70729244699812027976867904),(433,2515266397298923014271456770277404),(434,8966086009753754329254),(437,70374851739677),(446,8966171588038318850139),(451,14794739153262386675778),(460,157236001628185),(463,139103993290957),(465,12027736550504451858438),(471,1040455773166362759),(473,4362567728),(477,136905037242544),(480,128108541304966),(481,7416487435123968778406),(484,8412557569709195894923),(485,5132063719015166497072212383055928),(487,1103484724587069579),(490,10589525541744317792315),(494,2029358046731238055950),(497,1139547607473168538),(500,9597616150),(504,157233854144537),(506,238050374803503),(509,1139539913844588713),(512,129207784546474),(518,1288131751902109710),(519,76472675432724834878128272),(537,100065692762251),(538,19109680895795185690677187267669344262),(539,19194404878),(541,16980541675),(542,133605830058035),(544,9187442420744721891414),(545,579420923461601059535227052046),(546,12470512453668838203410),(549,1099011914909573335),(554,133055739748507),(557,157235599204378),(558,1121512869407883437),(560,102816082640945),(561,136351656190009),(563,1026919682631098536),(564,139100033491101),(565,119861331779735),(576,76473745663674071199154376),(577,576511335945920571),(584,9298280537012527562924),(585,14362288217),(605,125358554357905),(607,1288079524898250777),(611,1139544311555596466),(614,111829881506892948152139803),(615,8966158069546815512711),(620,139104060399819),(626,184171888844814),(637,2515266406971510306941989988876316),(639,139103993299117),(640,1117021915640619181),(642,188572351553558),(647,1094477526070509718),(652,193522167414857),(659,9187528005080359206998),(660,139103053611165),(661,16242262243),(663,15705358563),(664,16242229475),(665,1139481082589806648),(668,127008962429102),(675,183624683593798),(680,1058467422225785007),(690,2454431560583041301546289728946210),(691,1040432681274704047),(692,1621353597059530792),(693,1621361843598065704),(703,9187577560622870315190),(704,106115154428032),(710,13356582244878560092234),(713,114362699612329),(723,136903426154641),(724,37480722140563735033741346),(728,15839133777),(730,1058458625931321514),(734,139102986543277),(750,139104060473520),(763,66498041350774506225090708),(764,1139547611231772845),(768,1135043460169924701),(769,13724936101522781667380),(770,8590655505),(776,576511335945879578),(779,12987642871351694459008),(781,1117027414004564148),(782,1117027414004367540),(783,9298262511619103187123),(784,1135043461982617780),(787,100617059377291),(795,1121526064151470256),(802,1089973926376145066),(806,1040455771153162409),(809,623987673119892091971343695919),(814,9335151509363786055837),(815,3539072),(822,14351864145614343323654),(823,13651153631026661179442),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1896072624640409638),(830,216198623187353614),(831,3514655),(832,3547451),(833,3383424),(834,3350793),(835,3350797),(837,3481873),(840,3449113),(841,3514649),(842,3547417),(843,211692274780913678),(844,188022327369750),(845,1139536064815890613),(846,3514653),(847,3383583),(851,8590147598),(852,3547423),(853,14499591230488700059682),(854,14647165183078376472610),(855,1121502422436774057),(856,14499591248083033849922),(858,102816082608267),(859,8633913992795529773222),(861,70374583033881),(862,1612380482799722566),(864,125902202085433),(865,38688024574640084908064806),(868,396364600662237198),(870,3547439),(873,564558995411049376183882211500),(876,7627107077052457967525339045756980),(877,3408000),(878,19940752678828459972228400124432670767),(879,16624574910307145563291670),(881,824254950418817166),(882,3547447),(883,127007083331729),(884,139104933011691),(885,806214706070511642),(886,16980582593),(887,1059731987519132603201716969498),(888,1693419988129865753),(889,106115221545129),(890,5111781311830288920194593298546779),(891,80273610948675),(896,3547457),(897,3187015),(898,2028448957264014187361744988487686),(900,76170960756886063776391339),(901,14942313105852063088706),(902,614087779804545907339079073839),(903,15052993570294320398402),(904,1035908187906162790),(905,11806461178466844139537),(906,9335119983616638746824),(907,576509136183934990),(908,1012735900393173226457181380626),(909,2744448),(910,3514703),(912,3187027),(914,1139547610560274605),(916,128106058088617),(917,76171514204268464082493656),(918,1121515068766748853),(920,1058448728716075162),(922,869295894964707473),(923,576493741612023834),(924,481935743770640398),(925,11807033199945849511984),(926,3514715),(928,1139547610493149365),(929,702641815480746012),(933,828762948562706567),(934,1116972981198831736),(936,1053922586415644778),(939,14832107600),(940,1062978719844090060),(941,2941056),(942,86747548829283254440157198),(947,2973999),(949,252231818252861462),(954,1121529912375042229),(956,1090000867430719627),(957,8389353552),(958,3383667),(959,287236849347309189185243791398),(960,287236849716500806075570118703),(964,10588949062300115591190),(965,1139538263033782445),(968,129206576324753),(970,8590114833),(971,76171477274750968546296008),(973,127007083323537),(974,9003105606939157643476),(976,129205167079597),(977,1026919683100868776),(978,576508586428514329),(979,1094503914618151085),(980,70374851567638),(981,576491542320398361),(982,3473536),(983,1121523865060974759),(984,1558304301049856059),(988,76473524266712541240500381),(989,4722911482202406191160),(1005,80273610948632),(1006,1135044011537137865),(1021,576519582350270546),(1022,846853145309220565352855535686),(1030,106115153993775),(1031,10552573555736386437222),(1036,121510666248348),(1037,136905037242576),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1044,14832738480),(1046,963869287847886934),(1048,981864992377716826),(1050,1121531013027602608),(1051,1053937981860438171),(1053,2629760),(1055,481935743770664974),(1057,6899915550115562381485),(1059,1135006073687965820),(1061,9187518948946930573371),(1066,10552672637127211581454),(1068,157236001693710),(1069,297140974714950986839901093940),(1071,8120926288),(1072,252231819058159630),(1087,117660227149882),(1137,133606166798551),(1148,125359158403281),(1149,1612398074985767010),(1150,68915671624575129729958038),(1151,12953428128),(1152,2941231),(1153,136354877718617),(1154,70373106745392),(1155,157236270161942),(1156,10552654622728702066710),(1157,8117409660680814149780),(1158,4722659247634971279374),(1159,157242713587726),(1160,3449209),(1161,8707800018039761018936),(1162,38690090862208707044245552),(1163,1094503917638443206),(1164,3383599),(1165,23018520590),(1167,544999332492476472),(1168,2892063),(1169,23689609230),(1170,38690090808156164995727385),(1171,4237315833064303522959802078134545244209348674),(1172,576527280542253112),(1173,2891904),(1174,8590655568),(1175,3481959),(1176,4722884455657577693222),(1177,824256599686439062),(1178,100617260703894),(1179,576527280542384184),(1180,1441220604597854256),(1181,68915671633582329186009230),(1182,1026940026280878283),(1183,1053908840372248633),(1184,238050374803470),(1185,70374851567630),(1186,11142297321521979711530),(1187,1139547609419407541),(1188,1094496219781619895),(1189,9335147005213866090698),(1190,133603213631658),(1191,3506304),(1192,2351232),(1193,130304678666394),(1194,14942313105852398665794),(1195,101167352135703),(1196,12953297041),(1197,108205613165563492789141574),(1198,157236270161934),(1199,11142315338119512449038),(1200,70376865062992),(1201,1094477525801844870),(1202,11437526296992653131814),(1203,1135043461982617785),(1204,1044961570743255174),(1205,129757942767789),(1206,129204361732235),(1207,20334198798),(1208,166588562423822),(1209,157233853964302),(1210,129755862392977),(1211,1135043456009175133),(1212,4611978784842518511658),(1213,139103993397456),(1214,1044962122311065775),(1215,1139547611231568050),(1216,139103993348298),(1217,13023977845518509113436),(1218,136905573990601),(1219,963850593868234838),(1220,3514721),(1221,2892097),(1222,176480206946384),(1223,3481935),(1224,106115154387104),(1225,2744623),(1226,3449143),(1227,157788509274192),(1228,9187518948946930573372),(1229,2892123),(1230,576510784042360857),(1231,3416379),(1232,1292566082363932698),(1234,1134987379708313724),(1235,2028448957264014187371642338213922),(1236,3440768),(1237,1040432131049119914),(1238,96768164479022),(1239,3481903),(1240,2629943),(1241,3288653839),(1242,1544765462205054998),(1243,1292563883072208918),(1244,16980418780),(1245,3449175),(1246,2810143),(1247,47833453641753),(1248,3383639),(1249,3088727),(1250,391843957598208026),(1251,1292563332980850710),(1252,1400667868462891030),(1253,4722830383870988599310),(1254,4722830383871055749134),(1255,106114617548960),(1256,9150548936445525671993),(1257,1040432131183337622),(1258,1139536064883155144),(1259,1116992769119412278),(1260,43985431379982),(1261,3416445),(1262,1135044007644438673),(1263,14315123807345938333762),(1264,8120926233),(1265,2072805),(1266,1139547611231617208),(1267,869297544769192109),(1268,16309330098),(1269,12550815883),(1270,8670811988390934077609),(1271,1062978718233223343),(1272,1891641597679894616),(1273,12953518255),(1274,1139547611231699122),(1275,1094504467595583658),(1276,3383631),(1277,70374918799377),(1278,19193348113),(1280,3416411),(1281,1094503917571162290),(1282,1135044010932404326),(1283,1121524414682021974),(1284,1135013220848730158),(1285,1139547611231748312),(1286,2744607),(1287,16644571265),(1288,127006881947814),(1289,127006881996969),(1290,136351656714294),(1291,1044962120432017583),(1292,1040432130981970062),(1293,1134992872366907451),(1294,8929061886975671803965),(1295,1135044011537080521),(1296,9298212941231439749181),(1297,783706608773414958),(1298,136354877939814),(1299,16309330130),(1300,1117022465396441256),(1301,8590114830),(1302,102816619602090),(1303,16711983288),(1304,14564270256),(1305,1139536064882999453),(1306,960671696029278924051612762146),(1307,576496490189807633),(1308,3449203),(1309,7084382987553988771984),(1310,1035929631336022183),(1311,4612208486566060326968),(1312,12550750259),(1313,1116998272918487097),(1314,102816753819802),(1315,64684099083895969310842941),(1316,2028404386284037923462673126735878),(1317,2028404384168011861222355525255174),(1318,1139540463399428272),(1319,113643749955256794804297784),(1320,101167352135815),(1321,3416435),(1322,963817603619823671),(1323,4421921859016952578199283781034031),(1324,788222853254332551),(1325,8633913992245169733770),(1327,102815948292142),(1328,1121523315976626345),(1329,9150639005139001606187),(1330,129207784136843),(1331,1026919683100909713),(1333,129207784038539),(1334,222849156487367541195838472207),(1335,139103993348266),(1336,16980344949),(1337,139104597401820),(1338,963836846482595895),(1339,13651108582383788974135),(1340,139102986346675),(1341,16979501149),(1342,3481963),(1343,96218677321870),(1344,9187573052623585460403),(1345,1139547061072363626),(1346,3416427),(1347,136351924846650),(1348,12953510057),(1349,16980344941),(1350,8006792252681929171110),(1352,129757875929289),(1353,1044962122311188519),(1354,1121529913046393045),(1355,15570960433),(1356,136348032532570),(1357,129207784661197),(1358,1121530462130938039),(1359,139104932823253),(1360,16617195810013112862227187352484405254),(1361,3449191),(1362,1139539913643598028),(1363,886434588447027815095504207910),(1364,9150648036531136757960),(1365,134704738697353),(1366,1139540460647669941),(1367,1026940026280837319),(1368,136352328261805),(1369,127557308981417),(1370,864788995325296698),(1371,864792845495992497),(1372,1914089222441615402),(1373,73450729886136376067539078),(1374,5132019140479514595132232758034582),(1375,1116998822675251360),(1376,136905573728361),(1377,1094477526070542490),(1379,1139547611231781084),(1380,8486466091509342396455),(1381,16913006721),(1382,119311374540951),(1383,133603213631642),(1384,133605831188693),(1385,1121530462063894697),(1386,136905573990569),(1387,11677990934),(1388,8486371569801828384942),(1389,576510785988304918),(1390,157236001456153),(1391,1094498968359362743),(1392,414381198463688726),(1393,157239760052279),(1394,563016481593032760),(1395,8590688344),(1396,19193315345),(1397,1121523315976626377),(1398,68725584314442),(1399,139103993143472),(1400,127007620407462),(1401,1099011915513651410),(1402,20871036942),(1403,391843957598208014),(1404,193519952724033),(1405,869297544769151130),(1406,139104530170037),(1407,136904701509808),(1408,4722762847470978908182),(1409,2028466291749516060052333485178886),(1410,157236001447953),(1411,11812020305),(1412,113650833896797565388070937),(1413,190222692999197),(1414,1121523862846480534),(1415,1044954424790089901),(1416,134702725243050),(1417,576509136183967766),(1418,70374649970705),(1419,157234122432534),(1420,1558314196654440474),(1421,70374851797017),(1422,8590319642),(1423,35063091961364546388115530),(1424,576524531696156754),(1425,1099011914909311159),(1426,8412557569709867106472),(1427,8966176068551893532811),(1428,129757875806377),(1429,3514711),(1430,576529479565672540),(1431,576529479565672539),(1432,76473708711639128087331016),(1433,626471110792954175489398464668),(1434,1121523315976634537),(1435,1121523315305275561),(1436,1135026965348057115),(1437,34458333921665899053891631),(1438,76473524077542662844252320),(1439,995398333932773533),(1440,14563672144),(1441,576493191252230170),(1442,8590147606),(1443,127008761110697),(1444,23623311433),(1445,576509136654090262),(1446,69520318997290987234385962),(1447,193522637144081),(1448,576491542320398358),(1449,576517383058546710),(1450,69521204589670402100478086),(1451,70377133506589),(1452,1121530462466654392),(1453,9335169523212674171080),(1454,70374918406161),(1455,12953518249),(1456,1121523865061089449),(1457,136903157686417),(1458,8486331036855090659496),(1459,842269349196734606),(1460,133605831123122),(1461,157236001693722),(1462,576527279736946744),(1463,576519582350270493),(1464,824256049930616982),(1465,599233708074473546525510582444),(1466,1121529913046130869),(1467,8966176093294126874824),(1468,1044962122311319752),(1469,136905574113496),(1470,8590688336),(1471,6774859662701926609905151707406350),(1472,819754099772031030),(1473,12618090910408166268950),(1475,166029477404714),(1476,1121529911972389045),(1477,1558296054712582203),(1478,9298276039463033012434),(1479,6715006686787539238926),(1480,129206375022737),(1481,891425031574011810672575840326),(1482,139104933011692),(1483,8389353560),(1484,1135035764528775372),(1485,1292583126337929242),(1486,1094477524124123270),(1487,123623216985055448723996682),(1488,123617277192009961460531234),(1489,1121529913381945557),(1490,2028456387322249135360833805762570),(1491,544986136809275417),(1492,70373106712624),(1493,1058470171877130378),(1494,1053945129088696492),(1495,70374113493006),(1496,12507189738243388162054),(1497,810743601982406702),(1498,8458366497383761163934009743867930),(1499,3984978658962427789329),(1500,5030639290387257434695406313685142),(1501,43985431379985),(1502,4722911482202137485337),(1503,15201252160191874465883),(1504,75264635322574957228515506),(1505,616567589962094740832135897270),(1506,12953452601),(1507,842269347720355974),(1508,11437373169657520111641),(1509,12550594707),(1510,1139547610694746281),(1513,70372435378201),(1514,133049028067420),(1515,70373106745400),(1516,15839338695),(1517,188567989174286),(1518,10134487066),(1519,792729753094414482),(1520,1026923531458674856),(1521,1139539913509388492),(1523,100617059385513),(1524,8590147601),(1525,259998239548003133278107533346),(1526,10589367913558135283737),(1527,1121523315976618184),(1528,129208186962093),(1529,139104530301109),(1530,940909693458729988909940834361),(1531,68723839295536),(1532,1558314196654506013),(1533,16980541533),(1534,1062978719844114637),(1535,157233853972505),(1536,1044962120432017577),(1537,183628039012422),(1538,16980345037),(1539,901329760961706433388141428779),(1540,842273746773524627),(1541,1089970077414260850),(1542,977398780910960784),(1544,968376736504135827),(1545,1585337445967921181),(1546,2028448958775171461880031456911366),(1547,1139547609419415733),(1548,127557309046929),(1549,139102919172251),(1550,2974031),(1551,122105197364106410166902818),(1552,13872933394676588429367),(1553,127008761258182),(1554,127008761372873),(1555,15089733908562725429258),(1556,139103993274569),(1557,828762946549137542),(1558,9187451429043555442842),(1559,1049465169229701263),(1560,12953321617),(1561,15839338672),(1562,11806492736650255753272),(1563,1139547060603052205),(1565,139104932954293),(1566,129205166907531),(1567,1094503917571096749),(1568,1558295504352788539),(1569,1139544311555875029),(1570,9335043363591919697976),(1571,1540287703315832914),(1572,1121529911972421813),(1573,4722929499349694554172),(1574,129205167038618),(1575,66498742309026112384155788),(1576,1292601818639646749),(1577,1103452285570842680),(1578,1094477526137757862),(1579,1089988771796639923),(1580,8412544060560386654376),(1581,136904768422005),(1582,16980467932),(1583,136902151168176),(1585,8560329705972183711912),(1586,8929061901822569136274),(1587,864770297587687439),(1588,102816619602074),(1589,1121523865061171369),(1590,1135041812513890484),(1591,10402922518),(1592,139103590629532),(1593,1121521666105204940),(1594,1121529361075724457),(1595,12765561280206010277917),(1596,1044962122311344342),(1597,116009685147786),(1598,981890280272298048),(1599,102816082509963),(1600,126450683027543),(1601,1135026962529230864),(1603,70376865103897),(1604,15089733922307694616582),(1605,14020966716625669070901),(1606,117269494144196338226946082),(1608,11806492703664504217625),(1609,122105197422654854925770786),(1610,133605831155925),(1611,120409073991837),(1612,1040428282691068039),(1613,968374537145409671),(1614,96218677125262),(1615,129205167055002),(1616,8597223194671170576526),(1617,96218878656654),(1618,981904030141407378),(1619,96218408689806),(1620,1044962122311000233),(1621,11812053073),(1622,106114483200145),(1623,1504258906229432337),(1626,129207784284330),(1627,1121529913046163637),(1628,1040428282691272873),(1629,76171477247701880575164530),(1630,157236269916174),(1632,1896072624640639014),(1633,1630433364417462314),(1634,9039733359066577502255),(1635,136904701567127),(1636,134703127896240),(1637,114912589840528),(1638,842269347921715334),(1639,8966135548799832473746),(1640,1094498968963571890),(1641,16616688737389691836617105506075492358),(1642,1040432681274695830),(1644,127555161399467),(1645,8523413684433464967302),(1646,8389353489),(1647,539779337260333621221463228444),(1648,1117012566838542363),(1649,1139544860774793372),(1650,15369437304),(1651,4722830383871055749162),(1652,11437499272096421175334),(1653,29922832695026112912244742),(1654,12953518253),(1655,127008760782983),(1656,136904701657254),(1657,7342831510231565632045059540516911),(1658,9335174031210079281335),(1659,136905037054153),(1660,70372435369998),(1661,1504258906229702670),(1662,8590319638),(1663,981883686357368922),(1664,38688024556629534756249614),(1665,1121530463204548777),(1666,129207784399021),(1667,8117346601489736564875),(1668,8412584591307564245134),(1669,837768498281513018),(1670,8412526042313250930856),(1671,102816149790890),(1672,102816149790893),(1673,1139547061408858292),(1674,864790096045736000),(1675,58035339234529919429312576),(1676,788225053955416210),(1677,9298276039463032791218),(1678,1135035764528513196),(1679,981890279064297536),(1680,1040455773099180166),(1681,1035945574924869696),(1682,1094503917638443174),(1683,101716571013289),(1684,127008760971335),(1685,995413179554291858),(1686,6862977020473640075402),(1687,175926223011896),(1688,1139539913509134509),(1689,102816082665626),(1690,102816753819818),(1691,136349911556124),(1692,136354072313945),(1693,981886983817895994),(1694,8966144543353965183130),(1695,139103993397424),(1696,58829979230222),(1697,1504261105521393734),(1698,1504261105521393678),(1699,1053962168162811971),(1700,66498447125093785481150608),(1701,8929066406522781909138),(1702,9335110965419515945117),(1703,138553096110173),(1704,1360178899841269774),(1705,238050374557710),(1706,8670987648018593210506),(1707,15504023766),(1708,1121502421899878560),(1709,1040455770549117063),(1710,792729753027223687),(1711,96768768532615),(1712,9187518995133667606672),(1714,576519582283071502),(1715,129207784300717),(1716,14295900304),(1717,1693423836756484184),(1718,130303873360038),(1719,963873136339771526),(1720,1053944579802652841),(1721,70729060363004822636822699),(1723,977399328988913830),(1724,9187577554575019221164),(1725,1558304301117038618),(1726,129757942718631),(1727,6899911046516069245103),(1728,1121523315976298665),(1729,128105386942614),(1730,16913465473),(1731,1121502422369714342),(1732,35737819283481),(1733,1121523315305357495),(1734,16644751449),(1735,869295345141883040),(1736,134704335896755),(1737,15385679000908801253435),(1738,1135035757280059467),(1739,1103483076057931942),(1740,136904701575352),(1741,128649974718551),(1742,133048558100567),(1743,106115221545133),(1744,96768768655499),(1745,8929061902373466046630),(1746,128104850071694),(1747,1135044010999939241),(1748,127557711626329),(1749,16711983318),(1750,8120893520),(1751,9298276039463032750258),(1752,76473229087275015120158865),(1753,13208386729564038815782),(1754,128106460790951),(1755,8966171564952132108460),(1756,106115154485424),(1757,138548129792081),(1758,70374851715098),(1759,8744810635517526139046),(1760,68915892985501815422681256),(1761,1116991675178483841),(1762,4929100957977402469016370397888576),(1763,1612345848116207654),(1764,96768768458791),(1765,96768767614991),(1766,4362567736),(1767,119860794843274),(1770,8670951598329846628490),(1771,15772459226),(1772,7121276478999942758446),(1773,599232499111769452597506064552),(1774,1876144),(1775,1135033558256771143),(1776,74962108706231131907154087),(1777,101167351849095),(1778,792729752087707787),(1779,8707921672960638042284),(1780,9335174016363987919017),(1781,564555066033151200969620537478),(1782,1116991675178483832),(1783,9298249001915302977622),(1784,1630361895557619754),(1785,1135012665455501376),(1786,129205167063215),(1787,981870491076845706),(1788,1058442681200779430),(1789,121506840666256),(1790,136902151168173),(1791,9335174024610325127337),(1792,75264118642582117221253288),(1793,1053945129424298158),(1794,76171477315281164759933111),(1795,16980345005),(1796,837748701635239952),(1797,130304678707373),(1798,73450729886136926427553966),(1799,76171477310752275358351477),(1800,68915892971991566296105094),(1801,124806650757288),(1802,12550815787),(1803,8412557571359201657000),(1804,1026919682631073959),(1805,123615100178949695544115210),(1806,842274297670353043),(1807,1094477526137757831),(1808,68915671629080378624761991),(1809,981903480117051542),(1810,139104597385393),(1811,8634121186418619629703),(1812,136903225057464),(1813,824254950485901447),(1814,1058470169125691562),(1815,968375087236792467),(1816,1040432681274720431),(1817,119307146248326),(1818,1058470166910853254),(1819,76171514217785310546690228),(1820,9298280542513306992820),(1821,11437499272096421175318),(1822,1121521114201645228),(1823,70373710807054),(1825,98967590600728),(1826,1053941280395296874),(1827,70374851567633),(1828,119857237680263),(1829,76171477315282263801692328),(1830,869290946759827591),(1831,8412557571358463312011),(1832,119857236893723),(1833,1288149350664855566),(1834,1292596872448065586),(1835,9187519004478308466856),(1836,1139547611231748280),(1837,6899861494274374975636),(1838,4746653355894328173782950527434919),(1839,481935743770910742),(1840,837755298705260571),(1841,117660226895895),(1842,100953939833753197487767566),(1843,576519582350270481),(1844,810742502202146832),(1845,69520097465186833368743983),(1846,2951812344557387202574),(1847,2535548816574497813508442351271970),(1848,614061785242683180695452770346),(1849,23689814038),(1850,183623408468015),(1851,1103507265045233832),(1852,1396163716999208998),(1853,76473745560083579966652502),(1854,1139544311555645621),(1856,11806492703664571342873),(1857,119859250946183),(1858,777516413555760094553181634604),(1859,134703060787329),(1860,134702725259445),(1861,26391433494550),(1862,97309933486102),(1863,19193520150),(1864,1135043455203934299),(1865,1022435325195247754),(1866,16711983320),(1867,747786514375139103323181146126),(1868,66524816007216),(1869,183623408033806),(1870,1099011913835569335),(1871,136351924822074),(1872,1067480117562171565),(1873,792729753027199111),(1874,10134487087),(1875,14942425704639981224002),(1876,1441218405574606873),(1877,9335079442970366541992),(1878,842274297670418578),(1879,113648177592676399482470456),(1880,15053106169082238533698),(1881,1067478468093370536),(1882,6863017558368784269427),(1883,127008761127081),(1884,7626810005900735780738608136896568),(1886,102816284008587),(1887,282280555275775397087943393307),(1888,963817603619807280),(1889,13208337187767973240879),(1890,13208337187768711438383),(1891,117658213883932),(1892,1058442681200550027),(1893,74962034757126900354998410),(1895,1914089222441812010),(1896,1040455773099180175),(1897,138548934844502),(1898,6604497364079528575018),(1899,614082944101267448821977718844),(1900,14351864159359312551942),(1901,97315168198715),(1902,136905574113464),(1903,1121529912375124149),(1904,10134487054),(1905,133050571571281),(1906,963869288183488598),(1907,1135035763588415581),(1908,1121529913381920857),(1909,8590688273),(1910,11437945196079495962662),(1911,96768768655375),(1912,117659959033870),(1913,70377133441053),(1914,14351864157160289263626),(1915,921139219441970303187357696050),(1916,4722659249834464329753),(1917,9003105606937009922230),(1918,9298212957725321977899),(1919,139104933011676),(1920,97315369525304),(1921,11437823592292419944470),(1922,139102986379445),(1923,1121529913448792245),(1924,626468692609097893824561479744),(1925,108816532174561988472799270),(1926,981890282352779328),(1927,963876435008339984),(1928,828762947891232815),(1929,2028404386283927211470834052063238),(1930,1026919682966642856),(1931,7302553929377092452838849038843942),(1932,1049464069583937707),(1933,108203104088588605979025455),(1934,136902151151776),(1935,157234122432526),(1936,1053948423999258730),(1937,1116998822541009025),(1938,1022423230366228648),(1939,576510785451433998),(1940,16643735641),(1941,106115154051119),(1942,68915671611059932532801622),(1944,963849490866233359),(1945,981887535050621074),(1946,1139547611298709688),(1947,16979959925),(1948,138555109113945),(1949,139102919393461),(1950,136347495620631),(1951,1139539913844727977),(1952,12953518236),(1953,1139536064748585133),(1954,136349106569308),(1955,1288077326143430681),(1956,9298095856989594681450),(1957,138552827412569),(1958,616567590478459443214514765992),(1959,1135035764461404329),(1960,12953518225),(1961,1135035764461543593),(1962,981886977240703003),(1963,981886983817609243),(1964,1288149350664855574),(1965,1040455771018895529),(1966,216198623455821838),(1967,896339318646545811890508259356),(1969,106115154485408),(1970,1914086472320417806),(1971,1288162541986045978),(1973,188030850195478),(1974,4722911475605000618009),(1975,183623811121199),(1976,69823878815973622005727400),(1977,842273747645841542),(1978,12953444512),(1979,1135024762164027481),(1981,2029353540382831616014),(1982,1058442681200779406),(1984,10552672619533012271118),(1985,1139544310817661106),(1986,564557181985426464443366473896),(1987,842273747377537158),(1988,1094492919300546707),(1989,435807790716392139002450395270),(1990,8966144562047609274546),(1991,1116998269093503040),(1992,842273745968119942),(1993,1089937637928083513),(1994,1094498968694833299),(1995,4722911482202137567257),(1997,96218677125259),(1998,981851245260578873),(1999,66498447215172375098327184),(2000,1094477526070419595),(2001,133605830647955),(2002,896341737088760120866901590058),(2004,1094498968694874259),(2005,1876176),(2006,8966158069546815512733),(2007,129758144315435),(2008,128649974439959),(2009,8412584591307564212392),(2010,129207784677581),(2011,76171514168239666928992430),(2012,104581381609640741120475162),(2014,1425423),(2015,981863892194385942),(2016,1558296054712647739),(2017,9150679556780054995130),(2019,2454453842597238586166346861051922),(2020,3948017612971301068825),(2022,157233853964305),(2024,1121529913381945525),(2025,116006866083914),(2026,136902151053472),(2027,601694174053664785226502627466),(2028,12765561280205943169039),(2029,9150639005139001679915),(2030,1094477526070435974),(2031,136354072633434),(2032,2312449740690701925361026809258002),(2034,981883686692724826),(2035,129207449002157),(2036,69521204589670402100715667),(2037,1117012562945998938),(2040,119852807675927)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x261223cc0991e4d 0x3f0a284ca3318e6 0x60601481810dd2 0x237c44c866906f9) (w 0x26dc747437d918a 0x231c0d58ff10a1b 0x200c41f889c8b7f 0x20545b788ee8ce3)) (q (w 0x280407c814a8d67 0x2d146de83b50962 0x52e42f8ae70db6 0x20a436ac2571d31) (w 0x8c02882008e0f 0x37c46bd835d0482 0x3241b6896516fe 0x263c53e8a0101da))) (q (q (w 0x3a645a887010dca 0x1fec32f87ad0db6 0x3e460a4201860e 0x32f428c851f01fa) (w 0x1bfc34f898902ba 0x98a120c1190df2 0x173c368842308f2 0x39140e785710d5a)) (q (w 0xdb41ae835901c2 0x1f3c533824106e2 0x20e446a811916ba 0x148c14482a30402) (w 0x11dc5688f8308e6 0x351c383850b08ae 0x3f1a100c30709d2 0x2b9c0908425084e)))) (q (q (q (w 0x20443fd814b10be 0x13a423f82011016 0x52e27486b30ba6 0x20a44b18f830a15) (w 0x327413b8c990422 0x2a40a583428403 0xa4274837d141e 0x3f943e3414b8302)) (q (w 0x1b6428f82b70852 0x1bfc3c689111312 0x12c41b8870b0dfa 0x244c12b8563096a) (w 0x101420588290b92 0x230c45384e907de 0xd0e6d089628483 0x1bfc4c48d390a39))) (q (q (w 0x24442b486d888f3 0x147c48f8749096a 0x1d943c784230c06 0x73c2b886790b9e) (w 0xd741ac80e119fe 0x11e41b8836d04ae 0x115c23b8f830546 0x225418382410a16)) (q (w 0x230c4178809119a 0x190c2e984e90296 0x151450781810052 0x1ef410088488297) (w 0x35044fd80810132 0x21ac1ed87ff09d2 0x604014814b10e6 0x2064598414b941e))))) (q (q (q (q (w 0x142c20284e906fa 0xa40a5852f1886 0x80659980288297 0x1f8c120c0f30a19) (w 0x31c440c8b5a86b3 0x11841b8435d8052 0x806100835c86fb 0x3ec4286414b8296)) (q (w 0x389a1aec8e50356 0x4bc0e183af0ade 0x26422187c68387 0x2ea412b825f0dce) (w 0x283c0e1806f08c6 0x173c2118b7c8887 0x30dc006857d04e2 0x283c2978e7d09d2))) (q (q (w 0x278c5198443025e 0x13a40c0814b0052 0x1fec21e870c88c3 0xd742df843d941e) (w 0x10f4439435d8a5e 0x1bc231835d10d6 0x13a4221852f08c2 0x52c0c089e31466)) (q (w 0x2964006435d8052 0x2742978b671cfa 0x110e4f1812f0386 0x1cec37c869f02bd) (w 0x1e8c0ef82550102 0xd1c12b81130546 0x283c1098d0f0696 0x39f42bb8dd488c3)))) (q (q (q (w 0x11e61d2852d122e 0x1cec37c8919170d 0x2bbc2ce825703e6 0xfac230806f0b56) (w 0x141c1ae8c3d1a9a 0x6044f18a33141e 0x10f21aec0290296 0x110c2c6806f184a)) (q (w 0x27ec3d687c114fa 0x10f6507889d07b6 0xd62221c5ab13dd 0x110c03781ab1486) (w 0x35341f584791136 0x2254432843d187a 0x13a44f18a3306ba 0xa40c0814b0a0e))) (q (q (w 0x11342f28f328297 0x218433387f486b3 0xd7221eca1506bb 0x1d1428f8a150132) (w 0x94c0378f6f13f2 0x157c21180b1072e 0x1e8c2b881e11832 0x142c7c182890546)) (q (w 0x13a40b383731052 0x3d0419782fb13c6 0x2afc13a8db686bb 0x3d04197835d06f2) (w 0xd7601481810296 0x310c28584051661 0xa44f1835d0a5e 0x10f43ab435d9032)))))) (q (q (q (q (q (w 0xa242e780810846 0x343459f857d1d46 0x30dc17d83791cfa 0x70c4f982750a5e) (w 0x278c1ae8a33025e 0x4be01481810296 0x70e55f88ff1b6d 0x2df2221c2811f65)) (q (w 0x15f42e78423087a 0x110c1ba82fb065a 0xd2c04c82890546 0x1bc0e1814d167e) (w 0xd7451984e9025e 0xa40c0814b13c6 0x70e4f18b5a825f 0xd766218fb50a15))) (q (q (w 0xa42100c201025d 0x80221ece7d0b22 0xa40a5812f0f72 0x338c2398bc2825f) (w 0xa409786070302 0x6062bd85c88297 0x52a100cd531005 0x52e014812f0dda)) (q (w 0x52c28389e30a11 0x4be014812f0c0e 0x52e10d8ab11c3d 0x2ee2221cfa1159d) (w 0x40c09e44618552 0x2ab42218b9d08c2 0x2524285840b099e 0x2b3c221813c88c3)))) (q (q (q (w 0xa4230852f1f52 0x52a230c12f1f86 0x3f744a684431936 0x4bc7e182a908c2) (w 0x118618b87e08297 0x2064599888516b5 0x11e6054814b0052 0xa427484610795)) (q (w 0x11e451980a9111a 0xa4054888510f6 0x6e455d43cb8296 0x85c7968e930a1e) (w 0xffc2a8859d155a 0xd74599850b0816 0x1e9c4a4847f18e2 0xcc21aec029025e))) (q (q (w 0x387c28781b9087a 0xd747ee894d020a 0x4bc014814b0796 0x155c261849e8297) (w 0x40c7d48c090a5e 0x338c40c8f3306b2 0x2cf21acc9490552 0x52c1ac8b3f1322)) (q (w 0x4bc7e182a90052 0x3d8c0828abc86b3 0xd7459f8fad1fba 0xd1c1ac87a70426) (w 0xa40a58fc30552 0xa4374814b825e 0x110c0be40cf819e 0x3a742268cf5099e))))) (q (q (q (q (w 0x11ac17a417d8c0e 0x14bc3d38e3d13ca 0x33d41548e9d02fa 0x102c5ca417d8c0e) (w 0x22140678a9d18e6 0x4bc0a5860702fa 0x5e2014c0a90052 0x2a617c8c9b0206)) (q (w 0x3b742b685b91c6d 0x34d417a40cf8776 0xbda097c8fd1c2e 0x52e09781b31a4e) (w 0xbc40bd802f04a9 0xbc715417d854e 0xd7607a87f286b3 0xf2e33186ed11e9))) (q (q (w 0x1ba21ec93b00dd 0x15ec635446184a2 0x11e6192872c88d7 0x1222240c9b90901) (w 0x39ac43144b5936a 0x377c04c86c8899f 0x146613d845c8a13 0x2b522a8c0950535)) (q (w 0x26f424645578c12 0x22e457b88708ad3 0x222441f88008aef 0xc40e6458d9102) (w 0x2d941668dda8b7f 0x180e1908d8b153a 0x7346d0809f04a5 0xc9c1928d0c8d67)))) (q (q (q (w 0x93c61782508db3 0x5744838e608dd3 0x38845e581088dff 0x28bc70b82f51b0e) (w 0x1c1e1908dfd18ea 0x349a386c1f31eb9 0x12dc387472d8b22 0xb4419447498966)) (q (w 0xc746cb863c8eaf 0x3484104852a8ee7 0x1dde1348c99049e 0x79432689ed0a55) (w 0x335417c8ab11c2e 0xa7c717478f8382 0x1094276851e8f4f 0x20fe07786768f73))) (q (q (w 0x107475880590ced 0x79419c48538a3e 0x6b60d681608673 0x365c76e48d5810e) (w 0x16dc63948e5863a 0xc8c0a985cb0922 0x42247ec1930af6 0x334a48ec009001e)) (q (w 0x31c02b802303a6 0x5840af8247048a 0x8e15f86a90d9a 0x2dea15fcf9311e5) (w 0x8d457f49498c26 0x196c47a49859036 0xdc4011836e9323 0x3140ae49a38e02))))))) (q (q (q (q (q (q (w 0x56a062c0ef021e 0xf4c7d7415b8226 0x16724dac41d048a 0x3c6f249b7880e) (w 0x27b61098a7e937b 0x22f2334c6691889 0x266c269435d86ba 0x27be07987f29337)) (q (w 0xf2e33383cb11e5 0x6cc179817d05ed 0x1364161417d8426 0x2e0c44a49fb8b66) (w 0x2966522833093ff 0x209a52ec0890f81 0x7042b04a69820a 0x2a3e21c861094ff))) (q (q (w 0x226c2e585251985 0x14ac10d8d8104e2 0x15ec0f9889f113a 0x34541358dda953b) (w 0x206c2e4857b0c66 0x257a556c6150b9a 0x3454135806f18ce 0x23e4619815304ae)) (q (w 0x226455684bb0156 0x195c30986150cb6 0x257e43d8a0f1596 0x2ac6198ab71c51) (w 0x2ade32b86151132 0x1f8c17f83090b51 0x1bc36e8cf305ff 0x3f9c10f826b113a)))) (q (q (q (w 0x15ec1ca8d1507de 0x206c2e48cf71136 0x188c4328ab70b9a 0x209444b88990c86) (w 0x185432d889f1122 0x283c56586570c26 0x32bc449430990f6 0x1b2c7d2871d0a22)) (q (w 0x15644af81fd1136 0xef443d852b113a 0x184c1e384bb0f82 0x54c68a826b00de) (w 0x30cc30a865b11f2 0x195c1848aad0156 0x2aee44c8acb141e 0x10c421c849f1125))) (q (q (w 0xf4c2af8b1f05de 0xb0c2918531112a 0x8b455d8a6f13f6 0xf1c71481531a2a) (w 0x2ac1de88f91866 0x227c44c8309155a 0x283c32b86150be6 0xbbe565865b09d2)) (q (w 0x1bc1e98c670839 0x345444e826b0586 0x1c74619815312be 0x12ec05588f90d9a) (w 0x2ab43b7876d0846 0x196c5ca889905de 0x2b2c32b86130c2a 0x1de41f542ef941e))))) (q (q (q (q (w 0x313469889fb0586 0x23e461981531a2a 0x2e5444c80ab080a 0xc2632b86150cb6) (w 0x206c0c085311e11 0x195c30a8b950612 0x1e1439e8d7a8613 0xd1c08982890bb6)) (q (w 0x345444a822d07c6 0x226c2bd89d50a4a 0x173440d85c919ee 0x17cc5ca889f1132) (w 0x196c27486570c2a 0x2b2c1778309113a 0xbb47114309941e 0xf8c1a3845509b6))) (q (q (w 0x38a40a98d15045a 0x2ac1de88f91866 0x2e5444c82ef0612 0x2b2c32b86150cb6) (w 0xbfc3c042ef941e 0x1bc44e887b0dba 0x8b41358fe70c8a 0xe5468a83ef043e)) (q (w 0x172467b889b0af6 0x219455b85cd1036 0x17cc30a861305de 0x2e5432b865b113e) (w 0x2b2c3218a0f0c46 0x224441288971132 0x26421e42ef8cd6 0x2644d642ff8102)))) (q (q (q (w 0x173a184c6c90102 0x27121e3c57b1a06 0x2c0a1f5c293022e 0x146c1ec83e10772) (w 0x1d1426984d10222 0x1a7c0138a010d22 0x1dac4df86a10d46 0x9e25580f315ba)) (q (w 0x9c08981271569 0x16ac44e8825112e 0x9e3358acb05de 0x17b443d83eb113d) (w 0x136c26b88030692 0x19ac01388950a06 0x9e565865909d2 0x11b47248df716a9))) (q (q (w 0xe54519834913d6 0x18e472f857910f6 0x1444639889516f6 0x150407980271126) (w 0xbbc2d5889d0b6e 0x21943f182c905f6 0x13a43358a0f063a 0x9e7438acb0cb2)) (q (w 0x9c31e8c731e69 0x16dc2a08a0f1d0e 0x348a013cacb05de 0x2a9a1dcc3970ab2) (w 0x1bc6df8d810342 0x34542d5889d141e 0xbbc56585b9004e 0x31fc54e43d98cd6)))))) (q (q (q (q (q (w 0xa0c1ec884d04a2 0x1cbc3e0892f14fa 0x44c04080890132 0xee44df86c90916) (w 0x15ec2d5889f0a56 0x2b2c2dc80271a2a 0x3d42558a0f05de 0x348a1dcc66b1126)) (q (w 0x78418483970abe 0x15ec1dc8e5903ca 0x2b2c2dc80271a2a 0x224c2558a0f05de) (w 0x272417243098cd6 0xee62af8289072e 0x226c3e08525176d 0x14ac2e7855b085a))) (q (q (w 0x7840798395113e 0x2194309860703ca 0x2d8431c863f07b6 0xc242888c73112a) (w 0x9c68a857b0fc6 0x16e42db85ab113a 0xbbc2a085a10cd6 0x2b72013ca0f1596)) (q (w 0x1b22177c0f50f12 0x37aa184c3970102 0x328a1ecc011001a 0x19121f0c26b19b2) (w 0xa4c3bf43eb9a6a 0x264c12443ef8356 0x10f62318a42880b 0x14aa231c2930969)))) (q (q (q (w 0x15ec5058b35179a 0x49c5cd895c896b 0x221c4e6886289a3 0x9c515451b9d2e) (w 0x3d6437f88808dbb 0x1de62d580aa8dff 0x1dfe2cb83fd0eb1 0xcf23c0c26b1a21)) (q (w 0x200e19187898366 0x21965bc83bd0ab1 0x94a443c08102bd 0x2cac246495f9a12) (w 0x26b6013894e9327 0x1bca4dfcb1d00dd 0x3e141ba46f3863e 0x27160ce8d9f0de6))) (q (q (w 0x18fa4e4cb050fad 0x93a4fdc2f7159a 0x20b22e3c5c70aa6 0x93c65c855317e2) (w 0x1eb2505c2131dca 0x13bc28e4a0f9572 0x2a762b885ce9487 0xdc2553cd3b0b19)) (q (w 0x99c6874aad94aa 0xc947834ab5840a 0xeae01983aa956f 0x18fa55cc4e31949) (w 0xdd23abc6390eae 0x29545d44abb864a 0xca43038b58957b 0x2b2e4d982e6958b))))) (q (q (q (q (w 0x2da406e84e308a1 0x2b3615183490be2 0x93a56ecabd10d1 0x152a2dfc2510b7e) (w 0xc1451b475b8eb6 0x9c56e4a378fce 0xace06f82b295ef 0x2c0e1f582311a25)) (q (w 0xb8a286c2d50a19 0x21a2053c1ab014e 0x84c1be450d8a1a 0x2fa258fc83b160b) (w 0x195a599cc9f0226 0x3a644344b359622 0x2cfe1098a6e967b 0x2db25aac2911a25))) (q (q (w 0xbec249892d160e 0x224c5acc27506ea 0x199c5ac4b3d967a 0x76e0ed8bea96b3) (w 0x175c3858c1f12c9 0x16845be8589084a 0x17cc32c865709d2 0x76c5b6862b0962)) (q (w 0x20ac45a82b71692 0x1e4c3a28545114a 0x1eb453e865f0dca 0x1a0c37c836d044a) (w 0x15741de83aa96b7 0x15c40db8a9d04a6 0xeac5ad882c8757 0x1be41be81f3040a)))) (q (q (q (w 0x22ec45e88690d06 0x2cf412b8083167e 0x2d644e888930cce 0x16842ee43ab8c46) (w 0x29f41be81f30b12 0x149434187ad0df2 0x224c4e883ab1172 0x199c59e825716b2)) (q (w 0x22ec45e88b70c46 0x172a1d5c083167e 0x16242d08c3b0a4e 0xdf2293c1f3040a) (w 0x20c434852714aa 0x29f434186f91126 0xdf637680270f5a 0x1be41be82571559))) (q (q (w 0x21a445c85250d06 0x1bb444980271176 0xefc23984c086fb 0x39ec416861516f6) (w 0x36042b687810ab2 0x2cfc1d588bf06fa 0x2dea1bec083117a 0xeae45f856d18f2)) (q (w 0x22fc31a87dd17dd 0xb341258490877f 0xefc6cc8c6d0332 0x156c1be80830756) (w 0x3b72125c8bf0ada 0x290417143ab9622 0x27441b886f90282 0x68412b82751126)))))))) (q (q (q (q (q (q (q (w 0x84c434855b0b9e 0x170c68743bf8106 0x21941df44738106 0x20c109859908e6) (w 0x224a1dfc6610c46 0x21a412b82751d32 0x149e0418d0f08e7 0x157631189d1126d)) (q (w 0x15744f982fb126d 0x8142398d1d0ac6 0x19846f783bf0a4e 0xdf446080830496) (w 0x34742b189368497 0x23043308213040a 0x2c471a43bf84ea 0x173c68e837b0a4f))) (q (q (w 0x9440c98e4d1a4e 0x24de13a85bf0dd2 0x21a449b8a75077d 0x158c2ae43bf8106) (w 0x84c1028d1d126f 0x29d646086610106 0x1ba40c98b1f1a39 0x19840418a750b7e)) (q (w 0x188c4e888931182 0x21a41df88930daa 0x3b021dfc24b06fa 0xb6478546d584ae) (w 0xc0c5d085db0eca 0x2ea4482892f1472 0x22ec29287ad1352 0xb6645c882b116a)))) (q (q (q (w 0x167c21183d3175d 0x9446d385cf0102 0x58258fc5bf0dd2 0x152c2ed89b305be) (w 0x158c354892f1472 0x149432f87ad1352 0x81445d8d1d05b2 0x224c36a8b1f0426)) (q (w 0x20c45e8869004e 0x92c45c837d1182 0xdd216cc3bf117e 0x22dc16fc2050db2) (w 0x149c2e74b3d84ea 0x9446d38e4d1ab2 0x9d459e85bf0dd2 0x20c1df88bf05b2))) (q (q (w 0x332a16cc24b06fa 0x19042cf80b1078a 0x369c6ac83270b9e 0x2cf42df86e904a2) (w 0x1c3a1dfc08304ea 0x16942d186790736 0x15242a58589034e 0x1eb42b1892f14fa)) (q (w 0x81445d8d1d0a4a 0x20c58f81f30426 0x21a4452882b116a 0x9c2fd85fd1172) (w 0x23042fa88bf077e 0xefc44986d50be6 0xb642f985f5117e 0x21a41be88c10496))))) (q (q (q (q (w 0x11cc45f41a7917a 0x34d45888edd1a1e 0x14ac10985311416 0x19120d3c083034e) (w 0x14ac2d58083166a 0x12ec1438aee8497 0x158c48a42878156 0xb662e685c904ae)) (q (w 0x185445f89d1050e 0x224c01388b7105a 0x195c32d84770be6 0x23e425a42878b56) (w 0x6542d5865b1a26 0x14ac298857112f6 0x8340d38287116e 0x92e29580830496))) (q (q (w 0xb341428dfb0691 0x2d541bb8d1306ea 0x92c376865b0cae 0x92e29580830b56) (w 0x206c45f86610169 0x230429881a710a2 0x1aa40fa40b58496 0x22fc6f785db0f0e)) (q (w 0x3b740898289050a 0xd2c1a38b1106ea 0x214445e859107d6 0x14ac2988523034e) (w 0x247a1bec0830496 0x188c3f38d8d061a 0x11ce08981f4877f 0xefe2118def077d)))) (q (q (q (w 0xc946bc80cb1b31 0xefc45f856d143e 0x21a40cc837d016a 0x20b205ac24b0a62) (w 0x191410685911652 0x20c2958531016a 0x32e09b84e6816b 0xdf676e8c6d1b31)) (q (w 0x21a41838493123d 0x92c6f780b51126 0x164432243bf8846 0x37bc1df82d9096b) (w 0x224c013852b060e 0x20c434824b016a 0x168e32280828a4f 0x8342c88a3b0775))) (q (q (w 0x69c05a852b0b46 0x149c45f837d0106 0xeea2d1c5310496 0x14c42d182bd096a) (w 0x149c45f80830a56 0x149e0138936896b 0x173c2d1c25715b9 0x37bc1df85270b4b)) (q (w 0x224c013824b117e 0x2ab443443bf816a 0x2d457b88928a4f 0xb445a08b7a8bfb) (w 0x95c2e784910846 0x6641df856d0bfa 0x92c05a8027096a 0x2e8469740b58a62)))))) (q (q (q (q (q (w 0x13dc3f383050e92 0x21a4452882b116a 0x230454f8d8c8497 0x12ec428825d0496) (w 0x1be456e84e9116e 0x108c4968b7d0d06 0x1bb46c6424b834e 0x201c09b80b6877f)) (q (w 0x230427784f91166 0x13a41258893077e 0x108c0418b7d125a 0xd2462b84e6816f) (w 0x13e44598807026e 0x35a45be84e909de 0x10741e988c10846 0x253c38e87c50116))) (q (q (w 0x22e2125c3bf0846 0x362400d43bf9526 0x224c342825f04c2 0xfcc1d8824b0e1e) (w 0x107c5be892d08be 0x2dc3e2808b083a 0x1be434487450e3a 0x22d40418683129e)) (q (w 0x69c4288869114a 0x22c787401b8846 0x95c0f48245050e 0x2344bd81f3041a) (w 0x214405a808314de 0x3cc412240b7834e 0x22fa125c257050a 0xdd417d83251d72)))) (q (q (q (w 0x9862b18729105a 0x1a0c3c9824b0b9e 0x157225ac65f0d9a 0x295417145fd9bde) (w 0x96467582950c83 0x152c048809704ba 0x6ac4e582b70486 0x22fc2bd8a07105a)) (q (w 0x22f443485630bfa 0x24bc32f86e50d9a 0x224c0d388510f5a 0x12d444980918b4a) (w 0x2dc04181f3041a 0x69c428865f0d9a 0x2dc04840978036 0x32d400d865f0d9a))) (q (q (w 0x24644980b5012e 0x19442eb836905c5 0x107438583f7165a 0x1a0c3cf823f1926) (w 0x253c38e865f0dca 0x152c22b839b15ba 0x6ac1ca82b70a9a 0x15ec5038579105a)) (q (w 0x22d42b185fd117e 0x22dc43488a51056 0x21443d6892f117a 0x8fe44988c1034e) (w 0x173c1cdc2571579 0x21a44498091047e 0x6c32f86cd016e 0x167c1e98401196a))))) (q (q (q (q (w 0x2d404b85990b42 0x8fe2e182608123 0xe5c12389cd077d 0x306479842618842) (w 0x8fc2e7825704c2 0x167c2cc83d30122 0x1c7405b8097196a 0x197c4a787930d9a)) (q (w 0x6c05a88690d06 0x7d2048c1a710a2 0xa5445f866f019a 0x6a445c81ff1cae) (w 0xadc12389cd0346 0x92c3e2882d0116 0x95c13d82850502 0x22f443488a5116a))) (q (q (w 0x197c35486cd016a 0x69c42889a91472 0x6641188644812f 0x25c2e785cd047e) (w 0x1e4c45d801b1182 0x25e04180910d06 0xfac0f68d730659 0x9e437685cf06ea)) (q (w 0x2de239834a816b 0x2d4142824b03e6 0x1b3400d8083012e 0x2144048865f0d52) (w 0x17542c34097834e 0x22cc27483db0ff6 0x157430c8f3b0cb2 0x15bc45f882d072a)))) (q (q (q (w 0x3c6c45c8a07153a 0x158c2d085b70b72 0x21a41cd85cf0b9a 0x22ec00d88bd116e) (w 0x2443d68a7d125e 0x25c44981a710a2 0x3c6c50388be816b 0x22f443485630bfa)) (q (w 0x69c3d6892f10a2 0x25c44980b50b4a 0x6e00d80911176 0x20da048c1990c89) (w 0xa4469a8a450b56 0x1bb433388be812f 0x6c01386631182 0x1d3c35489728037))) (q (q (w 0x22fc6c686670a42 0x14ca05ac0810fce 0xdd417d8d8d0cce 0x1bb445f882d0502) (w 0x7d61978cec834f 0x28c695423f8dda 0x92e1a486590bda 0xcbe15182618c1e)) (q (w 0x20c00d823f034e 0x34f469585ec834f 0xe6e05181950546 0x2d21dfc3db141d) (w 0x3a8c04e87c50852 0x3b946878211130e 0x1964051839b105a 0x363448f40b5916e))))))) (q (q (q (q (q (q (w 0xe542be85cf0846 0x17cc45f88b70b6e 0x17743078ee50c1a 0x2d4307882d1dca) (w 0x6c45b886913a2 0xf1a05ac1a70106 0x31221e3cad511f2 0xf1c4168d3d1a56)) (q (w 0x2d43038eff0146 0x2d6041801b116e 0x12ec3e2898d0e25 0x196c16c84e90846) (w 0x12ec2e742d9916e 0xdc43e2825707ef 0xe542be883b0e26 0x274416c85b708e7))) (q (q (w 0x17cc303860d117e 0x9c00d88b710d2 0x2d442881a71126 0x102c45b8472896b) (w 0x102e42886570cb2 0x95c1718a9d1591 0x2df474c86e50846 0x11b42f682890cbe)) (q (w 0x214432c84e90816 0x22dc1e388be8817 0xf1c183840a878f 0x21a400d80270cb2) (w 0x20b425a81a71126 0xa1c5d643c7816a 0x6c1e381950546 0x2d605a81a70106)))) (q (q (q (w 0x214445f89d105b1 0x1e045ca85f30c1a 0x21a405a85b901c2 0x224c01380830036) (w 0x37422840b5834e 0x3b5a06ec46d09ba 0x2d446086630af6 0x244475741a79126)) (q (w 0x2914089815d0d46 0xdd417d82d5065a 0x20c05a88c10cc6 0x2d42143c8bf0ac6) (w 0x324c5a28a2b0126 0xa6a049c3110e76 0x18ac028801f0bfe 0x5740b082e505ce))) (q (q (w 0x1bf434f81411222 0x22d416a80930df2 0xccc43488a51056 0x2304331801b0ba6) (w 0x22fc2b18083016a 0x1a9a00fc9d11126 0x2b342a982530102 0x84c4168113052e)) (q (w 0x1bc3c08d0f1a7a 0x6c45b8287003e 0x20c05a88c10cc6 0x1e541ef8ef48127) (w 0x19cc2c5809d0f8a 0xd7c3238a7d130e 0x17fc0d387ad0146 0x29d444988bb0be6))))) (q (q (q (q (w 0x8441098da503e6 0x20ac45a8d0f13e6 0x198c00d8869114a 0x22fc04180b51182) (w 0x50604981ed039e 0x21a40d583071dd9 0x2304331865f0dca 0x22fc0a08851016a)) (q (w 0xdd444985711172 0x8e2049c09303da 0x8342d7845d0812 0x182c304882d072a) (w 0x148c3ad4141916e 0x6c0a0857f034f 0x20c05a88c10cc6 0x6ac2bc857b0ac6))) (q (q (w 0x5060498a0710d2 0xbec6768a551125 0x21a42f5828905c6 0x6c0418cb7105a) (w 0x4c477642878af6 0xa1c3198ced1126 0x32dc32f882d0dca 0x21a40d581410a5e)) (q (w 0x2d446086630036 0x281c2b6857b0106 0x14bc65b41318126 0x1bc3c08df5105a) (w 0x24c2bd856d0262 0x14ba049c0830036 0xa8c65b83470426 0x69c65b41319dca)))) (q (q (q (w 0x1f1451b88928283 0x50441682bd04f6 0x281c09888510356 0x198c00d88690ada) (w 0x158c04180b51182 0x2b320a0c09303d2 0x7cc67388b90a5a 0x20b41518347175a)) (q (w 0x21a411d801f04f6 0x2d446086630036 0x24c0f482570106 0x27445d4401f8282) (w 0x7c03782751126 0x198c04982570282 0x22fa00fc0b51182 0x224c43480939d32))) (q (q (w 0x31240518ab88283 0x34f40a08fd10c16 0x9d41388257116e 0x28e041801b1dca) (w 0x224c05181310125 0x20c00d886904ea 0x198c2d1409384ae 0x20b2051c0b51182)) (q (w 0x224c140827b1b6e 0x24c041801b0146 0x22e42968c628147 0xd1c0f98ce70263) (w 0xa0413d882d0546 0x2304331801b10d2 0x95c00f8083016a 0x506051809310a2)))))) (q (q (q (q (q (w 0x24c00f81310035 0x38544a241318146 0x149c37c89190262 0x23043318869032a) (w 0x214412b8083016a 0x69e0a088930126 0x1d543b287131e2d 0x24645d08aa30df2)) (q (w 0x251436181cf0d8e 0x6ac1a381f31e2a 0x198c45b882b116a 0xa1e15e87c504ae) (w 0x4c429681df0ab5 0x28c00f801b1172 0x224c14388c08263 0x2d400d85d3034e))) (q (q (w 0x50405185830106 0x24c42888690262 0x1b1c4ca86408147 0xa8c5338f31048e) (w 0x4c40d580a30512 0x24c42881411126 0x6c45b886904ae 0xb5417440938106)) (q (w 0x198c32f40a390d2 0x3a3a098c0b51182 0x6ac051850d05b6 0x4c435486e510d2) (w 0x197c35480b68147 0x2d446086630462 0x24c00f85cb0106 0x14b443240b7814a)))) (q (q (q (w 0x22e42e780b71a3a 0x2d400f80930146 0x112406540b78036 0x161c459880707a6) (w 0x29f427484ef09f2 0x148c45d87ad16fa 0x1b9c25d886516ee 0x168421180b70f8a)) (q (w 0x28c45c85cb0b9e 0x2304331801b116e 0x24c00f8083016a 0x28e3848d0e8037) (w 0x20446086631de1 0x7c051821304a2 0x20c00d88510126 0x154382401b816a))) (q (q (w 0x31dc5c580c908b2 0x57c00e873d1b7a 0x45c5a2894f0cfe 0x7e5be8ae7076a) (w 0x14c00e81f91495 0x19fc5a2815f0682 0x7636d899f129e 0x14e25184a70e1d)) (q (w 0x15637c87931611 0xde41bb81e51e29 0x24e37688788107 0x3bca05ac99b0a3d) (w 0xb1452540b78cc6 0x43c0ec8019044a 0x5840888371018a 0x32e2fa8b2c818b))))) (q (q (q (q (w 0x1daa087c52d1755 0x2e4a08bc0f30356 0x2ad436941318a4a 0x3141b64141867a) (w 0x69e1028346818b 0x2b7a0fcc0271689 0x31540e08c7b0a5e 0x1b6a143c2110426)) (q (w 0xc1c43d4297804e 0x2e2c40042bd911a 0x202c01142c59012 0x1b34123816f100a) (w 0xd8465e88ce8047 0x1aa44828ba90046 0x197c10080238cbe 0x9c0118895004e))) (q (q (w 0x9c13c8d848047 0xb6619683748403 0x1f4a16dc50302cd 0x12fa188c7b3061a) (w 0x9c465c435f98a2 0x6540d98140878f 0x5063e58ab51b82 0x210a204c31b1389)) (q (w 0x502205cd9f04ce 0x10242058e6904da 0x36843a580148283 0x11ce0d986b488a3) (w 0xc5c2ed8c5b0fa5 0x149414b8ba914a6 0x1ecc50b87cf0f9a 0x11cc00a803702fa)))) (q (q (q (w 0x1f44228825703d2 0x315417b8289054e 0x6cc3e0802705e6 0x19d4115812a82fb) (w 0x16242ed836d07be 0x294c37c81a501de 0x1a0c2928a2b150a 0xa243e887cd052e)) (q (w 0x357c17c850f0f1e 0x1f0c3db87c9002e 0x1ecc3e080270f96 0x4ae3e780810fa6) (w 0x546088d6f1811 0x7cc10882130256 0x349c19181e51276 0x1f2c0a0817d05f6))) (q (q (w 0x560d981cf032a 0xe041c285871155 0x123422c84448257 0xc143f941418916) (w 0xcfc1a7818a82fb 0x3f40478a490cea 0x1aa45a2815f01f2 0xd9c013865f0d02)) (q (w 0xd44789815e8457 0x1aa407e82fd0606 0x197c5158ba9120a 0x19ca07ec367004e) (w 0x56477a833f069e 0x2d4476c8a3485fb 0x1a0452482fd168a 0x2541b380270cbe))))))))) (q (q (q (q (q (q (q (q (w 0x3f41a88303011e 0x1a0c37c836f06e2 0x7207ec367004e 0x3f41158185044a) (w 0x197c354815d01f2 0xdb200ec367004e 0x7440eb82e3066a 0x25ea07cc367004e)) (q (w 0x39b20c2c08d03d2 0xc14680422b83e6 0xc0e043867c85fb 0xcd6080856910b1) (w 0xd2a094c8f90251 0x9ac3d1434f80c6 0xa745f3824f08a3 0x46e292811a88e7))) (q (q (w 0x1e52246cc751c01 0x3c543718015004e 0xa743a5895f06b2 0x3dcc6f182f101da) (w 0x144a00ac2ed145e 0x9c752435989b6 0x9c67e44b580de 0x33f4383802689b7)) (q (w 0x1bc154810501da 0x1fda00acf73002a 0x4167a588c10a12 0x224a26ec4ab0f65) (w 0x26da284c89f13fe 0x1bb40fc450d87fa 0x28bc0c98e4f0226 0x1f4408d87cc83f3)))) (q (q (q (w 0xa0c36e80870f9e 0x174208dc6ed004e 0x2aac02485b70856 0x1ba024c1f1079a) (w 0x17cc02482710236 0x1e8c2bd81530c76 0xa74154828903f2 0x5400482f101da)) (q (w 0x11ca024c2ed145e 0x33c4024411b8422 0x12617882a90a56 0x14c41f38aa51b31) (w 0x85c53785ab0b3a 0x28bc00a82a90092 0x123425a404985da 0xbc4517811b06fa))) (q (q (w 0xbb41548049002a 0x82c11c4015853a 0x7c624e85608093 0x4cc6a741f99a42) (w 0x1d405c41338276 0xdf40e540758012 0x15ec71c40b985ee 0x1941a7437d8646)) (q (w 0x37747808898869f 0x2ea404243cd804e 0x4ec01143e7804e 0x8e12b80990696) (w 0x1e4024442b8416 0x5a403a842f0b76 0x1e8c1a78a1f0856 0xc8403783cd0792))))) (q (q (q (q (w 0x241be80b905f6 0x12614e82a9002a 0x97c3e787390f8d 0x9c04283e70266) (w 0x2ec04c813b0226 0x173405e8953046e 0xc8417d80090b9e 0x82c4c28531196a)) (q (w 0xf2410580490046 0x1bc1a783cd0f46 0x5405c82fb0642 0xaa414e837d0012) (w 0xe442178faa8047 0x353c5be4049871a 0x18f4260851100eb 0x108c0138d690c3e))) (q (q (w 0x38e44a985790b9a 0xbac6768d1904d6 0x12408d814b0792 0xdf401182111f36) (w 0x5414e82a70552 0x12601380848047 0xa74154837d0f45 0x3614205858080f3)) (q (w 0x8042c040859bfa 0x2e6154840b0642 0xdd411a86ed1a25 0x21414e82a90172) (w 0x278c54487a2810b 0x2eca05cc085053a 0xdd454482751e56 0x2e46c28085053a)))) (q (q (q (w 0x4ce10985988237 0x1df42ed852511ae 0x234c6ec862d0f26 0x15042ad8f2b0972) (w 0x37b47078e430a7e 0xc7c3d18c0b1c26 0x361408d82fb05d6 0x21414e82a90512)) (q (w 0x339403c411b8172 0x2e408d86230642 0x6cc62c4079810a 0x2f2c0c840858812) (w 0x31645168e03042e 0xc843118ce5010a 0x2e40dd8ad88173 0x279c04282f514a2))) (q (q (w 0x1e46c3862319ca 0x20343a640b98642 0x2e44f58bcb1446 0x46e03c8a5105ea) (w 0x46a0a5c0990d2d 0x1e417989e7010a 0x215c6bf8374810b 0x21446f86671e56)) (q (w 0x3772042c0b900f2 0x3cac6ec811b84ea 0x2e40cd88df0cce 0x102c59242a7810a) (w 0x37621a7c31f0636 0xc7c18d8ded101a 0x3cac2ee8d84863f 0xc7c1a3822d0462)))))) (q (q (q (q (q (w 0x21403c82a7069e 0xa9c1a7806f0172 0x27ca03cc079010a 0x367c62c40858522) (w 0xa9e28880288173 0x17cc1a7c6670f75 0xa9c6c680b905f6 0x196c27480850c36)) (q (w 0x2164f186f30cae 0x2b442f484d70f39 0xdf613a8d0c8173 0xdf41e6c31b13e5) (w 0xdf604286f30a82 0x197c74f89411e51 0xdf21f3c6671b5a 0x142a042c0850b72))) (q (q (w 0x11dc2348829149a 0x99c2dc86570cb6 0x37b21bec08511be 0x2141be86f3079a) (w 0x3d1c4908c12810b 0x144445f87f51e52 0x273c6f6437d919a 0x1c5a204cf631b1e)) (q (w 0x3ca4214808901ea 0x10240b287d30fea 0x144445f837d102a 0x49c5ae437d919a) (w 0x13bc20481650fa6 0x361403c888d06fa 0x7a204c08511ee 0x210445788dd1b0a)))) (q (q (q (w 0x223440a88f709de 0x23dc1be840900f2 0x2146c28079111a 0x13bc6438e42803f) (w 0x36141e686f3108e 0xdf60378085003e 0x1672204c0791d3d 0xf4c205c2090b5e)) (q (w 0x46458584d31112 0x93c0e085008857 0x1efc73388890412 0x99c2158801195a) (w 0x102428e8745026a 0x36141be888f09de 0x102603c806f010a 0x257c12882311bc1))) (q (q (w 0x99c0cd81990857 0x2146c28942891b 0xdf4204848d0102 0x361454c437d80de) (w 0xe3c1f64409810a 0x17b406a896709ce 0xfb622782ab05f2 0x158c317891113e1)) (q (w 0xcf417d8033142e 0xfb43bb444f8382 0x27c6568d4f0a22 0x3a84274844f031e) (w 0x93c104833d1b42 0x66c0e0895f04ce 0x14ba1f6cf290332 0x7c20483ed0a02))))) (q (q (q (q (w 0x114a227c0851b0a 0x59c6d78d0708e2 0x139c1ba837905d6 0x3c6d089bd00ce) (w 0x144427482670332 0x35b45144453810a 0x1bcc229809f037e 0x10241f6844f04ce)) (q (w 0x113e0428d85003e 0x114e0428d85129d 0x11c6133867f18be 0x185a246c26718bd) (w 0x12d66c28d4f195a 0x66c0cc844f0855 0x114c4c484b504ce 0x21411d837d0812))) (q (q (w 0x1b243eb444f891a 0x203c7c0839d09f2 0x14442278cad1da6 0x3ca42298989096a) (w 0x10246c2801f07da 0xdf403c8471010a 0x10aa00fc48d0476 0x664246801f0102)) (q (w 0x38200fc2670336 0x80423485b9007e 0x13bc733403f9b0a 0x31641b98d0c810b) (w 0xf3400f86f30236 0x1abc62c401f9eea 0x37f4190862319ca 0x3b437582f481c3)))) (q (q (q (w 0x9ec7a1803e8237 0x2a2462c403f9b0a 0x199c46f803f063e 0x7c03780e11e56) (w 0x23345318e70807f 0x1bc7958667111a 0x36e43768257050a 0x2643ae885481c3)) (q (w 0x199c3318f21111e 0x7c03c806f1e56 0x1e4070803f0636 0x3312070c03f003e) (w 0x1bc6dc843b04ae 0x80600f803f0636 0x16b42b685311bcd 0x180c24b8c73161a))) (q (q (w 0xc7e0ce8199032a 0x2302190c1951e99 0x23d418f84a105de 0x233c59c83210c06) (w 0x3cac3318d850fee 0xfc18d819500de 0x1e400f80e10402 0x6840768e8c81c3)) (q (w 0xb3417982f51b72 0xfc18d801f00de 0xc7e7b1803e85df 0x412190c01f0b01) (w 0xbbc6c28edd0cc6 0x384288831b00de 0xbbe190801f007e 0x3f6c53c89570359))))))) (q (q (q (q (q (q (w 0x95c14281670a06 0xbbc6dc86ed0402 0x1e418d806f0132 0xc7c00f803f01c2) (w 0x264338401f8642 0x1e6134806e807f 0x2240378b670f79 0x119a070c0810132)) (q (w 0x3b720d6c1e1148a 0x1302100c31d0c16 0x3b746cc84751462 0xb7e16f825085df) (w 0xc6e68681b30d6d 0x134c1628357119d 0x1a844cf8a01067e 0x1f4a162ce511ca6))) (q (q (w 0x46c5a2431f8cce 0x5600a82f68237 0x5e2190c2310b99 0x14721b9c94d1796) (w 0x9dc2e7437d8952 0xfb649f88ee879b 0x173a00ac01505e5 0xc8c00a44098af6)) (q (w 0x1bc43f841b98372 0x113e2a08eb28857 0x114e04c89710491 0x112630684490bd9) (w 0x9a1e5c3cb004d 0xa9c05c4469803e 0x11c63328c348173 0xdca246c6631485)))) (q (q (q (w 0x13cc08e43738886 0x4a66ee8128823b 0x2aa25acfab1551 0xc9c35740ab93c6) (w 0x13ce3318b4e8983 0x3fa2280c1851b61 0x14dc0ed40df81be 0x25e0cc809683b7)) (q (w 0x112285c66316ad 0x65c47e40458716 0x10d61c184348a4f 0x312a299c1931f15) (w 0x198c429454d8cd6 0xd9c013836e8abb 0x15a60b0869f0df2 0x13022c0c21304a1))) (q (q (w 0x66406744c18326 0x32e33080ca819f 0x14ca022c42d0089 0x9c5a6442d84d2) (w 0x168e0cc8b028a67 0x196a2d2c0a10075 0x95c77745d5889e 0x162c3b382488baf)) (q (w 0x2647be806e8bbb 0xa432a45fd8102 0xa62a1854111b6 0x2f822ffc0ed02c1) (w 0x375c008460393c6 0x39447aa461b9baa 0x19060d080148c3f 0x1b72322c96f048d))))) (q (q (q (q (w 0x2252323c0ed003e 0x198601388c914ae 0x1634729867f1359 0x199600f85111a9e) (w 0x7f417d89e507d9 0x1bbc1a0836d092e 0xd0600f804908d2 0xd4c32d85a11ebd)) (q (w 0x267c54286f90682 0x394c350869f0cfe 0xa9c2888aa71ca2 0x1bc332801f0092) (w 0x225478686708683 0xeec7ce88cc86a7 0x95c5da852f0b42 0xdb414482030ca2))) (q (q (w 0x1be419f8fb906de 0x1a7c4cf8a0113b6 0x286c7288e530d42 0x80e1b380270b1a) (w 0xd5c145885b0c9d 0x109425c84b3009e 0x230c3f4880910d6 0xed4331882f114e)) (q (w 0xd5c39c8810809f 0x147c28e804f03f6 0x276c3a28fb90cc6 0x7c350869f1402) (w 0x353c2e983531ca6 0xa2e2c6804f9ca2 0x27b2101cd4f0406 0x32a219fcd5514d6)))) (q (q (q (w 0xd5e6b3861b0ae2 0x16721f6c72d0b95 0x25b413585cd1b9e 0xe522c6c5af0412) (w 0x36842db89631f06 0x3d3c1d283a91b7e 0x9c450981b70b96 0x7ec37d46658ae2)) (q (w 0x942335c3551272 0x147c04084230642 0x9ac350874712ba 0xd541ea895c8643) (w 0x173478c85c887ab 0x100620085ad0efe 0x3c532834b199d 0x1b3412481f3021e))) (q (q (w 0x108c04c841f0e3e 0x6840ef8397153a 0x15c45a38d25122e 0xd5c2d7806f0c36) (w 0xe3c2888759088e 0xeb4752849e86af 0x36145d5866f8012 0x19bc10c46718a22)) (q (w 0x19be11d8d850ce2 0x5e41768033093d 0x6cc3138253067a 0x19bc037827117ce) (w 0x111c54a8c430552 0xe2c5b4835701be 0x1d642d7861b192a 0x21aa176c511071e)))))) (q (q (q (q (q (w 0x21e2337c7e901e6 0x2cbc338c7f701e6 0x16846c28cfd0cde 0x16bc30d833f00de) (w 0x37c1768ccf0eb2 0xe3c1c5851106ae 0x2a545b48c43192a 0xbb622385e90be6)) (q (w 0x23dc3fb86f110f1 0x2334378886a86af 0x2cb4342c4ef0fd2 0x3614341879306ae) (w 0x1e4c34283568d13 0x1e5a1abcd850d06 0xd5c342c51f0846 0x36141c786830e8a))) (q (q (w 0x111c2f485f3152a 0xe2c621851105da 0x3ca47cb88948d5f 0x3e5c45146c38fd2) (w 0x1b0c27787f71e72 0x1a0c3a286850c02 0xe2c357801f1b0a 0x17a42f98a95071e)) (q (w 0x310c28882ed088e 0x1a1603d8154871f 0x299c3448cab16f9 0x3fac74883571b0a) (w 0x36145b4839306ae 0x111c2f485f3152a 0x3ef2344cc430a22 0x5442e6820304d6)))) (q (q (q (w 0x3ee2357c64b0b42 0x1abc72546c39672 0x55a357cd85168e 0x4fe0a1813f00ba) (w 0x4d44ed86c30d5e 0x5ac30b87450e8e 0x36141c982a71ad2 0x17a423d85f3152a)) (q (w 0x310c28882ed088e 0x4d63448fa9071e 0x1abe03780990681 0x335404d8da50661) (w 0x7040bd81f912fa 0x2cec44746d3875e 0x223236ac8f1119e 0x3ca236ec7e1062e))) (q (q (w 0x2b9c3548e9f0616 0x4d4369806f0cbe 0x310c54a8d8516d2 0x4d63448fa9071e) (w 0x220418b81fd12f1 0x12436a84ef0fd2 0xcc2369cee705ae 0x7e46d08cd503d2)) (q (w 0xebc4be81c102f6 0x4d430086d300de 0x14442e986891f52 0x2da41448a951886) (w 0x4d61c7854505da 0x27c2e78db512bd 0xe4c708801f1ad2 0x257c0db82d882f7))))) (q (q (q (q (w 0x144414541f9803e 0x35c41bd428b86ce 0xa2c65681651c96 0x38440bd81f90102) (w 0x264101417b8726 0x3d4c725832d0bee 0xa9c1ab817b00de 0x11ec2f98a950726)) (q (w 0xe3c28882ed0bd2 0x3e8c007800b1886 0x7c66780d7093e 0x32542238b69026a) (w 0x9346518e4a826b 0xaa435a8d0f036e 0x37320bdc9630422 0xebc0bd41f9860e))) (q (q (w 0x4d41c78a950726 0x1f8a0bdcc4316d2 0x9363fb87f50a9a 0x22821bdc4b9069d) (w 0x9341bd88f7147e 0xcb4676424d887a 0x28821bdcf531c96 0xd2c08980990e72)) (q (w 0xfe1e4820b007e 0xea42b08035093d 0x71c0ef8f4e8417 0x3fac01f824c8bef) (w 0x392c1548d8506ae 0x258c2fb855b0ae2 0x5ec037837b0416 0xbb41c781350552)))) (q (q (q (w 0x2da454a85e90be6 0xe4c2238c951886 0x1e04725403f8a22 0x12642b08cdb036e) (w 0xaa4471803f171a 0x5ee70387a2826b 0x6dc65481e90685 0x35f42ad417b82f6)) (q (w 0x381c2db87a30ae2 0x5ec66d83a5072a 0xaa4471803f054e 0x18c424f4135826a) (w 0x179431e417b8bd2 0x2ad4194817b091e 0x29843d1855919b6 0xab4154810711c6))) (q (q (w 0x318c55a8756836f 0x1e8c0db84950ada 0xaa4471813514c2 0xa244e38e8e826b) (w 0x6de2b081a101e6 0x1ffc105c07b0175 0x108c2148b0b0f7a 0x7cc0878e6510e6)) (q (w 0x263c123824904ae 0x1a843528a01135e 0x44c485424d90d6 0x93465e815f0ffe) (w 0x14440db886b01c2 0x15840d082a9054e 0x8bc21b834a81c3 0x6dc21b8154836f)))))))) (q (q (q (q (q (w 0x6dc65e87d6836f 0x108c10587b2836f 0x2c2c20e8e9b0fae 0x7cc08787f107b6) (w 0x263c123824904ae 0x1a843528a01135e 0x3843f48099036e 0x3ac6778009054e)) (q (w 0x1e8c01682ad007e 0x15840d088e3037a 0x4d41d7806f0752 0x382c32d402d8a22) (w 0x12642b6855881c3 0x384310810f8be2 0x15642b081e31c32 0xb42f885eb0932))) (q (q (w 0xb6471803f054e 0x38642b785bd0729 0x12642b0855903c6 0xa9c2f8810f1b5e) (w 0xb12087c8e3007e 0x353c09ac6530132 0x8d42e081550176 0xf4c03089f70b66)) (q (w 0x30fc5328a6b041e 0x18c05d816a836f 0x1704357815502ae 0x7c1538235046e) (w 0x95c04c8644837b 0x55408980690472 0x1dc03782a7037a 0x13bc5d340698d5e)))) (q (q (q (w 0x6dc0d08068837b 0x30ac01f80eb017a 0x6ec3d181c505d6 0x15840e0806f11c6) (w 0x12642ac844d055e 0xb408782890862 0x381a034c511054e 0x127417b40bd854e)) (q (w 0x6de2ad85610c66 0x82e24a85550c7d 0x82c107c17b0ab1 0x17a40db82f105d6) (w 0x6ec0f882f6836f 0x188405e87a31d6e 0x43c471803f036e 0x394a05ec0690bd2))) (q (q (w 0xe520dbce511342 0xfc1538c25180a 0x16ec4b541f191c6 0x83c67881c70aaa) (w 0x298457587a3072a 0x2c06b81f1171a 0x43c03480bd199e 0xb601f88e3005a)) (q (w 0x1a630d82090b7d 0x2f67298f5702bd 0x2c8c0bc81b90c41 0x39cc28f410f9f52) (w 0xec0768d491a9e 0x28f4050816b0846 0xe9c31f804507a2 0xe5463980270086))))) (q (q (q (q (w 0xa9c00580eb0982 0x864087806f005a 0x186c2bd803f1756 0x375c20087590b5e) (w 0x2647bd41c78a22 0x207c38887db0356 0x113415685f083e3 0xec3668d508417)) (q (w 0x185c05080990e9e 0xe9c247849b008a 0xe545c68d850086 0x43c10581f1038e) (w 0xfc5d5821903e6 0x1d642d7861b005a 0x1bc2888dd70802 0x194c50d81b68087))) (q (q (w 0x3e7c29980a18132 0x123c24c84c1008a 0xc0466786210862 0x16bc30d802d054e) (w 0x10041ca806f0eb2 0xfc00780eb1bae 0x1444021821703e6 0x126402280a0821f)) (q (w 0x2862888431091e 0x2e340dbcc7316c1 0x7c02481550142 0x7cc10b805f021e) (w 0x3ac532806f054e 0x10c1ca857d001e 0x1d642d7861b007e 0x17e2888dd70802)))) (q (q (q (w 0x123c24c80450269 0x36bc5c682890862 0x2c9c0aa8d4f036e 0x3ac532806f054e) (w 0xfc1ca857d001e 0x10043ac85af0c36 0x1841e985111bae 0x186021805f0b3e)) (q (w 0x107433789f9177d 0x2642888d8519fa 0x194c72889d88143 0x2a040b5834d02a2) (w 0x11c21180a10982 0x123c24c80450132 0x299403782a70862 0xe542be800f01d6))) (w 0x1d642d7861b007e 0xf4c2888dd70802 0x24030805f0b3e 0x478086))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282282671486287045049480241166),(3,1338782651207984607975840436797446),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,1121499123901980838),(13,14362787926),(14,2170465435548260177530916606066714),(15,1581239),(17,9298280512273448853643),(19,1572993),(20,1139536614437609586),(22,1094501718212403380),(30,82209907325445914880999431),(31,1094498968695120052),(32,117660630597718),(33,623995230714360893640378007690),(34,7969912284680717410449),(35,623995230714360893642458431662),(36,105565397712943),(39,623995230677431344252561350670),(41,15052993573043837698114),(42,15201053931985523187737),(48,623995230714360893640579383470),(52,581901339742356740617539018920),(53,981896331747737756),(54,9335169514413695025309),(55,1425454),(58,1135026963334824016),(60,97318390079534),(65,1026926829993549984),(66,576529478961553425),(70,139103993200816),(72,1089973926376087722),(73,1121502422302162998),(75,1139513522478555310),(81,9298212983018318332079),(83,4722830384421281349679),(84,64986515114354248252702858),(85,139104060317896),(86,6641548528797816602764),(87,824254950418858126),(89,391843957598208047),(90,4722780864068511678490),(91,8389263389),(92,134156727894237),(94,1288149352678916110),(95,139102986313901),(97,106114617417873),(98,29233222134318968871025431756740292259702395551754),(101,563016481593196636),(103,9187568546823122845869),(104,990879889489027212),(110,121510397894811),(111,8486475169636828995731),(112,1139531664554606765),(113,8458220421365819853772541380501530),(124,792375319292005981896594251817),(126,30225580753349874091950114),(130,1135033564296871983),(139,3800281511003024474137),(141,6789226048229694988314),(142,4612167953619255377949),(148,14832836784),(149,199027308986435),(150,282277532887434866873424109578),(151,68915671624570731549229206),(152,7302553858654747506415458362916934),(153,1062978719843836079),(159,66498963696978243997565074),(160,846853145309220564801958363154),(164,106115020251311),(165,25841342136342),(167,34759975017706603029930001),(169,136903694672041),(173,157240564826126),(177,95666102001689),(182,797233352117813392),(187,91819019944070),(188,94018043199622),(189,616567590404861635698158518422),(190,1089933786348986423),(192,136905037054121),(194,139103993200809),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(207,194621209362531),(210,576519582752784426),(211,102816284008621),(214,68915671633577930871070874),(215,10847144907794660253702),(216,8486331036855090684078),(219,75264192587199793589575849),(220,1121499123834757255),(222,4612231004014441365529),(225,1139547060939047112),(228,1035927981531660455),(229,1035923583082487942),(230,1035927981128999046),(234,139104932823221),(237,31738066224962816346259490),(247,5838921751),(250,136352395346093),(252,66524816048183),(253,15385679000908801212475),(255,2170465435547780508135207559380998),(256,1121529913381675189),(257,76171292807303632904224782),(261,1094498968694907027),(269,1053937981860438154),(270,1053944578930204810),(273,1139512972722692265),(275,25942769225122153660684405521167855167062856146970),(277,6309146801864008130574),(287,139101174415533),(288,252231818856939545),(293,9335151513211137122482),(301,2434136767347830231678982132613144),(304,9335146993666779160754),(316,139104462839981),(323,73449143452635238231269527),(325,5111768929709407058352803259580430),(327,129754788659369),(328,139104060121269),(331,3408064),(332,11289920813158069854226),(333,282270278373146871828672757766),(338,1139544312226996437),(339,16309264599),(344,1089973376620331187),(345,1089987120515678387),(346,1089973376486105234),(350,9150449853946866901047),(351,1117025756145786937),(352,562998336295469085),(353,129206173704365),(362,14362787863),(364,9150454355355659272360),(365,1139532216457765008),(367,75264044855605821913292942),(375,1121523315171066032),(382,4722659247085215490062),(383,8412557572458780344335),(384,9003105606937009897652),(385,216198623187353617),(388,896294946834407449),(389,157236270161967),(392,1116971876250738704),(396,13355929156955450859567),(397,579424854020289055635369484460),(399,136349106577424),(400,125734742379540342966542395),(405,136352328261814),(407,1139544310750339253),(410,391858252256043022),(412,8929061901823307538601),(413,7017998479299053705291418459914246),(414,828762948562706598),(415,8670987648018593210537),(416,601709589186079991250484953102),(423,544999332760977464),(425,8634058116778422697998),(428,14832812187),(430,133055269191703),(431,4612095891077146583065),(433,2515266397298923014271456770277404),(434,8966086009753754329254),(437,70374851739677),(441,1094477526070386822),(446,1585337445699518551),(451,14794739153262386675778),(460,157236001628185),(461,604188189827517873662635450543),(463,139103993290957),(465,12027736550504451858438),(469,9187518983037966000298),(471,1040455773166362759),(473,4362567728),(476,4706091010450892527194492555943958),(477,136905037242544),(479,576520133112717354),(480,128108541304966),(481,7416487435123968778406),(483,127005338452137),(484,8412557569709195894923),(485,16241401970),(486,127557308899473),(487,1103484724587069579),(490,8965680619808405020686),(492,8412526041763293757582),(494,2029358046731238055950),(496,127555094290574),(497,1139547607473168538),(499,1116994970290094094),(500,9597616150),(501,1089973926577488042),(502,71032952214028497297203369),(503,2353044271366085089298874074783786),(504,157233854144537),(506,238050374803503),(507,1044960472104042641),(509,1139539913844588713),(512,8670996659617975083188),(514,1508731716511252494),(516,136903157743785),(517,129206173687981),(518,1288131751902109710),(519,76472675432724834878128272),(533,13873005452270626488375),(534,6457139636504540332166),(537,100065692762251),(538,2332724718724998253256490438705158),(541,16980541675),(542,136352328237113),(544,9187442420744721891414),(545,133603213631627),(546,12470512453668838203410),(548,1139544311086096562),(549,1099011914909573335),(551,130304208887976),(552,8412526043962652614824),(553,842270990007615526),(554,133055739748507),(557,157235599204378),(558,1121512869407883437),(560,96768432914478),(561,284752808613771781502900035606),(563,1026919682631098536),(564,1499265),(565,136903694753961),(568,1441220604597854264),(569,68915671624574580175487142),(572,1121515068766822581),(576,9335174031209676832968),(577,576511335945920571),(582,193522435842136),(584,9298280537012527562924),(585,14362288217),(602,1117022465396703432),(605,125358554357905),(607,1288079524898250777),(608,16711688361),(611,1139544311555596466),(614,111829881506892948152139803),(615,69520097636370898410143791),(616,409872651033993230),(620,139104060399819),(621,12885286934),(622,79170810601488),(626,184171888844814),(633,193522435817489),(637,2515266406971510306941989988876316),(639,139103993299117),(640,9335110972567750869137),(642,188572351553558),(644,846824134927031085112714854422),(645,8389328925),(646,129206643695786),(647,1094477526070509718),(652,1121512869408022701),(653,6125867125761287662362824324538382),(659,1121514516997603497),(660,139103053611165),(661,16242262243),(663,15705358563),(664,16242229475),(668,127008962429102),(675,183624683593798),(678,563016480049340476),(680,282270278373146871828672798730),(683,1121529912375287977),(686,3925385792954811919889318551163282780003090438),(690,2454431560583041301546289728946210),(691,1040432681274704047),(692,292766964349321230),(693,1621361843598065704),(699,69521130654015936266649614),(703,9187577560622870315190),(704,1058448728581857422),(710,129207247429805),(713,114362699612329),(721,76473708765659781815255213),(722,59848248285541806252294279),(723,136903426154641),(724,37480722140563735033741346),(728,15839133777),(730,1058458625931321514),(735,8486322025807343861928),(739,8597223194671170576554),(746,1139531664084787368),(747,96218407903247),(750,32644945066118975328665614),(764,1139547611231772845),(766,129204428840975),(767,19194372110),(768,1135043460169924701),(769,1139513522142937256),(770,8590655505),(776,576511335945879578),(779,12987642871351694459008),(781,1058465771280498856),(782,1117027414004367540),(783,981886983817371675),(784,1135043461982617780),(787,100617059377291),(795,1121526064151470256),(800,1121499123901980711),(803,12282159118),(806,1040455771153162409),(814,9335151509363786055837),(815,3539072),(816,579421831926925258075671060527),(818,73450877658272091111547049),(820,9335043359741414219832),(821,8965680619808405020720),(822,14351864145614343323654),(823,119858981978135),(824,138550679928855),(825,14315123789751604543522),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1896072624640409638),(830,216198623187353614),(831,3514655),(832,3547451),(833,3383424),(834,8117346601489736564881),(835,3350797),(837,3481873),(840,3449113),(841,3514649),(842,3547417),(843,211692274780913678),(844,188022327369750),(845,1139536064815890613),(846,3514653),(847,3383583),(851,8590147598),(852,3547423),(853,14499591230488700059682),(854,14647165183078376472610),(855,73450877586191405181943964),(856,14499591248083033849922),(857,69519950035413760782499974),(859,8633913992795529773222),(861,70374583033881),(862,1612380482799722566),(864,125902202085433),(865,104581381609640745281486940),(868,396364600662237198),(870,3547439),(873,2810212435535654082587168313370753773469057071),(874,5111746641951926421105102891171887),(876,75264044855604722401665196),(877,3408000),(878,1116994966531817529),(879,16624574910307145563291670),(881,824254950418817166),(882,3547447),(884,8597218666330316988586),(886,16980582593),(887,1059731987519132603201716969498),(888,1693419988129865753),(890,5111781311830288920194593298546779),(891,80273610948675),(895,1288149352678916118),(896,3547457),(897,3187015),(901,14942313105852063088706),(902,770141927713751054),(903,15052993570294320398402),(906,9335119983616638746824),(907,576509136183934990),(908,1012735900393173226457181380626),(909,2744448),(910,3514703),(912,3187027),(914,1139547610560274605),(917,76171514204268464082493656),(920,1058448728716075162),(922,869295894964707473),(923,576493741612023834),(924,481935743770640398),(925,11807033199945849511984),(926,3514715),(928,1139547610493149365),(929,702641815480746012),(932,15052993573043099418649),(934,1116972981198831736),(936,1053922586415644778),(940,1062978719844090060),(947,2973999),(949,252231818252861462),(953,1121515066753458342),(954,1121529912375042229),(956,1139539913643532488),(957,8389353552),(959,1062978719844090065),(960,12550791341),(964,828762948562706601),(965,1139538263033782445),(968,129206576324753),(970,8590114833),(973,127007083323537),(976,129205167079597),(977,1026919683100868776),(978,576508586428514329),(979,968375087236817043),(980,70374851567638),(981,576491542320398361),(982,3473536),(983,1121523865060974759),(984,1558304301049856059),(988,193522637168717),(1005,80273610948632),(1006,1135044011537137865),(1021,576519582350270546),(1022,846853145309220565352855535686),(1025,1121496924341788841),(1036,121510666248348),(1037,136905037242576),(1039,819735405792378934),(1041,837749804301860922),(1043,864771402066083904),(1046,963869287847886934),(1048,981864992377716826),(1050,1121531013027602608),(1055,123615100178949695544049670),(1059,1135006073687965820),(1061,9187518948946930573371),(1066,10552672637127211581454),(1068,157236001693710),(1069,297140974714950986839901093940),(1071,8120926288),(1072,252231819058159630),(1087,117660227149882),(1091,19194306586),(1130,216198623455789073),(1138,1121523313090666662),(1149,1612398074985767010),(1151,12953428128),(1152,2941231),(1153,136354877718617),(1154,70373106745392),(1155,157236270161942),(1156,10552654622728702066710),(1158,4722659247634971279374),(1159,157242713587726),(1160,3449209),(1161,8707800018039761018936),(1164,3383599),(1165,23018520590),(1166,14362534027),(1167,544999332492476472),(1168,2892063),(1169,23689609230),(1170,38690090808156164995727385),(1171,4237315833064303522959802078134545244209348674),(1172,576527280542253112),(1173,2891904),(1174,8590655568),(1175,3481959),(1176,4722884455657577693222),(1177,824256599686439062),(1178,100617260703894),(1180,1441220604597854256),(1181,68915671633582329186009230),(1182,1026940026280878283),(1185,70374851567630),(1186,11142297321521979711530),(1187,1139547609419407541),(1188,1139547610426310869),(1189,9335147005213866090698),(1190,133603213631658),(1191,3506304),(1192,2351232),(1193,130304678666394),(1194,14942313105852398665794),(1196,12953297041),(1197,108205613165563492789141574),(1199,8412584591307429953678),(1200,70376865062992),(1201,1094477525801844870),(1202,11437526296992653131814),(1204,1044961570743255174),(1206,129204361732235),(1209,157233853964302),(1210,129755862392977),(1211,1135043456009175133),(1214,1044962122311065775),(1215,1139547611231568050),(1216,139103993348298),(1217,13023977845518509113436),(1218,136904701509805),(1220,3514721),(1221,2892097),(1223,3481935),(1224,1090000866960703602),(1225,1932092074401251350),(1226,3449143),(1227,157788509274192),(1228,9187518948946930573372),(1230,576510784042360857),(1233,8782600301256811104263360223657998),(1234,1134987379708313724),(1235,2028448957264014187371642338213922),(1236,3440768),(1237,1040432131049119914),(1238,3506368),(1239,3481903),(1240,2629943),(1241,3288653839),(1242,827035228849936520822332448782),(1244,16980418780),(1245,3449175),(1247,11677990938),(1248,3383639),(1249,3088727),(1252,1288115261173628945),(1254,4722830383871055749134),(1257,1040432131183337622),(1258,1139536064883155144),(1259,1116992769119412278),(1260,43985431379982),(1261,3416445),(1262,1135044007644438673),(1263,14315123807345938333762),(1264,8120926233),(1265,2072805),(1268,16309330098),(1269,12550815883),(1271,133048557821975),(1273,12953518255),(1274,1139547611231699122),(1275,1094504467595583658),(1276,3383631),(1277,75264192524140601371189414),(1278,19193348113),(1280,3416411),(1281,1094503917571162290),(1282,1135044010932404326),(1284,1135013220848730158),(1286,2744607),(1288,127006881947814),(1289,127006881996969),(1290,136351656714294),(1291,1044962120432017583),(1292,1040432130981970062),(1293,1134992872366907451),(1294,8929061886975671803965),(1298,136354877939814),(1299,16309330130),(1300,1117022465396441256),(1301,8590114830),(1304,14564270256),(1305,1139536064882999453),(1308,3449203),(1312,12550750259),(1314,102816753819802),(1315,64684099083895969310842941),(1319,113643749955256794804297784),(1320,101167352135815),(1321,3416435),(1324,9150449854505146450074),(1325,8633913992245169733770),(1326,105562780467215),(1327,102815948292142),(1331,1026919683100909713),(1332,64986847178252377344000064),(1334,222849156487367541195838472207),(1335,139103993348266),(1336,16980344949),(1337,139104597401820),(1339,13651108582383788974135),(1340,139102986346675),(1341,16979501149),(1342,3481963),(1343,1040455772025577647),(1345,1139547061072363626),(1346,3416427),(1347,136351924846650),(1349,16980344941),(1350,8006792252681929171110),(1351,4722884447410435317786),(1352,129757875929289),(1355,15570960433),(1357,129207784661197),(1358,127007553093801),(1360,16617195810013112862227187352484405254),(1361,3449191),(1362,1139539913643598028),(1363,8634058113479887765518),(1367,1026940026280837319),(1368,136352328261805),(1369,127557308981417),(1370,106115422871725),(1371,1121529913448865973),(1373,136902151151792),(1375,1116998822675251360),(1376,136905573728361),(1377,1094477526070542490),(1378,5132066197313834702980741913280680),(1379,1139547611231781084),(1381,11437233557518913028111),(1383,133603213631642),(1385,1121530462063894697),(1386,136905573990569),(1387,11677990934),(1389,576510785988304918),(1391,1094498968359362743),(1392,414381198463688726),(1393,157239760052279),(1394,563016481593032760),(1395,8590688344),(1396,19193315345),(1398,68725584314442),(1399,139103993143472),(1400,127007620407462),(1401,1099011915513651410),(1402,20871036942),(1404,193519952724033),(1405,869297544769151130),(1406,139104530170037),(1407,136904701509808),(1408,4722762847470978908182),(1410,96722736381154323641933880),(1411,11812020305),(1414,1121523862846480534),(1415,1044954424790089901),(1416,134702725243050),(1417,576509136183967766),(1418,70374649970705),(1419,157234122432534),(1420,1558314196654440474),(1421,70374851797017),(1422,8590319642),(1424,576524531696156754),(1425,1099011914909311159),(1428,129757875806377),(1429,3514711),(1430,576529479565672540),(1432,76473708711639128087331016),(1433,1058448728514363409),(1435,1121523315305275561),(1436,1135026965348057115),(1437,34458333921665899053891631),(1439,1139539913509134511),(1440,14563672144),(1441,576493191252230170),(1442,8590147606),(1443,127008761110697),(1444,23623311433),(1445,576509136654090262),(1448,576491542320398358),(1449,576517383058546710),(1454,70374918406161),(1455,12953518249),(1456,1121523865061089449),(1457,136903157686417),(1459,842269349196734606),(1460,133605831123122),(1461,157236001693722),(1462,576527279736946744),(1464,824256049930616982),(1465,599233708074473546525510582444),(1466,1121529913046130869),(1469,136905574113496),(1470,8590688336),(1472,819754099772031030),(1473,12618090910408166268950),(1476,1121529911972389045),(1478,9298276039463033012434),(1479,6715006686787539238926),(1480,129206375022737),(1483,8389353560),(1484,1135035764528775372),(1487,123623216985055448723996682),(1488,123617277192009961460531234),(1489,1121529913381945557),(1490,2028456387322249135360833805762570),(1492,70373106712624),(1494,1053945129088696492),(1496,12507189738243388162054),(1501,43985431379985),(1502,4722911482202137485337),(1504,75264635322574957228515506),(1506,12953452601),(1507,842269347720355974),(1508,11437373169657520111641),(1509,12550594707),(1513,70372435378201),(1514,133049028067420),(1515,70373106745400),(1516,15839338695),(1517,188567989174286),(1518,10134487066),(1519,792729753094414482),(1520,1026923531458674856),(1521,1139539913509388492),(1523,100617059385513),(1526,10589367913558135283737),(1528,129208186962093),(1529,139104530301109),(1530,940909693458729988909940834361),(1531,68723839295536),(1532,1558314196654506013),(1533,16980541533),(1534,1062978719844114637),(1535,157233853972505),(1536,1044962120432017577),(1537,183628039012422),(1538,16980345037),(1539,901329760961706433388141428779),(1541,1089970077414260850),(1542,977398780910960784),(1547,1139547609419415733),(1549,139102919172251),(1550,2974031),(1552,13872933394676588429367),(1553,127008761258182),(1554,127008761372873),(1555,15089733908562725429258),(1556,139103993274569),(1558,9187451429043555442842),(1560,12953321617),(1561,15839338672),(1568,1558295504352788539),(1571,1540287703315832914),(1572,1121529911972421813),(1574,129205167038618),(1575,66498742309026112384155788),(1577,1103452285570842680),(1580,8412544060560386654376),(1582,16980467932),(1585,8560329705972183711912),(1586,8929061901822569136274),(1588,102816619602074),(1591,10402922518),(1593,1121521666105204940),(1598,981890280272298048),(1599,102816082509963),(1600,126450683027543),(1601,1135026962529230864),(1604,15089733922307694616582),(1605,14020966716625669070901),(1606,117269494144196338226946082),(1608,11806492703664504217625),(1609,122105197422654854925770786),(1611,120409073991837),(1612,1040428282691068039),(1613,968374537145409671),(1614,96218677125262),(1615,129205167055002),(1616,8597223194671170576526),(1617,96218878656654),(1619,96218408689806),(1622,106114483200145),(1627,1121529913046163637),(1628,1040428282691272873),(1629,76171477247701880575164530),(1632,1896072624640639014),(1635,136904701567127),(1636,134703127896240),(1638,842269347921715334),(1639,8966135548799832473746),(1640,1094498968963571890),(1642,1040432681274695830),(1646,8389353489),(1647,539779337260333621221463228444),(1648,1117012566838542363),(1652,11437499272096421175334),(1654,12953518253),(1655,127008760782983),(1656,136904701657254),(1660,70372435369998),(1661,1504258906229702670),(1662,8590319638),(1663,981883686357368922),(1666,129207784399021),(1669,837768498281513018),(1670,8412526042313250930856),(1671,102816149790890),(1672,102816149790893),(1674,864790096045736000),(1675,58035339234529919429312576),(1677,9298276039463032791218),(1678,1135035764528513196),(1679,981890279064297536),(1680,1040455773099180166),(1682,1094503917638443174),(1683,101716571013289),(1684,127008760971335),(1686,6862977020473640075402),(1687,175926223011896),(1689,102816082665626),(1690,102816753819818),(1691,136349911556124),(1694,8966144543353965183130),(1695,139103993397424),(1697,1504261105521393734),(1698,1504261105521393678),(1699,1053962168162811971),(1701,8929066406522781909138),(1703,138553096110173),(1707,15504023766),(1709,1040455770549117063),(1710,792729753027223687),(1711,96768768532615),(1712,9187518995133667606672),(1714,576519582283071502),(1715,129207784300717),(1716,14295900304),(1717,1693423836756484184),(1718,130303873360038),(1720,1053944579802652841),(1723,977399328988913830),(1725,1558304301117038618),(1729,128105386942614),(1730,16913465473),(1732,35737819283481),(1734,16644751449),(1736,134704335896755),(1737,15385679000908801253435),(1738,1135035757280059467),(1740,136904701575352),(1741,128649974718551),(1742,133048558100567),(1743,106115221545133),(1744,96768768655499),(1745,8929061902373466046630),(1746,128104850071694),(1747,1135044010999939241),(1748,127557711626329),(1749,16711983318),(1750,8120893520),(1753,13208386729564038815782),(1757,138548129792081),(1759,8744810635517526139046),(1761,1116991675178483841),(1762,4929100957977402469016370397888576),(1763,1612345848116207654),(1764,96768768458791),(1765,96768767614991),(1766,4362567736),(1767,119860794843274),(1771,15772459226),(1773,599232499111769452597506064552),(1774,1876144),(1775,1135033558256771143),(1779,8707921672960638042284),(1780,9335174016363987919017),(1782,1116991675178483832),(1784,1630361895557619754),(1785,1135012665455501376),(1786,129205167063215),(1787,981870491076845706),(1788,1058442681200779430),(1789,121506840666256),(1791,9335174024610325127337),(1794,76171477315281164759933111),(1795,16980345005),(1796,837748701635239952),(1798,73450729886136926427553966),(1801,124806650757288),(1803,8412557571359201657000),(1804,1026919682631073959),(1805,123615100178949695544115210),(1806,842274297670353043),(1807,1094477526137757831),(1808,68915671629080378624761991),(1810,139104597385393),(1812,136903225057464),(1814,1058470169125691562),(1816,1040432681274720431),(1817,119307146248326),(1820,9298280542513306992820),(1821,11437499272096421175318),(1822,1121521114201645228),(1823,70373710807054),(1825,98967590600728),(1826,1053941280395296874),(1827,70374851567633),(1828,119857237680263),(1832,119857236893723),(1834,1292596872448065586),(1837,6899861494274374975636),(1838,4746653355894328173782950527434919),(1839,481935743770910742),(1841,117660226895895),(1843,576519582350270481),(1844,810742502202146832),(1846,2951812344557387202574),(1847,2535548816574497813508442351271970),(1850,183623408468015),(1851,1103507265045233832),(1852,1396163716999208998),(1853,76473745560083579966652502),(1856,11806492703664571342873),(1857,119859250946183),(1858,777516413555760094553181634604),(1860,134702725259445),(1861,26391433494550),(1863,19193520150),(1865,1022435325195247754),(1866,16711983320),(1868,66524816007216),(1869,183623408033806),(1870,1099011913835569335),(1871,136351924822074),(1872,1067480117562171565),(1875,14942425704639981224002),(1876,1441218405574606873),(1877,9335079442970366541992),(1878,842274297670418578),(1880,15053106169082238533698),(1882,6863017558368784269427),(1883,127008761127081),(1886,102816284008587),(1887,282280555275775397087943393307),(1889,13208337187767973240879),(1890,13208337187768711438383),(1891,117658213883932),(1892,1058442681200550027),(1893,74962034757126900354998410),(1895,1914089222441812010),(1896,1040455773099180175),(1897,138548934844502),(1898,6604497364079528575018),(1900,14351864159359312551942),(1901,97315168198715),(1902,136905574113464),(1903,1121529912375124149),(1904,10134487054),(1905,133050571571281),(1907,1135035763588415581),(1908,1121529913381920857),(1909,8590688273),(1911,96768768655375),(1914,14351864157160289263626),(1915,921139219441970303187357696050),(1916,4722659249834464329753),(1917,9003105606937009922230),(1918,9298212957725321977899),(1919,139104933011676),(1921,11437823592292419944470),(1922,139102986379445),(1925,108816532174561988472799270),(1928,828762947891232815),(1929,2028404386283927211470834052063238),(1930,1026919682966642856),(1933,108203104088588605979025455),(1934,136902151151776),(1935,157234122432526),(1936,1053948423999258730),(1937,1116998822541009025),(1938,1022423230366228648),(1940,16643735641),(1945,981887535050621074),(1947,16979959925),(1948,138555109113945),(1949,139102919393461),(1950,136347495620631),(1951,1139539913844727977),(1954,136349106569308),(1955,1288077326143430681),(1956,9298095856989594681450),(1957,138552827412569),(1959,1135035764461404329),(1960,12953518225),(1961,1135035764461543593),(1963,981886983817609243),(1965,1040455771018895529),(1970,1914086472320417806),(1971,1288162541986045978),(1973,188030850195478),(1974,4722911475605000618009),(1976,69823878815973622005727400),(1977,842273747645841542),(1979,1135024762164027481),(1987,842273747377537158),(1988,1094492919300546707),(1990,8966144562047609274546),(1991,1116998269093503040),(1992,842273745968119942),(1994,1094498968694833299),(1999,66498447215172375098327184),(2001,133605830647955),(2004,1094498968694874259),(2005,1876176),(2011,76171514168239666928992430),(2014,1425423),(2015,981863892194385942),(2016,1558296054712647739),(2020,3948017612971301068825),(2022,157233853964305),(2025,116006866083914),(2026,136902151053472),(2027,601694174053664785226502627466),(2028,12765561280205943169039),(2029,9150639005139001679915),(2030,1094477526070435974),(2031,136354072633434),(2032,2312449740690701925361026809258002),(2034,981883686692724826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2048713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18fc24f81e512d1 0x41c0238b8d18e6 0x3c1ca857d00c2 0xb401f80430012) (w 0x10043ac85af0c36 0x2f2021c5111bae 0x353c28f80479242 0x2040058e83015a)) (q (w 0x94c04f807d02d6 0x78421184bb042a 0x18fc20480271a4e 0x18842be8a310982) (w 0x9c401f8301072a 0x16bc30d8043067e 0x14446eb84010eb2 0x3e7c023861680bf))) (q (q (w 0x149c0bc809d01d6 0x3ea4234803f054e 0xcfc00f862717ce 0x17c0d982530102) (w 0x16bc30d804304e2 0x14446eb84010eb2 0x54c0ef8d768087 0x17e6d380478646)) (q (w 0x3472030c1df16e1 0x2e3424d80611b06 0x5aa02fc19300be 0x5440aa882300e6) (w 0x57c42a81131272 0x1b2c48c867f0df2 0xd9456f407d848e 0x10c01f805e8143)))) (q (q (q (w 0x8bc0aa820280bf 0x94c12781430102 0x4fc0a8410f9b42 0x5ac04c8341026b) (w 0x3ac087806f0b4e 0x14446ee87a30662 0x3ea4021803f054e 0xbe4050805f003e)) (q (w 0x55c1a0410f85ee 0x9f4037816b0132 0x7c153826b0466 0x33fc3358d14838f) (w 0x71a0f8c8471a16 0x18c0a141c781d6 0x95c0e381f0841f 0x1444021803f021e))) (q (q (w 0x28402f8fa9003e 0x55c2d3816a821f 0x50c0a841f1803e 0x1de03d807702d6) (w 0x7c28882a703e2 0x1e8c7d480eb0142 0x2e342f8805f144e 0x7c6087803f0936)) (q (w 0x95210bc5110405 0x20410cca5b040e 0x1e8c0f886af042e 0x43c24d8a270be2) (w 0x28602f80430142 0x6fc0bb82071945 0x3ea44f48e190d5e 0x85c04080a100be))))) (q (q (q (q (w 0x10b47a2410f8086 0x33fc1ed8aec83e3 0x6fc0f88e45108e 0x123c6c8863d0d5e) (w 0x14446a784690862 0x85c040801f02d2 0x47441141f185d6 0x1d0c4d288310ea2)) (q (w 0x6fc65181f3040e 0x7c451387a31f7a 0x10c10b8081021e 0x1444050805f1f52) (w 0x23c41ed84d0821f 0x50a08ec8cf111e 0x50e1288155040e 0x20c441383d51045))) (q (q (w 0x7c6040809b134a 0x85e03b82690285 0x8ce74a848f144d 0x55c0b581f1042d) (w 0x85e00f8077037e 0x85c0e58e8302a9 0x8cc70c807780ee 0x7c01682a70a22)) (q (w 0x3ac08780a100be 0x1da10bcfa9007e 0xd540de4077803e 0x342c67f8d151bda) (w 0x85c03b88471c86 0xfc153810f01d6 0x7c7d48511005a 0x1ba03bc0a100be)))) (q (q (q (w 0x43e0df81f308a6 0x6841e48177129a 0x3af40e541bd8552 0x150c0de813d1c92) (w 0x1dc59182a9159e 0x14447d4805f0142 0x50c03a405f805a 0x367c01382a701d6)) (q (w 0x8bc00583e10c66 0x9ac22e84231946 0xc43c083010c42 0x14440c981c9039a) (w 0xc601f805f005a 0x20404c821900dd 0x13bc3378a2a80ef 0x1dc5be80a1823a))) (q (q (w 0x17c01880430a22 0x35c1e0817a827b 0x10c42f88ccf0016 0xc04310802d027a) (w 0x2e6209ec03f00be 0x37c24f8389077a 0x17c466780d71682 0x17c021802d0862)) (q (w 0x3e8c107413d827a 0x144403b82028287 0x4720bdc0310086 0x17cc09e851f1306) (w 0xc402f830100ee 0x1ce208ec5110086 0x198c46788f11672 0x18cc2e585a1023a)))))) (q (q (q (q (q (w 0x146413d842306ea 0x188402180770a22 0xc401f805f0602 0x1fdc59c8116823b) (w 0xbec33188eb10f2 0x28208bc27b06ea 0x45c6418429027a 0x1dc288802d023a)) (q (w 0x17c0bd8cad0086 0x2c62740778062 0x93c3598143045e 0x1dc037821904ce) (w 0xb41538511195a 0x17c01881930086 0x27a03bc17b007e 0x3e52050c00b001e))) (q (q (w 0x4fa069c0eb01a6 0x14440b581511f46 0x34c03b817b054e 0xc0431085a7007e) (w 0x5a203bc05f007e 0x59a08bc16b0d0a 0x8bc19681550b4e 0xa9c08b834b15f6)) (q (w 0x34c03b819300be 0x20c1a54117807e 0x16c45be40838336 0x9c6a7834b045a) (w 0x254c08b8e5b0106 0xfc06980770a22 0x1bc10282548107 0x233a08bc0810132)))) (q (q (q (w 0x4f6331811d9b2a 0x146209fc2ff13b1 0x33b409e813f0846 0x4fe0cd80271b0a) (w 0x44c09f81170d4d 0x1444021803f0106 0x3baa018c0770062 0x23c477387cf0cc6)) (q (w 0x231c1d0855c80ef 0xec441788a71186 0x13cc3bd841f018e 0x19fc04489fd0f2a) (w 0x198c4a789890e3a 0x20c6418b7c8107 0x36143d640838cc6 0x9c474d8da7131e))) (q (q (w 0x211c08e87d50112 0x9c420486f4818f 0x10a47348c830f8e 0x31c33180830846) (w 0x289c1ec407780ee 0x28ac03784310102 0x198c1ed8cfd15da 0x211c67f8e4301e6)) (q (w 0x33e2041cb811c8a 0x26943ed881f0cc6 0x94c6d08081013a 0x369c5c640c784de) (w 0x1fc41ed8aed0862 0x273412b89730fd2 0x1444331894f0cfe 0x13046c241178132))))) (q (q (q (q (w 0x3cc67e811d804e 0x19fc1f8413f8fee 0x198c08b894f0fde 0xa0c6d34117827e) (w 0xf6c5768431171a 0x45c435887310f2 0xfc063806f0a22 0x17c01880830416)) (q (w 0x31e288802d0086 0x21ac43c8cdd0f79 0x45c03b806e827f 0xfc04180c7027e) (w 0x17c2888043005a 0x77c68e40778062 0x108c5cc408383c6 0x38643bd83910a7e))) (q (q (w 0x1dc041884719fe 0x1de01880430a22 0x223c43c899d0fed 0x146a063c8cf0107) (w 0x9c4366806f0132 0x4746d3865f04ae 0xf6c7e98cce822f 0x45c7228013108e)) (q (w 0x45c67f83010a86 0xc403b83010c42 0xfc288804300be 0x28043d84031805a) (w 0x333c33384310db6 0x4c67f8d0b1bda 0x1bc43f040139c8a 0x49c021c863111a)))) (q (q (q (w 0x26a4500891109aa 0x1fd202fc3db0db6 0x1ec439f86a917fe 0x199c50a888d024e) (w 0x3f846a1405f80be 0x145c27584ed131e 0x3cc4838e5f0d4a 0x285444688dd0fea)) (q (w 0x1de0608a250cce 0x94437483f70141 0x2a2c18c411784e2 0x244408b806f0086) (w 0x1dc36d89a9150a 0x10c4667800f043a 0x10aa021c5d300be 0x23bc33389a91222))) (q (q (w 0x3082021c04310e6 0x233433389a91222 0xa9c23f804310d6 0x4c28885d30052) (w 0x14442e98029007e 0xb401883010c0e 0x4e01882a71c0e 0x16e40e38ac71451)) (q (w 0xb401f82a70326 0x2422021cfa90062 0x26b433f809907ce 0x3b4211801f00de) (w 0x28a40f181ed05ee 0x164a02fc5cd0b96 0x316203bc3950976 0xd020a1c01f0662))))))) (q (q (q (q (q (q (w 0x7c15380991f3e 0x17c2db814300ee 0xfc18d806f01a6 0x174c0188029005a) (w 0x17e00980430a22 0x264069840f0681 0x9c4141806f02d6 0x7c018803f054e)) (q (w 0xa402f81430086 0x10c28885d30062 0x2b4c3d1405f8026 0x17c4fa86070902) (w 0xfc15380130086 0x14442e980310052 0x4e01882a714e2 0x10e01882a70cb1))) (q (q (w 0x2f8a02fc2bd10c5 0xa400981698802 0x4e28880310ba6 0xc40bdc2a71dfd) (w 0x71e04c8860837b 0x4c10585111e65 0xe540228f9e8393 0x196c022c1930b6e)) (q (w 0x77c0f385a4842f 0xf6c54141e784da 0x253c33389d9119a 0x108c10cc15f0cfe) (w 0x7ac01d80810b9e 0x79c1ba81e103da 0x63410b8abf02ca 0x196c1a489eb0226)))) (q (q (q (w 0xfc15380d30392 0x14442e980310052 0x126c0de80130416 0xee02185e50932) (w 0x179401d89330a1d 0xee009849b0086 0x16dc25d83bd085d 0xfc021c5cb0b9e)) (q (w 0xc428885d30052 0x26408982188393 0x173c10d84230696 0xa46af806f02d2) (w 0x6f400985110ba6 0x41c0e4849f0062 0x127c0098adf0416 0x72424f84330392))) (q (q (w 0xa9c0f281ed0cb6 0x2b7c0c9820b0062 0x37da0e4c0130076 0x64c10d834b008a) (w 0xdd4129865b02d2 0x174c0188029054e 0x34c24e81c90a22 0xbc01a8009007e)) (q (w 0x82c01d8adf020e 0xf4459840358026 0x174c014803f0b8a 0x196c01681bd0a22) (w 0xac24e82a70062 0x4c1058adf020e 0xae01d803503d2 0x9c41ca857d0085))))) (q (q (q (q (w 0xa4153865b0b6e 0x127c28885d30062 0xae01f803b0056 0xd63f780a70fbd) (w 0x1eac43b84b91251 0xd6013843d006a 0xa24015806f16be 0x2b7c2f485f30be2)) (q (w 0x72401681bd0026 0x9c4518402b8076 0xac0de803f0986 0xfc51884c28077) (w 0xd201fc02b037a 0xec037803f0502 0x17a456f82890be6 0xb4015848f0be2))) (q (q (w 0xd1a015c1bd0026 0x2fc3d1403b9e2a 0x17cc01a403b8076 0xcb403783750cb2) (w 0x2ef201ac2890552 0x390c5c086670972 0x3842f98ded0286 0xd601d80350bd6)) (q (w 0xaa432d82350b7d 0xd45f080e1040a 0xa400981bd0056 0x14442e9802d0062) (w 0x5ac0ab4013854e 0x44c4df402981d6 0x384c3c08d850696 0xa9c00985e30cb2)))) (q (q (q (w 0x2d45dd8c828057 0x1e44014402d87b6 0x16d41fe840300d6 0xca431e8c73097a) (w 0x1746e740298a22 0x16bc11c85cd0b3a 0x14f4288802904f6 0xd2c15482ad1c26)) (q (w 0xa9c00985e30056 0xca413d8b0e8053 0x2dec76e856d097a 0x384c01580290a5e) (w 0xa600985e30552 0xae43c87ab0fed 0xc6496877b1e51 0x108c1ba843d0056))) (q (q (w 0xeec2e68d85065a 0x8341188f150a5e 0xa24709853d0052 0x4c2f186590552) (w 0x384c3d08029854e 0x3c541dd402b8026 0xa429e83470462 0x4c015852f1c26)) (q (w 0x36140d389be8057 0x3841a481130056 0x4c1538e130052 0xae2a983e08053) (w 0x14f4145808112be 0x4c2978e130052 0x1efa01ac5111a9e 0x1ef43d987cf1f92)))))) (q (q (q (q (q (w 0x399c09388888077 0x2eea01dc03b16ba 0x320c1ed8dbb1672 0xfe01d8ee709de) (w 0x1c0c038803d0745 0x12dc3a489df0d0e 0x14841ef83d709ea 0x1d1474d841f0a3e)) (q (w 0x1a9434f868b131e 0x1fa47e684290112 0x2324467886b0f8e 0x87c01f88a71186) (w 0x2eec3ea403d8a8a 0x4f43318dbb1672 0xd40a280c3007a 0xa4288847f0a5e))) (q (q (w 0xd60098e13003e 0xd401ec52d00d1 0x7c0098e1304ce 0x7f46f840358a22) (w 0x1141fa876e808b 0x2a9c656803e808b 0x7c44780990cc6 0xec656804e80bb)) (q (w 0x23c477380990cc6 0x7c1b3805d008a 0x2643318a2a8077 0xec022c8cf0cde) (w 0x218a01dc01f0a46 0x253c4a1867f081a 0x1a8a02ec01f009f 0x21e442a81ab1982)))) (q (q (q (w 0x172c2b1866311d6 0x11402e85af04f6 0x14b4288801f0132 0x144401a806f0076) (w 0xa40098e130a46 0x3bfc11a82d8806b 0xa9c00f80350cb6 0xb201ac0131c26)) (q (w 0x21ec44a889d024e 0xb4478403b804e 0x233202ec8cf1672 0x22541aa83bb03f2) (w 0xb2034c86b1102 0x2222016ce671c12 0x1d1c01d802d1b26 0x9c03484ef0a3e))) (q (q (w 0xb62d8802700ba 0x28044ed86510d85 0x2f45538a1b0d42 0xee0138d4f06a6) (w 0x2b202ec26b1c25 0x204050803b17be 0x1684227823704a2 0xb601e852f005a)) (q (w 0x1760b58e1300ba 0x21ac3f482fd1129 0xfe04c8027007e 0x1a626789430089) (w 0x264034852d007d 0x4c288805d00de 0xfe01a80270052 0x9c04c804f0089))))) (q (q (q (q (w 0xa42888035008b 0x174016806e80bb 0x14440b5803f04ae 0xd401480131c26) (w 0x34405885ce805b 0x8dc2d082a70076 0x9440f88d6d0aa6 0x32640148035089e)) (q (w 0x384c134803d0a5e 0xee288802d0026 0x36840bc80b101a1 0x1ec2a985c71942) (w 0x326410185cb0b9a 0x107201fc2690a5e 0xec01f405d983a 0x9a401e8029054e))) (q (q (w 0x1444009802d1c26 0x20401582528077 0x9a401e852f0076 0x4c288802d1c26) (w 0xb604c804e8057 0x1444015804500dd 0x14ba015c0350052 0x1fa201dc2a709fe)) (q (w 0x1bc04c8163009e 0x218c0008872807b 0x1bc04c803d10d6 0x11625c8668807f) (w 0x244425c8f370c59 0x21da035c0271352 0x1ac44688cd133a 0x1be407c406b804e)))) (q (q (q (w 0x26a434181a5132a 0xf6c74c8127003a 0x1f643f287e10fea 0x1fac3f187e90fbe) (w 0xec296806b0fe2 0x3bfc013843d0a46 0xd401580131c26 0x7628882a70052)) (q (w 0x8d4297856715ad 0x3b432d80270b66 0x2ac432c85e305ea 0x17f2015c2a71dfe) (w 0x1fdc1ea866b04ae 0xee3f187e90fc2 0x22403782690fa9 0x3d246dd406b8132))) (q (q (w 0x19ac03589d90846 0x1ba035c257024e 0xf4c03580490b1a 0x1efa035c5830586) (w 0x147c21184290f22 0x57c55089a280e3 0x1aa4747809901e2 0x17f403c87c680f7)) (q (w 0x1e60af89fd0132 0x1afc36b82991d09 0x3c43368675191a 0x87c12b85fd02c2) (w 0x324408f81230b06 0x225403c8bf706aa 0x229c46188cf1102 0x19fc34186f9105e)))))))) (q (q (q (q (q (q (q (w 0x9c32f8681129e 0x250c03585fc80f3 0x13bc038406b804e 0x1a0c3a2806b111e) (w 0x174c01d8079004e 0x14bc288802b05ae 0x2cec190806e8077 0x212c46688ef03f6)) (q (w 0x9c1aa85450ba6 0x3bbc39c406b85ae 0x1bc09381c104d6 0x1ac0248895113a) (w 0x2a417d8ed480d7 0x3684127833d03e6 0x2e8a038c1c104d6 0x198403cc5a7097a))) (q (q (w 0x22541aa807100de 0x144403584ef0c02 0x21403c87be80d7 0x1ac4408889111a) (w 0x1ae29680270a22 0x1bc750826b0775 0x174c03586d511ee 0x14b42a282d70a22)) (q (w 0x1c6135856680d7 0x1be417a869f0bfd 0x1fa43698ea90512 0x1241aa80010a9a) (w 0x1ea000c2d70daa 0x12342a6874f06b6 0x220c3f08e9f09de 0x188c440882110fa)))) (q (q (q (w 0x3b9c04c800080f3 0x1b5403c83550a9a 0x2ac4038806f0092 0x9c2e9806b0c46) (w 0x1444296854505ae 0xd400e802b0076 0x60098e130052 0x3a4c17c8fd7049d)) (q (w 0x9bc00981b30dc6 0x9bc6ae401d8002 0xae1e183ac8053 0xac24f8a8d0985) (w 0x3b8413780290656 0x20456386550c1a 0xa9c12782530b22 0x113400e852d004e))) (q (q (w 0x3b240098029031a 0x34fa015c00104de 0x4137802b03c6 0x173c2c886e88057) (w 0x2f7424f40358b9a 0x24b43bd84a11672 0x11c4304843c8077 0x233c440889508fa)) (q (w 0xa9c496803b0942 0x1a0c37c80e9089a 0xe2c1d680270a22 0x4c29e826f00ee) (w 0x155a01dc0010052 0xec03a406b897a 0x37c24f80d50e62 0x63422680270a22))))) (q (q (q (q (w 0xa41c583ad0056 0x2e4403b80350846 0x74009852d0a7a 0x2d04000826f1d92) (w 0x14b401380350846 0x9bc7648013003a 0x2b4c38a401d8002 0xa9c3038ac700d6)) (q (w 0xae00080130a7a 0x22543e08e4710f5 0x31f4451403b804e 0xcf42c8828e80e3) (w 0x1d613881b317ce 0xc1c3bd84711101 0x252c09f860110aa 0x1be433f84a1093e))) (q (q (w 0x1a0c4a7892d16fa 0x1de01382a70a22 0xec6af80330426 0x84c2ca809f0102) (w 0x14441278da104a6 0x3b457a82e880f3 0x1ee14485e7093e 0x1cc42f6849b00ed)) (q (w 0x2041e2813f00f6 0x45c128842f17be 0x18842c8858f0b5a 0x34fc2e5896900e2) (w 0x1e40d081e3036a 0xd46b4853d0a22 0x14b4000827100ea 0x124200ec01d0026)))) (q (q (q (w 0x4c2bd802b07da 0x1de00082710326 0xd403b84230039 0x14b4000827100ea) (w 0x24ac30b401d8026 0x24b40188f3880eb 0x34fc03bc0270063 0x19bc3bd867080f3)) (q (w 0x15f40e1807680f7 0x4c296800100f2 0x3ca41ea8f3880ef 0x178c539803080f3) (w 0x79429680270362 0x1c403d890c810b 0x21421e8c5d004e 0x144403b82570132))) (q (q (w 0x1bc0098001054e 0x1c342ce4077803a 0x17241a4893d0226 0x178c63985ad00d2) (w 0xa0c31d863f0132 0x14f4288825703ca 0x1ac2bd80130a5a 0x127a015c02b0002)) (q (w 0x2b541de85e11dc2 0x16b404c8c73072a 0x14f401585cf0b96 0x740378013004e) (w 0x1dc000806b0af6 0xac02385268057 0x6da015c00100ee 0x11e2bd81810b5a)))))) (q (q (q (q (q (w 0x15a46dd83550db9 0x383404c80ed121a 0x95c0f2828300c2 0x78c0f68f1080d3) (w 0x14b401380690b9e 0x740378049030a 0x40158423008e 0x1722023c0130a7a)) (q (w 0x127a034c5cd03d2 0x12844818aa311f6 0x19bc3388b971352 0xe5422384db01da) (w 0x14442b1857b0afa 0x14b4013853d0a46 0x4c0c2801d00de 0x108c03480470b5a))) (q (q (w 0x1d200ec0010056 0x31cc31f4047804e 0x173c0f28283008e 0x61403485ad003a) (w 0x14f4288802b0846 0x3d3a00ec0130002 0x18417c85e30cb2 0x7429781bb054e)) (q (w 0x2842015c0010026 0x40dd802b093a 0xae009801d0a5e 0x21ac4398b3b10c5) (w 0x253c33f890e808f 0x14f43328fbc80d3 0x400e80130a5e 0x19642f18bac80d7)))) (q (q (q (w 0x185c013892a80ef 0xa0c2af84951b32 0x14447a781e503be 0x1962042c571004e) (w 0x21401380690bc6 0x74009852f054e 0xf2034c06b0002 0x1bc0348047004e)) (q (w 0xac000853d0cca 0x74009852f0a8a 0x86200ec5d30a22 0x26401f866719c2) (w 0x108c03b801f00de 0x15145948665153a 0x14442e9852f1e9e 0xa040c9853d054e))) (q (q (w 0x7400980010982 0xf657787788057 0xc201fc281030a 0xdd40f685cf0846) (w 0x42608281023a 0x4c29e803f003a 0x6015801d0002 0x274c168849b0bd9)) (q (w 0x4e00082a11c62 0x2d4451581250aa1 0x76079899d168a 0xdd42918ec51411) (w 0x123c2b18a050bd2 0x5ec76f8ab710f2 0x23da015c6630002 0x1d7c015403f8cb2))))) (q (q (q (q (w 0x3cc48386a9064a 0x5ec43c87f7111e 0x198c00082a7007e 0x183c47b402b8cce) (w 0xac46740478c16 0x5ec76f848f1892 0x198c3338047007e 0xae00082a70a22)) (q (w 0x2b6c3ea8165102d 0xddc59c80f3162a 0x12842478c490fee 0x3b7c19288cf10f2) (w 0xac000851102f6 0x174c186801c80d3 0x1fdc45888cf056e 0x1a401f865910f2))) (q (q (w 0xac00082a70a22 0x36ec0b28d4e807f 0x3ce4186891f069e 0x11c43c83770fee) (w 0x17cc30582d10c1e 0xfe0008511007e 0x3d42023c64300e9 0x1444305804705a2)) (q (w 0x11e000803f0056 0x1f4c3a786a91f99 0xd7a034c7f50c2e 0xb2440a85ed0862) (w 0xa141bc837502ca 0x233443b87f500d2 0x25646a740698c86 0x1ae32184b915ce)))) (q (q (q (w 0x1f5c2f6843117f1 0x30c41ba81650592 0x1fa44a7873d050a 0x190c03a806900d6) (w 0x353c0b28fbe80d3 0x2e5c573866f1102 0x12842478c4906ee 0x14440348edf064a)) (q (w 0xfc321802b0002 0x26c4238402b808e 0x233c440830505c2 0x21ac44a87e90cde) (w 0x16c1078154807f 0xfe288803e808f 0x16e43c8d9310c5 0x3f644a1406992ca))) (q (q (w 0x21ec03884ef00d7 0x2232038c0271146 0x1c403488f71b26 0xa5c4d48a01132a) (w 0x2e5c0634069804e 0xfc034863d0942 0x2bf401580270a22 0xa8c1668289054e)) (q (w 0x1c201fc0010592 0x1cea034c2971402 0x1a0c37c804f1366 0x3a64335888c809f) (w 0x128431e804e80e3 0xb341648027172e 0x2bf41518069007e 0x144401582a70002))))))) (q (q (q (q (q (q (w 0x21544d980fc809f 0x13c45888e1111e 0xa8c034803f02de 0x1444153800115fa) (w 0xac013894f0cfe 0xa8c034829700b6 0xac153800115fa 0xc146e6403f8a22)) (q (w 0x233c44083550fd2 0x144401f886b112a 0xa8c1538afd0056 0x2c64337403f8002) (w 0x233a027c15f0826 0x2df4209804f09a6 0x253c33f815f168a 0x16e02a87f6809f))) (q (q (w 0xc427784230a2a 0x18045a286830cde 0x44c14b8a01009e 0xac013803f0692) (w 0x1444153800115fa 0x1a46f9889480d3 0x9c14b8a01009e 0x2bf408985110056)) (q (w 0xfc0008349054e 0x1ec22d84d4809f 0x2d14500867f0cde 0x31242188297129e) (w 0x9c1a48113009e 0xac1538afd007e 0x20a027c5110002 0xac013804f09de)))) (q (q (q (w 0x1a6153800115fa 0x22041aa8e810fd1 0x9c4358895119e 0x401582a715fa) (w 0xd203ac04f0a22 0x22243df852d04ee 0x10c47e087fb0852 0x2df421185eb0bda)) (q (w 0x1de2b281da806b 0x1c4258862b0452 0x17c44687b90c96 0x2084431887d111e) (w 0x182c035802710f6 0x1e4c3a282b70be6 0x2b9c5be83b50d06 0xb4037405f804e))) (q (q (w 0x1d4034805f006a 0x1a0c50089db0df2 0x2bf401f8027052e 0x13c000802b054e) (w 0x4bc0878fdc8057 0x6840ce8199032a 0xac150849b05f2 0x11c442a402d8002)) (q (w 0x14743a787010d52 0x9dc764403580f2 0x2640378c9b0322 0xbec2268a87006a) (w 0xb4432c85eb0a5e 0xa9c150849b05ea 0x11a4000848f0eea 0x16a01ac5110056))))) (q (q (q (q (w 0x108c28a89290c92 0x18043418dcd0062 0xb4432c82fb006a 0xa9c150849b05ea) (w 0x11a4000848f0eea 0x228a018c5110056 0x144401888951f1e 0x19642478775003e)) (q (w 0xa8424d82f505a2 0xc615380010056 0x173c12b809900f9 0x154c03780490976) (w 0x14440188013038a 0x111c226801f033a 0x196417c81a1059e 0xbd416885eb054e))) (q (q (w 0x401582a10936 0xb409a816b005a 0xb3c226801f0a22 0xac150849b05ea) (w 0x1aba016c2a70002 0xb442f580130a5a 0x126c17a802d1e66 0x1134000802b0542)) (q (w 0x262437740138a22 0x185c01d8a1b1ca2 0x353c0098031150e 0xb4432c802d1e66) (w 0x126c226877505ea 0x11a41538511091e 0xac00f80010542 0x1d3c35486fe8027)))) (q (q (q (w 0xb60b58617026a 0x3a7c79c811901c5 0x1d1428e8d371e52 0x353c37f86a10d3e) (w 0x1cc63781548063 0x3b4749802d0062 0x183c7c482f51d5a 0x2e242f882d105a6)) (q (w 0x11a415080130bda 0xa9c000802b003e 0x9c422840018a22 0x165c227859e8027) (w 0xb61398aba8057 0xc6020801f0035 0x3ac201ac5630d79 0xee28e8521084e))) (q (q (w 0x194464582290ce5 0xfe1b7836d03ae 0x2532020c3b5044d 0x1e22027c4430436) (w 0x39447ab405b84e2 0x22b400e87f280bf 0x118200ec8751196 0x152034c0810132)) (q (w 0xa0454e406b895e 0x26545e28e3a80e3 0xc1444a40738d46 0x3a0444f40758fd2) (w 0x2046d2806e80f3 0x253c33f8a2b1d1e 0x1f60dd801480f7 0x2bfa041c01f1561)))))) (q (q (q (q (q (w 0x274a042c3bb080e 0x3c92053c2ab01aa 0x3bec31e40ad9ea6 0x2f63318b2c816b) (w 0x10a40448f650d49 0x2ff45f140bf95d2 0x21c4d140c78b56 0x34e45687d101a3)) (q (w 0x22f2068c25f01a1 0x26e475540df9ece 0xbe40f68e1681c7 0x197a074c53f05ee) (w 0xa4419840eb81a2 0x199c3318f2081f3 0x9ac12740fd804e 0x118a083c1bf040a))) (q (q (w 0x384c678410f8872 0x2acc31f41179c32 0x3cc483411d8af6 0x5d46f88838825f) (w 0x9d4051413582e2 0x4fe6488f12827b 0x23520a1cd9d0c09 0x55e0f9815581e6)) (q (w 0x7c43a89ef19f9 0x21d20b1c85d0796 0x5963f9801f17a6 0x11941db842500ed) (w 0x2db449682c7044a 0x2f5c5ea8ba91252 0xc5c01388ad107a 0x1de3f984b9113e)))) (q (q (q (w 0x217428886bb1179 0x5a63f98163004e 0xaec171823d077d 0x2f5c12c825d06c6) (w 0x23b432f86e51b12 0xccc32d85a10b56 0x13c427488d9107a 0x217418284ef11ea)) (q (w 0x5e60b18027113e 0x222c0b180271339 0xaec171417982f2 0x1c3c47386790356) (w 0x95c12c825d15fe 0x12dc4ca8423084a 0x36245eb88f30966 0x1dc57389a916fa))) (q (q (w 0xc1446c88ad107a 0x9c44f87f310ba 0x1fcc465817902c6 0x2e843a4417982d2) (w 0x1c942e8417b891a 0x184c5fd41818b72 0x60421184bb16fa 0x95c12e817b11ea)) (q (w 0xc8c1b88d2f1816 0x22b441e82fb063a 0x227c42e88db11b2 0x1a0c37c894f1312) (w 0x3afa0bdc163004e 0x35ec2598d9d096e 0x13a4476851d0ff6 0x14c46ed865b1a0a))))) (q (q (q (q (w 0x236460580cf0b72 0x1dc479817b0e7a 0x9c4a789890f72 0x232c0bc887502c6) (w 0x371a067c7f302d2 0xefc45e856b047a 0x1ac42d081b70ec2 0x109c47385d1180a)) (q (w 0x2d1c25d84e909d6 0x23b43098ae7125a 0x34fc31d84a10a56 0x2364456857b02a6) (w 0x1ee44d48aa311b6 0x23cc013894f1312 0x227c42e825d04ae 0xc641b1418182c6))) (q (q (w 0x10ec57388ed09e2 0x251c30a85a90942 0x20f40c080cf056e 0x5ec3d68a7d11b2) (w 0x26243dc807711e6 0x5e443a8027129e 0x23d43f981691196 0x217412e825904ae)) (q (w 0x2552067c163113e 0x1d24573892d09d6 0xdb41878c930cf2 0x20f412c825d019e) (w 0x1a0c37c88d9115a 0x21744a789890f72 0x5a4465889f0fe6 0x90a067c163004e)))) (q (q (q (w 0xd44110888b0c82 0x6060b1889f10ba 0x24b427584270e1d 0x26243dc874915ce) (w 0x6044824185929e 0x26bc44f885d04b2 0x6060b180270f5a 0xdc46978ba1019d)) (q (w 0x1be441e8679061e 0x22b446c81850d06 0x26243dc817b0302 0x23cc4658027129e) (w 0x5a40bc887500ee 0x1de0b1889f0fe6 0x33e12e83131751 0x1fcc013885d00ee))) (q (q (w 0x197a03bc163113e 0x9c46c883d01a6 0x58c44f87d104be 0x135203bc07710ba) (w 0x1cf40908b450192 0x12a424540c9929e 0x1a7402040d3873a 0x253c28580b717ae)) (q (w 0xcdc14d404189f2 0xb9402882c70032 0x25cc378815d0222 0x12e445680f3061a) (w 0x94c653816c8033 0x227c1aa8736816f 0x4441e581648223 0x1d0415f41118796))))))))) (q (q (q (q (q (q (q (q (w 0x5f42e1887502c7 0x227c138826b1816 0x19720b2c07704ea 0xc5c47986150af2) (w 0x5940b188db0fe6 0x28745d4817d10ea 0x9ac138889f1816 0x1dc199825704ea)) (q (w 0x59605585cc82c7 0x144406f41699866 0x253c33f83bf1196 0x5a42d085ab11da) (w 0x44447a873702c6 0x264206fc88b0796 0xefc27484ef0b42 0xf2c28888cb1af6))) (q (q (w 0x1b6c5a28a0106ba 0x7cc06f821311da 0x1f4206fc3cb00ee 0x57c4fe8081193a) (w 0xf2c03b894f0cfe 0x16842e640df81be 0x2944719863c8223 0x39c16582d305ea)) (q (w 0xc5c43a815111e6 0x2ea46c4816b05f6 0x39e3f983cb06ce 0x227c00f8fcd10e9) (w 0xf2c4a7867f0fe6 0xf2c7718b7c82a3 0x77c00a833882c7 0x51c40980e71816)))) (q (q (q (w 0x21d4479816309d2 0x2ea46c482fb062e 0x1dc0528151120a 0x1fcc06f81130796) (w 0x9dc3e840e784ae 0x752073c07701ce 0x21d447989470252 0xf2c5d48d89062e)) (q (w 0x12844a388f282a3 0x5ae1e58ae717aa 0x1160ea804511e5 0x367445e85110039) (w 0x1142748ae702d6 0x39c3f9815106d2 0x23ca00ec3cb056e 0x7c01688750032))) (q (q (w 0x265433f801d113e 0x26a44a789110d22 0x663f983cb00ee 0x58c1ba84e91e09) (w 0x39c00e8019113e 0x14440a188bc8033 0x1f440b184ef1196 0x144096401d8796)) (q (w 0x367407a84891456 0x144444f88bd06aa 0x13d440988cb0186 0x1fcc03b814709de) (w 0x741e589a91376 0x444493404581be 0x2f5421183b5084a 0x23d40228b7d15ce))))) (q (q (q (q (w 0x22b4341879f0032 0x6607383cb11b2 0xed425983f910b5 0x2b9c5ea864f0ca2) (w 0x1e7c3f988ad16fa 0x2d2a022c3cb0d06 0x3d44968a2b082a 0x232c28888bd1b3a)) (q (w 0x1fcc1e5804509de 0x6415b88f5008b 0xdd4754889e8223 0x4b60ea8f0511e6) (w 0x23cc43a802d00f1 0x13a45ea816302d6 0x44434186f9025a 0x1fcc1e580770032))) (q (q (w 0x2044af401981ce 0xdd443a81e112e6 0xb603b88db003e 0x12e403cc4e90cd1) (w 0x4463f98bd5062e 0x25cc6c483051595 0x23cc401887501e6 0x19fc016889f0222)) (q (w 0x1dc4d4894f132a 0x302c07387f30796 0x254401641118032 0x302c07387f30796) (w 0xc145a8402d8032 0x3e1c144887501e6 0x112073c0770692 0x39c44583551922)))) (q (q (q (w 0x1a0c00e86f90052 0x37c08983cb00ee 0x23d400c8c0b0fe6 0x66016889f0222) (w 0x49c465851106b9 0x1dc00c8d111116 0x67c0d2401d81be 0x1c9c0a0839d082e)) (q (w 0x23b40f98c890eaa 0x28ac2fe8069012a 0x20f44d489bb003a 0x22f408f83cb115a) (w 0x222c09388cb0a22 0x37c03b80191a22 0x6603b801904d6 0x269a00ec83f0e91))) (q (q (w 0x8941da84b1058e 0x24441b68b6d0c56 0xa634186f91352 0x1ba2016c03d0119) (w 0x34d468a403d8b86 0x11cc1e3826b1c62 0x704127801f1132 0x49c5ed40458426)) (q (w 0x286203bc8950a12 0x3b400f802707d2 0xdf2073c9d301bf 0x228427384e91246) (w 0x9c6908e3d0b2a 0x224c10480ed1c62 0x35406c81c10152 0x274c0738215104e)))))) (q (q (q (q (q (w 0x38f476840d5803e 0x224c0e084af1142 0x280c03b4111803e 0x11443d80d50222) (w 0x2a410480ed1c62 0x209c3f180d90382 0x7c4e980e7042a 0x141428440778102)) (q (w 0x224c3f184af112a 0x22413b87c08223 0x2284579811101aa 0x794233831d05a2) (w 0x209c06c807704a6 0x39c10482150152 0x11443d81c11132 0x38c44e980ed003e))) (q (q (w 0x38f47b688a080ef 0x15843f188930ac6 0xbc64d8d2d0abe 0xbec03b8009006e) (w 0x7c01389d31c62 0x191a004c0450382 0x7c13b87c10112 0x70463288271abe)) (q (w 0x285a03bc01f008a 0x1840f682530612 0xa7c06b8da30662 0x2402281c1003e) (w 0x319448e807681ab 0x224c02281c101aa 0x93a03bc623003e 0x35668a82090026)))) (q (q (q (w 0x226414f8da30646 0x228402280090382 0xad206bc01f00ee 0x1dc45080d711ca) (w 0x7c02280090382 0x1dcc59b80d480ef 0x1dc25084af1142 0x224c00481c11132)) (q (w 0x7c42687e3003e 0x356c0f68dc480ef 0x70400f8567049e 0x345411a89f681ab) (w 0xa8406a81e91e2a 0x7c44c8d250a5a 0x166a06bc0090382 0xa7c0c880670b86))) (q (q (w 0x25f41d78e2d0f46 0xce4004801f1132 0x19e50c804501ae 0x228c0b085f51ca9) (w 0x3b4472843b1142 0x1e8c14f82cd18ca 0x2414481c11132 0x7c02280d70032)) (q (w 0x19c291826b0102 0x11406b83391432 0xa7c5348c6480cf 0xce403382151e2a) (w 0x1140e0801f1132 0x1332033c0d70012 0x1b6c5a18e3f14a6 0x285c2888397112a))))) (q (q (q (q (w 0x1e8c32681ed0a46 0xb240f982090102 0x19c2b3824f04a6 0xa2406b801900ee) (w 0x9c022887b0012 0x7c42681c11132 0x10842888d1e8013 0x2444e81c11a42)) (q (w 0x7c4268a7f072e 0x20401387ad131e 0x7c004852b19de 0x9dc3ca87c0808b) (w 0x3c63280ed00cf 0x9c022825314b6 0x7c42680090382 0x33347ad8d5e801f))) (q (q (w 0x8141a28e1701d2 0x25f40e08899001e 0x7c42680090a56 0x345c5e38190801f) (w 0x3b2a022c01f0422 0x19c6d04077803e 0x114076802700ee 0x274c71880370c9a)) (q (w 0x242958a7f001e 0xde00f884d0382 0xc7478a83e904a5 0x3b40e08899004e) (w 0x3c718864d13a6 0x7c42680090a56 0x213406f800f806e 0xb240094037803e)))) (q (q (q (w 0x93c01b8cd513a6 0x21340e08899001e 0x448e400f803e 0x1c3a017c02f013e) (w 0x322425684a507ae 0x224c5a18b6d034a 0x371429180170002 0x4c12780d503e6)) (q (w 0x274c43d82890592 0x158c0f6802f0a1e 0x22444128899004e 0x3c004889d112e) (w 0x7c450884d0382 0x11c1a9402f85f6 0x274c48e82a70a22 0x2b0c00882a1059e))) (q (q (w 0x3684032806304d6 0x285c019809f0c4e 0x2840048899005e 0x7c42681c1001e) (w 0x159c15080128023 0x2bc46b0402f9c62 0xc8c08b898504d6 0x226401780110402)) (q (w 0x7c007884d0382 0x10a425c87168023 0x22843e0801f004e 0x274c07687e30402) (w 0x8b41388d150542 0x70400882531432 0x297400f884d001e 0x9dc4264011803e))))))) (q (q (q (q (q (q (w 0x1da01bc011003e 0xeea022c01f14b2 0x159c022831d089e 0x3c4138009014e) (w 0x32640e0824f1b42 0x7c4268011006e 0x3a742578c52808b 0x1141918d711142)) (q (w 0x2a406c88930fc6 0xbec41382ab13a6 0x159c1278da11932 0x240078011006e) (w 0x7c013884d0382 0x3e265841c8013 0x11c2008c71b1a85 0xd2a01bc35517ea))) (q (q (w 0x13b44ef4045889e 0x1bb43fa404789d6 0x19633187f70cce 0x19e2958eb70659) (w 0x2c40b381370431 0x7b42e585cf0846 0x412582d1065a 0x2ad436c8379003e)) (q (w 0x44c040837513c6 0x15da03bcd0f068a 0x275c50986c9073a 0x2e3c4f186d910c2) (w 0xbec000801b0512 0x258c019801f06ea 0x20403b83491a7a 0x278c55a8d0f0422)))) (q (q (q (w 0xd1413086028067 0x1de4f181ad03c2 0x403b803304a5 0x9d41ba8ab51a1e) (w 0x29141ac8f048067 0x28409b8d4a80ef 0x94c058851302ce 0x34340f681e10b9e)) (q (w 0x9d41ba837900ee 0x1de01989e3003e 0xcc03b82050121 0x7c11f4033803e) (w 0x7cc4ca8f0280ef 0x6ac0b086970d46 0x7c16a40918132 0x1bc5128cfc813f))) (q (q (w 0x1ccc35483f08143 0x1bc050839d0916 0x7c00d86ed1b1a 0x1fba050c09f0066) (w 0xcc03780a10122 0x36345a940a1813e 0x1bb450a809f0036 0x27e00f80a110e2)) (q (w 0x3a6c20886670a41 0x1a9434f898f0e8a 0x275c16a8ae90d92 0x1f7c37688770036) (w 0xcc00f88490116 0x180a045c01f0f7a 0xdd4211809700e2 0x1a7c3a282850a42))))) (q (q (q (q (w 0x22c50a82d51d1e 0x7c00d89d71092 0x27c37680770066 0xfec1dc8bac80e3) (w 0xdd417d81e103da 0xdd2050c27f0117 0x2843018285012e 0xcc00d8d8d05aa)) (q (w 0x27c00f86ed00ee 0x53c46640a180e2 0x21c48d40a78fa6 0x3563f487b31706) (w 0x35467e8667014d 0x6c0b3806f00da 0x3634050801f0066 0x1b619780190dda))) (q (q (w 0x1b430182810115 0x7c03b80330036 0x1bb46c6809f00e2 0x25a036c01f05aa) (w 0x1bb400f8abf0066 0x3f6a036c06d06ee 0x1bb43e940718dda 0x1bc03888d50cce)) (q (w 0x1c43318efc80ef 0x7fa038c23b004e 0x68c0d48295051a 0x211a045c2e705ca) (w 0x3f5478e80978cc6 0x27e01388ff0dda 0xde469a81e50c05 0x23fc04f8d8506ee)))) (q (q (q (w 0x27e0f98071004e 0x1c40f98a4110c1 0x37ec75540a1810e 0xd2c1ba8281014f) (w 0x7cc46f8d85068e 0x33b418680a5013e 0x284013807105f6 0x35633188ea814b)) (q (w 0x19f404b81ab0756 0x1bb41ba82570502 0x28417d8ced014a 0x21c013807103e6) (w 0x1bb433188b0810f 0xe0473a40a1804e 0x198c47040a586fe 0x1d8415c86aa81af))) (q (q (w 0x149417481dd1e16 0x3edc47581ab1e36 0x7c00c852b0116 0x3f40fb81710476) (w 0x9c37680d70c46 0x19603280268117 0xa141884087810e 0x265417282fb06ea)) (q (w 0xa24089815d0d46 0x9c1a3834b0dda 0x3b74588809681b3 0x7cc0d580d51ea6) (w 0x37e0138ced1b0a 0x25c29585e11891 0x7c7a98edd1f6e 0x4460138ced1b0a)))))) (q (q (q (q (q (w 0x28465b86630115 0x3a2a045caa3132a 0x73c35686d104ca 0x444297808b012e) (w 0x37c17382e90572 0x8ec013836719da 0x361407e81f702e2 0x1c404380d901ae)) (q (w 0xb92043c99503e6 0x265404382fb1482 0x1f52038c1f300e2 0x1a8c74740878cc6) (w 0x198c049407180e2 0x22e013801f142a 0x29a049c6630fed 0x33b41ba8281050a))) (q (q (w 0x9c4f1834b068e 0x28400083ea8143 0x40400d80f30126 0x7cc04f808b00e2) (w 0x3cc3f08027003e 0x3f40fe808b00e2 0x25144808f1a80e3 0x7c33188788117)) (q (w 0x2b040454093804e 0x27e07b80648117 0x400d40a18126 0xba404580190142) (w 0x25140d586c7132a 0xb3476e80d50126 0x7c6c28097064a 0x9ec14082570512)))) (q (q (q (w 0x3cc032408b804e 0x7c3768a150143 0x389463140a7804e 0x22a06bc0010a56) (w 0x29e03880fd014e 0x9c00f809f1429 0x9c11d8076813f 0x22c142825700da)) (q (w 0x29c013807101fa 0xb3400f80d680ef 0xa0413d86ed1b86 0x6ac5128077004e) (w 0x1bb450a80a70dbe 0x8ec00f80fd0116 0x9c12b828900e2 0x22e2a18e7680ef))) (q (q (w 0x29e1c485b702c9 0x7c15885a316e5 0x6a06bc2c9004e 0x285406b80010166) (w 0xa2411d801f0dda 0x1dc013837505f6 0x1940e380928167 0xa24013837505f6)) (q (w 0x223203bc0b300ee 0x198c44740b38cce 0x3edc55b852a81af 0x122a06cc01f0ada) (w 0x2bc41cb83951dd2 0x19206fc1a10abe 0x4461ba82fb0482 0x39e2096c3dd00c9))))) (q (q (q (q (w 0xbec37289bb01be 0xb54177876f0ed2 0x168400085890036 0x173c291852b010a) (w 0x36405685390b96 0x9c00f856d1f6e 0x3540d5814a815b 0x1c407e8d85015a)) (q (w 0x24c03280f30476 0x36668d8018815b 0x370c1ca86190cb1 0x9c37685b90b6e) (w 0x50e32d80df9372 0x51e013800100d9 0x28940d582810221 0x7c3768a151652))) (q (q (w 0x311a088c0ad004e 0x17c40a7c4311b1a 0x26ec7ef8cd10036 0x9242ee86c707b6) (w 0x3f403b80710132 0x28540d581110b42 0x9c00f80ad0dda 0x162a0a8c5450a5e)) (q (w 0x27c34b405d80ba 0x2bc428881a10036 0x3f7c2248395013f 0x7c04c805d07b6) (w 0x65c07e807700e2 0x108c08885b70b42 0x1bb40a88a25153a 0x5460138281015a)))) (q (q (q (w 0x11bc079815b09cd 0x1c7c32c86a900ca 0xe5c021841f09fa 0x65c00f86ed142a) (w 0x1622021c0270502 0x6ac29282490ece 0xf6c0218fde82b7 0x9c376805d07a6)) (q (w 0x15c454e85590846 0x14ac04c815b144a 0x4442d081510032 0x285407e80710502) (w 0x9c00f80ad0dda 0x2ac4ea80de8087 0x7c04f411193c6 0x101467d409f804e))) (q (q (w 0x6c04f8a250356 0x44400f8a150a22 0x108c02e83db1fbe 0x9c37680fd00e2) (w 0x17ba02ec0ad0086 0x1e2c6e1860f029e 0x334400d8ec30ac6 0xf6c4dd8aa31fbe)) (q (w 0x9242ee80190d8e 0x14bc51281ab02b6 0x285407e807700e2 0x9c3768043003e) (w 0x318a04fc05d015a 0x1b1454285890a46 0x15bc2e78257048a 0x7c07e80710476)))))))) (q (q (q (w 0x27c02e80270086 0x1c7469484208223 0x162c2ee876d0342 0x27540a1414f87b6) (w 0x174c295814f1fbe 0x2b437680fd00e2 0x3eac0888043004e 0x29a04fc05d013e)) (q (w 0x131c1ca8dc304f6 0x50e01386ed16d2 0x17340538f8d01bd 0x1dbc366824504ae) (w 0x640a185230b12 0x1740888fab013e 0x10c07e807700e2 0xf6c74d405d815a))) (q (q (w 0x3f45488f3b1fbe 0x9ec6e18285063e 0x2ca04fc0270dda 0x195c2f98bad07de) (w 0x8ec04f8a250a4a 0x7c50a80fd00ee 0x95c12286cb0e3a 0x370c5f9801900e2)) (w 0x26402e85a104f6 0x2b401386ed0086 0x13f 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1990871),(3,1338782651207984607975840436797446),(4,127005874454574),(6,1026919682631073927),(7,12322843926036473929742),(8,576519582283071558),(9,1026919683100909743),(10,1121499123901980838),(12,1982578),(13,14362787926),(14,2028461336664185536115473922473990),(15,1581239),(17,9298280512273448853643),(19,1572993),(20,1427412406653542002008132147618643604001849378),(21,1058470170803470504),(22,139103993364656),(23,8966158076693439766703),(24,14362820694),(25,1139528366422450351),(26,1612416770911297606),(27,7708108006276379245455877534654523),(29,123323420685049545836134466),(30,8744806156107557232810),(31,64475265903538122851603215420137898018),(32,21270183481367067956710575232304521242),(33,128654202904623),(34,1067455928104976538),(35,14315123812294747291714),(36,105565397712943),(39,8966171564952266326188),(41,15052993573043837698114),(42,15201053931985523187737),(45,101167352111273),(46,1053913238552829966),(47,119859250954267),(48,100617193595030),(50,1056792),(51,74962330094208003069100212),(52,11812552719),(53,15201053931985456078873),(54,139102583791803),(55,1425454),(56,128651517878315),(57,86747548793258855467769878),(58,981890277923299383),(59,128654873993263),(60,9334597487985141751864),(61,128104447082518),(62,9187518983037966016681),(65,136351858483373),(66,136904701485232),(67,138548129832976),(69,134702188298408),(70,139103993200816),(72,842229758858485782),(73,16912490550),(75,1135006073687965825),(79,1053956673893310511),(80,8657494039),(81,9298212983018318332079),(82,22414909487),(84,64986515114354248252702858),(85,139104060317896),(86,138554169630767),(87,824254950418858126),(89,136351925149754),(90,75264635376617605148655798),(91,788221205060747406),(92,134156727894237),(94,68727262249052),(95,56630687481873),(97,106114617417873),(98,29233222134318968871025431756740292259702395551754),(99,1139539913509413082),(100,70374851690515),(101,563016481593196636),(103,576496489585778713),(104,1072094763337013074250831249425),(105,1540297599927115798),(106,138553901195366),(107,138550948405306),(108,9298276030114432434290),(110,121510397894811),(112,1139531664554606765),(113,1139531664017686696),(115,1040432131183337642),(116,8597025012095827361942),(117,38689315873756188189671441),(124,9335169523759879495848),(126,15704531050),(130,1135033564296871983),(131,842273747377692807),(135,284753715345052498620337020950),(139,9187519005577685860520),(141,6789226048229694988314),(142,136903694876841),(148,14832836784),(149,199027308986435),(150,4759507695388003188750),(151,1288079525166899225),(152,7302553858654747506415458362916934),(153,1062978719843836079),(154,199027308847139),(158,9298212983018721075375),(159,3568293472953451970434335979400704360628559878),(160,846853145309220564801958363154),(163,139104529899649),(164,106115020251311),(165,25841342136342),(169,136903694672041),(170,2029358046731506491409),(171,6309034197579605418001),(180,16980476080),(187,91819019944070),(194,15053119679880986378265),(197,14905419600110310195234),(199,95117554827398),(207,194621209362531),(210,576519582752784426),(211,102816284008621),(215,10847144907794660253702),(220,1121499123834757255),(229,1035923583082487942),(230,1035927981128999046),(234,139104932823221),(237,31738066224962816346259490),(247,5838921751),(250,136352395346093),(273,1139512972722692265),(277,6309146801864008130574),(301,2434136767347830231678982132613144),(316,139104462839981),(323,73449143452635238231269527),(338,1139544312226996437),(345,1089987120515678387),(352,562998336295469085),(362,14362787863),(365,1139532216457765008),(367,75264044855605821913292942),(375,1121523315171066032),(385,216198623187353617),(389,157236270161967),(399,136349106577424),(410,391858252256043022),(413,7017998479299053705291418459914246),(415,8670987648018593210537),(437,70374851739677),(441,1094477526070386822),(451,14794739153262386675778),(460,157236001628185),(461,604188189827517873662635450543),(463,139103993290957),(473,4362567728),(477,136905037242544),(484,8412557569709195894923),(486,127557308899473),(487,1103484724587069579),(492,8412526041763293757582),(497,1139547607473168538),(504,157233854144537),(517,129206173687981),(538,2332724718724998253256490438705158),(541,16980541675),(544,9187442420744721891414),(546,12470512453668838203410),(549,1099011914909573335),(551,130304208887976),(553,842270990007615526),(554,133055739748507),(563,1026919682631098536),(565,136903694753961),(568,1441220604597854264),(572,1121515068766822581),(577,576511335945920571),(582,193522435842136),(584,9298280537012527562924),(585,14362288217),(602,1117022465396703432),(605,125358554357905),(607,1288079524898250777),(620,139104060399819),(622,79170810601488),(626,184171888844814),(637,2515266406971510306941989988876316),(639,139103993299117),(640,9335110972567750869137),(645,8389328925),(646,129206643695786),(647,1094477526070509718),(660,139103053611165),(661,16242262243),(663,15705358563),(664,16242229475),(675,183624683593798),(686,3925385792954811919889318551163282780003090438),(691,1040432681274704047),(692,292766964349321230),(703,9187577560622870315190),(704,1058448728581857422),(710,129207247429805),(723,136903426154641),(735,8486322025807343861928),(746,1139531664084787368),(747,96218407903247),(764,1139547611231772845),(770,8590655505),(776,576511335945879578),(779,12987642871351694459008),(781,1058465771280498856),(782,1117027414004367540),(783,981886983817371675),(795,1121526064151470256),(815,3539072),(822,14351864145614343323654),(823,119858981978135),(826,14942159955973048975366),(827,15089733908562725388294),(828,15089887040847405711394),(829,1896072624640409638),(831,3514655),(833,3383424),(834,8117346601489736564881),(841,3514649),(842,3547417),(844,188022327369750),(845,1139536064815890613),(847,3383583),(852,3547423),(859,8633913992795529773222),(864,125902202085433),(870,3547439),(877,3408000),(881,824254950418817166),(882,3547447),(886,16980582593),(891,80273610948675),(895,1288149352678916118),(896,3547457),(901,14942313105852063088706),(903,15052993570294320398402),(908,1012735900393173226457181380626),(910,3514703),(912,3187027),(917,76171514204268464082493656),(922,869295894964707473),(924,481935743770640398),(926,3514715),(932,15052993573043099418649),(934,1116972981198831736),(949,252231818252861462),(953,1121515066753458342),(957,8389353552),(959,1062978719844090065),(960,12550791341),(968,129206576324753),(973,127007083323537),(977,1026919683100868776),(978,576508586428514329),(979,968375087236817043),(980,70374851567638),(982,3473536),(983,1121523865060974759),(988,193522637168717),(1006,1135044011537137865),(1021,576519582350270546),(1022,846853145309220565352855535686),(1036,121510666248348),(1037,136905037242576),(1046,963869287847886934),(1050,1121531013027602608),(1059,1135006073687965820),(1061,9187518948946930573371),(1068,157236001693710),(1071,8120926288),(1072,252231819058159630),(1087,117660227149882),(1091,19194306586),(1158,4722659247634971279374),(1161,8707800018039761018936),(1167,544999332492476472),(1170,38690090808156164995727385),(1172,576527280542253112),(1174,8590655568),(1175,3481959),(1176,4722884455657577693222),(1178,100617260703894),(1181,68915671633582329186009230),(1186,11142297321521979711530),(1187,1139547609419407541),(1188,1139547610426310869),(1190,133603213631658),(1191,3506304),(1192,2351232),(1193,130304678666394),(1196,12953297041),(1197,108205613165563492789141574),(1200,70376865062992),(1204,1044961570743255174),(1206,129204361732235),(1209,157233853964302),(1210,129755862392977),(1211,1135043456009175133),(1215,1139547611231568050),(1216,139103993348298),(1218,136904701509805),(1220,3514721),(1221,2892097),(1223,3481935),(1225,1932092074401251350),(1226,3449143),(1227,157788509274192),(1228,9187518948946930573372),(1233,8782600301256811104263360223657998),(1236,3440768),(1237,1040432131049119914),(1238,3506368),(1239,3481903),(1242,827035228849936520822332448782),(1245,3449175),(1248,3383639),(1249,3088727),(1252,1288115261173628945),(1257,1040432131183337622),(1258,1139536064883155144),(1262,1135044007644438673),(1263,14315123807345938333762),(1264,8120926233),(1265,2072805),(1269,12550815883),(1273,12953518255),(1276,3383631),(1277,75264192524140601371189414),(1278,19193348113),(1280,3416411),(1282,1135044010932404326),(1286,2744607),(1290,136351656714294),(1292,1040432130981970062),(1298,136354877939814),(1300,1117022465396441256),(1301,8590114830),(1305,1139536064882999453),(1308,3449203),(1314,102816753819802),(1315,64684099083895969310842941),(1319,113643749955256794804297784),(1321,3416435),(1327,102815948292142),(1331,1026919683100909713),(1334,222849156487367541195838472207),(1335,139103993348266),(1337,139104597401820),(1339,13651108582383788974135),(1340,139102986346675),(1341,16979501149),(1342,3481963),(1346,3416427),(1351,4722884447410435317786),(1352,129757875929289),(1355,15570960433),(1357,129207784661197),(1358,127007553093801),(1361,3449191),(1362,1139539913643598028),(1367,1026940026280837319),(1368,136352328261805),(1370,106115422871725),(1378,5132066197313834702980741913280680),(1383,133603213631642),(1386,136905573990569),(1392,414381198463688726),(1393,157239760052279),(1394,563016481593032760),(1395,8590688344),(1396,19193315345),(1401,1099011915513651410),(1404,193519952724033),(1407,136904701509808),(1408,4722762847470978908182),(1410,96722736381154323641933880),(1411,11812020305),(1414,1121523862846480534),(1417,576509136183967766),(1419,157234122432534),(1421,70374851797017),(1422,8590319642),(1424,576524531696156754),(1425,1099011914909311159),(1429,3514711),(1433,1058448728514363409),(1439,1139539913509134511),(1442,8590147606),(1443,127008761110697),(1444,23623311433),(1445,576509136654090262),(1448,576491542320398358),(1449,576517383058546710),(1456,1121523865061089449),(1457,136903157686417),(1459,842269349196734606),(1461,157236001693722),(1462,576527279736946744),(1466,1121529913046130869),(1469,136905574113496),(1470,8590688336),(1483,8389353560),(1487,123623216985055448723996682),(1490,2028456387322249135360833805762570),(1492,70373106712624),(1494,1053945129088696492),(1496,12507189738243388162054),(1504,75264635322574957228515506),(1506,12953452601),(1508,11437373169657520111641),(1509,12550594707),(1516,15839338695),(1526,10589367913558135283737),(1528,129208186962093),(1529,139104530301109),(1536,1044962120432017577),(1537,183628039012422),(1539,901329760961706433388141428779),(1542,977398780910960784),(1547,1139547609419415733),(1549,139102919172251),(1553,127008761258182),(1554,127008761372873),(1555,15089733908562725429258),(1556,139103993274569),(1558,9187451429043555442842),(1561,15839338672),(1568,1558295504352788539),(1571,1540287703315832914),(1572,1121529911972421813),(1574,129205167038618),(1580,8412544060560386654376),(1582,16980467932),(1585,8560329705972183711912),(1588,102816619602074),(1593,1121521666105204940),(1599,102816082509963),(1600,126450683027543),(1604,15089733922307694616582),(1605,14020966716625669070901),(1608,11806492703664504217625),(1611,120409073991837),(1612,1040428282691068039),(1613,968374537145409671),(1614,96218677125262),(1615,129205167055002),(1619,96218408689806),(1628,1040428282691272873),(1629,76171477247701880575164530),(1635,136904701567127),(1636,134703127896240),(1642,1040432681274695830),(1647,539779337260333621221463228444),(1652,11437499272096421175334),(1654,12953518253),(1661,1504258906229702670),(1662,8590319638),(1663,981883686357368922),(1666,129207784399021),(1674,864790096045736000),(1686,6862977020473640075402),(1687,175926223011896),(1689,102816082665626),(1694,8966144543353965183130),(1695,139103993397424),(1698,1504261105521393678),(1699,1053962168162811971),(1701,8929066406522781909138),(1707,15504023766),(1711,96768768532615),(1714,576519582283071502),(1715,129207784300717),(1716,14295900304),(1717,1693423836756484184),(1730,16913465473),(1734,16644751449),(1740,136904701575352),(1741,128649974718551),(1744,96768768655499),(1746,128104850071694),(1748,127557711626329),(1749,16711983318),(1750,8120893520),(1753,13208386729564038815782),(1757,138548129792081),(1759,8744810635517526139046),(1761,1116991675178483841),(1764,96768768458791),(1765,96768767614991),(1766,4362567736),(1774,1876144),(1775,1135033558256771143),(1779,8707921672960638042284),(1780,9335174016363987919017),(1784,1630361895557619754),(1786,129205167063215),(1787,981870491076845706),(1788,1058442681200779430),(1789,121506840666256),(1791,9335174024610325127337),(1794,76171477315281164759933111),(1795,16980345005),(1801,124806650757288),(1803,8412557571359201657000),(1805,123615100178949695544115210),(1806,842274297670353043),(1807,1094477526137757831),(1808,68915671629080378624761991),(1812,136903225057464),(1816,1040432681274720431),(1820,9298280542513306992820),(1821,11437499272096421175318),(1822,1121521114201645228),(1823,70373710807054),(1825,98967590600728),(1838,4746653355894328173782950527434919),(1841,117660226895895),(1846,2951812344557387202574),(1847,2535548816574497813508442351271970),(1850,183623408468015),(1853,76473745560083579966652502),(1856,11806492703664571342873),(1860,134702725259445),(1863,19193520150),(1868,66524816007216),(1875,14942425704639981224002),(1880,15053106169082238533698),(1882,6863017558368784269427),(1883,127008761127081),(1889,13208337187767973240879),(1891,117658213883932),(1895,1914089222441812010),(1897,138548934844502),(1900,14351864159359312551942),(1901,97315168198715),(1902,136905574113464),(1903,1121529912375124149),(1909,8590688273),(1914,14351864157160289263626),(1915,921139219441970303187357696050),(1916,4722659249834464329753),(1919,139104933011676),(1922,139102986379445),(1930,1026919682966642856),(1935,157234122432526),(1937,1116998822541009025),(1940,16643735641),(1950,136347495620631),(1951,1139539913844727977),(1955,1288077326143430681),(1957,138552827412569),(1961,1135035764461543593),(1973,188030850195478),(1976,69823878815973622005727400),(1977,842273747645841542),(1979,1135024762164027481),(1987,842273747377537158),(1992,842273745968119942),(2016,1558296054712647739),(2022,157233853964305),(2031,136354072633434),(2034,981883686692724826)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2048713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x176c1498bad0165 0x39b42c286570be6 0x2fcc00c809f0846 0x9146e186c514a6) (w 0x1c411d825704f6 0x7c50a80fd00ee 0x10c04c805d0b42 0x1c601380ad0dda)) (q (w 0x9e432b8cc91b85 0x1de2e980270dda 0x645f981f51b85 0x1742d0807100ee) (w 0x1bb400f80430132 0x4ba021c027015a 0x17601380f300e6 0x33ec7618257160d))) (q (q (w 0x1b344c7892f048e 0x1c60d587330e5e 0x165c2cc83d30455 0xe74038848a80e7) (w 0x11e43ee839480e3 0x6203bc6ed1dbe 0x264038409f92fe 0x3664557855e80e3)) (q (w 0x24c0d081ab01aa 0x233a053c0270dda 0x20d42e540ad8cc6 0x1dc04b827b0b5e) (w 0x1bb40218c7308d6 0x25a06fc543004e 0x18cc2bd807719da 0x1de01385430dda)))) (q (q (q (w 0x446013827b17e1 0x9c1938325012d 0x1dc088863f012f 0x1de01386ed0086) (w 0x3dc04380a70605 0x12440328257050a 0x18d423a86310222 0x7c06f801b00ee)) (q (w 0x9c37680930086 0x55c28640778a86 0x172403280930086 0x24c04c812c814f) (w 0x24c2b680d50356 0x21c05380270dda 0x25c1ba8257050a 0x1dc2d680270dda))) (q (q (w 0x20d408840778086 0x10c03b802704f6 0x1dc04b863a80ef 0x24a043c0270dda) (w 0x25c76e80d500e2 0x128401386ed00ee 0x8ec0488de680e3 0x174c29880930086)) (q (w 0x1bb404b8edd01aa 0x10c2d68077004e 0x29e00080188123 0x1c400d8c730122) (w 0x21c29f8027003e 0x1bb4050809280e3 0x25c31e8071004e 0x1c603b80270dda))))) (q (q (q (q (w 0x6a043c02719da 0x1d7c00086e51792 0x7c29185310a96 0x24bc7614091804e) (w 0x15fc00c8ce90dc2 0x341406b8077003e 0x3540d580650122 0x9ec1dd81110ac6)) (q (w 0x1c402180930b5e 0x21c17d80270dda 0x10c262877e80ef 0x1dc00d8511015a) (w 0x21c17d80650122 0x17342b180d50356 0x9ec2d781110776 0x7c376809300e2))) (q (q (w 0x130a038c043004e 0x196c21d84771852 0x1c46c280430b56 0x28540aa806480ef) (w 0xa1418f8257003e 0xffc2ce81f3005a 0x278c21d8477072a 0x36142d580270cb6)) (q (w 0x26d2043c04300e2 0x1e1c3c186cd131e 0x264548842304ae 0x16ac4f1802d010e) (w 0x2460388d850086 0x127c288814d1bed 0x1b41a483cf06ee 0x176414984310166)))) (q (q (q (w 0x196c00f8a150bb6 0x10ec168808b0be6 0x9ec6e18bf30032 0x9c79f89e3005a) (w 0x16ac0438bd900ee 0x24403880431b0a 0x1dc291807280ef 0x21c54884230132)) (q (w 0x16ac4f1802d04ae 0x1ce03880431b0a 0x44c26f84d31fbd 0x379c36283491402) (w 0x9ec14089450116 0xb421d84e904ae 0x285411d89e30cb6 0x28942d58027003e))) (q (q (w 0xf4c53781f300e6 0x10c0388d851302 0xb45f98f2280ef 0x1cc03b853d0a62) (w 0x10c0388d850b56 0x9d40b44043804e 0x1c6013804300de 0x3dc059810f0031)) (q (w 0x6c0368d8d0bda 0x194013801f142a 0x2ec040873880e7 0x9c021806f04ea) (w 0x2c46e4407781fa 0x44c03f876b00ee 0x2cc025834913d6 0x6402e80f31932)))))) (q (q (q (q (q (w 0x3f7c039800102ce 0xe544ea8a3308da 0x3774016801f142a 0x16dc13a837905f6) (w 0x1944f982d10292 0x1bc01385b91b86 0x12e03884e90086 0xd240798ae10165)) (q (w 0x3f7c40c83db029a 0x3f41bc801f142a 0x52413a8ddd005a 0x10c037802700ca) (w 0x12c3cd82db09d2 0x16e46e1827506f2 0x10c037802700e2 0x370c4f982d10cb2))) (q (q (w 0x1bc01380710b72 0x39746df404b8086 0x9c021806f003e 0x357c01c849e80bb) (w 0x9c13a801f039a 0x2da01cc04300de 0x1dbc3548039110e 0x53409485250b12)) (q (w 0x196400c811308aa 0x17401981470692 0x12c51285bf03e6 0x7c6e1814905a2) (w 0xb407e837913e6 0x1bc01382751bba 0x1c42dc85a10086 0xacc4b4849e8073)))) (q (q (q (w 0x352c1a4800b1796 0x27cc00f81291bf6 0x173c05881470066 0x10c037827506f2) (w 0x35a430e400b804e 0x19c058800b0cb2 0x7840a385cf1276 0xe40ca822303da)) (q (w 0x27cc6ee8379005a 0x10c037801f04ea 0x2e01386ed004e 0x3612019cc73182d) (w 0x2f1417340398016 0x3cc0b086a3132a 0x20412781a100ca 0x10c037827504a2))) (q (q (w 0x12e0058093004e 0x18cc102801f0169 0xeec29789f30b96 0xe401382750462) (w 0x12c021806f0412 0x36cc0d08d2c80bb 0x1b84430892f0102 0x35c1038e3b0526)) (q (w 0xbec10480fd040a 0xeec06a85cb0ac6 0x19407982750462 0x10c037804b13e6) (w 0x2c01c8093004e 0x19402e801880cb 0x19604b837480bb 0x1bc13a80390016))))) (q (q (q (q (w 0x17602e80270086 0x9c118863713e5 0x12c01c804300de 0x2c013806500ba) (w 0x10c03782750072 0x9e4a8800b804e 0x233201cc00b0cbd 0x10e00588ef1aca)) (q (w 0x2740058b330fa5 0x327c03180db0e9a 0x28aa025c213068e 0x20428888bf1e7a) (w 0x26c3a6405d8016 0x10a40214063813a 0x19602e804b0102 0x277c3fd845915cd))) (q (q (w 0x94092866d008e 0x263c33f842102be 0x253c5158427084a 0x22bc04080430f5a) (w 0x23341ed884111ba 0x30402588ef00ba 0x2c03287d300c6 0x10e0058a2a804b)) (q (w 0x1962025c00b1639 0x600086ed158a 0x176137826907b1 0x1bc031c00b19f9) (w 0x19e005894e80cb 0x2ba2038c26b1bf1 0x1ce0058429132e 0x6203bc2a10031)))) (q (q (q (w 0x17b400c407f8c16 0x2462968018810f 0xdc2049c5d30a55 0x2c29040978016) (w 0x276005851c8137 0x18a2050c00b0c5d 0x2c28f40ad8016 0x2ce15480188163)) (q (w 0x6205ac6090031 0x2c48640b78556 0x3562e985308177 0x2c0206bc00b149d) (w 0x2c57340db8016 0x3f60058b5081bf 0x2c4a087c50f0031 0x2c34141118016))) (q (q (w 0x4b600589288253 0x1b6a097c00b1351 0x2c3d641438016 0x5261528018828f) (w 0x1caa0a6c00b1689 0x2c3d2414f8ba6 0x5560058c9082a3 0x24c20abc00b1259)) (q (w 0x2c590415b8016 0x596702801882c7 0x2df20b3c44b0031 0x387c00c41698016) (w 0x5b6591801882d7 0x24920b8c94d0031 0x312400c41798016 0x5f60058e8082f7))))))) (q (q (q (q (q (q (w 0x620c0c00b1c7d 0x2dd400c418d9dfe 0x68e0058d468323 0x35aa0d4c00b0905) (w 0x2c58d41ad8016 0x6ce57980188363 0x2db20dac00b0c2d 0x2c3d441b78016)) (q (w 0x70e0058ef8837b 0x18420e2cd3d0031 0x2c3dc41c78016 0x73600589a28393) (w 0x2ea20e7c00b151d 0xa1c00c41d78016 0x31600580c483bb 0x6920efc00b16a5))) (q (q (w 0xe6c00c41a58016 0x7a6567801883cf 0x2d2a0f5c00b1609 0x2e400c41ed8016) (w 0x7c62e98e388173 0x6208dc00b0235 0x17e400c41f586e6 0x13e027801883ef)) (q (w 0xea03dc00b00f5 0x2c01f403b8016 0x33e00580ce807f 0x3baa075c00b01d5) (w 0x2c0c241f98016 0x34600580d0830b 0x181209fc00b027d 0x2c02041fb8016)))) (q (q (q (w 0x32600580c88083 0xa20ffc00b06d5 0xbc00c40298016 0x8060058960805f) (w 0xda008c00b0021 0x400c400b8016 0xb4404582f28003 0x1a6a00cc199032a)) (q (w 0x14947674037833a 0x13a406f4203828e 0x1a7c3a2809a840f 0x5a2104c3990956) (w 0x2f64611420b89d2 0x83e4978146841b 0x5320fbc1f70a5d 0x8341ca421181da))) (q (q (w 0x24454d85ab0292 0x85e2118156841b 0x4ba10ccda507b1 0x84c049421b9472) (w 0x8760f28eb71972 0x108c6dd8a050799 0x2602480088443 0x26146cc831d022d)) (q (w 0xbba024c4a10846 0x38f47b8422784fa 0x8a66ab8323063a 0x1fb2115c99300cd) (w 0xbec08d422d8972 0x40413b80648237 0xe342e48ddd085e 0x20b42a0853f0722))))) (q (q (q (q (w 0x65c0ce819b02ce 0x14f42a1816d10de 0x5b62888daa82cf 0x65c68a86c115c9) (w 0x237c116819b033a 0x65c423816702da 0x1dea0b3c19d0336 0x150429f85c90846)) (q (w 0x6740cd8197108e 0x25a0b3c167118a 0x3b6c6ee416d9316 0x66c0cb88471a2a) (w 0x278c0b38885033a 0x65e27481a882cf 0x17246ee8285085d 0x150429f8391071a))) (q (q (w 0x270c050416782ce 0x3ddc47b419b8912 0x6a60b38394833b 0x32116c16713a9) (w 0x59c0a7400d82ce 0x8be0b38c72829f 0x1e8a118c1671549 0x59c70b423382ce)) (q (w 0x8de0b38e20846b 0x119a11cc1670a01 0x59c65d423b82ce 0x8fe0b38c58847b) (w 0x712120c1671275 0x59c1e441c582ce 0x9160b38a668487 0x3c52124c1670975)))) (q (q (q (w 0x59c0f3424b82ce 0x9360b382de83cf 0x45a009c1670025 0x59c02e411782ce) (w 0xb60b3802c80bb 0xca017c167005d 0x59c106403382ce 0x8660b38218841b)) (q (w 0x10a024c1670091 0x2ec4222416781e6 0x77c1158459019a 0x5340288095073a) (w 0x8dc00a40cd8086 0x75a11bc199063a 0x1c74052424f85ba 0x12bc0cd40a580ce))) (q (q (w 0x1f942b182fb01ee 0x213c13a80a313e6 0x29c03688a5014a 0x58a051c5830706) (w 0x28c1c183850bea 0x68c53d81628337 0x66c458806d0a22 0x160c0518383070a)) (q (w 0x22940f7822a80db 0x4f46318093014e 0x22bc376856d1ea6 0xb5c1c1837f00da) (w 0x7f40d2406d8b06 0x21f41c2838100de 0x7cc60182508147 0xdfc03381a50e3a)))))) (q (q (q (q (q (w 0x9d409ec3850702 0x1f92036c06d0146 0x206c45740a38956 0x4ac21185a11d32) (w 0x50c38e8a850832 0x160c1c0837f00ce 0x4f412b806d1122 0x26b438e8e748257)) (q (w 0x4ac037838106fe 0x3dc3f2406d80da 0x3f34506841a81ef 0xe041bf80890852) (w 0x4ac4ac87c28257 0x14447b5413d8fca 0x49c37c88a71382 0x50e07981c302fa))) (q (q (w 0x50c1aa802d1161 0x1f0c13b8df510fa 0x224403688ab0256 0x21f2016c7e5027a) (w 0x1aa413b8b170b02 0x20404487330f86 0xdfc08083350d32 0x4640e3412b8706)) (q (w 0x229428888a709e2 0xe0c01688050256 0x1f92016c06d1156 0x213c04c8e7509ca) (w 0xb61c0837f005a 0x1b60f5847110f9 0x4ae1c1838514ed 0x4f61c183811881)))) (q (q (q (w 0x1f0a095c21b0255 0x2242118563079a 0x24bc21084190a92 0x4047b5872f131e) (w 0x22941c2838106fe 0x8aa0a1c02d1152 0x3dc452838306fe 0x4ac07bc0a7114a)) (q (w 0x9d40eb889082fb 0x4cc01e85cf04ae 0xb5c0be887d0426 0xf601680f701aa) (w 0x16fc0a18511067d 0x21f410981330b8a 0x3dc06a82d70256 0x153a01ec03d005a))) (q (q (w 0x3de42781ab041e 0x22a41c2837f007a 0xc143f2403d805a 0x153c6e584208257) (w 0x4bc0a38aa3131e 0x4ce1c2838106fe 0x22a4095889104ea 0xdfc07b803d005a)) (q (w 0xf601688a9070a 0xe4380812b012d 0x15242b185cb04ae 0x16841bf812f1546) (w 0xe140a38a7d0b0e 0xb4454803d1156 0x9d4448412b8702 0x158c2d085cb0256))))) (q (q (q (q (w 0x2a8c53e85490b0e 0xe041bf812f028e 0x22a401e88ab070a 0xb445480f7005a) (w 0x213a016c38506fe 0x86c2ef403d814a 0x28e051848681ef 0xe0c1bf812f1376)) (q (w 0x3da095c0a7114a 0x3de0958383070a 0xe0c1bf80a31149 0x22413b87c28147) (w 0x4ce45480430266 0x4bc1448aa312b5 0xdfc09980ed01ee 0x22a40168867070a))) (q (q (w 0x7cc073403d807a 0xe0407b81a50512 0xf40168867070a 0x229a073c0a5109e) (w 0x8d443e813d0a22 0x39c45580710ae2 0x294427803d0382 0x1f0a07bc02d10ce)) (q (w 0x159c076827715d2 0xf4016886719aa 0x4c69f88b08267 0x4cc17d82c900da) (w 0x219c00f889101ee 0x22ac052884f005a 0x2cac39e80a301ce 0x1e1c3c287010d52)))) (q (q (q (w 0xe0c1c282890bbe 0x175c0b040138256 0x1b638086a9012e 0x286412b80810175) (w 0x40c37b82151b42 0x1b439980a31936 0x274c71880ed05f6 0x70400f88910026)) (q (w 0x294427802d10ce 0x4e07388ab007a 0xb6047812502bd 0xf600980ef1c35) (w 0x5740218121184d 0x1f8c0c2802d007a 0xe43548825112e 0x6e400640a38026))) (q (q (w 0x2960538512801b 0xb52053c7af04a5 0x157a05dc0ed05ee 0x15d419181bb13f6) (w 0x93c43681cc81cf 0x18c04c824702de 0x4c0a389af0072 0x33e067867881ef)) (q (w 0x32063c0c718b9 0x320445c400d846e 0x6a405a80868207 0x28a461980d5016e) (w 0x13840e081bf02ee 0x1c4135858d07ca 0x64c4b6840b1ace 0x46c6e640718b5e)))))))) (q (q (q (q (q (q (q (w 0x2ba478f8e62816f 0x144401889c90112 0x46e255809a8113 0x3d1a044c0270111) (w 0x1ecc3df87b5004e 0x9e28880310112 0x2bfc14181d5022d 0x3bd40234089930a)) (q (w 0xec40084125805a 0x460098515008e 0xc8c5b081e30029 0x2d9c371823a8257) (w 0x20404c806f0696 0x4f60098ba48267 0x50e0f6841502ad 0x10941ce854702d1))) (q (q (w 0x19dc35c8053035e 0x48c04a81430cea 0x1c74031814d0086 0x37c2029c01300ce) (w 0x4920aec3db180e 0x4c33a41258026 0x5f6009867682df 0x13ea0c9c013173d)) (q (w 0x4c1c3419b8026 0x6a6009870a8347 0x1c3a0d5c01313bd 0x4c33641af8026) (w 0x70e00987188373 0x3a9a0e3c0131911 0x4c75841eb8026 0x7be0098ef483db)))) (q (q (q (w 0x29b20fec0131db1 0x4c0e6420f8026 0x8560098748839b 0x31210dc0130ab9) (w 0x4c12d40c58026 0xee009803a8457 0x612075c01301d5 0x4c06841858026)) (q (w 0x4fe009813e81a3 0x102003c013000d 0x4c01440418026 0x8de0098e6e8053) (w 0x72023c013008d 0x4c066401d8026 0x336103818c8027 0x220a2c1450c3d))) (q (q (w 0x10542454009803e 0x2fb403581611382 0x1ae21180f511ee 0x1ac0ef822100c9) (w 0x3d47a5801f1146 0x5820c6c0310fee 0x2be43a786a90286 0x1fdc7a580f5031a)) (q (w 0x7c45183330062 0x10c7a5814282c3 0x144446088790202 0x81e0ef88ea831b) (w 0x70400a87810451 0x81e46080f5040e 0x8a44238e891db9 0x108c08280e7130a))))) (q (q (q (q (w 0x223c103806f0412 0x6343fb8f4b02c2 0x822082c5111182 0x230403787f700d6) (w 0x7040364161833a 0x54408d8ddf0e9e 0x1ac07a801f1146 0x23dc46087f7062e)) (q (w 0x76a035c01f1146 0x75c21382c7044a 0x80409681b71b9a 0x228c035816082a3) (w 0x1444082819d003e 0x2304422815080d7 0x67447b8879060e 0x1514288806b020a))) (q (q (w 0x1aa45718ca682a3 0x2840bc87990342 0x108c6dd85cf0ac6 0x9d43fb830d02ae) (w 0x23dc46081511146 0x21e42888105033a 0x59c3fb40a180d6 0x21e4050806f0132)) (q (w 0xd42e740a180d6 0x1bc0408277194e 0x1aa44978e8f10b2 0x1ccc39787d50846) (w 0x377c06980bf01b6 0x21e408080a111d6 0x41447b819d00d6 0xe201ac5111182)))) (q (q (q (w 0x7044e980ed00da 0x14bc059801f1146 0x59417d8083009e 0x44c025406b911e) (w 0xd1a041c88f03d2 0x2cc041806f0426 0xbd2035c06b111e 0x20e059816b03ea)) (q (w 0x2860f481130421 0x28408781a108a5 0x2cc037817103e6 0xc8c0d388468143) (w 0xccc041806b063a 0x10a035c0a10166 0x24406c40a18286 0x34e709802a817f))) (q (q (w 0x1061b080410765 0x60206cc42502d1 0x125c58640db873a 0x4066cc856d03e2) (w 0xce0ea85070065 0x2772054c2c90151 0x8bc6cc41058646 0x14a401b4085810a)) (q (w 0x43e6348242806f 0x50e18b807913c1 0x21b40a8c17d0309 0xfc407880ef103a) (w 0x19c33f802d00c6 0x254090817c82c3 0x61401e8043029a 0x19fc016881d10da)))))) (q (q (q (q (q (w 0x1edc0a8416580ce 0x9cc39a41678f92 0x254051812102ce 0x3f344b98305029a) (w 0x584037816501e6 0xbec033867f005a 0x1bc06187c682f3 0x21ac0318ae900ea)) (q (w 0x19c33f81790cde 0x2334139824c8187 0x1d403780810f8e 0x10c57486ff061a) (w 0x19fc337886b00c6 0x4840a8407580ce 0x53404a880b0ff2 0x5940798973097e))) (q (q (w 0x19fc0618075005a 0x9cc051407580ce 0xa54129806d02ce 0x3f404080950342) (w 0x3cc7e6897305ce 0xb40b0816500de 0xe437280670cfe 0x1b413988948187)) (q (w 0x2043e381a104a6 0x10c57482e700de 0x30c337886b00c6 0x1b94033867f00ea) (w 0x39408640758072 0x7f409f868d03b2 0x22040a28155023e 0x12cc11281bf1f0e)))) (q (q (q (w 0x31404b8d2f00da 0x7c44a882f1186 0x12dc0f6406d8226 0xd44467803f0076) (w 0x1be4404820f0066 0x6e4461879f0e8a 0x1444417808f02fa 0x31fc0a2403f812a)) (q (w 0x8fc3d38177007e 0x230c0b7818b043e 0x1f1c3718113105e 0xc3c17d808115d2) (w 0x1b418b88cd0626 0x534021808f012a 0x1be434780670cfe 0x7c44a80390252))) (q (q (w 0x1d4031806f037e 0x220201fc511014a 0x47c0bb8809021e 0x6fc01f80c1022a) (w 0x1f1c371814d0226 0x204033867f15d2 0x1d4031806f0086 0x1dca01fc511014a)) (q (w 0x5417b8eb5092e 0xbec18b88cd007e 0x1bc047809500da 0xe40318043029a) (w 0x19fc094868f0df2 0x1d400f889500ce 0x337a01fc511014a 0x36b45a480d7084a))))) (q (q (q (q (w 0x22040a2835513c2 0x291469788cd1e52 0x1d1437c82fb063a 0x7c44a81290f26) (w 0x10940cd406d8226 0x36b45a48ae501ae 0x2334794831713c2 0x230c09487930e8a)) (q (w 0x128401d88ce8183 0x71c060863d0066 0x22c440805f028a 0x66403682f5053a) (w 0x230c0948745032a 0x1d400f8895105e 0x3c40768511014a 0xfcc0b44033807e))) (q (q (w 0x19c38e8425083a 0x17344a9800c80bf 0x107412b8f910846 0x48c02c80971102) (w 0x3ca400e810b009a 0x7c44a882f1186 0x1360ac811301e2 0x233c44081c70075)) (q (w 0x15ec67f85b912a6 0x3f9446685cd0b9e 0x7ec21187c700aa 0xcc02f804d0136) (w 0x1d1437c811302b2 0x230c033871d0252 0x1d400f8895105e 0xfc0788511014a)))) (q (q (q (w 0x232410188c68067 0x2340e081f30b42 0x329c13b8c9d0b9a 0x26c01d8423119e) (w 0x251c2ea404d9186 0x13a427b8069119e 0x109404b816904ae 0x1284794801d0216)) (q (w 0x1bc057803d009a 0x12c3e38081011e 0x3c401989fd02be 0x20bc44a803f01da) (w 0x4a43a286f91186 0x1d400f80670cfe 0x6e200ec511014a 0x10c0a680950242))) (q (q (w 0x19c33f802d007a 0x59c3c8861a8067 0x18f40fc8423063a 0x17cc277877b15aa) (w 0x210409a85db1dee 0x5d4001800502fe 0x6ac3c6803302e6 0x4bc51c81850352)) (q (w 0x1d140e4814714fa 0x19c33f802d0252 0x12dc25984b90942 0x6f404a80068007) (w 0x19c33f802d0086 0xc2c4fe8262800b 0x1c04b86cf024e 0x14078810b0372))))))) (q (q (q (q (q (q (w 0x20cc2ed8163087e 0x14d40c381830312 0x4a437c80030a76 0xb416b812f1472) (w 0x1522001c0670cfe 0x1324468815f082a 0x1f240b188dd0112 0x14dc29a81ad11c2)) (q (w 0x19fc09487930a76 0x13a40978aa300ce 0x317442240058846 0x6140d58033026a) (w 0x13a42758427000a 0x2e5c06f809b03f6 0x740e480a30006 0x1d1453e8075003e))) (q (q (w 0x14440528129028e 0xdc0498c248007 0x1628880a518ba 0x1e6ff832300f9) (w 0x331c5868061022d 0x7657f856d130a 0x2232019c0950675 0xde089812718d2)) (q (w 0x1a12019c03302bd 0x25240a7811708f6 0x2c3425e815316f6 0x742b68cc70492) (w 0x300201ec511014a 0x23bc62680d30ae2 0x10746a2839707a6 0xdc4468133083e)))) (q (q (q (w 0xde0938113007a 0x29201ec2770fa5 0xfe32185110202 0x21471485c50155) (w 0xc01f87f7003a 0x95c0b680b0807f 0x108c32d83bb09d2 0xbec004801d0b72)) (q (w 0xfc191831d1c86 0xdc3d9404d8006 0x3444fc809902be 0x1d3c3a2806f0d52) (w 0xd8405887810fae 0x212c4cc84230fc2 0x1343fb84ef003a 0xfc18e83231c86))) (q (q (w 0x243f487eb0fb2 0x7631180030a22 0x1f842d38c691c85 0xcc00584570226) (w 0x128411587b3023a 0x2e5c0fc8423084e 0x1f8c31184ef0ef6 0x19fc3ec87eb003e)) (q (w 0xde0e480670e7a 0x6e404a83a10841 0x14940ae80c90ee2 0x1f6406387f107b6) (w 0xb40a38a7d0e3a 0x1fdc3f480670cfe 0x1360958de8807f 0x1e7c0e48037007d))))) (q (q (q (q (w 0x1fbc09486f90e8a 0x11fc00e80d50fd2 0x760018511014a 0x3543f48b97007d) (w 0x25d425a40378fde 0x1dec0da85a10846 0xfc32184ef0196 0x1fd403389890392)) (q (w 0x1563f780d50fd2 0x390c02d821d0445 0x1fdc3eb8e07000a 0x217c3bd81ff09d2) (w 0x743f487f500aa 0x160018511014a 0x26ac6d080a90661 0x1ecc13b8567153a))) (q (q (w 0x70400284230852 0x7c28880a500aa 0x217a002c003003a 0x78c074400f801e) (w 0x173c2e689531c86 0x1f84634800f0846 0xc2c12b80ed0226 0x2640e680630096)) (q (w 0x19fc38e800500de 0x1f643fa80670072 0x743f487e30fd6 0x160018511003e) (w 0x158c17181d10051 0x95c1a485cf0512 0xe437283071d32 0x17ec05e400f8846)))) (q (q (q (w 0x168401f822b0a2a 0x173406a87ef006e 0x1d140e487eb15fe 0x109c21187e90252) (w 0x3dc037401d8fea 0x3c00e825704ee 0x1f843eb89590fc6 0x1fac08981270232)) (q (w 0x4a43a281c90fb2 0x10a43d987e90fbe 0x5340928032801f 0x1f643f58427001e) (w 0x1f7c033873d0cfe 0x864053400f8fd2 0x13fc0ea8e4300ba 0x445a487f10fea))) (q (q (w 0x1bc04087b30356 0x12c0af89fd03de 0x7243ec87eb029a 0x19fc01681290e8a) (w 0x128422f84e900ce 0xec40dc80468023 0x132c20c841d0042 0x55c3fb80110242)) (q (w 0xb4007877b02d2 0x1f64033867f0e3a 0x143ef87e90fd6 0x1444052847f0006) (w 0xb4416480868007 0x9540f2824a800b 0x19ec097400f84a6 0x7604a81c68023)))))) (q (q (q (q (q (w 0x8602b80590349 0xa618e8e890c79 0xb6001801b0062 0xce07d84850385) (w 0x169c26e84290415 0xc6c687e70c26 0xc7a585b90cb6 0x36a40f0800e806f)) (q (w 0x10c03d806f0102 0xb54007c00300c6 0x185401b8e43009a 0xc7a58d8d0942) (w 0x1f9c21c8fc0806f 0x11432b403f8006 0x1cf401f887f148a 0x3d2c0e780670226))) (q (q (w 0x363401b8ad50c7a 0xc3f387e90942 0xfc2bc822c807f 0xdc32c84e90c72) (w 0x12840018d8d1e96 0xdc0cb8658807f 0xc3f387e11e96 0xc742278170808b)) (q (w 0x291406e817a808f 0xc32b80470002 0x402287e88003 0x18f456a8659007e) (w 0x36347a580370942 0x7dc11940018006 0x8b404f80050ae6 0xfc05c800109ae)))) (q (q (q (w 0x18e431e8ad50cb2 0x36342508f4b006e 0xc28940018006 0x8e0118f72806f) (w 0x64a01fca451859 0x2dc0f68123003a 0x7c3f183550016 0x19c33f87d90fd6)) (q (w 0x1f9c094879f0df2 0x74c029401d8006 0x2dac71d82e9023e 0x743ef82d50526) (w 0x19c33f87d90fd6 0xc3f380390dca 0x1d8c1ce8130803b 0x1e440d481031b36))) (q (q (w 0x1ecc21184250092 0x1fac24981f902d2 0x390c0978aa30946 0x7443f802902a6) (w 0x36343f384a70002 0x1ba022c4a10006 0xcc64b8063040a 0x13e40f685150fae)) (q (w 0xa40a98e43008a 0x19c38e87d90fd6 0x401b801d10fe 0x12846c687e7094e) (w 0x3c72140298006 0x44c0378d33007e 0x1f7c16a8b6b00c6 0x19fc00e887f0052))))) (q (q (q (q (w 0x129c6c684a100ce 0x7600080030fce 0x4f401987210281 0x13dc0f685150356) (w 0x1e7c091811f0016 0x2dc38e8b2b0df2 0x1f8c1aa80670252 0x1f643f584a1003e)) (q (w 0x43f384a70946 0x363400e8037098a 0x6ba005c7e10006 0x2540e381ed01b2) (w 0x2c16a814d0086 0x128c3ec87eb0fc2 0xc00087e7094e 0x4dc0208ec68017))) (q (q (w 0x2cc00183490226 0x1f643f5801f0fc6 0x2c00e80370002 0x138c522863c8053) (w 0x1eca019c17b00fe 0xb546c680730b4e 0x19201fc0030052 0xfa020c137038a)) (q (w 0x13e4194863d016a 0xcc72180411d8e 0x2c01482d50942 0xc6c68037003a) (w 0x2ad403240018002 0xa416a8e430002 0xdc00e800b0066 0x3c25080031b1a)))) (q (q (q (w 0x2c01482d50066 0xc6c680370942 0x306c1f14001803a 0xb44168f4b0017) (w 0x6c018812b006e 0xc6c680010956 0x4ec0c7400f8942 0x7601183490272)) (q (w 0x41c10a80cf00dd 0xc40588c8b084a 0x7c44988b51056 0x262410f84ab0036) (w 0x4a43cf86f900ce 0x12c077821a8047 0x81403780630132 0x8c7698515192e))) (q (q (w 0x5c033871d1312 0xdc0078643003a 0x22d4016812b105a 0x12dc00d80311056) (w 0xc6c684a10956 0x44c52f40018002 0x2302007c14d00c6 0x2e5c06f831700f2)) (q (w 0xc45f88b31126 0x8e03c80de802f 0x224c18b8ae51182 0xa600f8003117e) (w 0x282016c0230069 0x4014803381ea 0xfe16a80a08053 0xc00080290036))))))))) (q (q (q (q (q (q (w 0x1aa434a80c48053 0x4443a781230e02 0x400b40418236 0xc5c0624017803e) (w 0x20bc46188cd112a 0x1a4c33f86f900a2 0x4a4021814d0362 0x7c00080f500ce)) (q (w 0x4c4744017802e 0x3d442084c5041a 0xf2009c003117e 0x2ac402086b70852) (w 0x23740e0802f05f6 0x223400f88a11082 0x407a81df11d2 0x19401ec003117e))) (q (q (w 0xc45f80f50026 0x2fa020c0170052 0x1c4017823d00ee 0xea017c091168e) (w 0x1be43a281550cf2 0x15a434f825904ba 0xd5407a80990732 0x1bc017803c8077)) (q (w 0xd40ef88e90076 0xa4000888d0082 0x7c450884111ba 0xc45f801701ea) (w 0x3c1400c81e6805f 0x940e08e310482 0x13a00cc0b30006 0x1d1404e84e901c2)))) (q (q (q (w 0x6403783990d3e 0x3d400981df11d2 0x4e0598003117e 0x90452284e30009) (w 0x2cc01281c11c62 0x6609b81e8800b 0x1a7c3a2809d12ee 0x23a4002806f0732)) (q (w 0x3d4017801303be 0xa40008003117e 0x291c6e64005802e 0xd41608807026e) (w 0x2cc00b80010286 0x224c18b80290062 0x4e0028003003e 0x9c2f9850314e5))) (q (q (w 0x244c2118249123e 0x3732012c5ab0292 0x9e06f812d0c92 0x3d40ef4029862e) (w 0xa4016402f9136 0xba014c001062e 0x1400980290012 0x1600b801f0002)) (q (w 0x6c004c0010141 0x14001801385aa 0xc00487e6800b 0x1e440714017800a) (w 0x36b43d984e90846 0x6ec03780eb01be 0x43ec87eb19aa 0xa617a80050fea))))) (q (q (q (q (w 0xa406a84d91301 0x16ac16a80ed0176 0xbec01140298006 0xdc3fa80010052) (w 0xa600b80050fc6 0x108c21482390f65 0xbec17a807702ae 0xb5407680050002)) (q (w 0xb60148003002e 0x2cc041893501f1 0x1fd400085ab004a 0x3b400287e3006e) (w 0xa4001801705aa 0x2a5c1d94025805a 0x109c05682370ac6 0x37c6d687930846))) (q (q (w 0x2b94014c3150252 0x1f643f580010bea 0xbe002802d8fea 0x6ec0d984e10055) (w 0xe74008402b8122 0x17cc312802b0fde 0xbd40d080770052 0x1fac00082fb0176)) (q (w 0xbc3f387f50fb2 0x3b400182d5006a 0x9401a8027000a 0x1fd40008037002e) (w 0xfa008c0050fc6 0xc00bc7e7003e 0x44012c001000a 0x16e40f180e28023)))) (q (q (q (w 0x29e412285cd0b9e 0x13a417b82f50f66 0xb5417d84230852 0x8c0ab80df01da) (w 0x1f9c3fa80010142 0x143f180050006 0x8c01687f68047 0x57a013c0050fc6)) (q (w 0x105409e819f0042 0x2843fe80fb073a 0x7ac0d187530e46 0x109c33f8b2b09ea) (w 0x55c03380df084a 0x1f643f58001172e 0x9c3f880030fce 0x4400280230fee))) (q (q (w 0xb044034005804a 0x39ea010c2fb0023 0x1c06f800f09d2 0xc400d80050002) (w 0x4ac0e540078006 0x3e1cf8b3f0462 0x55c021841502b5 0x540d0800f1176)) (q (w 0x40058441001a 0xdc018801b000a 0x1c06a80031172 0x108c5b187c4800f) (w 0xbd40ab823503f6 0x14000800b0882 0x3b401b80310036 0x1232003c0070006)))))) (q (q (q (q (w 0x262400188c10002 0x92c2e6400b80ce 0x4dc64b8c69089e 0x1f144038423020a) (w 0x22cc0fd850b02ae 0xc400388c10016 0x1400080030036 0x7a2003c0010066)) (q (w 0x2cc002809f09c6 0x2e001801b0062 0x7cc0ee814b00dd 0xbd40d081091c3a) (w 0x14220800d002a 0xc00d80310166 0x5ac09b8020801b 0x1ac006801d0692))) (q (q (w 0x1400080370016 0xc00d80310166 0x4dc008806a801b 0xbd417d80370016) (w 0x2cc00680ed03d2 0xc00d80311126 0x2f02003c0070002 0x8fc03f819100ee)) (q (w 0x3032005c0030452 0x26141138d991c52 0x22006c0050006 0x332003c00701ea) (w 0x6aa004c0050002 0x13d421387fd0e42 0x55c4dd898f0a8e 0x3e097814701be)))) (q (q (q (w 0x1c001801f0025 0x3b458682d4800f 0x15b405080050006 0xc3f380050002) (w 0x85c4c24011800e 0x1400080e71c86 0x401f8003000e 0x4400380030fce)) (q (w 0x57c02c80da8023 0x109c6238435011e 0x1aa44dd898f0a8e 0x51c06f815701fe) (w 0xe740ef8039025e 0x1fac00080110fde 0x1c00187e70fb2 0x11c400c87e08023))) (q (q (w 0xb043a787d70e02 0x3421182fb15f2 0x1c3f18001130a 0xdc00180e70016) (w 0x243fb80050022 0x401f80070022 0x1600380030fce 0x4004800f0fed)) (q (w 0xe7426280110fd6 0xc3f380050fde 0x400b8007006e 0x70006) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h16 h31 h39 h48 h55 h56 h59 h61 h76 h79 h94 h95 h97 h112 h119 h120 h123 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u111 Z2382 111)
  have good : Claims4 f s2048713 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3945,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1044,(R u98 Z1937 98),Z2989⟩,⟨⟨Z300,Z4055,Z300,Z300⟩,(R u120 Z1226 120),Z2172,Z3339⟩,⟨(R u15 Z531 15),Z1398,Z2363,Z3619⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1666 1) 34),Z2697,Z3837⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3985,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1081 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3017⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4077,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1265,Z2223,Z3462⟩,⟨(R u15 Z631 15),Z1427,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3697⟩,⟨Z917,(R u39 Z1765 39),Z2753,Z3874⟩⟩,⟨⟨⟨Z173,Z4013,Z173,Z173⟩,Z1135,Z2086,(R Z3123 u128 128)⟩,⟨⟨Z406,Z4123,Z406,Z406⟩,(R u18 Z1302 18),(R (R Z2271 u76 76) u112 112),Z3525⟩,⟨(R Z668 u79 79),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3745⟩,⟨Z961,(R u98 Z1828 98),(R u120 Z2897 120),Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4033,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1199,(R u34 Z2131 34),(R u63 Z3265 63)⟩,⟨⟨Z455,Z4151,Z455,Z455⟩,(R Z1362 u31 31),(R u111 Z2313 111),Z3577⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1516,(R (R Z2646 u119 119) u123 123),Z3794⟩,⟨(R u82 Z998 82),Z1872,Z2946,(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3951,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1053,(R u98 Z1944 98),Z2994⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4060,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1235,(R (R Z2193 u47 47) u59 59),Z3392⟩,⟨(R (R Z560 u76 76) u79 79),Z1402,(R Z2376 u112 112),Z3635⟩,⟨(R u18 Z898 18),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3842⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1089 18),(R u48 (R u39 Z2020 39) 48),(R Z3092 u59 59)⟩,⟨⟨(R Z377 u16 16),Z4091,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1274,(R u48 Z2229 48),Z3467⟩,⟨Z637,(R Z1441 u76 76),Z2512,Z3716⟩,⟨Z934,Z1792,(R Z2779 u56 56),Z3882⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z4017,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R (R Z1155 u31 31) u55 55),Z2096,Z3196⟩,⟨⟨(R u1 Z421 1),Z4128,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1316 82),Z2283,Z3540⟩,⟨(R Z694 u16 16),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3760⟩,⟨Z965,(R u98 Z1838 98),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3910⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4039,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,(R u34 Z2137 34),(R u63 Z3271 63)⟩,⟨⟨Z492,Z4156,Z492,Z492⟩,(R (R Z1367 u31 31) u59 59),Z2329,Z3589⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1617,(R Z2670 u56 56),Z3805⟩,⟨(R u82 Z1009 82),Z1898,(R (R Z2959 u123 123) u125 125),(R Z3930 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3956,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1063,(R u39 Z1959 39),Z3001⟩,⟨⟨(R u39 Z316 39),Z4065,(R u39 Z316 39),(R u39 Z316 39)⟩,Z1247,Z2198,Z3434⟩,⟨(R Z590 u16 16),Z1407,(R u127 (R u111 Z2420 111) 127),Z3642⟩,⟨(R u82 Z903 82),(R u98 Z1740 98),Z2733,Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3998,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),Z2064,Z3111⟩,⟨⟨Z388,Z4101,Z388,Z388⟩,Z1283,(R u48 Z2235 48),Z3493⟩,⟨Z651,(R Z1446 u76 76),(R Z2538 u97 97),Z3722⟩,⟨Z941,(R u34 Z1801 34),Z2787,Z3886⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4023,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2112 u97 97),(R Z3201 u61 61)⟩,⟨⟨(R u65 Z437 65),Z4141,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3547⟩,⟨(R Z720 u94 94),Z1502,Z2623,Z3765⟩,⟨(R u18 Z971 18),Z1850,(R (R u120 Z2911 120) u128 128),Z3915⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4044,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u120 Z1215 120),(R u98 Z2152 98),Z3321⟩,⟨⟨(R u15 Z517 15),Z4161,(R u15 Z517 15),(R u15 Z517 15)⟩,Z1381,(R u48 Z2333 48),Z3596⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1631 u16 16) u31 31),(R u120 Z2680 120),Z3810⟩,⟨Z1021,(R u34 Z1906 34),(R (R Z2964 u123 123) u125 125),(R Z3935 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3981,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1070,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3010⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4072,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1259,(R u111 Z2207 111),Z3449⟩,⟨(R u15 Z622 15),Z1418,(R u48 (R Z2456 u47 47) 48),Z3680⟩,⟨(R u82 Z910 82),(R u39 Z1751 39),(R (R Z2748 u119 119) u125 125),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1126 u94 94),Z2076,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z400,Z4118,Z400,Z400⟩,(R u18 Z1290 18),(R u48 Z2242 48),Z3505⟩,⟨Z663,Z1455,(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨Z951,(R u34 Z1812 34),(R u120 Z2794 120),Z3899⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4028,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1184,(R u34 Z2119 34),(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4147,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1343,(R u111 Z2304 111),Z3561⟩,⟨(R u15 Z735 15),Z1512,(R (R Z2641 u119 119) u123 123),Z3787⟩,⟨(R u18 Z982 18),Z1860,(R (R Z2933 u59 59) u61 61),(R Z3920 u76 76)⟩⟩,⟨⟨⟨Z283,Z4049,Z283,Z283⟩,Z1222,(R u98 Z2161 98),Z3328⟩,⟨(R u15 Z524 15),(R (R Z1393 u95 95) u123 123),(R u48 Z2345 48),Z3614⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u120 Z2690 120),Z3823⟩,⟨Z1032,(R u34 Z1917 34),Z2969,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3946,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1046,(R u98 Z1938 98),Z2990⟩,⟨⟨Z303,Z4057,Z303,Z303⟩,(R u120 Z1227 120),Z2174,Z3341⟩,⟨Z554,Z1399,Z2365,Z3620⟩,⟨(R u18 Z893 18),(R u34 (R u1 Z1668 1) 34),Z2700,Z3839⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3986,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1083 18),Z2011,Z3071⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4078,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1268,(R u48 Z2224 48),Z3463⟩,⟨(R u15 Z632 15),Z1429,Z2488,Z3703⟩,⟨Z922,Z1770,Z2761,Z3875⟩⟩,⟨⟨⟨Z177,Z4014,Z177,Z177⟩,(R (R Z1151 u31 31) u55 55),Z2088,Z3177⟩,⟨⟨(R u1 Z408 1),Z4125,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1303 18),(R (R Z2275 u76 76) u112 112),Z3536⟩,⟨(R Z670 u79 79),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3756⟩,⟨Z962,(R u98 Z1829 98),(R u120 Z2898 120),Z3904⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1205 u56 56),(R u34 Z2132 34),(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨Z459,Z4152,Z459,Z459⟩,(R (R Z1363 u31 31) u59 59),(R u111 Z2315 111),Z3578⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1525,Z2647,Z3799⟩,⟨(R u82 Z1000 82),Z1877,Z2947,(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,(R u98 Z1948 98),Z2995⟩,⟨⟨(R u39 Z310 39),Z4062,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1236,(R (R Z2195 u47 47) u59 59),Z3395⟩,⟨Z575,Z1403,(R Z2377 u112 112),Z3637⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3847⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3995,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1094 18),(R u120 Z2053 120),(R Z3093 u59 59)⟩,⟨⟨(R Z378 u16 16),Z4093,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1277,(R u48 Z2230 48),Z3488⟩,⟨Z638,(R Z1443 u76 76),Z2513,Z3718⟩,⟨Z935,(R (R Z1794 u97 97) u103 103),(R u120 Z2781 120),Z3883⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4018,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1156,Z2102,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z423 1),Z4130,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),Z2285,Z3542⟩,⟨(R Z695 u16 16),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3762⟩,⟨Z966,(R u98 Z1839 98),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3911⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4040,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u120 Z1212 120),(R u98 Z2145 98),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R (R Z509 u66 66) u76 76),Z4157,(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,Z1369,(R u48 Z2330 48),Z3591⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R (R Z1627 u16 16) u31 31),(R Z2673 u56 56),Z3806⟩,⟨(R u82 Z1010 82),(R (R Z1900 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),(R Z3932 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3958,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,(R u39 Z1962 39),Z3003⟩,⟨⟨(R u15 Z317 15),Z4068,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1248,Z2200,Z3437⟩,⟨Z618,Z1411,(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3661⟩,⟨(R u82 Z906 82),(R u98 Z1742 98),Z2736,Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4001,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1114 82),Z2065,Z3112⟩,⟨⟨Z393,Z4114,Z393,Z393⟩,Z1285,(R u48 Z2236 48),Z3495⟩,⟨Z652,Z1447,(R Z2539 u97 97),Z3724⟩,⟨Z948,(R u34 Z1802 34),Z2788,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4024,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2114 u97 97),Z3220⟩,⟨⟨(R u65 Z440 65),Z4142,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1334 82),(R (R Z2300 u47 47) u61 61),Z3553⟩,⟨(R Z721 u94 94),Z1503,Z2624,Z3773⟩,⟨(R u18 Z972 18),Z1852,Z2912,Z3916⟩⟩,⟨⟨⟨Z275,Z4045,Z275,Z275⟩,Z1216,(R u98 Z2154 98),Z3323⟩,⟨⟨(R u15 Z518 15),Z4165,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1389 u95 95) u123 123),Z2339,Z3602⟩,⟨(R u18 (R u1 Z838 1) 18),Z1649,Z2681,Z3813⟩,⟨Z1023,(R u34 Z1910 34),Z2965,(R Z3937 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3982,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1072,(R (R u39 Z1980 39) u47 47),Z3013⟩,⟨⟨Z329,Z4073,Z329,Z329⟩,Z1260,(R u111 Z2209 111),Z3452⟩,⟨Z626,Z1421,(R u48 (R (R Z2457 u16 16) u47 47) 48),Z3684⟩,⟨(R u82 Z912 82),(R u39 Z1752 39),(R Z2749 u119 119),Z3866⟩⟩,⟨⟨⟨Z139,Z4008,Z139,Z139⟩,Z1129,Z2077,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z402,Z4119,Z402,Z402⟩,(R u18 Z1293 18),Z2247,Z3506⟩,⟨Z664,Z1464,(R u34 (R u18 Z2561 18) 34),Z3738⟩,⟨Z952,(R u34 Z1814 34),(R u120 Z2795 120),Z3900⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4029,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1185,(R u34 Z2122 34),(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1344,(R u111 Z2306 111),Z3572⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),Z1513,(R (R Z2642 u119 119) u123 123),Z3789⟩,⟨(R u18 Z983 18),(R u39 Z1866 39),(R (R Z2934 u59 59) u61 61),(R Z3921 u76 76)⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,(R u120 Z1223 120),(R u98 Z2163 98),Z3333⟩,⟨(R u15 Z525 15),Z1394,Z2354,Z3615⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1657 u95 95) u128 128),(R u120 Z2691 120),Z3830⟩,⟨Z1037,(R u34 Z1918 34),Z2971,Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3947,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1051,(R u98 Z1942 98),Z2991⟩,⟨⟨(R u39 Z307 39),Z4058,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u120 Z1228 120),Z2179,Z3359⟩,⟨Z558,Z1400,Z2374,Z3632⟩,⟨(R u18 Z894 18),(R u34 (R u1 Z1669 1) 34),Z2706,Z3840⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3987,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1087 18),(R u48 (R u39 Z2013 39) 48),Z3086⟩,⟨⟨Z353,Z4081,Z353,Z353⟩,Z1271,Z2226,Z3464⟩,⟨(R u15 Z633 15),Z1433,Z2499,Z3704⟩,⟨Z924,Z1780,Z2762,Z3880⟩⟩,⟨⟨⟨Z186,Z4015,Z186,Z186⟩,(R (R Z1153 u31 31) u55 55),Z2089,Z3194⟩,⟨⟨(R u1 Z411 1),Z4126,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1305 18),Z2276,Z3538⟩,⟨Z671,Z1490,Z2594,Z3758⟩,⟨Z963,(R u98 Z1836 98),(R u120 Z2901 120),Z3907⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4035,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1208 u56 56),(R u34 Z2134 34),(R u63 Z3268 63)⟩,⟨⟨(R Z484 u2 2),Z4153,(R Z484 u2 2),(R Z484 u2 2)⟩,(R (R Z1364 u31 31) u59 59),(R u111 Z2317 111),Z3579⟩,⟨Z817,Z1526,Z2655,Z3800⟩,⟨(R u82 Z1007 82),Z1886,Z2948,(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1058,(R u98 Z1949 98),Z2997⟩,⟨⟨(R u15 Z314 15),Z4063,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1239,(R (R Z2196 u47 47) u59 59),Z3412⟩,⟨(R Z586 u16 16),Z1404,(R Z2378 u112 112),Z3639⟩,⟨(R u82 Z901 82),(R u98 Z1737 98),(R (R Z2726 u55 55) u61 61),Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3996,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1103 82),(R u120 Z2056 120),(R Z3094 u59 59)⟩,⟨⟨Z381,Z4097,Z381,Z381⟩,Z1280,Z2231,Z3489⟩,⟨Z643,(R Z1444 u76 76),Z2525,Z3719⟩,⟨Z938,(R (R Z1795 u97 97) u103 103),(R u120 Z2782 120),Z3884⟩⟩,⟨⟨⟨Z194,Z4019,Z194,Z194⟩,Z1161,Z2106,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z424 1),Z4131,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1323 82),Z2294,Z3543⟩,⟨Z701,(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3763⟩,⟨Z967,(R u98 Z1840 98),(R (R u120 (R Z2909 u119 119) 120) u128 128),Z3912⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1213,(R u98 Z2148 98),Z3317⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,Z1370,(R u48 Z2331 48),Z3594⟩,⟨(R (R Z829 u76 76) u112 112),(R (R Z1629 u16 16) u31 31),(R u120 Z2678 120),Z3808⟩,⟨(R u82 Z1011 82),(R (R Z1901 u97 97) u103 103),(R (R Z2961 u123 123) u125 125),(R Z3933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3959,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1065,(R u39 Z1965 39),Z3004⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4069,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1251,(R u111 Z2201 111),Z3439⟩,⟨(R u15 Z619 15),Z1412,(R u48 Z2446 48),Z3665⟩,⟨(R u82 Z907 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2745,Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4003,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1115 82),Z2067,Z3113⟩,⟨⟨Z394,Z4116,Z394,Z394⟩,Z1286,(R u48 Z2240 48),Z3496⟩,⟨Z653,Z1452,(R u34 (R u18 Z2551 18) 34),Z3726⟩,⟨Z949,(R u34 Z1810 34),Z2789,Z3896⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4026,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2115 u97 97),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4143,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1337 u94 94),(R (R Z2302 u47 47) u61 61),Z3559⟩,⟨(R Z722 u94 94),Z1504,Z2630,Z3774⟩,⟨(R u18 Z974 18),(R u39 Z1854 39),Z2920,Z3917⟩⟩,⟨⟨⟨Z276,Z4047,Z276,Z276⟩,(R u120 Z1217 120),(R u98 Z2157 98),Z3325⟩,⟨⟨(R u15 Z519 15),Z4166,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1390 u95 95) u123 123),(R u48 Z2341 48),Z3604⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1654 u94 94) u95 95) u128 128),Z2682,Z3816⟩,⟨Z1025,(R u34 Z1911 34),Z2966,(R Z3938 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3983,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3015⟩,⟨⟨Z332,Z4074,Z332,Z332⟩,Z1262,(R u111 Z2214 111),Z3456⟩,⟨Z628,Z1424,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3686⟩,⟨(R u82 Z914 82),(R u39 Z1763 39),(R (R Z2750 u119 119) u125 125),Z3868⟩⟩,⟨⟨⟨Z146,Z4011,Z146,Z146⟩,Z1130,Z2080,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z403,Z4121,Z403,Z403⟩,(R u18 Z1297 18),Z2252,Z3521⟩,⟨(R Z666 u79 79),(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3739⟩,⟨Z953,(R u98 Z1826 98),Z2799,Z3901⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4031,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1187,(R u34 Z2125 34),(R (R Z3229 u94 94) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1349,Z2309,Z3574⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1514,(R Z2643 u119 119),Z3791⟩,⟨(R u18 Z985 18),(R u39 Z1867 39),(R (R Z2935 u59 59) u61 61),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4051,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u120 Z1224 120),Z2166,Z3335⟩,⟨(R u15 Z529 15),Z1395,Z2361,Z3616⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1658 u94 94) u128 128),(R u120 Z2692 120),Z3833⟩,⟨Z1038,(R u98 Z1932 98),Z2972,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3950,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1052,(R u98 Z1943 98),Z2992⟩,⟨⟨(R u15 Z308 15),Z4059,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1229,(R (R Z2191 u47 47) u59 59),Z3380⟩,⟨(R (R Z559 u76 76) u79 79),Z1401,Z2375,Z3633⟩,⟨(R u18 Z896 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1088 18),(R u48 (R u39 Z2016 39) 48),Z3087⟩,⟨⟨(R Z375 u16 16),Z4083,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1273,(R u48 Z2228 48),Z3465⟩,⟨(R u15 Z634 15),Z1438,Z2511,Z3706⟩,⟨Z926,Z1781,(R Z2776 u56 56),Z3881⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4016,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R (R Z1154 u31 31) u55 55),Z2093,Z3195⟩,⟨⟨(R u1 Z417 1),Z4127,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1306 18),Z2281,Z3539⟩,⟨Z681,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2597,Z3759⟩,⟨Z964,(R u98 Z1837 98),(R u120 Z2904 120),Z3908⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4036,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1210,(R u34 Z2135 34),(R u63 (R u48 Z3270 48) 63)⟩,⟨⟨Z491,Z4155,Z491,Z491⟩,(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3587⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1606,Z2656,Z3803⟩,⟨(R u82 Z1008 82),Z1888,Z2958,(R Z3929 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1059,(R u98 Z1950 98),Z2998⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4064,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1242,(R u111 Z2197 111),Z3432⟩,⟨(R Z588 u16 16),Z1406,(R Z2379 u112 112),Z3641⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),Z2732,Z3849⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3997,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1108 82),(R (R Z2059 u103 103) u112 112),(R Z3096 u59 59)⟩,⟨⟨Z387,Z4099,Z387,Z387⟩,Z1282,Z2233,Z3491⟩,⟨Z650,(R Z1445 u76 76),(R Z2537 u97 97),Z3721⟩,⟨Z940,Z1799,(R u120 Z2783 120),Z3885⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4020,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1177 u95 95) u119 119),Z2109,(R Z3200 u61 61)⟩,⟨⟨(R u1 Z426 1),Z4132,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1328 82),(R (R Z2297 u47 47) u61 61),Z3545⟩,⟨(R Z718 u94 94),Z1501,(R (R Z2620 u55 55) u59 59),Z3764⟩,⟨Z970,(R u98 Z1841 98),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3913⟩⟩,⟨⟨⟨Z244,Z4043,Z244,Z244⟩,Z1214,(R u98 Z2151 98),Z3318⟩,⟨⟨(R u15 Z513 15),Z4160,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1375,(R u48 Z2332 48),Z3595⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1630 u16 16) u31 31),(R u120 Z2679 120),Z3809⟩,⟨(R u82 Z1012 82),Z1905,(R Z2963 u125 125),(R Z3934 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3960,Z88,Z88⟩,Z1069,(R u39 Z1971 39),Z3007⟩,⟨⟨(R u39 Z319 39),Z4071,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1256,(R u111 Z2203 111),Z3445⟩,⟨(R u15 Z621 15),Z1413,(R u48 Z2449 48),Z3670⟩,⟨(R u82 Z909 82),Z1746,(R (R Z2747 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),Z2070,Z3117⟩,⟨⟨Z395,Z4117,Z395,Z395⟩,Z1288,(R u48 Z2241 48),Z3500⟩,⟨Z654,Z1453,(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨Z950,(R u34 Z1811 34),(R u120 Z2793 120),Z3898⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4027,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1182,Z2117,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4144,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,(R u111 Z2303 111),Z3560⟩,⟨(R Z723 u94 94),Z1510,Z2636,Z3784⟩,⟨(R u18 Z981 18),(R u39 Z1855 39),Z2921,(R Z3918 u76 76)⟩⟩,⟨⟨⟨Z281,Z4048,Z281,Z281⟩,(R u120 Z1218 120),(R u98 Z2160 98),Z3327⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,(R (R Z1392 u95 95) u123 123),(R u48 Z2343 48),Z3613⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z1655 u94 94) u95 95) u128 128),Z2683,Z3817⟩,⟨Z1027,(R u34 Z1916 34),Z2968,(R Z3939 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3984,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1076,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3016⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4076,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1264,(R Z2220 u123 123),Z3460⟩,⟨(R u15 Z630 15),Z1425,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3688⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z1764 39),(R (R Z2752 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4012,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1132,Z2083,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z405,Z4122,Z405,Z405⟩,(R u18 Z1299 18),Z2257,Z3524⟩,⟨(R Z667 u79 79),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3741⟩,⟨Z960,(R u98 Z1827 98),Z2804,Z3902⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4032,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1190,(R u34 Z2128 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z452 65),Z4150,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1355,Z2311,Z3575⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1515,(R (R Z2645 u119 119) u123 123),Z3792⟩,⟨(R u82 Z997 82),(R u39 Z1868 39),(R (R Z2938 u59 59) u61 61),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4054,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1225,Z2170,Z3337⟩,⟨(R u15 Z530 15),Z1397,Z2362,Z3618⟩,⟨(R u18 Z887 18),(R u34 (R u1 Z1663 1) 34),Z2693,Z3835⟩,⟨Z1039,(R u98 Z1936 98),Z2978,Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
