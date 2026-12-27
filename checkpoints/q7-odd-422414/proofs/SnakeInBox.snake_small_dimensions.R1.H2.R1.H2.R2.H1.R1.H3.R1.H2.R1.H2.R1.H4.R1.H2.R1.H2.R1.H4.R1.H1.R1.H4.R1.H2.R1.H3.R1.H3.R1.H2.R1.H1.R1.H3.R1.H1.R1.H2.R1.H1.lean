import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2083030 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 113259361976336) (lf 90119) (lf 90119)) (lf 123156108083344) (lf 4899528713) (lf 130307900137643)) (node (node (lf 95118293082253) (lf 12482723875) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431499) (lf 13893197967) (lf 16443416757)) (node (node (lf 5570453523) (lf 16241279040) (lf 5570453523) (lf 5570453523)) (lf 132503030800529) (lf 14564368533) (lf 3195173)) (node (lf 50029859659787) (lf 1414163272303001626) (lf 121510733389981) (lf 3293529))) (node (node (node (lf 2617434119) (lf 10201071640) (lf 2617434119) (lf 2617434119)) (lf 1482915) (lf 50033081294923) (lf 139104127639757)) (node (node (lf 43433863667727) (lf 16241279011) (lf 43433863667727) (lf 43433863667727)) (lf 4094009357) (lf 53331750363153) (lf 1711436585662906428)) (node (node (lf 117108525703317) (lf 133054732320846) (lf 117108525703317) (lf 117108525703317)) (lf 133602810945683) (lf 53332287348761) (lf 3522863)) (node (lf 51129237069837) (lf 68723839311931) (lf 15034171598) (lf 3342691))) (node (node (node (lf 92918464454791) (lf 102265050841116) (lf 92918464454791) (lf 92918464454791)) (lf 12282290311) (lf 1053955576194228362) (lf 1657386792259289136)) (node (node (lf 44533509398541) (lf 138550143057966) (lf 44533509398541) (lf 44533509398541)) (lf 11142049619144025096206) (lf 132505178546321) (lf 3260675)) (node (node (lf 100615582834823) (lf 128657893703776) (lf 100615582834823) (lf 100615582834823)) (lf 7852236853) (lf 1558296054712647754) (lf 3309885)) (node (lf 8117414157133615939724) (lf 851282596235411612) (lf 13060808269526108487714) (lf 3408241))) (node (node (node (lf 10403029131) (lf 12482723870) (lf 10403029131) (lf 10403029131)) (lf 15637815465) (lf 14832771277) (lf 134706483716275)) (node (node (lf 114910844690577) (lf 12482953274) (lf 114910844690577) (lf 114910844690577)) (lf 35737416622121) (lf 119860996235410) (lf 3211543)) (node (lf 119307280490633) (lf 100617327796375) (lf 53332555816989) (lf 3342663)) (node (lf 35736342749201) (lf 11953940565911115726914) (lf 1974505) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 9664503824) (lf 1138823) (lf 1138823)) (lf 417827) (lf 5973286921) (lf 129758144315562)) (node (node (lf 918828891648401546) (lf 1335363) (lf 918828891648401546) (lf 918828891648401546)) (lf 129205167055019) (lf 53331750412365) (lf 712759)) (node (node (lf 14161191059) (lf 14630469699) (lf 14161191059) (lf 14161191059)) (lf 1080961229026295952) (lf 5973401683) (lf 3326245)) (node (lf 120407060603027) (lf 103916399648923) (lf 139103322218701) (lf 3490139))) (node (node (node (lf 11208302727) (lf 119856968712216) (lf 11208302727) (lf 11208302727)) (lf 98967590600866) (lf 50033081278475) (lf 139104396091565)) (node (node (lf 96216999387271) (lf 100067235512366) (lf 96216999387271) (lf 96216999387271)) (lf 12684992683) (lf 132505178595533) (lf 139104664395965)) (node (node (lf 17044108140563) (lf 827478) (lf 17044108140563) (lf 17044108140563)) (lf 133603213598867) (lf 12691760790363645214744) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 68723839311925) (lf 1585320401323098144) (lf 3342697))) (node (node (node (lf 900812294115631238) (lf 10469687324) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825541159) (lf 5436448843) (lf 132506789224625)) (node (node (lf 79724190736521) (lf 113261912113206) (lf 79724190736521) (lf 79724190736521)) (lf 1360112928808026126) (lf 8855378520966094717072) (lf 3449251)) (node (node (lf 48929945346069) (lf 16107044965) (lf 48929945346069) (lf 48929945346069)) (lf 12685058197) (lf 14832853203) (lf 3473729)) (node (lf 1288047087694594070) (lf 1135011022027194524) (lf 860261) (lf 3539313))) (node (node (node (lf 11476787339) (lf 704542) (lf 11476787339) (lf 11476787339)) (lf 32438747504683) (lf 14832738445) (lf 134156727894194)) (node (node (lf 7674638256168252850316) (lf 128655343566906) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 62125695688721) (lf 6241820755) (lf 3277083)) (node (lf 972861642219094152) (lf 12282282134) (lf 68725987057749) (lf 3359055)) (node (lf 35736342732817) (lf 14228750536) (lf 1908905) (lf 3539325)))) (node (node (node (node (lf 1335435) (lf 138548129792016) (lf 1335435) (lf 1335435)) (lf 1466531) (lf 13490512009) (lf 68727060930667)) (node (node (lf 17043571204103) (lf 1335382) (lf 17043571204103) (lf 17043571204103)) (lf 8633859947400709554314) (lf 62127843434569) (lf 1999080)) (node (node (lf 12013756563) (lf 16241279043) (lf 12013756563) (lf 12013756563)) (lf 32439284424723) (lf 5839151175) (lf 3162411)) (node (lf 120409073868947) (lf 103366643826858) (lf 139103053652125) (lf 3375457))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 96218610196615) (lf 129206509478091) (lf 1080994218401956012)) (node (node (lf 113811198697607) (lf 113261375242286) (lf 113811198697607) (lf 113811198697607)) (lf 11879686285) (lf 114912858284177) (lf 139104597278908)) (node (node (lf 47832447000599) (lf 16912449622) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 15101272265) (lf 3277113)) (node (lf 121506572230797) (lf 95509714816837451367415836) (lf 15101305049) (lf 3457387))) (node (node (node (lf 1006739467) (lf 128653330300956) (lf 1006739467) (lf 1006739467)) (lf 7046832169) (lf 7315529805) (lf 132506722107568)) (node (node (lf 97317584773263) (lf 12214640694) (lf 97317584773263) (lf 97317584773263)) (lf 792729753094504590) (lf 63228026200147) (lf 3383707)) (node (node (lf 84628054252200188107210772) (lf 133056611369066) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1499191) (lf 121510733373595) (lf 3178821)) (node (lf 1318945) (lf 1441187618913386528) (lf 15638225063) (lf 3252619))) (node (node (node (lf 13624500363) (lf 15704342558) (lf 13624500363) (lf 13624500363)) (lf 58827831894059) (lf 1504246261309063238) (lf 13724904574675183108148)) (node (node (lf 1543675923) (lf 548928) (lf 1543675923) (lf 1543675923)) (lf 62126769446953) (lf 5973385237) (lf 3522845)) (node (lf 17044376608787) (lf 35737953558553) (lf 68725987057693) (lf 3539279)) (node (lf 53330676293657) (lf 12027628456416746422278) (lf 1925227) (lf 9663922192)))) (node (node (node (node (lf 1006706695) (lf 10939990040) (lf 1006706695) (lf 1006706695)) (lf 434221) (lf 14564270217) (lf 110016824868412175078228012)) (node (node (lf 25840603750411) (lf 15033720928) (lf 25840603750411) (lf 25840603750411)) (lf 4094009387) (lf 62127843434513) (lf 2072701)) (node (node (lf 10182981059645284720658) (lf 123159127523406) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 100617462112403) (lf 1777753) (lf 3359023)) (node (lf 981886983818403978) (lf 1548349) (lf 9298167940976811278492) (lf 3514795))) (node (node (node (lf 7305658333200028598407) (lf 10469269532) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11342766215) (lf 129207314800843) (lf 62129722499121)) (node (node (lf 927837190347636870) (lf 11677769774) (lf 927837190347636870) (lf 927837190347636870)) (lf 15906218125) (lf 123709085556881) (lf 3162371)) (node (node (lf 47830836371463) (lf 131956025983066) (lf 47830836371463) (lf 47830836371463)) (lf 4094107701) (lf 1008925627771322520) (lf 3473723)) (node (lf 121508719730829) (lf 139100906021037) (lf 15101272225) (lf 3309933))) (node (node (node (lf 2885902347) (lf 286750) (lf 2885902347) (lf 2885902347)) (lf 11879653543) (lf 14027432139) (lf 7852679251)) (node (node (lf 97317584773261) (lf 138550679928886) (lf 97317584773261) (lf 97317584773261)) (lf 96768768655502) (lf 102158438002440724053245970) (lf 3244303)) (node (node (lf 119307280507029) (lf 138554706460786) (lf 119307280507029) (lf 119307280507029)) (lf 3825655831) (lf 990912328639266970) (lf 3293509)) (node (lf 53328528793629) (lf 680003) (lf 15570878630) (lf 3449251))) (node (node (node (lf 112709673787531) (lf 11677319203) (lf 112709673787531) (lf 112709673787531)) (lf 90068884532266470469812234) (lf 14027448523) (lf 139104664576213)) (node (node (lf 3422740499) (lf 15033172032) (lf 3422740499) (lf 3422740499)) (lf 97318524493969) (lf 16443416787) (lf 3473695)) (node (lf 50031738724379) (lf 11511025036863824265240) (lf 139103322218715) (lf 3424599)) (node (lf 123705863938193) (lf 113263121064070) (lf 1630362445917274154) (lf 100065222246416))))) (node (node (node (node (node (lf 155655) (lf 9664380944) (lf 155655) (lf 155655)) (lf 1335331) (lf 5973352521) (lf 129207851638955)) (node (node (lf 112710479126669) (lf 12483584058) (lf 112710479126669) (lf 112710479126669)) (lf 129205167038635) (lf 13893165199) (lf 1135041812513849524)) (node (node (lf 10134659219) (lf 16912449600) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 16443482325) (lf 3227941)) (node (lf 50031738740763) (lf 1414163272302936090) (lf 139103053766813) (lf 3359067))) (node (node (node (lf 4764917767) (lf 10201096216) (lf 4764917767) (lf 4764917767)) (lf 1417385) (lf 58829174317131) (lf 139104127639725)) (node (node (lf 81605370651179753903570950) (lf 16241680498) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7315365933) (lf 62128917192721) (lf 1711436585126035516)) (node (node (lf 954862087250813074) (lf 138552290541646) (lf 954862087250813074) (lf 954862087250813074)) (lf 102816619585683) (lf 48934106505241) (lf 3162419)) (node (lf 51131384569883) (lf 68723570860085) (lf 1843297) (lf 3178857))) (node (node (node (lf 92919001391241) (lf 10469507100) (lf 92919001391241) (lf 92919001391241)) (lf 6715398561535624495238) (lf 1053962173263995018) (lf 132507057856721)) (node (node (lf 82208726765350394861289480) (lf 102266795671606) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1360113478899417126) (lf 132506252353681) (lf 3293443)) (node (node (lf 83573018345606) (lf 131956428636256) (lf 83573018345606) (lf 83573018345606)) (lf 12685058227) (lf 1558296054712647706) (lf 3350935)) (node (lf 8117414155484147122316) (lf 1135011022429913260) (lf 16309379299) (lf 3457393))) (node (node (node (lf 11476770955) (lf 524318) (lf 11476770955) (lf 11476770955)) (lf 15637749897) (lf 15906513101) (lf 134706483585203)) (node (node (lf 6493974569610265067656) (lf 119859250413626) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 62125695688745) (lf 133055135768722) (lf 3277079)) (node (lf 720660063086346376) (lf 12282380454) (lf 68725718605909) (lf 3162443)) (node (lf 53328528793617) (lf 1679561) (lf 16175145161) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 128652524994576) (lf 1204359) (lf 1204359)) (lf 811043) (lf 14027399367) (lf 1062978719843958954)) (node (node (lf 918828892453707914) (lf 13825064995) (lf 918828892453707914) (lf 918828892453707914)) (lf 129204361715851) (lf 62127843434573) (lf 205616325509174)) (node (node (lf 10403111059) (lf 15033172035) (lf 10403111059) (lf 10403111059)) (lf 1080961228892078224) (lf 5973401671) (lf 3162407)) (node (lf 102814874558603) (lf 103916399583387) (lf 123709890863261) (lf 3539291))) (node (node (node (lf 13355786375) (lf 123155503644696) (lf 13355786375) (lf 13355786375)) (lf 1368103) (lf 99739700883462732043010058) (lf 132507057627309)) (node (node (lf 113809185431687) (lf 102266258800686) (lf 113809185431687) (lf 113809185431687)) (lf 11611234445) (lf 114912858316945) (lf 139104127525053)) (node (node (lf 17044108140551) (lf 15704342614) (lf 17044108140551) (lf 17044108140551)) (lf 6863008549520194945170) (lf 15101272277) (lf 3424567)) (node (lf 121506840682651) (lf 35738221912093) (lf 1585320401323032608) (lf 3359083))) (node (node (node (lf 900812294652502150) (lf 119857237147676) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766631) (lf 6241755211) (lf 132506990739664)) (node (node (lf 88520417992845) (lf 12214517814) (lf 88520417992845) (lf 88520417992845)) (lf 97318524510375) (lf 1728595) (lf 3482023)) (node (node (lf 48930482233367) (lf 16241279077) (lf 48930482233367) (lf 48930482233367)) (lf 16443220149) (lf 14832853195) (lf 3506497)) (node (lf 1288047087694594062) (lf 35738222010417) (lf 893029) (lf 3277173))) (node (node (node (lf 13624270987) (lf 14630469662) (lf 13624270987) (lf 13624270987)) (lf 58827026571307) (lf 15906480269) (lf 134156727763122)) (node (node (lf 7674638256168252850312) (lf 131953878499386) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416605713) (lf 7852433491) (lf 3375389)) (node (lf 972865490711134344) (lf 100617260679318) (lf 53332555767837) (lf 3408207)) (node (lf 53328528777233) (lf 1630279) (lf 16175145161) (lf 3383707)))) (node (node (node (node (lf 1335443) (lf 85772107743256) (lf 1335443) (lf 1335443)) (lf 1859747) (lf 14564335817) (lf 62129722712141)) (node (node (lf 25840603766799) (lf 14630469667) (lf 25840603766799) (lf 25840603766799)) (lf 8633913990596238000266) (lf 44535523123217) (lf 1999064)) (node (node (lf 14161240211) (lf 16912449603) (lf 14161240211) (lf 14161240211)) (lf 63225878470707) (lf 5839151127) (lf 3244331)) (node (lf 120409073868939) (lf 103366643826842) (lf 9298167940976811344076) (lf 3408225))) (node (node (node (lf 11208417415) (lf 133051108442136) (lf 11208417415) (lf 11208417415)) (lf 11745435815) (lf 113813212455051) (lf 1135037413930401964)) (node (node (lf 927820697673220230) (lf 11677646894) (lf 927820697673220230) (lf 927820697673220230)) (lf 15906250925) (lf 132506252353743) (lf 139104060407996)) (node (node (lf 30238650327059) (lf 123159932829786) (lf 30238650327059) (lf 30238650327059)) (lf 3825639475) (lf 123709622395033) (lf 3309881)) (node (lf 121508719763613) (lf 103916399665309) (lf 15101305041) (lf 3506539))) (node (node (node (lf 1812062219) (lf 131951865233436) (lf 1812062219) (lf 1812062219)) (lf 3825541129) (lf 5436448781) (lf 1085497268139327664)) (node (node (lf 114910844559503) (lf 128655075131446) (lf 114910844559503) (lf 114910844559503)) (lf 96768768688294) (lf 63228026216531) (lf 3178761)) (node (node (lf 84628054252200188107210760) (lf 138554169589866) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3825655859) (lf 14698569931) (lf 3195205)) (node (lf 18144022470681) (lf 1441187618644951072) (lf 15637995687) (lf 3277175))) (node (node (node (lf 7453250302387237781643) (lf 16107044894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827026554891) (lf 1504246261309063182) (lf 16980549875)) (node (node (lf 1812111379) (lf 13825065024) (lf 1812111379) (lf 1812111379)) (lf 62126769446929) (lf 7852433429) (lf 3359007)) (node (lf 17044376608779) (lf 35737953542169) (lf 105181121531399715324264476) (lf 3211601)) (node (lf 53330676293649) (lf 13893181639) (lf 59930564976683) (lf 9663963152)))) (node (node (node (node (lf 4764803079) (lf 95667712540696) (lf 4764803079) (lf 4764803079)) (lf 10773348927599370633250) (lf 15638012041) (lf 139104396091627)) (node (node (lf 43432789794827) (lf 1335397) (lf 43432789794827) (lf 43432789794827)) (lf 7315234859) (lf 62128917192781) (lf 68726792364093)) (node (node (lf 86321931657363) (lf 13825253454) (lf 86321931657363) (lf 86321931657363)) (lf 133602945179827) (lf 53332287348821) (lf 3408175)) (node (lf 981886983751221386) (lf 35738222026805) (lf 1843419) (lf 3539297))) (node (node (node (lf 9740205152083120300038) (lf 10940022812) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 100617059360903) (lf 129206509461643) (lf 1657386792527921232)) (node (node (lf 1187857) (lf 128654538260526) (lf 1187857) (lf 1187857)) (lf 8707709976289488486540) (lf 132505178579089) (lf 3187075)) (node (node (lf 47832447049751) (lf 133055537627226) (lf 47832447049751) (lf 47832447049751)) (lf 3825639445) (lf 1794139) (lf 3506491)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 15101206689) (lf 3342701))) (node (node (node (lf 5033385995) (lf 1335326) (lf 5033385995) (lf 5033385995)) (lf 11342766217) (lf 14832738507) (lf 7718330419)) (node (node (lf 114910844559501) (lf 12482773050) (lf 114910844559501) (lf 114910844559501)) (lf 96218677297294) (lf 133605361361107) (lf 3457297)) (node (lf 119307817394327) (lf 3691405351) (lf 1810525) (lf 3342661)) (node (lf 18144022437905) (lf 811075) (lf 15168225446) (lf 3187075))) (node (node (node (lf 95118293049483) (lf 11678277678) (lf 95118293049483) (lf 95118293049483)) (lf 102816082665643) (lf 14027448463) (lf 139104664576181)) (node (node (lf 5570224147) (lf 827456) (lf 5570224147) (lf 5570224147)) (lf 132503030849705) (lf 14295916693) (lf 3490079)) (node (lf 32437673615379) (lf 1531963) (lf 139103053766869) (lf 3473751)) (node (lf 123705863905425) (lf 1646665) (lf 1630361895557480490) (lf 102264245534736))))) (node (node (node (node (node (lf 548871) (lf 119856431841296) (lf 548871) (lf 548871)) (lf 319523) (lf 7047094345) (lf 129758144512202)) (node (node (lf 112711552868493) (lf 524323) (lf 112711552868493) (lf 112711552868493)) (lf 129204227498123) (lf 936862535504150670) (lf 942167)) (node (node (lf 10403094675) (lf 13825065027) (lf 10403094675) (lf 10403094675)) (lf 1080961229026328744) (lf 14832803989) (lf 3260709)) (node (lf 85232590957988797898440714) (lf 1414162721943142426) (lf 139103322218709) (lf 3391835))) (node (node (node (lf 9597689991) (lf 113259898847256) (lf 9597689991) (lf 9597689991)) (lf 1482921) (lf 58829979623499) (lf 130307900154029)) (node (node (lf 96216999387275) (lf 16912449571) (lf 96216999387275) (lf 96216999387275)) (lf 7315234829) (lf 101553901283135817486237712) (lf 139104664527069)) (node (node (lf 954862087519248530) (lf 14630469718) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213631667) (lf 53332287332377) (lf 3309875)) (node (lf 85835946946058649289785356) (lf 68723570860061) (lf 53332555735073) (lf 3211625))) (node (node (node (lf 110511187435657) (lf 10469531676) (lf 110511187435657) (lf 110511187435657)) (lf 1384489) (lf 1053962173398212746) (lf 132507057856689)) (node (node (lf 82209907429036952849072140) (lf 12214337590) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360113478899417102) (lf 8855446076609906966728) (lf 3326211)) (node (node (lf 100065692762246) (lf 133055940280416) (lf 100065692762246) (lf 100065692762246)) (lf 12148170901) (lf 1558296054712582170) (lf 3375425)) (node (lf 8117414157133615890572) (lf 1135011022429913244) (lf 133056612294818) (lf 3482023))) (node (node (node (lf 13624254603) (lf 548894) (lf 13624254603) (lf 13624254603)) (lf 1044931881915957384) (lf 14027432077) (lf 133605898215603)) (node (node (lf 7674566190327676371080) (lf 123157785346106) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 35737416622097) (lf 1744981) (lf 3522841)) (node (lf 7969714099905612644488) (lf 12282380438) (lf 68725718605901) (lf 3244363)) (node (lf 53330676293663) (lf 1745097) (lf 16175145129) (lf 3473789)))) (node (node (node (node (lf 1335431) (lf 131951059927056) (lf 1335431) (lf 1335431)) (lf 1368227) (lf 14564270279) (lf 129207784521898)) (node (node (lf 1171471) (lf 13825761358) (lf 1171471) (lf 1171471)) (lf 129205167022219) (lf 44535523155985) (lf 16443580633)) (node (node (lf 12013723795) (lf 15704342595) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 48934106488855) (lf 3211559)) (node (lf 120407060603019) (lf 102816351084699) (lf 139103322218653) (lf 3244381))) (node (node (node (lf 10134610055) (lf 10201374744) (lf 10134610055) (lf 10134610055)) (lf 10846928731713944436742) (lf 99740291179273090748661770) (lf 139104127393965)) (node (node (lf 113811198713999) (lf 11677466670) (lf 113811198713999) (lf 113811198713999)) (lf 15906218155) (lf 123709085573321) (lf 139104597410012)) (node (node (lf 30238650343447) (lf 16107044950) (lf 30238650343447) (lf 30238650343447)) (lf 8929043885775664726162) (lf 123709622493337) (lf 3178809)) (node (lf 86322065875085) (lf 68723839311917) (lf 1585320401054597152) (lf 3391851))) (node (node (node (lf 900812294652559497) (lf 123155772080156) (lf 900812294652559497) (lf 900812294652559497)) (lf 3825606697) (lf 7315497035) (lf 132506990739632)) (node (node (lf 97316511015053) (lf 119858981978166) (lf 97316511015053) (lf 97316511015053)) (lf 97318524510351) (lf 50033618231379) (lf 3514795)) (node (node (lf 48932092846103) (lf 16912449637) (lf 48932092846103) (lf 48932092846103)) (lf 16443154581) (lf 14832853147) (lf 3522881)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 958565) (lf 3309941))) (node (node (node (lf 11476885643) (lf 15033171998) (lf 11476885643) (lf 11476885643)) (lf 58827831877675) (lf 8707854109071898132620) (lf 133605831098546)) (node (node (lf 7674638256168252833928) (lf 133053390143546) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 5704933397) (lf 3391773)) (node (lf 972865490711117960) (lf 35737953558581) (lf 68725987057741) (lf 3457359)) (node (lf 53330676293661) (lf 47834058006599) (lf 16175145129) (lf 83572547584016)))) (node (node (node (node (lf 89070240874630) (lf 10200793112) (lf 89070240874630) (lf 89070240874630)) (lf 368681) (lf 15638077641) (lf 68727060930637)) (node (node (lf 43432789811215) (lf 14631067738) (lf 43432789811215) (lf 43432789811215)) (lf 1417261) (lf 62128917192783) (lf 16376463576)) (node (node (lf 14161436819) (lf 13825130574) (lf 14161436819) (lf 14161436819)) (lf 92487031301390908245950482) (lf 5839052823) (lf 3309867)) (node (lf 981870491076804746) (lf 103366643761306) (lf 8265136760400524181660) (lf 3473761))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 100616656707719) (lf 129207314784459) (lf 1135039063399170220)) (node (node (lf 927837190414786698) (lf 119858445107246) (lf 927837190414786698) (lf 927837190414786698)) (lf 12684992653) (lf 132505178595473) (lf 1139544861982818492)) (node (node (lf 47830836371475) (lf 14630559834) (lf 47830836371475) (lf 47830836371475)) (lf 4094074931) (lf 15101272217) (lf 3359035)) (node (lf 121506572181645) (lf 139100906021045) (lf 15101304993) (lf 3539307))) (node (node (node (lf 2885804043) (lf 133051376877596) (lf 2885804043) (lf 2885804043)) (lf 7046897705) (lf 7315628109) (lf 1990771)) (node (node (lf 97316510998665) (lf 131953610063926) (lf 97316510998665) (lf 97316510998665)) (lf 792729753094504590) (lf 50033618214931) (lf 3211529)) (node (node (lf 84628054252200188107194376) (lf 133057014022256) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 31339772698647) (lf 14698569883) (lf 3227973)) (node (lf 18144022470673) (lf 581699) (lf 15571108038) (lf 3309943))) (node (node (node (lf 42333143965709) (lf 16241279006) (lf 42333143965709) (lf 42333143965709)) (lf 90067113590792198824411146) (lf 1504246261309030414) (lf 16443662549)) (node (node (lf 5570207763) (lf 704576) (lf 5570207763) (lf 5570207763)) (lf 97318524526737) (lf 14564368595) (lf 3408159)) (node (lf 32437673631771) (lf 35737953443865) (lf 123709890978005) (lf 3162451)) (node (lf 88521223381137) (lf 13490512007) (lf 1630362445917470794) (lf 10939924496)))) (node (node (node (node (lf 1543626759) (lf 100065759117336) (lf 1543626759) (lf 1543626759)) (lf 1384611) (lf 8560262142083443769480) (lf 132507057873101)) (node (node (lf 25840603750407) (lf 16107044899) (lf 25840603750407) (lf 25840603750407)) (lf 4094042157) (lf 53331750395921) (lf 1711436585663037532)) (node (node (lf 99516071190675) (lf 128656685744206) (lf 99516071190675) (lf 99516071190675)) (lf 102816485367955) (lf 48934106603545) (lf 3457327)) (node (lf 1286173) (lf 35738222026797) (lf 1843407) (lf 3162467))) (node (node (node (lf 9740205152083657170950) (lf 95667980976156) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12282355879) (lf 129207314768011) (lf 1657386792527921200)) (node (node (lf 44531361898509) (lf 131953073193006) (lf 44531361898509) (lf 44531361898509)) (lf 1433647) (lf 132506252353737) (lf 3195139)) (node (node (lf 84023517546404981246148614) (lf 138553095848026) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852204085) (lf 51133398278219) (lf 3522875)) (node (lf 8117288054694580748428) (lf 139100905971869) (lf 1013430876934635680) (lf 3285391))) (node (node (node (lf 5033517067) (lf 11677319198) (lf 5033517067) (lf 5033517067)) (lf 15637749927) (lf 15906480331) (lf 7718199347)) (node (node (lf 97317584773257) (lf 12482797626) (lf 97317584773257) (lf 97317584773257)) (lf 1450033) (lf 133604958691475) (lf 3490065)) (node (lf 119307280507017) (lf 3691307031) (lf 53332555817045) (lf 3211591)) (node (lf 35736342749209) (lf 630857) (lf 1908841) (lf 3219847))) (node (node (node (lf 112710479093899) (lf 12214255651) (lf 112710479093899) (lf 112710479093899)) (lf 96218878664843) (lf 13893198023) (lf 16980549845)) (node (node (lf 3422773267) (lf 15704342592) (lf 3422773267) (lf 3422773267)) (lf 132503030849681) (lf 14832836821) (lf 3522847)) (node (lf 50029859659795) (lf 33539064422427) (lf 121510733455517) (lf 3539287)) (node (lf 123156108116120) (lf 5973286983) (lf 130307900334283) (lf 9664200720))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 123154966773776) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 352291) (lf 7047159881) (lf 129758144512170)) (node (node (lf 112711552966797) (lf 1335360) (lf 112711552966797) (lf 112711552966797)) (lf 102816082649227) (lf 1712209) (lf 942135)) (node (node (lf 12013707411) (lf 704579) (lf 12013707411) (lf 12013707411)) (lf 1080961229026328720) (lf 16443416725) (lf 3309861)) (node (lf 102814874558611) (lf 103916399648939) (lf 123709890928797) (lf 3473755))) (node (node (node (lf 10134560903) (lf 10201251864) (lf 10134560903) (lf 10134560903)) (lf 1482925) (lf 58829979639883) (lf 139104396091597)) (node (node (lf 113809185431691) (lf 16912769148) (lf 113809185431691) (lf 113809185431691)) (lf 11879686315) (lf 123709085573325) (lf 139104664527037)) (node (node (lf 1237015) (lf 15033172054) (lf 1237015) (lf 1237015)) (lf 133602945163411) (lf 53332287234073) (lf 3326259)) (node (lf 85837127663781805736280084) (lf 35738221977629) (lf 1585320401323098192) (lf 3309929))) (node (node (node (lf 110512261177481) (lf 113260167282716) (lf 110512261177481) (lf 110512261177481)) (lf 3288670247) (lf 1679437) (lf 132507057660081)) (node (node (lf 82209907429036952849072136) (lf 12214362166) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899384334) (lf 8265082710607389065360) (lf 3350935)) (node (node (lf 1253401) (lf 138553498501216) (lf 1253401) (lf 1253401)) (lf 16443154611) (lf 1558295504352788506) (lf 3408193)) (node (lf 17044242358287) (lf 1135011022429847708) (lf 827491) (lf 3506545))) (node (node (node (lf 10403045515) (lf 13825064990) (lf 10403045515) (lf 10403045515)) (lf 1400875) (lf 15906611405) (lf 134156727894226)) (node (node (lf 7674638247921714299016) (lf 12483076154) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62126769446959) (lf 5973385299) (lf 3244315)) (node (lf 972865490711134356) (lf 100617260679318) (lf 68725718605853) (lf 3342667)) (node (lf 35736342732825) (lf 1745101) (lf 1908937) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 133050571571216) (lf 1204363) (lf 1204363)) (lf 1400995) (lf 15638012103) (lf 1941613)) (node (node (lf 17043571204107) (lf 704547) (lf 17043571204107) (lf 17043571204107)) (lf 6862972516324592599178) (lf 53331750412361) (lf 16376463576)) (node (node (lf 14161207443) (lf 16107044931) (lf 14161207443) (lf 14161207443)) (lf 32439284441139) (lf 5973401623) (lf 3309863)) (node (lf 120409073885339) (lf 846779546229620890) (lf 139103053717661) (lf 3318163))) (node (node (node (lf 11208351879) (lf 128653061865496) (lf 11208351879) (lf 11208351879)) (lf 100617059377319) (lf 99740291233316286277107722) (lf 1135039063399415980)) (node (node (lf 113811198697611) (lf 11677491246) (lf 113811198697611) (lf 113811198697611)) (lf 12685025453) (lf 132505178595529) (lf 139104597409980)) (node (node (lf 47830836387863) (lf 16241279062) (lf 47830836387863) (lf 47830836387863)) (lf 8929061900174174208146) (lf 14564368537) (lf 3211577)) (node (lf 121506572230805) (lf 68723839311901) (lf 12986944727638820388896) (lf 3441003))) (node (node (node (lf 1138699) (lf 10469810204) (lf 1138699) (lf 1138699)) (lf 3288670217) (lf 6241787981) (lf 132506990543024)) (node (node (lf 114908697059465) (lf 123157516910646) (lf 114908697059465) (lf 114908697059465)) (lf 97318524477583) (lf 47834460741651) (lf 3547567)) (node (node (lf 48932092846101) (lf 131957099724906) (lf 48932092846101) (lf 48932092846101)) (lf 1098981675319574676) (lf 121510733439179) (lf 3547567)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 15638225095) (lf 3342709))) (node (node (node (lf 13624369291) (lf 827422) (lf 13624369291) (lf 13624369291)) (lf 32438747488267) (lf 1695823) (lf 2007157)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 35737416572945) (lf 7852466261) (lf 3490077)) (node (lf 1269787) (lf 35737953558569) (lf 53332555702301) (lf 3490127)) (node (lf 35736342700049) (lf 47834057990151) (lf 15638012073) (lf 85771570872336)))) (node (node (node (node (lf 1105927) (lf 10200834072) (lf 1105927) (lf 1105927)) (lf 434217) (lf 15638143177) (lf 110016382146554406048989228)) (node (node (lf 43433863553039) (lf 15033172003) (lf 43433863553039) (lf 43433863553039)) (lf 3288703019) (lf 53331750412305) (lf 1900760)) (node (node (lf 46731190542357) (lf 119860592590926) (lf 46731190542357) (lf 46731190542357)) (lf 102816619602099) (lf 12617969311018801217558) (lf 3326251)) (node (lf 981886983818403986) (lf 102816283967642) (lf 9298167940976811344028) (lf 3490145))) (node (node (node (lf 13356032135) (lf 10469228572) (lf 13356032135) (lf 13356032135)) (lf 12282306727) (lf 129206375243915) (lf 1974385)) (node (node (lf 927837190414786694) (lf 123156980039726) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906349229) (lf 132506252353741) (lf 1139544861982818492)) (node (node (lf 30238650327047) (lf 128657491050586) (lf 30238650327047) (lf 30238650327047)) (lf 7852171315) (lf 14564270233) (lf 3391803)) (node (lf 121508719730837) (lf 103916399599773) (lf 15101272273) (lf 3244397))) (node (node (node (lf 5033287691) (lf 138548935098396) (lf 5033287691) (lf 5033287691)) (lf 7046766601) (lf 6241755149) (lf 7852679267)) (node (node (lf 114908697043081) (lf 133053121708086) (lf 114908697043081) (lf 114908697043081)) (lf 96768768688270) (lf 63228026183699) (lf 3260681)) (node (node (lf 88520954929301) (lf 138554572243056) (lf 88520954929301) (lf 88520954929301)) (lf 3825655847) (lf 14698504347) (lf 3260741)) (node (lf 35736342749213) (lf 614467) (lf 15571108006) (lf 3342711))) (node (node (node (lf 86321394720907) (lf 16912449566) (lf 86321394720907) (lf 86321394720907)) (lf 90068884478223274941366282) (lf 1504245711217672206) (lf 16443662517)) (node (node (lf 1812127763) (lf 14630469696) (lf 1812127763) (lf 1812127763)) (lf 132503030849709) (lf 14832804051) (lf 3440927)) (node (lf 50029859676187) (lf 11511056563710617616424) (lf 123709890977997) (lf 3359063)) (node (lf 123705863938201) (lf 13893165191) (lf 1630362445917470762) (lf 95667175669776)))) (node (node (node (node (lf 2617368583) (lf 102264782405656) (lf 2617368583) (lf 2617368583)) (lf 1417379) (lf 1663051) (lf 132507057873069)) (node (node (lf 43432789794823) (lf 16107462768) (lf 43432789794823) (lf 43432789794823)) (lf 3288702989) (lf 62128917192777) (lf 1711436585663037500)) (node (node (lf 99516339658901) (lf 131955220676686) (lf 99516339658901) (lf 99516339658901)) (lf 133603213615283) (lf 53332287348809) (lf 3506479)) (node (lf 33537051025421) (lf 35738222026781) (lf 1794255) (lf 3309923))) (node (node (node (lf 84122371432583) (lf 100066027552796) (lf 84122371432583) (lf 84122371432583)) (lf 11745419399) (lf 981897982156300426) (lf 1657386792527724592)) (node (node (lf 26940249612303) (lf 133052584837166) (lf 26940249612303) (lf 26940249612303)) (lf 26941189349391) (lf 123709085524113) (lf 3227907)) (node (node (lf 100615582834835) (lf 15033213024) (lf 100615582834835) (lf 100615582834835)) (lf 4094074901) (lf 50033349713947) (lf 3277117)) (node (lf 8117414157133615939732) (lf 139100905906333) (lf 1859683) (lf 3375473))) (node (node (node (lf 9597722763) (lf 12214255646) (lf 9597722763) (lf 9597722763)) (lf 11879653513) (lf 13758980237) (lf 134706483716307)) (node (node (lf 114910844559497) (lf 113262180548666) (lf 114910844559497) (lf 114910844559497)) (lf 35737416622125) (lf 133605361344659) (lf 3277077)) (node (lf 119307817394325) (lf 11437233557518980268054) (lf 68725987057755) (lf 3293511)) (node (lf 53328528793625) (lf 696393) (lf 1621353596925313064) (lf 3375485))) (node (node (node (lf 112711552835723) (lf 12215148598) (lf 112711552835723) (lf 112711552835723)) (lf 129204361732267) (lf 113813078204559) (lf 16980549813)) (node (node (lf 5570256915) (lf 16107044928) (lf 5570256915) (lf 5570256915)) (lf 132503030833297) (lf 16443449557) (lf 3178789)) (node (lf 32437673615371) (lf 1414163272303001642) (lf 139103053766861) (lf 3211609)) (node (lf 123156108116112) (lf 7047028807) (lf 130307900334251) (lf 9664225296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b24adc5cb0c31 0x1ff24aec2e905e6 0x25764ae87f705ce 0xfa24afc49508e1) (w 0x1fac37949618826 0x7244b2c74512c7 0x25a63f5874492cf 0x7224b5c96507a1)) (q (w 0x1b3c3a6496d8306 0xf4c366874a92df 0x170c2ea49718df6 0x25d63f5871892e7) (w 0x1e424bbc1e50b59 0x25ee0e6897992c6 0x1cd24bec97912ed 0x26063c8897f8fd6))) (q (q (w 0x260e43984a30fe1 0x86c3ac878f0e0d 0x25a438c498587c2 0x261e22c896092d3) (w 0xfa24c4c7eb0f7d 0xfa24c5c4ab0962 0x1b3c37e498d88da 0x1d543e887b68dfb)) (q (w 0x1b7230cc3e10c32 0xa2416d46dd8f32 0x26461338394931f 0x1c640e582c502de) (w 0xda2379c6d10de6 0x1efa4c9c1410476 0xb9c1e9499592ea 0x1c743e286f8932f)))) (q (q (q (w 0x266e1cf88529333 0xd924cec13f06c9 0x60c0e5499f824e 0x268e13882c49343) (w 0x26960f281e1100d 0x269e10883290029 0x1bfc391c7db0e45 0xf324d4c21b062a)) (q (w 0x1ac30449ab8742 0xab435749ad85ae 0x25fc3a249af8552 0x26ce30d864a9363) (w 0x1be4365871d058d 0x8f42eb49b5839a 0x26e6339866a936f 0x26ee1e889650399))) (q (q (w 0x26f648183bb11b5 0x26fe3f087e30f25 0x524e0c5eb0d1d 0x1a2446249c39122) (w 0x23643448930938b 0x27263cc8796938f 0xf444e5c5ab0e96 0x1db63e2876c939b)) (q (w 0x1d143688719058d 0x11d24e7c3d10e33 0x1e444e8c6d10ed2 0x1dbe3cc876e93a7) (w 0x1b2439549d58e3e 0x1cae4bc85aa8d93 0x275e3f087e30e8d 0x1e5c366874b07a1))))) (q (q (q (q (w 0x276e3f5878293b3 0x1b3439d49dd8f22 0x27863f1873693bf 0x277c3c449e38dea) (w 0x225644a801493bf 0x23324f2c9db0fbd 0x524f3c9250d12 0x221c00a49e9914e)) (q (w 0x226644c8014910f 0x1c12441c8830029 0x46410d86df0f7a 0x16242c283e88233) (w 0x1b7e34288688b0b 0x273443149eb90ea 0x167448a49ed90da 0x1c76365871c93df))) (q (q (w 0x65e0cc800f032d 0x1ca20ccc4a707d1 0xc341c044a78fd6 0x1de63ec87788e53) (w 0x1f223bbc7eb0eed 0x1d343ecc6410d9e 0x27c608581448e9b 0x21a24f9c9c511e9)) (q (w 0x524fac85f0d12 0x1b3c390487f90fe 0x27e634488d893ef 0xfa24fdc23d06d5) (w 0x1f8c3f049fd8afe 0x1b3636686fa8fc3 0x1c0237dc25d0451 0x27fe10d872f0fba)))) (q (q (q (w 0xf82448c8910451 0x229c1144a018ea2 0x86c3638708914f 0x1c2603382da8d8f) (w 0x14d4501c6730d25 0x1a5c33b86fa940b 0xe4237dc20d0d26 0x1e42503c39300da)) (q (w 0xa1c44c4a0992ea 0x27443a24a0b916e 0x2836144860893a3 0x23d4507c6851201) (w 0x284e34289449423 0x1a244674a15924e 0x19a250cc927142f 0x170c3034a1b8ce6))) (q (q (w 0x287e3f58768943b 0x1f8c3c24a218f22 0x28962f089569447 0x1be2513c6730d1d) (w 0x28ae23a8a298eda 0x732516c5e11259 0x8f42ec4a2f9456 0x28ce11e82da9463)) (q (w 0x28d61d0839f10ad 0x28de42a839f11d9 0xde24b8c9710399 0x1c241ca49ff93fe) (w 0x21ec00a4709850e 0x14140d781249473 0x223400a4a3b820a 0x28f61a28124911b)))))) (q (q (q (q (q (w 0x24ca51fc5810379 0xd92520c84d02ee 0x1942521c13f0646 0x1f0a522c413082e) (w 0x159c4994a478d96 0x1822524c84d128e 0x18d2525c2a9056e 0x1fac3d54a4d88c6)) (q (w 0x29461388382949f 0x38a529c2e507a5 0x1eaa52ac06300d2 0x275c1e747ab9312) (w 0x121c327895494af 0x296e4d8838094b3 0x1bfc52ec7db0d71 0x9cc52fc21b000e))) (q (q (w 0x14040924a6184d6 0x299620c804894c7 0x299e162896907a1 0x1ae635d86b9000d) (w 0x1a7a35dc7e10f81 0xa9c1494a698cde 0x1c6e3f1871a94d7 0xfa24d8c9b10705)) (q (w 0x1b3c39e4a6d895e 0x1cf64bf87de8d9f 0x29be036806f0c19 0x1832538c60f0c0d) (w 0x1da2539c06900d6 0x1b2c3a447699312 0x186c35646cb8f86 0x26262bd89fc8f87)))) (q (q (q (w 0x1ce44fec7c50f61 0xaa415782d694eb 0x29e612c82d694ef 0xe0a53dc2710bf1) (w 0x1eb253ec5f914ea 0x13e42714a7f8fc6 0x2a0e30786b29503 0x1eb24cac9950589)) (q (w 0x1f6c3ba471b8e36 0x1f6c3b147758ea2 0xf8421587510ec7 0x2a1633e86b08f5b) (w 0x1046208840f04c9 0x2032543c65111fd 0xb9c544c8bd05ca 0x25745444a8b857a))) (q (q (w 0x2a3630886a29513 0xfa2547c6110c7d 0xe9442145778aee 0x2a4e113830a9523) (w 0xfa254ac53107d1 0x13dc1f44a97881a 0x2a6e1a183c09533 0xc1a2bac5750aed)) (q (w 0x1a3a183c3090446 0x1a5a184c5dd0cde 0x98434b45778bba 0x6662568198953b) (w 0x52256c7d90e41 0x1f7c35147219032 0x29743a846d18da2 0x523ecc3e1000e))))) (q (q (q (q (w 0x12f41f4421d843a 0x29762ee86909033 0x1ab254fc325072d 0x5e44244aa189fe) (w 0xd2c1e44aa3924a 0x11c1f44aa58d52 0x2a9e20683f8808f 0x1662554c9d90b51)) (q (w 0x16b22cbc59707ce 0x1e643e345998946 0x2ab619283649557 0x1ac2557c5030ccd) (w 0x24c3fc4ab18af2 0x11a40734ab39152 0x25e42d44ab588c2 0x72255cc1c9156f))) (q (q (w 0xc943364abb825e 0x2afe3f186f4957b 0xe04560c9e30395 0x1f62561c3a103c2) (w 0x1762210c4210852 0x199a214c4150816 0x278c1c14ac58b86 0x1ab2563c1751576)) (q (w 0xebc1e74ac9856e 0x2b3623386329597 0x1b462a086d10f05 0x19423c1c6110be9) (w 0x143c2d44acf8bc2 0x1e1655f878495a3 0x2afe0c1854512da 0x135626a84cd0fb1)))) (q (q (q (w 0x14b6299852d07d1 0x206254ac52b1529 0x5dc2a24819896e 0xacc5664ad3884e) (w 0x1e1a566c6510c96 0xfa23d8c7b10f8a 0x2b56522864d0c56 0x2b5e1a3834b0721)) (q (w 0x72c56cc9790b59 0x72256dc095092e 0x940254add82ea 0x151256fc0ed01d2) (w 0x29e416d4ae18abe 0x150c4ee85a894f3 0x1b143a1876695c7 0x1e5a572c007085a))) (q (q (w 0xc9433447979556 0x2b9e0f288ac9557 0x722574c1ed1159 0x125431d4aeb95b2) (w 0x8dc2f285d695db 0x2bc61dd883c95df 0xf82579c23506d1 0x2bd6244875b8eb6)) (q (w 0x1a8a57bc66106c5 0x2340e64af993ae 0x22b41d088aa95f7 0x2bfe14689a695fb) (w 0x2c06195800f051d 0x2b2a4bcc9790391 0x2c0e2d4879b12de 0x169a582c3a50701))))))) (q (q (q (q (q (q (w 0x22aa583c63b0f2e 0xe641d28b098722 0x2c3633a86669617 0x146434b4b0f8b86) (w 0x1fda589c5dd1623 0x2fc0e882dd01d2 0x60c57540bf811a 0x2c5e24a863e962b)) (q (w 0xdc11b8aff1601 0x8a42f485d50bae 0x199c336860d068e 0xfa422e86250b86) (w 0x2c22580c87b161e 0x722584c3990742 0x7ec40d4b198276 0x1e743ed87509637))) (q (q (w 0x43c1b2475187c2 0x2c762f486968f3b 0x19dc1f486250451 0x2c7e58e869309f2) (w 0x1894007828f0c19 0x2c861f484e108ba 0x1384590810f1559 0x13d458f4b218b86)) (q (w 0x22cc34488a91642 0x17a411b85d6963f 0x19dc18d86689643 0x22a459082291647) (w 0x22cc1f486890c4a 0x170c580887b09b6 0x2c0643d8b01163e 0x13823aac75507c1)))) (q (q (q (w 0x1a7258fc669022a 0xfe2592c63b0d76 0x1754593c5d7006e 0x176a595c5dd1653) (w 0x17843474b2d87ee 0x2cc633986ac965f 0x2cce133841f0c11 0x39259ac1830709)) (q (w 0x19bc3504b37807e 0x2cee0fc87f69673 0x2cf633b831b0cd5 0x16f259fc1830a89) (w 0x2cee24384991676 0x16aa3acc75907c1 0x2542398a219442 0x22aa5a0c49703c6))) (q (q (w 0x2bc60c1817715e2 0x16b23bac77507c1 0x1e643c449d393a6 0x15ee2bd86ac8f13) (w 0x181c3028071087d 0x157c35688c09687 0x16143564b458ab6 0xe1c154828e968f)) (q (w 0x178458d8a889693 0x1d1437a83d11576 0x1cd439b87eb0fc6 0x22b40c183a1070a) (w 0x16f414181d11156 0x21742f4868d0452 0x1acc46088b31652 0x116c2188459116a))))) (q (q (q (q (w 0x99c58683e9086a 0x2d243338347061a 0x170c336860500e2 0x1cd643d8b01143a) (w 0xdfc39bc73d0d41 0xa0c45588ad0742 0x99c43d85e90452 0x2ca41a3830d0cde)) (q (w 0x199c35988c10abe 0x287433680711692 0x116c39a88b710f6 0xfa421a88b50862) (w 0x2c042e18605161e 0x1cf62f0864a8e6b 0xd8a3f5c0950395 0x72a43dc3650066))) (q (q (w 0x28f2515c0951456 0x8441974a3d820e 0x90e1068242865f 0xcb22e2c2130b89) (w 0x83c147432d8422 0xa4e1078292851f 0xcaa148c20f0521 0x83c535432b8422)) (q (w 0x9de103827694d7 0x10b2217c3d7085d 0xf5c215442d87ae 0x9e610382788857) (w 0x19c22efc5c90bbd 0x82418a46718b9a 0x185e2e58616862b 0x9d226cc3d909b1)))) (q (q (q (w 0x8141164275840e 0xfc61ea83f0845b 0x2bca105c20b0b81 0x8244d445c18282) (w 0x2b961eb8ae49353 0x1082530c20714c1 0xf6426a442187ae 0x1b0e361800689ab)) (q (w 0x1a362c6c5000d 0x1afc00346bd8d7a 0x1e36080068d7f 0x86a360c6ff0435) (w 0x1c0c10d46ff8e02 0x1c0e382821a8e03 0xf8210dc7070435 0x1d5c1f047058ea6))) (q (q (w 0x1c1e3e9868a87c3 0x1a2a3a9c7d50d15 0x1f8c376468b8fae 0x1b6e3e286da8ddb) (w 0x1b92377c7990ddd 0x1d3c37846e58e9e 0x1c2e3ed870a8de3 0x1af2388c7db0e21)) (q (w 0x1f7437f46bd8fba 0x1c163ee87048dff 0x1c0235fc7d10d7d 0x1f443aa47018fa2) (w 0x1b5e3de86d68e9f 0x1c0a003c7bd000d 0x1ef41f047038f7a 0x1d563c7875e87c3)))))) (q (q (q (q (q (w 0x1b0a3abc78f0f01 0x1e3c3ac46c38f1e 0x1c5e3a187168eb3 0x1b12393c7430e4d) (w 0x83400a46c58e86 0x8861108014841b 0x52109c2130029 0x83c00a42038406)) (q (w 0x8461088014841f 0x5210fc21f0029 0x226c00a47439112 0x1e0642d80148ebf) (w 0x523c7c8a30029 0x20ec00a4799913e 0x563fa80148f7b 0x8a2006c00d0451))) (q (q (w 0x4c11440118022 0x171c1ed820a8027 0x8a60e98ac68417 0xcaa3e2c1e315b5) (w 0xd9412147d18482 0x4541fc85db04ba 0xf9c270800b021e 0x16742cd8b29087e)) (q (w 0x170c50e860500e2 0xe023e9cb010e6a 0x5e458247d593c2 0x4400682108faf) (w 0x1f761cf83ce8fb7 0xf223f1c74707a1 0xaa414847f58552 0x44c41dc3970726)))) (q (q (q (w 0x1e140e5485b801e 0xc5436187249113 0x227e11583689137 0x2c623eac7d50de9) (w 0x13dc55748a382ee 0x19a427c866c955f 0x162c569883c958f 0x21742ce88b10ab6)) (q (w 0x72a56dc59b116a 0x2c1623b8af39452 0x192c32882b30c65 0x2c6e3c28546961f) (w 0x2d2635882b70c61 0x73409c81350d89 0x2d361d686c69697 0x5e435189e50a89))) (q (q (w 0x2cba5a7c3a50ace 0x1b2c1e84b518cea 0x19d43494b538742 0x2b4a5abc3e916ab) (w 0x2a545ab4b598ace 0x2d6e523863e96af 0x2c2a57ccaf907a1 0x1a8c13388a9064a)) (q (w 0x1f7c45585f90d12 0x1e1c4ed8b4f13fa 0x162c56d883d1617 0x22c421388b30ab6) (w 0x2c2c5694adb8b3a 0x2caa585c4270ace 0x1efc3c1863b0b7e 0x18443b58a1f14fe))))) (q (q (q (q (w 0x12e40fc85bc9657 0x2cac23980950fee 0x2b6c585883d1676 0x21744598b570c22) (w 0x22ec2ce88b1084e 0x43c2704adb8fa6 0x2c2c307873c9657 0x178434b4b3b9166)) (q (w 0x2b6e56d88bd16bb 0x1a7a5afc5bf0f05 0x1ec42a346bb8d76 0xe640b781c08f63) (w 0x2d8e16e83d096c3 0x1fdc1cc808301d2 0x5bc04680950726 0x25bc37e8abb039a))) (q (q (w 0x19a25b2c1dd025e 0x1e0c2df8b290d1a 0x22cc1928b650f6a 0x9344d44b659162) (w 0xf3c080833704da 0xe0c2a3869f07a2 0x288c3f087450702 0x25b437a896313c2)) (q (w 0x2d9445581830742 0x22b40ee86891152 0x20f429a881b025e 0x22c442e84271616) (w 0x16742db85b91166 0x195445c88bd0c22 0x2b6c3e988bb16ae 0x2b06560838284db)))) (q (q (q (w 0x44009800d1471 0x2d96265866a9617 0xfac2ee822b0bb1 0xf445b08aba96cf) (w 0x17d43da896f0dfa 0x183c23585bf03ba 0x192c59482dd1036 0x22b42f08acf0a6a)) (q (w 0x21742138b3b107a 0x16e42d888b31162 0x2b6c13684b70b3a 0x9b63e988bb16ae) (w 0x25424c8af308e5 0x2bce0bb8aba95b7 0xf442f482dd15bd 0x258c3fb87450d22))) (q (q (w 0x22b40ee8abb15b6 0x22cc2de85351036 0x22ec2ce88b1084e 0xe64231846b0fa6) (w 0x217433986b115e2 0x16245988627117a 0x1f4e13688c116ae 0x1f4c3fbc5b90d25)) (q (w 0x9b613688c10ce6 0x1a443e9c5d106c5 0x2b362f08acc9037 0x2be256dc30d06c9) (w 0x192c328860f05ba 0x19bc3334af98bc2 0x2d5e12083689677 0x9b6136859b1169)))))))) (q (q (q (q (q (q (q (w 0x1a825b0c52b16a1 0x109c36849d793ae 0x1a1445946d18c22 0x1e142a14b69917e) (w 0x18ec3b4847096d7 0x1834156863488e3 0x1ab4307863a96db 0x2dc6017820c96df)) (q (w 0x1e9a5b9c30d133d 0x1d643dc4b758eb2 0x1f8434f46178c2e 0x2de6308863a96ef) (w 0x197432c87370fad 0x19f434946598ace 0x1f5e0b781c88e6f 0x19f45a4cb490d59))) (q (q (w 0x2df62f08b2896f7 0x150a3a6c74d07a5 0x1aca5bfc1770ace 0x4140914b818696) (w 0x18125c1c1c50382 0x2aa25c2cb4308b6 0x1dd426c4b8783da 0x1dd6213854089b3)) (q (w 0x2e262c7859107d1 0x107c2a04b8b8d66 0x1cd42e184cb0c0a 0x2a8627e8aa0971b) (w 0x2e3e26884d70fb1 0x1a725c8c1f1079d 0xd1c1c94b938c22 0x2e5e2658542972b)))) (q (q (q (w 0x2e66207840b0c95 0x2e6e32784150c99 0x18124c8c9911155 0x8dc1b44b9d8b86) (w 0x2e8622e8440973f 0x2e8e1f484db0e69 0x2e9630e84350c09 0x1ea25d3c45f01c9)) (q (w 0x10d45d14ba98d8e 0x2eae02786b89747 0x15625d6c9771159 0x11ca5d7c193087a) (w 0x18d25d8c08d083e 0x183458082ad07c6 0x176a5d9c5c3173a 0xc9c51c824107ea))) (q (q (w 0x103c2eb4bb58b86 0x1aa41c94bb78bb6 0xe7c5c34bb98cd6 0x2e7422d8b429777) (w 0x1cac0e44bbd8b86 0x104c20b89b28e57 0x2f060c58394977f 0x3c2704bc3851a)) (q (w 0x45442d4bc5887e 0x2f1e141839490b7 0x2c3a5e4c6150c75 0xd8a587c3e30bc6) (w 0x40c0924bcb864a 0x7225e6c16b02da 0x15f41f44b6b96d6 0x19bc3484bcf8b02))))) (q (q (q (q (w 0x1e4c3f086a117a3 0x2be657c84870b56 0x2f4e380871304ed 0x177a57cc5e115f1) (w 0x1da431f4b7596ea 0x26fc351476988e6 0x2f562b883a50b56 0x1ab25ebc0370485)) (q (w 0x2f5c2ea4bd98c4e 0x14643494bd78bae 0x2f7621a83e897b7 0xfa25efc61d0c09) (w 0x179c2ea4be18bd6 0x15a428d85a697c7 0x17542068b2897cb 0x14dc29783e897cf))) (q (q (w 0x13f4230896097d3 0x2fae2f5869692c3 0xf3a5f6c61d0c95 0xe841e84bef8742) (w 0x2fce2f08be697e3 0x2dbe2ee868d16dd 0x1c3a5fac67f0d21 0xee43594bf78d86)) (q (w 0xed43584bf98c46 0x4441964bfb8cfe 0xc2431d4bfd872a 0x1f843ca8a470d3a) (w 0x1a0434943098f26 0xecc18b839297ff 0x300e1a586829803 0x301631183bf0d65)))) (q (q (q (w 0x1902603c5ed0d2d 0xc242d54b5396a6 0xef41df8b0a9813 0x303631686b29817) (w 0x2aa2607c5d106d1 0x302c3584c118742 0x304e2ad8561107a 0x2fb260ac035154d)) (q (w 0x1e4c2d34bed9032 0x2e3445e8a23092a 0x157c60bcb010bc2 0x2e7260cc4170a32) (w 0xfa460c88b5086a 0x105c39a8b0109ea 0x306e2e18be69833 0x30665b4846f1832))) (q (q (w 0x11cc32080bf0b55 0x11643b68a470f26 0x2d0c3c38a2308be 0x2c045c68495083e) (w 0x17842f388bd1766 0x157c29d846f0b86 0x1a4a05fc5dd1182 0x2fc5b44c1d8cee)) (q (w 0x295e52b86a0817f 0x307e19282830721 0x1a5a610cb1d17ad 0x2fe4608c19017e) (w 0x17842f38ba31765 0x308e142860c9747 0x1a5a612c4df0cd9 0x306405f88b51746)))))) (q (q (q (q (q (w 0x2fe5b488b71182 0x105c5808b45182d 0x19cc2378c1b0a32 0x2c045de8b30968b) (w 0x14ec5a2868f0bce 0x2d1633988b708de 0x2c045d1c9891661 0x103420b8972982f)) (q (w 0x30642f3868e9833 0x19cc5a288b5182e 0x2c1a05fcb69017e 0x22f25a2c4950c22) (w 0x305e2ee8b450bc2 0x194e31582ff0ca5 0x2c3a60dc3a115f1 0x14ec2d04c278826))) (q (q (w 0xf7c2ef4c2988de 0x1bfc3e587a50ce2 0xd041efc29d0e06 0x18fc34e86a304a2) (w 0x1e543c98a470fc2 0x12543088b450b4e 0x4b40e44b458caa 0x2d1628c8b449857)) (q (w 0x2b9c4568b091551 0x2c2c56a82dd054e 0x19841b1885d046e 0x2f9c34886750cee) (w 0x21e445c8b45117a 0x1a244548b6908de 0x146445988c1182e 0x2c2645b80bf1176)))) (q (q (q (w 0x2cc424a860f160d 0x105c2f08989117a 0x19cc34885190bba 0x30a445a88b71612) (w 0x1d441054b0796d2 0x11c43c183ed0ea3 0x2eb442e44718c22 0x177431d87c71392)) (q (w 0x184445b84950a32 0x2d5a584c0bf1176 0x11042ac4b458282 0x50c1f1800f0312) (w 0x6340de44418a72 0x56c1f48a39010e 0x110429b813f02b2 0xd8c11b82411616))) (q (q (w 0x19d45f3866106ca 0x22a42378b3d0d22 0x15c441e88b30d12 0x30a445a8b070ab6) (w 0x2c2445b8b69017e 0x1a4432f8be6975b 0x2c245b4846f175a 0xabc15881c49613)) (q (w 0x110456a815902b6 0xd8c11b82411616 0x1a4433a866106ca 0x2f9c34488a9167a) (w 0x22cc58488bd0bc2 0x2c1c2ad8571107a 0x22dc05f8c29116a 0x1106460846f16d2))))) (q (q (q (q (w 0x2f9c220865f0d21 0x230458488bd0bc2 0x16b2220cb6908de 0x20f43e38ae91392) (w 0x22f4605849516de 0x1a4428c85e10bd2 0x156c22086730d62 0x11065b488b7160e)) (q (w 0x1774592866f0d25 0x178445e8611092a 0xd433085da95d3 0x904349836906c6) (w 0x15640c681891472 0x20f4238841f0ab6 0x22e457485710ada 0x293c5b48655115e))) (q (q (w 0x1f1c4e48be50f7e 0x12542ee86110c76 0x2bf2238c5e1117a 0x55c1b24afd831e) (w 0x2bf40e181c10246 0x19bc331869f0732 0x15c441e80870d26 0x30745748b0b0ab6)) (q (w 0x137c3e087e10bd2 0x18ec2f384db07d2 0x22f424a85dd0c22 0x11c65b484710bc2) (w 0x22ac41ec3250725 0x22a4238869695d3 0x22ec46088b30d12 0x30a445a84411406)))) (q (q (q (w 0x2fe45b8b69017e 0x19aa220c49516f1 0x1aba238c677063e 0x189c5984afd8c52) (w 0x2c7c3334b0787d2 0x2fc2f3826c9613 0x9b4298869716d2 0xfa205fcb69017e)) (q (w 0x1743d6426d8c3a 0x2dbe3138be8963f 0xa3a5d6c43107d1 0x91c4c24c0b855a) (w 0x28043b1842c982f 0x2dee5bd83e88ec7 0x30a60e581731695 0x732616c7970c7d))) (q (q (w 0x10c45ef4c2f824e 0x30c61f2859497bf 0x30ce17682f10d8d 0x73261ac16f0395) (w 0x2c045c64c378276 0x2e3619989a89603 0x132c39a8bb50cd9 0x10e421d88b50a82)) (q (w 0x22a42e18bb3083e 0x13741f44bb58d12 0xfcc51c87351873 0x9441ef4c3b87ee) (w 0x9461a0863b0c7e 0xf7e3ac87cd0ce1 0x1a7412883410936 0x2ed445d86110d46))))))) (q (q (q (q (q (q (w 0x22c443c88af1172 0x230445e8655017e 0x1e54523879113b6 0x22a25dac7930fc2) (w 0x137451c86890482 0x176c2f3873507d2 0x10c421d8c3b12e6 0xf7a39ac5c31766)) (q (w 0x1a8c34e834109de 0x28e657c88ac8683 0x29b25d9c68d1611 0x2a841f444a98952) (w 0x1a42536c61b177e 0xca41cb4c3b8bc2 0x30fe3c281ce987b 0x22c254cc45b1531))) (q (q (w 0x1cd645980bf0e6a 0x5bc0c189910bed 0x13ac5848ae30b7e 0x94424f8bb509ca) (w 0x1a8c34e83990cde 0x1e4c5278a470fc2 0x22e42d487910f2a 0x195445a88b310f2)) (q (w 0x94646088bd0c22 0x7242fb805304e9 0x293c10581cd12da 0x1f7c3cf87150dfa) (w 0x1a743ac82950fd2 0x3074337849b1616 0x2ed434985ab163a 0x195445788b90a1e)))) (q (q (q (w 0x146446088bd0c22 0x22ec128851b0a3e 0x22d442e88b30e6a 0x94605f88b10b3e) (w 0x276c5ae8c191601 0x2d7213ac5a90f22 0x9d613a87358a32 0xe5c2df82670bf5)) (q (w 0x5bc29f8325157a 0x144c4b681c91156 0x293c3cd86fd0996 0x14fe34488a90f22) (w 0xc941c983991471 0x2b8c0b781831156 0x16a434488a90a7e 0x94413a88bb1182))) (q (q (w 0x21742cf88b516d2 0x22dc05f88b11166 0x22dc5b482510e6a 0x94642e88b715ce) (w 0x199c58484f50e6d 0x167c5b486730b86 0x9d612880bf1162 0x5bc578818315d1)) (q (w 0x14fc3448ae31152 0x1464501453f8b52 0x9d445d853f10f3 0x167c45a885d1166) (w 0x9445b480bf1162 0x22dc42e8ae7116e 0x18ec3cb85ac84a3 0x14fe37e8afa84eb))))) (q (q (q (q (w 0x1762455c2411659 0x22d245cc24107ee 0x22dc460855f0b3e 0x22ee05f88b104a2) (w 0x1a4245ec3f317c5 0x19cc60988c18bd2 0x22ec5b48251116e 0x2fc458859f116a)) (q (w 0x22d63cb864084a3 0xe4a45bc4a30b32 0x277c1c148bb934e 0x2fc2ce88b09323) (w 0xc341b140bf84a2 0x28e633f869284a3 0x2b9e35689610d1d 0x192a574c88916b1))) (q (q (w 0x192a578c3e908ce 0x2bee31386ad0d1a 0x1a0a580c2b30d5d 0x2cb63488b0b89fe) (w 0x2da62518c2d0b31 0x150a5dac8b50b59 0x43c1064be382f2 0x8fc16c4c138066)) (q (w 0x23641dd883e985b 0x3042620c55f0ac2 0xa1c1ca4c118abe 0xcec07a81189887) (w 0x93414f814f09e2 0xf440d481a70a86 0x25bc37889db079e 0x4661cf879b0f22)))) (q (q (q (w 0x53e23a850b0b59 0x2aa2581c5711605 0x234a622c3af0ae2 0x1e6c2d54c478c22) (w 0x27461f589d09893 0x2fc2625c39f07a1 0x18324e5c55f1396 0xe943514c4d8b86)) (q (w 0x314613382d6989f 0x2a3a629c68511ad 0x5fc3624c558d96 0xcf43504c5782f6) (w 0x1b0262cc3a9079e 0x2fc262dc2df05c2 0x1b0a62ec3a11362 0xfa262fc17d0302))) (q (q (w 0x2eea630c58b0b0e 0xdcc1e74c638ac2 0xb8410d4c658736 0xd0c1cb4c6785be) (w 0x4443f4c69872a 0x63c1ca4c6b8026 0x31be1d9839498db 0x199a635c00d18d5)) (q (w 0xb4a638c4ff09ea 0xeec1ca4c7384ba 0x31de05482d898eb 0x31c263cc2890729) (w 0xbdc16b4c7b8b86 0x31fe27a84e098fb 0xb6a640c3430d61 0x2a52641c2d914d6)))))) (q (q (q (q (q (w 0x1a7a5f6c52b17da 0x175a642c5ad137e 0x13d45954c878466 0x32264ee85409657) (w 0x117421f4c8b8b52 0xe4a646c60d0c0e 0x61c0df4c8f8652 0x2b416c4c918776)) (q (w 0x70408281c49927 0x98c20d8ade992b 0x29c43f4c9781da 0x170c5b64c998156) (w 0x105c1f44b6d973a 0x170c63d8be71937 0xc7c33b8668993b 0x328611982d2993f))) (q (q (w 0x328e1ca81110721 0x20da652c1770395 0x8ac1634ca783d6 0xb1a655c9f71953) (w 0x9c44ca44ad895a 0x11642634995951e 0x26c64d883d0995b 0x32be15783430791)) (q (w 0xcaa658c10d0421 0x32ce3368667068e 0x2fc265ac29914bd 0xda262ac2f318aa) (w 0xe4c4704cb7847a 0xb6a65cc3990742 0x193265dc20f041a 0x9741214cbd855a)))) (q (q (q (w 0x2012121c5d50bb6 0xb9c1728939096a 0xe7c0f483d0997f 0x330e08d81669983) (w 0xb944a184b5100d 0x302c3024cc585ce 0x1c6c2fc4c0b8c1a 0x331e20b85d88e37)) (q (w 0x16be54787970b5d 0x1abc3cbc4670b29 0x1aec31e4cc98d62 0x1a5c34985dd0cde) (w 0x332e28c868e8d77 0x25a41614ccd8cde 0x300e3548c0292d3 0x176a667c2b70c69))) (q (q (w 0xfa2668c02f0062 0x8ac1284cd3948a 0x27dc36782c306fe 0x33562e285da84a3) (w 0x1a4266bc5e10bad 0xdfa66ccc2109fe 0x331a1d1c30f0746 0x29141364cdb87e6)) (q (w 0x33762f5864a84db 0xcaa64dcc9b0d21 0x116c1a1860b070e 0x326c31086ad0d5e) (w 0x19cc3348667022a 0x182e339869318e2 0x337e303845d0c19 0x1fe2515c4991455))))) (q (q (q (q (w 0x338e4018ce18d12 0x339604b80a10fe1 0x339443380931001 0x33a624c864099cf) (w 0xf2213ac49504e9 0x78c3fe4ceb837a 0x90a676c8f910c6 0x33be1478009154e)) (q (w 0x33c63ca8a470c79 0x237c4338175108d 0x21cc0ba885299e7 0x1a244934cf591d6) (w 0x33e62b885a899ef 0x9d4491884719e2 0x33c43448a2c99e3 0x233a678c5dd19ee))) (q (q (w 0x232446a8cfb84ea 0xac0b181d119e2 0xb642ed82dd006a 0xa2c1088cd1047e) (w 0xc7c1a281c319de 0x17a429c87db0686 0x11ac31283e30bba 0x2db43068be70c1e)) (q (w 0x15242cd859f173a 0x182c58485530aaa 0x14643348667022a 0x2e9464d402b98e2) (w 0xae638802b1612 0x1a4a64dc61f0c0d 0x1254239402b8056 0x20da678c91519df)))) (q (q (q (w 0x333c1ca4cfd83da 0x218a667ccdf0c0e 0x1e3a67fc8f30142 0x220a680c011001a) (w 0xb4a681c011001a 0x44006820f041a 0xb4c0338b709a0b 0x4c6814b7185ae)) (q (w 0x341e6518b709a07 0xe52682c0131a09 0x342613d8d079a0e 0x4c00680110f01) (w 0x4400988869a17 0x5041b54d0d801a 0x118c3194d0f8476 0x344e32686511a23))) (q (q (w 0x34561cb82a90725 0xfe268bc3f70071 0x170c2ed4d19976e 0x34762e185d69a37) (w 0x320a68fc4f709c1 0x181a690c2db04fe 0x247a691c27f0c46 0x215a692c4970946)) (q (w 0x1942693c55f0ac2 0x15844204d299032 0x186c3264d2b91ca 0x34be21384729a5b) (w 0x34c628c84970b59 0x349c42585711279 0x34ce33986ae9a4f 0x298e0b58a6302c5))))))))) (q (q (q (q (q (q (q (q (w 0x323269ac4670c61 0x19bc5b24d378512 0x29266938a4896cb 0x34e664781130cd5) (w 0x1ac269dc61110e1 0x344a69ac6af1a6a 0x138269ec2d30512 0x33446164d3f8b36)) (q (w 0x35061188c76985b 0xbe411880a905a1 0x1a14598887485a3 0x12fc1f44d4390d2) (w 0x190c26244bf8972 0xb62321c463082a 0x342a6a2c02d0066 0x35146584d47855a))) (q (q (w 0x352e1b483631a93 0x16146a6c9890b29 0x353e2818b8908c2 0x354615b82b31a11) (w 0xe4a6a9c3e7098d 0xd1c1a58ad700da 0xab415982d29aab 0x29c05587809aaf)) (q (w 0x356e24a85aa9ab3 0x357616c80690525 0x357e17f83011a15 0x2c3a636c3bb18d9) (w 0x342a6b0c3e51032 0x192c328862904b2 0x359634288749ac7 0xf26b3c8690ce6)))) (q (q (q (w 0x16b423a84090036 0x1f0a00dc497018e 0x1aba3e1c61b1702 0x18a45cd82af1ace) (w 0x1abc6a786b29703 0xd4c32e89a89a9f 0xe04126833b01ea 0x1b3c57183cf034e)) (q (w 0x1e6c08c896f0de2 0x15840bc85ab13da 0x21b40f6886f10b2 0x178432640f590c6) (w 0x3d607a886a8233 0x1aa66a786a91a85 0x1ab45a3898901e9 0xefc43088370d52))) (q (q (w 0x121c6a783990772 0x18a439e8629052a 0xed435740f59702 0x19fc59746a98cfe) (w 0x217a378cc071a16 0x358c2eb49ed8d12 0x26cc34886730b8a 0x7cc4ec85ac968f)) (q (w 0x2a841cc881910da 0x104c24385191a9e 0x357c32387f110c6 0x1a42323cb4705ba) (w 0x193431383e90cfa 0x1bc45a384130c8e 0x191e2f08bf50bc2 0x1512378c42710d5))))) (q (q (q (q (w 0x13041f449d9884e 0x2e061de86b0968f 0x1c9411682170629 0x7c07e86c30e1e) (w 0xb0c162837f0706 0xf343a2897512fe 0x14c1c1470f84e2 0x1c964ba897f058a)) (q (w 0x9c41e6870f0e8a 0x1c9613887248e1f 0x21aa6a1c2710bed 0x3c6054d5f8abe) (w 0x342c11b82330656 0x199c336867715fe 0x167c63f4d638b86 0x8dc4f64d67822a))) (q (q (w 0x359c33486771a16 0x21a42e18cdf1ac6 0xfa42188b9d0c4a 0x359c3344d6998f6) (w 0x35a42eb4d678cce 0xfdc2e18d670d1a 0x2c746854d6787e6 0x2c226b5c6771ad3)) (q (w 0x35b62e183e70b3e 0x182c18d8b211a15 0x1e0421d8d6d16da 0x35ac3348b2f022a) (w 0x359e1fb85c31ace 0x2e743c084311871 0xfdc6b382ad050a 0x13743c04c3987e6)))) (q (q (q (w 0x183466f843b07d2 0xfcc1fb85c31872 0x359e2f485d69873 0x2e743128d631a16) (w 0x19dc1f48cdf0862 0x170c61c86670cea 0x70a61cc3f307ee 0x70c41b4d638732)) (q (w 0x18d45a782b9056e 0x13826b5c8770c1e 0x10d46b6c3f90016 0x10f43c04d6f87d2) (w 0x39a5e2cbc509be 0xb241618ce705ba 0x126432888729ae3 0x39c3f88ce508ea))) (q (q (w 0x18341568d6899cb 0x10341fa8bc5173a 0x19d461c85c307c6 0x17a46a34d698cee) (w 0x35bc5948cdf173a 0x30e42e18d6907d2 0xa3a6a3c6770cea 0x175c01b823315fe)) (q (w 0x35a62e18d0b0bd2 0x2f5c01b83270f01 0xda41954d738bae 0xfe40058d75806a) (w 0xa0c13f8d730ba6 0xfa466f8d690446 0x19b433b86751872 0xc9c4f64d698b86)))))) (q (q (q (q (q (w 0x35a41fa88690f02 0x351e2e18d470cda 0x170c334831b13d9 0x154c1f3843e9ad3) (w 0x199c6908c0b1ade 0xc940154d6f8b86 0x17a46b48d0b1ade 0xfd466880371652)) (q (w 0x19a408a88690f02 0x30e42e18d470cce 0x188c4d78a1c87eb 0x19a418d8b211a16) (w 0x351e2e186730c16 0x31fc34785e707f1 0x10f400780090cce 0x170c1fa82850c1a))) (q (q (w 0x179c34b4d699872 0x19d41f4840d1adf 0x342c1428cdf1ad2 0x170c1fa831b1642) (w 0x30846a88d0a9ad3 0xfa420685e7163a 0xcac57f860719be 0x242e186750cee)) (q (w 0xac6b483f5001e 0x35c26b4c5c31ad2 0x96412d8ce513aa 0x18c6858a4d10ba) (w 0x219c13382ad0516 0x337c5e2485d8456 0xfd40048c390c1a 0x170c6b48ac70cda)))) (q (q (q (w 0x30e41f5885c93ab 0x175c0388b9d14e6 0x27541428d0b0bd2 0x19a433b8d4707ea) (w 0x2c7242ec5c31ad2 0x217430e83e9148a 0x342c2f485d704b2 0x27540388285173a)) (q (w 0x35a43348ac70cee 0x342a1fac5c307ea 0xa2c14282431646 0x170c2ed825d0012) (w 0x1e0242ec3f512e6 0x19a41478115047e 0x275633b8c9f0cce 0x176c12e82ad1a16))) (q (q (w 0x21741fa89730b86 0x176c11389d4949b 0x275642e83f50b86 0x138400583650485) (w 0x342c13f84f90cc6 0x304c4b9825d13aa 0x21742e183f50bb6 0x1f463e88780978b)) (q (w 0x10d45e24c39822a 0x19a456385e707d2 0x29345ce885d1872 0x9744ea8d0b0506) (w 0xfd44b985c30bb6 0x2c1938242949b 0x1aca3e8c5db0fa2 0x29343364bc58ab6))))) (q (q (q (q (w 0xa0c42e827f0fa2 0x176c12e89d51a16 0x21761fa89730b86 0x89c11e8d510655) (w 0x1f440378d6a93ab 0x21ac4fa832510c2 0x199c4ea84db09f6 0xfa433a8aaf158e)) (q (w 0x25cc31a82270bce 0x337c30383f50bb6 0x170c42e860d083e 0xfd44b985e11a8e) (w 0x27562f383e88fa3 0x25cc08a86670cea 0x170c42e8cdf07ea 0x2b1c4ea47d18fa2))) (q (q (w 0x25cc42e8cdf0fa2 0x66a1fac5c307ea 0x89c1e347d180de 0xefc35b43c5878a) (w 0x45419743c79712 0x132235bc3470cc6 0x254a42ec3e507ce 0x148448a4a4d884e)) (q (w 0xd1c1b14c39904a 0x351e20d80e699cb 0x35a64a08521105d 0x35ae41985211289) (w 0xcba6b8c06905a5 0x35ce1b48363021a 0xb624d6c28b1359 0x11ac0444d719ae2)))) (q (q (q (w 0x6fc0e286b300c2 0x35e61fa88749aef 0x344c34884ff04d9 0x97416c426d8d2e) (w 0x17b46894d7b84c2 0x30ae0e98c2a9afb 0x32c26bfc2331a09 0x36061c98395050e)) (q (w 0x17241ea83ed16e9 0x1c14002822c87db 0x177c3d187a50e16 0x21b2002c5c90496) (w 0x1e8e4d287f103e6 0x1224d2c68107d1 0x47c0b64d83804e 0x361e05088c89b0b))) (q (q (w 0x27326c4c4950b59 0x36124e6c39f03da 0xf043594d8b97d2 0x5b26c6c46b0106) (w 0xf9c29c441b8836 0x300a6c8c3e31b1f 0x1e8c6764c038a06 0x15ee33c857a99db)) (q (w 0x1f6a329c4bb0ca5 0x12bc66e46798026 0x1f6e0e98af2895f 0xf7a26cc3d909b1) (w 0xf5c3b143df8b9a 0x2bce0f68c448ec7 0x3632622c2231af9 0x2405b4d7d810a))))))) (q (q (q (q (q (q (w 0xca469c40b5816a 0x19661d28658816f 0x1b0269cc4691af9 0x35f635c83ab06ea) (w 0x2c9e4b985c3164d 0x16a26c6c463098d 0x125c4084d939392 0x125c4234d959246)) (q (w 0xab41494d978fde 0x2d3a6ccc2d31ae2 0x116421f4d9b884e 0x363e6c784c69b3b) (w 0x17da6cfc34306c9 0x2abc5844da18c22 0x1814038828e9b47 0xa9c1474da58c0e))) (q (q (w 0x369e50e8b9d00e2 0x177a08bc1171309 0x141c0914ba99752 0x36ae1a586909b53) (w 0x36b640384991231 0xd8a6d7c58d0d61 0x8f41b14db18636 0x18d26dac31b1b67)) (q (w 0x32ea6dbc60719be 0x34642ed4db98026 0x36ee34289269a33 0x6526dec4270a8d) (w 0x11ac0454dbf8216 0x370608583928117 0x2f2a6e1c6290d65 0xab41c84dc5846e)))) (q (q (q (w 0x4400982129b8f 0xc5c33c4dc9801a 0x3736009820c9b97 0x24826e7c4f90d05) (w 0x1cfa6e8c80f0932 0x107c2a24dd38e06 0x13ec27c834e9bab 0xe5403781949baf)) (q (w 0x1c5c3ad406f9946 0x1f8459c86928e2f 0x376617e82d69673 0xe5c1ca83b71b95) (w 0x377619283909bb7 0xd926efc03506d1 0x37861928bcb0066 0x8d46f1cdcb06c9))) (q (q (w 0x30cc3ad42358066 0x283650685c49bcb 0x1ba6f3c3990721 0x13f434945518aa2) (w 0x5040b44de98cfa 0xbc01683689bd7 0x105420986969bdb 0x37c629a81429bdf)) (q (w 0x37ce19283170d05 0x37d61cb806714ed 0xe426fbc23b05b5 0xabc6b84df59bea) (w 0x37ee08583649bf3 0x263a1c7c323071e 0xacc3034a7394e6 0xba43f84dfd9b6e))))) (q (q (q (q (w 0xda411b8dca9bff 0x8dc68c4e0186ca 0x150c5b286a09c07 0x38160c88b7096cb) (w 0x21d4703c3f510e1 0x382e1da83929c13 0x2a5a706c59f07f1 0x2a5e2f08c2119b2)) (q (w 0xf32610c59d07f1 0x4c39047198e32 0x732390c00d0022 0x216c3354cd98a2a) (w 0x2b2656486b090b7 0x115c15082531309 0x31c1e883d30b56 0x1b6c3a28791018a))) (q (q (w 0x1be44b1851f0a36 0x25424b87eb0f8a 0x102428d89848f8b 0x16ac22b82a104a6) (w 0x31c1e883d312ee 0x1b6c3a28791018a 0xda2150c6f912c6 0x9ec6514409845e)) (q (w 0x4c006820e88af 0x44006888c9c1f 0x189c2634e118026 0xd8a709c64d0ca2) (w 0x5d442543198632 0x385e0e589a11c2b 0x1c6e138871b1345 0x2f4270cc5e117ad)))) (q (q (q (w 0x19cc3484bd18bba 0x29f61388a7c9c37 0x209a70ac1831c29 0x234a70ec13b025a) (w 0x226270fc8c304e2 0x38860088013001a 0x24017829305ad 0x5e40c188368527)) (q (w 0x218409788e09c47 0x4bc4654e25903e 0x232270ece1d103a 0x201a697c8d31a5e) (w 0x2682713c1db03be 0x52714c2c51332 0x28241624e2b8022 0x38b60098d009413))) (q (q (w 0x78c714c0931c51 0x2544407887504e2 0x38c625a86509c5f 0x356c4bdc0a112f5) (w 0x38d605084769c67 0xb1c16180551969 0x38e60ba8c2a9c6f 0xf3a71dc2e707a1)) (q (w 0xda271ec37103ba 0x16413b4e3f846a 0x18d2720c37f0702 0x3704106463588d6) (w 0xd94019834b1aaa 0x2512019c34706c6 0x390e49386850cee 0x2872722c0a11369)))))) (q (q (q (q (q (w 0x20c2c94e478c1e 0x25c2724c1bf0376 0x1f3a725c2e50126 0xcdc18a86710e4e) (w 0x1a1c344892e8e4f 0x393e3378bda9c9b 0x23fa728c6a10b52 0x350a545ca8b12ba)) (q (w 0x162c2964e538c22 0x97c1824e559092 0x19aa72bc0e901ca 0x26442a24e59864a) (w 0x24c46d788489323 0x355a6d7c3a1073e 0xacc0744e5b847a 0x8c416c4e5d8572))) (q (q (w 0x60c04981ca8463 0x38a61388e289cbf 0x1d62730c09310d1 0xea45a64e638ad2) (w 0x2f2624d8bc8969b 0x9e23e7cc330f9d 0xbe44484e6580aa 0xcf41ef4e6785ea)) (q (w 0x1a7c1e7856d0ad2 0x1d6a734c611151a 0x19c2735c56d0ad2 0x1a7c2b4833d0f9e) (w 0x1f044e487e10b56 0xb1a3e7c63b0f8e 0x398a732c2c31cca 0x5041b44e638ada)))) (q (q (q (w 0x39be61987a09cdb 0x138a738c2551751 0x7c11644e38242 0xe4a739c2c3058a) (w 0x127c3a84e75863a 0x2a3c2b685690cae 0x1f845238a8d0d3e 0x195e1e887470e92)) (q (w 0x127c31d84070b59 0x195e30886568c77 0x22423a8c0a110d1 0x12543d64e77845e) (w 0x1eb62af856d0ad2 0x1eb26fac2871be9 0x27245468a8f0c76 0x1d243a587e1148e))) (q (q (w 0x1eb630883d10e8e 0x39ca73cc1871385 0x72273dc6c10e16 0x14644bb4e7d824e) (w 0x3a062cf89149cff 0x170c7264e83892a 0x3a1e0a081669d0b 0x1862744c4271249)) (q (w 0x18e42d5461988aa 0x1d2c3f089c90d46 0x16aa31cc3cf0e8e 0x107c6774e8b8abe) (w 0x3a3e2b888489d1b 0x3a46492818310d1 0x72a5bbcb770e8d 0x320a749c8690142))))) (q (q (q (q (w 0x3a143344e958162 0x1ae274bc92b1196 0x14d43494e9982fe 0x6f472a81669d37) (w 0x359a74ec19d03ee 0x3a7e2e18d678466 0x3a5c33b8ea19122 0x232c726892b04fe)) (q (w 0x4641568d129d2f 0x3a964968a2d1d47 0x193a753cc3b1259 0x18ec7344ea98986) (w 0x25bc4e487bf0fbe 0x17dc3da87b3149e 0x7947538e698c22 0x1762755c267120e))) (q (q (w 0x29ac16580091842 0x24b45168ea51ac2 0x60c2cd89249843 0x1ed436783831ac3) (w 0x249c61086110bee 0x1a6433485bf1d56 0x99c43488f50742 0x19544708e970be2)) (q (w 0xbec17b88909843 0x3a964968ea51d57 0xd4c1058e6f1355 0x293c1bf83a30bee) (w 0x1fa43ef896f0d9e 0x19dc75286110d3e 0x223c4948c210cde 0x23d41d086991196)))) (q (q (q (w 0x238474b85f104ce 0xe8e4658e4d0caa 0x308630e84310c11 0x2b1c1f48c191add) (w 0x24ac4658e8519be 0x3a5e72688ca9cdf 0xbec4484e6f9cde 0xbcc4014ea58c56)) (q (w 0x157c2cf89249d5b 0x3ac60f28af91d5f 0x15b42b4855f163d 0x2a343c18e690c76) (w 0x11bc758892d0c22 0x79432a8929120e 0x125c73f8b2e963f 0xbf434f88030cde))) (q (q (w 0x178439e86510c1e 0x183c75581189cd3 0x2cbc33786770d3e 0x39a424389770a32) (w 0x177466689769cd3 0x184422084950d3e 0x19a2666ce69125a 0x24b42df861114d2)) (q (w 0x333448a8eb1163e 0x293c3f08a471392 0x1d143a387490e96 0x2c7e49381e5079e) (w 0x2cbc0e685351c39 0x19dc0f0809512c6 0x26ac44888030e8a 0xb7417d82f705fa)))))))) (q (q (q (q (q (q (q (w 0x39fe2f08b611a52 0x60c21387b10be9 0x16fc265859b124a 0x1ec630886690cd6) (w 0x3b42c5804507d1 0x224425f80810b7a 0x14d458e88031092 0x7440f081d705ba)) (q (w 0x38f41e789ab104e 0x19dc34f87e912de 0x18443d8866f0cea 0x167448a8e7f125a) (w 0x21a41d088cb163e 0x1cf475286508f63 0x5bc2ac49ab8bc2 0x26ac243898715d6))) (q (q (w 0x24947578be70cbe 0x19d433b851917d2 0x30ec34b855b0abe 0x26ae0f285e115f2) (w 0x2340568ead1375 0x146413a891505b6 0x1a4434985dd0ba2 0x1e0a58fc1e50cd2)) (q (w 0x2bb45e4820b0856 0x14c5d487a10ece 0x72431d82ed1866 0x27241e8896d039a) (w 0x25bc37e8a4f148e 0x1fa43ef87e50fce 0x184458f866f0d3e 0x7941ac89ab125a)))) (q (q (q (w 0xe844478929124e 0x209c1b6836f0caa 0x166c74447e586e2 0x167410589150f06) (w 0x30cc3ef87a1149e 0x28b430886bb0d3e 0x14d434986970cde 0xdb41b888270fca)) (q (w 0x223c49486550f62 0x21a447a83a11196 0x232c1d18e4d1cde 0xbcc67443a391c2) (w 0x1f9603689c28f63 0x26ae3368ac709c1 0x42c16b8d450fc9 0x139c20183de8fcb))) (q (q (w 0x16a41878449163f 0x2b842a186a10b56 0x288c3f087910702 0x157c37a896313c2) (w 0x2f265b08818861f 0x2d963f08a2316c9 0x72c1c1808d18a1 0x39be6ae8ca098a3)) (q (w 0x114420184f307bd 0x1a8c2d581a70d42 0x314273fc5710b52 0x24b2744c6fd0d9e) (w 0xd0430786110e7a 0x16ac2128403090e 0x241c2af8ae10b52 0x128c74544259252))))) (q (q (q (q (w 0x361401381449d17 0xc86190834502ce 0xdbc1b682eb14bd 0x7241e783d10266) (w 0x24404786cd0e8a 0xe04561873b12fe 0x3a146fe408f8742 0x333473480919256)) (q (w 0x249c561ce810d32 0x291c3a387e11196 0xf443a589c90e92 0x24942cd81d105ba) (w 0xe041bf818304ce 0xb741e8874512fe 0x23d41d083a3061a 0x39a60e888e110d2))) (q (q (w 0x1752740c1370d71 0x2fa4205868f0cc2 0x4642f08463098e 0x27444b944c7959e) (w 0x2d4c49583d10bba 0x131c4968c5505e6 0x167c48a8095092e 0x60c49289270742)) (q (w 0x232c1868803011e 0x131e4838929111e 0x23841d181f703ea 0x99c16a49d183a2) (w 0xd7c1bf808d0456 0x258c253897f039a 0x38741b88e3d0e8a 0xb561d088cb104e)))) (q (q (q (w 0x249c0fd808f1005 0x1f7c1e7836d1cfe 0x25fc37789c90e8a 0x21240ba83810e76) (w 0x74473482d513a2 0x232c4478929120e 0x23d41d083a3061a 0x23e470865510d2)) (q (w 0x1d1c3f08ac31195 0x1d2c4e48749148e 0x60c492837f04ce 0xf443a2897f0702) (w 0xe8c18683a105ba 0x166c49344a791c2 0x60c49284a713a3 0xf443a2897f0702))) (q (q (w 0xe841d1830d05ba 0x18e462e44a791c2 0x25b4496826706b2 0x2b41878af905ae) (w 0x24942d081830abe 0x21a42d183a1120e 0x2fa45a883e8861f 0x18e656784bb0982)) (q (w 0x18fc1338e471255 0x291c4e4837f199a 0x1d243a5897f0fc2 0xe841e887450e8e) (w 0x3a343064ac3892a 0x24ac16b8e85011a 0x27241bf8ccd04ce 0x25fc50f87e1148e)))))) (q (q (q (q (q (w 0x1d143a387490e96 0x33347204e478742 0x27843f08a470f22 0xaf437a86f912c6) (w 0x27c35c4ccd8742 0x7240e6817b02fe 0xd643608711199a 0xbc472383cf06da)) (q (w 0x18e44968ac305da 0x131c187859f122a 0x232c4478929120e 0x168c32a83a1061a) (w 0xd641e7430f90d2 0xe8a263c96d0e8a 0x21a447084a7061e 0x1b34263430f91ea))) (q (q (w 0x60c1c0873b12fe 0x2742263c869124a 0xc3446584c7061e 0x238447a83a10746) (w 0x6f40228c60861f 0x444083808102ca 0x2c741958891021a 0x200c42485350642)) (q (w 0x7940f081d7124e 0x21a447a83a3061e 0x129c16a408f811e 0x2384047882703ba) (w 0x21a447a83a3061a 0x1f62047c8cb1c9a 0x13cc078801d0806 0x16ac350845300a2)))) (q (q (q (w 0x69c0e581c90b52 0x1b344e487df0352 0xe0439d897f0dde 0x761d281750ae2) (w 0x288c3f087910849 0x1caa078c6f512c6 0x224216ac1830abe 0x176a187c3bd077e)) (q (w 0x386a190c2d90906 0xe8e498830f04c2 0x2f121a7c11f069d 0x272431f85ab0c1e) (w 0x129e3a4874b148e 0x34cc358846717d1 0x24c41d186730d26 0x183c59843a3811e))) (q (q (w 0x2b0e33986b093a3 0x19aa5e2c08f1262 0x27bc4934b97972e 0x333631f84a30932) (w 0x39060478b311261 0x2fa412e86211b31 0x1a9c723c6931c36 0x23c498830f1c82)) (q (w 0x112426c4e418746 0x2cfc2d485ab09ce 0xc443c5879b0a86 0x249c0c184c71d12) (w 0x2e242c6892507f6 0xe64720855b0b06 0x24c446588e11252 0x21a41d18655011e))))) (q (q (q (q (w 0x46c0a2431191ea 0x3792263c16b02da 0x288c5cb4de58936 0x2344d08b978dea) (w 0x60c44889af05ae 0x34cc352834f1c8e 0x2f142ad8583124a 0x24c447083a30622)) (q (w 0x1ac2188c869011e 0x7fc448867b0b6a 0x386a1a7c2fd05ee 0xe8e33d86ad0c8a) (w 0x16d617e81ff0b6a 0x318c4bb8e831249 0x49c0b489af8a32 0x1d2c4b189c915ba))) (q (q (w 0x3741e889270e8a 0x16d4496830b03f6 0xabc1e082250692 0x21a442488f5073e) (w 0xd3a2dac2dd11c2 0x1fac4f7434f85f6 0x224417c880303fe 0x1ac4359867b0566)) (q (w 0x13c43ec49ef90d2 0x4cc09b8051093e 0x72c253849b1552 0x24a4483892715ba) (w 0x6a43a28963111e 0x1d1c3768175034e 0x1362278c39f07a2 0x2f8c4b680fb09da)))) (q (q (q (w 0x200c1fd892500ea 0x13c40fd85850af2 0x27bc2ad81a9034e 0x1d1c4b189db0dda) (w 0xd3c49683d10e8a 0x195446589290b6a 0x23d41cf808f1262 0x21a4188884902ea)) (q (w 0x299203ac2dd11c2 0xd240b381630052 0x6a405e89cc81f7 0xe7c1e887470dda) (w 0x1f0c0048a6a817b 0x156c20c804905b6 0x2f40b3816301f6 0x2b740e58127011a))) (q (q (w 0x249c1e8874512c6 0xb744708175073e 0xbf440182250692 0x14cc20d864a817b) (w 0xe8c3558585097a 0x2f61a48869017a 0x2b7409389af02cd 0x27243a28963124e)) (q (w 0x3ee1cf83d10e96 0x2b74093853502cd 0xf443a2896301f6 0xf041a480bd125a) (w 0x1d416e839f055e 0x23d443483111092 0x1d6470808f1262 0x2f64938ccb1775))))))) (q (q (q (q (q (q (w 0x24943f5878515a5 0x2f42ce8ab1122a 0x156c322861b1256 0x224433d86b10d5e) (w 0xbf417b82fb1006 0x108205ec2dd02ea 0x2cfc099813709da 0xfec4928add17c6)) (q (w 0x16142bc81a7122a 0x258c4ed86ed0b3a 0x156c3a2874709e2 0x2f44968ac307a2) (w 0x223c49482dd00ea 0xe7c04789311196 0xc44424817511ea 0x366203ac8e110d2))) (q (q (w 0x286c70d85c30ba2 0x2f604789310d5a 0x3ee04786731261 0x3a243cd8bdb0b51) (w 0x26221a7c175073e 0x178470d43a39736 0x106e2a4866a8833 0x3ec05e855b069d)) (q (w 0x238442488f5124e 0x2f407d8e9a817b 0x1d603a88690622 0x7340468d7b1c35) (w 0xc3c1e7874512c6 0x23d404789310732 0x60c5cb896c817b 0x1ac42ad8583124a)))) (q (q (q (w 0x24c447080bd0ce6 0x209c1b88e1d011e 0x1d443488cb11ea 0x258c3a28e3c817b) (w 0x21241cf81751856 0x238403a8827017a 0x1d643488f51196 0x386a05ec04501d5)) (q (w 0x15845f140fb8bd2 0xd3e33f88908623 0x1a5a210c61b0231 0x12f631385ed17d2) (w 0x1aca276c0751d2d 0x18a444844f1855a 0x5d41c04533897a 0x1ac407d830e8b6b))) (q (q (w 0x23c4988e970ce6 0x1ac415b8a9a935f 0x26bc74b86731662 0x13b604784ed1262) (w 0xc341898075125d 0x38e203ac8cb11c2 0x1f62189c1750faa 0x15c3eac4e70892)) (q (w 0x16a42d58133026e 0x25b44d08b3f0a86 0x1cec36687891392 0xfec49381830702) (w 0x160c5c4858d124a 0x21a44478929120e 0x5d452d49af8ab6 0x4dc02886b8939b))))) (q (q (q (q (w 0x5d456e81cb0266 0x1b340d4829f0d82 0xdb41c0873b0dde 0x241c1e883cf06de) (w 0x23d4465888f1252 0x21244e681750ab6 0x14643488cb135e 0x4cc09b80550fa9)) (q (w 0x2cfc2a185a90b56 0x27240e481cb070a 0x1d2c4b1897f13b6 0x2cfa14fc1830e8a) (w 0x15402b838513be 0x72c09981370d72 0x14a202bc1830392 0x1e442a185a909a2))) (q (q (w 0x15c37a89631446 0x86c3ab8a03125e 0x241c1b785370d82 0x51c465888f1252) (w 0x134647a818307f6 0x24b40fa84c10179 0x1b0417782f11006 0x241c0e58057011a)) (q (w 0xb740c1888f1252 0xbbc21384a480af 0x86c619877304ee 0x1d643ad87050e2a) (w 0x16ac02e84e70892 0xe1459f85430b52 0x258c4f08a230f22 0x13441e980570dea)))) (q (q (q (w 0xfec4938183053e 0x160c5c4858d124a 0xe741cf839b1092 0x223c494890700a2) (w 0x21a447a82bd1196 0x139c60b40518ab6 0x150c1af85a9073a 0x38f463283d30892)) (q (w 0x1cac51186c90f22 0x1bd437b8963053e 0x249c0c1896d157e 0x2e242c6892507f6) (w 0x223c49489070b06 0xc4a02bc3710ab6 0x387402b8849073e 0x1d42768051104e))) (q (q (w 0x23c49888cb11c2 0x209a028c86911ea 0x24c40ee8057940a 0x1440f28927011e) (w 0x232c726886911ea 0x17625f85bc80a3 0x18fa03ac5350cfa 0x195c729408f8946)) (q (w 0x1cf205ec2e70742 0x1a7c4bb860f090e 0x30ec34b866f0a32 0xdfa13bc92d145a) (w 0x99c14fc2c306b6 0x2f44958e851bfa 0x1f844e482770c6e 0x1d2c4ba897f149e)))))) (q (q (q (q (q (w 0xb745f887450e8e 0x22cc4658929120e 0x21a40f289310742 0x13fc56a42f191ea) (w 0x30ec13686970627 0x24b4516835f8232 0x24540508a6689a3 0x249450e859f04ce)) (q (w 0x1a8434f855f0c1e 0x24ac742802b0cde 0x393452787e1017a 0xb9c5f887450e8e) (w 0x249c0f282f109a2 0x22cc4658929120e 0x21a449888f50742 0xbc60508914817b))) (q (q (w 0x183c34f866f1875 0x24b45b088190e7a 0x9c404844ed8742 0x13b431b829f04ce) (w 0x39344ba897f0fc2 0x232c5f887450e8e 0xb7449883a11166 0x14d45ae892c8123)) (q (w 0x18442138a7c89db 0xacc6d386579256 0x39342768637060a 0x249448a8b1d0306) (w 0x209c2cd859d0a6a 0xe84465809103ba 0x22cc498886911ea 0x24602888e1017a)))) (q (q (q (w 0x24b45168b611a51 0xac3078a688d93 0x9c44958e85143a 0x25fc3f0829f04ce) (w 0x2fc43a2874712ea 0x232c72686c905ce 0x162c2de46c98742 0x19d42f384bf07d2)) (q (w 0x14d4742802b0d2e 0x13b432b88cb1c9a 0x167449289150306 0x209c40188490b36) (w 0x7440ee81e103ae 0x23d41d080910d92 0x2f4459893110d2 0x2a5a048c05111c2))) (q (q (w 0x2f62e1897317be 0xfa2276c2e71259 0x1b265f486579ade 0x1bbe16e82e709a1) (w 0xa7e4ba897f053d 0x73238ac20b1a85 0x28b4718475786aa 0x5ec74c47d5925a)) (q (w 0x2736308863c935f 0x3a024d7c9af0d81 0x46449649df8266 0xb0c30782dd05ce) (w 0x170c49582710bee 0x1d141e649ef8b7e 0x189c1f4429f853e 0x2cbc08c8a4509ea))))) (q (q (w 0xa7c16e82e7125a 0x19ac742892b04e2 0x19cc18683531436 0x232c742860a86a7) (w 0x2cbc3ea8be6879b 0xb944968a2d1006 0xb0c4f782dd05ce 0xdfc39c871d13fa)) (w 0xd4c1e6892b04e2 0x39cc6731196 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,3874194599633979097127),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,3925385817382702699704222881551757502893400078),(14,20771215915279992755492794126762762269),(21,1099011915513610422),(25,134702725259445),(35,954875282531164297),(40,102266796630102),(43,1139544311487709208),(46,8302025743848803926161),(55,8043694750228364476572),(58,76473598008652286156546193),(69,1067447680156934282),(71,13577312604388260708369),(72,138550948839510),(90,113261375783055),(91,1099011912359174291),(94,73451135930705720041193646),(95,1425454),(120,5821361075716184655889488628940826),(122,139104395567134),(125,16980533417),(139,136125575894832257351907518491613175422997),(140,16175169712),(167,871610736541905742518072639502),(203,119859250954395),(204,123709286916303),(257,80273610948643),(261,23757471843),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(276,26296350451642499535708185),(278,1324087979945549830),(280,792729753027199111),(282,842273747176317063),(289,1017922379652120710),(296,130872971751863002314694698),(310,9298244510967508893868),(314,34156139369260888915304480),(315,7708187196958356039339604338769951),(316,10994736881380184383498),(327,837765199746654346),(328,1053937981860438154),(329,70729023428980979902242951),(335,160950341171361687691157954602),(336,214768032062890090241803503869556212477074084810858510),(360,788223404620783751),(362,309514329630138465305336471574),(376,927788805392687119),(387,131953275027600),(388,106695673137442950270910544),(391,1139514620849135702),(392,12765583798204147130397),(393,9039990091185789468845),(394,11289920813158069854226),(396,100617462005907),(400,1017927327051800742),(405,837769598330101906),(406,1089971177462849682),(407,1089973376486105234),(416,63140865383266934065693321275441217602),(423,1139545407443238998),(425,5132051294577268780764781974282287),(431,138554640236720),(455,846779546565165203),(465,9335137998564434337968),(482,138551150198940),(483,9335151509361906786461),(486,1139544312159584342),(495,35365286459720864111280180),(496,14794739153262386675778),(502,31737512876698645807292456),(504,1468216364308684806),(506,16309379102),(516,100617059377302),(520,905332938320978086),(524,16980533489),(525,1099011914574028978),(528,139104396075184),(530,517287690769664243094370381709316471390234),(532,14027399334),(533,12175256455500821782538),(534,12175328513094859710474),(535,12175328519691929477130),(544,111225787599529900205940815),(555,846779546028318867),(568,133604757168309),(595,794833976715789493584905240608),(596,132505379938511),(598,34155991687194967395319822),(599,132506990534857),(606,1139543212782067865),(607,123709286916241),(611,65288709594695068021751942),(616,138550277177430),(618,2028466291749516060052333485178886),(620,282280555275775397087943393298),(625,8929174477518729814162),(630,1080911193931391023),(632,1139531664621674667),(662,123709622419609),(665,9335137999111438147670),(671,1950137255880548374),(680,66800641758581733673107611),(698,123709890977992),(699,1769577),(701,1139544312226996437),(706,139103322218696),(715,1135030266232520860),(716,12987016787981636993041),(727,2535581007247682056356713288040480),(730,11584825526706189361181),(736,100616656593031),(738,16242262243),(751,197919140020264),(773,1139544312159944886),(779,2271899778577775247328590166507564),(780,2515288693821595332952751874785324),(794,1135039063398908045),(796,1094507212414591121),(797,111234162421339913628229664),(801,1067481219825541326),(803,139104395558942),(809,1085495067303846033),(811,14497251532),(812,4612203982417885093917),(824,1675403390463148084),(828,98968060395688),(837,224308023181366),(852,139104060137653),(859,134704335896755),(860,14351864145614343323654),(861,7969556451925602828336),(862,14499438098204019736582),(863,14647012050793696149510),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,14228750489),(869,3023169),(870,3514655),(871,3547451),(872,309519165923766794971811274812),(875,3285257),(877,3481873),(878,3514641),(879,942110),(882,3547417),(886,3416349),(887,1134954389459836975),(888,981843547941068830),(889,1022595298862544476828044877838),(893,133605159698599),(894,3547423),(895,14499591230488700059682),(896,14647165183078376472610),(897,14794739135668052885538),(898,14499591248083033849922),(899,219909976670262),(900,846779546028261515),(901,3186983),(903,155186539079191546771280519075977541050402),(904,3186987),(906,109420847483397865002721327),(907,11031603362225638146114),(908,19647258430254539801411598),(909,32644945066125572801159182),(910,3481903),(912,810742502202212376),(913,3186995),(914,124825538748690652589318155),(915,4317051569788667977746),(916,1414228693312036890),(917,29319845686869884500394006),(922,1974361),(923,16980312277),(924,5132051323592263237285526129467430),(926,16175169744),(929,80273610948675),(934,34155991687204313848217632),(935,14647165200672710262850),(936,47284301979663),(937,222108999925814),(938,3318087),(939,86440299278989811010232334),(940,14942313105852063088706),(941,15052993570294320398402),(943,80273610948709),(945,262473514573395310948597170186),(948,34156139261164601313984526),(950,3481935),(951,3514703),(954,12765628834750780817487),(955,3383639),(956,3449175),(960,80273610948638),(961,13356005721448725102666),(962,2842911),(964,3514715),(967,1089951383434608754),(971,8744765618765524795548),(972,1080944184179867760),(974,116010759110803),(977,123154966519841),(981,3023211),(982,1393950400318465135298120220238428231199621130),(984,13577312602188029632529),(990,702641815480746012),(993,1139543212648267957),(994,9135466937891663127740337780236323776850680823825),(999,93546519248482892429810509810079527904467002176323616),(1000,981896331680506002),(1001,128108339847346),(1002,932341889620639830),(1003,1288114707726852118),(1004,2028448957264014187361744988487686),(1005,10551947485558790660121),(1006,11806208973589243494429),(1008,3416445),(1009,1873533183140954144),(1010,6494042129102837760086),(1013,10551893412126692425745),(1018,1135011022027186332),(1019,16376406177),(1036,132506252378321),(1037,134155653800114),(1053,8633918497494601515146),(1054,1094478076094898330),(1069,73753441168057331587858579),(1070,1080981022584717456),(1084,16980533337),(1085,12282380423),(1087,819735405792378934),(1089,837749804301860922),(1091,80273610948672),(1092,1562766664964194318),(1094,927821796849270862),(1096,98967590600790),(1098,981864992377716826),(1100,1008886590141939808),(1101,2312358119223893354409706884513798),(1103,12282150951),(1105,86441553801710807428620317),(1107,1135006073687965820),(1109,124258706972807),(1114,1589832797848731696),(1115,34155991763778151360233489),(1116,127557241856135),(1117,8965964399367460831366),(1118,15168299209),(1120,1999017),(1197,13429788191944845393964),(1198,95667176218673),(1199,12322934001327489499206),(1200,14832836817),(1201,3383583),(1202,2629919),(1203,1445673074652561430),(1204,1445681871819456550),(1205,1292568831210160160),(1206,10551947470165694996502),(1207,3547457),(1208,19647110820264355939139598),(1209,133606435258566),(1210,3383599),(1211,12986944725439260139551),(1212,1589788262728417302),(1213,13023757126250176700438),(1214,10588867995857018429471),(1215,3383611),(1216,2892091),(1217,1080943081916342302),(1218,2028448957264014187371642338213922),(1219,119311240405195),(1220,139103053766856),(1221,116562259992721),(1222,71334740879533037279838348),(1223,1058448728514674830),(1224,27808651491857247890653210),(1225,100617059246215),(1226,309519165923712734181814820878),(1227,11806425149669892284448),(1228,2482463),(1229,8855139778499468304443),(1230,100617260572819),(1231,12282380311),(1232,10551947470165694996494),(1233,11142315338119512449038),(1234,134703866249397),(1235,1094477525801844870),(1236,282280554095039643588122443794),(1237,1094498968896159890),(1238,1062978716488294539),(1239,16616688732437931716369072554770653190),(1240,19647258443765338347929626),(1241,1139543212648366288),(1242,14508844000472858901004302),(1243,127558516924591),(1244,139104530088114),(1245,19647258394216945615552526),(1246,851266649557827642),(1247,3121505),(1248,134156593594569),(1249,80273610948694),(1250,12214526016),(1251,16912924796),(1252,3514721),(1253,309514329630138468605683433504),(1254,13577366650333239771184),(1255,19647258394225192422604814),(1256,139104530169965),(1257,29319698112943135964528654),(1258,15638102220),(1259,1445724207648047164),(1260,12765628834750780792858),(1261,3383643),(1262,2892123),(1263,117570471175457090184601610),(1264,3416379),(1265,2580767),(1266,3121499),(1267,14631223386),(1268,1134987379708313724),(1269,1982494),(1270,12214525982),(1272,100065961238662),(1273,1491008),(1274,1490974),(1275,3547439),(1276,138550679928919),(1277,100617260753046),(1278,3481963),(1279,247605237042488134778759692312),(1280,14315123807345938333762),(1281,16980533464),(1283,103366643826827),(1284,1589797059895312398),(1285,67706745750898610778406958),(1286,8929287105995609694383),(1287,16241057856),(1288,1982528),(1289,133055940132951),(1290,16242180192),(1291,123157516910679),(1292,15033876576),(1293,139104530219186),(1294,133606502391978),(1295,3383631),(1296,1508759207657734176),(1297,3416411),(1298,138554102481008),(1299,139104530268376),(1300,2744607),(1301,34155069304946488477171729),(1302,15637282902),(1303,24181431293125797785813006),(1304,127556637876399),(1305,100617059385486),(1306,1134992872366907451),(1307,8929061886975671803965),(1308,16980312245),(1309,121508115734677),(1310,116560246309013),(1311,66196252509633430609363084),(1312,8265123215508995563547),(1313,102816619372691),(1314,132505715417264),(1315,3481969),(1316,1135030266030686301),(1317,129206173802669),(1318,9298212923638247186507),(1319,3383659),(1320,11585037196439035699226),(1321,11806208971939372072977),(1322,6494024117452704669832),(1323,37783211921949166198521888),(1324,8929287077952156991569),(1326,1998953),(1327,2028404384168011861222355525255174),(1328,2170465435547780508135207559380998),(1329,54407565543407564495143048),(1330,977373487780929670),(1331,19647258394225192691040270),(1333,1053944579265749130),(1334,1139543212648243404),(1335,129207784136843),(1336,129207784259693),(1337,8670987630975357599883),(1338,2974011),(1339,103915594293390),(1340,96218677321870),(1341,13355929156954310008879),(1343,3416427),(1344,134706416476306),(1345,139102986403949),(1346,139102986608828),(1347,1044949474571321408),(1348,1080959577744744497),(1349,1080959577744613423),(1350,14020088508102268911676),(1351,13577366650333239574576),(1352,702630265642000443),(1353,1080963428250878096),(1354,15101272268),(1356,121510196502728),(1358,14496964777),(1359,1094477526070542490),(1360,139104060383445),(1361,981870486445580315),(1362,1103503417425625244),(1363,119310837670022),(1364,29319845722916825407553568),(1365,1099011914909311159),(1366,133603213631638),(1367,133605831188693),(1369,6715398548333900587023),(1370,8154384215269987958920),(1371,1292586425544015904),(1372,29319845722898681519357974),(1373,10551929440923711389721),(1374,1094498968359362743),(1376,18136064199188913963876366),(1377,139104530170044),(1378,134156727967954),(1379,133605831123122),(1380,139104597278893),(1381,11806479192865420607517),(1382,1135039612953796816),(1383,16174940336),(1384,12986944727638752886807),(1386,8892375597952793968813),(1387,134702725243050),(1388,1292586425275514912),(1389,12282150963),(1390,10551803340134145040406),(1391,515043509127709532471063355532),(1392,12765709902292852490266),(1393,29319845736440270149648410),(1394,262466865186225991416331452422),(1395,1139544861982916817),(1396,2535566147130843000300927109513230),(1397,29319698112917294823981078),(1398,13577312604388730871887),(1399,132506319249577),(1400,8892375600151817486536),(1401,4612122915974116933661),(1402,1010189298781407367250928271426),(1403,1103515514603757734),(1404,72842392754699580916334624),(1405,9335137989768072790221),(1406,1139544862318100653),(1407,8966176068551625236614),(1408,1139544858761240749),(1409,37782510927659966457446429),(1410,23879015370781403396653070),(1411,9335147008512400982216),(1412,1099011914909565140),(1413,1135041812513890484),(1414,133605831123154),(1415,1135039612953690313),(1416,1900633),(1417,860249),(1418,240187873930747283524966146070),(1419,13577312604388260962352),(1420,10551929453568162258970),(1421,1292583126337929242),(1422,1769641),(1423,289712426862532289682567872564),(1424,15168102569),(1425,133605830877365),(1426,37783212016548400826384464),(1427,1094503917638238408),(1428,127558517113032),(1429,119861331779735),(1430,1135040162575360180),(1431,16376537304),(1432,139104530301148),(1433,129758143275051),(1434,11584965138294637936671),(1435,62870046267194771252543623),(1436,1878119800258658364),(1437,133605831098485),(1438,133604757135541),(1439,12765561280205473407007),(1440,3579082724901046706193),(1441,8707921672962785788108),(1442,12282175623),(1443,1085484072456257681),(1444,9335151511563212128460),(1445,8296213655892576140887563882840074),(1446,123617277192009961460531234),(1447,4612172457219889520669),(1448,133606837780693),(1449,309519165813032273038830600224),(1450,16309223637),(1451,12282151047),(1452,104576695564619044209549341),(1453,1914091971287842864),(1454,1974488),(1455,13356465095208189386826),(1456,133606837854421),(1457,1441249191900184608),(1458,1032515441575152628765896966170),(1459,7047012391),(1460,34156139337730741036646417),(1461,27808651527870649867649046),(1462,9298253519816232632522),(1463,1139543212782461081),(1464,792729753094414482),(1465,12281339927),(1466,31737992492042912719716392),(1467,1445724207648178236),(1468,13577366650333239771216),(1469,9335133493865228107976),(1470,132506319438024),(1471,12765709898993713274909),(1472,1139544860908757149),(1473,544757697290793403921059741836),(1474,8707921672962987213006),(1475,29319845722916825407553565),(1476,139103053611165),(1477,1139540461520126109),(1478,282280554205729115229634494482),(1479,19109680905698706004960229466862338054),(1480,11806353092076122865689),(1481,14020088509751939129436),(1482,1103485275349622938),(1484,132506990485703),(1485,132506990485680),(1486,133606502392010),(1487,12282306710),(1488,1067481768373346442),(1489,1139544312226996424),(1490,1085496717980950733),(1491,62871706699349633019265160),(1492,31737992437986521172475938),(1493,14352192925980401221638),(1494,1058462474557808840),(1495,8670960626972128403595),(1496,1504313885569187919),(1497,8966167082795464859860),(1498,34155991763778153507848224),(1499,15168250022),(1500,76473524203656097062863002),(1501,29319845722916825340444701),(1502,8966180598542350631118),(1503,1139543212648243401),(1504,846779545692643467),(1505,1058449279075721355),(1507,1058449279075852442),(1508,133606837854417),(1509,133603213631654),(1510,65289816489413132611166344),(1511,121510733349021),(1512,958569),(1513,2150183021712667094620374800023562),(1514,37782916796570231252451357),(1515,1044959370579132584),(1516,1139544862318362829),(1518,1058466323184050376),(1519,1085496717980852429),(1520,132506789249228),(1522,12987070831177098764368),(1523,127558517203150),(1524,14564294809),(1525,16175005897),(1526,1085496718383653081),(1527,11806479192865622130720),(1528,11806479192865622065184),(1529,132506319528142),(1530,16980443317),(1531,10883876259756947619846),(1532,1139539913106481325),(1533,139102986395829),(1534,73146948904729977818603690),(1535,14497259701),(1536,842273747780214938),(1537,134706416558269),(1538,1139539913106366621),(1539,16175005865),(1540,534827880072597838668734529568),(1541,8670987639222433071242),(1542,1139531665762648237),(1543,128108339847318),(1544,309514329630174497402702397472),(1545,116009685147786),(1546,119310837670039),(1548,133606435135689),(1549,72842392754699580916326432),(1550,16309223605),(1551,8966176069101918019757),(1552,1085496716705767594),(1553,1058470170803413131),(1554,1094498968963268755),(1555,1135039612953764041),(1556,8296213655892576140887563882962958),(1557,10551785325185745502233),(1558,124256626532487),(1559,1288112508703596558),(1560,8265136760399987286172),(1562,1288114707726852110),(1563,10551929453568162258958),(1564,927825092632322126),(1565,1999089),(1566,1094477525197996179),(1567,1562766114872803342),(1568,57128644878783260614418486),(1569,846779546028163211),(1570,1135039612953428137),(1571,8633895950355312517174),(1572,1945608371512672288),(1573,11806208973588706623517),(1574,133606435012778),(1575,14020088505352482938909),(1576,6369384770448288444354576615989274),(1577,133053121486902),(1578,309519165923712737481087778833),(1579,123615100291544634567647238),(1580,114859759342597481028821024),(1581,117269494144196338226946082),(1582,37781330205425513064038426),(1583,122407096840658888262115334),(1584,123709890822301),(1585,29319808829428677921341469),(1586,11806208973589042167833),(1587,122105197422654854925770786),(1588,102816485294234),(1589,819754099772031030),(1590,1139531114798727325),(1591,842272647530389658),(1592,133605831155925),(1593,1049435481946013865),(1594,1139513521471725722),(1595,792729752825897095),(1596,1058449279075868826),(1597,133606435135701),(1598,1085463729074946190),(1599,119861331779730),(1600,1139544860908757171),(1601,8633913992245169733770),(1602,309520072655047510439846445088),(1603,127558516859049),(1604,1589821252104241226),(1605,29319845736440270149992480),(1606,8670987648019868237962),(1607,1094478076094660755),(1608,76472675500278829288685715),(1609,932341891634348177),(1610,8117414157133615882380),(1611,70427603630808318149271692),(1612,7637771781922016583734),(1613,1085496717980573866),(1614,1094503916631605452),(1615,133605830910133),(1616,96768768688297),(1617,103366643761299),(1618,10551947455322220896270),(1619,702614870398582801),(1620,1360178899908419598),(1621,1950150451093954574),(1622,8265082710607321956496),(1623,1135011021960126620),(1624,98416425255046),(1625,8966135548799832473746),(1626,16616688737389691836617105506075492358),(1627,12282355862),(1628,6567734513308464062525),(1629,788210208669253766),(1630,1085495065357689003),(1631,65894168840314705865482287),(1632,11806208973588706598929),(1633,7969714102104837243027),(1634,67707557569739948162424879),(1635,119310502117542),(1636,76473561110659443088392348),(1637,16376463449),(1638,13577312604387522510865),(1639,76171182131347188388020378),(1640,15167774855),(1641,1085486821436653744),(1642,133056612057254),(1643,16175087782),(1644,10551929462364255281166),(1645,119310904795302),(1646,132506990543049),(1647,129207784546474),(1648,100065222516752),(1649,12214992912),(1650,134702456807590),(1651,113259361722383),(1652,13577312602188029493265),(1653,5111711970865893093520534056108172),(1654,15033565217),(1655,12322934001327489499150),(1656,100952906505339994402013198),(1657,927843788289327131),(1658,1080966175620202523),(1659,15033172023),(1660,12987070831177165439005),(1661,4543710395548413422640188078080032),(1662,702614872546091038),(1663,113253993013263),(1664,8929034874177625145458),(1665,837768498281513018),(1666,810744701695393960),(1667,846779546095444138),(1668,846779546095444141),(1669,98967590600734),(1670,98967590600768),(1671,824256600088977543),(1672,1135037413930442924),(1673,9298244509318241452204),(1674,102816283992218),(1675,7637699726526800527495),(1676,124258639724678),(1677,133606434980006),(1678,133606435258534),(1679,121510666330258),(1680,6862977020473640075402),(1681,1139539913509036205),(1682,1080977166776803345),(1683,1135026963334570077),(1684,1085495068646342832),(1685,8264979100320718872634),(1686,1139543212648366256),(1687,827014676003959742973000204302),(1688,12987485162342279544849),(1689,139104530301116),(1690,9335151511563211866284),(1691,71032730812578761746538634),(1692,9334975841487306236045),(1693,1053911039865626654),(1694,623994626140594960057253593254),(1695,123709286932626),(1696,792729753027223687),(1697,13355929156955920621615),(1698,96768768532615),(1699,70427603743407104456769676),(1700,806241102067851402),(1701,824255500577456266),(1702,76472823227382396752560284),(1703,1139540462124204220),(1704,130304678682797),(1705,8265100726655300206736),(1706,134702725243019),(1707,130303873360038),(1708,932325396946477086),(1709,12987016787981905813536),(1710,70729023428980979902275750),(1711,981853444753825822),(1712,1013357199118032923),(1713,8117274542246028476477),(1714,16241057822),(1715,15168037033),(1716,8634085116382599127127),(1717,8929233021562488823895),(1718,8043735295270669844679),(1719,1769673),(1720,96768768655499),(1721,1089973376687440038),(1722,60150922525369571753476231),(1723,626464157735231702525732356240),(1724,15771516958),(1725,128104850071694),(1726,1115127105272613118710286232465629873531076614),(1727,810744701695393959),(1728,6936818041062713122950),(1729,900812294585450633),(1730,7969808679346547925128),(1731,7600878243190485016591),(1732,12987016787981637378080),(1733,7527086821577518686344),(1734,8744765612167649624208),(1735,67707852726712808970059920),(1736,123159866613912),(1737,1932097572630626336),(1738,9298086833846011830353),(1739,7600761199081552486428),(1741,37782916841612276182507549),(1742,981899631557959818),(1743,103916131229846),(1744,13356005721448725102634),(1745,1099011914909589722),(1746,8707921672960638042284),(1747,8966180598540001484974),(1748,1103480874954039442),(1749,15570804917),(1750,8265069165717538734161),(1751,73752776878049562263527483),(1752,133602945179814),(1753,12282380463),(1754,133602945179823),(1755,9298240006267967209642),(1756,54408119017795615619891334),(1757,15033327712),(1758,12765628834200420999194),(1759,981870491076845706),(1760,846779546229465235),(1761,1139543211641372845),(1762,133603213631657),(1763,1067456478330634413),(1764,124806650757288),(1765,842273747646120104),(1766,6641602578041531351174),(1767,1135041812513841332),(1768,8929151952371149840465),(1769,11695686131284848214050),(1770,1558357077675171866),(1771,959382731724595378),(1772,1085463728873414798),(1773,6899906535768945041562),(1774,1094478076094898346),(1775,109413689245831),(1776,133603213631623),(1777,842273747176325270),(1778,153824247165813226898073070772647151149090),(1779,102816283967549),(1780,16980353237),(1781,7969817682696907849863),(1782,12282093703),(1783,1712329),(1784,1013429223304609926),(1785,9298262511619103187123),(1786,842270998598623371),(1787,824254950485901447),(1788,851276548451647627),(1789,100617260589203),(1790,9298240006267967250602),(1791,648580472037040158),(1792,102816619528342),(1793,1017926777765699718),(1794,8080516174183870578843),(1795,16308322334),(1796,7651278878),(1797,1139513522210095258),(1798,120409946644614),(1799,810742502403670154),(1800,927840490828922958),(1801,626470506219332370287616721040),(1802,981870484633411611),(1803,86446239585456102966550542),(1804,1085491767225467048),(1805,16980533480),(1806,100065758928919),(1807,8633913996085943459883),(1808,1008905284121591904),(1809,85768014356507),(1810,102264782405655),(1811,1008885483583037465),(1812,264946673646399610962649014289),(1813,54408008319304680359378960),(1814,1089970077414260850),(1815,4908922523547625601238539262361647),(1816,1085495067438088337),(1817,279803768724178316658479456278),(1818,12322780866295170981919),(1819,3367548648892260790728930442054176270729756678),(1821,11806425149670160719904),(1822,11806208974138932191257),(1823,842273747176177799),(1825,134705208270944),(1826,23878056036510077672480790),(1828,41875225666782005104206695762565955729),(1829,19647110815760756311769105),(1830,1982519),(1831,958553),(1832,114860939934220949031190560),(1833,109412398870107956040917039),(1834,8302030247994227081244),(1835,594274089419844137426158207116),(1836,1099011913835569335),(1837,130304410247341),(1838,8744693534779314937998),(1839,86441553675605619815735313),(1840,47282154250255),(1841,122408351372412926619615298),(1842,747805852612901954708832616486),(1843,810745251450986582),(1845,123315045737123898500644930),(1846,100616455266439),(1847,70729023428980979902259366),(1848,31737992437989270488449058),(1849,91284746309640615218200616),(1850,846779546430816403),(1851,6752319075129434103894),(1852,6899789433930282745942),(1853,50180385215554181418736295569766285346),(1854,1288112508703596570),(1858,15772442679),(1859,7969817686545534189703),(1860,1072109273213833035960054702106),(1861,106390084321065885076029457),(1863,702630267856855126),(1864,119852539273243),(1865,10551924963163681062938),(1866,70729798237268071574225031),(1869,16376406169),(1870,557120473699127305818548043862),(1871,133606434791593),(1872,8966176064703066112086),(1873,9298244509318241452203),(1875,16375480406),(1876,1085497267669303441),(1877,1085466478122491990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2083030,get4 s2083030 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2083030 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cbc08c8b6f104d 0xb9c3a2892d1722 0xdfc14f897f05ba 0xf341ab892b04e2) (w 0x2384339873906a6 0x24402888b31196 0x19f4254429f924e 0x232c14f8e4c86a7)) (q (w 0x182e2e1860a853f 0x1eca14fc29f11e9 0x209c6a181f11b26 0x170c28c8be91256) (w 0x179c584868f0b7e 0x163c5c485910b06 0x34cc561860f0ab6 0x39342c7c9270ce6))) (q (q (w 0xa7c1cf88490732 0x22cc46588e111ea 0x33c214fc09100a2 0x2dea4f7c41f0872) (w 0x28161f283e7155e 0x296e04e80990d85 0x18fc31e84050bbd 0x21a2534c29d0546)) (q (w 0x12cc3284a7d9c3a 0x2b0c2c688488967 0x1ce254bc399073e 0xd6e54b88cb06b6) (w 0x25fc3a28e3d00ad 0x358454b835b0702 0x393443488f51196 0x14445988cb11c2)))) (q (q (q (w 0xb12028c29f0122 0x60c5b240579332 0x27c62b40918abe 0x346214fc1c9039a) (w 0x1ca4048435b8b86 0x1d143a3897f0306 0x31642268b1e8123 0x16a42d586a10d46)) (q (w 0x1e6c3f48b3f0a86 0x2fc416e8e890f16 0x24942af81830122 0x24c41d089070b3e) (w 0x249c0f2865511c2 0x19bc2ee8cca889b 0x272434f8aed0b5a 0x1d243a587e1148e))) (q (q (w 0x193a394c4950e8e 0x125c307880305fa 0x16ac351892d090e 0x27243a387e11ab6) (w 0x121c5d847398e96 0x9fc32782d70c12 0x307254dc2f70c3e 0xbf444888031a62)) (q (w 0xcc41ef4ab185f6 0x183c2f6869f1122 0x121c247864f0ca2 0x17b44484331920e) (w 0x16b428c8c1d0d2e 0x195454d8ab10662 0x1d1c3f08745143e 0x15a42b6874b1392))))) (q (q (q (q (w 0x2344f74a9b8e72 0x352a55fc2d70c12 0x26b455f827f0df6 0x101c1f0870695a7) (w 0x146456982dd0c82 0x125439485ad0c1e 0x24a44838a9b125a 0x1d1450f865506a2)) (q (w 0x1d2c4e48749148e 0x101e39c85690ada 0x209a54dc2f71561 0x315c0e0812b03ea) (w 0x200c04082b7053e 0x125c198864f1cd6 0x24a44838487091e 0x15a42b6855b111e))) (q (q (w 0xa7e0b785711092 0x1adc04a8c2f06c9 0x116425d85591006 0x1a7c1f4860f0c9e) (w 0x1a5c33786750bd6 0xa7c2d685190d26 0x195454d8c5102de 0x1d144bf896300a2)) (q (w 0x1d2c4e487470fc2 0xa7e47087390ab6 0xa7c49686110e51 0xf3c14fc4071256) (w 0x14447089310742 0x113448a892703ca 0xa7e14f80508663 0xb74203c63709a1)))) (q (q (q (w 0x113448a829f17e2 0x249c0f289310742 0x1dfc29445eb91c2 0x8f46a545298e0a) (w 0x17743e7860f135a 0x24a42d685190d2e 0xcc40288655111e 0xe8414f8bf105ba)) (q (w 0x125447081e51262 0x245449385eb125a 0x9fc73b46b7889a 0x1ce64d68abf1a96) (w 0x2bb43bfcbd10d3d 0x291c3f087390c1e 0x1e443ca8793143e 0xa7c5f882dd0d6e))) (q (q (w 0x24c41d0844d122a 0x24b4470892703ca 0x1ade02885eb1b6a 0x1a4428c866f1909) (w 0x18443e785dd0d2e 0x24b424a86b71256 0xcc414f8bf10bd6 0x24a422689150b42)) (q (w 0x238449883a1111e 0x249c43481e50caa 0xa9c1598608853f 0x1c943d685f88663) (w 0x1d1452782710c22 0x11361d082e707a2 0x249404886ef17e1 0x238449883a10b3e)))))) (q (q (q (q (q (w 0x22cc493886903ca 0x4043934091853e 0xe042a186a109d6 0x1bd44f08a230fc2) (w 0x4062af81831342 0x5ec01080070e0d 0x258c4ba81cb058e 0x299c4dd874504de)) (q (w 0x18ac5f0426f87a2 0x2d1a275c64f0ca2 0x18ae27585eb8976 0x223c48382dd04dd) (w 0x22cc04889150142 0x195443481e5053e 0xd4449389310742 0xda2137c8e100a2))) (q (q (w 0x49c4ba86b79952 0x1c9e1e889bb0e8a 0x1822137c26f080d 0x24ac50f860f13de) (w 0x26543a2872904ce 0xb9c24a83d114ce 0x404492826f125a 0x22cc04889150142)) (q (w 0xd4443481e5053e 0x238449883a1124e 0xdfa048c65500a2 0x86419b861704e2) (w 0x1a8422884ef07be 0x100c4bf87e10d46 0x272c60887450e8e 0x4062af83a107a2)))) (q (q (q (w 0x86618082ff1121 0xb7453380971006 0xdfc07e8b8c84df 0x272413b429f8706) (w 0xf443a3874b0fc2 0xe8449382dd080f 0x28ca277c8e11262 0xdfc30bc08d04ce)) (q (w 0xd8c093830d1376 0x1d144bf823d196e 0x238449883a107a2 0x35144e1472980a2) (w 0x32dc6b98d710632 0x24439482dd047a 0x3a2048c0511166 0x24443447298102))) (q (q (w 0xd8c6b88d488123 0x1eb611e8739996e 0x13be43484ef11e9 0x13423e7c61f0231) (w 0x126c57244ef89de 0xe0404e809901f2 0x25b44e58b3f1ab6 0x258c2af81831342)) (q (w 0x27243a289db12fe 0xe8417383d10e96 0x10e417889ee81f3 0x1c9c2cf82f093df) (w 0x14447089310742 0x13bc17380f9124a 0x24c4493888f0be2 0x21a447a809111c2))))) (q (q (q (q (w 0xe84203892681f3 0x101e16e84d085e3 0x1134470893105e2 0x241c43480f91256) (w 0x24c449388e11252 0x1a5a048c8f50122 0x79443440f997ce 0x249c47a809105e3)) (q (w 0x13be30b83828123 0xe022f8c1831342 0x25fc4b6861796e6 0x60c1e8874512c6) (w 0x2ac673b8d729537 0x2fd255fcb9b1a9d 0x2b4e4968eab145a 0x24456987ad00a1))) (q (q (w 0x26b4240843e95a7 0xabc53b854b08b6 0x9fc3048d331662 0x105c5c4454b8c46) (w 0x26b65018e1b1586 0x152e6da854b1d41 0x18846f48b891a99 0xd0c2f386af0d62)) (q (w 0x152c6b98bf50cfe 0x152e028823d1b66 0x14642ee88b71005 0x36d45018e1b1cce) (w 0xd0c69a4ae585ba 0x2b946b982270cfe 0x152c11e87ad06c6 0x1444598ad30c6e)))) (q (q (q (w 0x15122a5c091124e 0x25fc4ed83831666 0x21241cf83d10e8a 0x26245c489251546) (w 0x12543204aa38ab6 0xfe4020826495a7 0x194471885d90852 0x1942214c5e5046e)) (q (w 0x18222f1c5e30982 0x9bc1338697130e 0x9be25489150732 0x19f41378def1a9d) (w 0x186c4d98d2d15ce 0x1a2a137c5e117ea 0x175c36285c50caa 0xdfc115801f01fa))) (q (q (w 0x25fc39282c30706 0xf44533874512ea 0x10a4448468b84e2 0xb9408c88030c52) (w 0x223c483868b05ba 0x17845fa835111c2 0xf1a214c92b00a2 0x1cf45cc8b2906a6)) (q (w 0x2c842ea88910c52 0xe7c424858f0b8a 0x2fd413784290732 0x9be02888e10bc2) (w 0x2aa431e855b13a1 0x280c70d85190bba 0xf443a48a47078f 0x10c448a44298732))))))) (q (q (q (q (q (q (w 0x121c24a8d3908da 0x300c20685ad07d2 0x1a442ec85191542 0x8942f48237163a) (w 0x272415e8307060a 0x10a41cc83d10e96 0x152c137892d05ce 0x14447a89270122)) (q (w 0x14e40218802930f 0x146455084110b32 0x8dc58e85d904ca 0x1ab2132c9270bd2) (w 0x2fd433f85e71546 0x27244c382651122 0xb9c1cc83d10e96 0x2442a5826f125a))) (q (q (w 0x99602888e111ea 0x183c3538a5d0c79 0xf443a48a4704ca 0x9bc49682e70732) (w 0x99647a854b0122 0x2124470817510d1 0x24944f788688823 0x10441c0865d0622)) (q (w 0x9941df8a4b1092 0x287c4ed8429125e 0xe641e8874512fe 0x24b4173892711c2) (w 0x2442a588f504de 0xc4628c8b1c84cb 0x19fc2ad88910b52 0x14e2208c6af0d66)))) (q (q (q (w 0x19f45f4823719b6 0x2fd434886971122 0x183c310863d0bba 0x272424a89150822) (w 0x1d243a584a7148e 0x10342ec4429924e 0x179c11b8b1d0cbb 0x1acc33f8aa31122)) (q (w 0x261e47080510d5e 0x2fa411b865d0a71 0x1a4434b88910cfa 0x2e24542465d97ea) (w 0x19742f389d187d2 0xe7c42489870c42 0x144470842907a2 0xb9c5888aa88853))) (q (q (w 0x3754304465d8bce 0x276c161826706fa 0x1e6c3c8822b13ee 0x146420685a90bb2) (w 0x21242c189250d2e 0x2a8c2f3865d073e 0x10a431186b30ab6 0xb9c49388e104ca)) (q (w 0x23d4048826f125a 0x5e421542658a96 0x17ec30984951092 0x196c31e8641061e) (w 0x1a2c3a985dd0bd2 0x3f436186bf0eca 0xb0c1c1837f003e 0x25fc5278725148e))))) (q (q (q (q (w 0x299c3a2874912ea 0x223c483839907a2 0x9c4173805106a2 0x1042214c8e11256) (w 0x291c4e4863d0c1e 0x1a2c3a4874b0bba 0xd44447890707a2 0x10a4470892b05ce)) (q (w 0x19fc69a441180a2 0x163c2e28b211122 0x10a4208839f1092 0x249c028826f125a) (w 0x60c215441191c2 0x1d9432d80a30bf6 0x1b0c35f87530db2 0x3f430984950946))) (q (q (w 0xdfc31e8641003e 0x1c9452382c30706 0x17744ba897f149e 0x299c34587450e92) (w 0x28e13882e707a2 0x7d42198c951385 0x21c401848708da 0xfa42cc85ad1712)) (q (w 0x14642068be70a72 0x272434886970cfa 0x8ac12082c30e3e 0x14449385d70baa) (w 0x10ae137892d05ce 0x10ae21585e71715 0xf4c31e863b1ce1 0x25d44e487450f7e)))) (q (q (q (w 0x2edc4e846138e3e 0x18b430982c30456 0x163c2e2842b0c1e 0x28c1cf839b1092) (w 0x9c42148411052a 0x24b417382651256 0x24a4483854b04de 0x1441a888e1111e)) (q (w 0x28e04888f5124e 0x9962f385370d2d 0x23d449382f10145 0x9be1a183628147) (w 0x2fc4208c2dd0f59 0x21a42f889248853 0x10ae02888e10b36 0x10aa2a5c59b1d21))) (q (q (w 0x10a43a2896312fe 0x238449883a10146 0x2682215c05111ea 0x2fb434b458f8142) (w 0x184e05185f18bc2 0x16742a58e931229 0xb9c5f8874512c6 0x23d44708613125a)) (q (w 0x10ac45989310146 0x184e2b38b648857 0x258c4bf84ef0395 0x10a2277c05111c2) (w 0xe8402884ef0e8a 0x284560442991c2 0x245421488b304e2 0x28c2ce854b10d2)))))) (q (q (q (q (q (w 0x23d447089310742 0x3092214c42b1256 0x10441e8442b864e 0x18ee2138a7a8823) (w 0x14427787450821 0x28c434854b11ea 0x19f45f0441191c2 0x189c54a86930d2e)) (q (w 0x396c558805089df 0x212433f858d0d66 0xe641cf8a971b5e 0x23d402888e10822) (w 0x2702208c0a30852 0x196e35685850b62 0x196c33e88190e79 0x8ac33f8d728cb7))) (q (q (w 0xb1c1cc8a971b5e 0x196c49682e707a2 0x1be438e88f500a2 0x2840e589630e8a) (w 0x152c434859d122a 0x22cc21488e10146 0x2a542bb465b8822 0x24ac17386210c7a)) (q (w 0x183c277863b125a 0x1be453f8a470cb6 0x22cc05081cb0dea 0x21a449289150822) (w 0x23842cd859d0a96 0x104621480a311ea 0x774214c535104d 0x28c20888f510d2)))) (q (q (q (w 0x361410c85e289df 0x161c2c583e9008a 0x209c26184ef0b7a 0x7840ee88491006) (w 0x744051886903ae 0x392277c8f50822 0xd0c167836502ba 0x399c08f81c504de)) (q (w 0x3a7408889c2859f 0x5740b080a506ca 0xb3c07680e9007e 0xb3e2de852d0106) (w 0x33c06b87e50379 0xf0a2a5c16702da 0x5840e245e3823e 0x196e72b80e5055e))) (q (q (w 0x35cc49585d11685 0x19d4340860f0c22 0x1a5c35d84b9097e 0x14429a85bd1d36) (w 0x238449883a103a2 0x13bc496859d0b36 0x77441381e11006 0x23d420880a310d2)) (q (w 0x12fc090854a8973 0xb9c45982cf0b6e 0x74402884b905ba 0x75c42484ef125a) (w 0x77441381e11006 0x23d420880a310d2 0x3940358330859f 0x224449589c301da))))) (q (q (q (q (w 0x184408d81b50282 0x1aec0b6816b0bde 0x238449883a10d2e 0x36142d984ef125a) (w 0x162c2c383e9008a 0xb3c2d881e11006 0x75c42481dd104e 0x74447a80a310d2)) (q (w 0x5b225cc0510822 0xb7407684ef836a 0x162c1f480450972 0xb3c2d885b30b0e) (w 0x7744248803104e 0x23d443481d703c2 0xb3e20881d10146 0x10c06b830f0389))) (q (q (w 0x16dc25f812102da 0x12e629a85bc861f 0x21244018827061e 0x21a40eb81e103ba) (w 0x10440e880a311ea 0x75c434430f859e 0x163432ec8490a97 0x28c47a82cf061e)) (q (w 0x9b432640a38822 0xecc1db8c6a84db 0xc3e2af8ab6859f 0x99c160c22b0581) (w 0x5bc093839506d2 0xf440e581cd0732 0x10464b789f70dfa 0x8ec39c458d85ca)))) (q (q (q (w 0x1b661438bc08d17 0x1c9623a83eb0bb1 0x34008820d06d5 0x70a1b5cdcb0026) (w 0x1d4e1db8ddb0556 0x23223f2c0a510fd 0x1fd41cb49878b3e 0x126c1ef47f58726)) (q (w 0x114e229898493a3 0x1afe35f86e70309 0x1b9e0e689990591 0xe5c115812704ce) (w 0xe524c2c36306ca 0x27be15b8999855a 0x292c21e843b0b41 0x297614683950792))) (q (q (w 0xb9453dc0931369 0xd8c50581270456 0x38842e08a4306ca 0xe5c1c983b3076e) (w 0x2a164b281ca9417 0x2a5e63585ed11a9 0x1fe44668497130d 0x1bd43f08e50930f)) (q (w 0x2012550c9630f22 0x2a8e0498ce70b3e 0x16a42d684a11cd5 0x16ac228869c9563) (w 0x147c28d8e6b0eb6 0x16a4289897888a3 0x143c5b5497995c6 0x157c560c9790a12)))))))) (q (q (q (q (q (q (q (w 0x2b960b7818f13ce 0x2c7417985191551 0xedc57c8c6b11aa 0x311c1844aed8732) (w 0x235414184a31d16 0x1a5c58e85e118d6 0x8e42ec4b1f8abe 0x31ac43f85e907ee)) (q (w 0x57c0e182ab00c6 0xca45768395163e 0x7d43fc81d1063e 0xecc5764b1f8abe) (w 0x279c2af8b1f0726 0x7d43fc81d10b42 0x287c66c8474963f 0x1e6c3c88b338dfa))) (q (q (w 0x143c2858a2e967f 0x254517cb3f0b5a 0x14ec2cf89871192 0x2c7c4c3c6890ff2) (w 0x1a1442f88d715ca 0x2c7e0fa81d10d12 0x27e25a3cdd30761 0x2d143c74b1f963e)) (q (w 0x2dce1928b6f8d0a 0x2af45b74b8d9486 0x5046098b918426 0x62c5c6836506c6) (w 0x2bc53c4b8d9486 0x9743a98dca94f3 0x1a440ad815f06d2 0x1d4c0064b978d26)))) (q (q (q (w 0x18c0e14b998b82 0x157c3504bb1872a 0x1d1c55187e11783 0x2fc54483d11376) (w 0x17b41b4812705a6 0xe1c6e5825d04c2 0x8445d88399076e 0x2c2c09086971732)) (q (w 0xc5c5cb866f1be6 0x290c0fa81d1064a 0x974008820e978b 0xedc0ad81410d2e) (w 0xe4c1b283630766 0x290c5c68bc5072e 0x37845b74b8d963e 0x62c5edc78117a3))) (q (q (w 0xc946b24be19486 0x305e12e869697c7 0xecc1db815b1a16 0x2f8c1c9836506c6) (w 0x2e3658f8b8d17c2 0x290c0c58bd113d1 0x2f8e04989ba97c3 0xb4c5448127017e)) (q (w 0x97413085ed06d2 0xe641db83871b96 0x1a5c5cc89e91762 0x2e5c6f98b0b0242) (w 0x290c0e88325062e 0x2e5e43b81f51022 0xedc0ad8c17114d 0xe4c1b283630766))))) (q (q (q (q (w 0x2c7c5c68be1172e 0x2e362e18cde963f 0x314a5cbc6250c11 0x2f8618f8b998d12) (w 0xebc2878aa10391 0x1a244f3883f12f2 0x30961d78846982f 0xb9c46a8a9704d9)) (q (w 0x17b41364a9785ba 0x311e2388b989867 0xa5419d824d08a5 0x69c1e883cf0352) (w 0x1a5a19dc3990792 0x16a46ad8519144a 0x2fc173895688a7 0xf441578b710c56))) (q (q (w 0x31461c883990792 0xeb42e586c708a1 0x1bd43f08aa10d3a 0x16a428c86930cde) (w 0x1afa228c9630f22 0x305a04dc09b013e 0x20fc2b888cd02ee 0x93417689fe982f)) (q (w 0x1f8456583d118b2 0x356c3cd879312de 0x167c4648af911aa 0x15c443e88d1182e) (w 0xaa60bc83f075e 0x305a331c6630cca 0x51c0e88c538d12 0x2fa43494c85963e)))) (q (q (q (w 0xfa42f786969953 0x34b62b8883699e3 0x27b2698c5e111a9 0xabc08c4c85990a) (w 0x32144fc4d39856e 0x35263428854990b 0x352e1cc83af1bba 0xf4428c8b390e8d)) (q (w 0x25e449d4b3995e6 0xd9419286850a1e 0x352c55081c9024e 0x167c524819500da) (w 0x2f443de4d4b82de 0x2dcc1b24bd19486 0x290c55081c9024e 0x2f441d7857102de))) (q (q (w 0x290c6a585a10326 0x2d9417387e296e7 0x2be419280bf10e6 0x1a1403688751466) (w 0x167c6ac886b032a 0x1f8e41b83af02de 0x1f8c2d0819317b5 0x7440ff8b731a5a)) (q (w 0xc946a447e39486 0x2f461cc83af0726 0x1fd41b2815b1839 0x2be44aa4bdb864a) (w 0x84401f8dea9a97 0x290c3498df30a0e 0xd2c0ad86929a9b 0x353e3fa839306ca)))))) (q (q (q (q (q (w 0x5dc0e4850f12f1 0x2a84342893b10ea 0x167c5248bd11a92 0x2f463f18bdb03a2) (w 0x28ca6acc3af1a91 0x2cfa6b0c0a5050e 0x12546ad80bf0142 0x21d44908d4b1ac2)) (q (w 0x290c0e8868516de 0x352c2b88d489a97 0x2f6c5e88d5903fe 0x1a144ac47e38fc6) (w 0x27a26a5c32517a3 0xd941c8814100da 0x147c19d4d599486 0x29242d585a909ca))) (q (q (w 0x1bb43a2879118a2 0x1bd44b18ad70326 0xe2c0e4869313d2 0x3564093815b0282) (w 0x244c52181d106ca 0x5bc42b88a5129a 0x352c3f1887703fe 0x2f6c5e8433b8fc6)) (q (w 0x2c7c64287e30676 0x2c7e1418b968677 0x34325edc33b1389 0x9740c58d550ea6) (w 0x50434b8693110e 0xd941b1815b02ae 0xc9450841579486 0x2f6c0ff81570ea7)))) (q (q (q (w 0x379c55041578676 0x5bc44381c900da 0xd946a781270282 0x218c52181d10ea6) (w 0x240c0fa88430ae2 0xcec5ed815718a3 0xcee05882da82af 0x285a5edc2e517c5)) (q (w 0x134c4a24be382ae 0x1bd45118b6516fe 0x321661d894289a7 0x22626a5c3251425) (w 0x282c1b2818b0282 0x7444368d4b1486 0x7fc5f1815711f2 0x1a82505c157100e))) (q (q (w 0x19bc0c987e11492 0x72434988990dea 0x49c0ad814102de 0x7446a583651a9e) (w 0x21341d7886d1486 0x282c4a388f903ea 0x175a0abcbe302ae 0x2f8e61d8a0b8cc2)) (q (w 0x20326acc2dd04d9 0x34966928801092a 0x2ae26aacd550021 0x17845f14ab982ee) (w 0x1e5456881cc97c7 0xb94162871d0df2 0x2fc6ccc0931b27 0x36626d7c26704f6))))) (q (q (q (q (w 0x17a42ec4d9984ce 0x168411f83f71ba7 0xa1c344898710fe 0xca433c8d99017e) (w 0x156c5cc8daf063e 0xe540e889c519c2 0x55c0ff81b30356 0x1a2460b88c4938b)) (q (w 0x27140fa814703a2 0xe4a4e2c9ed13f2 0x311a6ccc1b30356 0x165c2a687f50a92) (w 0x27160ab89c51b32 0x2dba623c5031be5 0xda412e8dcb0502 0xc94349869102b6))) (q (q (w 0xe544e28c470646 0x6ce0ab81ab0366 0x7fc4e287e318a1 0x6cc4e2832517a2) (w 0x165c2a68d4e8367 0x27140ab81b31b32 0x1a246a588ce8367 0x19ac50947e38366)) (q (w 0x1fd41c98227154a 0x36642cb85490a9a 0x55e0ab81b30fc6 0xcb433a85010d25) (w 0xaac0e181070246 0x1a2446a41b3844e 0x1f8e344881c8b2f 0x1a4427e84170a71)))) (q (q (q (w 0x55c10049c58d26 0x1a24572885e954b 0x22f429c4ae5872a 0x1a5c34884ff0cc2) (w 0x2e6418f86790bd2 0x744572838d0366 0xc043284bd182ae 0x2aa2628c4b50bda)) (q (w 0x2354173855f0a42 0x1a244f989e7103a 0xecc1db867918a2 0x12126d7c59f0732) (w 0xa0410f80ab07ee 0x29c55a4dd58cf2 0x88c13182610522 0x14e430286971baa))) (q (q (w 0xf8c233846108b6 0x1a0c2c983290cc2 0x2b944e28503068e 0x2fc4fc8daf17a2) (w 0x167c552815703a2 0x2ad617a82d688c3 0x269c5854ae584f6 0x35ec11886970d22)) (q (w 0x8c6572867905f2 0x30b25e8c23f05b5 0xa240e185c501b2 0x27141108bd1071a) (w 0xc7c1a28347063a 0x8c206cc6d90462 0xecc1c3867914f2 0x11840568ae501b2))))))) (q (q (q (q (q (q (w 0x351a18ecaa502ae 0x27545eb44619bde 0x16042be86830cc2 0xe5411181b3138a) (w 0x2f9a0d9c5a1031e 0x1a5c3488b0b0cc2 0x19e42f4831d17a3 0x6ce0ab831d0366)) (q (w 0x6ca616cd8710bd 0x17a45e841b397c2 0x6cc1d983b70cf2 0x27140e141b3863a) (w 0x34125e8c345068e 0x34413d8bd10bd2 0x55c06c83950196 0x31ca065c5a1031e))) (q (q (w 0xedc1c3867905f2 0x842065c0cb0766 0x34636c80d90152 0xbe410e80a505ad) (w 0xedc1c3867905a2 0xd1c585832901a2 0x6cc06586970d22 0x32e5528157063a)) (q (w 0x34670e81311029 0x32e065815703f9 0x36618b8d610461 0x30ec34b84ff1be5) (w 0x50c65b41318bc2 0x36619180d90152 0xeb40d9c3750435 0x296c6338aa907a6)))) (q (q (q (w 0x1bf43f08c59039a 0x5f43cd879312de 0x157c4bc812f0b52 0x24442cf893b10ea) (w 0x8c6342894b1142 0x16b424a813112a9 0x732168c3250f22 0xca6097831d8142)) (q (w 0x2484168896310ea 0x28440e880bf0462 0x8c6192868512b2 0x20cc11880d90401) (w 0x32c19286851ad6 0x178405e40cb82ae 0x3660088e0e817b 0x6ac5fd8ac30659))) (q (q (w 0x2220d5c3bb030e 0x46c14881c30c42 0x1acc19682ad001e 0x4340b440899586) (w 0x280c33e832d147a 0x8c651c80430d26 0xb4628c8a031731 0x19cc5844aa582ae)) (q (w 0x28e4118867897a3 0x2b0c3cb8d328463 0x24042ad8ac28f2f 0x258c3c886850b52) (w 0x7d43fe8093186e 0x2ada5f0c1d10776 0x2f8442188a30ac2 0x74443188c511ee))))) (q (q (q (q (w 0x99c2ad8d929147 0xe5456187f91566 0x7441dd81f50356 0x5dc4bc4be1817e) (w 0x2f844bcc83f0ac2 0x1a245cc89e710be 0x167c0e88aa51146 0x228e50b8157017e)) (q (w 0x3643108be919e1 0x1ac4156867d0522 0xe445038bfb0d66 0x652552c3bb1b32) (w 0x18125f0c0130022 0xb9c46a4c67975a 0x233c4bc885e98e7 0x2a94168868913ce))) (q (q (w 0x55c2cf81d11146 0x18a42578b8a85a3 0xa0459080d8895f 0x62c5e183950b8a) (w 0xc5c1928a4316de 0x55c1dd82d11147 0xe44503820e92f3 0xeec4bc8aa590f6)) (q (w 0x25e61688a4302ae 0x188c5c5c06f0c11 0x193a5e1c59f0506 0x5dc5604cf18c52) (w 0x24ec6a3c5611a0b 0x744342894510aa 0xb4419289790b3e 0x25e616883251aca)))) (q (q (q (w 0x358650383b90021 0x28e434b825d041a 0xd941b1887b02b6 0x55c1688a4312f2) (w 0xee41da8e2085a3 0x361e1ab82c692f3 0x1e6c4b789f714a6 0x364e04982e51d16)) (q (w 0x2f8c6ccc25917ad 0x1a5c1a38b0b0cc2 0x24b42688a2d1876 0x2fc0e888cb1b26) (w 0x4c449644d19262 0x1344208879b1d16 0x24c17281d11262 0xd6452944d1817e))) (q (q (w 0x25d43668745039a 0xe5413382c50e3e 0xb940e888cb0356 0x24b20d5c3bb0126) (w 0x1acc3078533011e 0x10443e482651712 0x13441dd81ab062e 0x7d440182e50126)) (q (w 0x295a047c0bf03a2 0x7241ac8b031c9e 0x5dc49385611542 0x2ce20d5c849075e) (w 0x1346098892d05ce 0x24c41d781ab1196 0x158447a886903a2 0x167c49289271092)))))) (q (q (q (q (q (w 0x1e5c1dc889094af 0x280c70d852f0bd2 0x232c2cf8e4d063e 0x16a427385289673) (w 0x127c51187910a86 0x72439586f512c6 0xaec06e8169024e 0x214359845b1baa)) (q (w 0xee422384ab0c5a 0x19f44488a3d07d2 0x7440a38693163a 0x5dc2b08929120e) (w 0xc5c19188691092 0x216132859f124a 0x37609e86bd0dc1 0x10440e4809d0132))) (q (q (w 0x2b8c3cd84d70dfa 0xb9c04285190b52 0xd440bb8561028e 0x24944348849125e) (w 0x744483888f0b3e 0x8643ea4085864a 0x2ce418b8085125a 0x2fc04781ff14ae)) (q (w 0x23d4434859f124a 0xb02042c2d1124e 0xfdc37c85d90e3a 0x61c133820f0396) (w 0xe4c1c88a0702de 0x24b45168af90732 0x200c17280931b26 0x157c43481d103ea)))) (q (q (q (w 0x7440d5859f124a 0x167c49288f5124e 0x5bc6a7408f90d2 0x224455083b70392) (w 0x281c019825d0732 0x56c4e186930d2e 0xd941b1887b024e 0x157c04788cb1486)) (q (w 0x249405f81d11262 0xb4449388690b3e 0x216c63f408f810a 0xf343398a030cd6) (w 0xb06465859f1c9a 0x28e434b825d1ac1 0xd8c43d815b1386 0x23c1608a4306ca))) (q (q (w 0x202a042c2d1010a 0x32047c80d0c36 0x10ec30442d18b82 0x1b861dc8dc6879b) (w 0x2f0a1e6c28d0799 0x158455c485b8772 0x2fec044839294af 0x31b42c183bb031e)) (q (w 0x2b0a55cc1ff0113 0x26241e88bc38732 0x14dc31e87c912de 0x183c3488a030bba) (w 0x15341ca4be38ce6 0x353e1dc82ad1592 0x165c5f1c2e717c5 0x353c33c86910bda))))) (q (q (q (q (w 0x165e0e88673063e 0x2ff611382ad17f9 0xcb400782911945 0x2ff65fe8d350cfe) (w 0xcb422e81150ab1 0xed41c486ab0c62 0x8c2196cbfd0772 0x189c314823197d2)) (q (w 0x2fc0fa8597065a 0x1884118432d82ae 0x16840fa832d0c46 0x15fc118432d82ae) (w 0x2e646998b310772 0x168455c81f5065a 0x3722118c08502ae 0x19ac2aa8e0b01f6))) (q (q (w 0xcb637086731436 0x11761c88a070521 0x55c2d0832d1731 0xe4a196c231010a) (w 0x2cc22cbc6b30a9a 0x193220dc6730836 0x247c355c5ed0602 0x106c5cc4bfd9c22)) (q (w 0x55c2d08231065a 0xee45e34231810a 0x8c611889f2865b 0x16aa4ccc3b91331) (w 0x156c1338a099412 0x13aa5e3c6b3072a 0x2bf4153867d157e 0x13ae1dc8999072a)))) (q (q (q (w 0x1aaa55fc3b91b85 0x153455f4d61897a 0x14dc4c444eb89d6 0x371e5fd8a391b5f) (w 0x1be26eac49511a9 0x129c4cb4b5b96b6 0x2e826f3c2e7092a 0x2a042ac80710c02)) (q (w 0x63c3588ac30d66 0x2e8663685830776 0x2f8c636c6851241 0x372c22e4de983a2) (w 0x247c6b084eb0c36 0x2c5a6f4c0bf1bd2 0xb443cc4b1785ce 0x2fec37c8a47162e))) (q (q (w 0x5bc2a681930396 0x1f22168c0a11486 0x2841738b170822 0x15fc5408558962f) (w 0xa3403886311a6a 0x19e42e08b170f32 0xe541c98325062e 0xb463078a4305a2)) (q (w 0xab40c98ddd16dd 0x21d2318ca431332 0x18c4168887317c6 0x358433c42d18d0a) (w 0x18a422e8a81862e 0x7446f482d10c36 0x9741b54de9817e 0x1a4c348815b06d2))))))))) (q (q (q (q (q (q (q (q (w 0x37a41dc83b50d4e 0x5041408cb086d7 0x1142f781691b96 0x4945f483e90d2e) (w 0x15342bf8503072a 0x5a635986af0b2e 0x37a63548a431742 0x1d2452383c718d9)) (q (w 0x1aa45fe82e707a2 0x190458985ac878f 0x1d243a58a471392 0x2c4e173849507a2) (w 0x64c1c4887b0f31 0xc94342895497fb 0x21cc0508bfd130a 0x8341b14bfd9486))) (q (q (w 0x383e00680111bd7 0x2c4c5fe86ab1b96 0x37a41cc83b9078e 0x290c0e8836b0d52) (w 0x50471f436b817e 0x221c3a98a06878f 0x18c65218631078e 0x14642ee827511fd)) (q (w 0x343434986911ac2 0x18c41dc83b50d4e 0x1d4c4c246318c1e 0xee41e388870326) (w 0x23cc67f86311bd2 0x290c0e8836b10c6 0x37b4230436b817e 0x2fa45bd88990d2e)))) (q (q (q (w 0x18b4159854d0326 0x266431186290572 0x352c50346239486 0x18c652183c71132) (w 0x18c4113862302d1 0xb9c39341699486 0xe644bc8d611286 0x23e448c80a102d2)) (q (w 0x7fc0e8836b10da 0x16841188a431742 0x55e0428157017e 0x26120b4c4bd0c99) (w 0x141c09242318142 0x22d46ad4125820a 0xd640e4436b892a 0x18c655081ca8c47))) (q (q (w 0x1a9e408855f1009 0x2a82355c2e706d5 0x141c51e4753875e 0x34945458a089333) (w 0x357c43b4a09817e 0x25d41ae82c69abf 0xebc4ab4e398e8a 0x5dc49c4e3f90a6)) (q (w 0xecc5ca4e4190a6 0x19e406c8396972b 0x294c3ab82c69c8f 0xb944b789f70dfa) (w 0x14a61fe85288eaf 0x16ac2d6844b0ad2 0x1dc43cd847308ea 0x200c2b4c4970eae))))) (q (q (q (q (w 0x2454465893110d2 0x51c483892911ea 0x214673815703a2 0x39460ab8927017e) (w 0x28b2734c6790fe9 0x15c434b85dd0d56 0x14643778af29ce3 0x2124377c9311ce2)) (q (w 0x249c738c8f5122a 0x2140e88e5103ea 0x30d2728c0bf02ae 0x99c3cd83950dfa) (w 0x28266928a090b56 0x39440428ab90b41 0x125c3ab8c489573 0x12f43148e20986b))) (q (q (w 0x1bce3798744897b 0x371c6b084eb1121 0xd544fb8e369893 0x38cc3cd8133026e) (w 0x2d6a1aac4950b56 0x68c35981cb0c1e 0xdbc1e883550ab6 0x2846f384a706da)) (q (w 0x19021aac2e7092a 0x291c163847516ce 0x1d143a48975143e 0xb9c1aa839907a2) (w 0x284624892d092a 0x232c2d088691092 0x24a444788f5122a 0x12ec2ca4355920e)))) (q (q (q (w 0x18a417f867d0c9e 0xe5a253cabf15fa 0xd522cac0d917c2 0x129a57ec1f503a2) (w 0x361c4cb44a78772 0x2bf44934b5b85ce 0xbfc1d18abe95fb 0x1bcc1e943a38c52)) (q (w 0x15bc2b5875a8de7 0x394457e8ab896cf 0x2ae60ab8085017e 0x2bf60ab80851229) (w 0x2f143cd855b0b55 0x21a40c7858d0462 0x125c49881d10b42 0x200c0ff8097124e))) (q (q (w 0x2ae40ab808511ea 0x168257ecafd017e 0x2bf452181ff1742 0x1bba57ecab9010a) (w 0x7d442488f503a2 0x15345e346ef817e 0xb9c1cc860f0d66 0x24b424a8b13162e)) (q (w 0x21a405086ef1892 0x249c47a89150b42 0x55c05f808503a2 0xda2042cafd1572) (w 0x32920abc79b1956 0x4ec5ed46ef8dfa 0x201449e8ab98742 0x40257ec8e3119a)))))) (q (q (q (q (q (w 0x2a2c4ab8949121e 0x2ae4472410191d6 0x2ae64a388cf100e 0x230a5e2c1831581) (w 0x157c4fc4c498d12 0x2ae44fccc49178a 0x21405f81d115fa 0x167c4f34afd8b3e)) (q (w 0xb9471488d29957 0x1a245cc87f90c16 0x28c05f8cab1892 0x28c57e81d11b0f) (w 0x21405189ed010a 0x23ac1d78af895fb 0x20fa6f3c8ef1082 0x2f142b08e378d12))) (q (q (w 0x285c2cf8c4913ce 0x7d44f68e518146 0x21405181d115fa 0x2ae44c385a095fb) (w 0x261c50b4ab98146 0x28c0e885a11cef 0x2140518afd13da 0x217c60b88d893db)) (q (w 0x18e44a84c178d12 0x10844aa4e7f929e 0x191a740ce7f0c16 0x3a0e43980f581ea) (w 0x9c47404e8985ce 0xb7417383830d0a 0x258c4f0874507a2 0xe7c0ba81cb0dea)))) (q (q (q (w 0x232442f883f0142 0x51c60b8c490d12 0x285c0fa80bf03a2 0x2140518afd13da) (w 0x92422849ed93e6 0x392c0e689b50752 0x114604982e517b6 0x1144093815715a1)) (q (w 0x114604982e50abe 0x56c2978c0f1611 0x23bc3398a031c36 0x218434288ed08a2) (w 0x28c0e8859f11c6 0x2bf63fd88dd1102 0x14640ad815712ed 0x7341d482a082af))) (q (q (w 0x280c28788ef17b6 0x1a1459f88ed12ee 0x125c04b886102ae 0x1fec1728afd11be) (w 0x27b405180bf03a2 0x21447388dd1102 0x3a06682884095fb 0x238c695cd2b1a09)) (q (w 0x210405181d10b3e 0x11d46148af49d1b 0x1c7c28686cd0ede 0x147c05082c71c8a) (w 0x18ac475450d8a36 0x340c28682dd05ce 0x19f46b9822b04ba 0x1a5c3498a031472))))) (q (q (q (q (w 0x237444080bf0a32 0x123c5b3450d91ce 0x272461489770b52 0x9244ff4af58d9a) (w 0xf4c16383a70756 0x30a638f874b07a2 0x15c41d78b131bcd 0x23aa6f3c84111de)) (q (w 0x2bd461d8c2905ce 0x23b46f3850d0ce6 0x3a3446f80a10d0a 0x2bf40fa884110c2) (w 0x51c44088dd11ce 0x21405180bf03a2 0x2fa257ec9ed06a2 0x192a6f3c95317be))) (q (q (w 0x23c61d85e106a6 0x1a9c5e2408f901a 0x1a9e0498aa306a7 0x379a1a9c3531009) (w 0x25640808b5d0b86 0xa844a986850946 0x229449e89a11c52 0xe841cd8913129a)) (q (w 0x1a9c1a982e50e4e 0x203a080c59f017e 0x2a6c1cc8ac30d0a 0x1a1420c880e86a7) (w 0x2f142ad83531512 0x2fc0e880931546 0x1acc30d895486a7 0x38bc150855b0946)))) (q (q (q (w 0x24ec40789a1178a 0x26b445089111296 0x1c9c1cc839b0d0a 0xe14138808e8d4f) (w 0xd9437a830d13c2 0x20140ad81831342 0x2a244ae82e516ba 0x7fc08083530d4e)) (q (w 0x21405180bf03a2 0x23e2cf8afd13da 0x2a84186899f15b9 0x2424425893d003a) (w 0x28d45e289351126 0x185c56e43539492 0xf443a2896312fe 0x1a9e0ba8617873e))) (q (q (w 0xb9c65f8acf1271 0x1a9c2cf80bf05ba 0x3522353c59f1096 0x257654d83991586) (w 0x214c551c4b5159d 0x15844ae82dd05ce 0x1a9e3538bc50ab6 0x167c04781f506a6)) (q (w 0x21405180bf03a2 0x2892047cafd13da 0x7342ee850f116e 0x36540ab82a10d2e) (w 0x244c4a688a51022 0x74439383a10736 0x363408c415799ce 0x2a24132895d959e))))))) (q (q (q (q (q (q (w 0x2b720abc15705ba 0x258c4e4857115a2 0x1d143a58923108e 0x28d439383d10142) (w 0x247c2b88c1a997f 0x18c26c6c923108e 0x255c67a86318ae2 0x2a842294de790a6)) (q (w 0x2152229c9630f22 0x2c9c73f4aa18c72 0x28944ac827104ca 0x2a840ba85710706) (w 0x28d437a89e108a6 0x2cfe59f897688a7 0x7342878acf090e 0x28d43428de708a6))) (q (q (w 0xb9c6c680a105ba 0x55c0fa8453997e 0x2cfa0abc0bf03a2 0x125c15081cd0a1e) (w 0x203c45089111296 0xe641cd8ac31242 0x2cfe67387270d0a 0x1ac456483bd0cf1)) (q (w 0xd9470985ed0d1a 0x2a245ae815b0a6e 0x7fc2c18b3f05ba 0x55c05f85a103a2) (w 0x28c4f68afd011e 0x33cc30b4cbf810a 0x36bc5014617908e 0x1a141cc8a371586)))) (q (q (q (w 0x185e30b80a10e4e 0x247c34286391241 0x363617382dd0142 0x25544a785c31435) (w 0xe043428271061a 0x72c37a89e10706 0x33d64298cf5073e 0x39fa6f3c419146d)) (q (w 0x5d41c182710842 0x108637a89e11542 0x72c0ba841910a9 0x33d43428de70842) (w 0xb741738d8d017e 0x32fc0fa8aa18c2e 0x74404785a102ae 0x27b404280a3017e))) (q (q (w 0x1134438408f95fa 0x21d460d83f510e6 0x219443b8d5f0d0a 0x22da0abc59f10de) (w 0x280c70d85190bba 0xefc2574cbf9aca 0x1fc465f88730c8e 0x21d2257c1d103fe)) (q (w 0x318c28c86851406 0x3a2425781f5106e 0x7442cf886b02ae 0x1a141388e0882af) (w 0x21dc67383a114ce 0xb943f844af83a2 0x306c43944af895e 0x219c43b85711626))))) (q (q (q (q (w 0x12bc0fa8a35106e 0xefc6e144af83a2 0x32fc439864719eb 0x7fc3f88e890b06) (w 0x55c25781d10b42 0x2fc0518afd011e 0x2c4c7414647810a 0x7d441b8867073e)) (q (w 0x23c0ab84af0c8e 0x28c05f81d115fa 0x2b3c4a1408f810a 0x2a6c16e8cc505ce) (w 0x7444a381578742 0x2512257c59f1266 0x191e3428399135a 0x201c0ff82e51536))) (q (q (w 0x28e257ec93303a2 0x12f43138cbf97d2 0x331417389430c9e 0x21341cf8a9b05ba) (w 0x24cc2578afd03ea 0x28c05f81d10b3e 0x21404788e513da 0xf3c19989fe895f)) (q (w 0x258c4f087450702 0x21340ba81cb0dea 0xb94170880703ea 0x51c1d0872705be) (w 0x225c49f835103a2 0xb943238726897b 0x191e0e8880703fe 0xb9c4a186850841)))) (q (q (q (w 0x5d439381cb05ba 0x191c0fa884d073e 0x246405084bd128e 0x28c05f81d1095e) (w 0x21404788e513da 0xc0a047c08f10da 0x8dc6b9430384c2 0xd940ad8b5c8843)) (q (w 0x313423e85da895f 0x2844133822b0b86 0x268c47e82c5058e 0x397c37c871d0126) (w 0x12f60e8859f11ee 0x23f46108be916b9 0xc341c2826704e2 0x278425e8a8b095e))) (q (q (w 0x7443fe8e5f0dea 0x12be2cf88f70306 0x2f1225ec01d1205 0x7d442186478ac2) (w 0x7442cf88f7095e 0x1ff424b8a2e895f 0x12f257ec8f903a2 0xd8c0ad830d1406)) (q (w 0xb1c480822b06d2 0x23c444288fb0d0a 0x5d40e586f90e3a 0x18e447f44bd83a2) (w 0xb745088a2f092a 0x2bf40fa8843097a 0x74425788f319fe 0x23e44f680a3017e)))))) (q (q (q (q (q (w 0x218c042808f11b6 0x109c4054085811e 0xf4415f8382811f 0x1ada15fc74b0e76) (w 0x84a257c6f90e3a 0xc946f089ab140e 0x1ade46889fe897b 0x92414c833906ae)) (q (w 0xb1452983d1040a 0x258c38e8745058e 0x24c17281e50df2 0x249409d88cc840b) (w 0x26b455888d8910b 0x1c7c5cc850f1392 0xb941ca8267058a 0x60436288d102de))) (q (q (w 0x72c442813901ee 0x73409d88c710fa 0x24c0f28147040a 0x310457688d88303) (w 0x4ec0c083bb0766 0x51c10281cd110a 0x1bca0c0c09303ca 0x9da47dc1e506b2)) (q (w 0xe641dd89311b26 0x1d5c3cd87e911f6 0x221417281811196 0x24c0a38205039a) (w 0x60605f8ce303ca 0x290c25e86851275 0x7943934205924a 0x23ee04982e504ef)))) (q (q (q (w 0x290c4518a0716dd 0x16a45168b1093db 0x24b2529c55f1d16 0x1acc3078533199a) (w 0x294c4988b8917f6 0x12f410289ed04ca 0x1e6c3e488fb0732 0x79417280930b1a)) (q (w 0x12f44f642059486 0x42299c8031486 0x1a1400a880f1b8a 0x14cc1d983b7078e) (w 0x60452182051006 0x261a0c0c59f017e 0xe644f6420583ca 0x7944c288fb064a))) (q (q (w 0x81405f818f122a 0x168448a8ce71002 0x16a20c0c0bf0302 0x12845b387590a36) (w 0xa84363821b093a 0x1e6c1d383ab06de 0xa863ab8bdb1c96 0x212c4668885186e)) (q (w 0x79449a88931212 0x32921b7c09305ca 0x20fc299cc290d9a 0x1a240f288d110fa) (w 0x51c172809306de 0x33842cf8181017e 0x24c459c82c086df 0x258c3a283d1075e))))) (q (q (q (q (w 0x21241728093194a 0x167c1b78803124a 0xb060c081e5017e 0x30dc172813b0541) (w 0x339c40088471192 0x2454482888b1236 0x60405f82c103ca 0x1284129803c8543)) (q (w 0x1af406280c30daa 0x5c40cf81730272 0xe640e581cd0de6 0x30a447d86dd0d9a) (w 0x224c484884b007b 0xd440f28147126a 0x2fc04982e50b3e 0x21544a585328187))) (q (q (w 0xe6425e86851142 0xd440a380c311f6 0x2fc04982e50b3e 0x2122061ca4303ca) (w 0x24a444789250a66 0x167c1a881470186 0x79405f809305ca 0x280c63f8e588187)) (q (w 0x351c3f7419f8ce6 0x167c0618803100a 0x51c01e40c383ca 0x222c482891506a2) (w 0x79405f82e51236 0x30c6738801108e 0xf605f81810542 0x30e1c886e101b1)))) (q (q (q (w 0x12ac04186251cad 0x22f433a83e918ce 0x1ca20c0c5c30056 0x9241bc425385fe) (w 0x135428b42a18672 0x127c24d877707e2 0x157c2d485af0f22 0x280424d8c088583)) (q (w 0xb0428c851f0a36 0x184435c86c50ec2 0x60456088d302fa 0x231c43e88d10abe) (w 0x2fc04c809d011a 0xeec4d642c18c6e 0x2fc17382c111b2 0x2e643448cab03ca))) (q (q (w 0xecc18f845c8583 0x94c6e485c306df 0x1b5625a8c511c32 0x157c6208ac311b1) (w 0xb0446a47298ab6 0x2b0404681c70daa 0x32ac3448b990e52 0xa844dd42c183ca)) (q (w 0x12941738997136a 0x1d6438287330ee6 0x146c28485410892 0x1e442d485ab0a3e) (w 0x1bd44b18a230e8a 0x112634481e5039a 0x265c16382a107a1 0xa4461e42a185ce)))))))) (q (q (q (q (q (w 0x170c4f780a71932 0x314470c873d0daa 0x27dc15088d5096a 0x317c3cd873312de) (w 0xb04224813915a2 0x231c3948ac102de 0x1a245cc88d110fa 0x79405f81471956)) (q (w 0x11a45f442918176 0x2e540df81bb0d26 0x722150c11f0766 0x3c6465868701e2) (w 0xa9c107803f01c5 0x2041ca8c8f0502 0x20c07242c1876e 0x2c745f484ab0893))) (q (q (w 0xb0444844698086 0x3c449542c18542 0xe644d689310302 0x7244b1874507a2) (w 0xb9c2cf892503ca 0xb040b786d5125a 0x232c05f8e4d08d2 0x60449540f1811a)) (q (w 0x1b542cf8925084a 0x12c42f3841c8303 0x2b0c2c88b8917d2 0x27240c089310776) (w 0x1d1c3a589db0fc2 0x3c41ac89970e8a 0x61c4e1803f07ee 0x11a4160816f0316)))) (q (q (q (w 0x393434386d5125a 0x232c0f280bf011a 0x1be438e8b5a81e3 0xdba0c0c9630e8a) (w 0x1f5405e821905fe 0xe6438c42c1925a 0x7341ae83590de6 0x393416082e70302)) (q (w 0x2fc14888cb01e2 0x14bc3cb40f183ca 0x2aa41cc81819406 0x1ca4682429185ce) (w 0x1a245cc89e7107e 0xf4078859f03ca 0x21e414842c1810a 0x3a9c49288490ac2))) (q (q (w 0x6ac4988e4d0ce6 0x3c416089251196 0xf40f280bf010a 0x358470840f18b3e) (w 0x23220d5cdc70746 0xb0648a82918d12 0x84c4d540f181e2 0xe8e192836f9bc2)) (q (w 0x1096021825901c5 0xecc1db8dc900ee 0x2f2c25e89ab0746 0x3402252ca43064a) (w 0x27b41d983b708d2 0x129425eca430d0a 0x1b562cf808d094b 0x2045f484ab01c9))))) (q (q (w 0xfc0a083c702d6 0x22441408dda8e33 0xa8423487298316 0x1b5438c89c30316) (w 0x1c62234ca43011a 0x2dbc4e186d58156 0x290c2cf818b0746 0x2dbc05384bc8e33)) (q (w 0x7944c283251486 0x353458e8728897b 0x10443cd85a90a32 0x157c098892d05ce) (w 0xc5c25e89251262 0x2fc2348719130a 0x234c59f03ca 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,3874194599633979097127),(3,14794586003383372562438),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(13,3925385817382702699704222881551757502893400078),(14,20771215915279992755492794126762762269),(21,1099011915513610422),(25,134702725259445),(30,4543722793386585412681598673362975),(35,954875282531164297),(40,12483739734),(43,1292559484488859662),(46,8302025743848803926161),(55,8043694750228364476572),(58,76473598008652286156546193),(66,123156980572313),(68,626463855466928354413874716816),(69,1067447680156934282),(71,8633724794875492786192),(72,138553499009110),(77,14955417426364607916704153666395979791),(81,1523798),(90,113261375783055),(91,1099011912359174291),(94,8966203116539547664558),(95,1425454),(97,76473302694095779991535784),(101,76170591619338207299903575),(104,819738700904062999),(108,98967590625448),(110,1744450650320982378149293051691014),(120,4543722795805211855694349470277663),(122,16980516894),(124,15571108046),(125,16980533417),(128,23020959168290259490303106041786605637532735766559),(139,136125575894832257351907518491613175422997),(140,16175169712),(146,1103480875222524053),(152,1135039609799368883),(167,871610736541905742518072639502),(171,304927398247542269457049337856550695600159),(180,9335137996362390773913),(192,76473524217171294058414233),(203,119859250954395),(204,123709286916303),(207,9335146995865802432658),(213,626470505739635949129360875598),(217,1000285777286411091199117246489),(257,80273610948643),(258,66195403887315456086253599),(261,23757471843),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(268,1085466478122246230),(269,14905419600110310195234),(270,92918531571846),(271,95117554827398),(272,99515601338502),(276,26296350451642499535708185),(278,1324087979945549830),(280,463044889616714080114094374943),(282,842273747176317063),(289,1017922379652120710),(296,130872971751863002314694698),(297,72845455256526777952116878),(306,1646745),(310,1135039612819210412),(311,103916131229862),(314,34156139369260888915304480),(315,453115373227921807321883467790),(316,10994736881380184383498),(327,837765199746654346),(328,113261912186958),(329,70729023428980979902242951),(335,52174511276858908223245567086349860904),(336,6899897523071393939609),(351,1059696320886729280101571313679),(352,13825917006),(359,6973711533059362496566),(360,189339001260792228576158322802908958662777918183563296),(362,309514329630138465305336471574),(376,53332085841953),(385,1049436031634735248),(387,131953275027600),(388,106695673137442950270910544),(391,10588994101595125514272),(392,1384537),(393,9039990091185789468845),(394,11289920813158069854226),(396,100617462005907),(398,10551893420373096783894),(400,1017927327051800742),(404,86441406191725022686732313),(405,837769598330101906),(406,1139539910891774106),(407,1089973376486105234),(408,129206173704365),(413,932341341542989959),(416,63140865383266934065693321275441217602),(423,1139545407443238998),(425,343041848662206375617651537659767201988639),(426,2821349194846299140982326186980738967305314336),(429,1094503915893080198),(431,138554640236720),(437,34155991763780352463994912),(439,73450287164278607306702986),(455,846779546565165203),(465,8966099507358228168842),(482,138551150198940),(483,842273747176202375),(486,1062978718568767627),(495,35365286459720864111280180),(496,14794739153262386675778),(502,31737512876698645807292456),(504,1468216364308684806),(506,16309379102),(515,138545981997105),(516,100617059377302),(520,8782746403266620566089461848596494),(524,16980533489),(525,1139544312226996402),(528,1089973376687440041),(530,51083277811898764372328588),(532,123709621452824),(533,1094498968963309715),(534,12175328513094859710474),(535,12175328519691929477130),(544,111225787599529900205940815),(548,62871706505693199774892168),(550,20771479611373918284407259527203119136),(552,2040688342967747850269803680186507440072941585),(553,188587606162781469572367668923833193152174108077981727),(555,846779546028318867),(558,8633923006042299809964),(560,8597088058640507715724),(564,2810175679889085566162621458406409875644489759),(568,133604757168309),(594,36225661806971802385051344421596020823),(595,626470505924157433063327105169),(596,132505379938511),(598,34155991687194967395319822),(599,10589255339507685122062),(601,1085495068646301872),(604,1013430876397371545),(607,123709286916241),(611,65288709594695068021751942),(616,23020736156754220173045801085333536155260034482205),(617,3200461858567764026800769581029416059873239066),(618,2028466291749516060052333485178886),(620,282280555275775397087943393298),(625,8929174477518729814162),(629,1139543211574255789),(630,1080911193931391023),(631,66801121247810366739685512),(632,1139531664621674667),(646,189334068090584858446010664660783947363614443998273565),(660,247614909629780805311911182360),(662,123709622419609),(665,1115161133509163213404975143835556283095908366),(671,1950137255880548374),(677,47283362340893),(680,66800641758581733673107611),(692,93545240256114317298695885878675153545541881339977742),(698,123709890977992),(699,1769577),(701,1139544312226996437),(706,139103322218696),(710,8782746403266620561577615816794126),(711,86441553765684210439553055),(714,65893357062026658399453340),(715,9335115471218233794738),(716,12987016787981636993041),(727,2535581007247682056356713288040480),(730,11584825526706189361181),(736,100616656593031),(738,16242262243),(751,197919140020264),(753,76169300342745599445246101),(757,132505379938449),(760,16175161569),(773,139104530292918),(777,1032515441575152628214060523546),(779,189337082694186763085023631535948783654865819614314527),(780,2515288693821595332952751874785324),(785,10551794345579341144090),(789,1085484070241411217),(792,309514328486224144559866331150),(794,1135039063398908045),(796,1094507212414591121),(797,109411771653779054783848495),(801,1067481219825541326),(803,29319808824921777947009053),(809,1085495067303846033),(811,14497251532),(812,4612203982417885093917),(813,2676388908366093767978904646179397409430421644),(814,85767678861345),(817,1094503916228755635),(824,1675403390463148084),(828,98968060395688),(837,100617126535303),(851,23112303016538556773041122640307813102830152319007),(852,139104060137653),(853,279805884528888647386187292704),(859,450627403485290499862216065048),(860,14351864145614343323654),(861,7969556451925602828336),(862,14499438098204019736582),(863,1825580289944514897476308764278790),(864,14315123789751604543522),(865,14942159955973048975366),(866,15089733908562725388294),(867,15089887040847405711394),(868,14228750489),(869,3023169),(870,3514655),(871,3547451),(872,309519165923766794971811274812),(874,512563700298443410962161737863),(875,3285257),(876,846779546028187787),(877,3481873),(878,3514641),(879,942110),(880,1139541010403442861),(882,3547417),(883,14206428078128464511811598),(886,3416349),(887,15975290212992829071374),(888,981843547941068830),(889,3813556014708317592197497857761294),(893,133605159698599),(894,3547423),(895,14499591230488700059682),(896,14647165183078376472610),(897,14794739135668052885538),(898,14499591248083033849922),(899,219909976670262),(900,846779546028261515),(901,3186983),(903,155186539079191546771280519075977541050402),(904,3186987),(906,109420847483397865002721327),(907,11031603362225638146114),(909,32644945066125572801159182),(910,3481903),(912,810742502202212376),(913,3186995),(914,12323469967616364896270),(915,453105701636843405805099409422),(917,29319845686869884500394006),(922,1974361),(923,16980312277),(924,100617126535334),(926,16175169744),(929,80273610948675),(934,34155991687204313848217632),(935,14647165200672710262850),(936,47284301979663),(937,86745039680267816425226269),(938,3318087),(939,1072075721095061590671534202894),(940,14942313105852063088706),(941,15052993570294320398402),(943,80273610948709),(945,262473514573395310948597170186),(948,34156139261164601313984526),(950,3481935),(951,3514703),(954,12765628834750780817487),(955,3383639),(956,3449175),(959,1711436585126142012),(960,80273610948638),(961,13356005721448725102666),(962,2842911),(964,3514715),(967,1089951383434608754),(972,1080944184179867760),(974,116010759110803),(977,123154966519841),(981,3023211),(982,12282364079),(984,13577312602188029632529),(990,702641815480746012),(993,1139543212648267957),(994,9135466937891663127740337780236323776850680823825),(999,132506923172013),(1000,981896331680506002),(1001,128108339847346),(1002,932341889620639830),(1003,1288114707726852118),(1004,2028448957264014187361744988487686),(1005,10551947485558790660121),(1006,11806208973589243494429),(1008,3416445),(1009,100065759387672),(1010,55012581810496695578968118),(1013,10551893412126692425745),(1018,9298001285247925452954),(1019,16376406177),(1036,132506252378321),(1037,134155653800114),(1053,8633918497494601515146),(1054,1094478076094898330),(1069,9335110961021469434012),(1070,1080981022584717456),(1085,12282380423),(1087,819735405792378934),(1089,837749804301860922),(1091,80273610948672),(1092,1562766664964194318),(1094,927821796849270862),(1096,98967590600790),(1098,981864992377716826),(1100,1008886590141939808),(1101,2312358119223893354409706884513798),(1103,12282150951),(1105,56826413428428287220326487),(1107,1135006073687965820),(1109,124258706972807),(1114,1589832797848731696),(1115,34155991763778151360233489),(1116,127557241856135),(1117,8965964399367460831366),(1118,15168299209),(1120,1999017),(1149,55311935208486548678107153),(1197,13429788191944845393964),(1198,8892339563107655745680),(1199,12322934001327489499206),(1200,14832836817),(1201,3383583),(1202,2629919),(1203,1445673074652561430),(1204,1445681871819456550),(1205,1292568831210160160),(1206,10551947470165694996502),(1207,3547457),(1208,19647110820264355939139598),(1209,133606435258566),(1210,3383599),(1211,12986944725439260139551),(1212,9335061411529963667552),(1213,13023757126250176700438),(1214,10588867995857018429471),(1215,3383611),(1216,2892091),(1217,1080943081916342302),(1218,463044889616714062520901689358),(1220,139103053766856),(1221,116562259992721),(1222,71334740879533037279838348),(1223,1058448728514674830),(1224,27808651491857247890653210),(1225,100617059246215),(1226,309519165923712734181814820878),(1227,11806425149669892284448),(1228,134702188167317),(1229,8855139778499468304443),(1230,100617260572819),(1231,12282380311),(1232,10551947470165694996494),(1233,11142315338119512449038),(1234,134703866249397),(1235,1094477525801844870),(1236,282280554095039643588122443794),(1237,1094498968896159890),(1238,139104529907869),(1239,16616688732437931716369072554770653190),(1240,19647258443765338347929626),(1241,1139543212648366288),(1242,14508844000472858901004302),(1243,127558516924591),(1244,139104530088114),(1245,19647258394216945615552526),(1246,851266649557827642),(1247,3121505),(1248,134156593594569),(1249,80273610948694),(1250,134155452784792),(1251,16912924796),(1252,3514721),(1253,309514329630138468605683433504),(1254,13577366650333239771184),(1255,19647258394225192422604814),(1256,2373324208111935957114982991675444),(1257,29319698112943135964528654),(1258,15638102220),(1259,1445724207648047164),(1260,12765628834750780792858),(1261,3383643),(1262,2892123),(1263,117570471175457090184601610),(1264,3416379),(1265,2580767),(1266,3121499),(1267,14631223386),(1268,1134987379708313724),(1269,1982494),(1270,73146948904730526030700631),(1271,130304678666394),(1272,100065961238662),(1273,1491008),(1274,1490974),(1275,3547439),(1276,623978001565495480833531969567),(1277,100617260753046),(1278,3481963),(1279,247605237042488134778759692312),(1280,14315123807345938333762),(1281,16980533464),(1282,9335147007963584807125),(1283,103366643826827),(1284,326705303678548434163359920520536204238862),(1285,1103515514939269286),(1286,8929287105995609694383),(1287,16241057856),(1288,1982528),(1289,133055940132951),(1290,16242180192),(1291,123157516910679),(1292,15033876576),(1293,139104530219186),(1294,133606502391978),(1295,3383631),(1296,1508759207657734176),(1297,3416411),(1298,138554102481008),(1299,139104530268376),(1300,2744607),(1301,34155069304946488477171729),(1302,15637282902),(1303,29319661219454985995280398),(1304,127556637876399),(1305,100617059385486),(1306,1134992872366907451),(1307,8929061886975671803965),(1308,16980312245),(1309,121508115734677),(1310,116560246309013),(1311,66196252509633430609363084),(1312,8265123215508995563547),(1313,102816619372691),(1314,132505715417264),(1315,3481969),(1316,1135030266030686301),(1317,129206173802669),(1318,9298212923638247186507),(1319,3383659),(1320,11585037196439035699226),(1322,6494024117452704669832),(1323,29319808829410534100279318),(1324,8929287077952156991569),(1325,122406174417886809864421391),(1326,623992812456717635131886747787),(1327,2028404384168011861222355525255174),(1328,2170465435547780508135207559380998),(1329,54407565543407564495143048),(1330,977373487780929670),(1331,19647258394225192691040270),(1332,13578424996242584346664),(1333,1053944579265749130),(1334,1139543212648243404),(1335,129207784136843),(1336,129207784259693),(1337,8670987630975357599883),(1338,2974011),(1339,103915594293390),(1340,932341341543014539),(1341,14508844000472858901004305),(1342,100065759379479),(1343,3416427),(1344,626470504558940741223748673681),(1345,139102986403949),(1346,1445673074652561422),(1347,1044949474571321408),(1348,1080959577744744497),(1349,1080959577744613423),(1350,14020088508102268911676),(1351,13577366650333239574576),(1352,702630265642000443),(1353,1080963428250878096),(1354,15101272268),(1355,623976792566226645585706229807),(1356,121510196502728),(1357,453113559839192391425502478367),(1358,14496964777),(1359,1094477526070542490),(1360,1551049381430777963195504413543669572104862356797504356383),(1361,132505044123793),(1362,846779546565230738),(1363,119310837670022),(1364,29319845722916825407553568),(1365,1099011914909311159),(1366,133603213631638),(1367,133605831188693),(1369,6715398548333900587023),(1370,788225053955334286),(1371,1292586425544015904),(1372,41875225637063585922097037012082360351),(1373,10551929440923711389721),(1374,1094498968359362743),(1375,1139543211641364653),(1376,29319845736439717038383130),(1377,139104530170044),(1378,134156727967954),(1379,133605831123122),(1380,139104597278893),(1381,11806479192865420607517),(1382,1135039612953796816),(1383,16174940336),(1384,12986944727638752886807),(1385,13577312602189237706800),(1386,8892375597952793968813),(1387,134702725243050),(1388,1292586425275514912),(1389,12282150963),(1390,10551803340134145040406),(1391,515043509127709532471063355532),(1392,12765709902292852490266),(1393,29319845736440270149648410),(1394,842269349196734606),(1395,1139544861982916817),(1396,2535566147130843000300927109513230),(1397,29319698112917294823981078),(1399,132506319249577),(1400,8892375600151817486536),(1401,4612122915974116933661),(1402,39187627820238942663536384255086930921579285291022),(1403,1103515514603757734),(1404,72842392754699580916334624),(1405,9335137989768072790221),(1407,8966176068551625236614),(1408,1139544858761240749),(1409,37782510927659966457446429),(1410,23879015370781403396653070),(1411,9335147008512400982216),(1412,1099011914909565140),(1413,1135041812513890484),(1414,133605831123154),(1415,1135039612953690313),(1416,1900633),(1417,34155733428283682555551776),(1418,240187873930747283524966146070),(1419,31074416362236970239463779903455100959),(1420,10551929453568162258970),(1421,1292583126337929242),(1422,1769641),(1423,1058458625931436205),(1424,15168102569),(1425,133605830877365),(1426,37783212016548400826384464),(1427,1094503917638238408),(1428,127558517113032),(1429,119861331779735),(1430,1135040162575360180),(1431,16376537304),(1432,139104530301148),(1433,1072180898822108328753438646286),(1434,11584965138294637936671),(1435,62870046267194771252543623),(1437,133605831098485),(1438,133604757135541),(1439,23112448002689820116805378780746391586626865463327),(1440,3579082724901046706193),(1441,8707921672962785788108),(1442,12282175623),(1443,2515266397298923014271456770277404),(1444,9335151511563212128460),(1445,8296213655892576140887563882840074),(1446,123617277192009961460531234),(1447,4612172457219889520669),(1448,133606837780693),(1449,309519165813032273038830600224),(1450,16309223637),(1451,12282151047),(1452,104576695564619044209549341),(1454,1974488),(1455,13356465095208189386826),(1456,133606837854421),(1457,1441249191900184608),(1458,1032515441575152628765896966170),(1459,123314123386407213708361757),(1460,34156139337730741036646417),(1461,27808651527870649867649046),(1462,9298253519816232632522),(1463,8929048374529670332503),(1464,792729753094414482),(1465,23021148725985576103205144564788652317516365037599),(1466,31737992492042912719716392),(1467,1445724207648178236),(1468,13577366650333239771216),(1469,9335133493865228107976),(1470,132506319438024),(1471,12765709898993713274909),(1472,1139544860908757149),(1473,544757697290793403921059741836),(1474,8707921672962987213006),(1475,29319845722916825407553565),(1476,139103053611165),(1477,71335294308865850207453340),(1478,133606435037354),(1479,19109680905698706004960229466862338054),(1480,519991340534124161365844213847),(1481,14020088509751939129436),(1483,1058458625931321514),(1484,16241836119),(1485,132506990485680),(1486,133606502392010),(1487,12282306710),(1488,9335038902877675561106),(1489,1139544312226996424),(1490,1085496717980950733),(1491,62871706699349633019265160),(1492,31737992437986521172475938),(1493,14352192925980401221638),(1494,1058462474557808840),(1495,8670960626972128403595),(1496,66497856896835771717288075),(1497,8966167082795464859860),(1498,34155991763778153507848224),(1499,15168250022),(1500,76473524203656097062863002),(1501,29319845722916825340444701),(1502,8966180598542350631118),(1503,1139543212648243401),(1504,14020088509750865256508),(1505,139104530169917),(1506,29319845736439718850330655),(1507,344404971363421421651615620782007716675598),(1508,133606837854417),(1509,133603213631654),(1510,65289816489413132611166344),(1511,121510733349021),(1512,1139544311555899604),(1513,2150183021712667094620374800023562),(1514,37782916796570231252451357),(1515,1044959370579132584),(1516,1139544862318362829),(1517,19647258389713345988182033),(1518,1058466323184050376),(1519,1085496717980852429),(1520,8043591158639566749851),(1521,5132051340219900487256188691800096),(1522,12987070831177098764368),(1523,127558517203150),(1524,14564294809),(1525,16175005897),(1526,1085496718383653081),(1527,11806479192865622130720),(1528,11806479192865622065184),(1529,132506319528142),(1530,16980443317),(1531,10883876259756947619846),(1532,1139539913106481325),(1533,139102986395829),(1534,326707463694323996975720262708447611838496),(1535,14497259701),(1536,842273747780214938),(1537,134706416558269),(1538,1139539913106366621),(1539,16175005865),(1541,8670987639222433071242),(1542,1139531665762648237),(1543,128108339847318),(1544,309514329630174497402702397472),(1545,116009685147786),(1546,119310837670039),(1547,623976791680445172170960928792),(1548,133606435135689),(1549,72842392754699580916326432),(1550,16309223605),(1551,8966176069101918019757),(1552,1085496716705767594),(1553,1058470170803413131),(1554,7600761188634916823101),(1555,1135039612953764041),(1556,582580028837084297168154006596161378648078),(1557,10551785325185745502233),(1558,927841582420713487),(1559,1288112508703596558),(1560,8265136760399987286172),(1561,1135039609061081257),(1562,16118755626189814193650019795971743758),(1563,10551929453568162258958),(1564,927825092632322126),(1565,1999089),(1566,1094477525197996179),(1567,1562766114872803342),(1569,846779546028163211),(1570,1135039612953428137),(1571,9298262516566905512115),(1572,102266795909178),(1573,11806208973588706623517),(1574,133606435012778),(1575,14020088505352482938909),(1576,132505044066449),(1577,3691784822939371978960533480267800),(1578,309519165923712737481087778833),(1579,123615100291544634567647238),(1580,114859759342597481028821024),(1581,117269494144196338226946082),(1582,37781330205425513064038426),(1583,122407096840658888262115334),(1584,123709890822301),(1585,29319808829428677921341469),(1586,11806208973589042167833),(1587,8707921672962383143112),(1588,102816485294234),(1589,819754099772031030),(1590,133054732099662),(1591,842272647530389658),(1592,133605831155925),(1593,8855256846250518388783),(1594,1139513521471725722),(1595,792729752825897095),(1596,1058449279075868826),(1597,133606435135701),(1598,1085463729074946190),(1599,119861331779730),(1600,1139544860908757171),(1601,8633913992245169733770),(1602,134155451891808),(1603,127558516859049),(1604,1589821252104241226),(1605,29319845736440270149992480),(1606,8670987648019868237962),(1607,1094478076094660755),(1608,76472675500278829288685715),(1609,932341891634348177),(1610,8117414157133615882380),(1611,70427603630808318149271692),(1613,1085496717980573866),(1614,1094503916631605452),(1615,133605830910133),(1616,96768768688297),(1617,103366643761299),(1618,10551947455322220896270),(1619,702614870398582801),(1620,16376234137),(1621,13893025882),(1622,8265082710607321956496),(1623,1135011021960126620),(1624,98416425255046),(1625,8966135548799832473746),(1626,16616688737389691836617105506075492358),(1627,12282355862),(1628,6567734513308464062525),(1629,788210208669253766),(1630,1085495065357689003),(1631,139101912604825),(1632,11806208973588706598929),(1633,7969714102104837243027),(1634,67707557569739948162424879),(1635,119310502117542),(1636,76473561110659443088392348),(1637,16376463449),(1639,76171182131347188388020378),(1640,15167774855),(1641,1085486821436653744),(1642,133056612057254),(1643,16175087782),(1644,10551929462364255281166),(1645,119310904795302),(1646,132506990543049),(1647,129207784546474),(1650,134702456807590),(1651,113259361722383),(1652,13577312602188029493265),(1653,5111711970865893093520534056108172),(1654,15033565217),(1655,12322934001327489499150),(1656,1139543210835968173),(1657,927843788289327131),(1658,1139543211641249949),(1659,15033172023),(1660,12987070831177165439005),(1661,4543710395548413422640188078080032),(1662,702614872546091038),(1663,113253993013263),(1665,837768498281513018),(1666,29319845736439717038383133),(1667,846779546095444138),(1668,846779546095444141),(1669,98967590600734),(1670,98967590600768),(1671,824256600088977543),(1672,1135037413930442924),(1673,9298244509318241452204),(1674,102816283992218),(1675,7637699726526800527495),(1676,124258639724678),(1677,133606434980006),(1678,133606435258534),(1679,121510666330258),(1680,6862977020473640075402),(1681,1139539913509036205),(1682,1080977169931051089),(1683,1135026963334570077),(1684,1085495068646342832),(1685,37222156796430535717869018873306800157),(1686,702630267856855070),(1687,827014676003959742973000204302),(1688,128105319366710),(1689,139104530301116),(1690,9335151511563211866284),(1691,71032730812578761746538634),(1692,16174784685),(1693,1053911039865626654),(1694,623994626140594960057253593254),(1695,123709286932626),(1696,792729753027223687),(1697,13355929156955920621615),(1698,96768768532615),(1700,133051376656412),(1701,8264983618769524621399),(1702,623987068693997389240333377674),(1703,9335151509912937783469),(1704,130304678682797),(1705,8265100726655300206736),(1706,1103484724587069579),(1707,130303873360038),(1708,1135039612819177521),(1709,12987016787981905813536),(1710,70729023428980979902275750),(1712,1139543208218534033),(1713,8117274542246028476477),(1715,15168037033),(1716,8634085116382599127127),(1717,8929233021562488823895),(1718,8043735295270669844679),(1719,1769673),(1720,96768768655499),(1721,1089973376687440038),(1722,60150922525369571753476231),(1723,626464157735231702525732356240),(1724,15771516958),(1725,128104850071694),(1726,1115127105272613118710286232465629873531076614),(1727,810744701695393959),(1728,6936818041062713122950),(1729,900812294585450633),(1730,7969808679346547925128),(1731,5131962193121902775321054075420703),(1732,12987016787981637378080),(1733,7527086821577518686344),(1735,67707852726712808970059920),(1736,123159866613912),(1738,9298086833846011830353),(1739,7600761199081552486428),(1740,8560307163784455504039),(1741,37782916841612276182507549),(1742,981899631557959818),(1743,103916131229846),(1744,13356005721448725102634),(1745,1099011914909589722),(1746,8707921672960638042284),(1747,8966180598540001484974),(1748,1103480874954039442),(1749,15570804917),(1750,8265069165717538734161),(1751,1139532216458223769),(1752,133602945179814),(1753,12282380463),(1754,133602945179823),(1755,9298240006267967209642),(1756,54408119017795615619891334),(1757,15033327712),(1758,12765628834200420999194),(1759,981870491076845706),(1760,846779546229465235),(1762,133603213631657),(1764,124806650757288),(1765,842273747646120104),(1766,6641602578041531351174),(1767,1135041812513841332),(1768,8929151952371149840465),(1769,13288939686),(1770,8855256863844516618294),(1771,959382731724595378),(1772,1085463728873414798),(1773,6899906535768945041562),(1774,1094478076094898346),(1775,109413689245831),(1776,133603213631623),(1777,842273747176325270),(1778,153824247165813226898073070772647151149090),(1780,5132034003618704845987269177450641),(1781,824256598142697606),(1782,12282093703),(1783,1712329),(1784,1013429223304609926),(1785,9298262511619103187123),(1786,842270998598623371),(1787,824254950485901447),(1788,851276548451647627),(1789,100617260589203),(1790,9298240006267967250602),(1791,648580472037040158),(1792,102816619528342),(1793,1017926777765699718),(1794,8080516174183870578843),(1795,16308322334),(1796,7651278878),(1797,1139513522210095258),(1798,120409946644614),(1799,6752319076778701553810),(1800,927840490828922958),(1802,981870484633411611),(1803,86446239585456102966550542),(1804,1085491767225467048),(1805,16980533480),(1806,100065758928919),(1807,8633913996085943459883),(1808,1008905284121591904),(1809,85768014356507),(1810,102264782405655),(1811,1008885483583037465),(1813,54408008319304680359378960),(1814,1089970077414260850),(1816,1085495067438088337),(1817,279803768724178316658479456278),(1818,12322780866295170981919),(1819,100066027823132),(1820,11843057419692470886414),(1821,11806425149670160719904),(1822,11806208974138932191257),(1823,9298239962829606625341),(1824,8855419025868774957083),(1825,134705208270944),(1826,23878056036510077672480790),(1827,842272097908883610),(1828,41875225666782005104206695762565955729),(1829,19647110815760756311769105),(1830,1982519),(1831,958553),(1832,67707483688235346256199711),(1833,109412398870107956040917039),(1834,8302030247994227081244),(1835,594274089419844137426158207116),(1836,1099011913835569335),(1837,130304410247341),(1838,8744693534779314937998),(1840,47282154250255),(1841,122408351372412926619615298),(1842,747805852612901954708832616486),(1843,810745251450986582),(1844,76169226528747707581038746),(1845,123315045737123898500644930),(1846,100616455266439),(1847,70729023428980979902259366),(1848,76169927396894880297246752),(1849,91284746309640615218200616),(1850,846779546430816403),(1851,67707926392057821424517151),(1852,6899789433930282745942),(1853,50180385215554181418736295569766285346),(1854,1288112508703596570),(1856,3772914452891313473939676049178655),(1858,15772442679),(1859,7969817686545534189703),(1860,1139446443141357598),(1861,106390084321065885076029457),(1863,702630267856855126),(1866,70729798237268071574225031),(1869,16376406169),(1871,133606434791593),(1873,9298244509318241452203),(1875,16375480406),(1876,1085497267669303441),(1877,1085466478122491990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2083030 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x290c0c589ed1385 0x12c45c444bd8776 0x94c33c47199cae 0x27b2394c4b518a2) (w 0x1ca438c47338776 0x1dc05382810382 0xe5418b87331386 0x26b436a84bd0726)) (q (w 0x11a652184690776 0x7945b98ac11279 0x12f62cf816f1a4e 0x1fd401985d10d21) (w 0x1c661928bcb1356 0x1a1449d8d0510a9 0x79425e87190e53 0x3c42348d271486))) (q (q (w 0x12f62cf8085007a 0x72409384d106c9 0x24c40bb8753075e 0x349c25e89251092) (w 0x11a42cf81e5017e 0x12f6042803d01e2 0x2152268c59f0e51 0x1344342893b0ac2)) (q (w 0x2f82268c59f03ca 0x18845f48b1d1472 0x167c0ca885b079a 0x2745c743cd9486) (w 0x127c5118c290a86 0x72439586f50d9a 0xfa40b38447024e 0x51c349867d024a)))) (q (q (q (w 0xb9c2b0817703ca 0x104404e80dc824b 0x16a4571879b09ae 0x5dc1a881e514ae) (w 0x28e409240dd8ac2 0x51c17380dd0a32 0x129c6aa40dd86a2 0x2c8406e892d1d4e)) (q (w 0x6541e6804f0b8a 0x223c483884904ca 0x67c4948925125e 0xe5206ec59f1486) (w 0xf361dc81258502 0x146451c8b1d0021 0xf34700812714ae 0x212406e8b451386))) (q (q (w 0x12f40cf84d1124a 0x2fc0428a4308d2 0x167c078803d03ca 0x2ac1208d1681bb) (w 0x39e2234c03f0282 0x2040e044a78316 0x134613085d8897b 0x135e4f782830c0d)) (q (w 0x5ac0b185011479 0xfc0a0887b0e33 0x446e58e0a8e53 0x165633c85948e67) (w 0x376c04082a701c5 0xfc2e08ded078e 0x3640348424878f 0x2f2c1c98397076e))))) (q (q (q (q (w 0x109603b8c01064a 0x24541e3888d18da 0x22323a9ca43031e 0x31b23b0c1930322) (w 0x1dce48a87f5064a 0x30ec0ae830501c5 0x1a411286931bc6 0xc5c019839700c6)) (q (w 0x2f8c20d4797844e 0x6ac48f8c6d064a 0x22343b087970ee6 0x24543a987291486) (w 0x79401e80f10b42 0xf606e8085017e 0x37623a852912ed 0x200c46585691261))) (q (q (w 0x2840f289071252 0xe5415581ba81e3 0x81407841ab876e 0x492078c147017e) (w 0x3c42d04125876e 0x2822078c03d08de 0x7042ad8bcf1736 0x27bc1ca82ab054e)) (q (w 0x3c2294c18f076e 0xf423785a10112 0x2f3c6f780ec8113 0x2041ca81c1054e) (w 0x63c01f800d076e 0x46c344887e81e3 0x3c472381ab024a 0xeb435b4569831e)))) (q (q (q (w 0x99c3798a670672 0x1ade43e81e5072a 0x258c0e580590d7d 0x1d4e09a86bf8e8a) (w 0x1ade46c8a970d6d 0x26ec1e881390ea5 0x2a5c3a9c1e514ce 0x21f446386b70732)) (q (w 0x15a411182450d12 0x2841bd81470542 0x15a60c7819d0a76 0x6ac092811b043d) (w 0x63c150889101e2 0x1b341ac81cc81e3 0x79437982c50e3e 0x30cc49646b78142))) (q (q (w 0x1d8611182dd05ce 0x2fc1ca82670d6d 0xf4409986be8d6f 0x1adc1cc8a671376) (w 0x2841bd81e5002e 0x46c4e146b7817e 0x49c4ef8163009e 0x1c7c36086cd039a)) (q (w 0xdb453382c5075a 0x7941ca86f304ce 0xdb64478929120e 0xf4409981370d7d) (w 0xdb41cc8a671376 0x91402187610d6e 0x223c465893101e2 0xdec0f28569120e)))))) (q (q (q (q (q (w 0x67429d80bf0142 0x46c64840f1831e 0x11bc07885831742 0x11bc2d080850112) (w 0x2eac00a4089807a 0x3dc09c87ff0fe6 0x1b5c0e581cd0036 0x1cb439886dd0d9a)) (q (w 0x1e6c19c83790e3e 0x1bcc53382c50ee2 0xd4405081e50822 0x63c45182308037) (w 0x3562078c1e5017e 0x1fcc40687530bda 0x23ec5898dcb0ffe 0xdec0788399076e))) (q (q (w 0x8c40ce853b0142 0x3c60f280bf031e 0x25dc10d83fd1cc5 0xea412284750b56) (w 0xeb46e587710f36 0x14a424b858d11f6 0x24a444788031262 0x8c405080f1120e)) (q (w 0x2e840f280bf031e 0x38a078c46f1486 0xa9c6a680b902c2 0x372c04081ab024a) (w 0x380209bc3c71bb6 0x1c7c36681cd024e 0xdb605081e5058a 0x1e646a685ed1659)))) (q (q (q (w 0xdb416e82e714aa 0xc94521839504ce 0x10c11181e50462 0x9de050827686db) (w 0x2f3c67584e30ab1 0x38c076806b1bde 0x9dc16e821d00ee 0x290c5d08c010732)) (q (w 0x794118832508de 0x10c111818f078e 0x3c41e3813706da 0x79452182311742) (w 0x63c60080bf08de 0x11bc2d080850112 0x4c7154089807a 0x15ac06e40f1801a))) (q (q (w 0x30d43b8879b0ade 0x232c42484970eae 0x81448389291006 0x2fc05081e5028e) (w 0x22401e846f0b42 0x4de4dc8b9881bb 0x8160a381e518a5 0x236470d84951a61)) (q (w 0xdb63448b99145e 0xff61da83b91c8d 0x2840f2820506d9 0x816044803d017e) (w 0x37410283551ce1 0x2fc01e846f03ca 0xd1c33c40dd8112 0x1d7c1728c28840b))))) (q (q (q (q (w 0x80e3de80150406 0x21ec1b480290e31 0x1b3410143558282 0x7940b781930396) (w 0x10461d788fa8407 0x2a2200ac7bd002a 0x91400d82dd188a 0xc5c1408a5d1cd2)) (q (w 0xe5413381e50462 0x11bc2d083510406 0x27a2271c0bf0142 0x32b43274015802a) (w 0xad454480731736 0xe1c13b82b7055e 0x5427183990792 0x80c1188317016a))) (q (q (w 0x28423785a106a2 0x5a200ac1e5017e 0x2d616e8a890bda 0x2fc0a382450036) (w 0xf345b7401b9486 0x99c00d41699486 0xc940b48dcb072a 0x6e0f280bf0462)) (q (w 0x6c1cc80b504ed 0xc9400a81691b96 0x7940a382030462 0x11bc2d080bf0142) (w 0xd545218351007a 0x56042808901ba 0x290c2aa81931721 0x2d659686968037)))) (q (q (q (w 0x440218a5504c2 0x1a1452c41698502 0x2c4c15b82af145e 0x5a41ca83990792) (w 0xc5c1928a430422 0x16841aa801b0462 0x80e0f280a108de 0x37a416889ef1501)) (q (w 0x79405f823108de 0x2c4c6b08bfc85a3 0x80c168839907fa 0x2141aa80150036) (w 0x11bc2d080bf03ca 0x5606e8089007a 0xebc13b8b13080d 0x72a00dc1e51262))) (q (q (w 0x1b342d580c50342 0x1634614879b0dba 0x2840f282e5092e 0xe645e340c586a2) (w 0x2c5c1738b130c1e 0x200c6b0892d092a 0x6c1e68891018a 0x270c0c98231062e)) (q (w 0x7940a38a4306aa 0x212444789290142 0x31628c816a8037 0x22406e80150035) (w 0x21401e846f0b42 0x2c0cd4015817e 0x12d4129401b8012 0x4c008819a807b))))))) (q (q (q (q (q (q (w 0x7944fc8caa8113 0x156c56089e681bb 0x2fa425580e90cb6 0x68604080a303ca) (w 0x1f442558e5d08d9 0x48408d8a3b07d2 0x6840b58167008a 0x6c4f8816f0102)) (q (w 0xadc23641a1807a 0x2fa42d4855b192a 0x46c3c881670a32 0x11ec0e5819b12c6) (w 0x68404680a70902 0x27c40b781e50102 0x29c72b41a18036 0x6b45f4819b0956))) (q (q (w 0x10c0b1816b0236 0x27c40d0808918a2 0x3742d041a18036 0xa4206ec0150146) (w 0x5405180dd0b3e 0x80e6e48e1881bb 0x88401f84491b15 0x1144d2869284a7)) (q (w 0x87a168cd8b17d2 0x4842c9845b00e6 0xa9c15781bb0382 0x20407280e9007e) (w 0xf2609083e886ab 0x156c44a8bc51105 0x395c0e080a70156 0x6862cf81a0879b)))) (q (q (q (w 0xef416885910d61 0x361c0d084078cfe 0xb40a241a183ca 0x4da224c16b01ca) (w 0x46c27084e38656 0xefc04081bb0242 0x512294c59f044e 0x1142f7816b001a)) (q (w 0x1a5c349867d07d2 0x138409b456997d2 0x28c195856907ce 0x20c0de41378b3e) (w 0x14dc5f48b890ad7 0x46c009804302da 0x2fa439b4137826e 0x15be25884ab07d2))) (q (q (w 0x6842948407026d 0x4de0f280a31b0e 0xa420d0c3bf0979 0x28c04280dd026e) (w 0x11b45f440dd802a 0x3b401682b302d6 0x28ba09bc03f01ca 0x2840f28137090e)) (q (w 0x27c209bc081043e 0x2fa40b3816d004e 0x28ba0d6c083035a 0x3722294c6891baa) (w 0xcac341866d163a 0x17b61a581c48b1b 0x2fc05085290145 0x196e06e801503ca))))) (q (q (q (q (w 0x1ade5f48beb07d1 0x2e22c6c58d0d25 0x3b40728301001a 0x714090858d02c2) (w 0xb40b1458d8786 0x94c110803f0d7f 0x80a129c58d023e 0x12ec1688be9180e)) (q (w 0x15540d6865b04a6 0x6242a68557026e 0x11bc55c85a1031a 0x5405180dd03ca) (w 0x31ca09bc085017e 0x25bc37e83d1186e 0x3144bb41ad83ca 0x3b40718487005a))) (q (q (w 0x1ac4c640c5807e 0x80e07680e9008a 0x146403980cf02d5 0x37bc262897708b2) (w 0x51410f8203090e 0x4840d6879b018a 0xe6415b82af0552 0x31604081c1037a)) (q (w 0x2fa40228def0891 0x18aa067c581179e 0x6f406282af0242 0x2042d080cf0382) (w 0x2f3c2308696818b 0x6ec0de8be9055e 0x3c08d80b9147e 0x2042d080c50016)))) (q (q (q (w 0x33e0f28528818b 0x2fc23780a10189 0x7042f181bc818b 0x33e35b80ce835b) (w 0xb441e181bf0242 0x94e05081ad0106 0x94c2c0857d019d 0x2ae409b80c50142)) (q (w 0x168405f81e5010a 0x5405180dd08de 0x33e0f28e76818b 0x101c0c4855509c5) (w 0x372413080ec826f 0x286c20d864302c2 0x28fc5cc8e1b1406 0x101c19585690106))) (q (q (w 0x11bc2d085830342 0x20c5f4816c84a7 0x46c00981bd0086 0x68420382530893) (w 0x4dc23785a10b06 0x11bc2d080c5019e 0x54051808501ba 0x1fec22888e2818b)) (q (w 0x40444088dd11de 0x33e2cf81e5017e 0x48406ec04902d9 0x4065f486b707ca) (w 0x4de2368c950fa1 0x6865f48c070201 0x712129c1111339 0x1214157840f0792)))))) (q (q (q (q (q (w 0xb544ac43c981d2 0x49c34288ed1276 0xfa4090867502ce 0xb565f484870962) (w 0xf24228c5030b25 0x2fa434b869305aa 0x113449b43c98b3e 0x24d4484893d1272)) (q (w 0x11b42ad8ac111c6 0xf242558b971cba 0x167c0f280bf007a 0x12ac16a8ca8807b) (w 0xb562cf81e51cae 0x308456685ed1875 0x3144044811f05a2 0x33c01e82d5096a))) (q (q (w 0x1f44036806100ce 0x2140b782530336 0x167c06280150146 0x4040908e86807b) (w 0x6842e08be90d6e 0x193c181864a8203 0x94e02280ec8343 0x48415783e90962)) (q (w 0x114404081bd0382 0xb562cf8be90d26 0xadc1aa848108d9 0x167c0de81c10236) (w 0x87a181c4ab0102 0x167c1aa80a71bda 0x252c226895486ab 0x254447689591222)))) (q (q (q (w 0x18ac0f280bf0d0a 0xd941578a4b064e 0xd5408d813f1c92 0xf9c255830308b6) (w 0x6fa16ac59f05aa 0x9941f481210a06 0xb445f483c30d26 0xf3411083c28607)) (q (w 0xf0a1aace57014e 0x4fc72483650686 0x37b41aa43c98236 0x1cf42cf81e51cae) (w 0x20c0d684670792 0xb5418183e70956 0x2142cf803d019e 0xf606280150146))) (q (q (w 0xe8405f88fb1001 0x2232067c92311be 0xb560c68189168a 0x2344908da701d1) (w 0x1a1448e860f090e 0x113435d8b530e4e 0x79405f891f05ce 0x237c1d0891b120a)) (q (w 0x6f21aac6970bba 0xd521e4c57d0242 0x38a1e6cbe90d6e 0xb9c0b08727011a) (w 0xabc315891f06aa 0xf342c08a3f0382 0x2fc04082d50792 0x58646f83a103ca))))) (q (q (q (q (w 0x6340c485c10439 0xb4616883031c22 0x3416ac11f02c5 0x22340a085c1007e) (w 0x20c0d6818d0312 0x33c0b082d10b02 0x21401e85a11246 0xf606280150146)) (q (w 0x2fa4349867d0d91 0xefc2c88c0c819f 0x35ca168c0cf02c3 0xd5634b8a0304ba) (w 0x2241e6c0fb0841 0xef46bb40898b3e 0x341064421823e 0x280c1aa8d730022))) (q (q (w 0x114633c8e0e86ab 0xda4197825d1c35 0x1f40de815906ca 0xd5422885c1043a) (w 0x96c0b143558b22 0x46c09f801306d2 0x1084044846186aa 0x12c616880cf0b22)) (q (w 0x2241aac44906a9 0xb4420380cf0b22 0xb9459f40898962 0x2232224c1e51002) (w 0x17041aa818d0312 0x33c22484071c22 0x168446f858305a2 0x2fc042803d0112)))) (q (q (q (w 0xf606280150146 0x72c10f8141095d 0x7940b7818d0312 0x4046928a2e8113) (w 0x2fc050846f03ca 0x6245a2821e8203 0x4645444355831a 0xe6415b82af04ee)) (q (w 0x21c0e04449817e 0x112408083550b02 0xfc6f680e2810f 0x624044821f05ba) (w 0x253a044c081031a 0x1aac38e88eb1346 0x7040e6855b0df2 0x2e403581270c12))) (q (q (w 0xacc15382af1bda 0x3b4072816b05ba 0x1adc1f480451bde 0x7945f486970bba) (w 0x20405f80a108de 0x2d14101821e86ab 0xadc1578a2f090e 0x28fc2c0811b0382)) (q (w 0x79404483c906aa 0x21c04080bf0142 0x3401482d4810f 0x2260a085c106d2) (w 0x62416ac2111bd5 0x8742284355831a 0xe640df811f0236 0x11940d08a8b04ee)))))))) (q (q (q (q (q (q (q (w 0x16040d6807d08d6 0x2241aa80bf0202 0x16040d6407d810e 0xd5403e83030106) (w 0xda203ec0870112 0x101c210408784b6 0x33c044835508c2 0x1f4044c58305a2)) (q (w 0x31401e846f0b42 0xf600a80a3010a 0x1f605181e5182d 0x5401e81e51ca1) (w 0xa44050836c818b 0x51c03e8699018a 0x5405181e5017e 0x3a04471407d807a))) (q (q (w 0x7941a98d2703ca 0x1fec2088840818b 0x5d4318410191de 0x28d447d87ef1022) (w 0x79405f8ce70202 0x79422988de8203 0x18ac2978b5c8343 0x8742f0826c843b)) (q (w 0x9dc47582dd06a7 0x23bc42083af1626 0x68422980bf03ca 0x2fc062859f0202) (w 0x24c29940c583ca 0x1fec471884105ca 0x4060f2888111ce 0xe641cf81811a91)))) (q (q (q (w 0x201432387ee8343 0x51c08081a111f6 0x167c1a881e5017e 0x238c69588408203) (w 0x167c08086a703ca 0x16aa080c1e5017e 0xe9c4e487c50346 0xb9424b88fb1852)) (q (w 0x239c46f87fb1082 0xd440f2888111ba 0x18a408c41a199ce 0x1ab41a583c084ef) (w 0x33c2bf86270d66 0xb74544827784ee 0x2fc0a381a10c2e 0x9dc47541a183ca))) (q (q (w 0x2bd461482dd05ce 0x237c42080a10a1a 0x51c44088dd11ce 0x2fc0d0835103ca) (w 0x4042d081a11542 0x2fc01e807d018a 0x5600a80a303ca 0x10b201ec55f1789)) (q (w 0xd64722407d80b6 0x38e44b840c586ae 0x68606283d30203 0x2d141928a071131) (w 0x9de5218685128a 0x395a1abc0151431 0x22640c5812500ee 0xd5a1b6ca430daa))))) (q (q (q (q (w 0x54493839904ee 0x352c4cf8bda84ef 0x1292210c8070823 0x249c36a8899014e) (w 0x134c0e4442d9486 0x29246a58365024e 0x29044268933128e 0x11240cf8a128893)) (q (w 0x2fc0428421085a 0x545218277124e 0x8c20cfc5a106ae 0x249c0c782319a96) (w 0x108605f859f1232 0x1ca444c81930461 0x249c20888070842 0x2fc2cf89191486))) (q (q (w 0x540428357033e 0x10141ef419f84ee 0x1a7c31f85650ac6 0x1ca118c6a30c7a) (w 0xdb423c856f02d2 0x10941508e2118a2 0x29c0c5812500ee 0x1ce52186d51132)) (q (w 0x2fa451f81591c01 0x10941e486830d26 0xf1c44c812500ee 0x16845d0818f0542) (w 0x21341ab8a4300e6 0x2140cf81d70f46 0x390c7104073802a 0x167c0ab893282b3)))) (q (q (q (w 0x35cc11b8e2082af 0x33c2c886b11c86 0x33e4a382d1135a 0x1cc47280bf02ae) (w 0x1a7a0b4c357002a 0x1f243f48231067a 0x9c4387861104a2 0x67e17383a106a2)) (q (w 0x8c61b2813f1355 0xc9c44c843b1845 0x2c845918e210462 0x56213bc59f0b86) (w 0x314431c8c3b05fe 0x9dc4a0819f1286 0x2fc342894508d2 0x24cc493890b112e))) (q (q (w 0x5a43d180cf0b3e 0x5403988e506ae 0x56600a8cf6819f 0x251c2cf81811425) (w 0x75c0ac88cf02ae 0x249c05f80cf109a 0x33e00a807311ca 0xef471080fb1425)) (q (w 0x2fc0ab8947077e 0x5403988e5124e 0xf0a0abc357019e 0x18e461d82ff1c86) (w 0x225c4a3819f1286 0x5664a288e51216 0xefc1de80fb1c41 0x11a413b894102b2)))))) (q (q (q (q (q (w 0x55c3d18685128a 0x167c4998927017e 0xd5c067801500e6 0x19cc1738c8482af) (w 0x75c34289451536 0xd5c0ab884d078a 0x167c49980cf0732 0x1cc4728927017e)) (q (w 0x18e440340cf802a 0xb7417382e51286 0x2134044894682af 0x55c393839f0742) (w 0x285c0508685128a 0x239406785a11232 0x2fc00a892700e6 0xf245ee4159810a))) (q (q (w 0xc0a0b4c0811496 0x80a0c0c0810106 0x250444c8995090e 0x8740b4811b1286) (w 0xf240de82af056e 0xd540c081c1035a 0x9945a28157179e 0x1a140448945128e)) (q (w 0x5640eb87a3109a 0x168448c80a1142e 0x249c05f8085019e 0x5600a807311ca) (w 0xfa2039c5c31c05 0x4dc0e040cf82c2 0x55e2cf886a826f 0x2f9c5ae415990ce)))) (q (q (q (w 0x67e00a89f48303 0x368a0d6cc490145 0x80e35786b10bfe 0x1a14552832510e9) (w 0x218400a8a4310d2 0xe4a10ec015033e 0xecc6854277863e 0x184448f42a1876e)) (q (w 0x37246464303923a 0xd5e1d98890867b 0xcf606c80110679 0x22a1b6c12102d9) (w 0x193c07680eb00be 0xefc1de8d0280bf 0x2aa428c86ba8117 0x2be443982e70c22))) (q (q (w 0xa8441b8d2d03da 0xfd45e58871046e 0x21a443b868510ea 0x352442442a18732) (w 0xa8615080be878b 0x342c34280fb10e9 0xed41dc83c790d2 0x67c10e80150542)) (q (w 0x59a0cfc01510c2 0x6f210ec52f0242 0x3692150c3c3056a 0x1fc21e4c6070552) (w 0xb94744887306a6 0x5405f82dd05ce 0xf7e33b8c3a86a7 0x1a4429785d11611))))) (q (q (q (q (w 0xb441e344118d26 0x318c1b188370636 0x19cc4fa886b0822 0x2f8a168ca030a32) (w 0xb440448ba319fa 0xdec3398c3b10e6 0x16b2044c9f504ca 0x1cf424384bb19da)) (q (w 0x19bc5f4869f0c1e 0x178461d8b110d2e 0x11342d28a8e85a3 0x1fa41688873151a) (w 0xe84128879b0f92 0x21c4138808910ee 0x21bc4fa887507ea 0x28c342835310ca))) (q (q (w 0xdec0428015017e 0x17840c04089833e 0x21e043816a8303 0x5600a808910d9) (w 0x178430d8ae71365 0x67e00a89f28113 0x125c32782ff0ff9 0x2d745024251890e)) (q (w 0x199c584811518fe 0x1a42168c6731436 0xbfc68683538cee 0xf1e2f0863918a2) (w 0x210a210c6610d21 0x9c459a442583b2 0x33b42038842885b 0x23fc13a8d0d03b2)))) (q (q (q (w 0x2b242ee85e90c1e 0x386c5d184190a32 0x23e44c48a030ce6 0xb74722427590c6) (w 0x194c56a812719da 0x8ac11b8d0d06ca 0x19d433b866117d2 0x30ec0c086970bb2)) (q (w 0x23cc0cf88ad0bc2 0x236a203c01510c6 0x99c13883551bb6 0x27dc0ec82c91086) (w 0x8ac22087c9145e 0x2c8407c8d190bba 0x33fc43188f5168a 0x3e64798495115a))) (q (q (w 0x2f94220842307d9 0x27243df8cef08ea 0xb8c3d98a4f0ede 0xb8e24a89951ca6) (w 0x1a441cb82811aa9 0x221c11b85d10326 0x236c1928a431796 0x23fc07c85bf05c6)) (q (w 0x284413a8903080e 0x168470688f519fe 0x99445688f9010a 0x23f4479819f168a) (w 0x5a425e40f9802a 0x33b44218bcf06aa 0x343424a8a2f03b2 0x101c0398b2311fe))))))) (q (q (q (q (q (q (w 0x218c67f8a110b86 0x23d445688f90b42 0x541fc80f911e6 0x67c5a28265010a) (w 0x3e60ec8a5680e7 0x2cf468681611086 0x303c59585e9024e 0x386c168851917d2)) (q (w 0x5a647b8a111406 0x18442658b3b0d39 0x1e243ef88ff0a86 0x33b439d897f078e) (w 0x236c0c18bc5085a 0x23d4118830d064a 0x23dc47c855f10c6 0x5bc4c242758b3e))) (q (q (w 0x2f14560809311b6 0x30ec67687fd0cc2 0x23dc43188f9078e 0x29d472942d18b3e) (w 0xd8c46d830d085a 0x29c07242e39796 0x169c03f8ced090e 0x4fc4e488870b52)) (q (w 0xd9428c815d0fce 0x1a5c34e83e91a1a 0x19bc33a86770cc2 0xb8c11b84110ba2) (w 0x16fc16888ff0c22 0x240c2af8a1104ea 0x2d1413288f902d2 0x218c042819f11ea)))) (q (q (q (w 0x167c47b88fd115a 0x313203fc01500e6 0xc9c443843b050a 0x2c8459182311a1a) (w 0x167c03f8a110b86 0x67c00a8b4500e6 0x23fc3148250802b 0x279434e4073892a)) (q (w 0x21615380d880ff 0x26aa0aec6ef0f15 0x1fba0b4c6790026 0x165a0cfc1d903c6) (w 0x37fc43940c38186 0x9d633c89aa8463 0xb461a1834b0cd1 0xb8e4758271129d))) (q (q (w 0x202c40889951019 0x5745ac43c78ff6 0xfb6009845082bb 0x67e0cf8ca70fe1) (w 0x101e46f80a110c1 0x212448a85711c65 0x49c49684119262 0x76456e442390d2)) (q (w 0x11460ea884c8893 0xd8c43d813f0419 0x19ec69a445386ca 0x77c4104461844e) (w 0x7c440a447983ca 0xef468644a583ca 0x19cc59886b1056e 0x236c4de883c895f))))) (q (q (q (q (w 0x12c65608bc502de 0x12c42ad80fb095d 0x295c42186991422 0x11e447a812f0a42) (w 0x5447b88631042 0x12be2cf85a3057a 0x9d60098dc904e9 0x2b62258cdbf06c9)) (q (w 0x12f619484bb892a 0x1bf4262c32911e9 0x23d2271c79b09a7 0x14362d685038a42) (w 0x2a1a039c07309c6 0x23ca271c487092a 0x218c23c882100e6 0x168c15e8015095e))) (q (q (w 0x156c33f86b08a53 0x146451c45338b52 0x258c3c885330a9b 0x208447983bd098a) (w 0x54257886308f2 0x138a2abc5a3057a 0x23fc3fe83010bca 0x23cc2d68495092e)) (q (w 0x168c00a886308f2 0x3434269879b0622 0x208447985290aae 0x54257886308f2) (w 0x2082188c5a3057a 0xaf400a847900e6 0x5d452840738b46 0x23fc3e188db11fa)))) (q (q (q (w 0x12542ad8399076a 0x27842d685a90a66 0x13144b187910dea 0x208423c83111086) (w 0x23cc2d182bd002a 0x134e2a684af10c6 0xc04271826300bd 0x125424b88ff0ffa)) (q (w 0x134c686850d090e 0x1cc26289630f22 0x208423c831103fa 0x54257886311e6) (w 0x2e7202fc5a3057a 0x24c2039cc4d055a 0x33cc55d43119d1e 0x15c449144af904a))) (q (q (w 0x148449844d3908e 0x5240d344e3906a 0x14361378d728293 0x125447f83df1421) (w 0x13144b187910b5a 0x218c23c882111e6 0x13162d182bd002a 0x60c2af8ab71575)) (q (w 0x13142cf88f70122 0x11e446d88211206 0xaf400a805f10c6 0x5441085030b46) (w 0x2b3a262c5a3057a 0x94424385298566 0x33fc25e88ff145e 0x20842cf809111e6)))))) (q (q (q (q (q (w 0xaf400a886308f2 0x2aec47a40918b46 0x157c2d4879b0dfa 0x240c04888f70306) (w 0x218c23c88db1042 0x140c2d182bd002a 0x168c15e80151042 0x2442628d0c8123)) (q (w 0x1cc47e409180be 0x3002128c41f084e 0x15c447b8843031e 0x2adc19444bd8abe) (w 0x167c47a88f30a42 0x5443184791042 0x3002262c5a3057a 0x1e6c42186fd0fae))) (q (q (w 0x148409785a914ae 0x12f426288f711ea 0x218c23c88211206 0x168c15e801500be) (w 0x32c15581c0897b 0x63c47a8393072a 0x15c447b8843076e 0x240c2d1855b0abe)) (q (w 0xe4c0b78aba8197 0x210c19286fd076e 0x16a452b8a0f0f36 0x140e47b8521025e) (w 0x14ce0e5878513b1 0x32c262850311e9 0x218c23c84bd1a1a 0x168c15e80151042)))) (q (q (q (w 0x48a02fc09100be 0x2460dd81c10a0a 0x2c84065caf71181 0x17c25eca11046e) (w 0x131633c8a1a80bf 0x140e47781831279 0x14164908497101d 0x1536008800d1b99)) (q (w 0x2842038183122d 0x34d22abc1cd0392 0x5dc47145659602 0x128c54745699082) (w 0x8dc13085d68adf 0xb5621d82d48afb 0x16366ca85711b2d 0x164e41885211259))) (q (q (w 0x23822cbcd691255 0x21222d2c81f0a42 0x15c42e0c8130a42 0x5ac04380488bc7) (w 0x17b615c8634810f 0x34230bc2bd1515 0x62c09240d186a2 0x22e1dd808a824b)) (q (w 0x2ea2318c10d1b81 0x172c30c45c98b92 0x18d60f08bda8c33 0x7231cc1e11c95) (w 0x854534401d83b2 0x15462a883948c87 0x18aa1e6c2250799 0x7b4581462b85fe))))) (q (q (q (q (w 0x196e1f28d528ca7 0x14e2353c2ad01b1 0x2b72355c6970cfa 0x74c42946ad825e) (w 0xadc6db46b790e6 0x4c1068d188dab 0x1b5e6e4800d0022 0x50a36ec3230421)) (q (w 0x1ab442946ef821a 0x21b2379c83110e6 0x67e0cf880708a2 0x114649686f311d5) (w 0x248235bc6b71061 0xe942da46f3812a 0x1c34001822c8e1f 0xe10486ff1352))) (q (q (w 0xc2e385cb1a85 0xb2414e8335048e 0x9c44d1842d0706 0x1be44f08a7f0e3a) (w 0xb4a001c1830dea 0x12bc43342099aba 0x388c70a886a848f 0x284001858e8593)) (q (w 0x10b60f18598866b 0x12be23c84a510c5 0x163e1ca83b90e65 0xa062c782810e65) (w 0xe541c98323041d 0x171e4b483d08b1f 0x1c6608d81f502c5 0x20da212c42510c5)))) (q (q (q (w 0x109621281ed03ca 0x23ca393c3bb0b1d 0x1ca647e88f71b7a 0x58e0b38a6502c5) (w 0x1cc644381e50f01 0x70a399c04501c9 0x8040df47538a0e 0x1d7e621858e8eaf)) (q (w 0x320208ac1150f39 0x1dce1978761868e 0x19b23c0c39f0705 0xfa23cbc1110226) (w 0x2b6c1c0479989ea 0x774412479d8e76 0x1ef6181869e8f47 0x11b23e2c287072d))) (q (q (w 0x37bc264462f8c5e 0x3460688a7c8fcf 0x2352400ca470f61 0x202e46487f90f62) (w 0x17842eb82591889 0x3154461480d9c32 0x18446cd48798ff2 0x23dc47e88f31206)) (q (w 0x1fba441c8ff1086 0x75c3f74885812a 0x60c2a1488d83c2 0x228e04a8810912b) (w 0x1e164b687851129 0x238643581d71095 0x210c41081d310c5 0x25a60ee881291f7))))))))) (q (q (q (q (q (q (q (q (w 0x5e60bc83a51321 0x259a2d3c9dd0b4d 0x2cba096ce3d025a 0x1fc4ec49678cee) (w 0x27944ec407f8c22 0x34ec4394985951a 0x25a60eb8968930f 0x18ea3bac77510e1)) (q (w 0x109c3c1463b8c22 0x21340eb886c931b 0x1dd2212c42511f2 0xbf416c4775912a) (w 0x30c24c8c23d112b 0x1254439499587c6 0x60c61f499d90ce 0x388c1c047758eea))) (q (q (w 0x266e4cd88fe934b 0x20da4d9c7ad017d 0x23ec4b4881503ce 0x25a6612892291f7) (w 0x26f642b81d71205 0x253c4398e4115d1 0xc7c13d867893b3 0x22ee36c88ba93bb)) (q (w 0x27761ca89dd0725 0x20ea4efc23f18ed 0x61c107483b934e 0x27966ee883d00da) (w 0x27b63c389fd1319 0x374a4f8c1870425 0x83c1c849f98466 0x1b6445d89a7030e)))) (q (q (q (w 0x27c60c589f09177 0x21dc438898d10e5 0x2816092801093fb 0x282604a82f312e1) (w 0x185c24c80970959 0x1fc204bc8ff0ffa 0x217a0f4c83703d2 0x1fe2507c8cf03ca)) (q (w 0x284e42f88d51456 0x1312378c6f110e1 0x1b46ee44c59b92 0x22340f44a19907a) (w 0x10262048de283d3 0xd84108802d05b5 0xb46fb488d8646 0x28ae6fc87089437))) (q (q (w 0x217a517c2d7017d 0x5e2068ce1d01a2 0xdc6ef41798ace 0x2c2433b81689477) (w 0xc4012841c947b 0x294673088029483 0x1832529c0950399 0x172252bc28900de)) (q (w 0x190431f8a598546 0x299604981cc94bb 0x4061738101132d 0x402534c2e71201) (w 0x31605082e7018a 0x1bf41e881a30391 0x1d343e4835912de 0x40624a864106d6))))) (q (q (q (q (w 0xaea3a6c3af0d41 0x149c3ad4a7584f6 0x16745f945278a4a 0x17845ae8bed0b8a) (w 0x25964b28bee94fb 0xb744d94a819342 0xb7417489b2950f 0xf4471d8a8685d3)) (q (w 0x31c20084749367 0x291c36d876d14ba 0x18d437c833906ea 0x28409783291412) (w 0x2ccc3df4a0985ce 0x1a5c2ee87b10f92 0x374450488330a6a 0x29f44aa88a1101e))) (q (q (w 0x21d42ce89210142 0x8b400b81428f63 0x1c2c13383691946 0x28dc38e86c11cf6) (w 0x9241cc83a70756 0x26ec4b886f90456 0x215409783291c8a 0x1ec40fd81f91066)) (q (w 0x235c450894b03a2 0x167449080a11c9a 0x29f44aa82e710ea 0x13342174017925e) (w 0x18f428e85f30a2e 0x124424585df0eb6 0x41f7847508ee 0x1d9c3d4870b045a)))) (q (q (q (w 0xb1414c86c70d82 0x1de4523871d0eda 0x1bdc37c82490672 0xca472289bb12e2) (w 0xeae17380a1025e 0xa8c124833913fd 0x18f416383d107a6 0x258c523871d0e8a)) (q (w 0x16f21f7c2e70df2 0x12fc1f486830b12 0x49c0b38507069a 0x1a5c2ee83ef063a) (w 0x20cc13285351d36 0x2284488894b0756 0x28453e89551c9a 0x24bc43a859d1242))) (q (q (w 0x4943c7442f802e 0x8ac716813f1ae6 0x12fc2568bff043a 0x2d142de85dd090e) (w 0x14d458e8c610d2e 0x75c419885504ca 0x393446b842f03ba 0x21d42ce89210142)) (q (w 0x5c53e895505ce 0x203c0f087b0802f 0x5e43a892f002e 0x1a4a10ec3750d8d) (w 0x31744ac442f99ca 0x17fc49d86af0306 0x29ac13385db0b36 0x23b40048a1b006a)))))) (q (q (q (q (q (w 0xb7418b83470286 0x32dc3d683630a6a 0x21d418c826f085e 0x235c00b80bf047a) (w 0xd41fc43199c9a 0x2c744fc8531196e 0x1ac5068d188e17 0xacc5198a1b111a)) (q (w 0x1eb41b18d73054e 0x1c2c716823d196e 0x167472688d70632 0x38b218cc017017e) (w 0x2c743d6842f05ea 0x784419880f0a6a 0x2fc11e831903ba 0x21d472688d7002e))) (q (q (w 0x2a1466040179202 0x142426c431982ea 0x15dc32044d989ce 0x139e0e486f9148e) (w 0x2c7471684f10729 0x157c4ac8a390776 0x13c600b89450ab6 0x190419c825514b1)) (q (w 0x291c1e983d10c7e 0x16ac3cd879512de 0x23b442a890109e2 0x139c0b7818302ee) (w 0x128c17481e31142 0x393446b8b5d12aa 0x2dd2273c017128a 0x31c2d5845504ae)))) (q (q (q (w 0x1b6c3c8863f0c82 0x73437c8963148e 0x1bca063c4a303c6 0x139c49d80c70b3e) (w 0x24444a5880f05d2 0x2d744aa8017128a 0x17120f1ce4d11ae 0x5046588d190516)) (q (w 0x8f45198cb706c6 0x235c49080a1017e 0x19f406742579c9a 0x1a4c58e82651c5a) (w 0x157c42a89591472 0x33e00b89450ac2 0x28cc143842f1ae5 0x1a5c24280150ba6))) (q (q (w 0x29a44e6895889cf 0x1e1c45f867d148e 0x15044a88a3307d2 0x107c16a80710866) (w 0xb563c78e4d11ae 0x22fc5238a690c81 0xa142a08a330f0e 0x184430a89510ec6)) (q (w 0x19f47168959164a 0x121c25583e90d02 0x177433782d509ce 0x1a5c3498b1d04ca) (w 0x2d744aa80171296 0x1e3c067804f08de 0x24ec72688d708d2 0x143c0f185090b3e))))) (q (q (q (q (w 0x251428f8d6b0a36 0x33e28c8875002e 0x5c4a281e51201 0x23b45f8895885ab) (w 0xbe47168dcb1472 0x1eb41b182dd05ea 0x393446b8901047a 0xce424d8a5c88d3)) (q (w 0xfbc4cb824b000a 0x11a445f8a69136a 0x258c52387451366 0x22844a581cd0df2) (w 0x240416a8b5d12aa 0x393446b8017128a 0x2340678256800b 0x21d428c81e3000a))) (q (q (w 0x251428d85210a3e 0x33e00b8d6b0a1e 0x1efc2d584550c7d 0x330a0f1c49b0f22) (w 0x258c56e885503ea 0x26435c8a0103c6 0x24444a58005013a 0x290c47680ef1142)) (q (w 0x7945ae895514d2 0x4fc65b88bf1202 0x5c4a28e4d11ae 0x203c04980c6800b) (w 0x32dc45f8a69000a 0x2d744aa80cf027e 0x35ac290851b0a1e 0x235c488894b0a3e)))) (q (q (q (w 0x146400b89451c9a 0xe641ca400590ea 0x33e0508474818f 0x29d20f1c005125d) (w 0x235a12bc3b70102 0x256216ace4d0f5a 0x167c69a893b1822 0xd1c4978c3b000a)) (q (w 0xa2c476832f0a1a 0x28cc1b182a7050e 0xb7472688d7047a 0x240443a81e505aa) (w 0x2bc0078017128a 0x24ec2438b14865f 0x372c2cf848511da 0x176c15385c50c06))) (q (q (w 0x37b41fb8a1b13f2 0x1411e83631962 0x393446b832f125e 0x240443a81e505aa) (w 0xcbe0938017128a 0x156c5a986b512b1 0xd1c476836b092a 0x372c4aa85ff04de)) (q (w 0x17742f085c5001a 0x28c44fc85db054e 0xd8c65880351436 0xb7472688d7047a) (w 0x240443a81e505aa 0xcbc4908017128a 0x734282897c85ab 0xa2c519808d014a))))))) (q (q (q (q (q (q (w 0x1411e8d190b8a 0x79472688d7125e 0x5c4a2890110ea 0x49c19782d50012) (w 0xb5672688d7196e 0x72a197c0af1465 0x4a436243ef82ea 0x11a60c78dda88ab)) (q (w 0x24c02bc0570399 0x2400781428957 0x13c60f2887489cf 0x14364808017128a) (w 0x121c490897b0b59 0x5c4a286511c62 0x143409382d5117e 0x119c0e2457790ea))) (q (q (w 0x14e41f4815b08d6 0x234242892082b7 0x17f411589b51c8a 0x103458785d50bb2) (w 0x21542f5873d02b6 0xd2c340834d15e6 0x2fd461d8b5d12b2 0xb7417f83011c5a)) (q (w 0x5c4a285e10aee 0x49c16a88bf1202 0x21d449780050a1a 0x12ee25d831c82b7) (w 0xffc52d80ff0a2d 0x9541518a5d0436 0xffe19c8bb50c7e 0x296c1f884cf0a2d)))) (q (q (q (w 0x133e04e87550eb2 0x15de1ba80151065 0x133c3d386430436 0xce41ff849f0936) (w 0xf4c1e881c9039a 0x25bc37e8777148e 0x252c3cd87910f2a 0x29a448088a11222)) (q (w 0x143443a80050976 0x251416a88bf024e 0x3fc3ec43ff802e 0x5f449d40ff89d2) (w 0xfc43ae859f0d7a 0xfc649088a11222 0x5f4274c59f1275 0x17fe12482c28bfb))) (q (q (w 0x190c1d8821b06fa 0x296c39f87a51cd6 0x17f400386bd0d8a 0xf4c1e883390346) (w 0x1dec4b789f7148e 0x3fc1f885170efa 0x7240e6809d0132 0x240445089111296)) (q (w 0x49c25d892114d2 0x127c2d482d5117e 0x141ff85ad0936 0x5c4a2850d10ea) (w 0x24ec07c83b081ff 0x1a6c4ad859f04e2 0x954124863d0586 0x1e9c3dc86430436))))) (q (q (q (q (w 0x24444a584cf0e82 0x49c25d89211142 0x16b424d849f0b52 0x251443a800507fe) (w 0x291c37b8779002e 0xf4c19c86f90e3a 0x3fc4b1874507a2 0x143416a88bf14d2)) (q (w 0x9c41d841a39202 0x18f47318b6712b6 0x86c363873f0f6e 0xa6438187010b92) (w 0x68c4da80570492 0x1d141e983d10672 0x3fc37c8963148e 0x16b42d4849f0936))) (q (q (w 0x2284488894b07fe 0x49c4808017128a 0x29a443a80050a1a 0x56c4aa82d5117e) (w 0xfcc29c40ff925e 0x176427f81470a0a 0x2d7461d83790b5a 0x393449780050bc2)) (q (w 0x1e441158017128a 0x1bfc39781cd12c6 0x24c4da82490672 0xb9425582990c72) (w 0x3fc40786350a1a 0x22fc093890110ea 0x164a588a105aa 0x5c4a281e30b31)))) (q (q (q (w 0x24c0e689630f22 0xb5445f80ff101e 0x3fe43a850d024e 0x1607f800512a9) (w 0x16401082491969 0x72c16382c501ee 0xce437e89f7039a 0x1ae409a892e81ff)) (q (w 0x2284488894b0d82 0xa6444f82c282b7 0xb5445f8e4d11ae 0x5c2bb41a3800a) (w 0x24044b783d305aa 0x2bac2fe86b88533 0x68c14c815b0d82 0x27405080991242))) (q (q (w 0xf4c1e8833901fe 0x240445089111296 0x27dc4b782d5117e 0x5c4a285ad0f36) (w 0x203c16e8aa286fb 0x240416a88bf05ca 0x554200803a8763 0x4f41b983cf067e)) (q (w 0x1c3698c5b0dc6 0x3364011805b0d72 0x33c23981cb01ee 0xec449080a1063a) (w 0x287c1be82e505c2 0x1e444b786fd0dca 0x24444a585ad0f36 0x5c4a28e4d1142)))))) (q (q (q (q (q (w 0x8e16a88bf1202 0xb740118487159d 0x2d9c38a8b468077 0x5c4a286c70f42) (w 0x3fc3da83390d32 0x22fc48083d307a2 0x252c48888a105aa 0x38b465f8832819f)) (q (w 0x4f6480824506ea 0x33c1ce8e0111d9 0x235c1e983d1027a 0x28400289011c9a) (w 0x612067c2d5117e 0x1ba43ad8b670aba 0x8402c80070d8a 0xb1c16289a301ee))) (q (q (w 0x258c4ba831d0396 0x189c4a880cf0e8a 0x24444a5861b0c52 0x28400b89451142) (w 0x1e30782d5117e 0x3dc01080590d89 0xc740e582c7058a 0x86050896312ea)) (q (w 0xf4c1e885771699 0x256473580210e8a 0x2284488894b000e 0x123c16a88bf1202) (w 0x251401189210912 0x121c39e803b002e 0x3fc1e940078046 0x16a4554879b12de)))) (q (q (q (w 0x2484050803b000e 0x251445089111296 0xb5445f8901002e 0x72462f84e8800f) (w 0x26414c815b0436 0xce407f81a3013a 0x1bf41d88aa907a6 0x16a43cd896f13ee)) (q (w 0x251445089111296 0xb5445f8901002e 0x1acc4ac4021800e 0x17145908e2c8077) (w 0x178430d862917ea 0x157c27440598e7a 0x235c02c80cf92b2 0x121c00b89451c9a))) (q (q (w 0x21d401080070046 0x14a439e400783c6 0x12a427f8c3a8043 0x9c45f8895a8047) (w 0x256435586ae80b3 0x5c1bd8e650c22 0x183c16a88bf14d2 0x51c02c88ed113e)) (q (w 0x1c443dd872f06f2 0x1b1c37f83fb07ba 0xa8c73d8a5d0d82 0x18fc19c82550732) (w 0x27dc52383d307a2 0x17743cd879512de 0x22844a58bb50b5a 0x5c4a28e4d11ae))))) (q (q (q (q (w 0x255453480051202 0x3de16a88bf000e 0x157426685f31915 0x1b1c388875b1cca) (w 0x252c2bb82c30d82 0x5c4a288a11222 0x1c4aa8a691202 0x8ac1bd82d5117e)) (q (w 0x393446b800506d2 0x51e12a85c8827b 0x24bc49d813d0c7a 0x228419c81a30b3e) (w 0x127c16a88bf14d2 0x3dc24a89210936 0x1c4aa8017128a 0x21540c58280827b))) (q (q (w 0x24ec2af856112b2 0xe3c120859f0f1e 0x1400b894506d2 0xb0c1338e4d11ae) (w 0x29a4122824b02ab 0x16a407b84951242 0x25544cb874b1392 0x240416a88bf000e)) (q (w 0x13a20adc017128a 0x177c3d287050aba 0x24444a5815b030b 0x1254490849b093e) (w 0x27242d4839901ee 0x1c4aa89970e96 0x251448082d5117e 0x1a6c01d415b802e)))) (q (q (q (w 0xee2ad83990c1e 0x16a401d815b0c79 0x4f44cb874b1392 0xb5445f8a691202) (w 0x1c4aa8017128a 0x88c1158154827b 0x27242d48e0106d2 0x29a4002813d0f8e)) (q (w 0x125449082d5117e 0x255400b894501ee 0x393446b8399000e 0x95414a85c8827b) (w 0xec19c863d1c02 0x1d143df85a907a6 0x4f438f89751392 0x240472688d71142))) (q (q (w 0xb5445f8a69000a 0x5c4a280f7093e 0x18f201dc00712aa 0xf4c0a3813d9506) (w 0x240445089750e8a 0x22fc003895514d2 0x9142e4415585aa 0x19fc3078e2d0c7a)) (q (w 0x29a445086b10d66 0x4f20adc2d5117e 0x9c473d82c30496 0x252c0ad8c0512a2) (w 0x22fc5348e4d1142 0x55409ec8ed05aa 0x5c4a280f7093e 0x28dc1cc800712aa)))))))) (q (q (q (q (q (w 0xe844ac839b073a 0x156c480803b11da 0x56e2ff8e7a82ab 0xfa411b8cdb1639) (w 0x19fc33e86211c5a 0x254460286b10d66 0x27dc1e9815b04e2 0x156c0aa87c912de)) (q (w 0x393446b88a11296 0x248416a88bf14d2 0x5c4a280f7092a 0x28dc1cc800712aa) (w 0xe844ac839b073a 0x556480803b11da 0x1edc41983750e01 0x18f45c4805904ca))) (q (q (w 0xf4c0a3815b027a 0x1e544b789f7148e 0x25640aa85a90f36 0x28dc1d0839d0736) (w 0x252c1cc803b11da 0x29a44808e4d1142 0x126c24f82d5117e 0x255400b894501ee)) (q (w 0x10e449d403b800e 0x1a6430c86090aba 0x16630789511222 0x304449d84390c11) (w 0x2514307805912b2 0x25545348901002e 0x9c44a88267000e 0x38b202cc2d5117e)))) (q (q (q (w 0x256442a8bf5180a 0x167c49d8c1118c6 0x18f42ee85c9048a 0x2284138895100b2) (w 0xb5445f8a691202 0x3dc24a8921093e 0x1c4aa8017128a 0x7c44d413d8ab6)) (q (w 0x171c533805301fa 0x244409e838306fe 0x25145548e4d1142 0x1d144bf8a69002e) (w 0x240471d8749148e 0xb5445f800712aa 0x3f400f8bf6827b 0x171c5338e7300a6))) (q (q (w 0x18f200fc38306fe 0x85c00f8059030a 0x2284488894b027a 0x248424d849f1c9a) (w 0x251455480f7092a 0x25fc4ba8a69002e 0x38ec3a48a470e8a 0x22fc00389551202)) (q (w 0x9a400f405385aa 0x22844888053042a 0x25fc4ba8a691c9a 0x25544808e3b0e8a) (w 0x7e16a88bf000e 0x29a4002889f0b8d 0x22fc00389551202 0x1672688d705aa))))) (q (q (q (w 0x2aec42a816f18e9 0x20cc43a893b0fb6 0x5c00a859f125e 0x1413380cf05aa) (w 0x1d144b1801f11da 0x248401d8e3b1552 0x5c4a280f7092a 0x1c4aa8a691202)) (q (w 0x160f182d5117e 0x25bc1e980ff07a1 0x54407981c8800f 0x13c4002401f8252) (w 0xee00b89451202 0x14041a2815f0245 0xe4c03181c30382 0x14e0c5800f072a))) (w 0x2c1202cc2970d8d 0x12544e940cf8142 0x7ec29685bc81e7 0x1ef)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,5821333838919109726230351664373774),(2,16241279008),(3,71946493676246668789299004826024402958),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,15033811097),(11,16242188402),(13,119859250946183),(14,2535548817783202240660741470543901),(15,708186330525489717430808944659),(16,16174940333),(17,132505715482831),(21,1099011915513610422),(25,134702725259445),(29,1982578),(30,37782510941182860168790047),(35,954875282531164297),(40,12483739734),(41,8117544776917985763467),(43,14508844018487257410486286),(44,123616354638624696568184866),(46,8302025743848803926161),(47,100611824025647),(55,8043694750228364476572),(57,133606435012781),(58,76473598008652286156546193),(62,12175328513094859710491),(63,309520072839559989372977274906),(66,98967926169768),(67,534850550014494001255939178630),(68,139104597450987),(69,1139514620849135674),(71,8633724794875492786192),(72,465519862336850895076083253388),(75,72540862307588775084417062),(77,14955417426364607916704153666395979791),(81,1523798),(90,138554707345588),(91,1099011912359174291),(94,8966203116539547664558),(95,1425454),(97,76472638611309126447677608),(98,34155069282441135797829663),(99,102815746965565),(101,1094499516303089830),(103,23879015370789649801011226),(104,12215058455),(108,98967590625448),(110,534850549461091679044518412422),(120,810742502202146832),(121,34155733468823776454246414),(122,16980516894),(123,8302025739450220486801),(124,3579078226246335963158),(125,16980533417),(128,18777455051244962783115981449398050845),(138,14161469587),(139,136125575894832257351907518491613175422997),(140,16175169712),(146,102815948316811),(150,19647258425742143007178777),(152,1135039609799368883),(155,39216688545572550453213186462837874828),(163,3874140545991747928098),(164,5760432135305116150217077826986007),(167,871610736541905742518072639502),(171,13892272158),(172,6040436766),(173,50180385222982426264936842372453842978),(174,309517351944682983435171766286),(176,139101979648157),(177,50780788071051228687237254),(180,8966135553197476249768),(188,4612095886679368613917),(192,16175087822),(203,119859250954395),(204,123709286916303),(207,123155772473377),(208,195614173281016867888986054670),(213,6899861494274374975636),(214,12483739706),(217,1000285777286411091199117246489),(244,85771571175457),(257,76473561196237182259921067),(258,134702188298408),(260,8633913992795529773222),(261,23757471843),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(268,1085466478122246230),(269,14905419600110310195234),(270,1012665177679264893948108488729),(271,95117554827398),(272,99515601338502),(276,26296350451642499535708185),(278,1324087979945549830),(280,1080943078694838302),(282,842273747176317063),(289,1017922379652120710),(291,708163969013839111175342243872),(296,8965896792591458459712),(297,62871559003799853940744332),(299,71333523232276441975726225),(306,1646745),(310,1135039612819210412),(311,103916131229862),(314,1094494568299462824),(315,1094478076094881946),(316,10994736881380184383498),(320,9334894775043940892811),(327,837765199746654346),(328,113261912186958),(329,70729023428980979902242951),(335,52174511276858908223245567086349860904),(336,5111711970866114490478215791067284),(351,1059696320886729280101571313679),(352,13825917006),(356,119857236893723),(359,6973711533059362496566),(360,133605830926517),(369,8855491099955487432747),(372,100612897644561),(376,53332085841953),(385,8855491110951476633678),(387,131953275027600),(388,106695673137442950270910544),(391,10588994101595125514272),(392,1134992874514653270),(393,9039990091185789468845),(394,11289920813158069854226),(396,160950038533970314825782403086),(398,10551893420373096783894),(400,1017927327051800742),(404,86441406191725022686732313),(405,837769598330101906),(406,1139539910891774106),(407,932345739925078155),(408,129206173704365),(410,2312459641490674747247342876098591),(413,932341341542989959),(414,8670951612624034693288),(416,63140865383266934065693321275441217602),(423,1139545407443238998),(425,16309354677),(426,986388934245441670),(427,6973711527561804357718),(429,1094503915893080198),(431,138554640236720),(437,34155991763780352463994912),(438,7969952794534623781000),(439,73450287164278607306702986),(465,8966099507358228168842),(469,1260128231120705510829534254738980593509589017),(482,16241623068),(483,41875550224941885146564326238527291406),(484,8707921672960839467182),(486,139100704661673),(495,16309428405),(496,14794739153262386675778),(502,100617394946216),(503,10551803340134145040398),(506,16309379102),(510,1139514622124294298),(515,927843781712404495),(516,842273747377684630),(520,41874860429874650231075700283585847318),(524,16980533489),(525,1139544312226996402),(528,133606233890995),(529,5111761493604513703767934599815200),(530,15033663521),(532,123709621452824),(533,1094498968963309715),(534,12987016787981636984849),(535,118759538204838),(544,111225787599529900205940815),(548,10551974491763392094230),(550,20771479611373918284407259527203119136),(552,86447051377356669375610912),(553,100617260572810),(554,1012654900665982928595003195398),(555,846779546028318867),(558,8633923006042299809964),(560,9335147007963584495797),(564,8080516178031825715357),(568,133604757168309),(572,83569393541151),(594,83569393803297),(595,842259452384034902),(596,132505379938511),(598,34155991687194967395319822),(599,10201341985),(600,8043604672736178430090),(601,1085495068646301872),(604,1013430876397371545),(605,279803768576604364068803043350),(606,12282306624),(607,123709286916241),(610,1139544308468514984),(611,65288709594695068021751942),(616,108863530803366),(617,9298086840441269624910),(618,2028466291749516060052333485178886),(619,1058470169796780186),(620,34458075608697675058839570),(625,1134990677303369817),(627,10201784459),(629,1139543211574255789),(630,1080911193931391023),(631,66801121247810366739685512),(641,9298140900131283918875),(659,123314123386405014953541657),(662,123709622419609),(665,264946977058585738679398121486),(671,1950137255880548374),(677,47283362340893),(678,98967590600871),(680,8154375214670621786268),(683,708167596529302768272017711126),(690,9335151511563211866289),(692,8043618171433854951451),(693,66498483964537087903039633),(695,111225787599529899735777297),(698,123709890977992),(701,1139544312226996437),(702,124257096310953),(706,139103322218696),(710,76169927396920719559073873),(711,6936818045460759527558),(713,1080947480969617497),(714,8043622688235273388188),(715,1053965468308422745),(722,837753100084912186),(723,1562802403186245712),(727,2535581007247682056356713288040480),(730,11584825526706189361181),(736,702645111263797276),(738,16242262243),(739,19647258394225192691089440),(740,3874140543242431954978),(753,5756068766866727477337),(757,132505379938449),(758,138554573168781),(760,16175161569),(773,139104530292918),(777,1032515441575152628214060523546),(779,131951059410991),(785,10551794345579341144090),(789,132505379643537),(791,5111761502069355881076333819035788),(792,103366643605651),(794,2398346971400487747601),(796,2398328957001978265617),(797,896306371543924372040243961903),(803,29319808824921777947009053),(809,4612122915974116999197),(811,14497251532),(812,4612203982417885093917),(813,1008923428546789520),(814,85767678861345),(817,1094503916228755635),(824,1675403390463148084),(828,98968060395688),(837,100617126535303),(851,130304208887976),(852,139104060137653),(854,86441406101644783734988825),(859,1080949682677350433),(860,14351864145614343323654),(861,7969556451925602828336),(863,5903647235703502340231),(864,14315123789751604543522),(865,14942159955973048975366),(867,15089887040847405711394),(868,14228750489),(869,3023169),(870,3514655),(871,3547451),(872,309519165923766794971811274812),(874,76171182140359338062487722),(875,113261778665640),(876,846779546028187787),(878,842273747645841542),(879,942110),(880,1139541010403442861),(882,3547417),(883,14206428078128464511811598),(886,3416349),(887,98416492470406),(888,1053962164874338334),(893,133605159698599),(894,3547423),(895,14499591230488700059682),(896,14647165183078376472610),(897,14794739135668052885538),(899,219909976670262),(900,846779546028261515),(901,1013423178138378409),(903,11585118260681968443421),(907,11031603362225638146114),(908,5792966772361025167496),(909,32644945066125572801159182),(912,810742502202212376),(913,3186995),(914,12323469967616364896270),(915,76471457997153916479946886),(916,104580717454789893650120730),(917,29319845686869884500394006),(920,657601420891791393),(921,62871558931738411075223692),(922,1974361),(923,16980312277),(924,100617126535334),(926,16175169744),(929,80273610948675),(934,14020088509750529499165),(935,14647165200672710262850),(936,47284301979663),(937,74054823978158554413744268),(939,554663635456612089288302166160),(940,14942313105852063088706),(941,15052993570294320398402),(943,6936818045462168944774),(944,139102986346675),(948,34156139261164601313984526),(950,3481935),(951,3514703),(953,9335142493365619548306),(954,4746311655727807407251948566659086),(955,3383639),(956,3449175),(959,1711436585126142012),(960,11584848044703789326362),(961,13356005721448725102666),(962,27808651527885493341773846),(964,3514715),(971,133605830647955),(972,119311173255368),(974,15791237168294584082458),(977,7600743148397011410975),(981,3023211),(982,12282364079),(990,940906974040069923420387262524),(993,1139543212648267957),(994,842270998598467723),(999,132506923172013),(1000,981896331680506002),(1001,128108339847346),(1002,932341889620639830),(1003,1288114707726852118),(1006,11806208973589243494429),(1008,3416445),(1009,100065759387672),(1010,55012581810496695578968118),(1011,1080978823360118928),(1013,10551893412126692425745),(1018,9298001285247925452954),(1019,16376406177),(1024,15680241426590918516753),(1029,911196412064095052748571549750),(1030,9298244509317838848174),(1036,132506252378321),(1037,134155653800114),(1053,73450877460084016599351430),(1054,1094478076094898330),(1069,9335110961021469434012),(1070,1080981022584717456),(1084,30908242657111673064529238687224348704),(1085,12282380423),(1087,819735405792378934),(1089,623994323983066660774645071931),(1090,5756032712776511356943),(1091,80273610948672),(1092,1562766664964194318),(1094,56524034381555443589898378),(1096,98967590600790),(1098,1085463728604979342),(1100,1008886590141939808),(1105,9297807599670978142223),(1107,1135006073687965820),(1109,124258706972807),(1114,1589832797848731696),(1115,34155991763778151360233489),(1116,127557241856135),(1117,8965964399368870273158),(1118,15168299209),(1120,1999017),(1136,981870486714064929),(1149,10470228001),(1198,8892339563107655745680),(1199,12322934001327489499206),(1200,14832836817),(1201,3383583),(1202,10588994084000791724064),(1203,133606837780661),(1204,9298086840439994327101),(1205,1292568831210160160),(1206,10551947470165694996502),(1207,3547457),(1208,19647110820264355939139598),(1209,133606435258566),(1210,3383599),(1211,12986944725439260139551),(1212,9335061411529963667552),(1215,3383611),(1216,2892091),(1217,1080943081916342302),(1218,309519165923766794971609792538),(1219,1080992561818869790),(1220,139103053766856),(1221,116562259992721),(1222,109412398870107956041179215),(1223,1058448728514674830),(1224,1085468127255470222),(1225,100617059246215),(1226,1008927827197239452),(1227,11806425149669892284448),(1228,134702188167317),(1229,1080949679992578107),(1230,1080977166776803358),(1231,12282380311),(1232,10551947470165694996494),(1234,11585257889863274291250),(1235,1094477525801844870),(1236,282280554095039643588122443794),(1237,1094498968896159890),(1238,139104529907869),(1239,16616688732437931716369072554770653190),(1240,19647258443765338347929626),(1241,11806740428032691372064),(1242,14508844000472858901004302),(1243,127558516924591),(1244,139104530088114),(1245,19647258394216945615552526),(1246,1134992876326101023),(1247,3121505),(1248,134156593594569),(1249,80273610948694),(1250,134155452784792),(1251,16912924796),(1252,3514721),(1253,309514329630138468605683433504),(1254,13577366650333239771184),(1255,19647258394225192422604814),(1256,2373324208111935957114982991675444),(1257,29319698112943135964528654),(1258,15638102220),(1259,1445724207648047164),(1260,326709956584929202385507594057951587049486),(1261,3383643),(1262,8965964399368870363290),(1263,96768768483463),(1264,3416379),(1265,2580767),(1266,8965964399369407144070),(1267,14631223386),(1268,1134987379708313724),(1269,1982494),(1270,104878927046553096636031055),(1271,130304678666394),(1272,1022419930287661190),(1273,1491008),(1274,1490974),(1275,3547439),(1276,13288988841),(1277,100617260753046),(1278,896344759624742092240539213854),(1281,16980533464),(1282,842272097640358027),(1283,103366643826827),(1285,1103515514939269286),(1287,1008906376451637281),(1288,1982528),(1289,594266230294793113664473006106),(1290,16242180192),(1291,123157516910679),(1292,1094478076094898315),(1293,824254950485975175),(1294,133606502391978),(1295,3383631),(1296,1508759207657734176),(1297,3416411),(1298,138554102481008),(1299,139104530268376),(1300,2744607),(1301,842269349196906635),(1302,15637282902),(1303,96768432914478),(1304,127556637876399),(1305,100617059385486),(1306,1134992872366907451),(1307,8929061886975671803965),(1308,16980312245),(1309,13356163207),(1310,8966135553199623733416),(1311,66196252509633430609363084),(1312,8560262142083443318919),(1314,132505715417264),(1315,3481969),(1316,1135030266030686301),(1317,129206173802669),(1318,9298212923638247186507),(1319,3383659),(1320,79170608947215),(1321,10551893412126692392977),(1322,6494024117452704669832),(1323,71032730812568866141888668),(1325,122406174417886809864421391),(1327,2028404384168011861222355525255174),(1328,2170465435547780508135207559380998),(1329,54407565543407564495143048),(1330,10551749296938616537105),(1334,1139543212648243404),(1335,129207784136843),(1336,129207784259693),(1337,8670987630975357599883),(1339,103915594293390),(1340,932341341543014539),(1341,14508844000472858901004305),(1343,3416427),(1344,309512515282083774287235506190),(1347,12281323566),(1348,1080959577744744497),(1350,14020088508102268911676),(1351,13577366650333239574576),(1352,702630265642000443),(1353,1080963428250878096),(1354,15101272268),(1356,121510196502728),(1357,453113559839192391425502478367),(1358,14496964777),(1359,1094477526070542490),(1363,119310837670022),(1364,29319845722916825407553568),(1365,1099011914909311159),(1366,133603213631638),(1367,133605831188693),(1369,6715398548333900587023),(1370,788225053955334286),(1373,10551929440923711389721),(1374,1094498968359362743),(1375,1139543211641364653),(1377,139104530170044),(1378,134156727967954),(1379,133605831123122),(1381,11806479192865420607517),(1383,16174940336),(1384,12986944727638752886807),(1385,13577312602189237706800),(1386,8892375597952793968813),(1387,134702725243050),(1388,1292586425275514912),(1390,10551803340134145040406),(1391,515043509127709532471063355532),(1392,12765709902292852490266),(1393,29319845736440270149648410),(1394,842269349196734606),(1397,29319698112917294823981078),(1399,132506319249577),(1400,8892375600151817486536),(1401,4612122915974116933661),(1404,72842392754699580916334624),(1405,9335137989768072790221),(1407,8966176068551625236614),(1410,23879015370781403396653070),(1411,9335147008512400982216),(1412,1099011914909565140),(1413,1135041812513890484),(1414,133605831123154),(1415,1135039612953690313),(1416,1900633),(1420,10551929453568162258970),(1421,1292583126337929242),(1422,1769641),(1423,1058458625931436205),(1424,15168102569),(1425,133605830877365),(1427,1094503917638238408),(1428,127558517113032),(1429,119861331779735),(1431,16376537304),(1432,139104530301148),(1435,62870046267194771252543623),(1438,133604757135541),(1440,3579082724901046706193),(1441,8707921672962785788108),(1442,12282175623),(1444,9335151511563212128460),(1445,8296213655892576140887563882840074),(1447,4612172457219889520669),(1448,133606837780693),(1449,309519165813032273038830600224),(1450,16309223637),(1451,12282151047),(1452,104576695564619044209549341),(1454,1974488),(1455,13356465095208189386826),(1456,133606837854421),(1457,1441249191900184608),(1458,1032515441575152628765896966170),(1459,123314123386407213708361757),(1460,34156139337730741036646417),(1461,27808651527870649867649046),(1462,9298253519816232632522),(1464,792729753094414482),(1467,1445724207648178236),(1468,13577366650333239771216),(1469,9335133493865228107976),(1470,132506319438024),(1471,12765709898993713274909),(1472,1139544860908757149),(1473,544757697290793403921059741836),(1474,8707921672962987213006),(1475,29319845722916825407553565),(1476,139103053611165),(1477,71335294308865850207453340),(1478,133606435037354),(1481,14020088509751939129436),(1484,16241836119),(1486,133606502392010),(1487,12282306710),(1489,1139544312226996424),(1490,1085496717980950733),(1491,62871706699349633019265160),(1494,1058462474557808840),(1495,8670960626972128403595),(1496,66497856896835771717288075),(1497,8966167082795464859860),(1498,34155991763778153507848224),(1499,15168250022),(1500,76473524203656097062863002),(1501,29319845722916825340444701),(1502,8966180598542350631118),(1503,1139543212648243401),(1504,14020088509750865256508),(1505,139104530169917),(1506,29319845736439718850330655),(1508,133606837854417),(1509,133603213631654),(1510,65289816489413132611166344),(1511,121510733349021),(1512,1139544311555899604),(1513,2150183021712667094620374800023562),(1514,37782916796570231252451357),(1515,1044959370579132584),(1516,1139544862318362829),(1519,1085496717980852429),(1523,127558517203150),(1524,14564294809),(1527,11806479192865622130720),(1528,11806479192865622065184),(1529,132506319528142),(1530,16980443317),(1532,1139539913106481325),(1533,139102986395829),(1536,842273747780214938),(1537,134706416558269),(1539,16175005865),(1541,8670987639222433071242),(1542,1139531665762648237),(1545,116009685147786),(1546,119310837670039),(1548,133606435135689),(1549,72842392754699580916326432),(1550,16309223605),(1551,8966176069101918019757),(1555,1135039612953764041),(1557,10551785325185745502233),(1558,927841582420713487),(1559,1288112508703596558),(1563,10551929453568162258958),(1564,927825092632322126),(1565,1999089),(1566,1094477525197996179),(1570,1135039612953428137),(1571,9298262516566905512115),(1572,102266795909178),(1573,11806208973588706623517),(1574,133606435012778),(1575,14020088505352482938909),(1576,132505044066449),(1579,123615100291544634567647238),(1580,114859759342597481028821024),(1583,122407096840658888262115334),(1584,123709890822301),(1586,11806208973589042167833),(1587,8707921672962383143112),(1588,102816485294234),(1589,819754099772031030),(1590,133054732099662),(1591,842272647530389658),(1592,133605831155925),(1596,1058449279075868826),(1597,133606435135701),(1598,1085463729074946190),(1599,119861331779730),(1601,8633913992245169733770),(1603,127558516859049),(1604,1589821252104241226),(1605,29319845736440270149992480),(1606,8670987648019868237962),(1607,1094478076094660755),(1609,932341891634348177),(1610,8117414157133615882380),(1611,70427603630808318149271692),(1613,1085496717980573866),(1614,1094503916631605452),(1615,133605830910133),(1616,96768768688297),(1618,10551947455322220896270),(1623,1135011021960126620),(1624,98416425255046),(1625,8966135548799832473746),(1627,12282355862),(1628,6567734513308464062525),(1629,788210208669253766),(1630,1085495065357689003),(1632,11806208973588706598929),(1634,67707557569739948162424879),(1635,119310502117542),(1636,76473561110659443088392348),(1637,16376463449),(1639,76171182131347188388020378),(1640,15167774855),(1641,1085486821436653744),(1642,133056612057254),(1643,16175087782),(1644,10551929462364255281166),(1646,132506990543049),(1647,129207784546474),(1650,134702456807590),(1651,113259361722383),(1652,13577312602188029493265),(1654,15033565217),(1656,1139543210835968173),(1657,927843788289327131),(1658,1139543211641249949),(1659,15033172023),(1660,12987070831177165439005),(1661,4543710395548413422640188078080032),(1663,113253993013263),(1665,837768498281513018),(1667,846779546095444138),(1668,846779546095444141),(1669,98967590600734),(1670,98967590600768),(1671,824256600088977543),(1672,1135037413930442924),(1673,9298244509318241452204),(1674,102816283992218),(1676,124258639724678),(1677,133606434980006),(1678,133606435258534),(1679,121510666330258),(1680,6862977020473640075402),(1681,1139539913509036205),(1682,1080977169931051089),(1683,1135026963334570077),(1684,1085495068646342832),(1686,702630267856855070),(1687,827014676003959742973000204302),(1688,128105319366710),(1689,139104530301116),(1691,71032730812578761746538634),(1692,16174784685),(1694,623994626140594960057253593254),(1695,123709286932626),(1696,792729753027223687),(1697,13355929156955920621615),(1698,96768768532615),(1703,9335151509912937783469),(1704,130304678682797),(1707,130303873360038),(1709,12987016787981905813536),(1713,8117274542246028476477),(1715,15168037033),(1718,8043735295270669844679),(1719,1769673),(1720,96768768655499),(1722,60150922525369571753476231),(1724,15771516958),(1725,128104850071694),(1726,1115127105272613118710286232465629873531076614),(1727,810744701695393959),(1728,6936818041062713122950),(1729,900812294585450633),(1730,7969808679346547925128),(1732,12987016787981637378080),(1735,67707852726712808970059920),(1736,123159866613912),(1738,9298086833846011830353),(1739,7600761199081552486428),(1740,8560307163784455504039),(1742,981899631557959818),(1743,103916131229846),(1744,13356005721448725102634),(1748,1103480874954039442),(1749,15570804917),(1750,8265069165717538734161),(1751,1139532216458223769),(1752,133602945179814),(1753,12282380463),(1754,133602945179823),(1755,9298240006267967209642),(1756,54408119017795615619891334),(1757,15033327712),(1758,12765628834200420999194),(1759,981870491076845706),(1762,133603213631657),(1764,124806650757288),(1767,1135041812513841332),(1769,13288939686),(1771,959382731724595378),(1772,1085463728873414798),(1773,6899906535768945041562),(1774,1094478076094898346),(1776,133603213631623),(1778,153824247165813226898073070772647151149090),(1782,12282093703),(1783,1712329),(1784,1013429223304609926),(1785,9298262511619103187123),(1786,842270998598623371),(1789,100617260589203),(1790,9298240006267967250602),(1792,102816619528342),(1793,1017926777765699718),(1794,8080516174183870578843),(1795,16308322334),(1796,7651278878),(1797,1139513522210095258),(1798,120409946644614),(1800,927840490828922958),(1802,981870484633411611),(1803,86446239585456102966550542),(1804,1085491767225467048),(1805,16980533480),(1806,100065758928919),(1807,8633913996085943459883),(1808,1008905284121591904),(1810,102264782405655),(1811,1008885483583037465),(1814,1089970077414260850),(1816,1085495067438088337),(1818,12322780866295170981919),(1819,100066027823132),(1821,11806425149670160719904),(1823,9298239962829606625341),(1826,23878056036510077672480790),(1830,1982519),(1831,958553),(1834,8302030247994227081244),(1835,594274089419844137426158207116),(1836,1099011913835569335),(1837,130304410247341),(1843,810745251450986582),(1845,123315045737123898500644930),(1846,100616455266439),(1847,70729023428980979902259366),(1850,846779546430816403),(1853,50180385215554181418736295569766285346),(1854,1288112508703596570),(1858,15772442679),(1861,106390084321065885076029457),(1866,70729798237268071574225031),(1869,16376406169),(1871,133606434791593),(1873,9298244509318241452203),(1876,1085497267669303441),(1877,1085466478122491990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2083030 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a07ec3af1c75 0x120c16c40ff85ce 0x55600387c8827b 0x15020c2c5510c11) (w 0x29457241a38abe 0xcec057821083c7 0xc8c0858396842b 0x92e1918365042f)) (q (w 0x2d6212aca230a8d 0x2ee43fa426993da 0xe64546429988e2 0xb1e11e85da8547) (w 0x295a16ac05f11f1 0x16742cd8d370db2 0xabc15a80ec86f3 0xdfe2db869686fb))) (q (q (w 0x10fa1c7c99902cd 0x346dc439788b6 0x32f463e439b8022 0xeec56143b185ee) (w 0xfc640c864a87bb 0xfee0c18b1b1341 0x4b21ffc2f71a11 0x8bc39c412d83ba)) (q (w 0x2ca420585d48803 0x16140228bcc8817 0x116e179863e8873 0x29dc16882330021) (w 0x32341bc806b14e6 0x166c2ce85c3189a 0x31b448a43798512 0x248a255c59d08e7)))) (q (q (q (w 0x2fbc1cc84cd9586 0x9fc55a44cf879e 0x170c1d087bc89d3 0x386c5f3866f1246) (w 0x2322278c6970d22 0x2c241b885d11b62 0x1a4c2d8852b099e 0x13c42f48e110cee)) (q (w 0x1bd44b187e10e8a 0x60c48a81dd1576 0x166c48b886711be 0x133e2ce88f30956) (w 0x14d433b8b1d1c21 0x12ac26788251d36 0x1d144d944cf8b3a 0x4b455d88c912c6))) (q (q (w 0x2874181412d83ba 0x1eb446444f18c1e 0x9c434482dd1162 0x13c45c6891d0d76) (w 0x4da282c91f04ce 0xaac423845903ee 0x156c2b38b9d0552 0x1a84307830309e2)) (q (w 0xe0c4bf87df0d3e 0xe8409688250a0a 0x19d4346892307d2 0x245448f866f0ce6) (w 0x245c43388df0306 0x167447984ab0b36 0x133209bc5e7099e 0x209409683990742))))) (q (q (q (q (w 0x4dc3498e9b0b62 0x237c0c18915123e 0x12ac2cd891710ce 0x4b209bc59d11e6) (w 0x14d449188250742 0x23cc09b86971c36 0x247c46f81830956 0x219c48a859b122e)) (q (w 0x77455d412d8b3a 0x50c085883a826f 0x37846d9836509ce 0x24841488b270cc2) (w 0x14d42988be70d0a 0x167448a86970d22 0x17445e5410b825a 0x4b408586891192))) (q (q (w 0x2eca255c59d122a 0x34fa266c59b0a56 0x1a244648abd022a 0x12ac26686930cea) (w 0x42c096859d122a 0x12ae1dc8c0c8217 0x167448a810b18d9 0xb062ce82c08217)) (q (w 0xe8a266c96f1365 0x7221d1c3251bf6 0x1a1449244cf8a26 0x35bc2c244f19276) (w 0x2a546b745058b62 0x1acc3168b7a8a1b 0x19aa2a8c3b90a53 0x38b21a1c34b0686)))) (q (q (q (w 0x15de44882750d0a 0x294a2ccc0a1039d 0x30aa2efc813025e 0x305434b45f382ee) (w 0x12d432745fd86d2 0x187c2e2840a896b 0x46401085e10faa 0xfc07545ff925a)) (q (w 0x129c73a46198152 0xbf436c86191386 0x36402187188c3f 0x187c1ff8d811386) (w 0x186425386d91a0e 0x23d432e81d105fa 0x11ac14486328c33 0x10c12e80ed05a6))) (q (q (w 0x21241d983bb1122 0x186415b88f50a96 0xbf4328864f03a2 0x249c17888f48c33) (w 0x186605186190986 0x187e47a81dd10d1 0x23d230cc619104e 0x31bc448454b8a96)) (q (w 0x3b4074804300d2 0x318407b462180ee 0x3a4075846b008a 0x2e44f786208c4f) (w 0x54313859d094e 0x5ac235852c8c87 0x190c01f802d01da 0x54261864f0c4e)))))) (q (q (q (q (q (w 0x187c413854b1092 0x1866051861903a2 0xb40e285b102c9 0x3612066c03f019a) (w 0x39430fc0830a5a 0x47c1d9803f019a 0x6ec06a861e819b 0x209c08f80cd094e)) (q (w 0x23d40e8886903ba 0x28c30c82190766 0xbc449340cd8986 0x33647a80cd01ab) (w 0x336066854b1091 0x36040dd80c902c9 0x2244021816c8193 0x28c0e880c90766))) (q (q (w 0x14b2064c54b1092 0x2e2178c5b10ad6 0x270c08d81ab0192 0x21240e881dd104e) (w 0x28c47a88690a96 0x15ae2c5856a8193 0x31842d98e6704a5 0x94e0dd81bd0766)) (q (w 0x6e40228d8102c9 0x35c0b6461998c2 0x94c30c80d781ee 0x46c2b582f10146) (w 0x21a40ee88271386 0x7442a5884911ea 0x46c2b580d684a7 0x114318816481af)))) (q (q (q (w 0x28c06b8c610372 0x209c4e1811b05e2 0x7442a5884903ba 0x395a06bc8f510d2) (w 0x94c06b81bd0b66 0x46c0d582f10192 0x212405181d11386 0x209c2ce80cd0a96)) (q (w 0x32647a886903ba 0x6f4630804502d9 0x77441381d105e2 0x21a42a5884900ee) (w 0x6dc25c40cd91ea 0x97c0728069072a 0x47c25f88910c42 0x1dc09280cd0242))) (q (q (w 0x212405181d10192 0x21a40ee88270a96 0x12fc25c406991ea 0x77441381210193) (w 0x152c42488f510d2 0x39540b540cd83a2 0x744072802d019a 0x48425f8069007e)) (q (w 0x23d443481dd104e 0x3da066c54b1092 0x12fc0668083036a 0x209c2a588490242) (w 0x33647a886903ba 0xfc06682f102d9 0x21a40ee882700d2 0x152c42488f503a2))))) (q (q (q (q (w 0x7442db816c80d3 0x21a40ee8827007e 0x212403484a711ea 0x392066c0a30a96) (w 0x33407b80830d7e 0x774413803f03a2 0x1a425388f510d2 0x336051854b1092)) (q (w 0x6c40b2802d01c9 0x7440668e550b66 0x21a40ee8827007e 0x212403484a711ea) (w 0x322066c0a30a96 0x209c0668121035e 0x744034886903ba 0x3542a5884911ea))) (q (q (w 0x78447a406991ea 0x326034880310d2 0x2d02066c55f0b51 0x2b457240d5884e) (w 0xd5a06bc5a1002a 0x8cc16c40f7876e 0x6be2f286508357 0x6c605284571385)) (q (w 0x6de495868911a5 0x964129ca0b0d21 0x18d41ae89ce84bf 0x31444018a5105ca) (w 0xe6469c8dab1122 0x21a4516892d0192 0x11c4089822085e3 0x24c41dc8d3286af)))) (q (q (q (w 0x17221aec60f0c22 0x2840d0454b880a 0xbc413b82188343 0x393431b85e11c62) (w 0x89411383048433 0x271c6d081b684ef 0x27bc1ca8d330506 0x17a412942f1876e)) (q (w 0x2f02129c31f1122 0xeec4e380cd1c9e 0xeee06480510732 0xb0c178822b04a5) (w 0xeec1ca839304ce 0x1e7c1058219125a 0x17cc0b78c5f1092 0x293c3f089c90392))) (q (q (w 0x1d2c04e896312ea 0x25c440187450e8e 0x279c1b8863907a6 0x542cf882701a2) (w 0x68448a859d124e 0x1a1c0648907111e 0xaf402888cb1c9a 0x327c44841a190d2)) (q (w 0x8662e18e9f09ae 0xf7442442539256 0x156c2af85611262 0xa1c1fb820e8587) (w 0x27741ca8c8f13f2 0x271c28c8af285e3 0x129c70d86971092 0x2fc4fc85e907ee))))))) (q (q (q (q (q (q (w 0x232c72680510342 0x16ac28c830887bb 0x34cc2518b69138e 0xd7417a82b31006) (w 0x9ec22b81b716e2 0x11c41ee889100e6 0x150c2a284cb083e 0x2fc178816f0192)) (q (w 0x1444658e4d0342 0x1bf431183d287bb 0x5bc1ee878b12de 0x3934064805105e2) (w 0x21a40d080bf1196 0x72409984d887bb 0x127c24d81770a86 0x27241dd85ab1092))) (q (q (w 0x1d2c4b189db0fc2 0xf4455487450e8e 0x14ec2d083dd0732 0x232c34380c91252) (w 0x32e2099c92710d2 0x271c5f3816f0cc2 0x386c34b86910392 0x1bf41e983d106b2)) (q (w 0xdac3cd85dd12de 0x24942cf89151ab6 0x232c72680c90266 0x9b2099c92710d2) (w 0xffc4ee839304be 0x97e1e883991c36 0x121c4b38eab159d 0x3242d485ab0a32)))) (q (q (q (w 0x97c1ac87d68777 0x1e6c4b786fd07a6 0x4cc4968a2d0776 0x232c72680c900a2) (w 0x249c43481a1017e 0x63c70d83108267 0x344a12fc5e104be 0x376417e82891c36)) (q (w 0x1fac046880315ca 0x393406480510396 0xeee2f088691196 0x3aac17d83b313b9) (w 0x4644f78d1287bb 0x86420c831107ba 0x1d144b183bb02de 0x245406485e104be))) (q (q (w 0x4cc16189250b3e 0x1440d080bf124e 0x25da10cc8cb1c9a 0x97e3e389c91622) (w 0xc44547818f04a5 0x18fc3078b31138e 0x167c48a84950ab6 0x393402882c3124a)) (q (w 0x63c4ee42539196 0xf4408083991092 0x97c4b785dd0bd2 0x24b424a82530f92) (w 0x24942cf89150432 0x249c43481330586 0x1440d080bf0192 0x2772080c8cb1c9a))))) (q (q (q (q (w 0xd641cc81c902de 0x25bc37e83d307a2 0x24c435488908267 0x866307861106ba) (w 0x28b409987c90c7a 0x393406485dd0bd2 0x271c2b1869c8267 0x1a4c51387590cde)) (q (w 0x16fc1058be70f3e 0x18fc2fa84910916 0x1a1c48389290432 0x279c2ce8915084e) (w 0xde40db81330b36 0x2fc726810110d2 0x1ed402888cb0342 0x2dc63f420b8fd2))) (q (q (w 0x19dc4b38dab0433 0x2d846948eab08e2 0x1e0c70d893084a7 0x1ed41058d670b7e) (w 0x279c2ce8915084e 0x6dc0998253125a 0x4042cd886906f2 0x232c72681a1017e)) (q (w 0x10a434b420b80a2 0x291c105425386e2 0x94c1e9874912de 0xde443481b70266) (w 0x3240d080bf0202 0x40602888cb1c9a 0x1674099c0150a71 0x40608088f48343)))) (q (q (q (w 0x103433a81a117cd 0x170c4b9802b163a 0x6862f488cb1c9a 0x289c47a8c4509d9) (w 0x23d2105c5e905ba 0x2454434892d018a 0x17a4064859d1a52 0x94e17388f4818b)) (q (w 0x3140998a45125a 0x2fc0d0820b05ba 0x3164658e4d0202 0x393406286750d21) (w 0x2c72062c5e91196 0xb642418031154e 0x88c0628d7f13f2 0x31608082dd044a))) (q (q (w 0x36ac05b8a070441 0x24520d0c677063e 0x279c0568567130a 0x271c0b78191036e) (w 0x269c42487f5143a 0xedc15b83b91386 0x2b940d880a50732 0x277c0d0889104f6)) (q (w 0x40416e82f31006 0x232c72680c511ea 0x34e41ff41a180a2 0x259c27a8cd28417) (w 0x118c105889108e2 0x2122110c119159e 0xecc4e389e704d2 0x382c26f891510d2)))))) (q (q (q (q (q (w 0xd5c10780ad13ba 0x6dc6b882d305b2 0x327c2df8e850ba2 0x277c0d08471063e) (w 0x88449682f31006 0x232c72680c511ea 0x97e08082dd00a2 0x270c4d387970fe9)) (q (w 0x2941db83b90ba2 0x9ec57281b105a6 0x200c4ef825f1122 0x88449682f30342) (w 0x1444658e4d11ea 0x686062810105ba 0x68405f82530201 0x1a9c21083908363))) (q (q (w 0x28b470c81191a72 0x393444881b1125a 0x40416e80511196 0x1172062c1a1018a) (w 0xc7c1138a2d1b56 0x31464f8e8504a6 0x393408081a1017e 0x1c92028c8cb00a2)) (q (w 0x328416d8261011a 0x1d4408540c58466 0x6862af8d5a8203 0x1a4c33e843900e9) (w 0xcea03ac1fb1472 0xbcc2b741b1847e 0x30ec5858b5c8443 0x97e40588c484a7)))) (q (q (q (w 0x142134c68500a1 0x147c3ad42c39732 0x14842d643118a36 0xa7419f8a5e86af) (w 0x7c0a8824f0032 0x660e6815307a6 0x35ba0a8c5c31919 0x75c3ee41538a62)) (q (w 0x6600c83ce849f 0x35c416d80a50615 0x19c446429d850e 0x2f2a19fc36105b6) (w 0x1a144964359847a 0x27e21ddc95506bb 0x23da1eecb1d182a 0x60c47543ff91c2))) (q (q (w 0x11e447c44199272 0x10e64f1870e8853 0x115e21d828b0c19 0x70a245c459174d) (w 0x1c3cd44d789f6 0xb5c12c898e89b3 0x78453244ed8512 0xbcc4b587ea8a8b)) (q (w 0x15be74d81428ac7 0x36022e4c0af07b9 0x1eb4129829d055e 0xc942e48067005a) (w 0x19e214ec361062e 0x37c409945c985ee 0x17142be80848be7 0xc944c7868b1436))))) (q (q (q (q (w 0x1b746f68361062e 0xd41b08cc68c33 0x154230fcd6f0dba 0x19e22a8cbf9157e) (w 0xc5c2c285511ba6 0x2d2310c03506c2 0xc5c19286238bd2 0x18f41ae80048c4f)) (q (w 0xc744f540058f92 0x39c30b80050dfa 0x10fc304860f0bda 0x1fdc2dd8df307ce) (w 0x2d42ee812703a2 0x3414182530216 0x166c6f680270c4e 0xc9418b861f0c42))) (q (q (w 0x167430c86dd017e 0x1a1406481cc800b 0x200a073c01713d6 0x5c3428a2d19d2) (w 0x339c07386f9148e 0x182200bc5dd0c2e 0x3ac0718d9d0572 0x94c0858017000a)) (q (w 0x9c313800d0506 0x188405a80bf1bda 0x166c18b86190c3e 0xc9409386dd0b3a) (w 0x1bc0fc848a800b 0x1419882af087e 0xa0c129810b002e 0x49c05f8627001a)))) (q (q (q (w 0x166c2ce80271bda 0x186430f8621016a 0x1618b83250dba 0x5e42989d91271) (w 0xd84192800519a9 0x10a2002c6dd006a 0x12bc415886d03ba 0x26245c4819480df)) (q (w 0x722073cbf9065a 0xc3e4348931061e 0xc3c1aec6850075 0x2aa40718a88861f) (w 0x32bc0fe8399056a 0x5bc6ed83951a4e 0xc9450a805f061e 0x17040bb89ea80bf))) (q (q (w 0x27aa071c16f1bb6 0xc3e4b182b58392 0x2b843c586fd0569 0x16ac2438485083e) (w 0x157c071830f0f22 0x13c402f8a1509c6 0x37b409383250b42 0x2fc0378035004e)) (q (w 0x1044516405f8282 0x285401d89eb0d0a 0x39c02f859f08d2 0x37242f08283017e) (w 0x176c2ec85e90b8a 0x186430f800500de 0x49c18b8323064a 0x1b7401a814106c2)))))))) (q (q (q (q (q (q (q (w 0x17e29087ec800b 0x23d2071c2e7151d 0x1eb445940e78d0a 0x506508835d05ce) (w 0x335a15ac5890955 0x10461b083250b8a 0x182421b8a6d16b9 0x14208828d0c36)) (q (w 0x10a65f481428823 0xc9418b841104a5 0x311c3a98df284a7 0x10de2c989428823) (w 0x4cc4e283e716f5 0xd8438444698d1a 0x28ca255c0bf000a 0xa1e0028287053a))) (q (q (w 0x12ac1c483dd0501 0xa7605f8287000a 0xf76192835d0191 0x14a034c35d00d1) (w 0xa0458e84290b22 0x1762029c0090316 0x15fc66484ab8d1a 0x12ac35844af87ce)) (q (w 0x242148c15095e 0x18b458e86788957 0x1a4c33e89d5062e 0x1402984ab0d2e) (w 0x12be359832306c2 0x24e20c2c28d0309 0x13c6439894f0a66 0x21b44a085331265)))) (q (q (q (w 0x21b2278c4f106d6 0x13c4050887306d6 0xdac192847286d7 0x2c7433c82bb05ba) (w 0xe540b7819300c2 0x156c34b85dd07ba 0x12ac34986a5030a 0xa7402984af06c2)) (q (w 0x14191831704a6 0xe3458e8280830b 0xc8c02984ab030a 0x17ca029c00506c2) (w 0x1a4c0c2c41709fa 0x140048323188e 0xc5c05a829d057a 0x48a1b5c32500a6))) (q (q (w 0x704349815f0a02 0xc5c19184110386 0x14c18b862282bf 0xd742114411864a) (w 0x1ec0af4423942a 0x104433c84230316 0x1418b832506d6 0x14c1ee829d04a6)) (q (w 0x1ee585856e80a7 0x57e47f8e3f07a1 0x258c52387450c7a 0x25a435d436b8df2) (w 0xc7448f892311e6 0x2ebc48b436b86d6 0x211c49181770606 0x23ca181c1c9063a))))) (q (q (q (q (w 0x247c423892301fa 0x9e447887168823 0x184430a80fd0922 0x108e14d85cb0c82) (w 0x108c13c88450e2d 0xa6c2e586110c2a 0x204214dc6410922 0x16f414d814303f6)) (q (w 0x57c6748641090e 0x1d1420880a100ae 0xc0c37c8963148e 0x24093837b06d6) (w 0xb9c481404f809e 0x5042ff415f92ae 0x166c131857706ba 0xb740a181fb02da))) (q (q (w 0x2d42ee804f0c2e 0x2403d86931b9e 0xa345d78b8a809f 0xb9c35d860f130e) (w 0x218c41b8877075e 0xa744cc804f10e6 0x311c6e783dd04a6 0x1ec3498df309ca)) (q (w 0xc5c002800900a6 0x2ec20a0c3250646 0x311c0a085070316 0xc9403d86931be6) (w 0x1400483170646 0x7dc091414180a6 0xe5403181c30382 0x171470140638316)))) (q (q (q (w 0x24192828d0d4e 0xc5c00281410d66 0x1efc31e83ba83f7 0x1a5c30b85dd061e) (w 0x50c093853500ea 0x18c0fd839502de 0x1ac4359867d0c1e 0x2418b8323064a)) (q (w 0xf74129829d000a 0x504282814100a6 0x614348405380a6 0x18e0048c030d26) (w 0x2403ac0150285 0xc8c002829d057a 0x16f403487e68283 0xaf4029806303a2))) (q (q (w 0x37cc1f38253053a 0x240a0807b0d26 0xc941918317000a 0x38ec2b389d680d3) (w 0x218c41b887710d6 0x1a4c337804f10e6 0x376a027c00900f6 0x139405a804f0bd2)) (q (w 0x2403d86930a0e 0x166c6f9839900d2 0xc5c004807b0d26 0xaf41c380630282) (w 0xc8c0028253053a 0x13e0298389064a 0x2c72031c52b0e6d 0x50402782811be2)))))) (q (q (q (q (q (w 0x2419180530712 0x28a471a404f800a 0x36b44a14053863a 0x1c2403a40699a4a) (w 0x13c2ce83610012 0x1d203dc323000a 0xe1c1c4828114f2 0x13c2ce800900f6)) (q (w 0x1d203dc323000a 0x11bc03d82870216 0x140048253009e 0xb9c4e640058646) (w 0x13e498892d1256 0x1d61468a6f199d 0x14204823d1455 0x506002836880f7))) (q (q (w 0x3f20c2c0051c01 0x28b4498804f0d96 0x23d41ae85dd078a 0xe3a027c0bf06ba) (w 0x109447d8e9b0a6a 0x2d4002804f03a2 0x174403a8317064a 0x49418b8325016a)) (q (w 0xda4098807b030a 0xa24303404f800a 0x199c2a48b0880f7 0x125461c40fd955e) (w 0xfbc43b4125886e 0x2672098c8ef10ae 0x3520c2c4870c9e 0x278c4d240d58abe)))) (q (q (q (w 0x213443689330d5a 0x7ee472882b124e 0x258c0bb84cf16fd 0xfd44c3425393b6) (w 0x1d1c3f086a304a6 0xa1e2b3835d0e8a 0x3774192806d0961 0xa6e420806d907a)) (q (w 0xb9c71d8bf10732 0xe8414d429d90a6 0xb741af429b8732 0xa742f0829b07a2) (w 0x14ac1f8429b8d32 0x2cbc2f0886d0c1e 0x19bc1438af90d46 0x1f84431874d075e))) (q (q (w 0x159c3a2874704a6 0x2d741898d12850f 0x26cc43985e11876 0xb741ae89f507ea) (w 0x26cc43e429d87a2 0x30ec3e58703113a 0x13cc2e6866f0ce2 0x1d3462c86a3054a)) (q (w 0x1bac3ef81a9034e 0x1a2414e817704a6 0x9342b386990d0a 0x69e56583af07a2) (w 0x107c555817911b5 0x28745ce85c304ce 0x184461d88fe82f3 0x183c337817911fa))))) (q (q (q (q (w 0x5e62b386a30d42 0xe641d2806d11b5 0x218c12987df02f2 0x67414381a7118a) (w 0x1b629d835d0d12 0x1ff447980d511f1 0x3562f584a91032 0x157c72c8bc511b5)) (q (w 0x19d45a888f909ea 0x23fc39e80d516c2 0x70a06ac60f0c22 0x13ec26e84f70fa2) (w 0x5e62e18ac51612 0x33fc0e188bd1531 0x13841fd81130212 0x107c431853b0996))) (q (q (w 0x7242898546833b 0x1cec36681a78f12 0x674336830d070a 0x236c0c181790cea) (w 0xa0c15582a9017e 0x2c8c0b4819d84fe 0x170c133841f1642 0x35447e8a1d173a)) (q (w 0x210c29d835d0c1e 0x218c34488c500da 0x218c133819c81ab 0x2c840b48073083e) (w 0x1a2446285c31646 0x2fa0cec35d0a76 0x26dc47983eb019e 0xfa42f388bd12e6)))) (q (q (q (w 0x5e446d86750306 0x337c15c82b7183e 0x1cc20f819d0c0e 0x170c5908b2302d2) (w 0x1a24462853b06ba 0x1bf40d340cf90c6 0x6762fc87b50f66 0xcd40d3c59d11e5)) (q (w 0x69a0d4c6890d0a 0x28cc133819d084e 0x67634488c511fa 0x2bc443832706c5) (w 0x231411e835d0162 0x144423b41a78d12 0x69c4798729084e 0x1bd437c8a230eda))) (q (q (w 0x22b40ce808d0396 0x60c01e88f90352 0x34320cec8fd0a76 0x27920d3c45d0766) (w 0x37140d383b71bc2 0x67446d832506b2 0x231443180d5019e 0x1b41ae86891086)) (q (w 0x28640c3836e819f 0xc9429d83b7107a 0x37d46df40d586ba 0x258c73e419d93f6) (w 0x2fc14d874506ca 0x20dc3fa816f033a 0x1b434c853b01aa 0xd741928227019e))))))) (q (q (q (q (q (q (w 0x27742a280be81ab 0x1cac3cd816f0dfa 0x6762af8e8b0946 0x2acc2d582e509b1) (w 0x841058487017e 0x88c05d819d11aa 0x157c468887d118e 0x18ac33a8c3a8177)) (q (w 0x18443b2807c833b 0xd043a785410a86 0x126c24f851b0a12 0x1fa42d585a91ab6) (w 0x231c342878b0f36 0x1f62af868911a2 0x86c1ba80d71039 0x265c71d8a5b0672))) (q (q (w 0x5bc0be89dd017e 0x25bc37e81c9039a 0x1fe40ce88d500fa 0x88c1ae853b0176) (w 0x21f4463885f052a 0x1b441f83b711a2 0x1a2406a88cf019e 0x2fc17080068177)) (q (w 0x1ae44ee8c590d82 0x5bc0e3896f0fc2 0x2b8c3cd879300b6 0x4e42898ad11916) (w 0x157c05d81350a1e 0x88c1ae80cf119e 0x21f4463885f052a 0x35441f83b711a2)))) (q (q (q (w 0x8202dc06d0d12 0x5bc50940bb9792 0x7140df810b0102 0x35e0fb85870242) (w 0x2cda09cca130215 0x87c09c8081097e 0x35c0fb818b030e 0x232206bc08d076e)) (q (w 0x2fc05081398b3a 0x88c0e580d713ba 0x14541ae80bb076e 0x35e344885f1c3a) (w 0x71c4ee80ff017d 0x88c37e80d702de 0x234443e88c710be 0xd7405d88d5076e))) (q (q (w 0x126423a40d78d12 0x109c03981b681ff 0x11da0bec35d083e 0x42c0be8547038e) (w 0x144c06b87710f16 0x1a2405d885f0a2a 0x2b943fc40d786ba 0x2340508095017e)) (q (w 0x10140a341398272 0x9e430880e30c7a 0x1c34389822d0002 0xea412486ff0e02) (w 0x265c71d8057136a 0x1d1437c8a4705ce 0x2d7a000c1cd12c6 0x232466888d302fa))))) (q (q (q (q (w 0x8fc2ce82db02a2 0x2fc13d88bb0db2 0x73437a8a7f0002 0x2ec46a80d70272) (w 0x20fc46883b700b6 0xa5406a885f10fa 0x33c036853b0d12 0x359c0b4405b86ba)) (q (w 0x336423b40d5993e 0x1ed43d986fd0ede 0xde44698427131a 0x1a241ae859d1192) (w 0x1f8415182f081af 0x5bc07987931192 0x72c66c850f15a2 0x157c03e86fd039a))) (q (q (w 0x1a241ae80d7119e 0x11c410c896681af 0xbec63582cf0cee 0x35c46a8d311a26) (w 0x3542df85c311a6 0x1a2434c853b06ba 0x14d4068851681af 0x183c2fa869d0a7a)) (q (w 0xfa446784b70e7a 0x146461383eb019a 0x2d742ec866f0cea 0xf7c13a82591876) (w 0x1df43cd87b50fd2 0x178468982dd000e 0x231c42f86990a76 0x234c2df88d110fa)))) (q (q (q (w 0x3ce344835d0b86 0x263409cc10b119d 0xb9c00387b500fa 0x170c46980f311aa) (w 0x231c42f835d0b7e 0x3ce34488d110fa 0x26ea0a3c5351639 0x51c0688001075a)) (q (w 0xb9c003807d119e 0x234443e88c710be 0x2f459341478d12 0x23544068b1d1832) (w 0x327c13a85e9028e 0x14ec06b80bf01e6 0x1a2442f835d0d32 0x28462888c8817b))) (q (q (w 0x34f206bc0bf1566 0x17a406b823305f6 0xf441cc88ba81af 0x1ed4464896f07ee) (w 0x99c3fc8da1012a 0xb6c46982dd05f2 0x13b44fc85bf05b2 0x2341ae80d50466)) (q (w 0x1a2434c80d711aa 0x317c09a81c881ab 0xeb473d821b14c2 0x27dc37e83d10752) (w 0x1f409c40f392de 0xd7468e88d301e6 0xb9c468887d118e 0x3aa09ac68911aa)))))) (q (q (q (q (q (w 0x38c467848703f2 0x231c07987c900fa 0xb9c34488d110fa 0x17b42338d6280fb) (w 0x171c0c3810907d2 0x83c3368ac718ce 0x2bfc45e8267051a 0x1f40db85c31b6e)) (q (w 0x8ac12c823904b6 0x27417388c9026a 0x35405f8ab30142 0x9142f480d711aa) (w 0x1a241ae86990a76 0x9ac2a5407d811a 0x1f242fb80e30c7a 0x184434480f30f6a))) (q (q (w 0x375c27040d585ce 0x19dc18f8471016e 0x2f403e8c6b059e 0x14ec344885f107e) (w 0x4544d5407d86ba 0xd7205ec325157a 0x170c1ae40d786b2 0xd2c61d885281e7)) (q (w 0x171c06c82e70766 0x99c1cc822b046e 0x117405f8a9f1796 0x1a5209ac35d064a) (w 0x2b5c6cf8b3d1656 0x2f2c11b85d104ea 0x3cc22e81350716 0x2f41ae832501ae)))) (q (q (q (w 0x14ec02d807d06ba 0x372202dc0cf00da 0x1f611b85d106a6 0x2cf41b38b2b1839) (w 0x32c13a40d78636 0x230a065c07d01ae 0x32c2079c68906c6 0x19843494135815e)) (q (w 0x1f220a3c35d0273 0xa9c31e8a330a7e 0x23920b4c7ad05ba 0x1f1c2ce89c9019a) (w 0xb9c000863d080e 0x230c2ee8169017e 0x239c44088610d12 0x49c3488519052a))) (q (q (w 0x51c1b48c3b11d6 0x198461d88eb0c22 0x23a434488c301e6 0x17da079c35d0b86) (w 0x293c0e6801900aa 0x1e444b786fd0dca 0x157c2d285a90f36 0x207c47388dd1102)) (q (w 0x32c07980ce80ab 0x14ec02d86891186 0x11bc09640f386ba 0xdcc1ba80d4825b) (w 0x2374440881f00aa 0x239400a861111ce 0x1a24000809d025a 0x18dc05f88e71102))))) (q (q (q (q (w 0x49c210836480ab 0x218434488c300aa 0xd742e188e90b7e 0x263400387b480ab) (w 0x220443088df080e 0x15417388e711ba 0xd742e188e90b7e 0x339c0034055817e)) (q (w 0x17ac25482dd0f36 0x19d428c8ad512ee 0x30ec5ae848711ca 0x15447580210176) (w 0x3cc11e85d1017e 0x14ec1ae80cb052a 0x218434488c3019e 0x16c47388dd1102))) (q (q (w 0x30740108d0280ab 0x2bbc2f08bf30816 0x12a40118b508197 0x32c1ef8d030042) (w 0x29c4474402395de 0x1e5452385af0c7e 0x71c57140cb8b52 0x126c24f84d50a2e)) (q (w 0x27404c82670196 0x1c3bb83d302b6 0x1e441d4896f13ee 0x157c2d48aa90f36) (w 0xfac47388dd1102 0x26dc05f82e70baa 0x1a24461802311d6 0x4b4472409d86ba)))) (q (q (q (w 0x8c4308519013a 0x1a5c34488c306ba 0xa9c1978cb0813b 0xfdc3d68cb706c6) (w 0x1a24461823d0bb6 0x32c5918d028197 0x1a244618b2106ba 0x35629a86968197)) (q (w 0x1e6c06a81a111c9 0x101c1d58007103e 0x2374440886111be 0x340a079c2e711ce) (w 0x3cc04e8b21052a 0x8c47589b7017e 0xd7434488c31646 0x101c0aa863c813b))) (q (q (w 0x2374440886105ce 0x147c4e840f391ce 0x3342d5869d0a36 0xea409688e50abe) (w 0x25bc4e487e11366 0x18f43e487c70f82 0x237434488c30d0a 0x5e2096c8eb05ce)) (q (w 0xaac15483e90cea 0x23a403986070862 0x2fa0a3c60f0c22 0x23ac0a3812d0196) (w 0x340c2f385dd0046 0x230c591809d0bd2 0x32e1ae853b0d12 0x34640048cd11a41))))))))) (q (q (q (q (q (q (q (q (w 0x107c039412d847a 0x1dc428a88e91c6a 0x3cc00380010c22 0x4b405f82e7080e) (w 0x340c14a80cb11be 0x2c8c04e85dd0bd2 0x239c02a802311d6 0x2104430888111ba)) (q (w 0xd74344805b1186 0x9b2000c0cf00da 0x1eb446a8d311c36 0xa5417682df017e) (w 0x19d42f5402385ba 0x20244a48c3b159e 0x1eb405f863505ce 0xf2c01189a911a2))) (q (q (w 0xc54391872d06ee 0x4bc344835d0d0a 0x156199824d05ba 0x13fc52288190a71) (w 0x16e61d8b5d159e 0x2b7204ec6730ac9 0x1e8c43340cb8872 0x3774318820e819f)) (q (w 0x5060a0836281e7 0x51e2cd8db30029 0x210c43181d50ff9 0xa0c64d415583d2) (w 0x5a60e986ac82b7 0x3ca0bcc1f90ad5 0x354403d40f39432 0x5f635b845080f7)))) (q (q (q (w 0xc620d0c20717a5 0xe3419f41a783ae 0xb944b581ca8353 0x67468840938126) (w 0x37220cec119159e 0x1f120e3c3b9076a 0x119c69941d38326 0x179c0e383e90d62)) (q (w 0x21820e3c6730bd2 0x144412a41d58e36 0x21da0f4c6f5160a 0x18445ea42079146) (w 0x19e210cc4950417 0x22242a1422d8ec2 0x323453783948473 0x65c03081c4848b))) (q (q (w 0xa840df40618336 0x24f419a88ee832f 0x926491887712a6 0x218443b89cb10c5) (w 0x60c6de425390d6 0x54613f815084ab 0x96e235845f0c09 0x9ae70b85690395)) (q (w 0xda2136ca6f0335 0x19c0cd427984b2 0x320c13e82da850f 0x254c21383fa851b) (w 0x248c43b893d11de 0xa7603584448537 0xa86005800f0165 0x2cc2151ca4d1279))))) (q (q (q (q (w 0x722152cac3056e 0x1fc2155c3cf029a 0x218c15cc87305e6 0xbe46a0425384a6) (w 0xd8c1308420859f 0x2ab2117c22f0802 0x7fc53142e5824e 0x88c6bf8e6e85db)) (q (w 0x389c529880685e3 0xa401282d88607 0x21041d788ee804b 0x19ec5c04029946a) (w 0x18603081be861f 0xb6a189c2fb0b91 0x1a9c3064215842a 0x2e142de43158c0a))) (q (q (w 0x13f44b08af0862f 0xc7654a86968633 0x6ba197c02911b5 0x2c8c015433385f6) (w 0x4444dc43398cee 0x1e6433541118226 0xfa2089c67b0ec2 0x44c33c8dc9158e)) (q (w 0x16b42478e6a8227 0x339c256433f8b52 0x121c25f81990462 0xbe4685419990e6) (w 0xc9414c423185ea 0x261443084cb02de 0x18441d78b4f0da2 0x21ac43b8837084e)))) (q (q (q (w 0x156c2ba858518c2 0x42c703815310c6 0x1a5a14cc87313ea 0x27ac14c85e10632) (w 0xd4e339835c8683 0xc7c23082030721 0x38542b44203876a 0xd9e1ae80a286bf)) (q (w 0x329442483291025 0x252c4d4436b8142 0x50c60980ef1372 0x139c186887b06c6) (w 0x1e741e889a5052e 0x2784366839f0452 0x2aec4b187450dea 0x174413742978146))) (q (q (w 0x2b0c70d8bd10782 0x166c476836f854a 0x21521bbc0630a0a 0x14141bb829706de) (w 0xdcc1b888fb06be 0x18e2cd806306ea 0x11ac16e8c9704bd 0x2a542ee83d115f6)) (q (w 0x386c1cf85b70b72 0x20fc4618b311406 0x23ec282859d11ae 0x258c3a286f9148e) (w 0xf045958b3c852f 0xa945618a030f3a 0x18c425893b073e 0x14141b8829706ee)))))) (q (q (q (q (q (w 0xd7c0518abb0d9a 0x28da031c8fb0b36 0x18c1e783991586 0x2aec4b187450a0a) (w 0x23ec2cd835f0146 0x28a031c0a30d0a 0x1f413742978d0a 0xa94168c4c505a2)) (q (w 0x24044f984bd1586 0x18e2828063052e 0x2b0c15283cd05a1 0x28c344881d052f) (w 0x28c282806306ba 0xb4629a8b5c80c7 0xd9c28282a50781 0xdbc33d8e9a86df))) (q (q (w 0x28ba031c36700c6 0x26ca1b7c08d0142 0x18c5614371873e 0x27d2031c3670a0a) (w 0x141403189eb052e 0xefc07d827480c7 0xd9c031830f1586 0x158a031c59b0a0a)) (q (w 0x7843fc429783c2 0x22c1c84377918a 0xdec2ca822d01b2 0x18c5fd8b1d0117) (w 0x386a06cc59b0a0a 0x18c2cd8bd1038e 0xe1611b8140845b 0x8b4031835d00a2)))) (q (q (q (w 0x2fec04580d90a56 0x22e03185050b36 0x36643981d710a5 0x8b61c886610489) (w 0x22a122c49908b5 0x143428280630aa2 0x22e031808b056a 0xad615880e5060d)) (q (w 0xe1e1ae81410145 0x1fba067c0cf11e5 0xe841cf8811135a 0x21c4c3990ffa) (w 0x1fc440187ed03ba 0x63c4f28805168a 0x34cc40883af0fde 0x371441e8ddd0d4e))) (q (q (w 0xe643fe83890ff6 0x4642318ace8713 0x23e40d388e48233 0x24a1c5c84d10da) (w 0x2d2c188438d83c2 0x279c3448d2e8623 0x287c16282670c12 0xe3e3e487bf13ee)) (q (w 0xfa21bbc37710bd 0x7021d4cc7b1832 0x3c03b81230692 0x167416a80be8693) (w 0xfdc12080390162 0x351416e88b68073 0xb5447c80bf0a42 0x178447f85dd0b3a))))) (q (q (q (q (w 0xe45a288211172 0x2d14410804d03b6 0x1ff445c85e90bce 0x2fc1ac8c828073) (w 0xe4055859d05aa 0x9041fb8d1b10c6 0xe644388f51422 0x5041b189c50ee5)) (q (w 0x2ae0c18546809b 0x321d5c2410281 0x8ec00483ab1a42 0x2aa40fd43ad8162) (w 0x22e21daca490052 0x8ec16c83ad04c2 0x36c0dd43ad8162 0x180c45540db81c2))) (q (q (w 0xcec18580db090a 0x9bc11280b105b2 0x8ec1b183451476 0x22544e2875681b7) (w 0xd1c1378d2101b6 0x167c00d8363068a 0xeb4058823b1906 0x205206dc3ab0012)) (q (w 0x170429085a50196 0xa41da81fb09c6 0xb74051803901b6 0x49c005806f05b2) (w 0x167c1b1830d06d2 0x2c4004823b0756 0xd8c18d8347009a 0x39b411d800b075a)))) (q (q (q (w 0x141c1f4404d8476 0x20c2065cdef0d26 0x36e4398419026e 0x1a4a070c5e11171) (w 0x110c33083e70266 0x121c242859f10f6 0x179c68d85dd176a 0x9041fb88b91156)) (q (w 0x24005803905ce 0x4ce2d1804d017e 0xc2ad8bc3057d 0x36c0378bc50d9a) (w 0x1345a28943017e 0x24005803906a2 0x346c4a788eb0d0a 0x28c1ae824107ee))) (q (q (w 0x3841d584191272 0x1bc01e40038b3a 0x255c2ce8b451286 0xeac47580a30006) (w 0x38443980e11272 0x2d1403785190266 0xe6f6859f0b3a 0x250c6628b53128d)) (q (w 0x1214243800311ca 0x2fc23483e70886 0x3a546f6806f0a72 0x17742f3859d168a) (w 0x167c01c83ab1172 0x346c004800b01c2 0xd8a001c3f70482 0xc45582410272))))))) (q (q (q (q (q (q (w 0xe1d580a306ba 0x20d443b85031575 0x1360ea88708073 0x36e31b810b0849) (w 0x2a4a070c6851091 0x1b543034133844a 0x1ee03d8db6826f 0x4e62a68dc919ad)) (q (w 0x16aa0ddc31b1355 0x31944d741d5916a 0x1ee144807a83f7 0x82211dc59b0029) (w 0x183215fc22304ba 0x102a19dc2d70902 0x149a1d6c0210bc2 0x178475143b588aa))) (q (q (w 0x2b3c259840a8777 0x19d425f43bf8bc2 0x8f464983f88783 0x28721e5c9df1462) (w 0x9840428d0d0566 0x8f468e831b0f5a 0xf764568a111b66 0x2bc44383271b65)) (q (w 0x2c650888ad0162 0x36cc3d6831b0625 0xfae50888ad0627 0xfc66d087ab16f1) (w 0x33b41fac59b11ed 0x1bf40e78a530306 0x126443180c50ee2 0x49c1f588ff11e6)))) (q (q (q (w 0x236c3d682cd196e 0x2c411e8a111796 0xfd2062c8ad0ffa 0x240c308876904a2) (w 0x18e47f88fd00c6 0x3fc216850b11e9 0x1be44b1876d0f22 0x18c47c8ced14a6)) (q (w 0xc6c09380c51a1a 0x36cc65b8bcb05d2 0x218c1f588ff0932 0x22b411e80b111e6) (w 0x18e3fe8a1107ba 0x2c62378c150d29 0x240c28c861116d1 0x23e46768e1b0d2a))) (q (q (w 0x1984058810b0ffa 0x9e41308a311b66 0x23f447f830b0afa 0x28cc1538a1107ba) (w 0x8f403182d905ba 0xf7c68640b1915a 0x28cc15380b105f6 0x284411e806305b2)) (q (w 0xf7c1854063915a 0x8bc2be40b19a1a 0x28cc1538a110162 0x8f4031808d05b2) (w 0x36d46864063915a 0x284445682f505f2 0x18e45687ad00c6 0x3272058c23d0281))))) (q (q (q (q (w 0xea062c5c3174a 0x129441541cf9a36 0x2322128c821045f 0x387a13cc7f9012a) (w 0xea166c0510d12 0x27401d42e98cda 0xf766cc85d6813b 0xea1f5c9b90075)) (q (w 0x189418b43f5987a 0x343425f83e90b86 0x307458e86751106 0xb44132859d0b36) (w 0x22c0e885351d36 0xec21288fb02aa 0x2d5425f431781ce 0x74414c85350b7a))) (q (q (w 0xd7c19287f487ef 0x2ef4428807f02de 0x36c04589bd07fe 0x156c21281d70b3a) (w 0xfa42de84670b36 0x30743378675097e 0x1a2441f82651d36 0xfdc0eb80c90a6a)) (q (w 0x23ec0aa81d101b2 0x259c09c407f884a 0x14d460380d98042 0x55421284c311f6) (w 0x2f42e8814081b7 0x236c2cd89f301aa 0x23ec06d807f062e 0x1b4481407f884a)))) (q (q (q (w 0x23d42cd808b11ee 0x55616a806281b7 0x1fc06d82d593e6 0x1b448a40db9086) (w 0xfde4918917108e 0x24b405f89911005 0x261404680a1012a 0x159c028892b0a66)) (q (w 0xffe0bb806d075e 0x28cc16c80d70109 0x28405f870b047a 0x35e2cd859d011a) (w 0x24c406b81e91949 0x5dc1ff89c70546 0x16a0bbc08b0b36 0x26cc16e801705a2))) (q (q (w 0x73200bc3af07a2 0x1d144b1826b05ca 0x279c49e80d7002e 0x22c1fb80db02ee) (w 0x5e03f859d0b36 0x35c1fd85111609 0x4213883f0592 0x212c42b88510d12)) (q (w 0x1fc1fb80171092 0x5e045859b0b3a 0x21a4435806d10ed 0x1fc00b8177906e) (w 0x5da00bc08b0b36 0x5de045859b00fe 0x214a0f4c0d70395 0xefc0af893900da)))))) (q (q (q (q (q (w 0xb743d680bf1c76 0x7a44b1874507a2 0x28c2ce807f07ee 0xd7c04580db0052) (w 0x166c00b85c3017a 0x179413a401782ee 0x56e2e18c9f02b6 0x271c4f3806d107d)) (q (w 0x22c00b80510d12 0xb5200bc07f0b36 0x168c00a825103e2 0x3243448a0e80db) (w 0x33b20bbc5a305aa 0x36cc3d6831b0462 0x168c16a81e502ee 0xc6c118406d80da))) (q (q (w 0x16820bbcdb30f5a 0x23520f4c015015a 0x6dc4e382cd07e2 0x8c605f80510d12) (w 0x4840de818b06cd 0x62e2dd85b300ee 0x24c4492810102b9 0x27ac1e280c91256)) (q (w 0x42c045859b06ba 0x3a6c340839a82bb 0xb5c13e8a550086 0x16ec0c5815d017e) (w 0x3a6a135c4bf0986 0xbd41cd42c98d02 0x130c0ae42cd85f2 0xdb406982cd017e)))) (q (q (q (w 0xb242db85bb01be 0x57405280be81a7 0x12fc069818b04d6 0x17145be40a58986) (w 0x2d842ce885d07ca 0xcf2069c59d10ba 0xb242cd80d30f9e 0x16dc2ce885d180e)) (q (w 0x34c32480d481a7 0xa32069c59d10ba 0x166c1438cb30ba2 0x8fc66882da81bf) (w 0x37c1c888bb0cc2 0x5c64a81c11a7e 0x21434182af0662 0x22c18381330616))) (q (q (w 0x116413085bb0b66 0x167420a84c908ca 0xdfc06988191d36 0x1a0c33082c681bf) (w 0xc1c09983f91b66 0x105406f8e9b168a 0x22c2ce881906fe 0x19843e940df81a6)) (q (w 0x19b41b085da82bb 0x21c09f8d3f02ba 0x16dc2ce8b4507f2 0x22c34184150b76) (w 0x21e06a8e9b01a6 0xd1c1a6887b01b9 0x3a6c20a8087044a 0x21e2db85bb01aa))))) (q (q (q (q (w 0x185c1c7868904bd 0x351406ac0bf19ce 0x16742cd85dd00a2 0x5ac01280d481bb) (w 0x16ec06f848701ba 0x132422c84630bba 0x1a5c40c859b1bde 0x34c04380510b6e)) (q (w 0x12426340258b3a 0x21c2dd8017004a 0x962db8b1d1bde 0xd340b38d8302d9) (w 0x37bc58e80250d06 0x16ec2db808b1d36 0xc5c46d402581a6 0x28c0a08050810f))) (q (q (w 0xd9a069c5d106ba 0x34c18a8d9d00ea 0x2c742cd84c30b3a 0x942db808b0d2e) (w 0x32c422982c280eb 0x5b401f8075014a 0x22c341850702ce 0x16dc74d80250b76)) (q (w 0xfc34084be807f 0x3a6a01fc0251d36 0x9601f80250782 0xaec0e082850335) (w 0xcc45258017192a 0x118c22c8465163e 0xfe2dd85b30b36 0xa0c11683b7002d)))) (q (q (q (w 0xa5a03ac59b0b3a 0x1b5a052c3a10306 0x16dc5ae40d38b3a 0x1744146823081ab) (w 0x3454150803f0b7e 0x12fc06583650cda 0x40c08381050212 0x121c045859d0246)) (q (w 0x9d406a85dd004a 0x1a5c2f486770b36 0xfe2db86930cea 0x12fc00080a50ff1) (w 0x1a2440e88d503ba 0x27d44e389e713e6 0xe340cc40a580a2 0x8ac1cc83c7012e))) (q (q (w 0x1841368ce70c2e 0x6c3cb84bf1a32 0x4b40cb80bf02de 0x1674052815d017a) (w 0x16ec2d984870116 0x35408585dd004a 0x17a433b859b04ea 0x16dc34986750d2e)) (q (w 0x12b2012c017007e 0x284405f810105ce 0x24b40a0822b047a 0x941ae80a300a2) (w 0x16dc34b85dd090e 0xabc5c1402581aa 0x7743f6403f8562 0x78440a40618fe2)))))))) (q (q (q (q (q (q (w 0xe02030c06103de 0xe0a04bc1830742 0x76410540a58742 0x35650e803a8197) (w 0xea06ec5c30671 0xc7c01d40df8636 0x41e33b803a8203 0xea091c67b0075)) (q (w 0x199c01d415d8cd2 0x62e335803a82cf 0xea0cbc5c30075 0x19542e24199934e) (w 0x766330803a8337 0xea0f7c6650075 0x19cc01d420b8cbe 0x8c626d803a845b))) (q (q (w 0xea12fc4dd0075 0xc9401d426b89be 0xa1633a803a8507 0xea143c3270075) (w 0x2af401d42b18df6 0xb0e598803a8577 0xea164cb3d0075 0x25cc01d42d196c2)) (q (w 0xb6e557803a85af 0xea172cac70075 0x2e7401d43078af6 0xc5e584803a8617) (w 0xea18dcc1d0075 0x31ec01d431f98e2 0xae015803a864b 0xea193cb6d0075)))) (q (q (q (w 0x2c9c01d40b7816e 0xd366f0803a8663 0xea1aecaab0075 0x371401d435f9796) (w 0xd9e699803a86c3 0xea1b6ce1b0075 0x32cc01d437f88e2 0xe0e5d1803a8703)) (q (w 0xea1c6ca030075 0x2c8c01d438f935a 0xf064d5803a877f 0xea1e2cb650075) (w 0x3a7c01d43c78c16 0xfde20d803a87e3 0xea039c0730075 0x10ac01d43ff88c2))) (q (q (w 0x10163cb803a8803 0xea203c8bb0075 0x279401d44099432 0x1046331803a8817) (w 0xea20aca9f0075 0x28f401d427584ea 0x106e513803a8833 0xea20fcb070075)) (q (w 0xe8c01d4421993e 0xde61bc803a8747 0xea1acc3590075 0x2e3401d44239a3a) (w 0x10ae41e803a884b 0xea1a1c3430075 0x67401d43df87be 0x1f603e803a833b))))) (q (q (q (q (w 0x2d207ec0fd0075 0x2ec01d40b58caa 0x71e0e3803a8177 0xea216c6130075) (w 0x3cc01d4439955a 0x8e011803a81e7 0xe1a221cb0d0075 0xa6401d43878caa)) (q (w 0xa96152803a8533 0xea088c1110075 0x54401d42038406 0x1116262803a82a3) (w 0xea187c30f0075 0xe2401d43398672 0x44e089803a8713 0xea0ddc1bb0075))) (q (q (w 0x2f401d43a98752 0xc4e189803a817b 0xea1adc35b0075 0x3ec01d40c5818a) (w 0x36606c803a81f7 0xea03fc07f0075 0x35c01d40db81b6 0x56e0ad803a81af)) (q (w 0xea00bc0170075 0x1b401d417782ee 0x1d603a803a80db 0x23aa01dc0dd0075) (w 0x7d451f40dd9336 0x114e3ef869e88a3 0x11564648cfb1a61 0x8ba22cc49f1bc9)))) (q (q (q (w 0x148456c41f183e2 0x283c462422f8652 0x231222ec08b08b7 0x117e40e885f03ba) (w 0x20fc46281d710bd 0x14b427785bc83af 0x4840da805c88c3 0x4862ce845a80bb)) (q (w 0x3940dac08308c1 0x14d40b540e58086 0xbe405c800f028a 0x6d407644618086) (w 0x394021812108c2 0x7440eb845b004a 0x14b402e8164836b 0x1344076405d8106))) (q (q (w 0xb4018802f00ba 0x74402180e5036a 0xddc22d802503ae 0x230c50380b8805b) (w 0x1a3c38d8a4103b2 0x184421382b517ae 0x318446980450bce 0x14d434285bd01aa)) (q (w 0xc1415782b3010a 0x23640e8863704ee 0x233401288c908ba 0xb7401680510b36) (w 0x22a461681d706ee 0xc6a017c45b0242 0x17602885350d0a 0x235417f80e598d6)))))) (q (q (q (w 0xddc016845b005e 0xbc17a80e4805f 0xbe1bb802d08b6 0x12e202ec05d08b5) (w 0x204076804518c2 0xddc017805d18d6 0x74422d8025005a 0x3f2016c45f03ae)) (q (w 0x35bc630402f832e 0x940fc80458b7a 0x25bc5f8800080bb 0x16fc469898d0f6a) (w 0x31ac20c88d50076 0xbe417a82fd118a 0x2334028802d05ba 0x48655389f881cb))) (q (q (w 0x20c0728adf13be 0x14d42988a950a56 0x232401281f900ba 0x22c46c859b0b3a) (w 0xcc414e862e80bb 0x325c0748223035e 0x2a542d8808315be 0x22c0fc85350a62)) (w 0x1142cd80250b3a 0x22c02503f2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,562999987039322144),(1,13893034119),(2,102816619585687),(3,71946493676246668789299004826024402958),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,15033811097),(11,15100772466),(12,239478555724302879372056982676053456799775627191435274),(13,119859250946183),(14,2535548817783202240660741470543901),(15,708186330525489717430808944659),(16,16174940333),(17,513446095272419373),(18,1843409),(20,1135009371148263485),(21,1099007516862759026),(22,12214255649),(23,134156190982258),(25,134702725259445),(28,708177872841491408119566884896),(29,15772065906),(30,37782510941182860168790047),(31,544757696995631995089851752600),(34,1013406683718885490),(35,954875282531164297),(38,579412157421000061594535968782),(39,1135009922716950667),(40,1491030),(41,23879015370789649801011222),(42,26296239735153108550098962),(43,14508844018487257410486286),(44,123616354638624696568184866),(45,16174678168),(46,68008792756381977538347062),(47,5608458770086332391440),(48,83572547919905),(49,12281446446),(52,1080987069696835665),(54,7651205153),(55,15033630753),(57,129206173671538),(58,9039963065737721258098),(61,9298240006267967332527),(62,1022417732271136882),(63,10469916705),(66,98967926169768),(67,102265050890273),(68,139104597450987),(69,2072801),(71,8633724794875492786192),(72,465519862336850895076083253388),(73,19647258389713345988214801),(75,94905288935630121780789279),(77,14955417426364607916704153666395979791),(78,9335133493863080403058),(81,1523798),(82,11585118263981107396634),(85,12765556771658043711519),(88,12550856879),(90,138554035830899),(91,1098981675721973874),(93,132506252058738),(94,1017933375104016498),(95,1425454),(97,76472638611309126447677608),(98,8892389109851523498098),(99,102815746965565),(100,704545),(101,309519165923789306921090277405),(102,12987070831177367224352),(103,113259898847265),(104,12215058455),(105,123707139129512),(106,129758144053362),(107,8301859054578571665423),(108,1085486271412109426),(109,10469916736),(110,1080966175620202557),(111,100617462112370),(112,10469924892),(113,111225787599529898595065903),(115,942144),(120,810742502202146832),(121,6936818045460558168178),(122,16980516894),(123,851283145185796182),(124,3579078226246335963158),(125,16979927154),(126,134155587002482),(127,12322933991431280402446),(128,102816485367922),(131,16443154546),(133,16107970638),(136,139098623991922),(137,626464158805286995980201558130),(138,14161469587),(139,136125575894832257351907518491613175422997),(140,16174915760),(144,977394380582494342),(145,139104664068210),(146,72543814246047864993816657),(150,8338856165106819391661),(152,86447494099214436525146126),(153,131953543487632),(154,7637758287066455728262),(155,9298240006267967348906),(156,132503232151720),(158,932354536085250214),(160,12550856870),(163,120408805621913),(164,5760432135305116150217077826986007),(167,871610736541905742518072639502),(168,71032435610613343495209074),(169,1843401),(170,15033884736),(171,13892272158),(172,6040436766),(173,8892389117548171845746),(174,134155586650226),(175,1135039055814598703),(176,139101979648157),(177,50780788071051228687237254),(179,134155586912370),(180,10551929455767118389273),(187,824254948807950366),(188,8301958157414907936913),(190,10552618576337484054640),(192,16175087822),(194,8707791041077680152606),(197,134154512908402),(203,15772442738),(204,842271545871089778),(205,15705333875),(206,9298244509314483101810),(207,123155772473377),(208,262473513392659557448776220682),(209,12765709902292852555850),(211,19647221500728248306376718),(212,6899906540717217112215),(213,96768768680078),(214,12483739706),(216,113811198918791),(217,1000285777286411091199117246489),(219,15704965226),(221,8338910206652945940594),(227,9335101964819008807026),(231,129205905178738),(233,986391134678147211),(234,34155991763780352531103776),(236,134705409581170),(241,842269349196734603),(244,1008926173567262863),(247,124808731189362),(248,1008889885924794401),(253,29231147873723330936595397665455919958160799113222),(257,76473561182717035448541298),(258,134702188298408),(259,1134986279256711183),(260,8633913992795529773222),(261,134705409843314),(262,91819019944070),(263,94018043199622),(264,98416089710726),(265,124804368777350),(266,7637758287067730985106),(267,842273747041968275),(268,309519165923789306371334471709),(269,14905419600110310195234),(270,1012665177679264893948108488729),(271,95117554827398),(272,111225787599529899735916561),(276,26296350451642499535708185),(278,16980549746),(279,240186664709775253519741476889),(280,120410819158130),(282,842273747176317063),(284,27808651527870649867649038),(285,14698266777),(289,1017922379652120710),(290,13577312604387052888081),(291,708163969013839111175342243872),(292,41875428490876228158232383763681501216),(293,102816619511955),(295,11806208973589243486237),(296,123155503128600),(297,5111761497232397935731046902661150),(298,104576031409769848825667615),(299,71333523232276441975726225),(301,129207784546445),(303,117112149532786),(306,1646745),(308,1491059),(309,120410684416114),(310,8670987648018525937810),(311,103916131229862),(314,981883686357368946),(316,7600878292668978028559),(320,9334894775043940892811),(321,102816619585650),(322,16443416690),(323,100617327632498),(326,8633913992245639692430),(327,837765199746654346),(328,113261912186958),(329,70729023428980979902242951),(331,34155069282443883503108113),(332,1080987620459036702),(333,5111746641952664570096724385988622),(335,52174511276858908223245567086349860904),(336,113259563843727),(337,9298212975317508284491),(338,139102986281074),(341,6491079201772003606569015998365721),(344,118758799892594),(348,1080943079768596510),(349,1017928977057505394),(351,8634125667475641458857),(352,15100985422),(353,139104060407922),(355,124258102993071),(356,115461003321458),(358,810745251450986638),(359,96218610016391),(360,132506252386418),(362,1835072),(363,129208187142258),(365,124259646742642),(369,8855491099955487432747),(370,124259109585010),(372,124258908258418),(374,554651545017806305681208377480),(376,8633913994994620162217),(385,708169407630230618701450911766),(387,1139540462795399282),(388,106695673137442950270910544),(389,129758144315506),(391,1139531664151781490),(392,3189142692455342283396361881810283811928391690),(393,132503433502834),(394,1058470170803470504),(395,1099002568523808882),(396,1085495068377948360),(397,14496997490),(398,15571099852),(399,124259378307186),(400,1017927327051800742),(402,129207180632178),(403,9298240006266491060338),(404,86441406191725022686732313),(405,837769598330101906),(406,1139539910891774106),(407,1135009371148230714),(408,1058473469606953074),(409,132505111224489),(410,2312459641490674747247342876098591),(412,129207784349810),(413,8670987641970541060266),(414,8670951612624034693288),(415,8276094665860160089353458796740640),(416,123709890822174),(417,115461405974642),(420,4462655047742850250367179798225035),(422,102816619225202),(423,1139545407443238998),(425,16980549719),(426,986388934245441670),(427,12986944724889504055321),(428,102816619552882),(429,1058459173270896754),(430,1099002566443196530),(431,102816619479154),(432,102816619503730),(435,139104060145778),(437,708148856186422557187770679327),(438,16980443250),(439,792726998207422479),(440,96720817586443807652839453),(444,1058469620040982642),(446,7674696810111240904840),(447,115461271756914),(448,8338874179505261527154),(449,1139540462795292786),(450,12550856873),(451,12282282099),(452,6752319058083110690832),(453,67706708789828975386042382),(454,16980312178),(455,139100838666354),(459,995415378242396298),(461,810744151738220686),(465,8043622689883399733362),(468,129207180558450),(469,12550856839),(470,132506319437997),(472,1085495065290580110),(474,136129065463146919049809389030130734678022),(477,1135039612953428139),(479,124257096343666),(480,1017933374499733618),(482,1032495794575179479632694444058),(483,139103992987762),(484,8707921672960839467182),(485,8560190070743832584337),(486,139100704661673),(494,1044959370579157166),(495,16174719090),(496,14794739153262386675778),(501,139102315233394),(502,100617394946216),(503,10551803340134145040398),(504,129204361699442),(506,842266599142613106),(507,1139540462795112562),(509,27506087995559712257204238),(510,1139514622124294298),(511,9335133493863080435826),(512,1017933924591100018),(514,124255217016946),(515,6936818041062914310258),(516,846779546564911218),(517,6936818045460960821362),(520,1058461923124076658),(522,842273747041992818),(525,139103791939698),(527,9335137989767737180274),(528,124257364779122),(529,129208186880114),(530,129206374973554),(532,977393279460065414),(533,846779546565034098),(534,1032495794575179479080858001434),(535,118759538204838),(539,1080987066072694873),(540,102816619348082),(544,111225787599529900205940815),(545,124259109847154),(546,1139509673315336306),(548,10551974491763392094230),(550,20771479611373918284407259527203119136),(552,542279700448223087761007190156),(553,1855551773738893372),(554,4726356097054833870585037398130720),(555,1058470171138973835),(556,18777373921608059924054163248659177506),(572,83569393541151),(581,7564079388915934544008),(595,842259452384034902),(596,132505379938511),(602,1085497266461343889),(605,279803768576604364068803043350),(614,15975704588691050037280),(617,9298086840441269624910),(619,66498779342142890883367052),(625,1134990677303369817),(628,1058442131310518414),(629,1139543211574255789),(641,9298140900131283918875),(660,76473413581743948392005805),(678,98967590600871),(683,708167596529302768272017711126),(710,76169927396920719559073873),(711,6936818045460759527558),(715,1053965468308422745),(716,10551893420373029634070),(722,837753100084912186),(723,1562802403186245712),(730,11584825526706189361181),(736,702645111263797276),(751,5801155429879026014521381324292113),(753,5756068766866727477337),(757,132505379938449),(758,138554573168781),(760,16175161569),(766,1044948376603779238),(789,132505379643537),(797,896306371543924372040243961903),(803,29319808824921777947009053),(809,4612122915974116999197),(811,14497251532),(812,4612203982417885093917),(813,1008923428546789520),(824,1675403390463148084),(865,14942159955973048975366),(867,15089887040847405711394),(868,14228750489),(870,3514655),(871,3547451),(875,113261778665640),(878,842273747645841542),(879,942110),(880,1139541010403442861),(882,3547417),(883,14206428078128464511811598),(886,3416349),(887,98416492470406),(888,1053962164874338334),(894,3547423),(899,219909976670262),(912,810742502202212376),(915,76471457997153916479946886),(917,29319845686869884500394006),(920,657601420891791393),(921,62871558931738411075223692),(922,1974361),(924,100617126535334),(926,16175169744),(929,80273610948675),(935,14647165200672710262850),(940,14942313105852063088706),(941,15052993570294320398402),(943,6936818045462168944774),(950,3481935),(951,3514703),(954,4746311655727807407251948566659086),(956,3449175),(959,1711436585126142012),(960,11584848044703789326362),(961,13356005721448725102666),(962,27808651527885493341773846),(964,3514715),(974,15791237168294584082458),(982,12282364079),(993,1139543212648267957),(1006,11806208973589243494429),(1008,3416445),(1009,100065759387672),(1010,55012581810496695578968118),(1018,9298001285247925452954),(1019,16376406177),(1024,15680241426590918516753),(1036,132506252378321),(1037,134155653800114),(1069,9335110961021469434012),(1084,30908242657111673064529238687224348704),(1085,12282380423),(1087,819735405792378934),(1090,5756032712776511356943),(1096,98967590600790),(1098,1085463728604979342),(1100,1008886590141939808),(1107,1135006073687965820),(1118,15168299209),(1120,1999017),(1149,10470228001),(1198,8892339563107655745680),(1199,12322934001327489499206),(1200,14832836817),(1201,3383583),(1202,10588994084000791724064),(1206,10551947470165694996502),(1207,3547457),(1210,3383599),(1211,12986944725439260139551),(1212,9335061411529963667552),(1216,2892091),(1217,1080943081916342302),(1218,309519165923766794971609792538),(1219,1080992561818869790),(1220,139103053766856),(1221,116562259992721),(1222,109412398870107956041179215),(1223,1058448728514674830),(1225,100617059246215),(1226,1008927827197239452),(1227,11806425149669892284448),(1230,1080977166776803358),(1231,12282380311),(1240,19647258443765338347929626),(1241,11806740428032691372064),(1242,14508844000472858901004302),(1245,19647258394216945615552526),(1247,3121505),(1248,134156593594569),(1249,80273610948694),(1250,134155452784792),(1251,16912924796),(1252,3514721),(1257,29319698112943135964528654),(1263,96768768483463),(1264,3416379),(1267,14631223386),(1268,1134987379708313724),(1272,1022419930287661190),(1273,1491008),(1274,1490974),(1276,13288988841),(1278,896344759624742092240539213854),(1282,842272097640358027),(1291,123157516910679),(1293,824254950485975175),(1296,1508759207657734176),(1297,3416411),(1298,138554102481008),(1301,842269349196906635),(1304,127556637876399),(1305,100617059385486),(1308,16980312245),(1314,132505715417264),(1315,3481969),(1316,1135030266030686301),(1319,3383659),(1321,10551893412126692392977),(1325,122406174417886809864421391),(1335,129207784136843),(1339,103915594293390),(1341,14508844000472858901004305),(1343,3416427),(1344,309512515282083774287235506190),(1347,12281323566),(1348,1080959577744744497),(1351,13577366650333239574576),(1352,702630265642000443),(1354,15101272268),(1357,453113559839192391425502478367),(1358,14496964777),(1364,29319845722916825407553568),(1373,10551929440923711389721),(1375,1139543211641364653),(1383,16174940336),(1385,13577312602189237706800),(1391,515043509127709532471063355532),(1394,842269349196734606),(1397,29319698112917294823981078),(1399,132506319249577),(1401,4612122915974116933661),(1404,72842392754699580916334624),(1405,9335137989768072790221),(1410,23879015370781403396653070),(1415,1135039612953690313),(1420,10551929453568162258970),(1421,1292583126337929242),(1422,1769641),(1424,15168102569),(1431,16376537304),(1441,8707921672962785788108),(1442,12282175623),(1444,9335151511563212128460),(1451,12282151047),(1454,1974488),(1457,1441249191900184608),(1459,123314123386407213708361757),(1461,27808651527870649867649046),(1464,792729753094414482),(1467,1445724207648178236),(1473,544757697290793403921059741836),(1475,29319845722916825407553565),(1476,139103053611165),(1481,14020088509751939129436),(1487,12282306710),(1494,1058462474557808840),(1499,15168250022),(1501,29319845722916825340444701),(1503,1139543212648243401),(1506,29319845736439718850330655),(1511,121510733349021),(1515,1044959370579132584),(1516,1139544862318362829),(1519,1085496717980852429),(1523,127558517203150),(1524,14564294809),(1527,11806479192865622130720),(1528,11806479192865622065184),(1530,16980443317),(1533,139102986395829),(1536,842273747780214938),(1539,16175005865),(1541,8670987639222433071242),(1549,72842392754699580916326432),(1555,1135039612953764041),(1558,927841582420713487),(1559,1288112508703596558),(1563,10551929453568162258958),(1565,1999089),(1572,102266795909178),(1573,11806208973588706623517),(1575,14020088505352482938909),(1579,123615100291544634567647238),(1584,123709890822301),(1586,11806208973589042167833),(1588,102816485294234),(1589,819754099772031030),(1596,1058449279075868826),(1599,119861331779730),(1601,8633913992245169733770),(1603,127558516859049),(1604,1589821252104241226),(1606,8670987648019868237962),(1613,1085496717980573866),(1627,12282355862),(1629,788210208669253766),(1632,11806208973588706598929),(1635,119310502117542),(1637,16376463449),(1640,15167774855),(1646,132506990543049),(1647,129207784546474),(1650,134702456807590),(1651,113259361722383),(1654,15033565217),(1656,1139543210835968173),(1657,927843788289327131),(1658,1139543211641249949),(1659,15033172023),(1660,12987070831177165439005),(1663,113253993013263),(1668,846779546095444141),(1669,98967590600734),(1671,824256600088977543),(1674,102816283992218),(1676,124258639724678),(1679,121510666330258),(1680,6862977020473640075402),(1681,1139539913509036205),(1682,1080977169931051089),(1684,1085495068646342832),(1686,702630267856855070),(1695,123709286932626),(1697,13355929156955920621615),(1698,96768768532615),(1703,9335151509912937783469),(1707,130303873360038),(1715,15168037033),(1718,8043735295270669844679),(1720,96768768655499),(1722,60150922525369571753476231),(1724,15771516958),(1725,128104850071694),(1726,1115127105272613118710286232465629873531076614),(1732,12987016787981637378080),(1735,67707852726712808970059920),(1736,123159866613912),(1738,9298086833846011830353),(1739,7600761199081552486428),(1744,13356005721448725102634),(1748,1103480874954039442),(1749,15570804917),(1751,1139532216458223769),(1753,12282380463),(1757,15033327712),(1759,981870491076845706),(1782,12282093703),(1783,1712329),(1786,842270998598623371),(1790,9298240006267967250602),(1792,102816619528342),(1794,8080516174183870578843),(1796,7651278878),(1797,1139513522210095258),(1798,120409946644614),(1808,1008905284121591904),(1810,102264782405655),(1818,12322780866295170981919),(1819,100066027823132),(1821,11806425149670160719904),(1826,23878056036510077672480790),(1837,130304410247341),(1845,123315045737123898500644930),(1850,846779546430816403),(1876,1085497267669303441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2083030 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39646983350001 0x31842f383dd032e 0x217c012802d0b7a 0x22a42ce80451192) (w 0x233404588d900ba 0x59602881f90b36 0x15c133842501c9 0x59429a8a9501a2)) (q (w 0x22a4616804505ba 0x232442f802d00ba 0x166c46680510b3a 0x144342808b11b2) (w 0x2fc41d08b76808b 0x19bc11688d90c22 0x166c466405d805a 0x217c1d082970306))) (q (q (w 0x39404588d881cb 0x232446280450ff2 0x39646188d50b3a 0xe8408c874516c5) (w 0x107c52988d912c6 0x2a5429580d118c2 0x1fe401685350a62 0x9a4464885f008a)) (q (w 0x39446188c516ba 0x446c40458b3a 0x1441bd802d0116 0x116022859b119a) (w 0x1ea068c15318c1 0x1a14064407b832e 0x54e2f3841a81cb 0xba20b2c40d198d)))) (q (q (q (w 0x2efc4e041098212 0x6be30d8383045a 0x21fa08cc2fd0231 0x1dfa0c4c189031a) (w 0x1e5452384410c22 0x2b3a0c6c7930fc2 0x35ec1cd41b585fa 0x36540f585aa83af)) (q (w 0x209a0f5c9471022 0xa2c0cd42778d0a 0x201a145ccbb1a32 0x2b3c034405f80be) (w 0x29144ae4297890e 0xace11e8386853b 0x49628c8b5d0249 0x240a15ac2ff00b5))) (q (q (w 0x2262014c0291522 0xc1667680a70e62 0x31fc27084f90d25 0x16aa087c10f0b3e) (w 0x262c24243779912 0x60c58d439b814e 0x24cc47283dd92da 0xa6014832e881b)) (q (w 0xcbe46683dd1185 0x10cc032873307d1 0x29e4c580a70736 0x208c416844d1041) (w 0x14842cb85a509c6 0x153c68f439b886e 0xb434480c88833 0x95e17a82568837))))) (q (q (q (q (w 0x241a11ac2350281 0x2f7c1d4441f8d12 0xf5c0554425832e 0xf5c0d140ab87b2) (w 0x7b451041a387b2 0x242c422895f092a 0xf542ad85790b06 0xf1c03d41ed87ae)) (q (w 0x10ce2cf890480f7 0x244c30781ed0585 0x23c41ed87830bea 0x242c4af876b14fe) (w 0x7b61ea83d70b36 0x2edc1f482310885 0x10d421e87430482 0x100459083bf062a))) (q (q (w 0x10cc0f6890d032e 0x7b6487841f118e 0x8ec411812f00a5 0x24141eb83d5115e) (w 0x7b448383130b3e 0x231c478886503ca 0x14e2cd890b083e 0xdda062c4250189)) (q (w 0x1d0a0f6c3d907ae 0x33d4009800d0022 0x15844898845061e 0x7cc0f6855b0abe) (w 0x20642f5890b0ffe 0x121c029890911e2 0xc94577861d0e7a 0x107c46381970752)))) (q (q (q (w 0x293c229400d96ba 0x22bc1d08d430cde 0xd8419988dd1876 0x1cf4010860f0272) (w 0x231c47883db07be 0x344868913083e 0x68c2af85a6801b 0x242c16888188027)) (q (w 0x244c00684870026 0x2d7428c80531212 0x342f0836c801b 0x4e18f8316801b) (w 0x11dc48580d710c9 0x1e0c3d9876f12be 0xf5c1ea8197121a 0x243c20f88c707b6))) (q (q (w 0x22c2d041a3801a 0x2f423781a31226 0x68e029841f118e 0xa0c1f5810f06c9) (w 0x68c20f88c7120a 0x7b4000891283db 0x42c485886503ca 0x242447889070346)) (q (w 0x68e1bd800d00a6 0x115c13a847f1a41 0xfc416383bf062a 0x320a0f6c23d032e) (w 0x420f9c1a30906 0x7cc0578a3304fa 0x8f41638b21077e 0x332a008c41f118e)))))) (q (q (q (q (q (w 0x37c0ec851703ae 0x32dc6d98779024e 0x99c13e85fb0f5e 0xf5c1ea80af1466) (w 0x107c46383d907b6 0xfec0f087fe815f 0x320c04680ad10ca 0x7b44868011015e)) (q (w 0x23c41ec83d7047a 0x68c46e80531212 0x46483841f118e 0x1e24057c0ab10c9) (w 0xf5c13885fb0f66 0x24240d188dd07b6 0xa1c17241d780a6 0x10ec218874307d2))) (q (q (w 0xefc45e8b21062a 0x22bc0eb890d032e 0x107c46380030022 0x99c0524011920a) (w 0x23c40458a331226 0x242c3c586cf0306 0x22bc006890f12be 0x2ac3c3876d1c6a)) (q (w 0x68c46e80531212 0x231c1eb83d50022 0x2ba006c865083e 0x23423b876b1446) (w 0xf5c1ea8011001a 0x68c46e80531212 0x343428906801b 0x461cf85b4801b)))) (q (q (q (w 0xd1c10280750655 0x9740cb802b0782 0x73c120800b05ae 0xe0420883c08057) (w 0xec19e4053832e 0xde4029800f02a2 0x9740cb82430b3a 0x14e01581cf05ae)) (q (w 0xa1c20281090385 0x1804107825b0792 0x302c646843f072e 0x106426b40a5817a) (w 0x7dc6d440ab9a7e 0x3182057c1c10386 0x2ac0b380af0bce 0x1940388c9b026e))) (q (q (w 0x29bc0dd83150a9a 0x22c00b80a5001e 0xb5c12e81970b3a 0x73c029823d0056) (w 0xb94143820c8057 0x65c66f831c80a7 0x65c66f83e9081e 0x70c00b40658056)) (q (w 0x13ec1ae85ed04da 0xe3409b825f0822 0x3541688443050a 0xb6c1728cdf0752) (w 0x2eb2032c19700ca 0x1a34198407187e6 0xac0cb8d6d02ce 0x2c01b8d74814b))))) (q (q (q (q (w 0x35b41fc807505d2 0xce458e8275062e 0x1d6052802b032e 0x65c0388b4307c6) (w 0x2d0a038c30b0056 0x65c03883e70b3a 0x56c16c8c0a80e3 0x2466880370c8a)) (q (w 0xf9401583f90662 0x22c1f383270b3a 0x65c03280710c02 0xa3a03ac075006f) (w 0x2f5c1e080bd001e 0xc5c12c82cb040a 0x2edc20783271a52 0x22c015819707c6))) (q (q (w 0x19403882ad0c02 0x167403a400f806e 0x16c432b400f801e 0xae16d80170b16) (w 0x2341b78c690599 0x1961d98e74806f 0x2d2038c5eb0c9d 0x196411c40758bd2)) (q (w 0x60c42180870ace 0x31a043c8db10c6 0xd8c1b483d10352 0xb740e589630e8a) (w 0xa244c782d3011a 0x29611e82bd00c6 0x8dc46081d906c5 0x108a055c9e71642)))) (q (q (q (w 0x77443540af8bd2 0x3182063c8f71052 0x14d434b85bd0bde 0x42601280d5802e) (w 0x20843fe81db10c5 0x1a24016406180c2 0x2e0c1e18141026f 0x16c42958a950106)) (q (w 0x88c1128259153a 0x18404580c903a2 0xc403b80b882a3 0x17bc20e80eb01da) (w 0xa142c58c61008e 0x167401286930b7a 0x19c1a481788063 0x3b407480410172))) (q (q (w 0x16c42958a950106 0x5c03081510062 0x1bc0e880250b3a 0x18416781208063) (w 0x106018806f0b3a 0x6e41f8840705e1 0x162c167804701da 0x5c2de8a9d00c2)) (q (w 0xa1411281d1004a 0xc4020806f0d26 0x7a418280b28063 0x546b882d91a8a) (w 0x5b40b581030212 0xac434b826304c2 0x10601881d10446 0x10c056898b01d5))))))) (q (q (q (q (q (q (w 0x7442d08ced05f2 0x1042978535002a 0x71c15f40318062 0xdb4297831704c2) (w 0x2352020c38d045a 0xb540db800100ba 0x36cc02889c70d12 0x9843488d6703b2)) (q (w 0xc405582dd05f6 0x8cc09e89f88087 0x5402080430b42 0x10e4c182528083) (w 0x10600a83f10081 0x9400b81f701a9 0x17f42ec40418082 0x112023c5e9046e))) (q (q (w 0x5c02380510d12 0x104c66e405d8b3a 0xa145c9853911aa 0x1a4431988d30cde) (w 0x1e4c3f085e90752 0x233c46c855f019a 0x1a246c885190446 0x10401880ab00a2)) (q (w 0x10a2018c0fb00ba 0x2e7c0018363021a 0x1746c88047046e 0xc658e80310082) (w 0x1f72020c9bf0d39 0x111c1f4406783ce 0xecc1db827480ef 0x260406640ab8816)))) (q (q (q (w 0xb8c1cd8949053e 0x8c3d680bf1c76 0x2fbc5f882dd049a 0xe841bd85a306a2) (w 0x1f844c386a28173 0x2f1460d80b90e8e 0xb54036855f0742 0x28c34c80b98b46)) (q (w 0x33461d88ea819b 0x157c350866f1366 0x25bc2d1815503e2 0x3363c987e10f36) (w 0x28c06683a10001 0x3362d1815503e2 0xe6420483a30855 0x345403e40d58a76))) (q (q (w 0x3541e2816f06be 0x1e4c0668283017a 0xf8203ec55f0a76 0x24a438388270a4a) (w 0x2e400040cd801a 0x100c1a88699019a 0x121c06c84370936 0x16a428c853b0062)) (q (w 0x5540f8807d0b56 0x69a03ec55f0b46 0x8f4031873905ba 0x5415e8689119e) (w 0x213447280950146 0x167c48c880710da 0x4447940b98b36 0x49c4648365061a))))) (q (q (q (q (w 0x1bf436784491632 0x35639a85ac819b 0x156c5ae8afb17d1 0x1cd467c85a91246) (w 0x35642380d5090e 0x134c074c6850719 0x1a42d685ab0a32 0x33cc066879b01aa)) (q (w 0x14ec0ac88df108e 0x166c0cf80a30b3e 0x221469640cd8172 0x11d406ac2070ae2) (w 0x16ac28c80e90a16 0x67c2cf80690b5a 0x53a075c7710b36 0x3542c680ed8ee2))) (q (q (w 0xe345ec8be88207 0x156c0818685045a 0x3ac2cd819f0b3e 0x40e05180b9019a) (w 0x28e407882f719e1 0x1a1433840f1980e 0xe9400e86a1066e 0x1d643e680f103d6)) (q (w 0x1fec3f887f31012 0x121c6cb84970912 0x16ac28c851f0a36 0x1fa407581030b52) (w 0x540cf80a30b3e 0x3406680b90b36 0x49c1b2827881d7 0x11241f7830d1632)))) (q (q (q (w 0x1fcc404801d02ea 0x125c6ca87fb0fe2 0x16b200ec00d1b2e 0x20e40e5817f0622) (w 0x34b42b6884f1082 0x16ac06a81310ae2 0x67c051859f003a 0x1bf406680b90b36)) (q (w 0x3a200ec00d01d6 0x67c05185ad0a32 0x35600e80b90b36 0x14dc5f4898915f5) (w 0x121c692849701e2 0x542cf801d01aa 0x7606680b90b36 0xd943fe830d0021))) (q (q (w 0xfbc58c812704f2 0x1fc43f781750892 0x32dc46140118ff6 0x294c61b83ef024e) (w 0xb7466040d5812a 0x27d415e80630f5a 0x354430859b002a 0x444b780cd002a)) (q (w 0x743cd86fd0d9e 0x28c2cd819f0172 0x32dc41f40d58b3e 0x2545298c37024e) (w 0x1b3c00880d5106e 0x33400e879b0dfa 0x28c2cf80150172 0x20da008c59b033e)))))) (q (q (q (q (q (w 0xfbc712401d8bbe 0x16a05cc09514a6 0x218c66082b905ba 0x14842d6879b12de) (w 0x21b44308815092e 0x167c123801d0172 0x166c008819f0146 0x205424b8356803b)) (q (w 0x250a05cc86d02b2 0xe2c16e82f300b6 0x28c04a835711f2 0xbbc08b81a4819b) (w 0x330463280c105d6 0x1d1437a86ed073e 0x23e4060c00d12c6 0x225c49f88e502ea))) (q (q (w 0x33424b8493091a 0x3b2066c9630f22 0x254066882b092e 0x258c3c880b90dfa) (w 0x28c0cf8011003a 0x23ca05cc53b0b36 0xd5c24e84a10182 0x246c44588df19e6)) (q (w 0x167c05c8919104a 0x442cd819f0146 0x2e600e89630f22 0x21346cb83571025) (w 0x744b187910172 0x166c0cf80a30b3e 0x2d8c14b401d8022 0x258c3a287fd073e)))) (q (q (q (w 0x5d4097816915d6 0x1fb43fd87f10fde 0x4400e880700be 0x28c2cd859f033e) (w 0xc045fa8138803b 0x17e0108acf0bc2 0x8a41e8837500b1 0x240a02cc24f18ca)) (q (w 0x2b3c16e802907a2 0x37402c40b980be 0x25245b388d502aa 0x742cd80b9113a) (w 0x1d142478495090e 0x258c3c88cf90b52 0x16600680a30d12 0x167c4ce80f510ed))) (q (q (w 0x23ac02f88ee8173 0x1e4467c80b900b2 0x1254243801d12c6 0xca40da80be80b3) (w 0x218a02fc0a310c2 0x183c0c282dd170e 0xe943c987e1189e 0x5a405c857119f2)) (q (w 0x167c02c817d00be 0x1254243801d0146 0x21440d7802880b3 0x15c13889bb0d0a) (w 0xbf442180bf0142 0x214c0978acf05ba 0x28c02c88371082 0xa624a8487003a))))) (q (q (q (q (w 0x20d42ad87c3105d 0x2bcc5dd89b104e2 0x208405f8721073e 0xb7417e830105fe) (w 0x20c40ba8acf00b3 0xa440f8813102a 0xa600e8487092a 0xdbc13387811041)) (q (w 0x20540ba83ef00b2 0x16600e881f1026 0x16c16e8c4b10c5 0x1e6c37e896f02d2) (w 0xf2c62440b98b5a 0x130405f85e105fa 0x28c430805f045e 0x1bf43678059003a))) (q (q (w 0x17e01485ad0f36 0x23444a823d1c6d 0x4bc11781cd017e 0x16402f80b9106e) (w 0x1b3c37e801d0146 0x16601485ad0f36 0xe7404f86c30365 0x5ec0bf8c650032)) (q (w 0x8bc03189b3039a 0x20e441f812f15d6 0x28c41b884f1082 0x1e6c37286fd12de) (w 0x55202fc00d0b5a 0x5a44fa80b986e2 0x641d38d7c8183 0x26cc0b88173013e)))) (q (q (q (w 0x230c57581cd02aa 0x239c43088811c4a 0x25bc2cd805f0182 0x1bf405186890dca) (w 0x17e00685ad0f36 0x207c40980b91039 0x1640be868900be 0x16b43cd896f0dfa)) (q (w 0xa6051859b0052 0x16634b825d0281 0xa7a027c04f0db9 0x1b3c1e883cf049a) (w 0x343a7405f92de 0x30600687588173 0x315a066c00d0eb5 0x3473540d5801a))) (q (q (w 0x3a6006844c81bb 0x26a075c00d14b5 0x34003409b801a 0x660068018800f) (w 0xcfa078c00d08b1 0x340fd40f5801a 0x3600683b48207 0x28a084c4a70145)) (q (w 0x89417840f781ee 0xfe113803e822f 0x822090c1df045d 0x48c10141318526) (w 0x20440498876827b 0x21e446a40939206 0x1a244f981b7138e 0x233a0a8c051029f)))))))) (q (q (q (q (q (q (q (w 0x230c41f88d90196 0x1a141ef40cb91a6 0x255c02380210272 0x28c4918487092a) (w 0xf4434280228273 0x27c1ba8103073a 0x1bf437281cd0032 0x2bac3cd817f12de)) (q (w 0x138c097813912ee 0x22944a68351106a 0x7941bd80a31246 0xa2c06f40199206) (w 0x1eb40a3813f010a 0x8f40238b45196e 0x30ba011c23b1466 0x8ec0118cb7011a))) (q (q (w 0x17745698a24810b 0xb7437c8a31148e 0x9943d680851c1a 0x248c481899303ca) (w 0x8ec2cd894710ee 0x229c0198c3a810b 0x121c4ab80470042 0x2c405f81210976)) (q (w 0x138c00c812f11de 0x271c0428479106a 0x167c49188771262 0x2c1200cc59b128e) (w 0x31fa042c2a30a06 0x40e18d82c9022a 0xedc1d98361114d 0x45603f834d0816)))) (q (q (q (w 0x57c25a8ea90b41 0x258c0c9874507a2 0x49c10b81c913d2 0x5bc049834d06ca) (w 0xaa415b82af0fea 0x240c1418227076e 0x1682049c399017e 0x62c0878019002e)) (q (w 0x8dc453834b0766 0x24c141835f06ca 0xd3407983648127 0x21dc1ac80930506) (w 0xdf40484093822a 0x6fa048c08103f2 0x1fdc43d85b1068a 0x6c1378ce5085e))) (q (q (w 0x261c02640f38b36 0x2004171404d8de2 0x26ec02b86f90712 0x42c544804d0aae) (w 0x3c05d85dd0492 0x24467380610bb2 0xd440938027006a 0x1674012808b0016)) (q (w 0x5c5a2859b0036 0x2fc11380a30d0a 0xda46f680091a42 0x2407980d28013) (w 0x1a1400b80310482 0x5a004c0a30b36 0x34c67f80f3010e 0x240c120804700c6))))) (q (q (q (q (w 0x166c47b859d0116 0x3c47e401b8012 0x1bd453f863b0d0a 0x8403188ff0b32) (w 0x20840c1812f0036 0x236c479886311ee 0x28c5a280091206 0x1674012859b0116)) (q (w 0x6e12083868013 0xe52004c3ab0011 0xf32013c2a7055e 0x13603a8035870a) (w 0x15e07f808f08ed 0x1a4a03ac09f01a9 0x21e02880a30066 0x20ac2718353104d))) (q (q (w 0x2047c5190d26 0x209c40a8091807a 0x944047882b1052 0x1e6c2668436813f) (w 0x3561d085ab1836 0x258c0e680750391 0x1cd421b89b30e8a 0x143c09280d501ba)) (q (w 0x20ac28f8817105a 0x20542cf8825104e 0x20841d0809f04a2 0x209c3f1881f011e) (w 0x63c2f1872a80eb 0x4943908d1502de 0x20ac413850f163a 0x94440a859f011e)))) (q (q (q (w 0xa0c28c831b013e 0x209c3f1807504ee 0x28c058805080eb 0xcb4084885a811f) (w 0x122c242409f8146 0x584401808d03fa 0xfa453d89b5090e 0x19f411585d303aa)) (q (w 0x1a5c34981410bba 0x28c04780bf05ce 0x1c9a06ac05111ea 0x35436f40dd940a) (w 0x27c0cd88bd0096 0x168400180871122 0x264162404b80a2 0x16ac24d800d04e6))) (q (q (w 0x1d143a589751392 0x12c095814d132e 0xb9c36f8929111e 0x10dc47a808f017e) (w 0xc04f859716ba 0x21c44885a100a2 0x3603a85210a32 0x22f4006855b0a51)) (q (w 0xc5ae809f0336 0x28c1dc80510b42 0x1d429080871122 0x42406e400d8a32) (w 0x138a025c0a300a2 0x5240e4400d801a 0x1d143a389630dda 0xebc57c84371366)))))) (q (q (q (q (q (w 0x34540b781090b82 0x168436f8003009e 0x1a6402888f50146 0x1d429089250abe) (w 0x14640438891001a 0xa02006c0750a42 0x145ab40998326 0x30c19180991386)) (q (w 0x3404388910772 0x28c271851900b2 0x1603a852100a2 0x34540c88193043d) (w 0x3561d5809f809e 0x224400680050d32 0x28c28c808700b2 0x36ec03a852100a2))) (q (q (w 0x1bd4155400581ca 0x17041d7842d0e8e 0x168443480030156 0x34540b788f50192) (w 0xa0c02c831b1122 0xe3427180a300a2 0x1d429089250a32 0x27e1a6809e801b)) (q (w 0x164448838d001a 0x148402880a30636 0x3600280750a32 0x251c363837517dd) (w 0x112c632838d019a 0x258c5b5840d0e8a 0x4bc4b681830a12 0x148c49f88970a32)))) (q (q (q (w 0x21b447289330a3a 0x146418d8e21052a 0x1449388f90062 0x30206ec00d00ea) (w 0x86c2f3828500ee 0xdd41b986970d26 0x25e4370836680ef 0x24cc00089268183)) (q (w 0x3884060894706f6 0x37414185190636 0x285c00680050062 0xa32060c00d124e) (w 0x2fc27480dd847a 0x7341948303011a 0x645f7874512c6 0x388414a8077071a))) (q (q (w 0x1428c831b11f2 0x1474291893f112e 0x21b4097859f1232 0x239449380750182) (w 0x33dc4678b1d001a 0x285a03ac00d0a32 0x249c1c68e21013e 0x1403a831b001a)) (q (w 0x285a002c5190182 0x146403a800500b2 0x16037800d124e 0xdd45f780670ae5) (w 0x2e463286c70f1a 0x258c2258745019a 0x4bc1ee896d0f0a 0x258c1b580be801b))))) (q (q (q (q (w 0x26cc4958745014a 0x28c010892d130a 0x23d442483af0ace 0x19e68a816f0212) (w 0x24c402c804f1122 0x21c492891510d2 0x22c01285190146 0x14004859b0b3a)) (q (w 0x16607282690d0a 0x1d600480ab002d 0x21e2cd80510146 0x142404287850001) (w 0x22c06b800f0a16 0x156c2cd805d010e 0x253a052c00500b2 0x1db4000825500ae))) (q (q (w 0x1bd437c80851446 0x3c0e6850b0a12 0x9428c80d701b2 0x166c02e80870116) (w 0x146405285bd03f2 0x1640028017004a 0x23cc284800c80af 0x15c48d888b11be)) (q (w 0x1474291859d0b46 0x9d414a8087025e 0x16402e85190636 0x732006c0050b36) (w 0x23dc06b807712ca 0x24d449e891711c6 0x9d414a800d1126 0x167404585190636)))) (q (q (q (w 0x21c097851d0a46 0x1402c859b00ba 0x6dc213832e801b 0x21c00786890a12) (w 0xb044f3859b00ba 0x174043812f001a 0x3600280590b36 0x291c0fc82450fe1)) (q (w 0x2fbc14c87490b7a 0x3c03b8873130e 0x2164437802501b2 0x218c00b859d10ce) (w 0x9d414a808b10ee 0x21842cd805d0636 0x14742918519001a 0x1402c805d010e))) (q (q (w 0x9d44f88d14801b 0xc6c14180bd002e 0x1de2cd805d0012 0x21c0458001138d) (w 0x29603b837b00ba 0x3403b859b13ce 0x3602c80050a32 0x1a2428780571039)) (q (w 0x20542cd8829104e 0x142ce800d104a 0x14640068829014a 0x3602c80050b36) (w 0x142400780d70ee9 0x33c06388db0b36 0x16f42ad80c90b3a 0x52c28c802503a2))))))) (q (q (q (q (q (q (w 0x77402c80050b36 0x340648137001a 0x9d4315829880af 0x16402e831b00c2) (w 0x15c1a083e50b36 0x9400681d10b7a 0x4da02bc0050a32 0x32402c805700ee)) (q (w 0x15e28c8005001a 0x3c06b8775103d 0x1424287802d00ee 0x156c06480590d12) (w 0x9400681d10b7a 0x20542cd88290a32 0x142ce8057104a 0x360938438800b))) (q (q (w 0x1e4463286c701e9 0x258c16f82e10e8a 0x4bc05083291376 0xff463c402d8742) (w 0x2fa02bc16f017e 0x2a1c54d40598976 0x391203bc3a1066a 0x36cc11580bf05ce)) (q (w 0x17c4052c92d0282 0x22c0288009009e 0x60405240b98146 0x2402780b90336) (w 0x14423785a10116 0x28142c740a58146 0x424600804d01ee 0xc49380f901c2)))) (q (q (q (w 0x14ec05289150b3a 0x1a140518051000a 0x13ac1a78088809b 0x1442cf80470146) (w 0x12ec02b8aea8113 0x14044892d092a 0x245402880470146 0x15e2cd89270b3e)) (q (w 0x1d7a044c59f0301 0x2fc0b7801b07fa 0x24b424a84bb15d6 0x1402b819b0112) (w 0x245402880470146 0x24942cd89270b3e 0x2d202bc685009a 0x28c0288c3b0066))) (q (q (w 0x24b2019c5e10d0a 0x504019823d00b2 0x1a140518051000a 0x166c48a892700ae) (w 0x1a1402689250b3e 0x2afc4ca83188067 0x17845fa88910096 0xd404580a316ba)) (q (w 0x3804028404d80a2 0x3ac0d940578146 0xe9c4b78007132e 0xb9c2d48aa90f36) (w 0x24b442480bf0ac2 0xc026804b011e 0x223c00289250b42 0xd414a82271252))))) (q (q (q (q (w 0x1e045892700a2 0x264061801b0db9 0x14401a83b9000e 0x15c11381290146) (w 0x1e3428033024e 0x94004804f00cd 0x28c02885a1122a 0xd9200dc9251262)) (q (w 0x28c0288003009e 0xd406a801a806b 0xcc0938057000e 0x1a1407380510146) (w 0x2fec33f89c4800f 0x2ac424401b8b36 0x249c2d080f90006 0x144928031010e))) (q (q (w 0x50a019c0a300a2 0x9ac6a78439046a 0xa0c11683eb07ee 0x1b9a01ac0510146) (w 0x99c1ac80bf0142 0xd9411581430496 0x28c14182350282 0xcc2cf891500a2)) (q (w 0x28c0198035013e 0x144051800d00a2 0x2714152400d800e 0x73a01ac22d0067) (w 0x10ec23e83e900a6 0x65c03988bd0862 0x874066404b8006 0x255c078849f07a6)))) (q (q (q (w 0x113c2ae8c650042 0x2bac5e28745090e 0xe428188ef12c6 0x1403e88a5129a) (w 0x12a201cc295025e 0x1360108c3b050a 0x2fc65b86ef1b65 0xc026893901d2)) (q (w 0x238c49b893d126a 0x250a01cc04b0072 0x258c3a2804d1366 0x23944a3896d0742) (w 0x9d401a80391266 0x4bc16a85a10206 0xe60038031001a 0x12e018810301a5))) (q (q (w 0x13614d85110109 0x1543ce80ef0285 0x60c04b8bf10742 0x278436680011502) (w 0x7344b187450dea 0xe844d94053825e 0x1d1402988e31272 0x14e09781cd12c6)) (q (w 0x18c46d863b11fd 0x13402988f711fa 0x35c0e686f514fe 0x3c02580bb0216) (w 0xe4045859d0012 0xe6006812f000e 0xe341f5811118fd 0x42d489328097)))))) (q (q (q (q (q (w 0x1e4402580931492 0x34540b78abb12c6 0x40c00182750156 0xc400680050b42) (w 0x1c01c828306f6 0x1c018803900ea 0x152420b81128073 0xc6c1648bf51b22)) (q (w 0x11a025c59b088a 0xcc025404d8b3e 0x12e2cd822d009a 0x41c1df80df1035) (w 0x110c32b404d87da 0x14e21a85530752 0xfa02ac19700e6 0x74100865b12c2))) (q (q (w 0xad4010805b16ba 0xb200ec59b0b3e 0x12ec475889d1292 0xa9c50d4057825e) (w 0x1eb46d9810d0286 0x3a448e405b996e 0x15c48d88df123e 0x1400e805b017e)) (q (w 0x220404d40578b3e 0x2fbc0e6801f11be 0x1e6c4b786fd0dca 0x194c097835715d6) (w 0x1c02a8056803f 0x2fa02bc019001a 0x734194808d01ba 0x250c4d9874512c6)))) (q (q (q (w 0x239402a83a1003a 0x4bc00380571232 0x642cd859f001a 0xb542cf8047009a) (w 0xe4003804b0b36 0x167c023804c80af 0xba41a6821280b7 0x34540c885550326)) (q (w 0xe402b828300b6 0xef41c74039800e 0x15c019827480af 0x20fc04889c7045a) (w 0x233400288cf01f2 0x5a02bc0310d12 0x30ec5a44045808a 0x232400280290b06))) (q (q (w 0xa61e3822d0b3e 0xa400d80fb18d5 0x15c1c68d91119e 0x1a2401c8045025e) (w 0x8b40198007001a 0x343448039008a 0x6346c4401b800e 0xe840028c3b11aa)) (q (w 0x232446789f31186 0x15c00d80190b3e 0x340978689008a 0x1c01d81b7020e) (w 0x179c6d540298072 0x155411883e90726 0xc6c1bf81011b22 0x1a2402280570052))))) (q (q (q (q (w 0x1c006812f0072 0x235411980588053 0x14e41d48c2702ca 0x1a4434b82851b22) (w 0x4bc2f488cf000a 0xdcc0d040338d12 0x7c02f817f06ea 0x12543cd818d15d6)) (q (w 0xe8401688d51b12 0x21f400288c3003a 0xa5429d88cf11a2 0x6c00c803318d6) (w 0x4bc02b859f1192 0xa400389f3008a 0x7601c800d0d12 0xad45ae8def1b1d))) (q (q (w 0x9c1b7401f8042 0x1bf40b7827b039a 0x12ec3cd8aeb017e 0x7c46a8d89092a) (w 0xa40198c6b003a 0x15c2cf88c90036 0x1a2401c8045119e 0x340978007000a)) (q (w 0x362ad82a4800f 0x17a40cb8be71639 0x66415783908037 0x7613d8a2b05a6) (w 0x6c0cb80530629 0x1c36f401b8b3e 0xa608189f4804f 0x18ec2df812d017d)))) (q (q (q (w 0x26cc3a28a4f13fa 0x27d4000837b0742 0x21dc433886310d2 0xa468580bb10e6) (w 0x382443585a10116 0x9c01880071af2 0xce2cd801e805b 0x20dc4308e5b04ad)) (q (w 0xebc1d087f1017e 0x291c4d9822101c6 0xd5c3cd879512de 0x21dc019899d10e6) (w 0x21b4023804d0096 0x27d44348e090b36 0x9c003802d10c6 0x1f401a8876805b))) (q (q (w 0x9d44fa8d7910da 0x55c2ce80310052 0x1c01680270b3e 0x4da013c0e5000f) (w 0xa601880c9009a 0x14c4295803f15bd 0x344016c0810b7a 0x23ec03080250052)) (q (w 0xc400381d100de 0x166c0374027804e 0x9dc003c007004e 0x209c08187e2804f) (w 0xd2019c007004e 0x24441a4035804e 0x9444158827006a 0xcc39080071052))))))))) (q (q (q (q (q (q (w 0x1c0138031102a 0x11c00f804c8067 0x7e01380330b3e 0xb7405f8d09103d) (w 0x2a3c07183990742 0x1e544b78a471366 0x20c424a8d890f36 0x20bc0258835003e)) (q (w 0x14023804d00aa 0x9c12888211056 0x1c019859f104a 0x1600388270fc6) (w 0x1a2400080771039 0x22c41a8829104e 0x20bc2ce8825102a 0x9c002859b001e))) (q (q (w 0x2e4a000c0071042 0x1a3c527866f0fbe 0x20c42df85e7131a 0x156c2d8802b18c2) (w 0x184014802d0176 0x3c417800103a2 0x22c41a8829004a 0x17400b859d104a)) (q (w 0x142cd8007004e 0x415980148003 0x37f419d400584d2 0x61c03240079a46) (w 0x1e13f8006801f 0x2e400fc04f133d 0x28c47a891510d2 0x14004859d0116)))) (q (q (q (w 0x16740c040278d0a 0x9e013819b000a 0x39c052801f0145 0x22c2cd86850dbe) (w 0x9c08580050012 0x160728269000a 0x1411e80df06c5 0x230c323883e8013)) (q (w 0x28c34489e7119e 0xa1c1538214803f 0xc46d987ad04ea 0x1400f823d0012) (w 0xf7a00fc001002a 0x11ec1d84027800a 0x1682010c0210bc2 0x4d4146401f803e))) (q (q (w 0x7b46d98cb704ea 0x8f400480030062 0x16840008015000a 0x48c01783fe8007) (w 0xa6002830f077a 0x8cc64382610641 0x140cb800704ea 0x9c0108274800f)) (q (w 0x320a010c0050062 0x4cc0fa81e9014e 0x1a442e785d10412 0x41c01d852f0026) (w 0x168401082270636 0x4e0008015000a 0xf45e2800d11b1 0x2e245f48152801b))))) (q (q (q (q (w 0x1400082a502c2 0x14344800c8057 0x4c13a8a1713ce 0xc0d680310146) (w 0x4da001c005003e 0x1c13a828d047a 0x28c00a80210026 0x33b40f4807f0b42)) (q (w 0x1401880030002 0x5400489f48007 0x272003c0030002 0x5dc3d68043055e) (w 0x342c4fa80051af2 0x400a8021000e 0xc4001886d0b42 0x1b44364007800a))) (q (q (w 0xe00280070006 0x542003c2fb022d 0xbf4038400d80d2 0x7e0ff81628027) (w 0x7a016c1b1080d 0xb7416c801f815a 0x4742e883991552 0x1a44524800b016e)) (q (w 0x4f4087851918fe 0xdfc210831b020e 0x36c03f80310006 0x5400285a10042) (w 0x7c53b400b8002 0xe446df8195020a 0x1a440ec8d151bea 0x9ec0d8801d0ba2)))) (q (q (q (w 0x142d0803104ea 0xc00080150016 0x1420283f4803b 0x51402482ec803f) (w 0xc413a827b003e 0xc0008015000a 0x7c0f48ae4803f 0x9ec0d8801d117a)) (q (w 0x2c42d0800b04ea 0xc40008003002a 0x31fc18d400b800a 0x3e002837f001e) (w 0xedc13d802d0b41 0x3c13a8001002a 0x1401880030016 0x540588a168017))) (q (q (w 0x2c49380030002 0x177434484548007 0x3e5798e368017 0x121c34480cb11a9) (w 0x9ac108807908da 0x59c0ae80fd0aa6 0xb7410481310ba2 0xe0c00c8987001e)) (q (w 0x2fa4348800b0c1e 0x41c01385190a6e 0x89c004803b0636 0x44051859f002a) (w 0x1406d807f0002 0xc1c009400b8006 0x400a80050c52 0xbd4002819d0006)))))) (q (q (q (q (q (w 0xa92007c001002a 0x14000838d1b5e 0x234c10c88d48027 0x1a2446488c3107e) (w 0x1eb400780130032 0x2c36b82f50036 0x44051859f002a 0xc002807f0002)) (q (w 0xb3c1ad82088017 0x14111823305f2 0xc2cf8001002a 0x540048a168027) (w 0x44009800b0146 0x285a00ec0030002 0x7471082f50f5a 0x5400880130016))) (q (q (w 0x2e05180030002 0x11440e285550685 0x1b400681f50106 0x14dc5f48029179e) (w 0x167c01d831b004e 0x24005811f0006 0x285c0028001002a 0x28c00080150012)) (q (w 0x16ac2438b0e8013 0x1562008c55b179e 0x8440f7835500d6 0x8c0a38bcf050e) (w 0x145a28265025a 0xc2cf8001002a 0x156c0208010803b 0x82c059806b0ab2)))) (q (q (q (w 0x2cbc5b8823f0cde 0xeec150860f1aae 0xbdc1d8864d053a 0x400a83ad0bc2) (w 0x1b400180190b3e 0x1b4006802b000a 0x1400e802b0036 0x167c00486d70016)) (q (w 0x2fa4184400d8006 0x42ad85810b56 0x29dc08d87e48023 0x125400881c1037a) (w 0x232446a81890c22 0x7d400a8689036e 0xc2cf80810002 0x3417a89df001e))) (q (q (w 0x5400d80a300da 0x7401580190002 0x2436b800b000a 0x7450b80030b3e) (w 0xc2cf80090dae 0x53a004c00b0146 0x17a4003836d00d2 0x4c67680af008e)) (q (w 0x5400280090466 0x28c001859f0002 0x1bf43c880ec800f 0x125c529809512c6) (w 0xaec2aa84148013 0x2e0028213041e 0x343c005813f0871 0x54002828303a6))))) (q (q (q (q (w 0x2d72005c0030002 0x54002807b018a 0x3600580030002 0x14434480090ff1) (w 0x3452004c0070016 0xbd40548e050332 0x1413d81e315ca 0x3e0018001002a)) (q (w 0x1418d8b1d18d5 0x16fc6d080188023 0x1421081011c16 0x31ac16681aa8027) (w 0xdc13380130037 0x1bf452781cd011a 0x2bac3cd879102de 0x46446a84951b12))) (q (q (w 0x3c008851917d2 0x400a8689036e 0x3400580510006 0x274a004c0070012) (w 0x125c009c50f0a2a 0x7609d87f904f2 0x17740e384410031 0x1421081070d22)) (q (w 0x1e540468a470036 0x235424a8d890026 0x14642978be90232 0x234c00e800f0022) (w 0x400a80090276 0x2c02880030b3e 0x167c1488007001a 0x1c00580510006)))) (q (w 0x285c003800b13ea 0xe003800b00a2 0x1c001800b0835 0x161c2c586c88007) (w 0x7dc01285350b7a 0xc0008005002e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h79 h92 h95 h96 h97 h107 h114 h115 h119 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2083030 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3906,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z828 u79 79) u96 96),(R u34 Z1803 34),Z2736⟩,⟨⟨Z287,Z3985,Z287,Z287⟩,Z1057,(R u111 Z1999 111),(R u124 Z3007 124)⟩,⟨⟨(R u1 Z426 1),(R Z4076 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1227,(R u98 Z2158 98),Z3489⟩,⟨Z633,(R (R Z1470 u31 31) u61 61),Z2364,Z3730⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3925 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z903 82),Z1854,Z2787⟩,⟨⟨Z320,Z4011,Z320,Z320⟩,(R u18 Z1093 18),Z2029,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z498,Z4111,Z498,Z498⟩,Z1271,Z2230,Z3543⟩,⟨Z680,Z1504,(R u111 (R (R Z2430 u79 79) u107 107) 111),Z3774⟩⟩,⟨⟨⟨Z173,Z3945,Z173,Z173⟩,(R u115 Z963 115),(R Z1901 u97 97),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z369,Z4033,Z369,Z369⟩,(R Z1150 u31 31),Z2056,Z3323⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,(R u18 Z1306 18),(R (R Z2297 u47 47) u61 61),Z3603⟩,⟨Z721,(R Z1547 u96 96),(R Z2512 u51 51),Z3827⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3965 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1009 82),(R u98 Z1942 98),Z2947⟩,⟨⟨Z399,(R Z4054 u107 107),Z399,Z399⟩,Z1187,(R (R Z2112 u97 97) u107 107),Z3424⟩,⟨Z606,Z1381,Z2333,Z3651⟩,⟨Z785,(R u34 (R Z1729 u2 2) 34),(R u124 (R u115 Z2678 115) 124),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3910,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 (R u1 Z838 1) 18),(R u34 Z1814 34),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z296 u66 66),Z3991,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1064,Z2013,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨(R u65 Z441 65),Z4083,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1233 u96 96),(R u59 Z2173 59),Z3496⟩,⟨Z651,Z1479,Z2369,Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3930,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1867,Z2794⟩,⟨⟨Z332,Z4017,Z332,Z332⟩,(R u82 Z1107 82),Z2040,Z3222⟩,⟨⟨Z513,(R Z4116 u107 107),Z513,Z513⟩,Z1280,(R Z2247 u60 60),Z3572⟩,⟨Z695,Z1513,(R (R Z2458 u47 47) u64 64),Z3800⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3950 u107 107),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z972 18),(R u34 Z1906 34),Z2904⟩,⟨⟨Z380,Z4038,Z380,Z380⟩,(R (R Z1155 u31 31) u55 55),Z2060,Z3333⟩,⟨⟨Z569,Z4145,Z569,Z569⟩,(R u82 Z1331 82),(R u111 Z2303 111),Z3617⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1552 u96 96),(R u34 (R u18 Z2557 18) 34),Z3832⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3970 u79 79) u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1025,(R u98 Z1949 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z403,Z4060,Z403,Z403⟩,Z1192,(R u34 Z2122 34),Z3446⟩,⟨(R Z615 u92 92),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2341,Z3680⟩,⟨Z791,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u124 (R u115 Z2682 115) 124),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3917,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1829 98),Z2755⟩,⟨⟨Z305,(R Z3996 u107 107),Z305,Z305⟩,Z1072,Z2017,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4097,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1247,(R u59 Z2184 59),Z3517⟩,⟨Z663,(R (R Z1495 u95 95) u125 125),Z2375,Z3758⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,Z949,Z1881,(R Z2802 u114 114)⟩,⟨⟨Z345,Z4022,Z345,Z345⟩,(R u82 Z1114 82),Z2044,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z522,(R Z4123 u107 107),Z522,Z522⟩,Z1288,(R u124 Z2266 124),Z3585⟩,⟨Z706,Z1525,(R u111 Z2462 111),Z3806⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3956,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z983 18),(R u34 Z1917 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z387,Z4042,Z387,Z387⟩,(R Z1176 u95 95),Z2070,Z3341⟩,⟨⟨Z588,Z4159,Z588,Z588⟩,Z1341,Z2311,Z3632⟩,⟨Z777,(R (R Z1630 u31 31) u64 64),(R u115 Z2624 115),Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3976 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1038,(R (R Z1979 u47 47) u55 55),(R Z2989 u60 60)⟩,⟨⟨(R u1 Z408 1),(R Z4065 u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1200,(R u34 Z2132 34),Z3458⟩,⟨Z619,Z1400,Z2345,Z3688⟩,⟨Z796,(R Z1769 u51 51),Z2700,(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3921,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z894 18),(R u98 Z1840 98),Z2778⟩,⟨⟨Z314,Z4000,Z314,Z314⟩,(R u18 Z1081 18),Z2021,Z3177⟩,⟨⟨(R Z483 u2 2),Z4105,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1264,Z2223,Z3536⟩,⟨(R Z668 u79 79),Z1500,Z2379,Z3763⟩⟩,⟨⟨⟨Z139,Z3941,Z139,Z139⟩,(R u115 Z953 115),Z1892,Z2875⟩,⟨⟨(R Z352 u79 79),Z4026,(R Z352 u79 79),(R Z352 u79 79)⟩,(R u82 Z1121 82),Z2052,Z3317⟩,⟨⟨Z530,Z4129,Z530,Z530⟩,(R u18 Z1299 18),(R Z2271 u107 107),Z3594⟩,⟨Z717,Z1535,(R u111 Z2468 111),Z3816⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3961 u79 79),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z997 82),(R u98 Z1932 98),(R u59 Z2915 59)⟩,⟨⟨Z393,Z4049,Z393,Z393⟩,(R (R Z1180 u95 95) u119 119),Z2088,Z3385⟩,⟨⟨Z595,Z4166,Z595,Z595⟩,(R u59 Z1351 59),(R Z2327 u125 125),Z3639⟩,⟨Z781,(R u34 (R u1 Z1668 1) 34),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3861⟩⟩,⟨⟨⟨Z277,Z3981,Z277,Z277⟩,Z1048,(R u111 Z1986 111),Z2997⟩,⟨⟨(R u1 Z420 1),(R Z4070 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1214,(R u98 Z2151 98),Z3464⟩,⟨Z628,(R Z1418 u60 60),Z2358,Z3719⟩,⟨Z818,(R (R Z1794 u97 97) u107 107),(R (R Z2724 u55 55) u61 61),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3907 u107 107),(R u1 Z9 1),(R u1 Z9 1)⟩,Z830,(R u34 Z1810 34),Z2745⟩,⟨⟨Z288,Z3986,Z288,Z288⟩,Z1058,(R u111 Z2002 111),(R Z3016 u114 114)⟩,⟨⟨(R u65 Z434 65),(R Z4078 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1229 u96 96),(R u98 Z2160 98),Z3491⟩,⟨Z634,(R (R Z1471 u31 31) u61 61),Z2365,Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3926,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z906 82),Z1855,Z2788⟩,⟨⟨Z322,Z4012,Z322,Z322⟩,(R u18 Z1094 18),Z2031,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R Z509 u66 66),Z4113,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1273,Z2232,Z3553⟩,⟨Z681,Z1507,Z2435,Z3793⟩⟩,⟨⟨⟨Z184,(R Z3946 u96 96),Z184,Z184⟩,Z964,(R Z1903 u97 97),Z2897⟩,⟨⟨Z374,Z4034,Z374,Z374⟩,(R (R Z1151 u31 31) u55 55),Z2057,Z3325⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4137,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨Z722,(R Z1548 u96 96),(R u115 Z2525 115),Z3829⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3966 u79 79) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1012 82),(R u98 Z1943 98),Z2948⟩,⟨⟨Z400,Z4055,Z400,Z400⟩,Z1189,(R (R Z2114 u97 97) u107 107),Z3427⟩,⟨(R Z612 u92 92),(R (R (R Z1389 u92 92) u95 95) u123 123),Z2335,Z3661⟩,⟨Z786,(R u98 Z1735 98),(R u115 Z2679 115),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1826 98),(R Z2751 u125 125)⟩,⟨⟨(R Z298 u66 66),Z3993,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1065,Z2014,(R (R u59 (R Z3042 u51 51) 59) u60 60)⟩,⟨⟨(R u65 Z443 65),Z4085,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1234 u96 96),(R u59 Z2178 59),Z3498⟩,⟨Z652,Z1481,Z2370,Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3931,(R u65 Z118 65),(R u65 Z118 65)⟩,Z917,Z1874,Z2795⟩,⟨⟨Z333,Z4018,Z333,Z333⟩,(R u82 Z1108 82),Z2041,Z3223⟩,⟨⟨Z517,(R Z4119 u107 107),Z517,Z517⟩,Z1282,(R u124 Z2261 124),Z3575⟩,⟨Z701,Z1514,(R (R Z2459 u47 47) u64 64),Z3801⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3951,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z974 18),(R u34 Z1910 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z381,(R Z4039 u107 107),Z381,Z381⟩,Z1156,Z2064,Z3335⟩,⟨⟨Z572,Z4147,Z572,Z572⟩,(R u82 Z1332 82),(R u111 Z2304 111),Z3618⟩,⟨(R (R Z748 u31 31) u47 47),Z1617,(R u34 (R u18 Z2560 18) 34),Z3847⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3971 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1027,(R u98 Z1950 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z404,Z4061,Z404,Z404⟩,Z1196,(R u34 Z2125 34),Z3451⟩,⟨(R Z616 u92 92),(R (R Z1393 u95 95) u123 123),Z2342,Z3682⟩,⟨Z792,Z1746,(R u124 Z2690 124),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3918,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1836 98),Z2756⟩,⟨⟨Z308,Z3997,Z308,Z308⟩,Z1074,Z2018,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4101,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1248,(R u59 Z2186 59),Z3521⟩,⟨Z664,(R (R Z1496 u95 95) u125 125),Z2376,Z3759⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u115 Z950 115),Z1882,(R Z2804 u114 114)⟩,⟨⟨(R Z348 u79 79),(R Z4023 u107 107),(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1115 82),Z2045,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z524,Z4124,Z524,Z524⟩,(R u18 Z1290 18),Z2267,Z3586⟩,⟨Z713,Z1532,(R u111 Z2463 111),Z3808⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3957,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z984 18),(R u34 Z1918 34),(R Z2911 u128 128)⟩,⟨⟨Z389,Z4045,Z389,Z389⟩,(R (R Z1177 u95 95) u119 119),Z2076,Z3351⟩,⟨⟨Z590,Z4161,Z590,Z590⟩,(R u59 Z1345 59),(R u111 Z2313 111),Z3633⟩,⟨Z778,(R (R Z1631 u31 31) u64 64),(R u115 Z2630 115),Z3855⟩⟩,⟨⟨⟨Z244,(R Z3977 u79 79),Z244,Z244⟩,Z1039,(R (R Z1982 u47 47) u55 55),(R u124 Z2992 124)⟩,⟨⟨(R u1 Z411 1),(R Z4067 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1202,(R u34 Z2137 34),Z3460⟩,⟨Z620,Z1406,Z2355,Z3690⟩,⟨Z797,(R u115 Z1778 115),Z2710,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3922,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1841 98),Z2781⟩,⟨⟨Z315,Z4003,Z315,Z315⟩,(R u18 Z1083 18),Z2025,Z3197⟩,⟨⟨Z486,Z4106,Z486,Z486⟩,Z1265,Z2224,Z3538⟩,⟨(R Z670 u79 79),Z1501,(R u127 (R u111 Z2411 111) 127),Z3764⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3942,(R Z164 u2 2),(R Z164 u2 2)⟩,Z960,Z1894,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z353,Z4029,Z353,Z353⟩,Z1126,Z2053,Z3318⟩,⟨⟨Z531,Z4130,Z531,Z531⟩,(R u18 Z1302 18),Z2276,Z3595⟩,⟨Z718,Z1536,(R u111 Z2470 111),Z3817⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3962 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z999 82),(R u98 Z1936 98),(R u59 Z2927 59)⟩,⟨⟨Z395,(R Z4050 u96 96),Z395,Z395⟩,(R (R Z1181 u95 95) u119 119),Z2096,Z3395⟩,⟨Z598,(R u59 Z1356 59),Z2329,Z3641⟩,⟨Z782,(R u34 (R u1 Z1669 1) 34),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3866⟩⟩,⟨⟨⟨Z281,Z3982,Z281,Z281⟩,Z1051,(R u111 Z1993 111),Z2998⟩,⟨⟨(R u1 Z421 1),(R Z4071 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1215,(R u98 Z2152 98),Z3465⟩,⟨Z630,Z1447,Z2361,Z3721⟩,⟨Z821,Z1799,(R (R Z2726 u55 55) u61 61),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3908,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z289,(R Z3987 u96 96),Z289,Z289⟩,Z1059,(R Z2007 u119 119),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u65 Z437 65),Z4079,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1230 u96 96),(R u98 Z2161 98),Z3493⟩,⟨Z643,(R (R Z1473 u31 31) u61 61),Z2367,Z3735⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3928,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z907 82),Z1860,Z2789⟩,⟨⟨Z329,Z4015,Z329,Z329⟩,(R u18 Z1095 18),Z2034,Z3220⟩,⟨⟨(R Z510 u66 66),(R Z4114 u107 107),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1274,Z2236,Z3560⟩,⟨Z692,Z1510,Z2450,Z3794⟩⟩,⟨⟨⟨Z185,Z3947,Z185,Z185⟩,Z970,(R Z1904 u97 97),Z2898⟩,⟨⟨Z377,(R Z4035 u96 96),Z377,Z377⟩,(R (R Z1153 u31 31) u55 55),Z2058,Z3327⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4138,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨Z723,(R Z1549 u96 96),(R (R Z2539 u97 97) u114 114),Z3830⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3967 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1021 u92 92),(R u98 Z1944 98),Z2958⟩,⟨⟨Z401,Z4056,Z401,Z401⟩,Z1190,Z2117,Z3439⟩,⟨Z613,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2337,Z3665⟩,⟨Z787,(R u98 Z1736 98),(R u115 Z2680 115),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 (R u65 Z859 65) 82),(R u98 Z1827 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z300,Z3994,Z300,Z300⟩,Z1069,Z2015,(R u124 Z3111 124)⟩,⟨⟨(R u65 Z446 65),Z4093,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,Z2179,Z3500⟩,⟨Z653,Z1490,Z2371,Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3932,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z941 u51 51),Z1875,Z2799⟩,⟨⟨Z336,(R Z4019 u96 96),Z336,Z336⟩,(R u82 Z1109 82),Z2042,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z518,(R Z4120 u107 107),Z518,Z518⟩,Z1285,Z2262,Z3581⟩,⟨Z702,Z1515,(R (R Z2460 u47 47) u64 64),Z3803⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3952,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z981 18),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z382,Z4040,Z382,Z382⟩,Z1158,Z2065,Z3337⟩,⟨⟨Z575,Z4151,Z575,Z575⟩,(R u82 Z1334 82),(R u111 Z2306 111),Z3619⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),(R u34 (R u18 Z2561 18) 34),Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3972 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1032,Z1955,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z405,Z4062,Z405,Z405⟩,Z1197,(R u34 Z2126 34),Z3452⟩,⟨(R Z617 u92 92),Z1395,Z2343,Z3684⟩,⟨Z793,Z1751,(R u124 Z2691 124),Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3919 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z890 18),(R u98 Z1837 98),Z2767⟩,⟨⟨Z309,Z3998,Z309,Z309⟩,Z1076,Z2019,(R u124 (R (R Z3121 u92 92) u123 123) 124)⟩,⟨⟨(R u65 Z452 65),(R Z4103 u107 107),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1259,(R u59 Z2190 59),Z3524⟩,⟨(R Z666 u79 79),(R (R Z1497 u95 95) u125 125),Z2377,Z3761⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3939,(R u65 Z129 65),(R u65 Z129 65)⟩,Z951,Z1886,(R Z2805 u114 114)⟩,⟨⟨(R Z350 u79 79),Z4024,(R Z350 u79 79),(R Z350 u79 79)⟩,(R u82 Z1119 82),Z2047,(R Z3228 u125 125)⟩,⟨⟨Z525,Z4125,Z525,Z525⟩,(R u18 Z1293 18),(R u124 Z2268 124),Z3589⟩,⟨Z715,Z1533,(R u111 Z2465 111),Z3809⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3958,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z985 18),(R u34 Z1922 34),Z2912⟩,⟨⟨Z391,Z4046,Z391,Z391⟩,(R Z1178 u119 119),Z2077,Z3352⟩,⟨⟨Z591,Z4162,Z591,Z591⟩,Z1349,(R u111 Z2315 111),Z3635⟩,⟨Z779,(R u34 (R u1 Z1663 1) 34),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3856⟩⟩,⟨⟨⟨Z262,(R Z3978 u79 79),Z262,Z262⟩,Z1044,(R (R Z1983 u47 47) u55 55),(R u124 Z2994 124)⟩,⟨⟨(R u1 Z415 1),(R (R Z4068 u96 96) u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1211,(R u98 Z2145 98),Z3462⟩,⟨Z621,Z1411,Z2356,Z3697⟩,⟨Z814,(R u115 Z1782 115),(R (R Z2721 u55 55) u61 61),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3923,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z901 82),Z1850,Z2782⟩,⟨⟨Z317,Z4009,Z317,Z317⟩,(R u18 Z1087 18),Z2026,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z488,Z4109,Z488,Z488⟩,Z1267,Z2227,Z3540⟩,⟨Z671,Z1502,(R u127 (R u111 Z2416 111) 127),Z3765⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3943,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u115 Z961 115),Z1898,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z357,Z4030,Z357,Z357⟩,Z1129,Z2054,Z3319⟩,⟨⟨Z536,Z4132,Z536,Z536⟩,(R u18 Z1303 18),Z2281,Z3596⟩,⟨Z719,Z1545,(R Z2487 u128 128),Z3823⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3963 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1000 82),(R u98 Z1937 98),(R u59 Z2928 59)⟩,⟨⟨Z396,Z4051,Z396,Z396⟩,Z1182,Z2100,Z3397⟩,⟨Z600,(R u59 Z1361 59),Z2330,Z3644⟩,⟨Z783,(R u34 Z1719 34),Z2647,Z3868⟩⟩,⟨⟨⟨Z282,Z3983,Z282,Z282⟩,Z1052,(R u111 Z1995 111),(R u124 Z3003 124)⟩,⟨⟨(R u1 Z423 1),(R Z4074 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1218,(R u98 Z2154 98),Z3467⟩,⟨Z631,Z1455,Z2362,Z3724⟩,⟨(R (R Z826 u79 79) u96 96),(R u34 Z1801 34),Z2732,(R Z3903 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3909,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z293,(R Z3988 u96 96),Z293,Z293⟩,Z1063,Z2011,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u65 Z440 65),(R Z4081 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1232 u96 96),(R u98 Z2163 98),Z3495⟩,⟨Z650,Z1478,Z2368,Z3738⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3929 u107 107),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z910 82),Z1866,Z2793⟩,⟨⟨Z330,Z4016,Z330,Z330⟩,(R u82 Z1103 82),Z2039,Z3221⟩,⟨⟨Z512,(R Z4115 u107 107),Z512,Z512⟩,Z1277,Z2241,Z3561⟩,⟨Z694,Z1512,(R (R Z2456 u47 47) u64 64),Z3799⟩⟩,⟨⟨⟨Z186,Z3949,Z186,Z186⟩,(R u18 Z971 18),Z1905,Z2901⟩,⟨⟨Z378,Z4036,Z378,Z378⟩,(R (R Z1154 u31 31) u55 55),Z2059,Z3328⟩,⟨⟨Z565,Z4140,Z565,Z565⟩,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3615⟩,⟨Z735,(R Z1550 u96 96),(R u34 (R u18 Z2551 18) 34),Z3831⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3969 u79 79),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1023,(R u98 Z1948 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z402,Z4057,Z402,Z402⟩,Z1191,(R u34 Z2119 34),Z3445⟩,⟨(R Z614 u92 92),(R (R Z1391 u92 92) u123 123),Z2339,Z3670⟩,⟨Z789,(R u98 Z1739 98),(R u124 (R u115 Z2681 115) 124),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3915,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 (R u65 Z862 65) 82),(R u98 Z1828 98),Z2753⟩,⟨⟨Z302,(R Z3995 u107 107),Z302,Z302⟩,Z1070,Z2016,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4095,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1236,(R u59 Z2180 59),Z3505⟩,⟨Z654,(R Z1494 u95 95),Z2374,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,Z948,Z1877,(R Z2801 u114 114)⟩,⟨⟨Z342,Z4020,Z342,Z342⟩,(R u82 Z1113 82),Z2043,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z519,(R Z4121 u107 107),Z519,Z519⟩,Z1286,(R u124 Z2265 124),Z3582⟩,⟨Z704,Z1516,(R Z2461 u64 64),Z3805⟩⟩,⟨⟨⟨Z194,Z3953,Z194,Z194⟩,(R u18 Z982 18),(R u34 Z1916 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z386,Z4041,Z386,Z386⟩,Z1161,Z2068,Z3339⟩,⟨⟨Z581,Z4158,Z581,Z581⟩,(R Z1337 u92 92),Z2307,Z3620⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u115 Z2623 115),Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3973 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1037,Z1958,Z2965⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,Z1199,(R u34 Z2131 34),Z3456⟩,⟨Z618,Z1399,Z2344,Z3686⟩,⟨Z794,Z1764,(R u124 Z2693 124),Z3896⟩⟩⟩,⟨⟨⟨⟨Z88,Z3920,Z88,Z88⟩,(R u18 Z891 18),(R u98 Z1839 98),Z2776⟩,⟨⟨Z310,Z3999,Z310,Z310⟩,(R u18 Z1077 18),Z2020,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128)⟩,⟨⟨Z472,Z4104,Z472,Z472⟩,Z1262,(R Z2192 u47 47),Z3525⟩,⟨(R Z667 u79 79),(R (R Z1499 u95 95) u125 125),Z2378,Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3940 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u115 Z952 115),Z1888,Z2859⟩,⟨⟨(R Z351 u79 79),Z4025,(R Z351 u79 79),(R Z351 u79 79)⟩,(R u82 Z1120 82),Z2051,(R Z3229 u128 128)⟩,⟨⟨Z529,Z4128,Z529,Z529⟩,(R u18 Z1297 18),(R u124 Z2269 124),Z3591⟩,⟨Z716,Z1534,(R u111 Z2466 111),Z3813⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3960,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z986 18),(R u34 Z1923 34),(R u59 Z2914 59)⟩,⟨⟨Z392,Z4047,Z392,Z392⟩,(R (R Z1179 u95 95) u119 119),Z2083,Z3355⟩,⟨⟨Z592,Z4164,Z592,Z592⟩,(R u59 Z1350 59),(R u111 Z2317 111),Z3637⟩,⟨Z780,(R u34 (R u1 Z1666 1) 34),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3857⟩⟩,⟨⟨⟨Z275,(R Z3980 u79 79),Z275,Z275⟩,Z1046,(R (R Z1984 u47 47) u55 55),(R u124 Z2995 124)⟩,⟨⟨(R u1 Z417 1),(R Z4069 u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1212,(R u98 Z2148 98),Z3463⟩,⟨Z622,(R Z1416 u60 60),Z2357,Z3716⟩,⟨Z816,(R u115 Z1791 115),(R (R Z2722 u55 55) u61 61),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3924,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z902 82),Z1852,Z2783⟩,⟨⟨Z318,Z4010,Z318,Z318⟩,(R u18 Z1088 18),Z2028,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z497,Z4110,Z497,Z497⟩,Z1268,Z2228,Z3542⟩,⟨Z679,Z1503,(R u127 (R u111 Z2422 111) 127),Z3773⟩⟩,⟨⟨⟨Z172,Z3944,Z172,Z172⟩,(R u115 Z962 115),(R Z1900 u97 97),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z361,Z4031,Z361,Z361⟩,Z1132,Z2055,Z3321⟩,⟨⟨Z541,Z4133,Z541,Z541⟩,(R u18 Z1305 18),Z2294,Z3602⟩,⟨Z720,Z1546,Z2488,Z3826⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3964 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1008 82),(R u98 Z1938 98),Z2946⟩,⟨⟨Z398,Z4053,Z398,Z398⟩,Z1184,Z2109,Z3417⟩,⟨Z604,(R Z1362 u31 31),Z2332,Z3649⟩,⟨Z784,(R u34 Z1720 34),(R (R Z2671 u51 51) u60 60),Z3873⟩⟩,⟨⟨⟨Z283,Z3984,Z283,Z283⟩,Z1053,Z1997,(R u124 Z3004 124)⟩,⟨⟨(R u1 Z424 1),(R Z4075 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1224,(R u98 Z2157 98),Z3488⟩,⟨Z632,(R (R Z1469 u31 31) u61 61),Z2363,Z3726⟩,⟨(R (R Z827 u79 79) u96 96),(R u34 Z1802 34),Z2733,Z3904⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
