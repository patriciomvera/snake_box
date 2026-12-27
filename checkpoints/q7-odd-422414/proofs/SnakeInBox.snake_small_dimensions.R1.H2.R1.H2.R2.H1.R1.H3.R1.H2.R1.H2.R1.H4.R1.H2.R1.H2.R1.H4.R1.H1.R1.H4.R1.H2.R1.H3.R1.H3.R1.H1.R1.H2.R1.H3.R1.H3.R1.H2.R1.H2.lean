import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2563851 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981347) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1482915) (lf 14564270217) (lf 112434676557187076642734132)) (node (node (lf 25840603750411) (lf 138553498501216) (lf 25840603750411) (lf 25840603750411)) (lf 12684992653) (lf 7852433491) (lf 3391773)) (node (lf 87421443301523) (lf 7852236853) (lf 1794139) (lf 3440987)) (node (lf 103914386186389) (lf 8389107765) (lf 15638012073) (lf 133050571571216))) (node (node (node (lf 9597689991) (lf 102266795671606) (lf 9597689991) (lf 9597689991)) (lf 12282290311) (lf 5436448843) (lf 66528305946681)) (node (lf 79724190736521) (lf 11879702671) (lf 1540279456911474758) (lf 3309867)) (node (lf 1253401) (lf 12416639143) (lf 68725718605909) (lf 3228003)) (node (lf 87421577519247) (lf 1532063) (lf 68726792233005) (lf 133051108442136))) (node (node (node (lf 900812294115631238) (lf 15369453626) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637815465) (lf 13557612686) (lf 1711436585662906428)) (node (lf 3422773267) (lf 97318524526737) (lf 66526963769431) (lf 3350935)) (node (lf 32437673631771) (lf 8120639513) (lf 15101264032) (lf 3539315)) (node (lf 53328528777241) (lf 11953940565911115726914) (lf 7584161873) (lf 10603487262))) (node (node (node (lf 13624270987) (lf 131955757547606) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 133605092925651) (lf 3350935)) (node (lf 99516339626131) (lf 102816485367955) (lf 123709622509721) (lf 3342663)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 15638225063) (lf 3441021)) (node (lf 123705863905425) (lf 1630343) (lf 134706483716307) (lf 11678277678)))) (node (node (node (node (lf 1204363) (lf 100067235512366) (lf 1204363) (lf 1204363)) (lf 1482925) (lf 1486237360156401730) (lf 139104664576213)) (node (node (lf 87420906365063) (lf 16242221170) (lf 87420906365063) (lf 87420906365063)) (lf 1433647) (lf 7852499029) (lf 3440927)) (node (lf 100615985504407) (lf 16443154611) (lf 1558295504352788506) (lf 3244381)) (node (lf 720662262378037388) (lf 103916399665309) (lf 9150666052578913616040) (lf 86871619387416))) (node (node (node (lf 11208351879) (lf 123157516910646) (lf 11208351879) (lf 11208351879)) (lf 7046766631) (lf 7315529805) (lf 1693419987324829752)) (node (lf 97317584773257) (lf 11745419407) (lf 119311441748167) (lf 3309875)) (node (lf 84628054252200188107210760) (lf 12282290327) (lf 68725987057741) (lf 3178861)) (node (lf 1318945) (lf 102266796621982) (lf 16175177901) (lf 10940022812))) (node (node (node (lf 1812062219) (lf 138550948364346) (lf 1812062219) (lf 1812062219)) (lf 8560118009301034123400) (lf 53331750363153) (lf 139104597409980)) (node (lf 14161191059) (lf 132503030849681) (lf 66526426882073) (lf 3506497)) (node (lf 50031738724379) (lf 101717107875993) (lf 1859683) (lf 3252619)) (node (lf 53328528744465) (lf 1745101) (lf 132507057856689) (lf 102265185058846))) (node (node (node (lf 7453250302387237781643) (lf 123159932829786) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7315234859) (lf 133604958691475) (lf 3547567)) (node (lf 1237015) (lf 133603213598867) (lf 136904298930389) (lf 3260747)) (node (lf 102815008776339) (lf 103916399648939) (lf 15571108006) (lf 83572547584016)) (node (lf 417827) (lf 5973286983) (lf 134156727894226) (lf 12483584058)))) (node (node (node (node (lf 1105927) (lf 119858445107246) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 13758980235) (lf 139104933028021)) (node (node (lf 10671480971) (lf 16913309820) (lf 10671480971) (lf 10671480971)) (lf 3288719375) (lf 16443416787) (lf 3227941)) (node (lf 118208171532435) (lf 16443220149) (lf 14698561690) (lf 3408225)) (node (lf 846764701413179532) (lf 139100906021021) (lf 15235375275) (lf 102264782405656))) (node (node (node (lf 13356032135) (lf 133053121708086) (lf 13356032135) (lf 13356032135)) (lf 3825541129) (lf 15906480331) (lf 136905574121688)) (node (lf 792721505079378056) (lf 3288719401) (lf 118761685926038) (lf 3424567)) (node (lf 119307817394327) (lf 3825655849) (lf 1843297) (lf 3211631)) (node (lf 18144022437905) (lf 175925887434784) (lf 139104396091597) (lf 10469531676))) (node (node (node (lf 5033385995) (lf 16107044931) (lf 5033385995) (lf 5033385995)) (lf 10994466657705893576714) (lf 63228026200147) (lf 139104597409980)) (node (lf 12013756563) (lf 1466419) (lf 53332287234073) (lf 3195205)) (node (lf 50029859659787) (lf 136901614182553) (lf 860261) (lf 3449251)) (node (lf 88521357631633) (lf 1630279) (lf 16175169712) (lf 123155906297886))) (node (node (node (lf 95118293082253) (lf 133055537627226) (lf 95118293082253) (lf 95118293082253)) (lf 7315365933) (lf 133605361344659) (lf 3178773)) (node (lf 47832447000599) (lf 8929061901273685835922) (lf 123709622395033) (lf 3277139)) (node (lf 120409073868939) (lf 102816351084699) (lf 1908841) (lf 95667175669776)) (node (lf 1466531) (lf 7047094345) (lf 2007157) (lf 14630469667)))) (node (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 12282306727) (lf 14698504331) (lf 9150688575524852891828)) (node (node (lf 11745353871) (lf 136355683172466) (lf 11745353871) (lf 11745353871)) (lf 97318524510375) (lf 16443416725) (lf 3162407)) (node (lf 6715326495144419672198) (lf 1396146674501828630) (lf 53332555817045) (lf 3514795)) (node (lf 1288047087694561294) (lf 1135011022429913260) (lf 15839346858) (lf 123155503644696))) (node (node (node (lf 84122371432583) (lf 117660227125306) (lf 84122371432583) (lf 84122371432583)) (lf 11342766217) (lf 1654982) (lf 2072701)) (node (lf 1812111379) (lf 7583703085) (lf 53332287348821) (lf 3391803)) (node (lf 7969822186296669536392) (lf 3825639449) (lf 1585320401323098144) (lf 3359091)) (node (lf 53328528793617) (lf 614467) (lf 24562761774) (lf 131951865233436))) (node (node (node (lf 11476770955) (lf 119861129461846) (lf 11476770955) (lf 11476770955)) (lf 12550791339) (lf 102157552558725185994768402) (lf 3260675)) (node (lf 10182981059645553156114) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3342661)) (node (lf 87421711769747) (lf 33539064487963) (lf 1908965) (lf 3219847)) (node (lf 123705863954577) (lf 14430052551) (lf 1666395641519816786) (lf 133051511095326))) (node (node (node (lf 1171471) (lf 15369764960) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 1089990970954113170) (lf 3375385)) (node (lf 30238650327047) (lf 7852171315) (lf 8265118743802991411352) (lf 3490135)) (node (lf 33537319477261) (lf 4094124077) (lf 16175145161) (lf 117657408552976)) (node (lf 434221) (lf 14564270279) (lf 68727329415221) (lf 16107044899))))) (node (node (node (node (node (lf 1138823) (lf 16644333688) (lf 1138823) (lf 1138823)) (lf 1417385) (lf 15638012041) (lf 139104933028083)) (node (node (lf 25840603750407) (lf 16107044965) (lf 25840603750407) (lf 25840603750407)) (lf 15906349229) (lf 6241853525) (lf 3490077)) (node (lf 100615582834835) (lf 12416622771) (lf 1558296054712647754) (lf 3473755)) (node (lf 103914386186381) (lf 4094009373) (lf 136905372803273) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 12214362166) (lf 11208302727) (lf 11208302727)) (lf 6715398561535624495238) (lf 6241755211) (lf 1693419988130267224)) (node (lf 97316511015053) (lf 11745452199) (lf 1540279456911474710) (lf 3326251)) (node (lf 31338296188951) (lf 12282388647) (lf 68725718605901) (lf 3309923)) (node (lf 10671579279) (lf 1499311) (lf 13429734148748914294828) (lf 136349643374616))) (node (node (node (lf 900812294652502150) (lf 131953878499386) (lf 900812294652502150) (lf 900812294652502150)) (lf 12416524425) (lf 62128917192781) (lf 1711436585126035516)) (node (lf 5570256915) (lf 132503030849709) (lf 53332287348761) (lf 3375425)) (node (lf 50029859676187) (lf 66524279021593) (lf 15101264032) (lf 3277173)) (node (lf 2214830097) (lf 1679561) (lf 7584161841) (lf 10940039198))) (node (node (node (lf 11476885643) (lf 133055269191766) (lf 11476885643) (lf 11476885643)) (lf 3288703019) (lf 118211795902611) (lf 3449251)) (node (lf 117108525670547) (lf 133603213615283) (lf 136903762043081) (lf 3162443)) (node (lf 102814874558603) (lf 12685107379) (lf 15637995687) (lf 3506557)) (node (lf 1008894837821472912) (lf 14430036103) (lf 134706483716275) (lf 12214255651)))) (node (node (node (node (lf 1335435) (lf 102266258800686) (lf 1335435) (lf 1335435)) (lf 1876141) (lf 1486229663507824650) (lf 139104664576181)) (node (node (lf 9731956871) (lf 16643981413) (lf 9731956871) (lf 9731956871)) (lf 26941189349415) (lf 6241820693) (lf 3490079)) (node (lf 118208171548823) (lf 12685090997) (lf 120410684874907) (lf 3277149)) (node (lf 846764701413228692) (lf 139100906021045) (lf 15906660555) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 12214640694) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 5436448781) (lf 136905641238745)) (node (lf 6493974569610265067656) (lf 792729753094504590) (lf 119311441748119) (lf 3326259)) (node (lf 84628054252200188107194376) (lf 828762948696850582) (lf 53332555702301) (lf 3244397)) (node (lf 18144022470681) (lf 4094107697) (lf 16980484301) (lf 95667980976156))) (node (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 62128917192721) (lf 16980541628)) (node (lf 10403111059) (lf 132503030833297) (lf 66526963769429) (lf 3522881)) (node (lf 32437673615379) (lf 136901614297257) (lf 1594329250314862626) (lf 3375481)) (node (lf 6509830169) (lf 1876173) (lf 16175169768) (lf 10603749406))) (node (node (node (lf 42333143965709) (lf 14630559834) (lf 42333143965709) (lf 42333143965709)) (lf 4094042157) (lf 133605361377491) (lf 3383707)) (node (lf 17044108140563) (lf 6863008549520194945170) (lf 123709622493337) (lf 3342667)) (node (lf 102815008776331) (lf 12550824107) (lf 127558517047462) (lf 85771570872336)) (node (lf 811043) (lf 7047028807) (lf 134156727894194) (lf 1335363)))) (node (node (node (node (lf 1006706695) (lf 123156980039726) (lf 1006706695) (lf 1006706695)) (lf 30239724199943) (lf 14698520779) (lf 136905641074869)) (node (node (lf 11745222795) (lf 133057014022256) (lf 11745222795) (lf 11745222795)) (lf 3154468903) (lf 14295916693) (lf 3260709)) (node (lf 118209782145171) (lf 16443154581) (lf 14698496154) (lf 3440993)) (node (lf 1302559) (lf 139100905971869) (lf 15839543498) (lf 10201096216))) (node (node (node (lf 22541666230281) (lf 136351656640566) (lf 22541666230281) (lf 22541666230281)) (lf 89464347826477860678582280) (lf 15906480269) (lf 136905574121656)) (node (lf 792721505079361672) (lf 3288719377) (lf 118761685827734) (lf 3506487)) (node (lf 6789122479188201341064) (lf 3825655833) (lf 53332555800609) (lf 3244399)) (node (lf 2214846489) (lf 175925887369248) (lf 139104396091565) (lf 117658213859356))) (node (node (node (lf 5033517067) (lf 16241279043) (lf 5033517067) (lf 5033517067)) (lf 11745468587) (lf 63228026216531) (lf 3162371)) (node (lf 14161240211) (lf 32439284441139) (lf 66526963769369) (lf 3227973)) (node (lf 50031738740763) (lf 833265998702641304) (lf 893029) (lf 3506553)) (node (lf 123705863954589) (lf 1468213065706651654) (lf 16175136944) (lf 10604027934))) (node (node (node (lf 112710479126669) (lf 136354072559706) (lf 112710479126669) (lf 112710479126669)) (lf 11879686315) (lf 981902380739747986) (lf 3227925)) (node (lf 30238650327059) (lf 1482805) (lf 136904298930329) (lf 3359063)) (node (lf 6862900449933387776138) (lf 846779546229620890) (lf 66528037642313) (lf 100065222246416)) (node (lf 1859747) (lf 5436416009) (lf 68727597867123) (lf 14631067738)))) (node (node (node (node (lf 4764917767) (lf 133052584837166) (lf 4764917767) (lf 4764917767)) (lf 11342766215) (lf 1663115) (lf 9298262528114529304756)) (node (node (lf 6420178585566483398790) (lf 138554706460786) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879702699) (lf 1098997070630109332) (lf 3309863)) (node (lf 7895918115861830975622) (lf 1396146674501730326) (lf 53332555817037) (lf 3539297)) (node (lf 1288046537603203086) (lf 1135011022027194524) (lf 15168258218) (lf 10201374744))) (node (node (node (lf 92919001325703) (lf 119859250413626) (lf 92919001325703) (lf 92919001325703)) (lf 15637749927) (lf 13557612686) (lf 68727329235005)) (node (lf 3422724115) (lf 3288670225) (lf 66526426882133) (lf 3440955)) (node (lf 7969822190145161576584) (lf 8120639541) (lf 1585320401323032608) (lf 3391859)) (node (lf 6509830175) (lf 680003) (lf 1974385) (lf 133051376877596))) (node (node (node (lf 13624254603) (lf 123159664394326) (lf 13624254603) (lf 13624254603)) (lf 11745452171) (lf 102158438002440724053245970) (lf 3285391)) (node (lf 86321931657363) (lf 92487031301390908245950482) (lf 119311441764505) (lf 3162439)) (node (lf 87421711769739) (lf 1414163272303001642) (lf 1941733) (lf 3375485)) (node (lf 88521223381137) (lf 118210990497927) (lf 1666395641519816754) (lf 136350046027806))) (node (node (node (lf 17043571204107) (lf 131956428636256) (lf 17043571204107) (lf 17043571204107)) (lf 12685025453) (lf 1744981) (lf 3424537)) (node (lf 47830836371463) (lf 3825639445) (lf 9150593986187843240088) (lf 3539287)) (node (lf 85837127663781805736280084) (lf 4094124061) (lf 16175145129) (lf 119856431841296)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 68727597867061) (lf 16107462768))))) (node (node (node (node (node (lf 1204359) (lf 16912449571) (lf 1204359) (lf 1204359)) (lf 1482921) (lf 1044953874296258696) (lf 136905641320661)) (node (node (lf 87420906365067) (lf 16108003440) (lf 87420906365067) (lf 87420906365067)) (lf 15906218125) (lf 7852466261) (lf 3359007)) (node (lf 118207768879251) (lf 12685058227) (lf 1558296054712647706) (lf 3490139)) (node (lf 103914654638221) (lf 8389107757) (lf 136905372803241) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 117659958689846) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 7315497035) (lf 1693419988130267192)) (node (lf 97316511015049) (lf 96218744414351) (lf 1540279456911376406) (lf 3162419)) (node (lf 84628054252200188107210772) (lf 12282388631) (lf 68725718605853) (lf 3342691)) (node (lf 10671546511) (lf 1499295) (lf 16980517101) (lf 138548666662936))) (node (node (node (lf 1138699) (lf 133053390143546) (lf 1138699) (lf 1138699)) (lf 15637881001) (lf 53331750395921) (lf 139104664527037)) (node (lf 5570453523) (lf 97318524493969) (lf 66526426882121) (lf 3408193)) (node (lf 32437539397651) (lf 101717107974297) (lf 1843360) (lf 3309941)) (node (lf 6509830173) (lf 1745097) (lf 7583965233) (lf 95668115193886))) (node (node (node (lf 13624369291) (lf 136353804124246) (lf 13624369291) (lf 13624369291)) (lf 4094009387) (lf 133605361361107) (lf 3482023)) (node (lf 99516339658901) (lf 133602810945683) (lf 119311441666201) (lf 3195211)) (node (lf 120407060603019) (lf 12685107371) (lf 15235342503) (lf 3539325)) (node (lf 319523) (lf 1646665) (lf 134706483585203) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 11677491246) (lf 1335443) (lf 1335443)) (lf 1876149) (lf 14698520779) (lf 134706483601589)) (node (node (lf 10671497359) (lf 16644874360) (lf 10671497359) (lf 10671497359)) (lf 3288719403) (lf 7852433429) (lf 3522847)) (node (lf 100615582834823) (lf 12416622741) (lf 14698561738) (lf 3318163)) (node (lf 846764701413228684) (lf 103916399599773) (lf 15906660523) (lf 95667712540696))) (node (node (node (lf 11208417415) (lf 15369420854) (lf 11208417415) (lf 11208417415)) (lf 3288670217) (lf 7315628109) (lf 136905641107641)) (node (lf 720655664502898824) (lf 1450033) (lf 118211661586583) (lf 3359031)) (node (lf 84122774184073) (lf 1515577) (lf 68725987057693) (lf 3309933)) (node (lf 2214846493) (lf 4094042145) (lf 16980484269) (lf 100066027552796))) (node (node (node (lf 5033287691) (lf 14630469699) (lf 5033287691) (lf 5033287691)) (lf 32438747504683) (lf 1728595) (lf 16980476092)) (node (lf 12013723795) (lf 132503030800529) (lf 53332287332377) (lf 3547567)) (node (lf 50029859659795) (lf 136901614297241) (lf 1990883) (lf 3408249)) (node (lf 6509830161) (lf 1876181) (lf 132506990739632) (lf 117658348077086))) (node (node (node (lf 86321394720907) (lf 15369715802) (lf 86321394720907) (lf 86321394720907)) (lf 3288702989) (lf 120410953375891) (lf 3522823)) (node (lf 30238650343447) (lf 8929061901273753084066) (lf 136903762026649) (lf 3375437)) (node (lf 120407194820747) (lf 12550824091) (lf 15570878630) (lf 86871082516496)) (node (lf 1368227) (lf 4899528713) (lf 134156727763122) (lf 14362001443)))) (node (node (node (node (lf 2617319431) (lf 11677769774) (lf 2617319431) (lf 2617319431)) (lf 10846892702916925472774) (lf 13758980235) (lf 139104664330421)) (node (node (lf 10671480967) (lf 136355548954736) (lf 10671480967) (lf 10671480967)) (lf 3154468879) (lf 16443449557) (lf 3309861)) (node (lf 118208171532423) (lf 1499191) (lf 120410617757850) (lf 3473761)) (node (lf 1288047087694594070) (lf 139100905906333) (lf 15839543466) (lf 117657945423896))) (node (node (node (lf 40134926082057) (lf 138550679928886) (lf 40134926082057) (lf 40134926082057)) (lf 11879653543) (lf 129756131049612) (lf 136905573990584)) (node (lf 1204243) (lf 7583703087) (lf 118211594469526) (lf 3522871)) (node (lf 7969714099905612644488) (lf 8120639543) (lf 53332287299617) (lf 3285391)) (node (lf 53328528793625) (lf 175925618933792) (lf 9298240007367613317292) (lf 119857237147676))) (node (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (lf 12550774955) (lf 63227757748243) (lf 3187075)) (node (lf 14161436819) (lf 63225878470707) (lf 66526426767385) (lf 3260741)) (node (lf 50031738707987) (lf 1116994424628740264) (lf 958565) (lf 3539321)) (node (lf 88521357598865) (lf 14430052551) (lf 1990771) (lf 15369224222))) (node (node (node (lf 918828891648401546) (lf 138553095848026) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 1089988771796639890) (lf 3277077)) (node (lf 47830836371475) (lf 3825639475) (lf 136903761928345) (lf 3408215)) (node (lf 1286173) (lf 1548349) (lf 13282160193960214593576) (lf 102264245534736)) (node (lf 368681) (lf 7047159881) (lf 66528306159701) (lf 15033720928)))) (node (node (node (node (lf 4765048839) (lf 136351119769646) (lf 4765048839) (lf 4765048839)) (lf 12282355879) (lf 14698504331) (lf 9298276040562678857908)) (node (node (lf 1187857) (lf 138555109113976) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 1761367) (lf 3408169)) (node (lf 7896026202252887867526) (lf 1396146124410372118) (lf 68725987057755) (lf 3162467)) (node (lf 10805829787) (lf 1532087) (lf 1941613) (lf 15369175064))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 12416589993) (lf 1654926) (lf 1711436585663037532)) (node (lf 1812127763) (lf 7583703081) (lf 48934106603545) (lf 3506491)) (node (lf 7969822190145161560200) (lf 3825541145) (lf 1585320401054597152) (lf 3424627)) (node (lf 18143888220177) (lf 811075) (lf 7584194641) (lf 136349911810076))) (node (node (node (lf 10403045515) (lf 14362124374) (lf 10403045515) (lf 10403045515)) (lf 12550758539) (lf 102158438020455122562727954) (lf 3293443)) (node (lf 99516071190675) (lf 92487031319405306755432466) (lf 123709622509769) (lf 3211591)) (node (lf 120407194837147) (lf 1414163272303001626) (lf 2007269) (lf 3391869)) (node (lf 123705863938201) (lf 1761479) (lf 1666395641519685682) (lf 138549069316126))) (node (node (node (lf 17043571204103) (lf 133055940280416) (lf 17043571204103) (lf 17043571204103)) (lf 11879686285) (lf 5973385299) (lf 3490073)) (node (lf 47832447049751) (lf 7852204085) (lf 9150593986187843141784) (lf 3359067)) (node (lf 85837127663781805736280076) (lf 8389107771) (lf 16712016073) (lf 123154966773776)) (node (lf 1384611) (lf 13490512009) (lf 112434528969722038816768052) (lf 16241279011))))) (node (node (node (node (node (lf 1335431) (lf 16912769148) (lf 1335431) (lf 1335431)) (lf 1876137) (lf 1663051) (lf 136905641320629)) (node (node (lf 9731956875) (lf 16241279077) (lf 9731956875) (lf 9731956875)) (lf 8707709976289488486540) (lf 5973385237) (lf 3408159)) (node (lf 87421443301511) (lf 12148170901) (lf 1558296054712582170) (lf 3539291)) (node (lf 6936696433977169445004) (lf 8389107741) (lf 132506789159081) (lf 85772107743256))) (node (node (node (lf 10134610055) (lf 119858981978166) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 6241787981) (lf 1693419988130136120)) (node (lf 97317584773263) (lf 11745452175) (lf 1540278906820018198) (lf 3277107)) (node (lf 84628054252196339615170568) (lf 100617327796375) (lf 68725987057749) (lf 3309929)) (node (lf 720663361889681550) (lf 1433759) (lf 16175177933) (lf 86871887822876))) (node (node (node (lf 2885787659) (lf 136351925076026) (lf 2885787659) (lf 2885787659)) (lf 15637749897) (lf 62128917192777) (lf 16980541676)) (node (lf 12013707411) (lf 132503030849705) (lf 48934106505241) (lf 3440961)) (node (lf 32437539397643) (lf 136901614297269) (lf 15101264032) (lf 3342709)) (node (lf 2214797329) (lf 1876169) (lf 13577312604388730732592) (lf 100066161770526))) (node (node (node (lf 13624500363) (lf 138552827412566) (lf 13624500363) (lf 13624500363)) (lf 3020251149) (lf 120410819158163) (lf 3514795)) (node (lf 117108525703317) (lf 133602945163411) (lf 136903762043033) (lf 3244363)) (node (lf 120409073885339) (lf 12685107355) (lf 15571108038) (lf 3383707)) (node (lf 352291) (lf 5436416071) (lf 133605898215603) (lf 12482723875)))) (node (node (node (node (lf 89070240874630) (lf 117659421818926) (lf 89070240874630) (lf 89070240874630)) (lf 1026919682631073954) (lf 1679563) (lf 139104933028053)) (node (node (lf 11745239183) (lf 16912449637) (lf 11745239183) (lf 11745239183)) (lf 3288719399) (lf 14564368595) (lf 3178789)) (node (lf 118207768879239) (lf 16443187381) (lf 120410617757850) (lf 3375457)) (node (lf 846763051944411276) (lf 139100906021037) (lf 15906463915) (lf 100065759117336))) (node (node (node (lf 13355901063) (lf 131953610063926) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 100344827939109294114947084) (lf 136904835801273)) (node (lf 792721505079378060) (lf 3288719405) (lf 118761685926086) (lf 3408183)) (node (lf 119307280507029) (lf 3825655861) (lf 105181121531399715324264476) (lf 3162479)) (node (lf 53328528793629) (lf 175925887434800) (lf 15906480301) (lf 102265050841116))) (node (node (node (lf 2885902347) (lf 15033172035) (lf 2885902347) (lf 2885902347)) (lf 32438747488267) (lf 50033618231379) (lf 139104597409980)) (node (lf 14161207443) (lf 797232803100295312) (lf 66526963769417) (lf 3178821)) (node (lf 32437673615371) (lf 136901614280857) (lf 827491) (lf 3424633)) (node (lf 88521357631641) (lf 125358554317000) (lf 132506990739632) (lf 119857371365406))) (node (node (node (lf 112709673787531) (lf 131956025983066) (lf 112709673787531) (lf 112709673787531)) (lf 7315267629) (lf 133605092909203) (lf 3293449)) (node (lf 47830836387863) (lf 8929061900174174208146) (lf 136904298930377) (lf 3162451)) (node (lf 120409073868947) (lf 12550758555) (lf 15168225446) (lf 10939924496)) (node (lf 1400995) (lf 5973352521) (lf 133605831098546) (lf 14362632278)))) (node (node (node (node (lf 2617368583) (lf 15369355310) (lf 2617368583) (lf 2617368583)) (lf 11745435815) (lf 1794251) (lf 9298276040563618513076)) (node (node (lf 11745222791) (lf 138554572243056) (lf 11745222791) (lf 11745222791)) (lf 3154436111) (lf 14564368533) (lf 3326245)) (node (lf 118209782145159) (lf 1396146674501828646) (lf 120410617757850) (lf 3490145)) (node (lf 1288047087694594062) (lf 851282596235411612) (lf 129757540335786) (lf 119856968712216))) (node (node (node (lf 9740205152083657228297) (lf 12482797626) (lf 9740205152083657228297) (lf 9740205152083657228297)) (lf 12416524455) (lf 13624729743) (lf 136904768684216)) (node (lf 1543675923) (lf 3288702993) (lf 1777753) (lf 3359035)) (node (lf 7969822190145161576596) (lf 66524279136281) (lf 1585320401323098192) (lf 3457393)) (node (lf 2214846481) (lf 581699) (lf 925743) (lf 123155772080156))) (node (node (node (lf 10403029131) (lf 16912449603) (lf 10403029131) (lf 10403029131)) (lf 11611234443) (lf 63228026183699) (lf 3195139)) (node (lf 10182981059645284720658) (lf 63225610002451) (lf 123709622509781) (lf 3293509)) (node (lf 50031738707979) (lf 1531963) (lf 1876195) (lf 3187075)) (node (lf 123705863954585) (lf 1646791) (lf 64329148424243) (lf 131951999451166))) (node (node (node (lf 918828892453707914) (lf 15033213024) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 1089990970819895442) (lf 3326229)) (node (lf 47832446984211) (lf 4094074931) (lf 9150593986187843240136) (lf 3424599)) (node (lf 33537319477275) (lf 4094124085) (lf 16712081641) (lf 9664225296)) (node (lf 434217) (lf 7047028745) (lf 68727329415253) (lf 1876131)))) (node (node (node (node (lf 79187223900077411688054791) (lf 138550143057966) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11745419399) (lf 1679437) (lf 2039929)) (node (lf 44533509398543) (lf 97318524477583) (lf 48934106587159) (lf 3244331)) (node (lf 7896026205551422750854) (lf 12416639155) (lf 53332555816989) (lf 3195235)) (node (lf 10805829775) (lf 1532079) (lf 68727060930637) (lf 131951596797976))) (node (node (node (lf 110511187435657) (lf 12483076154) (lf 110511187435657) (lf 110511187435657)) (lf 11879653513) (lf 1622158) (lf 1711436585663037500)) (node (lf 3422740499) (lf 7583703057) (lf 53332287348809) (lf 3522875)) (node (lf 1269787) (lf 8120639529) (lf 1843416) (lf 3506547)) (node (lf 2214830105) (lf 630857) (lf 7584194609) (lf 138548935098396))) (node (node (node (lf 11476787339) (lf 15369683030) (lf 11476787339) (lf 11476787339)) (lf 6862972516324592599178) (lf 120410953392339) (lf 3326211)) (node (lf 117108257235091) (lf 133602945179827) (lf 136904298930391) (lf 3293511)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 15638225095) (lf 3416479)) (node (lf 123705863938193) (lf 14430036103) (lf 1666395090623021106) (lf 11677319203))) (node (node (node (lf 25840603766799) (lf 136354475212896) (lf 25840603766799) (lf 25840603766799)) (lf 15906250925) (lf 6241820755) (lf 3522841)) (node (lf 47832446984199) (lf 4094074901) (lf 9150593986187708924056) (lf 3391835)) (node (lf 86322065875085) (lf 68723570860061) (lf 16712016041) (lf 131951059927056)) (node (lf 1417379) (lf 15638143177) (lf 112434676543674628493180980) (lf 16241680498))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc244fc46b095d 0x1a12450c2bf056a 0x228e36186858ece 0x1d9c36148a5832a) (w 0x22a645183b2914f 0x225443d84d30f3d 0x22b60a981949157 0x10f2457c05f0135)) (q (w 0x19a436548b1811e 0xed433386c88d97 0x1d443a748b38d16 0x189445bc6c7116b) (w 0x20f245dc3b51173 0x15342b348bd82a6 0x230627283ce917f 0x230e0cc86850e95))) (q (q (w 0x1d3c462c7510e25 0x23260dd853c918f 0x1d2a465c6850e1d 0xd0431348cd8ece) (w 0x198c3a78626919f 0x234e3b386b691a3 0x112c3b648d58e1e 0x1c3434a48d78fae)) (q (w 0x3a46cc1fb0dae 0x16dc40748db85ce 0x233646686ac91bb 0x162246fc4170a19) (w 0x9c21f48e18476 0x2396333875291c7 0x65c346c6690d19 0x147c3dc48e782a6)))) (q (q (q (w 0xf4422048e990de 0x23b607e88ac91d7 0x10fa477c37b0f71 0xf4425048f187a2) (w 0x1f1412c87c891e7 0x23de08784b291eb 0x6ec47cc153032d 0x6ec0db877c91f7)) (q (w 0x7c4174800e91fb 0x1a963ab86a491ff 0x24060fd82db0d1e 0xeba481c335062d) (w 0x3b40cc490586fa 0xc0c1754907836a 0x242e46986c29213 0xdf41d8890d86b6))) (q (q (w 0x16942e5490f8376 0x19ce3a486729223 0xf0438487490da5 0x244e10e85688e13) (w 0x66248ac6030bd9 0x1c4248bc3b31146 0x1f4248cc75d0ebe 0x1fbc007491b83ba)) (q (w 0x247e04c8808923b 0x1c5a490c66b0eb5 0x249636489238e32 0x198c35849278a76) (w 0x14ea358c31b0cc7 0x1d7c36249299196 0x24b61d9892b8eba 0x1c3c497c7670df9))))) (q (q (q (q (w 0x24ce33386bc9263 0x1a1c35cc75f0d71 0x24ce4998704926b 0x1d6a3f9c7f3001d) (w 0x201c0074937925e 0x1fd63fa800e9273 0x10e23f4c7e9001d 0x1034289493b87ba)) (q (w 0x230626d88c0927b 0x3a49fc9250765 0x1ab23fbc3cf0fee 0x239431349418ece) (w 0x250e45b862691cb 0x1b0a4a2c6cb0765 0x252618d89479282 0xc6c4a5c6670d65))) (q (q (w 0x1574323494d8d16 0x1d4437b494f8ab6 0x12944a9c68912a3 0x255e3b386f292ab) (w 0x198c34449598e96 0x1f963f2800e92b7 0x2192472c8e50df1 0x20ca4aec825066a)) (q (w 0x257e41488250982 0x1a2a4b0c75f0eb9 0x229c37946678cce 0x20a419a887e8d17) (w 0xb7432d86a68de7 0x1fbc107465b8d26 0x1b3c1e046a790be 0x2244403820e8fdf)))) (q (q (q (w 0x15d62db8574900f 0x19860fd86610d2d 0xbee1e082fb11b1 0x166234bc6030c69) (w 0x34400748a784b2 0x258e35c86ae91b3 0x17aa4b2c31d06ba 0x18c00749678c06)) (q (w 0x25ae2a6859492d3 0x1bd44b6c75f0dfd 0x225a4b8c50512df 0x114c28249738aee) (w 0x25de2bb886092eb 0x203c4bcc9550331 0x8742b6497b8f8a 0xdf41bd87be92fb))) (q (q (w 0x1eec1bd884492ff 0x1eac1c3881e9303 0x261645981989307 0x165a4c3c7e1001d) (w 0x165e20782530b5e 0x136e26d84630961 0x262611a823b0ba5 0x262e2ac855d0c65)) (q (w 0x1cda4c6c3ff0ba5 0x130440e46658cca 0x14944344737901e 0x10124c7c7b71102) (w 0xa0c2cc49918af2 0xf8421f499384ea 0x265e15983b4932b 0x1aec39ec7510e79)))))) (q (q (q (q (q (w 0x266e3b387389333 0x8f4167499d8d86 0x268649583b0933f 0x1d7c35749a38c82) (w 0x248439c49a58e76 0x269e12284049243 0x1d324d4c8d30e95 0x1d5c32949ab92c2)) (q (w 0x7ec000868f135b 0x26c62b88624935f 0x189a4d9c5f50c4d 0x17cc3ed49b589a6) (w 0x1cee3af873a936f 0x1ce633587390bb5 0x1f72200c4010081 0x194c00049b7936e))) (q (q (w 0x1ab418c46538caa 0xbc21f46558cd6 0x26e62f985dc8d5b 0x26ee18d88cd0c51) (w 0x26f619983350f45 0x20224dfc90b06bd 0x19a435f49c1866a 0x1afe2f986408cd3)) (q (w 0x166a4dac3371369 0x11024e1c06300ca 0x1842cd49c5882e 0xcd41da49c780be) (w 0x272e2d285949393 0x191a4e6c5f10bb5 0xdd432549cf8be2 0x191a4e9c5f113a3)))) (q (q (q (w 0xb542ef49d58b4a 0x27664a3831893af 0x258c1ad49db8762 0x1934188864692c7) (w 0x277e16a835c93bb 0x172a4f0c15d072d 0x16742e549e38af2 0x1bbe3ab86ee93cb)) (q (w 0x1d5c37149e78d9e 0x25404c89868dc7 0x27ae20b851693d3 0x1dfa4f6c5710ad5) (w 0x27be45088190566 0x12ca4f8c3d7087d 0x123c29f49f387aa 0x11024fbc3cf13eb))) (q (q (w 0x26421e49f987ba 0x135c26e83ce93f7 0x27fe1ef84b493fb 0xf3a500c1d30a89) (w 0xfe41e74a0389de 0x18dc187861a940b 0x1d7c37a4a078c62 0x282e26486269413)) (q (w 0x19ae335875b0c85 0xf0400089ad0d9d 0x7f60fe800e935b 0x191a506c3750c99) (w 0xccc3c64a0f892a 0x24fc29c4a119012 0x284e225853c927f 0x10e250ac4650a21))))) (q (q (q (q (w 0x91431a4a17882e 0x196c0fd4a198c62 0x286e4a984a28cb7 0x28760ca88cb0a71) (w 0x1a1a50fc0ef0329 0x24d40cb4a218ebe 0x288e1be81b706ba 0xd7a512c54d0bd1)) (q (w 0xa0c3234a27926a 0xc644ad81989453 0xc2c141820e9457 0x28b631a8a190c8e) (w 0xec2517c3870761 0x19ac37e49439286 0x17c4311466b8a06 0x28c62b385e90ae2))) (q (q (w 0x9601283fd0085 0x1bfa021c5770ba5 0x141c45683fd9442 0x13ac1e74a2182a6) (w 0x15c42e94a3389e2 0x18a451bc2ad146b 0x280a51cc341076a 0x232c29e4a0389d2)) (q (w 0x65251dc1971197 0x130c4aa4a3d8282 0x12d251fca1f01de 0x14742834a4187ba) (w 0x19402e843c9487 0x14144988538948b 0x176438c873e948f 0x1b043754a498e0a)))) (q (q (q (w 0x292e000840b0cbe 0x103c526c5ab0b25 0x2946046843e949f 0xeb629d83ad0c85) (w 0x181410785a90b11 0x6a41d84a538c1a 0x252e4a586f894ab 0xc6252bc1cd0ee1)) (q (w 0x296e0ca8a5992b6 0x1bde37b88c50a71 0x231625189530331 0x652465c8cb0329) (w 0x297607e895592aa 0x15a252fc1c50f55 0x298e10c8a618af6 0x14941ba818f0f55))) (q (q (w 0x1eaa532c63d0c7e 0x147c40f8a678722 0x6ec3e24a698a3a 0x1b6636c83c094d7) (w 0x48c0d481370f19 0x189c29c84a5065a 0x1d7c3a687110dea 0x207c28e863d0eba)) (q (w 0x17c424a86090932 0x1d7450484a48247 0x1474091863d01d2 0x48e2f88609103e) (w 0x83c2da821b14c1 0x298601885689413 0x28241018a530ace 0x15342f4860d0c12))))))) (q (q (q (q (q (q (w 0x24ac3214a098792 0x29b603c843c9257 0x202a537c9190c79 0x1f141d08a7186fa) (w 0x1be638c86f894e7 0x97a12ec25d11fd 0x3a53ac2eb0012 0x1b2c5174a778836)) (q (w 0x1b3435a4a798e36 0x29ee1e884388d6b 0x29f621e802b0871 0x190a538c39d14e1) (w 0x1c5e38b87190ec6 0x97a53fc37f06b9 0x298c175437186e2 0x9e412e85b5041e))) (q (q (w 0xc744044a818a9a 0x15a419382229507 0x2a0a193c54d14a6 0x15ec2b483250422) (w 0x1abc19382030b6a 0x194532875d0ebe 0x3c540859b00b6 0x167425880e9019a)) (q (w 0x1f8440b8a090792 0x126424a860d0be2 0x182440f85ef05a2 0x236a192c54d0bd2) (w 0x166c2b482230836 0x1534101827914a6 0x204c39b8122864f 0x15ec2b383d10a7e)))) (q (q (q (w 0x203c19385b5041e 0xf242ce8811064a 0x18343f088171412 0x181440e85ef092a) (w 0x48e2a685e90c12 0x2854286806511b1 0x153450485ef0246 0x1f12091c8170fc2)) (q (w 0xc9e3b88325811a 0x97a46cc1bb0a71 0x14fa504c05f04ba 0x18c1b84a5389be) (w 0x86412e8a7486e3 0x15fc2b385690062 0x166c184820f0c3a 0x16bc2a685e90bde))) (q (q (w 0x48c1e784310b56 0x1eaa091c8170fc2 0xdd409f81770316 0x6e43e241778352) (w 0x3f40ca4a758ee2 0x2a0e1a086289503 0xf0438e87570d9d 0x1494203866a8d9f)) (q (w 0x2a163d589830b36 0x6a40d781890f55 0x2a263868744950f 0x2a2e1e085ff0dae) (w 0x15fc2b482370c6d 0xf3c2d7820e951b 0x18d4547c4910c0e 0x166a548c54d151a))))) (q (q (q (q (w 0x10c42d7800904be 0x15a2549c3cf08e6 0x17aa54ac57f0432 0x192a54bc60705be) (w 0x180c1e7848f145a 0x2cc3b84a2d8b56 0x14dc29c844b0352 0x18f43ae875f0e22)) (q (w 0x25a42894a998a3a 0x8d454c881108e2 0x15a42cd821b0472 0x207c2bf84310866) (w 0x12443018a8f079e 0x167440b87e10be2 0x24ea4b4c54d0246 0x2a661e784730862))) (q (q (w 0x25a42f580d5102e 0x1b7a54dc1230a9a 0x6c1e985fd1512 0x128425184470602) (w 0x1d6c37a85370c7a 0x1bfc3b3875f0e1e 0x101c281866b0dfa 0x16d440782790b36)) (q (w 0x2a6c1e4847b08c2 0x205440685010a3a 0x11342ce85d5102e 0x187c40c854d0246) (w 0xdc428946df8c72 0xf3c21885af0b36 0x20441b8c54d08ca 0x15344b486df0bd6)))) (q (q (q (w 0x48c516881f1032 0x25ea36fc7e1102e 0x6a421e80fd00f2 0x20242a287c507a2) (w 0x2a5421883a10ace 0x2a3c1e78a930afe 0x14042a687e10922 0x205c0918a53101e)) (q (w 0x260c292866a8dff 0x166c0ee84070f56 0x82413c831f06a6 0x16d42a18a8d1522) (w 0x35423983c9091e 0x167428086ff0bd6 0x28b440f854d089a 0x1b7c4098a530fc2))) (q (q (w 0x97a36fc8170246 0x166c289806306de 0x11941e784310b5e 0x205c3f086df1022) (w 0xf021b7c54d0246 0x12fc25c86d38da6 0xf74373880f0e92 0x140c28280510816)) (q (w 0x107c2b387670dfa 0x18f41e7857f0eb6 0x20342f88491151e 0x1534226859d102a) (w 0x48c516881f0a3a 0x2a6236fc7e1102e 0x48c06a88170a02 0x6a40c887aa8dff)))))) (q (q (q (q (q (w 0x110c217853b02f2 0x1d0c39a86d50782 0x1d6c31e83010bfa 0x1bf43b386ed0e1e) (w 0x166c20385030cd6 0x9e41418285097e 0x118424985b5101e 0x17ac37f83c908f6)) (q (w 0x2054406851d0dbe 0x1534226859d0baa 0x207c1b7861f1032 0x1f8440b8123145a) (w 0xa140c78a8482f3 0x124c1b6836b06c6 0xc0c23982eb041e 0x2a3c2f580d5063e))) (q (q (w 0x204c5298a8d1522 0x11342ce850102f2 0x48c516881f0a9a 0xdbc25b87e1102e) (w 0x15a410d800e82f3 0x166c289857f00c6 0xf3c2f58431151e 0x2044232847106e2)) (q (w 0x48c40b87e102f2 0xc9421e41798a9a 0x112c09f8771150e 0x1bf429b85390a0a) (w 0x1d6c3af87670e22 0x1874189863d0eba 0x207c28e88170be2 0x35449d8472863f)))) (q (q (q (w 0x1404226831f0bd6 0x974175431f8a9a 0x24ec39b436f8432 0x10c42d58433063e) (w 0x48c2ce8817079e 0x29da18fc1791032 0x166c2b385690062 0x10be10182790b12)) (q (w 0x15a416f83e10445 0x1b7e2c4820f0ace 0x159c2b483e106dd 0x15ba1b7c2050a9a) (w 0x3c10d86ed87c2 0x282421e46fd8836 0x8ec2b783e10dff 0x1bf42a6859b06de))) (q (q (w 0x17ac217854d0dbe 0x1f8418f84690922 0x5e42a68123102e 0x159c470856e863f) (w 0x17ac2f88a6486df 0x34c06a80c9103e 0xf3c23985ab0866 0x1534091859d102e)) (q (w 0x29f4007442f8a02 0x166c238851300c6 0x153423283cf0862 0x48c3f0831f1022) (w 0x12dc29f431f902e 0x1d7c37a84a10dbf 0x48c226842f0eba 0x204c1ee880f07a2))))) (q (q (q (q (w 0x205c2a6836f063e 0x204c09189f502f2 0x1624530431f863e 0x18740318205001e) (w 0x16ac2f5859b0a26 0x11c41e783710862 0xdbc18f881108ca 0x48c40b87e102f2)) (q (w 0x15dc31841798a9a 0x106c37f859a863f 0x10fa1b8c54d001e 0x10be1f0856f0052) (w 0x16a43f0854d06e2 0xf3c23484910bd6 0x48c40b81790b4e 0x54c53941238a9a))) (q (q (w 0xdc61be835a82f3 0x143237ec6030c8d 0x17c431e46ff8826 0x23860a985068ebb) (w 0x187236bc6d70781 0x25a62f485ef0612 0xc9a4bdc8c70c45 0x202a193c1bb039a)) (q (w 0x27d60a9814314ce 0x20224f3c9e70781 0x202a504c80b073a 0xb44125836b06e2) (w 0x298638c8704945b 0x299640583a10f89 0x10f2533c0fd0631 0x29ce2cc805f80be)))) (q (q (q (w 0x14e246ac8d506b9 0x5dc3204a7794f2 0x1c043b085391486 0x191a0bbc51d0e26) (w 0x191c40f4a798c12 0x97a543c51d150b 0x14fa1b4c36904ea 0xf3a544c5e9092a)) (q (w 0x205c5448a8f881e 0x2a26091854d0b26 0x290a548c5710c45 0x1d6c382864102f2) (w 0x1adc35e87670e32 0x14741b58a2d1016 0xf8446d89c082f3 0x1d443a78a310c4e))) (q (q (w 0x17bc3f0873702ee 0x5de40e85e90be2 0x5dc35bc3dd095d 0x181440f84171022) (w 0x19c24a86090932 0x164c20385e912d6 0x2a2440981230a9a 0x19340bc881e82ef)) (q (w 0x5dc1e784131022 0x17c440b8a891026 0x19c1b484070bd2 0x25ac2a685ef0b26) (w 0x172a0bbc7e10246 0x6ac50f41798aee 0xbbe0f882ee8e0b 0x1862111c1ed0445)))))))) (q (q (q (q (q (q (q (w 0x157430d46198aba 0x97e0f7825e8c37 0x185a178c1f105e1 0x7c417646178aba) (w 0xbae0f882ea85db 0x162230ec55d0c39 0x156c2da45898ab2 0x1d3e0f889088b6b)) (q (w 0xda23b3c09113d1 0x79c128436983e2 0x17fe2aa85fe84a3 0x102a204c3b90811) (w 0x1554300440b8772 0x17f62aa85fc8c03 0xb6a16ec1e905b9 0x7a416c42db83d2))) (q (q (w 0x168e2a985a285b3 0x116222ec3bb08b9 0xeec22d44598776 0x8560f2821488b7) (w 0x152a1e9c3b707a5 0x15442ba454b83d6 0x136e08284da8aeb 0x24023f0c3d71321)) (q (w 0xee4525480b83d2 0x197632e800091b7 0x232fc65f0001 0x196400046578cae) (w 0x7e336801e8003 0x7ea32cc68f03f5 0x1a4c0fd466d8d22 0x7ee34a81fa8d1f)))) (q (q (q (w 0xf02119c69d0465 0x1b541e046918da2 0x1a4e39985b88783 0x16e234ac7310b71) (w 0x1d7c34045b98e5e 0x19ee3a8867a8d03 0x1a0a33ec7190cf9 0x1b3433f46838e32)) (q (w 0x7e366801e8cff 0x1b6a34ec7570e39 0x1d5c34c46cd8eae 0x16e63ab85b88d33) (w 0x1b92368c7590e3d 0x1d6432b46d58eb2 0x1a463ac86908caf 0x19b236dc7490e41))) (q (q (w 0x1d24369466d8e92 0x1b9639a86e88da7 0x1a3a000c7350001 0x1cd41e0468f8e6a) (w 0x19be386866e8783 0x1b5a32ec70d0cb9 0x1b0433b46d78e1a 0x1a8e36086a28cef)) (q (w 0x197a355c6c10d55 0x7b4007465f8d82 0x806100800e83db 0x3a0f9c1f3001d) (w 0x7c400741ef83de 0x7fe0ff800e83e3 0x3a360c7eb001d 0x1ffc00746e98f86))))) (q (q (q (q (w 0x1c663fd800e8e1b 0x3a38ec7a9001d 0x1dbc007471f9006 0x1e003820e801f) (w 0x83a005c00b041d 0xef42a5400d801a 0x6d451f420f8a9e 0x5dc20789f68a97)) (q (w 0x48c2a68593102e 0x1cbe0a48a7e8e43 0x1cc6005800703e1 0x28ba399c37b0761) (w 0xd041da47358682 0x1d461d287c48e93 0x1aa23abc3fd032d 0x256425147598cba))) (q (q (w 0x1ad418c475f8c4e 0x1ea60a18a808edf 0x1f0e2f584910bdd 0x14223f5c1970f89) (w 0xe1433047fb87fa 0x190c49b85068fff 0x200e1bf85250292 0xec2480c3d106dd)) (q (w 0x2902484c37d0682 0x24ac1d94991889a 0x27de06a847293d3 0x1512516c65f0e49) (w 0x11344794a3183be 0x28fe0d4854491e7 0x292e1da88b70c51 0x17442e582ad0ae2)))) (q (q (q (w 0x2a260eb854494ff 0x2c0068007130d 0x167415689e89527 0x27a62bb85cb0ba6) (w 0x2a66289805d0135 0x2a6e0898117130d 0x2a762ec89210c79 0x141254fc6cb0761)) (q (w 0x3c43af4aa1926e 0x2a8e1fe85048ebf 0xdfc0a48aa10c81 0x1cbc2eb85049543) (w 0x228c1d84aa58c82 0x128c34583b4954f 0x1f14264834101de 0x7740e988a10f1a))) (q (q (w 0x2022554c1a903be 0x62a555c7c5074a 0x50c32587ab0932 0x129a4fac13f13ea) (w 0x296a556c44107a2 0x24b43204aaf85aa 0x17cc2928387125b 0x2ace1c8864a9563)) (q (w 0x2ad62cd82790b69 0x1cd43c64ab78b26 0x22843b281e10d96 0x14941c38ab10c82) (w 0x128a39ac1a90be6 0x3c45554ab181e2 0x1b0c4ab84a301de 0x1d7e19b875e9557)))))) (q (q (q (q (q (w 0x192c1ba8aab0761 0x6a439a881f0682 0x20642298aa90f56 0x1254407878d0a8a) (w 0x14fc25b84d709d6 0x206c40e8817079e 0x17c42ec47358e42 0x1c9a555c5491553)) (q (w 0x29c440447278dae 0xd042f9875f1286 0x2ae607784a294e3 0x1d2c1d889d30c4d) (w 0x274e37d89570d96 0x2aee2d186d70e59 0x28b41074abd84e2 0x29c42d2881e945b))) (q (q (w 0x1e34229834114fe 0x12dc26b84eb101e 0x1cd42a281a90a7e 0x206c40e8817079e) (w 0x1844c344d78e42 0x291453e89868e6b 0x3f4504450b8a16 0x22d43618a3894e3)) (q (w 0x237a51cc6890d0a 0x204429f8abf891e 0x135e40b83cf09ae 0x203a550c5251541) (w 0x13a429f4ac188a6 0x135e26b8817079e 0x192c2d6830b1525 0x183c50c86350c8e)))) (q (q (q (w 0x4fc2894ac3902e 0x2b1e3078646958b 0x2a9255bc417156d 0x1412552c5250292) (w 0x2a12564c1430a4a 0x1932542c5f10be6 0xc4430c4acb8622 0x292652485028c33)) (q (w 0x1932566c02b0969 0x2a4a30cc6470c32 0x71449f4a93902e 0x2b464f3845a959f) (w 0x12c2534ca690c99 0x157c2e54ad38216 0x140c203859315ab 0x2b662a485de95af))) (q (q (w 0x140a56dc44d0a05 0x11342c98add880e 0x193256fc1770a9a 0x1862570c5d104f6) (w 0x72c1d84ae3941e 0x12bc067847695cb 0x2ba61ec8ae78966 0x18f432082710b45)) (q (w 0x2bb639585a295d7 0xf64577c5790acd 0x18f42b889e495e3 0xf145744af38c46) (w 0x2bd61ec856695d3 0x172a578c54d15e1 0x2bc40914af787f6 0x23de1f188f695f3))))) (q (q (q (q (w 0x164a57dc54d12d1 0xbf42ff4afd8a9a 0x11842f44aff8c52 0x2bfc3114b018c12) (w 0x2c0e1ec856c95ff 0x22fa582c60b0bd5 0xf142bc8afb11e6 0x2c1e20e851291e7)) (q (w 0x205c1e7846502ed 0x2c2e1c98a929613 0x176c2ec80c508b1 0x169c2098592818b) (w 0x1d463a889c088b3 0x14e24e0c9190a71 0x5da586c3b1124a 0x2c3e40b8afb078a))) (q (q (w 0xf6445f83ff095d 0x1cb45754b1182ee 0x279c0624b138dae 0x92601e824893cf) (w 0x85258ac1cb0f19 0xf0c2da4b178d36 0x2bf42cd812304f2 0x2240d34b198a9a)) (q (w 0x1eac3b8810702ba 0x72c0e281cd0f1a 0x15a258dc7c50352 0x193258ec56f07f6) (w 0xdec5674b1f86ce 0x2c861f184b2959f 0x2442494c9290329 0x4144c34b2387fe)))) (q (q (q (w 0x34c23a4b25821e 0x104c37f84758a26 0xcfc48246ff8792 0x101c56d4b27857a) (w 0x151a56dcb19161e 0x22d45794b2989ba 0x83c2ec4af392c2 0x2cb62d886189657)) (q (w 0x942597c5a514fd 0x5e234fc66d0d3e 0x1c5c29d4b318b4a 0x159c01882228e2f) (w 0x138c25940318ad2 0x12dc31a4b3387b2 0x2cde0888986966b 0x2a3431b83210061))) (q (q (w 0x169c2e543218ad2 0x2cee2d385929673 0x136627184d9079d 0x2bd2271c57d0acd) (w 0x45c5904af58afa 0x149c25c8536967b 0x13d427683ce967f 0x2d0e19683b49683)) (q (w 0x160e1e28583140d 0x18dc13d823d1525 0x15dc32685cd0c22 0x14325a2c5a513aa) (w 0x264c326447588ea 0x16ac1e749938b5a 0x2d261be83b0968f 0xeca5a5c1610a21))))))) (q (q (q (q (q (q (w 0x15dc1904b4d86fa 0x29362098a4c969f 0x2d462d6838f0c99 0x2d4e308838b0c95) (w 0x2c7e49e85ab163d 0x19325aac23d0ba5 0x2d662d68b57872a 0x2c2a554c20f1551)) (q (w 0x18da585c64b1432 0x2d762bf8b5b8696 0x16142e6823d0c6d 0x18445494b5f8b4a) (w 0xf141e484d696c3 0x2d96203850896c7 0x2d9e1c983951525 0x1eaa5b4c37d127d))) (q (q (w 0x141a5b5c51f16b2 0xde432c4b6d9262 0x2dc609186fc96df 0x1eaa5b9c37d13d1) (w 0x2dd628f864b16ce 0x297a5bbc9250a79 0x3b40ca4a5f96ce 0x130c0e5853c96f3)) (q (w 0x18f25bdc34d0f1a 0x279628e875b13ca 0x2c56549834f1629 0x19225bec54d0641) (w 0x27dc2f54b7f8b66 0x153457a49f78bd2 0x29ee2038a7a95eb 0x2a925c0c40f1275)))) (q (q (q (w 0x2e0426c4aa586fe 0x17dc3484b83902e 0x110c1e9863d0dba 0x1f125c2c3e70b7a) (w 0x140a5c3c08d11b2 0x255c49784a114f6 0x2e2e193843c9713 0x2e3627683cf081e)) (q (w 0x157c55b83c908e9 0x2e3e20b84390aee 0xf3a5c8c48f08e9 0x13d45c64b938b4e) (w 0x14e40e5878d171b 0x12dc40b8b890e1e 0x206c5c1880f08a6 0x4fc0d187ea972b))) (q (q (w 0x255c250844d0a2e 0x14e438d870f0d1a 0x10f41e8832700f2 0x203c25b81a38872) (w 0x2e5440884171706 0x2e0e1ee85668fd7 0xf4a3f5c7eb1025 0x197c46d86e1077e)) (q (w 0x141400d8051017a 0xefe25184a10a06 0x1f12370c27904bd 0x2a6c08c4b37966e) (w 0x118c01381a5164a 0xf741e784b3087e 0x46640b86b715d2 0x12ca231c58f0ba1))))) (q (q (q (q (w 0x462471c3df11c6 0x4665c0893b0836 0x46254dcac3079d 0x21c22041198a02) (w 0x22c0438986972b 0x2e661858396972f 0x102a08cc7eb0231 0x18025cdc7ef0dc6)) (q (w 0x2e762ec85df05f2 0x98415e80ff135d 0x206454988090b8e 0xc7c2b8834f069a) (w 0x17e431886351432 0x129c31e80bd0be2 0x2e6c1e884250842 0x101c028878d0872))) (q (q (w 0x141425f84b90986 0x2e2433289610a06 0x1c543888957125e 0x1f7c40688150e1e) (w 0x6ec53240bd88a6 0x18d45bd880905aa 0x17e62ec85df0be2 0x20642cf83ad0b8d)) (q (w 0x18c21d6c5710aee 0xeb434a859f0eba 0x83c39186d10dae 0x199439e875b0bf2) (w 0x20543818701125e 0x12fc29d8b3f101a 0x101c5c543ad8a6e 0x114c29d83ad0a06)))) (q (q (q (w 0x17dc54e40bd817a 0x83c2de84470da6 0x1b9c36a86db0d2a 0x141421080510816) (w 0xeb640688150a06 0x18f42f88b430c69 0x2aa22cfc5bd0b8a 0x206434a831f0da2)) (q (w 0x128c00d8b848b8f 0x171c2cf85350942 0x1b2c4a8873d0eb6 0xeb43838701125e) (w 0x114c4068815017a 0xf5c20f8a9a817b 0x101c02884391736 0x141425f84b9075b))) (q (q (w 0x205c4978b890a06 0x141229ac80d102a 0x205440b8503075a 0x16b432443ad901a) (w 0x18d42cfcb1514be 0x15f420783cf0c1e 0x152454683211716 0xeb4380873d0bf2)) (q (w 0x14ec29b84bf0972 0x114c29a870f102e 0x12e45c3843c8b8f 0xeb628183ad080e) (w 0x1d0c391820f1739 0x10fa2fbc3c10dae 0x12841e885f9864e 0x1cf42fb84b90a72)))))) (q (q (q (q (q (w 0x1dc41d6870112a2 0x171c22184470896 0x2d1440c85350e1e 0x203440a80bd103e) (w 0x203c40d84530c3e 0x2f640987eb0232 0x203c08cc3dd142d 0x14d65618474875b)) (q (w 0x18c4503849111bd 0x105c40b8535171e 0x171e2618ab08a6b 0x1996253807911d5) (w 0x20441d6849d0a69 0xf3a05ec7eb017a 0x1cd421f43ad958e 0x14d61ee893b11c6))) (q (q (w 0x1f12028c0511735 0x1d0c5ce46d38332 0x9c0cc8b368dab 0x140c22684b501d2) (w 0x1c6c387868d125e 0x23043c681cb0a72 0x101c207841b00f2 0x205c1ee893b087e)) (q (w 0x2e2c40946e7896e 0x128400d83d28e07 0x1c044a887158946 0x1c0c39ac4070a06) (w 0x188c2fa86910dba 0x14dc22384430b82 0x2e24387874b0a72 0x12dc373880f08a6)))) (q (q (q (w 0x2074409880d102a 0x12ca381c81b017a 0x1adc1ee8535019e 0x1b7439a8b8a8a6b) (w 0x170431185f50d22 0x14e429b84470886 0x114c5c4870f0e96 0x1c0c29a880f0e6e)) (q (w 0x2074409880d102a 0x1b4a2fac81b017a 0x1b4e03c80e9034a 0x1c0e1e785ab0c31) (w 0x20421dfc453077d 0x2baa2fac8190bea 0x1cf43b0863d084a 0x1b4410785d91492))) (q (q (w 0x17cc2dc86950e52 0x113424889d5103e 0xf7437386b715ce 0x10962dd881b1022) (w 0x1c4a2dcca9113c9 0x14e439ac71115e6 0x1f7e02f859a8ebb 0x109440e47eb8836)) (q (w 0x2c8c50784f6884b 0x1d2c2dc48eb8b4a 0x266c3688b2a8b73 0x16ec2f985b90d2a) (w 0x1d4431449e588a6 0x1c3c3a5857111b2 0x279440f8b891222 0x1094407873708a6))))) (q (q (q (q (w 0x207440988110bea 0x10e2212c81b017a 0x68c40745f587ae 0x204c05e84170e6e) (w 0x14d205ec4250232 0x2c943c641a38dce 0x109625b84d30966 0x1b9e31485c30769)) (q (w 0x261a46cc40f1675 0x142a4f2c7eb11c6 0x105c46f851301a6 0x246648c86408a17) (w 0x1b72463c8c70a71 0xaf433046918d22 0x175c18c4a078572 0x299607e819894bf))) (q (q (w 0x2b7a54dc4531711 0xbd44054a9d8246 0x15f41eb88be9553 0x2044281844d02ee) (w 0x2f458c8407082e 0x10f2558c70f125e 0x11a41e74ac7880e 0x261c579c17715cf)) (q (w 0x2c5640b83e107ae 0x10fc2be8af3172d 0x1fac2078b15117e 0x2bce40b854d1632) (w 0x1dc2595c3a514d5 0x14dc40c844b15e6 0x2ac605e88131562 0x2bce36b87450bf9)))) (q (q (q (w 0x2bf2558cab11039 0x2c0409183cf081e 0x2cde2a6881715ea 0x22fc59dc57d16e1) (w 0x2cdc40784a107a2 0x255c3018a25089a 0x28642cf4b3f8e1e 0x72c3c68b8d0c6a)) (q (w 0x180c40b8b3f0a72 0x29ae1d08a6a8b3f 0x204c40e859f1561 0x68c409459f817a) (w 0x20442358b0e9563 0x167c30f80bd1562 0x18f42f889f69563 0x14dc1b785bd078a))) (q (q (w 0x106c388875b162a 0x2c644b6892f081e 0x206440b8adb0a9a 0x2c622dec81f0a02) (w 0x16f44088adb882e 0x2f42cf861f1562 0x11ac46f45bd9026 0x11bc1ff89e488d7)) (q (w 0x153458888bf06de 0x187c4f2c3dd102e 0x1282558c0bd0b3e 0x27dc22683c51202) (w 0xf5c54e49018bd2 0x17c43118571117e 0x255c49788b51202 0x203c40b870f0e26))))))))) (q (q (q (q (q (q (q (q (w 0x24062a685010c3e 0x2c54091840f0b25 0x14e43f585f907ae 0x2c22480c54d1202) (w 0x153420b8a4d0bea 0x2ac448088110beb 0x2f42de859f1026 0x4e419683168b3f)) (q (w 0x88401680231012 0x1c1c4c382d10d6a 0x2b7c24984690f86 0x8440bb8123079e) (w 0x2c5445f856f0afa 0x2b6c207841b1022 0x130c3c6854d1632 0x12dc40b8535101e))) (q (q (w 0x121457945bd903a 0x106c21e49018602 0x2ac65cb8987153b 0x2b6e23781130961) (w 0x1184584c6050bd1 0x190c480863c9623 0x11c40b785169203 0x2f42de88129633)) (q (w 0x2cec31845bd8b3e 0x12dc05e85bd0c06 0x20422dec81d0b3e 0x12dc1ee889f0346) (w 0x2f42cf861f0e6e 0x10f20d1c5bd1026 0x10c42e5459f881e 0x5da2dec5771276)))) (q (q (q (w 0x23641eb83cf091e 0x227e40b854d117e 0x2cee0d18577017a 0x10e259fc1010f19) (w 0x15dc5be4b43881e 0x68c05e8b3b168b 0x283c1e74b3b903a 0x15ba591c5a51646)) (q (w 0x14e25b8c9870052 0x1f143b887110372 0x140c3b38b9712da 0x2044520844d08de) (w 0x101c208840d164a 0x12dc1ee893b087e 0x204c1e183c909fe 0x2c9659d861f017a))) (q (q (w 0x2be45788adf1021 0x14e4387892f08d6 0x2c94460878d0396 0x68c05e8813102e) (w 0xffc27b446b896e 0x227e587889f091e 0x2f22fcc3f90bf1 0x2cec30f81a3113e)) (q (w 0x2dc421f446b88d6 0x1fac1e78b1508d2 0x5dc40b854d11b2 0x20440a98a70913f) (w 0x1e420b81970332 0x23ca538c43f0872 0x14e43878957102e 0x187c39b880f0c3e))))) (q (q (q (q (w 0x1f82479c535113e 0x1f863b8878d007e 0x227c47981cd0396 0x68c05e881308d6) (w 0x27441d9446b9676 0x1b4c59184b291e7 0x109429c871b0d1a 0xf5421f843900c2)) (q (w 0x109644f83c3102e 0x1a345978a710ea1 0x187c39b85390e36 0x227c1eb8425101e) (w 0x17e40e687e0884b 0x11ac44f84250396 0x2f440981a31676 0x68e1e884a4817b))) (q (q (w 0x1c3c4ab892f077d 0x1d5c28244258a72 0x17e6260853c88d7 0x2f428e850b1021) (w 0x1102369c81f1026 0xb544ed475187c2 0x105c289475786fa 0x1bb244fc15d0fc3)) (q (w 0x11c45a549d18442 0x8841f0856c93b7 0x2b7e247847694e3 0x1844c380271482) (w 0xf7449d8535087e 0x23e44838a0895e3 0x2be61ba83b29413 0x17642f8864f1142)))) (q (q (q (w 0xffc5c185490b16 0x2904226848f079e 0x28243e2808d0222 0x103c46080790f1a) (w 0x205c49d8535087e 0xf7440d86d31026 0x12cc06786b68c9f 0x193c57846b787ba)) (q (w 0x1c3c365868d1336 0x204440788190e36 0x22d42e08a828c9f 0x20743c68a090d12) (w 0x1e43e284d91182 0x14d421f808d081e 0x14f450987711276 0xf7440c88170c9e))) (q (q (w 0x193e4098811101e 0x15ec2e682350ad9 0x193c2d2864d16ce 0x204428f87ab0da6) (w 0x203c1ee8813017a 0x34c0658a408c9f 0x22860ed818a8ee3 0x164c2ca841b04bd)) (q (w 0x16945b58a691413 0x193c25b853494d3 0x18ac5ba464f901e 0x2a7c3a04a838afe) (w 0x17c410c85d91422 0x1934543837516ce 0x159c2b685490b16 0x1eac40b8b411506)))))) (q (q (q (q (q (w 0x8e42b64a118a3e 0x18442be84051526 0x28445618b0b079e 0x147c3d5881716d6) (w 0x159c1ff836e8473 0x17c43a586229423 0x8ec38a8b7512ae 0x15bc2b386cd0ae2)) (q (w 0x18641f2858b0fde 0x203440a88170e06 0x206c22985190a36 0x170c3114a83903a) (w 0x1cec365874d0766 0x2a141ba85d90e82 0xdbc2a4858b0c9a 0x2f440b8a83078a))) (q (q (w 0x206c32784531026 0x207440c86d31022 0x114c21c840f0472 0x1b4c40d88110c9e) (w 0x14f211cc813017a 0x15ce223857312f6 0x1b363f786cd0e29 0x17dc31185f111e5)) (q (w 0x14f422385c10b8a 0x1b2c39d87130e96 0x1bec37a895112ae 0x205411c83d10942) (w 0x146428d8639101a 0x193c2298813017a 0x206436988111036 0x111e37c873e8473)))) (q (q (q (w 0x173436582ad15f1 0x2d9c2ec857b0e82 0x27542a4864d0be2 0x1eac11c8a690b4a) (w 0x114c40980bd0a3e 0x1b4c408881b0c9e 0x17de1e48b2c8473 0x23ce2bf83510c6d)) (q (w 0x23cc5b58b6116e9 0x130c3c68813017a 0x127411c84b70e6e 0x1b4c40988110c9e) (w 0xf5c27142398a16 0x193e11a822289c7 0x2a4a4bdcb3713c9 0x2c7418485670476))) (q (q (w 0x5dc2f785e907ae 0x138c09141778a9a 0x14f24f2c54d0dfa 0x1c4c3a58aff0b82) (w 0x1b5c4a889570e8a 0x48c4e746cd8d9a 0x207436683e50ae6 0x203c0bb844d13ca)) (q (w 0x1534534881912f6 0x175431c880d102a 0x2f45b585190a36 0x1b4c11c88131022) (w 0x180c50c8b7482ef 0xf9429a873687cb 0x1b4c11c8811096e 0x5de4098177017a))))) (q (q (q (q (w 0x5dc11c85f50da5 0x2e5c3b38a7482ef 0xf9622984a28473 0x101c1ee8ac10a11) (w 0x2ac229ac43d087e 0x5dc11c843f07c2 0x72c59f42399026 0x4fc4fa87c5034e)) (q (w 0x128437a896d0a6a 0xf5c40783cf08a6 0x10fc20783d107ba 0xc9c0d48817087a) (w 0x1b4c0bb85330472 0x206c40980bd1022 0x8e6409817714ae 0x2d9a299c159034d))) (q (q (w 0x63405780ad047e 0x128211fca4500da 0x103c58a453588a6 0x6a421e843f047e) (w 0x5dc19386d302ee 0x2f4409851f0f56 0x20440bb823914ae 0x10644c340bd9026)) (q (w 0x69c58d85130202 0x6a41d481bb02ba 0x72c3c68a6b1656 0xc9c4098177017a) (w 0x7143d5881302ee 0x206a05ec81302ee 0x140c226845315f6 0x205c0cc868712da)))) (q (q (q (w 0x1f1407780bd16c6 0x17cc4a14177901e 0x8fe1e885348473 0x103c26b43278872) (w 0x2f421e843f07f2 0x3bc22988c48ae7 0x1b365c089fc8beb 0x205c05e85f5101e)) (q (w 0xfe445f46d3896e 0x1d9e390873787fe 0x15cc03c86d31036 0x15ce3c680bd1022) (w 0x74c0ee87c50a16 0x2f429f85450352 0x140c4b784a68da7 0x20562a280bc9027))) (q (q (w 0x206640b86cd0179 0x27bc2cf85730649 0x20742e88a0309e6 0x190c2f982ad0b3a) (w 0x1d6c4c186410766 0x203c2298b890d86 0x205c05e84b71032 0x1eac40f88110a4a)) (q (w 0xc9640a81a90da6 0x14fa2b9c93306bd 0x24ea192c0bd064a 0x205c05e89fd081a) (w 0x20561fc8a16881b 0x175437f44d789ae 0x103405e84d70dff 0xc9605e853f064a))))))) (q (q (q (q (q (q (w 0x1e4203819f02ed 0x6a43c6843f0872 0x13bc26e84f107f2 0x2044292853f0a8a) (w 0x1c8436987ab103e 0x142c05e83251036 0x17d40cf87c482ef 0x1e342cf8079064b)) (q (w 0x2f42a281a9101e 0x205c50184df09e6 0xc92206c4b7017a 0x1e3425b85450352) (w 0x1e426e880f09e2 0x1c0c05e83f9087e 0x2f40bb881716c6 0x5de408881b081a))) (q (q (w 0x14fa192c5b102f1 0x2f43b380bd02ee 0x2f628580bd0a7e 0x28aa0bbc6110c69) (w 0x125430d440d81da 0x13762a685ea89af 0xdba277c1490a09 0x33c0f6436f8a9a)) (q (w 0x17cc49644f1805a 0x20d41c887ac8a17 0x2da2369c51d0a3e 0x121c17d47218a3a) (w 0x5ec115826d0856 0x5643f2426d82fa 0x10ae2968a7685f7 0x20ca243c5b7123d)))) (q (q (q (w 0x249c5a647678682 0x15342cd47ab8a3a 0x205e2db882e9023 0xbea40cc3df087d) (w 0x24ac5a642fb82b6 0x207e1378642903b 0x197e0a5814f0cbd 0x247e19d83810761)) (q (w 0xe041d882fd0c81 0xabc158865885fb 0xdf44df8b4c925b 0x5340a8865c92f7) (w 0x261e28f8ace9307 0xce61bb83390761 0xac615782b103f5 0x1f924e7c40f1161))) (q (q (w 0x2796416800d0016 0x1a42243c487087d 0xefc38a85230a42 0xefe229892f12ae) (w 0x2022290c5f30bb1 0x193a348c5b70552 0x20ba14fc029053e 0x15b414f85d30d22)) (q (w 0xa7e1fc83ff087e 0x193e2f9851d0eb9 0x2792348c51f148d 0x2343b94715800e) (w 0x14e40da81c90f8e 0x147421f8a9b0e1e 0x1364414878f104a 0x5e42d38a031682))))) (q (q (q (q (w 0x12dc4168b31106a 0xefc2dc41c99062 0x72c3c743bf8be6 0xfc41df88251182) (w 0x14dc3b088b50c46 0x147432787350c7a 0x20ac3f18823105a 0x1d6a1dfc5f3096e)) (q (w 0x10fa2dcc63d1536 0x1f1c2fa864f80f2 0x16e429287ad03a6 0x15143c788250352) (w 0xefc4148a3313fa 0x169c2d288350be6 0x20c425b882d0b3a 0x1eb450087c68b73))) (q (q (w 0x147429281511052 0x101c32e85030a12 0x83c05f85930e46 0x17642ee801b0a92) (w 0x208c22985350946 0x1d243c7401b8fc6 0x20a42a284e10352 0x36409347358a3a)) (q (w 0x3a45528343006a 0x12d458982d90cda 0x113422b845105ee 0x19cc10785d90bb6) (w 0x1ca4395869d0d4a 0x138420f878f15d6 0x1f8c411882d13fa 0x18f413884b71056)))) (q (q (q (w 0xb6201ac5f30c82 0x176c22b82f706fa 0x1a74352820f0bb2 0x14dc2148aeb0e52) (w 0x18f432080351052 0x248c00d88250e6a 0x255c497899b12c2 0x1d4c365867f0cd2)) (q (w 0x188c3aa874b0e9a 0x20c42dd84b70be6 0x174415685cb0ae2 0x6e0e488330b72) (w 0x6c41a85f71645 0x2d3200dc82d0392 0xe7c3e38821036e 0x285c4134035874e))) (q (q (w 0x123c2f4401b8036 0x23641e74127892a 0x20b400d854d024e 0xd441a401b853e) (w 0x162c3428a0f0d86 0x15bc15f81b711f2 0x209c1cf82a91042 0x23c3b98079157e)) (q (w 0x121c3e385b71012 0x2d0c1e78439087e 0x20b414f801b105e 0xd62fa878e8037) (w 0x2a420e4c3a70f8d 0x153409343438be6 0x114c46d850888a3 0x114c50d88ac88af)))))) (q (q (q (q (q (w 0x16e60498440890f 0x11ca339c0930879 0x106c3394729891e 0x6a427680348ce7) (w 0x1eb42f981891066 0x25b439d8ac90bb2 0x209c29a84530dea 0xf3c41a8497157e)) (q (w 0x15342d385a51062 0x20b43f585990a92 0x1e420d83d1053e 0x2443e3805500ba) (w 0x6c1ee8825153a 0x19cc40485b7105e 0x2cc42fb4035896e 0x109428e88351646))) (q (q (w 0x1f8c411882d1062 0x17c01a4055896e 0x147429b40358836 0x1e3c2f988ce8a6f) (w 0x24243c746739066 0x13a427581a91066 0x169c56a44eb8a8a 0xa9c21e472b91b2)) (q (w 0x2d323a4c5990e6b 0x14d40db82bf0d16 0x1dcc1cf88271042 0x103c1e489cf08ea) (w 0xf442a68831104a 0x20d4395882f07ba 0x114c4b8474d8b56 0x1cd42cd475d8a6a)))) (q (q (q (w 0x27ec3e387490e9a 0x20bc2db8809081e 0x1cae00d84b70e56 0x147428184070e91) (w 0x280c51986728e93 0x25b422987491052 0x14d44ab874b0dea 0xf4425b8abf104e)) (q (w 0xf3c50788350036 0x19ce416829f0e56 0x280c41983430b95 0x2b5a1a1c4b7105a) (w 0x20bc1a188290a3a 0x114c33988090b6e 0x255c3a586f512da 0x12dc55f88270a6a))) (q (q (w 0x283c41a801b07a2 0x20b414f872b079e 0x152339c8310687 0x13b4414878f036a) (w 0x1aac16c405589d2 0x83c17a872509d6 0x17742ec86271052 0x15441985f3077e)) (q (w 0xd41f087e5016a 0x1d2c39d86fb0d96 0x114c339859d12ae 0x12dc41285350dea) (w 0x209c00d83d11062 0xa7c39583cf157e 0x13446d4055905a 0x65c05a852301f6))))) (q (q (q (q (w 0x1f943ae8509032a 0x6441f0813f0352 0x16d41428283031e 0x18e456487ad00aa) (w 0x114c24b80350fc6 0x1bd44b686fb0d1a 0xf3c55f88270a6a 0x12dc416829f0e56)) (q (w 0x19cc00d83d11062 0x6ec2974055904a 0x1b9407d870b115a 0x108c029840b11b6) (w 0x54c3ae850906be 0x1f8c0ba83911042 0x1bec334868d08a6 0x20d429a86f512da))) (q (q (w 0x1c143c742d986ea 0x1d7428f88291466 0x2d416c87ad0286 0x20d432583e10fca) (w 0x14d437d868d00aa 0x6c1e884b7104a 0x209c24a847b006a 0xa7c39583cf157e)) (q (w 0x6c1ee8831105a 0x1561ee801a806b 0x20ca0e4c0350391 0x14742f988291406) (w 0xd0c2ce86430c7e 0x20d41d0882106fa 0x20242db882f1646 0x14d437a89610392)))) (q (q (q (w 0xd43e38055104a 0x6c1e884b71062 0x1cac1e78abf104e 0xf3c228882d053e) (w 0x6e14f882d0e56 0x143201ac5f31231 0x192a02ac51301a6 0x3bc4bc41c98726)) (q (w 0xb6659c8a02853f 0x15a217ac5a702f1 0xdf411c4343842e 0x125e2d385d0877f) (w 0x140a274c59d0ba1 0x1282275c5391262 0x13f2276c50912de 0x1c5227dc4fb078a))) (q (q (w 0x57c0c544fd905a 0x153455a40e181c2 0xffc1e7467395fa 0xb8c30385ea8dcb) (w 0x1c2e13d85d08e0b 0x6240c5828100e9 0x1cae0a181968e2b 0x10e23a4c3d7079d)) (q (w 0xb542ed474d8832 0x17644d2831a8ebb 0x18c431b85f1065a 0x12bc27884b2919f) (w 0x15c410889ba9213 0xeca48cc5670ade 0x25241da4931937e 0x25e656f84b292e3)))))))) (q (q (q (q (q (q (q (w 0xbaa4ddc0cd03e1 0x27962f785e90612 0x88a4b8c33312e1 0x27d62b3856f0476) (w 0x27ee1bd81c30765 0x12ca50bc0db026d 0x295e1ef89ff091e 0x164a534c493026d)) (q (w 0x15b2370c59b0dc2 0xf742b74a6b87fe 0x29de1ee89f494eb 0x1772541c44d0bbd) (w 0xb5418b4a8585aa 0x2a461ee843e950f 0x26ba549c4a9087d 0x221254fc3bd0a9e))) (q (q (w 0xfec2594ab18b96 0x250418b4ab587fe 0xac2b74ac18d86 0x10dc3704ac38052) (w 0x2b561598b4c959f 0x15a24d5c9ab0c7d 0x12543194ad78aee 0x2bc604a899495d7)) (q (w 0x1cc2535c3d714d5 0x15641b585950b5a 0x2864318874f0606 0xd8c3254af98c6a) (w 0x18ca1b1c6030bd6 0xbac3a7820d0dca 0x35457c83630dcb 0xd8e30185eb0bd2)))) (q (q (q (w 0x192257cc5ab0c8d 0x156439885ad071e 0x2864318874f0606 0x49c1b14aff8c6a) (w 0x17a406a8af915fe 0x16d21b1c6030bd6 0xd4c101823d0ba6 0x2d041e783ff0c66)) (q (w 0xdac38285950ab6 0x17a406a83630dca 0x166a372c1270bd6 0x7ba57cc5950862) (w 0x10c43f580d514fa 0xa8c2b74aff95f2 0x10544fb825f0952 0x82457f85930826))) (q (q (w 0x1b9457c836b05d6 0x49c2f585e901aa 0x1b9607e84a28953 0x1f5a57fc5a90b29) (w 0x2c2e41789771502 0x20bc585895b062d 0xf842b782110b6e 0x256e168841b03e2)) (q (w 0x21bc3eb81430f71 0x4d40d4895b0b6e 0xf842b784f10046 0xd4c0c7841b03e2) (w 0xe841cf836d0246 0xf3c58884650926 0x166c57c8aff065a 0x9542ca82850506))))) (q (q (q (q (w 0x18d418187310e9e 0x12a431885591432 0x48e2f585e901aa 0x48a1b6c0fd1455) (w 0x48e25486310afa 0x222400580070e19 0x2c00387e88953 0x1ba24adc00d1082)) (q (w 0x343ea80070016 0x26ac3124a2b8faa 0x231e46386269357 0x15a2585c54d0add) (w 0x16b42ca4b0f8a9a 0x193430b4b1184a6 0x147428f87be8c2f 0x21cc26987969627))) (q (q (w 0x20f428f87ae962b 0x2c962d285cc9637 0x21d2595c5f3118d 0x2c4e58987b50a5a) (w 0xf92596c5f310e1 0x2c4c4c746f78dee 0x189c25b8542931f 0x2b0656083ae9627)) (q (w 0x2cbe16382c31455 0x14fa59bc25315fd 0xfc09a4b3b824e 0x169456589d4967f) (w 0x2d2e2bb85cc9597 0x2d86308838b0c91 0x18da5b1c5851221 0x2d8c5154b5596aa)))) (q (q (q (w 0x2da62d2864896cf 0x1844325830b0c65 0x14425b3c57716ce 0xffc2c44b6b82ce) (w 0x1f12317c62f048a 0x14743e74b718b6e 0x248c5b5853916eb 0xe1c3a987c90f4e)) (q (w 0xd044a1862706fa 0x243704b6b8396 0x2dee10c821705d6 0x17bc303825d1456) (w 0x2dc25bec54d0bd2 0x15fc3eb8569042e 0x181c1e78a2b11b2 0x2e162a687d50c0a))) (q (q (w 0x354374854d0fd5 0xf842a68b850bd6 0x103c5734b8587ae 0x9e412b8afd0dd2) (w 0xf5c1f087d5170a 0xf3c23486e895cf 0x2b9c2cd8af90836 0xf5c1f0854d0faa)) (q (w 0x2e162bf856895cf 0x2bf42d78b7d1456 0x181c1e78af9081e 0x1f5457385e90c0a) (w 0x16be1eb83e10a9a 0x141425d84c500a1 0x255c49784a10a06 0x1e9c292863d0eb6)))))) (q (q (q (q (q (w 0x11c406987cf031e 0x11343e687d30f96 0x1f4e3f586e880a3 0x17c430e831100a1) (w 0x1f4c23880c913ee 0x10cc2d587dd12d2 0x107c2078afd0b3a 0x1f6c2a687d50792)) (q (w 0x1e9c0d4818880a3 0x19a4387872f0a72 0x130425086fb12ae 0x1f7429f87d10a3a) (w 0x2b9e2db87d68fa7 0x1f243e287d30b4a 0x97412d806300b2 0x1ba420d8afd0b36))) (q (q (w 0x119424984690f9e 0xb4422887cd089a 0x15a202cc54d0f86 0x974515857b16f6) (w 0x2bf42cd867304f2 0x26a4311425d8a9a 0xc43d385710e5e 0xda41018277031e)) (q (w 0xda63e482d104be 0x2cbc515857b0b9d 0xda62c78369166e 0x15a435a82111205) (w 0x28ac31e857b0eca 0xda42ca8aff0b3a 0x14fc3e8851d0982 0xda63e3841b05a2)))) (q (q (q (w 0xa14141818f0f4d 0x1f742ce85b51006 0x94c2c480308fa7 0x134c5b549a98406) (w 0x4e459d87890fa2 0x85c2b48245048e 0x25ac4d48a2b04be 0x3443e483690fa6)) (q (w 0x1ba447f89bb05ce 0x1f7412e84070836 0x183424c86090f9e 0x1642f488df0be2) (w 0x1441e784510f86 0xf5c3e685af0fb6 0x15343ea83dd07c2 0x1074374405187a2))) (q (q (w 0x13243af405988e2 0x169c2bc83ce84bb 0x16241e1867286d3 0x181c24cc60b06d2) (w 0x28ac16f85eb0f86 0x96c12b8afd13ea 0x8ec3ea800300ce 0x14445f854d0ade)) (q (w 0x35410f86e884af 0x1c142f485eb04be 0x87c12f45af8c0e 0x17ac06a82e30dd2) (w 0x183424c47058bd2 0x163c51585af0e0a 0x15bc11d87d504f2 0x95c02888bf0a9a))))) (q (q (q (q (w 0x8741ce825e8933 0x1d7c21789f48ebf 0x1442b782570412 0x246c0c547d38a9a) (w 0x140c0a4851d0f4e 0xcd4312491b8a12 0x1e2448d8701116a 0x34c3e787cd04ba)) (q (w 0x23d4374805908de 0x1f1c3e98289043e 0x25a43ee844d0ebe 0x183418883130c16) (w 0x16bc38287db0be2 0x15342b787d50412 0x95c02888bf0ae2 0x16624c8afd080e))) (q (q (w 0x94c3e285d115cd 0x126402c8a2b04e6 0x22fc2a6856f0476 0x106c374405980a2) (w 0x1f5c2db87c5043e 0x166c028856f0b4a 0x95e2a680590b2a 0x82410e839f05d5)) (q (w 0x18742f5849996e2 0x15bc11d8589078a 0x8243eb8051117e 0x165412b8af90b6a) (w 0x1f0a2d7c54d00b2 0x16bc2be83cf0932 0x22fc3ea87d70b6a 0x2be42ca80510ade)))) (q (q (q (w 0x126612b854d00b2 0x130419b80f11231 0x14fc09c87d10f12 0x15bc4fa802d0046) (w 0x63a016c7cd0f8e 0x87c374805b00ca 0x1f3c40187a7005a 0x17a43e4846108ca)) (q (w 0xb8c1828303060e 0x11443e1860d05be 0x2bfc1b487db1456 0x95c3ee84990aee) (w 0x22fc2b7823b0faa 0x16742cd840700a2 0xb62a680590b2a 0xda451582e50f85))) (q (q (w 0x15bc11d87d515fe 0x1642ca8051117e 0xdba12bc02d0a9a 0xf3a182c3c50c0a) (w 0x16b418289690afa 0x35417285e91456 0x22fc2b7823b0faa 0x16457c859500a2)) (q (w 0xb612b802d0a9a 0xc1651585ad0c39 0xc14104860b0b69 0x17ac3e183cf0afa) (w 0x165457c8257005a 0x22fc2b7823b00b2 0xb63ea854d00a2 0x10f2028c3290965))))))) (q (q (q (q (q (q (w 0x13243c84059882e 0x13243c74257908e 0x13243cc43059066 0x130c43f43078982) (w 0x1e52194c3070f46 0x1e221b7c85b09a6 0x354177449989a6 0x21f22d7c3090bca)) (q (w 0x1d22f2c7a10986 0x193402b80758866 0x1f6202bc18b0322 0x6ac5bc402d805a) (w 0x1a8e35186ea8357 0x23f43b681cd0fa1 0x1d7e2d5864c8e0b 0x1f1608081070fc9))) (q (q (w 0xdba3e9c1d90a89 0x4243e24307860e 0x3861c480e086df 0x160a398c00d0e61) (w 0x7ac54f43c7878e 0xda62ad83688b07 0x2bca3e2c3bb15a1 0xee45cd48038aaa)) (q (w 0x23f6420895a91eb 0x24663e1861d0bd5 0x22c248dc0271599 0x17cc472495b882e) (w 0x101c27648e58a6a 0x16224b4c43d07a2 0x97a4d4c569163a 0x25ac57e806704e6)))) (q (q (q (w 0xc461888632953f 0x2b362ca8af90b69 0x1c005800d0e3d 0x17cc433488d911a) (w 0x24dc3204ad190c6 0x16342e649379592 0x2cbe22985d895e7 0x185e2d9861716fd)) (q (w 0x1c005800d03e5 0x340f64b6b8aae 0x186e248861a96e3 0x1d42182c3051049) (w 0x59c2894751812e 0x17602e86e896f3 0x27b25bdc4c907c9 0x13cc08d49ed87a2))) (q (q (w 0x9c02e4b7d89be 0x2dfe39d85da80bb 0x14e2490c9210d7d 0xb5418c4035806a) (w 0xd1c1a58b6a970f 0x28a6514864a9713 0x2e2e006800703dd 0xc25c6c1410f69)) (q (w 0x180c3194b8f8aee 0x2e360a98b8c972f 0x2e6e07e80ed0f29 0x2c00680070fe9) (w 0x5240a987a6973f 0x2e8e0a187ae9743 0x1e443e480ef1071 0x1e3c0778824974b))))) (q (q (q (q (w 0x21e45cf4ba79736 0x12a600684a890f3 0x12c25cfc0fd0635 0xb8c5824ba99376) (w 0xccc0d983b09757 0xd740278250975b 0x1fc4c24baf86b6 0x114c5424bb18566)) (q (w 0x17f43558746950b 0x2cd2355c2f905b6 0x15643184b358be2 0x24ac4824bb38aba) (w 0x2ed600482ea9257 0x24de1c38525126d 0x2aba2b9c5730a0d 0x65a5dbc825174e))) (q (q (w 0x1fc3e64bb980fe 0x2ef63658ae49777 0x1ffa5dfc41710b1 0x149c36c47ff8702) (w 0x16dc43045278a52 0x87e10f86ec9783 0x645d781f50429 0x25045c382d5150e)) (q (w 0x6410a46ed91a6 0x2f160af891c9787 0x1a9a5e3c20505d5 0x1d725e4c38f0716) (w 0x26523aec86315a2 0x25741da4bcb8116 0x196434c8214979b 0x25aa34cc019042b)))) (q (q (q (w 0x276c3d94bcf84a6 0x2f4628e852d10b2 0x1525e9c51d0a75 0x82448c4bd5882e) (w 0x2f6611a803097af 0x29f25edc6ef1259 0x266c4f34bdd882e 0x132c267851d0a52)) (q (w 0xec411c89a30d86 0x21c20c843c93cf 0xfbc1378aba97bf 0x14e4321847d0842) (w 0x248c3ad85050a76 0x15cc35e88d314c2 0x14740a9897b06be 0x194a23ec1bb06fa))) (q (q (w 0x15dc3194be1829e 0x171424b886097c7 0x18d425b8b411192 0x243c1d9895d055a) (w 0x1af4491885f0376 0x234c3618bad0f2a 0x125e412837d06b6 0x21944ae8ad11625)) (q (w 0x13cc31a4b138c72 0x216c0ee8b1317cb 0x1e5435d88b5092e 0xd6c46986c3175a) (w 0x20941be886305aa 0x17ac2c8873497cf 0xc6c00b81988b23 0x234c1af865f01f2)))))) (q (q (w 0x1b0c29386851282 0x250c1d889a3099e 0x2174425886512ba 0x6ec1be88250fda) (w 0x2e1610b8b848e6b 0xa9c02c4be98a9a 0x181c5f486a6854f 0x92c2c885f10e6a)) (q (w 0x19b4576473584a6 0x9bc2df852915db 0xecc2f8863f0c82 0xcbc361875b092e) (w 0x243c469832d0662 0x1cd443182d506b6 0x20943f6885d0376 0x39ac24b06fa)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(13,14564114486),(15,130868802688602808906743815),(18,109412682498185),(22,10604134430),(24,1044959370579132584),(26,309521584070576447957808676896),(33,16712081584),(40,972895730301067431),(42,14698496147),(43,76471494841104117466824848),(44,1794190),(46,5829869268257387700254),(47,13557391499),(58,1067447679351627914),(94,1425454),(98,916177787583101432530488442964),(112,842272646859301011),(140,1794263),(145,1121530463943147702),(147,133605831155925),(187,1139547609419415733),(188,16712081644),(209,1540340479873966102),(213,10551785325185745502233),(228,139104596959389),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(263,2900067),(266,247603725590029680316829155334),(271,15168036999),(273,819750800968704134),(281,125732122414916735919767560),(284,37783396492985339107278880),(287,12618469225971206258775),(292,70124486732194071539032209),(296,1342097980676988938),(299,9150422813659485626426),(302,4464634531228745654297),(303,837765199746654346),(310,212523165492200682788326650029407069528578917757329434),(335,26599578080260235488075790),(339,14698274987),(344,14905419600110645796898),(364,9187564043776204480729),(365,11289920813158069854226),(366,11289920815357093109778),(373,837769598330101906),(374,1089973376620331187),(375,1089973376486105234),(376,1089973376620322962),(378,16712081613),(381,6715331001493094449206),(382,14020966716625668972576),(386,9150548930945954291766),(387,1008923974476701785),(392,1121523863249158325),(399,136905574195416),(400,1121523865732448430),(402,139104932995277),(403,12618482736770088370263),(404,1117015863091470423),(412,1441184319908610073),(417,127558516859049),(433,1139547611231699126),(436,132507057856724),(438,26296202859679909463449614),(439,716156463526002742),(440,1414199006430904362),(470,9335174027361922941128),(479,37783396492985339040170016),(480,14794739153262386675778),(483,9298280542513911234761),(489,179225227747334),(498,12618090910408166268950),(510,2842911),(512,977373487780929670),(516,181425459003467),(517,181424519471114),(518,16926990841650492131713038),(530,2332717292596215017449750878502944),(533,4612122915973512822813),(535,1851527),(547,3039575),(552,16309231829),(555,57491443520133415535762473393254907910),(556,132506319544525),(557,12470512451469814947858),(558,12470512453668838203410),(561,132504775688363),(565,27808651527870649867649038),(570,1089991520709935306),(574,2535578529251983296754866769444895),(579,284753715345052498618726211606),(587,332151150696137201868571948768094056693791),(588,5829855740962542395422),(596,8929251051358054056050),(619,1135041812513890484),(620,1121521666105204940),(621,118211795427475),(622,16376553650),(625,16711958729),(628,16174678125),(629,29319845736440270149992480),(630,27506309415048039130251290),(631,12765561280206010277917),(632,116009685147786),(637,1117015867454570648),(638,819754099772031030),(645,37783396492987538130468896),(656,13651153631026661310546),(659,123315045737123898500644930),(665,5903674262249538740366),(666,12618090910408166268998),(667,12987070831177367224400),(677,3579060201952221806617),(697,27808651491857247890653210),(698,1621353595046060072),(705,29922832695026112912244742),(708,1117024664621220008),(712,1099011911687987371),(715,124258572689581),(719,1679502),(721,1639371844329504812),(727,134704335896755),(730,1135039063399170220),(732,111063963394187),(734,136905372655821),(739,12618009843415447429145),(754,8929233021562488823895),(762,284753715345052483775252078606),(763,1139547061408899277),(764,12987052816778589241376),(766,13724918087124272185396),(767,13724936101522781667380),(768,13724936103172250435636),(779,76473708765689468830515373),(780,1139547061408858324),(781,1135041812513841332),(782,1135043461982617780),(791,131957033476281),(807,1622031),(809,14351864145614343323654),(810,1860017436120989718),(811,14499438098204019736582),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,123615100291544634567647238),(816,15089887040847405711394),(817,3449143),(818,12618482721376321060879),(819,3514655),(820,3547451),(821,37782916774058281973399612),(822,14647165183078376472610),(823,3318025),(825,1135040712867938506),(827,3350805),(829,3449113),(830,3514649),(831,3547417),(832,3416349),(833,3514653),(834,3383583),(837,2810177),(838,3547423),(839,14794739135668052885538),(840,29319808829438021958082586),(841,26576027694),(842,26307592238),(843,1139547611231617208),(844,247603725590029680316829155351),(846,3187043),(847,247603725590029681966163705866),(849,2711851),(850,3186995),(851,963869287847886934),(853,36272091640008663909163026),(854,10134601863),(856,1896046233139855382),(858,3547447),(859,14497276051),(860,3416379),(863,14020088512500852293692),(864,80273610948675),(869,3547457),(870,125359426838743),(871,13097638698481107927106),(872,3219811),(873,57128644878783260614418486),(874,990463861641951598581708914770),(875,14942313105852063088706),(876,15052993570294320398402),(877,3252579),(879,1843289),(880,1017924578943811722),(881,3187019),(882,12617969311018801094687),(883,113650833504979999760252960),(884,711649014735487006),(886,8377373067431844734794669190733870),(887,3187027),(889,1117015865104793657),(891,284755528881373903497283764246),(892,3514711),(894,139104933011692),(895,120410886217843),(897,9335169527060830519496),(898,123155906691105),(900,12876277769596593307714),(901,132506990387373),(902,1089951383434608754),(906,61661120465599488792330378),(907,37782916796576829731733536),(908,1080944184179867760),(910,702641815480746012),(911,1116972981198831736),(912,37782510941183409924735008),(915,13318999627365622546498),(916,981904030141407378),(917,10551947455322220896270),(919,11585118278274758623261),(920,1026919683100868776),(921,1441184320109936669),(922,35560540726553915003746991646888648735),(923,16309231817),(924,1860050425496748082),(925,3416435),(926,3449203),(932,125358554316999),(934,14698463371),(935,837771247731761298),(936,13557424263),(939,37783174879837282938126358),(940,11326598117525976858630),(942,7505115548278825726657081645686839),(943,16980222140),(947,1116992766971658265),(951,1950089428668399638),(952,14429675667),(980,86441553801710807428620317),(981,37782510941179011878223904),(993,133605831123122),(994,282280555275775397087943393298),(1001,15100797073),(1007,15168258187),(1008,1794202),(1010,819735405792378934),(1012,837749804301860922),(1013,1851531),(1015,14315123807345938333762),(1017,981864992377716826),(1018,1008886590141939808),(1019,7822338331537795268742),(1021,1292583126337929242),(1023,15089999657227509891106),(1025,297140974714950986839901093940),(1027,1135006073687965820),(1029,282280554095039643588122443794),(1032,16309108906),(1033,27808651550416138681237526),(1034,14698619081),(1035,131953609588783),(1036,14429569159),(1038,37782916774041237999452192),(1039,14020088496554242351149),(1084,1008905284121591904),(1094,1116991675178483832),(1103,14698143901),(1104,6936682921528952782993),(1105,2629919),(1106,1445673074652561430),(1107,129755929600175),(1108,157783945510944),(1109,9150666047626010296409),(1110,10551947470165694996502),(1111,6420237140058287759494),(1112,13557424273),(1113,157783677075488),(1114,3449209),(1115,3088705),(1116,1445722008624889912),(1117,4464634540572849602592),(1118,8264979067335235330075),(1119,16309354694),(1120,1026940026482163865),(1121,1697874653785276430),(1122,26599578134303431016497166),(1123,36574286124867380446691360),(1124,1585320401054597151),(1125,29319698112917294823981078),(1126,3088695),(1127,5050894460773731803735194545209366),(1128,1896081971361808440),(1129,3383611),(1130,1589803657770450970),(1131,8855148803293056737310),(1132,16175087821),(1133,2804242887868810346502),(1134,117659422040150),(1135,1794258),(1136,12765561280205473407007),(1137,14497276039),(1138,309521584070549424160954171448),(1139,15975290227836303171598),(1140,8855419025868775497821),(1141,9335169526510806311126),(1142,86441553801713007995387935),(1143,1080949679992578107),(1144,1163335),(1145,136903694557337),(1146,3689727158897085054986),(1147,118761685459079),(1148,10551947470165694996494),(1149,10551974509357457203214),(1150,837768498281513018),(1151,1094477525801844870),(1152,517249969341432039186687935647780430217282),(1153,1396182408629731366),(1154,1441220604195176496),(1155,10551974489564368805902),(1156,972895730300936330),(1157,2629947),(1158,1445688469694595114),(1159,37782510797050629058805791),(1160,16980517096),(1161,127558516924591),(1162,1139547611231568050),(1163,2213825479221526577166),(1164,9298276039463032750258),(1165,118211594018951),(1166,963850593868234838),(1167,1441220608355901472),(1168,13688047119174080364604),(1169,3514721),(1170,2892097),(1171,1445708812874547232),(1172,29319845686869884500394006),(1173,37782916774041237999517744),(1174,14315123789751940145186),(1175,3383643),(1176,2213875027614258954266),(1177,2842939),(1178,2580767),(1179,4612208486017445126173),(1180,1134987379708313724),(1181,1761482),(1182,14698520730),(1183,3579082729847909646368),(1184,3383607),(1185,4464634531777025081376),(1186,238048294338592),(1187,2629943),(1188,1445686270402805782),(1189,2810167),(1190,1292563883072208918),(1191,2072805),(1192,3449175),(1193,2810143),(1194,26599578080260235488083990),(1195,3383639),(1196,3088727),(1197,14698274961),(1198,1117010367546572857),(1199,9150593984536427307062),(1200,3416445),(1201,1400652473420890154),(1202,18136064257745605194104854),(1203,1139547611231699122),(1204,60149298811020685395771418),(1205,16309387434),(1206,3416411),(1207,2842967),(1208,2029358041783033077782),(1209,1135044010932404336),(1210,12765664863547799822362),(1211,1121524414682103894),(1212,73148055835491134084399250),(1213,4611951757196500664346),(1214,127556637876399),(1215,138548934582331),(1216,1089973374874959933),(1217,122407096840658888262115334),(1218,2066251526631850164238),(1219,3579078226248215167005),(1220,16174620839),(1221,16711983288),(1222,132505715417264),(1223,1135030266030686301),(1224,14429634643),(1225,16980197549),(1226,1163399),(1227,1441182670238515217),(1228,3039547),(1229,3383667),(1230,3039553),(1231,833263249520951440),(1232,209460992081952),(1233,4612208486565724749856),(1234,3039543),(1235,7969898772231695442056),(1236,1117024664151195814),(1237,37783396497499936803749944),(1238,2028448957264014187361744988487686),(1239,2028404384168011861222355525255174),(1240,1693481561117065272),(1241,13872496542212319518776),(1242,13872496542762679066649),(1243,9298275992726473170974),(1244,13651153631026661179442),(1245,98416425255046),(1246,136349642858551),(1247,1445688469694529562),(1248,1715924790516842528),(1249,15167873163),(1250,14698463374),(1251,15167774859),(1252,1441218404903419936),(1253,139104396001450),(1254,1666466560019808306),(1255,13758750865),(1256,15168102535),(1257,12655605911796836663328),(1258,16980541681),(1259,13651108582383788974135),(1260,1445686270402904086),(1261,133605360902291),(1262,16980476085),(1263,11585073225236054728730),(1264,66195662330929307807113371),(1265,16175169737),(1266,8966135548799832473746),(1267,1393961290849892344165628883266785428023738400),(1268,9187563984943204237344),(1269,14698561690),(1270,124255954870343),(1271,131953073455153),(1272,1646734),(1273,118761685852310),(1274,1017922379652120710),(1275,9003105606939157643476),(1276,14430060686),(1277,1441184319573041169),(1278,1026944424662982860),(1279,118211594076295),(1280,15100797085),(1281,1121521666642092236),(1282,1026940026280837319),(1283,15089945614031377539106),(1284,1062973769357050028),(1285,13872496542762007986201),(1286,16980475965),(1287,139104060383445),(1288,9150666049830000468166),(1289,12987016787981636993041),(1290,133605361361050),(1291,65288783381671362860073107),(1292,136905573990569),(1293,1292581477406097430),(1294,29319845722898681519357974),(1295,10551929440923711389721),(1296,27808651491856696322809878),(1297,37781108803954884980383758),(1298,16376553682),(1299,1292566082363932698),(1300,16980541613),(1301,810742502202261534),(1302,3652752582862803386374),(1303,1441220603993653277),(1304,15100780689),(1305,1026944424662892697),(1306,16174678121),(1307,16174096433),(1308,10589516532345838239769),(1309,29319698112917294823981070),(1310,10551803340134145040406),(1311,1843233),(1312,14430126230),(1313,12765709902292852490266),(1314,1269899),(1315,29319845736440270149648410),(1316,35063091961364546388115530),(1317,4464580488581228134432),(1318,139103389311181),(1319,16980394189),(1320,13288857745),(1321,16711950551),(1322,175932665462840),(1323,118211795402887),(1324,1292563883072307222),(1325,16926990841650492131721238),(1326,26599578080272879938953242),(1327,93696068076206599713513494),(1328,3514715),(1329,132506319249577),(1330,10551929453568162258958),(1331,11437373169657520209951),(1332,65289853522526062886723734),(1333,14564270246),(1334,1654799),(1335,1589839395724034140),(1336,15570755719),(1337,15839346827),(1338,15168364710),(1339,1017931725500956806),(1340,139104530301141),(1341,614471),(1342,1654919),(1343,8892393559566422835232),(1344,10551929453568162258970),(1345,1666447868322136114),(1346,111829918476942290041921591),(1347,11437499272096421175334),(1348,15100797081),(1349,2515308503280075497729613917339700),(1350,136904366031017),(1351,125358554308808),(1352,1761422),(1353,119311441748110),(1354,136904365760681),(1355,1121529913046130869),(1356,66196141892219932219924614),(1357,15237528569424879747159),(1358,1163403),(1359,1094504464306806958),(1360,4612208486017445355549),(1361,1292583676697788442),(1362,940939013525403965817992208413),(1363,157783945576480),(1364,282280554205729115229634494482),(1365,1666466567536140370),(1366,12618482751613226860566),(1367,284744042757759830836367278102),(1368,129757943210096),(1369,139104597008541),(1370,128107534688406),(1371,1135039062661095628),(1372,12617969311018800898073),(1373,277331515718236839119298248748),(1374,277331515718236839119298248765),(1375,14698619093),(1376,2213861520664204541990),(1377,15167774855),(1378,14698496027),(1379,1163339),(1380,12765709898993713274909),(1381,16980517045),(1382,1135039062660710570),(1383,8338824639908823556234),(1384,9298249001915302977622),(1385,972895731106177177),(1386,11806479189566281744401),(1387,136905372745894),(1388,1666456664415027250),(1389,1094493471136735379),(1390,1558357077675171922),(1391,1089990971155439762),(1392,139104396083373),(1393,1139547061408858329),(1394,1441205211099496473),(1395,131951998918686),(1396,1089990971088363721),(1397,1121523865128444088),(1398,277331515718200797126260490274),(1399,132506319397062),(1400,1302663),(1401,1085495068780265643),(1402,136905506873545),(1403,132506990485703),(1404,15168282794),(1405,9298276039463167230162),(1406,16309387466),(1407,132506319167658),(1408,1139544311555875029),(1409,127557778874534),(1410,1139544311555596466),(1411,14698102923),(1412,1121529913046376658),(1413,16309076134),(1414,3579082729847909711904),(1415,16309354662),(1416,139103388950701),(1417,7626800102380827713409137370964054),(1418,9150566928848098377817),(1419,1819479540909793286),(1420,1094495119531794579),(1421,8264979100320718872634),(1422,15168250022),(1423,139102919434427),(1424,118761685434503),(1425,1139543212178481356),(1426,139104396050608),(1427,11806479223655571611689),(1428,123709488177312),(1429,309521584070576447957808644128),(1430,8929205985121787617370),(1431,13651113095330339184727),(1432,16980582641),(1433,136903627710614),(1434,136901546647641),(1435,132506319184045),(1436,16175136973),(1437,133605831221461),(1438,118761685704839),(1439,65289410570967669760229521),(1440,1121521666105114777),(1441,1679558),(1442,1121529914053034158),(1443,1139541013155184840),(1444,1441220604195176480),(1445,136905372827824),(1446,1441220604195110944),(1447,1121528813534773422),(1448,16980074669),(1449,139104932552885),(1450,1121528813937426601),(1451,139104060022941),(1452,16979959965),(1453,1121523865061089449),(1454,136903694672041),(1455,1139547611097399465),(1456,1139547610761617589),(1457,139104932995241),(1458,1558357077607989274),(1459,9335174030106943537182),(1460,139104597450940),(1461,124806650757288),(1462,1589821252104175642),(1463,117269494126185788209430562),(1464,68915413320611904489603206),(1465,9187563984943204229152),(1466,8043492053604476100638),(1467,1445708812606111776),(1468,120410080764061),(1469,103367622207080622914215958),(1470,75263934283211826116313222),(1471,1878064824006230066),(1472,1761485),(1473,15571108055),(1474,136904365695145),(1475,11437499272096421175318),(1476,1121521114201645228),(1477,8412526040113959207050),(1478,981870484633411611),(1479,9187564040474582171816),(1480,8929210539305191760074),(1481,1085497817626738888),(1482,111063963148427),(1483,1139547611231748280),(1484,851282596570955932),(1485,963853886832238615),(1486,921139219441970303187357958226),(1487,11437373169657520111647),(1488,711654509138894875),(1489,6862891406993494630427),(1490,7896044219949998620695),(1491,963870386016215063),(1492,7969961829223145488518),(1493,1139544311555645621),(1494,1441184869798633497),(1495,94911671369464737698267180),(1496,2066247023032222793745),(1497,16711983320),(1498,837769598330101899),(1499,35560540662162895937369245264870891546),(1500,10551749296938616569873),(1501,7895918079570966880271),(1502,1950111968992362521),(1503,117661368008790),(1504,131955757334575),(1505,1324083581899038743),(1506,64684431138816591129526358),(1507,837769598262911122),(1508,9335016375533689962582),(1509,1187975),(1510,96723216118101275501264928),(1511,133606501900461),(1512,73450139410150141262012502),(1513,12987070831177367158816),(1514,1794195),(1515,9298276039463032733869),(1516,8560307163784455504039),(1517,12507342870528404086818),(1518,1794183),(1519,14698029195),(1520,963137300016918435382201303046),(1521,136905574195384),(1522,1121530462734844057),(1523,332155803602599706173241080784862537138207),(1524,136905506545833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563851,get4 s2563851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15a44d483690ba1 0x18342a682a30536 0x246214dc2050c0e 0xa6c353854d17d2) (w 0xa6e2c882530c72 0x16464ae8a551625 0x22d42c8834f17c9 0x1b0c5d687950d76)) (q (w 0x218c16a835b11a6 0x286252ac82506fa 0x1aec45a859109e6 0x234c3618bad0f2a) (w 0xdf443182d506b6 0x29543534b13904a 0x6a41d94a559626 0x25dc2a185bf1627))) (q (q (w 0xa8c2c8856909e6 0x17c42ed863f0a92 0x1d6c5d6879514aa 0x234c45a873d0d86) (w 0x218c16a835b0d76 0x209439a885b0536 0x94c12587cd06fa 0x21844bb85d28537)) (q (w 0x1cd621086d88b23 0x290a14dc29b1071 0x101c20b885902a6 0x174c156890494ab) (w 0xda431f87650d96 0x16742f587c30be2 0x2fae1be896b0a9a 0x2fac2a68bd71599)))) (q (q (q (w 0x16625ebc63912ba 0x2fbe2d38bed881e 0xf3a5f8c5a90d4d 0x153457c87c309c6) (w 0x1c925ebc85f17ae 0x1d7400c820f0cbe 0x266c4818b8706ba 0x1fb4425894111a6)) (q (w 0x218c16a837d0c72 0x10b42df8aba8ebb 0x18fc137848307ea 0x241431386250d7e) (w 0x1d74361874b0eb6 0x212c432895d15a2 0x218c1be863910ba 0xb6429f426f904a))) (q (q (w 0x1a6c35086ec87eb 0x64079804f0cba 0xc5c5c386ed86ba 0xec4361894111a6) (w 0xb541be81bb121e 0x2e1c376835a8ebb 0xb544a088d3062e 0x1b0c51f83b08ddb)) (q (w 0x212c3ae885b0dda 0x1bb6431837d0fda 0x1d762d384130b31 0x18dc28e8b4110b2) (w 0x243e42f857713d2 0x21642a48a830a2d 0x295409f81530b36 0x234c497899b06ba))))) (q (q (q (q (w 0x232459a863e8a2f 0x1d6c1d985c50b7e 0x218428b86c30e1e 0x145e1be81bb121e) (w 0x54c22689eb10b1 0x266c1ae85dd027e 0x2c4c2a2490f91a6 0x1b0c3ad863f0b7e)) (q (w 0x18d44bb85f1121e 0x145c42d84f30c6e 0x1bb419683330f2a 0x218c16a837d04de) (w 0x2f5c3e6826f904a 0x151442d45178512 0x2a0e0d481bb0ddb 0x8e2589c59d02f1))) (q (q (w 0x145a59ac8630dbe 0x151a14dc8390536 0x1f0c239451783ae 0xe9c14d4bd78bde) (w 0x2fce12d859a8537 0x10a41f7848d1005 0x190c29d817b0c82 0x236a401c52d0a72)) (q (w 0x3cc07c804d0842 0x22b447c8a430a76 0x1af43338a611246 0x2fd628e815306ba) (w 0x237a5e9c44b17a5 0x92c20b859b0bce 0x21641848303092e 0x2094168837d17ea)))) (q (q (q (w 0x276c1754bf78fda 0xdf45fa885917ee 0x1fb441c882505a2 0x2fe62bc85d297ef) (w 0x2fde0ee8bf710b5 0x1de431b82bf12ed 0x200c42d81e109e6 0xcb44ae8335065e)) (q (w 0x1b0c3ad83b10766 0x1af446986831246 0x2fdc3d9814106ba 0xdf416888251096) (w 0x2eb2341c5d51072 0x1e545d3833313b2 0xa9c2cd4803904a 0x2fd442c84170a9a))) (q (q (w 0xa6c1688a8306fa 0x1f343f68839104a 0xcbc15b89ae854f 0xec41d980f30662) (w 0x1ec33386c3032a 0x288c35e88d300fa 0x1bb215bc37d06ba 0x200c5418683054e)) (q (w 0xa6c168837d0f9a 0x13cc09b42a79072 0x1de424b885b03c2 0x6b41d882b712ba) (w 0x234c3d986c30282 0x9bc125835b17ce 0x33406383090606 0x200c15382f105da)))))) (q (q (q (q (q (w 0x20943f6885d1096 0xdf414d82d10512 0x194a137c7cd1072 0x92c155429b81f2) (w 0x9be1d3826e854f 0x90415bc235161d 0xe4c1ca86a6892f 0x27662c288608d07)) (q (w 0xed2511c57b1649 0x1742493c44b124e 0x16b45e74b258b66 0x2f9e2f889b0979f) (w 0xb0c353860b0c95 0x2c725fac4970d06 0x17425fbc2170a9a 0x125c3414bfb8b4a))) (q (q (w 0x182c24b86a697fb 0x2ff4326864b04fe 0x1a143618bac97fb 0x6ae1bd81410356) (w 0x2fd42a689671351 0x9bc433829d092e 0x191c2c585ea892f 0x18942b8834297eb)) (q (w 0x17c430185e110ca 0x2164289851117ea 0xa9a1a1c13f02a6 0x1a140cb835f00f2) (w 0x22d41a182a791a6 0x85c1d886c30d8e 0x15fc5cb43438d06 0x1a0c1a1832d12ba)))) (q (q (q (w 0x14442f085688687 0xa9c09f815310b2 0x1a9c31282170ae2 0x17c4301860b10ca) (w 0x1b0c36388b50c96 0x192a2f0cbcf0762 0x17844ae8bf58c06 0x161c2e943438686)) (q (w 0x161e42f85b1079e 0x1a9c5fb875f079d 0x217c32586090c16 0xd0c1ba85e1979e) (w 0x2f3e0ee85448687 0x144c42c4bf790b6 0xd0a5ffc13f02a6 0x219c3e68839092e))) (q (q (w 0x147c277434384de 0x35c295817a892f 0x12c32986710fde 0xd7c07980f905a6) (w 0x1a0451e819706ba 0x1b0c362868511a6 0x250c1d884cf0996 0x17c4301886512ba)) (q (w 0x1fb442e884b09ba 0x4840a0837b104a 0x257436f894281af 0x13742f8860310ca) (w 0x1ecc1bd80d710b6 0xd0c41c826f10ce 0x6ac3ca40d78f9a 0xd0c06b87cd0f66))))) (q (q (q (q (w 0x180206bc8251072 0x192c43341218902 0x8a434c417b86ea 0x25743128903170e) (w 0xb543f6885d10ca 0xddc1bc882510c6 0x9045ac86a68357 0x8a62a482110ad2)) (q (w 0x53c1b0804b032d 0x3e607980f90b06 0x8a4543831d0662 0x17c42ed81ab0c22) (w 0x234c4cd88b502f6 0x1b0c36386851282 0x209443182d510ce 0xc720bdc37706f2))) (q (q (w 0x266c2ed822901f2 0xb54342894111a6 0x12dc50940f990c6 0xb1443086370ef2) (w 0x1a9c42d82c70482 0x184407c870f16b2 0x2574198864b0be2 0x20940bd83b5065a)) (q (w 0xdd415688670512 0x1f345e7837706f2 0x54c5df8bfe81f3 0x1b0c469835d02f7) (w 0x1f3407c82ad0766 0x3e6412886305aa 0x1a0c32285850b99 0x12dc47986a68453)))) (q (q (q (w 0xd0e2e288c916b2 0x27620bdc17b054d 0xcb44ae86330686 0x1b0c38783b10766) (w 0x192c341821702f6 0x161c353417b8392 0x2184114864d164a 0x2574308860f0686)) (q (w 0x1b0c38783b10766 0x219c0bd85f1121e 0x209443182d504de 0x1ce20bdcbf71072) (w 0x1894392874b041e 0x25741da85c3140e 0x8a63f6885d10ca 0x1964153c69d041d))) (q (q (w 0x6ac30886a7044a 0x25044cd88b50bb6 0x1fb442e86c30d8e 0x209443182d50512) (w 0x6ae2f8837706f2 0x2e1c00c82270429 0xddc1bc82d51206 0x1d2c51a8624842b)) (q (w 0xed443082151282 0x2174432895d0452 0x209443182d50fda 0xdd432585f106ee) (w 0x1d7c5a088f2842b 0x6ac10a86110d4e 0x5ec1ba864b16b2 0x219c144883910be))))))) (q (q (q (q (q (q (w 0x2d0431b41ab84de 0x8561a885b10b0a 0x9bc41c80f90355 0x21820d5c0d70f9a) (w 0x2d0446485b10b8a 0x2f9431a885b096e 0x1652114c85f0c8e 0x19341cb834384ea)) (q (w 0x16cc353452b8a92 0x83a10ac85f042a 0x218450385838e4a 0x18442ed852b042a) (w 0x257419782290be2 0x21741d883b3065a 0x248c13788670fda 0x234c36186bb0e7a))) (q (q (w 0x218c16a835d0d7a 0x1ecc1bd8141104a 0x1f340d582159072 0x2ff407c41ab81ae) (w 0x234c1ae81410f66 0x219c15683b30d86 0xe4c17540f98f9a 0x54c42c85e113b6)) (q (w 0xec436188d306ba 0x9bc433883912ba 0x354512452b85a2 0x180c325839305d6) (w 0x9bc433817b0a56 0x2574301822882f7 0x1b0c1d883b3065a 0xd7435e88d31246)))) (q (q (q (w 0x5ec3d982150282 0x9bc433883901f2 0x3e60d582d10f9a 0x63c32881db00e9) (w 0x31c10483090316 0xbc4176800901a2 0x76c142807482f7 0x344063818b031e)) (q (w 0x178c2d789e50012 0x1ecc0bd864b0c9a 0x6ac07c837506f6 0x1d613788671072) (w 0xb4416a80d710c5 0x1f3206bc8251072 0x178443340f99006 0x35c03a80f906ea))) (q (q (w 0x4fc288417b84de 0x199c4568859176e 0x17c42ee844d0d66 0x2e9c5c386af0e76) (w 0x218c3258839104a 0xccc07c837502f6 0x219c41280750f2a 0x2a0c06b87cd04de)) (q (w 0x277a03ac3a70f9a 0x18fa06bc6c311a6 0x21845f185f11626 0x5ee03a83a881f3) (w 0x132c10785290d9d 0x8e44f389a3099e 0x1fac5e8891c8357 0x2a7c2ce892b15e2))))) (q (q (q (q (w 0xab441c837d0a9a 0x218c56881aa842b 0x8a6433885d1096 0xdf428e84e90c85) (w 0xa163ef86e084df 0x9bc42c42ed882e 0x8a42a6821505da 0x21841d886c512c2)) (q (w 0xdf442d880f0b6e 0x14ca10ac83910ce 0x10f420d891d0202 0x1e543bc8bcb011a) (w 0x7140e581cd0f66 0x257442d82150352 0x8560bd807510ca 0x14b442c889f0f65))) (q (q (w 0x162c19042298a3a 0x2345a08179087a 0x7343ca87791672 0x25dc11489e90396) (w 0x203c42f85b710c2 0x216c10a822986fa 0x5ec43380751072 0x27d459d8748842b)) (q (w 0x2cd2137c54d11b2 0x219c432895d147e 0xbc44bb83f485e3 0x16dc4308af104de) (w 0x5ec10a880f10be 0x20e4433807506fa 0x8564b1831682f7 0x2162137c8b51361)))) (q (q (q (w 0x295420b870711ce 0x52e0a58be085e3 0x174214dc0f30535 0x2184190c5a5153e) (w 0x5ec03a880f0b6e 0x2b04146821489d3 0x20e4274886305aa 0x85603a880f104a)) (q (w 0xa3c149890d075d 0x854274886305aa 0x1d440788251072 0x2cc4430421592ba) (w 0x4842ef44e98b6e 0x1a743a3820f0bb6 0x203a090c6590cc2 0x5ec03a852b89d2))) (q (q (w 0x16be2a683628b0f 0x193210ac5870429 0x16dc43085878b4a 0xdd40bd8075101e) (w 0x1e402c4075842a 0x20c040865c82f7 0x170e304864a842b 0xab415a8bfb10c1)) (q (w 0x17765d387cc8b9b 0xa122f0c3a300e9 0x1b0c497854d14aa 0x20e41be81bb0762) (w 0xa1643385e110b6 0xa14300c3a50f99 0x6ec0d5428580ea 0x1f341d280748357)))))) (q (q (q (q (q (w 0xdf443181ab0c13 0x212c42e883910b6 0x2194433828515a2 0xa5417888108357) (w 0xbb442c42858496 0x16dc2a6828508fa 0x6ec41c885d1096 0x216c3e685e1101e)) (q (w 0xa1603a83a510ce 0x147423e828d0a15 0xbc62db81bb06fa 0x14e410784cb0189) (w 0x266c491869d0dde 0x142c3ad8763125a 0x8409c40c58d7e 0x24741f0810d138a))) (q (q (w 0x15455f80e702ca 0x1ecc20b84750a26 0xbc442c80c50a5a 0x212c0dd85e1101e) (w 0x216c03a87ed10ba 0x218c432883906fa 0x1e541428ad10c02 0x6ac19683410676)) (q (w 0x86433807510ca 0x3161a3834b0d4d 0x6ae139827f0b31 0xa1616682cb0d4d) (w 0xd7c1ad80c11551 0x1d41d1880e85e3 0x2be03880ae88fb 0x4fc0a0818d0f65)))) (q (q (q (w 0x1de40f1807f032e 0x314165827b04fa 0x11f40108075069a 0xecc36186850f9a) (w 0x20e4433837d055a 0xecc362896101f2 0x20e4433837d055a 0x842c888610042)) (q (w 0xa24114847d0b6e 0x219c42d883908fa 0x6ec30040218042 0x8642d80750042) (w 0x316187830b0c91 0x3e6353827b0c2d 0x15340f1c2df1609 0x142e56580208453))) (q (q (w 0x3e4322c57b1221 0x142c5fd82890642 0x11f45e0802108fa 0x86010847d09d2) (w 0x1aa45f5833b05b5 0x2fc10a824b05a2 0x22b447c835f06ba 0x1a142ea837d02a6)) (q (w 0x1cdc29f40bf91a6 0x65c09f8a15079e 0x2fc42c845902f6 0x1fb442f884b0d0a) (w 0x153401083151072 0x2fe03a83a50f9a 0x2fe459d8b930ba1 0x2fc3618b4d055a))))) (q (q (q (q (w 0x1534010883910be 0x219c23e88651782 0xd040ee8794817f 0x2a943d98b350a8a) (w 0x1b14469892f12c2 0x3e6431837d0d86 0x1e5416dc1e10a89 0x2b541d887790682)) (q (w 0x14fa07cc37d01f2 0x216446f84171722 0x219c01080bf01f2 0x2fe23e88651072) (w 0x217c07cc57707e9 0x203c5e080bf0042 0xad42c840bf8bc2 0x1ecc5e787948643))) (q (q (w 0xecc1da837b0682 0x14fc5918bc087eb 0x217c47c80790b3e 0xfd436186010d0a) (w 0x2fc01080750b9a 0x20e42f0880f10ca 0x14fc57e8ae287eb 0x16dc43085a5082e)) (q (w 0x203c1fa88590042 0x14aa010c0bf0bc2 0x1d401080bf0746 0x8454186088043) (w 0x1eec2f987be8043 0xfd619a83b0817f 0xb7223ec3350f59 0x147443944e98eb2)))) (q (q (q (w 0x18ec313450b913a 0x2722295c74b0762 0x15ec2e945cd8566 0x1b5c21486428bc3) (w 0x65a158c32f0562 0xeec25346019146 0x3042744609876e 0x111436c44e983d2)) (q (w 0xed2341c4bf0972 0x2a0234cc3310576 0x1952354c0fd14b2 0x190232ac6c301fa) (w 0x1fc48b46bf8a3a 0xa0c13d8b4a8d9f 0x1b3e15986ce84f7 0x2252377c1431439))) (q (q (w 0x14ec29c844b0982 0x1d1e2bf856c8e73 0x174a37bc51d0ded 0xf3a3a4c585059a) (w 0x1d9c3c7475980e6 0x3c43c44763937a 0x2bfa3b3c49d174e 0xe8c05e47df84aa)) (q (w 0x232614883b49007 0x18d2473c00b1715 0x2fb2486c611069e 0x2a3c2c9490f8b56) (w 0xf4a4b1cb47123b 0x147c37749b18dba 0x12a644484a88ddf 0x27263c183350ee5)))))))) (q (q (q (q (q (q (q (w 0x27661d983b10566 0x1f724edc41d0b31 0x50c43749e796ea 0xcb431b4a1d8f72) (w 0xd7c14683b2946b 0x1a1c34286b90d86 0x277c4cc8a8494ab 0x130419a8b0c9333)) (q (w 0xa4414a897a94b3 0xdf40a98a5511f2 0x15542a8862292f7 0x2a3e2bb86368aa3) (w 0x2a7e42c80fd104d 0x2af2341c6610d05 0x10a631e86410852 0x2ba320c947173d))) (q (q (w 0x19041da40af8596 0x1ac2552c1bb0c83 0x6644c28689051e 0x2aa614b8aa48d63) (w 0x6320b1c1631789 0xc24398418d80e2 0x2b060a98820957b 0x62a586c3950319)) (q (w 0x1782589c0e50726 0x16a41434b25859a 0x1daa59ac07104aa 0x1ba25a3c1c5039a) (w 0x13043144b758206 0xe243534b8b866a 0x11f623e87bc9723 0x2e4e27e83351119)))) (q (q (q (w 0x2c003800d0e31 0xb5422985de976f 0xa1e0388286978b 0xa061cc82810311) (w 0x2aa1ccc9450e81 0x55c32e494584fe 0xd445b5415582aa 0x8fe25b823e82af)) (q (w 0x15dc31b82f51681 0x9cc4734bd1869a 0x2f5a120c24117c3 0x2f5a5f5c731001a) (w 0x23e43ee4bed8e62 0x6bc51e4bf79092 0x2ffe0e5879e97fb 0x30060dd81cb0f11))) (q (q (w 0x2fb60068b6b17d9 0x3400580070fe5 0x22164428bb69807 0x2bf25dbc86d1805) (w 0x1ee2601c81104f2 0x13e20e0c79f0382 0x105c3704c058c26 0x30263988966980f)) (q (w 0x21d2605c5a51411 0x54c43a4bf797ee 0x54c3ba4c0d9092 0x6640ca807f0ef6) (w 0x44c08b81f2981f 0x304e2ac85669823 0x2dc260ac3dd0965 0x13fa5b8c00b000e))))) (q (q (q (q (w 0x13fe25884b507f2 0x1ed260bcb1b1075 0x166a60cca3d115a 0x130c4304c1b83de) (w 0x130c41c4c1d8f3e 0x68402e4c1f8f22 0x68618a876680bb 0x185a3b3c2cb1669)) (q (w 0x154c55d46178412 0x154e2a98aec9577 0x2ec2367c1b70d9d 0x32c02e4aed836e) (w 0x32e1c6876680bb 0x1bba3b3c37d1255 0x71421541af835e 0x246c01589788857))) (q (q (w 0x246e13c88e68ddf 0xd6a348c1490d21 0x5243df426984d2 0x24ae304884a8f7f) (w 0x20e641c84c11079 0x190c31f8525017d 0x1c3205fc63f165a 0x1304433497980aa)) (q (w 0x5041ae4b2d9102 0x21e25d8c37f166b 0x3086353888d0982 0x21ea4e2c0791389) (w 0x308e44a88610982 0x1f3a41cc839108d 0x284a612cba1171a 0x7bc56641b98372)))) (q (q (q (w 0x14744e086be984f 0x30a60438a9c9383 0x32084c10916e9 0xf4586818b0726) (w 0x22d43734b0d81b6 0x1b9e38d87130d96 0x14f42e285c11495 0x6ec3d345c18dce)) (q (w 0x100409946e7838a 0x6ec3744401826e 0x2dd628e866a9497 0x7a60f481eb0bbd) (w 0x2caa02fc06700bd 0x106c53941eb8a3a 0x272c13a861694e7 0x272c48c4b2b9816))) (q (q (w 0x7cc0f7820103e2 0x30b63fd88f89857 0x17ba617c37d0069 0x1da2618c0d101a6) (w 0x1c72619c1cd0396 0x26fc4fd471d838a 0x295c23b89fe937f 0x143774477800a)) (q (w 0x15b4317832a8ddf 0x17ba2f3ca750bce 0x172a317c2e708de 0x28424ffc5590ab6) (w 0x24454e4a119826 0x24240f98a7494af 0x18fa35bc3dd0d6e 0x1b3429f49099342)))))) (q (q (q (q (q (w 0x6860d085dc9343 0x1ada2eec0e91481 0x2a76471893b0836 0x262414e80230445) (w 0x15e42e9856d080a 0xa760ff8c268047 0x2bc40f681fd1351 0xa72609caf103e6)) (q (w 0x5b4583429d83e6 0x2c413e807682db 0x67c02c4077815a 0x309e20b8474960f) (w 0x5a60b4816b0e31 0x28b20b5c0910e31 0x1efc43a4a2d877a 0xac01384b28f7f))) (q (q (w 0x6dc0d6876a8967 0x14160a98504986b 0x1f3a1fec8ad07fa 0x6b43da4c378376) (w 0x6cc3c34c398f9e 0x5241bf85729877 0x15ce4bd880286ff 0x30f65d680ed1149)) (q (w 0x1df261fc607063d 0x30ce6198799038e 0x2eda61bcc3710d1 0x2eda620c2cd0596) (w 0x16145ad4c438b0a 0x30ee0d68c3a96b7 0x2f2622c75b0d7d 0x97c2cc4c47874e)))) (q (q (q (w 0x81c2ac80309893 0x6b43e84c4b8aae 0x17ba373c6e70f6e 0x313625889e5019a) (w 0x4d24a6c94d0329 0x1ed2627c0db020a 0x2a9c51e4c51838a 0x2e841ae4aa786f6)) (q (w 0x31563b183b498a7 0x30ec3c481bf0f4d 0x1d1e10b87469877 0x1db25dec3331779) (w 0x21ea62bc7a70386 0x1f6a62cc7b9038a 0x1f1a62dc87f0376 0x302262ec8290376))) (q (q (w 0x30d462b4c0996d6 0x315e0d48546986b 0xab403c82110555 0x1ad41da81990636) (w 0x1f1a62fc6cb0d1a 0xdfa0d0cba70342 0x181c5f5437f8a4a 0x6ac2e84ba793ee)) (q (w 0x254c25341ab8b52 0x13be49984ee97d7 0x2e8e0ca88ad1745 0x6625ddcbbb0ef1) (w 0x9c3774c6180fe 0x2a3c187861a8ddf 0x1b40c4461b863e 0xd4e187835298c7))))) (q (q (q (q (w 0x5060a0860113f5 0x285a300c087087d 0x2408d4a1783b6 0x10cc0c84c658006) (w 0x4c627c83cf0262 0x30e23f80c31359 0x26b624580b91359 0x922385c5b30e15)) (q (w 0x92610c857b0692 0x10a633c60f063d 0x265a634c17904fe 0x2e40ca4b7796ee) (w 0x69a05cc0eb024a 0x1e040ac80eb811a 0x6a40e287bb039a 0x1c32635c1bb0fb2))) (q (q (w 0x2e2a636c089010a 0x1d42e588b50ae2 0x23042ce86c71132 0x1cc3b389051682) (w 0xcb405880ad055a 0x20c444481350266 0x5fc0564767908a 0x1d9e28e876698df)) (q (w 0x60c254830f0c95 0x2c405780ad059a 0x31bc09987671136 0x1d9e2db88928307) (w 0x1c3443880390306 0x31b40d3815b02ba 0xe841d3881b18d6 0x1eec0e68781074a)))) (q (q (q (w 0x1f640e587a1038a 0x206a0aec1a90376 0x4b405641838ece 0x1c34036815b0312) (w 0x574080810718da 0x1f643d087bb0f02 0x6ec0e581c5039a 0x16dc40d415d8352)) (q (w 0x57451f887c98d7 0x31b61d387d882bb 0x56e036815b0311 0x12542db89d51125) (w 0x31c654e886298df 0xf3a639c4b70982 0x15a4271823715d6 0x1a2c5724aeb8afe))) (q (q (w 0x20c41e880f1094a 0xcb411b834b0ada 0x21f425b857f0c66 0x218c5a087a11406) (w 0x20c2345c88909b2 0x14e41d1871b177a 0x31bc0e5851f1036 0x1a2c25483930f76)) (q (w 0x192c4c9887106ea 0x21f43d08495157e 0x12dc5018b41079e 0x157c21c468b9112) (w 0x1844062863315cb 0x3f40dd8954818b 0xf744318c6d02a6 0x12a4635874707a2))))))) (q (q (q (q (q (q (w 0x10e24aac6470c22 0x25525dec68b07f2 0x12dc4228bbd0b56 0x31aa4aac8711326) (w 0x16ac5de48a7914e 0x12a45b18892977b 0x16645b088a704aa 0x224c2808955177a)) (q (w 0x1c32280c8311662 0x2a4c12f88a7812e 0x18c4c9805508ea 0x243c49e8b1f0a1a) (w 0x20543454475957e 0x25f4635447588ea 0x1a2c28083ff07f2 0x280c43e8b311126))) (q (q (w 0xaa4635468b9112 0x224c1fc8a6b087e 0x2db429c43f99662 0x21143dd851f0292) (w 0x2bac2548b530726 0x283c32585ad0b16 0x101c1fc83cf092a 0x21f40ae84b70d16)) (q (w 0x11d21fcc8891406 0xe8c6354475882e 0x103c2808b311126 0x140623a887107f2) (w 0x264c1b28185072d 0x21f43af8545086a 0x243c2c980c50a02 0x21c41fc840f0b56)))) (q (q (q (w 0x147428140c588ea 0x17cc4ac8a0a830b 0x2fac0cd436596f6 0x11d616a86a887f3) (w 0x192a280c4530a11 0x1a2e30886350616 0x1f6a223c447094d 0xb6418f495596ce)) (q (w 0x81426b42d98aee 0xb540a986a892fb 0x131c384852e941f 0x50c3fd87a88a5f) (w 0x29e053843e8e13 0xc723d4cb7f0de9 0x16cc5ab4a9385aa 0x2d4e0a98c2c963f))) (q (q (w 0x1c2d884e30fed 0x5e45b5800d0016 0x2d7c2ae861118d2 0x20ea005c31f18ce) (w 0x25c23fbcc191746 0x30f24b8c0ed0366 0x132455c4b578366 0x102c35182509573)) (q (w 0x994029842304a3 0xd841ae85050a12 0x1d0439f866914c2 0x287a132c1530bbe) (w 0xe7c05e46a38366 0x17425b0c99716bf 0x2d8e592828517e2 0x2db63e68bbb032d))))) (q (q (q (q (w 0x2a0c01083a10f99 0x2dfe1d080209507 0x2f325ddc51d0a71 0x2c403982ad1682) (w 0x2eec433819100ae 0x4f425b854510b6 0xd9c0b3885910be 0x58c013803b0406)) (q (w 0x654342870f0d86 0x4fc5bf87cd01d2 0x101202bc0211506 0xbc0b1803b0b02) (w 0x10d22c0c12f02c6 0x19344338a43080e 0x10ea5dec68712da 0x16041e78bbd0862))) (q (q (w 0x5fc097854310b6 0x216442f805701ce 0xbc013836702ce 0x84074819502c6) (w 0x2a0c09f8b7f0f9a 0x25341478b5e80af 0x1b0c02b832d076a 0x2a0c07481950d0a)) (q (w 0x209409f8b7f0f9a 0x174c43040578042 0x9141cf880f0b6e 0x2eec376412f847a) (w 0x10ee3878a83096e 0x133c29d87ff0e69 0x290c1d888650996 0xcb41a88bbb0a3a)))) (q (q (q (w 0x10ec2a1813b10b6 0x1a144b686c30e1e 0x212c3f6885d0d0e 0x59c42c813f1506) (w 0x840b1803b044a 0x207c1d944cb80ae 0x197417e81fb070a 0x1c4402686cb12c2)) (q (w 0x2eec28e8a430e36 0x10ec497854510b6 0x3cc097813b096e 0x21742658197032a) (w 0x1f34541884b0fda 0x2094008813f16fe 0x15c0b1803b044a 0x132e010816710b2))) (q (q (w 0x133e5418b6d16bd 0x2182097c12f0041 0x2d0442d85b11426 0x12dc541885f09e6) (w 0x21944ae862689e7 0x22c3bc84f389e6 0x1a2434288b50e1e 0x1f345418079032e)) (q (w 0x17c409d84b7027e 0x15c097864d0c96 0x132c43381630076 0x16060108b7f06ce) (w 0x12dc387874b09e5 0x13cc34284ce89e7 0x193409d813f0ef2 0x15c097864b0be2)))))) (q (q (q (q (q (w 0x2dfc1b381630076 0x2b401084cb10ce 0x4bc099817f0b02 0x840b1803b00ae) (w 0x5fc4a286a68077 0xc3c1aa405781ca 0x9fc059412f8c5a 0x9fe072817f0d4e)) (q (w 0x1a24432895d11a1 0x3a4098819509ea 0x1254097827f0266 0x4fc541885f0be2) (w 0x58c01c864b096e 0x89c2eb83168263 0x1bc432c83b508b6 0xa6c2408385065a))) (q (q (w 0x190c02b81330002 0x3cc026863d05fa 0x1b2c4b0807901d2 0x1c440cb81950a0e) (w 0x1a144a0892f0e36 0x147421d8bbb148e 0x217425b813110ce 0x1f34541884b0fda)) (q (w 0x440b38859027e 0xec4128b7f06ce 0x216c01081630072 0x4d2000c59d1462) (w 0x65403c80e900ae 0x4609f8a83032e 0x2c40bf80270269 0xab4079c0390166)))) (q (q (q (w 0x4f401380568263 0x4c41da832d0276 0x400886850d86 0xec5bf87cd1506) (w 0x601081630072 0x2b2008c0270159 0x1b0c342819700f2 0x4409d832d076a)) (q (w 0xe409f8a8302fe 0x22941da401182c6 0x4f409a832d01d2 0xe409f8a830022) (w 0x248c5dd401182c6 0xed432486c910ce 0x12dc541832d025e 0x10ec326886680af))) (q (q (w 0x2a0c07481950d0a 0x59c42c813f0f9a 0x40108b7f06ce 0xa6c19886588263) (w 0x290c365804d076a 0x1c6c1c08197032a 0x2eec49f8685125e 0x984433851d0876)) (q (w 0x4cc07286a70c9a 0x4425b80570262 0x2a0c42587ed10ba 0x59c42c813f0f9a) (w 0xec4128b7f06ce 0x216c01081630072 0x2ca008c0011462 0xab40b1803902fe))))) (q (q (q (q (w 0x8bc314886480af 0xe1403986591682 0xec417e80ab0536 0x258445a8079009a) (w 0x65c0ca8a430d96 0x24bc38d87110e26 0x147421d8bbb0d0a 0xcb4097864910ce)) (q (w 0x217425b81310266 0x1f34541884b0fda 0x20940b38859027e 0x28c442d81630072) (w 0x4402b82ad10be 0x2dfc1b3803b0002 0x4415680f30042 0x203a000c02102c6))) (q (q (w 0x4616282cd1782 0x2e4201dc8b3032d 0x76c000404d871a 0x2ae1ba818a80af) (w 0x66434286c30762 0x4f409a832d01d2 0x3ce03c87cd1506 0x4ec036823d0165)) (q (w 0x3cc06d811f03fa 0x4be0ed803d00ae 0x91405984050eb1 0x9c015813b047a) (w 0x217c07980e7025e 0xae02b803d03b6 0xffc09980e709ed 0x1cc0594057848a)))) (q (q (q (w 0x18a407488c281e7 0x25742e9857100ae 0x217c0798b4110ca 0xf451881db1506) (w 0x1f3401584b700f2 0x257454185c080af 0x217c0398b4110ca 0xac25b8a3110b6)) (q (w 0x76c059805710c2 0x2372008c011007a 0xf40ed80b1058a 0xa14058402b8022) (w 0x8140ed802b10c2 0x465bf8011007a 0x632015c39f00e9 0x403a8011009a))) (q (q (w 0x3940c5405783b6 0x4402680570d4e 0x60ed800100ea 0xc82008c30b0621) (w 0x43ca404d855a 0x2ce5378bba80af 0x3ce31883530c6d 0x15e3d9833300ad)) (q (w 0x4be03a839f11b9 0x2a0c4ae88b9145d 0x191435341318c3e 0x1694324838b071e) (w 0xab42b888ba831b 0x172c432895d045f 0x6342f881790ba2 0x21842d280751506))))))))) (q (q (q (q (q (q (q (q (w 0x8bc2e5418d825e 0x4fc5b6422f8ba2 0xcd4568890884ff 0xeca17ec8671506) (w 0x2a0c3b286cb009a 0x123c0b385148623 0x263428e84f910b2 0xc7c42d823d06a2)) (q (w 0x18fc2f882d917c6 0xbf443283110c86 0x162c2d486a70736 0xdd4433885f0b3a) (w 0x2f8c26b8a8e847b 0x9ec142899f0623 0x8ba13dc8651696 0x8f413d833515a2))) (q (q (w 0x26a11ec80f1506 0xa6c21e8a7d008a 0x1964142877915da 0xe8411285e10f9a) (w 0xbf435383850702 0x8bc2ce858b0b52 0x1fb442e833515a2 0x219c4078a831096)) (q (w 0x4bc430802b031a 0x9fa022c075104a 0x2a0c03a83730742 0x2d2a13dc02b101e) (w 0x9ec12a858d133e 0x1a144cd85db05a2 0x2a0c3bc8b610d86 0xac11e854910c6)))) (q (q (q (w 0x21941888075104a 0x4bc430818d008a 0x8f6097886116c6 0x2eec42c8abf184d) (w 0x1de45b086c91246 0xc7c42d84b716c6 0xcb411e85f105b2 0x2a0c02288650622)) (q (w 0x1d4097886110be 0x1642022c18d10ce 0x82410282cf025e 0x1b1a11ec02b008a) (w 0x2b442e685d304de 0xb3c11e886512ba 0x203c4128a830ef2 0x63409788610056))) (q (q (w 0x8f60228209040a 0x189c25b853f060d 0xab41da86c7116a 0x1ecc0008ae50ba6) (w 0x16742c582fd070e 0x21944ae8ad1045e 0x4bc43088251506 0x9be11e818d10ce)) (q (w 0xdcc3d98a7d02c5 0x176c31f82d1070e 0x1b0c362899b12c2 0xed41c3805682c7) (w 0x15e4128a830766 0x4fc3e6863b16ad 0x1e541b983a10a72 0x216c1a78303096e))))) (q (q (q (q (w 0x17c416c8be3063e 0x15c36481631246 0x5e42ce858d0b16 0x218c42f88251506) (w 0x63443380750a92 0x9bc2bb8011047a 0x134022812f10c2 0x116015880f04de)) (q (w 0x14b442c8b790f65 0x14745df404d8a3a 0x12dc29f885b009a 0x258445a863d0c4e) (w 0x25741da86c50d8e 0x2a0c03a886515a2 0x2bac546404d90ce 0x2364488804d171e))) (q (q (w 0x172c2e9859d055a 0xac097886110be 0x2f243244045808a 0x2a0c11785f115a2) (w 0x41d081a080af 0x173414787790636 0x1d5436586b5009a 0x2b4409886250f66)) (q (w 0x15c2ce85a510ce 0x2094541807512ba 0x15ec2b8802b101e 0x2184022857710ca) (w 0x13626e8045825e 0x1b2c00085cd0ef1 0x189409887550f66 0x63443388251506)))) (q (q (q (w 0x153457f40018ae2 0x1341b582e30d4e 0x218402280010be2 0x1d41cf880f025e) (w 0x103406082dc8003 0x1a941478291129a 0x13648f8c55125a 0x12400b85fb09d1)) (q (w 0x66418c831b0c4a 0x1a144a088b5032a 0x68402686c30d8e 0x1f3440780010f2a) (w 0x1fb442e83a1073e 0xd5c4128a831096 0x63443380450baa 0x2574432857100ea))) (q (q (w 0x4bc2bd88608003 0x609789770002 0x4022854d0061 0x402282b70056) (w 0x4bc43080010ba6 0x2e1c3108a848003 0x1c1c35a80fd0dca 0x114c380873d12a2)) (q (w 0x12e425f86d88057 0x1361bd89be808b 0x2a8202bcacb1069 0x6c2a140758be6) (w 0x9ac17f89ae8183 0x2e4092822d0026 0x2e60cc8129076a 0x4be22284490fdd)))))) (q (q (q (q (q (w 0x2212098c1bb10f5 0xec20b1c3450692 0x22941d840b98172 0x44c08b8718831b) (w 0x129454f87ce822f 0xcd4423422d8a6a 0x1f640ae8a64847b 0x54c421426b9062)) (q (w 0x24d45d8426f90de 0x9fe4a58b8684f7 0x2a42142cb230015 0x163c15542b7811e) (w 0x226c307849a85b3 0x31cc28e80df1132 0x238429f887d0bca 0x106c43883cf0e1a))) (q (q (w 0x26541eb8059081e 0x12dc343896d1112 0x37e21e8407087e 0x1e8443e8bcf1301) (w 0xcd426484c10762 0x10a17ec15d06ae 0x2c44d8b4d055a 0x57425b82fd1132)) (q (w 0x1ccc50087ba85fb 0xbfe1d0884502ba 0x15140e98b07017d 0x25842d2889b06fa) (w 0x29fc2ce82ff0d8a 0xe8442284b702ba 0x1d9c1d28831066a 0x60a17fc3a7017a)))) (q (q (q (w 0x2b4c3d04183874e 0x250c26084d310c6 0x18642f883750922 0x187c0ae89d50c9a) (w 0x16941d28831066a 0x130453f43038306 0xc4644f8870860f 0xc86296851d0f76)) (q (w 0xc840ae8c730a71 0x226c5a486c91246 0xe84422815d0606 0xc0e1d28831066a) (w 0xc0e181853f10f9 0x1eec4918bbb0621 0x226c5a4842b0d92 0x21140ae8a7f0b4a))) (q (q (w 0xe9441883350742 0x60e18184b70306 0x60c43e82ff0605 0x316062800a8307) (w 0x60c44c888901f1 0xdf419089e885ff 0xe84422815d1136 0xbfc43e81831132)) (q (w 0x3160c18899018a 0x1d9a0c1c3430c99 0x3161d380bd018a 0x1e417fca9110c5) (w 0x1f640ae88f911da 0x2fac0ca4303818a 0x4fc22683d10623 0x105c289850d0882))))) (q (q (q (q (w 0x5741d1883101fa 0x2f2190c0c50fb2 0xc8619083438b6e 0x24c04b8bd50e19) (w 0x24e19085b71036 0x1544fc85b9114d 0x16dc40d841707ba 0x12a2049c09310c6)) (q (w 0x2d645a0890d11e6 0x26043d088990ebe 0x226c199833506ea 0x1b0c5a683b50766) (w 0xe8c41883030d0a 0x57444485b71036 0x24e0498871108a 0x1f640a9805910e1))) (q (q (w 0x37c0d14097818a 0x101c284844d087e 0x25444ad88711162 0x2a04343868912da) (w 0x23c43180fd012e 0x1e041d18831056e 0x24c15a82bf1036 0x211406287d902ba)) (q (w 0x10fc2b182d88127 0x23c2e985d1087a 0x157c59540df8592 0x10fc2cf8911050a) (w 0x2f44bd889b1112 0x2114049889301be 0x68e0ae80c50fb2 0x2954142c3750b0d)))) (q (q (q (w 0x226c0d1807911f2 0x1f640ae815312f6 0x37c05e8845018a 0x25e206fc0931126) (w 0x2f7c02c84170116 0x37e06f88710347 0x1e8444c8b41151d 0x22241968333066a)) (q (w 0xade07e82fe856b 0xad444d83251131 0x10c44c42b5866a 0xad41da42d9866a) (w 0x1f8215ac15d169a 0x23e40cb8871027e 0x1a1406287d902ba 0xadc41842ff8d86))) (q (q (w 0x25c40d81950746 0x1a1417f807900fe 0x3143ec815d0d86 0xc0e20d8bf285ff) (w 0x1f640ae82b70329 0xade1d18831018a 0x1e845ab833916dd 0x1c3405a84db0ca6)) (q (w 0x1ff4443885307be 0xc8606287d902ba 0xbf607e82fd0949 0xc0c190832590c6) (w 0x1f6444488d9079e 0x25441d18831018a 0xf4404b82b70d12 0xab457982aa8643))))))) (q (q (q (q (q (q (w 0x20c42b2855f056a 0xf5419242b58746 0x1f641e882b50642 0x25441d18831018a) (w 0x10fc04b82b70d12 0x206c1d188310d32 0x57403e807f00f6 0xad617f80c50fb2)) (q (w 0x20c4344895105f9 0x65c21f83d10746 0x57406287d9012e 0xadc1ee8862856f) (w 0x1e0415a82ff087e 0x2114049889301be 0xbf6142889a856f 0xadc05e8ad514aa))) (q (q (w 0x57404b82b5032e 0x1e0417f80c50fb2 0x2114049889301be 0x2b5417e83b2812f) (w 0x21140ae80bd0566 0x226c16c8b48856b 0xe8c150883117f6 0x1e0417f8097056a)) (q (w 0x224c422815d01be 0x76c59f40938126 0x3260648138812f 0x37e19980ed1309) (w 0x18da150c2ad1445 0xad6319860f140a 0x299215bc1b718c1 0x1cc216cc0fd17d6)))) (q (q (q (w 0x6cc3e842fd8586 0x21ea17fcc010f32 0x307443d43218b6e 0xd264f387d0864b) (w 0x129212cc2590b29 0xd9e261835381e2 0x1afa13dc27b1479 0x12d21c6c5050bae)) (q (w 0xe3e1ee846f0226 0x14e21cdc60f0c95 0x117c28843d58982 0xffe2ad891a87bf) (w 0x922084c10d0211 0x7440ad4249859a 0x37e0d980de82b7 0x5020f3c1e70d3d))) (q (q (w 0xeec0614141835a 0x8b624e822c8187 0xac2202c5e71481 0xf7420242b18756) (w 0xacc4548196880b 0x274c251443b80fe 0x123e26088c688b7 0x2a42248c3350f8d)) (q (w 0x133e53b84cb9586 0x169c2e882410b95 0x3b4413424195f2 0xa040c544d78f2e) (w 0x1e441a088468503 0x1f243d587dc89bb 0x2ed412f44f38f9e 0x11bc17485ee89eb))))) (q (q (q (q (w 0x4c609887d685d3 0x208227cc4910fb5 0xcd444a423d847a 0xa0c37e4505905e) (w 0xcd45a4428397ea 0x14b61be8b568a2b 0x13cc3eb82bf0ed9 0x1ebc1c3884889e7)) (q (w 0x182c0e4456592fe 0xbf616382fc8b03 0x23d22c6c37d1039 0x13c406445918842) (w 0x32620b841b08e6 0xffe2c983ff0b35 0xb54284893306c1 0x109441d45b188a6))) (q (q (w 0x1f9c41b8845107a 0x1edc0e1877c8bcf 0x2a5c09141c3968e 0xb0438245fb8c0e) (w 0x18662fd83fe8c0f 0x34e06980d11229 0xd6c027826303cd 0xd043ed426386ba)) (q (w 0xdec62946218f12 0xfbc136462d8f4e 0xb041628a2a84db 0x18f62db8802858b) (w 0x972321c93313bd 0xe74000469f88a6 0xc3409a46bf8042 0x2e843d7430d8276)))) (q (q (q (w 0x1bb65c6883b0286 0x652378c9531571 0x180c50c46fd9546 0x1d6619987968e6b) (w 0x288a3bccac1104d 0x6b43dc4795858e 0x13243c447ab8fae 0x6ec4bd47b38fb6)) (q (w 0x10fc03086b68fdb 0x14e2407c8e31276 0xecc1d8853b04da 0x1a1434086c30e1e) (w 0xf1a136c37b0d0e 0x16b40c143c78baa 0x2ecc1858c088307 0x20765fa86970e6a))) (q (q (w 0x2ea240fc54d1861 0x49e23087c3024e 0x1e1e3c381c50f31 0x1f420dfc1bf0f6d) (w 0xf3a3dbc8290d52 0x26b240acabf102a 0x2d0c460482587e6 0x1c1242ccc1507ba)) (q (w 0x1914167485b874e 0xa0c40e485f97f6 0x2d2c11a8b8e903b 0x6dc3eb486595ae) (w 0x2f3c3b448678efe 0x2a12452c1b3036e 0x1cdc1e748a78be6 0x19a41ad48a988a2)))))) (q (q (q (q (q (w 0x41c0d348b38e36 0x54c28448b98112 0x30d2461c4531177 0x1a8c3d048a5914a) (w 0x2172468c7d910c6 0x153c4358887165e 0x1304250454f8aaa 0x1dfc03f87d68aab)) (q (w 0x178e2f189d090bb 0x1b8246ec40f14f9 0x16dc42148e1881e 0xc242f182ee91c7) (w 0x1446e8b410c6a 0xd34086832b1316 0x1e7a086c221073a 0xc263eb826f0d46))) (q (q (w 0x27422f1c57714e1 0x101423b48dd8a9a 0x8840018c111642 0x3bc50d422193a2) (w 0x1f5c3cf830908a6 0x18f4192889310de 0x8446e83a5021a 0x178c5ee8221073a)) (q (w 0x2d0c501853e821b 0xf845388559021a 0x2d2445188ac821b 0x101601386ac8443) (w 0x1b9c61d84e118ad 0x1b9c16d8c3a88ef 0x17c03445e3986a 0x21c522841100de)))) (q (q (q (w 0x1a62d4859880bf 0x1be20182470b11 0x1bec4ab86cb0a55 0x16fc2e28716848f) (w 0x10460468a908807 0x14ae4fa84ad13c9 0x2b5a2dfc9251691 0x2d52356cb7116d6)) (q (w 0x3b445645858b0a 0x12bc2af8c4c8e2f 0x157c06684b49147 0xba22f4c5e90bda) (w 0x18ac25788a30abe 0x298428145e98bd2 0x237616f8bd69147 0x25e248dc39f0125))) (q (q (w 0x24a492c41717ba 0x2fec4494093873a 0x12a249fc81b0b6e 0x24fc16682cb1596) (w 0x16dc449851d1136 0x179463842cd9036 0x1f622f2c531096e 0xa4448380c5818a)) (q (w 0x1c6c365868d076a 0xccc16685e50a72 0x21c43d081cb1036 0x24c41841a38346) (w 0xb3a0d1c1a30127 0x2f8c547891112fa 0x2264021857718d2 0x2a3a166c32d0682))))) (q (q (q (q (w 0x267c1678be312fa 0x10c2bb8c691222 0x12243938574927f 0x24fc44c86270c52) (w 0x1b2445a89230a72 0x179416689970d8e 0x221c42984450892 0x68c3c087a10396)) (q (w 0x122640d8c6b1126 0x72c1a084d316ed 0x21c430d88de8aeb 0x14ec29e851d096e) (w 0x24fc44c47279136 0x1e8440d84890aea 0x31ac44981a30f02 0x36421585fe8913))) (q (q (w 0x1b6436b86770e8a 0x226424580b70c4e 0x24fc29c81290256 0x214c22284490bca) (w 0x22d401981f7110e 0x1b2449186c70cf6 0xcf40e58781132e 0x68c63588930912)) (q (w 0x1c9a019c81b0f42 0x14f444c84b70016 0x1b2449180330aea 0x224c244833d132e) (w 0x72c0d1878118d6 0x31c2019c7a11036 0x2de3d084b70992 0x15ac41883d106a5)))) (q (q (q (w 0xa7c062412b94c6 0x10e421e83d100f2 0x2684431812b0b16 0x29fc36189571112) (w 0x18a42b885d3046a 0x71c4cb86c7116a 0x226405b881b0f42 0x174c167803310fa)) (q (w 0x18a453f85710b52 0x22d449f8899016e 0x71c40d89970d8e 0x1e8416687a10f02) (w 0x234205bc81b0ece 0x249443881431342 0x1f642a281df0f76 0x1b0c3428c290fa6))) (q (q (w 0x2dc0ae8889076a 0x2262095c03310fa 0x14fc4928a03017e 0x28bc1c386c512c2) (w 0x57444481df0f76 0x169c2ce8bfb1136 0x30a409582ad0ba2 0x151405b803310fa)) (q (w 0x206c3b3803310fa 0xcc19980928067 0x9f416740338f42 0x103c2e884350af6) (w 0x14fc51985a71672 0x22242db889305b6 0x24a05bc0331036 0x3a442c886301fa)))))))) (q (q (q (q (q (q (q (w 0x1172049c0331112 0x128c1ea8bbb08fe 0x41442c40bf8982 0x247c5ed80be8257) (w 0x1a144a886c30e1e 0x66444c889b0d12 0xa44049804317f6 0x21f444387fd055a)) (q (w 0x4ac43180b502ba 0x206c6148bcb0e1a 0xcc05b8c6b1126 0x249443840939112) (w 0x21f4260815d1776 0xe7441840bf816e 0xed45a68335108a 0x57405f871b0d96))) (q (q (w 0x2f2c386812b10c6 0x2fe44480331852 0x12a4318830f0c6d 0xbd463485771682) (w 0x68e44480330e92 0x37409c80a9026d 0xb2c53f84a9065a 0x2fec32288eb0b4a)) (q (w 0x13040ae80bf1136 0x4ac431887d1132 0x2dc6148bcb0e1a 0x2612054c8890066) (w 0x40c41883351552 0x68c44c80a901d2 0x1c3409588630126 0x206c4448c291796)))) (q (q (q (w 0xcc05b815d10fa 0x144a049cc6b1126 0x2f7454c40a9948a 0x24c0c98059082e) (w 0x1a341ce826a817f 0x1474390871b0bce 0x169444d80dd9776 0x26c4318a730982)) (q (w 0x21f453e843d1276 0x21c403f82b30326 0x16dc449893f1132 0x5740498781017e) (w 0x21f2095c81b016e 0x1fc159819301ba 0x24c3c080bf10e2 0x2fe40d80b702ba))) (q (q (w 0x37642f870b0c2d 0x21f443184c1017d 0x24fc06e889b1132 0x2dc04985b71126) (w 0x230440740939036 0x4ac207809307ba 0x246c06280331112 0x11c03582508067)) (q (w 0x5f41af850704ce 0x11e34086b912da 0x1292035c3351549 0x24e344895111e2) (w 0x1b3205bc45304c9 0x15a205fca9d0f3a 0x1652062c5cb0b16 0x97c062855f0b92))))) (q (q (q (q (w 0x9411183a10162 0x10f405783a5164a 0x29446148bcb011a 0xe9c3c685b70f3e) (w 0x12dc0798328804b 0x4ae585803281e7 0x57628c851b0fdd 0x1e6460080250f0d)) (q (w 0xca012c1a91866 0xd8c019417d97ea 0x2a1c145835a8347 0x1ce443f41f785aa) (w 0x3c441742518f06 0x3b405f42678f3e 0x9f62ae8abc84d7 0x15a2145c5ef0065))) (q (q (w 0x2b243de429f97b2 0xb3648a80328567 0x1c22135c26b1735 0x30fc35642cf88a6) (w 0x91409e432998d2 0x30d2037c06f0b12 0xb12122cc3b05b6 0x6cc3b442c58376)) (q (w 0x6dc3c4433d8eda 0xd720dbc33d038e 0x289219ec15306fa 0x98a1a9cafb0c1a) (w 0x98e11582d5065e 0x17ea1b1c96b0065 0x12643ed442b8a9a 0xbbe2ea82ee886b)))) (q (q (q (w 0xca16fc2df0065 0xb9401942e385c6 0x1126305803285cb 0xca22ec5eb0065) (w 0x1534019447f8bda 0x122e47f80328913 0xca24cc6030065 0x1194019446188c2)) (q (w 0x11a6234803288cb 0xca23cc5d508f1 0x11bc019447188e2 0x12a6302803288df) (w 0xca173c2e70065 0x29e4019454d942a 0x15d657d80328ad7 0xca2e4cb010065))) (q (q (w 0x1f0c01945e5917e 0x17ae57a80328bcf 0xca2f6cb450065 0x175457445ef95fa) (w 0x17fe4fb80328bf7 0xca301cadb0065 0x175438146059632 0x18362ea8ae28c17)) (q (w 0xca2fbc5d50bed 0x48c019445188a2 0x19ce33980328247 0xca33bcb3b0065) (w 0x259c019467b8e6e 0x1b3648c80328d03 0xca30bc5d50c2d 0x2e5c0194703960a)))))) (q (q (q (q (q (w 0x1c9e4f280328e1b 0xca39bcbab0065 0x8a401946978d2e 0x78e0f180328453) (w 0xca39cca970065 0x16bc019476797ae 0x1db640880328b5f 0xca3c0cbe90065)) (q (w 0x289401947879806 0x18be31780328f1b 0x1bba3cec5d51655 0x30ac01946ef8baa) (w 0x1eee62680328f43 0xca30dc5d50c35 0x2e9c01947c397da 0x1ff658780328fb3))) (q (q (w 0xca407c5d515bd 0x2c24019438f871e 0xa0e14180329023 0xca069c0d30065) (w 0x1cd401945818b02 0xba617480328e6b 0xca30cc6190065 0x237401945c38b86)) (q (w 0x207e40f80329037 0x372418c8a90065 0x17542a740dd8baa 0x14ae29580328a9f) (w 0xca2eac81d0065 0x17a40194127824e 0xca619480328bd3 0xca1a9c3530065)))) (q (q (q (w 0x23bc42140338856 0x13be277872e8857 0x20763618941170d 0x211643484c110e5) (w 0x214e43f84970f79 0x1bc650f84530de1 0xf241e184df0c15 0x182e0eb876289bf)) (q (w 0x20a442cc1a90181 0x1f9242fc7ad038a 0x1f92042c0850112 0x4d406d817f1172) (w 0x1b400d81a906de 0x28c462e406d90be 0x3172036c85f00da 0x6a41b780898a8a))) (q (q (w 0x1b40d480ad010e 0x6a403680ac82ff 0x1b4042808880db 0x6a40bf813501b6) (w 0x3172036c85f0036 0x2160d480c1011a 0x217a044c30b06a9 0x56c1b740c19462)) (q (w 0x317417d81a7025a 0x1b401c885f0352 0x20a2036c0c1010a 0x1dcc0d481cd0a8a) (w 0x72c414406d80da 0x1b6036878f10b2 0x682042caed16bd 0x14fa060c0e9182a))))) (q (q (q (q (w 0xe7c404412d8036 0x2b820adc82f0b6e 0x1c2c30b417f8b66 0x1ebc0e2883c85f7) (w 0xd5657b8aee8617 0xbee17d85b302f1 0xdbe18c8bc3062d 0x6fa2d9c3a500d9)) (q (w 0x10a0dfc0250396 0x17cc12e46178592 0x1c2e1a788fc84bb 0x202654389a51789) (w 0x1ee242cc921114d 0x125a42fc8430d22 0x1ee4417842b0c86 0xc3c35646439086))) (q (q (w 0xb1c1618a8f063e 0xc3e22985c68587 0x2242285c50b10fd 0x15741ba837d0ca2) (w 0x244c05e46518ab6 0x2ac42ac85570b6e 0x17fa431c55b0ab2 0x19440a9896505aa)) (q (w 0x15742ab82591082 0x3f4436855b079a 0x81c106820b0d4e 0x844431882d1706) (w 0x312c2ab85590ad2 0xe9c018420b90c6 0x81c43185570ab2 0x2ada103c20b0faa)))) (q (q (q (w 0x253c4ff83cb0aae 0x13042e04207840e 0x292c3fa420b866a 0x9663828087041b) (w 0x174016851308f1 0x9c06786e900c2 0x1ba4030893a80bb 0x9e067802700ba)) (q (w 0x1ba4084810d0f65 0x33c23c802c80bb 0x128c4ac86288797 0x29c43ed86210ae2) (w 0x319408d805d021a 0x1f34067844d01d2 0x1064013843c80bb 0x17602e81090796))) (q (q (w 0x1742568027087d 0x1761d1809a804f 0x42645681530ff5 0x2cf421f806100b9) (w 0x1adc30084390956 0x7ca02ec4ab167a 0x13c4067856f080a 0x16c032818880c3)) (q (w 0x19620d806080b7 0x2e5422088af0ed9 0x11e403285b90006 0x1d34067805d00c2) (w 0x178c188400380c2 0x1134289813f02ca 0xe74010841907a2 0xc256802701d2))))))) (q (q (q (w 0x1860ed8c6280bb 0x4fc030839d0fed 0xe740104065832a 0xc460f0854082cb) (w 0x16c03080630ed9 0x1a3403281a90bc6 0x11340b284a70df6 0x11cc23c849307a2)) (q (w 0x186394853e80b7 0x303a031c4070211 0xe8c01080bd17d6 0x19638283d1089a) (w 0x1920b2c9ef0765 0x17402d8061073a 0xbc08d802701d2 0x9e00184ad019e))) (q (w 0x12b40fe84790f85 0xbc013820103fe 0x16e10380cf0006 0x7cc1ce83a3180d) (w 0xc017802700b6 0x3819e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14362787926),(1,116010758946967),(3,1026919682631073927),(5,139104932995288),(6,1026919682631073939),(7,657604719695413264),(8,136904768463029),(13,14564114486),(15,130868802688602808906743815),(16,14362820694),(17,1085486270942593206),(18,123155503128600),(21,859166961513258265664530341919),(22,10604134430),(24,1044959370579132584),(25,16711590002),(26,309521584070576447957808676896),(29,2066251526631850197006),(33,16712081584),(34,123314123386405015691821122),(35,69287875487295499042946359508211023889),(38,2176931996571531427857),(40,972895730301067431),(42,14698496147),(43,1085467577902137398),(44,1794190),(47,13758505099),(49,61356343022191452939870230),(52,132504708554922),(53,36573585103536239560409119),(54,12214255649),(55,614090803631881119930512515220),(58,37783396492986989851140125),(59,61661120461090940959932552),(66,842203918724415505),(68,1116996623853338792),(73,1292611164287197206),(75,65289410557456870878118033),(83,108863530737809),(84,14698496139),(85,720662262378037309),(87,8892109854235006476430),(89,309520072655047512639608127520),(91,284755831075917288663247339551),(92,29233222134314316329596796922178171858345584148490),(94,1425454),(95,123709487775768),(96,972877585674600471),(97,2028471242300489109506482273075206),(98,132506722066598),(100,4381530376806428834236605427556488),(101,1085470326144606353),(105,1139547605325471858),(107,11843327642267988451354),(110,9335169526507450269811),(111,247724369865023502),(112,842272646859301011),(117,720663361889681553),(121,70125962498741015371522135),(124,136905372762337),(132,27506087995559712257204246),(134,16711606407),(139,8855405529915917942896),(140,1794263),(144,61479310120983581664321861974965420066),(145,1121530462801936498),(147,8338896712343852466290),(149,13288915058),(150,15100985398),(151,117269494288329120636485649),(152,1080987066475348001),(160,2176931990524217401358),(165,117570471193471488694116358),(170,122407096840672632358789126),(171,9187500967539676381337),(173,131953946181686),(174,117269494288334069109948482),(177,8855270421928506237040),(178,11806997166751857737760),(180,8855279415932480438384),(181,8855153307995283177584),(182,14698143883),(187,1139547609419415733),(188,16712081644),(189,1794063),(190,139104932561010),(191,16980517037),(193,16980394157),(194,12765709902292852555850),(198,2213861508018545573910),(208,963870386419859479),(209,1139547610090487922),(213,16174891181),(215,3579078226246335963158),(219,86871620321313),(220,12987016787981636984849),(223,123155772538913),(224,8855139800492855271457),(225,123155772473377),(228,139104596959389),(241,1139534962821079154),(243,30225064158939170161885194),(244,203417369329699),(245,309521584070576447408052830240),(246,91819019944070),(247,94018043199622),(248,98416089710726),(249,124804368777350),(251,6369444173129812637842476311650351),(253,14905419600110310195234),(254,92918531571846),(255,95117554827398),(256,99515601338502),(259,229),(261,4464621025927757226016),(262,8264852994036614610977),(263,2900067),(266,122406174417886809864421391),(271,15168036999),(272,37782289436121743336136726),(273,819750800968704134),(276,139100503318642),(278,846816880043695580120248672326),(279,8892393559568301883424),(281,125732122414916735919767560),(284,37783396492985339107278880),(286,1116994974383554617),(287,12618550336945597931607),(288,1085492869690138804),(290,123705662603297),(291,103670001262959567227519008),(292,1085468126852882577),(296,7140022271288687504652877993533472),(299,9150422813659485626426),(300,8264852994036950155297),(302,37783396492984790827851801),(303,837765199746654346),(305,6368961371981019515980956003868718),(306,284755831075894770665110487071),(307,8855256894083166822423),(308,11585046203638290464813),(309,1013393482733314071),(310,47688082829932397457917331615655370778),(311,8855419042361449373723),(317,37781108803955435071840278),(318,134702188298408),(319,12654984380961251581974),(320,76169189635252962353954964),(321,139104932438130),(322,16980516925),(323,71333560125763489681875089),(325,124258908258418),(333,117570471175457090184601610),(334,1135039057291722886),(335,1044959370579157166),(336,139104395534385),(339,3186787),(344,34712057819312087065533747433496526225899220492322),(345,856729466342246424166632407071),(346,76473745614134474224230584),(347,1288055334031769617),(353,9187564041576375525551),(354,54408192818277211983061025),(358,1139547609016713330),(359,284753715308100461477128036381),(364,26297162157928485549760526),(365,15100747921),(366,11289920815357093109778),(367,100617462112370),(369,102816485367922),(370,99517816004722),(371,100617327632498),(372,1017931725836279922),(373,837769598330101906),(374,124259512303790),(375,837768498751094899),(376,52174511276858908223245567086349860904),(378,16712081613),(381,139104395567219),(382,8892357563211104788655),(383,123155906756641),(385,15168037003),(386,9150548930945954291766),(387,72846488039973085749116960),(388,708174246064032567532456902743),(389,1008908581581832225),(390,7969808679346279465096),(391,103367400765086945107173401),(392,123709554892945),(399,136905574195416),(400,131956428505135),(402,8855446079355061403737),(403,12618482736770088370263),(404,9187564041576375451762),(412,1441184319908610073),(414,11585118278274758623263),(417,1425521),(420,9298167939323516395550),(425,9298276031215621808242),(426,132506990690505),(433,15839084658),(434,309521584070549423609117614102),(435,12618009843414642122777),(436,132507057856724),(438,26296202859679909463449614),(439,93702597957880921314410536),(440,1414199006430904362),(447,4612095886679368613917),(454,517286689366230118061172669833153459150879),(455,118209782112370),(460,203963433877536),(461,139104932765884),(470,9335174027361922941128),(479,37783396492985339040170016),(480,14794739153262386675778),(483,9298280541962477576307),(489,179225227747334),(490,12987052816778924843040),(495,120410953392282),(498,12618090910408166268950),(506,1441218405239021600),(508,26297162157915291007500302),(510,27808651527885493341773846),(511,124258371403944),(512,455612715245090992391564951686),(513,37783101264017565484982304),(514,1237127),(516,181425459003467),(517,181424519471114),(518,16926990841650492131713038),(520,14429708433),(530,2332717292596215017449750878502944),(532,63140865388219903148654454255768895554),(533,1080966175620202557),(535,1851527),(538,9150296712870456139806),(541,2213820975621899239441),(547,1670883296013762582),(548,139104664068210),(552,14564368498),(555,57491443520133415535762473393254907910),(556,132506319544525),(557,626434233131464576855689134102),(558,134155586650226),(560,118211795902578),(561,132504775688363),(562,120410819158130),(564,117112149532786),(565,27808651527870649867649038),(567,118211661160562),(568,120410684416114),(570,284752505349182113926925770778),(571,118208104464417),(572,981902380672106611),(574,1116992773615460380),(575,134154512908402),(579,284753715345052498618726211606),(580,1859698),(581,842271545871089778),(583,36574286124867380379582496),(584,819742001720664094),(587,12765583798204147130397),(588,139104933027954),(596,136905641074802),(601,118761685377159),(613,15168364679),(615,124259243835566),(619,8043600154838469697559),(620,1121521666105204940),(621,118211795427475),(622,1116994972370288697),(623,76472970819352134455763059),(625,16711958729),(628,282270278373146871828672757766),(629,29319845736440270149992480),(630,27506309415048039130251290),(631,37782326473739374294351901),(633,41875550185327804406229248822024077342),(634,56221766037669437796352171),(636,1116992773749678110),(637,1117015867454570648),(638,819754099772031030),(639,74961665925842512922214550),(640,12765664862997775466522),(642,1117024661197946937),(645,9298276029017134923869),(650,11806479223651947700256),(651,123709554942105),(656,13651153631026661310546),(659,123315045737123898500644930),(661,4584356940863936239962730404036722),(662,4611951761044053114905),(663,168796671290074395025922142542957067337753),(665,5903674262249538740366),(666,12618090910408166268998),(667,12987070831177367224400),(677,3579060201952221806617),(678,120410818691186),(679,1666451723256750181),(680,206716307021912),(681,33853944681719847509622818),(682,12618117935304398225478),(690,138550948626493),(693,139104060350578),(697,6752071330962855952415),(698,9298276031215756263538),(704,139100368904306),(705,3342435),(706,136905372663977),(707,16980517052),(708,1117024664621220008),(710,4612172457768638611488),(712,3689727161645864124426),(715,124258572689581),(719,1679502),(721,1639371844329504812),(727,139104932511858),(728,284753715308100463677694885914),(729,10670751777),(730,1135039063399170220),(734,136905372655821),(735,1589839391898402848),(736,4464621025927824343072),(737,139102516641906),(739,12618009843415447429145),(740,1139534964968824946),(742,11806461172968749006865),(746,139104932790386),(750,14430126103),(752,16174678185),(753,10604478497),(754,15570878578),(755,124259109585010),(756,75264229422138395597103218),(757,136903627710578),(758,1121528812863340658),(759,15839346802),(762,284753715345052483775252078606),(763,1139547061341495411),(764,12987052816778589241376),(765,981903480452620403),(766,13724918087124272185396),(767,9003029041347177382002),(769,972895729294139506),(770,986399381619105906),(771,8264938578374802260001),(772,188022327369750),(773,9150598470542459920441),(774,1139547061006049395),(779,136905372328081),(780,1121520565586559090),(781,9298280541962477658227),(782,1135043461982617780),(790,94906506713487256041439262),(791,1017931725567844466),(798,1499249),(800,26296202859678810354483231),(801,39880612852391082047912050042128187418),(802,16980517033),(807,1622031),(809,14351864145614343323654),(810,11843201539279130345503),(811,14499438098204019736582),(812,14315123789751604543522),(813,2312442300355490579888528234397714),(814,14942159955973048975366),(815,123615100291544634567647238),(816,15089887040847405711394),(817,3449143),(818,12618482721376321060879),(819,3514655),(820,3547451),(821,37782916774058281973399612),(822,14647165183078376472610),(823,3318025),(825,1135039061184561266),(827,124259915178098),(829,14564270194),(830,3514649),(831,3547417),(832,1139547610090455154),(833,136129065463174158265326177157794008154129),(834,3383583),(837,139104932790453),(838,3547423),(839,14794739135668052885538),(840,29319808829438023770046493),(841,26576027694),(842,26307592238),(843,1139547609419415666),(844,1441182120080048145),(846,3187043),(847,36574286205931623916429337),(849,1288077324264357913),(850,3186995),(852,26296202859679909463449626),(853,36272091640008663909163026),(854,9187564041573959565480),(856,16926990828139693249576974),(858,3547447),(859,118761685336198),(860,3416379),(863,1753174),(864,80273610948675),(869,3547457),(870,9298276030114096889970),(871,270241818246037521),(872,3219811),(873,57128644878783260614418486),(874,990463861641951598581708914770),(875,14942313105852063088706),(876,15052993570294320398402),(877,3252579),(879,1843289),(880,1017924578943811722),(881,3187019),(882,12617969311018801094687),(883,123155906789409),(884,711649014735487006),(886,8043618172539943247899),(887,981902925864427635),(888,299616249482075199291347124249),(889,1117015865104793657),(891,309519770017737215563647942678),(892,3514711),(894,27808651527870649867649046),(895,120410886217843),(897,1139534962686836850),(898,123155906691105),(900,225331384312115152915699851293),(901,75262495293066586417733690),(902,1139547610493157490),(906,61661120465599488792330378),(907,86441553675610017862246425),(908,1080944184179867760),(910,5756041752418271895585),(911,1116972981198831736),(912,37782510941183409924735008),(915,8338874179505261527154),(916,981904030141407378),(917,10551947455322220896270),(919,11585118278274758623261),(920,1026919683100868776),(921,1441184320109936669),(922,1139547609419292786),(923,1139534963089514610),(924,1121520564311597170),(925,3416435),(926,3449203),(931,136902486646953),(932,136905372278929),(935,837771247731761298),(936,13557424263),(939,37783174879837282938126358),(940,981868287690743863),(942,132505849667754),(943,16980222140),(945,136351656902713),(947,8338910223695174844530),(951,1950089428668399638),(952,14429675667),(956,8043618185727237677083),(960,136900943093874),(963,13557407858),(966,16376283250),(970,139104395583657),(974,76473708761177622731669619),(976,9150670508343744839794),(980,1544798451580813362),(981,1080950782457413665),(985,9150296712869919252510),(987,4543710409148386094868209466605594),(989,68312278770055771986509938),(991,9298140883638609731611),(993,68916815462319288170643570),(994,282280555275775397087943393298),(1001,15100797073),(1004,5050884560279532621497785340199026),(1007,132506319282349),(1008,1794202),(1010,819735405792378934),(1012,837749804301860922),(1013,1851531),(1014,4612122917622981713951),(1015,14315123807345938333762),(1017,981864992377716826),(1018,1008886590141939808),(1022,15570616434),(1023,15089999657227509891106),(1025,1499182),(1027,1135006073687965820),(1028,284755831075917288663650066470),(1029,282280554095039643588122443794),(1031,981904029939548275),(1032,1121520566325100658),(1033,27808651550416138681237526),(1034,125359024185548),(1035,131953609588783),(1036,14429569159),(1037,68312352552513623454531698),(1038,11843327641718031310870),(1039,10403078258),(1042,136128400686889749762659555718424179056646),(1048,125358889861234),(1052,9150593984536695742522),(1058,9150593986729276547159),(1065,856729468851143229779579912251),(1068,2535600816705977789725482202652727),(1069,123157047541793),(1070,8855148803294063091727),(1071,4868238865723254535751849076211744),(1074,9187564045975093166254),(1075,1080950781652107297),(1084,1008905284121591904),(1090,1080962878159519856),(1094,1116991675178483832),(1103,14698143901),(1104,6936682921528952782993),(1105,1932094823784398922),(1106,1013396787240902687),(1107,916113412467674390415538610231),(1109,9150666047626010296409),(1110,10551947470165694996502),(1111,6420237140058287759494),(1112,13557424273),(1113,1589803657770450986),(1114,3449209),(1115,3088705),(1117,12765556771658043711519),(1118,8264979067335235330075),(1120,1026940026482163865),(1121,104576326557677776622018591),(1122,26599578134303431016497166),(1123,36574286124867380446691360),(1124,1441182670238515215),(1125,29319698112917294823981078),(1126,3088695),(1127,5050894460773731803735194545209366),(1129,3383611),(1130,1589803657770450970),(1131,8855148803293056737310),(1132,16175087821),(1133,2804242887868810346502),(1135,1794258),(1136,1017926228211253386),(1137,131953878057007),(1138,309521584070549424160954171448),(1139,1026919682631098536),(1140,8855419025868775497821),(1142,86441553801713007995387935),(1145,136903694557337),(1146,3689727158897085054986),(1147,118761685459079),(1148,10551947470165694996494),(1149,10551974509357457203214),(1150,837768498281513018),(1152,517249969341432039186687935647780430217282),(1153,1396182408629731366),(1154,1441220604195176496),(1155,10551974489564368805902),(1156,4612208495361817772064),(1157,2629947),(1158,1139547609419391129),(1159,16980222122),(1160,16980517096),(1163,2213825479221526577166),(1166,1062974871553343688),(1169,3514721),(1171,34155733486825529103613969),(1172,29319845686869884500394006),(1173,188030850195478),(1174,14315123789751940145186),(1175,3383643),(1176,2213875027614258954266),(1177,2842939),(1178,2580767),(1179,4612208486017445126173),(1180,1134987379708313724),(1181,1761482),(1182,14698520730),(1184,3383607),(1185,4464634531777025081376),(1187,2629943),(1188,1445686270402805782),(1190,16926990787607296603275286),(1192,3449175),(1194,9335137963375833579550),(1195,3383639),(1199,9150593984536427307062),(1200,3416445),(1201,1139536065218642120),(1202,18136064257745605194104854),(1204,60149298811020685395771418),(1206,3416411),(1207,2842967),(1208,247724370334834713),(1209,1135044010932404336),(1210,12765664863547799822362),(1213,4612095878432226017311),(1215,138548934582331),(1217,122407096840658888262115334),(1219,3579078226248215167005),(1220,16174620839),(1223,1135030266030686301),(1224,14429634643),(1225,16980197549),(1227,1441182670238515217),(1228,287236849089221411937397956634),(1229,3383667),(1230,3039553),(1231,833263249520951440),(1232,15302664407),(1233,4612208486565724749856),(1235,7969898772231695442056),(1236,1117024664151195814),(1237,37783396497499936803749944),(1238,16617236399593237087901235419493253126),(1240,215509111463942),(1241,13872496542212319518776),(1242,13872496542762679066649),(1243,9298275992726473170974),(1244,13651153631026661179442),(1245,98416425255046),(1246,136349642858551),(1248,37783211944481459865616416),(1249,15167873163),(1250,14698463247),(1251,15167774859),(1252,1116992772810154000),(1253,139104396001450),(1254,1666466560019808306),(1255,13758750865),(1256,15168102535),(1258,16980541681),(1259,13651108582383788974135),(1260,96723215973965194959642656),(1261,129757070311563),(1262,16980476085),(1263,11585073225236054728730),(1264,66195662330929307807113371),(1265,16175169737),(1267,9298140884736309698590),(1269,14698561690),(1270,124255954870343),(1271,131953073455153),(1272,1646734),(1273,118761685852310),(1274,1017922379652120710),(1277,1441184319573041169),(1278,1026944424662982860),(1280,15100797085),(1281,1121521666642092236),(1283,15089945614031377539106),(1284,1062973769357050028),(1285,13872496542762007986201),(1286,16980475965),(1287,284753715308032908034016804895),(1288,1117024664151597254),(1289,12987016787981636993041),(1291,65288783368158364753354897),(1292,136905573990569),(1294,8855419025868774957083),(1295,10551929440923711389721),(1296,27808651491856696322809878),(1297,139104395591849),(1299,1292566082363932698),(1300,16980541613),(1301,810742502202261534),(1302,445875056015392774),(1304,15100780689),(1305,1026944424662892697),(1306,136904768684089),(1307,16174096433),(1308,10589516532345838239769),(1309,29319698112917294823981070),(1311,1843233),(1312,14430126230),(1313,12765709902292852490266),(1315,29319845736440270149648410),(1316,35063091961364546388115530),(1317,5829828728713110102049),(1318,139103389311181),(1319,16980394189),(1320,13288857745),(1321,16711950551),(1322,10588701346725672255514),(1323,1302667),(1324,36573585126071830688751648),(1325,16926990841650492131721238),(1326,26599578080272879938953242),(1327,93696068076206599713513494),(1328,3514715),(1329,132506319249577),(1330,10551929453568162258958),(1331,11437373169657520209951),(1332,65289853522526062886723734),(1333,14564270246),(1334,1654799),(1337,1933451),(1338,15168364710),(1339,1017931725500956806),(1341,614471),(1343,8892393559566422835232),(1344,10551929453568162258970),(1345,14362001441),(1346,111829918476942290041921591),(1347,11437499272096421175334),(1348,15100797081),(1349,2515308503280075497729613917339700),(1350,136904366031017),(1351,136905372663992),(1352,1761422),(1353,11437499272096353927190),(1354,136904365760681),(1357,15237528569424879747159),(1358,1769687),(1359,8043744286519219970071),(1362,29319661111355401872654367),(1363,2176968019871126495254),(1365,1666466567536140370),(1366,12618482751613226860566),(1367,284744042757759830836367278102),(1369,139104597008541),(1370,128107534688406),(1373,33853944717761840547381292),(1377,15167774855),(1378,14698496027),(1379,1163339),(1380,12765709898993713274909),(1381,16980517045),(1382,1135039062660710570),(1383,8338824639908823556234),(1388,1666456664415027250),(1390,1558357077675171922),(1395,131951998918686),(1400,1302663),(1404,15168282794),(1409,127557778874534),(1414,5132014178744612506526785484234889),(1416,139103388950701),(1417,9334867740801054752921),(1418,9150566928848098377817),(1419,1819479540909793286),(1421,8264979100320718872634),(1422,15168250022),(1423,139104395567261),(1425,1139543212178481356),(1426,16174620817),(1427,11806479223655571611689),(1428,123709488177312),(1430,9298167937122211668057),(1432,16980582641),(1433,136903627710614),(1434,11584825526706189361181),(1435,132506319184045),(1440,1121521666105114777),(1441,1679558),(1444,1441220604195176480),(1445,136905372827824),(1446,1441220604195110944),(1447,1121528813534773422),(1448,16980074669),(1449,27506087995559712257204238),(1451,270246216292581401),(1452,16979959965),(1453,1121528812863414441),(1454,136903694672041),(1455,1531950),(1458,1558357077607989274),(1459,9335174030106943537182),(1460,139104597450940),(1461,124806650757288),(1463,117269494126185788209430562),(1464,1026919682631073959),(1465,9187563984943204229152),(1466,37782916796576280110252092),(1469,103367622207080622914215958),(1470,75263934283211826116313222),(1472,1761485),(1473,15571108055),(1474,136904365695145),(1475,11437499272096421175318),(1476,1121521114201645228),(1477,13872496536165609562167),(1481,9150404814659709632569),(1484,851282596570955932),(1486,921139219441970303187357958226),(1487,11437373169657520111647),(1489,86445058993852977741291542),(1490,7896044219949998620695),(1494,1441184869798633497),(1495,94911671369464737698267180),(1499,981883686357368922),(1500,10551749296938616569873),(1501,12987070831177367224352),(1506,111829881506892948957519927),(1507,837769598262911122),(1509,1187975),(1511,15100780697),(1512,1121528813668720793),(1513,106390084321065885076029457),(1514,1794195),(1518,1794183),(1520,1026919682966642856),(1521,136905574195384),(1522,1121530462734844057),(1523,1693488165703065656),(1525,1292580927314640918),(1527,16174915754),(1531,708177872841491411418101317646),(1532,16174882992),(1533,16980517040),(1534,10551974491763392094230),(1535,1080947480969617441),(1536,86871619936289),(1538,616568194535689516738900566168),(1541,9335137993064527020204),(1542,9298140900131283918875),(1545,1117024659654721674),(1546,14497276054),(1547,8265123232005697019962),(1549,1017924576259162246),(1550,8855401009271242760281),(1551,7896044216647773003834),(1552,74961665921321318558793817),(1553,9150666047630171045977),(1554,981871590654828571),(1556,1187979),(1559,309521584070576447957808668704),(1561,123155504037921),(1563,1008926173902356513),(1564,981871590655082529),(1565,86871888822305),(1568,8892312527214696603738),(1569,75264524651112766155096154),(1570,15200680130468276559932),(1571,1302574),(1572,8707773032181896937610),(1575,65289927079803932852248712),(1576,981870487184031777),(1578,11807033199947459985440),(1580,1080987066341130273),(1581,1117015863494377505),(1583,1072108970797892674968132771862),(1588,16712081581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47a013cb2d1139 0xe00180cf080a 0x2a72017c3c90e29 0xe001805b8956) (w 0x17643a81091091 0x18641381091041 0x472032c3a50005 0xe9c4fa411b880a)) (q (w 0x194067811a823b 0x8043e1405b80b6 0x106c23c81ff03fa 0x42c08380cf082e) (w 0x16e103800300b6 0x16c00181a50879 0x18a42f980268007 0x81c120405b8c4a))) (q (q (w 0x41e10383ce80cb 0x27f2085c2071181 0x81c501411b840e 0xf2e1038a328483) (w 0x321e6c2070ae9 0x81c003400d840e 0xeb610383ac800f 0x2c8a1e7c20709b1)) (q (w 0x81c5a04405840e 0x11e610387308883 0x239a249c2071239 0x81c5e844ab840e) (w 0x13c610389a089b3 0x1f622abc2070f85 0x81c5f04559840e 0x157610389628ab7)))) (q (q (q (w 0xad22b7c20716e1 0x81c07c42b5840e 0xbf610382fc81f3 0x1ab22bac2071061) (w 0x81c40a45b9840e 0xd4e10383528c03 0x2c32194c2070651 0x81c26f4621840e)) (q (w 0x81e10382c289bf 0x6b60d680fd154d 0x109c09288250251 0x212c07e892a8587) (w 0xeec1de8520884f 0x189654e884a8a43 0x16f4328c3cf1539 0x18ec5d687928d4f))) (q (q (w 0x1ec442785d9179e 0x149428e86cb0e76 0x182440986fb0dea 0xef41dc83b701fa) (w 0xe9c3e5463b8776 0x1be430480fd0d5b 0xef416a85df0e7e 0xd6453347158776)) (q (w 0x1cc61998bad0d46 0x6ec54083590761 0x299c3d88bcf109e 0xd663988793035a) (w 0x2f4398c3331191 0xe7e1cf88368e9b 0xcd41da82ad17f5 0xeec1de89d68edb))))) (q (q (q (q (w 0xcd454788548f87 0x1a3435a8359065a 0x3f430486fb0d96 0x15d21acca9d1096) (w 0x21323eac48911b2 0x1c54132884b0232 0xef41ac87d505aa 0xd661cf82890776)) (q (w 0x3f4284896f1255 0x2a74426884b02a6 0xeec1dc87d505da 0xef6244835706b2) (w 0x1c561dd83b91175 0x66c30080fd0c49 0xd84125829517de 0x1d04334868d05aa))) (q (q (w 0x1c544268359101a 0xef43e1873f14c2 0x1c544268417158a 0xef43e1873f14c2) (w 0xf844e283f886c3 0x5bc42586c101fa 0x1f8409f81710232 0xd8441b83bb076e)) (q (w 0x179431d885682df 0x384006857b0c8a 0x30a40658bcb0d82 0x6640d482b70eee) (w 0x20dc1ac880d0c9e 0x1ec437d868d06c2 0x1bd44b685090286 0xee424e80fd1256)))) (q (q (q (w 0x5c60b7884d0776 0x1b040708b250019 0xadc3bb8c290196 0xdd445042b78352) (w 0x38c3a683b30f26 0x30a42cf86c1020e 0x1e403f82910eee 0xf841eb82b705b2)) (q (w 0x4fc0a187b102e2 0x1b2c346896d0a12 0x3f449586fb0dea 0xeec1dc83b7093a) (w 0xd8441b8359101a 0x13aa0a1c16f109a 0x215c42782ff0a3a 0xee4202810b0236))) (q (q (w 0x2a745a184b70776 0x64c0a1884b07ba 0x1f2a0a1c16f109a 0x1ec20b7c1430742) (w 0x15340c7884d06fe 0x41c17580c701a2 0x9dc03286cd10ae 0x92c104817f04ea)) (q (w 0xd8c1aa88651412 0x20dc24483150772 0x50c3e583a702de 0x15ec4c487fc818f) (w 0x169424486cd08f2 0x2dd442641718b52 0xda433b8465109e 0x5c410283530062)))))) (q (q (q (q (q (w 0x215c2ba837d0bda 0x31c2ce85a50b4e 0xc541dd83b9074e 0x20dc24481430f96) (w 0x241442b40c782de 0x203454382fb051e 0xe9c196834f0b72 0x130442a8a8f11e6)) (q (w 0x3c43c98517109e 0xedc2508609096e 0x1b2c0a187cb0776 0x1cfc37c87410d6a) (w 0x18320b7c0c70f86 0x2a742d284050b7a 0x1474278884e82e3 0x2134281817110ae))) (q (q (w 0xee40b7884b0232 0x1f0c39f8a610776 0x169430640c7818e 0x1bd439d852110ae) (w 0xeec1db84b70942 0x20da0b7c84b10aa 0x50c3e580c70742 0xeec1dc8184818f)) (q (w 0x61638a86ac8287 0xbb20c7c21b0255 0xedc2aa42778912 0x122426742b78776) (w 0x21442db880c85f7 0x109a1acc0c706ab 0x2134520818512de 0x6121b0c9eb019a)))) (q (q (q (w 0x109c42686f512da 0x6161ac846f08e2 0x1f2c0c283610515 0x87c360881f074e) (w 0xd643e184890606 0x6161ac839f0e7e 0x1be41ac84270d59 0xd8e5488361830a)) (q (w 0x6e44278b430235 0x26404787cb0eee 0xd64063885106c6 0x12dc1ee81851246) (w 0x9da04cc361153a 0xe7404c88230746 0x208a063c0991046 0x17b20c2c099074a))) (q (q (w 0x2d6c19443598faa 0x20321b0c0991046 0xe7441143638746 0x25bc15b437f8132) (w 0x156c5fd41438286 0x122453182291396 0x20344bd87ca8453 0x151c1d181a9074a)) (q (w 0x8a442b8143109e 0x2a74425837f106e 0x264411836110aa 0x31e3ea80c7109a) (w 0x26441185b706c5 0xd52063c0c710a2 0x1e4c1a683a3151e 0xadc25b84c310aa))))) (q (q (q (q (w 0xeec1db884b0942 0x2cd20a1c0991046 0x2a440a142b786f6 0x2d4c380807912a2) (w 0x6ec1dd83b90e2a 0xd5642781850f96 0x1a340bd8ac5032d 0x105c08c81430df6)) (q (w 0x1f2c0dd8355109a 0xdfc41b884f030a 0x31c0b7853e8287 0x31e24e814301f2) (w 0x214406384f11095 0xe8c40681430b6e 0x10ba04cc0991046 0x122433b40c78912))) (q (q (w 0x5be23488108287 0x61609582a9087d 0xaa6063848913ea 0x4ac24483230515) (w 0x122419185e686ab 0x11ca1b0c2a90256 0x15d41aa836100a2 0xaa4095848915f2)) (q (w 0xf0c33940518012 0x78c2f383690b12 0x17bc1ff82df0e72 0x8ec244805100ce) (w 0x146154812b0bca 0x82413a864d0d99 0x1b8412f82e70b1e 0x31c244839d03da)))) (q (q (q (w 0x14409582a9043a 0x1174315853e80a3 0x4ac02884890646 0x14fa028c2a90bca) (w 0x144033caf90aea 0xf5c08340518912 0x19e2448066818f 0x12241eb8677020d)) (q (w 0x41a0f1c0510b56 0x17bc0f6c3d7081e 0x78e02881e30ad6 0x19dc2f781ed00a1) (w 0x2412f421d8912 0x9f40188767073a 0x174c2ff82350532 0x2c741fd83d90ce6))) (q (q (w 0x78c02884890786 0x19c10e82790b1e 0xb6400d42358286 0x15140cf81a9005a) (w 0x88c102861d151a 0xf4415288e1073a 0x41c3f583e103c6 0x12241ee85ff0d7e)) (q (w 0x14411a843d00f2 0x50c033821d0b1e 0x8142bf861c833f 0x9d42ac89a884eb) (w 0xa2a13ac5ff0ad2 0x67c470844d0916 0x10f43f58275054a 0x41c46c83e107ba))))))) (q (q (q (q (q (q (w 0x163c13c8143046a 0x14403381e3043a 0x44449c40518912 0x1540b94067822a) (w 0x25440c41158a26 0x5ce51381948287 0x13ca0cfc7810179 0x147405941e391ae)) (q (w 0x8760e689268167 0x26428d85191515 0x9d624486cc846b 0x11720e3c1c7132d) (w 0x15d44f9427997ce 0x1224265427d820e 0x16ac20785ee8533 0xa9624485c904fa))) (q (q (w 0x2423781270799 0x118425841278912 0x7ba13ec57504fa 0x2be414c81270fd6) (w 0x2a42093c48904fa 0x13d2154c489138e 0xb9415182230406 0x18bc2f4828b0ffa)) (q (w 0xaa40f7846f05d2 0x9f457c8299024e 0x2093c2a50912 0x1b0c4a08b9f1522) (w 0x1e414b8291076a 0x9f65a1810a83df 0x460a82a387ba 0x3a407680fd0f3e)))) (q (q (q (w 0x20bc0f786b1105e 0x74429941ef8a0a 0x12e42fe842883a3 0x1c3c29d8bbb07de) (w 0x1474343868512c2 0x5f444b42a58132 0xd4c224878c8553 0xc8e2f8845c85bf)) (q (w 0x2c0a143c395050d 0xf745084353956a 0x313c121813686ab 0x90e06d84e103ba) (w 0xecc1d8822b05e1 0x592115c6cb0cd2 0xbc60ea81cf0856 0xccc07681b30ead))) (q (q (w 0x1bfc233810686c3 0x24d415b43638a22 0x207439942b797fa 0x21ec0a4864286d3) (w 0xd5c0e781d70f72 0xe7e1d0884286ff 0x24bc2058a43112d 0x1224361824f0346)) (q (w 0x2f44f78165009a 0x111409783a70dc6 0x7140a488830efe 0x754075404d8132) (w 0x225425c804d01d7 0x7141ea853b0a72 0x210c3dc842b11d2 0x14443d404d90de))))) (q (q (q (q (w 0x4045ea804d025f 0x2b3c4fa404d8742 0x52600480050912 0x6a417841c58742) (w 0xe9c0e283a1034e 0x71638d86cb0202 0x69c08ecacf0239 0x210c5e2837f0a92)) (q (w 0x2400284530742 0x20bc0808bd510de 0x69a0eac99b10c2 0xe8402681cf0292) (w 0x1364308101038a 0x21ec0e680ab0765 0x27ec3dc80db0a8a 0x210c0a481d50d86))) (q (q (w 0x27bc3bf83a1034e 0x1a0a055c10101d6 0x14e429d832f0706 0x1c3c4cb81650d32) (w 0x2f444187f90d86 0x1320a4c0990efe 0x21ec474814903aa 0x6a40e781d70f72)) (q (w 0x4045ea80eb0156 0x1361d38861105e 0x191a055c1011829 0x36c0e781890866) (w 0x14e42f8889711d2 0x22d449186271776 0x7344cb86c70d92 0x139c43d88950a0a)))) (q (q (q (w 0x2ac25b84e10216 0xe9c05e80eb0efe 0x4045ea886f009a 0x2a2443d404d874a) (w 0x1340ac8bd511d2 0xb5422984ee8157 0x210c5ea886f103e 0x1343b888608293)) (q (w 0x34c229864282cb 0x52452c8897112a 0x4fc5ea886f0856 0x5643dc800502d2) (w 0x56462c8165105e 0xe940558a8910f6 0x444093404d809a 0x23a40e085388157))) (q (q (w 0x11a4071849a81a7 0xcdc50581ed0be2 0xe8444a84fb0dc2 0x245dd88970346) (w 0x1c3c069874b10de 0x27d41e8836712ae 0x20bc3cf8861000a 0x21ec0558c1d074a)) (q (w 0x2ffc5ea804d00a2 0xe9c244805110f6 0x1dba069c04d17aa 0x171c16a86fb0666) (w 0xe8441782671086 0x114c026879f074a 0x2f5443780d310c2 0x1b2c19981c681c7)))))) (q (q (q (q (q (w 0x12dc1f286fb0293 0x2f54437879f0a8e 0x1341d28267105e 0x1dfc0e983a7017a) (w 0x2184071887b01a6 0x38e071887b0fa6 0xc940e083a110bd 0x114c02687d310f6)) (q (w 0x2f5443780d310c2 0xccc1b4416581c6 0xe7c417877f037a 0x1343cf83a504ce) (w 0x38c0b287b910c2 0x113456c40e381a6 0x1dfa0b2ca4114ee 0x59420887410292))) (q (q (w 0x210c16a83a7017a 0x4441d2882f0742 0x1e7c00280d301c6 0x10ec401404d809a) (w 0x38e1ba8b5681a7 0x446421826f0a59 0x2f44f7807f0075 0x1e7c44a83410746)) (q (w 0x1343eb826f0efe 0xdf4154414997aa 0x524069816586ea 0x1f5c5ea884304de) (w 0x1dfc0ee81a9009a 0x5261ce854503be 0x1dfc3cf83330109 0x524417826b03be)))) (q (q (q (w 0x1343eb854503ba 0x17c436f862682d3 0x59445a88950c96 0x2d5c44b868906ea) (w 0x210c13781110e2e 0x524417833302d2 0x15140d481dd0f3e 0x1343eb8bd510de)) (q (w 0xdf41ce88428223 0x21bc2b988428293 0x2f5402681658fae 0x217401d4169873a) (w 0x68e3eb80bd13de 0x141d1809b1521 0x14ba0dec009009a 0x254421184a3097a))) (q (q (w 0x3bc34483fd0212 0x21bc44184530612 0x2643cf88430fae 0x218451881bc8383) (w 0x14c40268bd50382 0x5a41ce811102ea 0x28c44334169979e 0x1020b4c04d02d2)) (q (w 0x5d662782431652 0x6f6421826f155d 0x6f40ef80850efd 0x15140d4879f0666) (w 0x5a44178bcf04d6 0x2f5402687d70222 0x1a3433f80b8810b 0x17d437d807b0d96))))) (q (q (q (q (w 0xf92088c09907ca 0x254443781698dbe 0x21450e81950d12 0x70602687d717aa) (w 0x1eac0e084f110c1 0x1ada0e0c04d010a 0x2184004826b09c2 0x1343eb81c101fa)) (q (w 0x1eac0b241c1800a 0xe745ea804d112e 0x59604281c1105e 0x20bc3d5842b01a5) (w 0x2f540428a1d0382 0x3bc3cf82db0efe 0x20bc1ce804d0fae 0x25440b440d38382))) (q (q (w 0x21bc06981950d12 0x1eac5ea87d7143a 0x46a042c04d010a 0x214430816509be) (w 0x2f5402840858a7e 0x122419140d3810a 0x32208dc1bb1286 0x1b842ba8107007e)) (q (w 0x1224470828b0bce 0x40c173832b0012 0xe3c611811b065a 0x1dfc1ce889505ce) (w 0x6ec1d180bd0876 0x1343eb80d310f6 0x1a042b0870c807f 0x3243f688968193)))) (q (q (q (w 0xe741d18843017a 0x2f54437834d0656 0x34c43d804d0fae 0x225a08dc10305ce) (w 0x19ec27b41498292 0x26c4f8804082cb 0x59409b813903b6 0x170c1d18219024e)) (q (w 0x13417380090656 0x36c0a4810301a6 0x46c01f8375000a 0x1c440f81868083) (w 0x1f5c0dd81a303b6 0x36c069887b009a 0xcb408d803f06ea 0x1061d1804102c6))) (q (q (w 0xfc020839d0855 0x1aac1ae403f8236 0x291c38d84810cd2 0x52428e8bbb1382) (w 0xe7442182cd112e 0x2f5443780b50c3e 0x1f5c0dd82e7062a 0x11bc069887b009a)) (q (w 0x13fa020c603096e 0x44c301804108a2 0x10601f80d308de 0x152c31483eb0469) (w 0x220c44a83411416 0x2eec29c8689116a 0x218435186850e1e 0x324195409b8376)))))))) (q (q (q (q (q (q (q (w 0xa0c34080cf1712 0x210c19c809b059a 0x1c3c5dd8897073a 0xc9435186850d86) (w 0xfc3cf804110c2 0x2f5443782e70376 0x34c43d804d0fae 0xb4422682cc807f)) (q (w 0x12dc421835d0dca 0x5f42ea8ab306ea 0x23a428e88970932 0x254434386b910de) (w 0xff432d40418d12 0xb3417b8227089a 0x98416883b1076a 0xcb44428b9f0d52))) (q (q (w 0x1fe439a8697121a 0x1a2433180fd1106 0x26e54086850d86 0x1d142d181f90549) (w 0x108448086d70e5a 0x12e404d88971486 0x24a425b8325097e 0x258438780410a72)) (q (w 0x2a04343868512da 0x3f443d886f1106 0x6ec04c861f10c2 0x34c43d8bd5016a) (w 0x1343eb803f105e 0x2eec17c82348083 0x22d438786270a72 0x1aa4344868507ce)))) (q (q (q (w 0x3f45408a5d1196 0x20bc44185050376 0x21840208c23112a 0x1343eb8bd510de) (w 0x10601f80d310f6 0x2eec17c83f10469 0x1c3c31386290a72 0x296c3448685116a)) (q (w 0x210a04dc1951196 0xb44245830106ba 0x17c41f8847f046a 0x1c3c31386290a7a) (w 0x1a2434286b9116a 0x220c00480050d0e 0x147444a804108de 0x2f5443780d310f6))) (q (q (w 0x44e03c8a908193 0x1343eb80c9032e 0x17740ca40c98082 0x1f5c29c871b0d1a) (w 0x46e069887b009a 0x11bc08d85050191 0x1f5c0dd803f0082 0x326069887b009a)) (q (w 0x22ac08dc1050961 0x11bc06980c9096e 0x108428340c98082 0x24a434387c512da) (w 0x134428e81950dfa 0x1e7c44b81b5099a 0x3a40668105059a 0x220c05a84b70962))))) (q (q (q (q (w 0x21ec02687d710de 0x104237849d01a6 0x5f209cc0c917aa 0x1c3c5dd889701c6) (w 0x6d407681950d0a 0x1e7c273811a81c7 0x11bc064813901c6 0x21bc01f882f0082)) (q (w 0x21ec02687d717aa 0x26432e403f81a6 0x32604c83c08083 0x1fba071c0990dad) (w 0x26436c41398132 0x58e04c86528293 0x260a0b2c0990cad 0x26421241698132))) (q (q (w 0x65e04c865e82fb 0x149a0e0c0991575 0x26410a41c58132 0x74e04c829a838f) (w 0xac20a5c0990295 0x26427441d58132 0x55604c815483af 0x2e20efc0991359)) (q (w 0x26402240b98132 0x7e604c826c808b 0xb0a0aec09902b9 0xd5c01040998132) (w 0x89e0c986ec842b 0x44211ac1930bc5 0x203c52041118362 0xa4449841b1953a)))) (q (q (q (w 0x93e45287048487 0x9b63c2843b0fb9 0x1dfa054c4190151 0x50642187b90282) (w 0xa0e1d882bf1391 0xa6e07e8beb1501 0x7cc0548bd51835 0x1f7202ac0550152)) (q (w 0x4e2152c8810376 0xc644d982d702c6 0xac64e181a68553 0x189a161c5b7112d) (w 0xed2166c33514be 0xcb437d86cb0396 0x1e9443a8be30a6a 0x11043008575092a))) (q (q (w 0xab407c8881096e 0xf5c08383d10086 0x161430988068087 0xf5c0838043063e) (w 0x162c21c404398d2 0x25cc0bc80430ace 0x13c1ae4043912e 0x35c1d9404f86b6)) (q (w 0xb5e548802081af 0x9bc42182d50d52 0x12e02581e685e3 0x77a0e9c07b03a5) (w 0x14f41f980130a36 0x248c09481250a72 0x296c02486b30cfa 0x3b40da840d0632)))))) (q (q (q (q (q (w 0x4c0a880988093 0x65448385390a7a 0x19f433389230252 0x291a009c0ed036a) (w 0xb740a8851b0bae 0x19d435281630192 0x2ec24680d90ce2 0x4a409283f7002a)) (q (w 0x75a00ac2f9036a 0x5c28d83f10552 0x241c29c853d02a2 0x19fc342871b032a) (w 0xc6c17c80150cf2 0x1d4c35989b50c52 0x6d407680490026 0x105c02a401589a6))) (q (q (w 0x311a04ccbdd0093 0x1c140e6877f0b6e 0xe9408e40bb8a62 0x267c2e940d98742) (w 0x47621b855f0356 0x15b42bb80890315 0x2261118401023a 0x262453583d70045)) (q (w 0x97c5f7802f020e 0x69c06c80890406 0x3c080815901b6 0x111a007c3a1074a) (w 0x15242448bc508a6 0x14c452b87048047 0xbc578800e805f 0x72c01281a910b6)))) (q (q (q (w 0x2ec29881c30e0a 0xbe04882b0801f 0x1c9a007c1cd001d 0x2f2c38c40898912) (w 0x16dc02680bb9852 0x47600783a7017a 0x19a43de872f1139 0x13b438384c10f3a)) (q (w 0x207c22982d50a02 0x4fc06285770abe 0x4041d080eb0616 0x314401e82230e3a) (w 0xe94036859f00ee 0x940d483a71852 0x16457885310396 0x23421e840707a2))) (q (q (w 0x47452883dd1506 0x4040e84077801e 0x24e447287a0818b 0x22346058c211726) (w 0x1fcc0fe81f30b72 0x2bc1d080c50402 0xf441ee8a8300ee 0xe9c5788a5100b2)) (q (w 0x2341d2811d1852 0x72c012800f0352 0x2f2c52540778a62 0x3e00780771852) (w 0xffa057c1bb0f91 0xf405840c596d6 0x6a460085310e0a 0x23c382403d858e))))) (q (q (q (q (w 0x276a01ec03d0a62 0x19341a440eb84b6 0x4760768a5a8203 0xfd2092c2d5066e) (w 0x2eda094c9df1216 0xc320acc3470696 0x41a0c5c10f0072 0x2fc3cc41b581ce)) (q (w 0x70e3778298817f 0xc20e6c4ad0255 0x7c436641d18912 0x22c05641d783e6) (w 0x1b9c0d4810b00e6 0x269a045c7050072 0x1c4083800707b6 0x12cc056400780e6))) (q (q (w 0x1c12038c1a90072 0x50c0d480710a8e 0x2b62a382fe80e3 0x1c60a181a900e2) (w 0x2b60a181a90159 0x4ec09a80e7000d 0x150438280390316 0x6a403880ad021e)) (q (w 0x151c37340078286 0x1e0a181a9000e 0x22a038c0af1079 0x1e0a1800709c2) (w 0xbfc045ca31036d 0x50c00380ad9876 0x11b40b0850e800f 0x39e25b8a9c815f)))) (q (q (q (w 0x104461982a31539 0xaac05e410f947e 0x4ee04780bc826b 0x62204bc4e5012d) (w 0x25c08380730ee2 0x36c26d81050352 0x1c142708174812f 0x43c00381a9012e)) (q (w 0x25e0878477020a 0x50e05e83a300d9 0x2f20bac2c50179 0x25c12c418b8592) (w 0x43c54e84e1000e 0x151417f40079522 0x1e0d4810f000e 0x25e0728389030d))) (q (q (w 0x14f2072c20103ad 0x71402284a507ce 0x5c18e410f8a52 0x3f4342894114ca) (w 0x6de3a380bc830f 0xf920e2c3e510e5 0x16fc5dd41d784fe 0x26c45a855083bf)) (q (w 0x79e45681530d12 0x128a0fec51d02f9 0x22d43318951059a 0x20ec37b88488407) (w 0x287c0a880b88447 0x1b2c346867f0666 0x1bec41087e7107e 0x96607783e5090e))))))) (q (q (q (q (q (q (w 0x19f433386c30171 0x296c3598941029e 0x20ec19982d5170e 0x9643f8886b104e) (w 0x301454740b981de 0x88c41e425997c6 0xb54229883a84b7 0x21a2151c5db0bb2)) (q (w 0xeac13142a9917a 0x61c0cb4263970e 0x281c5a680d70d86 0x15a0cbc37d05aa) (w 0x130441387e303fa 0x254410181c480af 0x222c0ae86fc838b 0x12fc07e845302a6))) (q (q (w 0x8544af88450982 0x15e02b88328557 0x1b1c28a876d10e9 0x3f424381c510e6) (w 0x98c5a64215842a 0x98e36586b50cd2 0x2a1a158cacb1455 0xb162b88629119a)) (q (w 0x1c62164c0fd1525 0x17043eb42cd97aa 0x121a16ec7db09f2 0x5944d842f781fa) (w 0xdf4094812c85f3 0xc262f989988603 0x1bf2185c4b70459 0x6b2186c2271636)))) (q (q (q (w 0x209c3da8873066a 0x14c44588f4835b 0xfbc210844f0982 0x1bf40d78a2102e6) (w 0x30a029c51f1252 0xc6c29e83e7003a 0x250449184a50dca 0x1b241238529029e)) (q (w 0x145452c818d0d86 0xeca061c33506fa 0x130406141738506 0x91e1bd81288187) (w 0xe541d982a11119 0xa0e2c383750726 0xa8658f89dd16d5 0x20cc44e837d13bd))) (q (q (w 0xc8e5e787968633 0xcde0c98c390366 0x1eea19cc37d0251 0x2cb41088127039a) (w 0x122404d894d096e 0x8204dc88f1102 0x73607480fd024e 0x54c0e682210135)) (q (w 0x33c08f409b866a 0xe609e81370072 0x1e5c58a83410471 0xcdc61b40cf90e6) (w 0x39c010411f8326 0x176415683988443 0xa842f883751446 0x305c4ea864d066f))))) (q (q (q (q (w 0x1f9c41e883902fa 0x8422985490b4a 0x23e45068a54868f 0x2834498434b82a6) (w 0x16941a58291052a 0xd1c1b3c153017a 0xdfe1d1879d02e2 0x1a242038951064d)) (q (w 0xc9e22988f916a6 0x2fec06e855f014d 0x15141d1879d1222 0x2e8a1bfc37f014f) (w 0x1a1441c8257179e 0x3f436186c7038a 0x8442388210eda 0x13f45ac87ac84af))) (q (q (w 0x20a44af80570d22 0x1b6c107826505aa 0x16ec14487950d26 0x15e0b8836708a6) (w 0x15c2fb84050a7d 0xdfc0b8802104ae 0xb5419a87b680af 0x10fa12bc95f0982)) (q (w 0xc9c03c836792d2 0x54c0c9825706ff 0x107c2a9438388a6 0xe0426e833f0216) (w 0x14744e08271118e 0x13c425b883d0166 0x211c3f385bb153a 0x20f441c81fc8167)))) (q (q (q (w 0xd92138c0210fce 0x2f3c3c884dd174a 0x114c49b87af04e2 0x17cc0c980b30042) (w 0x2ce02b8849108e 0x2fda138c5731139 0x42c03c87a51472 0x2f44bd8b43087e)) (q (w 0x12dc1ee81930746 0x13041bf4365953a 0x200a1bfc45302a6 0xb6c5e7856504da) (w 0x64c2b988810f4a 0x84378837f02a6 0x2cc138815306ca 0x1e416b426d80ae))) (q (q (w 0x199c47c88ed04e3 0x54c41983190d7a 0xc6613e87a485af 0xf7400d81250672) (w 0xcd43544125953a 0xe0c180883505aa 0xb5c092802102a6 0x15c13680b302a6)) (q (w 0x15ec16385d280af 0x4963ea8a9c8167 0x312136c2e50e05 0x2420d881b0f0e) (w 0x15e42f242c78912 0xb9c2f3810707ae 0x15d454e82c70f42 0x122453189d111b2)))))) (q (q (q (q (q (w 0x20f441c8bba858f 0xc0602b82c685cf 0x63219cc0570249 0x20d20c6c2270aca) (w 0x178204dc89d0136 0x179c16f855705fa 0x6141eb810708d2 0xc0c3d088d9166e)) (q (w 0x1e920c2c489043e 0xce40c242df979e 0xc040c983a900ae 0x3745658c4080af) (w 0x15c1d182fd97f6 0x9f406742298452 0x2a741ee84f110d2 0x2d3445b8622819f))) (q (q (w 0x17442e582ad0ae2 0x22d4311427d8be6 0x18fc2b387610ae2 0xc062f9859d0b16) (w 0x22d45a68a370c45 0x18fc3b287610d96 0x17cc1be827d0b3a 0x33c010884504fb)) (q (w 0xce641d837d10e6 0x89c3bd8a551771 0x151c3cb81dd05b6 0xce413e84b70992) (w 0xdf443980cf0042 0x21d41d180bd1076 0x33e02b8229058e 0x211426483230359)))) (q (q (q (w 0x20ec0b882150042 0x15c067882710e6 0x12dc10882c483bb 0x85654e8a751706) (w 0x1d5c11c80e7153d 0x20ec0ee887506fa 0x21cc0678827066a 0x2cc5db40e780ae)) (q (w 0x49401081ad0b02 0x20ec0c9817f0752 0x2ce0738057019e 0x2a7c061805110d1) (w 0x2cc43a81250042 0x21cc067882701ce 0x15c3f8886b1076 0x1694150879c80af))) (q (q (w 0xe8c11a8b250167 0x30e02b8193049e 0x33e0388bcf0f21 0x704497852312e9) (w 0x15c402d89ab0e96 0x9842d482cb0b9e 0x4dc1968345001a 0x16ec25b84c50976)) (q (w 0x10e2006c1030be6 0x17442e985630602 0x2840c480d10656 0x36c0818133014a) (w 0x10e44978b6480b7 0x239431383d10e96 0x341b3805b065a 0x6a4614820d01b6))))) (q (q (q (q (w 0x1c54184531796 0xa942f982ff0492 0x1514152837d18b6 0x6cc06180cf02a6) (w 0x64c127811f0352 0x21e2006c057046a 0x15145928581163e 0x34163405b8352)) (q (w 0x2c945658878801b 0x93c0d4817f0a8a 0x28602b81bb0326 0xa94154837d0611) (w 0x2a0c0c9807118b6 0x2842a281bb000e 0x34036811f0352 0xb9414040a180ae))) (q (q (w 0x207c06d81ed0bce 0x30a43d089f50dc2 0xbfc5e58489030a 0x178c02d80070352) (w 0x2842a2800d0376 0x15c0c981a9049e 0x12dc54e8838801b 0x3431e884280af)) (q (w 0x28631e889480b7 0x70c08588af121d 0x308c19340a5953a 0x29454840c38042) (w 0x1fc1a0879f0186 0x1dfc1d180bd0346 0x24ea052c1530326 0x25b42268509080e)))) (q (q (q (w 0x45c34383dd096a 0x1e404388f90186 0xcfc119408782a6 0x7ec1f683eb12da) (w 0xde41bb850109da 0x236c02081630272 0x146428d80f51262 0xa5414b80810106)) (q (w 0x114c0be84870522 0x2a440108c230186 0x2941d180bd010e 0x21ec3fc8883112e) (w 0x82043c57302a6 0x29625b84c1153a 0x34050863d010d 0x18f4437408780b6))) (q (q (w 0x21e00680870143 0xd040a08bcf0f3d 0x2f40d189ef00fe 0x54c0c9877f0746) (w 0x18f406980bb112a 0x284006808700b6 0xaec336405b801a 0x1e43bf803b0d26)) (q (w 0xbc41bc8377011e 0x22542828129017a 0x1fe4441826f03de 0x16c006882f1086) (w 0x8f42e0883c810f 0x22b2050c057108e 0x1d0434688f903a6 0x2ee16a86590242))))))))) (q (q (q (q (q (q (q (q (w 0xcc435482710075 0x35c1bc83770176 0x2ee16a8153057e 0xbdc13282a70555) (w 0xb5443f802108a6 0x1e0c0478a911066 0x20cc16b86390176 0x16dc05e888b1002)) (q (w 0x30e02d80870142 0x3d428d892f08ad 0x5f4387807d00f6 0x257c2fc8327090e) (w 0x6c2258a9d0042 0xcd437989c90fc6 0x1702067c0a102a6 0x1df410580d18442))) (q (q (w 0x6e441440d38ee6 0x2a44010825701fa 0x1e43428923115a 0xed401d86c30d92) (w 0x64c06780d3057e 0xd9a01dc0a102a6 0x2a44010895f08a6 0x20a2067c153066a)) (q (w 0x8412b82f70b82 0xec04780cf1522 0x2f405081530186 0x16c0c980870b6e) (w 0x82c19a80d08077 0x21cc4378869104e 0xee02d800d0076 0x211c400888b0175)))) (q (q (q (w 0x9ac52d40c39066 0x1e0c16d8763019f 0x54c16a86390186 0x30e423883305ae) (w 0x129c00e84c505f1 0x2e7c3728151029a 0x842298a8101fa 0x1a144a0895709e2)) (q (w 0x1f9c15f83b50d86 0xa6c5188226803b 0x2a441e8802108a6 0x743ba808f087e) (w 0x208411e85b7017a 0x16c01d80870186 0x30c19a812c803b 0x138416a80ce8187))) (q (q (w 0x4b2067ca9d0036 0x30c067802108ea 0x16c043801d02a6 0x2a7c5c3401d8076) (w 0xed436184f11282 0x21e413886f057e 0x2a440108a310359 0x2f4043877b011e)) (q (w 0x21bc41383350b6e 0xec00e883b10e6 0x21ea00ec00d00b6 0x2ab201dc1bb0c7a) (w 0x2f420386f9011e 0x2e1c2db85090d66 0x1b437980fd0056 0xaa443d84530076))))) (q (q (q (q (w 0x1c462d8c370e0a 0x6ec541800d0326 0x1e7a015c01d000e 0x7201dc86705b6) (w 0x2a7200ec02b147e 0x1fac38c402b86aa 0x9bc01f848913a2 0x16e00e800d0c7a)) (q (w 0x16c00680a11085 0x308a043c01d00a2 0x73400181e7024e 0x21ec41785050e4e) (w 0x16c0068895007e 0x54c00e848900a2 0x414093403f810e 0xde433080448143))) (q (q (w 0x1e0c0b9851b1426 0x21fc400888b04a2 0x76c310813c808b 0xdec04d847d01b6) (w 0x1d8c196881f06fa 0x76c01c828a8137 0xd7423e82d101b6 0x273c2ba809b00a6)) (q (w 0x1d8c0508021008a 0x64c1968331065e 0x14443f8153001a 0x1c3c36186870d72) (w 0xc0c38f88ad0d0a 0x7342db80bd043e 0xfc043805b1066 0x41a01cc01d0912)))) (q (q (q (w 0x2c742f38783139e 0xed410882d1057e 0x2f401c894d14b6 0x22b434285b70d86) (w 0x16c2448833039a 0xfc0438153003a 0x112c04789c88073 0x54c45688cb0126)) (q (w 0x58c5b78172808b 0x28ec38d807b0d96 0x20ac3b9844b1426 0x202c46a40538fc6) (w 0x23e2e282b90bf2 0x23c4c38a170f59 0x3a407d80530136 0x844af801b008a))) (q (q (w 0x20ac3f280a1016a 0x1d8c379833b067e 0x16c028832d066a 0xe401f808702a6) (w 0x742448303043e 0x20a44af85c0808b 0x1ff445a827880a7 0x1aa4108868905a2)) (q (w 0x14c0e6894d11da 0x14e01081530912 0xac02980450685 0x1224043803f0072) (w 0x16c00e800d00a2 0xac10580208073 0x21bc028848910d2 0x16c01c882710e6)))))) (q (q (q (q (q (w 0x1ba015c01d001a 0x12243fe8b1d036a 0x9b42ab40398aea 0x12a01fc4891622) (w 0xcf41af82b905a6 0xa941be8b27120a 0x1ae4361819b007e 0x1acc35789410cce)) (q (w 0x8341088217173e 0x273c10f83030072 0x21dc37985b7017a 0x30dc382887b0552) (w 0x122417f807118b6 0x178c0d4800d00a2 0x3f40dd801d0326 0x1c541805b00da))) (q (q (w 0x6ac624400d8056 0x2a420b85a50746 0x3604c800c803b 0x1ef2015c5b703dd) (w 0x22201cc7a3179e 0xfe2a68465103e 0x2a7400d83350429 0x10458b82c8808b)) (q (w 0x1b0c0a78941030e 0x12e16a83b301ae 0x20ec1138c170a0d 0x16e15f821c80a7) (w 0xcf2037c14b0cb1 0x234c4978961071a 0x21e1be86c30d8a 0x9f2047c59d1211)))) (q (q (q (w 0x27c29d40938dbe 0x1b14388872b13f6 0xdec28f804703f2 0x20ac3f187730f5a) (w 0x26e2c28328808f 0xed204fc60f020d 0x41a050c331057a 0x9cc5fd40c3878e)) (q (w 0x2d2a067c9cb1816 0xdf419685f1011e 0x20d4547831f040e 0x1134467408f8036) (w 0x15b425780e90422 0x3462be83d91666 0x16b431a81811731 0xe6c1ef845f0936))) (q (q (w 0x34e08383ad0c1e 0x1e4206bc21b0add 0x139c03c84d711f2 0x3b40108a9d1522) (w 0x17cc43940db81fa 0xa2a073c5db10ea 0x22207ac0031376 0x4ba066c003019a)) (q (w 0x14441440fb8b6e 0x2f545ee81f28207 0x237a082c0a905da 0x45e17a86010c36) (w 0x114c092c52509dd 0x4be43787b9112e 0x122401f8459020d 0x3fc5168bc48267))))) (q (q (q (q (w 0x20ec1738848826f 0x21245e988428273 0x7f209ec83b0eea 0x2f1407341418982) (w 0x11b408d40e785aa 0x113456c89c28237 0x1ba420e850d0a26 0x21d208dc8f70236)) (q (w 0x4520a5c7a5061e 0x2f20a7c4170152 0xa2412f417384a6 0x61614483a88303) (w 0x2f20c3c2c10179 0x22c405e41898b2e 0xc614480308327 0x2d3a0d1c9cf0179))) (q (q (w 0xa244fa41ab8512 0x6d61448a76835b 0xbb20dcc2891411 0xa2406741c38512) (w 0x73662f80bc819f 0x2f20e9cb850179 0xc0c05e41db9622 0x37614480dc83bb)) (q (w 0x23820f3c2890a55 0xa2414f41ed8512 0x81e10f80bc83f3 0xbea105c6170179) (w 0xa241ac42158512 0x3ae07580bc842f 0x74210dc6070179 0xf405e41d18512)))) (q (q (q (w 0x36614480d8807b 0x9da10ec7950179 0xa2417e421f8512 0x2ce14480b28443) (w 0x2f2082c2890209 0x23c05e42278ea2 0x2f60038a82811f 0x18d2114c9b71509)) (q (w 0x122204fc57d013e 0x2119c549178a 0x8d625b84c3153a 0x7ea11cc21112c9) (w 0x216405e415582aa 0xdf43e783491346 0x25402c42518fba 0x296404c898e84a7))) (q (q (w 0x794037425792fe 0x29941648a81002e 0x16dc4bd886e80df 0x1e7c19981de83cb) (w 0x5442c841df864a 0x9ae2c5843c84bf 0x9a208ec3330239 0xcf20e0c1c111a6)) (q (w 0x19aa134c8ed126a 0x166c2ca84070b3a 0x18dc3098c4284db 0x30c3cb84410c6a) (w 0xcb413487970882 0xb5407e83610eae 0x307c078825a8187 0x20f418a80010f22))))))) (q (q (q (q (q (q (w 0xccc078876e84b7 0x52e0a587a50df6 0x2da2138cc470e09 0x3c43ab427386ea) (w 0x19541d842778666 0x9ee07e827a84f3 0x1f6c3e884c105b9 0x1f42140c001188e)) (q (w 0x2a7425b8c4705ba 0xc5400682808513 0xa0600683150512 0x89c024428989e2) (w 0x68422d4295882e 0x1f6c0008bcf0f66 0x8a44ce85148537 0x1f3c229829b0fba))) (q (q (w 0x1f6c18a8001052a 0x309412387a68453 0x12443e48229029e 0xa24140800d0fb6) (w 0x2dea0a7cc47062a 0x26dc128422984fe 0x5d405842478fb6 0xd9c09f8b130c42)) (q (w 0x2f543e78453048e 0x1f44260800f0276 0x6a438282ff0dce 0x1f6c248814f017a) (w 0x28fc00687c9062a 0x2058cc47029e 0x1f742d28171060e 0x1f6c24880a5077e)))) (q (q (q (w 0x53e00687c9062a 0x8742c383931455 0x266c08d425182fe 0xefc36184b7086a) (w 0x9443ee82470a2a 0xb5418a87db0922 0x1694183411b8fa2 0x94626083bf0fba)) (q (w 0xd4c3ae83df020d 0x240c1ad82110496 0x4fc612894111a6 0xda409486c301d2) (w 0x46c3d3837b0e66 0x1f6c24882510002 0x3a63e882d5062a 0xd8a08dc17f0561))) (q (q (w 0x46c123816117f2 0x1b9c01e818b001e 0x1f4407480070e0a 0x3e18a87db0922) (w 0xf60bf821d0561 0x120c26a842d0381 0xefc48489a30d86 0x1f744db851506fa)) (q (w 0x16ec5e78789007a 0x2eba01ec2d50fb6 0x1a6c350836f03ea 0x234c48180190082) (w 0x1b0c0a381451282 0xdec39983690252 0x1f043ed803d0f4e 0x1f240078a3f05aa))))) (q (q (q (q (w 0x3418a87db0922 0x3c4114400f8162 0x3a00cc2df10ea 0xf6471800f988e) (w 0xf7421f80911825 0x16dc0068ae7009a 0x8444f64091801e 0x240c25082331716)) (q (w 0x25044ab899b116a 0x2022058c6c30d8e 0x24b434e820f051e 0x2c41fa83b506ee) (w 0x2c619a82d508a6 0x5b4074c2530e31 0x461180b110de 0x220c026887b0122))) (q (q (w 0x2b9c18a85b70ff2 0x24601e800d001e 0x244078c5b71129 0x2a241334091801e) (w 0xc5450087b906d2 0x13c400085b7066a 0x340078ae7062a 0x3c0788091007a)) (q (w 0x24603b8320807b 0xf4006800f15ce 0x19a40fb890481e3 0x4fe1be86cb0d6a) (w 0x3c20a2c5490385 0x14fa01ec03d147e 0x3c627886ff0c02 0x5c404c83471075)))) (q (q (q (w 0x26441d4147819e 0x21242f988c70a3a 0x8f441e8057028e 0x9cc1ad4057908e) (w 0x240c2ed82930be2 0x1b0c4a088d31336 0x214a0a3c2d50eda 0x1cfc3658a610506)) (q (w 0x21cc2298bc50e82 0x51c0b880990002 0xf402b80cf0a92 0x1f420b0c315001e) (w 0x26420a7c00d029e 0x266c52b85df00ce 0x1e12033c5cd0d86 0x15241df806714a2))) (q (q (w 0x2a741ee8045096e 0x11619a82d5062a 0x95c058889f10e9 0x2204402888f004e) (w 0x26e2033c3150002 0x1d5c09f849f0e82 0x1140008067077e 0x53c16a8315066a)) (q (w 0xa344594045801e 0x12dc43987211776 0x19e1be8a9d0232 0x2c620b825300a9) (w 0x1d04469804f026d 0x1d5c09f86c301ee 0x13e1be82d51692 0x198449685a10b19)))))) (q (q (q (q (q (w 0x1c8c392869d01c6 0x3de0ea853a81c7 0x1b2c491875b169a 0x39c3a0873f1336) (w 0xcc419780e3041e 0x5f425c84bf009e 0x405888730a16 0x222c43f889d00ce)) (q (w 0x5840a780451002 0xf418a805705aa 0x76406e4045801e 0xf2c28b40578a8a) (w 0x97411787910b4e 0x114c02b88490be6 0x13c407880011076 0x3c00683150f92))) (q (q (w 0x19e19a803d008a 0x38e0678549028d 0x642b287bf0251 0x3c40008093066a) (w 0xc5403380e309e2 0x66022803d001e 0x114c13b81250071 0x15c0008873113a)) (q (w 0x1f6c16a84f101e2 0xc540228019108e 0x6601e800f001a 0xe603880771079) (w 0x11607f82130639 0x19e3828b250235 0x20241478285075d 0x1b2c379809910d2)))) (q (q (q (w 0x26443482330e82 0x33c2a4806700ee 0x6401c80bd001e 0xf618a800d007a) (w 0x21a2033c099048d 0x1d0445385db028a 0x1dc44085f3027e 0xb5405e833500ce)) (q (w 0x640078039007a 0x1dc43f400f801a 0x64006800f0fb6 0x189c54d874a801f) (w 0x3c51f80188073 0x34623802c801f 0x2ac0f34019801e 0xf62448299024e))) (q (q (w 0xf14102858903a1 0x2243b3847305d6 0x12242db804d0386 0x19e006802d007a) (w 0x3c00c8489019e 0x19c6234019862a 0x34007802d062a 0x814175827480cf)) (q (w 0xf342bc84710062 0x311c244803f0266 0x2f1a01fc00d005a 0x1e3422e803101aa) (w 0x123c31485f10ae2 0x6b2049c4c10912 0x2ae0838af107ae 0x147438988b50125))))) (q (q (q (q (w 0x20f4424883b0272 0xb4623803d0002 0xbaa049c03f001a 0xc43c6820508d2) (w 0x2e2c31385710be2 0xf400084c1066a 0x179c18a800d005a 0xc5a018c00f0912)) (q (w 0x1b2c35a83b5051e 0x179c16880310eaa 0x340168c470912 0x2aa018c335001e) (w 0x122401880ab91b2 0x340168315188e 0xa4c18b4031801e 0xb444a088d306b6))) (q (q (w 0xdf428a85e70d86 0x24c01888810156 0xb46238489066a 0xc540078067001a) (w 0x11a407240318032 0x17c45788a570f1a 0xeca049c37d1346 0x1b0c387875b01ee)) (q (w 0xd74126815481ab 0x2504469804506b6 0x35425f8bba808b 0xcc419780450e1e) (w 0x11ec2f382d10126 0x21fc44e837d0156 0x142c42388011116 0x19c01f803110e6)))) (q (q (q (w 0x311c01e80010912 0x3c006802d0032 0x87c0284019862a 0x340168c470032) (w 0x1d3c5344019801e 0xc624485e70112 0x1440f80d9034d 0xfe24481a9005e)) (q (w 0xbc01f8af10fe9 0x1dc05585e7019a 0xb462381a90912 0x3c0338019001a) (w 0x640d48545062a 0x662738a9c801f 0x312017c0b70001 0x1104486403f882e))) (q (q (w 0xfc300868a80cf 0x29340c281db03a6 0x1942049c315001e 0x33600780ab949e) (w 0x36647e8a0f176d 0x3c071ca4f00cd 0x307c05c879081cf 0x28409040b98002)) (q (w 0x1cec361886b0fe2 0x1abc4a0837902a6 0xb545c382790d52 0x36417980e70172) (w 0x33400080fd037a 0x74c31c861f062a 0x75a06cc1db001e 0x43c481a10986)))))))) (q (q (q (q (q (q (w 0x1f3c52780ab00ce 0x24c06c87c91456 0x3c0c281db03a6 0x18040bb4093862a) (w 0x74c526800f007e 0xc54007818503b6 0x3142298062807f 0x2e2031c8fd176e)) (q (w 0x39c25b875905ee 0x407e806302ee 0x3c0e98315019a 0x1e22031c32d03b6) (w 0xfc0318a2b01c6 0x76c049832d0666 0xc54007818503a6 0xf3c06880d2807f))) (q (q (w 0xf8c0db4063801e 0x2bc4c981f316d6 0x104c07589dd022a 0x3c0c280630b56) (w 0xa52031c549062a 0x1a2a049c315030a 0x16ac4ee40af879e 0x31600780af815e)) (q (w 0x17ec083860f1451 0x3360b9890f079e 0xf740db40d1801e 0x2daa06cc00f01a7) (w 0x31606280d901a2 0xdd403c826b0c91 0xc32068c27906da 0x441d84530392)))) (q (q (q (w 0x7243da40d98c22 0xcb40bb84b705ee 0x36416a82b701a2 0x31400080fd0c22) (w 0x3c0c2803f0126 0x2d6402940d9862a 0xb544e680d080a7 0x734383874100a6)) (q (w 0x101c00080fd0a92 0x3140b985ad0b32 0xc540c28093007e 0xf9424285d881a3) (w 0x1d0c4a8873d173a 0x14c34784530e02 0x18e43f3883f1076 0x27c31b405384c2))) (q (q (w 0x114c084409f8882 0x14c487809f0eb2 0x3441968331065e 0x16b40b98599080e) (w 0x407e85490c3e 0x61401f8093018a 0x29b2029c315001e 0xd4404f82d9081e)) (q (w 0x3c41d80b908a6 0x48205cc3150002 0x1fc41bc83770e76 0x8c13c86af10d6) (w 0x187c05c82d5170e 0x31400080fd0c72 0x6dc1e88225062a 0xb543d44023801e))))) (q (q (q (q (w 0x17c425b80b9045a 0x8c19686330c6e 0x2dac2bf81b707a2 0x31400080d900a6) (w 0x152418a800f030a 0x2daa011c093007e 0x14e05780d3019a 0xe4c03385ab0c91)) (q (w 0x8fc47940af8c22 0x2b742cc40b9836e 0x16b40b983950202 0x1e2405780b916d6) (w 0x1be4530862d0b8e 0x114c3a0873f0cd2 0xb5402980010466 0x24c01187c90f9e))) (q (q (w 0xc540078185007e 0x76c07388788047 0x4743cc800f03a6 0xfe41e82d50552) (w 0x4743cc8019001d 0xbc41e82d50552 0x24c434803f0a92 0x8c41e87d105aa)) (q (w 0x3c5988315030a 0x16dc02680e88033 0x64011cc4702da 0x159c11b82b4805f) (w 0x75a01fc57f0ad2 0x1e7c60e82670666 0x210c442886f00ce 0x6e42d5803f0b6e)))) (q (q (q (w 0x60c18a8001001e 0x3c00c8c470156 0x6940d84053805e 0x311c2db804d1522) (w 0x243c53981808127 0x2dac47984410b56 0x125c3cf87b9015e 0x1cfc37c8a610b8e)) (q (w 0x210c4378453178a 0x24c00085490b6e 0xbc029800f188e 0x1ee2055c3150032) (w 0x1cfc530849716b2 0x210c4378453178a 0x24c00080ab0b6e 0xc5401780530a92))) (q (q (w 0x311c1908019188e 0x660078b310032 0x28aa017c0770309 0xbfc37380af0376) (w 0x14e62381d303b6 0x3c0298315005d 0x2d640ab40538032 0x2bc00386ff013e)) (q (w 0x16b40b982868127 0x1cfc37c80b916d6 0x5d40498c370466 0x1c1417f86e7015e) (w 0x2f40078c4700e2 0x7240df40ab8032 0x2aa057c61100ce 0x6418a8053005e)))))) (q (q (w 0x14e52780ae805f 0x76a01fca4f007d 0x14c01f88790b6e 0xbc43d8019001e) (w 0xbfc04986e6807f 0xfc00c800f0046 0x311c13287d08047 0x8c43484530b6e)) (w 0x21ec16a803f0a92 0x6405e802f107a 0xcc00f1662 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(1,1728663),(3,1761313),(5,139104932995288),(6,16644522015),(7,16644522039),(8,136904768463029),(9,71281879755114352782148243267682295833),(10,164713282907300581937537245383196120678425),(12,1139533863510237239),(13,14564114486),(14,1139543211574247607),(15,130868802688602808906743815),(16,14362820694),(18,123155503128600),(19,9298276029016866521177),(21,9150666024529219026975),(22,10604134430),(24,4381527893067262331152863291654258),(25,16711590002),(26,309521584070576447957808676896),(28,299616552598996368924254855224),(29,8855450552165678194712),(30,7932937721292027478063),(32,1823976541990764550),(33,9298280521615337717847),(34,4605240011565075224372085322213559627661246498),(35,247751485985268178059559598522919584784410),(36,1794182),(37,1282411277149606083964986678882056131079036946),(38,131952066846832),(39,20771520136575113919704599983552741408),(40,15101280370),(42,14698496134),(43,76473708761177071163433007),(44,1794190),(45,508960090381287441),(46,5111707018196975146580953457221654),(47,13758505099),(48,4422025862299828705672540457263126),(49,626466274499307829774475223095),(50,132506319429812),(51,1139547608614084761),(52,132504708554922),(53,36573585103536239560409119),(54,12214255649),(55,3457004807909685036328169793717562286308327455),(56,1008908581716049953),(58,37783396492986989851140125),(59,10671104033),(66,1080987615492989040),(67,794795288396265130347641397279),(68,945858188544196722),(69,1013396788114292769),(71,623997044324253000314686652448),(72,1080987066541924385),(75,56523960509000859153277068),(76,219),(77,136905372663922),(79,1139547608614109337),(80,1441214006856851488),(82,102262702350425),(83,76473708761177072975929459),(84,1794187),(86,10604445729),(88,1794207),(89,626472622171386931535997198383),(91,284755831075917288663247339551),(92,846826248739159729581968777262),(93,16991339343528701389402382748687691806857880657937),(94,704545),(95,118207701319704),(96,972877585674600471),(97,23021427558807365336996423350066095826731960369183),(99,14228750535),(100,1805998431794724936),(101,1085470326144606353),(103,1139543212044009519),(106,37635061093974723831705187140577371888966516883488),(107,98967590592647),(109,5801385706677262038103894505283607),(110,9335169526505436766255),(111,247724369865023502),(112,842272646859301011),(114,9298275986130812846194),(120,15101288563),(121,70125962498741015371522135),(122,1017896538175750258),(124,16712081633),(125,1080983764987543599),(128,71334888480496226650529822),(129,981884781976092726),(130,14698364975),(131,14228750536),(133,119311441690777),(134,16711606407),(135,67797768039999964398932169738355474454),(136,156546505979496182316982617608320452837393),(137,1761295),(139,1135044011470053491),(140,1794263),(143,119852807495711),(145,1121530462801936498),(146,4612095891077415190557),(147,14429634674),(149,13288915058),(150,15100985398),(151,5111761497231291000490481943011378),(152,1080987066475348001),(154,792727004046802990),(157,9731956782),(158,7140032174808780615930571496308768),(160,309521584070576447407985541152),(161,3624255521),(164,1837523629186318408),(165,5111707007921105828488041250349106),(172,9187460435143231373402),(173,131953946181686),(174,14315123814493904920648),(177,1751918947952836614),(178,1769933346462318598),(180,14942272545964605792262),(181,8855153307995283177584),(183,1121520566324584562),(184,139104395911283),(185,11611234350),(188,16712081644),(189,1794063),(190,284755528881373903497283780640),(191,16980517037),(193,16980394157),(194,102266796490799),(195,97318390079534),(196,124258572673070),(198,623987673119892043589476409366),(199,108862993653874),(201,13557178414),(203,4560672553392917500983468556426638774195453983),(207,136900539990062),(208,963870386419859479),(209,13758505006),(213,1121528813534773295),(214,1017922379651792943),(215,3579078226246335963158),(218,1017931725500629039),(219,136902486597678),(220,1062973769357033519),(226,1042420474522404676952757035030),(227,14942074387581001416719),(233,136904365645870),(237,139103388934190),(238,15167741998),(239,326708294968794929305745526589334684622880),(241,5111761497232397998807281349951518),(242,72543592520276280015585311),(244,203417369329699),(245,309521584070576447408052830240),(246,1017926228210958383),(247,74962256072979097403523103),(248,98416089710726),(252,1044959370579157039),(253,14905419600110310195234),(254,309519770017737215563647959072),(255,95117554827398),(256,99515601338502),(257,127243907144467899847467030),(259,15167709230),(261,136905372082222),(262,8264852994036614610977),(263,2900067),(266,118209714733103),(267,136905371828271),(269,8264938577274283081761),(271,120409006424111),(272,76473708761173219919740975),(273,41875103893066900871162440650368221206),(275,13557096494),(277,8782565638935489725668479102959648),(279,8892393559568301883424),(281,13651612981694099316791),(282,100062068416537),(284,50474866843942231130456086),(288,136904298930380),(289,18136064221712409725976591),(290,123705662603297),(292,1085468126852882577),(295,86871082541087),(300,616566985609856383613188612248),(301,41875225666782609493293474889108742176),(303,247615514018890124983089225755),(305,8782592878151301567115832942919702),(306,284755831075894770665110487071),(308,309512516093740512981907931167),(309,15906660494),(310,68310581264212146682216508),(311,8855419042361449373723),(312,123154966364193),(315,37783175005939721771941913),(316,26296350438138848754270239),(317,309511306134885213076501815325),(318,72842392862798617900441632),(321,96723400738696840285716512),(325,124258908258418),(330,1794094),(332,14429511794),(334,1135039057291722886),(337,916141522391061676920597569591),(338,1135030262003892257),(340,8265123232001669980187),(345,856729466342246424166632407071),(353,138554572242991),(358,1080984316354281584),(359,284753715308100461477128036381),(364,26297162157928485549760526),(365,15100747921),(369,102816485367922),(372,1017931725836279922),(373,837769598330101906),(375,837768498751094899),(378,16712081613),(379,284753715345052498620269723679),(380,2656650920880624451590),(383,123155906756641),(386,9150548930945954291766),(387,72846488039973085749116960),(389,846816881335075775312286113862),(392,123709554892945),(396,9298136412479541968920),(399,136905574195416),(400,131956428505135),(402,8855446079355061403737),(403,284753715345052498618726211598),(411,344406467820005728865651892991648330301472),(420,9298167939323516395550),(421,626468989859332841854088765454),(440,1414199006430904362),(460,203963433877536),(479,37783396492985339040170016),(489,179225227747334),(498,12618090910408166268950),(511,124258371403944),(513,37783101264017565484982304),(516,181425459003467),(544,136903761952921),(561,132504775688363),(565,27808651527870649867649038),(572,98968060395688),(579,284753715345052498618726211606),(580,1859698),(581,842271545871089778),(585,129757540417736),(596,136905641074802),(597,98967590625448),(619,8043600154838469697559),(620,136905372393625),(625,16711958729),(632,1843415),(636,1116992773749678110),(638,819754099772031030),(645,9298276029017134923869),(651,123709554942105),(667,12987070831177367224400),(679,1666451723256750181),(684,616562451916671906465533198450),(686,139103389253832),(697,6752071330962855952415),(698,14564294770),(705,3342435),(707,16980517052),(719,1679502),(727,139104932511858),(728,284753715308100463677694885914),(729,10670751777),(730,1135039063399170220),(732,1121528810447405224),(753,10604478497),(754,15570878578),(755,124259109585010),(757,136903627710578),(770,986399381619105906),(773,9150598470542459920441),(780,1121520565586559090),(800,26296202859678810354483231),(808,16711868620),(812,14315123789751604543522),(817,3449143),(818,12618482721376321060879),(819,3514655),(820,3547451),(823,3318025),(834,3383583),(837,139104932790453),(838,3547423),(840,29319808829438023770046493),(842,26307592238),(846,3187043),(847,36574286205931623916429337),(851,16712081623),(856,16926990828139693249576974),(858,3547447),(869,3547457),(871,270241818246037521),(872,3219811),(873,57128644878783260614418486),(874,990463861641951598581708914770),(883,123155906789409),(889,1117015865104793657),(892,3514711),(894,27808651527870649867649046),(895,120410886217843),(897,1139534962686836850),(898,123155906691105),(900,225331384312115152915699851293),(901,75262495293066586417733690),(908,1080944184179867760),(912,37782510941183409924735008),(916,981904030141407378),(920,11806163930994289352719),(923,1139534963089514610),(924,1121520564311597170),(925,3416435),(926,3449203),(932,136905372278929),(940,981868287690743863),(943,16980222140),(947,8338910223695174844530),(950,11807055750379109539872),(956,8043618185727237677083),(985,9150296712869919252510),(1007,132506319282349),(1008,1794202),(1012,837749804301860922),(1013,1851531),(1014,4612122917622981713951),(1023,15089999657227509891106),(1025,1499182),(1028,284755831075917288663650066470),(1033,27808651550416138681237526),(1035,131953609588783),(1058,9150593986729276547159),(1070,8855148803294063091727),(1084,1008905284121591904),(1090,1080962878159519856),(1094,1116991675178483832),(1105,1932094823784398922),(1121,104576326557677776622018591),(1122,26599578134303431016497166),(1123,36574286124867380446691360),(1127,5050894460773731803735194545209366),(1129,3383611),(1132,16175087821),(1137,131953878057007),(1145,136903694557337),(1146,3689727158897085054986),(1149,10551974509357457203214),(1156,4612208495361817772064),(1158,1139547609419391129),(1159,16980222122),(1163,2213825479221526577166),(1169,3514721),(1172,29319845686869884500394006),(1175,3383643),(1177,2842939),(1179,4612208486017445126173),(1182,14698520730),(1187,2629943),(1188,1445686270402805782),(1192,3449175),(1194,9335137963375833579550),(1195,3383639),(1199,9150593984536427307062),(1206,3416411),(1208,247724370334834713),(1213,4612095878432226017311),(1225,16980197549),(1230,3039553),(1243,9298275992726473170974),(1246,136349642858551),(1258,16980541681),(1260,96723215973965194959642656),(1262,16980476085),(1264,66195662330929307807113371),(1265,16175169737),(1267,9298140884736309698590),(1272,1646734),(1280,15100797085),(1286,16980475965),(1292,136905573990569),(1294,8855419025868774957083),(1304,15100780689),(1306,136904768684089),(1311,1843233),(1316,35063091961364546388115530),(1321,16711950551),(1330,10551929453568162258958),(1338,15168364710),(1341,614471),(1343,8892393559566422835232),(1344,10551929453568162258970),(1351,136905372663992),(1352,1761422),(1354,136904365760681),(1357,15237528569424879747159),(1358,1769687),(1359,8043744286519219970071),(1362,29319661111355401872654367),(1365,1666466567536140370),(1377,15167774855),(1379,1163339),(1380,12765709898993713274909),(1382,1135039062660710570),(1395,131951998918686),(1404,15168282794),(1422,15168250022),(1426,16174620817),(1432,16980582641),(1441,1679558),(1444,1441220604195176480),(1446,1441220604195110944),(1448,16980074669),(1449,27506087995559712257204238),(1452,16979959965),(1454,136903694672041),(1455,1531950),(1459,9335174030106943537182),(1460,139104597450940),(1461,124806650757288),(1465,9187563984943204229152),(1470,75263934283211826116313222),(1472,1761485),(1476,1121521114201645228),(1487,11437373169657520111647),(1490,7896044219949998620695),(1501,12987070831177367224352),(1509,1187975),(1511,15100780697),(1514,1794195),(1521,136905574195384),(1522,1121530462734844057),(1542,9298140900131283918875),(1551,7896044216647773003834),(1556,1187979),(1559,309521584070576447957808668704),(1561,123155504037921),(1563,1008926173902356513),(1568,8892312527214696603738),(1570,15200680130468276559932),(1571,1302574),(1578,11807033199947459985440),(1581,1117015863494377505),(1588,16712081581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2563851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x12aa011c2410a7d 0x2be40dc89dd03a6 0x60c017c0230b56 0x27742d58240807f) (w 0x278403140538d16 0x8c37f893d0ebe 0x3c00c8053007e 0x264c209802280c7)) (q (w 0x18e007801900c6 0x62049c05316d5 0x62011c00f0046 0x14fa055c00f14a6) (w 0x6140db83d10616 0x4151873f0df2 0x8c2d586470be2 0x6401f854900c6))) (q (q (w 0xe5c500800f062a 0x24c01182050ebe 0x2ac00c800f007e 0x8c20789928033) (w 0x1ffc1d940198032 0x12e422185c50292 0x2840be853b097e 0x1dc03840238a3a)) (q (w 0x24bc365870f0046 0x147422985030e0e 0x210c41e88491076 0xfe00c87e7107e) (w 0x1f7443a8c0d0b61 0x1f3c3e0802280c7 0xae403740238fae 0x1f42037ca8104de)))) (q (q (q (w 0x2d34198806f0046 0x1cf4361854f1692 0x234c33389230cc6 0xdf41ad86bd0d76) (w 0xfc16a801900c6 0xbcc62383150002 0x2b340e9824b0956 0x8e04c8019001e)) (q (w 0x18e3ee80b710e9 0x43c22a84030095 0x1c6c3a081970bbe 0x98c19783310df6) (w 0x1f3c3f88a9f04f2 0xc54000886f10d6 0xe62025c37d05aa 0x147411987d70806))) (q (q (w 0xc54000804b04d2 0x1be1be854905aa 0x1bc3e8826910d1 0xb5418a800100c6) (w 0x8c623806f8a92 0x4203803f0032 0xd6a049c099062a 0xd241be85031266)) (q (w 0x114c16a85b102a6 0x1cfc1a488a28143 0x16542a4823304ca 0xa9422980a10496) (w 0x24c62382d5186e 0x26400c8407007e 0x2992049c3150002 0x1c3c34689570cca))))) (q (q (q (q (w 0x23d4221853b0e36 0x28607e86fd02a2 0x284055cc470f91 0x1f9c0be84bf0972) (w 0x20f428e8843107e 0x20ec22980191092 0xc5400786510002 0x1c66238070815f)) (q (w 0x1944000803f015e 0xdc2057c315001e 0x30dc11987410cd2 0xb54623806300de) (w 0x16642a4824b015e 0x194400080930b26 0x16d404c800f062a 0x114c02e40938032))) (q (q (w 0x1763ee887501fa 0x5a2057c14b1101 0x36c494819900fa 0xe1462381fb0f92) (w 0xcc4365868d0766 0x16c15f871b065e 0x1dd428e813d0896 0x210c41e88491076)) (q (w 0x3c18a87e7107e 0x10240cb86ea80b7 0x21ac43a87cf0fe2 0x78c3e8407d90de) (w 0xf4422982d8816f 0xbcc5a1807900fa 0x74c01183ff087a 0xc545c0800100de)))) (q (q (q (w 0x16c207841f001e 0x26404981a3016e 0x65c2c140238032 0x21d443487f10096) (w 0xc54000886f10d6 0x9c462380228097 0x1f5a011c0930346 0x16dc44b886f12f6)) (q (w 0x64049c8e300fb 0xcc402280d4816f 0x12e402784bf065e 0x14741be82d502fa) (w 0x2a4404a816a808b 0x225c43780450002 0x16dc3fc8883009a 0xc5419080b711c6))) (q (q (w 0x16dc098404f8032 0x13e0278091012b 0x1c2a011c0990046 0x96c2208a8f11e6) (w 0x1a9c17a80990032 0x2dca048c00f0046 0x83c03180c30692 0x26400c86950da2)) (q (w 0x1a9c00082f50b76 0xb5418a8023001e 0x82c1388c470122 0x2dca05bc00f0046) (w 0xd3c2dc40c38a3a 0x3162208a8f11e6 0x1e643cd878b0089 0x31405782770f2e)))))) (q (q (q (q (q (w 0xbd4048800105aa 0x26400c83150d4e 0x11605b800f0046 0x2340fc826b02f1) (w 0x31417f8c330ba6 0x2dc022857705ea 0x8e00783150046 0x3c022cb810ca1)) (q (w 0x12e420380a0811b 0x114c0be803f097e 0x311c32887c90002 0x20ec02d851d0346) (w 0x20fc421883d1092 0x6400783150fce 0x12fc0ae403f852a 0xbdc07e869d0dfa))) (q (q (w 0x1f74229820f02a6 0xb54447887500c6 0x9e4197804a80c7 0xc5400082d504d2) (w 0x114c136404b86fa 0xdf402587cf0692 0x4011817300c6 0x23401f806f062a)) (q (w 0x1f42031c019052a 0x6403188810096 0x311c046803f052a 0xfc082804e807f) (w 0xfe011800f18d2 0x2a41138bd503fd 0x1dc573404b882e 0x3c08b804b0376)))) (q (q (q (w 0xc8400c8023007e 0x6400781170096 0x28d4404404b8046 0x84413685490ac2) (w 0x4ec1be8441026a 0x86c1a484530346 0x2f461b8705054a 0x72c01281bb02e6)) (q (w 0x8e409a402580ee 0x1f4409d80fd0552 0x5cc05e87050436 0x22041be8c4700e2) (w 0x3c03882d5004a 0x12c01f80230032 0x94634804e804b 0x8e0258023001e))) (q (q (w 0x1540ce8185044d 0x105c12085130a86 0x1eba012ca530dfe 0x2f945e785f1126e) (w 0x3c19683330f22 0x129c0a682f8807f 0x1b0c3428957032a 0x37c1da801700f6)) (q (w 0xafc0888971098e 0x28c45e787750f22 0x1f9c07e803f031a 0x114c00c8849107e) (w 0x294c00080251076 0x2ac18a800f0046 0x64c3c240179086 0x1f7402e80bb080e))))) (q (q (q (q (w 0x2014447889710ea 0x294c00080190c3e 0xc540078023004a 0x2f3c3da403f802e) (w 0x12e134827b0f2e 0x114c5e781250f4d 0x9dc02587cf0f12 0x945298001007e)) (q (w 0xb5418a800f0046 0x238c00bcc47002e 0x9400c807c807f 0x5c18a800f0046) (w 0x16dc097404b807e 0xfc16a804b1402 0x294c0008019002e 0xc540078023004a))) (q (q (w 0x3c07c8023147e 0x5bc08340178046 0x77402d87e90346 0xc542d78099040e) (w 0x5c244800f09c6 0x41a00cc8430b6e 0x49c0b785590312 0x81c0ee829d01ea)) (q (w 0x12242718099033e 0x8c0f282c28047 0x3c2d780990032 0x6600b802d062a) (w 0x49401881cf0f71 0xc239872905a2 0x77c0448767089a 0x16dc44b886f009a)))) (q (q (q (w 0x8c01e832111c6 0x3c24485af0132 0xe00c8017062a 0x5c001809900a1) (w 0x5bc0f681068007 0x16d40dc40098012 0xbac23982090792 0x8c00480890ece)) (q (w 0x12242d7809909c6 0x3c18a8017000e 0x15d404d40038006 0x1224001803300ca) (w 0x26da001c00f002e 0x200c3e34007801a 0x3e623800d0006 0x76c0c385610269))) (q (q (w 0x286434584fd02e6 0x27c4083860f0c62 0x1a2c27e40178346 0x13f200cc1d303b6) (w 0x3044a88b590172 0x208446180610e02 0x441384530f8e 0x2b1c001801b153a)) (q (w 0x20a43bc8017008e 0x20843e38295104e 0x5e001800f0036 0x1cec06485490da9) (w 0x12fc25c84230032 0xc9c2358b530d0e 0x1a2c00b807911f6 0x20a4415861f0c72))))))) (q (q (q (q (q (q (w 0x209c00084530ef2 0x1f1c14a801b153a 0x5e001800f1042 0x147420180871699) (w 0x209c00b883506fa 0x20bc41487c7052a 0x311c40180031042 0x5c2d78022802f)) (q (w 0xc0a18803001e 0x3e4018003025a 0x5e0068c470f8d 0x5c00d800b011d) (w 0x200c0018821001e 0x30ba007c0030286 0x5c408c87dd13ce 0xcdc4ea4017805a))) (q (q (w 0x5f434881010f4e 0x742a4822108a6 0x5c01080cf0b4a 0x16dc3eb87d1014a) (w 0x3c3e087c7005a 0x343ed87c90006 0xc05387c6802f 0x1e9a00cc00d005a)) (q (w 0x9f403a87b3179e 0x1f3c22980190fba 0x1f5c27880f10042 0x1f6c3e4802d0b6e) (w 0x279a00cc00d001e 0x1f741be80350132 0x643e88017014a 0x343e487db005a)))) (q (q (q (w 0x662db800e802f 0x311200ec0b30dcd 0x279c003837d1536 0x2943e7801d0fba) (w 0x1c143e882490132 0xc3e3800f05fe 0x5c05e87c90fb6 0x3400c87d7005a)) (q (w 0x1e00b81a90a8a 0x360018019105d 0x1a00bc8e3001d 0x8e006801d874a) (w 0x2762012c0b1000d 0x2c941ba85d9133a 0x2cc2c385490be2 0x20d43d680cf13aa))) (q (q (w 0x7f40be84530a3e 0x2a740108025104e 0x2943f1800f0036 0x1c6a012c0031066) (w 0x2eec157828d0456 0x209c41a837d0e42 0x94244821f019e 0x2944158821001e)) (q (w 0xc41480031066 0xefa00ec01d0046 0x145c3058835060a 0x16dc417854700ae) (w 0x2084003800f0036 0x8e001801d09e2 0xc011821f0205 0xe9400e8531001e))))) (q (q (q (q (w 0xe94419401d800e 0x16cc0038003003a 0x3a003c003000e 0xd3404f401d830a) (w 0x1e7c07784868047 0x90c1a54025864a 0x243c2d5824b141a 0x21bc13780250046)) (q (w 0x8400b80190fae 0x4340078049008a 0xb32011c007003a 0x43400780a90b6e) (w 0x21ba012c007003a 0x6443d88970fda 0x5c0128023001e 0x1d9a00bc00f15ce))) (q (q (w 0x103c20d865103e2 0x138c39c800907fe 0x5c244821f152a 0x1c00e810d001e) (w 0x2d745be832a8013 0xbc5c488850432 0x1c64177841b1326 0x4340298019010a)) (q (w 0x5e0048007003a 0x1c00e810d0091 0x3c00b80928033 0x2400c80510032) (w 0x3c0dd83208013 0x28fc0078ae70012 0x2cc408b40098012 0x88a00bc0070012)))) (q (q (q (w 0x8441e8ba5183e 0x8e2dd80428033 0x9600386a70042 0x245c12c807913e1) (w 0x31a41568c4102b2 0x3bc367877b0ba6 0x942b9837d0f2e 0x15dc26c82f50032)) (q (w 0x3c59886a70042 0x5c003801d0012 0x24003800f042e 0x2dcc08b8348802f) (w 0x1f240168b310fba 0x5e0048007002e 0x2400b80f9000d 0x1cc0088190802f))) (q (q (w 0x2f8c06285b90626 0xd343a4857718d2 0x7417f86e70e0a 0x5c0d480070012) (w 0x32004c017147e 0x2a006c009074a 0x4600180070036 0x85c0618117104d)) (q (w 0x1c0078011106a 0xc41480031042 0xe94004400f801a 0x3e4006400f801e) (w 0x242d98007001e 0x1e1ab80038006 0xa004c2e10005 0xe2c001400d85c6)))))) (q (q (q (q (q (w 0x461c48002801f 0xa00bc2550005 0x59c00140198916 0x860af8002803b) (w 0xa012c3730005 0xe74001402f8722 0xce5af80028063 0xa01ac3a10005)) (q (w 0x1814001403d86d6 0x10e5a88002807f 0xa023c6d30005 0x1cdc001404981c2) (w 0x13606580028097 0xa027c7df0005 0x56c001405385d2 0xe04b800280ab))) (q (q (w 0xc6a003c0070029 0x3b419980df051e 0x29d401481b4802b 0xb6c3d940299522) (w 0xc1c3e880dd14fe 0x169401981710f9a 0x5fc5b3895509f2 0x161a02bc03315ce)) (q (w 0x10c442402f805e 0x1104033804391e6 0x2434021405b8dfe 0x16c43783e5096e) (w 0x25442db80150f3e 0xcc53286890cc6 0x21ea021c00101fa 0x27c16d832d154a)))) (q (q (q (w 0xa5c14889710f3e 0x1e42db885d0b3e 0x1140008b310086 0xaa021c0570066) (w 0x10c02b803302e2 0x17616d80dc80b7 0x10c015c02b0065 0x29ec384406180ae)) (q (w 0xa0c22987bd05b2 0x1a14361876d10e6 0x251c62a406394ca 0x26f414b82910636) (w 0x3c30a8b6880cb 0x2c944f1888d020e 0x3e2d287830b3e 0x3c19a89490ed9))) (q (q (w 0x18c03c807f052e 0x3f4030817f0132 0x15c021805b0002 0x2c40b400f8066) (w 0x2e007801b0066 0x257a021c5b70065 0x2a7400088c50a7e 0x5f4023864c80af)) (q (w 0x43f1882912be 0x15c060805d008f 0x169404c882708a6 0x1f1c0198043105e) (w 0x6c54e80010016 0x14fc0234057801e 0x209c021882f0b4a 0x2a7402b807900b2))))) (q (q (q (q (w 0x2e007801b0016 0x14ea007c2c30065 0x12e437e850304be 0x2f3c43d40438a3a) (w 0xb643dc83e90086 0x21bc22983e51592 0x1c3c00a879f0132 0x1a144b6866312a2)) (q (w 0x3f453286870d12 0x220c0f780450002 0x5600780330b6e 0xe14253895701a9) (w 0x12fc25c865907a6 0x2a940be8331065e 0x59443d86dd0a3a 0x28740a68a3102c6))) (q (q (w 0x220c01980830102 0x21bc22980fd0ff2 0x1474188887a808b 0x21bc22980450dfa) (w 0x110400080fd0132 0x7bc2cf879f1522 0xa5c148885d12e2 0x1e400780330b6e)) (q (w 0x1a007c00b002a 0x227419980ed035e 0x223c18c88751102 0x1e8a003c4b7100a) (w 0x3b426b80bf03d6 0x2d0c08589bd0d62 0x2a7435384b7000e 0xcc08c84f107ba)))) (q (q (q (w 0xc7a003c00b001e 0xf9425b81ab1556 0x110431b401588a6 0x54358832d0eb2) (w 0xcc2bb82f5022e 0x2544343873b01fa 0x227200aca650d12 0x1ac2013c0270406)) (q (w 0xb641f480430de6 0x25b4013884508a6 0x1cec2a786850e1e 0x1a2407e81c50d0e) (w 0x1ac2013c00114ca 0xaca021c89d066a 0x26f44398bcf08a6 0x9c02186b1066a))) (q (q (w 0x1a1c4b680150132 0x1c00080fd14ca 0x1e005800f0066 0x563cb8c690189) (w 0x14743a480f302f9 0x9e3cc87690f16 0x11040278549119d 0x542298027018a)) (q (w 0xbd408b802312e2 0x407e80f90aee 0x21a40358872802b 0x101c1e888128047) (w 0x9e03c843d087e 0x9c28583350c81 0x8e07e802308a6 0x2f3c3bd82cf0ed5)))))))) (q (q (q (q (q (w 0x1514203806503c2 0x540bd8023087a 0xa44089800101fa 0x1c03c807f052e) (w 0x1e005800f0066 0x1c007cae70065 0x1f6c27c88c6802b 0x1f441a484b7136e)) (q (w 0x2c2788a9d0d4e 0x8e04c8015000e 0x5c524840700d1 0x5e06285490be2) (w 0xbd40d5831f0f12 0x5f43ed84b7046a 0xcc3e883490282 0x5400587dd0f82))) (q (q (w 0x1f3c01187cd08a6 0x2422013c0070132 0x13e4117859d070e 0x1e245e787a70fb6) (w 0x3e44db87db0d3e 0x1f3c01187cd004e 0x2c3ee80150132 0x5602a8007800e)) (q (w 0x6ac18f80170f1d 0x5f4419823505ea 0x209c28e814108a6 0x1f8c01988290132) (w 0x6c54e8001106a 0x1c00a801b0a7e 0x1f82003c0310016 0x254019400b803a)))) (q (q (q (w 0xea00bc007002b 0x1c01985b70366 0x1241004017802e 0x31a406285b900be) (w 0x1b9a00dcbcb0e92 0x14da005c0070016 0x1bcc01b84c107e6 0x84c00f8b9f0462)) (q (w 0x83c391866f0082 0x1cec38781e90bb2 0x1bec37a89570d6a 0x17cc07e8453094e) (w 0x940518462803b 0x21e400880030012 0x10fc010804d164a 0xe0d481bb0872))) (q (q (w 0x71c0cd81510039 0x7a42ec820f0e46 0x1bec37a868d0e76 0x17cc00183d1094e) (w 0x83405a802f054a 0xcc03680fd1852 0x316c5e581b3013a 0x93c37382ff0036)) (q (w 0x2c08f84530352 0xc400380bd002e 0xe00381a90a8a 0xd2401c4009801e) (w 0x2c3e7802f136e 0x6c3ed84c109f2 0x2438286e705fe 0x1f4400380bd0352))))) (q (q (q (q (w 0x22a001c0310006 0x1c0018245179e 0x35c0d64003806a 0x60c2ae83d7163a) (w 0xcc24487030bce 0x63a003c0030062 0x60c00c847907c2 0x1224003804b0fd6)) (q (w 0x85401940078006 0x1cc2004c0030062 0xccc00986b10d92 0x220c3fc832510de) (w 0x205c2db80fb0f3e 0x684019802d00a2 0xc01880090132 0xc10b80328017))) (q (q (w 0x2b0c072400b8016 0x122420b8059007e 0x31a007c0a90006 0xcc00c81ad0bce) (w 0x11e2008c0030062 0x1794095800d0476 0x4400283e10ece 0x1fac02788d9000b)) (q (w 0x7bc0048489001e 0x2c00380330b6e 0xc01680030062 0x1862003c035015a) (w 0x23cc083829d082a 0x139c2f5829900a6 0x260018489000e 0xa2c22682d900a9)))) (q (q (w 0x10e401e807907a2 0x41c2188af9087a 0x2400084e30926 0x12242d781230952) (w 0xb40158003005a 0x12000c0310006 0x13c01488d90fd6 0x26400180330912)) (q (w 0x54000c0310002 0x23645e58010800b 0xc24480051852 0x178c5e780010e0a) (w 0x1a80070002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h103 h104 h110 h115 h117
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563851 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4013,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z903 82),(R u98 Z1840 98),Z2991⟩,⟨⟨Z314,Z4140,Z314,Z314⟩,(R u82 Z1119 82),(R u34 Z2125 34),Z3452⟩,⟨Z539,(R u18 Z1306 18),Z2276,Z3737⟩,⟨Z703,(R u32 Z1513 32),(R u115 Z2683 115),Z3915⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4034,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 Z963 115),(R u34 Z1906 34),Z3087⟩,⟨Z380,(R u95 Z1163 95),(R (R Z2191 u47 47) u59 59),Z3524⟩,⟨Z565,(R u95 Z1372 95),Z2335,Z3769⟩,⟨Z761,(R u127 (R u95 Z1595 95) 127),Z2773,Z3937⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4058,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1009 82),(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u1 Z423 1),Z1211,Z2229,Z3613⟩,⟨Z621,(R u32 Z1413 32),(R (R (R Z2483 u104 104) u110 110) u111 111),Z3841⟩,⟨Z790,(R u34 (R Z1729 u2 2) 34),(R u55 Z2865 55),Z3961⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4120,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,Z2093,Z3328⟩,⟨Z491,Z1267,Z2256,Z3651⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),(R u115 Z2624 115),Z3876⟩,⟨Z821,(R u115 (R u103 Z1791 103) 115),Z2946,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4017,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z910 82),(R (R Z1873 u39 39) u53 53),Z2997⟩,⟨⟨Z331,Z4148,Z331,Z331⟩,Z1129,(R u34 Z2134 34),Z3463⟩,⟨Z544,(R u82 Z1323 82),(R (R Z2302 u47 47) u61 61),Z3745⟩,⟨(R Z719 u110 110),Z1532,Z2699,Z3919⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4041,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z974 18),(R u34 Z1917 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z396,(R u95 Z1172 95),Z2198,Z3560⟩,⟨Z590,(R u95 Z1384 95),Z2343,Z3810⟩,⟨Z777,(R (R u95 Z1600 95) u96 96),(R u117 Z2783 117),Z3942⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4064,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1021,Z2029,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z441 65),Z1218,Z2233,Z3618⟩,⟨Z628,Z1428,Z2488,Z3854⟩,⟨Z795,(R u98 Z1739 98),Z2898,Z3965⟩⟩,⟨⟨⟨Z244,Z4124,Z244,Z244⟩,(R u18 Z1083 18),Z2100,Z3339⟩,⟨Z512,Z1280,Z2261,Z3666⟩,⟨Z656,Z1478,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3895⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),Z3986⟩⟩⟩,⟨⟨⟨⟨Z88,Z4024,Z88,Z88⟩,Z917,(R u103 Z1882 103),Z3004⟩,⟨⟨(R u103 Z341 103),Z4152,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u55 Z1139 55),(R u98 Z2151 98),Z3491⟩,⟨Z551,(R u82 Z1332 82),(R (R (R Z2325 u110 110) u111 111) u125 125),Z3759⟩,⟨(R Z723 u110 110),Z1536,(R u117 Z2745 117),Z3924⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4047,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z984 18),(R u98 Z1937 98),(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z404 u104 104),(R u32 Z1187 32),(R (R Z2219 u111 111) u123 123),Z3575⟩,⟨Z598,(R u32 Z1399 32),Z2435,Z3820⟩,⟨Z782,(R (R u32 (R Z1629 u31 31) 32) u64 64),Z2793,Z3947⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4095,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1046 u53 53),Z2070,(R (R Z3229 u110 110) u128 128)⟩,⟨(R u65 Z449 65),Z1235,Z2241,Z3633⟩,⟨Z633,Z1440,(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z805,Z1746,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3972⟩⟩,⟨⟨⟨Z287,Z4130,Z287,Z287⟩,(R u18 Z1094 18),Z2109,Z3412⟩,⟨Z522,Z1287,Z2267,Z3703⟩,⟨Z664,Z1490,Z2647,Z3900⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1811 34),Z2965,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z952 115),(R u103 Z1893 103),Z3015⟩,⟨⟨(R u103 Z346 103),Z4165,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1156,(R u98 Z2163 98),Z3498⟩,⟨Z559,(R (R Z1364 u31 31) u59 59),Z2330,Z3763⟩,⟨(R (R Z749 u31 31) u47 47),(R Z1548 u96 96),(R (R (R u117 Z2750 117) u119 119) u125 125),Z3931⟩⟩,⟨⟨⟨Z172,Z4054,Z172,Z172⟩,(R u82 Z999 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3177⟩,⟨(R u1 Z411 1),(R u32 Z1197 32),Z2224,Z3591⟩,⟨Z615,(R u32 Z1406 32),(R (R Z2458 u47 47) u64 64),Z3833⟩,⟨Z786,(R u34 (R u1 Z1666 1) 34),(R u55 (R (R (R Z2829 u39 39) u51 51) u53 53) 55),Z3957⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4114,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u117 Z1064 117),Z2086,Z3323⟩,⟨(R Z484 u2 2),Z1256,Z2252,Z3641⟩,⟨Z645,Z1453,(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z812,(R u115 Z1780 115),(R (R Z2933 u59 59) u61 61),Z3978⟩⟩,⟨⟨⟨Z300,Z4134,Z300,Z300⟩,(R u82 Z1109 82),(R Z2116 u97 97),Z3432⟩,⟨Z529,(R u18 Z1297 18),Z2271,Z3722⟩,⟨Z685,(R u32 Z1502 32),(R u115 Z2679 115),Z3907⟩,⟨(R u18 Z894 18),(R u98 Z1827 98),Z2972,Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4014,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z906 82),(R u98 Z1841 98),Z2992⟩,⟨⟨Z317,Z4145,Z317,Z317⟩,(R u82 Z1120 82),(R u34 Z2128 34),Z3456⟩,⟨Z541,(R u82 Z1316 82),(R (R Z2297 u47 47) u61 61),Z3738⟩,⟨Z705,(R u32 Z1514 32),Z2690,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4036,(R u65 Z117 65),(R u65 Z117 65)⟩,Z964,(R u34 Z1910 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z382,(R u95 Z1166 95),(R (R Z2193 u47 47) u59 59),Z3525⟩,⟨Z571,(R u95 Z1378 95),Z2337,Z3773⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1597 95) 127),(R Z2776 u53 53),Z3938⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4061,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1010 82),Z2025,(R (R Z3201 u61 61) u64 64)⟩,⟨(R u1 Z424 1),Z1212,Z2230,Z3614⟩,⟨Z622,Z1414,(R (R (R Z2484 u110 110) u111 111) u128 128),Z3847⟩,⟨(R u32 Z791 32),(R u98 Z1735 98),(R u55 Z2866 55),Z3962⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4121,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1077 18),Z2094,Z3333⟩,⟨Z492,Z1268,Z2257,Z3661⟩,⟨Z652,(R u95 Z1474 95),(R u115 Z2630 115),Z3878⟩,⟨(R Z828 u96 96),(R u115 Z1792 115),Z2947,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4018,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z912 82),(R (R Z1875 u39 39) u53 53),Z2998⟩,⟨⟨(R u103 Z333 103),Z4149,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1130,(R u34 Z2135 34),Z3465⟩,⟨Z545,(R u82 Z1325 82),Z2320,Z3746⟩,⟨(R Z720 u110 110),Z1533,(R u117 Z2732 117),Z3920⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4042,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),(R u34 Z1918 34),Z3111⟩,⟨Z400,(R Z1178 u119 119),Z2200,Z3561⟩,⟨Z591,(R Z1391 u123 123),Z2344,Z3813⟩,⟨Z778,(R u32 Z1617 32),(R u117 Z2787 117),Z3943⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4081,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,Z2031,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨(R u65 Z443 65),Z1224,Z2235,Z3619⟩,⟨Z630,Z1429,(R (R Z2511 u51 51) u53 53),Z3858⟩,⟨(R u32 Z796 32),(R u98 Z1740 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3967⟩⟩,⟨⟨⟨Z262,Z4125,Z262,Z262⟩,(R u18 Z1087 18),Z2102,Z3341⟩,⟨Z513,Z1282,Z2262,Z3670⟩,⟨Z658,(R u95 Z1484 95),(R (R u115 Z2643 115) u119 119),Z3896⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4025,(R u1 Z89 1),(R u1 Z89 1)⟩,Z934,(R u117 Z1886 117),Z3007⟩,⟨⟨(R u103 Z342 103),Z4162,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u55 Z1142 55),(R u98 Z2152 98),Z3493⟩,⟨Z554,(R u82 Z1334 82),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3760⟩,⟨Z724,Z1545,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨Z158,Z4048,Z158,Z158⟩,Z995,(R u98 Z1950 98),(R (R Z3119 u123 123) u128 128)⟩,⟨(R Z405 u104 104),(R u32 Z1190 32),(R (R Z2221 u111 111) u123 123),Z3578⟩,⟨Z612,(R u32 Z1400 32),Z2448,Z3821⟩,⟨(R u32 Z783 32),(R (R u32 (R Z1630 u31 31) 32) u64 64),Z2794,Z3950⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4097,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u117 Z1053 117),Z2076,Z3317⟩,⟨(R u65 Z450 65),Z1236,Z2242,Z3635⟩,⟨Z634,(R Z1441 u96 96),(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨Z807,(R (R Z1769 u39 39) u51 51),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3973⟩⟩,⟨⟨⟨Z288,Z4131,Z288,Z288⟩,(R u82 Z1103 82),(R Z2112 u97 97),Z3415⟩,⟨Z524,Z1288,Z2268,Z3716⟩,⟨Z665,(R Z1498 u125 125),Z2664,Z3901⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1812 34),Z2966,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4031,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u115 Z953 115),(R u117 (R u103 Z1894 103) 117),Z3016⟩,⟨⟨Z347,Z4166,Z347,Z347⟩,(R u95 Z1157 95),(R Z2166 u110 110),Z3505⟩,⟨Z560,(R (R Z1366 u31 31) u59 59),Z2331,Z3764⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1552 u96 96),(R (R (R u117 Z2752 117) u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨Z175,Z4055,Z175,Z175⟩,(R u82 Z1000 82),(R (R (R u103 Z2007 103) u104 104) u119 119),Z3196⟩,⟨(R u1 Z414 1),(R u32 Z1199 32),Z2226,Z3593⟩,⟨Z616,(R u32 Z1407 32),(R (R Z2459 u47 47) u64 64),Z3835⟩,⟨(R u32 Z787 32),(R u34 (R u1 Z1668 1) 34),Z2859,Z3958⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4115,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u117 Z1065 117),Z2088,Z3324⟩,⟨Z486,Z1259,Z2253,Z3642⟩,⟨Z646,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨Z814,Z1781,(R (R Z2934 u59 59) u61 61),Z3979⟩⟩,⟨⟨⟨Z302,Z4137,Z302,Z302⟩,(R u82 Z1113 82),Z2117,Z3434⟩,⟨Z530,(R u18 Z1302 18),Z2272,Z3724⟩,⟨Z694,(R u32 Z1503 32),(R u115 Z2680 115),Z3908⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),Z2978,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4015,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z907 82),(R Z1850 u104 104),Z2994⟩,⟨⟨Z328,Z4146,Z328,Z328⟩,(R u82 Z1121 82),(R u34 Z2131 34),Z3460⟩,⟨Z542,(R u82 Z1319 82),(R (R Z2299 u47 47) u61 61),Z3739⟩,⟨Z711,(R u32 Z1515 32),Z2691,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R u34 Z1911 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z385,Z1167,(R (R Z2195 u47 47) u59 59),Z3553⟩,⟨Z588,(R u95 Z1379 95),Z2339,Z3774⟩,⟨(R u95 Z767 95),(R u127 (R u95 Z1598 95) 127),(R u117 Z2781 117),Z3939⟩⟩,⟨⟨⟨Z194,Z4062,Z194,Z194⟩,(R u82 Z1011 82),Z2026,Z3221⟩,⟨(R u1 Z426 1),Z1214,Z2231,Z3615⟩,⟨Z624,Z1423,(R (R (R (R Z2485 u104 104) u110 110) u111 111) u128 128),Z3848⟩,⟨(R u32 Z793 32),(R u98 Z1736 98),(R u55 Z2869 55),Z3963⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1081 18),Z2096,Z3335⟩,⟨Z497,Z1271,Z2258,Z3663⟩,⟨Z653,(R u95 Z1475 95),(R u115 Z2636 115),Z3879⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,Z2948,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z914 82),(R u103 Z1880 103),Z3001⟩,⟨⟨(R u103 Z335 103),Z4150,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u55 Z1133 55),(R u34 Z2137 34),Z3467⟩,⟨Z546,(R u82 Z1328 82),(R (R (R Z2323 u110 110) u111 111) u125 125),Z3756⟩,⟨(R Z721 u110 110),Z1534,(R u117 Z2733 117),Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4043,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z982 18),(R u34 Z1922 34),Z3113⟩,⟨(R Z401 u104 104),Z1182,Z2211,Z3572⟩,⟨Z593,Z1394,Z2345,Z3816⟩,⟨(R u32 Z780 32),(R u32 Z1620 32),(R u117 Z2788 117),Z3944⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4083,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1025,Z2064,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨(R u65 Z446 65),Z1227,Z2236,Z3620⟩,⟨Z631,Z1430,(R u117 (R u115 Z2525 115) 117),Z3859⟩,⟨(R u32 Z797 32),(R u98 Z1742 98),(R (R Z2907 u119 119) u128 128),Z3970⟩⟩,⟨⟨⟨Z275,Z4126,Z275,Z275⟩,(R u18 Z1088 18),Z2103,Z3349⟩,⟨Z518,Z1283,Z2265,Z3671⟩,⟨Z659,(R u95 Z1485 95),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3897⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1803 34),(R (R Z2961 u123 123) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,(R Z940 u51 51),(R u117 Z1888 117),Z3010⟩,⟨⟨(R u103 Z344 103),Z4163,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u55 Z1145 55),(R u98 Z2157 98),Z3495⟩,⟨Z556,Z1341,(R (R Z2327 u110 110) u125 125),Z3761⟩,⟨(R (R Z747 u31 31) u47 47),Z1546,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨Z161,Z4049,Z161,Z161⟩,(R u82 Z997 82),(R (R Z1955 u104 104) u110 110),(R (R Z3120 u123 123) u128 128)⟩,⟨Z406,(R u32 Z1191 32),(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z613,(R u32 Z1401 32),Z2453,Z3823⟩,⟨Z784,(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2805,Z3951⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4099,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u117 Z1058 117),Z2080,Z3318⟩,⟨(R u65 Z452 65),Z1248,Z2243,Z3637⟩,⟨Z637,(R Z1442 u96 96),(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨Z808,(R u103 Z1777 103),Z2912,Z3974⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4132,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),(R Z2114 u97 97),Z3417⟩,⟨Z525,(R u18 Z1290 18),Z2269,Z3718⟩,⟨Z671,Z1500,(R Z2670 u51 51),Z3902⟩,⟨(R u18 Z890 18),(R u34 Z1813 34),Z2968,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4032,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u115 Z961 115),(R u117 Z1898 117),Z3017⟩,⟨⟨Z353,Z4167,Z353,Z353⟩,(R u95 Z1160 95),Z2170,Z3509⟩,⟨Z562,(R (R Z1367 u31 31) u59 59),Z2332,Z3765⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1592 95) 127),Z2753,Z3933⟩⟩,⟨⟨⟨Z184,Z4056,Z184,Z184⟩,(R u82 Z1007 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u1 Z417 1),(R u32 Z1200 32),Z2227,Z3595⟩,⟨Z617,(R u32 Z1411 32),(R (R Z2460 u47 47) u64 64),Z3837⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),(R u55 Z2862 55),Z3959⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4116,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u117 Z1069 117),Z2089,Z3325⟩,⟨Z488,Z1260,Z2254,Z3644⟩,⟨Z648,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨Z816,(R u115 (R u103 Z1789 103) 115),(R (R Z2935 u59 59) u61 61),Z3980⟩⟩,⟨⟨⟨Z305,Z4138,Z305,Z305⟩,(R u82 Z1114 82),(R u34 Z2119 34),Z3437⟩,⟨Z531,(R u18 Z1303 18),Z2274,Z3733⟩,⟨Z695,(R u32 Z1504 32),(R u115 Z2681 115),Z3909⟩,⟨(R u82 Z901 82),(R u98 Z1829 98),Z2989,Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4016,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z909 82),Z1852,Z2995⟩,⟨⟨(R u103 Z330 103),Z4147,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1126,(R u34 Z2132 34),Z3462⟩,⟨Z543,(R u82 Z1322 82),(R (R Z2300 u47 47) u61 61),Z3741⟩,⟨Z718,(R u32 Z1516 32),Z2692,Z3918⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4040,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),(R u34 Z1916 34),(R (R Z3094 u59 59) u64 64)⟩,⟨Z387,(R u95 Z1169 95),(R (R Z2196 u47 47) u59 59),Z3559⟩,⟨Z589,Z1381,Z2341,Z3799⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1599 95) 127),(R u117 Z2782 117),Z3940⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4063,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1012 82),Z2028,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨(R u65 Z440 65),Z1215,Z2232,Z3616⟩,⟨Z626,Z1424,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3849⟩,⟨(R u32 Z794 32),(R u98 Z1737 98),(R Z2885 u64 64),Z3964⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4123,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1082 18),Z2097,Z3337⟩,⟨Z498,Z1277,Z2259,Z3665⟩,⟨Z654,(R u95 Z1476 95),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3881⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),Z2958,Z3985⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4023,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 (R Z916 u66 66) 82),(R u117 (R u103 Z1881 103) 117),Z3003⟩,⟨⟨(R u103 Z336 103),Z4151,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u55 Z1136 55),(R u98 Z2145 98),Z3488⟩,⟨Z547,(R u82 Z1329 82),(R (R Z2324 u110 110) u111 111),Z3758⟩,⟨(R Z722 u110 110),Z1535,(R u117 Z2736 117),Z3923⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4046,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),Z1929,Z3117⟩,⟨(R Z403 u104 104),(R u32 Z1184 32),(R (R Z2217 u111 111) u123 123),Z3574⟩,⟨Z595,(R u32 Z1395 32),Z2355,Z3818⟩,⟨Z781,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u117 Z2789 117),Z3945⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4085,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1037,Z2065,(R (R Z3228 u110 110) u125 125)⟩,⟨(R u65 Z447 65),(R Z1229 u96 96),Z2240,Z3632⟩,⟨Z632,Z1436,(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨Z804,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2908 u104 104) u119 119),Z3971⟩⟩,⟨⟨⟨Z277,Z4129,Z277,Z277⟩,(R u18 Z1089 18),Z2106,Z3357⟩,⟨Z519,Z1286,Z2266,Z3697⟩,⟨Z663,(R u95 Z1487 95),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3899⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4027,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z950 115),(R u117 (R u103 Z1892 103) 117),Z3013⟩,⟨⟨(R u103 Z345 103),Z4164,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u55 Z1148 55),(R u98 Z2158 98),Z3496⟩,⟨Z558,(R (R Z1363 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3762⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1547 u96 96),(R (R u117 Z2749 117) u119 119),Z3930⟩⟩,⟨⟨⟨(R Z167 u2 2),Z4051,(R Z167 u2 2),(R Z167 u2 2)⟩,(R u82 Z998 82),(R u103 Z1997 103),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u1 Z408 1),(R u32 Z1196 32),Z2223,Z3589⟩,⟨Z614,Z1404,(R (R Z2456 u47 47) u64 64),Z3829⟩,⟨(R u32 Z785 32),(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2815 55) 63),Z3952⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4101,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u117 Z1059 117),Z2083,Z3319⟩,⟨(R Z483 u2 2),Z1251,Z2250,Z3639⟩,⟨Z638,Z1447,(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z810,(R u115 (R u103 Z1778 103) 115),Z2922,Z3977⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4133,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),(R Z2115 u97 97),Z3420⟩,⟨Z528,(R u18 Z1293 18),Z2270,Z3719⟩,⟨Z674,(R u32 Z1501 32),(R u115 Z2678 115),Z3904⟩,⟨(R u18 Z891 18),(R u34 Z1815 34),Z2971,Z4004⟩⟩⟩,⟨⟨⟨⟨Z113,Z4033,Z113,Z113⟩,(R u115 Z962 115),Z1905,Z3071⟩,⟨Z363,Z1161,Z2174,Z3521⟩,⟨Z564,(R u95 Z1368 95),Z2333,Z3767⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1594 95) 127),Z2767,Z3936⟩⟩,⟨⟨⟨Z185,Z4057,Z185,Z185⟩,(R u82 Z1008 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u1 Z420 1),(R u32 Z1202 32),Z2228,Z3596⟩,⟨Z618,(R u32 Z1412 32),(R (R (R (R Z2482 u104 104) u110 110) u111 111) u128 128),Z3840⟩,⟨(R u32 Z789 32),(R u34 Z1719 34),(R u55 Z2863 55),Z3960⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4117,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1070,Z2091,Z3327⟩,⟨Z489,Z1265,Z2255,Z3649⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),(R u115 Z2623 115),Z3875⟩,⟨Z818,(R u103 Z1790 103),(R (R Z2938 u59 59) u61 61),Z3981⟩⟩,⟨⟨⟨Z308,Z4139,Z308,Z308⟩,(R u82 Z1115 82),(R u34 Z2122 34),Z3439⟩,⟨Z532,(R u18 Z1305 18),Z2275,Z3735⟩,⟨Z702,Z1510,(R u115 Z2682 115),Z3914⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z2990,Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
