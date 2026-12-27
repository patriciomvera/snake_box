import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1864930 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (lf 8486322021408760414342) (lf 99740291179273090748661770) (lf 132507057873101)) (node (node (lf 43433863553039) (lf 113260301500446) (lf 43433863553039) (lf 43433863553039)) (lf 96768768655502) (lf 8855378520966094717072) (lf 9298276040562678857908)) (node (node (lf 30238247673863) (lf 12482797626) (lf 30238247673863) (lf 30238247673863)) (lf 100617327796375) (lf 51133398278219) (lf 3244315)) (node (node (lf 33537050976269) (lf 128658296356966) (lf 33537050976269) (lf 33537050976269)) (lf 1432176570965278750) (lf 2007269) (lf 3342675))) (node (node (node (lf 4764852231) (lf 126453501706256) (lf 4764852231) (lf 4764852231)) (lf 1400875) (lf 7315628109) (lf 1657386792259289136)) (node (node (lf 6420178585566483398790) (lf 12483584058) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879653521) (lf 14698569875) (lf 2072811)) (node (node (lf 48929945346069) (lf 15033172035) (lf 48929945346069) (lf 48929945346069)) (lf 12416639129) (lf 68725987057755) (lf 3211559)) (node (lf 10671595665) (lf 1646787) (lf 66528037642343) (lf 3162467))) (node (node (node (lf 1812045835) (lf 15369175064) (lf 1812045835) (lf 1812045835)) (lf 8633913990596238000266) (lf 1504245711217672206) (lf 1666395641519685682)) (node (node (lf 10035389090457605734408) (lf 16644333688) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 8929061900174174208146) (lf 16443482325) (lf 1711436585126035516)) (node (node (lf 1269787) (lf 13825253454) (lf 1269787) (lf 1269787)) (lf 12685107371) (lf 139103322218701) (lf 3522869)) (node (lf 811043) (lf 15503794375) (lf 136905372803273) (lf 3244397))) (node (node (node (lf 13624500363) (lf 119857237147676) (lf 13624500363) (lf 13624500363)) (lf 12685025453) (lf 62127843418129) (lf 68727597867093)) (node (node (lf 14161240211) (lf 136351119769646) (lf 14161240211) (lf 14161240211)) (lf 12416622741) (lf 66526963769417) (lf 3482023)) (node (node (lf 120409073885339) (lf 15369764960) (lf 120409073885339) (lf 120409073885339)) (lf 12685107357) (lf 123709823844560) (lf 3211591)) (node (lf 1368103) (lf 15638012103) (lf 15772442827) (lf 3252619)))) (node (node (node (node (lf 9518817198302440800262) (lf 86871082516496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3825606697) (lf 129206375243915) (lf 139104396091565)) (node (node (lf 96216999387275) (lf 15369224222) (lf 96216999387275) (lf 96216999387275)) (lf 62125695672337) (lf 1728595) (lf 1693419988130267224)) (node (node (lf 100615582834823) (lf 123157785346106) (lf 100615582834823) (lf 100615582834823)) (lf 101167352037526) (lf 1558296054712582170) (lf 3359007)) (node (node (lf 10478164998020038606868) (lf 138553901154406) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 12617973936) (lf 1612345848116297766) (lf 3440987))) (node (node (node (lf 11208351879) (lf 136349106503696) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 14832738507) (lf 132506789224625)) (node (node (lf 7600842271574581174406) (lf 14631067738) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1466419) (lf 5973385299) (lf 1990875)) (node (node (lf 48932092846089) (lf 15704342595) (lf 48932092846089) (lf 48932092846089)) (lf 16711622837) (lf 68725718605853) (lf 3244331)) (node (lf 1302673) (lf 1745097) (lf 66527500754985) (lf 3424615))) (node (node (node (lf 5033287691) (lf 133051108442136) (lf 5033287691) (lf 5033287691)) (lf 4094009387) (lf 114363102478534) (lf 16443662515)) (node (node (lf 7674638247921714299016) (lf 102266258800686) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074931) (lf 14564352151) (lf 139104664527069)) (node (node (lf 50029725442067) (lf 131955220676686) (lf 50029725442067) (lf 50029725442067)) (lf 12550824091) (lf 9298167940976811344028) (lf 3277117)) (node (lf 1859747) (lf 8486430125394151096454) (lf 9150666052578913616040) (lf 3441009))) (node (node (node (lf 24740957921293) (lf 128653330300956) (lf 24740957921293) (lf 24740957921293)) (lf 8707709976289488486540) (lf 62128917192721) (lf 112434676543674628493180980)) (node (node (lf 15944596496403) (lf 13087719478) (lf 15944596496403) (lf 15944596496403)) (lf 9002857885867424759956) (lf 15101272277) (lf 3408135)) (node (node (lf 120407194820747) (lf 133055940280416) (lf 120407194820747) (lf 120407194820747)) (lf 16980091061) (lf 106994141352965631956762658) (lf 3244363)) (node (lf 88858040197222780681601030) (lf 15638143177) (lf 1941613) (lf 3449251)))) (node (node (node (node (lf 1597575) (lf 100065222246416) (lf 1597575) (lf 1597575)) (lf 89464347826477860678582280) (lf 8634058124478226456770) (lf 9298240007368016167084)) (node (node (lf 113811198713999) (lf 133051511095326) (lf 113811198713999) (lf 113811198713999)) (lf 132503030849709) (lf 63228026183699) (lf 136905641238745)) (node (node (lf 12282159251) (lf 128655343566906) (lf 12282159251) (lf 12282159251)) (lf 31339772715033) (lf 14832853195) (lf 3522847)) (node (node (lf 8117414155484147122316) (lf 138554169589866) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 811075) (lf 128108608413863) (lf 3318163))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 15906611405) (lf 132506722107568)) (node (node (lf 44531361898509) (lf 15436374118) (lf 44531361898509) (lf 44531361898509)) (lf 102816619602099) (lf 102762974726248130400632852) (lf 1794235)) (node (node (lf 10330573028832560988168) (lf 16241279043) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 9150418326558640242840) (lf 53332555702301) (lf 3408175)) (node (lf 1843357) (lf 1026937276964864194) (lf 108807456308923179341512744) (lf 3211625))) (node (node (node (lf 9597722763) (lf 10469269532) (lf 9597722763) (lf 9597722763)) (lf 7315267629) (lf 113813011087502) (lf 133605898215603)) (node (node (lf 5570256915) (lf 119858445107246) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 118761350283414) (lf 3187075)) (node (node (lf 85231410240267290920763402) (lf 123159932829786) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 33539064504349) (lf 1585320401323098192) (lf 3350935)) (node (lf 1482915) (lf 7047028807) (lf 1630362445917470794) (lf 3539313))) (node (node (node (lf 774704907479523466) (lf 138548935098396) (lf 774704907479523466) (lf 774704907479523466)) (lf 11142049619144025096206) (lf 132505178595529) (lf 139104933028053)) (node (node (lf 810733705035423890) (lf 12214640694) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825655831) (lf 16711885001) (lf 3375377)) (node (node (lf 8043492070650799079562) (lf 15704342629) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 139100905906333) (lf 8929278099347788546210) (lf 3490125)) (node (lf 100616656707719) (lf 58829174317131) (lf 68726792478797) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 113259361976336) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 1679437) (lf 62129722695729)) (node (node (lf 96217938911367) (lf 11678277678) (lf 96217938911367) (lf 96217938911367)) (lf 11879702673) (lf 16309199059) (lf 136905574121656)) (node (node (lf 12282159239) (lf 138550948364346) (lf 12282159239) (lf 12282159239)) (lf 12416639157) (lf 14698504347) (lf 3260709)) (node (node (lf 10671579279) (lf 136355683172466) (lf 10671579279) (lf 10671579279)) (lf 1859779) (lf 1044962122311188646) (lf 3473761))) (node (node (node (lf 40133852274697) (lf 13087473688) (lf 40133852274697) (lf 40133852274697)) (lf 129204361715851) (lf 1504246261309063238) (lf 64329148424243)) (node (node (lf 10035244958226898321416) (lf 16107462768) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 102816619585683) (lf 14295916693) (lf 68727329235005)) (node (node (lf 14563877015) (lf 16912449603) (lf 14563877015) (lf 14563877015)) (lf 3959775259) (lf 123709890978005) (lf 3211569)) (node (lf 1008893188419813520) (lf 56630151012359) (lf 132506789404873) (lf 3441003))) (node (node (node (lf 11476787339) (lf 102265050841116) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 62128917192783) (lf 66528306159701)) (node (node (lf 10403111059) (lf 126455514972206) (lf 10403111059) (lf 10403111059)) (lf 12685058227) (lf 1777753) (lf 3293443)) (node (node (lf 102814874558611) (lf 131956025983066) (lf 102814874558611) (lf 102814874558611)) (lf 68723570745373) (lf 1585320401323098192) (lf 3260741)) (node (lf 1482925) (lf 7047028745) (lf 15906726115) (lf 3473779))) (node (node (node (lf 17043571204103) (lf 100066161770526) (lf 17043571204103) (lf 17043571204103)) (lf 96218744414351) (lf 132505178579089) (lf 9298276040563618513108)) (node (node (lf 1237015) (lf 131953610063926) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 136904298930377) (lf 3277079)) (node (node (lf 8043618172539877081226) (lf 16242221170) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 483359) (lf 958565) (lf 3457359)) (node (lf 127005338427527) (lf 50033081278475) (lf 68727060930605) (lf 3416479))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (lf 1384489) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 43433863667727) (lf 119857371365406) (lf 43433863667727) (lf 43433863667727)) (lf 96218677297294) (lf 8855446076609906966672) (lf 2039929)) (node (node (lf 10256632915856606773254) (lf 13087752250) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 828762948696850582) (lf 51133398212635) (lf 3277083)) (node (node (lf 51131384569869) (lf 131956831289446) (lf 51131384569869) (lf 51131384569869)) (lf 1548473) (lf 1892455) (lf 3391829))) (node (node (node (lf 4765048839) (lf 128652524994576) (lf 4765048839) (lf 4765048839)) (lf 58827831877675) (lf 7315496973) (lf 132507057856721)) (node (node (lf 7600770206283894702214) (lf 1597603) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 16174686377) (lf 16309182611) (lf 2072795)) (node (node (lf 31337759301641) (lf 15033983072) (lf 31337759301641) (lf 31337759301641)) (lf 16711622839) (lf 53332555816989) (lf 3309863)) (node (lf 1302685) (lf 1679555) (lf 62129454243913) (lf 3342691))) (node (node (node (lf 5033271307) (lf 126454038577176) (lf 5033271307) (lf 5033271307)) (lf 8633913991695749628042) (lf 114912858300615) (lf 1666395090623021106)) (node (node (lf 9731956877) (lf 16912449571) (lf 9731956877) (lf 9731956877)) (lf 8929061901273685835922) (lf 16443416725) (lf 16980549853)) (node (node (lf 17044376608787) (lf 15369617486) (lf 17044376608787) (lf 17044376608787)) (lf 12685107355) (lf 139103053717661) (lf 3522871)) (node (lf 1368227) (lf 15503843527) (lf 136905372803241) (lf 3285391))) (node (node (node (lf 7453250302387237781643) (lf 123155772080156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879686285) (lf 62128917192777) (lf 68727597867061)) (node (node (lf 14161436819) (lf 138550143057966) (lf 14161436819) (lf 14161436819)) (lf 16443187381) (lf 53332287234073) (lf 3514795)) (node (node (lf 102815008776339) (lf 126458870415456) (lf 102815008776339) (lf 102815008776339)) (lf 16980091067) (lf 1859683) (lf 3342663)) (node (lf 30239321546759) (lf 13490512009) (lf 15772442795) (lf 3375481)))) (node (node (node (node (lf 1138823) (lf 9663963152) (lf 1138823) (lf 1138823)) (lf 7046832169) (lf 129207314800843) (lf 132507057627309)) (node (node (lf 96216999387271) (lf 126454441230366) (lf 96216999387271) (lf 96216999387271)) (lf 62125695639569) (lf 63228026200147) (lf 1693419988130267192)) (node (node (lf 12282175639) (lf 12483076154) (lf 12282175639) (lf 12282175639)) (lf 100617260679318) (lf 1558295504352788506) (lf 3408159)) (node (node (lf 10478164998020038606860) (lf 131957099724906) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 581699) (lf 1612345848116068390) (lf 3473755))) (node (node (node (lf 13355835527) (lf 138548129792016) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 15906480331) (lf 132506990739664)) (node (node (lf 1187857) (lf 15033172003) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 7852433491) (lf 1990843)) (node (node (lf 10330428896601853558792) (lf 15705071722) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12416524441) (lf 68725987057749) (lf 3309867)) (node (lf 1843359) (lf 1876169) (lf 66528037642313) (lf 3457383))) (node (node (node (lf 5033385995) (lf 136349643374616) (lf 5033385995) (lf 5033385995)) (lf 3020251149) (lf 936862535504150670) (lf 134706483585203)) (node (node (lf 1204243) (lf 11677491246) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 14564253847) (lf 139104664527037)) (node (node (lf 32437539397643) (lf 133054732320846) (lf 32437539397643) (lf 32437539397643)) (lf 12550758555) (lf 9298167940976811278492) (lf 3162431)) (node (lf 335907) (lf 1646665) (lf 1925227) (lf 3457393))) (node (node (node (lf 42333143965709) (lf 131951865233436) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 123709085573325) (lf 139104933028083)) (node (node (lf 29139004497941) (lf 113261912113206) (lf 29139004497941) (lf 29139004497941)) (lf 1499191) (lf 16711885013) (lf 3424519)) (node (node (lf 120409073901723) (lf 136354475212896) (lf 120409073901723) (lf 120409073901723)) (lf 12684992669) (lf 106994141370980030466244642) (lf 3342667)) (node (lf 100617059377319) (lf 15638012041) (lf 68727060930667) (lf 3473785)))) (node (node (node (node (lf 1204363) (lf 102264245534736) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 8043708269824413548682) (lf 8855504637150434525356)) (node (node (lf 96217938911371) (lf 136350046027806) (lf 96217938911371) (lf 96217938911371)) (lf 11879702697) (lf 12470404363979179180050) (lf 136905641238713)) (node (node (lf 100615985488007) (lf 131953878499386) (lf 100615985488007) (lf 100615985488007)) (lf 66524279136281) (lf 14832853147) (lf 3178789)) (node (node (lf 1302559) (lf 133057014022256) (lf 1302559) (lf 1302559)) (lf 1630403) (lf 127008828350631) (lf 3375457))) (node (node (node (lf 1122313) (lf 95667712540696) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 8707854109071898132620) (lf 1085497268139327664)) (node (node (lf 26939175837705) (lf 15704342563) (lf 26939175837705) (lf 26939175837705)) (lf 100617462112403) (lf 14564368595) (lf 1135040162709586106)) (node (node (lf 10330573028832560971784) (lf 16241942642) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1531963) (lf 68725987057693) (lf 3440943)) (node (lf 1253521) (lf 1630279) (lf 108807751456828358694338600) (lf 3342697))) (node (node (node (lf 10403029131) (lf 10940022812) (lf 10403029131) (lf 10403029131)) (lf 7315365933) (lf 1712209) (lf 1099011914909499570)) (node (node (lf 5570453523) (lf 123156980039726) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 14497235094) (lf 3195139)) (node (node (lf 85232590957989897410068490) (lf 15369715802) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 33539064438813) (lf 193520556802136) (lf 3547567)) (node (lf 1417385) (lf 5973352521) (lf 1630362445917470762) (lf 3359091))) (node (node (node (lf 918820095555379338) (lf 10603487262) (lf 918820095555379338) (lf 918820095555379338)) (lf 97318524510375) (lf 132506252353743) (lf 139104933028021)) (node (node (lf 954848893111279762) (lf 15369420854) (lf 954848893111279762) (lf 954848893111279762)) (lf 3691405351) (lf 16711884953) (lf 3457297)) (node (node (lf 8043618172539944263826) (lf 15705350250) (lf 8043618172539944263826) (lf 8043618172539944263826)) (lf 9298010295745849426076) (lf 827491) (lf 3359055)) (node (lf 127005875314855) (lf 58829979623499) (lf 68726792478765) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 119856431841296) (lf 1597587) (lf 1597587)) (lf 15637815465) (lf 7315497035) (lf 1657386792527921232)) (node (node (lf 113810124955783) (lf 12214255651) (lf 113810124955783) (lf 113810124955783)) (lf 16174686383) (lf 14295916691) (lf 136905573990584)) (node (node (lf 6715326495144419672198) (lf 13825065027) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717107974297) (lf 990912328639266970) (lf 3309861)) (node (node (lf 10671546511) (lf 138554706460786) (lf 10671546511) (lf 10671546511)) (lf 630857) (lf 127558852591782) (lf 3490145))) (node (node (node (lf 900812294115631238) (lf 113259898847256) (lf 900812294115631238) (lf 900812294115631238)) (lf 129205167022219) (lf 12322785372643846045710) (lf 63228563054643)) (node (node (lf 10035389073414974177288) (lf 16241279011) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 133603213631667) (lf 14832836821) (lf 1711436585663037532)) (node (node (lf 14563877013) (lf 16913031292) (lf 14563877013) (lf 14563877013)) (lf 11584825526706189451290) (lf 123709890977997) (lf 3162419)) (node (lf 319523) (lf 12027628456416746422278) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 13624270987) (lf 10469531676) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 53331750412305) (lf 66528306159669)) (node (node (lf 12013723795) (lf 128654538260526) (lf 12013723795) (lf 12013723795)) (lf 12148170901) (lf 66526963769429) (lf 3326211)) (node (node (lf 120407060603027) (lf 133055537627226) (lf 120407060603027) (lf 120407060603027)) (lf 11658617006051033448476) (lf 15101305049) (lf 3293509)) (node (lf 1876141) (lf 99135754527527676485877768) (lf 15906726091) (lf 3506547))) (node (node (node (lf 43431850270727) (lf 102265185058846) (lf 43431850270727) (lf 43431850270727)) (lf 792729753094504590) (lf 132506252353737) (lf 9298276040563618513076)) (node (node (lf 17044108140563) (lf 133053121708086) (lf 17044108140563) (lf 17044108140563)) (lf 101717107957927) (lf 136903761928345) (lf 3473689)) (node (node (lf 1286173) (lf 16644874360) (lf 1286173) (lf 1286173)) (lf 450607) (lf 1876195) (lf 3490127)) (node (lf 127005875298439) (lf 58829174300683) (lf 62129722466349) (lf 3441021))))) (node (node (node (node (node (lf 286727) (lf 83572547584016) (lf 286727) (lf 286727)) (lf 3288670247) (lf 113813212455051) (lf 139104127639725)) (node (node (lf 81604190059559036492267526) (lf 123155906297886) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 1450033) (lf 8855446076609906933904) (lf 66528306077785)) (node (node (lf 10268893331) (lf 113262180548666) (lf 10268893331) (lf 10268893331)) (lf 101167352135846) (lf 1558296054712647754) (lf 3490077)) (node (node (lf 10478020865789331144716) (lf 133056342933606) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 1548465) (lf 57731273482311) (lf 3359067))) (node (node (node (lf 79187223900077411688054791) (lf 131951059927056) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 90067113590792198824411146) (lf 100344827939109294114947084) (lf 132507057856689)) (node (node (lf 7600842263877932630150) (lf 13825064995) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 16174686353) (lf 8929206032956583854226) (lf 2072763)) (node (node (lf 48929945329673) (lf 1876163) (lf 48929945329673) (lf 48929945329673)) (lf 136901614297257) (lf 51133398294557) (lf 3424553)) (node (lf 15100797085) (lf 1745091) (lf 62129454243881) (lf 3359079))) (node (node (node (lf 1812062219) (lf 128653061865496) (lf 1812062219) (lf 1812062219)) (lf 1417261) (lf 114912858267791) (lf 16443662563)) (node (node (lf 14026940559) (lf 16912769148) (lf 14026940559) (lf 14026940559)) (lf 1482805) (lf 9003002018649834406036) (lf 16980549821)) (node (node (lf 50029859676187) (lf 126457662455886) (lf 50029859676187) (lf 50029859676187)) (lf 102816351084699) (lf 139103053652125) (lf 3522875)) (node (lf 1400995) (lf 13893165191) (lf 8855486620552901755048) (lf 3375473))) (node (node (node (lf 1155085) (lf 15369207836) (lf 1155085) (lf 1155085)) (lf 15906250925) (lf 53331750363153) (lf 68727329169461)) (node (node (lf 7748434236364146507923) (lf 102266795671606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443220149) (lf 66526963769369) (lf 3547567)) (node (node (lf 120407194820755) (lf 128657893703776) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665309) (lf 63229100089443) (lf 3424585)) (node (lf 56628540153895) (lf 14564335817) (lf 15772246187) (lf 3408249)))) (node (node (node (node (lf 1204359) (lf 10939924496) (lf 1204359) (lf 1204359)) (lf 7046897705) (lf 120410416439435) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 128653464518686) (lf 113809185431687) (lf 113809185431687)) (lf 11215841098488869093392) (lf 50033483997203) (lf 1693419988130136120)) (node (node (lf 100615985488019) (lf 15369453626) (lf 100615985488019) (lf 100615985488019)) (lf 1515577) (lf 14832853203) (lf 3440927)) (node (node (lf 10478164998020038557708) (lf 133056611369066) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 614467) (lf 1612345298024710182) (lf 3490139))) (node (node (node (lf 11208417415) (lf 85772107743256) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 14832771277) (lf 132506990739632)) (node (node (lf 9346855575561) (lf 15033720928) (lf 9346855575561) (lf 9346855575561)) (lf 92484965266054652776169490) (lf 5704933397) (lf 1925339)) (node (node (lf 10330573011789929414664) (lf 16107044931) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16711622825) (lf 53332555767837) (lf 3326251)) (node (lf 1286297) (lf 1745101) (lf 66528037642281) (lf 3506535))) (node (node (node (lf 5033517067) (lf 138548666662936) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 114363102478478) (lf 16309313715)) (node (node (lf 1812127763) (lf 13087653934) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 14161600663) (lf 1139544861982818492)) (node (node (lf 50029725442059) (lf 136353267253326) (lf 50029725442059) (lf 50029725442059)) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3244351)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 59930565173323) (lf 3482023))) (node (node (node (lf 42334217707533) (lf 133051376877596) (lf 42334217707533) (lf 42334217707533)) (lf 26941189349391) (lf 132505178595533) (lf 136905641320661)) (node (node (lf 46731190542357) (lf 119858981978166) (lf 46731190542357) (lf 46731190542357)) (lf 3825655859) (lf 15101272265) (lf 3358987)) (node (node (lf 120409073868939) (lf 138553498501216) (lf 120409073868939) (lf 120409073868939)) (lf 16980091053) (lf 8634112179769926238370) (lf 3391821)) (node (lf 96218610196615) (lf 1663051) (lf 62129722712141) (lf 3506553)))) (node (node (node (node (lf 1335435) (lf 9664225296) (lf 1335435) (lf 1335435)) (lf 12416524455) (lf 8634004080183119200394) (lf 9298226494919463764140)) (node (node (lf 113810124955787) (lf 138549069316126) (lf 113810124955787) (lf 113810124955787)) (lf 97318524493969) (lf 12470512450370236071954) (lf 136904835801273)) (node (node (lf 10671546503) (lf 133053390143546) (lf 10671546503) (lf 10671546503)) (lf 66524279119897) (lf 120410684874907) (lf 3195173)) (node (node (lf 1288046537603203086) (lf 136355548954736) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 1663171) (lf 127558852821190) (lf 3408225))) (node (node (node (lf 13745036271623) (lf 100065759117336) (lf 13745036271623) (lf 13745036271623)) (lf 102816082649227) (lf 1695823) (lf 1990771)) (node (node (lf 44531361882121) (lf 15704809578) (lf 44531361882121) (lf 44531361882121)) (lf 133602945179827) (lf 14832804051) (lf 2072701)) (node (node (lf 10268893321) (lf 16643981379) (lf 10268893321) (lf 10268893321)) (lf 4094124083) (lf 68725718556701) (lf 3506479)) (node (lf 1843353) (lf 56630151028807) (lf 108807751488355205353373736) (lf 3359083))) (node (node (node (lf 11476770955) (lf 95667980976156) (lf 11476770955) (lf 11476770955)) (lf 7315234829) (lf 44535523155985) (lf 2007157)) (node (node (lf 10134659219) (lf 11677769774) (lf 10134659219) (lf 10134659219)) (lf 93091568025198314593337364) (lf 14497136790) (lf 3227907)) (node (node (lf 87421711769747) (lf 126458467762266) (lf 87421711769747) (lf 87421711769747)) (lf 68723570860061) (lf 193520556802128) (lf 3178821)) (node (lf 1482921) (lf 7047094345) (lf 1630362445917274154) (lf 3391859))) (node (node (node (lf 1171471) (lf 10940039198) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 132505178595473) (lf 136905641074869)) (node (node (lf 954862087519248530) (lf 126456051843126) (lf 954862087519248530) (lf 954862087519248530)) (lf 3691405335) (lf 136904298930389) (lf 3490065)) (node (node (lf 8043618172539944263818) (lf 16107044965) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 483383) (lf 860261) (lf 3408207)) (node (lf 100617059360903) (lf 58829040082955) (lf 59930564993069) (lf 3375485)))) (node (node (node (node (lf 873787397950750854) (lf 123154966773776) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637881001) (lf 6241787981) (lf 1657386792527921200)) (node (node (lf 113811198697607) (lf 12215148598) (lf 113811198697607) (lf 113811198697607)) (lf 11879686289) (lf 133604958691475) (lf 136904768684216)) (node (node (lf 1253401) (lf 13826023502) (lf 1253401) (lf 1253401)) (lf 136901614297269) (lf 1810525) (lf 3326245)) (node (node (lf 87421577519247) (lf 138555109113976) (lf 87421577519247) (lf 87421577519247)) (lf 696393) (lf 127008761233574) (lf 3514795))) (node (node (node (lf 900812294652502150) (lf 119856968712216) (lf 900812294652502150) (lf 900812294652502150)) (lf 6862972516324592599178) (lf 1504246261309063182) (lf 1666395641519816786)) (node (node (lf 10035389090457605750796) (lf 16241680498) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 133602945163411) (lf 16443449557) (lf 1711436585663037500)) (node (node (lf 14564139161) (lf 119860592590926) (lf 14564139161) (lf 14564139161)) (lf 103916399648939) (lf 139103322218709) (lf 3277107)) (node (lf 352291) (lf 12027736542807803314182) (lf 136904835915977) (lf 3506539))) (node (node (node (lf 11476885643) (lf 13087506460) (lf 11476885643) (lf 11476885643)) (lf 11611234445) (lf 62127843434513) (lf 68727329415253)) (node (node (lf 14161207443) (lf 131953073193006) (lf 14161207443) (lf 14161207443)) (lf 16443154611) (lf 53332287332377) (lf 3350935)) (node (node (lf 102814874558603) (lf 136354072559706) (lf 102814874558603) (lf 102814874558603)) (lf 12685107381) (lf 15101305041) (lf 3342661)) (node (lf 1876149) (lf 14027399367) (lf 15906726059) (lf 3309941))) (node (node (node (lf 25840603766799) (lf 10603749406) (lf 25840603766799) (lf 25840603766799)) (lf 96768768688294) (lf 132506252353681) (lf 9150688575524852891828)) (node (node (lf 30238247673875) (lf 136351656640566) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957911) (lf 9150593986187708924056) (lf 3490073)) (node (node (lf 15944730714125) (lf 16912449637) (lf 15944730714125) (lf 15944730714125)) (lf 450591) (lf 1908965) (lf 3162451)) (node (lf 6715398561535624495238) (lf 58829979607051) (lf 110016382146554406048989228) (lf 3473789))))) (node (node (node (node (node (lf 548871) (lf 85771570872336) (lf 548871) (lf 548871)) (lf 3825541159) (lf 120410282221707) (lf 139104396091597)) (node (node (lf 81605370723245044522893318) (lf 10604027934) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 62125695688721) (lf 8855446076609772716176) (lf 66528306077753)) (node (node (lf 10671562903) (lf 119859250413626) (lf 10671562903) (lf 10671562903)) (lf 101167352135830) (lf 1558296054712647706) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 136354877866086) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1515697) (lf 1612345848116297798) (lf 3391835))) (node (node (node (lf 10134610055) (lf 133050571571216) (lf 10134610055) (lf 10134610055)) (lf 90068884532267570048622626) (lf 14027432139) (lf 132507057660081)) (node (node (lf 7600842271574581174410) (lf 13825761358) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 8855234388183685070992) (lf 1744981) (lf 1990891)) (node (node (lf 48932092846101) (lf 15436636262) (lf 48932092846101) (lf 48932092846101)) (lf 12416622745) (lf 51133398229021) (lf 3162411)) (node (lf 1302681) (lf 1679561) (lf 66527500755017) (lf 3408231))) (node (node (node (lf 2885804043) (lf 131951596797976) (lf 2885804043) (lf 2885804043)) (lf 3288703019) (lf 113813078204559) (lf 16443662547)) (node (node (lf 14027202705) (lf 100067235512366) (lf 14027202705) (lf 14027202705)) (lf 3825639475) (lf 14564352199) (lf 16980484285)) (node (node (lf 32437539397651) (lf 128656685744206) (lf 32437539397651) (lf 32437539397651)) (lf 12550824107) (lf 8265136760400524181660) (lf 3244349)) (node (lf 1466531) (lf 15503777927) (lf 9150634525732254580904) (lf 3408241))) (node (node (node (lf 15944059559947) (lf 126454307012636) (lf 15944059559947) (lf 15944059559947)) (lf 15906349229) (lf 62127843385361) (lf 112434528969722038816768052)) (node (node (lf 1220629) (lf 12214362166) (lf 1220629) (lf 1220629)) (lf 16443154581) (lf 66526426767385) (lf 3383707)) (node (node (lf 102815008776331) (lf 131956428636256) (lf 102815008776331) (lf 102815008776331)) (lf 12685058205) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 56628540137479) (lf 15638077641) (lf 1062978719843958954) (lf 3424633)))) (node (node (node (node (lf 1335431) (lf 95667175669776) (lf 1335431) (lf 1335431)) (lf 7046766601) (lf 129206509461643) (lf 9298240007368016167116)) (node (node (lf 96217938927759) (lf 131951999451166) (lf 96217938927759) (lf 96217938927759)) (lf 11879702701) (lf 63227623530515) (lf 1693419987324829752)) (node (node (lf 10671546515) (lf 126456320278586) (lf 10671546515) (lf 10671546515)) (lf 31339772813337) (lf 121510733439131) (lf 3473695)) (node (node (lf 12684861595) (lf 136355146301546) (lf 12684861595) (lf 12684861595)) (lf 680003) (lf 128108608643239) (lf 3539291))) (node (node (node (lf 13355901063) (lf 86871619387416) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 15906513101) (lf 132506990543024)) (node (node (lf 26939175854093) (lf 1876131) (lf 26939175854093) (lf 26939175854093)) (lf 92487031301390908245950482) (lf 7852466261) (lf 1925307)) (node (node (lf 10330573028832560988180) (lf 16107724912) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 16711622809) (lf 68725987057741) (lf 3522861)) (node (lf 1286289) (lf 1876181) (lf 62129453998121) (lf 3539303))) (node (node (node (lf 80396297311661228071944203) (lf 86871887822876) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 4094042157) (lf 114363102445710) (lf 16309182643)) (node (node (lf 5570224147) (lf 113261375242286) (lf 5570224147) (lf 5570224147)) (lf 3825639445) (lf 14497235142) (lf 3162371)) (node (node (lf 50031738724379) (lf 138552290541646) (lf 50031738724379) (lf 50031738724379)) (lf 1548349) (lf 1843297) (lf 3277119)) (node (lf 1417379) (lf 5973286983) (lf 59930564976683) (lf 3506545))) (node (node (node (lf 112711552835723) (lf 136349911810076) (lf 112711552835723) (lf 112711552835723)) (lf 3154468903) (lf 123709085573321) (lf 136905641320629)) (node (node (lf 117110136348821) (lf 123157516910646) (lf 117110136348821) (lf 117110136348821)) (lf 3825655847) (lf 16711950553) (lf 3211535)) (node (node (lf 6862900449933387776138) (lf 15436914790) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 16980091037) (lf 8929260084949279064226) (lf 3457357)) (node (lf 127005338443943) (lf 50033081294923) (lf 62129722712109) (lf 3539321)))) (node (node (node (node (lf 1597579) (lf 13087408144) (lf 1597579) (lf 1597579)) (lf 15637749927) (lf 8634058123378647646346) (lf 1974385)) (node (node (lf 113811198697611) (lf 11677319203) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849705) (lf 14698586323) (lf 136905574121688)) (node (node (lf 12282224791) (lf 136351925076026) (lf 12282224791) (lf 12282224791)) (lf 66524279021593) (lf 14698569883) (lf 3227941)) (node (node (lf 10671579287) (lf 138554572243056) (lf 10671579287) (lf 10671579287)) (lf 1728707) (lf 127558852821158) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 102264782405656) (lf 22541666230281) (lf 22541666230281)) (lf 129205167055019) (lf 44535523139655) (lf 64329148555347)) (node (node (lf 44533509398541) (lf 16107044899) (lf 44533509398541) (lf 44533509398541)) (lf 102816485367955) (lf 16443416787) (lf 68727329366077)) (node (node (lf 12416393367) (lf 16644595832) (lf 12416393367) (lf 12416393367)) (lf 3959840811) (lf 68725718491165) (lf 3522863)) (node (lf 1843345) (lf 43435608825863) (lf 136905372803303) (lf 3391851))) (node (node (node (lf 10403045515) (lf 100066027552796) (lf 10403045515) (lf 10403045515)) (lf 90673421238059478307651596) (lf 44535523123217) (lf 68727597867123)) (node (node (lf 12013707411) (lf 15369355310) (lf 12013707411) (lf 12013707411)) (lf 12416622771) (lf 14094483606) (lf 3260675)) (node (node (lf 87421711769739) (lf 128657491050586) (lf 87421711769739) (lf 87421711769739)) (lf 68723570810909) (lf 193520556769360) (lf 3195205)) (node (lf 1876137) (lf 7047159881) (lf 1630361895557480490) (lf 3424627))) (node (node (node (lf 43431850270731) (lf 95668115193886) (lf 43431850270731) (lf 43431850270731)) (lf 97318524477583) (lf 132506252353741) (lf 139104664330421)) (node (node (lf 954862087519273109) (lf 128655075131446) (lf 954862087519273109) (lf 954862087519273109)) (lf 3691307031) (lf 136903762026649) (lf 3522833)) (node (node (lf 8043618171440365453450) (lf 16108003440) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 483375) (lf 893029) (lf 3440975)) (node (lf 127005875364007) (lf 58829979639883) (lf 68727060930637) (lf 3391869)))) (node (node (node (node (lf 1543626759) (lf 15369109520) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 5436448781) (lf 1657386792527724592)) (node (node (lf 113811198828687) (lf 12482723875) (lf 113811198828687) (lf 113811198828687)) (lf 16174686381) (lf 16309248211) (lf 2072819)) (node (node (lf 13745439023113) (lf 14631329882) (lf 13745439023113) (lf 13745439023113)) (lf 12416639145) (lf 53332555817045) (lf 3162407)) (node (lf 87421510402190) (lf 11953940565911115726914) (lf 1908841) (lf 3539297))) (node (node (node (lf 1138699) (lf 123155503644696) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 1504246261309030414) (lf 1666395641519816754)) (node (node (lf 10035389090457605750792) (lf 16643981347) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 8929043885775664726162) (lf 14564368533) (lf 1711436585662906428)) (node (node (lf 7969822186296669536392) (lf 123159127523406) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107379) (lf 123709890928797) (lf 3506485)) (node (lf 417827) (lf 13893181639) (lf 136904835915945) (lf 3178861))) (node (node (node (lf 13624369291) (lf 113260167282716) (lf 13624369291) (lf 13624369291)) (lf 15906218155) (lf 62128917192781) (lf 68727329415221)) (node (node (lf 12013756563) (lf 133052584837166) (lf 12013756563) (lf 12013756563)) (lf 12685090997) (lf 66526426865689) (lf 3449251)) (node (node (lf 120407060603019) (lf 138553095848026) (lf 120407060603019) (lf 120407060603019)) (lf 12685107373) (lf 15101272273) (lf 3162439)) (node (lf 1026919682631073954) (lf 14564270279) (lf 130307900137643) (lf 3342709))) (node (node (node (lf 43432789811215) (lf 13087522846) (lf 43432789811215) (lf 43432789811215)) (lf 96768768688270) (lf 8265082710607389065360) (lf 9298262528114529304756)) (node (node (lf 17044108140551) (lf 138550679928886) (lf 17044108140551) (lf 17044108140551)) (lf 101717107859607) (lf 1794139) (lf 3522841)) (node (node (lf 33537051025429) (lf 16913309820) (lf 33537051025429) (lf 33537051025429)) (lf 385055) (lf 1941733) (lf 3277139)) (node (lf 8486285992611741450374) (lf 99739700883462732043010058) (lf 139104396091627) (lf 3506557))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234a4cfc49f099d 0xec24d0c81d050e 0x114c22649a387ca 0x11441ee844c934b) (w 0x26a61d984ce934f 0x25aa4d5c8030f49 0x210a4d6c9630b42 0x26be2d0884389ca)) (q (w 0x26544b384e5108d 0x26ce02c80a09363 0x1eac34586e10fd5 0x261c4218962936b) (w 0x26de3f487e69087 0x26e63f387e90f91 0x1e5a4ddc3e509f9 0x155c4dec7e70fd2))) (q (q (w 0x1a224e0c68d137f 0x200c3f149c38b42 0x271e4d587e2938b 0x1c6a4e4c4691011) (w 0xe7c0e6875b0f22 0x1eae37087aa9397 0x16224e6c215060d 0x85c2e449b5936a)) (q (w 0x2746013844e939f 0x113c4e9c4271345 0x275e40187c493ab 0x1bd2388c6e50e21) (w 0x11a42ab46f58f3a 0x27564ea845093b3 0x1cea4edc3c312a9 0xabc389873b8fe2)))) (q (q (q (w 0x45c0cf42af839a 0xf842c885c693bb 0x2786202844893bf 0x278e318842f0c59) (w 0x27961ee83e509a9 0x186c3d2c9d70f49 0x279e2f585a10b16 0x168434789b90c39)) (q (w 0x11b41d849e98bd6 0x18b24f5c3dd0792 0x7dc2cb49ed8b6e 0x1fdc3fc879493df) (w 0x23aa4f9c55513e3 0x724fac8c7013e 0x23a444e89f78126 0x27dc47149f9918e))) (q (q (w 0x1fd24fbc8c51276 0xdbc44a49fb8dce 0x27f63ce879a86df 0x1dea3bcc7cd0ef1) (w 0x27ec384477b8f3a 0x27fe1ba887a8e13 0x56e0ad815f0039 0x1e4c3c2c8030f09)) (q (w 0x22840ad89069403 0x22a400e415b9206 0x5640ae88a9923e 0x1fd20adc15b02c2) (w 0x24ec00e41618f0a 0x248c00e4a03918a 0x228400e48ad915a 0x155444248a19206))))) (q (q (q (q (w 0x281e1e18448940b 0x15062a0853d0761 0x24f2504c1f704f9 0x24fa505c8d1013e) (w 0x234a506c8ad012a 0x5ca507c93f013e 0xec20b9c1750026 0x22bc00e417588d6)) (q (w 0x23a444e801c915f 0x1cde3728736913b 0x1fda508c22d04fd 0x85c0ef4a138ff2) (w 0x1b8c3cd8554942b 0x285e14781de8dc7 0x28664bf88c511c6 0x286650c829311c5))) (q (q (w 0x77a50dc755073d 0x1c72462c97f118a 0x1a6a36ec1cd0dba 0xa4c50b471d8cd6) (w 0x16043378a14942f 0x28560e1869b0d3a 0x287604a8093119d 0x287e0e181c70615)) (q (w 0x5ac0b381631151 0x59c049819e9443 0xe4c1cb84d69447 0x289e04f819e944b) (w 0x1562514c29b0711 0x27ec3b94a2b93e2 0x28be4018772945b 0x28ce21f8a318f26)))) (q (q (q (w 0x265a51ac7f90f0d 0x1c3a51bc8e30536 0x16c0504a398ef2 0xc12050c44f0892) (w 0xde44644a3b85b2 0xddc43d4a3d90ee 0x1dda51eca3d06fe 0x7dc2cd4a3f8fd2)) (q (w 0x290e0fb82829483 0x29161c983990b39 0xa44317825f04f9 0x16842c54a4788e6) (w 0x292e445888f1493 0x292c526c7a50c41 0x292e445888f0b42 0x226644c88cd0039))) (q (q (w 0x287e5128a1f0039 0x229e48e88a70039 0x293e44885651119 0x3d2528c56512c9) (w 0x292c44940f585b6 0x294e11a827e9497 0x27ac3184a55812e 0x295e14889e293d7)) (q (w 0x171a0ffc1c303fd 0x2966317862d07ce 0x296e16e86490581 0x29760f582930501) (w 0x297e2be85810d31 0x18c2530c2b9060d 0x121a531c3e507d2 0x113c22883e5084e)))))) (q (q (q (q (q (w 0x1b8637087ca94cb 0x218c4b6852912a1 0xea41d6848694cf 0x29ae40187b494d3) (w 0x186c4dcc9b90d1d 0xcc2537c9ad14db 0x1f5a538c1d303b2 0x275c3da47d78fd2)) (q (w 0x29d640187d294e7 0x134253bc5e90c59 0x1f1253cc393072e 0x27ec3e94a7b94ea) (w 0x27ee4de85588fa7 0x29ce30f8a730ba9 0x1f9c35f86df0ff5 0x29f62bf86148dbf))) (q (q (w 0x1aec53fca130fc9 0x1b3a541c68b1503 0x243898a858fe2 0x19643464a87839a) (w 0x2a2e272868c9513 0x1f52546c6571125 0x29d43f14a8f8ff2 0x1fe43d34a918c7e)) (q (w 0x2a3444a47d58faa 0x1b443678008951b 0x1b9c3da85d28d9f 0x1b9e50987c68da3) (w 0x22b23dac02f089d 0x9641204a9382ca 0x2a5e1b98388952b 0x74c0ea8a998546)))) (q (q (q (w 0x2a7623883b09537 0x1afa372c6e50e89 0x2a2a3a2c53306aa 0x13944fd8a8b8626) (w 0x2a7e07c819e93f7 0x15be0e4857b0add 0x1a3a550c5330d75 0x2a962ac8aa3937a)) (q (w 0x18824ebc9d70ee5 0x12f433e49b99372 0x2aa614d888e954f 0x9fa555c7cd0f75) (w 0x9fa556c25b04c2 0x1fe43db4aaf8426 0x2ac618f83888f6f 0x1df2313c6270c25))) (q (q (w 0x2a923bec7550fe2 0x1d9a552c4690b42 0x11cc2b047678fe2 0x26c04f88989567) (w 0x2ade2cf868e956b 0x67a55cc5eb0d81 0x3da55dc09b005a 0x2af607282e1097e)) (q (w 0x134c1df84e90761 0xefc26a4abf89ae 0x110c26a4ac189da 0xec425984b50ac2) (w 0x187a560cac1157e 0x1fa43d44ac38bd6 0x27364e681fe958b 0xec2563c3c308a1))))) (q (q (q (q (w 0x14e42b04ac98a76 0xc426b4acb89d2 0x12ec1d84acd805a 0x2b3e21689e509a6) (w 0x1132568c5650b19 0x27143b94ad3813e 0x27160b2819e8ee7 0x18ac317821b0b8d)) (q (w 0x13a427683b095ab 0x2b5e1e284d689db 0xc2a27cc4f90761 0x145c0cf4ad98552) (w 0x1a74171867e95b7 0x14e45644add8d2e 0x167c32a86969593 0x2b862cf869c95bf))) (q (q (w 0x1a5c34d821d0b89 0x2b9611c828295c7 0x11420bac46f02e9 0x11cc224446f813e) (w 0x27364e6830a95cf 0x20c641c88310039 0xe7c0048a850ea9 0x3a401c80350eab)) (q (w 0x20e6097813101da 0x2b72542c47b0761 0x1b02574c6970b02 0x15ec2b64aeb8a52) (w 0x15241d6854a8adb 0x152e3ce87ce8a93 0x9fa576c40b0891 0xc6450b4aef8532)))) (q (q (q (w 0x2bce159830695e3 0x1c2a50bca1715e2 0xc5c0984af18ff2 0xfe43aa4af5806e) (w 0x10c430a4af787de 0x133426584c48c2b 0x2be6151862c898b 0x2bee21e8a310aa1)) (q (w 0x17ac2e84afd88b2 0x1e1e578878695ff 0x2a1227cc4f509f1 0x5142844a8588ee) (w 0x1852580c3f715e3 0x2c0e318862b04ca 0x14143dd87cd0f15 0x2c161fb87bb8bae))) (q (q (w 0x298c316860b0761 0x1ab435384a4960f 0x13944df868e9613 0x135a585c5a1137f) (w 0x14842844b0d8786 0x2abe5578282961f 0x28622780290141 0x2c4602f80570899)) (q (w 0x141c589ca010aa5 0x1b6c3a8876a962b 0x1e6a58bc0090802 0x118c30d454b8a96) (w 0x28c421c479b8b46 0x116430d4b198aae 0x2c7627285529637 0x231a3aec75d073d))))))) (q (q (q (q (q (q (w 0x114c2b04b1f86fa 0x161c4e3868e9643 0x2540cf4b238b42 0x2c9e3118696964b) (w 0x186c594c7a50b0d 0x1d0e3a987429657 0x2cb6267802f09a5 0x2b5c1e2802708a1)) (q (w 0x1fe43fb86c0965f 0x1f9c3f487888fef 0x2cc615183888fcf 0x2cce59683c9099d) (w 0x2b8a59ac3250d39 0x13bc2b04b3789de 0x2cee0d58a3c9673 0x1f8c34784d909a5))) (q (q (w 0xc1c01681fe967b 0xaec4634b3f860a 0x15525a0ca3d06fa 0x2d162838b439402) (w 0x1f2c3e687990aa9 0x10c421785608f97 0x2d265938560968f 0x2d2e1be81ab10ed)) (q (w 0x2d3622e81b7101d 0xc1a5a7c5a10b0d 0x1b9c35d4b5181ba 0x16725aac61b16a7) (w 0xc224e7c595139e 0x68c51e4b578646 0x2d6e3c9855496b3 0x1aea5aec2170b89)))) (q (q (q (w 0x42c27e4b5f8caa 0xe7a5b0c4cf09ae 0x26f4344475b8eb6 0x2d962778b3296c7) (w 0x2d9e21e8a310aa9 0x1df41cf4b6980fe 0x28ce51985568efb 0x21da3c6c79d0f19)) (q (w 0xdd44644b419682 0x23645a788dc96d7 0x2c7e58f887696db 0xe223d4ca3f0f51) (w 0xf0c2674a3f869e 0x2dc60f0858896df 0x10fa5b9c323118d 0x1fc4074b758766))) (q (q (w 0x2de6191869a96ef 0x3d22b7c3990add 0x7242b640d781ae 0xb060e382c081eb) (w 0x19e20fec1c303f9 0x160433e456d8b02 0x19f62c0867e8cf3 0xafa2b8c1c90ae1)) (q (w 0xe5c25242bf838e 0x8f60e2823c894b 0x8fa120c1c50481 0xe54209423f838a) (w 0x8060e182008827 0x277a161c1c70585 0xe4c1e4467f8afa 0x19ee2c0867a8793))))) (q (q (q (q (w 0x90a340c5810d01 0xe5420b4243838a 0x184e2bf8612882f 0x104220ac3950829) (w 0xe544e94411872a 0x17162be85c493a7 0x183a2e4c57d0b91 0x15fc308460f8afe)) (q (w 0x171e2be85c68c23 0x2ad24efc1c714b5 0x16045534a5b812a 0x2a560e28a94954f) (w 0x8a255ac3971611 0x6f41134229837a 0x16c62ba85b0844f 0xef2334c5790cd1))) (q (q (w 0xe3420043bd8716 0xffe1c683fe8803 0x16d22d9c5750b65 0x15e433345b58aea) (w 0xab60df82ac8ccf 0x17f20ddc1bb03d1 0xe3c24941e98aee 0x12561c784948927)) (q (w 0xeea112c1bd0449 0x7042b443bb8716 0x159e0e085668ad3 0x189a2b5c1c10ad5) (w 0x24c57245fd8afe 0x6fe0df82ae8c4f 0x285a157ca25159d 0xe3458b4a178032)))) (q (q (q (w 0x2afe5128abe959f 0x27aa57bc38d15ed 0x289456049eb8726 0x1b6636c80089583) (w 0x2236dc6db0011 0x1b5400446d38da6 0x2636b80088dab 0x9236bc6eb0049)) (q (w 0x1bb402740258dd2 0x1ba638981cc809f 0x732375c7150399 0x1c640e646ed8e2e) (w 0x73638d81cc8e27 0x95a108c7250421 0x1cfc16a42578e5e 0xb563a082d48e2b))) (q (q (w 0xe0238bc74d0701 0x1d2c1c047198e9e 0x1c6e3ab839e8703 0xf6a1cfc759073d) (w 0x1dbc21243db8eca 0x1cbe3b884248e4b 0x12c2212c76d0849 0x1fe421244b18f06)) (q (w 0x12c63fc84b0884b 0x84236bc7e90dad 0x1fa41ed42118fd2 0x1bce3e686f287b7) (w 0x13a392c7cd0e49 0x1e7437e404f9006 0x1c163ce87048dfb 0x1bda397c79d0e5d)))))) (q (q (q (q (q (w 0x1d4c37f46f78ea6 0x1c1e3a987068dff 0xb5212bc75304ad 0x1fc43d042d58ea6) (w 0x1d063f8875e8e7f 0x1c9a38fc7f10e3d 0x1fc41c047278fe2 0x1b4e3f986d28703)) (q (w 0x1c6a375c7f30dd5 0x1f8436a471b8fe6 0x1bb63f086ec8dab 0x1c4a004c7c30011) (w 0x1f0c1cf47138f86 0x1b663c886d8873f 0x1cb23a5c7910eb5 0x1d4436d472d8ea2))) (q (q (w 0x70e0e1801c8db7 0x720e8c1d10039 0x71400e41c98392 0x71e0e3801c838b) (w 0x720e7c1cf0039 0x22c400e474d90ea 0x1d4645e801c8e9f 0x723a9c8b90039)) (q (w 0x230400e475790a6 0x1d6e45a801c8eb3 0x77a00ec80d0039 0x540ef400f801e) (w 0x6600c81de802b 0x15a20efc8a303bd 0xe442b345698722 0x15ae1c8856a8acf)))) (q (q (q (w 0x159a2b4c5730ad1 0x15cc2b545678ae6 0x1d7e49288ae8ad7 0x15c207ac39901e9) (w 0x85c33f45718af6 0x7261cc81c88cff 0x17f20efc92503bd 0x21fc3a645fd885e)) (q (w 0x1d3e493874e8e9b 0x1d4a3a8c9330ea1 0x21743ab4753925e 0x1d6649b87588eaf) (w 0x723adc92b0eb5 0x2d2c463401d902e 0x1db61d984488ecb 0x18c23b7ca350ee9))) (q (q (w 0x29f413281d30b8e 0x2dca3c1cad50ee3 0x45c463479186ea 0x1aac59d479d86ea) (w 0x5400781c68f43 0x10c6218862e8f87 0x272a3e6c3d31395 0x27323f0c5a70b52)) (q (w 0xc1a3f4c00d01ba 0x16c20b47f18992 0x29f23f9c44f0892 0x1fe6315863104ca) (w 0x1b04401c1610a11 0x20361aa8529029e 0x10f240bc3b3139d 0x214e229847d16ee))))) (q (q (q (q (w 0x2c3243ac5291601 0x1b9c35e48a38912 0x233a458c61f115f 0x22d61f683f7140e) (w 0x5400c800f1131 0x22f600681769173 0xaf4460c10d060d 0x2c0a493c323124b)) (q (w 0x84c18249338b6e 0x2c261e384d69607 0x71258bc6e70c35 0x1f5c3bb4b4b821e) (w 0x1ec1dc843e96ef 0x2df62488af696f7 0x10e25bfc76f0a09 0x284c3d34b818766))) (q (q (w 0x17ac5b686bb1707 0x5842834b6d8aca 0x1aec5168438970b 0x1f3a516c5eb07ee) (w 0xdf45b94b878f1a 0xca419688b896e7 0x205c5164b8991ae 0x235c46688db0ae2)) (q (w 0x237446f88e10cae 0x23243ce8a3c902f 0x28b635788c88f3b 0x195c5b64b8b91b6) (w 0x2cea5b6c8d911ba 0xecc5b688db0d5e 0x2d3440b4b8d899e 0x23743d08b3b0d5e)))) (q (q (q (w 0xd542f58b8a902f 0x233a5a6c6bf0d76 0x23845c68b6f102e 0x12ec28e87a111be) (w 0x238c29c88d1096a 0x233446b83b10a7a 0x18540e985c6902f 0x21da30acad50ff2)) (q (w 0x232422683790336 0x2b5430a86af0bb6 0x12ec5998abf08e6 0x235c1d8853d096a) (w 0x1aea2edc817119a 0x284c282863d0b9a 0x18563bc84408b9b 0x21d4407878b00fe))) (q (q (w 0x1d9408b8877036e 0x1e7435788db07ee 0x133c26988cf0766 0x12d425d85db16de) (w 0x14e4468853f10aa 0x235c1d8853d11c6 0x1e44464453f919a 0x186c4eb84388bb7)) (q (w 0x1a6c19187648f23 0xec425d84c10a7e 0x226229fc8cd11ae 0x272a40bc113021a) (w 0xc341c44b8b8b5a 0x2e3e01481c2971b 0x226236fc6df0d19 0x1abc3ce4b9180b6)))))))) (q (q (q (q (q (q (q (w 0x1de421d83f711b6 0x1fc0a281950e1e 0x6ac407885510ee 0xecc07c81b70362) (w 0x10ee46784cf09a6 0x236c471852916d9 0x215459d86af0d4a 0x133c1d98b6f0362)) (q (w 0x1584229843b1566 0x21d43b788528877 0x1a9446d88e307ee 0x215443b8b3b0d5e) (w 0x6dc0d881ab0902 0x233c29f85610e1f 0x14a45c28b4c90a7 0x1a9459d4b6d8cae))) (q (q (w 0x21dc0a28b6d11c6 0x23740d881ab10aa 0x10ec24488531566 0x14fc3d088df11c2) (w 0x23443588b3a8877 0x238a21dc43b10a7 0x17dc4e54b6d8cae 0x13a421d4b858bf2)) (q (w 0x10ee46688d70762 0x2d92274c5eb0c35 0x1e1c0ca4b93896e 0x1c3c467478790ea) (w 0x2e5632a869a8e1f 0xec427a870f0ac1 0x10ec29f88cd11ae 0x167c32a8b548e1f)))) (q (q (q (w 0x1a7434d8529172f 0x17ac0d8832310aa 0x1abc35288db11c6 0x1d962298b3b0eca) (w 0x23725ccc3231729 0x15843878ab30eca 0x235c1d884f50a7e 0x10ee429843b119a)) (q (w 0x141a29fc3230d39 0x1fa2387c1450a52 0xecc26b476581c6 0xe761ce84948fd3) (w 0x214e1d98489099d 0x235c45c4b9b8a0a 0x10e25cec3691173 0x1df424a4b9f9736))) (q (q (w 0x2e8601083bc8efb 0xec22d8c20d0b61 0x1a2a2a1c5430a8a 0x15162d686210412) (w 0x12925d1c5eb0d75 0x2e9626a84cf01ba 0x1f040f44ba78782 0xf042dc85948f83)) (q (w 0x2eae2b3863e9753 0x12525d6c3c10b29 0x1a9c46d44958efe 0x18bc1f3862c975f) (w 0x10f45d084389763 0x2ece15286309743 0x16c634485b10d19 0x18fc31e80d30925))))) (q (q (q (q (w 0x2c2608c8b088927 0x23425dac3b309a9 0xe6c2d84bb78d46 0x2ee636e87b28737) (w 0x1afc5ddc9f10aa5 0x2e8e32b8ba2977b 0x2efe2ce83e10b2d 0xc1a5e0c3c709a9)) (q (w 0xf745d24bc381be 0xea45d34bc58752 0xe9c2dc87f8974f 0x2f1e15d83048b73) (w 0x234a51cca390879 0x14cc2aa4bc98356 0x2f3632a86989797 0x203a5e7c3230711))) (q (q (w 0x27c43604bd18352 0x14cc1aa855517a7 0x2f5e0d1885497ab 0x165c2ca803103f9) (w 0xc2416b82c097b3 0x44c0fd8bdb8616 0x135403a8b7497bb 0x12cc4e94b75833e)) (q (w 0x13c427583b097bf 0x2eb62de8bac97c3 0xec25e0c1191781 0x2b7227dc4fb09ee) (w 0x10b44d14be38982 0x180431549a38976 0x2f9e33e869a97cb 0x1a625f4c5910611)))) (q (q (q (w 0x1c8a5f5c673063a 0x1c9c11247238db2 0x11642aa4bed8dd2 0x2fc615c830a97df) (w 0x1b8435d8adf0c35 0x2b7e3ca8a130f32 0x19f25f9c31d0d35 0xcb434e4bf585ca)) (q (w 0xea41d6843a97ef 0x109c2148b3897f3 0x17140ea867c8853 0x1ffc22986e297f7) (w 0x2ffe35288c897fb 0x1d52600c6370d75 0x122c5be40418082 0x2fa65f484d696fb))) (q (q (w 0x300e2a98a010a11 0x2f92602c6a111b5 0x114c3174be5950a 0x30261f084ce980f) (w 0x1ef25f9c66f17e5 0x116427447bd93fa 0x30361af83889817 0x1ba2607c2bb167d)) (q (w 0x21da2b5c56b0e7e 0x1db2608c8550346 0x86c2e2476d87da 0x305630083b09827) (w 0x236460bc3c30b29 0x306e33a869a9833 0x135239cc6eb0e71 0xec24e8c3c513a2)))))) (q (q (q (q (q (w 0x1d9c2004c1d896e 0x16dc0ff47679436 0x11a42aa4c1f8b86 0x27445c8844e9843) (w 0x187a5c8c3c3140e 0x30962aa8c238a96 0xf0c5c880dd09a9 0xefc5d24b9196de)) (q (w 0x45c0dc4c278752 0x30ae0888b0c9853 0x154a616c6570d7d 0x122426b49bd937a) (w 0x1d8638d8760985f 0xc225cec36d1739 0x12741d84c3183fe 0x167c142861c893b))) (q (q (w 0x22d2619c6990712 0x44426948b588a6 0x10ac3154c358946 0x2a762368a9c986f) (w 0x1fe261cc2fd0ca5 0x30ee1d884710b82 0x141261ec2a31171 0xefc3f94b139626)) (q (w 0x1dc62158770987f 0x2b5261bcc370ff1 0xfb422847718ee2 0x1fcc1f087f895ab) (w 0x11c41d386a90d4e 0x1cf639e82ac9883 0x155a621c46d1875 0x311e30d8c458a96)))) (q (q (q (w 0x2dba624c4b30949 0x312e1e184d501ba 0x313607080d91619 0x313e2ca83e9139d) (w 0x16ac5b1cb630aad 0xd40964c5188c6 0x3156370861a98a7 0x276462bc54b0c41)) (q (w 0x1f9c3454c5988d2 0x316e15483048fcf 0x2f8262ec6730d35 0xa7c61e4c5f8c0e) (w 0x31862db8594987b 0xc1a631c46b09f1 0x8a419d4c658f3a 0x1424393863907f2))) (q (q (w 0xa2c0a786e90a0e 0x1afc40788550cbe 0x28f429081a90346 0x1abc46888df1192) (w 0x236c12886ad0d4e 0x284c60586210c36 0x1e5437287850dc2 0x155c3cf87930f32)) (q (w 0x319e44b88d508b2 0x100c1848a0716b9 0xdd44638be10f3a 0x17ac46d86af1192) (w 0x154c3ca8a130d82 0x237446b88cd0a42 0x31a634a83e909b2 0x203c42a846917a9))))) (q (q (q (q (w 0x28f42f581a90346 0x1ab435888db1192 0x31b6142838898d7 0x319c3108c6f869e) (w 0x154c3cc86e108b2 0x319e63588d10a42 0x203c5a681af10a9 0x188430e84690d6e)) (q (w 0x31c61a78389050a 0x62c3b580670801 0xa2c0a786dd0a12 0x6a40d1880f10aa) (w 0x237c4648a3d0cbe 0x188446d86a70d5e 0x114c2f585f90bee 0x31c463486c10d7e))) (q (q (w 0x1b845098c67119e 0x1e643ca87070f0a 0x14842a9879f0f26 0x225c46a8c6b11a2) (w 0x1a542cf84d911ba 0x68c1b08a3c98cf 0x14cc5e9855298d3 0x234c63388e298e7)) (q (w 0x30341ae88b898cf 0x31de35388de98eb 0x1afc2f5865711b6 0x154c3ca8a130d82) (w 0xd3c63488550a66 0x172410d821d0712 0x234c47188dd11c2 0x319e63383e909b2)))) (q (q (q (w 0x68c63cc6af1479 0x1a6432a8b4c98f7 0x31fe25e867c98fb 0xa9c0ec8c818d32) (w 0x238a641c389035e 0x1e5450988dd18fa 0x320c42a85330aa6 0x31f2641c4d911c6)) (q (w 0x31e40d188550a66 0x284c30f85eb11b6 0x27643cc87950dc2 0x320c150880f08d2) (w 0xa1426c88e311ba 0x308c4ec4c7d8712 0xa7445c4c8388d2 0x17ac641880f0542))) (q (q (w 0x1a6433786a711b6 0x136447188dd18fa 0x319c4698389050a 0x3216172869898fb) (w 0x1e545098bcd0d7d 0x31a442a85330aa6 0x321e26c834f11c6 0x21545dec5331779)) (q (w 0x31f2644c34f18d2 0x31f663388d3190e 0x1b62643c6af0bb5 0x2c64074810107f6) (w 0xf641e881330262 0xfc4035842487f7 0x1d721fdc3fb0eba 0x305c20c88d90f36))))))) (q (q (q (q (q (q (w 0x235446b88cd17c2 0x19741fd88cf1196 0x235446688df0ae2 0x1e7c37f88971196) (w 0x1e5450986bb0c36 0x1b8446d85eb0a66 0x11a426c89d90f32 0xd5c36e81cd0d56)) (q (w 0x17ac30f86c10516 0x1b845098c8711b6 0x276429987990f2a 0x68c407885508d2) (w 0x136444b88d50352 0x2e2412285db061a 0xdf443b832f1066 0x237463e8323118e))) (q (q (w 0xfee63388d311c6 0x154c3ca8a131699 0x109663d88550a66 0x31da3cdcc570aad) (w 0x109626c84250cae 0x16b433083591395 0x1aec360845f08c6 0x1b84509861f0c3a)) (q (w 0xb142a987990f2a 0xa7442a88b90a66 0x320c40782a1035e 0xa1444b88cb11aa) (w 0x17ac21288da969b 0x234c1c48b4d084b 0x1b025a6c8e109b2 0x154c3ca8a13084a)))) (q (q (q (w 0xd3c63488550a66 0x238426c88d3169a 0x14ac1ad86be884b 0xc543898b850e92) (w 0x284c4db868d0a8a 0x1e643ca87970dc2 0x21dc23489d906f2 0x6b40d1880f1066)) (q (w 0x232c46a817b035e 0x195c62885f9112e 0x123c17682ac8a8b 0x1cec2b3863d0c7e) (w 0x2e1436e86e90f46 0xd5c1aa85ad055b 0x1afc34489c30d1a 0x1e5c53a8a13136e))) (q (q (w 0x14cc2a987930f2a 0x195c628854510aa 0x17ac44b88cb11aa 0x109446e448f8bf2) (w 0x174c11188c8884b 0x1cfc36e85690d56 0x198c3308a1b0eba 0x1a342d685ab08be)) (q (w 0x1b844db861d0c3e 0x1e4c3cc879714d6 0x17ac44b88cb11aa 0x237a111c8df13d2) (w 0x1a3432b845f8d56 0x27642a2c797136e 0x6bc0d1880f147a 0x89239dc30d09b2))))) (q (q (q (q (w 0x15a457f85d307ea 0x1b7439f87270eba 0x236c1ac83550dd2 0x237c5c286a70d82) (w 0x16ac32b86630cc2 0x1a3c34685a10b5a 0x1e5c5358a13136e 0x14cc2a987930f2a)) (q (w 0x232c46a873b10aa 0xfd618684d9112e 0x15a636086190d1d 0x1d741ad852f0d81) (w 0x1c4c36e8b850e92 0x16ac3318661048a 0x1a3c34688b90b5a 0x284c4db8319063e))) (q (q (w 0xdf43ca8797118e 0x203c43b89d906f2 0x23540bd81af0346 0x1c4e18688971196) (w 0xfec47083f50849 0xfd646988e311ba 0xfee33186611709 0xd542d685ab0559)) (q (w 0x1a244e1835906ae 0x1afc5d186bb0d1a 0x284c3c98a750cae 0xab63cb89b70f2a) (w 0x2e1439f82c71755 0x14bc2d585eb1436 0x1a244e186bd0a56 0x29d432b86bf0d1a)))) (q (q (q (w 0x26dc3ca8a130f26 0x123c35d42c78f2e 0xc5c34744258cae 0x16ac310448f8b5a) (w 0x31c435f446388c6 0x1a6c2cf86550a57 0x284c3cc86e10d3a 0x117a297c5530f2a)) (q (w 0x28f429788e1084a 0x14be2a987951426 0x203c2348ae10c41 0x1e64370852f0352) (w 0x1cee1c482850aa6 0x1cec470842518ed 0x203c64185eb11b6 0xe24142852f0352))) (q (q (w 0x154c3ca8a1311ba 0x14be47188d307ea 0x141a39dc5eb175d 0x1cec46f4749829e) (w 0x195434d88e1084a 0x14bc1a78c890d82 0x23742a987951426 0x109647188d307ea)) (q (w 0x1e543708a130a55 0x2e440ff452b8f32 0xac418383050232 0x233c407829d1172) (w 0x1554229845908d2 0x167c10d86550a56 0xdf4463869d0d36 0x1882295c877147a)))))) (q (q (q (q (q (w 0x1e6434e86e10b3e 0x6a440784690aaa 0x1afa295c2850a56 0x16b43428b8506ae) (w 0x1b8450986210c3e 0x11a42aa87990f2a 0x6b40d98855101e 0x136c27084e51066)) (q (w 0xe24142852b11c2 0x136e44b88cb11aa 0xc12295cb950d7d 0x1a7410b852f867e) (w 0x28f41be8c75118e 0x11a440781a910ee 0x14ac3ff89fd0aaa 0x14ae26d8385069e))) (q (q (w 0x284c35f83fb0d81 0x31d42aa82030f2a 0x69c4078a3d08d2 0x138427288330366) (w 0xd3c1c2852b11c2 0x232c46a842509b6 0x234c1fa88dd112e 0x31ac468442591c6)) (q (w 0x238c46e84250a42 0x88c46d442591a6 0x1a3432b88df0d4e 0x15a2111c797136e) (w 0x1e5c1118a13136e 0x1abc46d42238f2a 0x155456f85eb09b7 0x21dc0d4880f08d2)))) (q (q (q (w 0x176c19188c706fa 0xab422f88c889c3 0x88c389885506aa 0x225c46588d50aa6) (w 0x88e18688e311ba 0x14ae0d38321163d 0x2374270822311c1 0x238c46983f5084a)) (q (w 0x21dc5b988e08447 0x14cc42a81a30e26 0x234c21288dd0446 0xdf4608422391c6) (w 0xc8c27088c70a66 0x20cc11184e511c2 0x238c46e84250a56 0x70a111c3f511a6))) (q (q (w 0x22721fac02d01ba 0x41c41a4425821e 0x2752083c8fd09ca 0x2b5c1e284d50966) (w 0x15a627288fc89c3 0x1a162d585ad1709 0x2272389c09104fd 0x1cee4798019002a)) (q (w 0x2c523d1c45b1021 0x3c39d4ae18a46 0x2d362ab88ee8e77 0x9fa5b9c6290501) (w 0x4542124b918522 0x25c228442589ae 0x2abc1008282972b 0xa0454a8282955f))))) (q (q (q (q (w 0x2ebe120827c9757 0x2f9627a8be509f1 0x23fa608c5dd0c5d 0x26dc3444c518d42) (w 0x15642f48c0698cf 0x1fb450989fd0d76 0x27c2274c078fca 0x31ae213841698d3)) (q (w 0x2272638c62d11f1 0x1e5a63ac16702c6 0x31ee01c855707b6 0x162a39dc8f30e75) (w 0x8024e3c68f138e 0x14cc42b4c7d842e 0x9f2643c1a30aaa 0xd7439d4c8983de))) (q (q (w 0x116c4774c8b86be 0x23c3d14c8d9022 0x20423d1c8c713ea 0x8a2647c8f908ba) (w 0x7a419d87bf0e4e 0x108c02183770c72 0x142436086bf04aa 0x1b943c28a130316)) (q (w 0x1e7c3c987950e0e 0xd540a78b150aa6 0x1ab447686a711f6 0x1abc47286a111fe) (w 0x12dc33c41e991ee 0x9560f082828453 0x213a3dfc4f30371 0x2342274c9186aa)))) (q (q (q (w 0x28ac55c408d878a 0x98c0384a2b88d2 0x1a5a649c62f0866 0x2fec5714be397c6) (w 0x1f5431e4bfb95ba 0x325e16e82be992b 0x13523b4c6ed0ed1 0x15c264cc4cf07ea)) (q (w 0x71a64dc59d0d5a 0x296264ec0db004e 0x18fa64fc1d30522 0x18a413f47d58faa) (w 0x328e196800e9943 0x18c4652c9e308fd 0x109c23f4ca78536 0x271608789c49953))) (q (q (w 0x2b5c655cc4909a9 0x10142434cad878a 0x32c606d81c6995f 0x2abc10081d30481) (w 0x2abc02e8cb39756 0x31ae635844e996b 0xc8c27e4cb788de 0x135265cc13d075a)) (q (w 0x11bc5efc44f17be 0xf2265dc3c515ae 0x135c2698cbd87be 0x33061c3827a997f) (w 0x2eaa661c5b718f9 0x7dc1844cc583ea 0x7140e18282998f 0xe4c1ca846e9993))))))))) (q (q (q (q (q (q (q (q (w 0x27c08a8cba9997 0x105c65c83069977 0x32ce1df85e51966 0x18410083c308dd) (w 0x27c140827f042a 0xf0c0308aae9973 0x22a2666c44f089a 0x7f2667c115021e)) (q (w 0x33462ca859d042e 0x1352669c5a112b9 0x33561e28ad70966 0x1672549c1691525) (w 0xf0c6684cd78786 0x336e160830699b3 0x2f6c0ff81d5042a 0x337e65584d699bb))) (q (q (w 0x1566561854b0ab1 0x167c32a88af0c39 0x25ea457c69d0d36 0x15bc2f34ce194be) (w 0x1c9c3744ce38d4e 0xe2c3b083ba8e4f 0x15f460b896e8777 0x2f7c58647618af6)) (q (w 0x11325efc3c3158e 0x15cc5434ce5880a 0xa7c6064ce78722 0xfa41f084d499d3) (w 0x145c5668bda99d7 0xac65e4ced8d52 0x2f6a65ec4d709a6 0x272a677ccdd0052)))) (q (q (q (w 0xac2ce4cf18cb6 0x128c2b84cf38052 0x33de07184d299eb 0xf0c5868cf50b39) (w 0x33e60d1854899eb 0x30fa67dc4fd09a5 0x1a6261fc3a713ca 0x114c30f4cfd8cfa)) (q (w 0xc140898cb099ff 0x29fc35e4d018612 0x1fe41f0844e94ff 0x84c54b447188e2) (w 0x44c0ff81d503a6 0x1a32681c307060a 0x341632b84e5180e 0x1b7e32b84e50dbd))) (q (q (w 0x2b6260aca631829 0x9a400a4ad983c2 0x34262f586bc9a0f 0x2a1a685c6530d65) (w 0x622686c06700d2 0x18fa687c14901d2 0x20c4044d118aca 0x1f440c40838102)) (q (w 0x188203ec0831102 0xcf41c4408388ba 0x311e22c8c469a27 0x34561bf837b10f1) (w 0x10f268bc5330aa5 0x2d0c2844d1988b2 0x6d44844d1b8a46 0x1b643954d1d906e))))) (q (q (q (q (w 0x3c3a8472b844a 0x3a68fc979002a 0x1f0a690c293051e 0x902691c293051e) (w 0x3c4504d2584b6 0x2282693c90d002a 0x23b2694c89d06ea 0x21e2695c90706ea)) (q (w 0xdec5b549ff93fe 0x14243b7843c96d7 0x34b61fb845d0edf 0x3c0e281c304f9) (w 0x2222697c1df002a 0x8d400a827f0126 0x34ce0d388889a63 0x69c3a64d35801e))) (q (q (w 0x1cec1be8d351a62 0x34c469980189a63 0x1f6a698c73b06fa 0x33dc15f47db93fa) (w 0x28a67bc34d0d56 0x80402b874d1896 0x33dc13f827d0052 0x15c5c74d338456)) (q (w 0x8ac5c7c27f04fa 0x134a69ac37d11d2 0x33dc69a8d3781c2 0x4dc0d9813d1a66) (w 0x34c41af822b034e 0xc9e19583270642 0xc840d38d150a55 0xde44724327864e)))) (q (q (q (w 0x64693432b86fa 0xcac0d389fe8a57 0xc9e190832719ef 0x2c7a698c3f71a35) (w 0x1aac15f4b1f9a2a 0xe1c19342bf869a 0xcae19589fe864f 0x1292697c0191a5d)) (q (w 0x1d32699c50f096a 0x34d6444800f002a 0x2b0c4ebc9d70879 0x34d269cc45d07ee) (w 0x26d269ac8890032 0x1aac4488a4f151a 0x2ae24dac8930d5e 0x1a2a401c3f71006))) (q (q (w 0x29fc3454a919522 0x34ee1488b8e94ff 0x34f613e82fb0699 0x29fe2f585a114fd) (w 0x18b4318842f14f9 0x35061a0827c9a7f 0x350e1fb845b1a35 0xa0411680990389)) (q (w 0x350a6a2c29104fa 0x26f43464d47829e 0xa404f81fe9a93 0x35361ab89ca9a97) (w 0x2d9e22d83f716cd 0x353e10c821504f9 0x2eaa6a8c9ab0b11 0x2d9a6a9c283045e)))))) (q (q (q (q (q (w 0x253c4c88d558a46 0x327a6abc95f10e2 0x122458a4d598c12 0x116c23489489ab7) (w 0x148429188709abb 0x21646a189069abf 0x358648889051026 0x358e0a0816702d2)) (q (w 0x5040b181651ac1 0x22846a18a209ac3 0x743ad88a70eae 0x35860a08d631ac2) (w 0x24240b381631159 0x35963e586209ac7 0x359e0ed860314b1 0xab26b4cb091979))) (q (q (w 0x204c6b5c9d90a66 0x24646b18913122a 0x242c44f891710b2 0x1a8411183771202) (w 0x6ac0d4862d0d4e 0x96412f85910646 0x55411e8243139a 0x38426984d909ae)) (q (w 0x45c50f80df0616 0x32cc5348ad2847b 0xc8c0d58a5909fa 0x7dc1e48273042a) (w 0x76c1ef81170616 0x13f2121c1a904be 0xc640d58d2f075e 0x8f413982430646)))) (q (q (q (w 0x135c26983df02ca 0xc2c10a819901c2 0x45c1938a1f01be 0x90e1c3827e847b) (w 0xddc6b14cb3847a 0x350c6024d6d91a6 0x2154467880f0446 0xa1c6414d6f91a2)) (q (w 0xddc40989131ae3 0x17a46b68d739ade 0x11fc03982690c62 0x13f41d783ad0032) (w 0x6ac1c381a90706 0x31342c883230632 0x5041938cb3139a 0xc2c10a816502aa))) (q (q (w 0x134c1ef84d901be 0x45c50f80e109ae 0x7dc0524155847a 0x2c346a5423d997a) (w 0x5560cc8154989b 0x11fc69d83c31399 0xebc1d68a69002a 0x1212659c05d0026)) (q (w 0x7fa652cac7194a 0x135433f8ca504fe 0x12cc27e4ca593ca 0x32964f28ca51a97) (w 0x217c6bac5a1188d 0x35de437886710d6 0x24f44ac8d7512a9 0x35d66bb8ae112ba))))) (q (q (q (q (w 0xddc4688ae110a9 0x9fc6b686a71ac2 0x131c259844b094a 0x55c009814109b2) (w 0x854652848902d2 0x45c02b805d00be 0x1394570444b864e 0x20dc42c8907122e)) (q (w 0x2b1c3188d6f06ee 0x6ac0a089cd1ada 0x45c26a867f0352 0x168422c894c9adf) (w 0x1eac3c9858b0aaa 0x35e6283878b0f0a 0x35ee43784e51059 0x20f26bcc5231af1))) (q (q (w 0x35ba6bec95d09ca 0x1224652844b04fe 0x55c02f805d064e 0xc8c17d821502d2) (w 0x15c0d483870356 0x32fa225c11702aa 0x329608b81f715a6 0x35b456386311ae5)) (q (w 0x9a42f48ca5139a 0x13f41d78cb3002a 0x135c26c83df0cfe 0x6a41c1844b09a6) (w 0xc8c18c81ab070e 0x2894193821505f6 0x55c02f805d0282 0x55402b816900a6)))) (q (q (q (w 0x350c46d444b822e 0x2154467880f1967 0x1a9c6b0837711a2 0x5a40ab8d6d0282) (w 0x6a4009844b17b6 0x1f826b7c11702aa 0x24641f986610cc6 0x1824284868d0d1e)) (q (w 0x1e5c4898785136e 0x9a42a98aa50f26 0x24442728523048a 0x243c40989171a4e) (w 0x227c41b8859120e 0xc9c18689011216 0x238c2298bd49ae7 0x2a9446e86091622))) (q (q (w 0x9a429184e50bd2 0x2154419880f11b2 0xddc45c88e111a2 0x35bc56386a71ae6) (w 0x6a41c181ab1ada 0xc34191831f070e 0x17c02e8141064e 0x15c0b4805302ae)) (q (w 0xb5c0aa801317b6 0x330408b844b0616 0x55402b805d0896 0x112e22e8b0a82ab) (w 0x2d9c52c86031221 0x242422585231226 0x6419181ab122e 0x20dc4868075061a))))))) (q (q (q (q (q (q (w 0x23c4098905064e 0x1284483890f10b2 0x38c1858277042a 0x24c50f809f197a) (w 0x2a960aa89dd022e 0x18c2660cceb0b8d 0xc645524d6d950a 0x28ce22d8a32954b)) (q (w 0x28cc6b7c1ab1211 0x134c26b84d90766 0x1d40fb830b01c6 0x204c04f8905022e) (w 0x2c526b9c9dd011e 0x2428f870302a2 0x28bc21e83f915ee 0x28cc3c983b9076a))) (q (q (w 0x179a28fc45b0aae 0x148448889190c0a 0x104c2c685550aca 0xe9c56287930032) (w 0xf243bb8a2f063a 0x13545ba89170766 0x116c28f84d909ca 0x24240f0821504f2)) (q (w 0x241c2b789150616 0x128c071817b034a 0x243c55284890942 0x24144098d73197a) (w 0x2434485889f106e 0x1d40c983271202 0x287c065809f011e 0x45c0aa89dd0126)))) (q (q (q (w 0x148c669858a834b 0x18c46bd88431362 0x1e4c2aa81a30646 0x2dd43bb8a2f158a) (w 0x1d4193845b1466 0x13541d984a113ba 0x134c071830b03c2 0x1ea45ba451f822e)) (q (w 0x259c2d0845d0b16 0x258c191863112d6 0x78426a83b30a3e 0x45c26980e30616) (w 0x253458589488a3f 0x283c19186311aba 0xc3428f883b128a 0x35e228fc9dd064e))) (q (q (w 0x18c44038825029e 0x206c41081a30646 0x2f14675851f103a 0x7840fb82770792) (w 0x128407183b30616 0x134c26a8c350912 0x287c04f808f04d6 0x147e08b89dd0126)) (q (w 0x206c3bbc14f15c1 0x1aca3d4c4890942 0x105620a8aa58a36 0x12f425d8cd38d9a) (w 0xaf412f822f075a 0xf7c185827d09fa 0x643d484d7047a 0xc7c1c38383100e))))) (q (q (q (q (w 0x207c0d183230632 0x27c0478327103a 0x45c4ee8093143e 0x5540d2851f09b2) (w 0x97c1178cd28f53 0x6413e83ad0976 0xe1c1c18aa709fa 0x28cc4a18323063e)) (q (w 0x38c26b83b307be 0x7dc18582d7057a 0x20f2669c4d9064e 0x282c4ac89550896) (w 0x35d46bb814f12ba 0x1cc00c82690bd2 0x68c18c83830c62 0xe9c1d58327061a))) (q (q (w 0xc9c27e8cc11376 0x126c250848909b2 0x32f4071830b042a 0x9dc191811713ba) (w 0x32f4071830b04f2 0x9ac08b807519a6 0x2774049809f011e 0x17a422e8a6e99a7)) (q (w 0x1cc318826912ce 0x26ec18583a704f2 0x330424d80e309fa 0x1364193830d197a) (w 0x64191896b127e 0x29be18f89610632 0x35ce1d6847f0c5d 0xf7c2cb84fd0b92)))) (q (q (q (w 0x97c11784d70ae2 0xc2c13e82bd01c6 0xe0c00c8a6f03ee 0xc8c18c831f070e) (w 0x1ea466989610346 0x23c51283270a3e 0x27740498a1f013e 0x6ac0d2811702aa)) (q (w 0x234c2728776834b 0x238446888551066 0x1394519451f86ee 0x204c48b89090eef) (w 0x147c3d4c837120a 0xb040e3849f012a 0x29be244807501c6 0x203c46987771439))) (q (q (w 0x1ea41bb88e11066 0x29bc4e683c3014a 0x289426984d50766 0x147a50ec075022e) (w 0x296c58684a10912 0x2a246784a6f86ee 0x236c46f848f07e2 0x18141e8849f11ba)) (q (w 0x1a3c346851f0c12 0x26dc24488e3087a 0x1e5c26b8bd5145e 0x155c1d985e90f26) (w 0x16422d8a3304d2 0xc3405288cf00a2 0x225c46588d500ea 0xc9c419885511c2)))))) (q (q (q (q (q (w 0x9141bb88d3101e 0x334e2348b0a8c0b 0x11143188cf191ba 0x330446c80e309ae) (w 0x181452d8a6f139a 0x2384419880f11a6 0xc9c18683771172 0xc7c18c8323022e)) (q (w 0x29be22284d68c0b 0x25450f863101c6 0x35544834d75822e 0x9a4301849f1222) (w 0x14402c801519de 0x2944828cbd0026 0x243c66989131aea 0x1d408b89cd1982))) (q (q (w 0x35d648b8813121a 0x135c58683b30f51 0x1b3435185469aef 0x123c32a83fb1232) (w 0x1e5c2f489b70d1a 0x298c48989d91ae2 0x12cc27e83a70796 0x245c4848d751aee)) (q (w 0x20dc464881310b2 0x1814480890b113e 0x6a41c18a1d09b2 0xc6418f81ab070e) (w 0x1d40d281a30646 0xc9c186815513ba 0x19442ce4155822e 0x7ec58483c70616)))) (q (q (q (w 0x696006811717ba 0x2b3464c84b3160d 0x24340058a250062 0xecc0408a32878f) (w 0x193c56b84d7120a 0xc2c5ed8d451192 0x13946698913078e 0x6a469389091026)) (q (w 0x330418c81ab070e 0x3408b8a25061a 0x243c48b8327106e 0xa020d2c155034a) (w 0x127c28f43c78132 0x33b40bb46058912 0x181456b8d69033e 0x68c0d58387078e))) (q (q (w 0x2f6c0058327034a 0x5540068117063e 0x236467888d2878f 0x19464708833101e) (w 0x6940d185170a3d 0x2b340cf81ab0912 0xc9c1e381f50052 0xc8c0aa831f022e)) (q (w 0x6961c3828082ab 0x34a21e3c6d10f25 0x69428fc0990126 0xdd439d41a582aa) (w 0x4c6a946d19a4e 0x15c432680e4943b 0x13ac34a859701ee 0x6c00684d3197e))))) (q (q (q (q (w 0x23bc5b3881081ef 0x204a584c8f711d6 0x2414484891116ce 0x2162676cb0906ea) (w 0x215a678c9090a46 0x33c41ba88ef0a46 0x3dc2508d2b19da 0x287403a809f0332)) (q (w 0x8bc0d181a90356 0x43c0aa8329064e 0xdd448640f7834a 0x9f250ec0190e76) (w 0x69450e828f01ee 0x3de0aa8329065a 0x135c26c83b31465 0x148c5a241a589a6))) (q (q (w 0x12242508d2b029e 0x215c47787a3034a 0x1d408781a30356 0x20445a2c37513ea) (w 0xdd4135827f011e 0x33b428f827e99db 0xdd439d828f19db 0x349e0aa8329065a)) (q (w 0x2b340cf851702ed 0x23aa6a9c1c5005a 0x34ac5ef8d699a8e 0x3408789c50402) (w 0x215c40888ef1aa6 0x23dc0d181a90356 0x349c1168279045e 0xdd447988e90e76)))) (q (q (q (w 0x3dc0aa8329065a 0x2f7c1178d60938b 0x2874100827f033e 0x349e486800d021e) (w 0x1b4413f822d1aa5 0x6a40d589091a4e 0x240c0d1832d0652 0x27140aa838701ee)) (q (w 0x158c17a86429a4f 0xfe41f785951072 0x10f426c8695098e 0x1bfc5178a7516ea) (w 0x148c2aa879f0f26 0x12842518d2b122a 0x241422d81a50912 0x147c0cd81990402))) (q (q (w 0x349c03a8099013e 0x6ac42c88131212 0xcb418681a30352 0x227c485890101ee) (w 0x27144728327106e 0xddc47240f782aa 0x55407b8b6b0bb6 0x131e517843c81ef)) (q (w 0x18b24e2c3f713ad 0x1d40d24b758bfe 0x26413f4d2784fe 0x27e65a289f89aa7) (w 0x20441c38d5304fe 0xdd41bb88c70352 0xddc4fc4d5382aa 0x27e61ba81a91022)))))))) (q (q (q (q (q (q (q (w 0x23ec1aa85330dbd 0xdd435186a911fe 0x17a43428c708dbf 0x239c1aa86630d82) (w 0x167c1ba889b11e2 0x2c65c8d6898e3 0x23fc350824111ee 0x1a3c34684ab18e2)) (q (w 0x1e543cb8a13136e 0x53c2918ae10aa6 0xe1c53886df1a56 0x23bc27281a310ae) (w 0x231c0d488110356 0x20d407b88fd06ee 0xc340aa8375064e 0x85410046df9aa6))) (q (q (w 0x31c613f827d0132 0x195c2cf8b751231 0x1e5c4db8a8b0d1e 0x2414120845b0aae) (w 0x13945b5809f0126 0x2c2ee82409aa7 0x35a610a820114b2 0x354c12086a71229)) (q (w 0x244c6b482810126 0x29c4186890f19a6 0x245c1938837121a 0x16726a9c8e516d6) (w 0x1ea412083b30bc6 0x1d404f809304f2 0x241422d89fa9ad3 0x245456385230cae)))) (q (q (q (w 0x1a9c2f28d2b1232 0x35d647286ad0d42 0x175c2ea85f519cd 0x4c41f880e9006a) (w 0x29ac41c812f15ea 0x155c3cf87930dfe 0x67c48280f908b6 0x90401f805d1972)) (q (w 0x68c42c8d751222 0x8540fc8331058a 0x8846a98d690502 0x242c4808a71061a) (w 0x5544728b6b113e 0x245c272854f0156 0xc9c36f883701ee 0x17d6080883887e3))) (q (q (w 0x21641fc83ef15ee 0xf2c5448cf10a0a 0x68c37f8785136e 0x1e5c27e89151a56) (w 0x128c250879f0f26 0x13542ab84890936 0x43c1d9845b1a4e 0x147c3d489050196)) (q (w 0xfc413f8075013e 0x227c4858901061a 0x2ac0aa88e516d6 0x3dc48b84e50a9e) (w 0xfc619386df106e 0x17b42f78a891395 0x1a8434f8911122a 0x2a2c24783fb1232))))) (q (q (q (q (w 0x1e5c37089b708c6 0xb144ec8c830f32 0x86414d83311226 0x240418683f1050a) (w 0x23945b5889f1216 0x3dc48b84e502aa 0x3de19386df106e 0x10f21f8c3f70871)) (q (w 0x3dc6b7446387ee 0x128c65f40f78dbe 0x3dc0d488128f53 0x24c00e40f78dbe) (w 0x7236fc099011e 0x8d41214a898352 0x1b7c07b81151512 0x2b340188caa9513))) (q (q (w 0x32ae22c8d3096d7 0x67c1c3834b04fd 0x1b7e07b86df1512 0xfdc2a98a310881) (w 0x206c1d984d90a52 0x135c269882b1046 0x38c35286af0d62 0x2af42694a89869a)) (q (w 0x16741d98440957b 0x15943c588210ef2 0x2af424487bb0a0a 0x209c2b8852907ee) (w 0x1aac1a3882b1036 0x6c19386a50d62 0x1eee4118221100e 0xfdc2a987bd0bad)))) (q (q (q (w 0x8dc3dd47bd8a46 0x201c40e8a8904f2 0x20640d183830356 0x67c03a809f011e) (w 0x3dc36f8163021e 0x45404c819e8dbf 0x25a46aa894a8f77 0x174a544c95b10da)) (q (w 0x334c535895914ee 0x155441e895d0f26 0x116c193830d16ce 0xc9c1a38abc9973) (w 0x8d43dd81c5021e 0x334c4c54d2781ee 0x26044c7884512ca 0x17ac32b89949aa7))) (q (q (w 0x2d9a6b4c5d30c7a 0x25144338d758a52 0x29d46b4856512aa 0x35742ab879314d6) (w 0x15945824d699aae 0x24fc4b1895114ce 0x354c5448d69160b 0xc3426c84fd14c6)) (q (w 0x26bc4a64d77864e 0x14cc2f58cb91656 0x210c6bd89b10aca 0x2c146ab8d5d1ad2) (w 0xecc4f58d531512 0x8742cb8d7709aa 0xc3419881ab03ae 0x210e07b86a5064e)))))) (q (q (q (q (q (w 0x250c4a98d7510c9 0x26be6ab832d0032 0x32e64b0832d0031 0xcb44d789730031) (w 0x43c42181ab1972 0x2c22421c0f70d4a 0x23b447f88ef0a66 0x195c6a449af90ae)) (q (w 0x20ec4a68b0989ca 0xc9c186852116ce 0x185630a878a9aa7 0xfdc2ce85050766) (w 0x354c49f8a67160a 0x35a632b89fa960b 0x25446bac53308b6 0x2184505883d12ba))) (q (q (w 0x2c1603a8327160a 0x2a226bbcd5712d9 0x27ea544c075160a 0x195c4b2845b0a66) (w 0x21a44c78845131a 0x26bc6bb8a89128e 0x1a9442183290356 0x1b7c055826b064e)) (q (w 0x1ac411b822b0442 0x9d404f807501ee 0x67c13c830b04f2 0x126c0718489021e) (w 0x71469384a30ae2 0x3dc11b82350f76 0x17ac317892e9087 0x17542f486a51276)))) (q (q (q (w 0x148c2aa879314d6 0x6ac491847f08b6 0xe8c1d080ab070e 0x332c48e83f710ba) (w 0x45c50f485d923e 0x210c42e892a9513 0x1ac411b82210dbe 0x7d4185484381ee)) (q (w 0x2c161948ca290bb 0x23aa651c45d12cd 0x215c47688f71a86 0xd2c4214d2791de) (w 0x90a421c1a301ee 0x7d413d42438126 0x35e608b8a1f0132 0x2b843b783f712c9))) (q (q (w 0x148458a4d7f8a52 0x217a6c0c86310e2 0x360e49f893d15c2 0x36161a682d7057d) (w 0xe0c6bc827f0332 0x3dc4218243070e 0x117458389668487 0x6946bf8cb912c2)) (q (w 0x35dc00d8d831b02 0x35e626984eb09b2 0xfdc5838ca30edd 0x259465c896114ce) (w 0x134c275801b034a 0x1ba408086ce9947 0xa2c1ab82f91aff 0x1564515874307fa))))) (q (q (q (q (w 0x35744a4879f1a36 0x148c4f182450aa6 0x217c4a38be10032 0x250c4a0883b141e) (w 0x35e41c78ca3114a 0x32c00d826b061a 0x1a944d78d770552 0x1d4357809f0356)) (q (w 0x2ac0d186b1033e 0x134c26c81e10dbe 0x43c07184d70b22 0x31c4644833104fa) (w 0xae419382d7070e 0x210c0b18383069a 0x20e2651c24301ee 0x1bfc14583571afe))) (q (q (w 0x25243cf85591456 0x278c12285531aba 0x64291814d0832 0x283c42f894717c2) (w 0x250c48d89411076 0x6c135830d114a 0x1a944d78d770196 0x1d4357809f0356)) (q (w 0x2ac0d186b1033e 0x164426984d90dbe 0x9f408780e309ae 0xe1c6388c890662) (w 0xd3415c832705ae 0x3dc42181630706 0x2bfa2accca30486 0x1edc50985051802)))) (q (q (q (w 0x259c3ba85eb146a 0x299c1fb8b070882 0x259465c896112d2 0x1aac00d8559034a) (w 0x27c0d586a51aee 0x1ac40d1819f00ea 0x16441d986df0d5e 0xcc4275827d09ae)) (q (w 0xb5c1c38c711912 0x38c26982b9064e 0xe0c0878163069a 0x156612180f71086) (w 0x156450581a512a1 0x6ac1a686b101c6 0x210c36f826b0706 0x3dc0b1819f00ea))) (q (q (w 0x305a121c243021e 0x287a2accc4b0d2a 0xc2a36fc0590056 0x59c1a28a1f159a) (w 0x45c26b86df13ba 0x31340d0823c868b 0x2fc455e819f042a 0x3400981630572)) (q (w 0x2e220d0c117068a 0xca4191873b06f6 0x2044d7423d865a 0x1b7e35584a4868b) (w 0x210e1a680e3057d 0x23fc47c85eb1ae1 0xdec40888f711de 0x1a944f188a58446))))))) (q (q (q (q (q (w 0x136434a8be10d5e 0x8f40ed832301ee 0x6ac0d483870486 0x324c1d8491b872e) (w 0x309c222844715c6 0x29466c867d0a92 0x13540cf85710d4a 0x34087849b0946)) (q (w 0xac0cf4447872e 0x71408a84d5135f 0x8cc12f8231088e 0x111e1cb81db1086) (w 0xdec408834511d5 0x215465988d2868b 0x282e40788d1119e 0x282c1bd8d271021))) (q (q (w 0x73c1e28a0f8d5e 0x65c0b3816309aa 0x3dc48d84470282 0x90c11e83290646) (w 0xe5c0d583830352 0x67a223c0f70d62 0x26ba48dccb1014a 0x15943de49af822a)) (q (w 0x1d443ad8a65123a 0x333c0e28757115a 0x97c118874f0c5a 0xafc0fe859b0442) (w 0x4540cd84d90d2a 0xcb426b84cf021e 0x1abc35881ab070e 0x6a41c184470d56)))) (q (q (q (w 0x90c1918329047a 0x43c55e47bd81ee 0x8c41a381c51457 0x1a5458388a4957b) (w 0x43c26984d909d6 0xe4c4d78abd057e 0xc9c35286af0f7a 0x76c194832301ee)) (q (w 0x6a41c38243047a 0x1ef622381ab0706 0x28940e78ad7141d 0x5040cb816702c6) (w 0x6ac22386b10f7a 0x8f419180f70352 0x33ea11ec1a30486 0x111e1d383ad094a))) (q (q (w 0x24f44a38d531295 0x301a0d2cd77034a 0x20a4290868f0cae 0x694415881b104e) (w 0x69626984d9061a 0xfdc34787730881 0x259449f895112d6 0xecc2cb859f034a)) (q (w 0x134c26b8cbd09b2 0x28942b88075061a 0x1dce5bf8440834b 0x24fc4a88a6707ee) (w 0x1ddc4c747bd92ca 0x1dcc1fb8823108a 0x252c6a9894e8ee7 0x357c3b98819128e))))) (q (q (q (q (w 0x1ddc4ae4773864e 0x1dcc49e883d1036 0x12cc26a83b30f7a 0x183c0d28489094a) (w 0x1a943578269088e 0x1d4028809505f6 0x2774355834d0d62 0x45c50f81670462)) (q (w 0x8f407b832714e2 0xe0c0d483870346 0xdec47641a58356 0xc6400a477391a2) (w 0x22a44a98773063e 0x1dce12180f70d62 0xebc27e86df09a5 0xc6450f80150756))) (q (q (w 0x1b7e0d58117063e 0x1ef61a682d71085 0x334c26289eb11f1 0x20d447e88f508a2) (w 0xc341bd83451022 0x2be2262c549064e 0x131411189e314fa 0x75c10e82150b2e)) (q (w 0xc9c07883310cf6 0x88c68288de81e3 0xc3441988e311c2 0x171c2624843864e) (w 0x77417182e119b2 0xd144d380f103aa 0x67c35585711086 0x90c02c823b00c2)))) (q (q (w 0x1b7c0d581a9070e 0x357c193823d09fe 0x5c0d181a50ee6 0x59c6c280f702ce) (w 0xe0c3b984ff0dbe 0xc9c07b823d034a 0x22641bd889c81e3 0xb8e35588fa85c3)) (q (w 0x1e5c4db868d0cae 0x3c417043458aa6 0x6943b984ff0dbe 0x3dc1218327047a) (w 0x1e3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(18,125730867955240634914242567),(32,16617053857906804222867419894030376966),(39,124824321182498850242396171),(62,927828394320977935),(65,13577312602188029493265),(70,114363102011527),(80,62871780463815627778539664),(107,116560246309013),(120,9297992266501650956385),(122,15705358563),(123,12483764383),(131,74960116147105199498666038),(170,102266998022303),(173,707150362641645626),(176,3121499),(185,981886983952629915),(186,8412728724089973891266),(208,63475505445318146898780312),(210,833261049490849926),(221,10846928735012546469894),(223,282280554095039643588122443794),(225,873790146729820294),(226,873792345753075846),(227,873796743799586950),(228,124804368777350),(230,14905419600110310195234),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(244,450644028133974273053893771293),(254,819750800968704134),(255,1035923583082487942),(256,1035927981128999046),(264,127243279689435022388150280),(273,1135039062526509102),(274,10994520702001000833034),(275,10994736881380318609451),(276,1117027414004359348),(286,16711622815),(287,1053937981860438154),(288,1053944578930204810),(289,12416573599),(298,96218677100583),(299,130870204740245898366631948),(342,480499473734255572127530993747382554083357),(343,1026942225169916054),(351,56826413423925238221193362),(352,1089973376486105234),(353,1089973376620322962),(355,3936251688831021646868734085245998621891297314),(362,130870499888155476302905364),(368,819750799492071558),(369,102816551944246),(403,1515673),(405,12483739806),(418,3793261243840558659620945988616246),(439,851267201528725534),(448,1751932144508583966),(461,931039717331005828323848421453),(462,1522279351784644626),(463,14794739153262386675778),(477,30226244894692669781499910),(478,1468229558448218118),(483,1589830049271136298),(484,1035941177416278150),(493,127243279833567804797796360),(504,12322906976431257542726),(506,950366185211486346),(509,20771641895413477735266988153133924386),(511,12175256455500821782538),(512,12175328513094859710474),(520,1053962173398221003),(521,981897982156300426),(522,41875590789771370754909655534960590986),(523,1053962173263995018),(530,7748524323750460604470),(532,136904298832075),(536,1085489020191482032),(541,1013422079767593006),(547,614091407762758543865824854162),(549,299615645461932311582263681041),(559,102816015073326),(561,12322906976431257542670),(567,932356186829086879),(568,76171219020321291960393870),(583,13872496541112807530521),(585,111838108835827811588194388),(586,1801502528748806162),(590,73450656207258018903507091),(594,1089990970819895442),(600,126034796753829742013726740),(611,1860030631871332366),(621,102816015007790),(624,8412647649397116616839),(628,13577366650333239771216),(630,1026944424662892738),(636,9187505493132019597506),(637,9187505488733100589209),(655,6863008546770073567375),(661,8412553066109837049914),(663,851283146259751078),(671,136904768684215),(672,9335079445721964413122),(673,9335079443521531822237),(674,874042191437575412123404009518),(676,1135030266232520860),(677,3023201),(684,9187519004479986278547),(691,194620672491619),(692,9150404769024406110233),(693,282282369181081190045405478946),(694,1135043461982863572),(695,16242229475),(696,133056612294850),(728,931039717331005828323848421448),(729,13282196222757367775272),(730,13282196226605859799080),(732,9298244509318174605513),(738,1080992019110232232),(739,1117020816129196200),(740,1117024664621220008),(742,69293514628534381390676508779802746962),(749,1121498574213201966),(762,25577393810342749760629556947743772732714110763015),(766,1067481768574460076),(770,614091709994181905283565158459),(775,1135039063399416012),(776,1135039063399415980),(777,1080994218401956012),(778,1562792506373488654),(787,1058442130840871051),(808,5030631862445970800566977033601070),(819,13724918087124272185396),(820,13724936101522781667380),(828,1117027414004367540),(829,1135043461982863540),(830,1135041812513849524),(831,136355079839911),(832,1135043461982617780),(834,20771641885508748347590385332159676450),(871,14351864145614343323654),(872,6863008549519725232274),(873,14499438098204019736582),(874,14647012050793696149510),(875,127242025229758921382625287),(876,14942159955973048975366),(877,15089733908562725388294),(878,15089887040847405711394),(879,41210489897671482388342876316053422214),(880,3481969),(881,235851754471504),(882,3547451),(883,3121521),(884,14315123789751604543522),(885,14499591230488700059682),(886,14647165183078376472610),(889,3481873),(890,3514641),(891,3547409),(894,3514649),(895,3547417),(898,3514653),(899,3547421),(900,3121439),(903,12765709898993713274909),(904,3547423),(905,932341891634380945),(906,129359342613637189834522644),(907,1783457341900177438),(908,1801471740409659422),(909,14499591248083033849922),(910,1139547611231617208),(911,3186983),(913,10883876259756947619846),(914,128452353245149422426865676),(915,11031603344631304355874),(917,1338782648789837784812605715595270),(918,3350827),(919,129661279064764051601571852),(923,3547439),(924,11252964273515818975266),(925,819754099772031030),(926,14757656497436332810258),(927,3187043),(928,3187015),(929,3547447),(930,14020088509750864994333),(932,12765561280206010277917),(933,14942313105852063088706),(934,711649014735487006),(935,1035908187906162790),(936,1089951383434608754),(937,1080944184179867760),(938,2028448957264014187361744988487686),(939,702641815480746012),(940,1116972981198831736),(941,1053922586415644778),(942,15052993570294320398402),(943,125903880405126),(944,15369625702),(946,1035943925054292115),(947,2150183031385254387290908018622474),(948,12212194965348715659298),(950,114363101438023),(951,27808651518889292021841934),(952,5111781311226121239412233716981960),(953,6826070013829415223386),(955,36573585067515687334977550),(956,3481935),(957,3514703),(958,282280555201983913344918634514),(961,5111781311226121239412233716990152),(962,3383643),(963,2535566147130842995796227769155598),(966,3514715),(968,34156139369251542462447686),(973,4169432588351825379376),(974,102266259562542),(976,16309297326),(977,55011991501149145550733358),(978,3023207),(980,8966153560996902494342),(981,3481959),(986,936862532081139847),(987,3416427),(989,96217939001479),(990,63777773802718251116216474),(991,9187487474331503788176),(992,14610325769466728251436),(993,68915929865480813025755282),(997,202866405638224),(998,16617155289764583561958767352223170594),(1001,3121523),(1002,1616856045618741298),(1003,3449203),(1005,3039585),(1008,20106703344301110340738612848971055138),(1011,1562815598936522808),(1012,14094090311),(1016,977397129965658290),(1017,8634058125577939419334),(1019,1878069771338743868),(1020,9298244509318241714380),(1025,309519165923766794971609792538),(1030,4612172457219889520669),(1035,6752292044734167334958),(1048,684627416971264024),(1052,3122240455364105195389349438561857214248787978),(1057,41875712504037241296845570073082691630),(1065,14496194631),(1070,824256600088952967),(1082,104576695564619044209549341),(1100,783706608773414958),(1102,819735405792378934),(1104,837749804301860922),(1105,127007485771859),(1107,927821796849270862),(1108,981864992377716826),(1110,1008886590141939808),(1111,616559428347343398083389521968),(1112,37783212016548399215509552),(1114,69821886031617679107383342),(1116,810743601982406702),(1118,8043618171440365387911),(1120,828762948696793235),(1122,1135006073687965820),(1165,4178656753193337445729113929236614),(1170,1094475876803010707),(1171,1121529910160253075),(1177,623997044324487282064988283088),(1231,133605361385670),(1232,8264925050529462878257),(1233,1026942225639678146),(1234,113813010628689),(1235,113813011112078),(1236,14497235015),(1237,3383655),(1238,9150621011627119288416),(1239,109412078534791),(1240,9150666047626010296409),(1241,6420237140058287759494),(1242,5111781294902818201993253279285278),(1243,3449209),(1244,36574175475925936020848688),(1245,9150593986187708997784),(1246,207264452149336),(1247,4464580493530641137689),(1248,4464634536726706651192),(1249,13872496542763753201752),(1250,13614179061590926155790),(1251,36573843430029008950460454),(1252,5829819707767476854814),(1253,2028448957264014187371642338213922),(1254,8486326530506415587462),(1255,74962256293719262832951494),(1256,118761216139399),(1257,1026940026280878283),(1258,68916778559838786648817806),(1259,1661872248267030542),(1260,1585329197751664657),(1261,981898531575742554),(1262,100615985512590),(1263,134702658117778),(1264,936862535705477259),(1265,132506722082992),(1266,14027399318),(1267,309521583996834513706021339174),(1268,309521583996834513706558095408),(1270,1121528814205984944),(1271,1044962122311065775),(1272,3121505),(1273,209463475404880),(1274,6715330993791345016878),(1275,76168193357941247314985006),(1276,6863008537972906704955),(1277,36574286124867379909812249),(1278,3514721),(1279,102266796490782),(1280,2892123),(1281,1134987379708313724),(1282,12987516721075648593950),(1283,127007553347786),(1284,1040432131049119914),(1285,4746638510286148740834576698818586),(1286,67705712620638843091812430),(1288,792729753295634571),(1289,3416445),(1290,9187573042176412975271),(1291,8412539553661888675987),(1292,1135006074023149614),(1293,14315123807345938333762),(1294,6863008549519725232275),(1295,824241204979908742),(1296,842260551895662682),(1297,842269348257251467),(1298,1597590),(1299,932341340804694166),(1300,132503769120943),(1301,519990735886773940410557595795),(1302,129204293681198),(1303,3383631),(1304,2892111),(1305,3579064710502268674062),(1306,3416411),(1307,1135004421198839854),(1308,1292577078822649870),(1309,851281496925184166),(1310,12483674270),(1311,12349472829),(1312,1044962120432017583),(1313,1040432130981970062),(1314,15503745190),(1315,8892344067255361183910),(1316,13208413754460270542886),(1317,5030631862443535406965795980623902),(1318,1616854395612954672),(1319,8929278060856559296542),(1320,8634085096041432768608),(1321,842269899086741643),(1322,932347939015483531),(1323,1085495067303862445),(1324,74962293209726508034556072),(1325,932332543839166510),(1326,100617059377294),(1327,16711983288),(1328,842274297670189203),(1329,132505715417264),(1330,72543814295617704243101838),(1331,9298167939323382202461),(1332,1080987070167130256),(1333,3383659),(1334,36574175493949131160420408),(1335,945870834605670543),(1336,1116994424628682904),(1337,34156139382762341008801834),(1338,3383667),(1339,132506721845357),(1340,14497112214),(1341,3039601),(1342,1135037413930401964),(1343,309521584107542001946609549368),(1344,1697925786780926044),(1345,37783396497499936804012088),(1346,8892357587952331268290),(1347,2028404384168011861222355525255174),(1348,824246152782233734),(1349,13872496542762679066649),(1350,9298275992726473170974),(1351,3416435),(1352,36574286205938771480215602),(1353,8265127720761850642528),(1354,1053944579265749130),(1355,76169189653278357254930588),(1356,623994624443480996675914637468),(1357,9298244482926741102748),(1358,8892357580805304344770),(1359,87421510336535),(1360,14020088509751603503133),(1361,1589837195895308344),(1362,623994928445985477490598428826),(1363,1117027414004408500),(1364,797233351916126238),(1365,3481963),(1366,103915594293390),(1367,8486322025257252274310),(1368,103366375375017),(1369,1085491220020134095),(1370,129206845071506),(1371,1693481561116835896),(1372,14020088508102268911676),(1373,932336942758183047),(1375,8412728722990328021142),(1376,8412728721340859244694),(1377,13577366650333239574576),(1378,3449191),(1379,127007486197902),(1380,8412728729038447247554),(1381,123709756711120),(1382,14094229639),(1383,262466865186225991416331452422),(1384,13208386729563971436582),(1385,936862535503962271),(1386,113812742193227),(1387,115462613680263),(1388,100615380688935),(1389,986404327542407310),(1390,76171514204269013838266580),(1391,874060931337305936670510252112),(1392,3579078226249758515226),(1394,1058442130840731787),(1395,1085491219147604166),(1396,9298280542513307254996),(1397,14020088505352415838237),(1398,1058466322915647686),(1399,96218677125262),(1400,12765561280205473177629),(1401,828762948898046099),(1402,84629271881429188815798289),(1403,2028466290842674116885172300431366),(1404,132506990739625),(1405,29319845722925073020043278),(1406,34155733486843123370377230),(1407,13356005721448725102666),(1408,104576031414278396255133725),(1409,828762948696940713),(1410,1121521663957368967),(1411,596757225045783636285458874541),(1412,37783396492990289057087513),(1413,36574175471427284195803161),(1414,127007687565462),(1415,12765709902292852490266),(1416,114363102093451),(1417,3579082731499056414794),(1418,3579082731499056414746),(1419,1715933587683737680),(1420,3579064711052628934726),(1421,13577312604388730871887),(1422,1585333595798208537),(1423,12215238814),(1424,123709823844433),(1425,36574175471427834488602680),(1426,932332544376094859),(1427,9187577559523492823249),(1428,1661885444017373254),(1429,34156139369264188121284678),(1430,14497235079),(1431,115462614106247),(1432,132503769120937),(1433,8486475166888452751554),(1434,1121523865061089449),(1435,75264635363109006095425736),(1436,136904298954960),(1437,15101018286),(1438,15201062955129911443512),(1439,8486331036855090659496),(1440,1094473127419953198),(1441,190771777732688),(1442,460568706605680651093825404945),(1443,130307229155533),(1444,75264635367616453812125912),(1445,7158106903556895359110),(1446,12987516734269519691830),(1447,13208413754460270772294),(1448,950360688727310483),(1449,1661896989761962076),(1450,37783212016548400826384464),(1451,136901479940246),(1452,12483674269),(1453,226505905635408),(1454,8855486620552901755047),(1455,1711502556964683868),(1456,74961665912330613857763511),(1457,4464634540575601393744),(1458,75264118786709951224545474),(1459,32342344757422828875292686),(1460,29319845686895725909368849),(1461,8929206008213478195335),(1462,9297942706013082640430),(1463,127008090243279),(1464,1612380482799722594),(1465,8892380097151891718286),(1466,1139543212648366256),(1467,3039567),(1468,136905573990583),(1469,12322888955985366491143),(1470,2332724719933924086383570313297926),(1472,1504311682318065738),(1473,3121511),(1474,20771479616325677961960456857401491490),(1475,3023195),(1477,164715443065075300034506988143020549177378),(1478,12617908281),(1479,7158129430352400441490),(1480,1085463729074946190),(1481,616568194757086473871081144514),(1482,932356186829086859),(1483,74055303197146468678598736),(1484,136903694671989),(1485,12766119727110164136007),(1486,1139514621251878958),(1487,856755460460828792807674732618),(1488,100957333674368742474727496),(1489,114852565094406983399596124),(1490,1089990971088339142),(1491,1089998118048170185),(1492,132506655146185),(1493,8633913992245169733770),(1494,136904701657289),(1495,70729023428980979902234762),(1496,132506990485680),(1497,132506722107537),(1498,14496743495),(1499,139099898593326),(1500,13318999609771288756258),(1501,209463475404888),(1502,4612208489316382900253),(1503,127008761258150),(1504,127008090022023),(1505,828762947153215635),(1506,1089990971088314569),(1507,1094477526137757862),(1508,95668182712366),(1509,1585335794821365789),(1510,136904768422005),(1511,136901815623856),(1512,95668182302736),(1513,1589839395187032124),(1514,4612172460518827057181),(1515,95668182302748),(1516,8560329705972183711912),(1517,8929061901822569136274),(1518,73148535320217265558929543),(1519,1040456872140914830),(1520,1121521666105114818),(1521,76171514204269013838307544),(1522,616566986015765833424005963970),(1523,76171514204260216671240372),(1524,8597223185323644084374),(1525,1139547610493149365),(1526,2028384577127457100133599765872650),(1527,1585329197751697487),(1529,1121529912375042229),(1530,1135041812513849533),(1531,136904768684201),(1532,123709353738286),(1533,5111783787408652626005325860470984),(1534,209470991638620),(1535,139099898331182),(1537,3579082731499056349210),(1538,139099898724398),(1539,933479633895625436359083917400),(1540,128107601871049),(1541,111225787599529900205940815),(1542,102816686669997),(1543,73450729886136926427529384),(1544,1085496716772638891),(1545,1080992019110232241),(1546,596758736461362113949749231792),(1547,127558852821199),(1548,8560307177528148934702),(1549,1121515068766748853),(1550,9039931532844889342146),(1551,9187564044322335940742),(1552,1585329197751697425),(1553,1589832798117167152),(1554,4169450602750603296816),(1555,1089990971088298185),(1556,8264965589525796675728),(1557,1040446976536535187),(1558,14020088512500852293692),(1559,13288783955),(1560,69520023853914703256535174),(1561,111230362982076266950041708),(1562,133605159788691),(1563,9298244509318241714379),(1564,73753441132041179422449815),(1565,5111783787106199801156788100366530),(1566,1085466478122483758),(1567,1053962173465305238),(1568,1135040712935071945),(1569,5111783787106199801156788234608834),(1570,202866405605456),(1571,4169450606599229603919),(1572,1089990971155439762),(1573,127008090218643),(1575,74962256293719262833090758),(1576,129204831092790),(1577,84628054112583101765001223),(1578,1914091971288039504),(1579,1589832797848731696),(1580,4169432588351825117201),(1581,101167352037427),(1582,1139547609419415733),(1583,76473745654671820283650242),(1584,1121528813870399686),(1585,75264044999737504878420162),(1586,6863017558368650117166),(1587,1896081971361939544),(1588,936862535235526815),(1589,70730204160228680669446282),(1590,12617973809),(1591,12348530737),(1593,4612172460519363936285),(1594,6899902026121131114550),(1595,129204294139950),(1596,15772008606),(1597,257520847869472037016447426577),(1598,1049465169229701254),(1599,1135041812513890484),(1600,76171514204269013099806900),(1601,4169450602750334599185),(1602,1121523863249158325),(1603,106392187457071264389791798),(1604,1040428282691272873),(1605,851283146125410358),(1606,8264961079324334219318),(1607,8855256889683039871030),(1608,5829873757557658968094),(1610,1616856045618741330),(1611,1103514961828012178),(1612,972886384183664778),(1613,8929264583599157952678),(1614,873796744135172234),(1615,74962293209726508034547885),(1616,8892380097151891751054),(1618,519997688095788536903660462214),(1619,72846340929951188659855504),(1620,8265082710607321956496),(1621,34156102444244244965335066),(1622,8929206030203710750855),(1623,594278926414552330732674613387),(1624,873796744135131270),(1626,579425458483194356600140841094),(1627,579421832480570821402724253834),(1629,1026934526239301767),(1631,1035943376841785478),(1632,1117020816128934038),(1633,9187564044322872811654),(1634,70729023460506175280332935),(1635,1040432681274695830),(1636,7158124910807975280774),(1637,113812541137055),(1638,62871780391758581818548358),(1639,981872140075745370),(1640,8523413684433464967302),(1641,36574175471427282584936465),(1642,117111881121927),(1643,127008761307302),(1645,73146875104243433853862034),(1646,599232499111764944048062873734),(1647,1089990969879871634),(1648,15369437304),(1649,1062978720112394410),(1650,936862535705018507),(1651,245127845437653925773738852358),(1652,132503702012077),(1653,15638012054),(1654,56221766019652839995072571),(1655,599232499111764944048062873743),(1656,8264979100320718872634),(1657,127008760782983),(1658,70730683775569647168045203),(1659,12483739801),(1660,1135030266232520863),(1662,76171514204269012764262580),(1663,1657439569421631536),(1664,7158165463547197513866),(1665,5111736728760132059917142681968796),(1667,4787213223945863495938016134922379),(1668,14020088509751939129404),(1669,623995532908922310801533386930),(1670,16616688715103144019930474951534026758),(1671,85837127803408787347546131),(1672,13651113095330943262770),(1673,842274297401966763),(1674,12215107631),(1675,1585335794821431325),(1676,12322934001327489499150),(1677,3579078221851175133210),(1678,102261024309272),(1679,8929034874177625145458),(1680,1026919682966675591),(1681,68915929865480813361356946),(1682,1053946229137170570),(1684,837769596048064646),(1685,119859251167322),(1686,279806791038781414018727944206),(1687,8412526042313250930856),(1688,32342344752913181934067738),(1689,1089992620019769490),(1690,810742502202261534),(1691,118757658902675),(1692,309519165923762284772831928334),(1693,72844938756707061037490322),(1694,465521978879489530049099808922),(1695,9298244509318241452204),(1696,851283145722814630),(1697,32342344752912628822786065),(1698,72844938756707060769087634),(1699,32342344752912630836076561),(1700,4464634536726975152184),(1701,9150593986187641815192),(1702,170157800514327138535910292742315400511517),(1703,101716571013289),(1704,1860043827621675046),(1705,41210246503786342014812086322587639822),(1706,32342344752912628822712334),(1707,5111746641952664434988736571383822),(1708,76473708761179824573505709),(1709,7784962898852928225306),(1710,1080977166776803345),(1711,1134992874514653275),(1712,4746593926611233867846538387791930),(1713,8264857502583775559738),(1714,4169432588352093814832),(1715,74962293205222904917500072),(1716,309521584070576447957271765017),(1717,170161290366662387679810123562814340833297),(1718,72846340947976033335263408),(1719,102265252479034),(1721,596758433824011280628315455632),(1722,2535600816706162203105429503025169),(1725,9150287705671201398812),(1726,9150566928848098377817)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1864930,get4 s1864930 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1864930 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1316469837b11dd 0x1b7c26286a501e1 0xc9c0d2877309fe 0x6ac11e824301ee) (w 0x14cc272834481e3 0x20d442b88fd11fe 0x696193830d06f6 0x215447185331085)) (q (w 0x126c61f84fc868b 0x273451586b11896 0x43c0b182b90d5e 0x13140d283448937) (w 0x29435286ab0936 0x4c0b1810f033e 0x90c07b832701e2 0x6a41c381a3047a))) (q (q (w 0x15142a940a58356 0x238c470853309ca 0xc9c186883310aa 0x68c11e824301ee) (w 0xd165c3850681e3 0x357c430853312bd 0x15160408d528937 0x263c414899d1332)) (q (w 0x195c4c646df92ba 0x126c0408b671aae 0x20ac32b88268ee7 0x355c32b895a90c3) (w 0x1dce43080810ee6 0x212442685451009 0x3524272883d108a 0xc9c18686df0ee6)))) (q (q (q (w 0x2c244a745458936 0x151441d894b129a 0xc3435786b10936 0x3c435581a9064e) (w 0x151607b823d0346 0x33544ee816b0949 0x1aac2a28ad70136 0x8f407b80f1034a)) (q (w 0x29408a800d0346 0x69635880f681e3 0xaa43c487d70c81 0xc40a0830b0a0e) (w 0x129425984d5135e 0x151608a800d0912 0x9a434685e91501 0x151459681a109b2))) (q (q (w 0x111c4a88a6700e6 0x3c4b48657034a 0x131418f83190d56 0x3c44b0896b12da) (w 0x90c07b8327061a 0x6a41c381a3047a 0x3400581ab0706 0x151a052c0a5022a)) (q (w 0x1a9405240f18976 0x2a2417040a581ee 0x6963558cde8343 0x237211ec6af047d) (w 0xafa170c8f906f6 0x14222a2c34d01b6 0x29458f45478c2a 0x1b7e34c88fc8c2b))))) (q (q (q (q (w 0x1f3c21f83d10c41 0x2fc37886f5145e 0x2042378c45d0072 0xa0a3b9c80f06f6) (w 0xa4c0ef434b8696 0x229615b834c90c3 0x26be44e837d0e99 0x273669a837d0e75)) (q (w 0x27ae1fb845d14e5 0x283e1d383a90a99 0x23ba515c49b14cd 0x223a533c88506fa) (w 0x3522539c8f906fa 0x224c44884e5151a 0x2af635888ec9513 0x1a1462b4ae38a52))) (q (q (w 0x2ef464189d90cc2 0x1abc446468588d2 0x9f411b8d3e96ff 0x2e262728c82970f) (w 0x2fc62698b2d0235 0xa540f6808b04f5 0x30065618b7e852b 0x30fe013802d0501)) (q (w 0x313614b82911a69 0x1a6434d83e916b9 0xea45ae869c98e3 0x324e638867d097a) (w 0x824166841d0f99 0x1af435d861b049e 0xe9c242441d8c3a 0xeb423f44838906)))) (q (q (q (w 0x1ffc4fe8bee890b 0x328e2d0861c8f9b 0x16e2659c3630711 0x16e61d483a1150a) (w 0x2fda65cc3290d35 0xcb46594bf78b86 0x33565428560997b 0x2d262a08b490d99)) (q (w 0x2fdc69a86731971 0x337e1b486cc99b3 0x21fc27c85410c0e 0x317c66f4cfb9112) (w 0x317e348887f1112 0x337e51e83691451 0x181c31782a50f7d 0x150c4d184bb0762))) (q (q (w 0x1a4469a8cfb18be 0x222443f85c30b82 0xc6466f49a399b2 0x28a458f4c5f93fe) (w 0x142266cc2b105ae 0x1b0444a4cfb87ee 0x34162f4834f0d8e 0xc2404b809d1961)) (q (w 0x7dc693c281060a 0xccc43f89ff0646 0xddc43b83f71102 0xaf408880e49aa7) (w 0x2812072c0970e9a 0x113450a845309de 0x39c24480e5155a 0x1e144fe81890e92)))))) (q (q (q (q (q (w 0x20043fa87ff0e0e 0xccc27f8173029e 0x6e2072c1f502f6 0x11cc23a869b09f6) (w 0x223c32a862f08da 0x3946828ab90d7e 0xfb41fb88811a4e 0x14a41aa817b1112)) (q (w 0x172c35a84ff0d66 0xe241998a3d10fe 0x157c44240e58646 0x114c32a8d1b0d36) (w 0x223c3fa862f0d7e 0x14242f485eb0f0a 0xd5419180e5101a 0x2dfa072c529029e))) (q (q (w 0x19545aa84fb8bd6 0x223c229869b0b3e 0x21fc2398c630d3a 0x2a145fd4a059112) (w 0x22243488b93142b 0x2e4e35a83e710fe 0x1a4c5c98a05152d 0x1ad43488a150cea)) (q (w 0x86c0e9887f1112 0x14a40bd83e70b8a 0x17ac4d48b2a940b 0x220c356888d149e) (w 0x1a442cf8453140a 0x2254239888f096e 0x21fc0ba866d0ce2 0x213a4d4c88b1112)))) (q (q (q (w 0x161a4d4c9a90362 0x341e44a05992a 0x12dc50ac4a5174a 0xf9c27f887f16ca) (w 0x17224d4c9a90d22 0x2a5e34a821d07d2 0x32425c9c5bf0b2d 0xdc4e54c638322)) (q (w 0x2442264c918072 0xc140458cb0992b 0x22326abc2810612 0x357e2f588830d5a) (w 0x27ce29989f30d7d 0x35c614e821b1a69 0xd04182827d163d 0x34d41b98217067e))) (q (q (w 0x35de34982e50d8a 0xea425b8b6f0b89 0x2dbc1df85c49af3 0x35e433e8647099e) (w 0x18bc4478bef1102 0x114c6bb81d304ce 0x1afc3ff89fd0aaa 0x6bc442884f0a66)) (q (w 0x19541a78d71036e 0x1a44362889505ca 0x302660485c49ae3 0x1aac43d8d531019) (w 0x1a9c44686a91106 0x354c1b5884e9aa7 0x1a9c44685eb04c2 0x30260e9888f1812))))) (q (q (q (q (w 0x16dc3178a9d1665 0x19b43238c091762 0x984133888910fe 0x302634886c5112a) (w 0x1b326a9c3231819 0xc121b8c54306e2 0x1a946948d778646 0x34a60ef81c70386)) (q (w 0x23fc3e789fd190d 0x1cec23486730c42 0xa4c14d828f11f2 0x20440d588ef050a) (w 0x1b141b94c878352 0xcac07b869b05ca 0x96c6764d798666 0x167c64383891af2))) (q (q (w 0x68c07b869b0d3a 0xcac1bb88c709b2 0x172207bc3750666 0x6ac4774c8787ce) (w 0x3dc47e84e519db 0xdd419988350656 0x76c1338a5881ef 0x192c07182c09af3)) (q (w 0xf9c5ae4d7f85ba 0x17126c0c56119aa 0x1202650c3e71942 0x15846c1c3a9075a) (w 0x70a56ecbe315ba 0x5e25f1c16502d2 0x2e3c02e81770346 0x134a0bcc39701c2)))) (q (q (q (w 0x5e46c2c4d9032e 0x1394191889282f3 0x6c40c788850712 0x5e60bc882f02e6) (w 0x225431085210689 0x2de429f86730b3e 0x221427284691126 0x5cc69a888f0362)) (q (w 0x63e0a084d9105e 0x148c2348b430e91 0xf221a2c86f12d6 0x12941d48a6915a6) (w 0x17c26984d50c9e 0x7dc0fa80df02ee 0x6ac0cb8309060e 0xa1426c818f0346))) (q (q (w 0xa3c1c3829b0526 0xccc1bc80f702f2 0x14843e5418f8156 0x19cc2cf88950c42) (w 0x11a44498b790a7e 0x223c0d8888509ca 0x361441781731a6a 0xa1426c818f0912)) (q (w 0x5e4147829b0526 0x5ce199837901ee 0x35fc2728b791051 0x65c6c2881d060e) (w 0xa6440288090356 0x13640bc838702e6 0x5ce07b83790666 0x134a0bcc3f71321))))))) (q (q (q (q (q (q (w 0x2de40c7c3071afe 0xb7418247cb8646 0x13943e5895c9687 0x20f40d5819712a2) (w 0xccc26c81731106 0xc220b9c0f706f2 0x287c6c2c1f50486 0x361e0cb816502d2)) (q (w 0x17402b8aef0371 0x464088874d02be 0x224c1918b79031e 0x2bbe26c84e51b0e) (w 0x5940b48d851061 0x2a4a6c3c82f032e 0x2bbc44281971b0a 0xf841d84a939b0e))) (q (q (w 0x2b2c287853b099e 0xa4c13d450f8ac2 0x143c5218ca103d6 0x4443a6805d00ae) (w 0x2de429f818f0232 0x143e444887f0646 0x17ac1d984531655 0x293c44684cf0ac2)) (q (w 0x1ab428b8513112a 0x223c35185a10d52 0x293c2c445138536 0xecc3e2899f1356) (w 0x22342f589e70c36 0x144c13f45178b42 0x17402b8a431116 0x34da289c1ab1126)))) (q (q (q (w 0x143c289816f0222 0x5cc54981ab0362 0x3dc1bc833309b2 0x5ce088874c82df) (w 0x2f6a287c4d3165a 0x12843a681f50232 0x223a289c50f093e 0x293c66a8a050b42)) (q (w 0x1a8c356850d151a 0x2f6c1d981f71116 0x224c444887f09aa 0x125c24485130026) (w 0x223a4cfc49f1122 0x158466a84530a2e 0x1a8c356850d112a 0x222c24b888910fe))) (q (q (w 0x1af228bc1e103ee 0x17ac62a47d38fa6 0x114c44787d90b42 0x293c2b08cd50c7a) (w 0x143444a8a8d111a 0x222443f86a30d5a 0xde444884891126 0x2a4c64d888a9527)) (q (w 0x125c4cf84cd0a2e 0xde4449887f093e 0x101c28d45178666 0x117459544078a76) (w 0x223c52785a10bd6 0xefc3fc888b1102 0xecc1ee83c107c2 0xa0a1eec88d112a))))) (q (q (q (q (w 0x14e428d806100b6 0x1aa435683dd0762 0x101c444887f0d46 0x14ee0db88091126) (w 0x2ccc29c840d0a35 0x1aa435683dd0762 0x101c29d81f70d46 0x20242898517099e)) (q (w 0x224c2728885036e 0x5bc07b833309b2 0xde4417888910fe 0x16c5218b6487bb) (w 0x158428d844300c2 0x101c1f083b10a72 0x3602203c53f099e 0x35fc18281f70a1a))) (q (q (w 0x21fc2898407092e 0x14fc5bc83231112 0x144e1bc8333080f 0x145e26783e11665) (w 0x14e63ec87ab0b11 0x174c35f8421073d 0x124c19b83350efe 0x1edc5478a130c7e)) (q (w 0x222c52785890f4e 0x223418281e103ee 0x1ab44ef88951122 0x63c08886a30d52) (w 0x144c44284e309ba 0x2de429f86550b3e 0x221c41783dd0646 0xde419984d910fa)))) (q (q (q (w 0xf7627f816f01ee 0xc2404984a10385 0x28944ee87bb09a6 0x35ca0aac11702aa) (w 0x14fc649867d0b82 0x2e0c2c4442196f2 0x13640aa83dc8927 0x5560b780f70666)) (q (w 0xc1c04980e3143d 0x45c4ee87bb09a6 0x1924133842087bb 0xb741c48d2f0d8a) (w 0x27c13b81eb03ee 0x297c0cf8309060e 0x2ab4697442196f2 0x297c649829b1452))) (q (q (w 0xa3c1b683888a77 0x136412183dc8eff 0x35920b7c16f01ee 0xa1414c880908d2) (w 0x90e5148389111e 0x15542348d711011 0x18bc1338d2e87bb 0x114c1ee888f0b86)) (q (w 0x1afc3ff89fd0aaa 0x90c1a7838505ca 0x167c32a88890a42 0x1eae02c827c8487) (w 0x34d40f58a5d1aae 0xe141b7836d0372 0x34d21b7c89510fe 0xdbc1c48293051e)))))) (q (q (q (q (q (w 0x221412188950ce6 0x224c5bc853f0646 0x20bc26c888509ca 0xf3c21f42439106) (w 0x2d5414580af170a 0x10021b7c45d0106 0x18842f5828b0ed2 0x17ac45743cf96aa)) (q (w 0xf3c1e980b70ece 0x1fd451784d906de 0xdbe35f87fd0dc2 0x18bc542866d1351) (w 0x16dc172837304ce 0xdbc447829b1452 0x19c03480eb095a 0x6243a4850900d6))) (q (q (w 0x1fd438387850316 0x14a41aa86bf1002 0x222443f83330d6a 0x53c443887d10e6) (w 0x167c32a8379109e 0x268c1b68a2886df 0xc1406d82c0879f 0x1dfc69a43d38612)) (q (w 0x19ac33983d303d6 0x2de429f836f112a 0x6c4441882f09b2 0x55412181b71012) (w 0x5bc1bc833301ee 0xf4c0f58d3486df 0x292c3618b208803 0xa141d981e103ee)))) (q (q (q (w 0xb741c48ba5060a 0x100466f82e50cee 0x1a7c3bf83790666 0xccc34f84008cdb) (w 0x1b32361c77f06f2 0x184e1d6853d0c26 0x17f62b085fd0d99 0x16845278b290105)) (q (w 0xf041df888b1102 0x2e941d985fd0a82 0x223c444887f0c26 0xe2434f86a1050a) (w 0x19b43618cdf06d2 0xde444983330efe 0x1a45c5868a8783 0x6240c5812700d6))) (q (q (w 0x20043fd8707136e 0x21f44398a8d185a 0x224c26f84e7110e 0x12643294613912a) (w 0xba40fb80f301ea 0x30d415a86a7060a 0x28a444786131122 0xb14417884f09b2)) (q (w 0x25c0ba844c8cdb 0x2034440849907da 0x3d42f588030ca6 0x184c44886a7111a) (w 0x14a41aa888910fe 0x1b0e1bc814f112a 0x1ac03487e10d15 0x6240c58a8d024e))))) (q (q (q (q (w 0x1a9c38389b71122 0x341453e88010ff6 0x1b0c4478a59168e 0x4440fb81c31116) (w 0xb6418383050232 0x222443f866d070a 0x137c443887d10e6 0xf0444a852906aa)) (q (w 0x53c26c81b71012 0x224c44181b1109e 0x5bc121882f06de 0x7541bc80f702aa) (w 0x1df2336c2c503b2 0x343c0c5874900d6 0x223c38387850c26 0x1afc51488010fea))) (q (q (w 0xb14336865505ca 0x137c273888710fa 0xf0444a83550a52 0x53c1b7882f1126) (w 0x13640db88091106 0x55412181b1109e 0x19b61bc816f01ee 0xe7c68784950e91)) (q (w 0x1fd41f987070f0a 0x17ac55c880d1002 0x21f444886a7111a 0xd542948379110e) (w 0x3ac15582d4873f 0x30b43098801062a 0x139c0a7839f151a 0xd54294889309be)))) (q (q (q (w 0x296224ac379112a 0x96c133827d03ee 0xa6c514837303a6 0xf043368495111e) (w 0x20bc44484d906de 0x6c442781b71012 0x220c19980f70486 0xdbe0aa837902de)) (q (w 0x9f4523822d0145 0xf065e081f70502 0xa40e180971101 0x9fc13e83f7186a) (w 0x97c44686b3101a 0xf0464f8d670bd2 0x136444a8495111e 0x6dc404888910fe))) (q (q (w 0xe1c44181b1109e 0xc8c18c831f1a6a 0x5bc121882f06de 0xccc1bc80f702aa) (w 0xf061e08d58892b 0x1eb4244878d0e91 0x78417f858909a6 0x143c11486cc8c27)) (q (w 0xf22114c22d04be 0xa417f84d5088a 0x2f14114827f04fa 0x34b2114c69f0ac2) (w 0x309c140888100ea 0x8a428e85410c26 0x21fc44585a1149e 0x224c441814f1112)))))))) (q (q (q (q (q (q (q (w 0xde4350888d0d3e 0x2e9c2e485968453 0x1a842b8822903ee 0x223c69a887f0d3e) (w 0x214c285422986f2 0x143e51787850872 0x34d424a83c10451 0xe1c1c18319063e)) (q (w 0x2024427836f0646 0x222412181b70362 0xde426c815502de 0x45c0c7415581ee) (w 0x139447085db16f2 0x28f441981ab11a6 0xccc26c80f702aa 0x5560d380f786ee))) (q (q (w 0x4d426c83e309a9 0x7d401d416f81ee 0x4d40b7830903d6 0x3dc51e81b3064e) (w 0xde40aa833313fe 0x35c25c84d28077 0x35e26c8307027e 0x99c35f8bfd0c5d)) (q (w 0xb9444a83730a66 0xa6c51483cf069e 0x225209ac655109e 0xb9469a877f13e6) (w 0x35a09fc655069e 0xc9c0d6803b0216 0x5541bc89ff01ee 0x11a45e5403b8666)))) (q (q (q (w 0x6cc0d68809109e 0xdac1b38d3481af 0x55604b8ccc81ef 0x34d20b7c7ab0501) (w 0x1f20c7c2a3053e 0x34d2114c47308fa 0x3052121c32d0652 0x1a7469f8699097a)) (q (w 0xf0629783d286df 0x2c7c1f1cd410655 0x85c140447d8782 0x43c66444958436) (w 0x59c0b18a1e8973 0x11c2297c11713ba 0x105c4d34471874e 0x170c69f4613874e))) (q (q (w 0xdf40d5888c8cdb 0x133c1f0869c8d87 0x34bc1158d3c8ecf 0x1da61c4831f0632) (w 0x294a3bec10d14c1 0x332c45347ab8126 0xa7c39d47bb8386 0xe642b847d98546)) (q (w 0xfd61cb83f48ae3 0x2d72429c0e11a65 0x643e1487f8afa 0x267e0ed8d588f87) (w 0x217228fc51f0655 0x2874368485d8232 0x268e1f28bc48da3 0x1d9a4f9c1c119cd))))) (q (q (q (q (w 0x345ee476789e2 0x556005815493ff 0x31c2395c1bd0e55 0x76c1b84a1d94be) (w 0x19b60e9866c86e3 0x2e12529c1db160d 0x15dc1fd4a618aee 0x2a4e00d8cf487f7)) (q (w 0x1382565c46518f5 0x15d43f044e18022 0x4d634981348fc3 0x29e053800b0151) (w 0x309a054c1df0f85 0x1ac40d247c389e2 0x2bbe0ed8c9e834b 0x32da583c2d919b1))) (q (q (w 0x138c5654b21813e 0x35e0d380d69597 0x994594ca711819 0x14ae486852a84cb) (w 0x2d7619581f517b5 0xdd401d81ab1699 0x2e0e2f588fe969b 0x2d325c2cd2504f5)) (q (w 0x2f06199832b0f26 0xcaa342c6850dbd 0xf0c5574bc5814a 0x23fc32e88fa97bb) (w 0x23e25fec6a30d52 0xf6c2cf85a3194e 0xf6e1e58435076a 0x96c60ac2e51a5d)))) (q (q (q (w 0xa0413f838903de 0x19cc3a288fe986b 0xa3c14986d10e8b 0x23f434c8655186a) (w 0x1d465388f90b56 0x23cc2cf83d11466 0x284c0d1885711de 0xf2c05284350f2a)) (q (w 0x20d401c83db11ea 0x2d343cb8811034e 0xccc19581a90356 0xdd41bb88c70076) (w 0x23dc1b48b8298ab 0xe2412d85e31a5e 0x311c4fc828504fe 0x23e40fc81ef0c42))) (q (q (w 0x23cc653859b0b2a 0x29421a87990dc2 0xe41ed88f50796 0x231c01d8b4d0f2e) (w 0x315456583b306ee 0x69c41a81a91022 0xccc19581ab11de 0x53c6ad43cb86ea)) (q (w 0x1ab411c88ed084a 0x215c0d588ef0076 0x231c199832b0346 0x23f2212c37506ee) (w 0x27e62db88fb185a 0x17ac69588f90d52 0x14cc21288f71a8e 0x34bc1b488ff17aa)))))) (q (q (q (q (q (w 0x23cc24a827f155a 0x1e5450981a310ae 0x1e5c01c83db11ea 0xddc463803b169a) (w 0x204462a8acb0766 0x23bc0d388350352 0xe241a783cb0356 0xdd4199832b014a)) (q (w 0x231c5a2851e8797 0xcac0d4881106ee 0x23e21edc3750666 0xf2c142829b0106) (w 0xddc4638c5507b6 0x1e6437081a91022 0xdd4199832b169a 0x40c076812e8797))) (q (q (w 0x343437c8a1b041a 0x226c47380090d9e 0x40e033806b11e2 0x1d2c2968bfd0961) (w 0x83457081cd1a56 0x3a40968133019e 0x1a403d8103028e 0xde406080bf00d6)) (q (w 0x23c444d88e70076 0x6a440881a7106a 0x68c42b81ab11de 0x1e7c37f86f70f2a) (w 0xa6c47c86210796 0x2d343cc86e1050a 0xa3c36882c50656 0xdd41bb88c70526)))) (q (q (q (w 0x94c4e540cf8666 0x61c0c2852d0a62 0x23da081c14701d2 0x51e2f785f918a2) (w 0x1dc05681030d9d 0x1ba43a083bd1466 0x33c01a8037028e 0x226c473803b0b06)) (q (w 0x20440d3883511e2 0x215c0d588ef0352 0xf2c3cf87070346 0xa1414d88f90c3e) (w 0xcac5a687990dc2 0xa4c14786d1058a 0xccc1ba8377118e 0x1a6432a8744815b))) (q (q (w 0x2b447a85a111fa 0x23e436886210b3e 0xa1414d828f0526 0x6ac4778377118e) (w 0x1e6437081a310ae 0x2945a687951426 0x2b6199832b06ea 0x19545de86c511fd)) (q (w 0x167c2d088fd0d32 0x215c0d588ef0076 0x2b41c4834f0346 0xdd4199832b014a) (w 0x2b43628388819f 0x40e199832b014a 0x23f408184950d31 0x6ac477803b16c6))))) (q (q (q (q (w 0x231c3bf86d107b6 0x2b41c4836906ee 0xccc1ba832b014a 0x1dfc24a86d08207) (w 0xe241b48377118e 0xdd419580a5015a 0x1aa447d41478666 0x20446a385651a56)) (q (w 0x215c0d588ef0352 0xdd4199832b0346 0x61435088f6830b 0x1ba438f81bb0b12) (w 0x1a6447e844b062a 0xddc0818655028e 0x20d44d588f11136 0x2dec1ed80a5034e))) (q (q (w 0xa2c1448bc1145e 0x2d343cc86e10106 0x23d406781a91022 0xccc19581ab11de) (w 0x2874140410386ea 0x1afc32a83fb11fa 0xa2c08188ff0a66 0x23d40678083188e)) (q (w 0x239c1bb88c70076 0x23bc0d488111136 0x1b840d188570356 0x2d343ca8a130f32) (w 0x2b41c4834f0796 0x185c199832b014a 0x1b7a067c37507b6 0x109447d8591185a)))) (q (q (q (w 0x14cc2f588f70d4e 0x1b441b488ff17aa 0xa0413f8aad03de 0x231c1ed80cf186a) (w 0x6ac47788f306ee 0x1e5450981a310ae 0x2b41c4834f169a 0xdd4199832b014a)) (q (w 0x18b424a8d2e819f 0x40e55686c706d2 0x2c35489f90401 0x172c6a382411a56) (w 0x7542f481e90c5a 0x23fc1b98bd50a66 0xa0413f8aad0206 0xd3c06788f907b6))) (q (q (w 0xec05280ad0712 0x20444798377118e 0x215c0d588ef0352 0x1e5450983750346) (w 0x2b6199832b169a 0x2b1c21280610481 0xdcc0ea82010786 0xe24140827f155a)) (q (w 0x231c05688eb13ea 0x23fc29980a506ee 0x68c42b81ab11de 0x33e1ba83330656) (w 0x1884162859f0d09 0xa3c14988f90da2 0x195406782850536 0x23fc29983550d7e))))))) (q (q (q (q (q (q (w 0x23c444d88e70076 0x6ac47781a91022 0x1e6437081a310ae 0x2945a687951426) (w 0x23cc1bb88c71976 0x2b447583330656 0x168447c40cf86ea 0xa0434e829b11fa)) (q (w 0x161c26581e10b3e 0x32d42b2819f0b1a 0x114456383b311ea 0x148c0a7850907da) (w 0x1a8447d88ed11ee 0x32ec067869f0d46 0x26ac3c288f3014a 0x215c0d588ef1782))) (q (q (w 0xccc19589f50346 0xddc46380ad11d6 0x15942c440ad86ea 0x40e00588bc819f) (w 0xa0c03085e51529 0x51e229844d0502 0xa0414c829b191d 0xddc463814711d6)) (q (w 0x51e05683750666 0xcac0d481ab1919 0x61605683750666 0x61e018859118f9) (w 0x6ac408846911dd 0xf2e47c81e98352 0x114c22781870c62 0xdd40c288eb015a)))) (q (q (q (w 0x51e0a383330656 0xcac0a3829b0795 0xdd41bb88c70666 0x1e8c6764147815a) (w 0xccc19580ad028e 0x22e2056c37506ee 0x18bc2be82671a5e 0x27f42a941478c62)) (q (w 0xf2e3f68533030b 0x2384304868f11c6 0xc7c19183191172 0x2b401d8377061a) (w 0x109636388e287b7 0xf6c1c4834f18e6 0x68c01d88d310aa 0x18bc2f486310b3e))) (q (q (w 0xf6e22983770356 0x29740f58093175d 0xc641b483888897 0x17fc2258d2f0a5b) (w 0x116c415444b8c12 0x116c42f4531929e 0xd546394685900e 0xec29886850dbf)) (q (w 0x1be612f82408d0b 0x2b4c13f85df00c2 0x1744ee45df813e 0x1d0612f82410e3f) (w 0x1d0411c88c11159 0x34bc18c838905b2 0x9fc24a81f504be 0x15f405683330502))))) (q (q (q (q (w 0x1fd44d5858a8e83 0x20343608963086e 0x254451581e103ee 0x2b460886ad04fa) (w 0x17a44b6886306aa 0x114c318859f0c5e 0x25a40528924886f 0x146a3a2c5890aca)) (q (w 0xcdc1f686430912 0x25a42b285d30ba2 0x1b0428e8a2b0d52 0x1e9c3db8a8f1426) (w 0x7840fb89630e8a 0x25b44318355015a 0xcdc37c827c866f 0x24c456843712ca))) (q (q (w 0x24fc3a081990132 0xf6c22585df0d0a 0x18bc2cf857d0bd2 0x6a40d581a30c62) (w 0xcde22980ad0666 0x1be21edc03b0dbd 0x220a21bc27d02de 0x293c290844b8d52)) (q (w 0x26ac4fe85890aa6 0x224c34787e30fda 0x3dc1c4830d0646 0x7840fb81eb1116) (w 0x28f4056803b086e 0xf6c427859f0666 0x177e1bc85e9112a 0x34bc342c3190711)))) (q (q (q (w 0x9f236fc88901ee 0x180c36f81eb0bba 0x2b41ed884f0bbe 0x28f431785e90c62) (w 0xcdc44a84530666 0x28ec1b9474186f2 0xc6469747458712 0x13e45bc47a3863e)) (q (w 0x2bb45078cd4901b 0x304413f48bd8752 0x171c1f488bd0146 0x1d3400d880d0cfe) (w 0xdcc0ea82e50c02 0x1d140fb81f50712 0x18bc30188890f46 0xccc51e80ad0c62))) (q (q (w 0x1ab450748bd86f2 0x171c1d483e919aa 0x7dc45e8017101a 0xdcc17281d50e8a) (w 0x180c30087a30712 0x18c41bc8889015a 0x18061998a3d0c5e 0x171a3a2c3a714f9)) (q (w 0x29f41d38b4709de 0x14743fb48bd84ce 0xfa43478cd50fca 0xc8c2e388930752) (w 0xec45e8389061a 0xd542f4859f1112 0xde444a81b1109e 0x28f421b81f703d6)))))) (q (q (q (q (q (w 0x1d323fbc0ad0666 0x7d43fb80170036 0x6dc0d88601086e 0x2b41bc8741110a) (w 0xcdc51e862f0c62 0x34ba3a0c4530666 0x17fc62f843703d6 0x222431787410c12)) (q (w 0xde41998337147a 0xc1a19bc453015a 0x43457945ff814a 0x1fde2cf8d3e8e83) (w 0xe24460c2d9060d 0x29624fcc7a31a5e 0x76c12f8aad179e 0xa040fb8a5d04fe))) (q (q (w 0x2bb64ee80ac9477 0xc1c50f80e3197d 0x2f544714af3814a 0x22e25a2c5e90c12) (w 0xb025a3c31f0632 0x26dc55b4b4d81be 0x155c5a287970c5a 0xc341918b4711c2)) (q (w 0x215419b80ad0076 0x173c19d4ab786ee 0x343c68d81bf0b9f 0x236c4688317029e) (w 0x237c35386a90d1e 0x2ef433186570b3e 0x238c31683db0a66 0xdd4122836d04ce)))) (q (q (q (w 0x1b94383834f11aa 0x155c3cb89b70f3e 0xddc47083370076 0x22e416c8c64837f) (w 0xddc1c480ad0666 0xdcc34f83d2968b 0x18b45a281d5042e 0x69c41981bf0666)) (q (w 0x6ac4698ab70712 0xddc05681a310aa 0x17a45ea8424968b 0xe2442a8b45084b) (w 0x234c19b81a3156e 0x10925a2c3770356 0x340ff442586ee 0xb641e08b838582))) (q (q (w 0x53c2e78d1a9783 0x1a9c35488db11a2 0x340c1ed82a91782 0x16dc2e18b9d11c6) (w 0x1b94212862d168a 0xe241a785570f3e 0x68c42a88d3156e 0x6ac19b803b0666)) (q (w 0x27e2212c377015a 0x77451d8a5d022e 0x2d160d18a3b06e6 0x2f062be857f0c59) (w 0x34bc1c483691689 0x297451d8bc10f46 0x10960568333084a 0xc641c4819b1181))))) (q (q (q (q (w 0x2bca5a2c425015a 0x96c13e81f70336 0x24c04c809f015a 0x2f045a28d2f084a) (w 0x2ff63268570968b 0x2d14608c0a50711 0x30d60cd8308968b 0x2b45a2831f03d6)) (q (w 0x2adc61a4b45884a 0x2d1405681a3084a 0x1b1e363862c98a3 0x31561b988b9042e) (w 0x2adc1c483770666 0xe241bb8855037e 0x27b40ff41bf956e 0x6fc62a81d304ce))) (q (q (w 0x69c0cd88331182 0x2adc62883890052 0x2d140d181ab11a6 0x109405683770666) (w 0x1096062862e837f 0x9f40b7825f0146 0x11142ce48c183ee 0x97c15e862f0ae2)) (q (w 0x7dc13e830b045e 0x135c2598c98956f 0x18c421b8445153a 0x2adc52c8cc10c06) (w 0x222404b874d144a 0x6dc2ef88848967 0x6fc1bc80c51766 0x11ec1e484d48bbf)))) (q (q (q (w 0x279423f4b4589da 0x5c6608631168a 0x180c30585df0146 0x28ec2598a59133e) (w 0x28f418f88890f46 0xccc1bc80ad037e 0x28ec18f84b31182 0x28f41bc88890f46)) (q (w 0x12ce0568333037e 0x33ca2efc5571109 0x97c57788c18c9a 0x7d45ae827d0616) (w 0x1e8c51d84b3001a 0x6fc51e83791112 0x177a259c333015a 0x28c3f68a4713fa))) (q (q (w 0x18bc2cf80c50d1e 0x9f40b7825f0c5a 0x28ec259802705fe 0x2b401d830d0f46) (w 0xccc51e8889066e 0x12ce0df83791126 0x99c12d8a0915dd 0x7dc0f58a588bbf)) (q (w 0x28c00d8d269413 0x291e0b782810e9a 0x291c5d9c0270611 0x18bc5048281018a) (w 0x11cc0514a479112 0x9f42ee843698a3 0x6fc51e84b3148e 0x31561998379015a))))))))) (q (q (q (q (q (q (q (q (w 0x16144418b7d0c79 0x10f421f8b7b0d5a 0x18c469f84731102 0x26dc344859f0b4e) (w 0x1fd43fd8a2f14ea 0xec4488a8d0d7a 0xd3c449888710e6 0x6dc40481f71116)) (q (w 0x317c44a8bd5110a 0x291c2f488891a5e 0x31540f586df109e 0xccc51e83890bbe) (w 0x6fc2598337015a 0x29f22d3c07506f2 0x171a632c42f0d4e 0x18c430087458e8a))) (q (q (w 0x2f5444281b703ee 0x22246978c5f112a 0x1b7c4278a470bd2 0xe242ef8c5503d6) (w 0xcdc0568333147a 0x31c62598379037e 0x31942d385dd04fd 0x317c638842f14fa)) (q (w 0x291c62a81eb1a5e 0x2b425983890bbe 0x6fc51e83791112 0x15c28944b38666) (w 0x14ec44181f50146 0xf3c17289a908fa 0x1a7434d85c30b6e 0xde40db84730abe)))) (q (q (q (w 0xe2419981bf147a 0x144e05684b30646 0x13dc52789d30bcd 0x4fc2cf8b790b12) (w 0x6e4316888b0ade 0x7840fb80c5109e 0x28ec1b5826704b6 0x222420083d303a6)) (q (w 0x26ac1c48333147a 0x144c44285570f26 0xcdc01d8379037e 0x4fe05684b30646) (w 0x9fc527823902e5 0x6e444580c50b12 0x4e42cf85b703c2 0x2de434c8305005a))) (q (q (w 0xb9416c836713f2 0x26ac09f81d503b2 0x144c44285570f26 0xde444483370076) (w 0xe2419981bf147a 0x4fe05684b30646 0x22140db86011179 0x1b7c44a884f07b6)) (q (w 0x16dc1e785e904ce 0xde4318862f0b86 0xe2419981bf147a 0x100605684b30646) (w 0x2fcc1e78c0906e5 0x6c42af869d0d36 0x3143df43cf8646 0x34d409a8a3b16f2))))) (q (q (q (q (w 0xf3c44285c301ee 0x28f41c48401027e 0xc8c1bc81bf0666 0x225209ac0ad0966) (w 0x17a432a866b0d7a 0x194a27bc62d0d32 0x7842c485630992 0xb645f989f9060a)) (q (w 0x4d444581d905ca 0x13dc2cf85c30b6e 0x1e4c3ca89ab1426 0x4fc1e788850aae) (w 0xc8c1c4834f0802 0x6fc51e88890966 0xec1bc8333066e 0x36c3a64135815a))) (q (q (w 0x5bc18483051766 0x394441413f8502 0x225435386a9111a 0x287407b866b109e) (w 0xe2409f81f703d6 0xde41998a3d0646 0x22b2072c0ad026a 0x26404989f7177a)) (q (w 0x249c0d58223155a 0xddc199817b06e6 0x39409a80ad0076 0xb943358655069e) (w 0x2640498756837f 0x68c1118373155a 0xb940df89270356 0x2b41bb83330cd6)))) (q (q (q (w 0x2ae20dfc0e5026a 0x7dc50e43379426 0xf3c61a8280879f 0x100434f82228803) (w 0xddc0df83230356 0x39607280ad026a 0x2f3a0dfc2bd0615 0x2d32072c0ad01ca)) (q (w 0x12ce0cf830705ba 0xf3c52e8aad1829 0xde41998a3d027e 0xc8c6708bcf026a) (w 0x100227bc683015a 0x2f3c52e8aad182a 0x144e191868319c2 0x1b141e982170d31))) (q (q (w 0x144c1118b9d06d2 0xddc19984f70356 0xc8c5e780e5026a 0x7cc50e44f7815a) (w 0x88c1848b9d0d8a 0xccc51e8b3b0336 0x144e056832306ee 0x108417286c518fd)) (q (w 0x6ac0cc819b0802 0x10061918bcf0352 0xb94649836d1a69 0x4fc1e781f703d6) (w 0x338427b85130802 0xde40728323179e 0x3960568683026a 0xc2209fc1170159)))))) (q (q (q (q (q (w 0x17450f4401879e 0xc2406f81f5171e 0x10860528a25060e 0x172227bc5e30ae1) (w 0x2ff2289c597177e 0x144c2bd87a3045e 0x4d4184830b063e 0x14ee13e80ad01ca)) (q (w 0x169e2cf83b31481 0x14ec01381110389 0x2914140827d02de 0x3274182453b815a) (w 0x3d411787a30612 0x9f414083990af6 0x66c3a645c982de 0xc24182802701b6))) (q (q (w 0x1b7e0b782810c03 0x1e8c69a80990ebd 0x112a3afc319063e 0x1f8c517843d07ee) (w 0x22042d0845d0d1e 0x223c449888b111a 0x22c04c809d1012 0x39409a803b06f2)) (q (w 0x2943a6444b80ea 0xde43af822f0896 0x318a225c30d015a 0x22543408a7f0982) (w 0x97434f8655111a 0x222c329822f04b6 0x35444788931a6a 0xc2c08680d901ba)))) (q (q (q (w 0xc7c18c844b057a 0x4d41bc86df061a 0x5bc13e828101ca 0x976056853b0b92) (w 0xde4056802702e5 0x2f6c07184d682e7 0x2c8c1d981730616 0x223c449888b149e)) (q (w 0x2b401d83790666 0x29418680e5026a 0xa040b7853b045e 0x25820b9c25d04fa) (w 0x23c40f8cd30356 0x21044bb896f12f6 0xc640b987a31a6a 0xde41868327063e))) (q (q (w 0x14ec0728135015a 0x2b41bc86010502 0x1ba20b9c16f0502 0x6dc404425d8bde) (w 0x116422e844b910a 0xb1c168856a8a77 0xb1e3cb89b71386 0x2672168c7410031)) (q (w 0x32922b5c9890b42 0x2b8468d848907da 0x2b40fa803b029e 0x1086210819e8b93) (w 0x9fc38f81c3021a 0x5cc0fa809f1996 0x4c5794601815a 0x195c5de4681821a))))) (q (q (q (q (w 0x108236fc03b06aa 0x108604980ad022e 0x7d4210811715e5 0x1804056817303ee) (w 0x20bc5c68b0a8843 0x3dc0d881ad110a 0x222c072889303d6 0x14ec056817303ee)) (q (w 0xde42108135111e 0x18061b48d3481ef 0x22543afc77f0712 0xed4104830d07f6) (w 0x26dc52486210d1e 0x1e643cb89ab0dc2 0x155c5b18c470f26 0x21f40f581e10076))) (q (q (w 0x39444985a110e6 0x2b40b981f71116 0x108409a888f0a76 0x193c16047bf86f2) (w 0x4c183838905b2 0x8b40378268917b 0x1be18c83831a6a 0x1bc4e384ed1769)) (q (w 0xccc2f488bd061a 0x22240f581e10076 0x222c07288930b42 0x1084447817303ee) (w 0x5c0568379026a 0x2254575888280df 0x34d4160877f093e 0xc1c1c4834f05b2)))) (q (q (q (w 0x284c4db868f061a 0x1bc30d87c70f92 0x7ac01d8333197e 0x39444985a103ea) (w 0x14ec0b981f71116 0x3dc4278135111e 0x22043df8885015a 0x1be00983790842)) (q (w 0x53c28783f71119 0x127c24c8883156a 0x1a8454647bf86f2 0x249e4488a4f117b) (w 0x249c32984c90f7d 0x16244e185630caa 0x1f143e489ab136e 0x224c2d081e10076))) (q (q (w 0x14ec0fb888b01ca 0x3dc4278135111e 0x2b418083790842 0x12042b047bf82e6) (w 0x12061d483ad096a 0x9fa300c77f0c01 0x223411c8ce300b6 0x17a430088950bd6)) (q (w 0xbfc1c487bf0c36 0x16840f5801300de 0x7dc44580e51126 0x223c29d80ad02e6) (w 0xde42108881026a 0x1d242928af680df 0xed41dc87850a16 0x53c34789c70fc6))))))) (q (q (q (q (q (q (w 0x12841838883061a 0x44465f848901c6 0xec037874d0196 0x221c43981f503c2) (w 0x222c07288930b42 0x223c056817303ee 0x220407b884f026a 0x293a037c3790842)) (q (w 0x7dc44586a10d3e 0x2024048844e81ef 0x155c4ec83b988a6 0x271c3f683b313fa) (w 0x168401d83790d1e 0x27641d983b88943 0x26ac4fe8a490aae 0xec1bc87e30fda))) (q (q (w 0x1e4c1638d508773 0xf6c2a985eb0bf2 0x168401d83550a66 0x6cc4e4862087b7) (w 0x8243cc882f0dc2 0x14cc1ed8553091e 0x21cc43e803b0772 0x12842d08379110e)) (q (w 0x17ac35b82c68413 0x1624310861b0512 0x1e4c3cc89ab0dc2 0x11a44ec831716c6) (w 0x6bc0d68809105e 0x21f401d8209109e 0x16841bc888710e6 0x1b042338b168413)))) (q (q (q (w 0x220c2f58529073e 0x249c35386a9111a 0x20bc2d08a8d0cc2 0x213c0db8809036a) (w 0x22141c4834f0362 0x7ac3af88950412 0x2b40fb888b00de 0x4d444780e51126)) (q (w 0xde4210817303c2 0x14a46af42c7861a 0x1f9450986bf0d7a 0xe7e01d83791386) (w 0x284c1dcc5291571 0x1aa43d3888d1106 0xb1c44885890d4e 0x213c1a7839f151a))) (q (q (w 0x82444281b10712 0x784186875f112a 0x39444985a103d6 0x223c0b981f71116) (w 0xde421080ad026a 0xee4441420980de 0x249c35386a9111a 0x3dc44a8355073e)) (q (w 0x284c0d88589109e 0x1f8c3f288851356 0x1bc104868f0942 0x223c449888b0b42) (w 0x5cc0f081f70842 0x4d4056803b06f2 0xccc59d406f81ca 0x4d4111806f01ef))))) (q (q (q (q (w 0x5ce35a837700de 0x82609980b30319 0xc2401980f90261 0xe245ce81f3043e) (w 0x1a3c2cf8651014a 0x1e7c3cb86ff136e 0x234c419880f13b2 0x238c59d81a70352)) (q (w 0x28f4056803b02e6 0x238409a88dd0666 0xce1bb80e500de 0xc220b9cd0d0181) (w 0x181446f421f8f3a 0x16241d9856509ae 0x45c18481e11492 0x26ac0d18033061a))) (q (q (w 0x6a440789d90f26 0x234c51e81a70076 0x168419980ad1676 0x1bc46e80e511c2) (w 0x1b62072c377026a 0x39446c42c780ee 0xf0435081f311b6 0x2e741b480ad0d3e)) (q (w 0x1bc019830d0712 0x6ac111403386ee 0x4d40378a3d0066 0x31da019c3770666) (w 0x1ba439f85670c7e 0x1afc46d8335059a 0x235444b8ac30bf2 0xa1430f858306ee)))) (q (q (q (w 0x3014471406f8066 0x122c34f88de81cb 0x3b425886a311a2 0x20cc07285ed0eba) (w 0x1b740d181a710aa 0x28f401d8253059a 0x232c46a88970666 0x272a072c37711c6)) (q (w 0x20cc0c4831501da 0x225c0d181a710aa 0x2fa09ac8cb11aa 0x53c5db425380f6) (w 0xccc51e81a310aa 0x17b42f7813506ee 0x1e7c3838333147a 0x1bc072837711c6))) (q (q (w 0x16ac3438a751426 0x1e64370861f0b5a 0x1e543c98033050a 0x238c602803b0aa2) (w 0x29d41bb868700de 0x1b843ca8a130f26 0x16b401d85510f32 0xb2c2e788da80df)) (q (w 0x237c33486a706a2 0x93419d413586ee 0x196c31c86dd06a6 0x1d743a587dd026a) (w 0x1d2428484ab0836 0xddc46588d5112e 0x1b9442a8bb7029e 0x238c3c987850f3e)))))) (q (q (q (q (q (w 0x1e5c4db868d07f6 0x15443cc86e10c3e 0x225c01982850076 0x1bc0d183771196) (w 0xccc51e85ad0b56 0xd44075871480df 0x2ee42d941358556 0x19c00f87548597)) (q (w 0x2fc07680e90846 0x83c09981310182 0x4b209ac1350596 0x1b4c01a80bf003e) (w 0x19040c480d10296 0xb2c3d882ab059e 0x4d410680e50b66 0x235444b82850076))) (q (q (w 0x1ad432a85831196 0x9140d1885511be 0xcc45c829d101e 0xf4c0f981a71066) (w 0x167c5f586990cd6 0x176c30b8223015a 0xddc1998a3d11c2 0x45c03a84b2803f)) (q (w 0x203c00f83d9017e 0xf4c0f988b9053a 0x1a641118beb0cd6 0x187c03788e10bb6) (w 0x1bfc3838a750dc2 0x1e643ca89fd0dee 0xec2a8879f0f26 0xccc51e8033050a)))) (q (q (q (w 0x185c2cf80ad06ee 0x11a45e8401f8a9e 0x23442918bd680df 0x1bc00f82230d46) (w 0xddc1998a3d0a9e 0x15c42ca401f8c2e 0x28f400f8bc881cb 0x237a00fc3770666)) (q (w 0x284c47082b5185a 0x19543ca869905d2 0xd542998bbd0aa6 0x2b45a3859f0076) (w 0x237414f82a31172 0xe1407b88d3003e 0x28f40d188550066 0x282a09ac3770666))) (q (q (w 0x15c4468814f182e 0x167c35086a30d3e 0x237407b8033054a 0x28f40d18855003e) (w 0x4ba0a5c3770666 0x1bfc47080f90d0e 0xb6c3cf8699060e 0x4d42a9865501ce)) (q (w 0x28dc1aa8533177a 0x69c42a88330296 0xccc51e803b0346 0x22e40568b470b3e) (w 0x7c46e829f0546 0xddc07b88d30066 0x148c5db8a36803f 0xec2a980e78a66))))) (q (q (q (q (w 0x4d61bb80330c2e 0xcc142806f0c41 0x7c1bb8333147a 0x7c09a88dc803f) (w 0x4d63e2879306ee 0x215409a80f711a5 0x311400f413586ee 0x28f401d88dd00de)) (q (w 0x30f400fc3770666 0xddc01980f711a6 0x39e30b80e680df 0x2c5408b88a31415) (w 0x1a8435188d1029e 0x7c07382a50076 0x28f4056885511a6 0x52e1bb80330666))) (q (q (w 0xc142c98a5b08a1 0x1a9c15a86531416 0x2c54244806f0e82 0x14241f682a50076) (w 0x234409a8785029e 0x2154469801f01ce 0xcc1998a3d015a 0x164434c406f86ee)) (q (w 0x45c26b88e10612 0x122403788df0dbe 0x39c468814f162a 0x19541998a3d015a) (w 0x234c00f8355177a 0xec1bb803310aa 0x39e2db869880df 0x1aa446f86df11c2)))) (q (q (q (w 0xd545de865500de 0x2154469801f0076 0x52c51b406f86ee 0x234c00f861700de) (w 0x28f40d583770066 0xccc51e80a50666 0x7c1998b58803f 0x1be686818c803f)) (q (w 0x30c209ac2b30605 0x282c244811715ae 0x2344291814f162a 0x7c01d86a10d46) (w 0x68c42a80f711a6 0x2b414f8b470546 0xccc51e8033054a 0x2dc4184414b86ee))) (q (q (w 0x53c58a81170c6e 0xccc51e80ad11a2 0x26ac42a801f11b2 0x234c01d85530f26) (w 0x87a106c37711be 0x236c2b2858903c2 0x1a642cf820d0d5a 0x26ac46f86df11c2)) (q (w 0x340c32a8793056a 0xd542998bbd0aa6 0x236401d814b11c6 0x215407b88d3003e) (w 0x2d1c15188b90346 0xccc51e80ad053e 0x194207bc3770066 0x2b418683270646)))))))) (q (q (w 0x336a0a5c01f06ee 0x84c0ff800d0226 0x2fac34c866b07a6 0x18842cf85a111c2) (w 0x52c4ec87990dc2 0x88c0d4880f08d2 0xa14056803b11a6 0x23641998a3d0066)) (q (w 0xddc07b88dd003e 0x7e1998a3d0356 0x3de68081f50385 0x53c0a5c5231805) (w 0x41b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(15,1425467),(18,125730867955240634914242567),(25,1441851),(29,729147),(32,16617053857906804222867419894030376966),(39,124824321182498850242396171),(55,25942769225118331704216396750799578304220217090054),(62,927828394320977935),(65,13577312602188029493265),(70,114363102011527),(80,62871780463815627778539664),(82,1515679),(83,927837191354318991),(84,1026919683100868776),(86,1491003),(103,13208386729564038815782),(107,12987196947361572855838),(114,1089999768255258822),(115,1121530463808970936),(120,8265136760400859725980),(122,15705358563),(123,58639691477383589835980938),(129,981886983818403975),(131,74960116147105199498666038),(154,6789226077373867409555),(159,10671546427),(163,72845455328595368381579310),(165,3579078226249221644314),(170,936862534161784971),(173,707150362641645626),(176,3121499),(183,96768768655499),(185,24846642980786600741089406530492738447876611440646),(186,8412728724089973891266),(188,9298212923638247186507),(194,235851754471512),(195,128106460790951),(199,1085466478122352670),(208,783713756135899270),(210,108864201736338),(221,10846928735012546469894),(223,1094475325906272403),(225,873790146729820294),(226,873792345753075846),(227,873796743799586950),(228,124804368777350),(230,14905419600110310195234),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(244,819742550939803702),(254,819750800968704134),(255,1035923583082487942),(256,1035927981128999046),(260,386607293668238145668766643469147292467217),(262,3579078226249221890077),(264,127243279689435022388150280),(273,1135039062526509102),(274,10994520702001000833034),(275,10994736881380318609451),(276,8892344068353730928655),(286,842268799374024842),(287,1053937981860438154),(288,1053944578930204810),(289,1121498023584841758),(297,82209907568657337390530567),(298,96218677100583),(299,130870204740245898366631948),(302,960675626661731354803788120098),(306,9150652516488176836760),(330,788223404620783751),(342,480499473734255572127530993747382554083357),(343,1026942225169916054),(351,56826413423925238221193362),(352,1089973376486105234),(353,1089973376620322962),(355,1002755310541218761608228102150),(357,2434149150677748454006948261855266),(360,68915560944106289157628051),(362,130870499888155476302905364),(368,131953610571888),(369,102816551944246),(403,1515673),(405,12483739806),(411,15385147569556775731260),(418,5030592225995748808007092407853073),(421,842269348727054478),(439,41875732783974895613087122125630079148),(440,76473561164692741804105885),(448,1751932144508583966),(461,931039717331005828323848421453),(462,1522279351784644626),(477,30226244894692669781499910),(478,1468229558448218118),(480,8929075413172348158118),(483,1589830049271136298),(484,1035941177416278150),(485,1697925785505693725),(487,75264635363083714307678375),(489,8929061902373466046630),(494,58491082741188653826112851100155215902),(497,6973689011763160596638),(504,12322906976431257542726),(506,116009685147786),(509,2535600817311215543840439949131810),(511,12175256455500821782538),(512,75264635363083714307678358),(515,41376785453249354234245183633649516574),(520,1053962173398221003),(521,981897982156300426),(522,41875590789771370754909655534960590986),(523,1053962173263995018),(526,34714767393885933500583382057903757640672481845282),(530,1085497264380715151),(532,136904298832075),(536,1085489020191482032),(539,8744810635517526139046),(541,1013422079767593006),(547,614091407762758543865824854162),(549,86867861291024),(559,102816015073326),(561,12322906976431257542670),(567,932356186829086879),(568,9298244509316563935374),(574,73146985784706226575425694),(576,72543851184605551442641040),(577,1080987069898670224),(578,8265100726655300206736),(583,13872496541112807530521),(585,1715928639545819174),(586,128104850071694),(589,1135026963334570077),(590,73450656207258018903507091),(594,1089990970819895442),(600,126034796753829742013726740),(604,58639359327890676726710406),(610,123157517549664),(611,1860030631871332366),(621,102816015007790),(624,1026934524561440903),(628,13577366650333239771216),(630,1026944424662892738),(635,16242204843),(636,9187505493132019597506),(637,6899793921035557773342),(647,124829560278521856672743450),(649,9150666051479267508390),(651,8597218685024296616130),(655,837769597994287247),(661,837768498281513018),(662,139100503318704),(663,842273746303697030),(664,9298086833846011830353),(668,1670892643272114214),(669,711630868967972894),(671,136904768684215),(672,9335079445721964413122),(673,9335079443521531822237),(674,56826413423925238221193367),(675,27808651514382943346966542),(676,1135030266232520860),(677,3023201),(684,9187519004479986278547),(691,194620672491619),(692,9150404769024406110233),(693,9298276032309361516649),(694,1135043461982863572),(695,16242229475),(696,16242262243),(723,1040432130981437511),(728,931039717331005828323848421448),(729,13282196222757367775272),(730,13282196226605859799080),(732,76171219020334487710736585),(738,1080992019110232232),(739,1117020816129196200),(740,4219174527051816801702647645560861),(742,69293514628534381390676508779802746962),(751,74962292998031483535220909),(762,25577393810342749760629556947743772732714110763015),(766,5132053815193506356032459261747372),(767,100617260621974),(775,1135039063399416012),(776,1135039063399415980),(777,8634058125027780444298),(778,12416630958),(787,1058442130840871051),(819,13724918087124272185396),(822,9298280541963685331113),(828,1117027414004367540),(829,1135043461982863540),(830,1135041812513849524),(831,136355079839911),(832,8486430116045617520774),(834,103366375415984),(865,128657960812599),(867,1139543212446687408),(871,14351864145614343323654),(872,837769598330044584),(873,14499438098204019736582),(874,14647012050793696149510),(875,127242025229758921382625287),(876,14942159955973048975366),(877,15089733908562725388294),(878,15089887040847405711394),(880,3481969),(881,235851754471504),(883,3121521),(884,14315123789751604543522),(885,14499591230488700059682),(886,14647165183078376472610),(888,34155069318466083049578510),(889,3481873),(890,3514641),(891,3547409),(892,1067481767030907018),(894,3514649),(895,3547417),(898,3514653),(899,3547421),(900,3121439),(903,12765709898993713274909),(904,3547423),(905,932341891634380945),(907,1783457341900177438),(908,1801471740409659422),(909,14499591248083033849922),(910,1139547611231617208),(911,824252750724448395),(913,10883876259756947619846),(914,128452353245149422426865676),(915,11031603344631304355874),(917,163425616307353245215308726278),(918,3350827),(919,129661279064764051601571852),(923,3547439),(924,11252964273515818975266),(925,819754099772031030),(926,14757656497436332810258),(927,3187043),(928,828762948898119827),(929,3547447),(930,623996741945458426917663637672),(932,12765561280206010277917),(933,14942313105852063088706),(934,711649014735487006),(935,1035908187906162790),(936,1089951383434608754),(937,1080944184179867760),(938,2028448957264014187361744988487686),(939,702641815480746012),(940,1116972981198831736),(941,1053922586415644778),(942,15052993570294320398402),(944,15369625702),(946,1035943925054292115),(947,136903292166328),(948,68915708536079325194477722),(950,114363101438023),(951,27808651518889292021841934),(952,5111781311226121239412233716981960),(953,100067236249616),(955,36573585067515687334977550),(956,3481935),(957,3514703),(958,842274297670262931),(959,139100570378413),(961,5111781311226121239412233716990152),(962,3383643),(963,2535566147130842995796227769155598),(966,3514715),(968,34156139369251542462447686),(973,4169432588351825379376),(976,16309297326),(977,8412548564159745613996),(978,3023207),(980,8966153560996902494342),(981,842269899086880907),(986,936862532081139847),(987,3416427),(989,52896666536813259746492494),(990,63777773802718251116216474),(992,14610325769466728251436),(993,1121529362753642697),(997,1121515066954801302),(998,1715933586945441871),(1001,1670904189016703036),(1002,1616856045618741298),(1003,3449203),(1004,1085467577835462710),(1005,3039585),(1008,2454431560583041301546289728946210),(1011,1562815598936522808),(1012,14094090311),(1016,977397129965658290),(1017,8634058125577939419334),(1019,9298244509314483322985),(1020,9298244509318241714380),(1025,309519165923766794971609792538),(1030,75264635309063060177043639),(1035,6752292044734167334958),(1048,684627416971264024),(1052,3122240455364105195389349438561857214248787978),(1057,41875712504037241296845570073082691630),(1065,133055739748507),(1070,100617260753031),(1072,878300895263449260),(1082,104576695564619044209549341),(1087,1080992019110232231),(1100,783706608773414958),(1102,819735405792378934),(1104,837749804301860922),(1106,6936818044362321772691),(1107,927821796849270862),(1108,981864992377716826),(1110,1008886590141939808),(1111,616559428347343398083389521968),(1112,37783212016548399215509552),(1114,69821886031617679107383342),(1116,810743601982406702),(1118,9150643493341640941598),(1120,1094501715057696903),(1122,1135006073687965820),(1165,4178656753193337445729113929236614),(1170,1094475876803010707),(1171,74962329751871753722552350),(1177,623997044324487282064988283088),(1231,9335169526511208620205),(1232,8264925050529462878257),(1233,133055538405577),(1234,113813010628689),(1235,113813011112078),(1237,3383655),(1238,9150621011627119288416),(1239,819742003399049350),(1240,9150666047626010296409),(1241,6420237140058287759494),(1242,5111781294902818201993253279285278),(1243,3449209),(1244,36574175475925936020848688),(1245,9150593986187708997784),(1246,207264452149336),(1247,4464580493530641137689),(1248,4464634536726706651192),(1249,13872496542763753201752),(1250,13614179061590926155790),(1251,36573843430029008950460454),(1253,2028448957264014187371642338213922),(1254,819754099772031134),(1255,74962256293719262832951494),(1256,118761216139399),(1258,68916778559838786648817806),(1259,1661872248267030542),(1260,1585329197751664657),(1261,981898531575742554),(1262,100615985512590),(1263,134702658117778),(1264,936862535705477259),(1265,132506722082992),(1266,14027399318),(1267,309521583996834513706021339174),(1268,309521583996834513706558095408),(1269,279807093823638639888784769041),(1270,1121528814205984944),(1271,1044962122311065775),(1272,3121505),(1273,29922832695026112912244742),(1274,6715330993791345016878),(1276,68915524019094593882882198),(1277,36574286124867379909812249),(1278,3514721),(1279,8929264565456209174663),(1280,2892123),(1281,1134987379708313724),(1282,35063091988392191936053318),(1283,127007553347786),(1284,614091105974070521880817033383),(1286,67705712620638843091812430),(1287,1135028616763613340),(1288,792729753295634571),(1289,3416445),(1290,599232500292505204447992463560),(1291,8412539553661888675987),(1292,1135006074023149614),(1293,14315123807345938333762),(1294,9187577558973266985127),(1295,824241204979908742),(1296,842260551895662682),(1297,842269348257251467),(1298,1597590),(1299,932341340804694166),(1300,132503769120943),(1301,1135030266030686301),(1302,129204293681198),(1303,3383631),(1304,2892111),(1305,3579064710502268674062),(1306,3416411),(1308,1292577078822649870),(1309,8892154899028581392526),(1310,12483674270),(1311,12349472829),(1312,1044962120432017583),(1313,1040432130981970062),(1314,15503745190),(1316,13208413754460270542886),(1317,5030631862443535406965795980623902),(1318,1616854395612954672),(1319,8929278060856559296542),(1320,8634085096041432768608),(1321,72846340898429289400500397),(1322,932347939015483531),(1323,1085495067303862445),(1324,74962293209726508034556072),(1325,932332543839166510),(1326,100617059377294),(1327,16711983288),(1328,2535581007851665260734022372622370),(1329,132505715417264),(1330,72543814295617704243101838),(1331,123157517418592),(1332,1080987070167130256),(1333,3383659),(1334,36574175493949131160420408),(1335,945870834605670543),(1336,1116994424628682904),(1337,131953610440816),(1338,3383667),(1339,132506721845357),(1340,14497112214),(1341,3039601),(1342,1135037413930401964),(1343,309521584107542001946609549368),(1344,1697925786780926044),(1345,37783396497499936804012088),(1346,8892357587952331268290),(1347,2028404384168011861222355525255174),(1348,5111781311525548190163159725883417),(1349,13872496542762679066649),(1350,9298275992726473170974),(1351,3416435),(1352,36574286205938771480215602),(1353,8634116671820587516051),(1354,1053944579265749130),(1355,131957033476281),(1356,623994624443480996675914637468),(1357,9298244482926741102748),(1358,8892357580805304344770),(1359,87421510336535),(1360,14020088509751603503133),(1361,1589837195895308344),(1362,623994928445985477490598428826),(1363,1117027414004408500),(1364,797233351916126238),(1365,3481963),(1366,103915594293390),(1367,8486322025257252274310),(1368,103366375375017),(1369,1085491220020134095),(1370,129206845071506),(1371,40047679122201525321532061597348028559),(1372,14020088508102268911676),(1373,932336942758183047),(1374,102816551747638),(1375,8412728722990328021142),(1376,8412728721340859244694),(1377,13577366650333239574576),(1378,3449191),(1379,127007486197902),(1380,8412728729038447247554),(1381,3837359656632313913361),(1382,14094229639),(1383,262466865186225991416331452422),(1384,13208386729563971436582),(1385,936862535503962271),(1386,113812742193227),(1388,100615380688935),(1389,986404327542407310),(1390,41875732786451682386022610691887317136),(1391,874060931337305936670510252112),(1392,3579078226249758515226),(1393,6899902007425272037405),(1394,1058442130840731787),(1395,1085491219147604166),(1396,9298280542513307254996),(1398,87421510336571),(1399,9150670557827942441133),(1400,12765561280205473177629),(1402,84629271881429188815798289),(1403,2028466290842674116885172300431366),(1404,132506990739625),(1405,29319845722925073020043278),(1406,34155733486843123370377230),(1407,13356005721448725102666),(1408,104576031414278396255133725),(1409,828762948696940713),(1410,1121521663957368967),(1411,1085470326681657502),(1412,37783396492990289057087513),(1413,36574175471427284195803161),(1414,127007687565462),(1415,12765709902292852490266),(1416,114363102093451),(1417,3579082731499056414794),(1420,3579064711052628934726),(1421,13577312604388730871887),(1422,1585333595798208537),(1423,12215238814),(1424,70730204160225930347012234),(1426,932332544376094859),(1427,9187577559523492823249),(1428,9150427333757626589336),(1429,34156139369264188121284678),(1430,14497235079),(1431,115462614106247),(1432,132503769120937),(1433,8486475166888452751554),(1434,1121523865061089449),(1435,75264635363109006095425736),(1436,136904298954960),(1438,15201062955129911443512),(1439,8486331036855090659496),(1440,1094473127419953198),(1441,1103483076057931942),(1442,40047658891798098258578300300856311942),(1443,833266548055834670),(1444,42041886290876859111144542993877844156),(1445,7158106903556895359110),(1447,13208413754460270772294),(1448,950360688727310483),(1449,1661896989761962076),(1450,37783212016548400826384464),(1451,136901479940246),(1453,226505905635408),(1454,73146875063697291298881671),(1455,1711502556964683868),(1456,74961665912330613857763511),(1457,4464634540575601393744),(1458,75264118786709951224545474),(1459,32342344757422828875292686),(1460,29319845686895725909368849),(1461,8929206008213478195335),(1462,9297942706013082640430),(1463,127008090243279),(1464,1612380482799722594),(1465,8892380097151891718286),(1466,1139543212648366256),(1467,3039567),(1468,136905573990583),(1469,12322888955985366491143),(1470,2332724719933924086383570313297926),(1471,102814941265950),(1472,1504311682318065738),(1473,599232499111751435999570624679),(1474,579413066993516285054074077322),(1475,623994626140594960057253593254),(1476,36574175493945280184918033),(1477,164715443065075300034506988143020549177378),(1479,7158129430352400441490),(1480,1085463729074946190),(1481,1121523315976249510),(1482,932356186829086859),(1483,74055303197146468678598736),(1484,136903694671989),(1485,12766119727110164136007),(1487,856755460460828792807674732618),(1488,100957333674368742474727496),(1489,114852565094406983399596124),(1490,1089990971088339142),(1491,1089998118048170185),(1492,132506655146185),(1493,8633913992245169733770),(1494,136904701657289),(1495,70729023428980979902234762),(1496,132506990485680),(1497,828762947891355783),(1501,209463475404888),(1502,4612208489316382900253),(1504,16175112368),(1505,828762947153215635),(1506,12483764406),(1507,1094477526137757862),(1509,1585335794821365789),(1510,136904768422005),(1511,136901815623856),(1513,1589839395187032124),(1514,4612172460518827057181),(1516,8560329705972183711912),(1517,8929061901822569136274),(1518,62569253788949747051118726),(1519,1040456872140914830),(1520,1121521666105114818),(1521,8080547694432385982598),(1522,616566986015765833424005963970),(1523,76171514204260216671240372),(1524,8597223185323644084374),(1525,1139547610493149365),(1526,2028384577127457100133599765872650),(1527,1585329197751697487),(1528,7969939295830436675730),(1529,1121529912375042229),(1530,1135041812513849533),(1531,136905372663977),(1532,123709353738286),(1533,5111783787408652626005325860470984),(1535,139099898331182),(1536,911180392025841005613088636958),(1539,933479633895625436359083917400),(1541,111225787599529900205940815),(1542,102816686669997),(1543,73450729886136926427529384),(1544,12617908383),(1545,1080992019110232241),(1547,127558852821199),(1548,8560307177528148934702),(1549,1121515068766748853),(1550,9039931532844889342146),(1551,9187564044322335940742),(1552,1585329197751697425),(1553,1589832798117167152),(1554,4169450602750603296816),(1555,1089990971088298185),(1556,8264965589525796675728),(1557,1040446976536535187),(1558,14020088512500852293692),(1559,13288783955),(1561,111230362982076266950041708),(1563,9298244509318241714379),(1564,73753441132041179422449815),(1565,5111783787106199801156788100366530),(1567,96768768532615),(1568,1135040712935071945),(1569,5111783787106199801156788234608834),(1571,4169450606599229603919),(1572,1089990971155439762),(1573,127008090218643),(1574,8892141388779454971934),(1575,74962256293719262833090758),(1576,596755108724357286118607110278),(1577,84628054112583101765001223),(1579,1589832797848731696),(1580,4169432588351825117201),(1581,101167352037427),(1582,1139547609419415733),(1584,1121528813870399686),(1587,1896081971361939544),(1588,936862535235526815),(1589,70730204160228680669446282),(1590,12617973809),(1591,12348530737),(1593,4612172460519363936285),(1594,6899902026121131114550),(1596,15772008606),(1598,1049465169229701254),(1599,1135041812513890484),(1600,76171514204269013099806900),(1601,4169450602750334599185),(1602,1121523863249158325),(1603,1117024664621293736),(1604,1040428282691272873),(1605,851283146125410358),(1608,16617053857904990317674203731435069449),(1609,5111783787408652626005323712725159),(1610,936862535503962257),(1611,1103514961828012178),(1612,972886384183664778),(1616,70428415436174596618125454),(1617,13577348635934797389872),(1618,519997688095788536903660462214),(1620,8265082710607321956496),(1621,34156102444244244965335066),(1622,8929206030203710750855),(1623,594278926414552330732674613387),(1624,873796744135131270),(1625,139100771778736),(1626,579425458483194356600140841094),(1628,136905573990581),(1629,1026934526239301767),(1630,1139547607473193129),(1631,1035943376841785478),(1632,1117020816128934038),(1633,9187564044322872811654),(1634,70729023460506175280332935),(1635,1040432681274695830),(1636,7158124910807975280774),(1637,113812541137055),(1639,981872140075745370),(1640,8523413684433464967302),(1641,36574175471427282584936465),(1642,72846193360509896266252482),(1643,127008761307302),(1646,599232499111764944048062873734),(1648,15369437304),(1649,1062978720112394410),(1650,936862535705018507),(1652,132503702012077),(1653,15638012054),(1654,100066229223478),(1655,599232499111764944048062873743),(1656,8264979100320718872634),(1657,127008760782983),(1659,12483739801),(1660,1135030266232520863),(1661,12765628834750780792858),(1662,76171514204269012764262580),(1663,1657439569421631536),(1664,7158165463547197513866),(1665,5111736728760132059917142681968796),(1667,4787213223945863495938016134922379),(1668,14020088509751939129404),(1669,623995532908922310801533386930),(1670,16616688715103144019930474951534026758),(1671,85837127803408787347546131),(1672,13651113095330943262770),(1673,842274297401966763),(1674,12215107631),(1675,1585335794821431325),(1676,12322934001327489499150),(1677,3579078221851175133210),(1678,102261024309272),(1679,8929034874177625145458),(1680,1026919682966675591),(1681,68915929865480813361356946),(1683,62569069330520607659778214),(1684,626472922152276007805204381830),(1685,119859251167322),(1687,8412526042313250930856),(1688,32342344752913181934067738),(1690,810742502202261534),(1692,309519165923762284772831928334),(1693,72844938756707061037490322),(1695,9298244509318241452204),(1696,851283145722814630),(1697,32342344752912628822786065),(1698,72844938756707060769087634),(1700,4464634536726975152184),(1701,9150593986187641815192),(1702,170157800514327138535910292742315400511517),(1703,101716571013289),(1705,1121499123834814637),(1706,32342344752912628822712334),(1710,1080977166776803345),(1712,4746593926611233867846538387791930),(1713,8264857502583775559738),(1716,309521584070576447957271765017),(1717,170161290366662387679810123562814340833297),(1718,72846340947976033335263408),(1719,102265252479034),(1722,2535600816706162203105429503025169),(1723,136901480038566),(1724,74962293182682366792278184),(1725,9150287705671201398812),(1726,9150566928848098377817),(1727,134704335896755),(1729,1080981022584717456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1864930 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e08681131991 0x1034403820d1035 0xec16880f70346 0x207c149828f015a) (w 0xa6440488191996 0xfb41bc801f0066 0x202440c8ad3070e 0xde423484590532)) (q (w 0x836229801f0066 0x3da10fc1ab1039 0x24fc665838705a2 0xa3c14981ab12c2) (w 0xcc056821f08ba 0xcc14c820d003e 0x2c444ee421f803e 0x6ac40e845d127e))) (q (q (w 0x2b410f80930532 0x834229801f0066 0x207422e893e843f 0xb3e18c83028557) (w 0x10342058cc50e99 0x25c3a64335889a 0x2d4c30e433b813a 0xd4e04e87b486a3)) (q (w 0x1d3422684051581 0xc2450b827703ea 0xa3c69a83191112 0xc04685439f8526) (w 0xa0c2b0853d0982 0xf0c26580f50762 0x101403084cd077e 0x113419a8017081e)))) (q (q (q (w 0xd4c19d874d089e 0x1174440839f0222 0x222444282991012 0xccc229820d043e) (w 0x7c01980ad06f2 0x18412a8a4a841b 0x132c3a685c50a7e 0xde408883bf0786)) (q (w 0x83430b8285015a 0xecc00f80330526 0x7c1a9844f089a 0x87c088833a843f) (w 0x87e0568379003e 0xcec12ac2b30609 0xa3c69a831904ee 0xde4019801f0526))) (q (q (w 0xb741834335815a 0x2874525439f8d32 0xc2418381e105ba 0x331c1068617050a) (w 0xa4c1478d350632 0x2b400f83790066 0xee610f844f0766 0xee413b81350675)) (q (w 0xa3c69a8319043e 0xde4019801f0526 0x10242f34135815a 0x15bc182888d04e6) (w 0x19bc16e8be10bd6 0x2fac34c853f112a 0x290444585a11126 0x1b842f486210b3e))))) (q (q (q (q (w 0x5c4ec87991906 0xec08c81110e9a 0x2024444820d050a 0xa3c69a83190532) (w 0xde4019801f0526 0x1a64449421f815a 0x1e6c1dcc59f0b42 0x331c183888b05ba)) (q (w 0xc6410682850076 0x7c149828f1a6a 0xefe05683790066 0xc1457282b50ae1) (w 0x168444581f70b2e 0x18842cf853f1126 0x1e6451986e100ea 0x1d341d984cb13b2))) (q (q (w 0xefc08c8111043e 0x202410682850076 0xa3c69a83190532 0xde4019801f0526) (w 0xd5461643db815a 0x14743ba88951426 0x1d42b0843f0d42 0x213c57288930996)) (q (w 0x1d3444885710d32 0xad416e82b30362 0x290418283b3005e 0xc640fb8597198e) (w 0x7c149828f1a6a 0x102605683790066 0x224c210c4ef0a7d 0x834204888b0b42)))) (q (q (q (w 0x22041ed8885015a 0x10262cf8379026a 0x78449382b50609 0x34d418c858b0b0e) (w 0xcc00f8293051e 0x142a211c0ad06f2 0x12241fb89eb0672 0x194c441888d07f6)) (q (w 0x158c35486a7112a 0x20bc2c4869f091e 0xc1c182810b03c2 0x2024439887d056a) (w 0xa3c69a83190532 0xed432a8785015a 0x270c00f82930846 0xec3e489b71126))) (q (q (w 0xa1431087c51356 0x2204204820d0066 0x1cba1fdc379026a 0x2df403685270bf6) (w 0x213c32186eb0e36 0x6ec0d882a90e42 0x7841038883060a 0x196454685890d46)) (q (w 0xed41fd8891124e 0x224c4e1868f0846 0x21f41ba803b06ee 0xc64162888710e6) (w 0x2b4149828f1a6a 0x26ac3e783db110a 0x2dec3e489b714ea 0x102431087c5145e)))))) (q (q (q (q (q (w 0xcc14c8809050a 0xde409a8881003e 0x214c203406d841a 0x19d43b383e1174a) (w 0x14fc5bc8bf30b8a 0x1b418c8b3909de 0x185c05683330b06 0x7c149828f1a6a)) (q (w 0x4d444083db110a 0x2de2036c03306f2 0x22f42b8420789de 0x81c44985130d12) (w 0xc1415a82dd1122 0x26dc036888b03ee 0x221420486210f92 0xec09a888107b6))) (q (q (w 0xc641068617050a 0x7c149828f1a6a 0x1b605683790066 0x1d431f8b77087d) (w 0xf0c5728a8d1102 0x32c444885710d42 0xecc01782a9056a 0x144c52083050ac6)) (q (w 0x8340fb8a45198e 0xde41478d350632 0x1b430b8c87015a 0x4d6019801f0526) (w 0x157c2ae86a10bf9 0xce4287437586d2 0x5d444083f713d6 0x83414284c90932)))) (q (q (q (w 0x1b414c88091112 0x220c1cb801f0066 0x22342f5830706f2 0x158c32986a90d4e) (w 0xad418281e10b12 0xdd444a8a8d1122 0x26ac4db86890caa 0x168431087c50f92)) (q (w 0xa1401d81351116 0xa3c69a8319041a 0x2b4019801f0526 0x4d61bc889300da) (w 0x7dc52583b3043d 0xc1c182833983c2 0x83430b8285056a 0xa4c1478d350632))) (q (q (w 0x22140568033003e 0x2b21edc379026a 0x7c01982850672 0xce61bc820d0c2e) (w 0x2214404803b13b1 0x7c019829906f2 0xbc572874c87f7 0x222c2898a410ae2)) (q (w 0x1e6437086210b42 0xce418282b307f6 0xc641068285066a 0x224c056828f1a6a) (w 0x120c4428293190e 0x185c0198299026a 0xefc1bc801f00da 0xf6c09a8379110a))))) (q (q (q (q (w 0x2214265821e826b 0x9cc650853f0abe 0xc1c182827703ee 0x34d418c813500da) (w 0xcc00f8293051e 0xfea10fc0ad06f2 0x167c2af86210a96 0x87c16e869916f2)) (q (w 0xc641068285026a 0x7c149828f1a6a 0x1b405683790066 0x4d663387c880db) (w 0x266210fc5a314c1 0x332219ac9850b42 0x348400a83398032 0xefe147829303be))) (q (q (w 0xa1401d81350c41 0x1d3a09ac20d0066 0xa3c69080150032 0xec4dc43db8526) (w 0xfee1068033050a 0xf6e4b7831907b5 0x1d62203c3190031 0x25ec00780150032)) (q (w 0xa3c18c83230813 0x29403644238432 0x12860868bc2891f 0x27c07b820f144e) (w 0x45c663420f9996 0x3400880f68967 0x2b40b489dc8993 0x1336036801f0126)))) (q (q (q (w 0xb4407b80110eb1 0x65c200450f92f6 0x22c428e86550a36 0x1f1c50983551572) (w 0x280c3ad85eb1586 0x185c14286a30d5a 0x1d5c1ca8397041a 0xb4407b80110346)) (q (w 0x123c266850f14be 0x7c147806d0526 0x28921aac0ad0066 0x149607b84cd822e) (w 0x2b42878a5f05a2 0xa4c147848f00da 0x1b2287c033003e 0x29a44dd413f827e))) (q (q (w 0x346c1f68ca509a6 0xd144378489029e 0x83430b81a3034e 0xa6441483090016) (w 0x6ac4b5835512ba 0xcc00f850f00da 0xd1624780ad027e 0x297c1e782dd0029)) (q (w 0x4fc1848307068a 0x123c14782930a1e 0x185c00f8033015a 0x16243508a50827f) (w 0x1f1432b89ab12da 0x26b44b18621026a 0x834019828512d2 0x329209ac13f0d06))))))) (q (q (q (q (q (q (w 0x1acc24486cd055e 0x219c4aa8ce315c2 0x188430f85a10bd2 0x4d42ab87990dc2) (w 0x67c0a0816900be 0x9cc16e82b505b2 0x331c184830703c2 0xccc0ee83190346)) (q (w 0xcc14280ad0076 0x6ac005813f041a 0x4d6036801f0126 0x1544290869f1431) (w 0x18844a987cf13fa 0x25bc16085a10d52 0xddc1998cc7060e 0x83414280ad0076))) (q (q (w 0x544b08013027e 0xcc149828f026a 0x294036801f0356 0x15ec054403b80da) (w 0xf6c0fb830b0b2e 0xc341fd859f0b42 0xa4c147813f015a 0x67a09ac033003e)) (q (w 0xc2407b82770942 0x1b405681df026a 0xcc00f8293051e 0xc643a08524826b) (w 0x1b4056803b026a 0x1b40568117003e 0x24c38f82828077 0xc64690406d83ee)))) (q (q (q (w 0xa6c4bb875301ee 0x4d42038d00826b 0xa3c149897700da 0x1b60fb8a450536) (w 0x2b209ac3f70bad 0xec00f803300da 0xc640b4820e80db 0xa6c4bb809f077e)) (q (w 0xefc18c820e827f 0xec14d8977013e 0x8360568033003e 0x121c0d383cf088d) (w 0x17fc0d582dd056a 0x2c444d38283022e 0x834009805d00be 0xefc18c8299027e))) (q (q (w 0xec14d8977013e 0x27740568033003e 0x4fe00f80ad013e 0x7c056809313b9) (w 0x6415982ce841b 0x9dc3a9810d055f 0x2b41068aed0132 0xa6c4bb8293051e)) (q (w 0x83601d8033003e 0x9dc0ce82af0ea5 0x25dc149828f0132 0x1a043a942af8536) (w 0xec14d813f00da 0x13240568033003e 0x2b415783bf0632 0xcc00f829b12ee))))) (q (q (q (q (w 0x1722036c20d0076 0x6ac4b3848308b6 0x4fc4a48299104a 0x2564049805d0506) (w 0x1b40ab886b02d2 0xcc00f829b041a 0x7c01d8aa90076 0x221200fc3790066)) (q (w 0x18c454480c518a2 0x26d4427859f0a52 0x2254441888b02b2 0x1ac40f081f70e9a) (w 0xa402b86a50d56 0x8ac51d876904fa 0x1e8c1c18323105e 0xa6c5e0830d064e))) (q (q (w 0xc0a019c01f10f6 0x34bc0f5827d067a 0xcc5148c0d06ba 0x7c43d829b1782) (w 0x21ec6a08a288077 0x34fa036c29b003e 0x1b4056c2170d5e 0x3034659835d1a5e)) (q (w 0x1b614d8bc11452 0x202209fc01f10f6 0x2954044888116ce 0x55e03a801f10f6) (w 0x8ac5388cc304f9 0x8362728d4882d3 0x220c29086ab1511 0x225400f887b0d62)))) (q (q (q (w 0x55c22280a2855f 0x80413f80c50b2a 0x5a413e8631065a 0x148415782430456) (w 0x1aac35885711106 0x2234193882f061a 0xa6c00f887b0d5e 0xafa0abc89514ce)) (q (w 0x340ec822b1a76 0x90c15742b38022 0x20bc18681570566 0x7c43d8383064e) (w 0x26f4347415794ce 0x21ec3528156859f 0x12dc2694157803e 0xe4c1d88b27068b))) (q (q (w 0x15c42ca85b90abe 0x804316863114ae 0x9f40b486a50d56 0x74c1158a710566) (w 0x2e021aac6af1782 0x157c44084d507ee 0x17a4317845308e6 0x1f945178a130d76)) (q (w 0x2a34294868b0fc6 0x1aac35888911106 0x2254449801f10f6 0x22341868d3f0b3e) (w 0x90c0d8884f0d5e 0xc9c1c1815706aa 0xa6c00f887b0076 0x7c43d86a5027e)))))) (q (q (q (q (q (w 0x4fe06c81708077 0x22041aac3f7173d 0x18bc22984730abe 0x1e1450986bb0bd2) (w 0x1a2c3f187e5145e 0x22444418a8d0a52 0x7c43d86ab0d62 0x34fc2cf88951126)) (q (w 0x223418682430d4a 0x6c4427829b0d5e 0x7c43d803302ae 0x151406c811a82af) (w 0x55c0ec822b0566 0xec19383830066 0x9f2019c01f10f6 0x2b61a0803b815a))) (q (q (w 0x7c43d803300d9 0x1b62158a7c8067 0x303465980ad1915 0x2a0a056c29b1452) (w 0x23fc47e8ae30cae 0x273447d86a50652 0xc3410e81690d56 0x18bc2cf85e9015a)) (q (w 0xcc1be829b0c62 0x28e20abc1b50656 0x23dc1bbc19507ee 0x9fc4768237028a) (w 0x23ac05186b100fe 0x20440ab845308e6 0x3e4019837d036e 0xcac009829b187e)))) (q (q (q (w 0x51469841578222 0x23ac11b88f7157a 0x6e4062847504fe 0xdf447788570656) (w 0x55c14d810508a6 0xcc1be811110ae 0x170c2b48c7287f7 0x32cc1a78c8b11fe)) (q (w 0x23f2203c29b1452 0x23fc24d842b9612 0x23ec35286b10652 0x8740b486ab139a) (w 0x41441a8407061a 0xfec318862f0bd2 0xdf442b815711de 0xcac14d8c3f0066))) (q (q (w 0xca421541058222 0x23b410e8521139a 0x1ac41158d3f11fe 0xc3447d86af0d4a) (w 0x1aac1a6883511de 0xd840d681b11452 0xa6c088832b020a 0x36c06c803306fa)) (q (w 0x5bc11588a0820b 0x7c3d182ff04fa 0x55e14d8c3f1782 0x145a0b4c10b0371) (w 0x157c542880d096e 0x25c0fb816908ee 0x9f431680c5002e 0x99c1b581471142))))) (q (q (q (q (w 0xd7c51d85df04b6 0x9ac00f81d903a6 0x28a414d8c3f1782 0x1afa0b4c10502ae) (w 0x195c294870f02c2 0x126424b8915120e 0x203426789170912 0x11cc2af8a850792)) (q (w 0x58600f847b08ee 0x298c53e8ab5099d 0x19fc2e383a70752 0x584318862f040e) (w 0x7dc00b834f1782 0x24641b3885905ca 0x5bc0f5852b06d2 0x5a414d8c3f1142))) (q (q (w 0xcc08281571452 0xfac01e4161803e 0xec42758b78807b 0x3241f384790b8e) (w 0x8e402a8d3f007a 0x2f040dc808904fe 0x7dc0f58017187e 0x584085829b02de)) (q (w 0x14ac172836706d2 0x7c450816f03d6 0x55c514829b187e 0xc1201ec169020a) (w 0x34bc0f5827d067a 0x28a40b4803d06ba 0x41414d8bc102ae 0x32cc01d8c8a807b)))) (q (q (q (w 0x8d41938a29181a 0xf4195889d0236 0xdf414d8c3f020a 0x85c6a0403b8066) (w 0x1b042f4862d007b 0x23fc0d688570a66 0x28a41a78c8b1966 0xcac0da88ef064e)) (q (w 0x32614d803306fa 0x1554229803d0c61 0x14cc06487ff13fa 0x32cc47f81ad10ae) (w 0x23bc1938a291916 0xcc1be832b036a 0xa6c1f140c98536 0x8743528b86820b))) (q (q (w 0x74c0f681051452 0x26fa082c32b0536 0x340d2415788b6 0xa6c01d82810056) (w 0x1a9453e41618656 0x2f0452c85c7074e 0x1a9469f41698536 0xf8e14d816903db)) (q (w 0x28cc2ab8585078d 0x8dc1f143c788b6 0x5840fc802904fe 0xa6c5e082b3160a) (w 0xcac0828c8b1452 0x6e2082c03306fa 0x113a0b0c47508e6 0x2a4a0fcc2810cfe)))))))) (q (q (q (q (q (q (q (w 0x18c40b481f904f2 0xca4064803b02c2 0x26bc14d8bc10032 0x28a41158105046a) (w 0xcc1be832b1916 0x23b42908c0682d3 0x23fc358868f0cae 0x23bc352859f09ca)) (q (w 0x23ec0b481b103da 0xca418686ab11fa 0x2f0464580191452 0xdf406488350536) (w 0x8d44d7822b0066 0x7b20b4c1050656 0xa6c1b08a29043a 0x2b20fcc32b0456))) (q (q (w 0x7e40b08631043a 0xdf4064829b02d2 0x21d2056c32b0066 0x23fc47686570fce) (w 0x23ec1be86a50d62 0x23f418686ab02d3 0x80464585b71452 0x6dc0518281092a)) (q (w 0x23ac082832b0536 0x9e62cf803306fa 0xca4355816911f9 0xdf4186821d0032) (w 0x109424a41698b3e 0x28a42038c8b0bd2 0x9e447781b902d2 0x20d4195829b1782)))) (q (q (q (w 0x23ac08289af0192 0x5a6019837d10ae 0x8ac47b829b03da 0xdf4056832b046a) (w 0x1fdc0ab41ed8066 0xc3419488fd0d4a 0x28a440888ef0032 0xd840d781b103f2)) (q (w 0x26bc05688eb03da 0xa6c5e082350456 0xdf406488350656 0xd32056c1050066) (w 0x4c02b82bf160e 0x1ef458641ed8656 0x7b44d780a302b2 0x6bc5148d4f0402))) (q (q (w 0x414195803b06c2 0x7e614d827f04fa 0x2b9c352826500d9 0x18bc0c38c7d0b6e) (w 0x2440b081b90c62 0x85c69f406d8536 0x7b43528c8b06be 0x9f4195803306fa)) (q (w 0x7b614d80ad04fe 0x5a463e85b71651 0x7b405180c50c62 0x9f413f81f900da) (w 0xdf414d88f7015a 0x414064832b0066 0x51a019c32b0d5e 0x1b614d826b06ba))))) (q (q (q (q (w 0xe9c30186b10fe5 0x28a42e3867f0f46 0x2f04317806d179e 0x2b60fb81eb0536) (w 0x28a064cd5313f1 0x1b4056876900ae 0x7ac14d8bc10c46 0x56450f406d83ea)) (q (w 0xc9c02b80a302c2 0x18c40fa8a290ed2 0x7ac0648a0900da 0x9f413f8bc10076) (w 0x34ba036c29b0066 0x1e0a056c35f06ba 0x1824305863119d6 0x1b43d180c50c06))) (q (q (w 0x32450480ad1452 0x9f413f81eb03ee 0xcc01d829b1782 0x2b40f5830280db) (w 0x8ac3d18a29067a 0xec14d8bc100da 0x2f044fc406d8066 0xcc0f5803b0536)) (q (w 0x19542798b788193 0x15543ca8a130d7e 0x7c08e8d1d0a66 0x4c4ef410588a6) (w 0x5842af80a30d36 0x31418381050372 0xdac0a3891910b2 0x76451d877f0bbe)))) (q (q (q (w 0x7c514834f0192 0x1b401d829b04d6 0x32601981f503d6 0x1fcc22485111565) (w 0x18c43c1867f14c6 0x2f0404881610372 0x28c00b8b44820b 0x330431880c50372)) (q (w 0x41619381051782 0x270411286630e4d 0x116c01f85a9078e 0x227c48280a302ae) (w 0x7c40980751216 0x310424e414789ca 0x195432b89150ca6 0x24520b0c01b1232))) (q (q (w 0x167c2c486a90aca 0x1f8c31889071356 0x352434684530a42 0x25c45081611382) (w 0x6c448484e5028e 0x244407a8105035e 0x24642f486030c16 0x28ec4cf8aef122e)) (q (w 0xc8c17d8837048a 0x32418683270f46 0x7ac0fa81f7121e 0x2f04135801f03c2) (w 0x1b4019803b0536 0x2adc12f8aee8193 0xc2414d8bc10f46 0x9f400f809d1142)))))) (q (q (q (q (q (w 0x41614d816f0502 0xec01980c90611 0x344608b5c828f 0x18bc52c80c50146) (w 0x1e8c18f825f0616 0xec5e08105028e 0xa0413e806d0066 0x2d5c14d80c902de)) (q (w 0xce01d80330192 0x2fd201dc29f1aa5 0x2f3c29f8699097a 0x2a41518cbd0b86) (w 0xc8c52f8b070576 0xcc51e8b1f0076 0x12f4355867c80db 0x32cc29f86990193))) (q (q (w 0x4165e7835d0646 0x51e0c7837f1171 0x307c08282a30076 0x1b41838305005a) (w 0xcc51e8b1f0646 0x36411e834c82c3 0x1abc2b841698026 0x58433784cb0b2a)) (q (w 0x1a6408282a303fe 0xc140168c1f0a7e 0x28f4191806d060e 0x1d32036c033163e) (w 0x6440dc410586fe 0xb9c2b68bf90982 0x2fe407781b882c3 0x234c1d9877681df)))) (q (q (q (w 0x3cc25281b116c2 0x1fc0b082e901de 0x20cc40788e1119e 0x272a077cb1f06fe) (w 0x1a2c0b0c4df062e 0x115c315859f0d12 0x17a42f985f108a6 0x26dc3bd85d5087a)) (q (w 0x1cc439987350f6e 0x1f454683f704e2 0x223440488931106 0x22444408895105e) (w 0x21f4439888710ee 0x17402a8ac701de 0xb1411089b300c2 0x5a42b88ba903c2))) (q (q (w 0xb40ff8a3d03b2 0x75458f8305060e 0x1a2c126816081df 0x167c13886bb0d12) (w 0x165439b89b70fea 0x1e3c3c4878508aa 0x14243b783b3079a 0x2a341fb85290a8e)) (q (w 0x224c441884f00fa 0x2254417888d1012 0x221c43b88911102 0x1f62b8887d10e6) (w 0x2fe4079856d05d1 0x2b1c0dc807d06fe 0x50402b805f02ba 0x78416280ef069a))))) (q (q (q (q (w 0x7640b481d503fe 0xc1c182802d147a 0x41444c407d963e 0x1aac358807c81df) (w 0xa140368c790d4a 0xb40778389054a 0xc641838169060a 0x764583835d163e)) (q (w 0xc1c0858033147a 0x2c7c18c8a3d160e 0xa8c558407d8066 0x5862728c72820b) (w 0x51a0c7c10b060d 0x1f4019829f0546 0x7b60198c78828f 0x2d1c0fcc37f1a69))) (q (q (w 0x87603e8033163e 0x153421d8a630ac1 0x2a1431786090c16 0x23340ed81b117f2) (w 0x14840c2424d86fe 0x182434788e30fda 0x616318862f0b3e 0x238c29086ab1085)) (q (w 0x1a3c2cf862d0c12 0x114c2ab8797136e 0x93446984e5030a 0x20cc46888e1061a) (w 0xcc51e832706fe 0x61610e814700da 0x1f8c126c3f7098d 0x8a4546868b1102)))) (q (q (q (w 0x22442cf845308e6 0x1a94355862d0c5e 0x223443b830d147a 0x2202132c8831126) (w 0x114c239822908c6 0x26dc345859f0ff2 0x1aec3fa87fb145e 0x22343558891151a)) (q (w 0x225429488951126 0x9942f486090c16 0x51c51e81b1109e 0xcc43b821d061a) (w 0x614441806d03da 0x221435282ae843b 0xc9c0c2882f043a 0x1b40198a3d061a))) (q (q (w 0x30340fc88b880db 0x1f40198a3d00da 0x85c23e406d828e 0x32cc0e986ab1a7e) (w 0x7b4036831f0712 0x1f40198b1f147a 0xdfc46c406d828e 0xdfc471407d9116)) (q (w 0x14cc6a44147912a 0x1ac4036418589ca 0x3062019c033147a 0x1a2c467859f0b42) (w 0x1fec3c289b71602 0x17ac29486bb0fea 0x1ac446d857111a2 0x1dba036c6350d5e))))))) (q (q (q (q (q (q (w 0x7b622e83f700fe 0x1a3434584e71715 0xcc03688dc83f3 0x215451e8877028e) (w 0x1b651e845f0362 0xd4210ec67d040d 0x17ac34c85290b3e 0x1ac446d867d11a2)) (q (w 0x6c442a86af0d56 0xc8c5fc88dd03b2 0x2f1c67e4229850a 0x9960ea82130436) (w 0x8a413281b7054d 0x872114c32317f2 0x2f3c3d0835d17f2 0x1aac51e421d8452))) (q (q (w 0x159424986bc8453 0x168426d82658bd6 0x28f40f081f300fa 0x238458f814711ba) (w 0x1662138c8df069e 0x10fc30d83b30b3e 0x1fd43fe8a2f0dc2 0x9c41e042798d7a)) (q (w 0x30341ae88b90452 0x2384036830d0712 0x28f458f8147043a 0x22d430f42298066) (w 0x1ff43c286e10a12 0x51429486bb0fea 0x1ac446d88d10bd6 0x28f40d888550d5e)))) (q (q (q (w 0xa1443b803311ba 0xace1ac81cc84e3 0xb9e6078213178d 0xc0e31e85011745) (w 0x29ac53a8a130ba2 0x159430e87c50f8e 0x1ac446d88d10bd6 0xb9c46f85a10d5e)) (q (w 0x8a4142827100fa 0x874470806d061a 0xcc46e8b1f147a 0x81c470406d828e) (w 0x1b422f86550cae 0x1b651e8b1f028e 0x25ec4bc865712fd 0x280c32b8d1e80fb))) (q (q (w 0x3c00a80190eb2 0xff4395420780fa 0x65428485d301fe 0x1e9c388878d0f6e) (w 0x87600f87af0f5a 0x1ce307807304d1 0x168c0e6874b0832 0x159410e85890b4a)) (q (w 0x1d42f58529130e 0x263c4ae81e103ee 0x1ac40a0827d04fe 0x32c15c834d0d5e) (w 0x265411582450eb2 0x8a64378935117e 0x9c61af828f0ed1 0xd4600b8013171d))))) (q (q (q (q (w 0xdc30e82110f91 0x119c53642118516 0x8440e6874b09ce 0x212433186610bd6) (w 0x266419a8827131a 0x15e44c989311176 0x197c114884a8423 0x84454686570cba)) (q (w 0x7dc35780730832 0xcc13e81e103ea 0x9142bc8327061a 0x9c41a881b70362) (w 0xa3c1af822b00fa 0xc8c18f86ab040e 0x2cf2108c06d0632 0x26442b285891356))) (q (q (w 0x3842b589890d5e 0x280c0f081f705fe 0x2674186809d04fa 0x445c742299336) (w 0x8a41e3c0a3001a 0xd4413f8211132e 0xa3c11581b704e2 0xc64019807d040e)) (q (w 0x1b4355831f0646 0xd441e3827e8423 0x6dc11581db04e2 0x2a02114c06d051e) (w 0x256c34585eb0a52 0xcd44c6899b10da 0x219a19ac9931332 0x271c1e3c9550a52)))) (q (q (q (w 0x158426c84d70766 0x1db428443e38a3a 0x2e8c4c089571492 0x284c3f189ab0f0a) (w 0x16841e343eb8fca 0x262a1e3c3eb07c6 0x26221f1c98315a2 0x26ac1f18a49078e)) (q (w 0x16321e3c68d0fc6 0x14a42b285eb043a 0x21bc4c3898f12ba 0x265449a899d1096) (w 0x135c1d983c71126 0x38419a84d309b2 0x1ac423581710196 0x7dc17f86af00e6))) (q (q (w 0x1d4114827d03c2 0x5041a881b1036e 0xd7c115827104fe 0xcc0ed8245051e) (w 0x1aac1918327061a 0x1e8a10ec21100da 0x8a6191897b0846 0x29d4509830315fd)) (q (w 0x1a2c3f187e514d6 0x25bc4b985a10aca 0x25dc4bc897f12a6 0x9c41c387a284e3) (w 0x1aac18680330d5e 0x1b410e82290422 0x5400c81c88423 0x842114c57b001e)))))) (q (q (q (q (q (w 0x7dc28942118d62 0x1b4019821104e3 0xc7c10e82290646 0xac4054406d8632) (w 0x87600c81c28423 0x3032114c1df002a 0x12dc33e4303851e 0x265c32b8992866b)) (q (w 0x21bc294895c86a3 0xf8e0f580ac878f 0x2ae40c587071001 0x23da1f5c35900d2) (w 0x29ec30e43fb8d86 0x101e2b285a10c7e 0xd6a212c24917d9 0x215a1adc6ed0e8e))) (q (q (w 0x220a215c84f06fa 0x155422ac5210d62 0x11a430f87cf13fa 0x6bc0198a731012) (w 0x115e19581b114ce 0x117e2aa85211579 0x11a430f87cf13fa 0x299c22b837d1022)) (q (w 0xd6421581af0362 0x29cc195824f0bf2 0x11a422f424f8066 0xa2c169835a88bf) (w 0x7c2f58ac30d76 0x23dc476852105a7 0x23c444d86af0d62 0x1e543708a1308d2)))) (q (q (q (w 0x29cc408845f0f32 0x299c0d7824f0066 0xd6e195842b0362 0x1b8450982d316fd) (w 0x93c2aa87990f2a 0x2024234888710e6 0x299c0d7835b06fa 0x29cc195842b0362)) (q (w 0xd6c1be84550066 0xcac21581b114ce 0x220c1be88ec85a7 0x14a422fc6b106b7) (w 0xb4c23ac32b08e7 0x23ec32b88fc88f7 0xdf4546889088fb 0xe22247c6b508fa))) (q (q (w 0x123a249c32d0526 0x29ac3fa86bb0852 0x88411a85d5082e 0x1aac1f6847b163e) (w 0x1abc1fd85eb0d62 0x126e0198a730656 0x224c245831303f1 0x15cc41788791122)) (q (w 0x2bfc0a2838f037a 0x26dc28485050baa 0x1fd43fd878514d6 0x1064214848f0d76) (w 0x11ec1698357049e 0xd6c35583ed036a 0x1abc1fd85eb0d62 0xe3e0198a730656))))) (q (q (q (q (w 0x46c15f81dd1581 0x105c005801300be 0x1ac424d838f0822 0xcac0da834f0d5e) (w 0xa1467f844c857f 0x22021c7ca55012e 0x2a1a208c8eb06fa 0x7e40ca831700f2)) (q (w 0x2afc1f983fd01f2 0x122424885090916 0x23cc47d88eb11fa 0x226c4788811106a) (w 0x1c3c0a28b0111ce 0x1e14400871106fa 0x1aec3fd89b70fea 0xfcc39243fd8bd6))) (q (q (w 0x137c0fc846100d6 0x21e444983130d1a 0x21cc443882f1012 0x6dc0198a7310fa) (w 0x15945a741f9836a 0x112450383b311ea 0x23ec47588fd08d6 0x7e41be8b0107fa)) (q (w 0x1fec3c289ab136e 0x123c35d87f50ffa 0x11ec1698357049e 0x1aac15f81b5036e) (w 0xfec2f586b106b6 0xcc539832b0d5e 0x2b1c67989ae83f3 0xcc34d8b370ab2)))) (q (q (q (w 0x8ac4e643fd89de 0x3645fd834d0cea 0x134c5b7801b1962 0x1c3c2448b2f17e2) (w 0x195435d87f50f0a 0xafc0da86b507fa 0xd3c24985eb0ae2 0x1f0c27788f3163e)) (q (w 0xdf440881ed0822 0xd6c1698145036e 0x29cc23d86af07f6 0x1aac35881f90066) (w 0x2b1c55744298656 0x10a40058235012e 0x7b420882bf163e 0x5140db837d1022))) (q (q (w 0xfec358835b05a6 0x29cc23d832b0d5e 0x8ac03941ed8066 0x300463683870486) (w 0xd3c35a845308d6 0x7e40db82d302f6 0xfec2f5838f03da 0xcc53982bf0d5e)) (q (w 0x2fea039c32b163e 0x1cc5038b390982 0x195435d87fd0dc2 0x17ac15f847b0d6a) (w 0xcc53986af07f6 0x7b43e184ef1112 0xcac35586b103f2 0xff404b8ac680e7))))))))) (q (q (q (q (q (q (q (w 0x2c7c3e18073166e 0x15c435882bf0066 0x7e419586af0d56 0x46a039c1ed1112) (w 0x1354267802901ba 0x8ac1d9827f04fa 0x167c1c382430f22 0x2c7c2778add0d36)) (q (w 0x220422e8889036a 0x29cc19581b71012 0x2e5c56e40dd8066 0x11741fb84ef01ba) (w 0x222440480731102 0xd6c2f581f903da 0x1abc35586b107f6 0x11ec0198a730d6a))) (q (q (w 0x2042039c32b036e 0x29cc29d845d06fa 0xdf447a40dd8066 0x1684345411b9116) (w 0x17ac35788f683db 0xafe636861e83f3 0xd3c0dc832703f2 0x1b8422c82d302f6)) (q (w 0x11ec1958bef0f32 0x1cc533803314e6 0x1ce4146438f86fa 0x2c6c30f83fb8416) (w 0x2ac0fc83fd88b2 0xdf444d88f1071e 0xb4c1ab824f1a2a 0xcac5f787990dc2)))) (q (q (q (w 0x299c0198a7308f6 0x13ec1fe41f980e6 0xb4c1ab824f1a2a 0xcac5f787990dc2) (w 0x299c0198a7308f6 0x7e4443887300e6 0x29cc27d832a871f 0xc9c15f81f90066)) (q (w 0x1b841c780ab0372 0x29cc22c8bef0f32 0xb4c0bd834f0066 0x7e60398a6708f6) (w 0x1c4a15fc6ab0655 0xc9c12181b90456 0xe3e58f832b0712 0x10441c782bf091d))) (q (q (w 0xb4c0bd807303f2 0x2a2c41743fd869e 0x1fec4fe89b701ae 0x224c1fe86bb0ffe) (w 0xd3c0198a73071e 0x299c23d82d302f6 0x21e40fc841100e6 0x35c2348c22871f)) (q (w 0xa1414c81b91012 0xcc5398b1f071e 0x1cc53382d302f6 0x20442348c24871f) (w 0xe221fec2850532 0x5ec1a781b9064e 0xe3c1be83fd05a6 0xcc539807314ce))))) (q (q (q (q (w 0x186a214c47b163e 0xfb44d2861f07f6 0x88411b88f70baa 0x10a4055809104fe) (w 0x1e4c3cc8a6b0dc2 0xb4c1ab824f1a2a 0xdf41fe88f11136 0x11ec0398a67071e)) (q (w 0xcac58f803314e6 0x802127c1f90822 0x23424989af1896 0xa0441a84e511fa) (w 0x11a440880910366 0x154c2aa84d908a6 0xdf41fe8a55049e 0xcc539832b071e))) (q (q (w 0x1cc533847b069e 0x1ce58f81f90822 0x236446837d11ed 0x1cc0fcc5eb0d5e) (w 0x1ce0198a730656 0xcc53981f90655 0x93e357832a83f3 0x37606e81b714cd)) (q (w 0xcc539843d1a32 0x29cc22c80dc85a7 0xdf447d40dd8066 0xe3e0468a4f0aca) (w 0x12b4112872d0eb9 0x62c0c485070496 0x896026838d003e 0x16841dc837d11f9)))) (q (q (q (w 0x1aec3fa89ab0b12 0xd6c247867b0a52 0x1aac3588c93071e 0x10ac0eb8c890236) (w 0xd7c1ae8361139a 0x29cc19586b50706 0x78412781f90066 0x305a125cb1f04fa)) (q (w 0x85410086ab0ae2 0x274125827d0712 0x93c1958b1f04fe 0x2a5c0c38c98842b) (w 0x6c13e8033042a 0x2744d7824b0712 0xcac58f8a5504fe 0x136445788fc842b))) (q (q (w 0x204441a8c8309ca 0x6c422b8a6706fa 0x1cc0198a73035a 0xe1c14c828503f2) (w 0x169408d424b963e 0xfac3ae86dd182e 0xd6c38781450916 0x1aac358857111f6)) (q (w 0x23c444d88e70656 0x2ae43fa878506fa 0xcc5398073011a 0x18741ea84610b3e) (w 0x2ae43fe86e10c3e 0xa14127808d00e6 0xa4c14789cd058a 0x92c21582991022)))))) (q (q (q (q (q (w 0xcc53981f9042a 0xcac239837d163e 0xee610a824b0856 0x85412584750855) (w 0x113c01889ae87f7 0xc422743fd8506 0x2c7c19d83fc8853 0x174c527811a8677)) (q (w 0x14241f68225140e 0x1aac443808d1a2a 0x89619586b106b6 0xd3415b81550675) (w 0xf5423082250282 0x1b8430f861d08a6 0x1ff4383878514d6 0xfec55c88010fea))) (q (q (w 0x92c21583b91012 0xa3c1498385139a 0x2c7c10a82850532 0x1cc0198a730656) (w 0x856127808d03f2 0x187c01082470e55 0x1b8416984390baa 0x5340a48a2f14d6)) (q (w 0x2ae440187f50ffa 0x29cc68a801f0a52 0x3740fc80730066 0x23410a841107ee) (w 0x1f3455c42d3849e 0x10ac0d88a670a42 0xcac358835b05a6 0x234039803314e6)))) (q (q (q (w 0x85610a8411049e 0x62407480eb1a19 0x24381424f8316 0x21f410a42d382a6) (w 0xdf447382148677 0x325440842158676 0xfb4208845308d2 0x27f42ea8bef0aaa)) (q (w 0x2ae43fa87ff14d6 0x7e4039803314e6 0x85411b808d0442 0x117a19dcb1f0656) (w 0xcac19d83b98a42 0x1d7407f86da8677 0x19c07480ed032a 0x1c1c0c581890162))) (q (q (w 0x119c55c88010e22 0x11cc21543d588c2 0x299c19583fb8362 0x51422f43fd8676) (w 0xcc53983fd07aa 0x85411b808d00e6 0x226c4738879163e 0x20440d8842b11e2)) (q (w 0x299c0da8835036e 0x10421eac32b0676 0x23d41fb85950786 0x1aac358838f06b6) (w 0x175430d85630b3e 0x1ff453586e10ba6 0xcc5398ab90fea 0x23411081f900e6))))) (q (q (q (q (w 0xcac58f8215046e 0x6c4215847307aa 0xcee195833b14ce 0x10ac4178101049d) (w 0x155453381b1036a 0xdf4443887310fa 0xe3e1dc8a6686b7 0xee623a842b0362)) (q (w 0x27f430f828b06b6 0x1ff43ff87070dc2 0x1cc0198a731002 0xd6e19d832b03f2) (w 0xcc53983b91571 0x85411b808d00e6 0x8921dccb1f0656 0x299c0d8842b08ea))) (q (q (w 0x11a423384610822 0x1e1453584530a76 0x20043fa835b0e0e 0x1cc0198a730772) (w 0xcac10a823703f2 0x89619d837d163e 0x48440087070311 0x20bc2998c731572)) (q (w 0x6bc0d98a670856 0x29cc1128809036e 0x2340fc80730066 0x2c7c1958215046e) (w 0x102112c33b06fa 0x27f40c68555083e 0x48440087ff0e0e 0x40455c84e309ba)))) (q (q (q (w 0x10ac417853318e6 0x6dc0d781b314ce 0x7e4039803314e6 0xcac10a8237011a) (w 0x221c439887d163e 0x894066833b06fa 0x46c3558a4e8083 0x46e1958453140e)) (q (w 0x1ba43ae84af05a9 0x187c30d828b07ae 0x4840c680690236 0x21cc43e803314e6) (w 0x2b0a090c707110e 0x8240c68133016a 0x1d7423380ba85ab 0xb540be80ed023e))) (q (q (w 0xfcc04384110242 0x1b4c16986ef07ee 0x7c08086db0d9e 0x1cc0198a731a2a) (w 0xbd4443887310fa 0xdf440480cd05e2 0x1c1c37f86f70676 0x174c3fe86e11002)) (q (w 0x29ac2ea804b07da 0x88402083b90fea 0x85411b808d03f2 0x1061128b1f0656) (w 0x29cc0da80d714cd 0x47e19d837d0066 0x1c0c281804102a1 0x20bc080800905a6))))))) (q (q (q (q (q (q (w 0x27f42ea804b023e 0xee43fa87ff14d6 0x7e400f8225019a 0x85411b808d0442) (w 0x21cc43e8b1f0656 0x22ba020c33b06fa 0x224c37484ef0512 0xc3418783130622)) (q (w 0x1cc0198a731072 0x221c439887d03f2 0xdf440486fd0082 0x5ec08e81b90676) (w 0xc44093806e819b 0xa2412b406f861e 0x187a090c6e91a1a 0x4ac0c680b50166))) (q (q (w 0x482059c7050dfa 0x3ac09280b90516 0x33403780b302fa 0x1c1437a8041110e) (w 0x20243fe86e11002 0xfdc04383f30d9e 0x2ae43fa8a6b0baa 0x8840198a7300e6)) (q (w 0x85411b808d03f2 0x1b4c3778b1f0656 0xdf468a887310fa 0x16bc30e406f8676) (w 0x93c076828b0eba 0x221c1f9806f0312 0x17543fe86e10e0a 0x1cc55c87f514d6)))) (q (q (q (w 0x7e4110803314e6 0xcac10a8237011a 0x21cc36d8809163e 0x1be19d837d10fa) (w 0xa2c1ff80dd1585 0xb4c0c5824f00d6 0x7c36d876b00de 0x1c14443887310fa)) (q (w 0x29ac2ea87fd0dc2 0x29cc0398ab90fea 0x2340fc82210066 0x2c7c1958215046e) (w 0x1be19d837d1012 0x1c140378d0f08bd 0x62a037c32b00e6 0x20e2025c04b00ce))) (q (q (w 0xf441eb802505de 0x2bc0e6861b0e96 0x1b84509828b016e 0x19e03580350ffa) (w 0x1b741d981e30049 0x2c4208875d0892 0x2b0c229853b08ce 0x1ac07680eb00ce)) (q (w 0x21f40c5818907d6 0x1bf4020888710e6 0xfb43fe86e11426 0x1754025806f006a) (w 0x29cc55c87f514d6 0x2340fc82210066 0x1c1458f8215046e 0xdf4404832b00e6))))) (q (q (q (q (w 0x161436b40258676 0x186c05783d70596 0xfdc208811b0c3e 0xc44376870102a6) (w 0x4b4187831305de 0x7c0be80690166 0x21cc046803314e6 0xfb437e837d110e)) (q (w 0xd400187050096 0x1d4563888a80cf 0x119c30d80bb0b46 0xfdc1f984110e96) (w 0x1bb40e6870102a6 0x29cc00f828b0512 0x221c439887d0066 0x1042034c3ed0dea))) (q (q (w 0x114c29d8075089a 0x3ac0348ac30172 0x94033818d01da 0x12c0378003006a) (w 0x10419d837d1012 0x1b843fd87050dea 0x17541f685d30ffa 0x1cc55c87f514d6)) (q (w 0x7e4110803314e6 0xcac10a8237011a 0x32542084003963e 0x299c2aa8bef08a6) (w 0xcc5398b1f036e 0x6c46108a66804b 0x9440480030856 0x1fd453585d507da)))) (q (q (q (w 0x1cc0198a731572 0x8dc046822103f2 0xdf458f832b042a 0x90c1c440038676) (w 0x299c4ec84e51126 0x6bc0d8824b1012 0x8ac0198a7306c2 0xdf41958b1f042a)) (q (w 0x11cc00140258676 0xe012842b0656 0xc3ff84731571 0xcc53980250856) (w 0x85411b808d00e6 0x2ae2001cb1f0656 0xc3ca8a1307f6 0xcac10a8237011a))) (q (q (w 0xcc5398073163e 0x1e545098ab9071e 0x1cc0198a730006 0xcac10a8237011a) (w 0x14cc19b4003963e 0x47c533842b0f2a 0xc41781b5035a 0x8dc046833b06fa)) (q (w 0xcc5398073042a 0x1c5a001c32b163e 0x187c10582870dda 0x9600f84690c36) (w 0xd6401281b31011 0x1b845098ab906ae 0xc17587990f2a 0x35c2f5888710e6)))))) (q (q (q (q (q (w 0x7c357887a804b 0x22144178025111a 0x106019888e804b 0x1b9c5614025804a) (w 0x20ba033cab90097 0x96012884f035a 0xd32034c6e11585 0x3002035c3650562)) (q (w 0x11a42aa87990dc2 0x223c43b828700df 0x1ce00f887b0066 0x21e14e82a10421) (w 0x23603981af1011 0x7c4057c1190611 0x21c1c4835f0422 0x7c43d80031112))) (q (q (w 0x474442808d0372 0xc8c54440b1804a 0x1ad415d80b1061a 0x221400f887b0006) (w 0x1ac40b840b1804a 0x7c418240b3869a 0xd741af800f063e 0x7c43d80030166)) (q (w 0x2c4046874d1112 0x2022058c8850e9a 0x5741a6808700e6 0x7c43d800306c2) (w 0x1bc40440739112 0x7c43d8003010e 0xa14019888f1112 0x2ce08e81b880df)))) (q (q (q (w 0x7fc5638cab1101 0xa8469a8319060a 0x220c44680b3053a 0x5b402f80570d5e) (w 0xc037834d0282 0xcc447801f10f6 0x2c4039884f0016 0x1be1c28025110a)) (q (w 0x21ec01984fb111d 0xf7434d4073803e 0x13944fe88930a7e 0x1b0463987ff09b2) (w 0xd7c69a831f00e6 0x21ec001834f06ba 0x213c019888f003e 0x2242039c025110a))) (q (q (w 0x13942a982ad0d56 0x213c0398bcf1126 0x21f400f887b0006 0x94442888710e6) (w 0x2340378033111e 0x5641a6406f910a 0xc8c157407386c2 0xd3406c8307061a)) (q (w 0x21ec00182b90d6a 0x444183408d803e 0xd7c69a831f0163 0x1bc15c808d06ba) (w 0x221400f887b0006 0x2eec5d1406f804a 0x2b7c5f7408d89ca 0x10cc4408be108b2))))) (q (q (w 0x6bc0638ac70a92 0x5c030805900aa 0x7fc11f8611054e 0xc1412c802d0426) (w 0x224c1918bcf060e 0x222400186b5011a 0xd043588025110a 0x1aac448806f068e)) (w 0x21ec357888d0bd6 0x96019888f003e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,12215107709),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(15,59),(18,8264925058226849546270),(25,1974430),(29,1121528810917257389),(30,8597034021494373867689),(32,10604118046),(37,14056981996249687916592),(39,124824321182498850242396171),(51,37783101309053563100954672),(52,15680295474736128458800),(53,6899906541816393212058),(54,76170628512829654730784814),(57,842270998262947987),(62,1135043461781430389),(65,13577312602188029493265),(67,8412557571359201697937),(80,62871780463815627778539664),(82,1515679),(83,927837191354318991),(84,1026919683100868776),(86,8412566580757278351528),(87,101167352037511),(88,101167352135827),(100,1135041810835923124),(103,13208386729564038815782),(114,1089999768255258822),(115,1121530463808970936),(119,783713206380085382),(120,8265136760400859725980),(122,15705358563),(123,58639691477383589835980938),(129,981886983818403975),(130,132503769112745),(131,74960116147105199498666038),(154,13355924648408021327914),(159,8043492070650799120522),(163,138550143336572),(165,3579078226249221644314),(170,936862534161784971),(171,36573843403002462444134417),(173,707150362641645626),(176,37783396461465089517789209),(180,56826413405907541311021203),(183,96768768655499),(185,24846642980786600741089406530492738447876611440646),(186,8412728724089973891266),(188,9298212923638247186507),(194,37783396497493886268317721),(195,128106460790951),(199,101167352135833),(208,783713756135899270),(210,108864201736338),(221,10846928735012546469894),(223,1094475325906272403),(225,873790146729820294),(226,873792345753075846),(227,873796743799586950),(228,124804368777350),(230,14905419600110310195234),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(244,819742550939803702),(246,13872496542763753201720),(254,819750800968704134),(255,1035923583082487942),(256,1035927981128999046),(259,76171477310752275358351477),(260,386607293668238145668766643469147292467217),(262,4464634536726974890009),(263,7637780809464249835658),(264,8412557571359201657000),(270,564559297457987292910505246854),(271,20771479616327189820265293140361281570),(273,1135039062526509102),(275,10994736881380318609451),(276,8412526040113757872262),(286,842268799374024842),(287,1053937981860438154),(288,1053944578930204810),(294,15237492540077366697998),(295,3166841946425577600608726120151796729356886022),(297,82209907568657337390530567),(298,828762948898177171),(302,960675626661731354803788120098),(306,2535588437306359771240771785031718),(312,74962256293718160435437736),(316,314458461093017578392584524678025190014990),(330,788223404620783751),(341,8265069165717538734161),(343,76171476932404269140918297),(345,1000293334364073782189368819741),(351,16308945054),(352,1089973376486105234),(353,1089973376620322962),(355,1002755310541218761608228102150),(359,4464580493531446706232),(360,68915560944106289157628051),(368,131953610571888),(369,102816551944246),(371,73450729886136926427553966),(385,102816686661805),(403,1515673),(405,12483739806),(410,1135041812513841332),(412,4624869764775942602002249773301894),(418,134704671662230),(421,842269348727054478),(424,9298249016208954138736),(425,936862533691826311),(426,856755460460896347352579309647),(439,41875732783974895613087122125630079148),(440,76473561164692741804105885),(442,76473561115158092832972972),(443,264946674421302464850402918414),(448,1751932144508583966),(461,931039717331005828323848421453),(462,1522279351784644626),(463,9187523484988258820246),(477,30226244894692669781499910),(478,1468229558448218118),(479,1026919682966675598),(480,8929075413172348158118),(483,9150566931049000927325),(484,1035941177416278150),(485,1697925785505693725),(487,75264635363083714307678375),(489,8929061902373466046630),(493,8486335540454650929254),(497,68915745429567472613580967),(504,12322906976431257542726),(506,116009685147786),(512,75264635363083714307678358),(515,2454458798891753094050231674617904),(516,1116991675178483832),(521,981897982156300426),(522,41875590789771370754909655534960590986),(523,1053962173263995018),(526,34714767393885933500583382057903757640672481845282),(528,136904768757943),(529,833266548257185912),(530,2028392006581302911773276692037642),(532,936862533154881671),(536,1085489020191482032),(539,8744810635517526139046),(541,1013422079767593006),(547,614091407762758543865824854162),(549,86867861291024),(554,6899793921034483900446),(561,12322906976431257542670),(567,932356186829086879),(568,9298244509316563935374),(574,9150675031733708955702),(576,72543851184605551442641040),(577,1080987069898670224),(578,8265100726655300206736),(585,136901815558313),(586,128104850071694),(594,1089990970819895442),(600,126034796753829742013726740),(601,1040432681274695839),(604,58639359327890676726710406),(610,123157517549664),(614,13087727775),(624,1026934524561440903),(628,13577366650333239771216),(630,1026944424662892738),(635,16242204843),(636,9187505493132019597506),(649,9150666051479267508390),(651,8597218685024296616130),(655,837769597994287247),(661,837768498281513018),(662,139100503318704),(663,842273746303697030),(664,9298086833846011830353),(668,1670892643272114214),(671,136904768684215),(672,9335079445721964413122),(673,9335079443521531822237),(676,1135030266232520860),(677,3023201),(691,194620672491619),(693,9298276032309361516649),(695,16242229475),(696,16242262243),(723,1040432130981437511),(728,931039717331005828323848421448),(729,13282196222757367775272),(730,13282196226605859799080),(738,1080992019110232232),(739,1117020816129196200),(742,69293514628534381390676508779802746962),(762,25577393810342749760629556947743772732714110763015),(767,100617260621974),(775,1135039063399416012),(777,8634058125027780444298),(778,12416630958),(787,1058442130840871051),(819,13724918087124272185396),(822,9298280541963685331113),(828,1117027414004367540),(830,1135041812513849524),(831,136355079839911),(834,103366375415984),(867,1139543212446687408),(871,14351864145614343323654),(872,837769598330044584),(873,14499438098204019736582),(874,14647012050793696149510),(875,127242025229758921382625287),(876,14942159955973048975366),(877,15089733908562725388294),(878,15089887040847405711394),(880,3481969),(881,235851754471504),(884,14315123789751604543522),(886,14647165183078376472610),(888,34155069318466083049578510),(889,3481873),(891,3547409),(892,1067481767030907018),(895,3547417),(899,3547421),(900,3121439),(903,12765709898993713274909),(904,3547423),(905,932341891634380945),(908,1801471740409659422),(910,1139547611231617208),(913,10883876259756947619846),(914,128452353245149422426865676),(917,163425616307353245215308726278),(918,3350827),(924,11252964273515818975266),(925,819754099772031030),(926,14757656497436332810258),(927,3187043),(928,828762948898119827),(929,3547447),(930,623996741945458426917663637672),(932,12765561280206010277917),(933,14942313105852063088706),(934,711649014735487006),(935,1035908187906162790),(936,1089951383434608754),(937,1080944184179867760),(938,2028448957264014187361744988487686),(939,702641815480746012),(940,1116972981198831736),(941,1053922586415644778),(942,15052993570294320398402),(944,15369625702),(946,1035943925054292115),(947,136903292166328),(951,27808651518889292021841934),(952,5111781311226121239412233716981960),(953,100067236249616),(956,3481935),(958,842274297670262931),(959,139100570378413),(962,3383643),(963,2535566147130842995796227769155598),(968,34156139369251542462447686),(977,8412548564159745613996),(978,3023207),(980,8966153560996902494342),(981,842269899086880907),(989,52896666536813259746492494),(992,14610325769466728251436),(993,1121529362753642697),(997,1121515066954801302),(1001,1670904189016703036),(1002,1616856045618741298),(1003,3449203),(1004,1085467577835462710),(1005,3039585),(1008,2454431560583041301546289728946210),(1012,14094090311),(1016,977397129965658290),(1035,6752292044734167334958),(1048,684627416971264024),(1052,3122240455364105195389349438561857214248787978),(1070,100617260753031),(1072,878300895263449260),(1082,104576695564619044209549341),(1087,1080992019110232231),(1100,783706608773414958),(1102,819735405792378934),(1104,837749804301860922),(1106,6936818044362321772691),(1107,927821796849270862),(1108,981864992377716826),(1110,1008886590141939808),(1112,37783212016548399215509552),(1116,810743601982406702),(1120,1094501715057696903),(1122,1135006073687965820),(1165,4178656753193337445729113929236614),(1170,1094475876803010707),(1177,623997044324487282064988283088),(1231,9335169526511208620205),(1232,8264925050529462878257),(1233,133055538405577),(1234,113813010628689),(1235,113813011112078),(1237,3383655),(1238,9150621011627119288416),(1240,9150666047626010296409),(1243,3449209),(1248,4464634536726706651192),(1249,13872496542763753201752),(1250,13614179061590926155790),(1255,74962256293719262832951494),(1256,118761216139399),(1258,68916778559838786648817806),(1259,1661872248267030542),(1261,981898531575742554),(1262,100615985512590),(1263,134702658117778),(1264,936862535705477259),(1265,132506722082992),(1266,14027399318),(1267,309521583996834513706021339174),(1268,309521583996834513706558095408),(1269,279807093823638639888784769041),(1270,1121528814205984944),(1271,1044962122311065775),(1272,3121505),(1273,29922832695026112912244742),(1274,6715330993791345016878),(1277,36574286124867379909812249),(1278,3514721),(1279,8929264565456209174663),(1280,2892123),(1281,1134987379708313724),(1282,35063091988392191936053318),(1283,127007553347786),(1286,67705712620638843091812430),(1287,1135028616763613340),(1288,792729753295634571),(1289,3416445),(1290,599232500292505204447992463560),(1291,8412539553661888675987),(1292,1135006074023149614),(1293,14315123807345938333762),(1294,9187577558973266985127),(1295,824241204979908742),(1296,842260551895662682),(1297,842269348257251467),(1298,1597590),(1299,932341340804694166),(1300,132503769120943),(1301,1135030266030686301),(1302,129204293681198),(1303,3383631),(1304,2892111),(1306,3416411),(1310,12483674270),(1311,12349472829),(1313,1040432130981970062),(1314,15503745190),(1316,13208413754460270542886),(1318,1616854395612954672),(1319,8929278060856559296542),(1321,72846340898429289400500397),(1322,932347939015483531),(1324,74962293209726508034556072),(1325,932332543839166510),(1326,100617059377294),(1327,16711983288),(1328,2535581007851665260734022372622370),(1330,72543814295617704243101838),(1333,3383659),(1335,945870834605670543),(1338,3383667),(1339,132506721845357),(1340,14497112214),(1343,309521584107542001946609549368),(1349,13872496542762679066649),(1350,9298275992726473170974),(1351,3416435),(1352,36574286205938771480215602),(1354,1053944579265749130),(1356,623994624443480996675914637468),(1357,9298244482926741102748),(1358,8892357580805304344770),(1359,87421510336535),(1360,14020088509751603503133),(1361,1589837195895308344),(1362,623994928445985477490598428826),(1363,1117027414004408500),(1365,3481963),(1366,103915594293390),(1367,8486322025257252274310),(1372,14020088508102268911676),(1373,932336942758183047),(1376,8412728721340859244694),(1377,13577366650333239574576),(1378,3449191),(1379,127007486197902),(1380,8412728729038447247554),(1381,3837359656632313913361),(1382,14094229639),(1383,262466865186225991416331452422),(1385,936862535503962271),(1386,113812742193227),(1388,100615380688935),(1389,986404327542407310),(1391,874060931337305936670510252112),(1392,3579078226249758515226),(1394,1058442130840731787),(1396,9298280542513307254996),(1399,9150670557827942441133),(1400,12765561280205473177629),(1402,84629271881429188815798289),(1403,2028466290842674116885172300431366),(1404,132506990739625),(1405,29319845722925073020043278),(1406,34155733486843123370377230),(1408,104576031414278396255133725),(1409,828762948696940713),(1413,36574175471427284195803161),(1414,127007687565462),(1415,12765709902292852490266),(1416,114363102093451),(1417,3579082731499056414794),(1420,3579064711052628934726),(1421,13577312604388730871887),(1422,1585333595798208537),(1423,12215238814),(1424,70730204160225930347012234),(1426,932332544376094859),(1427,9187577559523492823249),(1429,34156139369264188121284678),(1430,14497235079),(1432,132503769120937),(1433,8486475166888452751554),(1434,1121523865061089449),(1436,136904298954960),(1439,8486331036855090659496),(1440,1094473127419953198),(1441,1103483076057931942),(1444,42041886290876859111144542993877844156),(1445,7158106903556895359110),(1447,13208413754460270772294),(1448,950360688727310483),(1449,1661896989761962076),(1450,37783212016548400826384464),(1451,136901479940246),(1453,226505905635408),(1454,73146875063697291298881671),(1455,1711502556964683868),(1456,74961665912330613857763511),(1457,4464634540575601393744),(1458,75264118786709951224545474),(1460,29319845686895725909368849),(1461,8929206008213478195335),(1462,9297942706013082640430),(1463,127008090243279),(1464,1612380482799722594),(1465,8892380097151891718286),(1466,1139543212648366256),(1468,136905573990583),(1469,12322888955985366491143),(1470,2332724719933924086383570313297926),(1473,599232499111751435999570624679),(1474,579413066993516285054074077322),(1476,36574175493945280184918033),(1480,1085463729074946190),(1481,1121523315976249510),(1482,932356186829086859),(1484,136903694671989),(1485,12766119727110164136007),(1488,100957333674368742474727496),(1489,114852565094406983399596124),(1490,1089990971088339142),(1491,1089998118048170185),(1493,8633913992245169733770),(1494,136904701657289),(1495,70729023428980979902234762),(1496,132506990485680),(1497,828762947891355783),(1501,209463475404888),(1502,4612208489316382900253),(1504,16175112368),(1506,12483764406),(1507,1094477526137757862),(1509,1585335794821365789),(1510,136904768422005),(1511,136901815623856),(1513,1589839395187032124),(1514,4612172460518827057181),(1516,8560329705972183711912),(1517,8929061901822569136274),(1518,62569253788949747051118726),(1519,1040456872140914830),(1520,1121521666105114818),(1521,8080547694432385982598),(1522,616566986015765833424005963970),(1523,76171514204260216671240372),(1524,8597223185323644084374),(1525,1139547610493149365),(1526,2028384577127457100133599765872650),(1527,1585329197751697487),(1531,136905372663977),(1532,123709353738286),(1533,5111783787408652626005325860470984),(1535,139099898331182),(1541,111225787599529900205940815),(1542,102816686669997),(1544,12617908383),(1545,1080992019110232241),(1547,127558852821199),(1549,1121515068766748853),(1550,9039931532844889342146),(1551,9187564044322335940742),(1552,1585329197751697425),(1555,1089990971088298185),(1556,8264965589525796675728),(1557,1040446976536535187),(1558,14020088512500852293692),(1559,13288783955),(1561,111230362982076266950041708),(1563,9298244509318241714379),(1564,73753441132041179422449815),(1565,5111783787106199801156788100366530),(1567,96768768532615),(1568,1135040712935071945),(1569,5111783787106199801156788234608834),(1571,4169450606599229603919),(1572,1089990971155439762),(1574,8892141388779454971934),(1575,74962256293719262833090758),(1577,84628054112583101765001223),(1579,1589832797848731696),(1580,4169432588351825117201),(1581,101167352037427),(1582,1139547609419415733),(1584,1121528813870399686),(1588,936862535235526815),(1589,70730204160228680669446282),(1590,12617973809),(1591,12348530737),(1593,4612172460519363936285),(1594,6899902026121131114550),(1598,1049465169229701254),(1599,1135041812513890484),(1600,76171514204269013099806900),(1601,4169450602750334599185),(1602,1121523863249158325),(1603,1117024664621293736),(1605,851283146125410358),(1608,16617053857904990317674203731435069449),(1609,5111783787408652626005323712725159),(1611,1103514961828012178),(1616,70428415436174596618125454),(1617,13577348635934797389872),(1620,8265082710607321956496),(1621,34156102444244244965335066),(1622,8929206030203710750855),(1623,594278926414552330732674613387),(1624,873796744135131270),(1625,139100771778736),(1626,579425458483194356600140841094),(1628,136905573990581),(1629,1026934526239301767),(1631,1035943376841785478),(1632,1117020816128934038),(1635,1040432681274695830),(1636,7158124910807975280774),(1637,113812541137055),(1639,981872140075745370),(1640,8523413684433464967302),(1641,36574175471427282584936465),(1642,72846193360509896266252482),(1643,127008761307302),(1646,599232499111764944048062873734),(1648,15369437304),(1649,1062978720112394410),(1650,936862535705018507),(1652,132503702012077),(1653,15638012054),(1654,100066229223478),(1655,599232499111764944048062873743),(1656,8264979100320718872634),(1657,127008760782983),(1659,12483739801),(1660,1135030266232520863),(1661,12765628834750780792858),(1664,7158165463547197513866),(1665,5111736728760132059917142681968796),(1667,4787213223945863495938016134922379),(1668,14020088509751939129404),(1670,16616688715103144019930474951534026758),(1671,85837127803408787347546131),(1672,13651113095330943262770),(1673,842274297401966763),(1675,1585335794821431325),(1676,12322934001327489499150),(1677,3579078221851175133210),(1679,8929034874177625145458),(1680,1026919682966675591),(1681,68915929865480813361356946),(1683,62569069330520607659778214),(1684,626472922152276007805204381830),(1685,119859251167322),(1687,8412526042313250930856),(1690,810742502202261534),(1692,309519165923762284772831928334),(1695,9298244509318241452204),(1697,32342344752912628822786065),(1698,72844938756707060769087634),(1701,9150593986187641815192),(1702,170157800514327138535910292742315400511517),(1703,101716571013289),(1705,1121499123834814637),(1706,32342344752912628822712334),(1710,1080977166776803345),(1712,4746593926611233867846538387791930),(1713,8264857502583775559738),(1716,309521584070576447957271765017),(1717,170161290366662387679810123562814340833297),(1718,72846340947976033335263408),(1719,102265252479034),(1722,2535600816706162203105429503025169),(1723,136901480038566),(1724,74962293182682366792278184),(1725,9150287705671201398812),(1726,9150566928848098377817),(1727,134704335896755),(1729,1080981022584717456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1864930 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaec5e3802d060d 0x7c4108830680ab 0x152c561406f805a 0x11a4059c555011b) (w 0x84418e8304816b 0x225205bc8891a6a 0x132c2ce40b98d4a 0x1abc066c5710177)) (q (w 0xcc2e2801f10f6 0x7c43d8bc70436 0xe2434d83e90612 0x7c43d835f0646) (w 0x18f4254841c81af 0x1f143fa86890d16 0x1ee453589b70fae 0x21f452785a10ba6))) (q (q (w 0x22342f5888710e6 0x124436740dd9122 0x213c0d888848237 0x284c5d185290a42) (w 0x476019888f0fca 0x38425281b70901 0xbec17f834d09a6 0x22144458c170a26)) (q (w 0x1364272859f0b42 0x220c08e868d0d16 0x22342b88895151a 0x224435786a50d62) (w 0xc9c417830d0d56 0xc8c4498033111e 0x21ec18c8d3506be 0x27ac440411f803e)))) (q (q (q (w 0x165440483c3050e 0x2214445859f036e 0x47415780dd0d16 0x224444186570bd6) (w 0x1aac35884f7112a 0xc3400f887b0d4a 0xcc4478327105e 0x21dc44682211126)) (q (w 0x7c43d82330456 0xc6469a811f0646 0x213c2998884823b 0x37208fc1af036e) (w 0xc7c08e4121951a 0x139423489c0823b 0x2e600180b8824b 0x47600f887b023a))) (q (q (w 0x2e600f80b910f5 0x54e00880170e99 0x5b633884bb0d35 0x1a720bec0291765) (w 0x21ea0c5c3e707ca 0x920c6c01f0d4a 0x7c43d888508aa 0x22540fcc4ef03c7)) (q (w 0xac433e4215831a 0x63406442258576 0x2202064c01f10f6 0x52c1fb84cb13aa) (w 0x5040ae8057109e 0x1ac41a6888d1106 0xc1c06482e50d5e 0x222434c84bd044a))))) (q (q (q (q (w 0x22143a684d902a6 0x47405c818d09de 0xa0a064c01f10f6 0x1bc182414b83ea) (w 0x12f463f822503b2 0x222406480550d32 0x2e408e801f10f6 0x313413e4055831a)) (q (w 0x171410d827c80df 0x16fc69a40c987d2 0x1a4403780d70192 0x47418282b100aa) (w 0x7e400f887b0172 0x1aa037c18d112a 0xcc1e7406b82ba 0x15410a8691023a))) (q (q (w 0x162202ac06f0172 0x12943b3406f8faa 0xf045e740c997f6 0x75410b821b178e) (w 0x14fc08e801f10f6 0x2d4a06bc0550172 0x17ac427861d0a52 0xd2444688830322)) (q (w 0xa1413186af0d62 0x30341af84c10986 0x21ec18280b7044a 0x63444a811d003e) (w 0x2de432a8033111e 0x15405c853f0b3e 0xc0426840b781ae 0x324c1a684b70b22)))) (q (q (q (w 0x22240ec835f0cfa 0x63408e801f10f6 0x2e429f8b790066 0xd741a6415380aa) (w 0x22240a98d350422 0x35c05c801f10f6 0x213c29486ba81af 0x1d343e3815d1426)) (q (w 0xc1c142802d0c3a 0x35c1a183490712 0x1ac444688830bd6 0x7c43d86af0d56) (w 0x223c0c68895023a 0x167c5bc86550066 0x2dc02a80b90a7e 0x15415c80b080ab))) (q (q (w 0x2e408e801f10f6 0xd3406c830680ab 0x17ac20340b78572 0x54e2d0826481af) (w 0x223c69a81f31116 0x21ec019835f06ba 0x7841a780b9003e 0x195c0a9418d8cae)) (q (w 0x22540c6889082a7 0x1aac19f8305111a 0x7c43d86af0d4a 0x15444980b9023a) (w 0x224c2d08040831b 0x1f1430e404180aa 0x16241c489ab050a 0x293c44a81e10bd6)))))) (q (q (q (q (q (w 0x1abc3528305111a 0x2e40c686ab023a 0x101a0fcc01f10f6 0x223444a85eb18da) (w 0x224c08e86af0d4a 0x634355889100aa 0x7e4154801f10f6 0x1060208033111e)) (q (w 0x167c22e8c171101 0x1ff4370861d0c3e 0x213c40485291746 0xa140f181b1036e) (w 0x154449811d0712 0x15c4020888b1122 0x1ac4441818d0d56 0x21ec35288950bd6))) (q (q (w 0x144a0c6c88d003e 0x7dc4f7827d0436 0x222c02a8617031a 0x2e435585710082) (w 0x223c357801f10f6 0x10600f887b0066 0x224402086a51519 0x7c43d80550d56)) (q (w 0x1563a28d3e8083 0x1d320c6c1f70609 0x9cc11e41e38162 0x7c43d838904b2) (w 0x78a0fcc041023a 0x96c1ae8d3503e2 0x47400f887b03f2 0x920f1c0410172)))) (q (q (q (w 0x9615381b7023e 0x2e408e81e30609 0x222c0fd8512823f 0x2254546889301ba) (w 0x9642b88cb3179e 0x47444482110d5e 0xcf4019888f0442 0x1d3415d88910082)) (q (w 0x21ec05c811f0572 0x47405740dd803e 0x37415c874d03e2 0x2e400f887b023e) (w 0x196c0918172815f 0x1bdc4db86890d1e 0x37631087d10f92 0x47e02c80610899))) (q (q (w 0xc1c18481f30421 0x7c355887a8247 0x222c090889482e7 0x47410981f31966) (w 0xcc44782210172 0x7c43d80af0476 0x5cc44886830082 0x7c1a3887a8243)) (q (w 0x9444a41738082 0x1a941a081210712 0x2e408e8173060a 0x2bc11882350066) (w 0x48600f887b0082 0xc145e782130049 0x1a941a38341112a 0x8c411a8033023a))))) (q (q (q (q (w 0x7c43d8041015e 0x9609088930172 0x1062a989f11859 0x170c057cc810a7d) (w 0x48663f869c823b 0xcb42df81738d32 0x7c63e9863e83c7 0x210400a80191061)) (q (w 0x1d6a0fcc841001e 0x25cc00c8015001e 0x6400781c4842b 0x5400788a68463) (w 0x1a62119c9430032 0xfdc57d42378c4a 0x229c22d823b8102 0x13642ad8449115a))) (q (q (w 0x1a6c49588a90c52 0x1a84351851d0d32 0x233400e82370d9a 0xe4c00b801b072a) (w 0x744694423d8022 0xdec00f88e48487 0x95e00f89108497 0x3ca131c01f1191)) (q (w 0x98a09dc2e90276 0x307c12a42658496 0x6e212ac00d0032 0x2b3468083090212) (w 0x9542528243054a 0x150c351869f04ca 0x1a0c67086990b82 0xa9414f823d02da)))) (q (q (q (w 0x1b3434d855b1662 0x42651486a50712 0x90e66e81391851 0x5412182c30275) (w 0x150c084800b0026 0x1a6c2e085b70ab6 0x1b340b68ce10d32 0x8f434186a50d3e)) (q (w 0x2cc41c482a5053e 0x4261c482371452 0x228209dc5b717b1 0x3c352816d803e) (w 0x16043398019002a 0xe2414f8b310212 0x8de00f852a8213 0x4241b4836d06c6))) (q (q (w 0x90e3eb870c847b 0x170c34c86cb15f1 0x1a62084c23d0212 0x148c11d423d8cd6) (w 0x24244838813120a 0x254211dc91110b2 0x42212ac93f07ee 0xe4c267429d8706)) (q (w 0x1a545a482a1872e 0xab62be86930b82 0xab4157c3870c59 0x335214ec109053a) (w 0x13e434b86710d92 0x18240ef857f0c0e 0x424194832d053a 0x17041c18b48855b))))))) (q (q (q (q (q (q (w 0x77c27c82ad0d26 0xa742bf86090c0e 0xa76084832d0652 0xc8c156c6a50da1) (w 0x424194832d0c12 0xc8c1bd873a8597 0xb4e0848329065a 0x22e414d8bc11a5d)) (q (w 0x424196832905a6 0x11fc04f81b885a7 0x8041b88281018a 0x5ba16ac00d0036) (w 0xc9e15081cf0402 0x441d884b51659 0x10b45d881db064e 0x5bc45040118c5e))) (q (q (w 0x10b416a8010864f 0x1a5435286cd04c6 0x2ec431786930b6e 0xcb419783230c5a) (w 0xdb414f829d0212 0x92a008c2cb05a6 0x4408483230d4a 0x99418c82368023)) (q (w 0x6400788ac8213 0x68c019429d802a 0x42418f824a8597 0x7c48b410984c6) (w 0xb5600f890885a7 0x15fc08487a31789 0x23dc23188ea8213 0xcde0d58032865f)))) (q (q (q (w 0xabc30483870211 0x258414e41098d4a 0x64007874e853b 0xe22157c96f002a) (w 0x347a19dc1090d8e 0x45c18343438032 0x1a9419b82d486b7 0x241422d823a86cb)) (q (w 0x337211dc8130a9e 0x305c08b8cef09c2 0x139412587410476 0x245c29581a7106e) (w 0x1a8c008801f121a 0xa8c34f86a10ae2 0xd94131829f054a 0x68c19d829b0d4a))) (q (q (w 0x92084c0330212 0x15f434b423b86fe 0x144683424b8b02 0x1df407b405980b2) (w 0x14842aa42a58f56 0xd963ed863e8677 0xdc636d87630779 0xfd21c1c5a7087d)) (q (w 0x7bc5c9438f881a 0xef637687c08773 0xcea1eac66f1971 0xb5c514433b88d2) (w 0x148c3a442d785b2 0xf762e08d6c87af 0x19a1f5c5f10fc1 0x148435f43fb850e))))) (q (q (q (q (w 0x5bc61f8cb087fb 0xffe0fb8cc7060a 0x104650e82dd1925 0x304a20ec16f175d) (w 0x107e38e823d07d2 0x19cc2e283e90d35 0xb7c182442b97d6 0x7ac1e9445585b2)) (q (w 0xdbe1b7862c88af 0xc8c2db829b167d 0x99c13089ec88bf 0x206422c882488d7) (w 0xdf447f44739aba 0x166a001c0030172 0x116c49e40b98b7e 0x11d62a985570a42))) (q (q (w 0x8c60ef80150461 0xc121a1c9790685 0x152c58d447b8386 0x315c5f7448197de) (w 0x148440d448f88b2 0x7cc1e9449b9056 0x12862db869c893b 0xe661cc83930b29)) (q (w 0x1a6a254c211167d 0x85c1e944ad8ce2 0x11ee0e3847a895f 0xc6e18d82b5031d) (w 0x13060ae81591159 0x1bba261c2250d35 0x1c040a844c78da6 0x132606881518daa)))) (q (q (q (w 0x136e2848b7d0a0d 0x137e4a385eb1291 0x5400780190ead 0x3c00c875289e7) (w 0x99c69f4019802a 0x19bc07344f98c5a 0x1406337869889f7 0x245a281c2670c59)) (q (w 0x7b6487891303da 0x143e0ea81d9054d 0xe22288c1a7163d 0x25dc00c4525853e) (w 0x20ec272894c8033 0x14ee27289168a4f 0x116c41484e51009 0x14f62a985550a4e))) (q (q (w 0x166a2a1c31d18b9 0x13944ce45458766 0x14ec41b4547909a 0x152e299886e8a77) (w 0x153642f8533129d 0x155c2a985210a61 0x14f429085468a63 0x152e2a5899c8aa3)) (q (w 0x26c2298c5510a61 0x154c2aa852708b2 0x137c4a745518a9e 0x253c26f86c08ab3) (w 0x15b667080a88ad3 0x134a2b9c3791209 0xc465f44bd897a 0x17122bcc30909ae)))))) (q (q (q (q (q (w 0x11d2278c69909e2 0x14c424d895f1afa 0x1fc45bc44758a7a 0x194a24dc6470c9e) (w 0x165229ec6990b1e 0x14fa2bdc4cf0d22 0x19142bd84cb0b22 0x126c1838d770a7a)) (q (w 0x2ee18080ba8a7b 0x2fa22bdc59109ad 0x19245bc86990176 0x2ee24d853d0c9a) (w 0x126e14f85030711 0x722281cc4f09a9 0x1a120e4c1110232 0xe7c057453d86ce))) (q (q (w 0x335c20a45818646 0x110c28d44158ae2 0x32fc66086310d66 0xeb4054829f082a) (w 0xf7c27e84bb075e 0x37c07184d709a6 0x2f6c185800d0026 0xf0c3b08502882b)) (q (w 0x2e9c1c78a068887 0x313c4e78c8716de 0x160c1e18761182e 0x160c221438f8a26) (w 0x33bc2148cdc8887 0xc466e442997b6 0x1272281c76517b6 0xecc617449d83aa)))) (q (q (q (w 0x297c01d84a88a37 0xfa45f344a98646 0xac405785c50752 0xf022c2c323167e) (w 0xa8c1c481d503e6 0x75408e4593863e 0xcfc1c4411d863e 0x14961b685248b33)) (q (w 0x540ef800f0439 0x1b343128108843b 0x166e1b4868505ba 0x134c26b83df09f9) (w 0x244c669881287bf 0xe222d3c917121e 0x16a61828b3f0426 0x16e610986c5179d))) (q (q (w 0x19e22e4ccf1120d 0x2ea1a2caa7068a 0x16ec69f40bb8646 0x30ca2ddc1d30546) (w 0x1aec55c8655069e 0x1e643ca86e11426 0x176e08e84a88b9f 0x16dc29f84cb0b01)) (q (w 0x16dc29f45df98c2 0x143c1728bce8bdb 0x86c1b98bce8bdf 0x324c1e945fb83a6) (w 0xc40ff45fd94be 0x2cfc5c183d28c03 0x262c1a88d108c0b 0x195c68446079326))))) (q (q (q (q (w 0x188e358895c8c23 0x18960f9821b0b2d 0xf7a279c86509e5 0xad432780a9075e) (w 0x15ea31cc117060e 0xc1c184849b0c9e 0x16ec05d81170c72 0x2ee353823b0a9e)) (q (w 0x15e42758a251885 0x193c3178b79022e 0xa7c5e782670c92 0xad43418a5f0ada) (w 0x9ac35381a31a06 0x2772275c23b0176 0x15ee005817d02ee 0x15e4184849f03fe))) (q (q (w 0x18e224fc925022e 0x127c62085c70936 0x68c2a7826b09d6 0x2a6224dc23b0176) (w 0xad424d849f83a6 0x9ac05d81a31a06 0x45c2c040bb8476 0x103c23d449b8b6e)) (q (w 0x1ecc1cd44eb872a 0xd6435d86dd077a 0x284c4db8317062a 0x1e543cb8185177a) (w 0x245c29d8b1d0cae 0x242c48c8859122a 0x126c00f8837113e 0x172c35681a31456)))) (q (q (q (w 0x8ec2c186170a9e 0x15c42ef439b8176 0xe54206847a8937 0x2541c9847a8b77) (w 0x16ee2dd844d0892 0x6040cf80f90259 0x2f8c05f80c100ea 0x16c42cb803908ca)) (q (w 0x1a243d982850b3e 0x1bfc4db86dd0712 0xc541a783590dee 0x2ef43cf8797062e) (w 0x14cc32b8b1d030a 0x216448a89170a76 0x242c48189191026 0x126c00f8837113e))) (q (q (w 0xe6c2b886b30346 0x185c11d858313fe 0x1d042bd40c18176 0x45c184860503fe) (w 0x9ac35681a31536 0x60606080bb0476 0xc5621481130b75 0x45c2bc8cef15b5)) (q (w 0x1a6431486b3062a 0xb641c482dd0e82 0x68c6818a9b0c0a 0x2c7218ac23b04d6) (w 0x1594299865706ca 0x243c42c8915122e 0x7c41b89191222 0x68c68182a9062a)))))))) (q (q (q (q (q (q (q (w 0x60405d823b04d6 0x68c11d40bb8182 0x60655c89588183 0x244c14385330169) (w 0x2464409891110b2 0x2ec06086a7003e 0x2bc2f78698816b 0x245c29d8d6a862b)) (q (w 0x7c480890b113e 0x1b84310859f062a 0x11a41438c210f32 0x216448a89130a66) (w 0x9ac00f89191026 0x2d605d80b50182 0x2ee23d81fb1a01 0x69c05a81a90475))) (q (q (w 0x169c41b40b58476 0xd9608b823a8183 0x8ea1cdc09517bd 0x119605a8429814a) (w 0x245c42c86570309 0x7c41b8919122a 0x176c357849a8af3 0x1024103820c8937)) (q (w 0x12941ef420d83f2 0xc1c09182b9075e 0x2941d7c6b119d2 0x1aac0d3849b022e) (w 0x9ac2a784650476 0x15ee11d8b408937 0x1c622cbc1170bfd 0x7c1c045a7803e)))) (q (q (q (w 0x3be0d080ee8703 0x5a20d0c31d073d 0x7540f1416981b6 0xe7e2e1845e83c7) (w 0x296208ec0110239 0x8ec036445f9782 0x16c60068b5c80db 0x10922ddc1bd17d9)) (q (w 0x15dc1de4425837a 0xf761d483dc877b 0x2ba1bac1d906e9 0x7c6b040af8646) (w 0x171e52f8c928aef 0xdba208ca5f0821 0x16c451e436f9782 0xf761d083dc8b63))) (q (q (w 0x12122edc45b0879 0xa8c0ff44858752 0xcfc0cf838902fa 0xd2618483070692) (w 0x119424d8117014a 0x71224dc26b0476 0x260a086c113021a 0x1562089c9950c0e)) (q (w 0x167c2ca83b3087e 0x2ea2acc6210c3e 0x15644a445df802a 0xa14109843f03fe) (w 0xcfc0d283890766 0x1e4c3cc8a2f0dc2 0x25423980750ae2 0xc1c15c817d0386))))) (q (q (q (q (w 0x277426681170612 0x1ac423a41ff8352 0x5f40e1809503fe 0x69c0d484cd13ba) (w 0x45c18382b90612 0x5ac5b5852e83ff 0x7fa2acc1170332 0xc1c15c85590d5e)) (q (w 0x6920ffc1170612 0x7fc18a85c70b22 0xc1c18482b10572 0x9ac05281a9022e) (w 0x1aac24d84650476 0x97c11841ff88ca 0x11962d08c58862b 0x243c48b8813050e))) (q (q (w 0x182431742879226 0x77c16885de8937 0xda428786848ab3 0x8fe12c823e8bbf) (w 0x1a940d4801f050d 0x246a143c23b03fe 0x4c06f80e3161a 0x27fc2cb80df8582)) (q (w 0x177c2668117050e 0x8ec0ff86a50352 0x28042a8428784d6 0x1a8c6be852307ae) (w 0x134c24485030786 0x13646bd853b09aa 0x69c0d18117050e 0x9ac11d81ff0d4a)))) (q (q (q (w 0x12ba143c1ff0d3e 0xf5e66081d5063e 0xa1c34f86a50212 0x12be0ff823b022e) (w 0x19fc22380f109a9 0xc2416885590b36 0x68c08b83070a4a 0x1a7c2c986a3034e)) (q (w 0x135a078c1090afa 0xc2c33f84d51a96 0x33ac078831901be 0x12bc34f810913fe) (w 0x153c13582870d4a 0x6a4266811703fe 0x1812078c23b034e 0x3406f8a1d0b72))) (q (q (w 0xc1c26686a50582 0x177c08b83230612 0x3c434f81a90022 0x37e11d81ff04d6) (w 0x2e8a078c5eb12c9 0x1bdc50980bd0306 0x187c45887d10f8e 0x207449f82ab0102)) (q (w 0x17ac32b826b1342 0x28d454785cc8307 0x174c137858883ff 0x2f942f6426f8aca) (w 0x26ac535826e850f 0x9be2f58ca30f8a 0x328a025c04b1745 0x14a442c42d18dc2)))))) (q (q (q (q (q (w 0xae403944af920e 0xd7c1ae840880e7 0xd7c1ae83428a07 0x75410d80ae8a47) (w 0x7c662d81f08ab3 0x195c2f5856503c2 0x238c46c859b82a6 0x237c46e88e111b6)) (q (w 0x836106829c8b73 0x25e44bb80d712dd 0xaa4108807d12fe 0x6409281f880fb) (w 0x1f44b940d7840e 0x1ac4060407d8422 0x6142794125803e 0x173610388c503f2))) (q (q (w 0x243c40984651211 0x1cf2232c01f1226 0x139c53045df8012 0xd741af88b88bff) (w 0x29141ff460784c6 0xc5c0c2463983ee 0x225c46986570dd2 0xd5c1ac88df11aa)) (q (w 0xbec0cc834c8c7b 0x34bc12f827d04fe 0xa6c18c845f1782 0x117a082c1051452) (w 0x31cc42c405580aa 0x191600f89191212 0x2162327c5cd0539 0x16840d7868f0796)))) (q (q (q (w 0x244c484890f0182 0x1d2a1e5c9171232 0x35e402a446788ce 0x194614d8a291536) (w 0x15432cc2170839 0x6fc6a240559a7e 0x2304185410d821a 0xa6c0fb8281187e)) (q (w 0x245c1678908837f 0x19441b58054859f 0x1aac131829b1452 0x26b413746518d4e) (w 0x258c4b5896d12ca 0x8ea137c96912ce 0x37c13786698356 0x26ac5b8830484df))) (q (q (w 0x187420387c50552 0x168432b85650bd6 0x236446f88db080f 0x9bc46e88e111c6) (w 0x259a335c285070e 0x19c60d481ab1342 0x259c4b6861112c9 0x19c411d461192d2)) (q (w 0x1b2137c0df04de 0x28fc2dc46718356 0x9bc11186710b73 0x1a2233dc6af0cd6) (w 0x26dc05f868b0252 0x20c3e887c90dee 0x19f603f812988ba 0x14ba33dc6ab0cf5))))) (q (q (q (q (w 0xc2407b81f50126 0x45c2cb80a50572 0x14be33d80f7899a 0x184c1c983a516c1) (w 0xd340ae847b07ea 0x2c4182827704e6 0x15b21d2c85d060e 0x6e41d282b100fa)) (q (w 0xa141498299070a 0xd0438981b8874b 0x1ac41d2838906c2 0x148402543418606) (w 0x1d6c50187510ea6 0x13040ae815b08e6 0x2c41828273069a 0xa14199807d10ba))) (q (q (w 0xe9603f8d3882b7 0x263c4a6882912ba 0x1ac40ad899d132a 0xa4c14c83850372) (w 0xd041818025050a 0xfd62f5816082b7 0x1d6c50188310ea6 0x9ec14a80890eae)) (q (w 0xae403e833d03d6 0xfd427944c1869e 0x231400c84f383f2 0x130418281eb042a) (w 0xb443fe44c1869e 0x259430885eb05a3 0x13044b3896312da 0xfd441844c1869e)))) (q (q (q (w 0x9ec04487570eb6 0x85214ac1eb052a 0xcf414a43f589e6 0xfd40f583050572) (w 0x196c39c4295869e 0x80c1288b63051a 0x253c4628c4708b2 0x230c4be85470ad6)) (q (w 0xd7413582951336 0x2ef2128c0ab06c2 0x265c1a8886b1362 0x9461b0834f04a2) (w 0x15942f581eb03e1 0x25b44b2829d0cae 0x9444b4896712c6 0xd841ae834f0982))) (q (q (w 0x2ae44f8855083e3 0x26744ca898f0a96 0xd840dc81f112d6 0xd040ad8389069e) (w 0x56e33d83030a5e 0x276c43385290095 0x7c61d989e7130a 0x26042d08a4d1491)) (q (w 0x114422983b303e2 0x1fc4a541f1889a 0x6542c48565104e 0x1f443e287111356) (w 0x2552128c5a11946 0x9444a28821074a 0x168433e42518bd6 0x21144a388230cae))))))) (q (q (q (q (q (q (w 0x7c4128898d1302 0x18844d2894e83e3 0x16244d587c50106 0x26242b5882b0aca) (w 0x7c60f8899b1322 0x44c06980790bbd 0x1c4454781ff032a 0x22dc4c987af0f4e)) (q (w 0x1e64c58997125a 0x11444a4807f0f0d 0x14a403c858d0766 0x644ac8565058a) (w 0x262c4c1886b104a 0x7c44c9899706a2 0x5040b8803f00be 0x78413b8273069a))) (q (q (w 0xc1c058830501f2 0x9419982eb00fa 0x1e942c64079850a 0x114422983b31586) (w 0xe944a6407d889a 0x9cc1a6805f00fa 0xc143ac81e104ee 0x1594108885d0162)) (q (w 0x261c4c7882912ba 0x26644bd899d132a 0xa4c1c286b100f2 0xc0c2978025050a) (w 0x56c0d881b70cf6 0x54c4b7801480f3 0x77c10a834308f6 0x2c418281e103d6)))) (q (q (q (w 0x1f61a7833f10ba 0x2f45bd81431a19 0x1c4437b8a2f032a 0x4a43e887c50cb6) (w 0x34e03f845d0c42 0xf02089c14506ed 0x1f4462814383d6 0x1f40a1801880fb)) (q (w 0x1f40a1850280fb 0xc0c03c838906ba 0x13944f440798cf6 0x85400c81f9053a) (w 0xa3c1ed84231432 0xc64186826b050a 0x49440d407d863e 0x173406b8521035e))) (q (q (w 0x287a06bc29d041a 0x295404e827d05fe 0x28c3078058824b 0x1ac40fa82ff088e) (w 0x6e4039812504fa 0x9fc0ed831f0632 0x1ac45d240598456 0xe9c1d683c909fa)) (q (w 0x30c04582690c1e 0x8ac13f80590122 0xc7c18c830d01ae 0x193a039c06d00fa) (w 0x253a045c35f06c2 0x16422c827f0122 0x21344628b0b0456 0x1cc4b689971312))))) (q (q (q (q (w 0xc7c18c830d0116 0x2c02039c06d00fa 0x21bc4a685511402 0x6bc04883c712ba) (w 0x8ac02c86b104fe 0x2674281898f0812 0x1b403e807312d6 0x9403c8319063e)) (q (w 0x1abc355852f0cf6 0x19ac13785b880b3 0x164190818f0576 0x16842b2806e80db) (w 0x64103821112de 0x7ac20482150686 0xac4154806d0606 0xaec085830903c2))) (q (q (w 0x1abc02c8321031e 0xa3c149823680b3 0x2444203890e80db 0x7c48c89151226) (w 0x1641698059050a 0x24442cd890e80df 0x1ce00f89151226 0xc0407187e90b15)) (q (w 0xb641e982c103c2 0x1ce1a7807280f3 0xb4a03ec01f1231 0x1641c4807d00e6) (w 0x29451e406f80de 0x22e037805900e7 0x328c102804d0b75 0x1b842c485d10ba6)))) (q (q (q (w 0x1fac16489ab14d6 0x9140f68a910fc6 0x16842f5856514fe 0x2444487852b0cae) (w 0x246448a89131216 0x164045826b003e 0x1bc18f8319061a 0x35ba026c05905a6)) (q (w 0x7c1318a3d01be 0x4640b78cb080df 0x240c0f583050612 0x191427289088117) (w 0x241a048c01f106e 0x2414354845d0226 0x4646588075012e 0xc14184827b01f2))) (q (q (w 0x1aa425740c39206 0xfb457840d78d82 0x1aa42248907095e 0xecc229845d120a) (w 0x26ac370858b0c36 0x35c3fa87fd0f0a 0x9440980c303c2 0x216404881ab036e)) (q (w 0x22c295825b06d6 0x1340368389069e 0x246448885eb0b42 0x22e02c806f003e) (w 0x21d42848ad51209 0x241c42c84af028a 0x24242c583b30362 0x1f145c487851356)))))) (q (q (q (q (q (w 0xa6413b8ca31026 0x7842f585a1050a 0x12243c2870e8123 0x216406b86530fea) (w 0xe241a7836705ca 0x165c48380250122 0x22c15a86a9060a 0x17ac02680f5106e)) (q (w 0x1bc00f89191222 0x11a4371408b80b2 0x24243ff85330123 0xd3c42c80d71026) (w 0xe240d681b3036a 0x1bc045831b00da 0x7c48c89110bd6 0x243a036c04d00b2))) (q (q (w 0x164036808b803e 0x30e00f891280db 0xf2a036c05900da 0x134a089c9090a76) (w 0x241c38784891872 0x26dc34586550d52 0x13643e287c90f0a 0x168418689e91946)) (q (w 0x14d435d41258bd6 0x118423341438cc2 0x5141f9850882b7 0x139c354875d120e) (w 0x26dc345868f0d72 0x186c3e287c90f0a 0xd5c0e686dd02b6 0x227c480890b0bd6)))) (q (q (q (w 0x6ac43d81250516 0x204c42c814301ae 0xc3408981b70362 0xc8441b85eb0b42) (w 0xc7c18c852b048a 0x164036804d01ea 0xa2c0ad81cc809b 0x139448481b71026)) (q (w 0x1a2c34786610cc6 0x1b844db861d0c36 0x91402687fd0ff6 0x240444f852b106e) (w 0xc6418680591216 0x1684036831f0642 0x16412b801f0bd6 0x164045805900fa))) (q (q (w 0x16416980590186 0x11a462b833a809b 0x1b614282991026 0x14ec4d58079031d) (w 0xd3c6168bbd0fea 0x1ab4483806d0712 0x195c05a853304c6 0x1132036c5a1122a)) (q (w 0x13aa03ccce304ea 0x13b456089d10222 0x114c48280790806 0x240c48686210106) (w 0xc5c2ff4079850a 0x1c3c0f689c30916 0x1f143e48785136e 0x227c48085e900f2))))) (q (q (q (q (w 0x244c48785a10cae 0x1aea03cc6ad120e 0x14ac162807905a2 0x244c142828f0526) (w 0x270a03cc657121e 0x26dc0c481ed024e 0x30b440087fb0e0e 0x51403c8389069e)) (q (w 0x28f43568907095e 0x6dc41b887b1026 0x1b448481b50356 0x245432b8859009a) (w 0x1b602c890f1226 0x1b203cc37f1109 0x1f402686a7003e 0x146c387406d80b2))) (q (q (w 0x78417f89070b16 0x1cc117827d0d5a 0x21ec3f187851356 0x195c2d081ab03da) (w 0x243c42c81130a56 0xc64186804d122a 0xe1c02c831f0642 0x164061801f00da)) (q (w 0x134353805900fa 0x13942348b6280db 0x242440986570b42 0x1ce48a890f106e) (w 0xe2205ac1d508ad 0x1ca06bc36b051e 0x6c40d781ad003e 0x302036c05900da)))) (q (q (q (w 0x1640614073835e 0x1a9c02c807d00da 0x164169404d809a 0xe6c0c1404d809a) (w 0x218c4b089690176 0x6ac0d482b912ca 0x8ec08b84cd0b2e 0x85c1c7405981be)) (q (w 0x1b660b8cd70886 0x16602686af00b1 0x14d429b83591a99 0x17ac378804b1162) (w 0x9e2025c45d0cae 0x12c1428389069e 0x195c2f5820303e6 0x16b4025407d88ba))) (q (q (w 0x181c1c482850252 0x21dc407807f00fa 0x6ac0db86571066 0x225c46588cf036a) (w 0x88c42a88df11aa 0x15c4036805911b6 0x25b2025c04d0d5e 0x12c47180df0cd2)) (q (w 0x10a433882228097 0x19a44b3404b8096 0x12e02588dd01be 0x291418f862507fd) (w 0x15c402581f704e2 0x1bc025c04d0d5e 0x1f618f849c80b3 0x51431f82430329))))))))) (q (q (q (q (q (q (q (q (w 0x245442c89070cae 0xaa400f80251232 0x12cc663830501f2 0x290c13e8075070e) (w 0x158c2b885e30d5a 0x1f402c81f704e2 0x1ba025c04d0096 0x144a02cc04b0d56)) (q (w 0xc141ff864d0526 0xc2a05dc1f7148a 0x9c40b7864d0392 0x7dc05d831f070e) (w 0x12e026804b00b2 0x6c40d1823b0445 0xa4c1ff40598096 0x28bc1c140c1863e))) (q (q (w 0x11cc2b98793091e 0x9406182d508ea 0x15c02881910a3a 0xf4c0e482db012e) (w 0x68c0d68cc7060a 0xe1c1c282990362 0x290c13e8075050a 0x15c42f186af0d5a)) (q (w 0x291406082710096 0x12e02c804d03ee 0xc2c1c3816f0391 0x12c05dc64d0176) (w 0x7dc52280c104e2 0x2382025c04d00b2 0x238406f896b0cd2 0x1abc16940598096)))) (q (q (q (w 0x3040fb85130ae2 0x13402c804b126e 0x7dc06085130176 0x134025893700b2) (w 0x10a408b83488097 0x18f45de404d8096 0x20cc1c0865709ca 0x13442a88df11a6)) (q (w 0x25b2026c2eb034e 0x13202cc8e301be 0x12c01980590326 0x12c165804b066e) (w 0x37c0d582d4809b 0x12c019805984c6 0x12a026c04d0177 0x238406f896b066e))) (q (q (w 0x69c1d7404d809a 0xcc05281170356 0xcc02c804b009a 0x37c16a404d8096) (w 0x127a089c26300b3 0x2ea092c1d5063e 0x412026c04d0d56 0x1334152831f015a)) (q (w 0x134019829b1782 0x177437c40bb8096 0x289c04f827f00ba 0x18c44f189e508fe) (w 0x45c0d581a907ae 0x49422f80330536 0x2ec025804d0536 0x11fc24b8a6e820b))))) (q (q (q (q (w 0xf5c31889e50762 0x10dc13f82ff144a 0x2bbc06b825f0c16 0xa6c5e086b300aa) (w 0x49e18f80b4824b 0x494301853d1a5d 0x2f0408281b1035e 0xa6c05d812708be)) (q (w 0x194a05dc04b009a 0x27941d88499097a 0xbec5128cc10c62 0x2bbc305843705fe) (w 0x194407a8055063e 0x9ac05d86a70d56 0x12c026829b1782 0x45c0d5841480ab))) (q (q (w 0x13dc66b8cf30146 0x28c2518c2a8177 0x2ec0df810d038a 0x8ac117862f018a) (w 0xc641908d2f062a 0xa040b780c107fe 0x1540fb827d148a 0x12c026829b1782)) (q (w 0x1bc026c6a50097 0x1be5818b3e80ab 0x2ee142829908c9 0x1cc16786a30b91) (w 0x2424295877f061a 0x1ce48b890f0b42 0x14ac03983210efd 0x7c48b80bb0a5a)))) (q (q (q (w 0x15402681270096 0x12c34f804d0186 0x78429c864280e7 0x134c18482a90912) (w 0x16840858321031e 0x243c48888370aca 0x1364272801f122a 0x13402586a100e6)) (q (w 0x1632039c04d05aa 0x12241d9864315b2 0xb4a05dc4d309aa 0x32aa039c04d00e6) (w 0x1a7c03940f5829e 0x1ce02680c30096 0x6ec074803f0e45 0x44457a812f1142))) (q (q (w 0x2ec01180f90232 0x26ac53a8b4f0b12 0x1a3c3f787e30dfe 0x227c48085a105d6) (w 0xdd433b81748047 0x2ee61385410ac2 0x34c07d80ff01b9 0x1a8c05d890508ba)) (q (w 0x1dfc295852d050a 0x9ac011830d062e 0x240c48685a1024e 0x159444f89011216) (w 0x8e3508911122a 0x2a9c1b6860d0d99 0x278423d40d38a56 0x37608c81110996)))))) (q (q (q (q (q (w 0x285c50f827719c9 0x37606e85b10612 0x117403f89c50105 0x3ec06e890481f7) (w 0x14b414286a3120e 0x156c27680d30632 0x216440980230abe 0x240c488883710f6)) (q (w 0x6d40d881ab121a 0x12c3508127036e 0x78406740238b42 0x22c00f8022819f) (w 0xb4c026805500e6 0x8e025869f009a 0x46408882ff064d 0xecc2f48b2a81a7))) (q (q (w 0x34c1a284d50d9a 0x14ac1b6877f051e 0x244448a8565024e 0x2ec29640d38d42) (w 0x15042b0845301a6 0x240c48686a3184e 0x147429680d28177 0xfdc07d876f050a)) (q (w 0x24443518907028a 0x1fc0d888590d42 0x241422e81ab10f6 0x15401184d90176) (w 0x1cc0db88130096 0xb4c2d0801f009a 0x12c34f804d0116 0x44a011c04d0186)))) (q (q (q (w 0xcdc0114073809a 0x49c697407380e6 0x267c5e0852d0d3e 0x13401180730536) (w 0x49c13840238096 0x15434f86a50ae2 0x13602580230d42 0x6ac071848507bd)) (q (w 0x111408880a30616 0xac0e78321018a 0x5bc14083d30936 0x14b46978a450b3a) (w 0x15f402a829b03ee 0x1a9408485930ae2 0x8c350804d0d3e 0x8ac11840238096))) (q (q (w 0x22cc4948a608057 0x14845dd83fc8097 0x15615d8596809b 0x1ce14b81eb04f9) (w 0x204a045c0e316a1 0x86401540bb88b6 0x1672015c2810506 0x3465640c58ae2)) (q (w 0xefc508801481a7 0xe4c1ca844881bb 0x1dc42be8c3681c7 0x15f42bf862a81f7) (w 0x18e13b806281ff 0x1d72082c4ef0541 0x1c2085c13301da 0x17ac025405380a6))))) (q (q (q (q (w 0x600085f48097 0x4ba038cb6d11bd 0x3ac648410d81d6 0x30ea092c12f0262) (w 0x8d4557412981fe 0x45404d819e8287 0x253c67d895e8137 0x6044ab414f9322)) (q (w 0x5c60d582be82b7 0x24cc599864716f1 0x1574353869f01fe 0x2e6401140ff8046) (w 0x3fc48985eb0d76 0x216458087850fea 0x241c48289111232 0x14740b8801f10f6))) (q (q (w 0x283c0d586ab0d4e 0xfc207fc1b10d3e 0xfdc51787851736 0x6bc409845b16b6) (w 0x241448385490a3a 0x3fc48486a71222 0x3fe355869f003e 0x5c634f855b19f1)) (q (w 0xcaa0c0c0ff0066 0x204a0c1c4ef0046 0x242457e807f035e 0x60448981830a92) (w 0x24441fb817110f6 0x136400f8907120a 0x1a9c34f851d01fe 0x7c48140ff8d56)))) (q (q (q (w 0x10c207fc6ab01fe 0x348c13e4171885a 0x3c607889668303 0x1aea0c1c3791109) (w 0x116c5b4418989be 0x11403d84c8831f 0x1e1421e850519f6 0x116c2aa8793145e)) (q (w 0x11644c5419187ee 0x2e60f780b8835b 0x110421f83f70359 0x5740ac88a6835b) (w 0x12d425d8b328367 0x63e1fb818e836b 0x28520ddc219083d 0x3fe07f8b33036a))) (q (q (w 0x39c2db86090241 0x9c0a5412193da 0x3fe56480fe804f 0x2fda0a5c3291835) (w 0x7542e1832d1902 0xad42b641b58022 0x726277869a837f 0x34ba014c0290401)) (q (w 0x3720e7c32d0652 0x138c3ae41ed8296 0x2d0c34d41ef89ba 0x170460e41f1863a) (w 0x11420fcc69d0d36 0x28c42ed420398d6 0x67a102c45b0aaa 0xc410142078696))))))) (q (q (q (q (q (q (w 0xce2101c6af0696 0x2f82007c015001e 0x1244285401581c6 0x8362db839881c7) (w 0x8660de81c10bad 0x80a121c5210aa5 0x3d43ab409d813a 0x248c4958903123e)) (q (w 0x6e00d892f123a 0x2b7a101c2df1909 0xca4280424589b2 0x9fc014827c84a3) (w 0x39c63f84a08053 0x97e5518d1684af 0x289a134c115144d 0x1bcc3cc426f821e))) (q (q (w 0x1ba2138c0bd0aae 0x3fa13ac35706b2 0x1d4a13ccb3909de 0x8a0acc15902ba) (w 0x1044183415d8646 0x1a94355815d0046 0x98400c415d83ee 0x98616f827d1a9e)) (q (w 0x4c4bb892f0301 0x5745ab80228303 0xc6418f801882bb 0x56402b813e851b) (w 0x984013834d033a 0xbfc4bb86b10056 0x8ac0ec815d05fa 0x4643a9402b851a)))) (q (q (q (w 0x57209fc15d0222 0x8d40c04159822e 0xac18282b1027e 0x25241d98b948303) (w 0x28d456288750b1a 0x2fea0cec70b0e1a 0x25245ca89a70996 0x15940ce819500fe)) (q (w 0x50402f8959104a 0x21ac13b82991316 0x1abc1a689930d62 0x19d4337806b0d0a) (w 0xf3c4cb801906ba 0x7ac4c186a50606 0x6040f0830103ee 0x4fc11a8159111e))) (q (q (w 0x57407c802b0046 0x2874011401992ee 0x18413f402b8632 0x55460b8ac70c52) (w 0x328202fc093022e 0x277404f8b1100ba 0x75404f831d041e 0x47c63e8b72827f)) (q (w 0x81a0c0c09f0016 0x11342f28241021e 0x31f40e282810c52 0x6760c0809f1996) (w 0x17940c382070481 0x27c2268c6906a6 0x14642f28416838b 0xa040c38abb08a2))))) (q (q (q (q (w 0x6740e2846d0c52 0x121a0c0c09f0302 0x1744494419d87ca 0x154a0e2c38d0722) (w 0x1712130c5eb0b9e 0x17f434c81d507d2 0xa561be8024851b 0x2c2a152c9d70c3d)) (q (w 0x34644a742bf88b2 0x44423d42c192da 0xbf410d85988593 0x2dbc2c2421b8a7e) (w 0x21c05386a5066a 0x2a4606830319d2 0xac415d8b790436 0x1612043c2fd14be))) (q (q (w 0x1a9435784cb018a 0xaec054830319d2 0xbf452f83010562 0x15642cc4087810e) (w 0xaec04382fd0d4a 0xea41f484c2810f 0xac415d81730b8a 0x9f414880a8814f)) (q (w 0x21a039c2b100e6 0x37c45640c5822e 0xae40e38899020a 0x4141a38282820b) (w 0x12a2062c0c50602 0x344c13d4105823a 0x464062411d9a46 0x1ce11a8072818b)))) (q (q (q (w 0xaec00882570209 0xbf452f80730562 0x2992039c301018a 0x472082c44f0abe) (w 0x5c18082b10572 0x21c06282fd14be 0x12dc2524087822e 0x8945fc8222818b)) (q (w 0x1cc17e82230392 0x1ce1b280870d4a 0x21e62480c50d35 0x259a062c4f50959) (w 0x5ca08cc4730556 0x104208ec3250b86 0xc9408e83090246 0x1cc15882bb0152))) (q (q (w 0x47601982228153 0x48e10981bb07a5 0x186a0ddc31d09f5 0x289a0e3c3cd07a2) (w 0x2abc5108235199e 0x241c04f83c3078a 0x86e23782eb003e 0xbbc2cf869d0af1)) (q (w 0x289c2c685870996 0x26ac4878cb50aca 0x1e4c05283c3078a 0x69c48485330aaa) (w 0x11bc1d982eb0356 0x1ab44888ad308a6 0x68c42c86a31232 0x7c3548915013e)))))) (q (q (q (q (q (w 0x2c3455742258d62 0x65c04f82eb00ba 0xc4410f83bc80bb 0xbe41ab83590836) (w 0x18dc31d8bbd0d76 0x49210fc58d0b16 0x93c5f083590832 0xbbc0f281e70af2)) (q (w 0x227c48a848b043e 0x2164486890b1202 0x7c48c84d9106e 0x10c024827083cb) (w 0x1aec56789130c32 0x2f8431b841908da 0xbdc2bc858d0b16 0x24540f282f10202))) (q (q (w 0x136435089190d4e 0x204c486889f09a6 0x1e7c3a187070dfe 0x20dc3ca8a131356) (w 0x141c24488591a36 0x114c2aa87930f0a 0x32d42e5801f1212 0x122402e81770196)) (q (w 0x5040cb81030a0e 0x6a410d809f1996 0x1e4c1e1890f0f0a 0x68c11285c90aaa) (w 0x24240d38ad308a6 0x11bc17583b30356 0xc4c41c4043803e 0x240444f89170a76)))) (q (q (q (w 0x1712024c8371216 0x12434e8181092a 0x21640d48813134e 0x2abc052879f0dfe) (w 0x15541e183c5013e 0x114c0d182250b92 0x6ac48481a715a6 0x7c012846f05d6)) (q (w 0xa6c0c08a768093 0x10641f984870baa 0x8b411c89110092 0x43c2658cc9007e) (w 0x2abc513822101f2 0x29ac1e18043078a 0x172448485550f26 0x7c0d481a30356))) (q (q (w 0x27c4d38ccb05d6 0x86c569845308de 0x2f72021c025044a 0x12e4024c02f046a) (w 0xbac04f8ccb005e 0xf14664405d804a 0x1740cf8a2302c6 0x94237809f1996)) (q (w 0x268c24340438086 0x10140aa86ab0536 0x332c66487ab081a 0x6ac0d48115013e) (w 0x295461f87ba80bb 0x172065c09f0502 0x332202ec2eb021e 0x288c0b58163013a))))) (q (q (q (q (w 0x27c665805d033e 0x2760d1810280bb 0x102c20788a11576 0x6742674177803e) (w 0x10140aa83c30912 0x1e1466482010a0a 0x15540a087931576 0x332c48385c91a36)) (q (w 0x11a442c83ed013e 0x7c40989131212 0x145408284d08303 0x228455d802d0062) (w 0x68c0d58181081a 0xa6c149809f05d6 0x22820c0c01f0532 0x40c134419d805a))) (q (q (w 0x228454a840b0346 0x27c0c0828300c2 0x346c4834103803e 0x9bc00f814102ca) (w 0x242442c846902cb 0xfb408181ab0346 0xa64409829b1226 0x6745d54103803e)) (q (w 0x60600f840b081a 0x2aec01885191641 0xa0400f81771142 0x27c081827f00c2) (w 0x244c0c3863080c3 0x5942298469089e 0x6a40d1881310b2 0xa0403081ab1212)))) (q (q (q (w 0x10c1f6805d0206 0xbac012801f013e 0x253c2a680b28087 0x251c4a482850d4a) (w 0x1860528cb280bb 0x284c2b4834f1821 0x1842a685550f2a 0x68c00f890500ba)) (q (w 0x6ac49f81a908e6 0x7c357890480bb 0x167c12f405d80ba 0xd8c1af894f1a7e) (w 0x28a2030c01f120a 0xc4c0308103814a 0x68c42f894d0a4e 0x69c41d81ab127e))) (q (q (w 0x40a030c05d0536 0x5de3368165815a 0xa6c4a180610022 0x1abc02e801f120a) (w 0x9400f8043120a 0x17a40b088e08087 0xd3c318862f0b86 0x139412f405d8c0e)) (q (w 0x167c2e188e10626 0x284c36085e90c5a 0x17422985550f2a 0x1444419834f0c0e) (w 0x17629982eb06f6 0x215402e86150711 0xbac0d588d30346 0x7c516405d86f6)))))))) (q (q (q (q (q (q (w 0x1aac038406186f6 0x14444198313030a 0x6ac46981a310aa 0x238c175801f1192) (w 0xe4098407186f6 0xbbc01cc0010776 0x26ac2c4858705ee 0x10643cf87930dfe)) (q (w 0x18a426c80151a2e 0x197434c869b0b3e 0xe42c640158caa 0xbcc17682f50be2) (w 0x7fc31f8aa10916 0x1bfc4d58a751426 0x345c3cf87930f2a 0x3ba01cc5650a66))) (q (q (w 0x66c087844d080a 0xecc502848909a6 0x18a40948ba513a2 0x136434e814b0b3e) (w 0x1ac446880150072 0x237c09d88d90aca 0xa8c35588b90ae2 0x88c02e829f070e)) (q (w 0x225c471807111c2 0x233446a88cb11ae 0x6a440785111066 0x6ac46981a310aa) (w 0x236c175801f1192 0x561bd88cf00c2 0x10c00a801f17fd 0x277200ac02506f6)))) (q (q (q (w 0x7c46482b914b6 0x15406940398b2e 0x58c0b388171132 0x7c46488c702d6) (w 0x5d46724043804a 0x233446b8bf90876 0x10c01c88c680ab 0xe600a8025119e)) (q (w 0x358c0b582bb01a5 0xc1c0d5893f1212 0x65c0118323003e 0x242415c8a0c8087) (w 0x67c0d5830702fa 0x8c1918043022e 0x23fa021c0df003e 0x1a940f48a2b0166))) (q (q (w 0xa143ec88f90d62 0x6ac47781a30712 0xadc19f805d91ee 0xfea030c01f11ca) (w 0x6d447c807183d2 0x6a4408834f1916 0x23bc0d188570a66 0x8fc1c440b38356)) (q (w 0x23fc35580b3069a 0x7c47280610d4a 0x185435788f70026 0x2292030c01f11ca) (w 0x23941c4805d047e 0xb8a02ec013003e 0x23fc29980b38082 0x1abc02e834f06c6))))) (q (q (q (q (w 0x20d403088fd09ca 0x215c0d588ef034e 0x7c47286150346 0xe40128043002a) (w 0x6a4038881080bb 0x23bc0d188570a66 0x41c05940618356 0x184170866d11fa)) (q (w 0xe141b188ff0a66 0x6ac477834f1916 0x1abc47b81a310ae 0x102038c01f11ca) (w 0x18a44f0404189ca 0x1a6c34c8be10996 0x2a7408f834c8167 0x23f4059867505ba))) (q (q (w 0x1f6435588fb0082 0x23cc47f806105c2 0x23bc0d3883511d2 0xe2435788f70356) (w 0x239430a8b2500e2 0x239444e86a5003e 0x1a9447f4041803e 0x1a9447240618a66)) (q (w 0x23461040d3803e 0x20440d588ef03d2 0xb741a6408d8352 0x41c229869b023e) (w 0x2c9468b855509b2 0x3be00f88e500c2 0xd3407d8c970165 0x1abc238811f089a)))) (q (q (q (w 0x19d405940fb8d56 0x2d8c1f586ba8167 0x2cc47e810708fa 0x3ec2298a9d094e) (w 0x23d407787951426 0x1aac0fe857119ae 0x23417087d90546 0x34c47f835706b2)) (q (w 0x1c41c482850082 0x23a447986af11ee 0x25430a889b11ce 0x215c44e8061164a) (w 0x23940d588ef0346 0x10c475805d003e 0x26c01280150072 0xe4021801511d6))) (q (q (w 0x23cc2704041804a 0x10463a8199032e 0xe402188e511d6 0xe600a8025003e) (w 0x31c4d1805f195d 0x1240aa8aaf08de 0x43c44e80cb046a 0x23cc65d8c75144e)) (q (w 0x1aac2b8826b13ea 0xe4358854f0d5e 0x7c472802511d6 0x540128ced002a) (w 0x684663813e802b 0x297c10780dd022e 0x5452e80230646 0x10601c8025013e)))))) (q (q (w 0x5402080f71209 0x5600f80250072 0x122c1f985a30775 0x14242c4858d0042) (w 0x1e144d581950a0e 0x62440087f50e22 0x6cc2b2885f0a52 0x19544a5893d0282)) (q (w 0x251c35586b1069a 0x8cc357835d0056 0x7dc0f58303128a 0x25044678949129e) (w 0x1a940f0803306fe 0x15c0150326 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(1,16912924830),(4,14794586003383372562438),(7,68915929865478614002499726),(8,16980582641),(10,639006),(12,1080966727188471920),(13,39881586512057762335949638470764413062),(14,657604719695413264),(15,59),(17,2031799),(18,1294366),(19,824254950485975175),(20,8486322025807343861928),(21,34231414157674715970716214381297385494),(25,1974430),(29,1121528810917257389),(30,8597034021494373867689),(37,579393721486876025016562384936),(38,4612208489316584456252),(39,124824321182498850242396171),(41,774704908217745549),(42,68009715206184999347904558),(44,123157786058799),(49,500181277295937707954779816075),(51,37783101309053563100954672),(52,15680295474736128458800),(53,6899906541816393212043),(54,9150675063626660593871),(55,8486331036855090684078),(57,1121499123834839191),(60,123155906297903),(62,1089998115900416169),(65,13577312602188029493265),(67,9187568539678109270162),(69,116010826260627),(72,1932106369059225617),(78,981886984019730567),(80,62871780463815627778539664),(82,1515679),(83,5111783786803820587637561634480296),(84,76171514141193877023252652),(86,8412566580757278351528),(87,9298280542513306984628),(88,101167352135827),(90,8929061902373466005673),(91,6936818046012461760659),(92,1121523314097250473),(93,6862837367098044964922),(96,1040438178832834729),(97,16107651184),(98,1139547610023633080),(100,343046002986612181501834285455429326012562),(102,8929278100996384669847),(103,13208620921142909927527),(107,101166815223965),(110,8412526041763025109131),(111,12281716783),(113,12765664862996902658067),(114,1089999768255258822),(115,1121530463808970936),(120,8855491120847081283680),(122,34156102444244244965580829),(127,569521335145023207764584366274),(129,132503769047199),(130,8855414550312466382990),(132,16980517096),(133,555387347823282905212107462991795080863752),(134,84628054252211733247762454),(137,123157786058926),(140,1080987069696835665),(141,963152110539021030930667094022),(142,1135030263077912622),(143,114363102224523),(144,616567288468577138173910843565),(145,42041886280970012701146392644845707433),(146,25577393810344079191474197003519500690074068238353),(147,1089973376687399081),(154,13355924648408021327914),(161,69520134529876093897367686),(163,138550143336572),(167,856730678146176996341057290266),(168,1338782645162543749576811622776838),(169,309521584070648513799190446118),(171,36573843403002462444134417),(172,1080966727188471967),(173,940906974040123966614305194044),(174,1080966727188471958),(178,72846193189348918418538655),(180,6936818040514165268627),(182,102264380407942),(183,96768768655499),(184,132505983885488),(185,9298280542513306992820),(186,8412728724089973891266),(187,5111783787106199801143042124406943),(188,9298212923638247186507),(190,101167351849095),(192,542280306608377477139778388110),(193,123155906297915),(197,136903225057464),(198,1040432681274720431),(199,32342344757422828875407377),(200,145656971797817566969107077688709412519953),(210,108864201736338),(214,827016490425324027076103684110),(218,136905439977641),(221,9187573055923462529205),(223,73449032767664997121982584),(225,873790146729820294),(226,199027308986435),(227,1657386792527667271),(228,136905574064312),(230,14905419600110310195234),(231,9187505471139035340972),(232,873797843311214726),(239,107214464712872),(241,1135044011537260713),(246,616563056305790213544421212299),(247,123314123386405014953541657),(248,1121515066753458342),(252,616566985757439349450776002744),(257,136904768463029),(258,3579082724901046591502),(259,6899870504772298784910),(260,386607293668238145668766643469147292467217),(262,136905372786883),(264,8412557571359201657000),(266,1053941280395296874),(268,199018785882147),(270,1026919682631073959),(273,1135039062526509102),(275,10994736881380318609451),(276,8412526040113757872262),(280,1026919682631098536),(283,102266662387880),(285,1294383),(286,1139547611231748280),(288,1053944578930204810),(289,1585335794821455960),(290,874060927979944469309990576208),(293,16711983320),(294,15237492540077366697998),(295,3166841946425577600608726120151796729356886022),(296,136905507012789),(297,82209907568657337390530567),(298,8265123242997524987979),(302,960675626661731354803788120098),(304,616549754764016633857463517272),(305,12483674158),(306,12483739822),(314,117270416639030957860732957),(316,616563661211475939968058720450),(323,5050916749441153720921905543266487),(326,41875732791404047301230847084618776759),(330,1294391),(334,1008905284121591904),(336,1769667),(338,34156139261164601313984526),(341,8265069165717538734161),(342,1139510773363867816),(343,1035926881885814886),(345,1000293334364073782189368819741),(351,36574175471427284128694297),(352,827020116834338899993043746830),(353,1089973376620322962),(355,1002755310541218761608228102150),(356,7158165463546190708870),(362,15033909344),(363,132503299317935),(371,73450729886136926427553966),(385,102816686661805),(405,12483739806),(407,827014676003959742973000204302),(413,12987070839973862924305),(418,1117027414004105366),(426,856755460460896347352579309647),(429,101167352135839),(439,623997044324478254521815269548),(440,252561531298705554139634548742),(448,213858635857950),(462,1522279351784644626),(463,9187564044322940010673),(476,1121523315976298665),(479,1026919682966675598),(487,75264635363083714307678375),(489,8929061902373466046630),(490,136905506881717),(494,9187564041576979701936),(497,68915745429567472613580967),(504,12322906976431257542726),(510,14020088509750865256508),(512,75264635363083714307678358),(520,623997044361407791257462661287),(521,981897982156300426),(526,8633913992795529773222),(527,76473745663680668939780273),(528,136904768757943),(530,247606446115881703097323814922),(533,626472924366146514227314466984),(549,86867861291024),(554,103916131229862),(561,12322906976431257542670),(565,1121528813870096557),(569,1080977169931051089),(570,871585959134110393705593700449),(573,7158165463545855164550),(576,4169450606599229636687),(577,1080987069898670224),(578,1008923428546789520),(583,4169432588352093806640),(585,136901815558313),(586,128104850071694),(599,8043618171438351753274),(600,126034796753829742013726740),(604,58639359327890676726710406),(610,123157517549664),(611,9998432544218889142278),(621,57491443542417847953778846112267059206),(628,13577366650333239771216),(632,75264635363109005356892328),(636,9298244509318241558704),(641,1116996623987441784),(647,1080963428250927248),(648,12215238809),(651,8597218685024296616130),(655,837769597994287247),(657,1089975026223218802),(658,139104395657389),(661,837768498281513018),(662,139100503318704),(664,871585959134056320822714048603),(669,9150422813660022513722),(673,1139547609419407541),(674,127558852329543),(676,1135030266232520860),(684,9298280542510018601129),(691,194620672491619),(694,6789212565475876470904),(695,16242229475),(696,16242262243),(699,579418203932035384258610643041),(701,133602676687006),(704,9298280542513306984598),(706,5111783787408652625982783657197736),(723,219905949810718),(724,8486349051803691532462),(729,13282196222757367775272),(730,13282196226605859799080),(738,1080992019110232232),(739,623997044361407791257462669479),(758,1121528813870317751),(759,75264672256571311836741776),(765,623997044029123177712020955292),(766,5111783787408652625982233968566452),(768,1035937327380496551),(770,599232499111769452597506064552),(771,103915527143470),(785,136351992184922),(787,1058442130840871051),(796,1040432681274704047),(812,70730757467960454830981289),(819,13724918087124272185396),(822,9298280541963685331113),(828,1117027414004367540),(834,103366375415984),(871,14351864145614343323654),(872,837769598330044584),(873,14499438098204019736582),(875,127242025229758921382625287),(876,14942159955973048975366),(877,15089733908562725388294),(878,15089887040847405711394),(880,3481969),(884,14315123789751604543522),(886,14647165183078376472610),(888,34155069318466083049578510),(891,3547409),(895,3547417),(899,3547421),(900,3121439),(910,1139547611231617208),(914,128452353245149422426865676),(917,163425616307353245215308726278),(918,3350827),(927,3187043),(929,3547447),(937,1080944184179867760),(938,2028448957264014187361744988487686),(939,702641815480746012),(941,1053922586415644778),(942,15052993570294320398402),(944,15369625702),(953,100067236249616),(956,3481935),(959,139100570378413),(962,3383643),(968,34156139369251542462447686),(980,8966153560996902494342),(981,842269899086880907),(993,1121529362753642697),(997,1121515066954801302),(1052,3122240455364105195389349438561857214248787978),(1072,878300895263449260),(1087,1080992019110232231),(1100,783706608773414958),(1104,837749804301860922),(1110,1008886590141939808),(1116,810743601982406702),(1122,1135006073687965820),(1237,3383655),(1243,3449209),(1263,134702658117778),(1269,279807093823638639888784769041),(1273,29922832695026112912244742),(1277,36574286124867379909812249),(1278,3514721),(1281,1134987379708313724),(1287,1135028616763613340),(1289,3416445),(1293,14315123807345938333762),(1294,9187577558973266985127),(1296,842260551895662682),(1299,932341340804694166),(1300,132503769120943),(1301,1135030266030686301),(1303,3383631),(1310,12483674270),(1311,12349472829),(1314,15503745190),(1321,72846340898429289400500397),(1327,16711983288),(1328,2535581007851665260734022372622370),(1330,72543814295617704243101838),(1333,3383659),(1338,3383667),(1340,14497112214),(1349,13872496542762679066649),(1357,9298244482926741102748),(1359,87421510336535),(1362,623994928445985477490598428826),(1365,3481963),(1366,103915594293390),(1367,8486322025257252274310),(1377,13577366650333239574576),(1381,3837359656632313913361),(1392,3579078226249758515226),(1394,1058442130840731787),(1396,9298280542513307254996),(1402,84629271881429188815798289),(1403,2028466290842674116885172300431366),(1406,34155733486843123370377230),(1415,12765709902292852490266),(1417,3579082731499056414794),(1420,3579064711052628934726),(1427,9187577559523492823249),(1434,1121523865061089449),(1436,136904298954960),(1439,8486331036855090659496),(1445,7158106903556895359110),(1450,37783212016548400826384464),(1455,1711502556964683868),(1458,75264118786709951224545474),(1466,1139543212648366256),(1468,136905573990583),(1469,12322888955985366491143),(1470,2332724719933924086383570313297926),(1474,579413066993516285054074077322),(1480,1085463729074946190),(1488,100957333674368742474727496),(1490,1089990971088339142),(1493,8633913992245169733770),(1494,136904701657289),(1496,132506990485680),(1504,16175112368),(1509,1585335794821365789),(1510,136904768422005),(1511,136901815623856),(1513,1589839395187032124),(1514,4612172460518827057181),(1520,1121521666105114818),(1527,1585329197751697487),(1532,123709353738286),(1533,5111783787408652626005325860470984),(1541,111225787599529900205940815),(1552,1585329197751697425),(1567,96768768532615),(1571,4169450606599229603919),(1577,84628054112583101765001223),(1580,4169432588351825117201),(1582,1139547609419415733),(1591,12348530737),(1593,4612172460519363936285),(1598,1049465169229701254),(1601,4169450602750334599185),(1620,8265082710607321956496),(1624,873796744135131270),(1625,139100771778736),(1631,1035943376841785478),(1635,1040432681274695830),(1636,7158124910807975280774),(1637,113812541137055),(1639,981872140075745370),(1640,8523413684433464967302),(1648,15369437304),(1649,1062978720112394410),(1652,132503702012077),(1656,8264979100320718872634),(1659,12483739801),(1661,12765628834750780792858),(1664,7158165463547197513866),(1670,16616688715103144019930474951534026758),(1671,85837127803408787347546131),(1677,3579078221851175133210),(1680,1026919682966675591),(1681,68915929865480813361356946),(1683,62569069330520607659778214),(1685,119859251167322),(1687,8412526042313250930856),(1692,309519165923762284772831928334),(1695,9298244509318241452204),(1697,32342344752912628822786065),(1705,1121499123834814637),(1706,32342344752912628822712334),(1716,309521584070576447957271765017),(1719,102265252479034),(1722,2535600816706162203105429503025169),(1723,136901480038566),(1727,134704335896755),(1729,1080981022584717456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1864930 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fea01cc4cb0209 0x9dc14c80390f86 0x143a01cc02303ee 0xe2020c223036e) (w 0x8c02083cf0cea 0xd7435586b10712 0x1a9417f803303ba 0x226402b80548083)) (q (w 0x171c2de81f70446 0x1a943558023015e 0x85c21080228087 0xcc1bf82231172) (w 0x10a024c0150326 0xcc1bf80d90082 0xbfc01580150326 0xae07c802d0602))) (q (q (w 0x171c10b81f70c0d 0xd341ae8023015e 0xdfc352802b0d56 0xc0400a81930066) (w 0xd8c024402b85fe 0x140a020c35d06be 0xabc291821502a6 0x1abc35585c7118a)) (q (w 0x10400c81f703d6 0xd3c1b1835f06ba 0x78400a81930066 0x31c08f404185fe) (w 0x23340b482a708f6 0x84c1398259119e 0xbfc01580410712 0x64c019837f005a)))) (q (q (q (w 0x35dc011402b802a 0x1060398022805b 0xae020802b0059 0x167c62c84ef1211) (w 0x7c434c881309b2 0x348c4ef82850532 0x240c0168d2701b6 0x24140198913121a)) (q (w 0xc8c0158a3d003e 0xb600a81930046 0x7c48681810071 0x9dc33a866f0ce6) (w 0xc8c1e782e5179e 0x44451e80230066 0xb945e78277089a 0x8c0198323079e))) (q (q (w 0x132c5324039947a 0xe40c5817517f6 0xb945e782770532 0x240c339866f0cea) (w 0xf3c0fb801f121a 0xcc51e80230646 0x1aec38481948073 0x241c25785eb028a)) (q (w 0x1a9c35480751222 0x24642fe8859155a 0xa3c3bf80d70712 0xf3c32a80390a56) (w 0xc8c01681f703d6 0xcc48980f90046 0xac51e801f120a 0xa015c0150326))))) (q (q (q (q (w 0xac472802d8d4a 0x540c9837d003e 0x23940c9802c8057 0xb600a837d003e) (w 0xc1c18181eb0421 0xcc0ae40398612 0x540c9802d0056 0x10e011802c8083)) (q (w 0x2ba024c6a50239 0x1a9405085850b22 0x1a94054405583a6 0x2fe40db817500aa) (w 0xc1c2bd82b10092 0x233402183230612 0xdfc02088cf11ae 0x64c016802b0066))) (q (q (w 0x1dfc2fe4041802a 0xb740f586490a56 0x10046638309060e 0x10451e80230646) (w 0x64c019802b005a 0x107200ac01f002a 0x113a015cd2f03d6 0x722016c451084e)) (q (w 0x13bc3e5404193be 0x35407940438046 0xda462e82e9097e 0x1a7c05a40498ce6) (w 0xfa443f4055863e 0xad41ea82511aee 0x17627781f080af 0x16a41738559014d)))) (q (q (q (w 0x2ba02fc323179e 0xd7414e8305042e 0x8c191835f067e 0x13bc06440618d56) (w 0x19d413986b1016e 0xd7434280570ce6 0xf3c0fa81f70452 0xe4039830503d6)) (q (w 0x1c61918a5f0606 0xc22046c59110fd 0xc8c039cd7700e6 0x26e2e18630812b) (w 0x52050c3ab07b9 0x355400a40a79a86 0x2ce0ab8014815f 0x145a05ac2050029))) (q (q (w 0x27ac00a40b78542 0x3263788014818f 0x3a065cd390029 0xe5c0fc400f83be) (w 0x1861b1806081a7 0x3fa06ac24b17f5 0xca402440d98542 0x600280008093)) (q (w 0x338c316858f0bcd 0x9f43018b9100b6 0x482002c291045e 0xc74215405b83b2) (w 0x6003800081df 0xdba003c18f0321 0xc8c09140f38b6e 0x1f207bc1d50046)))))) (q (q (q (q (q (w 0x8c19185bf047a 0x15b410e830480fb 0x8c191868319c2 0x1f603e80f681f7) (w 0x2e92046c3e10119 0x1c741e9808d0d46 0x314277869d0a86 0x2cd2062c0230646)) (q (w 0x3ea07bc21709de 0x8c191877f00aa 0x3bc15a80cc80ab 0xc246bb81d518ba) (w 0x17ea066c0230646 0xf9c06a85c500ae 0x1a7400a84351b06 0x283a07fc0230646))) (q (q (w 0x2ce413c80b70a1a 0x240c277869d01fe 0xc8c3418ce1003e 0x10d40d881b70046) (w 0x1a448840b7802a 0x16742f18baa80d3 0x36c0204027804e 0xc8c51e818d198e)) (q (w 0x1060d580b70046 0x8ec40740b78d5e 0x1cc0fb81b70356 0x3fe01183230082) (w 0x354c5e7835d01f5 0x32c46841058046 0x237446d807f0d62 0xa1411d8025028e)))) (q (q (q (w 0x7dc07f80b7020a 0x1cc0d5801503e6 0x9601183230082 0x104011807100bd) (w 0x3dc0824025804a 0x1040398025070a 0x1812012c0230646 0x1f407780fb0efe)) (q (w 0x1060118323083e 0x92038c6a50049 0x44c012c071018a 0x15401183231966) (w 0x8c191852d1966 0x1a8406680fa80ab 0x8c191877f03ee 0x44c02a804100fa))) (q (q (w 0x135a020c6a5004a 0x2cfc300864b0602 0x1040ec81d30b8e 0x1560118323143a) (w 0x1a0c59f81bf0821 0x1c602080230646 0x7542e386ab05a9 0x8c191805500e2)) (q (w 0x94020822301be 0x154680807880ab 0x37c49180230646 0x15602080250446) (w 0x37c011809505a9 0x1c602080250446 0xaf42c0808d09ad 0xc8c04580410602))))) (q (q (q (q (w 0x7ec45680b10046 0x88c06f805500e2 0x10401280230646 0x5f4017802680ab) (w 0x331c04a8a451962 0x8c19181f7031a 0x277c14681f0804f 0x33843538c3f077e)) (q (w 0x15401380410d06 0x35dc18480db012a 0x1f6011832302fa 0x49c16e84f103e1) (w 0x9c02083230bfa 0x8c04a8d7700aa 0x2de5c28bce811b 0x33840be807d1a42))) (q (q (w 0x15c04a83230d06 0x8c02a8027011a 0x8c04a80b680fb 0x3161478860816f) (w 0x2f5405181af0ead 0x17ac06280b70336 0x22843a9875b08b2 0x1a9c23d88ad1406)) (q (w 0x36c046805700fa 0x10d46bb80950612 0x1040118323002a 0x1f602a8025004e) (w 0x1aa4183801b0591 0xac2e380d70c92 0x9dc5e7810505ca 0x10d4020868319c2)))) (q (q (q (w 0x28740fa81eb002a 0x94013832300fa 0x2f3a00dc02300aa 0x15c07d828f155a) (w 0x9c03e81eb0046 0x35200dc01b00aa 0xe842f58c8309b2 0x280c3a9875b003a)) (q (w 0xa6405881c3115a 0xb9433a8389050a 0x10400d85c70822 0x940138323143a) (w 0x15403e81f50046 0x10420880b08037 0x9c03e801b0d4e 0x5b402a80230646))) (q (q (w 0x1f400d86af03ea 0x35fc50e401b80aa 0x45c1838309197e 0x8c1918015086a) (w 0xb5200ec01b0016 0x2d7c1464027804a 0x21c67184cf0bd2 0x10fc35382390766)) (q (w 0x28bc50983ed1222 0x1e4c3ca80b5031e 0xc8c483833b0a42 0x88c00d80130046) (w 0x2464489802501be 0x21ec00a807f0082 0x155412282608057 0x88403140558bd6))))))) (q (q (q (q (q (q (w 0x174c1f681f100ca 0x29ac15284d9017a 0x320c3e887c50dee 0xd9c1c482851586) (w 0x154299885902be 0x1aa42fe89150aca 0x5400d80230646 0x243c01280df0446)) (q (w 0x244c02089190bd6 0x1fc01586ad1222 0x11cc00f881310f6 0x7400a8435004e) (w 0x88c06f8078803b 0x2d52013c041004a 0x123c4b682ab01e2 0x28ac09c869d0b3e))) (q (q (w 0x1ac14286b10372 0x1abc0f580fb020a 0x8d400c80390606 0x1043418ce1004e) (w 0x9400a84350036 0x740398a1d0caa 0x171a00cc0230646 0x640ac85ef0d56)) (q (w 0xc8c00e8073143a 0x18200cc0410046 0x104111805f01be 0x41200ec023004a) (w 0x1cc00e81eb0532 0x7600c80230646 0x28740f582e501b9 0x6c044868319c2)))) (q (q (q (w 0x8c1918299179e 0x8b41b940278032 0x6bc013845504f6 0x8c14c8089179e) (w 0x7400c801b0082 0x6a41bc844a804f 0x88c06f89090156 0x9400c801d004e)) (q (w 0x16411140198082 0x9e0c18908803b 0x1474013848f0185 0x2b945f080510866) (w 0x15c42ec85e10c4e 0x1a64265859f0b3a 0x277c0df848303e2 0xa1414782991a46))) (q (q (w 0xc2403886390182 0x5421a8d77012a 0x8c191868319c2 0x6c0098017004a) (w 0x7dc00e40138032 0x10401280190026 0x95404082a48037 0x6a4358881d0556)) (q (w 0x3c44b38015086a 0x37c357896512da 0x9402081f70446 0x4c0f98105050a) (w 0x88c11d801b0032 0x10400c801303ee 0x45c03c4013804a 0x4401d80a9060e))))) (q (q (q (q (w 0xc8c3418ce10026 0xf8c51440198046 0x4c3418ce10536 0x6e011832300e6) (w 0x45c08e80df0031 0xec05483070036 0x44191868319c2 0x3ca00cc0130046)) (q (w 0x6402c401b88d6 0x6ec26580e4803b 0xc1c037839f0bda 0xa8c07d80230646) (w 0x32a2012c013053e 0x18bc2f3841308f2 0x1704301822f000a 0x5421a817301f6))) (q (q (w 0x15bc0da86ad0022 0x4c14d86390d4e 0xc8c00c801d04c6 0xaf455240058046) (w 0x4a013c1c30116 0xb5c1ad402b8066 0x338413f8aad0462 0x68c54d8a290d06)) (q (w 0x74131829b0056 0x8c19180110032 0x5c401340398026 0x2ec4654847f0746) (w 0x3ec00282670c5e 0x24c183830905ae 0xe40be819b0332 0xac0d481a31536)))) (q (q (q (w 0x74131829b1452 0xc8c00a84350032 0x1601180130022 0x9e45b2847701a5) (w 0x6ac051801709de 0xa6c0db80a10c72 0x1a0c6708015086a 0xc8c0be80050026)) (q (w 0x83414340198046 0x3384037839f004a 0x1401183230d06 0x17200ec0130536) (w 0xa7c07d80230602 0x7400980050546 0x940548042804b 0x1a0c670829f003a))) (q (q (w 0x1401183230022 0x645c8401d8026 0x745e7825b0026 0xec05440198046) (w 0x44191868319c2 0x2ce2012c0230026 0x18cc2e084ef01b2 0x543418ce1086a)) (q (w 0x941b982670646 0x2f3c00882d90362 0x8c0098005003a 0x157c4ef8b78804f) (w 0x2a6c30282bd004e 0x941b980190646 0x2f3c00882d90362 0x4c002801d0046)))))) (q (q (q (q (q (w 0xb64012837308d6 0x140d880130022 0x96011801d179e 0x1200dc20d0035) (w 0x722013c0230842 0x9c2e180fb05ca 0x745e780050026 0x2cfa002c0230646)) (q (w 0x6c00281d30032 0x4400e8bcf004a 0x1601183230026 0xb04009c17912bd) (w 0x1b3a00cc94f132e 0x14001401b8042 0x8e002832a803b 0xaca012c313057d))) (q (q (w 0xa5c04d4027859a 0xe606d82c28057 0x1ea201dc1ab0529 0x9b43954041801a) (w 0x840a68149048e 0xfc467d85d51586 0x28bc3c28a6b0dc2 0x17ac5f787930f32)) (q (w 0x10d440a88250232 0x9341fb881d0a66 0x4645f780f50f26 0x20742998435104a) (w 0x8426380848087 0x1e4c517843d07e2 0x346c2aa814d0292 0x1aac413405187ee)))) (q (q (q (w 0x14142e886bb0c6e 0x1e543c28a6b1426 0x59202ac3f70f26 0x17a402a85310056) (w 0x69c02884530c5e 0xc1be88130536 0x204400f837b0ee6 0x202c40a881f000a)) (q (w 0x207429986b5086a 0xdf440440038086 0x1440880030356 0x11424883708007) (w 0x10e467d85050042 0xfdc517878508c6 0x2c04b81428057 0x2c63e816e8087))) (q (q (w 0xa412d824106de 0x2e514829b0cda 0x1d8c3c0839d1741 0x2c3c28280d10db6) (w 0x14632a83fc808b 0xf0c3b0802d0761 0xbc11a8b4a805b 0x692017c59d0506)) (q (w 0x732018c2070062 0x168c2d2875d0cca 0x3b432e84b080ab 0x2df40a48af709ba) (w 0x116c5bd83b509b6 0x204357832e80af 0x1e4c517843506f6 0x6a43b9845b0aaa))))) (q (q (q (q (w 0x13fc0d18a2b002a 0x1ad400e81ab098a 0x1c9202cc00504ca 0x2bd441c8d0d0be2) (w 0x176189868d0cc6 0x12ac18880270d7d 0x2f8420c875d1072 0x3e426c805d11c2)) (q (w 0x1b6436d819f099e 0x1d41d983b50912 0x14140a0814d0292 0xfdc67d846307e2) (w 0x1e645bd86af11b6 0x1e14517879f0dfe 0x9943ca8a130f26 0x232c46a88d7119a))) (q (q (w 0x14444198855112e 0x1e5c4db8059118e 0x6a43b9845b0aaa 0x13fc0d18a2b002a) (w 0x1400e81ab098a 0x15c466840278d6a 0x1140cf8635022a 0x53403a807b0766)) (q (w 0x33ec23183f10282 0x1e1451788db07ee 0x215444b88cb0f26 0x6a43b9845b0aaa) (w 0x13fc0d18a2b002a 0x1ad400e81ab098a 0x164002802711b2 0x9e00282650d5e)))) (q (q (q (w 0x20da022c3850159 0x1447281a713f6 0x245c32b81a90176 0x245435a801d002a) (w 0x151421f4059803e 0x10ca02fc07504ee 0x5040298d1b07da 0xbb431f405382f6)) (q (w 0x165401f85631072 0x43c08a84cb03a2 0x17c029819f01f2 0x167c34e84d917c2) (w 0x120c24786d10bee 0x28a4142828f1226 0x1aec1a785e90712 0x5ec2a484350d7e))) (q (q (w 0x242c05284ff0a9e 0x2394481890d1202 0x1640f18915000a 0x1bfc0d38837004e) (w 0x1e4c53a8a2f0f3e 0x116c2aa87951426 0x1ad400e81a91026 0xfe2908015003e)) (q (w 0xedc36c814d049d 0x7345308d0f1596 0x1204144828b0d6e 0x1a64489859f0106) (w 0x195432f865d01ce 0x1e6438386e1007e 0x20dc22d85550f3e 0x540d481a71026)))))))) (q (q (q (q (q (q (q (w 0x242c35a801d014a 0x16400f89151202 0x1abc48786a70a42 0x1abc44f403f803e) (w 0x216201fc01f007e 0xfc35780538346 0xfe35a801d003e 0x16608a809d033d)) (q (w 0x16455782391141 0x17e002801f0a3e 0x10d40cf80e1197d 0x74087800d002a) (w 0x69c41b40618d6a 0x28bc3c2843f00ae 0x8142aa87930f2a 0x227c29086b5003a))) (q (q (w 0x5422d801f1216 0x204c020891500a6 0x43c0308075011e 0x7400f84ff00be) (w 0x9c00a84350d6a 0xfe357803f0b06 0x10635a80a50039 0x7c01f86af1add)) (q (w 0x308201fc6b5003a 0xc1a7890917a6 0x12bc0d483890356 0x13fc06b828f10b2) (w 0x9c35a801d002a 0xfc48885eb0082 0x68c1b94053803e 0x1400e86d10926)))) (q (q (q (w 0x17e101838880af 0x2b0c00180910f9d 0x116402f82850532 0x216401f8911002a) (w 0x10402980570346 0x7c35a801d004e 0x7c35a801d1ade 0x7c27f81a3095e)) (q (w 0x28a2029c6b5003a 0x14c489829b09f2 0xfc013801f0d6a 0x16dc00540538082) (w 0x1204484400b800a 0x17ac0d184af0356 0x14c2cf800b1226 0x7400a84ff0082))) (q (q (w 0x244448180270d6a 0x31ca005c01f007e 0xd3c48488590a76 0xe240d581a3034e) (w 0x10635a801d003e 0xfc48885eb0016 0x30846b74053803e 0x1f3c4fe81a3095e)) (q (w 0xa64409845d1586 0x7427f8053050a 0xfc48880270d6a 0x2ca029c015003e) (w 0x18b402bc3130b3e 0x204c2f48909106e 0x6a402081ab034e 0x7402989130536))))) (q (q (q (q (w 0x1447280270d6a 0x29400f800b122e 0x1422005c6b5003a 0x1e14395850501a2) (w 0x9243e2807b00ee 0x19c56180cb018e 0x3c440e892107ee 0x9c135801f12ca)) (q (w 0x13fc0d18a2b007e 0x10d40d486170232 0x1ad400e81ab002a 0xdc2d7810a8083) (w 0x1cb437681ef0622 0x1d52029c5750e52 0x4cc03b80fd01da 0xdc2d780bf0262))) (q (q (w 0xb1a02fc5750002 0x12c09280c901fa 0x7342fb8001002a 0x1dc02740618bf2) (w 0x1b6468683f9029a 0x184076812f01fa 0x15d4000805f039a 0x14c11386f70f26)) (q (w 0xa4c1478215058a 0x21a441181a7108a 0xfc47b88b31252 0x123c3cf86ff0bee) (w 0x9c135861f0bf2 0x1e643708ac3003e 0x68c51580410aaa 0x185c08c828509fe)))) (q (q (q (w 0x6ac00a84350352 0x13e35a801d000a 0x159c24585a30095 0x1a6432a863f0c82) (w 0x263c39f8251131a 0xbb418883130dd2 0x123c2cf8575070e 0x187c2fc879314ea)) (q (w 0x69c42288b311ee 0x1b845618215058a 0x28ac02085550f32 0x46414284ff0346) (w 0x5421a81a90c2e 0x1ad400e80050356 0x9c149803f051e 0x18634e898e80a7))) (q (q (w 0x14c02784d909ca 0x1e643708ac3108a 0x10424785550b3e 0x69c01f8285070e) (w 0x46427f81a31456 0x5421a81a90c2e 0x13e35a801d0356 0x259427280a500c1)) (q (w 0xd5c212405389b2 0x11c06881510416 0x175430f86c10042 0x33ec2828219038a) (w 0x1b8450983f108c6 0x1e54517878514d6 0x64c00f87930f32 0x28ac01f802704d6)))))) (q (q (q (q (q (w 0x185c08c84ff0346 0x740d584350352 0x541fb85750d6a 0x88413f40618bd6) (w 0x2aac23185d500ea 0x185c08c80270ef2 0xfdc02784350352 0x740d580150bd6)) (q (w 0xd409540638d6a 0x5fc13a86cf0202 0x141436080d1029a 0x1bec3c587fd19f6) (w 0x2484020828b00c6 0x207443188ef1156 0xfdc2f5806117de 0x542ba859f00a6))) (q (q (w 0x68c51581a9007e 0x1ad400e80050356 0x344395406589fe 0x14142ea8021008e) (w 0x29ac144846319f6 0x20740208a2f0f0a 0x1e4424087c50716 0x7c1fb85eb09d2)) (q (w 0x68c515802704d6 0x6a430b811909fe 0x740d58015086a 0x14434d40478d6a) (w 0x263c0258a1306ae 0x120414580a50f2a 0x123c27284dd09c6 0x21a44b288231842)))) (q (q (q (w 0x6a401f8015008e 0x740d581a31456 0x12e26c84ff0d6a 0x18c3fe8a3f0d81) (w 0x194029830d0bd6 0x28ac01f804b0b3e 0x1ad400e81ab0346 0x11a025c04f09fe)) (q (w 0x20fc422855500c2 0x68c51581a7007e 0x6a430b811909fe 0x740d58015086a) (w 0x40462940518d6a 0x5fc13a80658d9e 0x1b0410580d1029a 0x24840208cfb0a0a))) (q (q (w 0x207443188ef1156 0x2fbc37d878b0ffa 0xfdc2f5806100c6 0x68c51581a9002a) (w 0x1ad400e80050356 0x15d4028804b09fe 0x3440a6801a8083 0x346c58c8afd1626)) (q (w 0x1ec08d401b802a 0xf442d581ad0cce 0x15d430b84ab0eba 0x5fc03240618fbe) (w 0xfe40308ae10292 0x1ba436e801b07de 0x1aec1ac83570416 0x185c08c8c731906))))) (q (q (q (q (w 0x1440258015086a 0x24a445988f70aea 0x1e4c517879f0dfe 0x21a461087951426) (w 0x1044b281a91046 0x6ac0d18a2b007e 0x13fc35a801d000a 0x18601a82528037)) (q (w 0x15433183d90b65 0xc3c075804d0266 0x1b6c3d886e904ea 0x15d436986cf0db2) (w 0x12341ec8a60809b 0x3f42838357025a 0x12c0a48d0f01d2 0x24a445988f700a2))) (q (q (w 0x1e143cf87070dfe 0x208c4348c210f26 0xfc02089650352 0x140d581a31456) (w 0x6c27f86b5003a 0xfe40a68d1a80ab 0x1540264063802a 0x24a445988f70096)) (q (w 0x1842fb85f90dfe 0x1e7c37b801b0c32 0x208c27f8a2b1842 0x21a44b2806300a2) (w 0x46401f81a30082 0x5421a81a90c2e 0x1435a801d0356 0x134188805e809b)))) (q (q (q (w 0x1bfc00d85f70c32 0x208c610879f0dee 0x22cc494886912ca 0x28ac01f804111ee) (w 0x185c08c84ff0346 0x6ac00a84350352 0x12c35a801d000a 0x3ac104401b80a2)) (q (w 0x3f436786e904ea 0x2e2000c0011072 0x2dec36b89810766 0x343c367803500f6) (w 0xc0c1a7835d042a 0xc4c374898f0712 0xc3417782f1061e 0x1bfc3838a2f0002))) (q (q (w 0x1e5c2fc85f70516 0x18c247879f0f26 0x25944118c21188e 0x22cc494897110d2) (w 0x12c00d804711ee 0x185c08c804f00a2 0xfc0138015086a 0x6ac0d18a2b0352)) (q (w 0x1ad400e80050016 0x19b4022400189fe 0xc341898a29131e 0x40a00dc29b12e6) (w 0x5dc4c74035808a 0x262c14d801b0166 0x740d489731046 0x1254162800e8037))))))) (q (q (q (q (q (q (w 0x4d469f85f313e6 0x9fc110822b0baa 0x9c35a829b1782 0x541fb800b007e) (w 0x2a7c187810c801f 0x9d463985f30dd2 0x524367800f12ea 0x33ec03a80210282)) (q (w 0x18c00d83f108c6 0x28ac01f8027002a 0x1ad400e81ab0346 0x1e7c37f800109fe) (w 0x1e4c5358785145e 0x208a020c00b0486 0x6a401f80150006 0x3a001c6b5003a))) (q (q (w 0xfc403a80211a1e 0x23e447b832f04ea 0x29ac020838111e2 0x1e7c3c98707145e) (w 0x9ac0c984350486 0x68c515803f004e 0x13fc35a801d0356 0xc22d80630002)) (q (w 0x28a2007c005002a 0x262c4c785c3008a 0x2941aa897300a6 0x6ac00a84d909ca) (w 0x15543c98785145e 0xc22d800f0083 0x68c5158001002a 0xfc00584ff0356)))) (q (q (q (w 0x3e35a801d004e 0x6f40e081351165 0xe2c1f88928808f 0x29ac023800f0097) (w 0x116c2aa8793145e 0x28ac01f80150006 0x1ad400e81ab0346 0x1c434400f89fe)) (q (w 0x1e428885b100e 0x169c54f83110261 0x840a081490012 0xfc42318cfb00ea) (w 0x260e58193002a 0x9ac004801b11ed 0x6a40038063006e 0x28bc3cf86ff003e))) (q (q (w 0x116c2aa87930f0a 0x6ac0d18a2b002a 0x12c00284ff003a 0x15540208793145e) (w 0x1c001800f08b6 0xfc0138015003e 0x6ac0d18a2b0352 0x13fc35a801d0016)) (q (w 0xf4022400f8002 0x2946748a291a7e 0x3c4b089670536 0x2c0d5803f004e) (w 0x3e00086b5003a 0x8ac69f84950069 0x2bc14d807504fe 0x21144028847105a))))) (q (q (q (q (w 0x9c007883f1082 0x6a40d181ab007e 0x1ad400e800b034e 0xf94593400f8002) (w 0x1aec23f83310caa 0x10bc0ec81d30606 0x18b43188d3f0bd2 0x2200dc0050d6a)) (q (w 0x1ec402e85b5006e 0x5241e886d3153e 0x10403a807b0282 0xfdc05780a707e2) (w 0x24b44c588f9108e 0x40d3802704d6 0x1e64031800f0aea 0x1e14517879f0dfe))) (q (q (w 0x29ac0238797136e 0xc22d85550f26 0x28ac00f81a9000e 0x1ad400e81ab0346) (w 0xfc002800b09fe 0xa6c00d4009802a 0x15543ca8a130012 0x7c003800308b6)) (q (w 0xfc0138015086a 0x68c51581a70352 0x1ad400e800b0356 0xe007859f09fe) (w 0xc0c5298ae90661 0x1aac24281d903a6 0x259c14d86311a7e 0x3c2cf80031246)))) (q (q (q (w 0x6ac0d481a70002 0x14013803f0016 0x1ad400a801d086a 0x4358895a8003) (w 0x7c48a86a51336 0x1e12d80288007 0x20f2004c1d30cb1 0xa007c84d0002)) (q (w 0x1aac001401b8d52 0xe34f8002804f 0x2572004c0090211 0x23f2014c99d0002) (w 0x188a01ac295000a 0x68c4b5886f015e 0x1d400288fd0076 0x23c4148035131e))) (q (q (w 0x246201ac6af006a 0x7c695800b8016 0xee31a8678806f 0x78a01fc6350ae1) (w 0x18d403640418c6a 0x11e31a8344808b 0xe2025c63500b5 0x26402c40398c6a)) (q (w 0x4540068030809b 0x2544000896c801b 0x3604c800c8063 0x2f04056803d09f1) (w 0x1a9408186af0536 0x23b400088fe807b 0x289c02184b8809f 0x10e0068ccb013e)))))) (q (q (q (q (q (w 0x1d401a8d690031 0x333c0008a02806b 0x67c0a18051821e 0x11d43c98a2f006a) (w 0x28ac018804f001e 0x3402181190d62 0x1a9401e86af000a 0x9c0d381a90346)) (q (w 0xbe4189802880a7 0xe140f0834d0552 0x5c11a87ab005e 0xd40cf8a9f00a2) (w 0x1e7c3c98743145e 0xc4027800f08ea 0x46400281a7001a 0x1143588a2b0352))) (q (q (w 0xf4357803f00a6 0x6ac35281a3004e 0x56c6378ac2802f 0x972014c00112b2) (w 0x20e40e38311061e 0x122c36784191436 0x52454f84d917c2 0x1dc1aa83f10a0a)) (q (w 0x4c0a7807500f6 0x21c400c893912be 0x230c4be882b132e 0x13c00a80291276) (w 0x29452f81a7001e 0x1e14517879f0dfe 0x284c3cc86e10f26 0x1401885550f2a)))) (q (q (q (w 0x68c3588a2b0d5e 0x5c0d581a90232 0x2642007c03d0d4a 0x1ac400789570002) (w 0x3e01386a50d5e 0x1d840168a6503d9 0x2eb402083c31992 0x43c01f81a90b06)) (q (w 0x289c01380430356 0x5c0078ccb013e 0x14006803d0d4a 0x1a94501400f8d5e) (w 0x340b38a210002 0x2342006c00f02c6 0x241a007c8e30002 0x8a005c01f0016))) (q (q (w 0x116458c4013814a 0x2444489890907ee 0x1b3200bc01f002a 0x76401d83b102e2) (w 0x12d43048bb103b6 0x11c53c84d30d9a 0x1494198813d026e 0x441b6829f0006)) (q (w 0x18240e981d905d6 0x8e0a480e28033 0x7c14a800d121d 0x1af2014c00511ea) (w 0x302c2f5859f179a 0x1e5450987990dc2 0x204c6ba8836805b 0x246442c89051212))))) (q (q (q (q (w 0xdec027402f922e 0x140ed82ac8063 0x8da01ac1d703ba 0xee0ee81db03ae) (w 0xec358800112a5 0x76c0eb8035118a 0xd65f0800183ba 0x232a000c001039d)) (q (w 0xa541bd8901001a 0x14473403b803e 0x15c48b403b8076 0x2400f801116ea) (w 0x6a41b488130da2 0x20dc14d80131452 0xcc0d388e50032 0x1400f8909003e))) (q (q (w 0x1a004c0330356 0xa6c0098a290096 0x14472801b005e 0x6ac0d18015086a) (w 0x7c0d380090016 0x1072003c0330352 0x167c3568911019e 0x1b0448785e90c5a)) (q (w 0x28a4172834f01ce 0xa6c00380010da2 0xbc3ca8a131356 0x14cc2aa87930036) (w 0x204c22d891910b2 0x10d400288e51212 0x2c0d581a3002a 0x6a400f81a70012)))) (q (q (q (w 0xcb454d40018066 0x68c00d802f0002 0x2400581ab0352 0x5421a801f11ca) (w 0x3401981a7000a 0xc400740018066 0x413286b1000f 0x413286a5000a)) (q (w 0x1467b4001800a 0x11640168bca8013 0x68c42c81ab1212 0xcac0008913002a) (w 0x1a8c48c8013000a 0x7c3588911069e 0x2a2c6b7400b8d5a 0x195c35e87fb136e))) (q (q (w 0x24442f5800b122e 0x4489834f0d5a 0x2464002832b11ca 0x1ac400488370d46) (w 0x1a43cc4009803e 0x21642998bef0d5a 0x68c14281191212 0x241c481a90356)) (q (w 0x44898015086a 0x246400980050656 0x26358801f0d46 0x1a3c48883d10055) (w 0xc4c01286a1002e 0x227c47289170a76 0x20dc21a81a90232 0x1e5c4db8793034e))))))))) (q (q (q (w 0x34ac0d18cf117de 0x24240008913002a 0xcac00480370356 0x2e01d801f000a) (w 0xee450d83b50051 0x12401a86d10832 0x122c3678039099e 0x8c1d9819f0912)) (q (w 0xfc403a80210a0a 0xfc2bb846307ee 0x1e1400586a11222 0x18c5f78793145e) (w 0x6ac08c890919e2 0x1dfc42c81a9034e 0xdc695804d0346 0x227c48589030026))) (q (w 0x7c13289130656 0x40028015086a 0x1a000c03b0012 0x4352801d001a) (w 0x9c000c0050012 0xe0008002800f 0x4002801b006d 0x3000e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h31 h55 h59 h61 h80 h95 h96 h107 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864930 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,Z967,Z1875,Z2782⟩,⟨⟨Z310,Z3969,Z310,Z310⟩,(R (R Z1180 u95 95) u119 119),Z2060,Z3017⟩,⟨⟨Z520,Z4051,Z520,Z520⟩,Z1381,Z2281,Z3445⟩,⟨⟨Z688,Z4153,Z688,Z688⟩,(R (R u31 Z1574 31) u32 32),(R u98 (R u82 Z2587 82) 98),Z3706⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3912,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1023,(R u34 Z1922 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z347,Z3986,Z347,Z347⟩,(R u96 Z1225 96),(R u107 Z2103 107),(R u127 (R u125 Z3152 125) 127)⟩,⟨⟨Z569,Z4085,Z569,Z569⟩,(R u96 Z1426 96),Z2332,Z3500⟩,⟨(R u80 Z805 80),(R u98 Z1730 98),Z2652,Z3765⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3933,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1074,(R (R Z1984 u47 47) u55 55),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z379 u16 16),Z4014,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1286,(R u98 Z2160 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z618,Z4106,Z618,Z618⟩,(R u125 Z1482 125),Z2369,Z3570⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z1780 107),Z2690,Z3813⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3951,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1113 82),Z2027,Z2977⟩,⟨⟨(R u65 Z450 65),Z4032,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1328 82),Z2240,Z3335⟩,⟨⟨Z654,Z4134,Z654,Z654⟩,(R u96 Z1529 96),(R (R Z2482 u111 111) u128 128),Z3644⟩,⟨Z917,(R u98 Z1828 98),(R u125 Z2743 125),Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3897,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z981 18),Z1888,Z2794⟩,⟨⟨Z329,Z3974,Z329,Z329⟩,Z1198,Z2064,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z546,Z4056,Z546,Z546⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2300 u47 47) u61 61),Z3460⟩,⟨⟨(R Z694 u16 16),Z4157,(R Z694 u16 16),(R Z694 u16 16)⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2616 u55 55) u59 59),Z3737⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3916,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,(R u98 Z1936 98),Z2904⟩,⟨⟨Z351,Z3998,Z351,Z351⟩,Z1235,(R u34 Z2119 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z585,Z4093,Z585,Z585⟩,(R u96 Z1433 96),Z2339,Z3521⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1736 98),Z2656,Z3787⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3937,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),(R u125 Z2945 125)⟩,⟨⟨Z402,Z4018,Z402,Z402⟩,(R u18 Z1293 18),(R u107 Z2200 107),Z3220⟩,⟨⟨Z625,Z4110,Z625,Z625⟩,(R u125 Z1492 125),Z2378,Z3602⟩,⟨(R u82 (R u65 Z866 65) 82),Z1795,Z2699,Z3828⟩⟩,⟨⟨⟨Z261,Z3956,Z261,Z261⟩,Z1126,Z2031,Z2990⟩,⟨⟨Z460,Z4037,Z460,Z460⟩,Z1337,(R u107 Z2250 107),Z3342⟩,⟨⟨Z659,Z4138,Z659,Z659⟩,(R u96 Z1539 96),Z2512,Z3665⟩,⟨Z938,(R u98 Z1839 98),Z2753,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3901,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,Z1899,Z2801⟩,⟨⟨Z336,Z3978,Z336,Z336⟩,Z1212,Z2083,Z3111⟩,⟨⟨(R u107 Z554 107),Z4060,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1402,(R u125 Z2310 125),Z3467⟩,⟨⟨Z722,Z4161,Z722,Z722⟩,(R u34 (R u1 Z1669 1) 34),Z2630,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3921,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,(R u98 Z1948 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z357,Z4006,Z357,Z357⟩,Z1262,Z2140,(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨(R Z590 u16 16),Z4097,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1444,Z2344,Z3538⟩,⟨(R u96 (R u80 Z819 80) 96),(R u98 (R Z1745 u66 66) 98),Z2670,Z3794⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3941,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),Z2958⟩,⟨⟨(R u1 Z424 1),Z4024,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),(R (R u107 Z2218 107) u111 111),Z3318⟩,⟨⟨Z639,Z4124,Z639,Z639⟩,Z1506,(R (R Z2456 u47 47) u64 64),Z3613⟩,⟨(R u82 Z903 82),(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3832⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3960,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1152 u55 55),Z2043,Z3003⟩,⟨⟨(R Z506 u66 66),Z4042,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u31 Z1347 31),(R u107 Z2257 107),Z3392⟩,⟨⟨Z666,Z4143,Z666,Z666⟩,Z1546,Z2539,Z3677⟩,⟨Z951,Z1855,Z2761,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),Z1905,Z2872⟩,⟨⟨Z343,Z3982,Z343,Z343⟩,(R u96 Z1216 96),(R u107 Z2093 107),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u107 Z558 107),Z4064,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u96 Z1421 96),(R u125 Z2322 125),Z3493⟩,⟨⟨(R u80 Z752 80),Z4165,(R u80 Z752 80),(R u80 Z752 80)⟩,(R u98 (R u65 Z1695 65) 98),(R Z2644 u123 123),Z3761⟩⟩,⟨⟨⟨Z159,Z3927,Z159,Z159⟩,Z1065,(R (R Z1979 u47 47) u55 55),Z2922⟩,⟨⟨(R Z374 u16 16),Z4010,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1273,(R u98 Z2152 98),Z3196⟩,⟨⟨(R u80 Z598 80),Z4101,(R u80 Z598 80),(R u80 Z598 80)⟩,(R u31 Z1461 31),Z2356,Z3546⟩,⟨(R u80 Z825 80),Z1765,Z2679,Z3805⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3945,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),Z2019,Z2968⟩,⟨⟨(R u65 Z443 65),Z4028,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1319 82),Z2223,Z3325⟩,⟨⟨Z650,Z4129,Z650,Z650⟩,Z1520,(R (R Z2461 u16 16) u64 64),Z3637⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),(R u125 Z2731 125),Z3839⟩⟩,⟨⟨⟨Z305,Z3964,Z305,Z305⟩,Z1167,Z2053,Z3012⟩,⟨⟨Z512,Z4046,Z512,Z512⟩,(R Z1365 u59 59),Z2266,Z3427⟩,⟨⟨Z670,Z4148,Z670,Z670⟩,(R u63 (R u31 Z1569 31) 63),(R u34 (R u18 Z2561 18) 34),Z3684⟩,⟨Z962,Z1867,Z2768,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,Z1881,Z2783⟩,⟨⟨Z320,Z3971,Z320,Z320⟩,(R (R Z1181 u95 95) u119 119),Z2061,Z3071⟩,⟨⟨(R Z538 u43 43),Z4052,(R Z538 u43 43),(R Z538 u43 43)⟩,(R Z1388 u95 95),Z2285,Z3446⟩,⟨⟨Z691,Z4154,Z691,Z691⟩,(R u96 (R u80 Z1644 80) 96),Z2594,Z3708⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3913,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1032,(R u34 Z1924 34),Z2897⟩,⟨⟨Z348,Z3992,Z348,Z348⟩,(R u96 Z1226 96),(R u107 Z2106 107),(R u127 (R u125 Z3153 125) 127)⟩,⟨⟨Z573,Z4086,Z573,Z573⟩,(R u96 Z1427 96),Z2333,Z3505⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z1731 98),Z2653,Z3774⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3934,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1075,Z1985,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u80 Z381 80),Z4015,(R u80 Z381 80),(R u80 Z381 80)⟩,Z1287,(R u98 Z2163 98),(R u125 Z3209 125)⟩,⟨⟨Z619,Z4107,Z619,Z619⟩,(R u125 Z1483 125),Z2374,Z3579⟩,⟨(R u82 (R u65 Z859 65) 82),(R u107 Z1789 107),Z2691,Z3823⟩⟩,⟨⟨⟨Z244,Z3952,Z244,Z244⟩,(R u82 Z1114 82),Z2028,Z2978⟩,⟨⟨(R u65 Z452 65),Z4033,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1329 82),Z2241,Z3337⟩,⟨⟨Z656,Z4135,Z656,Z656⟩,(R u96 Z1530 96),Z2488,Z3651⟩,⟨Z925,(R u98 Z1829 98),(R u125 Z2744 125),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3898,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z983 18),Z1892,Z2795⟩,⟨⟨Z332,Z3975,Z332,Z332⟩,Z1201,Z2070,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u107 Z548 107),Z4057,(R u107 Z548 107),(R u107 Z548 107)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z2302 u47 47) u61 61),Z3462⟩,⟨⟨(R Z695 u16 16),Z4158,(R Z695 u16 16),(R Z695 u16 16)⟩,(R u34 (R u1 Z1663 1) 34),(R (R Z2619 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3917,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,(R u98 Z1937 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z353,Z3999,Z353,Z353⟩,Z1242,(R u34 Z2125 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨(R Z586 u16 16),Z4094,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u96 Z1437 96),Z2341,Z3524⟩,⟨(R u96 (R u80 Z813 80) 96),(R u98 Z1737 98),Z2664,Z3789⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3938,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1082 18),(R Z2006 u111 111),Z2948⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,(R u18 Z1297 18),(R u107 Z2205 107),Z3221⟩,⟨⟨Z626,Z4111,Z626,Z626⟩,(R u125 Z1493 125),Z2379,Z3606⟩,⟨(R u18 Z885 18),Z1799,Z2700,Z3829⟩⟩,⟨⟨⟨Z262,Z3957,Z262,Z262⟩,Z1129,Z2039,Z2992⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,Z1341,(R u107 Z2252 107),Z3343⟩,⟨⟨Z660,Z4139,Z660,Z660⟩,(R u96 Z1540 96),Z2513,Z3670⟩,⟨Z948,(R u98 Z1841 98),Z2755,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3902,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),Z1900,Z2802⟩,⟨⟨Z340,Z3979,Z340,Z340⟩,(R u96 Z1213 96),(R Z2086 u43 43),Z3112⟩,⟨⟨Z555,Z4061,Z555,Z555⟩,Z1404,(R u125 Z2312 125),Z3488⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,(R u98 (R u65 Z1689 65) 98),Z2636,Z3758⟩⟩,⟨⟨⟨Z141,Z3922,Z141,Z141⟩,Z1058,Z1955,(R Z2911 u128 128)⟩,⟨⟨Z365,Z4007,Z365,Z365⟩,Z1264,(R u98 Z2145 98),(R u125 Z3175 125)⟩,⟨⟨(R Z591 u16 16),Z4098,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1447,Z2345,Z3539⟩,⟨(R u96 (R u80 Z820 80) 96),Z1746,Z2671,Z3800⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3942,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1094 18),Z2011,(R Z2962 u123 123)⟩,⟨⟨(R u1 Z426 1),Z4025,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3319⟩,⟨⟨Z644,Z4126,Z644,Z644⟩,Z1508,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3620⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),(R (R Z2722 u55 55) u61 61),Z3833⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3961,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1156,Z2045,Z3004⟩,⟨⟨(R Z507 u66 66),Z4043,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u31 Z1352 31),(R u107 Z2259 107),Z3395⟩,⟨⟨Z667,Z4144,Z667,Z667⟩,Z1551,(R u34 (R u18 Z2551 18) 34),Z3680⟩,⟨Z952,Z1860,Z2762,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1009 82),(R u34 Z1911 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z344,Z3983,Z344,Z344⟩,(R u96 Z1217 96),(R u107 Z2094 107),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z559,Z4079,Z559,Z559⟩,Z1423,(R Z2324 u111 111),Z3495⟩,⟨⟨(R u80 Z755 80),Z4166,(R u80 Z755 80),(R u80 Z755 80)⟩,(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123),Z3762⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3928,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1069,(R Z1980 u47 47),Z2932⟩,⟨⟨(R Z375 u16 16),Z4011,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1274,(R u98 Z2154 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R u80 Z604 80),Z4102,(R u80 Z604 80),(R u80 Z604 80)⟩,(R Z1472 u61 61),Z2357,Z3553⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1768 u43 43),Z2680,Z3806⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3947,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),Z2020,Z2969⟩,⟨⟨(R u65 Z446 65),Z4029,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1322 82),Z2235,Z3327⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,(R Z1521 u32 32),(R u80 Z2474 80),Z3639⟩,⟨(R u82 Z912 82),Z1824,(R u125 Z2734 125),Z3840⟩⟩,⟨⟨⟨Z307,Z3965,Z307,Z307⟩,(R Z1176 u95 95),Z2054,Z3013⟩,⟨⟨Z513,Z4047,Z513,Z513⟩,Z1369,Z2269,Z3436⟩,⟨⟨Z671,Z4150,Z671,Z671⟩,(R u63 (R u31 Z1571 31) 63),(R u98 (R u82 Z2577 82) 98),Z3686⟩,⟨Z963,Z1868,Z2769,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3895,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 Z971 18),Z1882,Z2788⟩,⟨⟨Z321,Z3972,Z321,Z321⟩,Z1182,Z2062,Z3085⟩,⟨⟨(R u107 Z542 107),Z4053,(R u107 Z542 107),(R u107 Z542 107)⟩,(R (R Z1389 u95 95) u123 123),(R (R Z2297 u47 47) u61 61),Z3456⟩,⟨⟨(R Z692 u16 16),Z4155,(R Z692 u16 16),(R Z692 u16 16)⟩,(R u96 (R u80 Z1646 80) 96),Z2597,Z3733⟩⟩,⟨⟨⟨Z113,Z3914,Z113,Z113⟩,Z1044,Z1929,Z2898⟩,⟨⟨Z349,Z3993,Z349,Z349⟩,(R u96 Z1228 96),Z2115,(R u127 (R u125 Z3154 125) 127)⟩,⟨⟨Z580,Z4090,Z580,Z580⟩,Z1429,Z2336,Z3510⟩,⟨(R u80 Z807 80),(R u98 Z1732 98),Z2654,Z3784⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3935,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1076,Z1991,(R u125 Z2943 125)⟩,⟨⟨(R u80 Z388 80),Z4016,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1288,Z2166,(R u125 Z3210 125)⟩,⟨⟨Z622,Z4108,Z622,Z622⟩,Z1490,Z2375,Z3596⟩,⟨(R u82 (R u65 Z862 65) 82),(R u107 Z1790 107),Z2696,Z3826⟩⟩,⟨⟨⟨Z247,Z3954,Z247,Z247⟩,(R u82 Z1115 82),Z2029,Z2984⟩,⟨⟨Z455,Z4034,Z455,Z455⟩,(R u82 Z1332 82),Z2242,Z3339⟩,⟨⟨Z657,Z4136,Z657,Z657⟩,Z1532,Z2499,Z3654⟩,⟨Z926,(R u98 Z1836 98),(R u125 Z2746 125),Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3899,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z985 18),Z1893,Z2799⟩,⟨⟨Z333,Z3976,Z333,Z333⟩,(R Z1203 u32 32),Z2071,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z550,Z4058,Z550,Z550⟩,Z1394,(R u125 Z2308 125),Z3463⟩,⟨⟨(R Z697 u16 16),Z4159,(R Z697 u16 16),(R Z697 u16 16)⟩,(R u34 (R u1 Z1666 1) 34),(R (R Z2620 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3918,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,(R u98 Z1942 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z354,Z4000,Z354,Z354⟩,Z1256,(R u34 Z2126 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨(R Z587 u16 16),Z4095,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u96 Z1438 96),Z2342,Z3525⟩,⟨(R u96 (R u80 Z815 80) 96),(R u98 Z1739 98),Z2665,Z3791⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3939,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R (R Z2008 u111 111) u119 119),(R u125 Z2956 125)⟩,⟨⟨(R u1 Z417 1),Z4021,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),(R u107 Z2211 107),(R Z3229 u128 128)⟩,⟨⟨Z627,Z4112,Z627,Z627⟩,(R Z1494 u95 95),Z2380,Z3609⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2706,Z3830⟩⟩,⟨⟨⟨Z263,Z3958,Z263,Z263⟩,Z1132,Z2040,Z2994⟩,⟨⟨Z472,Z4040,Z472,Z472⟩,(R u31 Z1342 31),(R u107 Z2254 107),Z3361⟩,⟨⟨Z664,Z4140,Z664,Z664⟩,(R u96 Z1541 96),Z2537,Z3672⟩,⟨Z949,Z1852,Z2756,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3904,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z998 82),Z1901,Z2804⟩,⟨⟨Z341,Z3980,Z341,Z341⟩,Z1214,(R Z2088 u43 43),Z3117⟩,⟨⟨(R u107 Z556 107),Z4062,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1410,Z2320,Z3489⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4163,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2641 u119 119) u123 123),Z3759⟩⟩,⟨⟨⟨Z146,Z3923,Z146,Z146⟩,Z1063,Z1958,Z2912⟩,⟨⟨Z366,Z4008,Z366,Z366⟩,Z1265,(R u98 Z2148 98),Z3177⟩,⟨⟨(R u80 Z596 80),Z4099,(R u80 Z596 80),(R u80 Z596 80)⟩,(R u31 Z1448 31),Z2348,Z3542⟩,⟨(R u96 (R u80 Z822 80) 96),Z1752,Z2673,Z3801⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3943,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1095 18),Z2015,Z2965⟩,⟨⟨(R u65 Z434 65),Z4026,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1311,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3321⟩,⟨⟨Z645,Z4127,Z645,Z645⟩,Z1510,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3632⟩,⟨(R u82 Z907 82),(R u34 Z1811 34),(R (R Z2724 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨Z300,Z3962,Z300,Z300⟩,Z1158,Z2047,Z3007⟩,⟨⟨(R Z510 u66 66),Z4044,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u31 Z1353 31),Z2261,Z3397⟩,⟨⟨Z668,Z4145,Z668,Z668⟩,(R u63 (R u31 Z1566 31) 63),(R u34 (R u18 Z2557 18) 34),Z3682⟩,⟨Z960,Z1862,Z2763,Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3909,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1011 82),(R u34 Z1916 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z345,Z3984,Z345,Z345⟩,(R u96 Z1222 96),Z2100,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z565,Z4080,Z565,Z565⟩,Z1424,Z2329,Z3496⟩,⟨⟨Z761,Z4167,Z761,Z761⟩,(R u34 Z1720 34),(R (R Z2646 u119 119) u123 123),Z3763⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3930,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1070,(R (R Z1982 u47 47) u55 55),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R Z377 u16 16),Z4012,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1277,(R u98 Z2157 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨(R u80 Z610 80),Z4104,(R u80 Z610 80),(R u80 Z610 80)⟩,Z1478,Z2367,Z3559⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1770 u43 43),Z2681,Z3808⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3948,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1108 82),Z2021,Z2971⟩,⟨⟨(R u65 Z447 65),Z4030,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1323 82),Z2236,Z3328⟩,⟨⟨Z652,Z4131,Z652,Z652⟩,(R u96 Z1527 96),(R u80 Z2476 80),Z3641⟩,⟨(R u82 Z914 82),(R u98 Z1826 98),(R u125 Z2735 125),Z3848⟩⟩,⟨⟨⟨Z308,Z3967,Z308,Z308⟩,(R (R Z1177 u95 95) u119 119),Z2057,Z3015⟩,⟨⟨Z515,Z4048,Z515,Z515⟩,Z1370,Z2275,Z3437⟩,⟨⟨Z676,Z4151,Z676,Z676⟩,(R u63 (R u31 Z1572 31) 63),(R u98 (R u82 Z2583 82) 98),Z3697⟩,⟨Z964,Z1872,Z2776,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3896,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z972 18),Z1887,Z2793⟩,⟨⟨Z326,Z3973,Z326,Z326⟩,Z1192,Z2063,Z3086⟩,⟨⟨(R u107 Z545 107),Z4055,(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2299 u47 47) u61 61),Z3458⟩,⟨⟨(R Z693 u16 16),Z4156,(R Z693 u16 16),(R Z693 u16 16)⟩,(R u96 (R u80 Z1649 80) 96),(R (R Z2615 u55 55) u59 59),Z3735⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3915,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1045,(R u98 Z1932 98),Z2901⟩,⟨⟨Z350,Z3994,Z350,Z350⟩,Z1231,Z2117,(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z581,Z4092,Z581,Z581⟩,(R u96 Z1432 96),Z2338,Z3517⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1735 98),Z2655,Z3786⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3936,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1077 18),Z1997,(R u125 Z2944 125)⟩,⟨⟨(R u80 Z399 80),Z4017,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u18 Z1290 18),(R u107 Z2198 107),(R u125 Z3212 125)⟩,⟨⟨Z624,Z4109,Z624,Z624⟩,(R u125 Z1491 125),Z2377,Z3601⟩,⟨(R u82 (R u65 Z864 65) 82),(R u107 Z1792 107),Z2697,Z3827⟩⟩,⟨⟨⟨Z249,Z3955,Z249,Z249⟩,(R u82 Z1120 82),Z2030,Z2989⟩,⟨⟨Z459,Z4036,Z459,Z459⟩,(R u82 Z1334 82),Z2243,Z3341⟩,⟨⟨Z658,Z4137,Z658,Z658⟩,(R u96 Z1538 96),Z2511,Z3661⟩,⟨Z937,(R u98 Z1837 98),(R Z2749 u119 119),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3900,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z986 18),Z1894,Z2800⟩,⟨⟨Z334,Z3977,Z334,Z334⟩,(R u96 Z1210 96),Z2074,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u107 Z551 107),Z4059,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1397,Z2309,Z3464⟩,⟨⟨(R u80 Z700 80),Z4160,(R u80 Z700 80),(R u80 Z700 80)⟩,(R u34 (R u1 Z1668 1) 34),Z2624,Z3741⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3919,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,(R u98 Z1943 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z356,Z4004,Z356,Z356⟩,Z1259,(R u34 Z2131 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨(R Z588 u16 16),Z4096,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u96 Z1439 96),Z2343,Z3534⟩,⟨(R u96 (R u80 Z817 80) 96),(R u98 Z1742 98),Z2666,Z3792⟩⟩,⟨⟨⟨Z218,Z3940,Z218,Z218⟩,(R u18 Z1087 18),(R (R Z2009 u111 111) u119 119),(R u125 Z2957 125)⟩,⟨⟨(R u1 Z421 1),Z4022,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1302 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3317⟩,⟨⟨Z628,Z4113,Z628,Z628⟩,Z1500,Z2435,Z3610⟩,⟨(R u82 Z902 82),(R u34 Z1801 34),Z2710,Z3831⟩⟩,⟨⟨⟨Z283,Z3959,Z283,Z283⟩,(R u31 Z1140 31),Z2042,Z2995⟩,⟨⟨Z504,Z4041,Z504,Z504⟩,(R u31 Z1346 31),(R u107 Z2255 107),Z3384⟩,⟨⟨Z665,Z4142,Z665,Z665⟩,(R u96 Z1542 96),Z2538,Z3675⟩,⟨Z950,Z1854,Z2757,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3905,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1000 82),Z1903,Z2859⟩,⟨⟨Z342,Z3981,Z342,Z342⟩,Z1215,(R u107 Z2091 107),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u107 Z557 107),Z4063,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1414,(R u125 Z2321 125),Z3491⟩,⟨⟨(R u80 Z751 80),Z4164,(R u80 Z751 80),(R u80 Z751 80)⟩,(R u98 (R u65 Z1694 65) 98),(R (R Z2642 u119 119) u123 123),Z3760⟩⟩,⟨⟨⟨Z158,Z3924,Z158,Z158⟩,Z1064,Z1959,Z2920⟩,⟨⟨Z369,Z4009,Z369,Z369⟩,Z1267,(R u98 Z2151 98),Z3195⟩,⟨⟨(R u80 Z597 80),Z4100,(R u80 Z597 80),(R u80 Z597 80)⟩,(R u31 Z1458 31),Z2349,Z3543⟩,⟨(R u96 (R u80 Z823 80) 96),Z1753,Z2678,Z3803⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3944,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1100,Z2018,Z2966⟩,⟨⟨(R u65 Z440 65),Z4027,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1316 82),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3323⟩,⟨⟨Z646,Z4128,Z646,Z646⟩,Z1519,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3633⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),(R (R Z2726 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨Z304,Z3963,Z304,Z304⟩,Z1161,Z2051,Z3010⟩,⟨⟨(R Z511 u66 66),Z4045,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u31 Z1358 31),Z2265,Z3399⟩,⟨⟨Z669,Z4146,Z669,Z669⟩,(R u63 (R u31 Z1568 31) 63),(R u34 (R u18 Z2560 18) 34),Z3683⟩,⟨Z961,Z1866,Z2767,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3911,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1021,(R u34 Z1918 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z346,Z3985,Z346,Z346⟩,(R u96 Z1223 96),(R u107 Z2102 107),(R u127 (R u125 Z3151 125) 127)⟩,⟨⟨Z567,Z4084,Z567,Z567⟩,(R u96 Z1425 96),Z2330,Z3498⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2647,Z3764⟩⟩,⟨⟨⟨Z194,Z3931,Z194,Z194⟩,Z1072,(R (R Z1983 u47 47) u55 55),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z378 u16 16),Z4013,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1285,(R u98 Z2158 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z615,Z4105,Z615,Z615⟩,(R u125 Z1480 125),Z2368,Z3569⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z1777 107),Z2682,Z3810⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3949,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1109 82),Z2025,Z2972⟩,⟨⟨(R u65 Z449 65),Z4031,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1325 82),Z2239,Z3333⟩,⟨⟨Z653,Z4132,Z653,Z653⟩,(R u96 Z1528 96),(R u80 Z2479 80),Z3642⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),Z2736,Z3849⟩⟩,⟨⟨⟨Z309,Z3968,Z309,Z309⟩,(R (R Z1179 u95 95) u119 119),Z2059,Z3016⟩,⟨⟨Z517,Z4049,Z517,Z517⟩,Z1375,Z2276,Z3439⟩,⟨⟨Z677,Z4152,Z677,Z677⟩,(R u63 (R u31 Z1573 31) 63),(R u98 (R u82 Z2586 82) 98),Z3703⟩,⟨Z966,Z1874,Z2781,Z3878⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
