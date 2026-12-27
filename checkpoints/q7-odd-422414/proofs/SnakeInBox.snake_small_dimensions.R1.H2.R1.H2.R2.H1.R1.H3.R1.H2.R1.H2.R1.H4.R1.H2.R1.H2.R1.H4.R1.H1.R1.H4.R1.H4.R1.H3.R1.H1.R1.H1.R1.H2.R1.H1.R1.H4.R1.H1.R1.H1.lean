import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2570766 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 66524279136309) (lf 4722803383716721328160) (lf 15369453626)) (node (lf 10134659219) (lf 9298023808194401697964) (lf 68727597867123) (lf 10134659219)) (node (lf 103914386186389) (lf 15906513101) (lf 778303) (lf 103914386186389)) (node (lf 12550758539) (lf 66526963769417) (lf 133051108442136) (lf 12550758539))) (node (node (lf 13356032135) (lf 136902151184565) (lf 2007269) (lf 639043)) (node (lf 47832447000599) (lf 106115490054320) (lf 8121147447) (lf 47832447000599)) (node (lf 18143888220177) (lf 123709085524113) (lf 3309861) (lf 18143888220177)) (node (lf 1450033) (lf 123709622395033) (lf 136349911810076) (lf 1450033))) (node (node (lf 10403045515) (lf 103916399648939) (lf 15906660555) (lf 123159664394326)) (node (lf 118209782145159) (lf 1630279) (lf 136904835801273) (lf 118209782145159)) (node (lf 10773348927599370633250) (lf 1744981) (lf 3285391) (lf 10773348927599370633250)) (node (lf 133602945179827) (lf 120960373571738) (lf 16644333688) (lf 133602945179827))) (node (node (lf 9731956871) (lf 106115557187757) (lf 576522881959002192) (lf 1876080)) (node (lf 12550643867) (lf 14564270217) (lf 139104127525053) (lf 12550643867)) (node (lf 1384489) (lf 4353854988144777773078) (lf 133050571571216) (lf 1384489)) (node (lf 16443187381) (lf 16980353181) (lf 102266795671606) (lf 16443187381)))) (node (node (node (lf 1204363) (lf 66524279136281) (lf 15101296856) (lf 136351925076026)) (node (lf 10403111059) (lf 4362592311) (lf 139104664576213) (lf 10403111059)) (node (lf 846763051944411276) (lf 423382350740144198) (lf 8658067553) (lf 846763051944411276)) (node (lf 12684992683) (lf 136903762043093) (lf 10469359644) (lf 12684992683))) (node (node (lf 110511187370119) (lf 136902151184537) (lf 531481937547149350) (lf 917571)) (node (lf 10268893319) (lf 581699) (lf 7986798679) (lf 10268893319)) (node (lf 53328528777233) (lf 1728595) (lf 3260741) (lf 53328528777233)) (node (lf 35737416622097) (lf 9150593986187843240088) (lf 12215148598) (lf 35737416622097))) (node (node (lf 13624369291) (lf 103366643826858) (lf 1859755) (lf 14362214486)) (node (lf 119307280507029) (lf 13423403142) (lf 136904768684216) (lf 119307280507029)) (node (lf 1417385) (lf 14564368595) (lf 85771570872336) (lf 1417385)) (node (lf 133602945163411) (lf 53332555767837) (lf 12885426222) (lf 133602945163411))) (node (node (lf 97316511015049) (lf 139100906021045) (lf 1990771) (lf 16913309820)) (node (lf 102814874558603) (lf 1486229663507824650) (lf 139104060407996) (lf 102814874558603)) (node (lf 15637749927) (lf 119311441748119) (lf 10939990040) (lf 15637749927)) (node (lf 4353710855362368127014) (lf 123709890863261) (lf 117659958689846) (lf 4353710855362368127014)))) (node (node (node (lf 9597689991) (lf 136901614297269) (lf 13060808269526108487714) (lf 117660629778496)) (node (lf 14161240211) (lf 4228309039) (lf 9298276040563618513108) (lf 14161240211)) (node (lf 990895282651824268) (lf 1712209) (lf 8658034753) (lf 990895282651824268)) (node (lf 11879686285) (lf 123709622509721) (lf 10469531676) (lf 11879686285))) (node (node (lf 110512261177481) (lf 9150418326558640242840) (lf 66528037642313) (lf 14362001486)) (node (lf 118207768879239) (lf 11953940565911115726914) (lf 66528440295513) (lf 118207768879239)) (node (lf 53330676293657) (lf 118211795902611) (lf 3244363) (lf 53330676293657)) (node (lf 106114751766673) (lf 14832787659) (lf 14362001443) (lf 106114751766673))) (node (node (lf 918828891648401546) (lf 102816283967642) (lf 1941613) (lf 15369764960)) (node (lf 972861642219094152) (lf 14027399367) (lf 8255332411) (lf 972861642219094152)) (node (lf 1876141) (lf 14832836821) (lf 102264245534736) (lf 1876141)) (node (lf 8929061900174174208146) (lf 15101305045) (lf 15033172014) (lf 8929061900174174208146))) (node (node (lf 792713258540826760) (lf 106115557138589) (lf 134706483585203) (lf 16912449638)) (node (lf 1269907) (lf 6241755211) (lf 1056887) (lf 1269907)) (node (lf 12416524425) (lf 118761685827734) (lf 105563317338136) (lf 12416524425)) (node (lf 101717107957911) (lf 9298167940976408625308) (lf 12214730806) (lf 101717107957911)))) (node (node (node (lf 11208351879) (lf 101717107875993) (lf 893029) (lf 12885819456)) (node (lf 99516339658901) (lf 4722659250934311682080) (lf 9298276040562678857908) (lf 99516339658901)) (node (lf 1261718) (lf 53331750412305) (lf 3162371) (lf 1261718)) (node (lf 279249568330498086) (lf 136904298930389) (lf 15369207836) (lf 279249568330498086))) (node (node (lf 5033287691) (lf 67624059232299) (lf 1117020815994978472) (lf 917582)) (node (lf 118209782145171) (lf 1745101) (lf 4722911483303528431672) (lf 118209782145171)) (node (lf 1368227) (lf 14430134419) (lf 3318163) (lf 1368227)) (node (lf 32439284441139) (lf 14765670602) (lf 1335398) (lf 32439284441139))) (node (node (lf 43433863553039) (lf 68723570860061) (lf 16980484301) (lf 136354475212896)) (node (lf 972878684850651272) (lf 14564335817) (lf 4722929499901061201980) (lf 972878684850651272)) (node (lf 56628540203047) (lf 14832803989) (lf 123154966773776) (lf 56628540203047)) (node (lf 12148170901) (lf 16980353237) (lf 917550) (lf 12148170901))) (node (node (lf 936845489248256136) (lf 139101174472861) (lf 134156727763122) (lf 136355683172466)) (node (lf 12550627475) (lf 14832738507) (lf 1007711) (lf 12550627475)) (node (lf 32438747504683) (lf 53332287348809) (lf 123155503644696) (lf 32438747504683)) (node (lf 101167352135830) (lf 1843297) (lf 105565599039546) (lf 101167352135830))))) (node (node (node (node (lf 1138823) (lf 35737953558553) (lf 4722803383716452892704) (lf 12483084346)) (node (lf 10403094675) (lf 9298010295745849426076) (lf 139104933028083) (lf 10403094675)) (node (lf 121506572230805) (lf 14027432077) (lf 576527830432333886) (lf 121506572230805)) (node (lf 837764100167843978) (lf 66526963769369) (lf 136349643374616) (lf 837764100167843978))) (node (node (lf 7305658333200028598407) (lf 136901614280857) (lf 65427989127207) (lf 14362001475)) (node (lf 10268893331) (lf 12953551032) (lf 7986896999) (lf 10268893331)) (node (lf 35736342732825) (lf 114912656949392) (lf 3326245) (lf 35736342732825)) (node (lf 35737416622125) (lf 136904298930329) (lf 138548935098396) (lf 35737416622125))) (node (node (lf 11476787339) (lf 103916399648923) (lf 15906660523) (lf 14362124374)) (node (lf 7896026202252887867526) (lf 47834058006599) (lf 136905574121688) (lf 7896026202252887867526)) (node (lf 1384611) (lf 5973385299) (lf 3252619) (lf 1384611)) (node (lf 133603213615283) (lf 14094516378) (lf 16912769148) (lf 133603213615283))) (node (node (lf 79174434898054) (lf 106115557187741) (lf 576522881959002160) (lf 16242221170)) (node (lf 1286299) (lf 15638012041) (lf 139104597410012) (lf 1286299)) (node (lf 11879653543) (lf 4353854988144777674774) (lf 136349106503696) (lf 11879653543)) (node (lf 12685058197) (lf 139103322218709) (lf 105565330604086) (lf 12685058197)))) (node (node (node (lf 1335435) (lf 66524816023605) (lf 15101296848) (lf 138550948364346)) (node (lf 12013723795) (lf 4362592303) (lf 139104664576181) (lf 12013723795)) (node (lf 990878240020267148) (lf 423382350740144142) (lf 8658067521) (lf 990878240020267148)) (node (lf 11611234445) (lf 119311441764505) (lf 100066027552796) (lf 11611234445))) (node (node (lf 110512261111943) (lf 136901614182553) (lf 531481387455791142) (lf 16241279043)) (node (lf 12282175639) (lf 614467) (lf 7986798647) (lf 12282175639)) (node (lf 53330676293661) (lf 12470512450370236071954) (lf 3293509) (lf 53330676293661)) (node (lf 62126769446959) (lf 9150562459341049888920) (lf 12483584058) (lf 62126769446959))) (node (node (lf 13624500363) (lf 103366643826842) (lf 1663147) (lf 133055269191766)) (node (lf 119309428007063) (lf 14362927238) (lf 1121530463204868280) (lf 119309428007063)) (node (lf 1482921) (lf 14832804051) (lf 10939924496) (lf 1482921)) (node (lf 133603213598867) (lf 68725987057741) (lf 548910) (lf 133603213598867))) (node (node (lf 114908697059465) (lf 103916399599773) (lf 4501537042520552914994) (lf 917606)) (node (lf 10537361547) (lf 1679563) (lf 1139544861982818492) (lf 10537361547)) (node (lf 12416589993) (lf 118761685926086) (lf 10200924184) (lf 12416589993)) (node (lf 4353710855362368126998) (lf 139103322218653) (lf 123157516910646) (lf 4353710855362368126998)))) (node (node (node (lf 10134560903) (lf 106115288719529) (lf 133056209641634) (lf 123158187999296)) (node (lf 14161436819) (lf 1581121) (lf 9298276040563618513076) (lf 14161436819)) (node (lf 10403111055) (lf 62127843434573) (lf 8657969249) (lf 10403111055)) (node (lf 15906250925) (lf 136903762043081) (lf 10469621788) (lf 15906250925))) (node (node (lf 110512261243017) (lf 9150449853405299277976) (lf 66528037642281) (lf 15033172046)) (node (lf 118209782161559) (lf 1679561) (lf 66527500640313) (lf 118209782161559)) (node (lf 53330676293649) (lf 16309199059) (lf 3277139) (lf 53330676293649)) (node (lf 106114751733905) (lf 14832787611) (lf 14362632278) (lf 106114751733905))) (node (node (lf 918828892453707914) (lf 1548349) (lf 68727060930637) (lf 15033221216)) (node (lf 972878684850667668) (lf 14564270279) (lf 2072701) (lf 972878684850667668)) (node (lf 1876149) (lf 16443449557) (lf 105562780467216) (lf 1876149)) (node (lf 1482805) (lf 15101305037) (lf 827438) (lf 1482805))) (node (node (lf 936828446616682632) (lf 139101174472885) (lf 133605898215603) (lf 16241279088)) (node (lf 12550627467) (lf 6241787981) (lf 1056863) (lf 12550627467)) (node (lf 15637881001) (lf 118211594469526) (lf 10201096216) (lf 15637881001)) (node (lf 100617327796375) (lf 6510338135) (lf 133053121708086) (lf 100617327796375)))) (node (node (node (lf 13355835527) (lf 136901614297257) (lf 1876195) (lf 133053792796736)) (node (lf 954862087250813074) (lf 4722659250934043246624) (lf 8121147507) (lf 954862087250813074)) (node (lf 1261710) (lf 62127843434513) (lf 3187075) (lf 1261710)) (node (lf 279249568330498062) (lf 123709622493337) (lf 10469818396) (lf 279249568330498062))) (node (node (lf 9597722763) (lf 67623924949035) (lf 1941731) (lf 16241279054)) (node (lf 12282159239) (lf 1876173) (lf 4722911483302723125304) (lf 12282159239)) (node (lf 1400995) (lf 133605092909203) (lf 3309923) (lf 1400995)) (node (lf 32439284424723) (lf 120960373571738) (lf 917539) (lf 32439284424723))) (node (node (lf 43433863536651) (lf 35738221977629) (lf 16980484269) (lf 138553498501216)) (node (lf 1269787) (lf 15638077641) (lf 139104664527069) (lf 1269787)) (node (lf 100616656707719) (lf 1761367) (lf 15369109520) (lf 100616656707719)) (node (lf 16443154611) (lf 14832803997) (lf 16241279022) (lf 16443154611))) (node (node (lf 936845489248239752) (lf 139100905971869) (lf 1099011914909499570) (lf 138554706460786)) (node (lf 12550627467) (lf 15906480331) (lf 1007679) (lf 12550627467)) (node (lf 32438747488267) (lf 66526963769431) (lf 15369175064) (lf 32438747488267)) (node (lf 101167352037526) (lf 53332555800657) (lf 12482887738) (lf 101167352037526))))) (node (node (node (node (lf 1204359) (lf 66524816023607) (lf 123709890961617) (lf 12483166266)) (node (lf 12013707411) (lf 9298023808193998979228) (lf 136905641320661) (lf 12013707411)) (node (lf 103914386186381) (lf 15906611405) (lf 8658067577) (lf 103914386186381)) (node (lf 7315365933) (lf 103972048137830297449857048) (lf 138548666662936) (lf 7315365933))) (node (node (lf 84122371432583) (lf 106115288604825) (lf 531481937547378758) (lf 15033172035)) (node (lf 100615582834835) (lf 12953551024) (lf 7986896983) (lf 100615582834835)) (node (lf 53328528777241) (lf 123159329734800) (lf 3178821) (lf 53328528777241)) (node (lf 62125695688749) (lf 136903761928345) (lf 1335342) (lf 62125695688749))) (node (node (lf 13624270987) (lf 103916399583387) (lf 15906463915) (lf 15369683030)) (node (lf 1253401) (lf 56630687948871) (lf 136905574121656) (lf 1253401)) (node (lf 1417379) (lf 6241820755) (lf 3187075) (lf 1417379)) (node (lf 102816619585683) (lf 1810525) (lf 12214255662) (lf 102816619585683))) (node (node (lf 97316511015053) (lf 139101174472891) (lf 576522881958805552) (lf 16643981413)) (node (lf 102814874558611) (lf 8560262142083443769480) (lf 139104597409980) (lf 102814874558611)) (node (lf 12416524455) (lf 4353854987594686316566) (lf 138548129792016) (lf 12416524455)) (node (lf 16443220149) (lf 123709890928797) (lf 12214362166) (lf 16443220149)))) (node (node (node (lf 1335443) (lf 66524816023577) (lf 15101264080) (lf 12885450816)) (node (lf 14161207443) (lf 4228341815) (lf 139104933028053) (lf 14161207443)) (node (lf 990895282651873428) (lf 423382350740111374) (lf 8658034801) (lf 990895282651873428)) (node (lf 15906218155) (lf 123709622509769) (lf 102265050841116) (lf 15906218155))) (node (node (lf 92919001391241) (lf 7084382990303170461848) (lf 1908841) (lf 16643981379)) (node (lf 14429659287) (lf 680003) (lf 7986667575) (lf 14429659287)) (node (lf 35736342700049) (lf 14430150867) (lf 3342661) (lf 35736342700049)) (node (lf 62125695688721) (lf 9150593986187843141784) (lf 12886237248) (lf 62125695688721))) (node (node (lf 86321394720907) (lf 103366643761306) (lf 15235375275) (lf 136353804124246)) (node (lf 119309428007061) (lf 1646665) (lf 8389615731) (lf 119309428007061)) (node (lf 1876137) (lf 16443416787) (lf 9664053264) (lf 1876137)) (node (lf 6863008549520194945170) (lf 53332555702301) (lf 639022) (lf 6863008549520194945170))) (node (node (lf 114910844559503) (lf 139100906021037) (lf 134706483716307) (lf 16241279078)) (node (lf 12550643867) (lf 13758980235) (lf 1139544861982818492) (lf 12550643867)) (node (lf 11879653513) (lf 972895731106496662) (lf 100065759117336) (lf 11879653513)) (node (lf 4353710855362368028694) (lf 139103053717661) (lf 15369420854) (lf 4353710855362368028694)))) (node (node (node (lf 11208302727) (lf 106115288719513) (lf 827491) (lf 15369502784)) (node (lf 86321931657363) (lf 4722659250934311747632) (lf 9150688575524852891828) (lf 86321931657363)) (node (lf 10335993998) (lf 53331750412361) (lf 8657969217) (lf 10335993998)) (node (lf 12684992653) (lf 119311441666201) (lf 117658213859356) (lf 12684992653))) (node (node (lf 900812294115631238) (lf 1531963) (lf 136904835670185) (lf 1876046)) (node (lf 12282159251) (lf 1745097) (lf 4722911483303528562776) (lf 12282159251)) (node (lf 417827) (lf 14295916691) (lf 3293523) (lf 417827)) (node (lf 97318323159184) (lf 14832722075) (lf 15033720928) (lf 97318323159184))) (node (node (lf 1171471) (lf 35738222026781) (lf 68727060930605) (lf 15033303136)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 68727732084829) (lf 7969822186296669536392)) (node (lf 1026919682631073954) (lf 14564368533) (lf 9664315408) (lf 1026919682631073954)) (node (lf 12416622771) (lf 16980386013) (lf 1876014) (lf 12416622771))) (node (node (lf 7674638247921714299016) (lf 106115557073053) (lf 134156727894226) (lf 16643981424)) (node (lf 1269899) (lf 7315628109) (lf 1056831) (lf 1269899)) (node (lf 15637749897) (lf 1777753) (lf 10201186328) (lf 15637749897)) (node (lf 828762948696850582) (lf 6510338127) (lf 136351656640566) (lf 828762948696850582)))) (node (node (node (lf 11208417415) (lf 136901614297241) (lf 1908965) (lf 136352327729216)) (node (lf 954862087519248530) (lf 106115557171377) (lf 8121147495) (lf 954862087519248530)) (node (lf 1228942) (lf 62128917192721) (lf 3350935) (lf 1228942)) (node (lf 279249568330465294) (lf 136903762026649) (lf 10469900316) (lf 279249568330465294))) (node (node (lf 10403029131) (lf 4501284810151336230938) (lf 1941707) (lf 16643981390)) (node (lf 14429642887) (lf 1876181) (lf 136905641238713) (lf 14429642887)) (node (lf 1466531) (lf 16309182611) (lf 3342691) (lf 1466531)) (node (lf 63225878470707) (lf 14765670554) (lf 1335408) (lf 63225878470707))) (node (node (lf 43433863536647) (lf 68723839311901) (lf 15906480301) (lf 1876070)) (node (lf 10537361555) (lf 14027399305) (lf 139104664527037) (lf 10537361555)) (node (lf 100066833784994) (lf 52232641470487) (lf 9664512016) (lf 100066833784994)) (node (lf 12685090997) (lf 16980353229) (lf 16643981358) (lf 12685090997))) (node (node (lf 1204243) (lf 139100905906333) (lf 133605831098546) (lf 138555109113976)) (node (lf 1286173) (lf 13758980237) (lf 974943) (lf 1286173)) (node (lf 12550774955) (lf 53332287348761) (lf 10201382936) (lf 12550774955)) (node (lf 100617260679318) (lf 4722803383716721393744) (lf 117660227125306) (lf 100617260679318))))) (node (node (node (node (lf 1335431) (lf 66524279136297) (lf 123709823844560) (lf 133053390143546)) (node (lf 14161191059) (lf 4362592315) (lf 136905641320629) (lf 14161191059)) (node (lf 121508719730837) (lf 14832738445) (lf 8658067569) (lf 121508719730837)) (node (lf 11879686315) (lf 123709622509781) (lf 10940022812) (lf 11879686315))) (node (node (lf 92919001325703) (lf 136902151184553) (lf 531481937547378726) (lf 835651)) (node (lf 118207768879251) (lf 12953518256) (lf 7986896951) (lf 118207768879251)) (node (lf 35736342732817) (lf 123159329702032) (lf 3227973) (lf 35736342732817)) (node (lf 35737416622121) (lf 8265118743802991411352) (lf 12214255651) (lf 35737416622121))) (node (node (lf 11476885643) (lf 102816351084699) (lf 1859787) (lf 14362132566)) (node (lf 101715094462613) (lf 118210990497927) (lf 136905573990584) (lf 101715094462613)) (node (lf 1482915) (lf 6241853525) (lf 83572547584016) (lf 1482915)) (node (lf 133603213631667) (lf 68725987057749) (lf 12482723886) (lf 133603213631667))) (node (node (lf 114908697059469) (lf 103916399665309) (lf 576522881690370096) (lf 16644874360)) (node (lf 10537361555) (lf 1663051) (lf 139104597278908) (lf 10537361555)) (node (lf 11342766217) (lf 119311441748167) (lf 85772107743256) (lf 11342766217)) (node (lf 1499191) (lf 139103322218701) (lf 12214452278) (lf 1499191)))) (node (node (node (lf 89070240874630) (lf 106115288719541) (lf 1859683) (lf 12885540928)) (node (lf 12013756563) (lf 4228341807) (lf 139104933028021) (lf 12013756563)) (node (lf 990895282651873420) (lf 423381800648753166) (lf 8658034785) (lf 990895282651873420)) (node (lf 12685025453) (lf 136904298930391) (lf 105563585773596) (lf 12685025453))) (node (node (lf 110511187435657) (lf 9150449853405433594024) (lf 66528037642343) (lf 16912449603)) (node (lf 100615582834823) (lf 811075) (lf 2039929) (lf 100615582834823)) (node (lf 53328528744465) (lf 133605092925651) (lf 3162443) (lf 53328528744465)) (node (lf 62126769446929) (lf 9150593986187708924056) (lf 1335374) (lf 62126769446929))) (node (node (lf 95118293082253) (lf 846779546229620890) (lf 129757540335786) (lf 138552827412566)) (node (lf 828746454143238280) (lf 7047159881) (lf 8389615675) (lf 828746454143238280)) (node (lf 1482925) (lf 14295916693) (lf 100065222246416) (lf 1482925)) (node (lf 8929043885775664726162) (lf 68725987057693) (lf 14362001454) (lf 8929043885775664726162))) (node (node (lf 114910844559497) (lf 139100906021021) (lf 134706483716275) (lf 16643981414)) (node (lf 12550627475) (lf 1663115) (lf 1056891) (lf 12550627475)) (node (lf 15637815465) (lf 118761685926038) (lf 102264782405656) (lf 15637815465)) (node (lf 4353710854812276670486) (lf 139103053652125) (lf 12214648886) (lf 4353710854812276670486)))) (node (node (node (lf 10134610055) (lf 136902151184567) (lf 860261) (lf 12885737536)) (node (lf 99516339626131) (lf 4722659250934311747616) (lf 9298262528114529304756) (lf 99516339626131)) (node (lf 10335993998) (lf 62128917192783) (lf 8657838145) (lf 10335993998)) (node (lf 15906349229) (lf 136903762043033) (lf 123155772080156) (lf 15906349229))) (node (node (lf 900812294652502150) (lf 33539064487979) (lf 128108407095464) (lf 835662)) (node (lf 14429642899) (lf 1876169) (lf 4722911483303528562744) (lf 14429642899)) (node (lf 811043) (lf 16309215443) (lf 3293529) (lf 811043)) (node (lf 1466419) (lf 14161633435) (lf 1876131) (lf 1466419))) (node (node (lf 25839664226311) (lf 68723839311931) (lf 13429788191944442740780) (lf 133055940280416)) (node (lf 972878684850667656) (lf 13490512009) (lf 68727732019293) (lf 972878684850667656)) (node (lf 1368103) (lf 16443482325) (lf 117657408552976) (lf 1368103)) (node (lf 12685058227) (lf 15101304989) (lf 835630) (lf 12685058227))) (node (node (lf 936845489248256140) (lf 139101174472877) (lf 134156727894194) (lf 16912449648)) (node (lf 1532059) (lf 14027432139) (lf 1007735) (lf 1532059)) (node (lf 1400875) (lf 53332287348821) (lf 117657945423896) (lf 1400875)) (node (lf 101167352135846) (lf 6376054863) (lf 138550679928886) (lf 101167352135846)))) (node (node (node (lf 13355901063) (lf 106115288703129) (lf 1941733) (lf 138551351017536)) (node (lf 1237015) (lf 106115490054320) (lf 8121147479) (lf 1237015)) (node (lf 10335993998) (lf 123709085556881) (lf 3178789) (lf 10335993998)) (node (lf 279249018239107086) (lf 136904298930377) (lf 133051376877596) (lf 279249018239107086))) (node (node (lf 13624254603) (lf 4501284810151336165402) (lf 1941675) (lf 16912449614)) (node (lf 14429905047) (lf 125358554317000) (lf 136905641107641) (lf 14429905047)) (node (lf 1859747) (lf 1089988771796639890) (lf 3244397) (lf 1859747)) (node (lf 102816619602099) (lf 14765605018) (lf 16241680498) (lf 102816619602099))) (node (node (lf 9731956875) (lf 106115557187765) (lf 1135037413527748780) (lf 917605)) (node (lf 10537361547) (lf 15638143177) (lf 139104664395965) (lf 10537361547)) (node (lf 92370185240710) (lf 4353854988144777773126) (lf 9664593936) (lf 92370185240710)) (node (lf 12416622741) (lf 14832738461) (lf 16912449582) (lf 12416622741))) (node (node (lf 5570224147) (lf 7084401006900703232156) (lf 2007157) (lf 5570224147)) (node (lf 86322065875085) (lf 14832771277) (lf 974911) (lf 86322065875085)) (node (lf 11611234443) (lf 66526426882073) (lf 10201464856) (lf 11611234443)) (node (lf 1515577) (lf 4722803383716721393696) (lf 123157785346106) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174233fc33706d5 0x1722340c559035a 0x154a341c1ad035e 0x1a0e341854d0356) (w 0x1a1618b83f50611 0x1092343c2d9057d 0x1a0c2334689893a 0x1a360d4829a8d17)) (q (w 0x1962347c1590855 0x15fa348c653085e 0x1a4e33a86550706 0xafa34ac1af0535) (w 0x127425a4697872a 0xa242e24699885e 0x83414d469b8516 0x1a7e0d784668d3b))) (q (q (w 0x7a2350c49d0a05 0x7e2351c289040a 0xbdc34346a583fe 0x149c2a1853e8d4f) (w 0xa6a22bc2b108ae 0x9542ce453f8356 0x1aae054811c8d53 0x1ab618e812f0805)) (q (w 0xdc2357c28f0b91 0x127c32346b18162 0x12a432646b3893a 0x173a359c6b30cde) (w 0x17d235ac5dd093e 0x17a235bc49f095a 0x1ade35b864d0942 0x1ae624e84a10bdd)))) (q (q (q (w 0x1ae42fa84ab0cdd 0x1a2e217868a8d73 0x1aee14582870b8d 0x1af609e81cb001d) (w 0xa5235fc0bf023d 0x78424c46c184ae 0x1b160d581988d87 0x1b1e16882d906e1)) (q (w 0x12ea364c42f0851 0x7540e646cb885e 0x6240c684e48d9b 0x1b4612b82968d9f) (w 0x1b4e30983d50c3d 0x1a9a36ac279021d 0xef4204840b0692 0xe5c26446d7877e))) (q (q (w 0x1b6e24184788db3 0x1b7630f82630c15 0x36236fc21f02a9 0xe8420646e18746) (w 0x9e413785f88dc7 0x2b408e46dd8dba 0x1b9e05681188dcb 0x2b42f446e98b9e)) (q (w 0x362375c1190156 0x16cc00746ed844a 0xe4405680d08ddf 0x5541d086ec8de3) (w 0x1bb632285b3057e 0x132a379c2870531 0x108433382290746 0x3ac00746f5883a))))) (q (q (q (q (w 0x9bc32d46f781ce 0x16ac37b46f98bfe 0x170c00746f781da 0x1bf62d6800e8df7) (w 0x3a2dac5b5001d 0x63c14146ff8b56 0x1c0e15182a70e03 0x148c158851d0a59)) (q (w 0xf9c1f182be8a5b 0x1c1e0c982a48e0b 0x1b7a384c27709d2 0xe2c34b46df844a) (w 0x1a5e1ea86d68717 0x1c2e31983f30c61 0x1c2c1fa83f70c81 0x1c360ff81ec8e17))) (q (q (w 0xafc387c5b7001d 0x1c4e07a800e8e23 0xfdc2d9871581e2 0x1c660db823c8e2f) (w 0x1c6e20f842109c5 0xf5420583b90d4e 0x125418084e28e3b 0x12b42f1471f857e)) (q (w 0x16a400747218c22 0x85405580ce8e47 0x17a4102864c8e4b 0xf7415f47278c22) (w 0x17a41bd85f48e53 0xf4415f472b8bd6 0x19a42e186de8e5b 0x1b7a397c26104ca)))) (q (q (q (w 0x17842f685a904c2 0x178414885c68b53 0x1cce26684d88e63 0x1cd632285b302a9) (w 0x922292c5250561 0x139239bc13b027a 0x1b7c39cc41f0842 0x170c0aa47378e6e)) (q (w 0x89439b85c38cd2 0xe8c35b4737843e 0x1474291473b8722 0x28c08c451d8282) (w 0x131a39ec0ef0a47 0x1cf437e473f8906 0x3ec12647418bf2 0xa840c382488e87))) (q (q (w 0x108423b474584c2 0x92a3a4c41b0e8f 0x3dc08f474b84ca 0x1d3e19c836e8e9b) (w 0x1d4609c813d03f9 0x11da3a9c2910b91 0x3c408c47558906 0x1b8611486e08eaf)) (q (w 0x18723acc4830985 0x19623adc50d0a2a 0x5523aec50d0a26 0x131c26481e502de) (w 0x4f40fb475f831e 0xe8c37a875f0272 0x85415182a7095e 0xd64083809c8deb)))))) (q (q (q (q (q (w 0x1d86040810783c6 0x1d8e06c80d70812 0x1d9604181010139 0x1d8c08c835503c6) (w 0x85415180ab0e4a 0x95c12a85a28ec7 0x180c12a859a8ecf 0x167c12a86068ed3)) (q (w 0x162412e85de8ed7 0x1dbe2d2800e8edb 0x2723a8c751001d 0x40e04183590206) (w 0x2723b8c5af001d 0x108423a41d983b2 0x4e40af47738836 0x12a4251864a8eeb))) (q (q (w 0x195428786748eef 0x1084262475d8eba 0x7140fc4779883a 0xdec2ee477b814a) (w 0xc0422f477d8b9e 0x120425c477f883e 0x1e0e12e82968f03 0x1e160a4814f0461)) (q (w 0x8ba3c3c1bd0479 0x5723c4c149029e 0xcb415f415d82ca 0x1e360ee82828f17) (w 0x1e3e05e80b7001d 0x46c04480bd0e25 0x7741254713823a 0x3dc08d479183aa)))) (q (q (q (w 0x5640de81ee8f27 0x147c2a285188f2b 0x7aa28fc1410002 0x140427c846b06ba) (w 0x1e5e1aa809c86bb 0x23ccc2e10069 0x3a000c51b0a32 0x46a28cc0bb016a)) (q (w 0x8241ae451b81c6 0x16d23cdc1bd0902 0x8240f6479d81e2 0x140427986d08f3f) (w 0x80c10285828da3 0x1e8e14182a08f43 0x1e9632b83f50c75 0x1e9e2f583f50bcd))) (q (q (w 0x1ea631f83f50cb5 0x13623d5c0f70779 0x23419f47ad879e 0x23408c47af8232) (w 0x1ece05b81188f63 0x104e09f841b0825 0x6dc0de82510bfd 0xd76240835c8f6b)) (q (w 0x7a23dbc2050535 0x95414b47b982b2 0x1ef628084f30f77 0x7a23dfc1ab08c9) (w 0x10c08d47c1837a 0xf6439447c3808e 0xf0a3e2c3b90e53 0x12523e3c0f90672))))) (q (q (q (q (w 0x5640ce47c986a6 0xe2c053836c8f97 0x1f3e0ed84e68f9b 0x7b23e8c3b30499) (w 0x3e41de47d3813e 0x13a40f284e28fab 0x16d41fa87708faf 0x2a4051800e8fb3)) (q (w 0x1f7612982988fb7 0x13a23efc0f704a1 0xfd431b47e186ae 0x151429747e38ca6) (w 0x140427986948a5f 0x1a5613284e68a8b 0x1f962ec81a90abd 0x1f923f3c37f0975))) (q (q (w 0x1a0c3f247e98356 0x13f427986ca8fcb 0x18441fb860e8fd7 0x187421684c28fdb) (w 0xf0a345c68b08ce 0xf4c15f47ef866e 0x1fce1e983b88fe3 0x12da3fac2590b1d)) (q (w 0x841b944b7885e 0xd4415f47f7803a 0x184c1fa860e8ff3 0x1ff6078811e8ff7) (w 0x11fc24084c30c39 0x200610487ea8fff 0x1c4e3f685ad0e25 0xafa401c353057d)))) (q (q (q (w 0xdbc402c387071a 0x20261cf82be900f 0xbac402480b8692 0xfd4309861506e2) (w 0x203630783f70c22 0x2014407c2f90779 0x1c54007833906de 0x16b430a880d0036)) (q (w 0xfd43098713008a 0x1c4e30783f70c22 0x203630a88050811 0x5dc408c413089d) (w 0x14042e486830336 0xc7c30c80550e26 0xcdc08e840b0602 0x1fb438983b9101a))) (q (q (w 0xdc2409c7fb101b 0x184c1e98815900a 0x204c30a860f07ea 0x78424b48138fda) (w 0x3a40bc4c30992 0x93400d80930086 0x3dc1e1811f0496 0x16b412982590bf2)) (q (w 0x206e19b87ec9033 0x204c169836f0fd9 0x186c3ff84d8903b 0xb5440c881d1036) (w 0xf4c2c782bf05a6 0xf1436983d707a2 0x1c4c30a84f909e6 0x1fb23ffc3f91026))))))) (q (q (q (q (q (q (w 0x1ffc20383b906ce 0x1fc21b3c8130e26 0x13cc345471387a2 0xbfc396468b8d06) (w 0x18541b382d1101a 0x109a1b3c7fb1026 0x1a2c30b47ff82b2 0xb6c40b86190922)) (q (w 0x17c30a840d0622 0x13e40de846a8923 0x604126446b89fa 0xcdc248811a8d17) (w 0x20141e882bf07aa 0x3d430a87fb07a6 0x12461b385ad0f1e 0x3d43fdc2ef0785))) (q (q (w 0x204e17787ee901b 0x16b43c784911019 0x16b43c7449186ce 0x206e17783be9033) (w 0x1e3c248881d81ea 0x118a1b3c3670b5a 0x5cc21b4491885e 0x132240fc4c3098e)) (q (w 0x1c543fd482182de 0x16b62d6878f017a 0x1c1a1b3c3670fd9 0x1dd2383c77f032e) (w 0x1fb60fc877f82ca 0x464047882383fa 0x15a40074825816a 0xa9c0ee82a48ad3)))) (q (q (q (w 0x52c0a781b5104f 0x7340eb82a29053 0x6ec28f482b8d9a 0x10bc3ff41b98372) (w 0x137c0f284988377 0x6ee27e81ba8a3f 0x1ffe1b7834b0811 0x4720a1c143001d)) (q (w 0x20141b4831f00c6 0xecc2db840b0812 0x16aa416c0f50e2a 0x1704240825108d6) (w 0x1bec09d813d0b7e 0x8c2235c00f0e46 0x16ae15282a302d6 0xa0c3c2818f054d))) (q (q (w 0x73c128882f8b56 0x2c02f80431052 0x205a235c11b08d6 0xafa418c4c30842) (w 0x11ac418841d05b6 0x10241eb83d507a6 0x2fc0568369081a 0xcb419c882d0232)) (q (w 0x46a235c329066e 0xb44164482d80be 0x1e3a419c40d06d6 0xf0c08c811b008a) (w 0x20cc40285b70e2a 0x1c422dbc46b07a6 0x12407882d9070e 0xef4205840905ee))))) (q (q (q (q (w 0x11ae23585b70772 0x16de41781d103f9 0xe3c40288290e36 0x1c7c2db47158722) (w 0x102c38a82bb1052 0x3dc07183370766 0xe441c783490232 0x71c0fe45b7871a)) (q (w 0xdcc2db83708e2b 0x47400c80610036 0x11ac0028007017a 0x103417f840888d7) (w 0xacc15c83ab0b6f 0x20ce21784668f1f 0x20d62ab81ad0339 0xa9c15281510f19))) (q (q (w 0x1b6190806d057e 0x20de32283f70c69 0x179c31b88010c79 0x193241cc5750c72) (w 0x19242f485771002 0xe7c41c83f70c8e 0x10341ba8837057e 0x112c031825100da)) (q (w 0xbe41e883d707aa 0x28c04583c3077a 0x46408d808d016a 0x11ac002800901e2) (w 0x102c353840880db 0x1bba41cc2b51003 0x5c41dc77107ee 0x11441c83b50232)))) (q (q (q (w 0x20e6235883700da 0x20f627e84f30975 0xa8a41fc1c704a1 0x21060f881c10e02) (w 0xa0c421c2130545 0x57c0fb484582aa 0x20f2423c14b041e 0x18e4151842f03fe)) (q (w 0x16bc4238845031e 0x18da420c8410c6e 0x7fc31c883d085e 0x18f441f8841054e) (w 0xdd41d0839f0186 0xdfc3f5483d906e 0x7dc26181ff0c7a 0x18dc0af847308da))) (q (q (w 0x20fc4228149089e 0x16bc41b80c30aea 0x6ec31b415f87ee 0x16bc4158477081e) (w 0x98412647eb8bce 0x126436f87eb1083 0x1b843b180d90c7a 0x27431c870702be)) (q (w 0x103441482dd05b6 0x17c02185cd107a 0x5c1fb87710b5e 0x1b5c1ea83d70232) (w 0x20e41e1833f106e 0x57e235806d056a 0x11dc20781bb0c8d 0x193424c88411056)))))) (q (q (q (q (q (w 0x27437086ed0c92 0x1bac206882905ba 0xacc03680ab0742 0xf541eb8119056a) (w 0x11ac2e785b30dae 0x14b629681408dc3 0xa8a376c4f31065 0x202c10b82a70ebe)) (q (w 0x63c151475f8566 0x1bb432347eb854e 0x193432481ad0636 0x155c37080c30ebe) (w 0x1bbc02f80430b9e 0xcfc0af85b30c62 0x1b408c83c3002e 0x20e415a846b106e))) (q (q (w 0x1b8618d883282bf 0x1362376c4f3035a 0xf14261875f88fe 0xe7c206840905b6) (w 0x191c32486ed0c9a 0x18412c85cf0aae 0x1bbc2ca864f0bfa 0x11ac27c84f30c62)) (q (w 0x38c07b80f500da 0x1c640fe480b82be 0x67431b81590bce 0x15428084f9035a) (w 0x3dc2fd811301b6 0x1842aa85cd0032 0xfdc07a806d0ee2 0x17ec12c86391073)))) (q (q (q (w 0x20f61fb85930c7e 0x57c07180f71016 0x102c16c840882bf 0x57c420c3d51017) (w 0xc0412984e882bf 0x57c31c83231072 0xfdc3b880610816 0x20dc36b80f500da)) (q (w 0x138a41cc3d508d6 0x1b7c067484586a6 0x138c19f84830f1e 0xae4180871d013a) (w 0x18400888290646 0x38c41c85b30dde 0x102436b80f50226 0x1b41ea87090816))) (q (q (w 0x1b7e0af846b106e 0x12fc22787eb0305 0x5bc0da483988da 0x211e15384c50fd6) (w 0x211c10b87cb0bd1 0x19341dc833f1072 0x6b437682b905ee 0x140438386490646)) (q (w 0x191c2d9840b0812 0x18431885cf0aae 0x1b7c02a806d0dde 0x57c36b80f501ee) (w 0x38c41e846b106e 0x11ac41b86d701ee 0x20dc0af87130dbe 0xfdc2aa415f88d6))))) (q (q (q (q (w 0x56438646df8aae 0x20bc41c8637108e 0x16bc05d80a90bce 0x27c28084fd0ee2) (w 0x1f2c32346ed9052 0x1c5c02c80bb0bd2 0x14040d686ed07ee 0xfdc2e746ed8dbe)) (q (w 0xfdc31c47078b9a 0x1bb6376870d8c92 0x1f6c05487170b5d 0x20be24184e28fb7) (w 0xee419f87070dda 0xc7c18082f70f1e 0x38c07b806d0572 0x3d43ed840b0812))) (q (q (w 0x11ac0af811b023a 0x20e60ac81ee8ddb 0x192c05d87950bd1 0xfdc38b85fd0c8e) (w 0x1e5604f850109fa 0x18ec05d879b0bcd 0x17ec31f863d0aea 0x138c3ca87710c62)) (q (w 0x111c21e870708ea 0xe641a483530772 0xb643ed86ed057e 0x1b427e840b0812) (w 0x46c07b80f5023a 0x1bb6235883702be 0x6f40f781590c6d 0x17ec31d80bb0bce)))) (q (q (q (w 0x1b428084fd0ee2 0x27c08d80f701ea 0x4743ca815f023a 0x11ac0af811b01ee) (w 0x20ac3af84788f2b 0x17f43afc0bb04b2 0x1c5c2d985950c9e 0x1b427c84f307ee)) (q (w 0x11ac07180f7023a 0x1bb41d983d5078a 0x16ce3ca815f0236 0x17ec2c9875f0c7d) (w 0x1e542d987710b5e 0x3d403684f909e6 0xf1408e80e301ee 0x46c37683b307aa))) (q (q (w 0x1b6235870702be 0x130a0afc7e506cd 0xc415f446b886a 0xfd42e84031829a) (w 0x23406145af8b9a 0x1bb61e187ef0b67 0x1c5e28485170c3d 0xdba3afc31d0805)) (q (w 0xbac1df4795866e 0x1ac23edc3dd0f37 0xd5c23a46b18716 0x10400c876e907b) (w 0x211e08c811d011e 0xffa424c2550de5 0x212e27c84ef06fa 0x131a426c3d509cd)))))))) (q (q (q (q (q (q (q (w 0xdba427c4c302e6 0x19ca428c37305a6 0x1d2429c4d1066e 0xf0a42ac2ff060e) (w 0x71c23e480f901e 0x216618f840a90af 0x140a42dc49b0a05 0xe3c1b7485d8a12)) (q (w 0x1e0e285878290bf 0x21860ed84710929 0x92a431c511052d 0x1454281486581ee) (w 0x21a6226825090cf 0xc2a435c0f70786 0xe6c15f486d862e 0xe64404486f8742))) (q (q (w 0x10bc1c184ba9013 0x21ce10684ba90e3 0x118243ac1c708ed 0x2841b14877862e) (w 0x21ee02f811490f3 0x20fa43ec50d0bb1 0xc54201487f8302 0x22060d982a6862b)) (q (w 0xa8a441c3c507fd 0xf3c1ff488584f2 0x56c10c81fa910f 0x222626785028433) (w 0x1a2234cc6990bb1 0x175c2ec888b885e 0x223e21d8474911b 0x1092448c1810d79)))) (q (q (q (w 0x1a642eb4893881e 0x171c14688888d33 0x225e20485d0912b 0x7e1b5801f06dd) (w 0x223a44cc2c50b99 0x223e21e83b906ae 0xa9a44ac0f71129 0x5cc153489b83fe)) (q (w 0x227e1888460913b 0x228600f82c906d5 0xff2451c31708c9 0x10b423048a586ea) (w 0x7e400e8774914f 0x229c26448a983ee 0xbec1dc48a78456 0x223c15f88ab860a))) (q (q (w 0xd3440f488f8baa 0x21de2898876915b 0xd7a457c2c506bd 0x229c0aa48b187e6) (w 0xdf440f856b090e 0xc5c16288b106ea 0x11442ea85a50b9a 0x175c254888f0652)) (q (w 0x177c284845d0bb2 0x174419b85cf08b2 0x17544478333057e 0x22c607b85c6914f) (w 0x21dc2e648b3899e 0x176445385dd085e 0x229e2eb84510ba2 0x22d61828301080d))))) (q (q (q (q (w 0x22de197838f057e 0x101c45cc37506bd 0x173c19483050602 0x202445648bb8e0e) (w 0x226445d48ad857e 0x22ba44cc5cf0952 0x226445648bb8e0e 0x175444788a7116e)) (q (w 0x22ec2e748998bae 0x101c2e68375066e 0x177424e888f0652 0x22644538301060a) (w 0xd2c20348ad8bae 0x22b42ea82bf0692 0x10bc44f888f114e 0x177443e84510bb2))) (q (q (w 0x7da447c5d71132 0xc5c1fe48998426 0x149e29382b0913f 0x229e18b88a51141) (w 0xffa456c3c507f9 0xf141f78589024a 0xa3445848b7905e 0x17342d788a69163)) (q (w 0xfe417583b9078a 0x229e2ec85d5057e 0x229c2e8838f1141 0x1744382882e914f) (w 0x175428385130bbe 0xc5c1f983fc9177 0x22ce4598502917b 0xafc1f98895101d)))) (q (q (q (w 0x175c2e784a90baa 0xbac3f948958b8a 0x225445fc5d10fe7 0x22ec45385d5057e) (w 0x20ba44ac88f0bb2 0x22542ef88c18e52 0x10da44ac88f0baa 0x230e264816982d2)) (q (w 0x85c0fc884703f5 0x3d435d85190b92 0xafc40785a501ee 0x175c25488b30baa) (w 0xafc40785cf07e6 0x176445d88a70baa 0xafc45f8895111e 0x22f42e645198baa))) (q (q (w 0xf141f383750ba2 0x177c241882f103e 0x173c2ea82bf0a32 0x223c2ec88bb114e) (w 0x14ae29582b08a33 0x169618b850d07f9 0xf14423c2eb0771 0x16bc45083750b4a)) (q (w 0x175415f85d10b9a 0x16be28c85dd0bb2 0x126244ac20d0ad5 0x229e23a847d03b6) (w 0x175415f87f30b5d 0x1a2616286888b5f 0x1734383877d0b49 0xee41e283d30ba2)))))) (q (q (q (q (q (w 0x175415f85af05d6 0x146628c85dd0bb2 0x10bc24e850d0969 0xdbc053856a896b) (w 0xee2053c3750706 0x111c40f85a586a2 0x22ce07d83c28b5f 0x173445dc2c50d09)) (q (w 0x17542d748bd85ce 0x16be28c848508ea 0x176245fc2c50849 0x173c16288c58d0a) (w 0xee417385cd1142 0x14641ab83530bae 0x14641ab8353112e 0x231e2298460912f))) (q (q (w 0x11d4464c4470771 0x146644b851906a2 0x1a22465c28d0b8d 0x22842ec85cf085e) (w 0x16bc2ee85d70b9a 0x146444b8475081e 0x16be07b86ba8a33 0x1a2624483e309c5)) (q (w 0x225e20583510819 0x233607082630495 0x46245ec8bd0785 0x138a467c08f0116) (w 0xbac15f48d18e0a 0x464020811c91a7 0x85c2d785c891ab 0x22ba46bc8b10b8a)))) (q (q (q (w 0xb0418648af8952 0x236e101829a91b3 0xb1425488b90b6d 0xccc2e78707057e) (w 0x146419485d5066e 0x131a45cc5cd0bae 0x2140ec48dd842e 0x74609e81d0810b)) (q (w 0x125a0ecc4210929 0x4f40e744958842 0x60e09d8182839f 0x732249c4210925) (w 0x108436141cd827a 0x12662108498892f 0x10e221bc41d086d 0x107c22f4439883a))) (q (q (w 0x1b0e09e86cc88bf 0x572366c2930fc9 0x10843e4415d8272 0x1f9621088608f93) (w 0x22c228fc3570a3d 0xaac17448618522 0xab6156832a85d3 0x16a209bc1370821)) (q (w 0x2bc10c432b842a 0x86628986ac815f 0x1cda208c2870d81 0x85439845a98e5e) (w 0x1b0609e882a8d5b 0xd72397c5130ebd 0xf94204435d893e 0x20ae14681ee8e6f))))) (q (q (q (q (w 0xffa458c3f306c5 0xfd420148df8a2e 0x21c6287887091c3 0x140a43cc37d10f1) (w 0x1c6c38f48e3895a 0x50629081408e3f 0x149a158c5290561 0x150415845218a86)) (q (w 0x149e29c85348563 0x14aa294c5390a6d 0x4e4007452b8a72 0x51e0a3800e8273) (w 0x3a09fc13f001d 0x4f4007413b8276 0x5160a2800e827b 0x3a29ac5b9001d))) (q (q (w 0x16f400745378b7e 0x15062c3800e8a73 0x3a2a1c5c1001d 0x1c0aa400f8a96) (w 0x2e0058154800f 0x4da006c00d02a9 0x1f9209bc415055e 0x108428f4155869a)) (q (w 0x10462858410882b 0x21b228fc4a10d45 0x1274438454b87ea 0x16e625688788b0f) (w 0xa342e482170b89 0xa3405f85c48b7b 0x17060f886c28b7f 0x1a8e00580070279)))) (q (q (q (w 0x208a3f2c0170185 0x1bca438c005011a 0x2841b0487984ae 0x20f61a5883c91cb) (w 0x239e23b834d08f9 0x92a474c20d052d 0x1db414c48eb81c2 0xec08548ed8d06)) (q (w 0xa92477c0df0236 0x78c04d48f184ea 0x464085810f0102 0x23d61f4885891e7) (w 0x1dba47bc4a10a05 0x23e6005800d000e 0x23ee0e480b503f1 0x1dba47ec26509d1))) (q (q (w 0x171a47fc0b90182 0xa5c2c4825701da 0x38c2c449018f06 0x83448089038246) (w 0x24160b181f69203 0x1db62e4876d09b1 0x1754110822711f1 0x171c35d85bc920f)) (q (w 0x1cb62ea872c8b7b 0x1dba484c45108c1 0x175a485c0bb016a 0x1cb4204490d8d96) (w 0x2446030811c921f 0x3c43b780bb0646 0x17141dc80490816 0x243c1a483bd10c2))))))) (q (q (q (q (q (q (w 0x244e39685d5057e 0xd7a48ac4810969 0x2243b749178652 0xd8248cc36f003e) (w 0x1243b7491b8652 0x7c1dc83bd0112 0x120434c491d86de 0x247e26885028d33)) (q (w 0x177c42682650b8e 0xa5a34cc49b0d32 0x177c42682531206 0x1722480c20d1202) (w 0xdd41de89010d32 0xd241cd83530ad6 0x175415f8913121e 0x22e42ed85dd0e5a))) (q (q (w 0x1f34058876e8d33 0x10241c387068f9b 0x1cb42ea82bf0d32 0x15404f811c8d33) (w 0x1154229852c8e5b 0xa8c0c781b488a7 0x1cb41b14455854e 0xe64487452d861a)) (q (w 0x1a662ea82bf0d32 0x1cb62eb84a30a05 0x6d2480c48d09c5 0x24c43849038426) (w 0x243e0f281d890e3 0x42a489c2150545 0x6d2490c1190192 0xa8c153818f02da)))) (q (q (q (w 0xdca491c763042a 0x243c27449258036 0x175447c490f89c6 0x249e09588de91f3) (w 0xdba494c89f0bb1 0xfbc15f492b815a 0xd4442243ed87da 0xa92496c90f108b)) (q (w 0x87c47c492f84f2 0x122c23b4931844a 0xbcc17883089267 0xd8c03f82ac85e7) (w 0xb34158493586be 0x24d419485330a32 0x176c2e585d306be 0x14ce07183bc8563))) (q (q (w 0xba249ac6b50a05 0xe618683090072 0x1774281849d0bad 0x247619b891c85d3) (w 0xad43f780eb07e1 0xcdc28c82ef0566 0x24e60c48182926f 0x1fba3e6c7cd06d9)) (q (w 0x2cc3ca493b81d6 0x1fee07d87fa927b 0x46249fc4d10b8e 0x3ec40d494181ee) (w 0x251604280d49287 0x9324a3c3170805 0xb9c462494984ca 0x173c2eb82c50772))))) (q (q (q (q (w 0xfc420a88ea918b 0x71c15982b508f2 0x177c26785c70a32 0x25361e289289297) (w 0x1262462c77d118a 0x245c462494f83ca 0xba427b85d7058a 0x243a462c77d0b9e)) (q (w 0x175c21783171212 0x1eac19685dd0bb2 0x13342ef84d10b8e 0x254617488c50bb6) (w 0x9344a9c1d7039d 0xb1c15f495584a2 0x22405e876e92af 0x256628c82d306e6))) (q (q (w 0x25624adc24309d1 0x24741de83b90092 0x25464628951066e 0xe0c1b780ad0ad5) (w 0x176418b83fd06ea 0xf1426885db066e 0x1f362ea87cc92b3 0x3e41e182e70d09)) (q (w 0x1f3416082c70ede 0x24a41ba83830ad6 0x22b23e6c5d9127e 0x1ba42b5495d862e) (w 0x1f341d9894d0706 0x13342ef872907ba 0xf141ad85d50bb6 0x23144a889590b8e)))) (q (q (q (w 0x9423e6c5dd05d2 0x161a4a6c2c70d7a 0xe542b5895f8412 0x103c44682c106d6) (w 0x146415a85d7114e 0x17742ea894b0b8a 0x22362ec833707f2 0xc5c1e288a506d5)) (q (w 0x1dbc07d8812914b 0x22941638929014e 0xcdc2ec888d0e52 0xf144ac85c70f9a) (w 0xba42ee85d512a2 0x24419f40a7918a 0xbac3f982e9877e 0x7e23e6c2b907a6))) (q (q (w 0x36c38c488d811e 0x172238cc3bd08f2 0x16242e4812711da 0xdd425d48a58a9a) (w 0x229619088a4918b 0x10341d088951189 0xf5c2eb842f114a 0x176445c85dd1016)) (q (w 0x24342ec48958b92 0x1ad444a48a58bba 0x177c49a84cd0bb6 0x36244ac0a70ba2) (w 0x1d8615180d70ec2 0x2316130817d0499 0x14b2476c9310ec1 0x2314476856b06fe)))))) (q (q (q (q (q (w 0x103418882dd01ee 0x29c2e8880b0bba 0x71c48288f88a5b 0xa9c3f585c504be) (w 0x22940ff82090546 0xdd41d0856b0bba 0x22542eb82c50a5a 0x133c2e386b50b9e)) (q (w 0x24d426685db1172 0x14b605385d10bbe 0x216a189c313118d 0x17742ef85db099a) (w 0x1034168867e8d6b 0x22e4452c38d112b 0x29c2e8852d0d6a 0xc0415c890e8a5b))) (q (q (w 0xf54405840b0d32 0x1ad605385d10a5a 0x7da463c459121d 0x2104296490d838e) (w 0x29c2e886b51172 0x364040809c814f 0xf3c200452d81ae 0xf7c1ed82be8d6b)) (q (w 0xf7e05e837087b7 0x176a420c3170801 0x14bc292472d8e5a 0xb1c1b8452f8072) (w 0x24c618b85d89253 0x74249ac2170541 0x252e0fe81fb03aa 0xafc05f83931251)))) (q (q (q (w 0x12343b7833f039e 0x94427181d70126 0x1754225843d049a 0x1f6c4a183bd077e) (w 0x22f24a8c0a701ee 0x1dba4acc2c5122e 0x24fc00f836f016e 0xdc402a88d8927f)) (q (w 0x138412648d9823e 0x1dbc0c0844f12c3 0xec419c88d9017a 0x3dc26685df127e) (w 0xcfa49fc4d10b8e 0xf0c2b5811f0146 0xc34173837d00aa 0x173c16288bb12b2))) (q (q (w 0x25641c9893e92b3 0x175c07b84f70bb2 0xf6426885c70826 0x177c2ea87291262) (w 0x171c4a885db099a 0x1cb426684d10bbe 0x24fe2e885db014e 0x25461c98389057d)) (q (w 0xafa4acc0470305 0xa9a1cec3a5073a 0xd5c40b49638452 0xd4417f868692cb) (w 0xba617483b88d0f 0x13224b3c1dd11f1 0x39c1de49698452 0x123c10884c492d7))))) (q (q (q (q (w 0x116c13684e892db 0x123c13484e692df 0x15ac2dc85c492e3 0x113a4b9c22b0436) (w 0x1f6c22c84e9048a 0x23c0e7424585d6 0x23e24bac249049a 0x104c122497392e6)) (q (w 0xad416d881692ef 0x25ee1ea840892f3 0x176c39684cd0bbe 0xe3c3e6472d927e) (w 0x175449f872d1012 0x7140fe472d814e 0x25f60f28494927f 0x25fe22d827d09d1))) (q (q (w 0x1a6615a82b90d31 0x260621b814b0929 0x260e13d827d11f1 0x26162e784a90bad) (w 0x261e1c983370a31 0x1cb42eb84a90b9e 0xb541b54989814e 0x263619b85191317)) (q (w 0x175c47f84ab0b89 0x247419b893706de 0x263e19e847c91ff 0x1cb44c488ff1309) (w 0x175444788c091ff 0x26261c98984911f 0x2624261898d1309 0x1cb447f8483111e)))) (q (q (q (w 0x65c27348ff814e 0x9dc09585c89313 0x7744c188f90b12 0x264648484e49307) (w 0x25424c9c3dd105d 0x92a4cac3371156 0x262c3944997838e 0x262e2ea891d066e)) (q (w 0x261e3968987014d 0x171c48b80f71179 0x23fc2e88503099e 0x173c2eb82c506ea) (w 0x70c23c48bd930e 0x22f42ec4917890e 0x22dc2b548bd8bbe 0x17544a8839708b2))) (q (q (w 0x22f405383750ba2 0x23fc28148b78e5a 0x116c0ee8972930f 0xff41e2882f09ce) (w 0x24c426285d7058a 0x22dc2e7888f05be 0x29c24183750ba2 0x264a447c72d117a)) (q (w 0x175a45bc951132a 0xde429048bd858a 0x22f401c82b10a62 0xe623485cb0ba6) (w 0x22f401c83fb0561 0xc4c297403988d2 0xb1444f837906ee 0x172c2e983170bae))))))))) (q (q (q (q (q (q (q (q (w 0x26342e7842d0bbe 0xac426b84608563 0x177c21685d9062e 0x11f4226894c8563) (w 0xdac48c86bd0fde 0xcdc49b801f0a32 0x13c0384313923a 0x1466076811a87f7)) (q (w 0x154200812b0b12 0x25a42e48317061a 0x22f444f837d0ad6 0x133c2e383130b9e) (w 0x17444c382b10bbe 0x1764053872d111e 0xf2c1e380388563 0xac41e2891d0b9e))) (q (q (w 0x174447f888f0bbe 0x260c14b40398e5a 0x17244c881ff04a6 0xff41be856b0452) (w 0x174418b898b0b9e 0x130c21684c7109e 0xe4396888f0906 0x259a158c5d9014e)) (q (w 0xf1441784e7032e 0x120c42784c70562 0x29c396888f0072 0xac60e388a88073) (w 0x22e41cf82db0819 0xc4e05380390e5a 0x12ac2e282170ed9 0x177c48e83d70bae)))) (q (q (q (w 0xe7c26484c308fe 0x1cb418989851172 0xc4e2818039014e 0xf1e45c839f1129) (w 0xc341e5c0550f25 0x171c1e385cf117a 0xc4c0538039099e 0x1032189c72d0bbe)) (q (w 0x22e41cf83130622 0xc4e05380390e5a 0x10221e3c4ab0a05 0x22e41cf8313078a) (w 0xc4e053872d0072 0x130c16d83d5080d 0x1cb445c839f0906 0xe61898039014e))) (q (q (w 0x207a053c16f086d 0x1392189c2b5091a 0xdf4472452188b6 0x1ca448082be8a63) (w 0xc7409484008ba7 0x1db61ed83be8e5b 0x1cca447c8c7057d 0x9cc47c47338902)) (q (w 0x994124489584ee 0x231e10b82a2913f 0xa8c15281b10b51 0x3ec43f45a984ca) (w 0x1216242847491cb 0x23fe19e80f90785 0x732480c33b06dd 0x72c128491983ae))))) (q (q (q (q (w 0x24c60348034923b 0x25aa49bc3350779 0x37408b494d867a 0x25ae1eb840a92cf) (w 0x20224b9c0b50231 0xf4c17449838f9a 0x17324c2c809071e 0x1c1444740398072)) (q (w 0x261e44a82a2911f 0xafa4c5c48f098d 0xe7c382498d86ae 0x139a4c8c40d0816) (w 0x144c2ec49938916 0x17624ccc039132b 0x22e43e6499b8a0e 0x17541cf8809071e))) (q (q (w 0x17724ccc9990ba2 0x21f601c899910fa 0x177a4ccc3d10811 0x17424cdc0391336) (w 0x266a01cc039132a 0xe601c887d12f6 0x25f24cac1e10545 0x266e26382a306ae)) (q (w 0x17c4cec0f50235 0xb7c05382a6933f 0x5bc44e49a18982 0x10e64d082df0872) (w 0x227626283530929 0x7424d0c1e50989 0x268e0fb81fb016a 0x269639781290b11)))) (q (q (q (w 0x173c45888bd0b99 0x17140fd85bf013e 0x162413185c7051a 0x63c47c81630f5a) (w 0x2684262847f054e 0x13ec27a82a304a6 0x17442ef803909fe 0x153221cc43906ea)) (q (w 0x15ac15281b10432 0x16f4483822904c2 0x17442ec80390872 0x2ac08e443986ea) (w 0x1eb618b88328b7f 0x68427a85cd0bae 0x17742e88039054e 0x13d43c048bd8bb2))) (q (q (w 0x13d425d478189fe 0x7fc1ba803909fe 0x26a627a8732934f 0x22f44d3842f0bad) (w 0x10e62ec84390bba 0x173217ec2fd00a1 0xe427a83fd062e 0x26c1a783ba917b)) (q (w 0x5c3b788ef008a 0x171408c89730156 0x171c146851b01c6 0xf3c2c4826304e2) (w 0x208447c49a7878a 0xa9c0c784c703ca 0x1a422a49ab8546 0x1a606b811d02da)))))) (q (q (q (q (q (w 0x1df41c1856b015a 0x269c45e89ab0bba 0x176401c82a70546 0x26b627a83fe9357) (w 0x10e42e889ab0bbd 0x16f413089069357 0x235c0c8810e935f 0x1940da48d7920e)) (q (w 0x38c28d810f0322 0x269c2c482a502d6 0xe445e83c5079e 0x4bc20048bd8bb2) (w 0x6c42b5854d063a 0xe427a89070452 0x3441a7809c934f 0x1dbc00d801106da))) (q (q (w 0x1cf408e80e101e6 0xa342e380ad0dd2 0x15ac10f82150b8a 0x17743be838306f6) (w 0xf3c46b85888dd3 0x26bc15289a7078a 0x176401c88bd0dd2 0x10e42e885df1356)) (q (w 0x7404681388873 0x22f6435847c8dd3 0xefa46bc8830779 0x37439149a79106) (w 0x133c07b85e09357 0x26ce10685f49363 0x10c6218843308a5 0x942219c0df1355)))) (q (q (q (w 0x6bc14c44538302 0x26d626785e09357 0xafa4dbc1ab0531 0x5024dcc3e907ca) (w 0x247a0a0c1a3034e 0x3dc1e141a38946 0x9340eb8250834f 0x3400587229377)) (q (w 0x3b412649bd8bda 0x26f600389bc937f 0x27061a9834908e9 0xee23f8c3510fe1) (w 0xeb24e1c3bf0122 0x26f21d4c3a9056a 0x89415343ad8bda 0xa8a4e2c1b3137b))) (q (q (w 0x6c447849c7843e 0x272613882a291e3 0x272e13a82710759 0x273608780830221) (w 0x273e27c851307f9 0x274639186bd131d 0x274e130825f0759 0x2756126808f0491)) (q (w 0x42c086819500a1 0x87c11283ac93af 0x25964b284c293b3 0x260640b8981103d) (w 0xdc24edc1db039d 0x4f2374c36b0dd2 0x119a4eec08b002e 0x2dc3fe49df8d22))))) (q (q (q (q (w 0x13cc10182968ffb 0x75c14249e18a02 0x278612a89e0850b 0x16d24f1c20303d5) (w 0x22c09e49e5817a 0x11d40ed81cc93cf 0x3d43ec49e988fa 0x1ff408e811b017a)) (q (w 0x2dc3ab49eb8e16 0x27be16982c893db 0xce44f8c37306de 0x27d619b847c93e7) (w 0xcdc23a81db08f9 0x27dc0e6847c93ef 0x14044f149f7866e 0x1af445e49e389fa))) (q (q (w 0x3d407887d8917b 0x278609189e093f3 0x21260d481271091 0x15623cec0f50f39) (w 0x17fc2cb80611092 0x13cc07b80e313f2 0x1ed44f148498ba2 0x11402187ef0f4a)) (q (w 0x2dc3d385790fb2 0x27c05f80bd015a 0x1c2c4f588490232 0x94412f81ce8f6b) (w 0x5643294849849a 0x1744280819d13f7 0x27fe182845e93fb 0x1f6402f86810ca9)))) (q (q (q (w 0x46405b89eb017a 0x1e9c02a89fd0e16 0x1c2c08c80bf13d6 0x7ec10781d093fb) (w 0x5ac1514a0183fa 0x1ea438482a5036a 0x1ea611e825304b2 0x1e9450087a7037a)) (q (w 0x6c1b983b3066e 0x17fc2cb80610032 0x38c07889f90226 0x27ac4fe80db01ee) (w 0x184c27c85010e16 0x20e43f147b58f6a 0x10c42485fb037a 0x1e9c2e687710f4a))) (q (q (w 0x23438587ef017e 0xfd427e85010786 0x46400b809f0f6a 0x18c405b87d88e17) (w 0x46400b870b008a 0x1c2e3da83f507e6 0x6f427c85010f51 0xcdc50087a50f4e)) (q (w 0x6400d83730766 0x27e42fd859300c2 0x1ed41fa83f30c62 0x3c407180f701b6) (w 0x17ea385c70b0226 0x1e940db81bd04a2 0x11402187ef13c6 0x2b43b887a70aea))))))) (q (q (q (q (q (q (w 0x46404f8017017e 0x18c44f6870b06ce 0x1e963da83f307ea 0x4ac12a86cd0531) (w 0x27e42fd859300c2 0xd9c3d280f701c6 0xfd428084f30e16 0x2dc2b4470b8f6a)) (q (w 0xb0421547a58aee 0x1c2e38589ea8f4f 0x52c0b281d103f1 0x1bca3d4c94b0eea) (w 0x1de433347b58356 0x1f8e0d588da8fb3 0xdc241cc1590851 0x169246dc2df05aa))) (q (q (w 0x1640ce45a5888e 0x73c0eb868a93c7 0x25f626f897c93d7 0xdcc1b7801b13dd) (w 0xefc182844e93df 0x65c22f49f985d6 0x1ea400c894a93fb 0x28160d5819a9407)) (q (w 0x47a3d3c1590f4d 0xefa503c0f1011a 0x1bba504c0e307c2 0xefa505c0bb016a) (w 0x2836459833f0696 0x283e00180090185 0xd72508c4f30de5 0x2ec4f3435d837a)))) (q (q (q (w 0xcfa509c1fb03ee 0x2a42da4a158696 0x5240b187a2942f 0x7dc05d87750296) (w 0x2843cf47a383f2 0x28660d482988f3f 0x1a7250dc0df0235 0x73234ec50109e6)) (q (w 0xbe40eb844f0482 0xbe622c84e309ca 0x13941d88241089d 0x13843e84a1d89c6) (w 0x139c12183be8fa3 0x287421e843f0fa2 0xafc16f84c50d86 0x11dc23a809305f2))) (q (q (w 0x73217cc9c10906 0xbe40a9841f143a 0x120c23b84750126 0x116c13684e485f3) (w 0x1b0c0ea841d0d46 0xbe4263884f0986 0x120c23b84750126 0x145418d869e85f3)) (q (w 0x1f4628388888d3f 0x155242ac855077d 0x1c5c233831d062e 0x287618d84668e2f) (w 0x215250fc6830335 0x6640cf86cd00aa 0x17c430c866b02b2 0xefc1e983a690ab))))) (q (q (q (q (w 0xb7c15f80bd0152 0x287c42a4a21883a 0x5bc0ba841d057e 0x18402a82df086e) (w 0x5d64e08a21023e 0x5d401c88b90e15 0x1d4c2f1417585be 0x5d434dc69b0ea7)) (q (w 0x224412082a105d6 0xafc2608177048e 0x7340b7841d1382 0x24c16f84370296) (w 0x17aa0bac47708ea 0x144c4a3424193f6 0xb7c4fc82be8983 0x73242ac41d1382))) (q (q (w 0x11dc049814b01ee 0x11d421b817510aa 0x1e6c404417585be 0xe3c41b80f70fe2) (w 0xefa3cdc70b073e 0x7ba42ac2eb07a6 0xa4425581590142 0x17b432e857b0c8a)) (q (w 0x202407b88549123 0xe7c1d188b91122 0x5d426286c3036e 0x11d419b84770126) (w 0x11740be844e9123 0xbac1d3822b0d46 0x11760ea82b30576 0x91c31a895d077d)))) (q (q (q (w 0x462123c41f089e 0x19442838247076e 0xafc06586690cc2 0x1b0c22e8375074e) (w 0xdd445740cb8126 0x11762568530848f 0x191c32985ef0afa 0x18cc2988574915f)) (q (w 0x14c62f386310956 0x10e23dcc7b910f9 0x12ac3dc869b0522 0x22bc29882470bd2) (w 0xcdc44880cb074a 0x270419481b705f2 0x1314361879b03fe 0x11dc23a809302ea))) (q (q (w 0x5d607081188197 0x75446282270d45 0x14c628a8676848f 0xc3a3cdc33708e9) (w 0x18e433587b9858a 0x21f4341871690fb 0x192443686308e2f 0x190238bc70b0e2e)) (q (w 0x1c5c32986330f72 0x2a4011805500c2 0x101c09e822d0e16 0xedc1d882ef048e) (w 0x10740ea842d05ce 0x5760ae80930d86 0x65c123c0f70499 0xb6c3cd815d089e)))))) (q (q (q (q (q (w 0x5f440f82d505c6 0x1b0c0ea841d0d46 0x32c263884f0986 0x11dc23a809305f2) (w 0x5764fe824c8197 0x198c00580070a6d 0x2c00386fe876f 0x3c429146c38c02)) (q (w 0x1ee614888ca8e2f 0xcac436c28f0b89 0x23e2195c2150f72 0xa944e982610522) (w 0x2246112821f042a 0xcae448832b0549 0x21b2448c00d0d85 0x232e10a88af851a))) (q (q (w 0x23e4123c187048d 0xa4412389d892bb 0xa7446586ad12ba 0x89410f82150656) (w 0x13941ab81d8848f 0x1bf2356c4e90657 0x1854003800b001a 0x11dc47384969197)) (q (w 0x3bc07986fc92bb 0x27f618c840093f7 0x25ca357c6af0bf1 0x17e250fc1fd011e) (w 0x91c2e4828f1282 0x185c16286109443 0x2884055869a9447 0x7741244247848e)))) (q (q (q (w 0x116c195896e9443 0x1f840ec432b84da 0x1f864c484e283b3 0xa2c08c80ab0b89) (w 0x28824c4c2470512 0x7642494a2183aa 0xc6418e863883b3 0x3cc07785b48927)) (q (w 0x16bc1234a258bfe 0x6408e42479312 0x2fc07887508b5f 0x1abe35d86ae9313) (w 0x176235dc0f51311 0x1aec08c49898b0e 0x26242e84a27817e 0x26262ee856b0bae))) (q (q (w 0x474514c33713dd 0x289c35780051402 0x289c05f85af017e 0x1b0c14683ac8b5f) (w 0xeb414686008d87 0xe0c10c4a01801a 0xa342d7886c8433 0x28ae0ee884c90db)) (q (w 0x1bfa516c0dd0f65 0xc0c0884a2f81ea 0x27c2518c3e90816 0x21b43984a338676) (w 0x3bc3d945af8b5e 0x1ece05f87508e63 0x23e2436c0f30231 0x1d4251ac8cb0516))))) (q (q (q (q (w 0x28de05f805f00c2 0x85c1d68291120d 0x1c8a483c2270442 0x1e0251cc76f0522) (w 0xdd425c47818706 0x28ee05e89408973 0x1a2a51ec7b31471 0x28ec2d7468b81e6)) (q (w 0x94437681ce9477 0x10c02282470f22 0x3cc08c80bf0236 0x16bc3988a3b147a) (w 0x17a414885ce8b5f 0x46c4ee824a8ddb 0x91c50780f713bb 0x120c2724a3b8b5e))) (q (q (w 0x28fe02c830c947b 0x17ca4d6c5011359 0x105422689a908f6 0x1f541e18251078a) (w 0x17dc483808d0bea 0x99413080c313ce 0x283c51d801704a6 0x1a6c07b81190236)) (q (w 0x2184483c2470b5e 0x26a423d85da90c3 0x1f5443583c5082a 0x279c2ee85df011a) (w 0x94c4d782650186 0x46c5078a3b002e 0x241c14888610232 0x218634d82470b5e)))) (q (q (q (w 0x1a6c51c80431091 0x244408062920f 0x46c00b8861120e 0x97c13088f90232) (w 0x23445e49a98d36 0x46408d80170012 0x27e422f844e935f 0x23b222fc0450086)) (q (w 0xfc415f886f0066 0x131c3be48ed8baa 0x174409489ad06ea 0xd2c23888ed07a6) (w 0xefc459854d078a 0x10c022805f04a2 0x26a44d78a390186 0x98412f858911f2))) (q (q (w 0x5c430869b04c6 0x16261ad81190236 0x1fba476c68b13b9 0x28e448389a9808a) (w 0x46408d80170e62 0x22cc239845e935b 0x10c022890704a2 0x46c13080170012)) (q (w 0x464476869b04ca 0x274c15381b300c6 0x99437685890522 0x46c00b88ed135a) (w 0x1626430869b0232 0x162234dc0590a9d 0x1e5c067458981ee 0x9e054802701ae)))))))) (q (q (q (q (q (q (q (w 0x33a3cbc25f0545 0x4f4128486182da 0x43418380509167 0x28445840518212) (w 0x26b61be88b0920f 0xafa4d7c227054d 0x13a24e9c31f0642 0xb7c0b449dd8e52)) (q (w 0x230a51cc4c5098e 0x28e424a8353056a 0xbbc07583be9187 0xc9415983269477) (w 0xc9e0d58490864b 0x26fa237c46f0825 0x9941504a4184de 0x123c13484e49487))) (q (q (w 0x291e10d84c8948b 0x7da524c0ed0779 0x1df42e84a4b842e 0x293612380d28efb) (w 0x293e304837f0add 0x25ca528c2170991 0xdfc2bc4a5381e2 0xdf432c4a5586f6)) (q (w 0x15da52aca550b06 0xa9a52bc6410706 0x2d450f4a598426 0x102416d898c943f) (w 0x7424c6c40d0b6e 0x76e0ed84710126 0x296e15a82b90645 0x205e4b28817080e)))) (q (q (q (w 0x259652a8a570c99 0x18c252ac1570851 0x7e252bc57506fa 0xeea52ec36f03b6) (w 0x22821ddc3d305da 0x1b1a52fc36b05aa 0x17741bf85cf017e 0x103415f82db14a2)) (q (w 0x17541ba86990b6e 0x237405f8a5c94c3 0xdf42ee85cf0b7a 0x15ac53085d10706) (w 0x8d41ba88af0d5e 0x23e22dec28f09ea 0xa9c0c781e302da 0x2ac52680d70546))) (q (q (w 0x91c1ba86af0b8a 0x16f4146828f046a 0x16f616e8034851b 0x1192526c0ef0ea1) (w 0x8a41514a5d835e 0x298e16288b094c3 0xaf420e83a70985 0xef2532c2b70842)) (q (w 0xc5c2f34a67878a 0x119a535c5f114d3 0x6cc1d64a6d8a26 0xf5c36b4a6f8362) (w 0x29ce402840c94e3 0xa6253ac9d30369 0x1fc253bc2550256 0xfdc2f48a79871a))))) (q (q (q (q (w 0x1c8a53dc70b0bda 0x1c2a53ec0a30152 0xd5c4be406d80da 0xfe01f82fc92fb) (w 0x282a0b4c41d02d1 0x8544ec42fd817e 0x282e0558a7c93b3 0x1a8a53ec50b10f1)) (q (w 0x141439946a3801a 0x29fe05489108e67 0x10e2361ca010d85 0x144c42044398e16) (w 0xcae0a7832a9083 0x229a193c50d064d 0xfcc2dc48a78ee6 0xc4e15e83128b73))) (q (q (w 0x28123f1c2890fc5 0x10744c64a018516 0x28163bc8a38931b 0x216a013c14b004d) (w 0x144c281485b8a0a 0x2a0628584d89473 0x10c2474c50f11d1 0xa2c0cd4431882e)) (q (w 0x117e020845e9507 0x100a542c3f706bd 0xe644c24a878a1e 0x2a26145853e930b) (w 0x210222ec3f308b9 0xf74122484187ea 0x13061fa84c0848b 0x9a3f1c5150fc5)))) (q (q (q (w 0x133442d4027800a 0x28e61fa8a3890b7 0x23a243cc51710f1 0xf744bb48e98262) (w 0x2a2628a8a8892ef 0xfcc1628319147d 0x2246300889087e7 0x28fe473849908ed)) (q (w 0x2a02492c0171249 0x2a363058a8b84ba 0x9c404b80dd00a1 0x12ec2ee40518012) (w 0x13fc27a81ff042e 0x83c13982a0812f 0x18fc18c8564951f 0x152418c85929523))) (q (q (w 0x2a5610782a09527 0x1cca54bc80911b9 0x10b42134a9984b2 0x84c10788f89537) (w 0x7440028774953b 0x2a161628a84953f 0x19c2550c217054d 0x7ea551c63f058a)) (q (w 0x3744b94aa5802e 0x2aa604f88b0954f 0x22ba555c00b0271 0x8d43574aad9542) (w 0x2382556caad155f 0x4942c74ab1862e 0x2ad605a813a9567 0xa3427f84f50d95)))))) (q (q (q (q (q (w 0x2ae60eb829e956f 0x19f2531c4ff14c5 0x25ca55dc671085e 0x462446c0b5111a) (w 0x2afe0718abd8156 0x2ab42ee8ab70bb1 0x226c14785d7051e 0x2a74151489b955e)) (q (w 0x22560d981b1112a 0x1724457828d012d 0x1e8a04bc28f050e 0x27244c382a303ae) (w 0x25a4c3c14b041e 0x25e10b85dd085e 0x7fc12382171311 0xa3c14385c9115e))) (q (q (w 0x2a7444289a4953b 0x174421c88950a9a 0x226c457828d0a02 0xa3c2ec82870b92) (w 0x1c7c1c782e8851b 0x202c20486a71172 0x17541ea82730816 0x2a9401d80628a9b)) (q (w 0x38c28d876311e6 0x6cc0b6816307ae 0x261c0c788f90506 0x1a6404b82a30a9a) (w 0x22bc27a85d9051a 0xa1c2e482351136 0x18ca04bc28f0bae 0xa8a143c5590636)))) (q (q (q (w 0x9fc273428d84e6 0x2c0068542851f 0x14e22a6c667000e 0xf84273471f81e2) (w 0x226e39484e6912b 0x7e2457c0890495 0x71c4ae48b98166 0x26961ea84e8930f)) (q (w 0x2a760e3817d0491 0xac615881631219 0x199c33184810cd1 0x2c006813e955b) (w 0x1a8a557c41b000e 0x3409c4ab7837e 0x19ca561c00b1583 0x17d2562c6770902))) (q (q (w 0xcdc00f4ac78902 0x140427a872c9593 0x2b2e0e382488e5b 0x71c486801d03f1) (w 0x56c55b81f8959b 0xb4c3fc4acf803a 0xcaa3fcc36f06e6 0xcae130817d1596)) (q (w 0x2a92568c3371249 0xb642644aa58032 0x6fc24a4ad385b6 0x6b450e4495838e) (w 0x118e228846295ab 0x294256bc37f0969 0x5b43b04a51913a 0x92a56cc2a70812))))) (q (q (q (q (w 0x12c3f74adb84d2 0x16242b7404b808e 0x10343854add812e 0x15c42408a8a95bf) (w 0xf1440b806d0b06 0x16141eb856709f2 0x16044e982db07aa 0xf4415f82d10cfe)) (q (w 0x1c2c2bd83d3100a 0x2b7c2ba83f70aee 0x1c2c2bd83d3100a 0x205e2ba83f70aee) (w 0x1e961ad80bd0f49 0x2b8605a80bb0ad1 0x15ec005800d0ad1 0x4ea571c57b000e))) (q (q (w 0x28fa572c00d000e 0x2b9e10b8213155e 0x3400580070ee1 0x5642f34ae98c6a) (w 0x25c11f4aeb8c6e 0xe404b85c6847f 0x2bbe24184c495db 0x1782578c6a705d1)) (q (w 0x1e1a579c0970522 0x16431d478789a2 0x2bde255866c95eb 0x2be60ac84ab0851) (w 0x7ae0de84a703d5 0x16d257dc50f0a05 0x2bf6005800d000e 0x2bfe09481250a8d)))) (q (q (q (w 0x2c0604b84a70f81 0x3a3e0c0970f81 0x194457e4b038016 0x34003853495fb) (w 0xeda582c65d0016 0x1c2c28143b7801a 0x203c3fc83bc960f 0xb7c33f4b09866e)) (q (w 0xb6433f4b0b85aa 0x25c3e84b0d85a2 0x8f604b823c8fa3 0x662587c1ab0529) (w 0x94c5874b1182ee 0x2c4e0ac879e961f 0x109a58ac0170231 0x1652213c53d026e))) (q (q (w 0x192a29ec64f112a 0x132244ac4a7095a 0x26361d184c7131a 0x1ae16e806b0069) (w 0x2c5e210841d0985 0x2c663f486830c31 0x2c6e20885310529 0x2c7628a85110ce9)) (q (w 0x19142ca83e910dd 0x9144ac4b1f8722 0xd4c1d54959889e 0x2c8e0d882a49643) (w 0x1bba592c2c50619 0x462593c11b01be 0x2ca607088ed91da 0x147218ac3810629))))))) (q (q (q (q (q (q (w 0x1bba100c2070402 0x37429140e581ca 0xe061298294840f 0x115a28ec1ff1511) (w 0x29fc37742f585ea 0x148e06f882c88af 0xf0a595c2631651 0x113619e847b089a)) (q (w 0x140a596c097052d 0x2cc62678b2f812e 0x274a583c097160d 0x1034599c40907ca) (w 0x2cde47a886f166b 0x1cd24b3c0a312cd 0x12ac5984b3984ea 0x1f443244b3b8c8e))) (q (q (w 0x2ce61388b38967b 0x2cfe2438221098d 0x10225a0c2590479 0x10bc3234b4390de) (w 0x2d1e22c8b42968b 0x34c06780150f31 0xa6200ac1dd03c6 0x19145a347998a2e)) (q (w 0x2d26180886e968f 0x2cba53bc51714ed 0x13445834b4b89a2 0x4461aa8110969b) (w 0x274a3c3c0970f0d 0x2d3e204840b0736 0x46c1de80170b65 0x139a2d9c0db0232)))) (q (q (q (w 0x7842734b518906 0x2d56268864a96a7 0x132a5abc2770e69 0x137c39a8227086a) (w 0x1c141cf827304ee 0x116c51e44cb8c8a 0x29f226fc4d10c96 0x25c1e34b598356)) (q (w 0x193c2858b3a878f 0x18442fe870b0bd2 0x2d6e0d586489677 0x193c30885cf0822) (w 0xafa5aec7270bfa 0x103420483d115a6 0x80c2bb83a30b6e 0x2d6c322841103fe))) (q (q (w 0x2cec5ae864f0bd2 0x10462fe85cf0c22 0x140a0f4c09703d1 0x2a42bb4ad3912a) (w 0x3d40f686ef0412 0x47408d809f0112 0x2d7611082a29677 0x17a45afc4ab0c8d)) (q (w 0x2cf60368b3c96c3 0x193a5b1c8090819 0xfa44044b3d967a 0x2cf25b2c40b081a) (w 0x10442fe85e916be 0x2cf60368b2e8823 0x191a5afc0e30231 0x1f063e08b6782b2))))) (q (q (q (q (w 0x145c5b4cb5b0529 0x184432080970e4e 0x190428b8b0696d7 0x2db62f484ab160f) (w 0xe941ce84591181 0x7fc101873f0aee 0x13443258b5b052a 0x25c3228b6b16da)) (q (w 0x10442e785e90bfa 0x191c32086110a2e 0x1924193864696d7 0x19341f084e908a2) (w 0x165412984110b9e 0x18442fe8b6b04aa 0x2b4c1f08b50864f 0x190428b870b012e))) (q (q (w 0x2b4e12a859504a6 0x134429e84830c95 0x94c12a832715a6 0x17a42fe861116d6) (w 0x1922193c41109a6 0x9cc5ab453d885e 0x1c2c59785fc95a7 0x1904326850f0d6e)) (q (w 0x6960d2864896af 0x25c0cf80551675 0x1adc11d81590c9a 0x67e2f485fd0b9e) (w 0x17a40ac86b703d1 0x2d5c0cf85fd0b9e 0x7a61008426833f 0x16c43218199034a)))) (q (q (q (w 0x7a20d2c159012e 0x14f40cf81a502f2 0x17a42d8864302b2 0x134435b864d0b9e) (w 0x67e32385fd16ae 0x192428983c70bd1 0x17f438586410c8e 0x2b4c26f8734834b)) (q (w 0x2bba0f4c221044e 0x191c0ac81e91536 0x134432582f9081e 0x17f40cf81a509ee) (w 0xc9c20885cf0bd2 0x69604981cc833f 0x806288809716d1 0x25c11b8b5b0331))) (q (q (w 0x56428f820102b2 0x80604b82948333 0x193439381990c8d 0x17f42f486110b9e) (w 0x8de28686488333 0x17f435b864d167a 0xf542d9423b8332 0x10245a4892c864f)) (q (w 0x26a1e3c3d50816 0xc044e684ed091e 0xe8c1cc8a310606 0xfac5b284091012) (w 0x191412982550b2a 0x137e3828408884f 0x2d6c10085150c91 0x25ea100c4270b9e)))))) (q (q (q (q (q (w 0x80410185770746 0x10442f485fd0c22 0x2132100c23b033e 0x147e241822715a6) (w 0xe7c29ec45911a1 0x120c28f873f1012 0x8ec0cf84110c8a 0x132c204451f8402)) (q (w 0x1f02265c3a314c2 0x16c632585e9112a 0xa8c19382530f0d 0x192c26585b103fe) (w 0x17f411d82010a3e 0x67c20885cf0bd2 0xbe421d882e8403 0xf54268864b0332))) (q (q (w 0x67c2fe82010822 0x13bc5a284ba8333 0xdd4100864909ee 0x11b44ac423b8812) (w 0x21bc353871d04ee 0x102c34488d109d2 0x2d1c36b84091016 0xf54268864b0c8a)) (q (w 0x1934104823a864f 0xc9c2bb83d50bd2 0x10440cf82010332 0x1164404423b8bfa) (w 0x8ec0f4882f0e7e 0x134432583d50332 0x1914208819f0402 0x133c58341998bfa)))) (q (q (q (w 0x67e32786b30bfa 0x7a628b82570f69 0x173a100c1c11151 0x19242fe864f16b2) (w 0xc9e04b81a28477 0x115a11dc23b0c21 0x87405588d5111a 0x4c409985770aae)) (q (w 0x18440cc819f0476 0x1bcc2fe419f8c82 0x139222bc5170823 0x192a265c1e103ba) (w 0x294377451f8936 0x2bbc16f80a68b63 0xb7c1f640a78e7e 0x16ce39f8aef16a2))) (q (q (w 0x131a0d1c1a30c95 0x123c21b864385be 0x704499472792da 0x68e2d981a28f6b) (w 0x47453f80410ddd 0x2ac0f38aa70dd6 0x4cc2ca85770aae 0x19322d9c12b0262)) (q (w 0x6ac32385171066 0x18c432483170b9e 0xa6c0ff81a28c63 0x115c12982550b2a) (w 0x192432381ab0c62 0x17f404b86450b9e 0xf1442041a38a2e 0x190438581a288af))))) (q (q (q (q (w 0x19042d9819f0c22 0x7da0cfc6110332 0xc8a0d1c1d703ba 0x102c4058b3708b2) (w 0x16542bb83eb09d2 0xa6c1298255041a 0x144404b86450de6 0x7244c745b396b6)) (q (w 0x1f0640484088c63 0x193244ac40b063e 0xc8438245b38b66 0x173a468c991112a) (w 0x8ec0cf85fd0b66 0x145420845b38c22 0x192430885fd084e 0x8ee0cf823b0b66))) (q (q (w 0x8ec32481ab0b9d 0x38c36b423b8c22 0x155c09685768823 0x102432288950746) (w 0x155c4e986e2884f 0xafc09181270aee 0xf5c1e883d30b2a 0x38c2ca45b38c8a)) (q (w 0x2d3c3758557024e 0xbf45af49338c8a 0x48c1aa859511de 0x16524c7c5770756) (w 0x79c49949cd824e 0x664308819f0476 0x202c2048427131e 0x8ec308819f0332)))) (q (q (q (w 0x8ec308819f0b66 0x52c00a81f4833f 0x2b4c591401583ae 0x67c10782130e6a) (w 0x6cc569423b8332 0x67c11d82a3054e 0x127c25286788477 0x11c423980ca884f)) (q (w 0xafc21a84c88b67 0xb0c1bc88b09267 0x155418b855e8587 0xf3c39644938926) (w 0x263e28386548e5b 0x2a6e25684a90bdd 0x13141a882df074d 0x26cc2b64b07898e))) (q (q (w 0xa2c2b547a18f42 0x2c57249b38ae2 0x2cee3b9866295cb 0x228a1dbc663076d) (w 0x124c20148a38356 0x158c102854e967b 0x55422283c0968b 0x3b4273824b09d2)) (w 0x76c3e104de 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,57128534202868601499861136),(15,118761685926023),(19,828755250638954631),(24,954875282531164297),(28,6308741166),(31,111611974123661),(37,133605092581515),(40,7121258458552978268304),(52,7969862735737558081686),(53,941344690694856838),(54,1581151),(66,116560246309013),(75,516155),(83,1139547611231355057),(87,100616656593031),(101,1121530463943147702),(114,64684431138816591129526358),(118,1139547057717338269),(129,121508115734677),(131,121508719665298),(136,8117544790661948219532),(155,23757471843),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(160,122105197422654854925770786),(161,92918531571846),(162,95117554827398),(163,99515601338502),(170,136355885244595),(174,9298226478424037605530),(175,105562780721201),(180,15638003879),(186,12550643862),(193,102266125508746),(204,117660227911766),(207,117660630597718),(209,103916131229862),(210,950361788171845811),(211,14094516411),(220,16616688732438838669006218255830958086),(221,36574175471427834958241839),(230,837769598330101906),(231,1089971177462849682),(232,1089973376486105234),(236,9150688575525389566132),(237,134704335896755),(244,37783101264002722010882080),(245,4243030392569445408790),(256,1094475876803190952),(259,10537345171),(268,4464621025928226742289),(283,117656402206806),(285,1139528365952344150),(286,549472143847866394),(287,549472143847800858),(288,1008906378531954727),(290,139103389196475),(291,12416393279),(322,9298023808193931870364),(323,1008885488952279121),(326,139101174431925),(327,626471412470831097305934168220),(342,1522279351851835410),(344,1094477526137757873),(353,4353868498393367126038),(372,1089992070465749194),(377,423389497565749318),(378,307042076661126502511570075692),(380,1139547611231699126),(382,100615448510550),(393,139104932790485),(394,38690090776634817505730592),(402,15034097808),(403,576523981135003707),(405,9335169500120043937965),(430,309521584070567438007828676663),(435,12885680192),(448,6973445756352803045424),(453,1026940026482163865),(462,1121521666105114777),(468,1117015867454570648),(470,819754099772031030),(475,1089970077414260850),(477,1013425378637856907),(483,9335169527060830625945),(485,1531919),(493,125359158263965),(495,118761685827719),(502,1139536064882999453),(505,3800466176182080364561),(509,6494033123002691993736),(520,125359426863261),(521,1982691),(522,136355885326525),(531,136355683164247),(536,2535600816102142132265419658395682),(537,819741454247182390),(539,15638003880),(540,138553499066414),(550,9003105580547723968659),(553,102816283836555),(554,106115221487760),(555,995357646566055968),(558,436896998114123801),(559,1135031362455199883),(561,1067423488015138864),(565,1121530462131003561),(567,16443531443),(578,1121529913046376658),(584,4722911480554212614192),(585,9664471121),(586,9298262511619103187123),(587,1135043461982617785),(588,1135043461982617780),(602,544999334170386520),(603,38690090871222506590363704),(604,8006463455270622101560),(608,508960090113040416),(613,139104060121269),(623,1139536065151566024),(652,12550643854),(653,1286286),(654,833228057832972320),(655,1089988765688979542),(656,139104597016749),(657,10537279627),(658,14315123807345938333762),(659,3318099),(660,3318105),(661,14942313105852063088706),(662,65289816507438526236926088),(663,2028473718482946740671569197580354),(664,138547123159105),(665,14765670557),(666,80273610948710),(667,1089951383434608754),(668,80273610948720),(670,9335151504965538259144),(671,38689795484596856347287584),(672,702641815480746012),(673,1116972981198831736),(674,4169392038360845123601),(677,508960089509019662),(678,1116991675178483832),(692,684627416971264024),(707,4464621029226963206169),(708,12550848575),(722,124809134121170),(724,9334921798839721664636),(725,9150454358654328406168),(726,968389381491712064),(727,14429921343),(728,64684283546847403920375894),(729,1121529912039489715),(730,1008886590141939808),(731,15101264077),(732,436896997308817433),(734,941344690761965702),(735,12282175630),(736,837771247530205330),(737,1135006073687965820),(745,9335174027361922941128),(792,133605830877331),(801,1121530463271854264),(831,133605160050886),(832,1008885488952279089),(833,105562780868657),(834,508960089509019718),(835,125359158403281),(836,1139544312227045589),(837,12617998475),(838,38688024583651682209234961),(839,4353895526037841174575),(840,1117015860474355808),(841,1117015863091658841),(842,1139544860908855483),(843,139103523578010),(844,123709353361454),(845,6715263404610951700495),(846,4464539943539661078553),(847,508963937799643153),(848,4722915988551550877758),(849,1026919683100868776),(850,100617260548153),(851,1026940026280878283),(852,702623118883528763),(853,10268819591),(854,9335169527061367193780),(855,12886425663),(856,8412683683694915035271),(857,16644751479),(858,38690238350587407248916509),(859,136353804632183),(860,16644489335),(861,118209782177926),(862,1094477525801844870),(863,118209782169742),(864,869296994879168658),(865,6863008549519725232191),(866,4169256928722152669222),(867,118211527385238),(868,4464643552723060965414),(869,38690090871220856651710520),(870,9664208945),(871,139104596893867),(872,4612113896130075885600),(873,995401079087431744),(874,9335043399328464060556),(875,125359426863258),(876,1121523864993988761),(877,1139547611231568050),(878,851266649557827642),(879,117657408626704),(880,38690090848697359345778705),(881,123709018415257),(882,14429659278),(883,14429667481),(884,972895730300936330),(885,84672663699510),(886,117659958689855),(887,963850593868234838),(888,1013428123927216264),(889,4722659249834732945440),(890,1121520015226888345),(891,86322065752122),(892,8264992611671437213754),(893,1134987379708313724),(894,864771402066083904),(895,837749804301860922),(896,9298010295745849467036),(897,9298028310144627409052),(898,1139536065151606984),(899,14362075182),(900,139102986444973),(901,1835103),(902,14362214495),(903,125903880405126),(904,7822338331537795268742),(905,125359426871496),(906,1094477526070509718),(907,1253523),(908,604188189532320378301457072187),(909,16980418780),(910,1139534415347220690),(911,85221413273712),(912,963875885588340800),(913,819735405792378934),(914,869295343665315976),(915,9335173998771600531624),(916,139103523545288),(917,9150593984536427307062),(918,4612194978515822813201),(919,4169401061505165950993),(920,14429937811),(921,563016481593065532),(922,963869287847886934),(923,123709555384477),(924,16980418748),(925,1013429225385042039),(926,12550611091),(927,1139547611231617208),(928,7084238850922750935098),(929,103366643761291),(930,869297544769192109),(931,133606032556210),(932,16309330098),(933,1139516821147631770),(934,12550586510),(935,118761685434515),(936,824241204979908742),(937,105565330604095),(938,1139547611231699122),(939,1228947),(940,1139547611231748312),(941,136352327802993),(942,16644833409),(943,38689795628729638756548625),(944,8154433764214355206280),(945,1013416031312617608),(946,954867036932235413),(947,1134992872366907451),(948,837755299443515453),(949,8929061886975671803965),(950,1026931779137937562),(951,80273610948654),(952,80273610948686),(953,16309330130),(954,11275657350),(955,133055269232743),(956,16711983288),(957,842274297670213779),(958,1117015867252219950),(959,12416508038),(960,37783396492990287110930457),(961,4611978786491785805853),(962,1116994424628682904),(963,517946946456313882),(964,1116998273120780461),(965,1026938926702100680),(966,9298010295746184970396),(967,1117016417008984216),(968,102816753819802),(969,1532046),(970,133605160050838),(971,106115422945461),(972,3578961118364319481888),(973,134156727894231),(974,123155705282656),(975,36574359866791184122036249),(976,1116992773347090489),(977,76169447916704787936460956),(978,968357492902936600),(979,7342335622723857211439),(980,8929061901821495361670),(981,14765670587),(982,38690090848697360553992240),(983,1089988771796639898),(984,14161232019),(985,968374534997622918),(986,1139544311555612853),(987,38690090632502035633012768),(988,12482764855),(989,38688024583653332080656413),(990,3505174140419945267229),(991,4722875449006535221295),(992,1121521666642116812),(993,1400971),(994,1139536064144818376),(995,118211057508499),(996,1117027414004408500),(997,3800308532600855977998),(998,133056008208589),(999,1139531664621740211),(1000,563014832191422523),(1001,5571448169104933314598),(1002,120960373448851),(1003,139104060407989),(1004,15369437304),(1005,16980222106),(1006,6973445756352802979872),(1007,12550815914),(1008,139104597278893),(1009,4169256924873861890073),(1010,7896026202252887867535),(1011,38690090871215907775381529),(1012,79169199677487),(1013,12953518253),(1014,824256599552082054),(1015,133605092835482),(1016,1026944424931434696),(1017,15101214925),(1018,7084252354570109820987),(1019,118211594215559),(1020,8412710711340798935190),(1021,14094393483),(1022,14429610126),(1023,1013428677844312214),(1024,1026944424864284875),(1025,1103507267595632840),(1026,1026944424662982860),(1027,8412728725739308417174),(1028,1121521666642092236),(1029,15101296841),(1030,1720459),(1031,14094540954),(1032,133056746307754),(1033,133605092442251),(1034,8412728725738905714838),(1035,121506236194840),(1036,968379483135492160),(1037,14765211787),(1038,1802379),(1039,1121530462936432840),(1040,1121515066820534441),(1041,100617260548230),(1042,12282126470),(1043,12953493680),(1044,12953493648),(1045,4353697344013394558998),(1046,10335953035),(1047,1139547611231781084),(1048,9298280542513307254996),(1049,4722911480553876881456),(1050,529881862313000388621442007054),(1051,15369683039),(1052,4353900032386247614511),(1053,963850593868234847),(1054,133605831188693),(1055,1094477526070542490),(1056,508960090381475872),(1057,106115490046121),(1058,139104060383445),(1059,14765670605),(1060,73147133372170714242826386),(1061,4538335941879778246681),(1062,139104597319868),(1063,136905573990569),(1064,118211594494102),(1065,968389926616694843),(1066,15101173914),(1067,1094498968359362743),(1068,123709823754385),(1069,563016481593081918),(1070,4612235522459623473214),(1071,1121520016703504534),(1072,6789199049178161004692),(1073,4464404833902378024992),(1074,12617998514),(1075,4501537040869876047934),(1076,1022428728394137754),(1077,124808664146098),(1078,12550586507),(1079,1026944424662892697),(1080,14161469587),(1081,38690090871215907842564121),(1082,1099011914909311159),(1083,508966138500882511),(1084,4612122903329330561056),(1085,84672462856331),(1086,504454841151078414),(1087,1094477526070411403),(1088,106115221495953),(1089,8154037394664548139040),(1090,139101174431901),(1091,38690238350587407785787421),(1092,4722929497700561305659),(1093,544997684231815238),(1094,12349530259),(1095,76473708765682324488224968),(1096,837768498281513018),(1097,1022381993579307078),(1098,1121521666642116753),(1099,15101239504),(1100,869295345343209638),(1101,1139544861445783740),(1102,76171514204269013099806900),(1103,1139516821147631786),(1104,118761685926088),(1105,38689795678270883321356335),(1106,133605764030665),(1107,9298276039463033012434),(1108,101167352135848),(1109,15906521293),(1110,8154037394664548139088),(1111,846779546229465235),(1112,4353868498943659786262),(1113,6899847980176219652230),(1114,130307229155533),(1115,9335174031210213744855),(1116,968375087236792473),(1117,4169428084752130891850),(1118,1094490170722435206),(1119,4353900032388126924879),(1120,9335174031210750705864),(1121,76171514204266811861926055),(1122,106115422855322),(1123,136902151209143),(1124,15235514578),(1125,864790096045736000),(1126,106115422896285),(1127,1466515),(1128,1139547610225057937),(1129,125358554308808),(1130,1228939),(1131,63474287703456819140296736),(1132,65289927052778482837356623),(1133,128107534688406),(1134,1121530462130938039),(1135,3579091739248066830368),(1136,4722803380417381130272),(1137,4722915973707069898807),(1138,133603213631627),(1139,133605831123122),(1140,4464548950739855573017),(1141,103366643826845),(1142,12617998490),(1143,120956816359563),(1144,106114483200145),(1145,8117522241875204046988),(1146,123708816728209),(1147,4722915988550946635831),(1148,98967590600750),(1149,133603012305043),(1150,1139540462862344379),(1151,133604220297363),(1152,1094493471136465043),(1153,7121276479000144085136),(1154,828762948696940713),(1155,35666890743346460969328665),(1156,1067423488015138896),(1157,100615448510510),(1158,1094477526137757862),(1159,9335169527061367455956),(1160,10067517575),(1161,106115490046105),(1162,4612231017211802476632),(1163,1121529911972421813),(1164,851282596369686674),(1165,7785057475544413298710),(1166,1094477525197996179),(1167,4722897970853902270523),(1168,8117544759873340907660),(1169,1013416031312617616),(1170,118211594018951),(1171,3579091739248066830365),(1172,972895730502123655),(1173,118761685926041),(1174,9335169527061367455961),(1175,139101174366365),(1176,7379494858986439647366),(1177,75264044959202359117283497),(1178,1121502422705299632),(1179,120960574505107),(1180,103916332474506),(1181,1094492920508293259),(1182,1094493471136735385),(1183,842273746773524627),(1184,1532054),(1185,14765482123),(1186,534854176828931903333271257224),(1187,38689795628729638756933664),(1188,1139516821147566234),(1189,8929061901822569136274),(1190,133605428011155),(1191,1135043461982617789),(1192,1121521666105204940),(1193,1089975025887764626),(1194,8929066404872709161106),(1195,8412683688093364576391),(1196,76473265971754315493507227),(1197,9335115471767922434203),(1198,9298276039463032791218),(1199,4464621029226963197977),(1200,9335119975917305544858),(1201,136902151110809),(1202,1117015867252736089),(1203,86321931640974),(1204,1121523865061171353),(1205,15101198493),(1206,1139547610493149365),(1207,139102986395821),(1208,1139547609687875765),(1209,12282183827),(1210,8929070911221921120426),(1211,139104462938299),(1212,76171514204266814009647305),(1213,16980386008),(1214,134706416558269),(1215,139102986281117),(1216,76171514204266814009671880),(1217,9187568545176607203542),(1218,9187568545176607203530),(1219,76171477315281164759933111),(1220,1117015863091200046),(1221,1139547609419415733),(1222,136904298659993),(1223,123153960378464),(1224,1139547610225058000),(1225,1139544311153000629),(1226,134703127953589),(1227,1094478076094898330),(1228,15101264085),(1229,76171514204262965718819000),(1230,1163403),(1231,1187979),(1232,1121523863249158325),(1233,8929061902373466046630),(1234,139104060448956),(1235,61056436064227560790884384),(1236,1094492917286953099),(1237,38689795484596856615600145),(1238,4353868498392762753046),(1239,136902151110825),(1240,819740352722198582),(1241,105563317329944),(1242,837769594638655542),(1243,38689795484596856615723040),(1244,1026944424931295389),(1245,102816485294234),(1246,106114684625049),(1247,103366643761309),(1248,133605831155925),(1249,14765605011),(1250,106114214731921),(1251,106115490029721),(1252,106115221594269),(1253,7121294492848293650486),(1254,7895909072372920229905),(1255,4538408002222931247184),(1256,73450582312183234219262006),(1257,1026944424327389329),(1258,103366643761299),(1259,66498447057536491931697290),(1260,869296444452053046),(1261,1103514961828012178),(1262,1139540463399272636),(1263,74961665533974911864406064),(1264,3505174140419878133785),(1265,2914864813214439620625),(1266,8265109701964690702432),(1267,98416425255046),(1268,8966135548799832473746),(1269,73146911988722181250105483),(1270,1761427),(1271,118211594076303),(1272,118211594076294),(1273,118207567519878),(1274,133605831139506),(1275,8966135551548611543186),(1276,124258572648602),(1277,864793943195304000),(1278,38689205319407381053177873),(1279,138554371711148),(1280,508942495175229454),(1281,8929061901821495361679),(1282,136905573728423),(1283,14161174670),(1284,16980197533),(1285,84122774093878),(1286,73147908202978552159813771),(1287,963870386017198219),(1288,3505174140969902538784),(1289,101167352037514),(1290,1089992620221554834),(1291,8264830478787793731680),(1292,38688024583653881232490513),(1293,10537255051),(1294,4722875446807444717585),(1295,12282282131),(1296,102816753819818),(1297,963875878675734592),(1298,1008891537675518010),(1299,14429905030),(1300,133605092409487),(1301,1139544861244334261),(1302,14429692051),(1303,837754752641056826),(1304,1013422628717961364),(1305,1094492917018550406),(1306,864790096045735999),(1307,968374534997680271),(1308,4501537040870077489214),(1309,14765236363),(1310,1139547611231781052),(1311,9298276039463032750258),(1312,139100771664029),(1313,1139516821147680944),(1314,1139547610761617589),(1315,1121523865061089449),(1316,120960373448861),(1317,1121502422369714342),(1318,6899906527521399718022),(1319,9150422813659485626426),(1320,623997044361371742119478616244),(1321,1499283),(1322,752166015937077318),(1323,963853889651286094),(1324,106115154444457),(1325,14295900304),(1326,4722875449006535221265),(1327,128107601912018),(1328,136902151209113),(1329,31133418919791602168225814),(1330,1121522216330772632),(1331,14094123101),(1332,819717261098623030),(1333,100062068351030),(1334,508963939007725616),(1335,7121262966551994310710),(1336,125359426347162),(1337,1026944424528707788),(1338,68917073707745064103805096),(1339,3578961118364252373021),(1340,1026944424931434711),(1341,8154438261760695328822),(1342,562985691509030944),(1343,10268844167),(1344,4612235521359776063548),(1345,292760367212609550),(1346,4353895520541424107599),(1347,4464548966684519170080),(1348,508942495779250208),(1349,4612235521359776063517),(1350,623977999351971760929585446941),(1351,1139516820879220912),(1352,1134986279256858705),(1353,702640713217220636),(1354,869298094457921712),(1355,75264635309063060177035447),(1356,4612231017210392829981),(1357,12214788183),(1358,1094478076094898349),(1359,8929061900174174257319),(1360,136902151168176),(1361,138546787311687),(1362,101167351849095),(1363,12282208403),(1364,5571448188348534546502),(1365,68915413320611904489668742),(1366,1135043461781430389),(1367,124806650757288),(1368,4722875442959758254112),(1369,7084252339176946802713),(1370,824252750187544710),(1371,8412557571359201657000),(1372,869295895300432048),(1373,1135043453861634153),(1374,12282183833),(1375,12282208409),(1376,68915413320611904489603206),(1377,8412526040113757872262),(1378,1135040155125457008),(1379,9150404784419448447030),(1380,133605160050823),(1381,1094478076094898346),(1382,1094477526137757831),(1383,68915671629080378624761991),(1384,133605092352135),(1385,9335016377732847435862),(1386,4722875446807444709393),(1387,4464634545523806363673),(1388,8302007716804031750297),(1389,1139513522210095258),(1390,100065759191064),(1391,14497218655),(1392,824242304827080728),(1393,810742502202212376),(1394,1026919682631098536),(1395,623995229164649726271867469996),(1396,98967590600782),(1397,100060793004071),(1398,12483018798),(1399,1139547611231748280),(1400,73148424792893906021417169),(1401,102266795712559),(1402,1089933785140699151),(1403,133048893849655),(1404,468430990793433135),(1405,4501550554417738793022),(1406,1008905284121591904),(1407,684626314707345437),(1408,517946396499173414),(1409,564555065922452710034360025104),(1410,98967590600806),(1411,75264635291046463315312792),(1412,1094500068206264470),(1413,133606300901577),(1414,133605092892873),(1415,57126467852216594332057647),(1416,770149624362426406),(1417,299617156619161784526542594073),(1418,10335936647),(1419,16711983320),(1420,105562780344367),(1421,76164724991707386453884976),(1422,16644055105),(1423,8302030247994227081244),(1424,9150688561780017922200),(1425,106115489964177),(1426,3800452665383265624078),(1427,7895913608963064643670),(1428,12617998493),(1429,12953542813),(1430,4722659249834733010976),(1431,576527830432333883),(1432,576529479699775547),(1433,8412728726288996737169),(1434,1026944424595398801),(1435,1026944420635943057),(1436,7896075762190894997590),(1437,15369650290),(1438,5313238807313277190176),(1439,1121529912375124149),(1440,4612235490020875804698),(1441,1026944424864219289),(1442,9150404794861318774800),(1445,576525631207751739),(1446,1008876693194956859),(1447,1026944424863801489),(1448,1139547611231649980),(1449,1139531664621772981),(1450,1089988765822926907),(1452,4612194960923368480800),(1454,136902151209141),(1455,1286294),(1456,117659958960214),(1457,1121521666642018508),(1458,1121521666642018461),(1459,963817602948653095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570766,get4 s2570766 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570766 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154a1e0c13903ed 0x1bf25a3c60f00b2 0x19da5a4c76f0516 0x20e25abc59d04ba) (w 0x29f431f4b5b858a 0x2a0e0bb8a8296d3 0x3925b5c5170a7d 0x13c08740e581d2)) (q (w 0xa5c29f8b5696db 0x1c0068b028a7f 0x19dc26786049607 0x2dbe268863a96af) (w 0x18125b6c27d16d9 0x4325b8c6771112 0xf0204cc09904f6 0x126c31d43c1827a))) (q (q (w 0x2dd612a854896e7 0x131a218c43108cd 0x4cc2a44495892a 0x147c3264b778256) (w 0x121c2634427884e 0xdec25d451f8446 0x92a5bcc517040a 0x18408a4b7b8386)) (q (w 0x14e45bec0a9022b 0x2e06343810a96ff 0x150254dca9b16c1 0x2d860058007001a) (w 0x22423ccc12b0f31 0x19b213dc27d04f6 0x1dde3bb8647094a 0x21ea5c1c28b0531)))) (q (q (q (w 0x3429c487b81be 0x164a5c2c00b000e 0xc4c4994b878256 0x24ce24384c48627) (w 0x17e25c4c6af0a05 0x61c5724b8b89a2 0x129c25185ee971b 0x2e3c57b85f2971f)) (q (w 0x180c1f9855095ef 0x181425b86089723 0xdec45844b78c06 0x9cc5574b93858a) (w 0x142433b4b9584ee 0x9cc4e34b978a26 0x2e6e05581fa9733 0x22e605989451171))) (q (q (w 0x25160a5814f0369 0x2bce2c48af315d9 0x170a5cec8890ced 0x19ea5cfc891099e) (w 0x181a5d0c4d1099e 0x2e865d0860b099a 0x2c8a5d1c2ef0285 0x19845c24ba584c2)) (q (w 0x2e9e162866a970b 0x2ea62ba83830c79 0x227a5d5c3830c11 0x4bc2ab4bad95ca) (w 0x156c5814baf8aee 0x159c09785489607 0x4945b04aff95fe 0x9dc5914bb195c6))))) (q (q (q (q (w 0x2eae5d5856e9767 0x2ed62c983cf0c7d 0x2ede2c2837d0c9d 0x29425dcc1b3135d) (w 0x52c0b1816f121a 0xc5c3494bbb8426 0xfe41ff84011752 0x193c25486708d27)) (q (w 0x15d409285929753 0x2efe42d83b6977b 0x2f062bf81250b39 0x2ec457181250b31) (w 0x2f0e0d189a29763 0x42408783590135 0xd663ec86a2821f 0x1d5214fc1b1053d))) (q (q (w 0x10d41d34bc58d46 0x2f1e577873f1382 0x22448e844910ad 0x98454e4bc990e2) (w 0xdcc01089f0953b 0xd5c1dc4bcb83f6 0x257423c8447092e 0x83c3518ae686af)) (q (w 0xa7e13a829e892f 0xa7c15182711555 0x180c24e8608853f 0x2b9e1078ae69557) (w 0x2f3605c80c1027d 0x2efe2e18bbf0a99 0x2f3e24d849d0cd9 0x15825e8c4a30cf1)))) (q (q (q (w 0x19ca5e9c63b0632 0x2ed25eac67710b6 0x2ed61ff8403062e 0x21c44a580210f51) (w 0x2f3c5e8866e97af 0x2e144a38ae8979f 0x2f565ea867497a3 0x19d25eccbcf0a05)) (q (w 0x2dcc31e4bdb8936 0x2f76251866a96e7 0x2f7e31b84a30c75 0x2b025f0c3371795) (w 0x1f3a560c00b000e 0x9dc29047cf84e6 0x2f8e42986048a43 0xdbc1b982d3075d))) (q (q (w 0x2f962418a04875f 0x14823e7c7cf03a1 0x76613b845b03b2 0x21c41098acd0275) (w 0x11243da885715ca 0x92c0238739153a 0x11261328acb038e 0x15d23dac49d1471)) (q (w 0x64c0da4857862e 0x2fa65d0850297cf 0x268a218c43108c9 0x19c2232c7791186) (w 0x19dc33e863f0f5a 0x12744444beb899e 0x2fb601087749113 0x1fac0d982010505)))))) (q (q (q (q (q (w 0x268a100c2a3054e 0x17f254fc8a9153e 0x28543fd4bef96aa 0x13342e14bf19286) (w 0x2d862cc8b6097e7 0x19725fac3b51021 0x2fc5f04bf7893a 0x2a441e78a9297c3)) (q (w 0x182410c86049523 0x86604b856f0aa2 0x2fe62bf837d0c91 0x284c06f845f0235) (w 0xa8c13a84c508de 0x46c022876c88df 0xea41728a1301be 0x5b419282cb08de))) (q (q (w 0x2fc05d8899029a 0x5bc1fc816303f6 0x1922172c455054e 0x1652192c66b0952) (w 0x17ea1d4c59b0952 0x2cf2237c5fd1722 0xea25c8c2e515fe 0xdf42fe43a98d6a)) (q (w 0xea428146b58ade 0x2e445db86b5099e 0xb945f0849315fe 0xb9404b846e85cb) (w 0x221c54942e597c2 0x1d7c33b43a98806 0x25941d4c3a90aca 0x1ad657f83f908df)))) (q (q (q (w 0x2fa20c1c7c30305 0x27242328219179e 0x251455c421985ca 0x2e845ec84650f46) (w 0x1812172c21905ca 0x182c2a8858d0e5a 0x86610c82e5012e 0x37c172caa50781)) (q (w 0xea2232c119023a 0x2ec1e043a995fe 0x148c232c8fb08ca 0x2ec48842018402) (w 0x1cb44cf83c08e5b 0xf3c399475f911a 0x14dc37d85410a86 0x8663af82188f47))) (q (q (w 0x1bec2a082590f45 0x2fc08e475f8dfe 0x28e45de47a3946e 0x1041724a939782) (w 0x2a9c0558119023a 0xa9c00a870085cb 0x5605582e50546 0x2d0255cc8fb0781)) (q (w 0x1bfc37d8541036e 0x10406d888d03f2 0xb945d08119023a 0x10400a8a7f1572) (w 0x8640558119023a 0x4fc0f8895c802b 0x2a9c00a821716be 0x43c13a8ae68433))))) (q (q (q (q (w 0x46408d81f10076 0x2a9c10a820f01be 0x257605d8b5e85cb 0x86600a82e50432) (w 0x8541fc89650752 0x11ba172c015042e 0x2bfc10b83f9017e 0xea600a82150432)) (q (w 0x1d44237c1c91045 0x1dcc5844ab98752 0xb945a0c33701ea 0x2702172cab90752) (w 0xcdc56483af0b4a 0xb9435a80bb07f2 0x86400a8217042a 0x143ba8a1e8433))) (q (q (w 0xea6568875085cb 0x1c3c1098145092d 0x1696396899f14a6 0x1c403b82dd006d) (w 0x1c3e59786fe80ef 0x86600a85a50431 0x1bfc37d809710b5 0x18222d2c5370a86)) (q (w 0x15bc30586070f02 0x25c5df4781812e 0xec08782751122 0x2a9c2d280df0236) (w 0x2ae6501811c943f 0x287a5c8c0bf05ca 0x83c5c886b512ba 0x541098217042a)))) (q (q (q (w 0x1cb450f46b58432 0x1dc0d88bbe92bb 0x1d7c02f811b007a 0x25743c0872d14a6) (w 0x86410782130d6a 0x540ff8215042e 0x158c02c863c802b 0x1de57a8560807b)) (q (w 0x1e92035c01100d5 0x2ac5704219815a 0x9ee137827a8d6b 0x7623afc3f71649) (w 0x22c45741d9829e 0x1460a780508f03 0xc523d2c22515b1 0x1434248431587ea))) (q (q (w 0x1246145868c87eb 0x2fc2346c4a116f1 0xadc4bc48af8012 0x1e7e250879e92bb) (w 0xbd24bcc0971635 0xa443e542f58832 0x287e14582948f97 0x6e23dbc2890f6d)) (q (w 0x127425d4135826a 0x294610b8a508373 0x230a56cc3b50499 0x25c38c48c38ef2) (w 0x10c628284308e33 0x7aa570c50115e5 0x143c18a41eb812e 0x2bce4578ba0862b))))))) (q (q (q (q (q (q (w 0x228a4aec2d912b9 0x12a45ad48a38a2a 0x29de04b8a7695eb 0x2562288c5110f6d) (w 0x144c3d647b788b2 0x25660228a0c8f5b 0x22cc55ac0bb1569 0x4644b9801712b2)) (q (w 0x54459c0f70236 0x2c6e15882a692b3 0x15a2592c01512b2 0x2b9a5adc541024a) (w 0x2c944ac81c7153a 0x250400a4959802a 0x2b9200ac959017e 0x1a8c5d6418d831a))) (q (q (w 0x84c107832b12b3 0x99439c82a3118e 0x2ac034432b802a 0x1a6153837512ca) (w 0x7d404181030f9d 0x2bfc39280ab0232 0x22140d9816302da 0x1f3e1518273054e)) (q (w 0x2a762a8812f0add 0x7645e881b31679 0x9cc1fc8069054e 0xeda592c0150546) (w 0x1f3c5bcc8911696 0xcac1518273164a 0x1f3e00a81d9084e 0x1f3c109820f16f1)))) (q (q (q (w 0x109c195801503b2 0x9cc4a28a948f9f 0x268c0b18a9e952b 0x231c1538273164b) (w 0x5419587cf042e 0x259410a80688657 0x1f3e0d98a5880d3 0x2e6a146c20f0519)) (q (w 0xa9c22a8aff02c6 0x22b44bf4a59910a 0x2bfc13c82a5036a 0x2cf452c8213042a) (w 0xfe400a80690926 0x2ec40d0892e915b 0xf0429a82150f5a 0x2ba418b8403133e))) (q (q (w 0x1f3c2a68b8505ca 0x1a4456872d1766 0x1eb600a828d07f2 0x1eb410b80a7054d) (w 0x240a195c0150656 0xa8c1528193146e 0xa3413286ad0e62 0x280c109888c8f5b)) (q (w 0x22b605f811d1722 0x1eb605f811d0f5a 0x1044468aa50ea1 0x240e05f8119023a) (w 0x46408e80410751 0x1eb41d4c2e5017e 0x240c10b89030426 0x277a00ac0150656))))) (q (q (q (q (w 0x1a06340832b850e 0x1eb630182c50bf5 0x24be2b084d10aa1 0x16044bfc4d10add) (w 0x28de02c875e93bf 0x195432c80690969 0x196432b865b0902 0x16d2034c0150ca6)) (q (w 0x83c3cb4a598a46 0x1f9e55d87e6967b 0xc8c20688970755 0x23bc0a148978f1e) (w 0x102440583ab06aa 0x7440fa80bb07ae 0x25140b18283154e 0xa8c1538455031e))) (q (q (w 0x74645980691246 0x5120facb2f0c09 0x4644b98b91802e 0x20441da82ef0236) (w 0x2e6e0da8be7030e 0xb9408d8b910231 0x65c22783b505de 0x2e6c152878d0312)) (q (w 0x248c44b880b07ae 0x84c20988b300d2 0x294c2d2406983a2 0x1a4459872d133e) (w 0x746020806280d3 0x4461f281110811 0xb96130825f076d 0x1fc41dacaf10815)))) (q (q (q (w 0x1696437840c87cb 0x2c00681391495 0x97c5dd8359000e 0x63c10b8779095e) (w 0x52c0b78a508017 0x1c006829e9247 0x22a214fc2831346 0x115414f8a5183ae)) (q (w 0x231c005818f0ef2 0x1a410b82a71246 0x195c5a585fe80d3 0x74408c429f802a) (w 0x202c44b41d1823a 0x109c14f889787aa 0x1a415182650f9e 0xa7c153816d0ec6))) (q (q (w 0x1a421382a304ca 0xa8c132827716f2 0xa7e2138069051a 0x116c0c68ab7113d) (w 0x17fa0c6c7390d5a 0x1ab62138657169a 0xf5420487c909cd 0xa7c109818d0d5a)) (q (w 0x1ab6034828d002a 0x1ab4132827716f1 0x1a4146829f0426 0x58c560429f884e) (w 0xa9c13282771346 0xa7c10b8779118e 0x2b9a034c069051a 0xa7e0e38acb030e)))))) (q (q (q (q (q (w 0x170c5c287d11121 0x1b842fd46ad841e 0x182430285510c06 0x1d7a44fc0970dc3) (w 0x287431f49238636 0x133c55bc5651576 0x227c3708b9d0a06 0xa7c0d086ad0362)) (q (w 0x1a442182a50546 0x1acc3e846ad8d66 0x1f3c3708ab71087 0x1a4356829d0562) (w 0x1b8404b8b9d0342 0xa7415881a10f9e 0x1b8603486b30d5a 0xac4370820108a9))) (q (q (w 0x8063568069053a 0xac60e3826115cd 0x182452786cb0c05 0x1612365c6b30bfa) (w 0x1acc421864f0fce 0x1b843e8867c8dc3 0xac410a81ff0d96 0x1acc3568201054e)) (q (w 0x2cc430246cb80d2 0xac435986cb0cee 0x1ab40348201054e 0x2bf40d886808403) (w 0xf5438446818caa 0xcae19586548d5b 0x1f1419184730f6d 0xf545d183bf0816)))) (q (q (q (w 0x225c3d280af0742 0x58c44c81c90656 0x84c3e782a70342 0x1a400a8149029a) (w 0x1ab40da40af8402 0x1b2e1ea840a8657 0x2134210848914ea 0xa94340832b0362)) (q (w 0x804034828d002a 0xf5438d432b815e 0x1054400844e8913 0x1a8c473847709ba) (w 0x2e5457e848915ca 0x54057832b04ee 0x1a6100828d00d2 0x17fa057c1c50279))) (q (q (w 0x2b5a100c5fd06f6 0x173c2eb856b0902 0x176c2ec85dd0bbe 0x17f624085848657) (w 0x2bb412f826111f1 0x1a8e03484388d03 0xf92195c0690655 0x1a6434087a50742)) (q (w 0xa8c35180690baa 0x362195c32b042a 0xa921f2c40d0b7a 0x2c6a14fc2a3053e) (w 0x1a4576829f0562 0x133433b429f8656 0xcae07b88ec8563 0x16f614f80bf1281))))) (q (q (q (q (w 0x63c0b18a510505 0x16f415182a71786 0x12da2eac29f17c2 0x2f3c0ff86070902) (w 0x2f3c3e885d50b7a 0x16f45d08bcf03ea 0x182c193867a83eb 0x7d62de81f50ce2)) (q (w 0xd5c3f981f1100d 0xd5e30085ff066e 0x12de26786a10ca5 0xcdc3f988051141) (w 0x197434cc8a50d03 0xd5c25b87d1093a 0x5414f85d50b5e 0x1a8e2de81f515da))) (q (q (w 0x1b8633588890c09 0xa7c2ea85af0d46 0x1a6432d45d58b7a 0x2bb400a85d50cd2) (w 0x7d62de829f03ea 0xa8c15382711649 0x1a822eac5bd03ea 0x2f3c59786030b5e)) (q (w 0x175414f85bd1742 0x1a8e24e87d08bab 0x205225bc4b70bfd 0x74404d801b1462) (w 0x44405f8aa7023a 0x9d447882a50322 0xd5c351865d160a 0x8541078aed002a)))) (q (q (q (w 0x12dc370829f0426 0xa7c0fa89030b5e 0x16f42ea8aed002a 0x6cc50e85648223) (w 0x1fac13881a10b86 0x28720c8c2a3054e 0x23c415285650342 0x644109849704ea)) (q (w 0x19a433b8abb0c7e 0x4460fa85d50222 0x1824267809717b1 0x646088867d0b7a) (w 0x196414f86670d31 0x16f40c88aed002a 0xcdc1dc41118222 0x274c40287fe8323))) (q (q (w 0x83c4e441d1863e 0xa8c109818c83eb 0x11240888265167a 0x22b4034418d8222) (w 0x22a210ac18d15da 0x2f84034429f920a 0xd5e10a818d15da 0x8541ab82130751)) (q (w 0x1a60c68aed00d2 0x1cd42a6837b15f9 0x224426883b6831b 0xd5e2688602842b) (w 0x134432b43a98cda 0x13841df44498bfe 0x12de2688604892f 0xdec32a45bd8ce6)))))))) (q (q (q (q (q (q (q (w 0x18222eac6750c92 0x1f9e33c869989a2 0x1f9c1bd8b550401 0x16bc48142018892) (w 0x1d3e05c874e8b5f 0x2a223ffc3170ebd 0x14e42b48801841a 0x1cbc2a948078dfa)) (q (w 0x262240ac28b0c32 0xfe440a85c9041a 0x59c3ba48159366 0x187c48a861a82cf) (w 0x222609785529087 0x186244bc0ef12e5 0x2fa2421c6171086 0x1acc03488b30d5e))) (q (q (w 0x17e4098856e9133 0x2d43bf8714913f 0x1a44728b4911f6 0x1fb438a48ad9132) (w 0x239440348b3838e 0x22b401c88b31792 0x161a456c89900d2 0x1814301856f041a)) (q (w 0x161e03480970bf2 0x2594473c2ef134d 0x3ac5da48f987f2 0x2dc447c83f912ca) (w 0x23e635988ad0b0e 0x2ed246bc33d11ad 0x23e440388d701ce 0x161c0348aed16e2)))) (q (q (q (w 0xfe44b28899115a 0x4c437e45878d66 0x22cc05a88e50d6a 0xf0c04f891a915b) (w 0x1acc07a82ef11aa 0x1a40cf83f912ca 0x1c3c26786fa91af 0x227c35988d7104a)) (q (w 0x1a42c38899115a 0x20444fc815c8b0f 0x104c07d82ef0302 0x71405c882282bb) (w 0x161e51385868e1f 0x2ac436873d1691 0x14d448a86fa9133 0x1dfc49f48ad8a6e))) (q (q (w 0x574456477b8ef6 0x296052877a8eff 0x206a3bdc5870efe 0xffc2ce83c501d2) (w 0x148c2af40e9910e 0x3a409581330b3a 0x2943bd85390cee 0x3a603488430b0e)) (q (w 0x1d423bdc7dd0495 0x2940ae86ef0166 0x3a6074837b0b0e 0x239409f89870781) (w 0x2962c380e9014a 0x2e845e780691711 0x1a8c2fc40e9814a 0x19c20aec6170c3e))))) (q (q (q (q (w 0x140c555849d03d2 0x14d20f4c06902ba 0x166c2ae88250a46 0x7a409581330d42) (w 0x7a6576806902ba 0x180c1fa84d711bd 0x2fac30544d7899e 0x2bb40ae81ab09ae)) (q (w 0x29403486af03d2 0x163437b8abc89af 0x133c55f85a28d47 0x7a426b812b0d46) (w 0x161c05286af02ba 0x1a8430b415d80d2 0x135e291853883d3 0x1abc0ae86e10ced))) (q (q (w 0x67a0aec0a500d2 0x5741ba837b127a 0x1a42c380a501d2 0x7143f6893e814b) (w 0x47c02f8b4901d3 0x1844531860e82bb 0x20540ae809f017e 0x57603489fb0c2e)) (q (w 0x46c2a9805f1691 0x27ec0ae812f104a 0x183a0aec0691366 0x2af40ae4587928e) (w 0x18420aec06913f6 0x1a40ae837b0b5e 0x13fc43989b282bb 0xa2c2eb842f00d2)))) (q (q (q (w 0x175e034889902ba 0xa2c2eb85af0ef9 0x1a435783f902ba 0x186414585d882bb) (w 0x161a0aec06902ba 0x20422ebc5710706 0x9bc47645d992c2 0x175c092858f13f6)) (q (w 0x27ec55e45d78ae2 0x175e05280690bae 0x2a24397820d0a8d 0x237c1e289428d47) (w 0x7143bd46e18bae 0x6ac03486e1100e 0x1b860ae80390bae 0x1b8407d80f9100d))) (q (q (w 0x1b860ae803900d2 0x21b41fc80bf12c9 0xe0c4b2870f0ad2 0x2ca2370c3f90dc2) (w 0x4c42b386f784de 0x175c05286e10256 0x241778a0c8dc3 0x2cc3bec87f0ef7)) (q (w 0xbb41c5477f8dc2 0xf1419683bf1172 0x2c4452088df1796 0x55c3ba8167029a) (w 0x2a240ff877b03f6 0x1dfc45980390356 0x2940ae85d70dc2 0x92c0e2813a82cf)))))) (q (q (q (q (q (w 0xbb63ee81c5849a 0xe42eb81ab02ce 0xefa0b3c0f702ba 0x47c02280430bb2) (w 0x1b8405280ab1166 0x16c605985b08bb3 0x175c0d585d905d9 0x2932176c15d0072)) (q (w 0xdec17680fb0b62 0x1b820b3c6e102ce 0x3842a042ed957a 0xbb407985d981de) (w 0x59e2eb81670256 0xbb608c80bf0ef9 0x94c474873d0afd 0x5741768539038a))) (q (q (w 0xbb60b380690c32 0xbb407d80f90a71 0x288c458416782ce 0x2fc0cf809f0c1e) (w 0x249c1e2881a85db 0x148c544820d0ace 0x1acc4b282ed0d46 0xe41fc8069017e)) (q (w 0x239a176c16702ba 0xbb4059819f06f6 0x119a059c16700d2 0xbb60d585030962) (w 0x67c584891f0c35 0x17e424e858706f6 0x164a258c6150c2e 0xefc1e283e1124e)))) (q (q (q (w 0x6ac233831705de 0x2dbc2fd45d7885e 0xdc419b8bd68d47 0xdd41bd819f06de) (w 0x18da2ebc0390bae 0xc5c17646e18982 0xcdc336863709a2 0xdd41bd819f06de)) (q (w 0x12c42eb86030dc2 0xe405280690166 0x151a052c16702ba 0x4cc0988abd105a) (w 0xbb644485708167 0x2940598abd105a 0x25cc37e40a580d2 0x462059c0a500d2))) (q (q (w 0xe4544820d0d6a 0x12c60ae80b3014a 0x4c44b98abd0ad1 0x29605280b30962) (w 0x15c2059c3170c1d 0xdec1c1819f127a 0x134430d858706ea 0x67a0f4c5f903d2)) (q (w 0x12c61ba837b06de 0x163c05581250ae1 0x7a402080df023a 0x161e07886fc83d3) (w 0x3d405241e983d2 0x23c04488228baf 0x29435085350d6b 0x1dc23bac5d702ba))))) (q (q (q (q (w 0x10bc233831701e2 0x1b8601c86e10356 0x16c604485b10ad1 0xcdc37f84d10a6d) (w 0x67c2d884b10122 0x1dd4370837b0706 0x59c05281e90bae 0x159a258c06902ba)) (q (w 0x10408e80df0156 0x38c07885408b63 0x12c409581310b62 0x57403480a503d2) (w 0x175444140a582ce 0x19cc17787ef077e 0x5741fc86a109a2 0x29433581670c0a))) (q (q (w 0x111c1e141e981ea 0x19cc0e4833d08fa 0x14e430286a109a2 0x95435288628963) (w 0x23c04480e70b3a 0x5740f485390962 0x59c30280690c32 0x135a0aec0a50cd6)) (q (w 0x4cc2ce855f154e 0x29430c815d0256 0x13442fd40a580d2 0x59e1f083bc82bb) (w 0x140a0f4c0f50e3d 0x1a430e85dd0516 0x1acc4098bce8963 0x11ba26bc0a50962)))) (q (q (q (w 0x12c43598bcf0172 0x12c605284d70a86 0x168453b81ab0bb9 0xbbc33e83bf07c2) (w 0x18743be8609099e 0x94c4db85dc89af 0x12c426b84fb038a 0x29433a80690c3a)) (q (w 0xf14420863c838b 0x7143f3833d077a 0x29433a84d70a86 0x250a0e2c4b100d2) (w 0x1f9a22bc63d08ae 0x1f9a22bc4571026 0x150c05c870f1612 0x199c25881c508ae))) (q (q (w 0x3ec0e2c0a50cea 0x25c4db867488af 0x3ac2ee85a104aa 0x29430e84570c12) (w 0x150a075c1c500d2 0x71405280eb0d6a 0x716291854281d7 0x4cc2d08563154e)) (q (w 0x29430e80eb0256 0x288c30740a580d2 0x2a8c26787ac81d7 0xca41e283b888af) (w 0x23c048847c8963 0x16c6267863e89af 0x175e09981310a8d 0x27ec079812b0bb1))))))) (q (q (q (q (q (q (w 0x177609585408bb3 0x2ddc2c781290aa5 0x1a9605c8b088d43 0x94c3b383d516a1) (w 0xa3a35ac70b1422 0x1455c428f8fc2 0x49c35a46e18176 0x164c2fd85550d9a)) (q (w 0x1b41b3819f07ee 0x3dc39680e30dc2 0x260445a89dc8d6b 0x252a370c70b057e) (w 0x90c0fe470f800a 0xb1c58b86e10e1e 0x2b241b8832d0042 0x1ad4060838f06de))) (q (q (w 0x2ec08c42438e16 0x2842121c2430d6b 0x49c1b3872d02be 0xfdc2c985fb04aa) (w 0x1b7c0368367033e 0x2ec08c80e30e5a 0x28420afc0bb1282 0xcb44ab46e18ece)) (q (w 0x1c2c402801f06e2 0x182c3de85a28e1f 0x1fcc3b9870e8e3f 0x1a7a3bac70b066e) (w 0x156c31a869f885e 0x90c333865d0cc2 0x90e396806d06ce 0x1c3c42a80f71571)))) (q (q (q (w 0x1dd4002870b0486 0x14f20afc15f0182 0x2a342c642438566 0xfdc3b8453d89f2) (w 0x2a022adc15f05fa 0x2da42fd470f8ece 0x67c0d7812d07ee 0x21fc36f83d5102e)) (q (w 0xbbc07a882d077e 0x1c2c05a80ab0ab6 0x11ba2adc06d06ce 0x235441d446f82be) (w 0x57c386855b08de 0x14f6387853c88df 0x1fcc40280bf06dd 0x11bc19b87730e16))) (q (q (w 0x156e21a8a4688df 0xa5c2a28b750aa1 0x2407d8a0c8a8b 0xefc1e8833e8e1f) (w 0x2c5a3bac70b0786 0x13e429e477b871e 0x1dfe07889368a7b 0xbee15c82fb05d1)) (q (w 0x18f234ec69d0ae9 0x8ca3d6c64d07ee 0x4f41e081fd0156 0x8ce0a381430272) (w 0x1a761fb869d0c79 0x57c529899d1075 0x1ef402287748f7b 0x57c529883b01ea))))) (q (q (q (q (w 0x57e0af8a2708de 0x1512237c95d0645 0x1c2a2a2c50109e6 0x2e44f947758816) (w 0x1ef619c87d48173 0xe3c40283011259 0x12e23f3c4090fbb 0xafa25cc4fd09e6)) (q (w 0x13f61c7838d0cce 0x182a3f6c12310c5 0x94c3b3825d0656 0x205609385469027) (w 0x1fb240dc0bd1221 0xcdc3f947ed84ba 0x1c6c4478825900a 0x48c3c14843870e))) (q (q (w 0x21b610485010f07 0x21ce0af8a7b0bcd 0x140433487ed0b31 0xf5c1ea87f10fdb) (w 0x1b41b3487f8e16 0x205c104887f1107 0xe1c1e984fd0722 0x2b7c3ba88730e16)) (q (w 0x21ce1d981188eeb 0x102a34ec1af0d39 0x222641b887f8e26 0x18fa3bac7750e16) (w 0x4b42a4489987ee 0x51c51f48ad8246 0x2dc48048b3827a 0x22ce09f88b2916b)))) (q (q (q (w 0x15fa40ac8150acd 0x22ca45cc55f025a 0x226432748b3916a 0x16541fb85929133) (w 0x192c1fb863a91ab 0x1136226891c91af 0x2262473c0c313ce 0xf5c40b88d50f06)) (q (w 0x1034405838d07aa 0x1b437183670f42 0x1dd40af870b0a02 0x23e63d0829a8eeb) (w 0x57c2f483f70bcd 0x15d41fb85769203 0x5341168778920b 0xe3c444491182a6))) (q (q (w 0x1c2c3ba840d073e 0x13e627c8a8a8eeb 0x1bc4069817100d5 0x1c2c20280ad0dca) (w 0xe4420446f18eea 0x102438548898e16 0xf5c27c859c922b 0x1e3248dc70b078a)) (q (w 0x1e3615382a50f0a 0xf543898b0d12b9 0x1c2c1c78b170eea 0x247e33082be923b) (w 0x6621aec35d0bf5 0x1c3436f88ad0d3a 0x57c38989d3161a 0xf5c1e888170eea)))))) (q (q (q (q (q (w 0x1e6c41b469d8e16 0x1a7634e841b0842 0x19d433b8ac51235 0x246c45685449237) (w 0x1e8440b877513a6 0x1c2c1e883d702be 0x19a4556853c8a8b 0xf5c1e2869d0a8a)) (q (w 0x8241ae453d8e16 0x6643d688d707ee 0xd760af89011132 0x13e229ec53d1105) (w 0x1b4261836708fe 0x2354389877505b6 0x247441b889909f3 0xf14202853d07ae))) (q (q (w 0x22ca29ec7750e16 0xbbc3b988051592 0x1c2c0c8833705d6 0x1eb443689008a8b) (w 0x20dc208870a8d3b 0x1c340dd87068823 0xccc360847b081e 0xeac1a9863701e2)) (q (w 0xd9c48a86d71016 0x20dc480870b0d3a 0x226420888d50f5a 0x14f42a2819907ee) (w 0x14f42a2890502be 0x163440988628377 0x1c7c28086d10c12 0x38c1c389d3115a)))) (q (q (q (w 0x1dd438586d70812 0x1e840dd835d0a7a 0x21c04d435d82be 0x1fb4071810d077a) (w 0x54415e86670502 0xa4c3d0835d02a6 0xa06441853d02be 0x1c2c3d084b90811)) (q (w 0x220c0af85830902 0x6ec14085850b02 0xe3c20441bb8a7a 0x80c3c142818e16) (w 0x240403683670a02 0x2414140841111aa 0x6ec29e82811132 0xa063e687c08377))) (q (q (w 0x107441b84fd0985 0x12bc21082bb057a 0x3cc416435d8e16 0x2c3419b88a0883b) (w 0x283c47344818eea 0x46c20a80170902 0x1c2c202832b0232 0x12e607b877502be)) (q (w 0x20dc19986a71229 0x12e42a283bd077e 0x12e60dd877501ee 0x254c12881810275) (w 0x274c03144fd82be 0x13f400480b7106e 0xcac08c811b002e 0x3dc3ba870b07a2))))) (q (q (q (q (w 0x10241b481188a03 0xda607b83bd0e16 0x14041b488370dad 0x6ec38584b901ee) (w 0x12e61298a1e86d3 0x1c2c1e283d709f1 0x11c406544f986ba 0xefc225844704a2)) (q (w 0x120444c84f9077a 0x57c07b88551012 0x6ec385836906ba 0x3dc28086d68903) (w 0x6ec1b4835d0902 0xd7644481bb8e16 0xdb4081801b028d 0x46402083b30de2))) (q (q (w 0xe440568717023a 0xd760dd835d0e16 0xf5c46a81271705 0xefc34186df0e0e) (w 0x13cc07a899f05de 0xd7438683670e16 0x235409386e086d3 0x1a0c36f811901c6)) (q (w 0xd9c0dd8a7f0152 0x6641fb85fb00da 0x12061ae870d02be 0x95c24083690ee1) (w 0x17ec44c806d06ce 0x57c1ae819907ee 0x2721b4c1bb0e2e 0x120606880d703be)))) (q (q (q (w 0x11c414284c30f11 0x1b416d82dd01b2 0xf5c389810704a2 0x20ec4a187fb0302) (w 0x46443780a909fa 0x3dc195873d10aa 0x57c1ae883706d2 0x36638581bb0eea)) (q (w 0x36438587e70ee9 0x1dd458686808377 0x1c2c06c83d50e36 0x1b44f0836686bb) (w 0x6641fb85fb1202 0x104446a86d701ee 0x1c6c0af835d120a 0x1b638580d907aa))) (q (q (w 0xd763db81891021 0x3641ea871b0375 0x17ea0ddc06d0e16 0x8241fb80a103d6) (w 0x202407b87ad0332 0x235c3e684090dae 0x57c0dd8901120a 0x1c2c06c83d50e36)) (q (w 0x624227415f80da 0x13a423687b70377 0x1c7435383010486 0x102436b8a5b0646) (w 0x1dd40368b4f1016 0x1c2c06c83d50e36 0x222414083c680db 0xf5438d806d02be))))))))) (q (q (q (q (q (q (q (q (w 0x2052036c0d90e16 0x48c2c640d9915a 0x1b447b415f8ade 0xa06036850283d7) (w 0xd9e28685050ced 0xda600d801706e1 0xfde28285070ce9 0x1afc1b883690591)) (q (w 0x4cc2aa4411817e 0x2d72279c6330c1e 0x1b43e844f984e2 0xffe03683fe89fb) (w 0x279a280c1b300f5 0x1b44fe4503817a 0x15e409685588a7b 0x4c42da45458bae))) (q (q (w 0x1a0e0368b2e8baf 0x185a34ec06d10b9 0x103235fc61d093a 0x22c2e046d18642) (w 0x1b7e58b881e8b83 0x142e283850b0c31 0x1b8633584ab0be1 0x1bc61138821135d)) (q (w 0x21e21b3c3670cf9 0x127433547078262 0x1c3602c800e8e17 0x1c7e3ad8b1d0c31) (w 0x1a4a358c2c70d61 0x1c2c33a469380da 0x1d6e12a8b2c8e17 0x24a23b9cbf70ccd)))) (q (q (q (w 0x145c30c40c18182 0xbb430945178a26 0x12ac2f542ed8a8a 0x18f428686388eeb) (w 0x19bc286866a8f07 0x143418d85628f5b 0x1f9e1c687048fa3 0x18623f6cb870c1d)) (q (w 0x10742a346a98d52 0x204e09181270ad2 0x1504079882d1159 0x362409c8130ace) (w 0x204c05e811d00c2 0xa2c4db48138e62 0xd9e1fb8366902b 0xfde2ae81590a9d))) (q (q (w 0x1b9a40bc17100e1 0x1dd4329481f81c2 0x20860bb819a8eeb 0x1f8a3d0c7a1143d) (w 0x18e42f385750262 0x10023f1c6330c1e 0x14c430f440180da 0xd44450450b8a16)) (q (w 0x5642f8434b8696 0x263c32d43518cd6 0x1b457d4531972e 0x2b44f7811c906f) (w 0x154c58c89e29077 0x1fb63f6863290bb 0x21b62ce812b0ca9 0x29a414c8290b55))))) (q (q (q (q (w 0x2abc5e2487982d6 0x222609588409107 0x226625084a70cf1 0x22642f9849b0be9) (w 0xd7e036835e9133 0xff2201c06d0805 0x1b41b143fd80da 0xd96036836486c7)) (q (w 0xc2a1b0c06d06c1 0x1b4186430b80da 0xc260368308861b 0x237a187c06d061d) (w 0x1b439748ad80da 0x216e036885a8e5f 0xbca459c06d11c5 0x1b446c42f380da))) (q (q (w 0x14be036852e91ab 0xe2193c06d064d 0x1b443e403980da 0x235e0368a8690fb) (w 0x219a46cc06d15d9 0x1b400a486780da 0x237e0368bd4802b 0x1a2443c06d110d)) (q (w 0x1b4088406980da 0x29603680a48223 0x19ca036c06d134d 0x1fcc40448e38a26) (w 0x7060e0835891cf 0xd8a47bc32906bd 0x96430149018142 0xb9c18542598b36)))) (q (q (q (w 0x24561628362920b 0x170a48dc0550ebd 0x25d248ecb850a0e 0x249e52182650442) (w 0x8b2494c1ff12f1 0x1c4c204493783c2 0x24fe0f38af6927b 0x167a4a3c3d70811)) (q (w 0x63c1db495787ae 0x85c3e788c7054e 0x2606132800a92f3 0x24401080f71295) (w 0xdc436384110592 0x24fc2f980bf06de 0xe3c2068777071e 0xe2164cbcf0eee))) (q (q (w 0x13fc278861b002a 0xb2432b893f0be6 0x13fe46d84368823 0x24fc2f980bf0eed) (w 0x236e5e984028d8f 0x132416a816903f5 0x176c208851d06e2 0x1b1c3bb8bcf0ce6)) (q (w 0x100a0b4c93f0be6 0x18ec18b816906ea 0xb2432b84f10ce6 0x37453f853682d3) (w 0x167c2b0887b157a 0x4c409581330b02 0x195c20886c702d2 0x5a649f85f30592)))))) (q (q (q (q (q (w 0x29fc08c80dd0a6d 0x17c29b42c990f6 0xb242b0441180c2 0x1604095859f0266) (w 0x5a414042c98262 0x2e841778a088d8f 0x2a4291853690f7 0x167c2b082c90146)) (q (w 0x4c409581330b02 0x6843e5866c8593 0x5a441b867912c6 0x20dc595887a906f) (w 0x16040558ae10be6 0x158402a812f0bb6 0xb2430d85231436 0x2a40518536906f))) (q (q (w 0x1584208851a90f7 0x20dc43d8581025e 0x42403282a4927f 0x19ec5d0869c930f) (w 0x5a44c3826304f2 0x17cc08d85db0522 0x24fc04080b50112 0x21ec2c0812f0ac2)) (q (w 0xb26164861b106e 0x16042b0899f10f5 0xb242cf81250252 0x20de0d983b68593) (w 0x24fe112821f076d 0x10424c3c2c90231 0x167c094856101e2 0xb244c3811d01c6)))) (q (q (q (w 0x46406e84108593 0x20dc1534987823a 0x42241bc8f11392 0x181a4c4c065053a) (w 0x19ec131867309fa 0x2044c482a504f2 0x20dc0b481130822 0x20de28682808103)) (q (w 0x2064c380810a35 0x25ae164896b0cad 0x181a4c3ca491741 0x38c47949898d06) (w 0x195c40283870606 0x198c4b586870592 0x23bc07189d6931f 0x195c3c783ab06aa))) (q (q (w 0xb6433186870592 0x2064c7808112d6 0x28c413a81831021 0x23cc06e80e10136) (w 0xe6417b83010606 0xb2432b84f91012 0x204331896b0d0e 0xb241eb86568103)) (q (w 0xb2432b80810812 0x25c2c486068103 0x274a1d5c28101bb 0x167c09085611332) (w 0xb2432b85810102 0x374363496b8cc6 0x1eac5d0498f80d2 0x1a1c1cc8349131e))))) (q (q (q (q (w 0x195c33189d312d6 0x167c09085610592 0x25ae26985810102 0x23b4029850105c9) (w 0x3dc4cf83d305c2 0x198c5d08ba50fe2 0x16042cf81210ac2 0x195c205840d0102)) (q (w 0x97c4c445018592 0x1fc60b482210546 0x263c3f889790755 0x5a4269896b0a02) (w 0x16042cf81210ac2 0x37445943ab8102 0x376034864b0be6 0x103420589910fce))) (q (q (w 0x140616486570cc6 0x10241cc838701b9 0x198c28089d307c6 0x4842b082c90cae) (w 0x19ec2c080810b3e 0x14c208881681bb 0x6cc4cf877f054e 0x139c1398265042a)) (q (w 0xc7c1f1840906a6 0xb2432b866313a6 0x167c09085611766 0x37436580810b02) (w 0xb2432b83ab0cf6 0x19e4468867a81bb 0x195c331850d0a0e 0x4842b080dd0592)))) (q (q (q (w 0x19cc2c080810b3e 0x34c05483e48103 0xc7e41b867881bb 0xeae204810301a1) (w 0x14061c887cd10dd 0x53c331806b0756 0x47404081190292 0x21fa325c2c90cae)) (q (w 0x195c331864b0dc6 0x2bca325c0810592 0xb2432b8663078e 0x2b443d82810102) (w 0x8a433c850d0c96 0x19cc0408169048e 0x3cc22942478fd6 0x3241f488ee88a7))) (q (q (w 0x25143d2828310de 0x114c07a882d036a 0x28c4a982a70cc6 0x195c123893f0546) (w 0x20443d80ab0592 0xb2432b8663078e 0x1bc06e41b58102 0x10343d28761020e)) (q (w 0x28c0da83a30812 0x91c49f82a3054e 0x37616486570102 0x10343d2806b0ec1) (w 0x4449841b58812 0xede1db81e3019e 0x52c0b68765019d 0x6d41d0839b076e))))))) (q (q (q (q (q (q (w 0xa8c06e811d0232 0x195c123893f054e 0x255a040c0810592 0x186c1648657024e) (w 0x267c06ec5610102 0x21ec3ab8536836b 0x37453f81b5048f 0x195c3318b4e81bb)) (q (w 0x24820dac0dd0592 0x1584093859f0606 0x1024331886f036a 0x186c164865701ba) (w 0xb2432b840b0102 0x49c2cf80e301ba 0x20430d81b50ac2 0x6d6046841081bb))) (q (q (w 0x19ca1dbc28b0bb5 0x186c1db816910ce 0x48c4ab43b78102 0x20430d80dd0b02) (w 0x59a1f4c2c90cae 0xedc208c98701c6 0xfa420589d30692 0x48c2b0859f166a)) (q (w 0x186c06e8581025a 0x198c16486570102 0x37626086568103 0x46a164c3490821) (w 0x6d60708175036a 0x23ca1dbc4ef11b5 0xfc1db865710de 0x261c1df82eb036a)))) (q (q (q (w 0x2043318b2904de 0xfe16480e106ea 0xfe01f826b1651 0x18ec339840b01b9) (w 0xfc5d08a090d4e 0xb241ba80810cc6 0x3761758950807f 0xda135c28b10cd)) (q (w 0xd74274403785c2 0xefc19682bf08b2 0xb2633187290772 0x4421aec25d1029) (w 0x3dc1df41118dea 0xfa64918618876f 0x2ec4fd877d0df9 0xc3205ac0bf016a))) (q (q (w 0xfa42a944118636 0x192e022870e87d3 0x1d4a371c4690e1d 0x46404b85f9016a) (w 0x2d604b85f901ee 0x1ea387c1dd09cd 0x1f323a9c18f032a 0x1454309475788d2)) (q (w 0x93228bc5170caa 0x22c4a9476584da 0x1c7c1cf85168efb 0x145430a82be8eff) (w 0x2842f147f1923e 0x9543c348178ae2 0x219e4e9840a906f 0xe3c22c882f0f99))))) (q (q (q (q (w 0x1c7c1cc87f107ce 0x1c7e28585170efe 0x142a3bfc3eb0811 0x142e28b871f12f6) (w 0x28aa26fc6d109bd 0xf542714517891e 0x1f3625482808e3f 0x184c2ff87bb0b2d)) (q (w 0x151430947bb8a16 0x134414047f195fe 0xec4227487f812e 0x2ba422d86cf0fc2) (w 0x11d417c821102e6 0x5ce39f87590906 0x5dc2e68aeb0d89 0x2c3c4ba48db89f6))) (q (q (w 0x13ec0ff88db0b9a 0x18ec26885fb148a 0x2ba421a8a470992 0x291431c860f0a16) (w 0x17ec12286350ba6 0x236e0b9863b09a2 0x25bc1368ad9089d 0x13442fd88db02fa)) (q (w 0x2ba246dc1730c76 0x1ca423584c71442 0x11ae22d863509b6 0x276c574855b057d) (w 0x11ac2738971091a 0x91431a824913aa 0x18ec26885fb08b6 0x213c574424582e6)))) (q (q (q (w 0x17ec12284dd04d2 0x116c0b9863b09a2 0x5ce46d843f11b6 0x6ac23183811479) (w 0x104c27d860f0a16 0x1d642e6842d03fe 0x18e40b984130e7e 0x123c51084c682e7)) (q (w 0x926283863e848b 0x19141c0c3210e25 0x99c4e68610887f 0x271c2bb426784be) (w 0x118e09381210c22 0x29fc291873d0ddd 0x29fc20e86ee88d7 0x11ac2bb441d8e7a))) (q (q (w 0x1bba235c6410262 0x1cb410b888d133e 0x8ec327850700d2 0xcaa11dc6490332) (w 0x156e11d84dd84be 0x1ec046843f0fa9 0x20b403080530dde 0x1e3c0b8811b0232)) (q (w 0x16540928641135e 0x8942bb82a504c6 0x156c39a81b3054e 0x1c221fc23b174a) (w 0x3bc02986ef00c2 0x19043c7843f01e6 0x5c42ca8577024a 0xa941538263044a)))))) (q (q (q (q (q (w 0x156c39a81b3135e 0x15da038c23b174a 0x18440cf8123083a 0x94c3d040ef80e2) (w 0x6ac37787810b9e 0x173c03082fd1012 0x20b40ba88f5166a 0x19243228b370a32)) (q (w 0x1c4308819f0a16 0x165407080ef0b2a 0x11ac038819f01de 0x67c30880ef0b2a) (w 0x259c593407180e2 0x2ebc2ab81290b2a 0x932077c0710c82 0x2af40cc817184c6))) (q (q (w 0x3bc37780410086 0x18440948595040e 0x19045d785570266 0x40448940ef80e2) (w 0x38400881990e4a 0x3bc0548119023a 0x4a45d786110b2a 0x1c42ab86410266)) (q (w 0x67c3b1819881df 0x47408c801101c2 0x662080c0ef0152 0x464008876301ee) (w 0x49c30880a9023a 0x1c42ab81010b2a 0x2c5428c410181de 0x8dc034417581c2)))) (q (q (q (w 0x664103c8c70c9a 0x1654096861102ea 0x155c08085770242 0x84c552423780e2) (w 0xbf408e82371672 0x18442ca81750332 0x4042bb812d0242 0x40603885570006)) (q (w 0x13242028a5b11e5 0x10401d806916ca 0x193c37785071436 0x4842ca8279154e) (w 0x155c32287630aee 0x192408080ef00e2 0x84c153816f02da 0x1bd41b3811082eb))) (q (q (w 0x2b4c2ca81210aee 0x1c42ab81751672 0x1652088c20701de 0x15dc5c68121137e) (w 0x155c32282290442 0x5ac088819900e2 0x1bba0bac2a50546 0x664080873d0e86)) (q (w 0x44432285ab171a 0x5d415282a302d6 0x46402880c282eb 0x87c231859501ca) (w 0x1c42ab82a302ea 0x14608881990202 0x1bbc43780f310a9 0x4842bb873d0f4a))))) (q (q (q (q (w 0x99c13085950e6a 0x4440cc805104c6 0x3bc03885570c8a 0x32447740518202) (w 0x4643778947163e 0x15dc2ca80e50e7a 0x67c308812d024e 0x155c077810100a2)) (q (w 0xf14456405180e2 0x12fc0f0822e80e3 0x3960338b808193 0x268204ac0950215) (w 0xc7420040ef83ba 0x44611089328203 0x5d612f82610e69 0x81e26189370991))) (q (q (w 0x5d60d981750545 0x8de02a87930331 0x1f2a0bac175054d 0x173c2f486110356) (w 0x20d411b819902ea 0x1bb42f48159046e 0x3dc34b41758b9e 0x5d60ba8646846f)) (q (w 0x1b4211dc093039d 0x2d3c38282678742 0x1076132832a8743 0x17a40f6809f1281) (w 0x6640ff86ed1536 0x173c2f48b6702ea 0x666102886282eb 0x17820bac1750c91)))) (q (q (q (w 0x73a21fc0970b12 0x2e32231c339066e 0x11ae15282a302d6 0x17dc28cc509110d) (w 0x156e21981188aaf 0xf54389839f06cd 0x1656205840d0cc2 0x16522e7c7eb0a15)) (q (w 0x210a2cac6550622 0x227426445e9871a 0x1bb64f584528c9b 0x85c463800b054d) (w 0x1bbe28382808017 0x5a21bfc37f1201 0xd0c15647258946 0xffa156c36306ca))) (q (q (w 0xf545d0473d86f6 0x1d8e28386728e87 0x1e403d803b00a5 0x198c3ed82be80a7) (w 0x2bcc0da89d680f7 0x1db417582bf069e 0x198c1ed8ba11492 0xdec260407b80f6)) (q (w 0x198c1f683bc836b 0x1e4e137810c8edb 0x10f42e982010981 0x2043c986730c76) (w 0xfc39b8657069e 0x1db403d8a090572 0xf7a03dc66307da 0x38c0b3878b058e)))))))) (q (q (q (q (q (q (q (w 0xbac1f0803f0cc6 0xce40b3403f9412 0xfe01f853701ce 0x59c03d82b50f5d) (w 0x14ca01fc0e3007e 0xefa03dc4e3069a 0x39e07183e1087a 0x1f6a03dc3e100f6)) (q (w 0x180403d82bf01c6 0x35203dc03f09a2 0x1b6419f808d010e 0xacc019839d0456) (w 0x243c043c435056a 0x8a100c2b50c02 0x25443748369017a 0x1bfc19f802b058e))) (q (q (w 0x8e15a82b30c02 0x291c224845d0bc1 0x227c40a402b8efe 0xac1cf84490c0a) (w 0x277c27d84ef0072 0x8c19c8bef086a 0x9e412982b5121e 0x80419484d30dba)) (q (w 0x1ec13d80e302ce 0x13a41f0803f09a2 0x2974497402387c2 0x8e07380228057) (w 0x2be201fc26f11d5 0xdd4260407b885e 0x49438b858481cf 0xa02100c65b0b46)))) (q (q (q (w 0xb7c24a426f8e4a 0x71c3268437056a 0x4c4201434d837e 0xfb61be854687bf) (w 0x11762c284cd0b01 0x1f0205dc0bb015d 0x2d224ac9b911ea 0x142c14085338516)) (q (w 0x1b665fc86548c9b 0x22ba36ec13110ad 0x2ee05d81c7017e 0x1ba633b81ab0c3d) (w 0x1c9624982870ca9 0x1cde3bc821d14c9 0x19c23b6c49d0501 0x268a3c5c603099e))) (q (q (w 0x2b923c9c16310f2 0x13223c8c1650f22 0x241a3d0c21d0746 0x16242e347af86fa) (w 0x171e14881e7012e 0x231c15389810bf5 0x13d40348217012e 0x231c132800a8f83)) (q (w 0x10fc3e085328017 0x13222e3c5c70b9a 0x63c56145cd9012 0x2f0a3e0c7cf054e) (w 0x6cc0d888c70382 0x292c10b84af054e 0x1f560c783588383 0x1fae153816308a9))))) (q (q (q (q (w 0xa9c3e781d70fa9 0x1f5610b84af118e 0xc0c11e80db0215 0xa0c4dc84cf16ca) (w 0xe7c404809b0c7e 0x1bc40e48aef0732 0x94c5e1818f02de 0x1de446384550fd6)) (q (w 0x18cc37a85fb042e 0x1a42e38039002a 0x1a45508945036e 0x26c3f58a4a8137) (w 0x216204dc069042e 0x2ba40f28a9707a6 0x231c15387cf031e 0xe400a86330136))) (q (q (w 0x171c03482170ef2 0xa343e088c68137 0x1de431c85070c7e 0x292c0fc801d042e) (w 0x1532085c09b042e 0x2ecc0e4cb850a1a 0xa0e1b387cf051a 0x171e13b81b11269)) (q (w 0x26c14187d50215 0x1f0610987eb0217 0x268c577816f054d 0x1f06109814b0f82) (w 0x1f04124c2490c71 0x1f0604d87830136 0x1c241b383d50eb9 0xa342a647cf86ce)))) (q (q (q (w 0x1f3e1b3850d0f9e 0x1ab41b3828d1709 0x26c3ae83670f9e 0x28f454f47cf8f82) (w 0x2ba413b893517ce 0x85c3e0810b152a 0x26e04d82490f9e 0x42e10781a30545)) (q (w 0x68e2a685050b85 0xa7a282c7630cf5 0x6fe54781bf041e 0x7ea107c78300d1) (w 0x85c52580bb8176 0x26c005820e853f 0x83e12988e88137 0x1d1a2a6c37b0805))) (q (q (w 0x20fc0c48791155e 0x265c0ee8165038e 0x5960e381f903fa 0x14da3a3c8010c79) (w 0x123444d476381f6 0x2ec0fb4791856a 0x1f060ad821b0177 0x1b2c1a987dd0769)) (q (w 0x212c3dd43b58812 0x120c23a47bb89f6 0xa0e141850a8f9f 0x205205cc0050171) (w 0x144c08047d58a2a 0x1e4615e87908203 0x90a287c50f0149 0xc1417d42438576)))))) (q (q (q (q (q (w 0x3a600280e885f7 0xd72182c2b30d61 0xa2c362435d8a2a 0x70600581c08a2b) (w 0xd2a358c2eb0f6d 0x142c052434b856a 0x21e0a680868d8b 0x20ca25dc50d0975)) (q (w 0x2437647b78a1a 0xa2e145853e8ddb 0xa6229fc0b510b9 0x1b2214cc2930a16) (w 0x12bc28746c9893a 0xc1615b83048a1f 0x1c9a3b6c50d0ed9 0xe3c2f447278422))) (q (q (w 0x1f7620287dc8bd3 0x20ce112821f000d 0x9a61368269155d 0x1a2136c7850e89) (w 0xf541b347458eba 0x1a241ac74500d2 0x3dc36b484386ce 0x1f463e8859490af)) (q (w 0x21762b1850d0abd 0x138c3f5815503ed 0x724180871d0426 0x202c141832314b6) (w 0x1b2c3848409051a 0x20d43a2884300d2 0x556139899280d3 0x84e132873912b1)))) (q (q (q (w 0x1822087c03b021d 0x1e4a141c6050a1a 0xc060a58069042e 0x1f641ac8ac103ed) (w 0x7de0348217095e 0x85c153828d0602 0xc1c433428d80d2 0x1642af430780e6)) (q (w 0x1c7602c803886b3 0xc1a3a2c4f50339 0x115453a874500aa 0x741cc80370072) (w 0x55c0fc88dd152e 0x52c08581d703ca 0xa3429887030dea 0x231c15385cf0342))) (q (q (w 0x12bc3ec80fd0016 0x7627a8069042e 0xde2d185070b39 0x58c14681f703ea) (w 0x85c00582a70b9e 0x28f2183c01d00d2 0x171c4d182a117ce 0x85c0a7814904ee)) (q (w 0xa361468069053e 0x11560348399853e 0xc1c14f828d0a61 0xc1c1cc428d80d2) (w 0x164491429f80d2 0x159432786710733 0x28dc33545c78a0e 0x157c2ca86490deb))))) (q (q (q (q (w 0x1bc401c838f0b8e 0x7041fc84f50136 0x1a4183828d053e 0x26c2e781f68137) (w 0x7414f803703ea 0x281200ec069042e 0x63c0fb810b03ca 0x1a44638217054e)) (q (w 0x12bc3ec88e6806f 0x292c0b784c503b6 0x1bc410b82a702c6 0xde034800b006e) (w 0x29c1808727153d 0x9ba04dc069042e 0x17fc3298449012e 0x236422a801517ca))) (q (q (w 0x85c5218037003a 0x26e04d80a780d2 0x2b2c0c98bf511f9 0x6fc5c681f71292) (w 0x26c05d826502c6 0x85c25787d9014e 0x12a427e409b80d2 0x29e1b985ff0c82)) (q (w 0x56c46188fb0b69 0x1a410b809b0296 0x76c053410b806e 0x22a45f681f3069a) (w 0x1a410b8a050216 0x54329865b0caa 0x7401b809b0872 0x29e03482171426)))) (q (q (q (w 0x7ec4f881db1409 0x1a410b80bf03f2 0x2eda053c0a70006 0x10e2085c4030d3a) (w 0x26c01b801d002a 0x25c26787cc802b 0x196c2ff86530c82 0x26c01b801d002a)) (q (w 0x133c2ff4015814e 0x2c034401d8cb6 0x2a441ff400b802a 0x170423c40158806) (w 0x1a644f85fe806f 0x26e2b7820d0c11 0x195203ec07d13d1 0xd4c24c40a79512))) (q (q (w 0x1784255860282b7 0x2d440cb882e82c7 0xc2c2a582868327 0x70653e865a837f) (w 0x76e31c87470ae9 0x182a0f2c3170619 0x7d63b3858d04ba 0x3e607c81cb0899)) (q (w 0xf0a0fbc4511145 0x161a0fcc3bf142a 0x2e9c31c421781ea 0xd8c05089de84df) (w 0x89c13f4287873a 0x17ca146c1dd042a 0x85214fc5e109a2 0xc060a9814d02a2))))))) (q (q (q (q (q (w 0xdd418084f7050d 0xbac1ee82e8850f 0x2e8414383078572 0xb14336428786b6) (w 0xbac1644287850e 0xb264a883930826 0x11244ef831707bd 0x186c1838809073a)) (q (w 0x19cc14385f30016 0x2e8427782c917de 0x9fa143c3750602 0x1f5c02381890046) (w 0xf743ed881109d2 0xb265d082eb08b2 0xdd41fc80690981 0x134400582c9073a))) (q (q (w 0x11243028301050e 0xc0400582c91012 0x180a164c28709a2 0xc1e27b88b1058a) (w 0x2e841f08a3b0045 0x204422c89508047 0xefc1a4804705d2 0x20421a6c2ef0772)) (q (w 0xbac22c84e91272 0x277c050830687bf 0xc044a8839d17de 0x1344164829f06ea) (w 0xd341ef4287850e 0xa1c22442c987ba 0xc045d082c91012 0x11c1ef42878d46)))) (q (q (q (w 0x116440883dd0fb6 0x16f2023c2eb1742 0x114422486a310ee 0x130c2658517085a) (w 0x2e8424782871316 0xb6c48485d28593 0x13bc3a184070622 0x11c14383011742)) (q (w 0x131a183c42d0b7a 0x12343c8845b051a 0xc045d082bf0ba6 0xd360118047050e) (w 0xec41b588bb17dd 0x1b3c3f0881105ce 0xf7e5d0845b050e 0x13fc19c80bd0289))) (q (q (w 0x22ec0ba843994be 0x204417382ef153e 0x1a8c1d484490b7a 0x11365d0821508b6) (w 0x24ba0bfc17f0871 0x1d7c02a805900ea 0x62c0bf8bef00eb 0xf7c25e844d171a)) (q (w 0x85435183170072 0xb5417184350752 0xc1c224834d05b6 0xb24143830109f6) (w 0x13dc3d7417f8b7a 0x163444485f88317 0x186c3b5881485ab 0x134416a43078102))))) (q (q (q (w 0xf1401184ef060e 0xb565d083d50892 0x2e3435185bd054a 0x13a427d80390602) (w 0xb2410a845b0312 0x1c9403a41899742 0x13a453f818f032a 0xa1c16a8207080e)) (q (w 0xea4351817f0b7a 0xb5c16884fb0072 0x116c2e982cb17de 0x11c5d082c9042a) (w 0x62c22440758602 0x25a427489df07aa 0xa1c5f7807504ee 0xb2410a845b02fe))) (w 0x1d6160829f1742 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(5,1581239),(6,1026919682631073939),(7,657604719695413264),(10,76168082668461356982403104),(14,1135030263882932320),(15,118761685926023),(17,133053390495867),(19,828755250638954631),(21,4908803681304370830671901042016321),(24,954875282531164297),(27,9003105598140916899991),(28,507950),(30,1116971880478531599),(31,139100771729565),(35,133054665801851),(37,133605092581515),(40,14362001441),(41,62871669684270893469147272),(52,8265006138415116664865),(53,114910240563337),(54,7453178230496528367648),(56,995348849868939296),(58,616567287472308844105164980347),(59,1089950282311655439),(61,4464621029225151258671),(62,8966135548799832473619),(64,16241279009),(66,116560246309013),(67,9187568535829147361433),(74,8117274542246364078220),(75,516155),(76,9335043392731394293913),(77,9150422813657874776121),(82,1116993321895460961),(83,8264573726323993075744),(87,842273747645841542),(89,864753257372328000),(90,12885426239),(92,14429905043),(93,102816686727334),(96,972895730502393991),(100,9039881982802352586920),(101,1121530463943147702),(108,702645114417717281),(110,1121521666105204939),(114,564566249851293671611146838159),(115,977343248056573984),(116,102816619348115),(117,117660629655616),(118,1139547057717338269),(119,136904768463029),(124,134156727574675),(128,508960090381090833),(129,121508115734677),(131,121508719665298),(133,41875022679252493524460950886373900320),(135,465519862226156918735029526667),(136,1121529913448865973),(138,84672462856327),(154,2028404386284037923462673126735878),(155,23757471843),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(160,122105197422654854925770786),(161,92918531571846),(162,95117554827398),(163,99515601338502),(170,1139544311153041589),(173,1135043461982658740),(174,102262836715598),(175,6862891440529069260833),(177,102266796171322),(178,1094477526070411414),(179,139102315061402),(180,16241320050),(184,869297543829495962),(185,9335174016364390080590),(186,14362787926),(191,1121529363760103547),(193,12483657899),(196,9187568522083238740091),(198,74961665921321318558793817),(200,133605428486346),(201,1139547611231649965),(204,4464404833902378016800),(207,117660630597718),(209,9298276004824792498305),(210,950361788171845811),(211,14094516411),(218,4464621025927757422624),(220,4722911475606074622008),(221,1062973770430914733),(223,8264789925495929651214),(224,76170591209447962200899616),(226,9150292205975515480184),(228,1116991675178483841),(230,837769598330101906),(231,1089971177462849682),(232,8412728725739240865937),(236,1139547061408506029),(237,9150269650588613861408),(242,508960089508986894),(244,10402971760),(245,576527830633398327),(250,1135009371148263485),(251,8744265651027836411951),(252,1089988771125084306),(256,9298167905237917990945),(259,75264192533143952200892568),(263,6973414248747798872089),(265,9334921798841533825192),(266,8929061900173704495227),(267,105563519238208),(268,118207634554904),(281,9150449852303505703046),(283,139103523578043),(285,1089987120515678387),(286,549472143847866394),(287,549472143847800858),(288,1008906378531954727),(289,139104597319885),(290,9335174016364055011498),(291,1089955231725305970),(292,16912490574),(300,837755300987322429),(307,123708548259985),(308,1139535512979595432),(309,549504033309073455),(310,74960522101592658541912216),(311,7516905543),(317,1139514620849135674),(320,70376932425790),(321,136351925149754),(322,9298023808193931870364),(323,1121529362686361723),(325,76168082596369125576400928),(326,616567286549913093074104582267),(327,76473561092630749182853276),(332,292768064666468384),(335,1089973376619864118),(342,102158585702495751690698770),(344,138546720432240),(353,4353868498393367126038),(356,1121529360605945979),(362,599229779250045222775786430511),(370,8929093430319905046642),(372,1089992070465749194),(374,1008911879848984609),(377,51132592922694),(378,37480722217142522764345388),(380,1139547611231699126),(381,133056813514957),(382,100615448510550),(384,133056276414587),(386,118210990121095),(388,43985767317574),(389,43985767317518),(390,43985767284750),(391,43435675926542),(393,76473745596113478644859049),(394,544988886527975456),(399,74962329589742717631340606),(402,14362271856),(403,70376462540859),(405,1540283),(421,14832820437),(424,100063074705447),(427,102262836715622),(428,648579924294492175),(430,4612194960922563051549),(431,531473140380483654),(432,531473140380483606),(433,531473140380385302),(434,531472590289027094),(435,16913465473),(436,118761685377159),(447,4464643538427195088921),(448,1026944424931369105),(453,1026940026482163865),(460,4169428079254035619857),(462,1121521666105114777),(464,1139536065151049873),(468,133053390217318),(469,68010047157495888950247560),(470,819754099772031030),(471,74961665925842512922214550),(474,9335156016261948514524),(475,14765605051),(477,1013425378637856907),(480,828762946549137542),(483,9335169527060830625945),(485,1531919),(493,125359158263965),(498,557138306461838821665126088838),(500,58033752467714024413855758),(502,5608458770086332391440),(505,3800466176182080364561),(506,544997684567400496),(507,819734300173066256),(509,6494033123002691993736),(510,576514084792107088),(511,576514084792107040),(512,576514084792041504),(513,576514084523606048),(520,508950193299922958),(521,1982691),(522,136355885326525),(526,16980123835),(531,136355683942519),(536,2535600816101219682461846952345634),(537,819741454247182390),(539,15638003880),(543,12214329398),(548,1089994267609227360),(553,12550815883),(555,1135009368933851207),(558,1135040157205880856),(559,1135031362455199883),(561,968389930576674995),(562,1094475876802994314),(565,1026926830530494635),(567,9298280542511763652752),(576,65289816381322892860866696),(578,1121529913046376658),(580,16980418785),(584,4722659247634904252433),(585,9664471121),(586,9187505493130878361745),(587,1139541011410165914),(600,13556752467),(602,544999334170386520),(603,102262836715632),(604,6973445756352400326703),(605,4464643552723128221752),(608,508960090113040416),(613,139104060121269),(619,133605830647955),(622,12953542837),(623,1139536065151565969),(633,1008911879311573025),(636,136902151151773),(638,68727396507707),(640,1089996469250498713),(641,118209513709706),(642,138554706501746),(645,1572993),(647,100614307520609),(648,544971292731113504),(650,508942495175229478),(652,563003285641101341),(653,1286286),(654,833228057832972320),(655,1121529912375025817),(656,139104597057709),(657,10537279627),(658,14315123807345938333762),(659,3318099),(660,3318105),(661,14942313105852063088706),(662,65289816507438526236926088),(663,247613398251122840142858469442),(664,16913268865),(665,12885418031),(666,80273610948710),(667,1089951383434608754),(668,80273610948720),(670,4722803382616336891921),(671,7084198286085813821478),(672,702641815480746012),(673,1116972981198831736),(674,1008889889078911009),(677,508960089509019662),(678,4722911471756710117408),(683,76169041687462014273978397),(685,819741453911638070),(692,684627416971264024),(708,12550848575),(722,1026944424058912921),(724,9334921798839721664636),(725,9150454358654328406168),(726,968389381491712064),(727,14429904959),(728,138546720129083),(729,1121529912039489715),(730,1008886590141939808),(731,15101264077),(732,436896997308817433),(734,133053390217328),(735,12282175630),(737,1135006073687965820),(742,9187523509180333392056),(743,12349448321),(745,9335174027361922941128),(746,1117015867252408409),(747,67705232969259177191153689),(748,7084391982655930638369),(750,47153494035810483368894497),(756,1139534415548588247),(766,9297843626821280489496),(792,133605830877331),(801,1121530463271854264),(805,1089988770118361227),(806,105561304514607),(831,133605160050886),(832,1094500068877852872),(833,70376932425787),(834,508960089509019718),(835,125359158403281),(836,1139544312227045589),(837,12617998475),(838,4464580493531110973495),(839,4353895526037841174575),(840,1117015860474355808),(841,9150269678078552408096),(842,1139544860908855483),(843,139103523578010),(844,1116994970424639603),(845,6715263404610951700495),(847,4464621029225755320337),(848,864776900026572833),(849,133053390217294),(850,8966144558747664728211),(851,1026940026280878283),(852,864776897878794299),(853,10268819591),(854,139103321989293),(855,12886425663),(856,1139534964297400475),(857,16644751479),(858,12282183815),(859,136353804632183),(860,16644489335),(861,118209782177926),(862,1094477525801844870),(863,136352327721024),(864,869296994879168658),(865,6863008549519725232191),(866,1116998272986169441),(867,1089941486756053054),(868,544997684231585830),(869,16980386000),(870,9664208945),(872,123709555286161),(873,995401079087431744),(874,9335043399328464060556),(875,125359426863258),(876,1008923974476628057),(877,1139547611231568050),(878,5608319158497346854945),(879,136905573990600),(880,12214788208),(881,963881383482187891),(882,14429659278),(883,14429667481),(884,1135012667535532079),(885,84672663699510),(886,1089973926375932043),(887,563017031550378046),(888,136903694753961),(889,4722659249834732945440),(890,4132462529664287891473),(891,16980074653),(892,8264992611671437213754),(893,1134987379708313724),(894,864771402066083904),(895,837749804301860922),(896,9298010295745849467036),(897,9298028310144627409052),(898,1139536065151606984),(899,4612122903329330561049),(900,139102986444973),(901,16643973232),(902,44131105699797614385815567),(903,1139544860908789941),(904,7822338331537795268742),(905,125359426871496),(906,1094477526070509718),(907,1253523),(908,73753441105019577429360699),(909,16980418780),(910,43434870185999),(911,139104597410017),(912,963875885588340800),(913,819735405792378934),(914,15033565265),(916,139103523545288),(917,9150593984536427307062),(918,12282110087),(919,508960090112655377),(920,14429937811),(921,563016481593065532),(922,963869287847886934),(923,1121522216330772663),(924,16980418748),(925,1013429225385042039),(926,4722911471757045719072),(927,1139547611231617208),(928,7084238850922750935098),(929,1089994819714367611),(932,16309330098),(933,1139516821147631770),(934,12550586510),(935,118761685704851),(936,824241204979908742),(937,936852637952909448),(938,1139547611231699122),(939,123709421101171),(940,1139547611231748312),(941,4722659249284775673885),(942,16644833409),(943,463918595744325646),(944,8154433764214355206280),(945,8929066390027691409522),(946,1139513521673158810),(948,837755299443515453),(950,549505682576826430),(951,80273610948654),(952,80273610948686),(953,16644874359),(954,123157517099104),(955,16242098295),(956,16711983288),(957,136904567431383),(958,1089975025887764631),(959,139103322177693),(960,103366643605651),(961,16644055118),(962,1116994424628682904),(963,517946946456313882),(964,1116998273120780461),(965,138550948356198),(966,623996740321928747607938793624),(967,1117016417008984216),(968,139104932765884),(970,133605160050838),(971,106115422945461),(972,3578961118364319481885),(973,134156727894231),(974,123155705282656),(975,4464503913093844484121),(976,1121523865665069209),(977,118209782104209),(978,1013428676367556761),(979,7342335622723857211439),(980,8929061901821495361670),(981,14765670587),(982,16644055142),(984,14161232019),(985,968374534997622918),(986,36876702119275416791932990),(987,544997684231667760),(988,12482764855),(989,37222278565182392821467849491166265369),(990,120960708993171),(991,4722875449006535221295),(992,1121499123834757255),(993,1400971),(994,1139536064144818376),(995,118211057508499),(996,1117027414004408500),(997,463901001410535438),(998,576527829425643582),(999,1139547611231699154),(1000,9150233649831222059087),(1001,5571448169104933314598),(1002,508942496047685664),(1004,15369437304),(1005,16980222106),(1006,76473487341701395386130641),(1007,12550815914),(1009,8265006136216093573167),(1010,7896026202252887867535),(1011,9335079445721964552407),(1012,79169199677487),(1014,1008911880116879393),(1015,133605092835482),(1016,8265006121922442952737),(1017,15101214925),(1018,7084252354570109820987),(1019,118211594215559),(1020,8412710711340798935190),(1021,14094393483),(1022,14429610126),(1023,4169428084752130891790),(1024,4464621008332886638617),(1025,1103507267595632840),(1026,1026944424662982860),(1027,475414919653802221417068355616),(1028,1121521666642092236),(1029,15101296841),(1030,1720459),(1031,14094540954),(1032,133056746307754),(1033,7932942210597533524001),(1035,7084369463005371957271),(1036,968379483135492160),(1037,14429593735),(1038,1802379),(1039,118210050629785),(1040,770149624362426382),(1041,100617260548230),(1042,1094500068877869271),(1043,12953493680),(1044,9150454358654328176784),(1045,4353697344013394558998),(1046,10335953035),(1047,1139547611231781084),(1048,9298280542513307254996),(1049,8412584594056007590023),(1051,4243043903368260198426),(1052,4353900032386247614511),(1053,14430126233),(1054,133605831188693),(1055,1094477526070542490),(1056,508960090381475872),(1058,139104060383445),(1059,14765670605),(1060,73147133372170714242826386),(1061,4538335941879778246681),(1062,139104597319868),(1063,136905573990569),(1064,118211594494102),(1065,968389926616694843),(1066,15101173914),(1067,125359426863291),(1068,123709823754385),(1069,68727597850686),(1070,136349106577424),(1071,1121520016703504534),(1072,6789199049178161004692),(1074,12617998514),(1075,1026944424864284817),(1076,1022428728394137754),(1077,124808664146098),(1078,1008892085954682913),(1079,1026944424662892697),(1080,14161469587),(1081,14832787606),(1082,1099011914909311159),(1083,508966138500882511),(1084,1139547611231297705),(1085,1089955232597753970),(1086,61578490232846),(1087,70376663965755),(1088,106115221495953),(1089,76473745663674068514472104),(1090,139101174431901),(1092,4169401060405050613789),(1093,544997684231815238),(1094,12349530259),(1095,76473708765682324488224968),(1096,837768498281513018),(1097,1022381993579307078),(1098,1121521666642116753),(1099,12550856851),(1100,136355683680375),(1104,118761685926088),(1106,133605764030665),(1107,9298276039463033012434),(1109,15906521293),(1113,576527828351696951),(1114,133605160050835),(1115,9335174031210213744855),(1116,684626315714240545),(1117,4169428084752130891850),(1118,1094490170722435206),(1119,4353900032388126924879),(1120,9335174031210750705864),(1122,106115422855322),(1124,15235514578),(1125,864790096045736000),(1126,106115422896285),(1127,1466515),(1128,1139547610225057937),(1129,125358554308808),(1130,7969961798434873278543),(1131,544988887132012576),(1135,1135043461780471870),(1136,4722803380417381130272),(1137,133049564938337),(1138,133603213631627),(1142,12617998490),(1144,106114483200145),(1145,8117522241875204046988),(1146,123708816728209),(1147,950324398467506246),(1148,614073271218727776875710906400),(1150,1139540462862344379),(1151,133604220297363),(1153,14429913271),(1154,111605799575566),(1155,35666890743346460969328665),(1157,100615448510510),(1158,1094477526137757862),(1160,1121522214183026840),(1162,4353895520541424082966),(1163,1121529911972421813),(1164,851282596369686674),(1165,644071377401937999),(1166,1135006073687965825),(1169,4169428079254035374094),(1170,118211594018951),(1171,626472924439766858985140256938),(1172,9297992214818832474160),(1173,118761685926041),(1174,9335169527061367455961),(1176,7379494858986439647366),(1181,1094492920508293259),(1182,125359426830536),(1183,8929093428119875035250),(1184,1532054),(1185,14765482123),(1186,12148154512),(1187,15101264029),(1189,8929061901822569136274),(1190,133605428011155),(1191,1135043461982617789),(1192,1121521666105204940),(1194,8929066404872709161106),(1197,9335115471767922434203),(1198,1135044011537080521),(1199,4464621029226963197977),(1200,9335119975917305544858),(1201,136902151110809),(1202,1117015867252736089),(1203,86321931640974),(1206,1139547610493149365),(1209,12282183827),(1211,139104462938299),(1213,16980386008),(1214,134706416558269),(1215,837753101829955608),(1217,9187568545176607203542),(1218,9187568545176607203530),(1221,1139547609419415733),(1222,136904298659993),(1224,1139547610225058000),(1226,134703127953589),(1229,76171514204262965718819000),(1230,1163403),(1231,1187979),(1234,139104060448956),(1236,1094492917286953099),(1237,38689795484596856615600145),(1238,4353868498392762753046),(1239,136902151110825),(1240,819740352722198582),(1242,837769594638655542),(1244,1026944424931295389),(1245,102816485294234),(1246,106114684625049),(1248,133605831155925),(1249,14765605011),(1250,106114214731921),(1252,106115221594269),(1253,7121294492848293650486),(1255,4538408002222931247184),(1256,73450582312183234219262006),(1257,1026944424327389329),(1259,66498447057536491931697290),(1260,869296444452053046),(1266,8265109701964690702432),(1267,98416425255046),(1268,8966135548799832473746),(1270,1761427),(1271,118211594076303),(1274,133605831139506),(1275,8966135551548611543186),(1277,864793943195304000),(1279,138554371711148),(1280,508942495175229454),(1281,8929061901821495361679),(1283,14161174670),(1284,16980197533),(1285,84122774093878),(1287,963870386017198219),(1289,101167352037514),(1291,8264830478787793731680),(1292,38688024583653881232490513),(1293,10537255051),(1297,963875878675734592),(1298,1008891537675518010),(1300,133605092409487),(1302,14429692051),(1303,837754752641056826),(1304,1013422628717961364),(1305,1094492917018550406),(1306,864790096045735999),(1307,3800421136337515962385),(1308,4501537040870077489214),(1309,14765236363),(1310,1139547611231781052),(1311,9298276039463032750258),(1312,139100771664029),(1313,1139516821147680944),(1314,1139547610761617589),(1321,1499283),(1322,752166015937077318),(1323,963853889651286094),(1324,8264848490437457002592),(1325,14295900304),(1327,128107601912018),(1328,136902151209113),(1330,1121522216330772632),(1331,14094123101),(1332,819717261098623030),(1333,100062068351030),(1334,508963939007725616),(1335,7121262966551994310710),(1336,125359426347162),(1337,1026944424528707788),(1339,436884901942657053),(1340,1026944424931434711),(1342,562985691509030944),(1343,10268844167),(1345,770151273629868046),(1346,4353895520541424107599),(1348,508942495779250208),(1353,47153715324672977752539169),(1356,4612231017210392829981),(1357,14362787959),(1358,6862873421734660751393),(1361,138546787311687),(1362,101167351849095),(1363,12282208403),(1364,5571448188348534546502),(1367,124806650757288),(1368,4722875442959758254112),(1369,7084252339176946802713),(1370,100616790794378),(1374,12282183833),(1375,12282208409),(1379,9150404784419448447030),(1380,133605160050823),(1382,1094477526137757831),(1383,68915671629080378624761991),(1384,133605092352135),(1386,4722875446807444709393),(1389,1139513522210095258),(1390,100065759191064),(1392,1491007),(1393,810742502202212376),(1394,1026919682631098536),(1396,98967590600782),(1397,100060793004071),(1399,1139547611231748280),(1402,3837386685927263756335),(1406,1008905284121591904),(1407,702645114417979425),(1408,517946396499173414),(1409,810742502202146832),(1410,98967590600806),(1411,75264635291046463315312792),(1412,1094500068206264470),(1413,133606300901577),(1414,133605092892873),(1415,57126467852216594332057647),(1417,299617156619161784526542594073),(1418,10335936647),(1419,16711983320),(1420,105562780344367),(1424,9150688561780017922200),(1425,106115489964177),(1428,12617998493),(1429,12953542813),(1433,8412728726288996737169),(1437,15369650290),(1439,1121529912375124149),(1440,133605092409483),(1441,1026944424864219289),(1442,9150404794861318774800),(1443,864770297587687439),(1444,864771402066083903),(1447,1026944424863801489),(1448,1139547611231649980),(1449,1139531664621772981),(1451,138550948356208),(1452,4612194960923368480800),(1453,47153715432770366409023521),(1454,136902151209141),(1455,1286294),(1456,810742502202245148),(1457,1121521666642018508),(1458,1121521666642018461),(1461,34155733365231638236487712),(1462,9335043388333347782801),(1465,136355683164238),(1469,1094478076094881946),(1470,84672664182919),(1471,5682286305719610327152),(1474,98967590600816),(1477,864793391291850816),(1479,12214788211),(1481,36574359938868021761269782),(1482,1139535513248047272),(1484,139101174407321),(1487,9297996781647895527547),(1488,138554706968699),(1489,111611772813446),(1490,106115422855313),(1492,138552827412599),(1493,9150422813660022513722),(1496,54408008319310178454085665),(1497,139101174341777),(1499,9298122867041077305433),(1500,136902151053457),(1502,702645111263707169),(1504,702645112270495777),(1507,5132066197314019215469570044534936),(1509,968389380955103382),(1510,1022435325195247754),(1511,16644980855),(1517,136347428741232),(1518,7986897008),(1519,16241320014),(1521,968389930844643440),(1523,130304007536784),(1527,1089988770051088470),(1529,9297969755651815989363)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570766 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x51419c87d306dd 0xa1c27b8075058e 0xbbc18080470ba6 0x56422d81891022) (w 0xb2410a8ba10072 0x1d61d4829f09f6 0x51413b80b1040d 0xdac1d8833909d2)) (q (w 0x1d0c20340b186e2 0x22ec18484490622 0x2fbc35182c505ce 0xa1c1d480750162) (w 0x2044177817f0b7a 0xb2410a845b0312 0x186a03ac1ff1742 0x13a2058c5f909a2))) (q (q (w 0x13ec27782d5161e 0x2c01c80b11742 0x1a8c2de84fb00ea 0x2e84164821508b6) (w 0x5fc14384c903fe 0x1a8c16a803880eb 0x6265d084fb09d2 0x62e27d8b6b0071)) (q (w 0x101c19083110055 0xae277818b0892 0x8c04084d102bd 0x13a4228802a8317) (w 0xafc0ff82870b7a 0x8c0a4828d0f22 0x62c18080471742 0x1d411582270162)))) (q (q (q (w 0x130c26d81888057 0x89c0bf85bd050e 0x8c03a8149051a 0x14b2015c02b1742) (w 0xac26440338066 0x17da015c28702fe 0x133c30f4075936a 0x5fe27d871c8163)) (q (w 0x5d20c4c45706bd 0x1e6a0c5c19f0016 0x9fa0cac7290836 0x299439c87d90452) (w 0x1ca40ca815302a2 0x120c25783d507c2 0x52c21b80ee832b 0x6560ca802a833f))) (q (q (w 0x1f3c36d81d5155d 0x81e27b88be83ab 0x185c32988890b35 0xbe420782070cd6) (w 0x220c59f821102e6 0x213c2168b0b0316 0xac24187590e7e 0x1b43194207856e)) (q (w 0x15f2143c4ef0fda 0x2a141b085ef0142 0xca41d883b3050e 0x52c088896d03aa) (w 0x7561ea802b09ee 0x220c10d843b05f1 0xb7c0c58b0703aa 0x81c1ba83a50726))))) (q (q (q (q (w 0xac24183c508b6 0x28f41ea8195056e 0x9fa0eac3e10056 0x220c113820787c2) (w 0xa1e27084cb0056 0x62c1cf81ff0f75 0x1d4c3f8428d8726 0xa3414b85708593)) (q (w 0xa1c13e82770592 0xe9416c839f05c2 0xadc1e284fb09de 0x7540ff8253032a) (w 0x1b4c4208172850f 0xa5c26983c50c32 0x15620b9c4fb09de 0x1a842cb8613024e))) (q (q (w 0xf540b98753051b 0xb8c16d81ff04a6 0x220c13b827d0eb2 0x132c2418287109e) (w 0xac0ca82b709c2 0xb7c39f417383aa 0x6540b98aef03ab 0x133c2b741738056)) (q (w 0xca403e41958b0a 0x11a427b8365055a 0x13dc29388930056 0x14ec09b842480fb) (w 0x13dc015846900fa 0x5cc0c580750142 0x55c4068a1280fb 0x13dc1b283290852)))) (q (q (q (w 0x62c22b878b085a 0x7ea13ec02b1616 0x1f413e809f14aa 0x1e2c21684f7032a) (w 0xac585818b08ae 0xd0c1c2407d82e6 0x35404f836506c6 0x18c429d809d0a52)) (q (w 0xf5c212840f026e 0x11a425784f707f2 0xb7c21682cd056a 0x62c22b878b05c6) (w 0x1f406284871616 0x27601581730c86 0xacc04e8abf07e1 0x1f603e8173056a))) (q (q (w 0x13dc27d88390071 0x62c22b807d00ea 0xac2168b0b0f16 0x4c4058407d82e6) (w 0x186204ec19500d2 0xe4c33f40b38166 0xac16084570316 0x4de177893a81ab)) (q (w 0x19da0fdc5b10bf5 0x181213ec01d03ca 0x7413e84cf03ca 0x9f602a851a83cb) (w 0xad415983f103ca 0x17340b981fb01aa 0x1f615982b700fa 0x79630f86e914ed)))))) (q (q (q (q (q (w 0xff41ba8b3f0e05 0x13ec277803903ca 0x168c5ab83170056 0x133c33483db099e) (w 0x7ec00e807d078a 0x21045ab41e582e6 0x51a143c1fb003a 0x1c0c38b8a7f133e)) (q (w 0x4a42fc81950aa2 0x1634143812b024a 0x740f2860107b6 0x79603e8173078a) (w 0x187c143c2290329 0x7ec420812b024a 0x1c4c2d1801d03ca 0x19a45ab83c507b6))) (q (q (w 0x1592156c173099e 0x170c09782751646 0x8841148227032a 0xb260638b5e84eb) (w 0x6ac16484b90211 0x170c071804f0072 0x4cc11582230aca 0x13bc13a861f013a)) (q (w 0x740ff8b5709f6 0x742678b571082 0xad415983c507e2 0x5cc0fd82ad00fa) (w 0x1d7c452818a80fb 0x1b442b2817f0636 0x7ec2678b570056 0x1e2c156807d073e)))) (q (q (q (w 0x19fc0c5407d82e6 0x7ea13ac2c108ae 0x745ab83c51082 0xa1c2fc42ad82e6) (w 0x2e7a143c12b024a 0x8a41138a9d11e2 0xb06143858d0442 0x63c37f805f07f5)) (q (w 0x34408480a90146 0x2e7c01782c9009e 0xe9411582230aa2 0xb042fc809d0266) (w 0xa1c2c683db01c6 0x7403e8601055a 0x1042017c1e502e6 0x1b442a881fb01aa))) (q (q (w 0x1b442a881fb02fe 0x1c4c1e9880916ae 0x1f43008173005e 0x13e18b8604805f) (w 0x2e7a03ecab116ad 0x5ce0a9814d02a2 0x63e05480110239 0x13dc1dc83290311)) (q (w 0xe5c0c58375005e 0x6260b9839d05d6 0xca427b8a850f15 0x7ec1ba88090fe6) (w 0x232424241e582e6 0xd6c0f283a70666 0x796015802f0312 0x1f2111c31716ad))))) (q (q (q (q (w 0xdd4277800b013a 0x6241cf801d03f6 0x16e403a407d83ca 0xe7c00e80d500fa) (w 0x1f60c4819503ca 0x2762a884cf0ac9 0x1f40c580dd0321 0x1f60b9802f0056)) (q (w 0x279c044813f08f9 0x7c177836f077a 0x7206ac191066e 0xc2418884070446) (w 0x7ec173807d005e 0x35422b818a81bb 0x374015802f00fa 0x13dc47b83b881bb))) (q (q (w 0x62c00e837d01ba 0xac017807d01aa 0x5fc2084189832a 0x274c5ab809d03f6) (w 0x62420383b90666 0xac017807d02e6 0xac03e827501ba 0x7960a38b9e8313)) (q (w 0x3420bfc17f0ebd 0xaac2974223804a 0x5fa115c30905e2 0x102453f809d0e4a) (w 0x62403e80d50316 0x1e2c0fd802b005e 0x50c0a281e480fb 0xbc06e89c300fa)))) (q (q (q (w 0x37401783bf01ea 0xbe42208a0880fb 0x64c113821b04fe 0xac417814b16a2) (w 0x2f1a06ec07d005e 0x254440480dd0876 0x120c38d884f073a 0xac03e882f08b2)) (q (w 0x7540cf40dd805e 0x37444181dd01de 0x1f40c98b510e36 0x12ea015c02b005e) (w 0x2f3435c402f885e 0x25444028353075e 0x27d406a82eb0716 0x12406d823d036e))) (q (q (w 0x19740c883bd0e32 0x2544564407d866e 0x22c5e6813d0d72 0x1fbc584880f05de) (w 0x11e40db823d01b6 0xf1426c847f08ea 0x133c32e833700fa 0x2b240c5407d89e2)) (q (w 0x1c4a06ec37506f6 0x16aa077cb4f04ce 0xc8424a417f8016 0x2014599418996ca) (w 0x1c120cfc8f514e6 0x534112886f0066 0xf9c1f183eb0296 0x15743af85548067))))))) (q (q (q (q (q (q (w 0x7962178af483ab 0x35e06b81df01a1 0x86e1f585990e09 0xc60d9803100a5) (w 0x16aa029c483109d 0x220a133c00b04f2 0x2c2c4427580a6 0xa1e0f0870e84ff)) (q (w 0x160c2b183a10cb1 0x199c09181270256 0x19640998562855b 0xb260028a328583) (w 0x25ea165c2210f2d 0xb3c17a42cd90de 0x2c5c0ee8882859f 0x7765a8873f00a6))) (q (q (w 0x159c2bc812b0ae1 0xb56091859685a3 0x46216bc9b90815 0x152c30c42d9817e) (w 0xcdc492821685bf 0x15418680eb0fde 0xb8630985530632 0x133c3a0801716bd)) (q (w 0xa342b883e10c3e 0xb84022853d025e 0x184c1e2850b0aa6 0xb8e40c8b0885c3) (w 0xcf41e182e705bd 0x18402f86fd042e 0xb7e309805505c2 0x185a170c61505c5)))) (q (q (q (w 0xb8e05a850b0f9a 0x288c18742f18c22 0xbd6173860f00aa 0xc1e03083e90c2d) (w 0xbd41e1833d0dfa 0xbd6307861100aa 0xbd21a1c3d505bd 0x26a417042f58006)) (q (w 0xb8619b8925042e 0x11cc1428197089d 0x133c2fc84530d16 0xb7c1a183d70c3e) (w 0x10c02283c3077e 0xb7e17082f10c1e 0xd0c058c0b10bf1 0x1bf419e83bd117a))) (q (q (w 0xbc430782f505be 0xc1c10b42df85c2 0x183c170861105be 0x12a454242df80aa) (w 0x64e0c981dc85c3 0x18720eec25f16f5 0x1532178c50b0a9a 0x146a17ac6110a16)) (q (w 0x235a183c0e3162a 0xd24068434386f6 0x19bc2a6865281a3 0x20042bc434d8c8e) (w 0xd8e005864c86c3 0x29b2068c34f01a1 0x74420643658356 0xb1436441d1962e))))) (q (q (q (q (w 0xe164cf854086d7 0x9321d3c42f0d19 0xef44f4879b082a 0x105423c43a9866e) (w 0xdc26343af9232 0xe2419788a0806f 0xf141fe42b5856a 0xdd44a882eb0322)) (q (w 0x18dc18b865d09e2 0x5a435c86e10956 0x79c2568175094e 0x4dc45a8534865f) (w 0x297c159875907e2 0xcbc56480d51142 0x12b40ba83370d72 0x194c253816903ce))) (q (q (w 0x5d435c82b50956 0x129c0b481e7095a 0xf5c12c807c865f 0xdc241867101aa) (w 0xcdc197838f10be 0x129c0b484ad02ea 0x12ac0f386b9046a 0x1f63dc843e806f)) (q (w 0x17ac2bc879f0cb1 0x46c05e876284b3 0x1414140432f823a 0x5c37685368713) (w 0x1cc419789410226 0x2c2f941138016 0xa462ed82910a66 0x2c476877d0231)))) (q (q (q (w 0xdec28c432f81ee 0x21ec056864a87b7 0xf7e07b81190236 0x5c03189d30061) (w 0x46408d82e507a2 0x114c07b886510ae 0x2c33188cd04da 0xf7c089878f065e)) (q (w 0x1d2c28c867a84db 0xe0c46680f70b3e 0xcbc33c826d0cae 0x1582136c3df0b02) (w 0x89c1e781011102 0x167c3a582e50cf6 0xb9646680f710ca 0x198c11b895d0e25))) (q (q (w 0x44c4c1840d0812 0x198c13682e50cae 0x11aa089c673065e 0x204089426d96ba) (w 0xb960ef81088227 0xcbe47182910d8d 0x14dc40880f5092d 0x9cc10a80271746)) (q (w 0x8c38b893f0546 0xf3e5d0802b03b2 0x19cc1c180810981 0x7640c183cf0b02) (w 0xcbc5d0802b0cf2 0x10f41dc41838226 0x223c20484e30692 0xac3a183b51016)))))) (q (q (q (q (q (w 0x202418f432f9742 0x138c3ee82fb0ce6 0xf541da86cb0812 0xe2414881690cc6) (w 0x44c0c18657065e 0x18ec0b482910cc6 0x186c28584908227 0x6720c1c5db0226)) (q (w 0xa4401580bb02ae 0x17cc33c82810bb6 0x60c0ff8203041a 0x142c148816900ee) (w 0x158409685db0352 0x1de089861b0b02 0x2042ed8a890ce5 0x14da0b4c1130c36))) (q (q (w 0x17cc446872d133e 0x1dc0b481ff0406 0x1de089861b0b02 0x2041eb835d0b3d) (w 0x176c089861b0ce6 0x1dc28084090cf6 0x1dc280897b0cc6 0x267c12341698cc6)) (q (w 0x167a03bc07714fe 0x95c12e86071652 0x60e089861b04a6 0xa4403b8a190ac1) (w 0x186c040850b0bb6 0x60e0c182478226 0x119c1a38185059d 0x6a4080872f0f7e)))) (q (q (q (w 0x142c3158673063a 0x91c0b480810cae 0x186c03b85610306 0xb6203bc5db0226) (w 0x46a040c00b13f6 0x17f425a4101821e 0x15ec412410f911e 0x15ec08780768227)) (q (w 0xe341ba81130b06 0x15fc1c7857d070e 0x44e2538280821f 0x25520b4c7ef00ed) (w 0x2c3438941838fde 0x6a605f88d4830b 0x6a42b687cb0af9 0x15d42b586cd0636))) (q (q (w 0x15402f80410a8e 0x15c42bf810f133a 0x91e10c81188353 0x86408e42918352) (w 0x2442b442cf8352 0xa44167836906de 0x24608781a90432 0x43c2bd86d11279)) (q (w 0x15ac0d687b68353 0x1034188857f0afa 0x43c2c181a90a8e 0x1ab412282128353) (w 0x15ec132826d0de2 0x8660d48091021e 0x11bc1108ba515c5 0x16dc37881851336))))) (q (q (q (q (w 0x244087857b081a 0x43c20482190352 0x15ec0c284088123 0x43c20441a9821e) (w 0xbfc1ea846e8433 0x9143688712848b 0x43c2bd81a90432 0x1da10cc10f081a)) (q (w 0x15bc2be81a9064e 0x160c2bf850d0122 0x246087840d0432 0x148c40d8a2d0ad1) (w 0x6a617c8076821f 0x15dc36e875f0af9 0x15e428d80550aea 0x43c2bf829305a2))) (q (q (w 0x43e149854505a2 0x1da10cc3e10da9 0x1424089426d93ea 0x1fbc2c2807708ba) (w 0x15a401d80450432 0xc1c4f6851b01c6 0x2c56e856d0af2 0x15a2089c10f0ae2)) (q (w 0x2bfc4cf881b13da 0x1da089c5790226 0x144c2f542198f0e 0x28dc31942918be2) (w 0x1c942e886530ab2 0xb460058828859f 0x17c212cc24104b1 0x18a17dc57f0142)))) (q (q (q (w 0x46c50782ff802e 0x157a18fc00b0232 0x141c2af432f8dea 0x141c2f843478aca) (w 0xda6285800b0bee 0x2c2f8850d0be9 0x141c2c243838a16 0x19c4283866a8713)) (q (w 0xf7e1ea83bc879f 0x1da1f1c75f02e9 0x144c2ff43e988fa 0x2841c443eb8c0a) (w 0xda4285800b05f6 0x2e142898afc86d3 0x1d7406d86968713 0x142c4ca81c887f7))) (q (q (w 0x6c40d98388880f 0x144c33544298a16 0x5440e444358ca6 0x72221cc153029a) (w 0x726285827704e6 0x54c0a681511239 0x2cfc1cf8436889b 0x446285814b0222)) (q (w 0x1c4c0c282db1061 0xe3c204840d0696 0x2644202827485b7 0x106c21d852109c6) (w 0x2c17c84830222 0x1c7c22641118a16 0x261217cc421083e 0x23442048a5b0d4e)))))))) (q (q (q (q (q (q (q (w 0xbe408883d50d96 0x9241ba89148223 0x9221a5c4f10812 0x2d8c1a38311146e) (w 0x1c4c1e9839f0da2 0xb6c0ba83690696 0x2c17c8111079e 0x14342bf41118a16)) (q (w 0x53c203884c8493 0xb6e08883670392 0x44416d81c90b55 0x68a17cc50b0016) (w 0xb6c11882f90b9e 0x68e088850b0016 0x160a16dc11106cd 0x15c0ce42498492))) (q (q (w 0x6840d9813510ba 0x824153862d0cca 0x13d427881ed03fe 0xe0c0ac81610a16) (w 0x20ac11f817902f6 0x1eb40ac84f109de 0xa0c1fd82530706 0x142c00585ab04ca)) (q (w 0x4440d1814d0296 0x28a410c405785b6 0x27c0508175023a 0x99414183fb00ae) (w 0x142c00585ab04a6 0x52c16d8383029a 0x44412481110346 0x10241c883e280af)))) (q (q (q (w 0x217402c800b0066 0xe8428587830fa2 0xfe402b843906ce 0x2f9c4d240338f5a) (w 0x142c01981c9054a 0x15c21c83670742 0x4c08380d28067 0x1bc16e8035000a)) (q (w 0x1e94204840d0ec2 0x8a41d18a6112c6 0x4e28580570066 0x142c11382210711) (w 0x13240b783888067 0xcc4a880359316 0x14c420f845b08b2 0xd429840578026))) (q (q (w 0x5f449340358066 0x1be29084830016 0x1dc0378b0107d5 0x7fc01985210906) (w 0x10d40ac85310542 0x142c00580130522 0x41e35887da80df 0x4463bc89510625)) (q (w 0x116408388c10825 0xe243bc81110566 0x142c13b82730066 0x512083c0130a62) (w 0xbbc00f80630ffa 0xd40c388110762 0x123c39484290726 0x15c27284e9147a))))) (q (q (q (q (w 0x14c4083873900de 0xcbc31c401f8026 0x1c941678513006b 0x5d400981b100af) (w 0x1be285800b003e 0x1bc15081ff1601 0x2c148843502b2 0x120c03b841d07d6)) (q (w 0x14c428582770a42 0x10a402b406f8026 0x5d415182a704e6 0x142c298801f0016) (w 0x1d74009806f0066 0x4e27a80390026 0x2c2f38a6f0d35 0xce14e832a803f))) (q (q (w 0x30c00687cb0cb9 0x29bc0d9806100aa 0x3dc18f81190236 0x2c2c480390342) (w 0x31401982a304c2 0x4c140403389ba 0x1be164807680af 0x22ca083c10f0ae1)) (q (w 0x4c23341118026 0x5863868770826b 0x21fa0b7c3590c71 0x4c0f541798026) (w 0x61e19b807682f7 0x1da0d1c1c300ed 0x11dc03b41b18916 0x70e23c80768367)))) (q (q (q (w 0x1da0e4c47b00ed 0x11cc03b41eb8d7a 0x86623680768413 0xa52110c0130535) (w 0x11a40e742278026 0x8fe0098402839f 0x1da124c01307fd 0xccc03b42658906)) (q (w 0xa0e234833e8503 0x1da148c33d00ed 0x11c403b42958676 0xa7600984008537) (w 0x1da150c01307f9 0x72c03b41c7838e 0xa5e00982968397 0x1f22164c0130de5))) (q (q (w 0x229c03b42db88d2 0xbe600988e085bb 0x1182189c71500ed 0x1a2403b432f8026) (w 0xcde00986828667 0x1da19dc83d00ed 0x11a4174433d916e 0xcfe234897685d3)) (q (w 0x223a1a3c8ff00ed 0x11a4496434b88d2 0xc9e009832686b3 0x1da1b3c9c100ed) (w 0x27dc03b4369929a 0xe2623487a88707 0x1da1e7c4691295 0x11a442440cb8196)))))) (q (q (q (q (q (w 0xfae2348a0287c7 0x25f21fdc9d100ed 0x1d5403b43fd88d2 0x100651f807687ff) (w 0x1da201cac900ed 0x2b3403b44058f36 0x104e43a8076880f 0x1da214c90d00ed)) (q (w 0x245c03b4435947a 0x12e0258076886f 0x1da21cc8c100ed 0x11a4408444d9612) (w 0xf1e23483c688ab 0x1a4a230c73f00ed 0x11a421344678026 0x11ae2348776884f))) (q (q (w 0x237a0dcc0130371 0x11a45e7446d88d2 0x11c62348bde88df 0x2b52239c46916e5) (w 0x11a40ec44758026 0x1196232807683b3 0x1da23bc4691741 0x229403b44798d02)) (q (w 0x11f65a0807688f7 0x112223fc4690c95 0x4c052444988d2 0x8562348214814b) (w 0x1da036c01300d9 0x135c03b44838d4a 0x122e2348898890f 0x1da246c01311f1)))) (q (q (q (w 0x22d403b41918322 0x12462d98076891f 0x1da24ac87900ed 0x1f3c03b4497907e) (w 0x12ae23487428933 0x1f32257c0130eb5 0x11a437644b98026 0x21e23480868977)) (q (w 0x42a25ec0130e79 0x59403b410b8026 0x1316234895482cb 0x11721dac4690769) (w 0x4c00a445d88d2 0xa2e009828a802b 0x1da263c74900ed 0x11a40fc4485890a))) (q (q (w 0x11e234804683f3 0x1da13ac27500ed 0x55403b40d581aa 0xa7e234829e82ab) (w 0x1da264c0131355 0x11a4011405380a6 0x37606e80768047 0x1da09bc13700ed)) (q (w 0x11a418040f981f2 0x7760ee80768603 0x1da16fc2df00ed 0x4c1a643af875e) (w 0x64e0c980768027 0x1da1a6c8e500ed 0x11a411d44cb8f2a 0xad615a80768477))))) (q (q (q (q (w 0x1da1d4c3a900ed 0x61403b44d795a2 0x9162348244830b 0x154a03bc51f00ed) (w 0x1aa43024469968a 0xfd61fa85f089b3 0x922144c2890169 0x206c52c44db878a)) (q (w 0x13be505855a89bb 0x17da278c1250491 0x13c42f544f590b6 0xf141cb838f0ada) (w 0x136a278c58b06ea 0x17b43f385eb06ea 0x178c2d4854e89f7 0x49409581290ada))) (q (q (w 0x134c3f385eb09f6 0x49428c44fb8bda 0x17d427d84f489ff 0x17aa278c58b09e2) (w 0xcfc4a844fb8492 0x17ac09285570bda 0xdd41cb838f0ada 0x21642a7433f8b16)) (q (w 0xd2c27a45018242 0x10fc2f6838d070e 0x17c227ac33f0bea 0x17d41ba8ac7096a) (w 0x290c0d083f48a0b 0x23f416d845103c2 0x17d428285f70d2a 0x10bc5348a6c85b7)))) (q (q (q (w 0xb6c2f185f10356 0x17d42f784f50bd6 0x10fc2788039067e 0xacc1c7834a85b7) (w 0x5e42f042b38572 0xb6e5c782db067f 0x5d4252843f00ad 0x17c426085e68697)) (q (w 0x267c39143f586ea 0x153c278ca7f0e2e 0x13d609281290ada 0x153a1fac58b07ea) (w 0xd2417445058742 0xb6c1a542e98772 0x24c22287de8697 0x1eac1ac83490506))) (q (q (w 0xd2c14f87571012 0x17ac1ea82e90bda 0x23ca141c2db07ea 0x275a16dc2bf0606) (w 0xe1c1aa8a0f01ca 0x46c08c82db0572 0x38c1eb880b0816 0x2ee44e582a481cb)) (q (w 0x162a181c1310bc6 0xd56092834b87c2 0xd541acc3d50bd5 0x9cc53743558ada) (w 0x2ecc4ec82a70546 0x153c094835887eb 0x17aa1acc35507ea 0x17b409581270a0a))))))) (q (q (q (q (q (q (w 0x14141ac85e28a0b 0x282a1a5c34b06aa 0xd5608b8073009a 0x18421980950e45) (w 0x19e08d806700be 0x19e0338a7f0865 0x33c273816b0191 0x3fc0828a0b0446)) (q (w 0x1cc1aa804d0866 0x13603383f500f2 0x13402f806109dd 0x2db404c83ac809b) (w 0x134012802d0866 0xfd42f140258696 0x96012858b0a0a 0x11442f7842f065d))) (q (q (w 0x17d418882830666 0x102c26f88670be2 0x162c09285eb11a2 0x942b6834b0bda) (w 0xa945a98a6e809b 0x1dfa033c279110a 0x178c09885eb01ca 0x15b41a585ed00ce)) (q (w 0x99a012c04d004a 0x28c425f81e1019a 0x13613c840909ce 0x19e2b6870913b1) (w 0x19c097804d0bd5 0x2214012854f0696 0x102440184e6809b 0x19a039c2791016)))) (q (q (q (w 0x13403985eb025e 0x153c1a585ed110a 0x1a9c504404d804a 0x15b4205877f0736) (w 0x178c099812d0bd6 0x153c1a585ed009a 0x1d7c2f7404d804a 0xa9c2e2801f00cf)) (q (w 0x2e640ba870913b2 0x102c20483110722 0x15b42f585e30bce 0x162c0908129024e) (w 0xd2c012854f009a 0x15c1db8074803f 0x102c2b682f70e76 0x7c21f85b70a02))) (q (q (w 0x13d42f540258b16 0x962c58025009b 0xd2400f87ab0f19 0x17b444a840910ce) (w 0x13c42b681250bd6 0x74c21840738b16 0x17d403981a114de 0x22541a085f10622)) (q (w 0x4942f588670816 0x17942d384f10ada 0x162c00f85f70bda 0x15b45a185ea80e7) (w 0x1cc2a781210252 0x96012858b0bda 0x3ba026c04d0b15 0x92039c04d0bda))))) (q (q (q (q (w 0x2d8a03cc04d07a6 0x942f680958702 0xc204cc079009a 0xc638983d10642) (w 0x209c04c87850462 0x13401285ed054e 0x178204cc07900e6 0x17c435b803309fa)) (q (w 0x1b441c6801f0bee 0x13401285ed0e26 0x25404c80730ada 0x13401285ed00f2) (w 0x46c07a8a0a8067 0x153c090856d023a 0x1692039c58b0066 0x4842b685ed07a6))) (q (q (w 0x9402680330a9e 0x19c2f340798b16 0x1cc188805502ea 0xeac375406780f2) (w 0x87c033835b015a 0x1a1c3d2806b0ec2 0x4842b6807300f2 0x942f680330a9e)) (q (w 0x15b2012c04d0b16 0x49c2a7812301de 0x942f1812b0bd6 0x17ba012c5ed0b16) (w 0x1bac02a85f11246 0x942f380df1436 0x2d7a019c4f10a9e 0xce01280331416)))) (q (q (q (w 0x251c01285ed01ca 0x1db42f7404d804a 0x98c03a85f5087e 0x153c53783030b56) (w 0x17ac09885e3025e 0x94019856d009a 0x178a033c5f1003e 0xcc2b68131104e)) (q (w 0x194084406b80ce 0x27240ef80e30a36 0x1ac2f1854f04e2 0x942f58131025e) (w 0x9603380330ada 0x92019c0e314e1 0x17b40194025809a 0x187415685a0809b))) (q (q (w 0x19e160861c80cb 0x17fa035c21b09d9 0x1ce2fc858d0256 0x92203cc375047d) (w 0x206c37e40959756 0x279204cca2d0a46 0x4c416a40c9816e 0x3345598612819b)) (q (w 0xf841ea80cd820e 0x25c2688a9281ff 0x7c253841d0b1a 0x3fc1f081250016) (w 0x17fc2248336812f 0x7c253841d020b 0xf5404b80ff0016 0x267c4f685b4812f)))))) (q (q (q (q (q (w 0x2b7402b41099036 0x25c20e897f0016 0x3fc005801f094e 0x15e40908596812f) (w 0x285a07fcaff0ab2 0x7e408c811b008a 0x74e06d816b8e2e 0x76412988330545)) (q (w 0xa4240839d047a 0x1c5c0b5879d0152 0x19441ec872907ba 0x10742ff81bd0892) (w 0x2c00f809703a6 0x87c0ec8afc803f 0x2182014c2250452 0x9dc1398afd0206))) (q (q (w 0x46401482a3054e 0x7e04b801f015a 0xa6581812916c1 0x1d841ba87250541) (w 0x9dc139802902da 0x25c1e282a3054e 0xa2081c28d003e 0x894114821f03b2)) (q (w 0x25c146801f0206 0x49c5b0401f87aa 0x16a2014c8cb1606 0x4ac2cd410389a6) (w 0x1682095c6530c2e 0x7e20b5c563024e 0xc4c07b82d9120a 0xc6c00c801700aa)))) (q (q (q (w 0x5b630780610aa6 0x3dc05a88210989 0x172458c805505be 0x125a05ac16d00c2) (w 0x2064fd80810dc6 0x2042f187cb0c2d 0x17c02280431632 0x1542e480b50dfa)) (q (w 0x2d601284da8103 0x9b4243808b0899 0x256c407416d8706 0x201416e83d31156) (w 0xd9c1368187071e 0x17b43d5816c837b 0x1fec39141d3830e 0x61c40789510806))) (q (q (w 0x17b40b6826d0396 0xdd40de84fa83bf 0x9407d83fb0806 0x6f61e285ed02da) (w 0x17ac20183750169 0xcec0ef82dd07aa 0x12c1d440b5830e 0x72c0ef80b50e46)) (q (w 0x6f42f6816d04da 0xc5c2f8404b83a6 0x179c23c85eb05f2 0x17b40128373058e) (w 0x2f42018375030e 0xb4c1a988d2816b 0x23c1b984cb0386 0x12405a87230112))))) (q (q (q (q (w 0x61c2f68191077a 0x17b453c84fa8093 0x1241e28375004a 0x22407a87228093) (w 0x100c265844702d2 0x1bf2024c04b0092 0x295c319404b8bba 0x2d61f685588113)) (q (w 0x28ba0dec37d0a31 0x1fd430f41d381e2 0x9fc36141df83ea 0x5440a681530512) (w 0x267c38841e18bda 0x88e00581e08437 0x5440a9814d1469 0x19a2118c0570453))) (q (q (w 0x94c12b825500d6 0x1ae20f8421056e 0x2c5a11ec1ab0cc1 0x8c2124c9110746) (w 0x17b412486670942 0x199c24d823084c7 0x10142448bf30ef6 0x5340a9841b0842)) (q (w 0x12240b9427182a2 0x1cd4256822900ae 0x5440a9814d04e2 0x8a40cc88ca84e7) (w 0x9de0a98151029a 0x94c12e8b290b31 0x9cc24485c304ee 0x232c0f382490cce)))) (q (q (q (w 0x9ce0a6815302a2 0x9c439a84a50461 0x1084209848917e6 0x54c13985ed0836) (w 0xa62138c151029a 0x232c300806b0452 0x534138815302a2 0x1ac11e803880d7)) (q (w 0x5440a9814d1196 0x1cb410d406b8452 0xadc0a9802914a6 0xaf415d8151029a) (w 0xc1c388402980d6 0xaf415d82b714a6 0x28ea035c2630052 0x98c035802907ae))) (q (q (w 0x1ae0f28b048053 0x199c01c86610c6a 0x104c39a85ed0492 0xa45f98173080a) (w 0x534210841b0912 0xa6114815102a6 0x1540f7809f0e99 0xc5c582875f02b2)) (q (w 0x1cd40db85ed0072 0x101426384130c6a 0x108420d8bf302e6 0x8a40a88153029a) (w 0x198427b80290ca2 0x9ec3cc859882e7 0x534465873904a6 0x1944114815102a6))))))))) (q (q (q (q (q (q (q (q (w 0x8d401c81ab0052 0x5440a9814d1196 0x5ce0b986610452 0xca431a8a851609) (w 0x101459d8735031a 0x106c0b9802b0602 0x5440a9814d0842 0x8c40b9c4f70052)) (q (w 0x131c0d28b3a8437 0x81c38d41a582a6 0x81e0a881530e72 0x8c658b83971221) (w 0x1cdc1cb87070af5 0xadc0d287730dbe 0x180401486510842 0x6ac10d82070b86))) (q (q (w 0x53446582290072 0xa6330815102a6 0xa424d89290fb1 0x198411480390356) (w 0x232c10385c304ae 0x18040a88153029a 0x101432240298436 0x104c251865c840f)) (q (w 0xa601484210836 0x128432282310ccd 0x15c01485ed095a 0x692014c1730452) (w 0x2c109860102f2 0x5340a981510052 0x5cc25381a482e7 0x5440a681530426)))) (q (q (q (w 0x5ce014800b0bda 0xc5c25a84d5139d 0x199c0c68635160a 0x131c59d849108c6) (w 0xfe4014800b17e6 0x5440a681730b86 0x5ce330805702a6 0x81a0d2c2230051)) (q (w 0x108420d84a7095a 0x81e014800b0bda 0x5ce10381a502e5 0x1cd4333806b0cc1) (w 0x6cc59d84050922 0x108420d848917e6 0x78401c86350bda 0xa400581730ca2))) (q (q (w 0x15c0a98151029a 0x81c014800b03c2 0x1ae36682988053 0x5360ef81f50bf1) (w 0x67a01bc03702c5 0x8c02b41518052 0x58e01482be82a7 0xe2a0b9c0290d4d)) (q (w 0xa436b419f8052 0x6ce0148728834b 0x20220efc0291009 0xa443741e18052) (w 0x36014800c83eb 0x2542003c029000d 0xa419e42078052 0x86e01489908427))))) (q (q (q (q (w 0x1f12111c0290739 0xa44e942298052 0x8f60148ace8463 0x10e2124c0290ff1) (w 0xa422642578052 0x9c601483c684c7 0x11e2139c02915c9 0xa424142778052)) (q (w 0xa0e01487e684f7 0x219a144c0290e25 0xa453942a18052 0x8de0148236854f) (w 0xed2156c0290741 0xa442b42b78052 0xaf601488328577 0x9d215fc0290599))) (q (q (w 0xa40c442758052 0xb0601482d68313 0x3ba163c0291129 0xa40c240ef8052) (w 0xace01482b2830b 0x392166c02905b5 0xa401840e58052 0xce01480328063)) (q (w 0x29e20b6c02902d9 0x8f405d40298052 0x1a3a0a7c14f0422 0x84631382af0552) (w 0x8f615782a91115 0xc2431283110435 0x86e15582a90d0a 0xaa431083cb061d)))) (q (q (q (w 0xaa434242d38556 0xb4c01b42ab8556 0x8442e542d383ce 0x1fcc0ef421185a6) (w 0xb2612a82c885a7 0x10a211ec23d0c4d 0x15c544802b03fe 0x179400585330c1a)) (q (w 0xcc2c881230422 0x18b42e5800b0c1a 0x55c10885e5047a 0x10b43d085730856) (w 0xabc31382a9084a 0x8442f2823d0c5a 0x61c05f885e82af 0x55c25486230553))) (q (q (w 0x8442f2823d0c5a 0x18820abc6290c4e 0x18a40ab86250556 0x55c251836282af) (w 0x8442f285cb0c4e 0x8f410d862c8423 0x84426686210c5e 0x1bf20abc62902ae)) (q (w 0x846553872d0a46 0x11da10dc7c1000d 0xaae16c823d81ee 0x22c11d82490f79) (w 0x11dc12889bb098a 0x11dc07b82eb0556 0xaac11e84c48117 0x22e23b808b0f8e)))))) (q (q (q (q (q (w 0x3dc11dc0bd0229 0xaae4a08476847b 0xaac05e80b70df5 0x133423b808b0302) (w 0xaae54484b68117 0x1312157c0550239 0x2fc05b80f70276 0x2dc37f42d5855e)) (q (w 0x112c12842d789a2 0xabc16a82d685b3 0x112216ac2af017a 0xf142558097012a) (w 0xac15780ad103a 0x25616a808b09a2 0x250c157c96108a9 0xbbc04a818101f6))) (q (q (w 0x71204ac08b05aa 0x1e8a0e2ca2d1036 0x4cc28842d5945a 0x19d430c85f10abe) (w 0x168c019865a85af 0xc3a16dc1230262 0x18fc1e182e71546 0xc1c08c80c3011a)) (q (w 0x79c28d80e300aa 0x19da062c64f018a 0x19c455185df00f6 0x170a16ec02b0cfa) (w 0x2e9412f83d30062 0x159416e832b0576 0x168c09281210cb6 0x193c16d861f018a)))) (q (q (q (w 0x1eac22383828063 0x27b423d82890322 0x17c37d40c5830e 0x159428d8a2d09ae) (w 0x196c092812f0b46 0x79c018808b018a 0x61c16980d48063 0xb4e09184ae818b)) (q (w 0x55c02e805b0001 0xa4c35c864c8003 0x2c13f807c80b7 0x1d3203ec6af00bb) (w 0x9fe2d7807d08fe 0x1f413f81f308a5 0x2a943a6807c83e7 0x14cc0f9890b1692))) (q (q (w 0x2ee03e80bb00ba 0x14cc203834d0edd 0x225c05d807d00ba 0x250403e40bb80fa) (w 0x53e0a7821a83e7 0x46c10dc0f700f9 0x10c48581f284ff 0x17602e853304fe)) (q (w 0x17412881f10231 0x2b8405d807d0436 0x15a03ec4b900bb 0xc6405a40bb80ba) (w 0x2d602e810b002a 0x1b2085c3430c79 0x7c632a835b0db2 0xbbc4a18181055d))))) (q (q (q (q (w 0x60615884b701f6 0xc4c41181870fed 0x13aa0f9c0bf038e 0xd4c2bf8441041e) (w 0xbac0b1819f06ce 0x6cc13b82290caa 0x2f8c33a84cb10a2 0x18640f9802b16ae)) (q (w 0x67e02e80bf0016 0x124a0f9c9ef0e99 0xe3432a830b047a 0xb9c17581630182) (w 0x60405780950c72 0xcb41db819f096e 0x67c05f84b703e6 0xc141c9846683e7))) (q (q (w 0x6cc32a886d0182 0x18641e283d507c2 0x2bc15881f30016 0x3060cf84b70302) (w 0x3040fe80190e99 0x6605f819f096e 0x7f400c80b90271 0x2fc0cf81810182)) (q (w 0x1be05b806e8033 0x30602e84b700ad 0xc943708bdd04f5 0x60602b813981e2) (w 0x12f20cfc05d0056 0xa4407883bd078a 0x1bc32a86750c92 0x12e4335419f833e)))) (q (q (q (w 0x19520d9c64900ba 0x2d5c0b383d51782 0x3c41de87170366 0x6ca0b3c06f0522) (w 0x59c0cf83df16ae 0x1be14880f100de 0x140f5886907d1 0x3c414883c300de)) (q (w 0x174236406f8012 0x3c416c83c282cf 0x143c2f8419f919e 0x7c20f9c05d0332) (w 0xec40f98675010e 0x138a043c3f904a6 0x21c0f8c3bf088a 0xce4324806f000a))) (q (q (w 0x3c43ed833502c6 0x7c61ea81f0810f 0x2e140f880870ca9 0x9441258adb02fa) (w 0x67c20e8619119e 0x21e03782b101e2 0xfc0f8886d0c31 0x3c404382510e96)) (q (w 0xfe03782b1119e 0x21e07888cf0495 0xef20c0c05d0301 0x1bc0c0803f07fa) (w 0x21f20c0c0f1010e 0x281c1db805505ce 0xfc1fe83390c92 0x15c043806f0302))))))) (q (q (q (q (q (q (w 0x30201fc05d0272 0xfe037803f0272 0x66202bc05d1625 0x174088406f80ba) (w 0xa9c1f3840a810f 0x44602e819c8183 0x88209cc05d0335 0x17414c418180ba)) (q (w 0x66e02e82268333 0xa5a0cec05d03d9 0x1740f7419f80ba 0x7be02e8a3883db) (w 0x14920f8c1570a55 0x17401c415782ae 0x7ce02e879e8073 0x12320fec05d0f69))) (q (q (w 0x174377420f80ba 0x88602e84c88437 0x9620bdc05d02f5 0x1740a9422780ba) (w 0x17602e806a82a7 0x312035c0bd0231 0xda114c4cb0052 0x127c1bf403783ce)) (q (w 0x8460058210847b 0x17a212cc00b07c5 0x2c360427b8052 0xa4624e8b9284ff) (w 0x8ca02bc49d00ad 0x2c3c642338016 0x40600481008527 0x2ea14bcb8f0175)))) (q (q (q (w 0x61c1de42998056 0x4d42118110854f 0x193c1f980388223 0xb665af828c855f) (w 0x2ea16dc4cd0175 0x9bc11e42dd9536 0xf540aa42df8afe 0xbde0ff818082ab)) (q (w 0xf0c0b68045027d 0x38c28d83071656 0xc064f681870016 0xc0457f881b0709) (w 0xe12181c12513da 0x2bfc182c81b13da 0x221414382668613 0x158a143c09704cf))) (q (q (w 0x5ec0e2430b82f6 0x94143808b0616 0xc24181812f0016 0xb2c5d8412f824a) (w 0x5ee5dc858d174a 0x9cc44880e102e1 0x4940bd84f911e2 0x54a070c12f1772)) (q (w 0xc040a9c235094e 0xc14070800b004a 0x129c18040e1824a 0x73c466829882f7) (w 0x13e4516817b0602 0x2c01280e115fe 0x129c0bc40e1825e 0xfe40708112825f))))) (q (q (q (q (w 0x44e048857881c3 0x4020bdca2d09b9 0x46c064803b05ca 0xee13c88850232) (w 0x7400587750175 0x5c407080e30076 0x46408d80c90086 0x16d201dc0e101c6)) (q (w 0x8d43988a25105a 0x4242ac40c99036 0x44c01d85970242 0x4bc0b6403b81c2) (w 0x27b40e9813f0203 0x42640d800b004a 0x2dc09f81010dfd 0x2c01281090232))) (q (q (w 0x140c08c41019036 0x42609d80f70fbe 0x267c080881b0e62 0x1544090858c8203) (w 0x157c090859c825f 0x6b43e5859a82e3 0xacc0c841ad80b2 0x164c0d68548838b)) (q (w 0x6b6080800b004a 0x9142b28a990ac5 0x10341e28185003e 0x251438042738812) (w 0x712143c2d10526 0xa1c14180c102e6 0x9cc1c3838f03be 0x4bc01d81ad0242)))) (q (q (q (w 0x5c407081130202 0x30608080e10226 0x3044a3800b01c9 0x4842d1403b8076) (w 0x1ac08440c18aca 0x9640b4406b81ee 0x46c0358043008a 0xee01d873101ee)) (q (w 0x1ae2d081210ac5 0x2ea01dc03b0071 0x22c05d40e1894e 0x10426b80628203) (w 0x42601d86e70dca 0x344de822510c1 0x221401340838106 0x10403182bd000e))) (q (q (w 0x1c24003c6e70dca 0x7c1f78248804f 0x2b437380270766 0x7e084803b1732) (w 0xa940d087cb0a69 0x734136878704a6 0xe4041813f0dfe 0x7c40d81031766)) (q (w 0x2b400580251732 0x36c372804100aa 0x9b200fc03b0dce 0x104041813f027a) (w 0x20e26b86e4804f 0x2b437380270dc9 0x70a013c03b0106 0x23c247839702b6)))))) (q (q (q (q (q (w 0x20c0138145052a 0x7c37386e50082 0x63c49840278076 0x78c06980cf072a) (w 0x2b437288270546 0x9c01d821f0296 0xee1c883aa804f 0x2c041c0e10049)) (q (w 0x7e00f80270116 0x18414680bd16bd 0xec16c4027803e 0x4640088061003e) (w 0xe44013403b817a 0x4405e803b01ae 0x157409986528023 0xdc05d40278c2e))) (q (q (w 0x2f4008811c8077 0x23e13d84088023 0x102204bc08b012e 0x33e05e836d10e6) (w 0x7c17680970175 0x6c067838f08de 0x7c008806105da 0x154c090858e8037)) (q (w 0x6c08e409781b2 0x8a4176401b817a 0x2f4008801b1036 0x3942044011803e) (w 0x1ccc035401b87ae 0x61411882450182 0x102420683c507a2 0x36437e406b8122)))) (q (q (q (w 0x77c01482a10776 0x27b4008806b070e 0x2b405f801b07be 0x6c0a6801f0232) (w 0xf7c08c80ad017e 0x20dc0b6401b803e 0x74c09f8541004a 0x3d407186bb042e)) (q (w 0x4400f801b01b6 0x20dc012401b93da 0x1aec10b81d30a82 0x7c06d80f501c6) (w 0x6c0c389ed0022 0x150409182468053 0x362035c9ed0022 0x1ae03586e7133e))) (q (q (w 0x244090899f0aa5 0x1ac2c786fd0dce 0x1ae4f68011003e 0xf5c40582cd0581) (w 0xcb4014806b0dce 0x20c0b6401b8036 0x27b4008813f0f66 0x2af404182628053)) (q (w 0x54c09b406b815a 0xbb403487a3004a 0x27b400f802900d6 0x12c2da40298036) (w 0xa34056811700be 0x4400f8029019a 0x1e72014c01b13da 0x3d4025c0e30096))))) (q (q (q (q (w 0x7c4f6801b0052 0x21440b140298022 0x1e8c0a3822e80d7 0x34419880d3005a) (w 0x7c118892b069e 0x2b41c881d10022 0xc2016c391081a 0x133c153802507c2)) (q (w 0x1a407182d50046 0x6c08382ed019a 0x12a018c029003e 0x7c4f6826308fa) (w 0xc601880ad0022 0xc401184d100e5 0x6e00d8029003e 0x46405f87310305))) (q (q (w 0x46c02280430036 0x2b8a014c01b01e6 0x50c0a2812d0dca 0x1bf40078063028e) (w 0x4400f801b0e62 0xb40a88812801f 0x7c00d87310dfa 0x3e014800f0022)) (q (w 0x2b406485d90231 0x4400f80cd051a 0x262008c00f0036 0x41c176817b0262) (w 0x6c0078011103e 0x140c3ef400f803e 0x6e101819c8023 0x7e19c80b706dd)))) (q (q (q (w 0x1212014c4270175 0x1304335402d8502 0x94c0cc40318c6e 0x210425e863c8097) (w 0x88c22c825680d3 0x21c0284083874a 0x26610682d28123 0x60205bc3430315)) (q (w 0x8f42b840c1835e 0x33e23b80ba8193 0x19d2068c14d00dd 0x21da034c4bd00d2) (w 0x18fa069c4170832 0x11bc05d40d796b2 0x39634c80ba81b7 0x36a079c2af0ac9))) (q (q (w 0x3042a840db899a 0x3161ea80c48183 0x37425e84b105c1 0xf1406a41038a1e) (w 0x356260884106ea 0x42612182190d61 0x44e30484cf0cf9 0x187a084c1090fe5)) (q (w 0x13c2fd411789fa 0x84c52f84c2809f 0xa22090c18704ca 0x242091c4090da2) (w 0xe7c1444091801e 0xc8a091c123058e 0x722096c40b1016 0xe642a8412f8882)))))))) (q (q (q (q (q (q (q (w 0x9fa09bc6030bf6 0x24e1ff84990126 0x210416280d30455 0x34e1bc8377062e) (w 0xe409b80070315 0x25fc5cc8215138a 0x12dc34c81d912be 0x38401584d106ae)) (q (w 0x129c06784a7020a 0x3d417781f8800f 0x2b40bf40098012 0xf7412483af0362) (w 0x111c13f81910386 0x2c0b6818713da 0x27145cc8ae8815b 0x7cc2aa85751766))) (q (q (w 0xdec01c8aeb0e5e 0x18f40fd80ad0316 0xb7a070c00b0c72 0x1c944cf853914fe) (w 0xdec0da803f047e 0xec07080ad0316 0x27140c64105800e 0xe41cc85631766)) (q (w 0x62c11f89651732 0x19bc33a8317015a 0x1c01d80e1020a 0x2dc0c3883a820b) (w 0x1e2c18b895f032a 0x384082811316ae 0x2bf205bc03b000e 0x2e641678bb3138a)))) (q (q (q (w 0x38411e857881c3 0x1964056818b058a 0x2dc00e86530c66 0x26ba003c0070076) (w 0x10ec21a8b95092a 0xa6400340938126 0x2c14b4007806e 0x2b6003800b053e)) (q (w 0x12411f80930e55 0xb72049c00b0bd6 0x24c03a800b0092 0x1c2f58a6b015a) (w 0x2d404440078016 0xf540474015802a 0x138c21e82e88113 0x2241ea8409056e))) (q (q (w 0xd2409783b8811f 0x7d40b18b21108a 0x1c240788109039a 0x554204880b034a) (w 0x224049c00b07aa 0x2b6003808f0113 0x2b405ac02b0075 0x2de23d8276815b)) (q (w 0x652067c037019d 0xe640f9809d01de 0x2d5c0fd803902b2 0x38601d878b0226) (w 0x2b406780b70316 0x10bc2bf40ad800e 0x2d405640cf80ae 0x1460078050815b))))) (q (q (q (q (w 0x3fc082c3e104cd 0x150c0f2853881ff 0x2e6453f89c515d2 0x4de5d9899f0e2e) (w 0x3c60788aa90231 0x2d6c0308aa90239 0x4145de82c501e2 0x2594113899f00a2)) (q (w 0x12b4007800b026e 0x164a078c00700a2 0x15543b88129060e 0x4f60b0830c826f) (w 0x4f4054891b0239 0x1c5c0288137058a 0x7540948592823b 0x282408d80550ebe))) (q (q (w 0x14408e82ef01ea 0x3c439282cf01fe 0x3c601c800700a2 0x267c38b8a7f0a69) (w 0x494082859a81eb 0x31c08640ff8afa 0x22145af83e104f2 0x1574094859b01c6)) (q (w 0x3c432980ff01ea 0x7bc31b40c7800e 0x150c26781fc81e3 0x16d43b885390dfe) (w 0x267c38b8a7f0df6 0x44c0f9819481eb 0xe40ac80f5010e 0x3d6063800700a2)))) (q (q (q (w 0x2d5c0fd83990139 0x14407a8039010e 0x19aa043c0c7000e 0x21c329878b01e2) (w 0x31c0038051095a 0x21c0158090810f 0x1f9408d4087800e 0x1a048c00f0232)) (q (w 0x1e043800b004a 0x3c003808f0125 0x14400380e1015a 0x1a043c0b5015a) (w 0x178435c81790112 0x86a044c0870016 0x17c404485f700ea 0x1d600586b9010e))) (q (q (w 0x2262a7839902e9 0x21c2f783270bc1 0x2dc044408f8016 0x2c2f385ef0246) (w 0x21c2f8808f0072 0x1e03a80070016 0x1d600381790bf1 0x2a2401c4087806e)) (q (w 0x2ec01180730113 0x81401b80070c0a 0x39401b8179010e 0x34c0ba4073806e) (w 0x35417a408781aa 0x184c30c80b30c1e 0x103c3d3408f800e 0x214c0b680bd06e6)))))) (q (q (q (q (q (w 0xfc29c860503ce 0x29fc067866a8127 0x5d411f81b90e4a 0xdc29c80dd0126) (w 0x79c335803f040a 0xf84354806e8127 0x2243028093103a 0x23c02d8205000e)) (q (w 0x29c0f3803900e6 0xe4039808f040a 0x1864075807a80b7 0x14d2037c0070c2e) (w 0x38c40e836916fa 0x1c013812b07c2 0x38c40e8b7e811f 0xfc436855f07c2))) (q (q (w 0x4c4087808f074e 0x3c028806f0266 0x1be039803900b6 0x1954319869115e9) (w 0x16c028806f0ca6 0x21c260405b8072 0x19d4337863d03ce 0x20745be854280df)) (q (w 0x1544b383e101c6 0x194098875f021e 0xc5c037805100ce 0x196431e86750cde) (w 0x1cc003805b0c3a 0x17e408b861880b7 0x16c032c037000e 0xec0448b5680cf)))) (q (q (q (w 0x19e02d8067040a 0x745ab83a70f15 0x19c02880650076 0x44c05d401d80b6) (w 0x7602d8037003a 0xde156853f0c1d 0x181202dc0eb0191 0xdc2b840658182)) (q (w 0x564062817503e6 0x79c00386171716 0x31416f8174806f 0x14440d587e9055a) (w 0xdc10281e70556 0x19e00e803b0072 0x342037c0070161 0x19c03780070066))) (q (q (w 0x57a033c01d0076 0x11c2688023057e 0x13a410c81ba8047 0x11643f982eb0212) (w 0x4ba023c3d50486 0x139c14783b903ae 0x58c59083490666 0x10244058047057e)) (q (w 0x1c1ea8033034a 0xdc011800f008f 0x74033803b0072 0x2d5c22b807a806f) (w 0x19c028803b0f16 0x11a01bc039006e 0x1a640898047818a 0x2d401b801d0076))))) (q (q (q (q (w 0xde101819e803b 0x184c30c81b50c1d 0x2c6416b403b8c3a 0x8e011847680cf) (w 0x10d2037c0d70c71 0x1ce3ea825303ee 0x195203dc2810779 0x148c2cb408786c2)) (q (w 0x332044c2ed0b6a 0x2d642fb408f8b7e 0x29e5ac86fa8127 0x742f080930be1) (w 0x29e05385388127 0x1342c581ab0591 0x1c2f185e10be2 0x8744c640ad803a))) (q (q (w 0x2e3c00e833e8163 0x13042598134816b 0x13440ae804f1512 0x1d40d580bb0d32) (w 0xa64027c46f0072 0x84073837080eb 0x2e41c48471079e 0x8605a8075017e)) (q (w 0x193203ac0e711a9 0x62c252804f0056 0x8601c80070042 0x8430283270cd5) (w 0x156402c830c8043 0x194a027c6330e4a 0x8422480bb0946 0x12600e80488043)))) (q (q (q (w 0x61c01781ff1795 0x1874003861701ba 0x29405f80070d7e 0x61c28e8bca805f) (w 0x12401780bf016b 0x132a017c0390042 0x1c30780bf01ce 0x211a05bc0210092)) (q (w 0x132c035837500e2 0x1ae15a80bf030e 0x84024802f016e 0x24c039872a805f) (w 0x178c2f38a6b047e 0xe4010801d000e 0x2cc1784049805e 0x1c941b24071800e))) (q (q (w 0x76c31b842f14fe 0x29fc01e40938c7a 0xc3411f837b12ca 0xc5c0098317058a) (w 0xe405280710126 0x4e024802f0316 0xbc0c5800705c5 0x18da01ec0130056)) (q (w 0x180a024c02b00fa 0x2ec2548ba914fa 0xf40d5804900e6 0xbc0c580130056) (w 0x55a009c0390042 0x1fc1a2830f0002 0x1a41af82e705e6 0x175413781030522))))))) (q (q (w 0x2ec18a80190316 0x197c2dd866b0e16 0x8400e85f10c72 0x600986750072) (w 0x17c4003806b0c31 0x4010801d0026 0x401580130366 0x29fc3ce8abc8003)) (q (w 0x62c04382c5009e 0x19540038613016a 0x8400e85eb0c66 0x432c80390ca6) (w 0x27 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123157785354272),(3,1581242),(4,14362435699),(5,1581239),(6,98967590600851),(7,1761313),(8,968376735631597706),(9,1117015865373671456),(10,343041848581009887233731777412559733973024),(13,4353724365610353369110),(14,1523767),(15,14497276051),(16,123157785501728),(17,8301872570327672299553),(18,12214255649),(19,1008911879311769633),(20,136353804140659),(22,136904366006386),(24,56081603297312),(25,1843357),(26,648579924831633455),(27,292766964819165209),(28,46),(29,9150593972435423854624),(31,1204336),(35,1139547060267597938),(37,103908211294240),(38,123707273224246),(40,704545),(41,1139547609419292786),(43,4464575984431777832985),(45,64684615583720634967392311),(46,79169199767584),(50,6862837349504315228192),(51,74960485185565617835221039),(54,909811793634459680),(55,9297510329658636623904),(58,532360766071300863632291258400),(59,1121515066619011186),(60,119303521828896),(61,120960574505074),(62,8188125271),(64,7084391977708732424256),(65,1139547609486270578),(66,116560246309013),(67,67705454253605977319661600),(68,554655171647659662982215114780),(69,138552894513267),(71,8265006136766118346785),(72,819739804778512417),(74,118205755318287),(75,7084252369418885275673),(76,544971292999393305),(77,9150422813657874776121),(78,1135009370343432208),(83,623965910684152474946026987552),(86,1013412182953943072),(87,842273747645841542),(88,136904298651801),(89,105559626489920),(93,999542),(101,1121530462801936498),(102,1008911880117485601),(108,702645114417717281),(109,16644022387),(116,102816619348115),(117,117660629655616),(118,1139547057717338269),(119,15100747921),(121,76170222490771708669861967),(124,134152969150578),(128,138552894472307),(131,1008911879848075288),(133,9150021957557917696032),(136,35969712561610621612056590),(138,84672462856327),(144,139104932782194),(145,16711950481),(150,123709823746192),(156,26391433527310),(157,94018043199622),(160,122105197422654854925770786),(167,1121499123834781831),(176,5387097863744825712655),(178,842273745968218226),(179,138555109040240),(181,9150287701274698194977),(183,79172353777679),(186,14362787926),(188,7919788091),(192,35737886392352),(195,14430134386),(196,136904298438801),(197,14362820694),(201,1139547609688113266),(204,35738154827808),(205,35738154893360),(207,35738154893344),(209,102816485367922),(211,14094516411),(212,1139547610090487922),(222,4612122915422146371609),(223,8264789925495929651214),(224,76170591209447962200899616),(227,102816619585650),(229,102816350888050),(231,819754100241612915),(234,648566180465999886),(238,869297544567668850),(239,123709622509772),(240,136904298930380),(244,10402971760),(245,842271545871089778),(246,531454995955236886),(248,1824012830304206920),(250,123709622419609),(252,963881381267652723),(253,138550948356174),(256,9298167905237917990945),(259,136903762043084),(260,124808731189362),(263,9150404799259365212192),(264,100615851221056),(267,105563519238208),(272,508942496047562769),(275,74961665777190732219211823),(281,1116993322700849286),(283,16980385979),(285,118207835938951),(288,1008906378531954727),(305,118207835979890),(306,139104933027954),(308,1139535512979595432),(309,549504033309073455),(312,1139547060267327603),(314,9335174016363585175666),(318,1286159),(322,9298023808193931870364),(325,9297861610429370196000),(326,1008911880117420065),(331,12214812787),(332,16711630966),(333,134704335839346),(334,53332488618016),(340,1121520016703283314),(342,139103321661585),(344,138546720432240),(349,15101296827),(353,4353868498393367126038),(357,136902151200949),(358,66498742439654141279289496),(359,123154966773847),(365,8389574771),(366,14362787962),(374,1008911879848984609),(379,101709188038688),(380,436897547735916576),(381,819738702582046743),(382,100615448510550),(383,83022792745098),(387,1286279),(399,963876433465376912),(402,14362271856),(405,1540283),(417,544988887064903712),(419,111063224967282),(424,100063074705447),(430,4612194960922563051549),(437,4464621029226292305958),(460,4169428079254035619857),(470,819754099772031030),(475,14765605051),(480,828762946549137542),(493,4612231007314452414493),(498,557138306461838821665126088838),(500,124258908258418),(501,6863013036624933150835),(507,819734300173066256),(512,9298276030114096889970),(520,508950193299922958),(522,136355885326525),(526,16980123835),(538,1139547610761625714),(539,1121511768487010418),(553,12550815883),(554,129755929460851),(555,1135009368933851207),(558,1134990677236408344),(559,1135031362455199883),(560,1139547609419415666),(562,828762947287335026),(563,1116976276981907488),(564,9150449851753615007760),(565,14362271859),(568,7986896974),(569,136347428741198),(570,508963937799495697),(575,963873134192189555),(581,136351656632435),(584,1121512317907263602),(605,842273196212314227),(610,6899902032168378056819),(620,864793393506418749),(633,1008911879311573025),(639,563003285641076761),(650,508942495175229478),(653,1286286),(657,10537279627),(666,80273610948710),(668,80273610948720),(673,1116972981198831736),(677,508960089509019662),(726,968389381491712064),(730,1008886590141939808),(735,12282175630),(747,67705232969259177191153689),(837,12617998475),(847,4464621029225755320337),(853,10268819591),(857,16644751479),(858,12282183815),(863,136352327721024),(866,1116998272986169441),(884,1135012667535532079),(891,16980074653),(892,8264992611671437213754),(894,864771402066083904),(895,837749804301860922),(901,16643973232),(907,1253523),(912,963875885588340800),(914,15033565265),(918,12282110087),(921,563016481593065532),(934,12550586510),(935,118761685704851),(936,824241204979908742),(943,463918595744325646),(946,1139513521673158810),(948,837755299443515453),(952,80273610948686),(960,103366643605651),(964,1116998273120780461),(977,118209782104209),(981,14765670587),(984,14161232019),(985,968374534997622918),(990,120960708993171),(993,1400971),(997,463901001410535438),(1002,508942496047685664),(1005,16980222106),(1007,12550815914),(1009,8265006136216093573167),(1023,4169428084752130891790),(1027,475414919653802221417068355616),(1029,15101296841),(1030,1720459),(1035,7084369463005371957271),(1037,14429593735),(1038,1802379),(1046,10335953035),(1061,4538335941879778246681),(1066,15101173914),(1074,12617998514),(1077,124808664146098),(1080,14161469587),(1094,12349530259),(1116,684626315714240545),(1122,106115422855322),(1130,7969961798434873278543),(1142,12617998490),(1153,14429913271),(1155,35666890743346460969328665),(1165,644071377401937999),(1191,1135043461982617789),(1202,1117015867252736089),(1209,12282183827),(1222,136904298659993),(1231,1187979),(1238,4353868498392762753046),(1240,819740352722198582),(1267,98416425255046),(1270,1761427),(1279,138554371711148),(1280,508942495175229454),(1287,963870386017198219),(1312,139100771664029),(1314,1139547610761617589),(1321,1499283),(1331,14094123101),(1343,10268844167),(1345,770151273629868046),(1357,14362787959),(1361,138546787311687),(1363,12282208403),(1370,100616790794378),(1374,12282183833),(1420,105562780344367),(1428,12617998493),(1429,12953542813),(1443,864770297587687439),(1455,1286294),(1479,12214788211),(1490,106115422855313),(1499,9298122867041077305433),(1500,136902151053457),(1517,136347428741232),(1518,7986897008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570766 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x196400980ab010d 0x4309801d0bd6 0x702009c039000e 0x6ac01085ff0242) (w 0x430986550072 0x4a00cc013000e 0x640c540138532 0x432980130952)) (q (w 0x182c138809a8003 0x5e400080db00ca 0x180c34f85508027 0xb3200cc6090bf6) (w 0x202c2058abd0572 0x861eb80e3025a 0xae01c80ad0001 0x294c4cf872d0df9))) (q (q (w 0xbc23a8552805f 0x183c30b861d085e 0x201a017c0070c32 0x150c37f80a7055a) (w 0x1c529899f0e5a 0x401c802b005e 0xe4015802f0026 0x267c39682328027)) (q (w 0x64302403d94a6 0x64023806e8033 0xac0178013007a 0x18a009c0010072) (w 0x146c18383bf008a 0x2802024c3d701c6 0x8e412a854900b2 0x4c01c80bb0faa)))) (q (q (q (w 0xf4024802f0032 0x4e00080390056 0x12400984d900b9 0x4003802f007a) (w 0x4e14c802b0072 0xac35982f71205 0x1afc01c870b0356 0x1f5200cc013000e)) (q (w 0x12a430b804f8ed2 0x294c3d1818b064a 0xac01c80070312 0x17600080190026) (w 0x154c5a3831b0221 0x2c6430c860f0c2e 0xaa40c54065800e 0x82034c4a30952))) (q (q (w 0x13c000802b00ba 0x64034805d00ca 0xe4000802b0026 0x4c00c80690cd6) (w 0x15fa000c02b0002 0x17c2ce85bf0132 0x148c04740138a46 0x1cb4529823300be)) (q (w 0x740008025000e 0x1c9448d85be8033 0x1c27982ed004e 0x74000802500a2) (w 0xbc01240198032 0x2ea015c001003a 0x400786b30046 0x8e01c80190056))))) (q (q (q (q (w 0x74000803d0049 0x7ec22b8410805f 0x16fc02a80bb013a 0x9400786b300a2) (w 0x12406c403d803a 0x40118047007a 0x6401c802b005e 0x1cb400985388033)) (q (w 0xfc33a86050c32 0x740008025000e 0x49c5af859c8027 0x4c45c855f0156) (w 0x401280070c32 0xf02009c019003a 0x2af42df888d0082 0x4c40444019843a))) (q (q (w 0x33407e8aa70422 0x663968019020e 0x2ac2df83eb08c9 0x2a9c55e80df043a) (w 0x1c00c828d05da 0x48c011c01d004a 0x8a015c0010026 0x7401280130042)) (q (w 0x15c2010c0010056 0x84017c0d9012e 0x4c011802b0162 0x740008025000e) (w 0x1e0f881408003 0x41c39685230bad 0x21c40fc401385da 0x3cc338401d8786)))) (q (q (q (w 0x8e11a80008043 0x2015c41d0001 0x68c000403d81da 0x11e12f80008083) (w 0x2027c17d0001 0x3ec000405d83d6 0x19607b800080bf 0x2034c24d0001)) (q (w 0x92c000406b849e 0x1c6128800080df 0x2039c1c70001 0x72c000407f84c2) (w 0x8e01186f8810f 0x2044c86b0001 0x2314000408f868e 0x25e47680008127))) (q (q (w 0x204cca450001 0x1e04000409b9482 0x29621b8000813b 0x2053cba50001) (w 0x3a400040ad88fe 0x2d659480008163 0x205bcb2b0001 0x1eac00040b988a6)) (q (w 0x3161db80008183 0x2063c32b0001 0x12ec00040c9846e 0x3463458000819f) (w 0x2069c7bd0001 0x9a400040d5834e 0x3660b2800081af 0x206dc4c50001)))))) (q (q (q (q (q (w 0xaec00040dd90ca 0x38607c800081bf 0x2071c1dd0001 0x1bdc00040e58596) (w 0x3a63ef800081cf 0x2040c0810001 0x53c00040af815e 0x3c63a6800081db)) (q (w 0x2079c7650001 0x8431f40018022 0x4c06640118cb6 0x8655a811e8027) (w 0x66203dc3d100f5 0x1342c585f704ba 0x16c30e404d8bc6 0x3d61a1817480b7))) (q (q (w 0x3de17787c308a9 0x2ea01ec03d0135 0x65c4ff409b97b6 0x17c3e180f700d2) (w 0x138403440f9903a 0x1f0c40e805f01ee 0x13e02780f280bf 0x1a6105825b033d)) (q (w 0x3ce00586c50c25 0x7c07bc13b01b5 0x1940ba881b040e 0x4540588750803f) (w 0x7e032801f05fa 0x2c608d82ff0231 0x1943ed805f003e 0x15c440b89ac803f)))) (q (q (q (w 0x3ae1ad861301d6 0xe40d5804b0139 0x27654180e88097 0x1c5c075804b0231) (w 0x7c25280f7007e 0xdc2f8404b819e 0x1bc12987d50afe 0x3ac2228099039e)) (q (w 0x1453f80db03f2 0x12941ad80390096 0x2c201bc065003e 0xde0328037019e) (w 0x2bc025c44b00e1 0x3b200ec05f003a 0xdc032801d009e 0x241a00ec01f06b6))) (q (q (w 0x196c55185f7176e 0x5d45c784cd08ba 0x5d4075826b003f 0x2e3c01f87170202) (w 0x8ec00f80ba806f 0x33c01b80f714fe 0xde5c7801d0072 0x42027c08b052d)) (q (w 0x2e3c00e804f05b6 0x186201bc065006e 0x2af45db404f8102 0x18fc32d831705f2) (w 0x2ec26682b10116 0x235200ec037003a 0x194c18b80bf00f2 0x128c238846b17ba))))) (q (q (q (q (w 0x760328037003a 0x16142bf835d0acd 0x3da01bc28b0406 0x1c5c07b406f819e) (w 0x39c14680cd105a 0x1e608c811b002e 0x234074844b01a9 0x3c05680f713ce)) (q (w 0x7408c811b002e 0x2ac00c82ec8133 0x7403281190132 0x83a00ec03b0033) (w 0x6400e803b8356 0x7601c8717007e 0x1bc00e89ed02e9 0x47c05e80f4803b))) (q (q (w 0x184c059861d0102 0x4e2040c0050c32 0xec054811f00aa 0x6401c80810356) (w 0x7400280db02ee 0xe411d80668077 0xec32a8019003a 0x83c034800680cf)) (q (w 0x2ec42583cd0792 0x122c17d857f0586 0x1e33a85bb0cbe 0x29fc58c816f0271) (w 0x59c01e859d000e 0x18e432a806702ea 0xe406d81770076 0x6400e8081000a)))) (q (q (q (w 0x64079400580ca 0x2bc04e4007800a 0xe4045809500be 0x3a402a8020803b) (w 0x7400480af013a 0x17c29c401d8072 0x740d586e9007e 0x1d200ec039099a)) (q (w 0x126c2398659062e 0x6401480bf0176 0x26c0028007003a 0x1c0028019003a) (w 0x1603280050d6a 0x152c32c87330045 0x30417383c50fc6 0x1c5c04680cd01aa))) (q (q (w 0x31c056825301ee 0x15400780190072 0x19408c811b002e 0x6403c8167000a) (w 0x13a003c00500ca 0x46c4b98abd0026 0x160028065000e 0x2c003c9ed00dd)) (q (w 0x2ee423382268027 0x2340238a67001a 0xe40058119012e 0x6400a82ce8033) (w 0x129401580b7003e 0x4c002800b02ea 0x2c03780930e2e 0x18408d4013800a))))))) (q (q (q (q (q (q (w 0xe00180b1002b 0x160a009c0650026 0x1ccc32c85a109fe 0x345dc89650402) (w 0x234129804714ce 0x2dc04b80b10e2e 0x2c067809300de 0x46c00b800f0056)) (q (w 0x19400980050232 0x20743d9806e800b 0x3e43a8400d81a6 0xf5400380bf0e9e) (w 0x1442a81df001a 0x4644f3804a800b 0x2403787b101aa 0x2ad408c4007800a))) (q (q (w 0x2400380af00e2 0xdc0264005800a 0xc00240079632 0x154c1cc86188007) (w 0xa002c60f0c2e 0xecc035400380ca 0x139402080a50886 0x14c0c980d7045a)) (q (w 0x260d4826508c2 0x98a006c8070a85 0xc03281870b5a 0x5d439080ea801f) (w 0x2d1c3e54013801e 0x48c00240199632 0x4c01c800f02ea 0x13c10b811a800b)))) (q (q (q (w 0x3c02d81748027 0x362002c0050bc6 0x2ad406c400f80ca 0xc039806501d2) (w 0x1400ec0730172 0xf1406240058006 0x2f409d8000803f 0x61c4f68263101a)) (q (w 0x154541400180ca 0x8601c811f00e2 0xe2011c0030001 0x4c408340298faa) (w 0x37412980050052 0xa412085148053 0x1401c80e902ee 0x17400b811a8053))) (q (q (w 0x283c03280030052 0x15fc1a8801a802f 0xe404f80170be2 0x46200bca9b000a) (w 0x5e011801700ca 0x15e432c80570ca5 0x24003401b8072 0x2154019802f03c2)) (q (w 0x1401c80650246 0x83a003c003002e 0x1601c80051632 0x34004c94f01c1) (w 0x20b400a80c9018e 0x19403d8039000a 0x1600b80070006 0x3600a80c30231))))) (q (q (q (q (w 0x31c03d80090121 0x1400180650192 0xc00e8007002e 0x3a414d80c0800b) (w 0x112c01680cb07e2 0xb3a003c44705d6 0x4ec00a8725053a 0xf1424880b901d2)) (q (w 0x1c06280d5011e 0xac00180b700ca 0x8c002800b02ea 0x10040db81ec800f) (w 0x19407184470142 0xe401881590006 0x13dc032806d000a 0x1400581750056))) (q (q (w 0x26003802312ca 0x16142c183db0acd 0x5d401580b70012 0x1c01180050016) (w 0x1400581750036 0xc7a003c0070046 0xc000812300ca 0x3840064001800a)) (q (w 0x37c063831f082a 0x14001800b00ca 0x1c00080230013 0x2c01182dc8003) (w 0xeb2000c001000a 0x1e00580a71772 0xac0ba81bd0bed 0x162c2b685eb0046)))) (q (q (q (w 0x1400580b70002 0xc7c4d8807c801b 0x5d42f780e5000e 0x2c011802b0bee) (w 0x340048001000a 0x2241f440018046 0x24408c8087011a 0x14005800100ca)) (q (w 0x116c21a40018006 0x1dc029827501ae 0x6a404180010006 0x7a002c0010006) (w 0x1e0df829d05ce 0x602004c31d00b2 0x20b429c400b9632 0x3601f8a7f03d2))) (q (q (w 0x14d43b880550ffd 0x1c5c53f882d0236 0x20b42da81750002 0x1c5c011800d00ca) (w 0x185a00ac00114fe 0x27200bc5e30032 0x1c5c001816100ba 0x113a00cc0390002)) (q (w 0x20743e1820909c2 0x2e4068880d05de 0x154003810a8037 0x6c00c80a901e2) (w 0x1c9458c80010006 0x8c0ba82cf002e 0xd400a8039000a 0x54392802302ea)))))) (q (q (q (q (w 0x28c09d40058072 0x174000802100e2 0x3400040078006 0x1944cf8006801b) (w 0x340d5800114fe 0x453f87170026 0x242a440078072 0x8840ea40098b26)) (q (w 0x2d428d825300aa 0xd401c835d0012 0x8c0ba8011059e 0x1c0028725002e) (w 0x9f43af40058072 0x9c14684f30e4a 0x160028051000e 0x19bc33a83990c79))) (q (q (w 0x36032811a8013 0x1c5c009804f0d55 0x4e06480048023 0x4400381ff0015) (w 0xe40028001131a 0x5243c483e48017 0x2a405c8285010a 0x1ec08c80b103ea)) (q (w 0x19442a80c70092 0x1c00280010006 0x66a003c0130016 0x2e03180d104a6) (w 0xfdc2aa836b0ab9 0xe642c940138abe 0x144093859d0b36 0x2009c013002b)))) (q (q (q (w 0x2d7c00a401781de 0xc4400581d50152 0xe8c4c6840d03fe 0x15402880010072) (w 0x4c0b54015801a 0x814004401380a2 0x2d7c054800b08d2 0x14400680150026)) (q (w 0x2c640008011004a 0xe40028007002e 0x14055800e800b 0xac002c0010006) (w 0x4ec02e80e8800f 0x46405487170006 0x117a000c00100ca 0x11407480d50412))) (q (w 0x46c03f80010086 0xc0038065018e 0xa 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h79 h80 h95 h97 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2570766 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1398,(R Z2459 u176 176),Z4058⟩,⟨(R u65 Z434 65),Z1548,Z2966,(R u65 Z434 65)⟩,⟨Z703,(R u98 Z1943 98),(R u63 Z3246 63),Z703⟩,⟨(R u117 Z1069 117),Z2240,Z3937,(R u117 Z1069 117)⟩⟩,⟨⟨(R u65 Z130 65),Z1433,(R u98 (R u82 Z2587 82) 98),(R Z4079 u103 103)⟩,⟨Z522,(R (R Z1654 u95 95) u128 128),(R u63 Z3025 63),Z522⟩,⟨Z788,Z2055,Z3495,Z788⟩,⟨Z1182,Z2267,Z3959,Z1182⟩⟩,⟨⟨(R u65 Z231 65),Z1478,(R u117 Z2732 117),Z4115⟩,⟨Z558,Z1746,Z3117,Z558⟩,⟨(R u18 (R Z900 u2 2) 18),Z2117,Z3823,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1265,(R (R u109 Z2327 109) u125 125),Z4014,Z1265⟩⟩,⟨⟨(R u79 Z331 79),Z1528,(R (R Z2880 u55 55) u184 184),(R Z4146 u120 120)⟩,⟨(R u79 Z647 79),(R u98 Z1840 98),Z3223,(R u79 Z647 79)⟩,⟨Z970,(R Z2193 u171 171),Z3915,Z970⟩,⟨(R u82 Z1329 82),(R u109 Z2365 109),Z4034,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1404,(R (R (R Z2484 u80 80) u111 111) u128 128),Z4063⟩,⟨(R u65 Z443 65),(R u63 Z1560 63),Z2997,(R u65 Z443 65)⟩,⟨(R Z718 u80 80),(R (R Z1979 u55 55) u167 167),(R u63 Z3267 63),(R Z718 u80 80)⟩,⟨(R u82 Z1107 82),Z2252,(R Z3943 u87 87),(R u82 Z1107 82)⟩⟩,⟨⟨Z176,Z1439,(R (R Z2619 u55 55) u179 179),(R Z4095 u120 120)⟩,⟨(R u79 Z543 79),(R u34 (R u1 Z1663 1) 34),(R u63 Z3035 63),(R u79 Z543 79)⟩,⟨Z792,Z2064,Z3637,Z792⟩,⟨Z1190,Z2272,Z3984,Z1190⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1495 u95 95) u125 125),(R u119 (R u117 Z2739 117) 119),(R Z4120 u120 120)⟩,⟨Z595,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z3122 u123 123) u128 128),Z595⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3896,(R u82 Z906 82)⟩,⟨Z1277,Z2342,(R Z4019 u87 87),Z1277⟩⟩,⟨⟨Z385,Z1533,Z2912,Z4152⟩,⟨Z652,(R (R Z1877 u45 45) u53 53),(R (R Z3227 u125 125) u128 128),Z652⟩,⟨(R u82 Z1000 82),Z2200,Z3921,(R u82 Z1000 82)⟩,⟨(R Z1363 u155 155),Z2370,Z4039,(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1424,(R Z2513 u53 53),Z4068⟩,⟨(R u65 Z450 65),(R u63 Z1571 63),Z3012,(R u65 Z450 65)⟩,⟨(R Z723 u80 80),Z2011,(R u63 Z3271 63),(R Z723 u80 80)⟩,⟨(R u82 Z1114 82),Z2256,Z3947,(R u82 Z1114 82)⟩⟩,⟨⟨Z186,Z1444,Z2664,(R Z4103 u103 103)⟩,⟨Z547,(R u34 (R Z1729 u2 2) 34),Z3079,Z547⟩,⟨Z796,Z2094,Z3665,Z796⟩,⟨Z1222,(R u109 Z2307 109),Z3995,Z1222⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1499 u95 95) u125 125),Z2753,Z4134⟩,⟨(R Z613 u80 80),(R u98 Z1826 98),(R u63 Z3137 63),(R Z613 u80 80)⟩,⟨(R u82 Z912 82),(R u98 Z2154 98),Z3902,(R u82 Z912 82)⟩,⟨Z1286,(R u109 Z2356 109),(R Z4025 u87 87),Z1286⟩⟩,⟨⟨(R Z400 u80 80),Z1538,Z2948,(R Z4157 u115 115)⟩,⟨(R u109 (R u79 Z657 79) 109),(R u34 Z1910 34),(R u63 Z3233 63),(R u109 (R u79 Z657 79) 109)⟩,⟨(R u82 Z1010 82),(R (R Z2221 u111 111) u123 123),Z3925,(R u82 Z1010 82)⟩,⟨Z1370,Z2381,(R Z4046 u120 120),Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1428,(R u34 (R u18 Z2560 18) 34),(R Z4075 u120 120)⟩,⟨Z497,(R Z1630 u160 160),Z3017,Z497⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2020,Z3317,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2261,Z3954,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z207 1),Z1456,(R Z2699 u120 120),(R (R Z4110 u103 103) u120 120)⟩,⟨Z554,(R u98 Z1739 98),(R Z3094 u188 188),Z554⟩,⟨(R u82 (R u65 Z859 65) 82),(R u109 Z2103 109),Z3756,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1236,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z4006 u115 115),Z1236⟩⟩,⟨⟨Z310,Z1510,(R u117 Z2787 117),Z4139⟩,⟨(R Z617 u80 80),(R u98 Z1836 98),(R Z3200 u190 190),(R Z617 u80 80)⟩,⟨Z935,(R u98 Z2161 98),Z3909,Z935⟩,⟨(R u82 Z1322 82),(R u109 Z2361 109),(R (R Z4030 u87 87) u120 120),(R u82 Z1322 82)⟩⟩,⟨⟨(R Z404 u80 80),Z1542,(R (R Z2961 u123 123) u125 125),Z4165⟩,⟨(R u109 Z663 109),(R u98 Z1936 98),(R u63 Z3239 63),(R u109 Z663 109)⟩,⟨Z1025,Z2228,Z3931,Z1025⟩,⟨(R (R Z1390 u95 95) u123 123),Z2435,Z4050,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1400,(R Z2460 u176 176),(R Z4059 u115 115)⟩,⟨(R u65 Z437 65),Z1551,Z2992,(R u65 Z437 65)⟩,⟨Z704,(R u98 Z1944 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),Z704⟩,⟨(R Z1070 u87 87),Z2242,Z3938,(R Z1070 u87 87)⟩⟩,⟨⟨Z139,Z1436,Z2603,Z4081⟩,⟨(R u79 Z539 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3029 63),(R u79 Z539 79)⟩,⟨Z789,(R (R Z2060 u103 103) u120 120),Z3496,Z789⟩,⟨Z1184,Z2268,Z3960,Z1184⟩⟩,⟨⟨(R u65 Z232 65),Z1479,(R u117 Z2733 117),Z4116⟩,⟨Z562,Z1751,(R (R Z3118 u123 123) u128 128),Z562⟩,⟨(R u82 Z901 82),(R u34 Z2119 34),Z3854,(R u82 Z901 82)⟩,⟨Z1268,(R (R (R u109 Z2328 109) u111 111) u125 125),Z4016,Z1268⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1529,(R (R Z2881 u55 55) u184 184),Z4148⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1841 98),(R (R Z3224 u125 125) u128 128),(R u109 (R u79 Z648 79) 109)⟩,⟨(R u82 Z997 82),(R Z2195 u171 171),Z3916,(R u82 Z997 82)⟩,⟨(R u82 Z1331 82),Z2367,Z4035,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1407,(R (R (R Z2485 u80 80) u111 111) u128 128),Z4064⟩,⟨(R u65 Z446 65),(R u63 Z1562 63),Z2998,(R u65 Z446 65)⟩,⟨(R Z719 u80 80),(R (R Z1982 u55 55) u167 167),(R u63 Z3268 63),(R Z719 u80 80)⟩,⟨(R u82 Z1108 82),Z2253,Z3944,(R u82 Z1108 82)⟩⟩,⟨⟨Z177,Z1440,(R (R Z2620 u55 55) u179 179),Z4097⟩,⟨(R u79 Z544 79),(R u34 (R u1 Z1666 1) 34),(R u63 Z3036 63),(R u79 Z544 79)⟩,⟨Z793,(R Z2089 u45 45),Z3639,Z793⟩,⟨Z1191,Z2273,Z3986,Z1191⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1496 u95 95) u125 125),(R u119 (R u117 Z2742 117) 119),Z4121⟩,⟨Z601,(R (R (R Z1798 u97 97) u103 103) u115 115),(R Z3123 u128 128),Z601⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z3899,(R u82 Z907 82)⟩,⟨Z1280,Z2343,(R Z4020 u87 87),Z1280⟩⟩,⟨⟨Z386,Z1534,(R Z2935 u185 185),(R (R Z4154 u115 115) u120 120)⟩,⟨(R u109 Z653 109),(R u117 (R u109 Z1886 109) 117),(R Z3228 u125 125),(R u109 Z653 109)⟩,⟨(R u82 Z1007 82),(R (R Z2217 u111 111) u123 123),(R Z3922 u87 87),(R u82 Z1007 82)⟩,⟨(R Z1364 u155 155),Z2371,Z4041,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1425,(R (R Z2538 u97 97) u115 115),Z4070⟩,⟨(R u65 Z452 65),Z1606,Z3013,(R u65 Z452 65)⟩,⟨(R u79 Z761 79),Z2014,(R u63 Z3272 63),(R u79 Z761 79)⟩,⟨(R u82 Z1115 82),Z2257,(R Z3949 u103 103),(R u82 Z1115 82)⟩⟩,⟨⟨Z187,Z1446,Z2665,(R Z4105 u103 103)⟩,⟨Z548,(R u98 Z1735 98),Z3091,Z548⟩,⟨Z797,(R u109 Z2096 109),Z3703,Z797⟩,⟨Z1225,(R u109 Z2309 109),Z3996,Z1225⟩⟩,⟨⟨(R Z298 u66 66),Z1500,Z2767,(R Z4135 u115 115)⟩,⟨(R Z614 u80 80),(R u98 Z1827 98),Z3177,(R Z614 u80 80)⟩,⟨(R u82 Z914 82),(R u98 Z2157 98),Z3903,(R u82 Z914 82)⟩,⟨Z1288,(R u109 Z2357 109),(R Z4026 u87 87),Z1288⟩⟩,⟨⟨(R Z401 u80 80),Z1539,Z2958,(R Z4162 u120 120)⟩,⟨(R u79 Z658 79),(R u34 Z1916 34),(R u63 Z3235 63),(R u79 Z658 79)⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),Z3926,(R u82 Z1011 82)⟩,⟨Z1381,(R u63 Z2388 63),Z4047,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1429,(R u98 (R u82 Z2577 82) 98),Z4076⟩,⟨(R Z509 u66 66),(R Z1631 u160 160),(R u63 Z3019 63),(R Z509 u66 66)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2021,Z3318,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2262,(R Z3955 u115 115),(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z221 65),Z1465,(R u119 (R u117 Z2727 117) 119),(R Z4111 u103 103)⟩,⟨(R u79 Z555 79),(R u98 Z1740 98),(R Z3096 u188 188),(R u79 Z555 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2106,Z3773,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1247,(R (R u109 Z2324 109) u111 111),(R Z4009 u120 120),Z1247⟩⟩,⟨⟨Z316,Z1512,(R u117 Z2788 117),Z4140⟩,⟨Z618,(R u98 Z1837 98),Z3220,Z618⟩,⟨Z951,Z2170,Z3911,Z951⟩,⟨(R u82 Z1323 82),(R u109 Z2362 109),(R Z4031 u87 87),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z405 u80 80),Z1545,(R Z2963 u125 125),Z4166⟩,⟨(R u109 Z664 109),(R u98 Z1937 98),(R u63 Z3240 63),(R u109 Z664 109)⟩,⟨Z1037,Z2229,Z3933,Z1037⟩,⟨(R (R Z1392 u95 95) u123 123),Z2446,(R Z4053 u103 103),(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1401,Z2472,(R Z4061 u120 120)⟩,⟨(R u65 Z440 65),Z1552,Z2994,(R u65 Z440 65)⟩,⟨Z705,(R u98 Z1948 98),(R u63 Z3265 63),Z705⟩,⟨(R u18 Z1094 18),Z2249,Z3939,(R u18 Z1094 18)⟩⟩,⟨⟨Z172,Z1437,(R (R Z2615 u55 55) u179 179),Z4085⟩,⟨Z541,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3030 63),Z541⟩,⟨Z790,(R (R Z2061 u103 103) u120 120),Z3632,Z790⟩,⟨Z1186,Z2269,(R Z3982 u87 87),Z1186⟩⟩,⟨⟨(R u65 Z233 65),Z1481,(R u117 Z2736 117),Z4117⟩,⟨Z565,Z1763,(R (R Z3119 u123 123) u128 128),Z565⟩,⟨(R u82 Z902 82),(R u34 Z2122 34),Z3866,(R u82 Z902 82)⟩,⟨Z1273,Z2329,(R Z4017 u87 87),Z1273⟩⟩,⟨⟨Z382,Z1530,(R (R Z2883 u55 55) u184 184),Z4149⟩,⟨Z650,Z1850,(R (R Z3225 u125 125) u128 128),Z650⟩,⟨(R u82 Z998 82),(R Z2196 u171 171),Z3917,(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),Z2368,Z4036,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1413,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4065⟩,⟨(R u65 Z447 65),(R u63 Z1566 63),Z3003,(R u65 Z447 65)⟩,⟨(R Z720 u80 80),(R (R Z1983 u55 55) u167 167),(R u63 Z3269 63),(R Z720 u80 80)⟩,⟨(R u82 Z1109 82),Z2254,Z3945,(R u82 Z1109 82)⟩⟩,⟨⟨Z184,Z1441,Z2647,Z4099⟩,⟨(R u79 Z545 79),(R u34 (R u1 Z1668 1) 34),(R u63 Z3037 63),(R u79 Z545 79)⟩,⟨Z794,(R u109 Z2091 109),Z3641,Z794⟩,⟨Z1192,Z2274,Z3988,Z1192⟩⟩,⟨⟨Z275,(R (R Z1497 u95 95) u125 125),(R u117 Z2745 117),Z4122⟩,⟨Z607,Z1799,(R u63 Z3125 63),Z607⟩,⟨(R u82 Z909 82),(R u98 Z2151 98),(R Z3900 u87 87),(R u82 Z909 82)⟩,⟨Z1282,Z2344,(R (R Z4022 u87 87) u103 103),Z1282⟩⟩,⟨⟨Z389,Z1535,Z2946,(R Z4155 u115 115)⟩,⟨(R u109 Z654 109),(R u109 Z1887 109),(R Z3229 u128 128),(R u109 Z654 109)⟩,⟨(R u82 Z1008 82),(R Z2218 u111 111),Z3923,(R u82 Z1008 82)⟩,⟨(R Z1366 u155 155),Z2374,Z4043,(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1426,(R u34 (R u18 Z2551 18) 34),Z4072⟩,⟨Z486,(R Z1628 u160 160),Z3015,Z486⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2016,(R u63 Z3273 63),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1119 82),Z2258,Z3950,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1447,Z2693,(R Z4107 u103 103)⟩,⟨(R u79 Z550 79),(R u98 Z1736 98),(R Z3092 u188 188),(R u79 Z550 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u109 Z2097 109),Z3704,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1231 u87 87) u120 120),(R u109 Z2311 109),Z4000,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨Z300,Z1503,Z2768,(R Z4137 u120 120)⟩,⟨Z615,(R u98 Z1828 98),Z3183,Z615⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2158 98),(R Z3906 u103 103),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1316 82),(R u109 Z2358 109),(R Z4027 u87 87),(R u82 Z1316 82)⟩⟩,⟨⟨Z402,Z1540,(R (R Z2959 u123 123) u125 125),(R Z4163 u120 120)⟩,⟨(R u109 (R u79 Z659 79) 109),(R u34 Z1922 34),(R u63 Z3236 63),(R u109 (R u79 Z659 79) 109)⟩,⟨(R u82 Z1012 82),Z2223,(R Z3928 u103 103),(R u82 Z1012 82)⟩,⟨(R Z1388 u95 95),(R u63 Z2390 63),Z4048,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1430,(R u98 (R u82 Z2583 82) 98),Z4077⟩,⟨(R Z510 u66 66),Z1643,(R u63 Z3023 63),(R Z510 u66 66)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2031,Z3328,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2265,(R Z3957 u120 120),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1470 u157 157),(R u119 (R u117 Z2729 117) 119),(R Z4112 u103 103)⟩,⟨(R u79 Z556 79),(R u98 Z1742 98),Z3112,(R u79 Z556 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u109 Z2109 109),Z3774,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1248,(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z4010 u120 120),Z1248⟩⟩,⟨⟨Z319,Z1516,(R u117 Z2789 117),(R Z4142 u115 115)⟩,⟨(R u79 Z645 79),(R u98 Z1838 98),Z3221,(R u79 Z645 79)⟩,⟨(R (R Z965 u87 87) u115 115),Z2183,(R Z3912 u115 115),(R (R Z965 u87 87) u115 115)⟩,⟨(R u82 Z1325 82),(R u109 Z2363 109),(R Z4032 u87 87),(R u82 Z1325 82)⟩⟩,⟨⟨Z406,Z1546,(R (R Z2964 u123 123) u125 125),Z4167⟩,⟨Z671,(R u98 Z1938 98),(R u63 Z3242 63),Z671⟩,⟨(R u117 Z1058 117),Z2230,(R Z3934 u115 115),(R u117 Z1058 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R Z2456 u176 176),Z4054,(R (R Z1393 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1403,(R (R Z2482 u111 111) u128 128),Z4062⟩,⟨(R u65 Z441 65),(R u63 Z1557 63),Z2995,(R u65 Z441 65)⟩,⟨Z716,(R u98 Z1949 98),(R u63 Z3266 63),Z716⟩,⟨(R u82 Z1103 82),Z2250,Z3942,(R u82 Z1103 82)⟩⟩,⟨⟨Z175,Z1438,(R (R Z2616 u55 55) u179 179),(R Z4091 u115 115)⟩,⟨Z542,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3031 63),Z542⟩,⟨Z791,(R (R Z2062 u103 103) u120 120),Z3635,Z791⟩,⟨Z1187,Z2271,Z3983,Z1187⟩⟩,⟨⟨(R u65 Z237 65),Z1490,(R u119 (R u117 Z2738 117) 119),(R Z4118 u115 115)⟩,⟨Z594,Z1781,(R (R Z3120 u123 123) u128 128),Z594⟩,⟨(R u82 Z903 82),(R u34 Z2128 34),Z3895,(R u82 Z903 82)⟩,⟨Z1274,Z2341,(R Z4018 u87 87),Z1274⟩⟩,⟨⟨Z383,Z1532,(R (R Z2884 u55 55) u184 184),Z4150⟩,⟨(R u109 Z651 109),Z1852,(R (R Z3226 u125 125) u128 128),(R u109 Z651 109)⟩,⟨(R u82 Z999 82),Z2198,Z3918,(R u82 Z999 82)⟩,⟨Z1341,Z2369,(R Z4038 u103 103),Z1341⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1421,Z2488,(R Z4067 u103 103)⟩,⟨(R u65 Z449 65),(R u63 Z1568 63),Z3004,(R u65 Z449 65)⟩,⟨(R Z721 u80 80),(R (R Z1984 u55 55) u167 167),(R u63 Z3270 63),(R Z721 u80 80)⟩,⟨(R u82 Z1113 82),Z2255,Z3946,(R u82 Z1113 82)⟩⟩,⟨⟨Z185,Z1442,Z2652,Z4101⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),Z3071,Z546⟩,⟨Z795,Z2093,Z3661,Z795⟩,⟨Z1202,Z2275,(R Z3994 u103 103),Z1202⟩⟩,⟨⟨Z287,(R Z1498 u125 125),(R (R u117 Z2751 117) u125 125),Z4123⟩,⟨(R Z612 u80 80),(R u34 Z1813 34),(R u63 Z3128 63),(R Z612 u80 80)⟩,⟨(R u82 Z910 82),(R u98 Z2152 98),Z3901,(R u82 Z910 82)⟩,⟨Z1285,Z2345,(R Z4023 u87 87),Z1285⟩⟩,⟨⟨Z398,Z1536,Z2947,(R Z4156 u115 115)⟩,⟨(R u79 Z656 79),(R u117 (R u109 Z1898 109) 117),(R u63 Z3232 63),(R u79 Z656 79)⟩,⟨(R u82 Z1009 82),(R (R Z2219 u111 111) u123 123),Z3924,(R u82 Z1009 82)⟩,⟨(R Z1367 u155 155),Z2375,(R Z4044 u115 115),(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1427,(R u34 (R u18 Z2557 18) 34),(R Z4073 u115 115)⟩,⟨Z491,(R Z1629 u160 160),Z3016,Z491⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2019,(R u63 Z3274 63),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1120 82),Z2259,Z3952,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1452,(R (R Z2696 u115 115) u120 120),(R (R Z4108 u103 103) u115 115)⟩,⟨(R u79 Z551 79),(R u98 Z1737 98),(R Z3093 u188 188),(R u79 Z551 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u109 Z2102 109),Z3730,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1235,(R u109 Z2320 109),Z4004,Z1235⟩⟩,⟨⟨Z306,Z1504,(R Z2778 u53 53),Z4138⟩,⟨(R Z616 u80 80),(R u98 Z1829 98),Z3185,(R Z616 u80 80)⟩,⟨Z917,(R u98 Z2160 98),Z3907,Z917⟩,⟨(R u82 Z1319 82),(R u109 Z2359 109),(R (R Z4028 u87 87) u115 115),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z403 u80 80),Z1541,(R (R Z2960 u123 123) u125 125),(R Z4164 u120 120)⟩,⟨(R u109 (R u79 Z660 79) 109),(R u98 Z1932 98),(R u63 Z3237 63),(R u109 (R u79 Z660 79) 109)⟩,⟨Z1023,Z2224,Z3929,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u63 Z2399 63),Z4049,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1432,(R u98 (R u82 Z2586 82) 98),Z4078⟩,⟨Z512,(R (R Z1653 u80 80) u95 95),(R u63 Z3024 63),Z512⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2052,Z3488,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2266,Z3958,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1471 u157 157),(R u119 (R u117 Z2730 117) 119),(R Z4113 u103 103)⟩,⟨(R u79 Z557 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3113,(R u79 Z557 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2114 u97 97),Z3813,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1262,(R (R (R u109 Z2326 109) u111 111) u125 125),Z4012,Z1262⟩⟩,⟨⟨(R u79 Z328 79),Z1527,(R Z2805 u120 120),(R Z4145 u120 120)⟩,⟨(R u79 Z646 79),(R u98 Z1839 98),Z3222,(R u79 Z646 79)⟩,⟨(R (R Z966 u87 87) u115 115),(R Z2191 u171 171),(R Z3914 u120 120),(R (R Z966 u87 87) u115 115)⟩,⟨(R u82 Z1328 82),(R u109 Z2364 109),(R Z4033 u87 87),(R u82 Z1328 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1547,Z2965,(R u1 Z421 1)⟩,⟨Z702,(R u98 Z1942 98),(R u63 Z3243 63),Z702⟩,⟨(R u117 Z1059 117),Z2233,(R Z3936 u120 120),(R u117 Z1059 117)⟩,⟨Z1394,(R Z2458 u176 176),Z4056,Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
