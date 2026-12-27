import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2260909 : Store4 := (node (node (node (node (node (lf 155659) (lf 11216124826914795126824) (lf 9150593986187843141784) (lf 3309923)) (node (lf 43432789794823) (lf 1679561) (lf 860261) (lf 100066161770526)) (node (lf 118208171548823) (lf 3984911095072614334476) (lf 7584210991) (lf 15704342586)) (node (lf 1384611) (lf 102158438002440724053245970) (lf 576527280542253112) (lf 1384611))) (node (node (lf 13355786375) (lf 63225878470707) (lf 120410617757850) (lf 9663905808)) (node (lf 113810124955783) (lf 118211393151111) (lf 128108608413863) (lf 475171)) (node (lf 972861642219094152) (lf 4058707078566841499662) (lf 132507057856721) (lf 13825253454)) (node (lf 6715398561535624495238) (lf 14564368595) (lf 1941725) (lf 6715398561535624495238))) (node (node (lf 92919001391241) (lf 12282290327) (lf 6510338139) (lf 86871619387416)) (node (lf 936828446616682632) (lf 14564335817) (lf 132506789159081) (lf 100067235512366)) (node (lf 119857371898002) (lf 62128917192781) (lf 16443662563) (lf 126458467762266)) (node (lf 1400875) (lf 14430134471) (lf 3162371) (lf 1400875))) (node (node (lf 11476885643) (lf 549473243359494170) (lf 4722803383716452892704) (lf 10603446300)) (node (lf 1220629) (lf 129207314784459) (lf 129758144512170) (lf 117659958689846)) (node (lf 18144022437905) (lf 123709085556881) (lf 2040023) (lf 133056342933606)) (node (lf 4058562945234340462606) (lf 119311441764505) (lf 3350935) (lf 4058562945234340462606)))) (node (node (node (lf 1335431) (lf 11879702673) (lf 4501428942933745877066) (lf 3244397)) (node (lf 96216999387275) (lf 1630279) (lf 61029942616135) (lf 117658348077086)) (node (lf 100615985488007) (lf 14832771277) (lf 7449927759) (lf 13825065027)) (node (lf 56628540153895) (lf 133605361361107) (lf 136905641238745) (lf 56628540153895))) (node (node (lf 11208417415) (lf 133053122240674) (lf 53332555816989) (lf 100065222246416)) (node (lf 7600770206283894702214) (lf 1035941177416278150) (lf 15503777959) (lf 13825761358)) (node (lf 972878684850651272) (lf 114912858300559) (lf 132506990739664) (lf 133054732320846)) (node (lf 7046897705) (lf 16443449557) (lf 1056863) (lf 7046897705))) (node (node (lf 756688309946753158) (lf 66524279136297) (lf 6376087639) (lf 10201022488)) (node (lf 936845489248239752) (lf 14564270217) (lf 1925227) (lf 117659421818926)) (node (lf 414348759850500108) (lf 53331750363153) (lf 1099011914909499570) (lf 136354072559706)) (node (lf 90068884532266470469812234) (lf 1777753) (lf 3350935) (lf 90068884532266470469812234))) (node (node (lf 24740957921293) (lf 4228341807) (lf 15101296856) (lf 475164)) (node (lf 117108257235091) (lf 129206509461643) (lf 1941613) (lf 126456051843126)) (node (lf 53328528777241) (lf 132505178546321) (lf 1990839) (lf 136355146301546)) (node (lf 792729753094504590) (lf 136903762043081) (lf 3293509) (lf 792729753094504590)))) (node (node (node (lf 89070240874630) (lf 16174686377) (lf 121510733439179) (lf 3309935)) (node (lf 113809185431687) (lf 47834057990151) (lf 495453140528414790) (lf 128653464518686)) (node (lf 7896026205551489900690) (lf 1695823) (lf 1974385) (lf 15435874371)) (node (lf 88859811084653856798556166) (lf 133605361344659) (lf 8255332443) (lf 88859811084653856798556166))) (node (node (lf 13745036271623) (lf 1499191) (lf 53332555702301) (lf 119856431841296)) (node (lf 1187857) (lf 5973286983) (lf 66527500754985) (lf 14631067738)) (node (lf 50029725442067) (lf 114363102478478) (lf 1085497268139327664) (lf 14362124374)) (node (lf 11342766217) (lf 1761367) (lf 1007679) (lf 11342766217))) (node (node (lf 5033287691) (lf 12416639129) (lf 6376054815) (lf 119856968712216)) (node (lf 14161191059) (lf 50033081294923) (lf 4501501009324950700074) (lf 126455514972206)) (node (lf 87421510402190) (lf 114912858316945) (lf 13724904574675183108148) (lf 133055940280416)) (node (lf 128654337392778) (lf 66526963769431) (lf 3309861) (lf 128654337392778))) (node (node (lf 43431850270727) (lf 4228243487) (lf 63229100089443) (lf 15033171996)) (node (lf 47830836387863) (lf 1053955576194228362) (lf 16175177963) (lf 136351656640566)) (node (lf 352291) (lf 8855378520966094717072) (lf 1117025763931635894) (lf 352291)) (node (lf 96768768655502) (lf 136903762026649) (lf 3342663) (lf 96768768655502)))) (node (node (node (lf 4765048839) (lf 1466419) (lf 120960977617098) (lf 3252619)) (node (lf 96217938911371) (lf 127007486189767) (lf 15638257891) (lf 11677319203)) (node (lf 3246879176145877778452) (lf 61028331806791) (lf 4722875450107926216784) (lf 16643981379)) (node (lf 100616656707719) (lf 5973385299) (lf 8255135803) (lf 100616656707719))) (node (node (lf 84122371432583) (lf 279253966913847318) (lf 14832853205) (lf 131951059927056)) (node (lf 97316511015049) (lf 14027399367) (lf 132506789404873) (lf 16107044899)) (node (lf 50031738740763) (lf 53331750412361) (lf 549502933931933778) (lf 133055269191766)) (node (lf 15637815465) (lf 423386199232135190) (lf 576527829895462974) (lf 15637815465))) (node (node (lf 10403029131) (lf 16711622809) (lf 4722803383716721393744) (lf 128653061865496)) (node (lf 12013756563) (lf 99740291233316286277107722) (lf 130307900334251) (lf 136351119769646)) (node (lf 87421510402190) (lf 132506252353743) (lf 16712114389) (lf 16241279077)) (node (lf 61026049810471) (lf 66526963769417) (lf 3326247) (lf 61026049810471))) (node (node (lf 25840603750411) (lf 614467) (lf 128658297348258) (lf 16241279004)) (node (lf 87421443301523) (lf 6241755211) (lf 131957302051020) (lf 14630469690)) (node (lf 1400995) (lf 63227757764691) (lf 66528305946681) (lf 1400995)) (node (lf 62125695688749) (lf 136903761928345) (lf 3162451) (lf 62125695688749))))) (node (node (node (node (lf 9518817198302440800262) (lf 11879702697) (lf 1794139) (lf 3342691)) (node (lf 43433863536647) (lf 1745097) (lf 893029) (lf 10603675678)) (node (lf 118207768879239) (lf 14027432139) (lf 7449960551) (lf 16107044922)) (node (lf 1376418) (lf 102158438020455122562727954) (lf 576527279736946744) (lf 1376418))) (node (node (lf 10134610055) (lf 63225610002451) (lf 1810525) (lf 86871082516496)) (node (lf 113811198697607) (lf 127007486173319) (lf 15504007367) (lf 1335354)) (node (lf 972878684850667668) (lf 4058707078566841466894) (lf 132507057856689) (lf 126457662455886)) (node (lf 8486322021408760414342) (lf 14832804051) (lf 16376496348) (lf 8486322021408760414342))) (node (node (lf 110511187435657) (lf 828762948696850582) (lf 6510338135) (lf 10939990040)) (node (lf 7674638247921714299016) (lf 15638077641) (lf 136904835670185) (lf 11677417518)) (node (lf 119857371897994) (lf 53331750395921) (lf 16443662547) (lf 128657491050586)) (node (lf 32438747504683) (lf 14430134423) (lf 3187075) (lf 32438747504683))) (node (node (lf 13624369291) (lf 549473243359428634) (lf 4722803382616941264928) (lf 1335324)) (node (lf 15944596496403) (lf 120410282221707) (lf 1062978719843958954) (lf 119858981978166)) (node (lf 53328528793625) (lf 132505178579089) (lf 2039991) (lf 136354877866086)) (node (lf 97318524510375) (lf 123709622509769) (lf 3178821) (lf 97318524510375)))) (node (node (node (lf 1204363) (lf 16174686383) (lf 4501428942933745877018) (lf 3162479)) (node (lf 113809185431691) (lf 47834058006599) (lf 57731273252903) (lf 119857371365406)) (node (lf 118208171532423) (lf 15906513101) (lf 7449927727) (lf 14362001475)) (node (lf 30239724199943) (lf 120410819158163) (lf 136904835801273) (lf 30239724199943))) (node (node (lf 13355901063) (lf 133052920774802) (lf 51133398294557) (lf 9664151568)) (node (lf 7600842263877932630150) (lf 1035945575462789254) (lf 1044962122311188646) (lf 14362001443)) (node (lf 1269787) (lf 113813078204559) (lf 132506990739632) (lf 136353267253326)) (node (lf 7046766601) (lf 14564368533) (lf 1056831) (lf 7046766601))) (node (node (lf 900812294115631238) (lf 66524279136281) (lf 6376087631) (lf 10201096216)) (node (lf 1204243) (lf 15638012041) (lf 61030076801099) (lf 119858445107246)) (node (lf 1302559) (lf 62128917192721) (lf 2007157) (lf 126458870415456)) (node (lf 129204361715851) (lf 53332287348821) (lf 3326217) (lf 129204361715851))) (node (node (lf 13691363466) (lf 4228341791) (lf 15101296848) (lf 13825064988)) (node (lf 14228299922) (lf 129207314768011) (lf 59930564993069) (lf 128655075131446)) (node (lf 53328528777233) (lf 132506252353681) (lf 1892567) (lf 133057014022256)) (node (lf 96768768688294) (lf 119311441666201) (lf 3342661) (lf 96768768688294)))) (node (node (node (lf 1105927) (lf 132503030800529) (lf 121510733439131) (lf 3277173)) (node (lf 96217938927759) (lf 98530627489893313900199942) (lf 495453140528414758) (lf 131951999451166)) (node (lf 7896026202252887867526) (lf 44535523139655) (lf 62129856913489) (lf 15704342595)) (node (lf 100617059377319) (lf 1089988771796639890) (lf 8255332411) (lf 100617059377319))) (node (node (lf 22541666230281) (lf 31339772796967) (lf 123709890978005) (lf 123154966773776)) (node (lf 2951695233922430500872) (lf 7047028807) (lf 66528037642281) (lf 15033720928)) (node (lf 50031738724379) (lf 114363102445710) (lf 1990771) (lf 126458199326806)) (node (lf 15637749927) (lf 423386749323591750) (lf 909407) (lf 15637749927))) (node (node (lf 2885902347) (lf 16711622839) (lf 6375989279) (lf 123155503644696)) (node (lf 10403111059) (lf 58829979639883) (lf 4501501009324950503466) (lf 128654538260526)) (node (lf 10671571094) (lf 123709085573321) (lf 13724918087123332661300) (lf 136354475212896)) (node (lf 3288703019) (lf 53332287348761) (lf 3326245) (lf 3288703019))) (node (node (lf 25840603766799) (lf 1515697) (lf 106993846205060452603936802) (lf 15435874332)) (node (lf 47832447000599) (lf 1053962173263995018) (lf 132507057873101) (lf 548922)) (node (lf 417827) (lf 8855446076609772716176) (lf 2039929) (lf 417827)) (node (lf 96218677297294) (lf 136904298930377) (lf 3162443) (lf 96218677297294)))) (node (node (node (lf 9597689991) (lf 32439284441139) (lf 990912328639266970) (lf 3187075)) (node (lf 113810124955787) (lf 113812943986823) (lf 128108608643271) (lf 11678277678)) (node (lf 3246879176145877778440) (lf 44535523106831) (lf 4722875450107926216752) (lf 117661569302606)) (node (lf 100617059360903) (lf 6241820755) (lf 16443613405) (lf 100617059360903))) (node (node (lf 92918464454791) (lf 279253416822489110) (lf 14832853197) (lf 133050571571216)) (node (lf 114908697059465) (lf 14564270279) (lf 132506789404841) (lf 16107462768)) (node (lf 120407194820755) (lf 62128917192783) (lf 549502933931933746) (lf 136353804124246)) (node (lf 12416524425) (lf 119311441748167) (lf 8658034801) (lf 12416524425))) (node (node (lf 10403045515) (lf 1116994424628641944) (lf 3579091739248066953248) (lf 131951596797976)) (node (lf 14161240211) (lf 120410416455883) (lf 130307900137643) (lf 12214288438)) (node (lf 18144022470681) (lf 123709085573265) (lf 136355885498580) (lf 16643981413)) (node (lf 4058562945784431853606) (lf 66526963769369) (lf 3162411) (lf 4058562945784431853606))) (node (node (lf 43432789794827) (lf 680003) (lf 133056343859362) (lf 16643981340)) (node (lf 118207768879251) (lf 5167996941) (lf 7584211051) (lf 15033172026)) (node (lf 1466531) (lf 63228026216531) (lf 66527500640313) (lf 1466531)) (node (lf 62125695688745) (lf 9150593986187843240136) (lf 3342675) (lf 62125695688745))))) (node (node (node (node (lf 1138823) (lf 97318524493969) (lf 67626206978131) (lf 3211625)) (node (lf 43433863667727) (lf 1745101) (lf 958565) (lf 10603749406)) (node (lf 100615985488019) (lf 14832738507) (lf 7449960527) (lf 16241279034)) (node (lf 1368103) (lf 120410953392339) (lf 16712114393) (lf 1368103))) (node (node (lf 11208351879) (lf 92487031319405306755432466) (lf 53332555817045) (lf 10939924496)) (node (lf 113811198828687) (lf 1035945575865450695) (lf 15504007335) (lf 1335363)) (node (lf 7969822186296669536392) (lf 4058707078016750108686) (lf 132507057660081) (lf 128656685744206)) (node (lf 1384489) (lf 16443416787) (lf 1056891) (lf 1384489))) (node (node (lf 110512261177481) (lf 1515577) (lf 6510338127) (lf 95667712540696)) (node (lf 936845489248256140) (lf 14027399305) (lf 1117020816129196200) (lf 11677491246)) (node (lf 119857170497674) (lf 62127843418129) (lf 134706483716307) (lf 131956025983066)) (node (lf 32438747488267) (lf 14430036119) (lf 3195139) (lf 32438747488267))) (node (node (lf 13624500363) (lf 4501284809600976371738) (lf 123709890961617) (lf 11677319196)) (node (lf 29139004497941) (lf 129207314800843) (lf 129758144315562) (lf 123157516910646)) (node (lf 53328528793617) (lf 132506252353737) (lf 1990887) (lf 131957099724906)) (node (lf 97318524510351) (lf 136904298930391) (lf 3195205) (lf 97318524510351)))) (node (node (node (lf 1335435) (lf 132503030849681) (lf 4501428942933745811482) (lf 3211631)) (node (lf 87420906365063) (lf 56630151028807) (lf 61029808365639) (lf 123155906297886)) (node (lf 118209782210711) (lf 14027432077) (lf 7449731119) (lf 14630469699)) (node (lf 56628540203047) (lf 133605361377491) (lf 1121530463204868280) (lf 56628540203047))) (node (node (lf 13356032135) (lf 7852171315) (lf 51133398229021) (lf 113259361976336)) (node (lf 7600842271574581174410) (lf 1646665) (lf 1908841) (lf 14362632278)) (node (lf 32437673631771) (lf 114363102478534) (lf 132506990543024) (lf 119861129461846)) (node (lf 11879653543) (lf 16443482325) (lf 1007727) (lf 11879653543))) (node (node (lf 900812294652502150) (lf 66524279021593) (lf 6376087583) (lf 113259898847256)) (node (lf 10134659219) (lf 8560262142083443769480) (lf 61030076801067) (lf 123156980039726)) (node (lf 52228882915343) (lf 123709085573325) (lf 66528306159701) (lf 128657893703776)) (node (lf 95668988559498) (lf 66526426882133) (lf 3178789) (lf 95668988559498))) (node (node (lf 1171471) (lf 4228309039) (lf 15101264080) (lf 14362001436)) (node (lf 1237015) (lf 1053962173398221003) (lf 62129722466349) (lf 131953610063926)) (node (lf 53328528744465) (lf 8855446076609906966728) (lf 1892535) (lf 136355548954736)) (node (lf 792729753094504590) (lf 136904298930389) (lf 3162439) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 16174686353) (lf 121510733373595) (lf 3309941)) (node (lf 113810124972175) (lf 98531217785703672605851654) (lf 495453140528185382) (lf 133051511095326)) (node (lf 7896026205551489900678) (lf 61028331806795) (lf 62129722695761) (lf 16107044931)) (node (lf 96218610196615) (lf 1089990970819895442) (lf 8255266907) (lf 96218610196615))) (node (node (lf 40133852274697) (lf 279253966913945638) (lf 123709890977997) (lf 126453501706256)) (node (lf 2951695242168969052172) (lf 7047094345) (lf 108807456308923179341512744) (lf 15436374118)) (node (lf 32437673615379) (lf 113813011087502) (lf 67627817787443) (lf 128657222615126)) (node (lf 12416589993) (lf 423386749323591702) (lf 909375) (lf 12416589993))) (node (node (lf 5033517067) (lf 12416524441) (lf 1843297) (lf 10201374744)) (node (lf 12013723795) (lf 50033081278475) (lf 4501501008774590709802) (lf 131953073193006)) (node (lf 10671571086) (lf 132505178595529) (lf 16712114419) (lf 15704342629)) (node (lf 7315267629) (lf 66526426882073) (lf 3211559) (lf 7315267629))) (node (node (lf 43432789811215) (lf 1507504) (lf 106994141370980030466244642) (lf 15704342556)) (node (lf 47830836371475) (lf 1679437) (lf 15906726093) (lf 13825065018)) (node (lf 811043) (lf 1728595) (lf 66528306077785) (lf 811043)) (node (lf 1450033) (lf 123709622395033) (lf 3244363) (lf 1450033)))) (node (node (node (lf 10134560903) (lf 63225878454323) (lf 120960977617050) (lf 3219847)) (node (lf 113811198697611) (lf 118210990497927) (lf 15638257863) (lf 12214255651)) (node (lf 101715094462601) (lf 61028197556295) (lf 4722875450107926020144) (lf 119860592590926)) (node (lf 127005875364007) (lf 6241853525) (lf 2007277) (lf 127005875364007))) (node (node (lf 92919001325703) (lf 12416639143) (lf 15101305045) (lf 136349106503696)) (node (lf 114910844559497) (lf 15638012103) (lf 136905372803273) (lf 16241680498)) (node (lf 120407194820747) (lf 53331750412305) (lf 549502933931802674) (lf 123159932829786)) (node (lf 15637881001) (lf 14564384979) (lf 8658034785) (lf 15637881001))) (node (node (lf 11476787339) (lf 67623924949035) (lf 4722803383716721393696) (lf 133051108442136)) (node (lf 14161436819) (lf 129206509478091) (lf 129207851638955) (lf 12214362166)) (node (lf 18144022470673) (lf 132505178595473) (lf 2040051) (lf 128658296356966)) (node (lf 4058562945784431853582) (lf 123709622509781) (lf 3211569) (lf 4058562945784431853582))) (node (node (lf 43433863536651) (lf 811075) (lf 133056612294818) (lf 10940039198)) (node (lf 87421443301511) (lf 6241787981) (lf 7584211047) (lf 827450)) (node (lf 1859747) (lf 50033618214931) (lf 576527280542384216) (lf 1859747)) (node (lf 62125695688721) (lf 9150593986187843240088) (lf 3318163) (lf 62125695688721))))) (node (node (node (node (lf 1204359) (lf 132503030849705) (lf 67626206978123) (lf 3309929)) (node (lf 87420906365067) (lf 14228750536) (lf 1892455) (lf 113260301500446)) (node (lf 118208171532435) (lf 15906480331) (lf 7449960495) (lf 16643981370)) (node (lf 30239724216359) (lf 118211795902611) (lf 16712016089) (lf 30239724216359))) (node (node (lf 13355835527) (lf 100067571941522) (lf 53332555817037) (lf 95667175669776)) (node (lf 6420178585566483398790) (lf 963883583378350214) (lf 127008828350631) (lf 13825064995)) (node (lf 972878684850667656) (lf 114912858300615) (lf 132506789224625) (lf 131955220676686)) (node (lf 3825541159) (lf 14832836821) (lf 1056879) (lf 3825541159))) (node (node (lf 110512261243017) (lf 66524279136309) (lf 6510338079) (lf 100065759117336)) (node (lf 936845489248256136) (lf 15638143177) (lf 1117024664621220008) (lf 113261375242286)) (node (lf 414348759850500116) (lf 62128917192777) (lf 16309313747) (lf 133055537627226)) (node (lf 58827831894059) (lf 972895731106496662) (lf 3326211) (lf 58827831894059))) (node (node (lf 15944059559947) (lf 4228341815) (lf 123709823844560) (lf 12214255644)) (node (lf 46731190542357) (lf 120410416439435) (lf 129207784521898) (lf 12214640694)) (node (lf 18143888220177) (lf 123709085524113) (lf 1990871) (lf 133056611369066)) (node (lf 97318524477583) (lf 123709622509721) (lf 3227973) (lf 97318524477583)))) (node (node (node (lf 1335443) (lf 11879653521) (lf 4501428942383386017818) (lf 3285391)) (node (lf 96216999387271) (lf 56630687948871) (lf 61029808136231) (lf 126454441230366)) (node (lf 118209782145159) (lf 15906611405) (lf 110620845065368920025317422) (lf 15033172035)) (node (lf 56628003266567) (lf 120410953375891) (lf 8255332459) (lf 56628003266567))) (node (node (lf 7305658333200028598407) (lf 7852204085) (lf 53332555767837) (lf 117657408552976)) (node (lf 7600842271574581174406) (lf 5436416071) (lf 66528037642343) (lf 14630469667)) (node (lf 50029859676187) (lf 936862535504150670) (lf 132506722107568) (lf 123159664394326)) (node (lf 12416524455) (lf 14832803989) (lf 1007711) (lf 12416524455))) (node (node (lf 1138699) (lf 12416639145) (lf 6376054863) (lf 117657945423896)) (node (lf 10403094675) (lf 1663051) (lf 4501501009324950700106) (lf 11677769774)) (node (lf 87421577519247) (lf 132505178595533) (lf 66528306159669) (lf 131956428636256)) (node (lf 128654538793122) (lf 53332287348809) (lf 3195173) (lf 128654538793122))) (node (node (lf 25839664226311) (lf 4228309023) (lf 1859683) (lf 14630469660)) (node (lf 30238650343447) (lf 981897982156300426) (lf 13429720636300764741676) (lf 133053121708086)) (node (lf 319523) (lf 8265082710607389065360) (lf 1761463) (lf 136355683172466)) (node (lf 96768768688270) (lf 123709622493337) (lf 3211591) (lf 96768768688270)))) (node (node (node (lf 4764917767) (lf 1080961229026295952) (lf 120410684874907) (lf 3342709)) (node (lf 113811198713999) (lf 118211393167559) (lf 495452590436827174) (lf 136350046027806)) (node (lf 1253401) (lf 44535523139599) (lf 62129722695729) (lf 16241279043)) (node (lf 127005338443943) (lf 1744981) (lf 8255266875) (lf 127005338443943))) (node (node (lf 9740205152083657170950) (lf 279253966913945622) (lf 15101305051) (lf 128652524994576)) (node (lf 2951695242168969052168) (lf 7047028745) (lf 136905372803303) (lf 15704809578)) (node (lf 32437673615371) (lf 1712209) (lf 64329148424243) (lf 131955757547606)) (node (lf 11879653513) (lf 423386749323493398) (lf 778303) (lf 11879653513))) (node (node (lf 9597722763) (lf 16711622825) (lf 53332287299617) (lf 126454038577176)) (node (lf 14161207443) (lf 99740291179273090748661770) (lf 130307900334283) (lf 133052584837166)) (node (lf 10671538318) (lf 114912858284177) (lf 16443662549) (lf 16107044965)) (node (lf 1433647) (lf 66526963769429) (lf 3309863) (lf 1433647))) (node (node (lf 43433863553039) (lf 581699) (lf 133606435250403) (lf 16107044892)) (node (lf 47832447049751) (lf 5436448843) (lf 16175177933) (lf 14362001466)) (node (lf 1368227) (lf 50033618231379) (lf 66528306077753) (lf 1368227)) (node (lf 26941189365777) (lf 136904298930329) (lf 3342667) (lf 26941189365777)))) (node (node (node (lf 11208302727) (lf 32439284424723) (lf 120960977551514) (lf 83572547584016)) (node (lf 96217938911367) (lf 127008023109831) (lf 15638257831) (lf 12215148598)) (node (lf 828746454143238280) (lf 4058707078566841499718) (lf 4722875450107657584688) (lf 123159127523406)) (node (lf 127005338427527) (lf 7852466261) (lf 2007261) (lf 127005338427527))) (node (node (lf 110511187370119) (lf 12416639127) (lf 15101305037) (lf 10200776728)) (node (lf 792713258540826760) (lf 13490512009) (lf 136905372803241) (lf 16644333688)) (node (lf 86871821664394) (lf 62127843434513) (lf 549502383035138098) (lf 14630559834)) (node (lf 15637749897) (lf 14564384967) (lf 8657969249) (lf 15637749897))) (node (node (lf 13624270987) (lf 549473243359494186) (lf 4722803383716721328160) (lf 136349643374616)) (node (lf 7748434236364146507923) (lf 113813212455051) (lf 129758144512202) (lf 113261912113206)) (node (lf 53328528793629) (lf 132506252353741) (lf 2040039) (lf 131956831289446)) (node (lf 4058562945784431820814) (lf 136903762043093) (lf 3162419) (lf 4058562945784431820814))) (node (node (lf 25840603750407) (lf 11953940565911115726914) (lf 827491) (lf 95668115193886)) (node (lf 100615985504407) (lf 7315628109) (lf 7584211023) (lf 15435874362)) (node (lf 10773348927599370633250) (lf 63227757748243) (lf 576527280542384184) (lf 10773348927599370633250)) (node (lf 62125695672337) (lf 9150562459341049888920) (lf 3260771) (lf 62125695672337))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec27f8445063d 0x13f427f87228ee3 0x1dd616082868ee7 0x1dde19a82b90661) (w 0x1de63af85010da1 0x1de427e850b0da9 0x1dee03981dc8ef3 0x1d4a3bec18d092d)) (q (w 0x29a3bfc74b095e 0xd44198478180ba 0x1bea3c2c0970f07 0xfac14347878272) (w 0x1e26257857c87d7 0x11823c5c4af0da1 0xd2c31a478d888e 0xd2c311478f8ebe))) (q (q (w 0xb9420c47918d26 0x1e5618187748f27 0xd5c14347978666 0xb7c143435186a2) (w 0x1e6e14483b28f33 0x1e7619482c5005d 0x13bc2f386190c11 0x6340ed44ef84fe)) (q (w 0x1e7e19b84608c13 0x19da3d0c54509bd 0x55a3d1c7450852 0x5b423047a581fa) (w 0x1be23d4c34b0f4f 0x1d7a3d5c5950b2e 0x1cb23d6c4fb0a06 0x1cf23d7c4410886)))) (q (q (q (w 0x1ebe3d7872f0892 0x1a2a3cbc7970669 0x1a323d8c441088e 0x1ec63d8873d089a) (w 0x18d23d9c1c703b9 0x177a3dac62f053e 0x7c02645df8c36 0x1ee625784948f6f)) (q (w 0x13923ddc4af0b05 0x14a23dec1ef00be 0xe843ca47bf89e2 0x107c20e846908d6) (w 0x1f0e27884de8f83 0x9d23e2c3f508d9 0xd6423647c78416 0x1f2e08081568f93))) (q (q (w 0x1b823e6c10102a5 0x1f3e0a980ff0202 0x423e8c0a502a9 0x29436f47d38d5a) (w 0x26400847d58d82 0x9d23ebc6c10d3e 0xd9423647d98422 0x1f76224868a8fb7)) (q (w 0x423efc2670d05 0x1f343d747e18d62 0x1f9635980108fc7 0xa1a3f3c6a30021) (w 0x10fc21e87e986a6 0x1fb6234846d0fd7 0x11aa3f4c4350fd1 0xa1c21f87ef869a))))) (q (q (q (q (w 0x1fc63f683f507de 0x10fc3f9c43d050d 0x1fde12a81828feb 0x1fe621d82db083d) (w 0x1c721f0c3e107d5 0x1cb21f5c6cb014a 0x1c6a3fdc44b089e 0x112422587fd8fe2)) (q (w 0x1f8404d871c8fff 0x200e21b87c09003 0x20163f2809b0e3d 0x1ab438d809b0021) (w 0x1cba403c8050886 0x201c404c445089e 0x54c07c8101100f 0x294366480b82aa))) (q (q (w 0x91411c480d8e3e 0x1c6c05286c8901f 0x502408c80d0886 0xa1a0a0c1430016) (w 0x114438d4143869a 0x113c34448138d0e 0x1b8a409c81308a6 0x4240ac6e10892)) (q (w 0x8641304817827a 0x11ac3ca84189033 0xc2c2d1481b886e 0x4240ec2870ab6) (w 0x3fc08f481f8d3e 0x10ec143482184a2 0x1b841e886f09047 0x2940ac48258dca)))) (q (q (q (w 0x20a63f886de904f 0x1fda415c0a503dd 0x1ab40c147f78d46 0x20be2f1827e905b) (w 0x1a1a418c6a30305 0x12d2419c69309fe 0x174a41ac5010a16 0x107a2e4c17f0b92)) (q (w 0x35c20e45d385ce 0x20e604c8154906f 0x1a3241dc0f902a5 0x60a41ec4510886) (w 0x110c37b483f8406 0x1b1a421c6fb1083 0x562422c09b0132 0x29432648478132))) (q (q (w 0x4ec0a948498c8a 0x21361b287f49097 0x1bb2427c37b0815 0x16fc3a94851909a) (w 0x16f437848538b76 0x1acc0c148558dca 0xcc4182846a90af 0x3aa42cc0a5069a)) (q (w 0x1144364485b875e 0xc14143485d8cfe 0x1d0a42fc46b065a 0x1eae3d587010b32) (w 0x216a42fc34d10bd 0x49c2348861819a 0x9ac36148638252 0x9a434148658cfe)))))) (q (q (q (q (q (w 0x2196432886784e2 0xeac434c0cf01d5 0x3fc410886302a6 0x1f74344486384a2) (w 0x1144226872c8fbb 0xb9c20c47dd8fba 0x1a4c27d869090d7 0x6760ce81f290db)) (q (w 0x21be34785090d0d 0x21c634385050d21 0x21ce34b84510e75 0x216a43ac69b0021) (w 0x14243994877819e 0x1aa400848798e36 0x1cbc223868890f7 0x111c347487d907a))) (q (q (w 0x11c4348487f8e96 0x11c43a648818d2a 0x220e44084470ea2 0x221635984470cf9) (w 0x221e3a585bd0ec5 0x1312444c27103bd 0x222e296852b0586 0x223628184fd0ec9)) (q (w 0x1bfc347812d0ce5 0x1d3c2de876c911f 0xb1c297485390a6 0x141c36a48918582) (w 0x13ec36948938eca 0x1b62449c8930a02 0x1d3244ac6c907a2 0xb3244bc6cd0a0e)))) (q (q (q (w 0x8e2166c3550972 0xa8c199489981e6 0x22760e382629137 0x98244fc3d50b01) (w 0x16bc29d48a18442 0x108418282f09147 0xfac05288a5883a 0x28400848a783ae)) (q (w 0x1b8c0c687409153 0x22b61f083c69157 0x3ec21082db0656 0xf6c2c048af871e) (w 0x16bc110853a9163 0x22d615083349167 0x22de08581070021 0x1daa45cc3370665))) (q (q (w 0x1d8245dc7370ace 0x1ce245ec56b0ace 0x22f445fc7330aca 0x34c0858816917b) (w 0x78240bc15702aa 0x23062db85b3038e 0x230e38f844b0e79 0x1734462c61b0b81)) (q (w 0x1602463c17f0006 0x25431548c98a9a 0x2292465c6f50d06 0x1cf43f2813b071e) (w 0x112c4048099013e 0x203640686cd0622 0x21ec09d838f114d 0x21141f586c7013e))))) (q (q (q (q (w 0x233611086fa914f 0x1d4c405824b0ca5 0x229e4538686919f 0x1cea1d5c3ab01d5) (w 0x1cca468c7630ad6 0x2346468855f0ac2 0x228e45182211081 0x234e2ae85610e71)) (q (w 0x234c3b785670e75 0x1b842b4873891a7 0x15bc2b386ee91ab 0x170400148d591aa) (w 0xae415545c18b86 0xcd4198856d0b87 0x1400582e70226 0x424082801091af))) (q (q (w 0x92c11088d291b3 0x22c246dc2390476 0x82c29748b18496 0x235e46b815891bb) (w 0x56246fc02b0665 0x235a41bc13b106e 0x16bc13148d7827a 0x92c11c48e18b6e)) (q (w 0x239609d87e491c7 0xcc2473c5b711c5 0xb9c2e1c3350b86 0x23a607c80fd0fca) (w 0x23ae07f88d711b1 0x1b22476c1d103e5 0x7ca477c8bd031a 0x23b4478c17702f2)))) (q (q (q (w 0x23ce23884d491db 0x23d638381c70db1 0x23de3a884450e51 0x23e637284450dbd) (w 0x23ee3a984450e55 0x1c72459c4711165 0x230e4618441088a 0x160247ec18d0471)) (q (w 0xd5414348ff8496 0x16bc11082649203 0x6340f049038b6e 0x1ebc2b786e2920b) (w 0x1ebc2b38746920f 0x242e0be847a9213 0xcd2486c0a102ad 0x41c45b880505d2))) (q (q (w 0xc4435983c50216 0x18403184e6900b 0x24461728334921f 0x14ac29682c306dd) (w 0x17402f84e69227 0x1c7c221871a922b 0x20243d782e5122f 0x246e45b81529233)) (q (w 0xb9417584450d52 0x13c4270491d9232 0x24860c68234923f 0x246a491c5b70d9a) (w 0x2464175891d0d66 0x246440281529237 0x1be2402c91b1186 0x63411a891d8442))))))) (q (q (q (q (q (q (w 0x564125892587d6 0x1d043f188b70ca2 0x241c48486b10e92 0xc4417488050882) (w 0x15842db891b1186 0x1a1a3f1c9190ad6 0x1a32402c445088e 0x2016402871f08a6)) (q (w 0x194a48dc7b105ca 0x248c1e3824b07c2 0x15843a9809f004e 0x1acc45b856b0e96) (w 0x4ec3f2841705c2 0x1f8c37d822100c6 0x1d442b786e51236 0x7c2493c9190ace))) (q (q (w 0x249c40b4929805a 0x249e48d89190d66 0x55c05288cd1245 0x15ac3a5856f0dca) (w 0x1acc45b85670ea2 0x246c48c87e300c6 0x49a491c9271186 0x194c0c183e1036e)) (q (w 0x248c122824b04ea 0x22dc49388c305ba 0x15bc35986e50ea6 0x1f8c03189190ac2) (w 0x22b432849239236 0x1d243f0824b01b6 0xb74050832b120e 0x18c48c856105ca)))) (q (q (q (w 0x248c220891b0fc6 0x6c1f08126915b 0x4ec12580110c9a 0x230c47c88fb05c2) (w 0x15bc45b8157115a 0x1f8c03189190ac2 0x91449184451236 0x1aa417286b0915b)) (q (w 0x1ac611082348d53 0x241c48489250e81 0x22b42b585b705ca 0x111435488b702ae) (w 0x1f8c03189230882 0x1b1a47dc91b1232 0x44110809f1242 0x23dc391813b0dea))) (q (q (w 0x55c47d88c311f2 0x159c2b785b7115a 0x111435488b70ad6 0x1f8c03189230882) (w 0x168a354c91b1232 0x111c32947e389e2 0x158c3a948ad8c82 0x158437048f78dca)) (q (w 0x15bc37848fb8ac6 0x23dc22188fb0e76 0x1b9422386809213 0x73404f80109233) (w 0x17445b81530276 0x242c2738179102e 0x14fa48dc5670ad6 0x1740aa49238442))))) (q (q (q (q (w 0x157423d492580c2 0x15b423d49278abe 0x2940e6492b8ad2 0x5e403088b702ae) (w 0x54c04d88b6925b 0x139c0bc892d02aa 0x230c2b585671216 0x24b635487af0f62)) (q (w 0x208a497c1fd03b9 0x24c620c88238872 0x73248bc809122d 0x2412499c05d012e) (w 0xa1a49ac5b70b66 0xa5c27a84190872 0x242c19a84df0782 0x21f4402856b0ace))) (q (q (w 0x1f9249bc92d0d52 0xf1401587d30886 0x24ee48d89169273 0x4f409d8939066a) (w 0x1aa449b815502ae 0x1aa449d4937925a 0x35c0a9493b925a 0x24fe09d8421127b)) (q (w 0x24ec050891b100e 0x201e49b892d0d52 0x24b448dc5a1083d 0x15ac2b3890b09be) (w 0x24ee354880710fa 0x201444280a30399 0x242c49b84e700ba 0x201c43e856b0ace)))) (q (q (q (w 0x221400849418d52 0xcb416083c69287 0x10e44a2c287052e 0x250c1c780d30832) (w 0x17427a893b1282 0x159c48584e709be 0x201c43e88050ad6 0x1aa6354892d126e)) (q (w 0x1a42403c3a90ab5 0x16cc2d7844709aa 0x1aa42b5887f1106 0x1d32496c87d0ace) (w 0x16cc2d7892d09aa 0x1aa42b5887f1106 0x742496c87d0ace 0x8da49bc8850d52))) (q (q (w 0xf1a49dc24b01de 0x8da4a0c3e101f6 0x252612589478442 0x7aa4a5c20b0d25) (w 0x88411a8185107e 0x1a5c34a86830496 0x15bc2db84470d02 0x221443e85670ac2)) (q (w 0x1bec110893a907f 0x1b943a987510d1a 0x159c456883f129b 0x16dc43e856f0ac2) (w 0x253e0c688c0907f 0x1a0c4a7883f0cfd 0x253422386910d02 0xb6c1958941115a)))))) (q (q (q (q (q (w 0x15bc40286a90b6e 0x15ac43f85670ac2 0x21f41c7893700da 0x251241fc7b11286) (w 0x106406984390876 0x250c1c7883f0842 0x20fe40287b110fa 0xcb421c843b0ee9)) (q (w 0x253c33f49378832 0x111c34886810d06 0x1aa42db894d128b 0x21fc2b385610ade) (w 0xf84456887d0ad6 0x1ec41de893705b6 0x28c43e82a100da 0x1b3249bc805107e))) (q (q (w 0x1d3437286fb129e 0x248c3414945928a 0x25362d786810d2a 0x1b943a889230df5) (w 0x220c2d7894d088e 0x25362d7853e9107 0xf1c441c3751105 0x20fc1508023126e)) (q (w 0x159c2b788050d52 0x20fe43e856b10fe 0x16c02f88830841 0x15bc3d886a9107e) (w 0x21f42b5887f0ace 0x168c1aa84f8907f 0x19fa441c55b050e 0x18ca49bc6cd088e)))) (q (q (q (w 0x40c4a1495180e6 0xc9c1f08941078e 0x20143d8887d05b6 0xa5c411886a92a7) (w 0x255617383350782 0xcd420c82971045 0x1d34223869092af 0x16dc46d868292b3)) (q (w 0x256c223895092b7 0x22b41e3894501da 0xccc4a9879506ae 0x20f421c8287052e) (w 0x24640c686a912aa 0x15ac43f89370ade 0x21f441f895705b6 0x240a41ec8050f62))) (q (q (w 0x1d4437d887f838e 0x1a5443f8682915b 0x107409588ad088e 0x24642b387b1107a) (w 0x1aa44ac887d0ade 0x1044441483d926e 0xe1419a833305b6 0x1584354883d0782)) (q (w 0x1ec4402883f0ace 0x220c199483d90fa 0xf041c284111107 0x22b616d85670ac2) (w 0x158414382971105 0xa447648838ace 0xea41e380d31286 0x20fc4aa86a90b46))))) (q (q (q (q (w 0x107441e887d100a 0x7440f749038f62 0xc9c48184f90a4a 0x220c4568955110a) (w 0x21f440287b105b6 0x220e41f883d0d52 0x68c481c1ad03dd 0xccc15088ed03a2)) (q (w 0x15ac2b788851106 0x201441f883d12aa 0x220e354887d0f62 0x7cc0d680290345) (w 0x704496491983de 0xccc3ca83c71232 0x220c21c8287052e 0x1aa416782db115a))) (q (q (w 0x20fc2b5856f110a 0x20f443e87b1100a 0xcd41e08956907b 0x201441f883d0783) (w 0x55a3d8c87d0f62 0x7ca402c7b1078a 0x20fe476883d80c2 0xc1c43ec55b0b45)) (q (w 0xbc420a82851107 0x159c2b086a91186 0xc14441488580c6 0x158435482f3050a) (w 0x13a426748838ace 0xf1c3ca83a90b46 0x16cc2d7810b115b 0x105c44283330f62)))) (q (q (q (w 0xb3c0318883082a 0x23c443a492d900a 0x220c09d892d0022 0x22b2496c7b100c6) (w 0x24b443f86a3116e 0x1ec409585b30b5e 0x105420b88850666 0x201416780631106)) (q (w 0x6340f786d2926f 0x13e411a81d10a4a 0xea432c85a30496 0x8841e383e10f2a) (w 0x1da44a1c701116e 0x1aa42db89370d6e 0xccc16d87b10ac2 0x220c20a8417110a))) (q (q (w 0x24b249bc80500c6 0x24dc3ae86ff10fe 0x21fe095856b0d52 0x1bfa496c1c709a5) (w 0x16dc2d784711142 0x21fe43f812b0ad6 0x1adc3b489430eb9 0x158435485b710fe)) (q (w 0xccc16d87b10ad6 0x220c20a8417110a 0x1b5a43fc80500c6 0x74429281ef125a) (w 0xea42d184e909f2 0x1c1445b83c70f2a 0x16cc2d787670d7a 0xb6c3d885670d52)))))))) (q (q (q (q (q (q (q (w 0x105420b88850666 0x201416780631106 0x22dc23888ac926f 0x21fc375869f0dd2) (w 0x105c4428333126e 0x16bc0318883082a 0x15bc3d886a90b66 0x21fe16788050ad6)) (q (w 0x552441c441120d 0x108243fc7b110fe 0x21ea1e1c1590786 0x14fa442c7e5088a) (w 0x2440b48ad86ea 0xf0c09e813b110a 0x1ec443f83351186 0xe2420c43c3900a))) (q (q (w 0x227436448058872 0x1f4c421802d107e 0x20dc20f812b027a 0x16dc2d787351046) (w 0xae43d787b10d52 0xf0c48b83350662 0x20fc44e86cc902f 0x4f40088843005a)) (q (w 0x208c41b841f0256 0x205c22186b30e9a 0x16bc19a83310572 0x1ebc3d886a90b6e) (w 0x23ca40bc3c3122e 0xb3c43fc5b30b5e 0x1b340e3874b102e 0x210c354874d107e)))) (q (q (q (w 0x22161e187b102b2 0x22762ab82270a91 0x105c44287510ad2 0xa6c0ac8479050e) (w 0x1aa449c802d0546 0x1ec441b801105b6 0x1ebc48b82e70d66 0xa1a442c8170786)) (q (w 0x5643ce8417113a 0xb9c41b801105b6 0x194a3cec5690666 0x1e7407688e911c6) (w 0x16dc47686cd031a 0x1ebc48b82e70f62 0x1d4c2b486e5110a 0x1acc35484790aba))) (q (q (w 0x110c2b2874b102e 0xa40ab479d8786 0x20dc008879d113b 0x245c3d782e70f62) (w 0x110c40b86b30786 0x7bc49686cc8f3b 0x74427c85251187 0x16cc2d785a309d2)) (q (w 0x205c17382db059e 0x1aa43a686b30f5e 0x210c48b88850666 0x74446148e38786) (w 0x16cc2d784e90a4a 0x245c40b82e7059e 0x1aa43a686b30f5e 0xba461c3c31086))))) (q (q (q (q (w 0x6cc0df857111d6 0x60c108852b0976 0xccc47185591186 0x1acc41b8011110a) (w 0x1ebc48b881705ce 0x110c3ce87b10786 0xec10780be805f 0x4416d806b0306)) (q (w 0xb9c35987b1106e 0xf0c40b87af122e 0xccc141802f06e6 0x110c48b82db110a) (w 0xbe1e187af102e 0x157c47b88b30e95 0x152c017855b0ae6 0x1e743a8884311c6))) (q (q (w 0x1aa4221874d0786 0xee20a8154805f 0x1ebc3d88817005e 0xd54199402f8786) (w 0x221629284f88f3b 0x22ce07e80f90021 0x61411088ed11dd 0x234a461c8db046e)) (q (w 0x230a471c8d108e2 0x3b442186a90b6e 0x22cc32788eb0dc2 0x1ebc48b82e70d5a) (w 0xbc1e187b1102e 0x63447686c89187 0x92c46888db030a 0x210c35485b71186)))) (q (q (q (w 0x193c47586e101da 0x245c17386ad1166 0xbc3d888170f5e 0x6540c148b38786) (w 0x1cd40e386c9107e 0x4ec00888e10d5a 0x210c45981590256 0x205c173802f0d5a)) (q (w 0x1aa41e187af122e 0x238c451402f8f62 0x1cd4397890911a6 0x22c437043c38d52) (w 0x4ec46c8152902f 0x26c35680a10022 0x1ec43d7802f122e 0x1cbc1e185a9102e))) (q (q (w 0x12e40c284aa8787 0x210414384f91182 0x1aa420e85a30716 0x2024017881100da) (w 0x1ebc3d8813b0ff2 0x6c42554817922e 0x12616684b90092 0x12439b834b08c5)) (q (w 0x108c21c882307fa 0x4439a85a9102e 0x45c3d7809b0142 0x245c04a862f02da) (w 0x157c2a587b1005e 0x11f439783db0786 0x1ccc35686a90aca 0x208c20f404991a2)))))) (q (q (q (q (q (w 0x1ccc024832b0532 0x1ab405080110276 0x1ebc01789170136 0x24fc3d740498f62) (w 0x26c35680a10022 0xb363d8802f122e 0xf0e2d985af09a9 0x202440881c70ded)) (q (w 0x1ec401786a90e6a 0x11c449a88d487fb 0x1cd4404881100da 0x1243d8802f0d52) (w 0xb3c1fe83c307fa 0x1263548735059a 0x4ec024880b0c9d 0x1ab404d80a10022))) (q (q (w 0xbc3d887af122e 0xb362b586fe8093 0x208c3818891078d 0x108420e81fd0656) (w 0x1be437a88cb071e 0x1ec4083802f0296 0x111422081f50092 0xff409d86f887fb)) (q (w 0x77c37d87b10882 0x1b42db85b3031a 0x1b6c02482cd005e 0x22a2166c0490ade) (w 0xff634f88f90136 0x26c37a84450df5 0x118e01787b10022 0x118c22280a10de9)))) (q (q (q (w 0x1a8c01787b10df6 0x71c166c2cd08c7 0x1c0412586b08d3f 0x4409d88af0cb2) (w 0x1d0c392809b0142 0x1d9c2208445031a 0x1adc37587690eba 0x1aa42db869f0e9a)) (q (w 0x15842b7802f0f62 0x1a7e02485670ad6 0x1b437589350eb9 0x1aa42b5856f005e) (w 0x1a7c03689348d47 0x13a429446ad805e 0x7f4297875e8d63 0x208c16381dd03ea))) (q (q (w 0x1b42db85b30c6a 0x21fc46a41dd805e 0x1a7c2b581dd0d5a 0xf1c1948095059e) (w 0x107418282f10656 0x1084017800b0d52 0x1241c787b1020e 0x77634f80490d46)) (q (w 0x1a8e017806d129d 0x1ab63a584410e81 0x1d0a404c8830dc9 0x2024351874d0882) (w 0x15bc35481dd0d5a 0x20220eec0490ad6 0x77409d86ad126a 0x15bc017806d0f62))))) (q (q (q (q (w 0xb3434f80490ad6 0x44050872483bb 0x1c8a166c74d088a 0x253c351c74b088a) (w 0x1b416680110142 0x118c2b783fd0ad6 0xb3635487b1005e 0x1ec404d89350d45)) (q (w 0x118e2b5802f00da 0x118c16689350d69 0x1ec434f81dd07fa 0x15ac2b7802f00da) (w 0x186c2fc41dd8092 0x22dc42542cd8bc6 0x284052869b10ea 0x111445383eb108a))) (q (q (w 0x1240ee880d0882 0xbc3d8814b0d52 0x1b44a788428093 0x204422186a90e9a) (w 0x124227802f0762 0xb3c1e141dd8f62 0x4ec1ba842107fb 0x15a43a884710f5e)) (q (w 0x7743728843038e 0x245c04d80a10022 0x1aa4221874d0d66 0x113c01783b11022) (w 0x2532231c7b10092 0x1b942b4875108e2 0x1aa4221874d03ba 0x60a231c4630092)))) (q (q (q (w 0x7840c28243049e 0x236403685b70b66 0x7743728843038e 0x1d3435989170136) (w 0xec440886a90886 0x1ec4024844f005e 0x17ca0eec4630432 0x3cc11b44638c36)) (q (w 0x16dc466880b0ca6 0x157c46785650ea2 0x28435980110276 0x1ebc01789170136) (w 0x1d2c2b686e50762 0x12422187b103ba 0x12621987e8805f 0x119a0eec46908da))) (q (q (w 0x29443a45f386b2 0x27c43d45f98142 0xfac09d85f90d8e 0x1a7e0ab815300b6) (w 0x1e92351c2e50841 0x16a43dd46a98142 0x1ace21b841c8d5b 0xcd23d7c38d0841)) (q (w 0x10d414347b1853e 0x202621a84188fd3 0xcb2405c3a7050d 0x6e4262480d852e) (w 0xa1a408c5290a5a 0xa1a40bc3dd07c6 0xaec143484187e6 0x211640b83c69087))))))) (q (q (q (q (q (q (w 0x1fa243fc0dd0839 0x88429e47e98866 0x228e257851a9107 0x147a453c18d11cd) (w 0x72c0f948a983ea 0x50e1a98142915f 0x22c61ad8095065d 0xcb2459c0a50669)) (q (w 0x11243e948b786b2 0x190c00848c18fc2 0xc46285e28c87 0xd401885e384fe) (w 0x46408d80e701c6 0x87c463403582ce 0x112c3a448c38436 0x60400848c58e56))) (q (q (w 0x1f84225887a8303 0x23361b282869197 0x233e371844b0dbd 0x2346326844b0ca1) (w 0x2366236830908d1 0x236e140828507fe 0x1fec38e84490e35 0x239e257851e91c7)) (q (w 0x554474c0d302ad 0x21ec22787d291d7 0x11ac160846891df 0x23e61d485a291ef) (w 0x241e392844f0e69 0x2426363844f0d91 0x1be248bc5550b45 0x19b2496c6f70892)))) (q (q (q (w 0x1d0249ac72d0266 0x1b2a49bc7330892 0x194249cc6c90892 0x1d1249fc64f0892) (w 0xa1a4a1c7370892 0x35c0894045808a 0x25361a58460928b 0x253e21d82e1083d)) (q (w 0xcb24a8c55d0db1 0xf4c22e495385ca 0xed24abc5af0b4a 0x108c22e49598b5e) (w 0x257606c813e92b7 0x11aa253c4a71215 0x93408d495f86c2 0x15ac23d40338066))) (q (q (w 0x1664427424d8ace 0xb4416a85e288f7 0x258e096826292c3 0x107420c806305e1) (w 0x259e108852a92cb 0x25a627f833b0641 0x8601082bf0099 0x10324b5c4b70a5d)) (q (w 0xddc2f1496d8272 0xfbc143437786fa 0xfb4420437d87ea 0x21061af88cc8bc7) (w 0x1654169812f0819 0xa1c18584e2919b 0x1182271c2c10f2a 0xf6c2c1496f867a))))) (q (q (q (q (w 0xf4c1db4971895e 0xe14177497381e2 0x57431f4975850e 0x240c0f949778c3e) (w 0x18c02d83309207 0x25ee28685b892f3 0x137a4bec7790b71 0x260616e897f89ea)) (q (w 0xeda4c1c33b0a31 0x13c436a498581e6 0x3dc1db49878b76 0x262e214845c9313) (w 0x11824c6c1690cc9 0x83c13a43398672 0x264614783b6931f 0x1b444c9c5090b71))) (q (q (w 0x17ae2f5827e932b 0x1de44cbc4af0921 0x47405f49998daa 0x26664cc86d0823b) (w 0x26624cdc16508c1 0x10f4234499d88de 0x2686147831e933f 0x268e1ac86c70a12)) (q (w 0x7d44d2c24504e9 0x1b0a28dc51b0b06 0x1b042dc89a784ce 0x1de4257851a9353) (w 0x1b4427484f10daa 0x1b0a28dc55d0db2 0x26a64d489ab8b32 0x1b344d6c7f508d1)))) (q (q (q (w 0x159c28d83c9112a 0x9c196451b8aba 0xcdc22c49af8662 0x23fe1ea88fe9363) (w 0x14bc4d9c1bd04e9 0xd644d749b58422 0x26e61e48468936f 0x254228dc5650a35)) (q (w 0xaaa28dc51b130e 0xeda4a8c32d135e 0x4e4205498781e2 0x260e2df89829377) (w 0x119a4dec28f0765 0x1e224dfc30f0616 0x225422e49c18a96 0x271619d84589387))) (q (q (w 0x98a2f3c5e704fd 0x5a422e49c78272 0x1b343fa89169393 0x110c22c49cb8b7e) (w 0xb744a849cd8676 0x20224e7c2870286 0x17a413f480985c2 0xb744d889508bd3)) (q (w 0x16ec2be49d18d8e 0x75427749d3895e 0x275e03a832093ab 0xc8a4ecc5bd08b1) (w 0xb3413f49db80ea 0x1dc24eec383059b 0x16644b649df851e 0x1664099840c92db)))))) (q (q (q (q (q (w 0x26764ce84de93c3 0xbba4f1c4390b45 0x279627084df00ca 0x110c3c984330d99) (w 0x168a4f3c6c91272 0x27ae2ab89e9887a 0x168a4f6c5bd0d9a 0x27664ec89ef8846)) (q (w 0x27a24f8c9670305 0xe9c23649f38a36 0x10cc3c949f588d6 0x27e64d386c093ef) (w 0x26a62b487791351 0x22544ecc33713b1 0x159c36c89f30d9a 0x26a428d855d1022))) (q (q (w 0x27ce06a81529353 0x146c4d489e30d95 0x26e4182899c9353 0x267636886c7051e) (w 0x20424dcc7f50b45 0x146c4dc49fb9082 0x27bc4e689d093fb 0x20424e6c6d50d92)) (q (w 0x1b3444a89cd13b2 0x146c4d4828713fa 0x26a62ae86d90ace 0xbc48489e7139d) (w 0xea41d68468939b 0x273c4ce878893a3 0x1b4436a89d1050e 0x152c2ae86d90d92)))) (q (q (q (w 0x146c2b389cd1352 0x204419b89a28f13 0x157436486d10f12 0x26a42a084df059e) (w 0x1e2628d8567139a 0x1b542be84ad13e1 0x1e2436688951382 0x146c34d89a90a96)) (q (w 0x27342ae86d90da2 0x27ec366469b8ace 0x16ec2de89ed0daa 0x146c2ae86d90d36) (w 0x16c0ab469b8aca 0x16ec36c478982a6 0x6c43db499d9396 0x11e60be84788f6f))) (q (q (w 0x682115c17b0455 0x5f423e41a182ee 0x7360bc81cc88fb 0x7420e7c179039d) (w 0x5dc0d141d182f2 0x8a60bd82288347 0x17e2113c17b044d 0x5f449345f98136)) (q (w 0x24ae0be892a924f 0x269a126c17d0499 0x120425a49a384da 0x15462428550896b) (w 0xb5a16cc27905b1 0x5c40e442d784f2 0x726242855282e3 0xe0a112c1730449))))) (q (q (q (q (w 0x9ec1c0438384f6 0x6460b781908703 0xa4a14ac2770529 0x5d4239429384ee) (w 0x11d60ba847488e7 0x22ba2a9c4811069 0x16fc3d448358132 0x23c647889188f53)) (q (w 0x253246bc09b11ad 0x99c11d49198b7e 0x269e137893a929b 0xeda4d4c26f046d) (w 0x9e44b049c18886 0x258e135896292c3 0x25ca4e5c44508c1 0x9ec1bb4447888e))) (q (q (w 0x25ce27e851886ef 0x276a4e6c4410815 0xa0442f49d188a6 0x24ce0bc893290bf) (w 0x26124b8c5bd12e1 0x171c001498587a6 0xe2e280028b8f 0x5fa2e2c5cd02fd)) (q (w 0x17440bf45cd8b9e 0x9fe2f2827e82ff 0x143a2e7c60d0a1d 0x182c28745d18c22) (w 0x179630d85ec8a1f 0x143a2edc61b0bb5 0x1874001450f8c36 0x173630e85cc8007)))) (q (q (q (w 0x179a13fc61d04fd 0x183c2ff45e78c32 0x17a62fe85e88bdb 0x17622e5c5e10b95) (w 0x17842e345d98bc2 0x5de0bb80108b8f 0x420bec17d0021 0x5ec008417982f2)) (q (w 0x1786352801082f7 0x422fec67d0021 0x1af400845ff8d6a 0x183635d80108c17) (w 0x42307c6630021 0x1adc00846118d7e 0x4631280108c33 0x60a004c0090305))) (q (q (w 0x3c0c1400d801a 0x60e13e8472801f 0x60a239c27d08e9 0x11fc239418388fe) (w 0x11d6185888488e7 0x25b230dc44512d1 0x11444c4461d889a 0x11ee224847a8c4b)) (q (w 0x1a6c28d85431371 0x19f616989a08cc7 0x12bc28c84e91371 0x1a9633186d30a06) (w 0x1b1c33ec5030cf9 0x1b5235ac33706b2 0x240bd46a58d4a 0xd7c35246b7801a))))))))) (q (q (q (q (q (q (q (q (w 0x140c2dc46a5866e 0x1af62ca85b88d77 0x102235fc30f0a59 0xb8c20f48858846) (w 0x25a607983b485c7 0x267436a496d8d82 0x25424c4c30b06be 0x15a44fc499d85b6)) (q (w 0x24e436885030b72 0x1b4c36585950ace 0x1ad436449d98cc6 0x20642a446b58ace) (w 0x4cc35a84670742 0x1fd42ab86c30cca 0x27642d585bb0daa 0x1b4c36589390b2a))) (q (q (w 0x159c33184790da2 0x1ad6143855d0db2 0x155c2a480d9044d 0x1ad41c48433083a) (w 0x15a43318479050e 0x1ad627b88108cc7 0x1b644c485bb0daa 0x1a9240cc6630aba)) (q (w 0x1b6418184190a86 0x10d423584350aba 0x1b44331881913b2 0x1a9607b89a88cc7) (w 0x16e235ec5050d79 0x17c17948199126 0x27a24c4c333065a 0xcfc4eb49d989f2)))) (q (q (q (w 0x3c004887493af 0x1c0a249db801a 0x1b0c2cb85b893d3 0x27be181841893db) (w 0x213a331c5650cc5 0x95c4ed49f18b22 0x27fe099840a93fb 0x2794500c4e90a31)) (q (w 0xf5407883b49407 0x281e3f98468940b 0x1462504c02502ed 0x16442dc478b8f16) (w 0x283627f85b89417 0x27e4274856d0f15 0x16d419b86d50b46 0x1de42b6896c8f17))) (q (q (w 0x1fcc4fa878b1416 0x19141d483c90db2 0xf74364837b07de 0x198c36b8287140e) (w 0x11bc2a585388f17 0xb4c099840e92db 0x283e36986650d86 0xd6436385a309e2)) (q (w 0xea42c887f313ea 0xa1c1ee86c906f6 0x1e2c50386630dae 0x14242b586d08f17) (w 0x26f2509c5b91423 0x2340ab49bd86f6 0x27dc0848371142b 0x168c09d84f910ea))))) (q (q (q (q (w 0x18c1d4846b10ca 0x10744d186c10832 0x1fcc1438a070742 0xeca4fbc78b0d96) (w 0x26843634a1786ea 0x16d4235833706b2 0xb3c4fc856d0da2 0x11c426749a18832)) (q (w 0xe844d086c893f3 0xa1c4fb846907ba 0x26863c586cb0fe6 0x1e4c369858f1031) (w 0x2866144891093ef 0x21d250dca0d0da9 0x287620b8979135e 0x1b0c50fc5930b71))) (q (q (w 0x27dc36386d509fe 0x28863f1896493ef 0x2884511c35908d5 0x281c1d083a913ee) (w 0xa1c3c586cb1342 0x1e2e33186d70fe6 0x131c4d0c1b91365 0x42401485710956)) (q (w 0x11ac1ac832702ae 0x17e4484885d0cc6 0x21ac09d847d10ea 0x242420c841d13ce) (w 0xf741d0893910ba 0xa1c331878b08d2 0x3b40ab478b8fe6 0x279e095840e8fe7)))) (q (q (q (w 0x9142bb88a904e9 0x22a610b82748aef 0x15de2be85770b05 0xa1c3c583ed140d) (w 0x27de27c85a28f17 0x15642d14a078ab2 0xdd416784189443 0x289e2c88a0c944b)) (q (w 0x11aa514c5910811 0x198c21f8a2b903a 0x137a516c78b050a 0x28c64f28a2f860a) (w 0x168a166c2cd0701 0x1a6c2a185471462 0x16e42ca86d30a36 0x1b5c2b286d10a12))) (q (q (w 0x19921c0c6cb0d8e 0x1a6e366851b8852 0x16e4204831508b1 0x6a60d484b49463) (w 0x15ac364837b1461 0x1a6c50585090da2 0x1b1c36683810b22 0x9544ed43818d96)) (q (w 0x147c0fa8275096b 0x28c6237853e8d37 0x1b2c3638a111415 0xdd42044a33912a) (w 0x1b5c2b38894946b 0xe0636683811466 0x276a47cc3a711f1 0x23e443e4a338426)))))) (q (q (q (q (q (w 0xa0412689e4946f 0x225422a838109e2 0x28ee2b588109473 0x28e2358c4ad0d61) (w 0x141436984030622 0x14a425c83809473 0x28e436a4381866e 0x116251cca0b144e)) (q (w 0xc4427884550702 0x1b4451386d50806 0x282c28286d30a12 0x14a21c0c51b1472) (w 0x14aa513c2bd0572 0x265251cc52d0586 0xe061c086d70aca 0x154251ec47709bd))) (q (q (w 0x8be2be8583045e 0x28fe17e82f9063d 0x14a42958a3306dd 0x12b443e8283050a) (w 0x1b642d1854b0afa 0x14400a85c69467 0xbc200ac323063e 0xe9443e4a41860e)) (q (w 0x13c45194a438b46 0x108c22a83111467 0x6a42c04a45912a 0x6a613f86050afa) (w 0x141436985651489 0x18164c986d10b72 0x9d44c9c20f13b5 0x5ac523c627148b)))) (q (q (q (w 0x18163028a1a9493 0x292e27982e109bd 0xb62302ca110c09 0x2846191831f00a2) (w 0x5a452484b50c89 0x181630285b89493 0x146428f82ff13a9 0x28cc36949d5895e)) (q (w 0x1b5422a83110a0a 0x28ce50685b90a66 0x208c25c89b10f7d 0x142428286d10da6) (w 0x283436a83810d96 0xe062dc8a330c0a 0x1b42302c4f1144d 0xe0436b85090aca))) (q (q (w 0x284c44a43818b72 0xbac0e643818702 0x15ac48584df09c2 0xbac20f49b189e2) (w 0x175e2eb81909427 0x1b5c519c5930d85 0xcec2304a4d8702 0x29462b28a4c949f)) (q (w 0x1382529c7710da9 0x13c43f181cd0a82 0xb3c529841905d6 0x1b0c2cb86d30832) (w 0x293452886d1051e 0x276a529c3810d92 0x13c451c8a558422 0x208c36185970da6))))) (q (q (q (q (w 0x294c21189c50daa 0xa3c50b8381112a 0x22543648a510da2 0xe044d586ca938b) (w 0x159c5264381938a 0xb1c3df43818702 0x14d411b49c58582 0x29361258970942f)) (q (w 0x21d608180fb10e9 0x294620f80db0725 0xa1421a82e11012 0x295e420846a94a7) (w 0x218609388610251 0x296652b83dd08d1 0x28b651683e30fb5 0x1e2c185828510f9))) (q (q (w 0x1f6a52dc8f708d6 0xa444b04a5d938a 0x3b41da83b9079a 0x4bc098867f02a6) (w 0xdec20584090256 0xab436c86990d9e 0x280c36943cd8b22 0x1de419b84af0d7a)) (q (w 0x11b436a86d11216 0x1b241f18a2d0ad6 0x10dc33286cb079a 0x296c21187f5087e) (w 0x1b5c1c086cd0622 0x13dc43e43cd8db2 0x36c178841e8813 0x1af64b283930016)))) (q (q (q (w 0x54c36880ed1321 0x2334095867f0aca 0x1b4c2ca82d3081a 0x28b452e83c90d92) (w 0x1b2c33284230fb6 0xf3433188f7086e 0x26ac50d83810d9a 0x198c47b84370d96)) (q (w 0xe061c086cd079a 0x49c09480cd01d5 0xf361698320819b 0x19fe1c0855f1329) (w 0x117a4cac21504e9 0x118c41749ab8676 0x8542964a039422 0x1b5c519867e9423))) (q (q (w 0x286e27984de8cff 0xf7e1f483df050d 0xfa61fc83f1050d 0x1dd2516c25904e9) (w 0x14a23bac3a70612 0x294420c4a3389e6 0x296e170897e94a3 0x1e2a52fc5610d79)) (q (w 0x1efa530c283050a 0xcdc2974a639082 0x28ce4208a3294cb 0x299e18783070831) (w 0x19fa534c309050d 0x5521c0c3810aba 0xe84528467f812a 0x12dc3684a6b8f26))))))) (q (q (q (q (q (q (w 0x29b636985031126 0xa1a537c37b0765 0xcdc1fc83f1133a 0x11744c684590c8a) (w 0xfc61e483810d8e 0xfe619682bb12a1 0x1b2a538c3a10f25 0xb6c52843f187e2)) (q (w 0x29d63ba87e294e7 0x140c3bc86d30f7e 0x282c1f84a778da2 0x15842c2858714ee) (w 0xfc636b86cd0abe 0xb5e417846305ad 0x14e429f822d0391 0xeb41d287928393))) (q (q (w 0x161e1e98968845b 0xa1a4b4ca07050d 0x282a503c8231442 0xba40e64a218ef2) (w 0x29de27884df09c2 0x29e61c086c71442 0x282a53dc9270abe 0x1b4453d86d30a06)) (q (w 0x1740e64a7b8abe 0x29f617284e70662 0x7d41e98a2d0c89 0x1584364851d08b2) (w 0x157c3bc86d5066e 0x1b1c17284df09d2 0x163253fc9270702 0xa1c1168a8193fa)))) (q (q (q (w 0xc2c53f83550a42 0x1b1c17284df14fa 0x29ec36589270702 0xfc636686d707e2) (w 0x163c290c6bb0da1 0x157c1f886d70da6 0xecc00b829487e3 0x13d443e4017876a)) (q (w 0x1741984a7b850e 0x29fe17484e714fb 0x13c44e288f907f5 0x2a1650084de9507) (w 0xcb2538c3a714e1 0xb7450d4a878532 0x107c06d8a1c9437 0x37a50ec2e50f26))) (q (q (w 0xd0413f4a8981d2 0x9fc2f74a8b8bde 0x117c5458292951b 0xd2c1228a469517) (w 0x12bc22c8a478b06 0x276a547c6d10daa 0x116419b8a91936a 0x2a3e2b58a8f1527)) (q (w 0x2a5636683f10db2 0xd2c31384b51489 0x1a6a522c45f096b 0x1914522845788ae) (w 0x1b54257877907b6 0x280234dc56b0da2 0xc9c51d4a45866e 0x28d41e34a97852e))))) (q (q (q (q (w 0xb3c1748875152e 0x13c44d884df0d96 0x1a6c1ed86450792 0x1b341f886d9152a) (w 0x21d61c086c7049a 0x21d42c889b10d95 0x1b5c3668a950d36 0x2a2a34dc3f10db2)) (q (w 0x12bc249801908ae 0x1b1436786d51332 0xf6423883b10702 0x2a3c1ed864507ae) (w 0x115e2b586d10a06 0x62625881890925 0x163c29d82210d85 0x1b042b586d108e2))) (q (q (w 0x2cc31344b18ade 0xcb419a835d00da 0xb3c17b82fb03a6 0x13ac01b84cf09a2) (w 0x17c413f85cd0b96 0xa2400c82930bde 0x153c2ba84910926 0xf6c22b81890962)) (q (w 0x11c454783d907ae 0x1a6c369858f0a06 0x15bc2b586c10da2 0x1a6436286cf0762) (w 0x1b6436683810d8e 0x191201bc6d707e2 0x11744c68459096a 0x133429f40b38daa)))) (q (q (q (w 0x225454980b28313 0xde36683f1006e 0x1072059c3051015 0xba419842f781b2) (w 0x115e16e878287e3 0xcb2258c6bb0da5 0xd3c48044b585ba 0x13ae1aa880c899b)) (q (w 0x13c44e288f9050d 0xa0414283fa8aeb 0x172e031815487f7 0x12ec4b345ef866a) (w 0x159c2ae89c28d33 0x159c44a8a468d37 0x159436886d5095e 0x225422c855d0db2))) (q (q (w 0x19923c1c55d0ace 0xd74548480d82d6 0x1e0c34d880d0c4e 0x1b341c086c7006e) (w 0x1a6e14488b8806f 0x1b323c1c2a30669 0x108c50e833708c2 0x21d61c086c7006e)) (q (w 0x11842be82b50351 0x22e61c5841c8353 0x1b22480c55d1129 0x29dc258498d8ad6) (w 0x2634368890b1442 0x1b1c36586d70b22 0x179400b44b18702 0xe0436286cf105e)))))) (q (q (q (q (q (w 0xd1c230401786f6 0x121c2128427002e 0x1b5c36584b10daa 0x1f8a00bc6cd006e) (w 0x108c00b8a7712da 0x12c41bd80370b22 0xe0436386cb0dae 0x242c53b897c802f)) (q (w 0x16441c086c7002e 0x102200bc6cb0dae 0x1e6c4c44409850a 0x20642af84230812) (w 0xdec00b80370b22 0x1b1c25886d70d96 0x1484366879f0702 0x1b5c2c880170da6))) (q (q (w 0x11c40e440178d96 0x1b444858a790da6 0xf3c2f486150abe 0xdec00b83d1112a) (w 0x10942c884b10762 0x1b1436786cb084e 0x5e36b80370d9a 0x21d40e4c55f1129)) (q (w 0x12c62b580170d9a 0x6a429b82610d85 0x16e423084fb05fa 0x121c36686c50d9e) (w 0xde425886d30b1e 0x4ac36b856b0d92 0xdc2118375083a 0x6a62af86d9002e)))) (q (q (q (w 0x97a0d0c1ad0341 0x163c36182210312 0x163c2b685b90d82 0x6a436b84b10da6) (w 0x626366856b0392 0x6a6369858f0d75 0x107c273890f0399 0xe04363842305ca)) (q (w 0xdc0c4890b002e 0x1b5c0c486d10352 0x168c18584f8802f 0x17a430a822e8313) (w 0xdc28d86ca8353 0x159c00b40378d9a 0x8be2b280168393 0x1b4c28189ed0da5))) (q (q (w 0x8bc368803710ea 0x1b3400b81c91202 0xde1bd83b4802f 0x5c3668a490cc9) (w 0x7260788036802f 0x29ca117c10502a5 0x10d452844b1886a 0x273a28dc5e307ca)) (q (w 0x29842c888190abe 0xf9400b83810d8e 0x29ea290c01707e6 0x50c23545e58fea) (w 0xe04363801714c2 0xcb41bd82cf110a 0x17941f182bb0d92 0xe043638a610286))))) (q (q (q (q (w 0x1b5c2908591002e 0x185615d89888a43 0x1b2c29088931415 0x29b42dc45218dae) (w 0x13dc29484b7139e 0x50c1f985e307ca 0xe04363801714c2 0x1e2c3fa84088d77)) (q (w 0x1b5c2c886bb002e 0xaec4e289888d77 0x148435d86cf8502 0x1b1c00b8a610286) (w 0x50c23686cb0702 0xe04363801714c2 0x92c2b486c08a43 0xfd432283f30db2))) (q (q (w 0x1b4425785830cc6 0x1b641e486d50aca 0x5c290866307e6 0x1b1c530814308da) (w 0x11b235dc0170702 0x198c53081430d9e 0xe0436385210d76 0x10dc2354521802e)) (q (w 0x29840a185210d77 0x5e1c086c7002e 0x14ba1c0c4bf13b5 0x14861c084bf94aa) (w 0x16fc36a85bd0db2 0x1e6e4b389da8f17 0x1b442ae89bd0dad 0x13dc1ef86c90abe)))) (q (q (q (w 0x1b641e483810f36 0xf7e2df86d50b7a 0x1e6c4fe859d0b19 0x1b6436383df0702) (w 0x1b342df86d50b7a 0x4cc23d43df8d96 0x11ac1f987f48f3f 0x1b641ef881988da)) (q (w 0x168a43ac0170b76 0x178c3ba830b0b0a 0x16ec36c89ad110b 0x2a0244ac0170daa) (w 0x1b4c4f289018b36 0x249c36886c90cfa 0xb0c234855f0ac2 0xcdc44288950502))) (q (q (w 0x1b542dd86d910ea 0x5c1ef86c70d96 0x22163fa846a90eb 0xf7c23684bf058e) (w 0x283a25fc875002e 0xf74364837b0aea 0xd7c36380170b4a 0xd9433186d71082)) (q (w 0x12fc420843d08d2 0x5c1ef86cb10ea 0x12fe1bd8a2887bf 0x199422dc42908b5) (w 0xcdc1ae8627101a 0x1b5436583c90f16 0xe0454048758b7e 0x25b60768236912b)))))))) (q (q (q (q (q (q (q (w 0xd5414385591129 0x21d4290897d869e 0x16f42df86d90daa 0x1fba43ac3df002e) (w 0x1fbe1f985e30fea 0x263643a86cd07be 0xf7c2dd8a230da9 0x1b3400b898d0db2)) (q (w 0xd6436787f510ea 0x263436c85bb0daa 0x21d436683df002e 0x2666110894c931b) (w 0x1b341ef898d0fd9 0xe844b243df90ea 0x21d627b84f1050e 0xb043ba83810f36))) (q (q (w 0x16fc36c86d50f16 0x26361ef80170b7a 0x10dc3318875146d 0x263435d86cc90eb) (w 0xc0c52849b187be 0x270e2f183e507da 0x1b6443a85bb0da9 0x26c416086631386)) (q (w 0x5c4c686cd086e 0x27e4368487587be 0xb3c2ae855f0dae 0x16fc29086d4931b) (w 0x10dc3318a728a43 0xfcc2f183e507da 0xf7c00b85210d9a 0xd342f1452190ea)))) (q (q (q (w 0xe844c684189363 0x15d414384e90da6 0x16fc36a834f140e 0xb043ba89b10d9a) (w 0x5c2d385a50a42 0x288a290c87507be 0x1b3436a86d3886e 0x148436c85bd0b76)) (q (w 0x14861ef801710ea 0x1b3443ac43708cd 0x13dc2788a5e931b 0x22542aa85590f36) (w 0x24043cd45558702 0x16fc36a83810aaa 0xf7c29080170d9a 0xf7c21b84688703))) (q (q (w 0xe061c085558a42 0x1b642de85550d99 0x1b521c0c0170702 0x15562df878b12fa) (w 0x10cc234478b931a 0x1554366878b0286 0x1b5421b85f28aab 0x1b642de85bb0d9a)) (q (w 0xf7c29083810aaa 0x203448c4017802e 0xf7e23784928703 0x22a2290c09502ad) (w 0x49c0ab81b70172 0x15564ad841e8173 0x1e2e37585050dbd 0x1f523cdc7a70c8d))))) (q (q (q (q (w 0x139a3d3c4ff0a02 0x8240f8480d88ee 0x240619986de912b 0x256e1e9844308c1) (w 0x4d609a81370b8d 0x1e1209bc15f0ccd 0x3440f478585ba 0x1e9c480497d801e)) (q (w 0xcf4314490189fe 0x13fc3df86ec931b 0xb1c28286eb0582 0x11f40f384aa9363) (w 0x1b0437485650f2e 0x1bac44885070a06 0xaec16382830f7e 0x270e4d886df0582))) (q (q (w 0x18a44e7c1651231 0x1e5c48080970d02 0xb0414185b30792 0x140436089b10dbe) (w 0x27b615d89c30dda 0x68601281e70341 0x13ec25586ed0a5e 0x1b024fcc6eb08fa)) (q (w 0x12ac374850b0416 0x14bc29481a109ae 0x1bba0d0c6df065a 0x1a044fec5650392) (w 0x1bb427e87a70dd2 0x16cc17286e30342 0x1bb20d0c6df065a 0x68437584fb1386)))) (q (q (q (w 0xf8c32386e10f2e 0x1b7c4f686e507ea 0xb1c15d82c11362 0x27e20d0c3c90506) (w 0x1bac28186e90aca 0x1bac28286df0666 0x26c425d897c9363 0x13ec37685030dd2)) (q (w 0x141c36083330146 0x26c637585050dbe 0x25f24e1c20b03d5 0x28bc3f149ed8012) (w 0x15d425b85891216 0x12de4d887bf09e2 0x2a0a2c4c4f11361 0x15d420487f51476))) (q (q (w 0x26c40d084b70b12 0x162628486de896f 0x81c29781b303d5 0x157440884db12fa) (w 0x68419683330146 0x142436f89b1096e 0x1594374850b0d82 0x12d436f44b7896e)) (q (w 0x10a4333497d89fe 0x283e53886e313f3 0x191c1be89cf0dc9 0x1bc4370837b140a) (w 0x1a04314855f0ad6 0x1b8c1998901012e 0xf244be828714e2 0x1bbc28086c10b66)))))) (q (q (q (q (q (w 0x1ba427f86df0aca 0x26c425b86ed09fa 0x23c0f844b78342 0x15942af8408811f) (w 0x1bb428486e90eea 0x12da480c4b709fe 0xea427f86ed14ea 0x24060d08901050e)) (q (w 0xd3c14383a914e9 0x240436f81a1096e 0xf24507845892fb 0x12dc19b85b30b4e) (w 0x25f437687a70f2e 0x279a4d8c9010dbe 0x205c370815506f6 0x1b8c37789b10dca))) (q (q (w 0xa1453882cf0aca 0x1e9c3748797066a 0x16b44be86ed09fa 0x25f648086df0b66) (w 0x1b8432389fd0dd1 0x1bb41ee83ef09fa 0x16cc1e483590286 0x1a0448086df096e)) (q (w 0x4dc23049b192fa 0xcdc2d985a70792 0x25f434089b10dca 0x14043604137896e) (w 0xd3c40f86ed0146 0x1e5c143805b01b6 0x29c41728793083e 0x1b7c25b87750342)))) (q (q (q (w 0x4dc37147979202 0xf244cd41378f2e 0x1b9419b85b30b4e 0x1bb41ae862906b2) (w 0x141436f84b709f6 0xbca3cbc1370dd6 0x1a043ea88b30b96 0x141c36084030f2e)) (q (w 0x1b7c27d86ed069e 0x12dc09b86eb0a0a 0x4ec07c81588f2f 0x24043d2881e9203) (w 0x1e942af84008f4b 0x1f5445982e70ad6 0x140c37485070d82 0x12dc27d86ed06b2))) (q (q (w 0x1b7c3cb86e30342 0x100609b86eb0a0a 0x18a4200899b0d01 0x1b941e485b306ba) (w 0x1b7c19b85a706b2 0x1bac27d86ed0a0a 0xcd209bc4b7026e 0xe844354401813a)) (q (w 0x1dd40d0834f050e 0x138a25bc09d0662 0x29c43c9839308ee 0x1ba4375829f0396) (w 0x12dc37684fd09f6 0x2c09b83310eea 0x29bc37744b7813a 0x16cc1e4847709c7))))) (q (q (q (q (w 0x4dc14f86e10512 0x1ba437581cb09ce 0x1b8c37684fd09f6 0x12a40f844b7896e) (w 0x27409b88f90a4a 0x14960d0834f050e 0x1e5e48181a303e5 0x149415583e10f35)) (q (w 0xd741a786e50c52 0xcc419b84b706b2 0x6842d985a70792 0x12de04e8005026e) (w 0x4dc292c4a903e5 0x1bac28186e900ca 0x12de04e84b705d2 0xa1c5388a6f0dc5))) (q (q (w 0x139423b84f30dde 0xa240d085b314fe 0xa7c37086eb05d2 0x140437681370dd2) (w 0x12dc36085070a16 0x1bac1748a7d0792 0x11de25b86c10a0e 0x16cc1e4856509c5)) (q (w 0x1ba409b84e38512 0xd3c1438a710dc6 0x1bb414f86e108ee 0x142c28086eb0dd2) (w 0x68425b86c10a0e 0xf245374477826e 0x1b842d981370512 0x13cc4938810896f)))) (q (q (q (w 0x13f43768a1b069e 0x128c26f479b8dd2 0x1e6c16e84f50f4b 0x1b8a3cdc1370342) (w 0x1e6c1438a71096e 0x4dc1df86ef0342 0x13f42ba86ec896f 0x1e6c25b85650dd2)) (q (w 0x1e6e1728a6a896f 0x2374250852303d9 0x141c36088f903a2 0x140c37484fb0dda) (w 0xcac23b84b70dd6 0xb6c1438137064e 0x36c20c41ed8342 0x207c0f68327883e))) (q (q (w 0x1bac28186e90546 0x208c23b8137096e 0x138c37041ed8342 0x1bac28186e9053e) (w 0x7b43718137096e 0x14242af86e883db 0x28da195c1ed0dbe 0x1424374832b0aca)) (q (w 0x1e9405981ed0dbe 0x141437581370342 0x7b436f85090dd2 0x13fc37586ed09e2) (w 0x2ce0f686df0a0a 0x15c209bc0a50665 0xbca0d0c4790a92 0xc1c17741ed8606))))))) (q (q (q (q (q (w 0x11aa177c4e709c2 0x95413a432b86b6 0x16e225bc20f08ef 0x138e2df850104d2) (w 0xcc419983051085 0x3140db80208a47 0x23ec37840218182 0x7c23d2c3db07a6)) (q (w 0xf140894843812e 0x6cc0d143c58056 0x240e0cb81ea9203 0x1b043ea80931319) (w 0x26362b286ee92fb 0x266e376833f0c51 0x27b24d8c2d30819 0xa6414349cf84aa))) (q (q (w 0x150c1d2855a93cf 0x150e0b58660874b 0x10722adc1c709a1 0x6140ef49fd9046) (w 0x286e1aa832c941f 0x8da50ec1c709a9 0xc0c1b74a218b6e 0x28a608587e49447)) (q (w 0x29a20bdc0d502f5 0xae4210841f0746 0x7b60f68332945f 0x8ea425c1071095) (w 0x5dc0f94a35830a 0x26c2f74a3b82f2 0x291e0e3874c8bdf 0x1352524c2890929)))) (q (q (q (w 0x4f447244d5859e 0x291e52386fa91cb 0x18ba52fc1cd09cd 0x28bc1984a698696) (w 0x4f40aa4a2f866a 0x29b617284e694d7 0x1392539c1fd0c55 0x2a341494a7589d2)) (q (w 0x12b4249429384ee 0x29e60fa81da94ef 0x97a24ac18d0929 0x4143e94a7b838e) (w 0x2c0894a7d8212 0xe8c1c94a81800a 0x2a2e0c6874a9507 0x1e72546c0fd0fc9))) (q (q (w 0xe244fe429b8536 0x3f43f0479d850e 0x27d42914a8f81f2 0x2a461ad832b08da) (w 0x1fc40174a93812a 0x3c4604a9591c6 0x2840aa4a978012 0x1fb254cc7e1028a)) (q (w 0x2a6e01787ef8fde 0x1d1c2b286ad126d 0x1d2412582370442 0x2a5c10889431536) (w 0x16dc49687ed0792 0x3cc471893f005e 0x205413a8a95127e 0x283c121492d8892))))) (q (q (q (q (w 0x2004117810501b2 0x16cc2db806d0142 0x200647187fb0fba 0x1f7408481051181) (w 0x283e0fa82749183 0x24b446081571002 0x2a5a400c4490fba 0x1fd2496c801049e)) (q (w 0xbc30ac7750c2a 0x50c27c88f8952f 0x236c54b846b06b2 0xbc3f887ed1536) (w 0x3cc5104a9791c6 0x24dc2b28747123a 0x1d242ba89430d5a 0x2a6c49f88db0792))) (q (q (w 0x205454b87f10fda 0x1124471802f125a 0x1712400c801048a 0x38c28e85c109da) (w 0x4641a2803101ca 0x16cc2d480350236 0xcd41a982aa806b 0xcba072c02f0662)) (q (w 0x178c1f982df0556 0x1f7404d8005005e 0xaf415542df91c6 0xbc1e487ec865f) (w 0x1abc39f803511c6 0x26c3f9804f0e1a 0x1f7422488e31002 0x11b201ac1fd02ce)))) (q (w 0x17ba16fc02f05be 0x157c16f83530556 0x238c3ee8005005e 0x18c2b680e485bf) (w 0x1d2412586e302aa 0x14224803505be 0x238c3ee88010136 0x6b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1376391),(6,1376395),(7,1376403),(8,657604719695413264),(10,67959012582317134502898406325194252306),(11,95663820357678),(16,7674741834561635860620),(23,1835103),(25,36573252854964684002082833),(26,36225803600597303070756416674643255313),(27,4243174525351855054870),(29,995415927796523150),(34,954875282531164297),(36,1013431426891784399),(71,792729752825897095),(89,119309226336310),(92,594276507640440773854356512918),(102,972894080093855880),(142,55919313100224310939861132),(154,123615100291544634567647238),(155,936862535235526815),(160,14631026843),(161,123709286916303),(184,10994736881380184383498),(187,91819019944070),(188,94018043199622),(189,98416425255046),(190,124804368777350),(191,14905419600110310195234),(192,92918531571846),(193,194620672491619),(196,1099010266179010769),(200,10847144907794660253702),(206,1040432130981970062),(208,614092012594657280801826586802),(209,1035927981128999046),(212,21270102386402460536704071311141961794),(228,34760085711682396609568793),(230,11678343306),(231,15704899755),(232,15704875146),(238,123709756735695),(246,70730204160228680669446282),(274,11289920815357093109778),(275,12215279762),(276,16241836211),(277,16241811602),(278,1103511116020621519),(279,100615985512595),(294,1859799),(319,14499591248083033849922),(329,247614002861602096447494873094),(330,12027736546106405347334),(333,1085481323139809415),(358,2312442308819152052944432278290450),(363,2150183031385254387290908018622474),(364,12175328519691929477130),(369,990912328303329419),(375,8670987648019868237962),(379,990912328639078547),(403,120960977551507),(405,123709823770769),(407,1049465171377447046),(412,38689205319405182030258208),(424,116562259992721),(443,2028466291749516060052333485178886),(446,123709622419609),(448,52592442554297874265784337),(449,12470512453668838203410),(466,16645005523),(469,14563844242),(480,986406529787314318),(481,481939042574352426),(482,896316391606640786),(486,33249408066022474269712398),(495,1022377595532795942),(496,119311441690777),(500,136903761952921),(501,8043496567099238236206),(504,1058460275534053515),(508,8486479672687237652682),(509,1117015867454570701),(510,914289554805743658),(512,932356186829086859),(516,1117025764669882573),(547,436896997308620825),(555,1058459725644046478),(557,29319919523416564853637149),(561,3187019),(569,194621209395299),(570,130307833077937),(571,11812544665),(572,15705358563),(573,4243165518152532975642),(574,16242262243),(586,4058752127206894788655),(595,133056142303399),(600,73148314107924214735036621),(602,1058460275534569670),(603,11342651537),(607,4243174525901812195402),(614,132505379938511),(618,7489927593560938135594),(625,4501514514075646124079),(629,1085485721589465289),(631,269902968788159846498022473772),(647,117572168528153037779877934),(653,75264561508572668794405066),(656,113810125013137),(657,8154438278260954095758),(658,1040440927074992270),(673,711622069653323793),(680,1675403390463148084),(681,13282155690358707970088),(682,542278793643060787966607294496),(685,36876296268389996135145519),(698,132506923507916),(699,38690090848701209314525264),(707,3579091736498885025817),(708,927841586246377526),(737,8486466158039661658246),(738,14315123789751604543522),(739,15089733908562725388294),(740,15089887040847405711394),(741,111611101692043),(742,14499591230488700059682),(743,118478862892864009660907566),(744,122105640351707897185026094),(745,990912328437547147),(747,14905428604010761609222),(748,3350823),(749,3186987),(751,3186995),(752,80273610948675),(753,136904298930380),(754,9150675060877478756552),(755,14647165200672710262850),(756,14942313105852063088706),(757,15052993570294320398402),(758,3285347),(759,113812742332555),(761,1085491220020134095),(764,932332543839166510),(766,711649014735487006),(767,1035908187906162790),(770,132506923376839),(772,33249260347934903160397866),(773,1089951383434608754),(774,1080944184179867760),(775,80273610948636),(776,1116972981198831736),(778,70730462477704354999165132),(780,1053922586415644778),(781,508960089509019662),(782,414381198463688735),(786,396364600662482975),(801,684627416971264024),(817,1094498417932353582),(830,32342566127358913182040143),(831,113810125045905),(844,132506990731433),(845,113808983597127),(847,716154810164428846),(849,1058466323049865370),(850,391843957598208031),(852,113810125037703),(854,4464621029226829250616),(856,132505110683753),(857,123709756686490),(858,9150670554527931408584),(859,12013863058),(861,15101288656),(862,599233709292125307270466224332),(863,1085489020191482032),(871,8892312547557742600393),(873,132506252435663),(952,508960089509019718),(953,126457662546031),(954,14832836817),(955,113813011112078),(956,131956831797359),(957,33247747651866065744683025),(958,4058747620858488348719),(959,9150621011627119288416),(960,6420237140058287759494),(961,1040445326933213319),(962,1058459725644292241),(963,1008859099196284955),(964,10671538315),(965,1053955574717079606),(966,4722803380417380745247),(967,8855473062466563088465),(968,8855148803293056737310),(969,1058466873409683663),(970,119311240405195),(971,8486322025257252274310),(972,954876934080757899),(973,73148683047312037668110543),(974,1094495119666118810),(975,4243165518152532975645),(976,9039999100585275711690),(977,1080983764853334109),(978,819708464468508697),(979,6715330993793694294070),(980,4169401061505165893649),(981,15705260155),(982,131956831281259),(983,1094495120404332698),(984,1040449725315760270),(985,33249407921889691860066318),(986,7637848342013284106256),(987,109962371203209),(988,4464621033075656671270),(989,4722911480553876947000),(990,8707921645472109117579),(991,132506923630800),(992,123709823869082),(993,132506923581642),(994,123709018415257),(995,16174743727),(996,132506252411087),(997,118208171548814),(998,118208171557017),(999,716157013415608374),(1000,113811198828698),(1001,963850593868234838),(1002,6715330993791345016878),(1003,55011991514685236757053486),(1004,16174743721),(1005,132506252411081),(1006,119861130018911),(1007,86865646903326),(1008,981864992377716826),(1009,134156593750236),(1010,1008886590141939808),(1011,80273610948666),(1012,123709890977992),(1013,123709890896079),(1014,15101264079),(1015,16711950543),(1016,15101190297),(1017,10671472663),(1018,15101305032),(1019,12416393274),(1020,120410416455834),(1021,119861129502799),(1022,1013427574170894414),(1023,1013427574170968155),(1024,8043744262330300162095),(1025,15101288602),(1026,133605361361098),(1027,136355885498585),(1028,1058469622188753101),(1029,121510599164104),(1030,1094503917571096746),(1031,833200019615301654),(1032,9150670557827942711496),(1033,117661569892447),(1035,123709622509772),(1036,16711950544),(1037,1013430327245963474),(1038,9150675052630269108424),(1039,819735405792378934),(1040,824246153252077704),(1041,14832853192),(1042,9150593984536427307062),(1043,932341340804694166),(1044,1013409981984784438),(1045,932341891634380959),(1046,14362673238),(1047,14315123807345938333762),(1048,1376314),(1049,1080977170870689822),(1050,1058442130840871051),(1051,990912325216264334),(1052,96217939001483),(1053,87421510426771),(1054,788221204657979531),(1055,1053938531213467790),(1056,132506252378321),(1057,932341891634348177),(1058,8302003222551595630742),(1059,788217356300238987),(1060,5866749241203313983512),(1061,120410952949907),(1062,132506252452049),(1063,36876480672772091640733722),(1064,8302030243598126940214),(1065,136355549806721),(1066,1117015865105063990),(1067,15033761888),(1068,1013423729370587295),(1069,14832279698),(1070,963865988372881454),(1071,1013426478284120262),(1072,995414277253963912),(1073,1013410532143865992),(1074,11678236735),(1075,10603716655),(1076,14228349077),(1077,990912328639307915),(1078,1080992564033478686),(1079,1035941174596984862),(1080,1053955573106466846),(1081,1117010365936238687),(1082,123709756735696),(1083,14832328853),(1084,1035945575864721494),(1085,927821796849270862),(1086,1117025764334338260),(1087,990912326558498963),(1088,8929278060856559296542),(1089,4501528034769327579191),(1090,15101198536),(1091,1117019166458519654),(1092,4058499894839288782862),(1093,9150670557827942449320),(1094,131957099716711),(1095,126454441230363),(1096,132505715417264),(1097,131957100232815),(1098,96218408689806),(1099,1053965469784858720),(1100,3210012722792375828505),(1101,1040445877024571527),(1102,91819892392071),(1103,4722911482202070384665),(1104,4501523502031098535962),(1105,38690090848701209583083568),(1106,8634062630277010899082),(1107,36573806500493921026777110),(1108,1080965077316993168),(1109,8486484158686758821927),(1110,950326599302791218),(1111,1058442130840731787),(1112,8301967189356127182993),(1113,932356186829086879),(1114,968387732895285383),(1115,1085491219147604166),(1116,990912328840200339),(1117,131949046661206),(1118,7651246166),(1119,117655395418198),(1120,8043744287073070301279),(1121,16616688732438838669006218255830958086),(1122,1117012568180719711),(1123,2028404384168011861222355525255174),(1124,4722911481652381917240),(1125,8043708237934213775455),(1126,32342234076958386618097693),(1127,981897980679020598),(1128,981897978665754648),(1129,8053997654),(1130,7651115062),(1131,8080637788415165923467),(1132,15101264077),(1133,1117016417008984216),(1134,132506722107567),(1135,936862532081139847),(1136,52230762086426),(1137,119861130412127),(1138,8265127720761850642528),(1139,38690090848701209247350832),(1140,87421577486478),(1141,10671513742),(1142,1053938531213361290),(1143,7896134285344537362527),(1144,8486322025257252348046),(1145,36876480744837932821069866),(1146,1116988373153439787),(1147,15101296841),(1148,15839469781),(1149,16710811702),(1150,3800308533151081553942),(1151,4722911482202070376473),(1152,1049465169229701254),(1153,1040428282691272873),(1154,33249260347934903093248014),(1155,1053959974374162527),(1156,963883581632667694),(1157,16242229475),(1158,113810125013127),(1159,129207784136843),(1160,1058466322848465038),(1161,72846488503903778604712080),(1162,129207784038539),(1163,136905507045596),(1164,4169401061505165950993),(1165,130306826387610),(1167,132506923581610),(1168,3800308533151081578543),(1169,4501523521823851372599),(1170,11476918411),(1171,2040035),(1172,896313094615187591),(1173,1859767),(1175,34156212967058508525740046),(1176,120410617757896),(1177,113810930278543),(1178,981902372282785819),(1180,981902378188660782),(1181,4464391319254533922841),(1182,116009148301459),(1184,7933045819780329840787),(1185,1080983771698561119),(1186,7896156823134823178374),(1187,4243030392569445408790),(1188,36574249073735101912915990),(1189,797233351916126238),(1190,265742617940377622),(1191,129207314784410),(1192,8486466158589753508040),(1193,1058466322915647686),(1194,986406529786822795),(1195,4538335941879778246681),(1196,553991138517336086),(1197,4722803379867624931353),(1198,98416895156362),(1199,123709823754385),(1200,2028466290842674116885172300431366),(1201,549471592951046173),(1202,8634067138824709456076),(1203,132506990739625),(1204,9187559541275551695048),(1205,1121528813870252208),(1206,680077632351952946),(1207,38689205319405182029922321),(1208,4464621029226963206169),(1209,4722875449008146145360),(1210,64987548258139110620332170),(1211,684626310412361752),(1212,114363102093451),(1213,4722915973706533027887),(1214,55011991501149145550733358),(1215,129207784546506),(1216,129207784562893),(1217,4169459615997977436239),(1218,3579091736498079719449),(1219,3468384250458057990169),(1220,8634058125577939419334),(1221,38689205319406831901343773),(1222,127005807755318),(1223,12349415569),(1224,3800452665933491200022),(1225,97318457188398),(1226,16174743697),(1227,4464621033075656900678),(1228,517946396431925270),(1229,8855256889683039871030),(1230,69521315265630145689002184),(1231,15101264085),(1232,1908905),(1233,11677458487),(1234,1441849),(1235,544965794837291033),(1236,252231819058208790),(1237,38689795628729639025369120),(1238,15101264072),(1239,114363102478471),(1240,36876185524866912287842330),(1241,15637807273),(1242,16174940329),(1243,1085491219147604103),(1244,134156258123976),(1245,36875705900513246224801823),(1246,34760417766588171598618703),(1247,130307229155533),(1248,436897548205604886),(1249,132502896591014),(1250,132506923507913),(1251,4501415415640041537567),(1252,38689205319407381657133081),(1253,4722803380417381130272),(1254,4501442453732627988506),(1255,101717040635958),(1256,4058644027621698166801),(1257,544999334170386520),(1258,1427412408149126383267362489395791708274884674),(1259,34156213111191290935238673),(1260,9003092100538791796940),(1261,11678318638),(1262,2312442310028077872559061452996626),(1263,4169428084752130891850),(1264,3468402267055859392541),(1265,134156258074837),(1266,8707921672962785788108),(1267,1040448076048335047),(1268,119857170432135),(1269,133606502310101),(1270,12215189558),(1271,990912328639324365),(1272,4243174525901812195354),(1273,98416962257043),(1274,15101239504),(1275,1099010266179010764),(1276,819708464737247286),(1277,74962293209726507833524424),(1278,120410617741466),(1279,36875705900513246224801821),(1280,8744333213820420685904),(1281,1226685282260015467361762109561884892551757890),(1282,4464535452036943306777),(1283,1121526064285843656),(1284,91819019985034),(1285,4722884457306241327166),(1286,4722915984152900263998),(1287,1507377),(1288,132506990542993),(1289,1058466873409224843),(1290,87421241925767),(1291,37178786009211140923908118),(1292,1058466322848006215),(1293,1085481323207401670),(1294,36876296263881447094837295),(1295,4722884457306241089595),(1297,8265082710607321956496),(1298,120960976576587),(1299,132506990485703),(1300,67707778714526292569571424),(1301,9150675055379585073352),(1302,16711549081),(1303,986402131404865678),(1304,1022384193340588082),(1305,8892389116998885998797),(1306,752135226322731030),(1307,1117025764334338265),(1308,132506990485680),(1309,788210208669253766),(1310,1094504467595583690),(1311,4058707085713667104838),(1312,1067481768373346442),(1313,1117025764334338259),(1314,8744698013636776280168),(1315,1053965464549842987),(1316,896276805966422054),(1317,1085496717980950733),(1318,4464621029226963197977),(1319,38689795628729638756933664),(1320,8929215044004330766538),(1321,8929282601297611768013),(1322,132503030841390),(1323,132506252443860),(1324,132506252443863),(1325,129207784661197),(1326,132506923573449),(1327,1058470170803421322),(1328,1013427025824710702),(1329,1085496718383653076),(1330,132506721845329),(1331,130306826453197),(1332,7895855044022946676817),(1333,120407194714251),(1334,1058470171944542378),(1335,4243174525351855054918),(1336,1058466323519676623),(1337,648580472641036335),(1338,129206173646957),(1339,1049399193229869094),(1340,6530642832140206948390),(1341,4501487473234079531055),(1342,7896030709700805869654),(1343,1058470171206344843),(1344,963870386017198219),(1345,1089992620221554834),(1346,581900130225998084411711357008),(1347,1040445877025063113),(1348,64383048328715367900954771),(1349,8486511133003174240295),(1350,67705712652168439335567456),(1351,8043496572600890507354),(1352,123708950847630),(1353,123708950962321),(1354,119861129977951),(1356,8043712748681203630170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2260909,get4 s2260909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2260909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc41d382bb0f31 0xd64199846d08d6 0xf5401940e5805e 0x22a422482530e92) (w 0xd40d281571502 0x250c0eb80b102ce 0x26c3f9811701ca 0xd63ee88e31002)) (q (w 0x18c41ad80211161 0x5540318059006a 0x26c224802f022e 0x8647187dd1002) (w 0x194201ac2bb0555 0x19bc2248021152a 0x149415540218892 0x2a3c07e85ef00c2))) (q (q (w 0x1fec1f5815502ae 0x11243ee80211272 0x396471802f06a6 0x184540819d0555) (w 0x5540ab80050bde 0x55406980e51532 0x841f5893902ae 0xd4c22487fb0fba)) (q (w 0x1f82072c8e3005e 0x39419989790056 0xfac0ab815501a6 0x843ee87fb0892) (w 0x1a4463402191c6 0x38c0a3406780ce 0xc1c27340698262 0xcfc4e840e389c2)))) (q (q (q (w 0x1dc042862281cb 0x1a1c039862c8263 0xa3c19141318262 0xb7e19f851e833b) (w 0x293a1a2ca8b0dc9 0x3dc1da43eb8b7e 0x1a1c096866a89db 0x13fc4c145a98dea)) (q (w 0x34004860a8b83 0x1c3610180088d5f 0x1f9a3ccc2030d5d 0x1f9a3f9c00d0012) (w 0x27c0ab47fb84ce 0x207a40ac0fd1003 0x99c37147fb8ff6 0x1f7c34048b18df2))) (q (q (w 0x231e09d883a8fbf 0x24762db85b10819 0x7aa3fbc2670fed 0x34004817902ee) (w 0x16c504492d801e 0x273249bc1ef03d6 0x9ac36d493986f6 0x9444e7493f84de)) (q (w 0x1f7a3fbc7f71287 0xe8c1ca47df927e 0x342fe44138826 0xf1a4c1c00f0012) (w 0xdec29c49cd871e 0x273e0d781ea8a73 0x6bc0f449d1836a 0xd2c39341e9836a))))) (q (q (q (q (w 0x16d41914a09867a 0xa3c545c5b71443 0x19940b48644951f 0x2a56420852e8ccb) (w 0x1bd23d4c7a90e05 0x20f40ac496f92de 0x2643fd41598132 0x99c4f64a97813e)) (q (w 0x10a433447f38fe6 0x15ac0d14a998df6 0x1fec03081e903e6 0x55c0aa81070216) (w 0x99c2b782690d82 0x137c27a884483d3 0xc8419182cf0512 0x25c437285b70b6a))) (q (q (w 0x99c2b586e9049a 0x2a6e278852a908b 0x2a6c376833f1089 0x6f44e7826703a2) (w 0x54c06d825b0406 0x2643ea81070c52 0x1b404f87d70126 0x1fdc323824503d2)) (q (w 0x9a436085610de2 0x68a0f4c2670ade 0x7bc0f5809f035e 0x16ac052896e908b) (w 0x25be1ed89a30b6e 0x222c00284f103a1 0x25bc0f881af0346 0x1bfc4b88703108a)))) (q (q (q (w 0x1b6c4d182450ad6 0x19242b087070ade 0x1ea24b7c7f703d2 0x268c2db896f0416) (w 0x1c1c1ed856f0db6 0x1fdc0f486490ac2 0x296421e8a948f53 0x12bc381896f8416)) (q (w 0x273e256856b0dfe 0x1c1c12285ab0b06 0x7a436d89a30ac2 0x273c3834a958ade) (w 0x2a7641f8154939f 0x1fec54fc06111e1 0x55c0aa81070216 0x96e0de825a8ff7))) (q (q (w 0x7a43d48a950df5 0x21144f281d0952b 0x146404c81f509d2 0x1c0c48587fb0a3e) (w 0x25bc3f684370ad6 0x11b419b89cf0ace 0x2a541e4846911b2 0x16ac3d486fb04b6)) (q (w 0x268c3fb85610b6a 0x1ea62b781e90db6 0x1ea4422c1670cd1 0x1ea60f487f70c92) (w 0x42c3f3806103dd 0x24c0ab8155020e 0x268c3d4862b0412 0x7a62b781e90db6)))))) (q (q (q (q (q (w 0x1aa3d4c2570011 0xc3605f80c7061a 0x25be2da85ab0a3d 0x47a4d1c0770c51) (w 0x3f401e81270756 0xb541688376807b 0xb560db811e85a3 0x15c20d0c5650341)) (q (w 0xffa1bbc47d0956 0xeae2d188f90b0a 0x1616005893d1149 0xeae23488f70755) (w 0x7c2452c25704e9 0x654047493d833e 0xd841b38286939f 0x8c01481f0952b))) (q (q (w 0x2a8e280851e9543 0x7421b7c28506dd 0x2744552c1f100ba 0x4fa553c1b5035e) (w 0x16644ff4aa980c6 0x2aae420846693ff 0x14fa556c37b13fd 0x8444524aaf86f6)) (q (w 0x1a2a559c9831563 0xda41434ab585a6 0x6f416384c6956f 0x14042dc458b8b16) (w 0x185e30b85509573 0x48a55dc2e50661 0xf543244abd8fee 0xf543644abf8e0e)))) (q (q (q (w 0x19142b1856f0db2 0x6743954ac18d82 0x1b405283370ec6 0x1a5c0ab846d0ada) (w 0xf4c1ea87530de2 0xcdc1914ac38792 0x194c326846d051e 0xf4403680a50cae)) (q (w 0x191c32f81570ada 0x9ac1e48ac30c82 0x2b0e13482671582 0x2b16323856f0c9d) (w 0x1cd4563c5a113c9 0x4ec396891d05a6 0x29409587d30e36 0x55c0a9809f0132))) (q (q (w 0x2a7248ec4230ade 0x29f454ec8350132 0x2364234891d0482 0x1cec48583db0e5e) (w 0xf242b7856d0d12 0x2b26101800e923b 0x7a43fd8275152e 0x247437087df0ad6)) (q (w 0x247646a8533158a 0x2b1637883d50c8d 0x4241208a9d0c21 0xf5434b8ac3020a) (w 0x247456285b70b6a 0x99c13582691582 0x90454e86429597 0x190456181050212))))) (q (q (q (q (w 0x16d448e8ac51596 0x99c560826b0b6e 0x1c340f8491d84d2 0x2a040698a3b0052) (w 0x158c2b0815702aa 0x1b40ce87d4953b 0x1b942368337153a 0x1ba432387df0f4a)) (q (w 0x24742af856311f6 0x16dc2da83c91582 0xdc20cec26704d2 0x131a48ec0a50126) (w 0xf5432944c78586 0xf4c3a94a9d87a2 0x193a560ca9d0cbe 0x9d2561c72f07b6))) (q (q (w 0x2b361018acb849e 0x2b3e141828506e1 0x2b4609d813d02ed 0x2b4e5608ac30e75) (w 0x196256ac42913fd 0x7aa56bc74d07a6 0x6dc4ed4ad980ba 0x1b0407f812704ea)) (q (w 0x3aa56dc7f70792 0x54c02580cf0506 0x27b407f8abd024e 0x9d41018209102a) (w 0x99c13483c915b6 0x12a093c19d0fee 0x80c4c14abd858a 0x6743fb827515b7)))) (q (q (q (w 0x49e093886504d6 0x7c20cec1cb0f79 0xdf43ed47bd95b2 0xdac0984ad98502) (w 0x159434a4add86b2 0x6e40d981f095bf 0x34007861895c3 0x27023d4c2570f52)) (q (w 0x8444f64ae3851e 0x262e0af898a95cb 0x2b9e376833b0dbd 0x11b2574c20f13d9) (w 0x2a5410b4aeb902e 0x141c2dc4aed9082 0x1ece28387b295df 0x2bc607c80fd103d))) (q (q (w 0x104a010c3b10041 0x43453e441381b6 0x2a7654e8ac294fb 0xba561c0ff15e1) (w 0x155c4f147ff8ffe 0x1ade00786b693c7 0xda276c45109d9 0x3f450a4af18892)) (q (w 0x2a5e54b87de95e7 0x23323f9c00f0fe5 0x112c33e48cd8896 0x26f622589bc8cfb) (w 0x26aa367c2c10d9d 0x13fc16f49ab8b7e 0x156e2cb855a85bf 0x261242fc28510bd))))))) (q (q (q (q (q (q (w 0x11244f849858886 0xb3613d82cc93e3 0x148a16bc27905ad 0x4ec2c24523874e) (w 0x2676140899c8b0b 0x275a506c5bf1419 0x114450249d788a6 0x2bd6224840e940b)) (q (w 0x261a0e4c44d0391 0x1fec3ef498788a2 0x2bde22783b28ff7 0x146a57cc5bd08c1) (w 0x16ec2bb451b87da 0x275627e89d48aef 0x2ba57dc44108b9 0x452056c0ad000a))) (q (q (w 0x161a057c111000e 0x112453741118886 0x161e22289aa822b 0xfaa2adc5070ab5) (w 0x1dd429143eb888a 0xf6003803c9357 0x275a506c4451419 0x15ac3fd49d789fe)) (q (w 0x112622484be8ff7 0x4fa25fc5bb13a9 0x265a4eac005000e 0x10dc193499789fa) (w 0x23244b088b114df 0x1b9c34e81270b56 0x2a5c06587df0faa 0xb3c13382690d82)))) (q (q (q (w 0x147453a837692c3 0x9d40fa81e503ce 0x15dc2568961048a 0xa44374855f0de2) (w 0x16ac1d8828f0516 0x1b043ea81270b6a 0xb3c144826704d2 0x15da1bbc5330fbe)) (q (w 0x1bc4374851d895e 0x16d437088fb0ad6 0x1ba253ac267024e 0xa3c1bb898d931a) (w 0x99c13487d514ea 0xa3c51043778fbe 0x16dc37785650dd2 0x1f54036826711aa))) (q (q (w 0x288613387df04d2 0x258437682450f8d 0x1bc4148828b06ee 0x2a2c14786e90abe) (w 0x1f5403686c11442 0xdde13387df04d2 0x24b43e3ca9b154d 0x82c13a87f704b6)) (q (w 0x15cc13382690d82 0x108c18085e892c3 0x7fc28b83ab02fe 0x19c25580b509b2) (w 0x2a9c0d7890302ce 0x1a7436e892d0cce 0x9cc32384ad0dce 0x1fdc2c088c90a9e))))) (q (q (q (q (w 0x18a406585ab048a 0x1bb42bb84b30126 0x15c41bb85b512c2 0xa242b985330762) (w 0x288454582910516 0x49c03686c1152e 0x99c3ef82690faa 0x5fc564827482ff)) (q (w 0x99c13486c1152e 0x99c4b086ed14ea 0x23ec54786e882ff 0x1b40bf86f10abe) (w 0x99c13487df0faa 0x7fe0b5866682ff 0x49c2db85ab08c2 0x9a436080930c52))) (q (q (w 0x1b92139c2670fbe 0x5fe133827302fe 0x1b04139c2030fe5 0x44a180c26704d2) (w 0x9d40f887f70052 0x9a436087fb0602 0x55c0aa80d304ce 0x5fe0bf83018fbe)) (q (w 0xdde21481331271 0x28ba1d5c00513d1 0x255446b44b385ca 0x11b44d5846a8a2f) (w 0x824105899a8a9f 0xb425089008ae7 0x14bc0de892c8943 0x18a419f86ed04ea)))) (q (q (q (w 0xc043ea80930ae6 0x1f7c360817f066e 0x1b620bfc26704d2 0x16ac12282530b06) (w 0x94e0bf812704d2 0x136c133c06503a1 0x15ce55281ea8603 0x14b23fdc24f1259)) (q (w 0x24e619b88c989e2 0x255613a824f13b5 0x8c12185690455 0xdd457b4961800e) (w 0x27a607689c09337 0x272a510c0650b85 0x18449b49cb8676 0x29d62b6817e926f))) (q (q (w 0x29f41db828f10f5 0x9d2545c0ed020a 0x26423fdc17f0ff6 0x25540bf4a8f8b6e) (w 0x7323fdc2690ff6 0x255627084df00ca 0x1fea038c071016d 0x90a05bc26914aa)) (q (w 0x8bc45480d9035a 0x17e404a8253020a 0x12bc43287fb1356 0x1b440bf85630db2) (w 0x9a405b86d514ea 0x94c4de86c684a7 0x49c19b846d08d6 0x1b2436585690dae)))))) (q (q (q (q (q (w 0x29d4368817f0ade 0x49c2da857704d2 0x5fc2b186d9095e 0x2dc36a8a750da2) (w 0x7d44b7425384d2 0x264c31345f98ff6 0x94c36685f90696 0x5fc2b186d9095e)) (q (w 0x1b5453a86d10ff6 0x189a129c269016e 0x16dc36689930702 0x2dc36a87fb024e) (w 0xf9452840b784d2 0x11a43ca8663103a 0x298421b846b11ee 0x9a42d58253016e))) (q (q (w 0x4140848a3a816f 0x94e052810582ae 0x55c47581090021 0x23ac084887a84d3) (w 0x1c7a1c0c25302ae 0x20f22fcc633067e 0x2640ab81550482 0xe02120c0b702fe)) (q (w 0x18c2134c269067e 0x8bc09d828f022a 0x4431786350c76 0x3c43d4381867e) (w 0x94c134809f0702 0x15bc2b4856d024e 0x80c104824102fe 0x2bd2120c7fb016e)))) (q (q (q (w 0x24c0ab426986f6 0x189e52483328703 0x90405b8adb0ff5 0x239c34b424184d6) (w 0x16ac2b685630d1e 0x7d40bf826b0b6a 0x1dda331c2410ff6 0x72c08246d185ca)) (q (w 0x12bc3b7410583ca 0x2a2c12146d98ec2 0x26404f80a503ce 0x1fec0bf81270b6e) (w 0x3c51d41e7816e 0x80c386800d10cb 0x25bc0f385fe92df 0x1c3400686b7001e))) (q (q (w 0x80c0bf856d0cc6 0x18420f3c7fb016e 0x16d42d585ff11ce 0x15b412087fb03ea) (w 0x2dc11f81590ac6 0x198c0bf81e7047a 0x79c05b823f1002 0x6d4007866302fe)) (q (w 0x18420acc7fb03ce 0x6d6004800d001e 0x79e00282e90b85 0x2da11ec3370cf9) (w 0x170a120c17f04a6 0x90400280630ade 0x5fc05b80a514ea 0x90605b80a502aa))))) (q (q (q (q (w 0x1832129c839016d 0x239e04f8663801e 0x82c101825302aa 0x94e0ac87fb016e) (w 0x239e105820311cd 0x1cdc3a289bd0ed5 0x18342b7813b0ad2 0x1c9c53a875f024e)) (q (w 0x56410582530482 0x94e0bf87fb016e 0x66c0f9810511d9 0x2dc0bf88e704a6) (w 0x55a082c1590ff6 0x41605b81050132 0x3b408689910e6d 0x1d7c1208727020a))) (q (q (w 0x49c2db8a750416 0x56405b87fb02fe 0x1fec05b81591296 0xefc19640b784d6) (w 0x43616984d2820b 0x137a093c0b70d05 0x13c40acc52d0652 0x34007817c82ff)) (q (w 0x3c0bb42418012 0x28c494833484a7 0xefe56286e084d7 0x90a3c1c0a30f05) (w 0x7f416f47fb8332 0x24a60fe862291cf 0x17602e80650661 0x21824a5c28f0d0d)))) (q (q (q (w 0x264613a8469036e 0x192244cc24b1131 0x10dc0174993816e 0x140427f88489357) (w 0x3400786429093 0x2430c49bd8012 0x5e2524c00f001a 0x21ea52ac00f0012)) (q (w 0x2986007800d0012 0x29d6391818d0dbd 0x1d72545c0b704c5 0x1b0a54bc50b0a0e) (w 0x19ba564c017016e 0x2dc3d94adb825a 0x270c53d89da95eb 0x5dc0bc891f1492))) (q (q (w 0x8842c980b70482 0x1cc44441779062 0x1abc00681769387 0x242b189ed0aba) (w 0x141c2694177801e 0x1be253dc597038e 0xbc33486fb08b6 0x2dc13686da88b7)) (q (w 0x22862c988a095ef 0x111a57ec363050d 0x4e456d4447851e 0x5de558817695b7) (w 0x276c558c20b1259 0x164c2c7870093b7 0x3dc077864e95ff 0x2c0e2de85b89603)))))))) (q (q (q (q (q (q (q (w 0x183c3f284290fc1 0x2c16006800f0012 0x2c1e307816b0021 0x2c260b581690c3d) (w 0x94585c1d103dd 0x4e43304b0d800a 0x11343434b0f8266 0x3c4370444d8896)) (q (w 0x18ca078cb010c8e 0x42588c16102c6 0x242ff4b13801a 0x1aba58ac00d001e) (w 0xf540e446af801e 0x1bc40c68762962f 0x1bd419e845a9633 0x19a4315816b08aa))) (q (q (w 0x2c6e1ae852e88b7 0x15a437b80f70db5 0x2dc1304b1d8ace 0x2c860c68898963f) (w 0x2222591c0850e3d 0x16e2444c50d010a 0xdec4414b258a16 0xb1405d804a9107)) (q (w 0x1bac0c6875c8177 0x1c923d9c1df0f66 0x1472593c50d0a0e 0x2dc37a451d8a02) (w 0x2cae1d483fe9653 0x2cb614785090645 0x251a508c4f11421 0x2cbe05b86e101e2)))) (q (q (q (w 0x139a598c5991515 0xf6419c4b3385d6 0x92412385c88673 0x2cde19387d2966b) (w 0x1c6c31780971575 0x2ce619b833b0696 0x13ba59dc09302a9 0x72c0f742ff85fe)) (q (w 0x2cf6172832689df 0x26ba59fc0a311d9 0x2dc4e34b4185ca 0x2d0e17289b6938f) (w 0x13925a2c0b70b71 0x1f725a3c4f305ba 0x11b25a4c81305ca 0x19c05a4b4b86b6))) (q (q (w 0x2a8403087d280cf 0x19b205ac0d303de 0x2a944814b4d825a 0xd344ce4aa5832e) (w 0x2d3e1be81dc933b 0x1cca258c2850961 0x57c3364b518aca 0x2d560e08a8a96a7)) (q (w 0xbc39d8ad315f1 0xae41534b578e5e 0x1a6429784d90956 0x20b40d789d1037a) (w 0x141427f87350e6e 0x29404f871b10f2 0x1cbc19e8b5696b3 0x2d6e1a6837c96af))))) (q (q (q (q (w 0x2d5e38d8b570c5d 0x1cba5aec4bb1535 0x1ff61a5833f0ffa 0x22f25afc37d08d1) (w 0x13d45af4b61895e 0x14b25afc5970e6a 0x155c2ce8b639082 0x2d9e51c882296cb)) (q (w 0x2d12480c0251201 0x140c39a4b698b32 0x1ccc27e87371536 0xdf25b5c1970366) (w 0x50c2334b6d8616 0xbec07382cc96df 0x5240a3806913fe 0x39e2c98b4480d3))) (q (q (w 0x1f720a3c5030e65 0x11a20a4c02f086e 0x552166ca5707da 0x228205ac157016a) (w 0xfbc54a42fb816e 0x25121f6c46908d6 0x54c0aa841d0046 0x2d2450c12b126a)) (q (w 0x80c4164945814a 0x1f1e0de87c696e3 0x2dd64168b7384ea 0x1c6c4218a6908bd) (w 0x10a45a284ff16d6 0x1cbc2de802f0b32 0xb940518b3694d3 0x1cd438d87bd03e2)))) (q (q (q (w 0x2cde27d84ff16d6 0x1c6c25b89d70c5d 0x10643c98ad3059e 0x13a42d183a515f2) (w 0x22f459c84af0a32 0x2d142cb85930e6a 0x29a439685bd166e 0x1cbc5a9802f105a)) (q (w 0x19b45ba87370e76 0x2d5a1d2c6f716e2 0x2d412a8093014a 0x193c0b4882d04ea) (w 0xe94344882d08ee 0xe96397866d16e2 0x1ef45b287e303a1 0x29142d147bd83d6))) (q (q (w 0x15fc1e4854b08ce 0x16ec27e84af0b06 0x8e40c287bd0e6e 0x2cbc39c85650e66) (w 0x92c07886f7016e 0x2dc441684770c9e 0x1a24370873b074a 0x236c48e81f08f7b)) (q (w 0x20b423b81af0f8e 0x1ef413a88f708d6 0x27221d2cb71074a 0x19b423b864f15a6) (w 0x16f40178423105a 0x1ce23dec73b0e5e 0x2dc43de491d8b26 0x2cbc03447bd874a)))))) (q (q (q (q (q (w 0x1a240a4815b0c3a 0x1a632784230e62 0x2dc05a8b590b71 0x2d6396859904ea) (w 0x16ec05a894511c5 0x1a413a87c70e6e 0x20b423b864f0496 0x19b45b8873b0dc2)) (q (w 0x24d439687f5055a 0xe943de86f7086e 0x164c2ae873880d3 0x2dc4452882c816b) (w 0x130c2c6406980d2 0xfcc2cf882d04ae 0x2dc59243a58fea 0x2244187828687e7))) (q (q (w 0x2dc11a47bd8a5a 0x1b242858b50846b 0x2dc12f494580d2 0x2c6a4e4c22104bf) (w 0x11cc24949d7842a 0x62c0c388c2948b 0x193a0c3c1c3038a 0x8e43e9824b01fa)) (q (w 0x55407680d3027a 0x2dc5774a6982ae 0x9d4076880e9637 0x76c03681f502ae) (w 0x178c3ed480f83c2 0x71c05b880e964b 0x2cbe2f1846c901f 0x1cd427886991059)))) (q (q (q (w 0x1b2428085070e6e 0xfcc39985b900d2 0x1a436486f7016e 0x1cbc39d85bd005e) (w 0x28e44f18afc87e7 0x1cdc31784f10a5a 0x7de0fa81f903ee 0x1e4534ca690d11)) (q (w 0x84454d4afd80da 0x20b425684af0e6e 0x17b43098550966f 0x15fc2c1847307ae) (w 0x63439d85bd0926 0x1fc53445518436 0x1b457e81f71186 0x1cc438581e103b6))) (q (q (w 0x1cec12480b70d56 0x2cdc12e8551031a 0x166439687350e72 0x1cbc2d685970b26) (w 0x1cec37b80690d92 0x63411a45518dc2 0x1bdc03486c90dc2 0x291211ac3f30aa2)) (q (w 0x7dc2a8cb350c06 0x2dc355873103b6 0x7de0c687390e6a 0x8d40fb81c30aa1) (w 0x1aac398818d166e 0x1cec03486c90dc2 0x1cb42cb87350b5a 0x1bdc1f985930b32))))) (q (q (q (q (w 0x1bdc1f98593117a 0xbc27186f683ef 0x5dc39b80690d92 0x7dc05a872f03ee) (w 0xb243fa40b58dee 0x1b4236846b018e 0x8d61b5846a83ef 0x21021f9c0f10d11)) (q (w 0x138e27888c913d6 0x1c6c041807d1185 0x7ec31781f706b6 0x138c39b81f903fa) (w 0x1c2c0f081db03ea 0x1ce405b86ab0e62 0x6345a8407d8442 0x20b20fbc7390107))) (q (q (w 0x11b2271c4e30422 0x147c35683370792 0x1cd42718737166e 0x185a2a8c2210e72) (w 0x1ab42bf85c9073e 0x22f459b855103f6 0x70c5a284e30e6e 0x1cc439a81f700fa)) (q (w 0x88439c821b0d56 0x534131407d8dc2 0x7844078b450d12 0x22fa0a6c1c7016e) (w 0x1f40a6818d0442 0x27d43de407d8dc2 0x1c6c3178b4b0656 0x1a2456e808500e6)))) (q (q (q (w 0x7840ed880f03ea 0x1ef20a6c1c7016e 0x20c0a641db874e 0x16ec39b84e30e6a) (w 0x1b84110873900fa 0x29e413a407d8e76 0x18ba041c245016e 0x1ccc1078b3705be)) (q (w 0x9d42b2882d03ea 0x71c39a84e30e6e 0x91411087390106 0x193c3f8871b0466) (w 0x1f6441640838496 0x91404185bb0e6e 0x88439c894500fa 0x1a436486e10dee))) (q (q (w 0x1cca03ec73b016a 0x1b8405b85651242 0x1ff428e88bc8107 0x264439b862f0792) (w 0x9d44168211041e 0x92c32782450a66 0x1b2437b86e10106 0x1f439d80b500d2)) (q (w 0x1a245a682fa80d3 0x24d2041c6e10e72 0x28da0a6c8a1086e 0x10dc235846916da) (w 0x86e1ac852e83ef 0x2dc095896d02a5 0x20c37080b704c2 0x7dc49a8b1e8107))))))) (q (q (q (q (q (q (w 0x1a4041824b0c9e 0x1b8437b873b00fa 0x1f62ae8069816a 0x1a245a682fb0dc1) (w 0xfdc1d284688107 0x8cc0a682fa8467 0x1a403e87390106 0x1a605a86e10dee)) (q (w 0x160a03ec073125d 0x138c39b85a516c2 0x165c39a85930e72 0xf2405a86f700d2) (w 0x1e8440d408388d2 0x11ac4f589b90f2a 0x1cd45af846911ee 0x10dc2c987390b2e))) (q (q (w 0x20a0a6c5990e5a 0x10dc370873b0496 0x53432785990e5a 0x157437b80b500d2) (w 0x1bdc03485930e72 0x24540308a2e80d3 0xd8c55b408389ce 0x53610387c6816b)) (q (w 0x8ce25c83690a5d 0x98627884f506e1 0x1ce2131c4c1050d 0x178c23443639416) (w 0xe962358361073f 0x20641d283670fe9 0x1a4127882c8973 0x9d4107882c89c7)))) (q (q (q (w 0x22343ae44e389c6 0x1414394451d8f5a 0x3b457845518ece 0x9dc13d83b88b93) (w 0x184e051893c8bdb 0x185e1bd83c909d9 0x2702355c56510dd 0x25621e7c28b079e)) (q (w 0x28c0f946ad86ea 0x1e86286871e8d93 0x1c9a3d6c4fb0e89 0x12a3dec50509f6) (w 0xcec31c42cb8596 0x1c8a3e3ca090c5a 0x203e28687fd8a16 0x11741a583d10ed9))) (q (q (w 0x25ec3fe488d88be 0x3cc32047fd8b72 0x2952450c3b101e2 0x3dc57848bf801a) (w 0x24be54b85b89243 0x1d3a08ac2890229 0x24d644b850109e2 0x1c9a49ec7c708c1)) (q (w 0x29024a2c50d0a02 0x13924b6c06509b6 0x84c5ae4a0985d6 0x142c4a28a610e46) (w 0x1d12520c50d164e 0x17aa522c677025e 0x125252ac431085e 0x2b7c3474495851e))))) (q (q (q (q (w 0x29e60998b1e94d3 0x120624284810af9 0x2ade39680f70dc5 0x2c4a1b1c3630e59) (w 0x1b6a57ec009001e 0x164c3944b138272 0x23d647a8768966b 0x1a3a59bc5650e45)) (q (w 0xebc0904b39831a 0x3c3074b4b874e 0x1a525a6c00d0012 0x243314b51943e) (w 0x8845574663801a 0x2d4e0dc88be955f 0x29225abc15f0cd1 0x1d9a5acc8310b2e))) (q (q (w 0x2d7e57f87050b2e 0x1da25b0cb270b72 0x27025b2c76502ee 0x9025b5c28f07a2) (w 0x165c3b44b6d8422 0x165c3414b718e0e 0x5943104b758d22 0x24a43494b7782be)) (q (w 0x292458d88309253 0x1b6c2cb86ea96f3 0x1c0c0e3876496f7 0x2ddc2a1862296fb) (w 0x1bd404286828a87 0x29ce539870296ff 0x1a525c0caf71591 0x16643454b838b26)))) (q (q (q (w 0x5743384b858d06 0x2e261758180970f 0x2e2e2c885990e09 0x2e2c37c85930e8d) (w 0x19442cc8648971b 0x1b8c2cc86da971f 0x3400487e09723 0x57c31f4b93801e)) (q (w 0x5a43304b9582c6 0x1a625cacb950c82 0x12bc59b4b9789e2 0x1ca44ab842f0352) (w 0x16e41a383410b26 0x1c24335872b0f1a 0x219c52786f50e42 0x196c527864c92af))) (q (q (w 0x1c6c5278736966f 0x1dac2c9897a9733 0x2cdc4ab87270e06 0xa3c3af495790ce) (w 0x16562ca89b092f7 0x18824d8c3db0e0d 0x2c26584863f02da 0x2cde4de81691699)) (q (w 0x19024d8c9b10c91 0x187a5cdc16502da 0x187e5cd862302c6 0x19aa3ecc24f0fb1) (w 0x19da5cdc64d02d2 0x1c8a5cec65b02d2 0x1934395872712e2 0x2e7e1728a5e92e3)))))) (q (q (q (q (q (w 0x1de25d0c8670b71 0x165c3814ba38ada 0x13c44aa4ba58eca 0x15b45d4c90b174f) (w 0x2eac4a289569757 0x45c43381d716c2 0x15a42b183d302c6 0x24be5af892e92af)) (q (w 0x2d860eb856d1756 0x297c5d6c91503cd 0x24ac2dc8b5f05ca 0x75c5b08ba30ada) (w 0x15b454b4b618762 0x2e340eb85b91756 0x16e25d7c86716c2 0x2d845c68baf1746))) (q (q (w 0x219c0eb856912ae 0x1bfc2cb875c92af 0x1ca419e863a96c3 0x15bc2b1873a975f) (w 0x293c5304bb187b6 0x71c5454bb38cc6 0x340048252976b 0x2044141887c84a7)) (q (w 0x108c19b84d109d2 0x117423081c708e2 0x142c5af86f70e6a 0x23544958733174e) (w 0x8c42b785690ada 0x5dc4ab816303ae 0x1c72268c9571762 0x2e625dbc6f50b32)))) (q (q (q (w 0x255c0b18bb10ade 0x10bc1494b9989a2 0x124c248866d031e 0xd1c1a0855b0a2a) (w 0x1cd4230845d08e2 0x1ce439987370dee 0x63e0eb87790e62 0xd8a28aca990df1)) (q (w 0xcdc53f8a5f05ca 0x58c2b7818f08c2 0xc440eb87791216 0x287c3b7418f9762) (w 0x15b40c78b9886c7 0x13444ab88670ad2 0x1a0c2b48b50831f 0x15b434788670a16))) (q (q (w 0x19620c7c18f09a3 0x7f4551455b95de 0x156a4abc4af0696 0x15a432e8bab0b26) (w 0x63c43381d70c92 0x19742c98ab88ab7 0x196c32488670ad2 0x297a0c7c18f0ab6)) (q (w 0x15b4172856f03ce 0x287e1e88a4e8ab7 0x2d32527c33b1659 0x57c5bb8275041e) (w 0x2d945af8aee94ff 0x2a660eb85111756 0x1d843948085149d 0x2dfc5274aa38ed6))))) (q (q (q (q (w 0x164c38186ff0dea 0x247437b4a4f9546 0x158c1b187069547 0x15b44338a990ef2) (w 0x2e821b1c1d70ad2 0x287c3944a998ef2 0x287e2c9876b0e72 0x287e50f8a4f0ded)) (q (w 0x297a527c1d71531 0x287c2ad82e5122a 0x2eac2b78a4f171a 0x15b4485836303ae) (w 0x219c2b6892f0ad2 0x63c1288a7f0ad2 0x5e4273418f89a2 0xd8e5a2883082f3))) (q (q (w 0x134632d83d30e6d 0x19b2497cad70e69 0x7321e9c63f07a6 0x21c5354925924a) (w 0x172e04385ca943f 0x2e6a527c1091429 0x8ba53fcb9d141a 0xb14026422f8276)) (q (w 0x1caa026c0bf018a 0x2ea54cc63d00ee 0x8c445040bb8036 0x99605b82649143) (w 0x2b5255cc44f1659 0x24d43664ad58882 0x960128960926b 0xce24b0c2551321)))) (q (q (q (w 0x16ec4514339888a 0x228e2dd8956888b 0x220a28bc09b0a2d 0x165c58d48838b22) (w 0xbfe24182fe92af 0x262a0c3c173030d 0x142424a44838882 0x16462c88aae892b)) (q (w 0x230a3d9c0b70f65 0x110c446417382e6 0xde22080368887 0x6a2220c26d0475) (w 0x16dc5c041a98902 0x230e05b8946911b 0x111219cc5bd0671 0x112c2ca444589fa))) (q (q (w 0x251e2ab89d88b2b 0xdba3d9ca970f65 0x5a4321436f8506 0x10a4310498b8c1e) (w 0x11743d189190c62 0x2d341bb88308f47 0xdde5c9882d0d5e 0x1f1c3fc84f91485)) (q (w 0x1174211841d08c2 0xb9449e47f98f46 0x1e8c22e8423083e 0x60249ec1d71756) (w 0x4f409d822b0ff6 0x2e2427347fb8f46 0x24ac11582430332 0x1e8c10783768333))))))))) (q (q (q (q (q (q (q (q (w 0x5124c8c27516be 0x55c091805b019e 0xf2456980ff02a6 0x26460c784551322) (w 0x4ec3fd81090301 0x63c10787f9027a 0x2d7c1b1899104ea 0x2e23fcc1d71126)) (q (w 0x9d41e48ad301fe 0x90c067822a8173 0x2c2441080ff02a6 0x9d410781ad036e) (w 0x2e43fc836301ff 0x224c5af818f08aa 0x2d7c1b141ad83ae 0x1922115c1d71126))) (q (q (w 0x8aa121c62b02da 0x6620d6c1ad049e 0x297c09d8b890212 0x83c49e890f0f46) (w 0x6660c781d71256 0x2ecc1bb80950ab5 0x20c435782410b26 0x6b449281991152)) (q (w 0x11540c780b904ea 0x140407340b983ae 0x66633188310d5e 0x2e60c780b901fe) (w 0x15b411f85210f1d 0x12bc59b8bb308c2 0x198c0da8ad30b06 0x2e4122824f04a2)))) (q (q (q (w 0x2de205cc18f08aa 0x2de207fc2750422 0x2eac5af80ff049e 0x158c0eb80b901ff) (w 0x1cdc0fe8af48173 0x83c565418f8e6a 0x15bc2b480b8835b 0x8ae4a5868e8173)) (q (w 0x192211fc5930c55 0xd8e32e82518b26 0xdde32c85970c91 0x1e8e31585990c61) (w 0xffa3fcc0771571 0xdc43fdc46d13ea 0x2afc37b482191b6 0x24f628081de9153))) (q (q (w 0x55a4a5c05b0155 0x106a012c109004a 0x106e09e815500be 0x1a2c31881610ca1) (w 0x18860b086209323 0x19da4bbc9770c81 0x29424ecc69302b6 0x11b2521c46b0f2a)) (q (w 0x24ac4aa4aaf86fa 0x25dc0ad86209597 0x2b5e1f78a568c43 0x255c3a64aef88d2) (w 0x1d2c22284e91596 0x1d4c3a786fb0ada 0x9d40fa80b903ae 0x13e430a8a368173))))) (q (q (q (q (w 0x11ac19488ea8c2b 0x139c5d685a10302 0x15b43f686151596 0x185649280251256) (w 0x2c6e257833f0aed 0x185411785170fcd 0x1bfc55f8b1b0dea 0x1bdc383862b0e06)) (q (w 0x75c2b68779035a 0x19aa28bc02511b6 0x1c6e38e871b155a 0xedc578828f0e81) (w 0x195c11e8650955b 0xf241ea846d0cb2 0x55c4a58152847b 0x2a6419b8ab89297))) (q (q (w 0xf2411e846d0ec6 0x1dc0c7423d955a 0x252c076823d0c5e 0x108c2d08acb0e36) (w 0x75c30a882111ee 0x9446d856d035a 0x1f0409e8180847b 0x8f438dc437045e)) (q (w 0x8f605c80250a2e 0x7d430a82df0e51 0x1b640d6863b04ea 0x8f438d856d0ed6) (w 0x2e446d81d7004a 0x8f65c685b8804b 0x28dc4108a7108e9 0x11ac23488f71486)))) (q (q (q (w 0x94433823d086e 0x15b43bc81ad0172 0x28aa012c27503ae 0x25841fa83ef0fea) (w 0x960cc80b9004a 0x2e635780e71061 0x75c012824f1746 0x962b181d701fe)) (q (w 0x1c2a073c33f1571 0xf3437c40ff8bda 0x962b480248333 0x8f637b83d10df5) (w 0x1dcc3af85090e4d 0x1ccc1ea865685bf 0x1d9c281876088eb 0x51e0a387348a2f))) (q (q (w 0x17b63a585090e3d 0x198a38dc3270c15 0x2e1c346477389fa 0x79a515c5430c66) (w 0x2af40944a99813a 0x2ac45644aad88da 0x140c37f4ab18fb2 0x140c33a4abd8e02)) (q (w 0x276432d4acb8ce6 0x124c00c829293b3 0x2c6e0ad86708527 0xcc2222c1f50889) (w 0x1062596c4e503ca 0x56c33c4b51871a 0x66437a4b778cba 0x141439141998e02)))))) (q (q (q (q (q (w 0x2b242b7802496f3 0x1bfc2cc8740804b 0x19840b386229703 0x1bfa310c62112ee) (w 0x1d2a4bbc70309fa 0x15ca5c3c74f09fa 0x215a0c9c2030326 0x2e6641681b507a2)) (q (w 0x1aba5c1cb830d05 0x1bfa5d0c8310b26 0x2eae3b08ba38b26 0x2ec637d85930ea1) (w 0x2ece1ba84230f25 0x1dac5dcc5930e05 0x1cdc1e8874e9777 0x164c3834bbd8eda))) (q (q (w 0x8f25e0c76f177f 0x2ec45e083d1123a 0x2f0621b8792923b 0x9d25e1c23d0e0d) (w 0xcec2bb4bc58406 0x15a427e80b8978f 0x2b343318b15159a 0x165c3a640b9804a)) (q (w 0x4cc2ca4bc98df6 0x2f3656686629797 0x2e401281d71561 0x2e603b8af4804b) (w 0x1d8a012c56d0049 0x7ba5e7c76d09fa 0x2242774bd180ca 0x13be3b98b148113)))) (q (q (q (w 0xfc23b9c08b03cd 0x2cd437a43f18116 0x1f9c2cc87e0966b 0x106020800c8fc3) (w 0x1bd2599c1cb1665 0x16643a24bd38b26 0x1ad41434bd58e06 0xa0418388108d6b)) (q (w 0x1ad25ebc989065a 0x2d9a5ecc285069e 0x142437a4b678b42 0xafc0924bdb8dfe) (w 0x2de43ae42bf8576 0x81e103852e96f3 0x2de428185090e49 0x1a3c281869096f3))) (q (q (w 0x18c02d85c297bb 0x18642cb87e697bf 0xfc61ae83f097c3 0xba5f1c3890285) (w 0x114439a4be583ba 0x114c38e4be78d22 0x2082226c44d0d16 0x297c20a88f7174e)) (q (w 0x24ac5278563000a 0x55c00d8863013e 0x238200dc02f0212 0x238637a8453838e) (w 0x238422784530ded 0x27c484801b120e 0x54c084812b02ae 0x6e084890d0212))))) (q (q (q (q (w 0x244452f82a31215 0x63a229c00505ca 0x28ba0c7c68900e6 0x204c2d785b309aa) (w 0x1a542b6868f08e2 0x71c4ea801b0ad2 0x156c5f3885d0d06 0x6c40984511256)) (q (w 0xd6414d87fa89ab 0x18ba14dc813005e 0x1bdc54887fb831e 0x158c5a7829b09aa) (w 0x12c4495855b10ba 0x6c409802f0ad2 0x5244ea841e8537 0x1a0c0e383c3059e))) (q (q (w 0x114434a868f08e2 0x6c2b4885d0ada 0x63c1fe89b68787 0x1bdc3178471038e) (w 0x2f9c1e188d50e66 0x21742b68231005e 0xa6c00d88130122 0x6c4098005173e)) (q (w 0x29c40ee418f9256 0x28c4768abb0286 0x14017818f0336 0x6e2b7801b1026) (w 0x1f7447188c11219 0x1c8a00dc01b000a 0x26e20c7c7410896 0x6a0cdc28109ea)))) (q (q (q (w 0x29451d401b8ade 0x1f4c22885fc8537 0x1ccc228868e8787 0x220450e868287fb) (w 0x13562d785b308a2 0xcac26a87fb0ded 0x21745f3802f1026 0x52419382cf0292)) (q (w 0x15a400d83c30fba 0x64c00743fd87fa 0x64e1fe801b0786 0x64c1728149064d) (w 0x204c3ee801b0786 0x107c21983928293 0x2f7c0c9c02f0842 0x15a43ee800b05ce))) (q (q (w 0x526409801b0292 0x25941c284f910f9 0x5221c9c02f086e 0x1e6c27c41498ade) (w 0xbc2588437146e 0x13562b48be507fb 0x13522adc13b1171 0x294226ac5630ade)) (q (w 0x23ba183c285060e 0x64e1938193027a 0x13e4175822f11dd 0x13540c98a37060e) (w 0x15a40a4802f086e 0xbc21b84690036 0x1cec227872a8327 0x15bc2b1819289ab))))))) (q (q (q (q (q (q (w 0x6c5ef81548327 0x185227cc1490136 0x1ffc46d882d049e 0x29f40ab80a50e5a) (w 0x13e42b1802f0042 0x15bc0c981490ad2 0x5242b788e28293 0x1b4c01741498326)) (q (w 0xf8c35a41938292 0xd641f284f987ba 0x2f642ba8bd68b67 0x158c23686cf006a) (w 0x52401783590036 0x1af201ac56f0326 0x10242ba89650742 0x52421b85630ad2))) (q (q (w 0x64e01a88e3005e 0x21d2171c13d05c5 0xd4471802f0326 0x8bc20d88ee8327) (w 0x10cc409801b0742 0x10cc234802f11c6 0x52447181931082 0x6e2b78035005e)) (q (w 0xd61738979083d 0x526363844b0d95 0x64e4b282eb0831 0xf9440b830b146d) (w 0x1a0a20dc469045f 0x6a219c6f708a2 0x27bc4b2401b8ada 0x21f44df83928897)))) (q (q (q (w 0x9144614393805e 0x28dc1de8a668c2b 0x1af62b0802f102e 0xe141c9c8410725) (w 0xbc35e84670896 0x202235ec8130ac2 0x11a4363c817077a 0x1af4409802f0d97)) (q (w 0x1b4e16d88168d7b 0x1b4c20c83bb0659 0xbc23386bd005e 0x1a0422886e08777) (w 0x252432046f78036 0x10cc22888a10d2a 0x1bdc00d85b700d2 0x12c42f1887306fa))) (q (q (w 0x119c35e83bb005e 0xbc20d83bb805e 0xd641fe87ec8b6f 0x1af401785b70776) (w 0x114417d869487fb 0x1bdc00d80690866 0x25a45a4841f0256 0xd4c1a685b707fa)) (q (w 0xbc35e83bb06b2 0xff616e88168777 0x1fb2219c46b005d 0x16de1a68451902e) (w 0x113401784330fba 0x1af62b383bb8776 0xd419389af0785 0x22841f943c39026))))) (q (q (q (q (w 0xd344a3814287e7 0x1af4409843306b2 0xf0a37bc3bb005e 0x204c5a4879317c6) (w 0xeec01786f70d7a 0xf0c2b387dc8787 0xf0e4d583bb8776 0x1af601787f50775)) (q (w 0xbc35e83e308d9 0xbc3f583c30fba 0xeee1e1844d0776 0x10ca1e1c10b1429) (w 0xba219c02f0fea 0x104c0a9444d88da 0x1af61ea864c8827 0x41237bc10b078d))) (q (q (w 0x26ac235410587fa 0xa7437b43fd805e 0xa0c1dd83951196 0xa7601788e307c6) (w 0x10cc01783e30899 0xe56010801b00d2 0x302219c13d1425 0x113c394444d80d6)) (q (w 0xff41ca46f78e72 0xff60d78274872b 0x6c370844f0dbd 0x1934227864e8dc3) (w 0x1e6e41c83ba8e5b 0xf1a3e9c7f5005d 0xbc23283bb0826 0x2a7c3cd4413872a)))) (q (q (q (w 0x1e6e1dd801b0132 0x4040a488a711a1 0x3b4083829d0f36 0x63c3e982b90826) (w 0xeec46285670ad6 0xe5400d88cf11c6 0x11a20a4c8e30ac2 0x106a0c7c02f07ce)) (q (w 0x238c1ca802f0ace 0x11a401741498292 0xbc2db8394853b 0xea43f644138292) (w 0xd340a187f513ee 0xbc0a4835306b2 0x44c0ab479b872a 0x8bc1c947d391d6))) (q (q (w 0x10dc225838d070a 0x16dc3cd8395005e 0xe362b08395005e 0x24221c9c9ab0f35) (w 0x113c40a86f5176a 0x4ec09e806911de 0x1f041d083ff0256 0x241c22588f708d2)) (q (w 0xeec00d802f0b5e 0xe4c1c6879b072a 0x50c1d4829c871b 0xe341a6835913ee) (w 0xe361ca802f0726 0x146c1c9c30b122d 0x1f0423484170bc6 0x10dc1c683950896)))))) (q (q (q (q (q (w 0x25a220bc79b005e 0xe541a6835906a6 0x1e6c0178437071a 0x24540aa434d882e) (w 0x3ac090438d921e 0x48627889e481d7 0x105e017841b0729 0xe543f185571081)) (q (w 0x106e017834d086e 0x201426b82270a91 0xffc4f585570712 0x11a43e0813b0aba) (w 0xeec00d856711ee 0xbc1a68149086e 0xbc21b84168777 0x1bd220bc1490776))) (q (q (w 0x92c22780f31186 0x11a42f184d500d2 0x1b8439686f714a6 0x52421b801b082e) (w 0x105e1dd802f069a 0x1e540cd854512fd 0x11a456783711036 0x106c1dd83ed11ee)) (q (w 0xd340a48437072a 0x294c2f143bb805e 0x105c0c781f708d2 0xbc0a484370776) (w 0x104c0344149869a 0xa7200dc01b0042 0x6c21b814314e2 0xbc1ca834d0292)))) (q (q (q (w 0xbb2010c5b90037 0x13fc3b2402f860a 0x92c32c41498f7a 0x1c044668668831f) (w 0xa7634186f90dea 0x1a32176c01b1375 0xd3630f86531622 0x27821cac01b08bd)) (q (w 0x6c22e43bb8036 0x1d0c282871c8827 0x106e00d8b44882f 0x1d32184c3090d7d) (w 0x14aa225c71f0b2a 0x524392444f9366 0xd9c23641498f7a 0x135603b801088bb))) (q (q (w 0x14ae38e833b0e89 0x102a2d7c2551789 0x834119440b8036 0x16de00d8b688467) (w 0x1a4a2dcc4f11471 0xbb230fc6870676 0x16ec39342ed8b32 0x16ec3b246bf8e56)) (q (w 0x16ec3a246e18ed2 0x16f439546f78e92 0x16f40da472d8e3e 0x16ec349479b90ae) (w 0x16f43a647bd8d2e 0x6c56481c711ea 0x1d8c2dd875e8fbb 0x16ec19f863c8fd7))))) (q (q (q (q (w 0x1fee1f187f4867f 0x1ffe335815b0c99 0x201631a818d0c51 0x20c2047c19f011d) (w 0x6ec05f42138426 0x1ff600d87fc9027 0x1c7a42ec01b1605 0x394314487392e2)) (q (w 0x220655a869090eb 0x103400d831508bd 0x6c1d943158036 0x117e00d84608767) (w 0x1162206c01b0819 0x6c1db44598036 0xee600d83b8876f 0x103a1dac01b0769))) (q (q (w 0x6c190440f8036 0xc8e00d83228643 0xc9218fc01b063d 0x6c48c43258036) (w 0x5600d801488c3 0x28fa450c01b1415 0x6c50148a78036 0x5e00d80169173)) (q (w 0x2be2460c01b13fd 0x6c56448c58036 0x233600d89569197 0x662427c01b109d) (w 0x6c1e641998036 0x233e00d8ab0879b 0x9207fc01b01fd 0x6c2aa40258036)))) (q (q (q (w 0x1556095840e8037 0x1032468c12f0819 0xfcc34048e1859e 0x3cc1da40f181e2) (w 0x238e105801687e7 0xeda477c3750765 0x634220490781e6 0x24260998a8a8883)) (q (w 0x106448ac2cf0641 0x1a3c4b186729233 0x1b455c49478dfe 0x255e56d8a8a9293) (w 0x7ba4b4c2571259 0x2ae2480c1eb1202 0x108c1ca497180ea 0x26ae0ed846c92f3))) (q (q (w 0x14bc4d7c33708bd 0x26fe5d7845e9377 0x278604680870c15 0x12524f7c5010041) (w 0x3e430549ff895a 0x4744ca4a0381fa 0x140436b411d842a 0x28b43b781ef10ba)) (q (w 0x1b5c2df89ee9417 0x4743b58a0b0412 0x1645c58705016e 0x287c0aa874700c2) (w 0x197431d8a03010e 0x27be33c816902d6 0x9d4505c2550d5d 0x28560af86789427)))))))) (q (q (q (q (q (q (q (w 0x27be4f78a1d8d2a 0x28764f781531439 0x282c4ca8a0d0ed5 0x4ec3828b8d016e) (w 0x18ec04a89e10e52 0x1a540ab867902d6 0x27be4f78a1d142a 0x27bc32e81690cf1)) (q (w 0x28762dd802093df 0x8251cc1db08d5 0x8440ed4a3f8a1a 0x299e51f8728949f) (w 0x8453ec0b70e09 0x204a558c4ff153f 0x156c13a806b13c2 0x2e845c6820f143e))) (q (q (w 0x1d4454a8361087a 0x19e40b3863b13de 0xd865bb86950cba 0x11ac2adc4371719) (w 0x27bc3a88ab106c2 0x12e43b743618e52 0x204e4f787510b76 0x1d444098a9306c1)) (q (w 0x18ec5bb869513de 0xd8632e867902ce 0x1aba409c5a10a61 0xdac11a846d149e) (w 0x59c31d83610ed6 0x27bc3a8865d0cf2 0x1d4456c888486c3 0x2ab2442c36113de)))) (q (q (q (w 0x1b5a4f0c12301fa 0xfbc4cf4a4f94ce 0x27bc3a888851082 0x28743b7488586c2) (w 0x287627f8020933f 0x1e645274a678e52 0x16ec3f881f7171a 0x9d4442876b0ede)) (q (w 0x3e44f787511416 0x27823ccc36114fa 0x2584430885b017a 0x1e641fb846908da) (w 0xd84505827501f2 0x21823ccc9ef0ea2 0x11a423689610176 0x6dc434811e8177))) (q (q (w 0x54c05d83ef0d5e 0x282c13a879902ae 0x2ee1b089ef0ea2 0x83c31d815d0cf1) (w 0x1abc13a80bb0d2a 0x24da05dc3611416 0x25fc14343618016 0x1e664118419070a)) (q (w 0xf44434c55f0edd 0x1ce2442c56b0e72 0x254a49bc3d10ad6 0x1f2160c2c10576) (w 0x1f60a588670a02 0x16f43b581770edd 0x25fe3c688678b7e 0xcd24f0c06d0649))))) (q (q (q (q (w 0xcdc46241ed83da 0x28cc25d86b493df 0x28ce140828506be 0x9a2131c26314c5) (w 0x2acc34b4a4f85a6 0x2ab6299851a9527 0x2196006800910c9 0x744002809d1441)) (q (w 0xb3c13441cf839e 0x2ac61bd83f29443 0x29e2559c8f914ad 0x24ac0d04ab58442) (w 0x10fc20441a18a92 0x2be654a846a9593 0xa2c1da82d10641 0x11744d6428b8522))) (q (q (w 0xb4c03b83208523 0x1126169844885a3 0x14ba4d6c7db1359 0x289419244bd897a) (w 0xc82192c0f70772 0x2c0e2338a25866e 0x2c0a207c139081d 0x165616985950846)) (q (w 0x279626f830313c9 0x19b2581c9450041 0x138c317872f02d6 0x193c0b3866c8e5f) (w 0x1cbc271862f10c6 0x193e1278275036e 0x193c344815d0cd9 0x1a441684e30c5e)))) (q (q (q (w 0x18be25d852e89c7 0xa9a327c34b0729 0xb6c4f3472f804e 0xb6e1a883310666) (w 0x1fd4416c3f508b9 0x13f4010486387da 0x1b260cf86c893cf 0x18225a2c5070041)) (q (w 0x293c37546098a16 0x293e37786e30dbe 0x2a6a5a4ca270fe9 0x27b25b4c6ed1366) (w 0x16ec3768ae5089e 0x2dcc4654b778de2 0x1bac36d82d314f6 0xe842344b8b89d2))) (q (q (w 0x2e2c37189651082 0x2ddc27b85a10dbe 0x1bb457289ed16d2 0x2ed642a86f10b76) (w 0xe84448881707fd 0x1b8c4b28bb508ce 0x2da423b86df1716 0x13dc42a8ae513da)) (q (w 0x2ddc2d085bb0dda 0x29ec3604b8b8de2 0x6cc4a88573059e 0x14bc44888170c5e) (w 0x16845c585f306b2 0x1bac5bb84e909ee 0x1b6c57289ed16d2 0x1bc442a85bb0dda)))))) (q (q (q (q (q (w 0x2b9605b86da89ef 0x825b4c4f70825 0x157c27b8b7795ca 0x141c2b286ef0b1e) (w 0xc1417883110faa 0x55201dc03b0dd6 0xee20a803b00be 0xbc627b81770dd9)) (q (w 0x12aa182c8fb16d1 0x131a20ac56508fa 0x157c255852715c2 0x13dc1df87ba88fb) (w 0xefe37482450de2 0x55c263c70d1541 0x14943cb4527814a 0xcc41338525814a))) (q (q (w 0x20e2198c0a50666 0x149c29281d100c2 0x1f5413383348fab 0xec41b4267814a) (w 0x1e5c2f7881f05e6 0x1f5419a830304ce 0xee29380a50662 0x2e441bd85550fa1)) (q (w 0x1bbc03482cf0dc6 0x15942b583351222 0x149c05287970a4a 0x29447442678076) (w 0xec13381cb103e 0xee05281550a4e 0xeea133c49d065d 0x293c03442f38852)))) (q (q (q (w 0x12942b2856b121e 0x1845c881f311e2 0x5540ab812b027a 0x131c475881f0076) (w 0x80c4f6430382ae 0x11a4428846c8663 0x2e445bb80b30f4e 0x27c04c881f0276)) (q (w 0x25a413a449d8606 0x82293c4f7098f 0x98451b45558a12 0x108c234846b11ee) (w 0x1bbc1bd8a4f1182 0x149c24e42618dc6 0x100c13043318662 0x1ba42b281330b32))) (q (q (w 0x2b9436f85990aaa 0x200c371426189ee 0x199c01d86db04c2 0x54c08380690126) (w 0x27c04c881f0662 0xcdc19142618606 0xa3c1db83c908da 0x9842af86e90a12)) (q (w 0x54c076810700d2 0x207c036803b0dbe 0xcc4181809f0132 0xbc62df82f084c3) (w 0x272c376430388be 0x5a455087a5041a 0x2b0c333881f0c8e 0x2cec50f815701a6))))) (q (q (q (q (w 0xbc401d86df0126 0xc0a198c2610dca 0x1b941988629067a 0xc0e01d86df04c2) (w 0x127613081ff0dc9 0x20543eb8a6b103d 0xc0c3d28647118e 0x75c1988629093a)) (q (w 0x199a181c2610dca 0x984372837b15aa 0xc0e36d83030dc6 0x1b6c09d85b70dc5) (w 0x40440a81570fae 0x1b9417881d70f9e 0x15ac374850904c2 0x127601d86df00d2))) (q (q (w 0xcf437183310c51 0x5a4182845f0852 0x1e94178803b0dbe 0x984372849d0c8e) (w 0xeda181c3030cce 0x9842b3855d104a 0x1bbc2b286e9051e 0xc0c46a803b0dbe)) (q (w 0x75c4be81568077 0xec07682610dca 0xec0768380860b 0x18a40ff845e8077) (w 0x157441283050076 0xbc418186ef0ace 0x1fa201dc2610dca 0xd2441741ff86ca)))) (q (q (q (w 0x10343a242618686 0xbc621185a50fd2 0xbc41f183b70e6d 0x148c393831b062e) (w 0x11b4076812b0792 0xcdc0ab815508d6 0x6bc45f42f180da 0x8240f781f104ea)) (q (w 0x1d404286390daa 0x153c393430380da 0xbc4349806d0606 0x238419642f1866e) (w 0x1d1452287f50576 0x11ac2368423086e 0x291420643038b4a 0xc1621184370e8a))) (q (q (w 0x16944c3831308d6 0xf5419b83030e4e 0x1f143fa43038eda 0xc0c32d846b066e) (w 0xcdc40c4303866e 0x1fec23643038606 0x2bd43b2431388d6 0x1c0c492892b09c2)) (q (w 0x93c13a85a103ea 0x2f3423586d50cc6 0x4cc5aa89d0849f 0x198c101870304ea) (w 0x23f43af43178b4a 0x4cc23d876b0aca 0x3cc18b86d50e06 0x196c12786ed0496))))))) (q (q (q (q (q (q (w 0x20643b6843f06fa 0x108c21b86770e8a 0xc0c349846b08da 0x16ac19b83130e6e) (w 0x1072127c74f05e2 0x92178c4191552 0x189437743038b56 0xf5448343178d2a)) (q (w 0x2e3455d8b5e8637 0xee41cc83828663 0xf442094343876e 0xba40e584e68693) (w 0xe6607b83b88707 0x1334411822d0fc5 0x9bc093422d86aa 0x15e02b806a88f7))) (q (q (w 0x60224ec0c70192 0xb9401a8027064e 0xb62013c9531576 0x20a01ac463009e) (w 0xf441f5404f85ca 0x118e48e845e8107 0xb8452d824d14a1 0x6e43df44e1850a)) (q (w 0x128c20045279192 0x48c164880a8a9f 0xfd42f246d5823e 0x14d447f43f587de) (w 0x1dd40ed45358b4a 0x1d2c0b1865683b7 0x2e3401047a58d1e 0x1346268874e8f4f)))) (q (q (q (w 0x17e63e385f90e9d 0x1cf2332c6650d99 0x16f437d47c58b32 0x1cb23e3c8f50fba) (w 0x82413a472d82ee 0x12ac26c84148f9f 0x1a640cb84bb1206 0x17342ee8200882b)) (q (w 0xabc15985188403 0x52c23d80208567 0x28ec030852489b3 0x1f440ab80d30056) (w 0x49c45980a50462 0x1f9c014890c8b9b 0x25ba2eec0b705d2 0x23a43e847d5814a))) (q (q (w 0x17740e847d7814a 0x1f540f7806503e2 0x49c2e687d7014a 0x2dc13686c31652) (w 0x16ac012888c8b9b 0x17341818ae48bbb 0x17360028bde8607 0x1b0e10483610fa1)) (q (w 0x16ac012893f0605 0x6d23eac0210607 0x6b43eec6630b76 0x24ac4aa89889017) (w 0x10fc3fa85a10576 0x1fb40a1846b0d76 0x297c0998a20903f 0x1dbc3c98bad0dee))))) (q (q (q (q (w 0x15a42b6892b13ee 0xe8439d87070b4a 0xa141ee83a9074e 0x1fb4566867b103e) (w 0x23ca41bc5bb10a6 0x1e4c16786e116fa 0xdd437b84370832 0x2b3400b8a050392)) (q (w 0x15a43b585a70b4a 0x1cdc1ea856d0fd6 0x214c3f8865b0ade 0x42430641c98eda) (w 0x139c194815711d6 0x27d41d389f7175a 0x236c4038925103e 0x7243de87ed159a))) (q (q (w 0x15bc2b4856d1256 0x1afc42988370fe2 0x42601283030ac6 0x158c08487dd0049) (w 0x18cc2de863c8213 0x5dc3ec879a8393 0x207e0848025100f 0x1aec23586cf0fe9)) (q (w 0x207c367c3590fda 0x1f64530481f8212 0xcca084c81f0212 0x1b3c530481f812e) (w 0x23561e8845e906f 0x27f2470c38f1281 0xc92474c283070a 0x1da2192c5ad051e)))) (q (q (q (w 0x8bc52148f38ac2 0xea623486bb0752 0x23ee31585970c6d 0x1a247fc56916bd) (w 0x206c5a8837509da 0xf245bd8b5f0f2a 0x206e3d5843708d2 0x155c1c483dd0341)) (q (w 0x602483c7ab16be 0x16041228b59007a 0x2dd44dc82e30a96 0x2d4419388db0616) (w 0x241c3ca82871036 0x23fc5af85a516e2 0x10dc23483c911ee 0xe4c2f142e38f56))) (q (q (w 0x2d7c21b846905c6 0x15745af42e38f56 0x2bcc50f8be08727 0x19a42cb86748a97) (w 0x1eac463854a8b03 0x5ac47d816906ee 0x152e2c0815f16ea 0x2f222c0c2e31792)) (q (w 0x1eac2c0854b0d76 0x102621d84088a97 0x193a2c0c26d0c11 0x13f43dc46098b7e) (w 0x1ee62de80248c9f 0x64a183c30f060d 0x1664207419390d6 0x206e5478302861f)))))) (q (q (q (q (w 0x2412435c27103c1 0x9bc11c49078a16 0x9c6138877a84df 0xc521fac3f707e9) (w 0x14142ca43158b4e 0x246641189188b2b 0x241a3ddc5bb0f75 0x1194117490784da)) (q (w 0x24ae2b38068845f 0x2d7a49fc2550011 0x165c37949418aca 0x11845d249698e26) (w 0x1eac17186ba92fb 0x8444be88fa85c7 0x25f613a8b59041e 0x95400b8b2106ed))) (q (q (w 0x15945b085b1154e 0x2d645af855d16e2 0x15745b883d112fa 0x2dec1718bc916be) (w 0x1b92171c54b11fe 0xa521bbc6ed07d6 0xb8c49542958916 0x7822a5cb5f11fe)) (q (w 0x4cc33848ff80ee 0x9440388529257 0x13062608530900f 0x93a298c437100d) (w 0x16ec31c424f867e 0x15d44b2433f8c7a 0x1aec52b835f0742 0x2b3c2b4881c92cb)))) (w 0x11a447b89651016 0x9408483110d76 0x298c531100e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14499438098204019736582),(4,1376391),(6,1376395),(7,1376403),(8,657604719695413264),(10,8295777898883607280199393268129810),(11,11677450286),(13,66196141802131443843530784),(16,70376932360254),(18,1499264),(19,8670960626971994349737),(23,1053963823470985419),(25,36573252854964684002082833),(26,14352192947974392348747),(27,4243188036150737166358),(29,100067303481398),(30,828755250840281223),(32,84122371448969),(34,954875282531164297),(36,1013431426891784399),(38,53198934853679317580349574),(39,1058470171944542347),(43,13691379853),(46,114363102224523),(51,9135277352969270286453754396185645645999775006726),(52,14362787926),(56,24181431194046605044023303),(62,508932599234945041),(65,4464621025927757422624),(68,1058442681200550027),(71,1040428282691068039),(86,927837191354318991),(87,963870386419859607),(89,119309226336310),(90,132505379938449),(91,516155),(92,3947959048583220944913),(93,16241279009),(102,972894080093855880),(113,129207784546474),(114,4169459600052776591377),(115,4169428079254035374094),(117,7969948287086235893896),(120,963870386419859479),(127,14361845782),(130,8670983143871089344719),(132,1499214),(134,36876296268389995665547306),(136,436896998114123801),(138,896279553872953431),(142,8892019777293851410572),(144,8892389113699881304268),(147,10603716638),(152,927828394320977935),(154,123615100291544634567647238),(155,936862535235526815),(160,14631026843),(161,123709286916303),(163,1053968771004096598),(164,131957100494959),(166,132503567720617),(172,72846488553454369823391887),(184,10994736881380184383498),(185,2028404386284037923462673126735878),(187,2040049),(188,8670987639219748421766),(189,98416425255046),(190,124804368777350),(191,8892389113699142860943),(192,92918531571846),(193,194620672491619),(195,247607957310063223079140941863),(196,1099010266179010769),(199,8633760840166997958711),(200,10847144907794660253702),(201,990912328639283339),(204,70730204155673945831849998),(205,134156191015117),(206,1062978716488294539),(208,74962403921718345767469234),(209,1035927981128999046),(212,2596448045215144054438988616368194),(214,12282306705),(218,16644374648),(228,1117015862554927120),(230,11678343306),(231,1053968771004883115),(232,15704875146),(237,132505983983792),(238,123709756735695),(243,8671005660219421343883),(244,118209916428351),(246,8634058125027579117706),(251,1117025763596132505),(255,1085491220087267537),(256,277328793864097632646026559522),(259,1085495067505189033),(265,132503030603834),(269,1085495068646301872),(274,11289920815357093109778),(275,12215279762),(276,16241836211),(277,8486430102296889712670),(278,1085496717511106767),(279,1089994819446169809),(281,1085494517279613073),(282,132506252443793),(286,1008923972396064826),(287,79173092532240),(288,1859752),(289,684626314707550241),(294,1859799),(295,74962255901851660701016143),(296,83571139043352),(297,1376423),(301,1117020813109149848),(303,67074169126954),(304,117269494288329120636485649),(305,8892389113149722820777),(306,549471593488007194),(307,128107467563142),(308,4501523517975896342554),(309,932356185352691847),(311,252231818252902422),(312,4058499894839557218321),(313,100067437830207),(319,14499591248083033849922),(325,149740858641077413048600771859197215293454),(328,15101264017),(329,149741523498493934636067505367655941472327),(330,98531328466168114862940166),(333,7637740263871517638790),(334,8634058124475138539578),(345,4722875450107925962823),(351,7416487435122425118868),(352,1058466323519627465),(357,1049431081818857606),(358,136905372737756),(360,33249408052505628006277137),(362,6789199049178161004692),(363,262473514573395310948597170186),(364,12175328519691929477130),(365,8523382166934332252302),(367,131956832059503),(369,128654806835287),(374,414381199000559647),(375,8670987648019868237962),(376,990912328638906514),(377,436899196600541213),(379,990912328639078547),(381,63225878470682),(383,32947139713123221101887532),(384,15906463915),(385,639039),(386,72543851207073515155570719),(387,1090001416650145997),(388,132505983885488),(390,792713258540810376),(391,409872651033993247),(393,15101255888),(394,302090920856209824533436432410),(395,73146727413159314540126278),(397,544983388365709337),(399,495439944778072134),(400,495439944778072078),(401,495439944778039310),(402,4462672367718843864114434370953230),(403,120960977551507),(405,123709823770769),(407,1049465171377447046),(408,1089985472925646971),(412,544988886527975456),(415,1117024658647949328),(417,102158438020456770957393938),(418,8486511180284925698087),(420,4722911471757045719072),(422,1008893188151312417),(424,116562259992721),(432,96768768565387),(433,133051108515864),(439,1008923428546789520),(443,72543814137926288356589600),(446,123709622419609),(448,96217938968721),(449,1058470171138973835),(454,129207784169611),(457,16712024187),(458,576514084792041504),(460,391858252256043039),(463,136904298954956),(466,136904298954897),(468,1103514964714029275),(469,14631002247),(473,48384350765126),(474,48384350765078),(475,48384350666774),(476,47834259308566),(477,414381198463688733),(479,614087780616216187072022454326),(480,986406529787314318),(481,118208171483271),(482,896316391606640786),(486,4058765631409378418702),(487,436896997912944662),(489,963853889651286044),(495,1022377595532795942),(496,119311441690777),(500,136903761952921),(501,508960090113040416),(502,123709823328401),(504,1085496716705276043),(505,396364601467789337),(506,1090000317541195929),(508,8486479672687237652682),(509,1117015867454570701),(510,11812544679),(512,932356186829086859),(516,1117025764669874381),(517,549489738181656602),(518,549489738181591066),(519,4501415426636164587551),(521,576514084792107040),(522,8892371083905390207145),(523,1053962173397459034),(525,70376932360251),(537,1058466873409265803),(544,463901001544753174),(545,614090799757528876717321748497),(546,797203662082244711),(547,3800466176182080233497),(548,4243233072696968011855),(549,70730425516595134570651674),(550,7674764348711280656520),(551,132506990280873),(552,123709488226508),(553,73148683042801838084702343),(555,1058459725644046478),(556,576514084792107088),(557,8043708236831950307386),(558,123709555286161),(559,576514084523606048),(560,508960090112655377),(561,5030636812392370070603129745440800),(569,194621209395299),(570,8486466127797655748697),(571,11812544665),(572,15705358563),(573,10603716663),(574,571996610170284746407102693518),(576,70376865177688),(577,4722803382067185049629),(586,3837386685927263756335),(590,936860884491444360),(592,128106460790951),(595,133056142303399),(600,8929237562002467578061),(601,1058466322848104590),(602,1058460275534569670),(603,11342651537),(604,16711950481),(606,1121528812326690992),(607,20106865611006487074551378498111995970),(608,8892393607402762928297),(611,16711549103),(614,132505379938511),(616,8855446079355061403737),(618,44131105699797614385815567),(620,576527829895143455),(624,1090000317205668045),(625,14362001441),(629,1085485721589465289),(630,396364601467789343),(631,131956831748207),(635,136351656714294),(636,74962293182702160753385680),(647,117572168528153037779877934),(650,123159932805178),(651,1089999768120082543),(653,9187568543526937108682),(654,131957100691567),(656,113810125013137),(657,995414828620832910),(658,62569253788949747051257990),(659,132506923434153),(661,8855419053355559501905),(664,16644792503),(666,37178933583177474428526617),(668,4501528034770401583191),(673,86871083065377),(677,15704932475),(679,8523418192982236848267),(680,1089999766509469807),(681,13282155690358707970088),(682,576527829425578046),(685,133056008265851),(697,128654673043622),(698,132506923507916),(699,4464621033075723927632),(704,463901001410535466),(706,1053962723153666195),(707,508960090381475872),(708,927841586246377526),(709,131957033476281),(712,4243192539750297198647),(714,68010046828697926813040654),(724,113260301500443),(727,11745435801),(729,8892366595151921602767),(731,70376126898235),(732,132506923376816),(736,508966138500882511),(737,8486466158039661658246),(738,14315123789751604543522),(739,15089733908562725388294),(740,680106771759169623),(741,111611101716619),(742,1035945575932190859),(743,118478862892864009660907566),(744,122105640351707897185026094),(745,990912328437547147),(747,14905428604010761609222),(748,3350823),(749,3186987),(750,1425471),(751,3186995),(752,80273610948675),(753,136904298930380),(754,9150675060877478756552),(755,14647165200672710262850),(756,14942313105852063088706),(757,15052993570294320398402),(758,1035951073422860384),(759,113812742332555),(761,1085491220020134095),(764,1080987069696835665),(766,711649014735487006),(767,1035908187906162790),(770,132506923376839),(772,508960090381090833),(773,1089951383434608754),(774,1080944184179867760),(775,80273610948636),(776,1116972981198831736),(777,1040445325188653191),(778,833229156942012438),(779,8006404891980710993951),(780,1053922586415644778),(781,508960089509019662),(782,414381198463688735),(783,8855364983771751915550),(784,86871620321313),(786,396364600662482975),(787,62871780211578860045393958),(791,1085494517749383337),(801,684627416971264024),(807,544997684231585830),(817,16107503728),(818,1008901984243531809),(830,3948067152569081397327),(831,113810125045905),(844,132506990731433),(845,113808983597127),(847,716154810164428846),(849,1058466323049865370),(850,391843957598208031),(852,113810125037703),(853,1094487969752801310),(854,950327147246575638),(855,16241721458),(856,132505110683753),(857,123709756686490),(858,9150670554528199868616),(859,1466536),(861,15101288656),(862,7600743172038122463310),(863,1117024662808698958),(865,932341340804620427),(867,1058469622188810455),(868,1040445325121503367),(869,1058469622255935703),(871,16175079631),(872,1058466322848489614),(873,8302021240799134081227),(874,8154379716068944035988),(876,9150675058121249792105),(880,1117024664687747178),(891,1117024663614005338),(902,11879702663),(909,73148129640476875603099762),(918,1085490669324083278),(919,963883583378350223),(952,508960089509019718),(953,8671005660219421368459),(954,14832836817),(955,113813011112078),(956,131956831797359),(957,33247747651866065744683025),(958,4058747620858488348719),(959,9150621011627119288416),(960,6420237140058287759494),(961,1040445326933483655),(962,1058459725644292241),(963,1008859099196284955),(964,10671538315),(965,1053955574717079606),(966,4722803380417380745247),(967,8855473062466563088465),(968,8855148803293056737310),(969,1058466873409683663),(970,119311240405195),(971,8486322025257252274310),(972,8670987648570228293832),(973,136354475606145),(974,1094495119666118810),(975,4243165518152532975645),(976,1008919573678522415),(977,119856432111632),(978,8486511167094544711713),(979,1089990965181923390),(980,136904902647914),(981,15705260155),(982,1080983764786307162),(983,1094495120404332698),(984,1040449725315760270),(985,70730646769417284110114830),(986,7637848342013284106256),(987,109962371203209),(988,12281913441),(989,544997684231733304),(990,1117024659587473438),(991,132506923630800),(992,123709823869082),(993,132506923581642),(994,1008926171553595451),(995,9150639026029722607659),(996,132506252411087),(997,118208171548814),(998,118208171557017),(999,12349464721),(1000,113811198828698),(1001,7896026206101245640838),(1002,70376932360270),(1003,113811198828691),(1004,16174735529),(1005,132506252411081),(1006,136355549347969),(1007,12215107647),(1008,981864992377716859),(1009,134156593750236),(1010,1008886590141939808),(1011,80273610948666),(1012,123709890977992),(1013,1117024664419311718),(1014,15101264079),(1015,16711950543),(1016,15101190297),(1017,12215189567),(1018,15101305032),(1019,12416393279),(1020,3800421136337515962385),(1021,123709890961623),(1022,8486430085806564032559),(1023,927825091356794911),(1024,96217938968711),(1025,15101288602),(1026,8486322008206566809616),(1027,16644833463),(1028,1058469622188753101),(1029,1117024661265326209),(1030,1094503917571096746),(1031,126457662529583),(1032,9150670557827942711496),(1033,1085495068377874608),(1034,96217938993287),(1035,123709622509772),(1036,16711950544),(1037,463919145969770518),(1039,936862535235526801),(1040,614090803336724210853124178064),(1041,14832853192),(1042,9150593984536427307062),(1043,932341340804694166),(1044,1013409981984784438),(1045,932341891634380959),(1046,123708548259985),(1047,14315123807345938333762),(1048,1376314),(1049,1080977170870689822),(1050,1058442130840871051),(1051,132506252017742),(1052,96217939001483),(1053,87421510426771),(1054,788221204657979531),(1055,1053938531213467790),(1056,132506252378321),(1057,932341891634348177),(1058,31888052002833),(1059,788217356300238987),(1060,5866749241205663326232),(1061,120410952949907),(1062,132506252452049),(1063,4501523518525920698394),(1064,8302030243598126940214),(1065,136355549806721),(1066,1117015865105063990),(1067,15033761888),(1068,1013423729370587295),(1069,14832279698),(1070,549505682375450686),(1071,123708951339206),(1072,995414277253963912),(1073,15100747921),(1074,11745427598),(1075,133049564938337),(1076,133056410091634),(1077,4058495388490882342926),(1078,1080992564033478686),(1079,1035941174596984862),(1080,1053955573106466846),(1081,614090803521236687583271567416),(1082,450653699798844146766347419679),(1083,14832328853),(1084,1035945575864721494),(1085,927821796849270862),(1086,1117025764334338260),(1087,990912326558498963),(1088,8634058098081557733406),(1089,4280162589091381600311),(1090,1089998111067873369),(1091,1117019166458519654),(1092,355810761995763743),(1093,9150670557827942449320),(1094,12215238719),(1095,126454441230363),(1096,132505715417264),(1097,131957100232815),(1098,96218408689806),(1099,1053965469784858720),(1100,4464503913093844484121),(1101,1040445877024571527),(1102,91819892392071),(1103,4722911482202070384665),(1104,576523981604741182),(1105,4464621029226963132433),(1106,16711549097),(1107,495447091603677254),(1108,1117010365533331514),(1109,8486484158686758821927),(1110,950326599302791218),(1111,1058442130840731787),(1112,119858981978175),(1113,932356186829086879),(1114,968387732895285383),(1115,1085491219147604166),(1116,149741855744620889021833260342896732192834),(1117,131949046661206),(1118,7651246166),(1119,1401000),(1120,414381199000559645),(1121,517946396499173398),(1122,544988887132012576),(1123,120407194804371),(1124,132506923434160),(1125,1425454),(1126,70375925309487),(1127,16174735406),(1128,4501419935183594053661),(1129,8053997654),(1130,4722911471756710117408),(1131,8080637788415165923467),(1132,15101264077),(1133,1117016417008984216),(1134,132506722107567),(1135,936862532081139847),(1136,8080642290368143106195),(1137,132503029923886),(1138,8265127720761850642528),(1139,4722875446807444709393),(1140,120410953392282),(1141,10671513742),(1142,1053938531213361290),(1143,116004383023174),(1144,8486322025257252348046),(1145,128657289838698),(1146,1117021362126258219),(1147,15101296841),(1148,15839469781),(1149,128652525133840),(1150,3800308533151081553942),(1151,33248374904214966652682257),(1152,8597218666330316988586),(1153,1040428282691272873),(1154,33249260347934903093248014),(1155,463901001343385614),(1156,549489186278031389),(1157,16242229475),(1158,113810125013127),(1159,129207784136843),(1160,1058466322848465038),(1161,72846488503903778604712080),(1162,914291202865094670),(1163,136905507045596),(1164,66196437157192309309825038),(1165,130306826387610),(1166,9150675054829425877081),(1167,132506923581610),(1168,4243161012903638130719),(1169,4501523521823851372599),(1170,11678343327),(1171,2040035),(1172,8855148803289835233310),(1173,1008859099196514331),(1174,11812593832),(1175,8634085150470546735193),(1176,120410617757896),(1177,113810930278543),(1178,1067476268666970208),(1179,8929264529717450252377),(1180,132506923171921),(1181,4464391319254533922841),(1182,4169243410226689130510),(1183,12416393351),(1184,15705366651),(1185,12416393270),(1186,131955220668463),(1187,1035914783901925418),(1188,644071377401937999),(1189,7600842272124739649670),(1190,265742617940377622),(1191,129207314784410),(1192,8486466158589753508040),(1193,1058466322915647686),(1194,129758144512174),(1195,981851792935829535),(1196,553991138517336086),(1197,4722803379867624931353),(1198,98416895156362),(1199,123709823754385),(1200,123709555024025),(1201,549471592951046173),(1202,8892344074405139914958),(1203,132506990739625),(1204,15704481859),(1205,1121528813870252208),(1206,130305953980587),(1207,11879702670),(1208,3800421136337515831313),(1209,4722875449008146145360),(1210,64987548258139110620332170),(1211,131956831281210),(1212,995365892903272480),(1213,8855473044873370263623),(1215,73144218381231418583023647),(1216,129207784562893),(1217,11275583518),(1218,436896997308817433),(1221,5608467799828595482657),(1222,100063209373750),(1223,12349415569),(1224,8043492068451037167649),(1225,10201063448),(1226,16174743697),(1227,544997684231815238),(1228,517946396431925270),(1229,950307905725915206),(1230,8486515704233438339277),(1231,74962329589740518540951614),(1232,1908905),(1233,6715263404610951700495),(1234,1441849),(1235,544965794837291033),(1236,252231819058208790),(1237,1085491220087177392),(1238,16175079640),(1239,941322697374892064),(1240,1116976276981882938),(1241,15637807273),(1242,16174940329),(1243,1085491219147604103),(1244,134156258123976),(1245,72846340713735518679662624),(1246,11275534360),(1247,599225244007073023113000845344),(1248,436897548205604886),(1249,4058499894839288782865),(1250,132506923507913),(1251,549489186278031391),(1252,549502380417671210),(1254,8080646800015084404883),(1255,792729753027223687),(1256,101716571013289),(1257,544999334170386520),(1258,10604470407),(1259,132506722099345),(1260,1080950782188978209),(1261,16174612526),(1262,2312442310028077872559061452996626),(1263,4169428084752130891850),(1264,644075225155715142),(1265,133606502260949),(1266,8707921672962785812686),(1267,576527830096863294),(1268,680096875953184838),(1269,133606502310101),(1270,12215189558),(1271,941318849084194848),(1272,517964540790104090),(1273,98416962257043),(1276,819708464737247286),(1277,74962293209726507833524424),(1279,8596646656944328073263),(1280,8744333213820420685904),(1281,8928940288138948984946),(1282,544983389170819097),(1283,1121526064285843656),(1284,1062978719373934731),(1285,133053323354226),(1286,549501283456376894),(1287,1507377),(1288,132506923434129),(1289,133052719374450),(1290,1089933788496273439),(1291,37178786009211140923908118),(1292,1058466322848006215),(1293,1085481323207401670),(1294,576527830096666686),(1295,120407194738827),(1297,8265082710607321956496),(1298,941312800562167822),(1299,132506990485703),(1300,67707778714526292569571424),(1301,123155906691105),(1302,16711549081),(1303,986402131404865678),(1304,1022384193340588082),(1305,9150670557277851328681),(1306,752135226322731030),(1307,1117025764334338265),(1308,1085491219818741936),(1309,788210208669253766),(1310,1094504467595583690),(1311,576527827814826031),(1312,113259429355567),(1314,1080983764852793371),(1315,1053965464549842987),(1316,15704850538),(1317,1085496717980950733),(1318,4464621029226963197977),(1320,8929215044004330766538),(1321,8929282601297611768013),(1322,123314123386407213708361757),(1323,132506252443860),(1324,132506252443863),(1325,129207784661197),(1326,132506923573449),(1327,1058470170803421322),(1328,13825802318),(1329,1085496718383653076),(1330,132506721845329),(1331,73147612721771263569043518),(1332,86869069840414),(1334,1058470171944542378),(1335,123709756620947),(1336,1058466323519676623),(1337,1080943079298834479),(1338,8486430115490425069607),(1339,1049399193229869094),(1340,549489186278096925),(1341,486447588594638895),(1342,16241279039),(1343,72543149920050338897313825),(1344,963870386017198219),(1345,1089992620221554834),(1346,581900130225998084411711357008),(1347,1040445877025063113),(1348,64383048328715367900954771),(1349,67074169061402),(1350,67705712652168439335567456),(1352,123708950847630),(1353,132501755330590),(1354,123709286916241),(1355,128658296397871),(1356,8671005660219421614219),(1357,132506923630768),(1358,1008923974476701785),(1359,1089941486756053102),(1360,96768768532615),(1361,133055269265494),(1362,1053969318210298025),(1363,128655277023401),(1365,1085491220020134100),(1366,9187491979034602586227),(1367,123709018439833),(1368,4243161012903638130713),(1369,1085497267669663961),(1370,4501523517974017138717),(1371,8043744286519219970071),(1372,463918595744325646),(1373,1058466322915647630),(1374,128658296397882),(1375,1116976276444995642),(1376,1117015863091470423),(1378,9150404799260976144438),(1379,8670987649669941280972),(1380,1117025764669923533),(1381,128658296397852),(1382,12282355881),(1383,1080981022584717456),(1384,986380138286637190),(1385,1117015867252736089),(1386,436899197137412125),(1387,1085491220020142233),(1388,132506252288153),(1389,119850727104539),(1390,8892344068353730928655),(1391,127004197142558),(1392,128104850071694),(1393,3800466176732373311510),(1395,8855364996965891448886),(1396,100067437584438),(1397,123709488234700),(1398,8301989711201145569448),(1399,132506252443801),(1400,517963990832963606),(1401,87421443252359),(1402,481917598943272974),(1403,12214329391),(1404,123709823811729),(1405,4722803382617142657056),(1406,11275468816),(1407,15704481907),(1408,963853886832238615),(1409,8855364967280755064879),(1410,123159933419613),(1411,5387097863744826122273),(1412,83572548182049),(1413,1053939081573154954),(1414,1053939081573359751),(1415,86867525984283),(1416,1008885483583037465),(1417,819705163584626715),(1418,15436415078),(1419,4464630029828476887065),(1420,9150620988537844391975),(1421,1008859095303970841),(1422,133594555342871),(1423,67074169126938),(1425,8265069139324829949967),(1426,1121528813467566281),(1427,128656685785135),(1429,9150688561780017922200),(1430,71335294263840300300902575),(1431,136904298856652),(1432,50031738830874),(1433,1058470171944280203),(1434,133054732394574),(1435,92369178075169),(1436,8486213872887242481694),(1437,96217939001489),(1438,1058466873409659027),(1439,8634008567837344481415),(1440,1058466322915647623),(1441,8892389113150192607367),(1442,576527829693874223),(1443,1085496716705767594),(1444,1085497267669672135),(1445,995412625906122888),(1446,1376284),(1447,1013430326574809241),(1448,1094495670428688586),(1449,15637815467),(1450,94016431939610),(1451,53330206531615),(1453,1013429227197423769),(1454,1085496718316142761),(1455,16242262139),(1457,1085497267669598384),(1458,128650914431082),(1459,132505984000176),(1461,4464575989931483717654),(1462,16175095985),(1463,1013430876934668495),(1464,136355146326136),(1465,132502963740841),(1466,128653464657950),(1468,128658297176175),(1469,128655075270710),(1470,1080992560945946667),(1471,927828388549615631),(1472,126458467934310),(1473,133051511169054),(1474,119857371635742),(1475,1080990369439408224),(1476,8670956114573656211590),(1478,16242131067),(1479,119856968982552),(1480,119858982248502),(1481,14631108698),(1482,86871619936289),(1483,132506923622569),(1484,1117015867252867161),(1485,927825092632231969),(1486,1080947480969617441),(1487,8670987648569691193482),(1488,16241721467),(1489,126452092526694),(1490,131957099815024),(1491,132506923581614),(1492,1090003616747274414),(1493,133056343007334),(1494,8671005666816961405067),(1495,8929151952371149709393),(1496,133055940354144),(1497,1058466322847604819),(1499,119860592861262),(1500,131949650665584),(1501,133057014095984),(1502,9150666047630171045977),(1503,136347697217651),(1504,1058469622188753103),(1505,1117015867252219962),(1507,36574175502956331019206735),(1508,128657893843040),(1509,3948017612972643278877),(1511,1117024664419237999),(1512,914327493124669579),(1513,113257952993358),(1514,131956026073200),(1516,9150670554527864299720),(1517,126457662529594),(1518,1053968767246000158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2260909 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfa40ec37b05d9 0x233c405497d919e 0x424042807512fa 0x23ac02c814492fb) (w 0x854062898302aa 0x201c40581ad06d6 0x1dc57e41ad8a62 0x25f40d68109119e)) (q (w 0x1f72475c7d900da 0xcfc03b8017159a 0x16ac4be81ad11d6 0x193a0d6c06d0212) (w 0x1a5c349868f0456 0x6b4012422b8d12 0x71c0998b30835b 0x2d344188ba71492))) (q (q (w 0x1f642988b930482 0x19da298c8cf03ae 0x1c1a3ecc67b0b76 0x1cea467c7030b76) (w 0x15b43f5856f1572 0x201c22a880b049e 0x942988109035a 0x1cda39dc0250b76)) (q (w 0x1fac39d856f1572 0x202c12781ad0ada 0x94084880708aa 0x39a012c5630a62) (w 0x2c6c32940e780ee 0x16bc3d24109972a 0x14b45a98528835b 0x38e07184f313ca)))) (q (q (q (w 0x1a1c38e81390de9 0x14c6077826e8a53 0x1f7a071c0e30241 0x2c8c346473b804a) (w 0x1a4c04287268f4b 0x201e2b38b8c8fbf 0x202e20f8a830841 0x106a475c8bf09cd)) (q (w 0x78c23e497d8a0e 0x25ec39341e389ba 0xedc079836292f7 0x1bba1f4c3c907d2) (w 0xfa24c3c6db0b26 0x261c49383e994b6 0x2d7c1728b35051e 0x158c2b08069171a))) (q (q (w 0x2e324c4c55f1756 0x2d7c493898707d2 0x158c2b08069051e 0x29421f4c55f1756) (w 0x2e3453883f90eea 0x26242b0855f16be 0x26241f48b349313 0x2e3421d84e087d3)) (q (w 0x280450344e196be 0x156c23383370586 0xfa45c685ad0b4a 0x26262568bbb09c2) (w 0xdcc5d68843173d 0x170459a436d86da 0x249c2b0836d004e 0x2e842af81b30372))))) (q (q (q (q (w 0x2e344118a0709d2 0x12b45dd84e116be 0x2e82013c9891762 0x119a013c0270986) (w 0xc7c5d883370ab6 0xa3c16785ad13be 0x2e345af82e5166a 0xdb612b8ba08373)) (q (w 0x137a023c0470199 0x3365af859b0372 0x2a8c06681b914a1 0x249c2b085591756) (w 0x9c1b6858d0abe 0x5dc1f48b8d1776 0x3360128068804f 0x1c0a072c5ad01c9))) (q (q (w 0x157401341b98676 0x1c9c55c875e804f 0x1c1c2cc874886db 0x3c3f04373804e) (w 0xd321f4c00d0012 0x2d7c01044c38b5e 0x166e09385548ab3 0x17061bd88c10d05)) (q (w 0x1a3c3a088d10ce5 0xc1434947e18b5a 0xa92182c7e109fa 0x238a152c02f0c0a) (w 0x181610d87bf152e 0xa941ac87f5057a 0xa961d885b5086e 0x1d1420681330e05)))) (q (q (q (w 0x10dc21182a50cee 0x51a152c2cf0b5a 0x1fd414b82bd0f7e 0x159c485414786b2) (w 0x51c01788790242 0x10dc21f8511054a 0x1fd415d87ec805f 0xbe017812185be)) (q (w 0x51c1d8832f0c09 0xbc2da8359136e 0x13c45a4402f8242 0xbe090802f16f2) (w 0x5c420820b1191 0x16d421e880f16f2 0x108c18241218d9e 0x1de409b85ad086e))) (q (q (w 0x1fd41a9832d059e 0xbe09082df005e 0x24b2090c7f10c41 0x2d3209bc2090b5e) (w 0x260c57e814782ba 0xdf402387f4854b 0x11e21f843d04aa 0xaee31a8ab90c59)) (q (w 0xa92182c4af0929 0x7b2152c621008e 0x13ec38041ed800a 0x2c3c334432f8e06) (w 0x4be56d86f9025e 0x31a302c24b0d49 0x11424e405780ae 0x8443174045841e)))))) (q (q (q (q (q (w 0x13c44f58262818f 0x127658986e284c7 0x12f2149c2930921 0x25c225ec287099a) (w 0xb40f644cd867a 0x7b605281f30f2e 0xa1a204c4090ae9 0x139a3dfca710582)) (q (w 0x79400b47e1849a 0x70426d890702b2 0x142c3be415980da 0x136e4ff852e83cb) (w 0xb2a3bec82d0fd1 0xba420041bf837e 0xb601685c28597 0x117a416c3d113dd))) (q (q (w 0x2754259487987b6 0x238e1e888c491a3 0x1cfc3ac85390e61 0x12165c6848508fe) (w 0x1ccc3b188d50e95 0x1cc64bf87508a73 0x1bea399c02311bd 0x174272473f8f8a)) (q (w 0x34c351405d85d2 0x16f45b242e981ae 0x235650f860e8f8b 0x68a46fc5990cdd) (w 0x241e00f81b10f72 0x11a24b8c3d10f75 0x15ca4bfc46b16b6 0x70413249898416)))) (q (q (q (w 0x14b459681cc936f 0xd3c5a382dd09e6 0x1ac619b86b085bb 0x24c0f883fd0345) (w 0xff600380250412 0x1c24e5c0f31035 0x22643a940318062 0x14c2038c6e50ca6)) (q (w 0x53444545318496 0xbac0e6820b04ea 0x2e34278891f09be 0x9342b5856116be) (w 0x247e1a58a84839b 0xb3c172861b0e51 0x2e342d685a5123e 0x75417f491f96be))) (q (q (w 0x147c1ca83d907ae 0x2aea0eac5770a32 0xcec3948a6d1266 0x9345c68b5f066e) (w 0x169438b81d485ff 0xbfc05d84c90b5a 0x15ac36c891f0c76 0x1dac1d8824d11a6)) (q (w 0x7565af8561039a 0x2e3217fc0250ddd 0x1dba1eccb5f0d46 0x1fbc3a846d98496) (w 0x247e2dd88670ede 0x29f45af8b450ecd 0x277e2ba89ac9267 0x27be43386cf0ea1))))) (q (q (q (q (w 0xeec2748423146d 0xb4c33c89ad14f6 0x27bc39481770e8e 0xb4e38288670ea2) (w 0x242c1ddc6990481 0xb4c3b384f1174e 0x16841cf42d38dae 0x242c4aa839f89ea)) (q (w 0x242433c49558abe 0x25543b381c7171a 0x1dbc36b87050e8e 0x1d44169876b0b76) (w 0x132449942d390ce 0x255653e8a3e9213 0x2e9c1ddc4f10775 0x1d9c3b5876113df))) (q (q (w 0x1b5c28385010a16 0x2e344faca7d0042 0x15ac3b042d385a6 0x219c4aa86d693ef) (w 0x1dbc433887892ab 0x246a43cc311175e 0x2e2430584e5027a 0x231c5058ba1007a)) (q (w 0x2ec1f5491b96be 0x12642b849fd87b6 0x8540e68ba71536 0x197443c89fd0ed6) (w 0x9c3b789251236 0x9405d895516be 0x28445d7449985a6 0xfac22f876b066e)))) (q (q (q (w 0x2d7c013876f07b6 0xc4453e81630042 0x26fa43cc8670a1a 0x11540e68995123a) (w 0x246e0138a0b10ce 0x24741eb84bf13ed 0x1dac19d83eb0b0e 0x165c3b783391236)) (q (w 0x1c143ac8717004e 0x8405d84550622 0x126434a88790cba 0x1b5c2868a7d10ce) (w 0x2b643f48aee87af 0x12ac397830c8933 0x15c42c581bb035e 0x2e8426b820f04ea))) (q (q (w 0x205c1d084190326 0x11a43f185a306e2 0xea435d88f70bca 0x2d7c013855b09c2) (w 0x178c4cf44bf804a 0x259411783070ed6 0xea435d84690b46 0x12fc2868a7d086e)) (q (w 0xb4c18883d70ea2 0x2c943f443078dae 0x1aba166c2cd086a 0x63410d87610976) (w 0x7840fa87510ed6 0x71c57a886700fa 0x29f43b389330a0e 0xf5e03980250dde))))))) (q (q (q (q (q (q (w 0x1e0453684a31215 0xd645a188b71576 0x249c36c458b85ca 0x7040c38a6d1352) (w 0x14040fe807d03be 0x29f403987590e2e 0x26bc4a9407381de 0x128c3b78a9d00fb)) (q (w 0x2ec4858927049a 0x2e7a0c3c75110ce 0x162c0c385e3809e 0x52c1eb80730ed6) (w 0x1c1401286ef0dae 0x45c16983070e52 0xba40a940738162 0x28430580b18276))) (q (q (w 0x93425188d71222 0xc1c39485e31216 0x24221ebc11705a6 0x2a7a2c5c767123e) (w 0x141c3a886d990ce 0x1dac3678b5f0ece 0xf5c18387290b16 0x1ce36b80730d2a)) (q (w 0x219c3a884370655 0xd6c251895287af 0x24cc2f181871216 0x45c039863b07ae) (w 0xc1c39482d30dae 0x1d4448e807c80e7 0x1fc4485824d0946 0x27d45af80270bc6)))) (q (q (q (w 0xb4c18387290176 0x1d4203ec0730cba 0x197403e88670fe2 0x1ce183872900e6) (w 0x11aa03eca390f91 0x25e420c41879356 0x211a169c321059e 0x15ac2528a81121e)) (q (w 0x20d400280250f2e 0x1dba183c0990396 0x11f21ebc02713fa 0x1b2444d833509ba) (w 0x28c30982a3033e 0x2ec49b845e8547 0x1d842af876f0b4e 0x6a223ec76b09fa))) (q (q (w 0xa1c39c839707a2 0x1e141998299053e 0xd04289863b012e 0x11f419b834b068e) (w 0x13fc39485a70e2e 0x13f43b0855f0ede 0x1dba14cc0730ed6 0x2d7c54f4397949a)) (q (w 0x4cc259874688fb 0x2d9c3f144dd8256 0x162e10580728a27 0x137a0d9c1b30ae5) (w 0x12ec036890b122a 0x2d7c2d6807315c2 0xcdc11687290d5e 0x2d7c2788a9b1192))))) (q (q (q (q (w 0x2a2c10584bb971a 0x25c19846c980e6 0x1cc10186ae8daf 0x9ac2d0871a8e5f) (w 0x2e341c182e509be 0x242c397841b16be 0x1b243b5876109fa 0x9c1cb471b80e6)) (q (w 0x1c6a1cbc6ef0ec2 0x1c6e364876b123e 0x109421382af0351 0xf441a483b70f1a) (w 0x25ac297876f095a 0x1d823c0ca150e2e 0x61414484a90c9e 0x18ec04b88430666))) (q (q (w 0x1cc19d834b0e52 0x1284199464f866e 0x99c29744a183e2 0x734135822d12a6) (w 0x2e345af82e500e6 0x115405d8462839b 0x2382133c02710ce 0x1e6432e860b0572)) (q (w 0x15ac12683971666 0xb94135833704ce 0x13840398b8d16be 0xd2c0ea826684d7) (w 0x1b5c198863b00da 0x1cc0e6876b04d6 0x12ec36c41cd804a 0xf5c509865c83ab)))) (q (q (q (w 0x73439481d50ed6 0x28c19a41cd8db2 0x7320eac2e50542 0x129c27341cd8e5e) (w 0x82c3b542679166 0x2a2a135c76709f6 0x16b4382867909ba 0x734052882b0382)) (q (w 0x14ba150c72f00e6 0x4ac3e843318942 0x13ec3b587050d92 0x20ac0e082a10ece) (w 0xa8639781cd00e6 0x244a1cbc49f1535 0x2b4c00d82e112da 0x4cc3a3855f0ad6))) (q (q (w 0x7c40e080930d92 0x115405d807303d6 0x1d842a8872f10ce 0x13fc3b586790a12) (w 0xe5c0e682a10e52 0x13fc3b585510e5e 0x73439485090ec2 0xe5c0f5401b8542)) (q (w 0xf5e54581c1072f 0x16b4039801b0256 0x13fc3b585510e5e 0xa8439485090ec2) (w 0x20aa00dc705039a 0x16b4039855116aa 0xa86382872f039a 0xd8450180a502ad)))))) (q (q (q (q (q (w 0x118e00d80730e5e 0x14243b583d70ec1 0xa84231872909fe 0x7342d680730256) (w 0x1ca1ebc7050e5e 0x13c44894397872e 0x4cc1c08747129e 0x7040e586c91406)) (q (w 0x14243b58761072e 0x1154039872909fe 0x6c33c872f039a 0x280a1cbc3d70e0a) (w 0xe5c41588270396 0xf5c00d872f00e6 0x1d1c0328a2e872f 0x29441381331406))) (q (q (w 0xe5c2a882a11056 0x6c33c870507ae 0x6e0e680730e5e 0x19e4382812d0d91) (w 0x13ec3b5801b0d2a 0x1960e081cd0ece 0x7ac442849f1375 0x145c27d876b00ca)) (q (w 0x219c05d80730ece 0x9fc2e74065839a 0xc6432782fd0736 0xed422f8349055e) (w 0x75c3ac8717076e 0x73443380bb00e6 0x1bbc07b81eb917a 0x15b444288bd0ede)))) (q (q (q (w 0x132400d86950abe 0x1c6a13fc48700ca 0x12cc0e087470272 0x6c34a807303de) (w 0x1d84284872900ca 0x14ba150c1cd04fe 0x5660ac83291202 0x242c382817f0541)) (q (w 0x13f43b585090e52 0x1940e6827f0ec2 0x158c3dc876e80cb 0x7bc0ac84e682ff) (w 0x1bbc3828a8b0382 0x16b40398a7d02fe 0x145c48580650256 0x142439484fd0ed6))) (q (q (w 0x1dba0acc1cd0ec2 0x121c2af888503d6 0x1ce42b686ef01ee 0x6c34a81590ad6) (w 0x1e044ee417f8992 0xe6c19b82fd055e 0x13b422f8413076e 0x1d9c27d876b110a)) (q (w 0x15b437780f702fe 0x182c065856b0e72 0x2ec3ac87170c26 0xd8400d869510ce) (w 0x56403981cd00ca 0x1cc418c862480cb 0x15b444288bd0dde 0x6c34a84550176))))) (q (q (q (q (w 0x1943948159090e 0xa642c5801b839a 0x1a6c22f4065839a 0x1941354159876e) (w 0x6e00d8073039a 0x7c2032c4871179 0xcd419981f303c6 0xc5c1378289030a)) (q (w 0x3cc1d887d30d2a 0x1bbc03287f10cba 0x1cc00d87510ada 0x50407080de82ff) (w 0x281408c821906ea 0x1a54057860b0d4a 0x92c0bf80a5013a 0x1fc432e83d501e6))) (q (q (w 0x1bbc03283b10176 0x1cc00d87510ada 0x1dbc03982a30806 0x29f42cc8a670abe) (w 0x157c3b785bb0e0a 0x12fc01040658ed6 0x16ec53e872909fe 0x2be00d87510ede)) (q (w 0x29bc305854f009d 0x1d1c05782a305ca 0x1d44039855f00ca 0x277a032c76b0036) (w 0x2d7435740af9592 0x19603280730416 0x15ca057c55f015d 0x1aba05dc07300ca)))) (q (q (q (w 0x2ee03980bb032e 0x29f401085bb10d1 0x82c3b584fb16be 0x2ec032876700e6) (w 0x2ee2fd834280cb 0xf243b787bb0ed5 0x1abc23488a5029a 0x91403287610fea)) (q (w 0x1cc00d875104ea 0x19f446940df8e5e 0x38603287610e8e 0x1dac08cc20b1121) (w 0x11b440c876f0b76 0x53600d875100e6 0x16ec47b843701c1 0xd941a9876b0e52))) (q (q (w 0x37c23e814d066e 0x38600d87510ece 0x242c47b8437158d 0x1d441a9828100ca) (w 0x1f6a070c0e10036 0x1cc00d87510232 0xf2412587ba80e7 0x1dbc557846d0cba)) (q (w 0x384039876b165e 0x1d8400d87510502 0x1aba039c0df00ca 0x1dac39483590a4e) (w 0x1cc28b84fd0a12 0x1943b0801b0ea2 0x414326401b85fe 0x196428187d480cb)))))))) (q (q (q (q (q (q (q (w 0x19342d9865b0b76 0x1ce32b83e50cbe 0x1cc40386d316a1 0x1ce32683e30fea) (w 0x1fd415984e910f9 0x274c2a68293132e 0xec432a85bb095e 0x205c17a83e30792)) (q (w 0x6c1f2865f07ba 0x6c2388bd90cb6 0xf8c32b850300e6 0x1964326881707ca) (w 0x159c00d40738ad6 0x50c032807281bf 0x1792032c3dd0c9a 0xf941ee83e30ace))) (q (q (w 0x14144c9802080e7 0x197c32d85bb00ca 0x19642b38b5f07ca 0x15ac27c406580e6) (w 0xf74032884107ca 0xd8c0104065935a 0x41609982fa81c3 0x195c27e856701c1)) (q (w 0x196c2dd89930ad6 0x1962b0865f00ca 0x13c44e288f907fd 0x4662b2801a81c3) (w 0x196a0a6c55d0035 0x16f42df865f02ee 0xf0c425864282ff 0x194c5ca8b09143e)))) (q (q (q (w 0x19142de897c839b 0x243c478865f0cb2 0x194c2b5824d0ac2 0x19240308157004a) (w 0x190c5c7808702aa 0xbec00d41e38786 0x191451f864c83d7 0x2e3c0ab8093012a)) (q (w 0x264c5ca81e3020e 0x7360e6865302fe 0x78e31480750dbd 0x7ce37685bf0dc9) (w 0x1d4a0bfc17f0ca5 0x9ae429863d0886 0x9fe3a285bf0e79 0x1d2c31987f90e3d))) (q (q (w 0x1c2149c5f90d9a 0x9143524071868a 0x196c07986ec8533 0xace57886508543) (w 0x23ec5e483d108c1 0xbd65d2802716e2 0x5dc5be85bf148d 0x21fa17fc8cb0f8e)) (q (w 0x152c21b822701b2 0x16fc3e243178f56 0xd0e0bb87648667 0xd4e4d687fb14b1) (w 0xf241a98ab100d1 0x1bac199874d135a 0x10dc4b24363804a 0x1d0c1b2c6cf135a))))) (q (q (q (q (w 0xd8e199874d06c6 0x3cc2b288fd0eb9 0xd8c00d835300d2 0x9437585ab0496) (w 0x2b5a1b1c3330e9a 0x196456c89ad0fea 0x75c1a188f506c6 0xd0e3b283330e9a)) (q (w 0x18dc03b855f0f65 0x283c13a8a49041e 0x1b843f78725004a 0x1ea4199874d0a22) (w 0xd0c28886e10e02 0xbfe0eb82fe8667 0xa7621184370539 0xcdc1b582d10c55))) (q (q (w 0x1b3c37a85a708d6 0x2aa168c3650df2 0x54c0aa8a810046 0x34c0894343804a) (w 0x941a183ab1296 0xd0e10a88128227 0xb1c1a181130539 0x10fc3fa846506fa)) (q (w 0xd4c1b289ad05a2 0x71c0eb88cf0d9e 0x1124034429d8666 0x1be42ae85610036) (w 0x1be2168c423086e 0xc2c48b8a51079a 0xdc41f2879500ee 0x23dc234862b159e)))) (q (q (q (w 0x1bd419b82d1074a 0xa740bb87ef1032 0xccc0e380250b4e 0x18e403b836c838f) (w 0x844227429d8622 0x71e0e382fe85a3 0x9437685bb0de1 0xc2e077806485ff)) (q (w 0x1fac07b818d1299 0x1ef417f88cf00d2 0x15742b3856502a6 0x89c11480d501b2) (w 0x8a2199c219004a 0x84400743438aba 0x169412f868286c7 0x71c06a81530432))) (q (q (w 0xdb6012822701b2 0x169c2d289570331 0x6661ac8337038e 0x11dc0788441128d) (w 0x942d2856709ee 0x5dc10c81990c5e 0xd8c35b836d0d66 0x71c06c80d502a6)) (q (w 0x94114822701ba 0x2b744da40dd8666 0x3640a986b701ba 0x94199822701aa) (w 0x1bec2de870681ab 0x941a1885281bb 0x5dc12f80dc8333 0x3540cc82190b4a)))))) (q (q (q (q (q (w 0x272400d40d5838e 0xcce2d289c88333 0x1a203ec35900f9 0x1dec34343439572) (w 0x7d410a862d0226 0x1b3c4d687fb03b6 0x75c2d585a7155e 0x213421b843f038e)) (q (w 0x14a454586f483b7 0x44a1b1c5a506ca 0xd4c4d6836506fa 0x11ac1af836b06c6) (w 0x76c0e381d70d9e 0x31c0bb879a83b7 0xd4c482888686a7 0x21540e385ab0b4e))) (q (q (w 0xd4e0ed802502ee 0x189a1b1c9a50d49 0x221c0c6835300da 0x169c29780c7095a) (w 0x1cb4012817710aa 0xfca1a9c21103b6 0x6840348ad306ea 0xccc00d85670aae)) (q (w 0x5dc0bf802510aa 0xd3c1aa828701ba 0x71c108847706a6 0x5dc0ed872d01aa) (w 0x5fe0bb81db0f36 0x7220edc5330ae1 0x16ac2d380b511fe 0x7260128855031a)))) (q (q (q (w 0x5dc01284db10a9 0x2b4c4cd43538422 0xdbc2ab84b70a92 0x1a414783530392) (w 0x3540e380250ace 0x11e40bf831102ee 0x159444340d5890e 0x134a06ac17701aa)) (q (w 0x3720e4c5a70b4a 0x5dc42a85a51392 0x71c06a801b004a 0x169c2d2810c81ab) (w 0x5dc06a879a81bb 0x29641f7811281ab 0x8d42348a5706ca 0x75c2d289631306))) (q (q (w 0x4365a688310622 0x108c21b8bcb1725 0x29244188b4d021a 0x43606a817f038e) (w 0x16843fa88410981 0x43410880d5087a 0x11dc52c811286a7 0x1be21aac211046a)) (q (w 0x5fc0e3870101ba 0xdb64ab869081bb 0xdb40e489571101 0x2b7423541c98b4a) (w 0xd540e480dc86db 0x5fc18881c703ae 0x168c274810d01aa 0x8445b140dd86a6))))) (q (q (q (q (w 0x35408680dd0b3a 0x255c2ca87008393 0x1a021b7c5a5025e 0x784455836f1672) (w 0xd541b681c911f2 0x169c06e859d0d32 0x71c0eb80250b56 0x43406a817f0622)) (q (w 0x35606a836506a6 0x37638185bf0df5 0x43633b85bf0ce1 0x5fe33185bf10ad) (w 0x4ac09988030ded 0x726545813390a6 0x5fa1a9c7ef0261 0x272406e4355841e))) (q (q (w 0x18ac539827086db 0x1fbc05c86de84e3 0x1b6c25c862903fa 0x940f986eb0dda) (w 0x294408940b981aa 0x11a41fb83e50f2a 0x44c12c858c83fb 0x1fd42b084650586)) (q (w 0x15740fe84370b3e 0x44e3f78819159e 0x24a4341835315e9 0x3540eb81130d22) (w 0x2e40e383328227 0x9c20fec55d0036 0x7f406a81c70b4e 0x157400d836d0226)))) (q (q (q (w 0x2e406a81c70b4a 0x3742ae81988227 0x2e406a81c70b4a 0x2e425c81128173) (w 0x71c2d281c88173 0x35405c87d9119e 0x3560eb8a5e8173 0x20643f7839f13c9)) (q (w 0x2e42af855d1216 0x2b3c3ca851a8227 0x1aec25c87ef08d2 0x44c0ccc55d086e) (w 0x108c176411382ee 0x72610e8b1e838f 0x61a0fec5bb0cb5 0x1f7210ec21506d6))) (q (q (w 0x9045d342718226 0x9c613880b903ae 0x7aa0fec1fd0cbd 0xbfc46785650266) (w 0x9c45cb81130fb2 0x185413a42c38172 0xcfc03781de8667 0x1d6c0fa820f02e6)) (q (w 0x91412582750e32 0x6942d585a70472 0x70c0e282ff031a 0x6342d2894d1516) (w 0x4cc17f82c30fd6 0x44c13887d9119e 0x70e2b381ea80df 0x4cc03780f300d2))))))) (q (q (q (q (q (q (w 0x1f6417f8025119e 0x98c5d4406f8226 0x1bc0fe41c59466 0x44c13882c3038a) (w 0xd0a037c0b903ae 0x94023846907ce 0x1afc127833f00ee 0x115403788630fe2)) (q (w 0x28f203bc7dd0fd6 0xa1c1fa879509ea 0x11ac47b8469159e 0x1fc403b87dd008e) (w 0x1de05c806f10c6 0x2b643fa8ab31359 0x2e403b806f09e2 0x44e108847680ef))) (q (q (w 0x1c00e885b0245 0x218405e82c50096 0x28b44b0846908da 0x1bc03b825907ee) (w 0x12e12b817e803b 0xa4c2df829d0e4d 0x29e4086406f8bf2 0x157400d82210b4a)) (q (w 0x740bb81f301ba 0x5dc00e827f004a 0xd542f1806e80ef 0x1a405c81d704ea) (w 0x5dc0258561004a 0x15744858077003a 0x2e5c3cd404b8abe 0x7402588530172)))) (q (q (q (w 0x1de0eb8ba680df 0x7402588530172 0x90453b8966817b 0x214c05c84f10b4e) (w 0x12c42a8887031a 0x2f42378025003a 0xc2c580401d80de 0x1be0788af08097)) (q (w 0x2e64e8813316a9 0x24b205ec5410035 0x7400b80dd96e6 0x2e413a410d8b56) (w 0x169408687d9119e 0x16ac00e8017125a 0x16ac00e8017098e 0x2e4c082801a8173))) (q (q (w 0x20c40bf81990aba 0x80c3ee8b4d13da 0x5c01280b90416 0x19ea00ec5ab003a) (w 0x4f441c40b9825a 0x8600e8020821b 0x9436f8ae91345 0x4ce00e8b028247)) (q (w 0x28720bfc01d147d 0x7426c4199803a 0x77e01283be838b 0x21ea0f5c01d0835) (w 0x7ac31541f389aa 0x93e00e87fc83fb 0x6a12cc5690035 0x151c00d42718a92))))) (q (q (q (q (w 0xa762a2801a84ff 0x104a161c01d08bd 0x742c142ff803a 0xcfe00e857c8617) (w 0x6a1a1c01d0afd 0xe4400d43538712 0xdb600e851886ab 0x11621b7c01d0729)) (q (w 0x14cc1144389803a 0xe4600e851e8453 0x242a1cac7af0035 0x743c643978a66) (w 0xe9600e8972873f 0x21f21dfc9eb0035 0x278c00d43cd8a66 0xf8e00e88a087af))) (q (q (w 0x294a1f7c53314a1 0x14cc2f243f38a66 0x104e2998a3687ef 0x6a20dc01d15f5) (w 0x740d444418f3a 0x110e00e889e8353 0x7da224cb1d0035 0x7446641f78a66)) (q (w 0x116629984b0889f 0x6a22fc01d0b6d 0x1aac00d4463901a 0x11c600e848288cb) (w 0x239a23cc01d0901 0x14cc5d8447d803a 0x120e2998ba08903 0x114a250c5331705)))) (q (q (q (w 0x14cc11744538a66 0x129e299891c845f 0x6a258c01d0fa9 0x14cc56444bb96a2) (w 0x6860d0801a8983 0x256a263c5330ab5 0x742aa44d3803a 0xd2600e834889ab)) (q (w 0x2e321d4c5330751 0x14cc1fa44d98a66 0x136e299880a87eb 0x6a26ec53309c1) (w 0x14cc4c3401b84c6 0x138600e859a84c7 0x1e9a27ac01d12f9 0x14e227bc01d0a66))) (q (q (w 0x744f344f9803a 0x121629984848a2f 0x12fa1ecc53307b1 0x14cc20444bf8a66) (w 0xb4e00e82d28813 0x562133c53304cd 0x14cc0574159803a 0x14cc00e8558815f)) (q (w 0x14663be83ec803b 0x1e5a28dc2df0041 0x147e00280990396 0x14ce37a85050e01) (w 0x14e639e83d10e91 0x15062da8507002d 0x1bb22a2c7ad0e85 0x822a3c6eb09f6)))))) (q (q (q (q (q (w 0x7a439d45498a3a 0x153621182fe83d3 0x1c0c37d83eb0de9 0x15461f586de8a9f) (w 0x155633a815f0d21 0x148a2abc8930041 0x10fc1fd414f829e 0x148e19e82c287f7)) (q (w 0x156636d826303d5 0xf941fb455b8166 0x1ba21f2c2850502 0x24c0f843f79572) (w 0xfda0cbc197040a 0x5a437243f78232 0x199a2aec7f50cce 0x1144f6456382d2))) (q (q (w 0x199c0b38629152a 0xa0414185630dca 0x9d22aec6470aba 0x27b22b1c94315d2) (w 0x18a40b586e5008e 0x1576333855d0ac6 0x46437484af0749 0xcdc2ad83bf09d2)) (q (w 0xa4457c86ed0de2 0x1b9411a84b908d6 0x191c2ae866702d2 0x48c1fb42358ac6) (w 0x27b413a85af0d82 0x156c1f380691286 0x20a42358469066e 0x5ac32386e512fe)))) (q (q (q (w 0x8d4314866702ce 0x140401041238aba 0xe96147898c846b 0x1a0a1fbc4ad0615) (w 0x1be437d823d08e2 0x26c417f423d8cd2 0x1576495873c8973 0x2e9a2b1c0b70dfd)) (q (w 0x3a2b2ca9b16da 0x3222b3c6d504aa 0x85405a82870086 0x464278888a8193) (w 0x15a640e81a1096e 0x3ec06b866d0cd2 0x854005800702f6 0x3a42b3457182ee))) (q (q (w 0xeb421c866f0ae2 0x2c211806b0192 0xc2610a83088ae3 0x3ec27185690479) (w 0x1cf43a9856702f6 0x3a41d183ad0872 0x4242b880c902be 0x1ac10a80070846)) (q (w 0x5dc0058a2b0612 0x12dc2628a9a8ad3 0xf4457881a115be 0x3b40bd80fb09c6) (w 0xeb421c85670d16 0x32414180e90746 0x15a4549868d172a 0x5dc10a830900d6))))) (q (q (q (q (w 0x3a6003800b1456 0x5ee49f80390251 0x4a20d0c2550019 0x5ec2fe81a10082) (w 0x15a020c3a7075e 0x2d414380c90086 0x3a43468b950082 0x1065158309042a)) (q (w 0x183a02bc1a104e9 0xc32094c7e502be 0xe40648b4b0046 0x42402b806b0252) (w 0x28ac10a83090082 0x594008402381d2 0x16bc4c140118fca 0x19bc40e86688073))) (q (q (w 0x1040ad82b28083 0x12c310845d0792 0x138c08480250246 0x10dc21187f50296) (w 0x2baa020c14b0212 0x10f421f8041152a 0x1060a586210212 0x1bea02bc2a30535)) (q (w 0x41c51440c98486 0x25145318b2681d3 0x24c540844c8253 0x1640a8417b8702) (w 0x30622680c11502 0x232c04a812909ed 0x205c0bd80c1111a 0xa4454a82c70592)))) (q (q (q (w 0x10dc21e80250fea 0x59c32840c1887e 0x18aa094c6310cde 0x5460b384e30f3e) (w 0x5442b5802f03f9 0x4a426c842302ce 0x7ac3344151886e 0x10dc26c856b005e)) (q (w 0x157c33d417b82a2 0x8401788c30496 0x138c0798669016e 0x94091815102f6) (w 0x54621b80c109b2 0x138c1bd88c10c91 0x4a40a880650c7e 0x30621b84230182))) (q (q (w 0xd9c57585c109c5 0x1fd434586210cc2 0x108c21b843f0182 0x2e5434640c18082) (w 0xd4405a8a7e8253 0x2dc2c98b37008a 0xa0c14081690cd2 0x24c0bf866482a3)) (q (w 0x14840ab80b71736 0x5ee0b481070cd2 0x2fe05f81bb04e9 0x55402c8b37041e) (w 0xf0c0bd860f010e 0xf4c558417b82d2 0x1364337817b09c6 0x48c0b481511046))))))))) (q (q (q (q (q (q (q (q (w 0x1040608129004a 0x1c7c0cc874e82a3 0x215c022835706d2 0x1cf421c88230876) (w 0x1bec24080b70f3e 0x544338842309c6 0x212c3f2417b8182 0xbba0bfc3c3143e)) (q (w 0x2494225856b072e 0x54c0ab812b0126 0x5fc39e80e90a42 0x139449a80208333) (w 0x2dc33284f50e9a 0x68410481ee8343 0x172c0aa80610df6 0x5fc26c8199010e))) (q (q (w 0x4a4211815102f6 0x48a0a8c0410182 0x21720bdc02505f6 0x197c1ab86651482) (w 0x83c45280451676 0x10ec0bd8b370256 0x94432884391046 0x73427186490f3e)) (q (w 0x544329863f1326 0x10406081290846 0x194c0b386708083 0x104022cb090c66) (w 0x17c54640418182 0x231c26d815302aa 0x30637d812b0aba 0x1bec1108481163d)))) (q (q (q (w 0x95442b40c18182 0x48c060804082a3 0x21dc16a40c1804a 0x54c0a8827510ae) (w 0x30602080c10202 0x66657e816b1699 0x1dd40a782fb08b5 0x47c07c8b07027a)) (q (w 0x47e1e4812b10ee 0x2c1c04d85f90711 0x47c0a9815501f2 0x6dc10888610792) (w 0x108c13a8199007a 0x30401281230082 0x5ac315411f9456 0x9540cc414f8cd2))) (q (q (w 0x10451580c1023e 0x30421b84f68183 0x47e012812304da 0x85a0d0c211106d) (w 0x47c28681a1008e 0x11e02080c103ae 0x1f441c187d70289 0x13fc5248a61023f)) (q (w 0x198c010824109f6 0x232c2d7820b0fe6 0x10dc26c8025008e 0x20c2023c0410182) (w 0x11dc5c98b4d156a 0x13640128123008e 0x11e02080c1086e 0xa92099c133002d))))) (q (q (q (q (w 0x102023c0c1008e 0x1cf2060c04710c6 0x215a0d0c66f02be 0x8d436641b78b5e) (w 0x57c3a78481036e 0x7f62c982348377 0x7f446585af1699 0x6ee0dd86690cee)) (q (w 0x1a4c01c8235002d 0x48c23d81bb0942 0x1040608023004a 0x6ee28c88748047) (w 0x17dc16c82f90b0d 0x1dc4191801500a2 0x100c09186dd0d3a 0x5619d84ff0992))) (q (q (w 0xcf446482150c51 0x53441282c3066e 0x48c22a80150dda 0x5606f806901ea) (w 0x37c0a5849901e1 0x1bb427f81ba80a3 0x3c400a86e500a2 0x1a41d280df0296)) (q (w 0xcdc161401581be 0x2bfc3df84d880a3 0x6ee570886481eb 0x1b7a0fec4ff0e05) (w 0x1bb210bc12306ee 0x209410b424389fe 0x1c0c56a8676842f 0x1ac14087b684db)))) (q (q (q (w 0x23c0f8804d061a 0x1bec06485228503 0x2afc05b862b0606 0x22414040c9816e) (w 0xa061048093032e 0x23dc57884371161 0x2afc18183111042 0x1b6c32480cd01e6)) (q (w 0xa0406480af016e 0x16bc3f940c9819a 0x326465855f0192 0x82152c44f002d) (w 0x13f43a042b39792 0x442fe42c98e8a 0xc0e3bc80208023 0xc2634181630c91))) (q (q (w 0xd4637f85170e05 0x152a1abc8970041 0x17c5e84367844e 0xa1417083ee80bf) (w 0x2f241058356850b 0x1d32170c6fb016e 0x24b2152c0b7054a 0xda613a8357954e)) (q (w 0x1bec1528aa710ad 0xaca152c2e104ea 0x1d3c27d86fb016e 0x29a2152c74d054a) (w 0x49e09380170a16 0xace32084d30d11 0x1c2c170c0f701fd 0x9f4491811886ef)))))) (q (q (q (q (q (w 0x1324379896904f6 0x9f42c989228713 0x2bc38743a584f6 0x9ec13b83b307a2) (w 0x15ac385855f0e32 0x2be1c487130232 0xd641ea89c10e1d 0x3b435487330c96)) (q (w 0x9dc3eb81570bc2 0x147c0a68719014a 0x1a1213dc0af0462 0x9ee385827b05c2) (w 0x142413c89e102ad 0x1a1407f80ed04ee 0x1c4413d870906ee 0x1bcc1d280df015e))) (q (q (w 0x139c09589b681ff 0x3fc0f286c484f7 0x2bc388827d04ee 0xc7c35884ce81ff) (w 0x9f413c82770922 0x2bc38889690a06 0x12c20f2c0ff0e26 0x3fc389850312d2)) (q (w 0x2be0f280af0e22 0x53438889970e31 0xe9413e82770232 0x2be37980af0e2a) (w 0xa0c21b89c51555 0x2bc01286dc81ff 0x2ee2e380ba815f 0x14b20f2c0df0199)))) (q (q (q (w 0x285c1a14277816a 0xbfa13cc24b0b62 0x1b40ab427d82c6 0xc7e21b86ca85c3) (w 0x83454d8ae11115 0xb945e980750c56 0x13c42b5824d0f86 0x9c036859309b2)) (q (w 0xaa41e3434395fe 0xa0e1e684130506 0x208c3ba82b9078d 0x6c41c780c30506) (w 0x8144e781f10fce 0x1ac2b580270b26 0x93426f82e509ba 0x12020d8caff09b2))) (q (q (w 0x2192141c0230b0e 0x2f4c03a862b0362 0x1b426c84df05ca 0xb843418aff049a) (w 0x108c14141b18b26 0x107c0618a95049b 0x275400f8bd311d2 0x7c418081a3116a)) (q (w 0x2efc22284d903de 0x7e2748ba3004e 0x932061c2e50781 0x1f9c180832714de) (w 0x7c10289cf03de 0x30c5e980750c56 0x15ac26e806b0362 0x2bfc03684d90ade))))) (q (q (q (q (w 0xb8434183431772 0xc9c09f401f8b26 0x1ec41cb40c3883e 0x5c5bf82e50bc6) (w 0x164c57f84d90b62 0xb8400f813f80da 0xa1c1c28930803f 0x6c61ed827c8347)) (q (w 0x1a0c12884230902 0x41c07d841d0d66 0x2efc3f3838f01a6 0x3ee2c984d9004e) (w 0x2a542334107803e 0x171c111893a83df 0x6c2102c0af0b62 0x7ba0d8c0af14aa))) (q (q (w 0x6c437d84370d8e 0xa1c31582ad040a 0x23a44a7807500f6 0x1a0c1288bd30cd2) (w 0x1a8437e89d504c6 0x40c4888027177e 0x4c087810b0056 0x2bfc26c801f020e)) (q (w 0x1f82009c06d0b26 0x4c175813f0396 0x120200fcaff09b2 0x108c26380410972) (w 0x7c17081010866 0x164c57f84d9004e 0xe1c54440138026 0x1cf42f683e2803f)))) (q (q (q (w 0x205a015c0df0ad6 0x75c181410392be 0x1aec1178468820f 0x9cc13a410b886e) (w 0x7a42ee810f804a 0x6c60fa8390827f 0x19240f7c8a91395 0x1fcc2b1820308ee)) (q (w 0x2bdc034873b0192 0x2dc09f86db111a 0x22943f940c9804a 0x3241398205804a) (w 0x2232064c025111a 0x814111c02504e6 0x206c5528562840b 0x11dc32488a901e6))) (q (q (w 0x1a411182050fe6 0x2dc09f86db111a 0x43a064c0c9004a 0x4fe012888d0fee) (w 0x43c0f481ef00d1 0x2dc09f86490db6 0x223406481190ac6 0x95c3f940b7804a)) (q (w 0x94446810f016e 0x82064c4d5016f 0x4fe013810f816e 0x1a5a0f4c3d1073d) (w 0xc6401041ef91c6 0x13da102c0b7130a 0x2dc11b4223816e 0x10dc1a4874e845f))))))) (q (q (q (q (q (q (w 0x92c18542378846 0x4ac17d8702849b 0x142c08742578dda 0x2dc5dc802084e7) (w 0xa0e4db84e684fb 0x4ac28e82df05ca 0x1bb438182211772 0x2ee40108397004a)) (q (w 0x20405d42a9816e 0x1e4c393897b00f6 0x152c013876d046e 0x37c39b80f70042) (w 0x36420186b90196 0x1bb409d869301b6 0x2dc05782a9004a 0x1e4c192872680f7))) (q (q (w 0x9c3b688bb046e 0x36403d80210a96 0x1d7c09d869301b6 0x2dc15480250dda) (w 0x1d3c28c863880f7 0x1a4c4ec815f02ba 0x2f0416f40818cee 0x20403d851d01b6)) (q (w 0x37c5de40bb8276 0x2ec3a782ff029a 0x147416f87930846 0x36c154808100f6) (w 0x2ee08c807b8276 0x2ec03d856d04ad 0x2ee2a5810e80f7 0x108c3a780810691)))) (q (q (q (w 0x1db41aa807b083a 0x1ec35980df0e6e 0x108c1a440cb86aa 0xd5403d80db883a) (w 0x37c3a7876d0e6e 0x2e743a74257829a 0x1ec20e88c7086e 0x95a065c0cb06aa)) (q (w 0xd5403d80cb0d66 0x13543af40cb829a 0xaa605b851a84af 0xab6010856d05bd) (w 0x152215cc56b05bd 0xb8605b86a31772 0xc963b2844f0e05 0x4ca1a1c0b70aad))) (q (q (w 0xdbc3a74133816e 0x2e7a1bbc3370286 0x32c5dc800b1462 0x1ec170438786ea) (w 0x1d92170c56d0196 0xc9400b4389889e 0xe1c3514325816e 0x1c0c110807b064a)) (q (w 0x12ac3af43258196 0x6fc237848d030a 0xf24092853f0476 0x3dc1cc83b50512) (w 0xdd40658007016e 0x1a4c1c7873701a2 0x34606b807b104e 0xed41e48b6f09a1))))) (q (q (q (q (w 0xa6406841bf8e6e 0x3dc1c58375037e 0x35c03d88270d26 0x1472068c38f0e6e) (w 0x6fe04b84b305b6 0xe6414483770659 0x34421184110102 0x1a4c1c7873706ea)) (q (w 0x6fc2d680d7104e 0x23b2068c07b0716 0x34401040d7946a 0x32c3818bb90442) (w 0xc9405b80250dda 0xe22068c0250dda 0x5c03d80d10d46 0x35a0dfc0b70e06))) (q (q (w 0x2c41380a501da 0x6fc03d80d10d46 0x2dc06587030442 0x6fe2b0876c81af) (w 0x1db216dc51d021d 0x1cdc2af841d046e 0x1a8c1ec82db0ad6 0x1ec06880d70102)) (q (w 0x34417040d78196 0x32a068c0d70dda 0x95c39340d784fa 0x2dc0658bb901a2) (w 0x1ec40142378ada 0x1bb410282c284af 0x196c2688163004a 0x1d3c39b86930e4e)))) (q (q (q (w 0xb7c2af8bbc840b 0xc641db427d81a2 0x198a170c0f70586 0x18e4104827504aa) (w 0x1c9c13e82e102ca 0x8143a787370d26 0x5c0658bb904ae 0x2dc06880d7128a)) (q (w 0x5c15686ec802f 0x2dc0658bb901a2 0x5c15c80d6802f 0xc4033401781a2) (w 0x15ac39b4031815e 0x34406b82df0542 0x19c12588c280cf 0x1bb438180cb0cb6))) (q (q (w 0xb7c11b855f0eda 0x5c41d80d101ae 0x4643bc406780f6 0x32e1bd826c80f7) (w 0xb7a102c11905bd 0x1ee03d81190fae 0x9438181050dd9 0x19c3a2807b0cee)) (q (w 0x19c3a285990042 0x1c0a03dc703016e 0x2dc181410588be 0x71e1bd81c6846f) (w 0x174212bc8c30e05 0x9b618e84cb091a 0x75c13685910e05 0x1c9c1ad8335014e)))))) (q (q (q (q (q (w 0xac418e84670bd2 0x10b416783c90512 0x2bc41dc84230856 0x1c1bd884f04d2) (w 0x19dc3a287570016 0x19c52284d90042 0x2bc05b807b0d26 0x92c3f8865a800f)) (q (w 0x136401082df04ae 0x1cdc2b580b700ce 0x1c39b81bf000e 0x6fe4a281c4800f) (w 0x19c3a282b907c5 0x1a4c00380f70e6e 0x7a12bc0b700f6 0xf9c5b782290282))) (q (q (w 0x7c01783e2803f 0x3b411880670e8a 0x1cdc02582570ad6 0x1ec349800701ee) (w 0x943764007816e 0x1d4145401f800e 0x81407b8625066e 0x25fc376846b0e4e)) (q (w 0x1d143ab86b9004a 0xf9c39b83ed0c72 0x1ec34984690792 0x41203ac01f00ce) (w 0x11b43a28143040a 0x7c03a8067087a 0x4141fd837c820b 0x7c45d83b1029a)))) (q (q (q (w 0x123c44c407580ea 0x1d7c0a6876d0636 0x8406f87370232 0x2f5405b80250dda) (w 0x7c03380750cb6 0x8605b81e0803f 0x8ea03ac0b70471 0x2dc5064105816e)) (q (w 0x50e05785c68283 0x17a20f0c0af0bcd 0x2bc4174229815e 0x8e605785ea8463) (w 0xf8a001c0af0005 0x2bc45c423b816e 0x4d6057813484af 0x22620d4c0af0351))) (q (q (w 0x2bc0b94269816e 0x9b605b893c82e7 0x145a057c0af04c1 0x2dc0384261816e) (w 0x7605b801c80e3 0x93a11ac0b70469 0x2dc1a8424f816e 0xae05b802a84fb)) (q (w 0x43a05bc0b7020d 0x86411741078292 0x8be04e860c8433 0x422145c02515d1) (w 0x52c09741098296 0x4260848128825f 0x1f4a094c025044d 0x2c342b942a1804a))))) (q (q (q (q (w 0xae627f8322855b 0xc0e3bc8a990a39 0x18da192c541021d 0x2a5c0874351889e) (w 0x2c26d435b9196 0x96612c856f05ce 0x9642b7856d0b99 0x14030879684b3)) (q (w 0x96404e82e70f62 0xdde04e82e7145e 0x1004254883d145d 0x1404e83770b86) (w 0x3dc4cc400585ce 0xdde1738a2e813b 0x188c34788a30d2d 0xb8c08743878d26))) (q (q (w 0x26c0458a2a8713 0x10d4557438b86ee 0xe2c310897f0092 0xe2e1bb809b0116) (w 0x174a13fc27f009d 0x2a5c00e4391886e 0xe542b58397009e 0xe5600288cb05ce)) (q (w 0x136c08c800506b5 0xd6e17383950016 0xbd41cc82891435 0xd6c5bd8b751046) (w 0xe2c1bb809b0116 0x9641ca80690722 0xb9c2108375083e 0x2c26d842104fe)))) (q (q (q (w 0x79a045c2e7072a 0x16c03082e70fc2 0x37c2e641e78116 0x79c54b808b003a) (w 0x7aa0f3c0051196 0x4640f3427f96ea 0x11bc456893085eb 0x13d41108691009e)) (q (w 0x1ddc00288cb0942 0x16c17382590d02 0xd6e045813d0d06 0xd6c231812704fd) (w 0x4f403080050d06 0x9fe173808b03ce 0x1bac36d854103d5 0x1449883750732))) (q (q (w 0x9fc19a82890eee 0xb9c0f387b100d2 0xbd457f825900b6 0x128c02740058116) (w 0x16c0f38335000a 0x5e2002c2e70116 0x140be8005167a 0xfdc297404f864e)) (q (w 0x43a034c2c3066e 0x17416e408b89fe 0x254202ec34f09e6 0x2f6c08741799436) (w 0x966593810e83cf 0x9fe44785090b51 0x14e12f8053163d 0x193212fc56b0199)))))))) (q (q (q (q (q (q (w 0x14ba16ec72b0496 0x13a12dc27504b6 0x96a173cb4105ca 0x294316425b8416) (w 0x227414d42f58126 0xcd608b8b08864f 0x142433982810ce9 0xcd40b481170a0a)) (q (w 0x1484014829a869f 0x45c5cd87d70d86 0x2252014c335069e 0xa458480938126) (w 0x45c22a8109022e 0xcd61ae8a108053 0xd3434886870d26 0x14042868541022e))) (q (q (w 0x1ac062434d9196 0xd7410a83f108ae 0x2e6c5ce8675012a 0x14342a08169022e) (w 0xa41a688cb0a02 0x45c584845502c6 0x21ec27f860c8053 0x25612a8afc80d7)) (q (w 0x31658481130331 0x184457826708c5 0x1f5c3e88b0700c6 0x18b417a86a900c7) (w 0x13fc46586350c6e 0x18e428084fd09f6 0x66606285431612 0x19ac35480a500c5)))) (q (q (q (w 0x13fc46586730cea 0x19dc28084fd09f6 0x2c24062819902d6 0x1f5c02b40638a86) (w 0x31612088ea80af 0xc6a0ccc33b05a5 0x2822133c65b12f6 0x13c441941cb8396)) (q (w 0x20cc08742d390e2 0x1c7427f874485eb 0xd3e11089a6869b 0x23521adcb570d05) (w 0x2c2411183c31096 0x5a40148b9501be 0xe2e3e788ca86ef 0x73622a81cd1611))) (q (q (w 0x7321c8c063021d 0x19432941cd86ee 0x83e107885686ef 0x16410780bf0099) (w 0x18cc1e1808702aa 0x7341bb867102ce 0x3a4290802a809b 0x59c319817f009a)) (q (w 0xae0e683770ce2 0x13614887fb0205 0x164c08740bf8056 0x40e422862a81d3) (w 0x2baa0bfc7a3021d 0x19cc1ac829f096a 0x83e33586770cea 0x1ed41ac885f15d5))))) (q (q (q (q (w 0x83c0b3862d0c72 0x143428085410a16 0x19d2107c1d70762 0x205c06f83e5089e) (w 0x11a402380de8523 0x40c0158291008f 0xa460e68377017e 0xd420bfc4bb02fd)) (q (w 0xc4c3ca817f07ca 0x11c1ee88170ff6 0xac107829102ce 0x7341bb80bf0206) (w 0x2fe5bc810e808f 0xac234804101bd 0x40e189802a8083 0x940398317020d))) (q (q (w 0x205c42c810306be 0x11c465802b0082 0xac02686208057 0x11a2015c02b0212) (w 0x37c01583e70182 0x11e25b802a8083 0x2d344c1815f10ad 0x2e9c5cb839680e7)) (q (w 0x10402380728183 0x40e2aa874c808f 0x46004800d0021 0x10602080471455) (w 0xb52023c2fb0fcd 0x33c007847704aa 0x16c354804682cf 0x11e3e6812b0f96)))) (q (q (q (w 0x2ac49f803d0011 0x16c0808167008e 0x48c004c7cd0f96 0x37c0158041004a) (w 0x2c1c08588e4807b 0xf440a8167028a 0x1f2c02d810101be 0xf601580410f9a)) (q (w 0xf0c0b381c30fcd 0x4040128123007a 0x1f3409587cb00b6 0x43a015c02b0082) (w 0xa43d0403d8f56 0x11e12c88ca8083 0x183202dc2731195 0x7c0354007800e))) (q (q (w 0x2e440f5401f89fe 0x192427a86588157 0x4a409d89f28203 0x40c2a587ab0217) (w 0x1b0c1a1410388aa 0x40c3b281410e4a 0x19d42aa816b0c6e 0x5540ab8059023a)) (q (w 0x5ac31b8555010e 0x16633a81690cb2 0x3e42908381008d 0x40c57980590c32) (w 0x5ac31b81690cb2 0x1d92023c6750aaa 0x231c094405988c2 0x2922043c54b0f56)))))) (q (q (q (q (q (w 0x21c08740f98226 0x18429285ee810f 0x1aa43eb87d10c32 0x3e404388930292) (w 0x4b417d4087804a 0x19d404386910e02 0x37c07cc0250dd6 0xf440a687688207)) (q (w 0x1cd433a8471023b 0x1d0c04386910206 0x5fe214867482cf 0x59c1bd870105da) (w 0x1a4408187350e86 0x11c17f4167810e 0x7360cf8b3e8387 0x2a5c19b80c71491))) (q (q (w 0x11c087839f1126 0x31e46580870d22 0xca41e8820700b1 0xab40a687970ed2) (w 0x140e780c30366 0x4643ae84cd0e4a 0x954101898f0c6e 0x59c07c80471492)) (q (w 0x9408187350846 0xd9a02cc0870d22 0x31c1ba854b05ee 0x3dc2118167076a) (w 0x9437581030e6a 0x47402c80870d22 0x70c07c81030e6a 0x40c39a80f9023a)))) (q (q (q (w 0x11542b0892e80b3 0x16432c83db0ed2 0x157c223875c810f 0x43434885610e6a) (w 0x1439280590cb2 0xd8402f84da818f 0x1d943ae820b0232 0x21c02383eb0192)) (q (w 0x17e00287250016 0x17c07cc2190a95 0x1cd407987690496 0x9437580590cb2) (w 0xcdc25688dc80bf 0x2934161830b0eca 0x92c02f856b0eba 0x1bac02380c70ed2))) (q (q (w 0x21c02c8659004a 0x1d94230863680bf 0x31e023820b0412 0x157c00e81770a39) (w 0x1a43b24103829a 0x31c3ae87bb00d3 0x1bac02c86590496 0x21c0818769004a)) (q (w 0x1a4208ec56b008e 0x107409d8701069e 0x164088865882cf 0x1a42088c0250dd6) (w 0x1c0441f834f013e 0x10740b38619033e 0x1cd402f811106ea 0x40c3b48119023a))))) (q (q (q (q (w 0x9437580590cb2 0x17e04380470a9a 0x1a2088c1cf1201 0x17c3ae80c712e2) (w 0x21c023811d0e6a 0x196408187690496 0x17e01286eb00b2 0x1d0c023817f05fd)) (q (w 0xf6c479405f80be 0x17c02c892f0cb2 0x157c54b405f88aa 0x17c4658393021e) (w 0x21e57f80de80d3 0x8a43038553021d 0x232c2b58a96818f 0x3cc39a805f021e))) (q (q (w 0x16432c80250dd6 0x1bac0798735010e 0x21e02c8659004a 0xb0a079c24b01f1) (w 0x69418580c7056a 0x92c02f88cb1492 0x1da404380f307b6 0x1bac02c865900d2)) (q (w 0x10bc3aa8047004a 0xf6c17f86750862 0x16432c80690ed2 0xc741cc4059808e) (w 0x1d24395837b081e 0x74c545405f89b2 0x21e114860080d3 0x1284063c5350c09)))) (q (q (w 0x2c5c37140f384c6 0x123c13440f98d02 0x2dec08741038636 0xc6c245874a823b) (w 0x92c08c830b04d2 0x3e601280f882cf 0x26f20bfc28f0635 0x67e1f5865b172e)) (q (w 0x1c7a01bc0370df1 0x1e1c39e41a58192 0xf4427d87688367 0x162437441c3977a) (w 0x7ae250810e839f 0x2ef43b184fd08bd 0x20787a2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1769933346462318598),(2,14698537099),(3,72543850833281343355224119),(4,64986182987380432120471607),(6,1376395),(7,1376403),(8,8264898036630495035425),(9,118205755318287),(10,581898013867880926772034002967),(11,1080984317696565360),(13,8892389113149185663090),(14,15704416366),(15,72543851139528318314733647),(16,495421800352890894),(17,121506639011873),(18,183),(19,2039931),(20,61029405171737),(21,1761313),(22,69521130766660912129826958),(23,126458938499183),(24,9135277370663953366342554496281125236300079833102),(25,36573252854964684002082833),(26,14352192947974392348747),(27,65890700357031791423864854),(28,96217871884318),(29,100067303481398),(30,15705260142),(32,8265069147571167174681),(34,123155504037921),(35,128649974784033),(36,1013431426891784399),(37,1013393482733314071),(38,15101255825),(39,8670960626971927199878),(40,114905475383328),(41,67074169126923),(43,8671010159968610672778),(44,15704342625),(45,11677941863),(46,132506923425997),(47,41210489944693556327586635847702077471),(49,79172287078433),(50,123709487775768),(51,131956093378672),(52,549471593420922906),(53,8855364977177434046575),(55,529893348768790960947879149655),(56,614087780985137541250898649135),(57,123156577894433),(58,30790016876566),(59,132506923581487),(61,131952066846832),(62,132506252337328),(64,1080984317696278561),(65,4464621025927757422624),(67,1598832848935682120),(68,1058442681200550027),(69,8188207183),(71,1040428282691068039),(73,96218408804497),(74,101715094405136),(78,4243142982560062423071),(85,981884781707354166),(86,927837191354318991),(87,14315123814493300858897),(88,1058466322848145555),(89,119309226336310),(90,132505379938449),(91,131956831371311),(92,1116958682245226523),(93,15704932462),(94,16443531378),(95,128658297176186),(96,1085496714490880115),(97,990912328102035594),(98,15772237992),(99,37178933583177474428362777),(100,8188125263),(101,8854955130916893843543),(102,1753174),(104,1080984320984899696),(106,1058470170803126319),(107,1080984316958081134),(109,66196436950032774905651232),(110,16174678191),(111,1761394),(112,9150670557277314531480),(113,1085496717980942542),(114,4538407992325849735185),(115,4169428079254035619857),(116,7718420539),(117,7969948287086235893896),(120,963870386419859479),(121,55011954517602202005725209),(122,977394932284088435),(124,65892286885123364909137945),(125,7932780071114136051827),(127,1085496717913841865),(128,1053925883876073496),(129,4464612022027037368345),(130,30239925518358),(131,131957100494970),(132,123155906756641),(133,14698307743),(134,120408268595339),(135,999534),(136,579426366801016678840536531119),(137,16174620825),(138,896279553872953431),(140,1892466),(142,128655075164214),(143,8670987648019935387807),(144,1013423726216216609),(145,12214255649),(147,783713204232380446),(148,1466514),(151,14629986331),(152,927828394320977935),(153,131955221184634),(154,15089702383366206349318),(155,11745304721),(159,2039918),(160,67077793390671),(161,1841990940500246534),(163,92361191579665),(164,131957100494959),(166,2039922),(167,79171347234849),(168,123157718704224),(172,62567150477271541508997142),(179,554633711812183748441698394137),(184,10994736881380184383498),(185,247605841542286926641138581510),(187,2040049),(188,72846267097939997529555142),(189,63225878290458),(190,124804368777350),(191,4464575984433388511257),(192,92918531571846),(193,194620672491619),(195,132506252345520),(196,1099010266179010769),(199,8633760840166997958711),(200,10847144907794660253702),(201,990912328639283339),(203,1040427732532715665),(204,542281209981985938386473713678),(205,134156191015117),(206,1062978716488294539),(207,581901639538458569992799780888),(208,1008926169338486815),(209,986406529585987784),(210,1008919574416777312),(212,36574212369414083708551240),(214,69521499557409053551149089),(216,797199263834374224),(217,1008926169741123611),(218,16644374648),(219,123157047615584),(220,1080917242319331386),(221,15637799054),(223,8855364963977723764767),(225,5030631863654896800303048160911447),(226,67077591719967),(227,8153978844570387439647),(228,549502380417654810),(229,1062978719373975691),(230,8634116671821191397511),(231,1035941176207597622),(232,15704875146),(234,8670956121173276352647),(237,1117019165787865203),(238,123709756735695),(239,74961887282252950509854774),(240,1787984033285242952),(241,7600878292668978028559),(242,933974),(243,126457662619706),(244,4464548962835691208735),(245,86869137014814),(246,579425459663898571157869510815),(247,74959230424131299029811230),(249,62265066808017147323080719),(251,1117016417344102515),(254,131948845064250),(255,1085491220087267537),(256,277328793864097632646026559522),(258,131955220693103),(259,41210936217157394273736474641675509819),(265,132503030603834),(267,74962256262186367517638710),(269,1085495068646301872),(270,16175079569),(273,14630674542),(274,11289920815357093109778),(275,12215279762),(276,1824012830304206920),(277,614090803521191651587400187934),(278,1085496717511106767),(279,72543186917134474973069424),(280,1747451636638908488),(281,1085494517279613073),(282,8188207151),(283,131956831797370),(284,1837523629186318408),(285,7718420571),(286,8265123247398994255930),(287,79173092532240),(288,1859752),(289,1080963973576777782),(294,544992735422504985),(295,126457662619695),(296,83571139043352),(297,1376423),(299,18279035125075792116923005412951261254),(301,9150670542431558426776),(303,1892438),(304,8188207207),(305,100063813460022),(306,549471593488007194),(307,594280739692353545168791199799),(308,544983387358937113),(309,614090803299515423445540855840),(310,508933149326360590),(311,252231818252902422),(312,1099002567986659442),(315,1085497266796888209),(316,37178933583186820277149718),(317,71032730740493125799075890),(318,131956831371322),(319,1035941174596984859),(320,8671010142375350829201),(321,71032730740474979629285402),(322,8670960626972396986483),(325,11879456822),(329,594280740356679555341418758231),(330,98531328466168114862940166),(332,833213763510747167),(333,7637740263871517638790),(334,134705409843314),(336,963857741633405062),(337,1058472919918043271),(338,15705309280),(340,131956832059514),(345,64683361205110428108324894),(348,508950743660150798),(349,69520835334965726346870798),(351,7416487435122425118868),(352,1058466323519627465),(353,53332220182560),(356,1080990369036755034),(357,1058459725174530187),(358,136905372737755),(360,16175169705),(361,1067466371988578334),(363,262473514573395310948597170186),(364,12175328519691929477130),(365,131957100691578),(366,9150512885651294593079),(367,131956832059503),(368,274852008419498889359955066911),(369,128654806835287),(371,1058466873409667279),(372,1058466322848080019),(374,414381199000559647),(375,8670987648019868237962),(376,990912328638906514),(377,436899196600541213),(378,1080977170870779934),(379,990912328639078547),(381,63225878470682),(383,53332488683552),(384,15906463915),(385,8855473100956516835439),(386,36574175471421786570547247),(387,1058442130371051659),(388,711652310518284321),(389,66527433523256),(390,792713258540810376),(391,409872651033993247),(394,302090920856209824533436432410),(395,128657961435259),(397,544983388365709337),(399,129207717552343),(400,495439944778072078),(401,495439944778039310),(402,11677941867),(403,62568368277671416878448778),(405,123709823770769),(407,131957099716666),(408,72845455409661261185933454),(409,792696760295677974),(410,132506923425937),(412,544988886527975456),(415,66528238960728),(418,8486511180284925698087),(420,544988887400505376),(422,1080983771161682010),(423,4464630012234143359001),(425,120410819158130),(426,120410684416114),(427,128655277031599),(429,86867928629281),(432,96768768565387),(433,792681366864412703),(434,16175079643),(436,15704916143),(438,508967238281003088),(439,53332488618016),(441,14630740088),(446,123709622419609),(449,1058470171138973835),(451,614090803520939415919313412126),(452,128654806728791),(453,12349218862),(454,129207784169611),(456,79173025275937),(459,15436898419),(460,391858252256043039),(463,436897547735531551),(468,1103505618529640563),(469,14631002247),(474,48384350765078),(475,48384350666774),(477,132506923622627),(479,129757473316978),(482,896316391606640786),(487,436896997912944662),(491,129757070663794),(495,1022377595532795942),(496,119311441690777),(500,14631108731),(501,508960090113040416),(505,8670983144970533838963),(506,1058469622054068339),(508,8486479672687237652682),(510,1035924132234158225),(516,9150670557277448773747),(517,549489738181656602),(518,549489738181591066),(519,4501415426636164587551),(521,1117022464725688435),(522,8892371083905390207145),(523,1053962173397459034),(525,436899747497443360),(544,986400482003206258),(545,544999332425170969),(548,62676055351319),(552,123709488226508),(553,71032472508604538705469555),(556,8302021239149329752179),(558,123709555286161),(560,508960090112655377),(562,927828392308236318),(569,194621209395299),(570,8486466127797655748697),(572,8121000024),(574,508963937799495697),(576,123153557643360),(577,11275296883),(578,119861129666661),(586,3837386685927263756335),(588,132506252435609),(590,981884777949028379),(592,86869673926686),(595,9150593984532468097113),(601,1058466322848104590),(603,11342651537),(606,9187564032779678744752),(607,1013430326507036787),(608,1117025213840203891),(609,8264929567876005888033),(611,123709890191475),(620,14630740083),(621,8080637785666051260531),(622,13758324851),(624,711635818246692894),(625,14362001441),(629,1085485721589465289),(630,396364601467789343),(631,131956831748207),(636,74961887327304886346448928),(647,117572168528153037779877934),(649,1099010816001925296),(650,123159932805178),(652,123709756219537),(654,131957100691567),(655,8671005642625087955083),(656,113810125013137),(658,62569253788949747051257990),(659,132506923434153),(660,981897979068268571),(661,8855419053355559501905),(664,544965794031984665),(665,128656685785146),(668,9150593986729276547159),(672,11677851755),(673,86871083065377),(674,1080992568060010586),(675,1080992565644091446),(677,15704932475),(679,8855446074952719482912),(680,62266394833956322886991904),(684,100063276548150),(685,119309226369078),(690,132506923630766),(697,128654673043622),(698,132506923507916),(699,4464621033075723927632),(704,463901001410535466),(706,1053962723153666195),(707,508960090381475872),(727,11745435801),(732,132506923376816),(737,8486466158039661658246),(738,14315123789751604543522),(740,680106771759169623),(747,14905428604010761609222),(748,3350823),(749,3186987),(751,3186995),(753,1058470171944542382),(761,1085491220020134095),(764,1080987069696835665),(767,1035908187906162790),(772,508960090381090833),(774,1080944184179867760),(776,1116972981198831736),(778,833229156942012438),(779,8006404891980710993951),(781,508960089509019662),(782,414381198463688735),(783,8855364983771751915550),(784,86871620321313),(786,396364600662482975),(817,16107503728),(831,113810125045905),(847,716154810164428846),(849,1058466323049865370),(850,391843957598208031),(852,113810125037703),(854,950327147246575638),(858,9150670554528199868616),(861,15101288656),(862,7600743172038122463310),(867,1058469622188810455),(871,16175079631),(872,1058466322848489614),(902,11879702663),(927,123159933050976),(953,8671005660219421368459),(956,131956831797359),(959,9150621011627119288416),(961,1040445326933483655),(964,10671538315),(965,1053955574717079606),(967,8855473062466563088465),(968,8855148803293056737310),(977,119856432111632),(978,8265069173412978876431),(981,15705260155),(991,1058466323519627468),(992,123709823869082),(993,132506923581642),(996,132506252411087),(1000,113811198828698),(1003,113811198828691),(1007,8855364983772758269967),(1009,134156593750236),(1010,1008886590141939808),(1011,80273610948666),(1012,123709890977992),(1014,15101264079),(1015,16711950543),(1016,15101190297),(1023,927825091356794911),(1024,96217938968711),(1026,8486322008206566809616),(1028,1058469622188753101),(1031,126457662529583),(1032,9150670557827942711496),(1034,96217938993287),(1038,4243165518152532975647),(1039,936862535235526801),(1041,14832853192),(1042,9150593984536427307062),(1046,941318849084186656),(1048,1376314),(1050,1058442130840871051),(1052,96217939001483),(1055,1053938531213467790),(1056,132506252378321),(1060,5866749241205663326232),(1064,8302030243598126940214),(1067,15033761888),(1068,1013423729370587295),(1072,995414277253963912),(1073,15100747921),(1074,11745427598),(1077,4058495388490882342926),(1078,1080992564033478686),(1079,1035941174596984862),(1080,1053955573106466846),(1081,614090803521236687583271567416),(1085,927821796849270862),(1089,4280162589091381600311),(1092,355810761995763743),(1093,9150670557827942449320),(1095,126454441230363),(1097,131957100232815),(1099,1053965469784858720),(1107,495447091603677254),(1108,1117010365533331514),(1109,8486484158686758821927),(1113,932356186829086879),(1114,968387732895285383),(1119,1401000),(1121,517946396499173398),(1122,544988887132012576),(1123,120407194804371),(1124,132506923434160),(1125,1425454),(1128,8670956116771941236871),(1132,15101264077),(1133,1117016417008984216),(1135,119855022301212),(1137,544988887064903712),(1143,116004383023174),(1147,15101296841),(1148,15839469781),(1152,8597218666330316988586),(1153,1040428282691272873),(1155,1035919732711039073),(1158,113810125013127),(1160,1058466322848465038),(1161,72846488503903778604712080),(1164,66196437157192309309825038),(1168,4243161012903638130719),(1174,11812593832),(1176,120410617757896),(1180,132506923171921),(1184,15705366651),(1186,131955220668463),(1188,644071377401937999),(1191,129207314784410),(1193,1058466322915647686),(1196,553991138517336086),(1198,98416895156362),(1200,123709555024025),(1203,132506990739625),(1207,11879702670),(1208,4464621029226963460152),(1210,64987548258139110620332170),(1211,131956831281210),(1215,123709823770777),(1216,129207784562893),(1217,11275583518),(1220,132506856054950),(1221,5608467799828595482657),(1224,8043492068451037167649),(1226,16174743697),(1230,8486515704233438339277),(1232,1908905),(1235,544965794837291033),(1236,252231819058208790),(1238,16175079640),(1241,15637807273),(1244,134156258123976),(1249,4058499894839288782865),(1251,549489186278031391),(1254,8080646800015084404883),(1256,101716571013289),(1258,10604470407),(1259,132506722099345),(1261,16174612526),(1263,132506923573452),(1268,680096875953184838),(1270,12215189558),(1271,132506923622574),(1272,517964540790104090),(1276,819708464737247286),(1277,74962293209726507833524424),(1292,1058466322848006215),(1295,120407194738827),(1297,8265082710607321956496),(1298,941312800562167822),(1299,132506990485703),(1301,123155906691105),(1305,9150670557277851328681),(1309,788210208669253766),(1317,1085496717980950733),(1318,4464621029226963197977),(1325,129207784661197),(1326,132506923573449),(1328,13825802318),(1329,1085496718383653076),(1330,132506721845329),(1337,1080943079298834479),(1338,8486430115490425069607),(1347,1040445877025063113),(1349,67074169061402),(1352,123708950847630),(1357,132506923630768),(1358,1008923974476701785),(1360,96768768532615),(1363,128655277023401),(1365,1085491220020134100),(1366,9187491979034602586227),(1367,123709018439833),(1368,4243161012903638130713),(1371,8043744286519219970071),(1372,463918595744325646),(1373,1058466322915647630),(1374,128658296397882),(1375,1116976276444995642),(1376,1117015863091470423),(1378,9150404799260976144438),(1381,128658296397852),(1384,986380138286637190),(1385,1117015867252736089),(1386,436899197137412125),(1391,127004197142558),(1393,3800466176732373311510),(1395,8855364996965891448886),(1398,8301989711201145569448),(1400,517963990832963606),(1401,87421443252359),(1407,15704481907),(1410,123159933419613),(1411,5387097863744826122273),(1412,83572548182049),(1413,1053939081573154954),(1416,1008885483583037465),(1418,15436415078),(1419,4464630029828476887065),(1420,9150620988537844391975),(1427,128656685785135),(1429,9150688561780017922200),(1433,1058470171944280203),(1437,96217939001489),(1441,8892389113150192607367),(1447,1013430326574809241),(1450,94016431939610),(1454,1085496718316142761),(1461,4464575989931483717654),(1462,16175095985),(1466,128653464657950),(1468,128658297176175),(1469,128655075270710),(1471,927828388549615631),(1472,126458467934310),(1474,119857371635742),(1475,1080990369439408224),(1479,119856968982552),(1480,119858982248502),(1483,132506923622569),(1484,1117015867252867161),(1485,927825092632231969),(1489,126452092526694),(1491,132506923581614),(1497,1058466322847604819),(1499,119860592861262),(1500,131949650665584),(1502,9150666047630171045977),(1503,136347697217651),(1505,1117015867252219962),(1507,36574175502956331019206735),(1508,128657893843040),(1511,1117024664419237999),(1513,113257952993358),(1514,131956026073200),(1517,126457662529594),(1518,1053968767246000158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2260909 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7a107c5030dd5 0x17c383421987d6 0x9665e1854e80bf 0x48a008c00f0021) (w 0x7044e34273837e 0x1bb427e86e88383 0x93e12788ca8523 0x1d3a11ec23d0e0d)) (q (w 0x9da130c74b04c2 0x5436f420d841a 0xd24395401581ee 0x187c0f7429f8b0e) (w 0xab619e88e283df 0x180a15ac6f10c52 0x1d6a0a1c4730286 0x88c08c42d588f2))) (q (q (w 0xc7626089de8627 0xb3c19b81150659 0x4561bd830f0586 0x1d3a187c42313e1) (w 0x2f0a045c71f0116 0x238c06643298ad6 0x1a942bc8882865b 0x15ac06683439242)) (q (w 0x28c11743518442 0x84c5ae8830845f 0x14602882e68427 0xd9e116882305cd) (w 0x1461e8842300a1 0x43c121c2430dbd 0x1fa40248a8686ef 0x1c1c1a486fa8703)))) (q (q (q (w 0xd2414f876c8727 0x1da427d876c853f 0xe962118392872b 0x52c1da837505e2) (w 0xea40c486ba85e3 0x43a0c4c43706ca 0x145420643a7862e 0x68a1d4c6f9025e)) (q (w 0x83c37441a389d6 0x3345de88ee841f 0x244445a89310512 0x344117860d0da2) (w 0x43a1d6c2e5000a 0x13a41b643af8902 0xece3df87ec8763 0x6a1dccabd021d))) (q (q (w 0x16e4220401b9466 0xa745d343c1929e 0x210451184190fc6 0x16e446482771046) (w 0x2aea13bc4f107ae 0x37c0668015045a 0xf445b582188787 0xf1e0368a188433)) (q (w 0xeca028c0510691 0x3dc0f243cd933a 0xf6602880cc87a7 0xefc55543db81be) (w 0x1ad21f1c02f07bb 0xf8c4208a63058e 0x5e2163c4f1077e 0x13c41b3822d144e))))) (q (q (q (q (w 0x18420bcc2e501be 0x1a8c25983550146 0x2e0408743e3800a 0xfb6431864887cb) (w 0x13c429383d70169 0x66c14e8a5a816b 0x6e437a419b9012 0x4d609a82388373)) (q (w 0x17d4191828d03c1 0x244a0f0c61b05b2 0x192211cc4f114b6 0x1c1c08781f7018e) (w 0xc4c2b580cd01d2 0x11a422e87e8818f 0x940638558851b 0xebc063c13f0232))) (q (q (w 0x67c09b823e853b 0x3345e182ad01e6 0x1c1c0a580250ad6 0x84c11f40f395fe) (w 0x67e57f81b9067a 0xb3c11880350185 0xc842118431085e 0x2dfc19c819f06de)) (q (w 0x163c33480f31196 0x3a437e8707021e 0x100c063814b053a 0x2f4c08740358626) (w 0x1645e44035806a 0x8412e8104818f 0x4fc01a81188043 0x3ce22c83b2806b)))) (q (q (q (w 0x67e087848115fe 0x43c5df805115fd 0x15ac0668035033e 0xd608c813f0446) (w 0xdd421182f70a95 0x13b41c9805105e2 0x67e383845501ee 0xcdc297849f0ae5)) (q (w 0x151c2a0820b0586 0x9441280350dd6 0x1bc4066805108aa 0x8a42eb4213804a) (w 0xde4157801905fa 0xb541db82c305fe 0x26240e14229876a 0x16428385410452))) (q (q (w 0x70e0c28455019a 0x8c61da8bb305fd 0x14fc09583750d45 0x178c0ec846f04ca) (w 0x2ba11fc5ad1196 0x2be1b786090a1e 0x108c05781370c79 0x8fc0eb8783009e)) (q (w 0x1d6c1188ac10796 0x70c26482e500a2 0x121c352809d034e 0x3dc22a8311006a) (w 0x2be1098221019a 0x9405981dd0dc9 0x63e0c787688387 0x13ec0e68989000d)))))) (q (q (q (q (q (w 0x11645a7818f0a82 0x1a9404e8185000a 0xa9406681c30442 0xbea0c7c035015e) (w 0xed41ba84210256 0x9ec21041dd81ee 0x14f429d837508de 0x772109c2e50b5a)) (q (w 0x88435287530af2 0x1e0c02782130702 0xb94110809d047e 0xd405781c3031e) (w 0xcfa057c119019a 0x61425681050a6e 0x238c19b85730a5e 0x1b6c1e880f7076a))) (q (q (w 0x1504197820b004a 0x1bea0c7c0350e02 0x82c0c781c380fa 0xd4380832f0a82) (w 0xe043df8468831f 0xb9402886fb07e6 0x1c1c08c80cd031e 0xd8a057c56b015e)) (q (w 0x4d4132418f8416 0x7640c582af05fa 0x2741db88c50692 0x3dc2d683b506f2) (w 0x1b7c39583d10442 0x9428687210d4e 0xa9c20a89ec826b 0x82c15a8233011e)))) (q (q (q (w 0x115401286df042e 0x2740d382288317 0x121c11080f71352 0x77601a80af026a) (w 0x7741e880b905f5 0xd409a88cb0316 0xb8205cc0cd015e 0x2e437a86db1786)) (q (w 0x2bc01a802508aa 0x1a410040b9819a 0xcc1bf83190062 0x13fc2d683b5076e) (w 0x191c562812d0a1a 0x4b40e4849901e2 0x78c31486ed0cce 0x1bc4372828d09fe))) (q (q (w 0x2cc36f86e70d3a 0x3342d6814b004a 0x12641a7864c8063 0x14344a2872b0e3e) (w 0x1c7c27f874e8067 0x1754029800280d3 0x5bc00c81a70322 0x26a41bf809d076e)) (q (w 0x16b411080f7076a 0x7dc32d40038066 0x1932029c76d07aa 0x13fc39583d503ee) (w 0x1caa029c06900a6 0x63c02941358d7a 0x88401988cb0006 0x110a001c0cd0062))))) (q (q (q (q (w 0x3dc1da89a90a6e 0x126455f86490496 0x1b6c37d84ff0e06 0x2e400187070dea) (w 0x2bc01a8487004a 0x7f437a4003819a 0x4642b580028063 0xce03681588007)) (q (w 0x1b6c41281150dc5 0x14e0668455004a 0x14c057c12f05f5 0xca401b40b98006) (w 0x33402980f70172 0x4642b584550006 0x12744fc8314806f 0x16b401286df0dc6))) (q (q (w 0xc01b80af006a 0x15ac22a823c806f 0x464001814b006e 0x3340e3897e806f) (w 0x1db41a7856b0cb6 0x1d3c37687450e06 0x140401b8003004a 0x332029c0351196)) (q (w 0x12742b585f3061e 0x9405986e50dc6 0x269c3f88100815f 0x225c38087690442) (w 0x27bc2a088cb0b5a 0xc01b8053015e 0x191a029c119006a 0x15ac06680f90fe2)))) (q (q (q (w 0x2be01286f10dca 0x151419783510729 0x1fc41a786508173 0x21a07cc7490e7a) (w 0x11fc0c182f9073a 0x14fc20782ed0562 0x3e41bd89210732 0x16b4243825f0442)) (q (w 0xdc05780b90992 0x21e01a80030296 0x25fc211812f0815 0x2e458b86488173) (w 0x1bec2b580cd06f6 0x16b404387070df2 0x21e01a8003006e 0x2bc17d86cf0365))) (q (q (w 0x21c0a58003006e 0xdc043820b0386 0x17a029c11900a6 0x97c02fc2210686) (w 0x90c001834d010f 0xc401a8053004a 0x1cf2057c053006a 0xd401286e5010e)) (q (w 0x21e02980370006 0xd401280b31359 0x105a059c087015e 0xc01a805f063a) (w 0x2cc04380af00a6 0xc74299400384be 0xd405780030df6 0x157c08c8053006e))))))) (q (q (q (q (q (q (w 0xd6449801c8007 0x52c01bc35b0df5 0x17e01580f280a7 0x114a029c0e900a5) (w 0x1d3c30680630122 0x17c029850101a2 0xd44658003000a 0x21e5de8af0806b)) (q (w 0x25fc31c81610cb5 0x207421180870656 0x88c28087030e8a 0x9409180f7006a) (w 0x232c001802b09c6 0x82400840358abe 0xa008c2750406 0x34451d405380a6))) (q (q (w 0x18c023809709f6 0x21e00282a5039a 0xb943c18023009d 0xc0a58053010e) (w 0x17c0c44023806a 0x42011c0030046 0xac271814b0532 0x13e01281230442)) (q (w 0x1bec184813700c5 0xc0a58223009e 0x2a42027c023006a 0x1fc44c84053812e) (w 0x185c271405f8296 0x11a2043c1230056 0x138c043c087038e 0x19a2048c0250056)))) (q (q (q (w 0x2ce31580af82ba 0x2cc011809100bd 0xc027803500a6 0x48c2c981be8047) (w 0xd60118003004a 0x13e001814b006e 0x59418481370c55 0xc0a580e90df6)) (q (w 0x5c27f866a80bf 0x824047808900d6 0x1a40a4806302be 0x8c001814b00be) (w 0x232a00bc04f1196 0x5ea027c04f00be 0x13c018834d0272 0x5e0118003002e))) (q (q (w 0x8c001802504e5 0x7dc0ad8250809f 0x13c26c805f8cd2 0xd601a80170006) (w 0x48c01a8027037d 0xd60118003004a 0x23c044801f0ffd 0x13e0a482090a32)) (q (w 0x22623588f706e1 0xac1f9804f086e 0xd446580e90292 0xd60118003002e) (w 0x138c01a80870699 0x5c07480250056 0x43a01ac0030046 0xd40188223097e))))) (q (q (q (q (w 0x225a00bc023002e 0x254a011c541008e 0x28ac1ae89d70936 0x3a4011814b0bc6) (w 0x2a2a01ac0170006 0x19aa023c09d03b2 0x143401a871f02be 0xd600180e91196)) (q (w 0x164c015804709c5 0x232c09780250246 0xd601a800301d2 0x52c01a86150021) (w 0x138c012812301ee 0x52c01b80030056 0x82c19940358006 0xbea01bc50d1196))) (q (q (w 0xdc1b286cf0a52 0x48c07b814b01d2 0xc01584e3004a 0x19a201bc035002e) (w 0x88c24c864902b6 0xc01b8017006a 0x2cc10a807c808f 0x61c1b5862a809f)) (q (w 0x1434465820b015e 0xdc023804f0dea 0xe0018017006a 0x46200bc597018d) (w 0x941d340038006 0xde02c874c806b 0x11e0fd81f902e5 0x16600b800305b5)))) (q (q (q (w 0x2982043c5af1629 0x52c447408f8b5e 0x8bc25940918006 0x13f416f82c900ce) (w 0x4ac09c8091021e 0xa0a033c0590006 0x24617283970442 0x2440a683db179d)) (q (w 0x94001829105be 0x9417d82908123 0x276001810f00ce 0x25c0d484890f1d) (w 0x5642138425055e 0x3dc1a48625073e 0x2f3c06f80cd040e 0x244164809d029a))) (q (q (w 0x43c16f8b870522 0x164001802500ce 0x229c1ce825680cf 0xcec14783cf07d6) (w 0x2463ad872b053e 0x170c211809704d5 0xb941f189d50186 0x52c3b18091000a)) (q (w 0x24606684c90006 0x1c8c1cd84af0351 0xd244ac8341068e 0xf4402888e30432) (w 0x33401385ad0122 0x2dac39340918006 0x2443af876d075a 0xc06f80cd01ee)))))) (q (q (q (q (q (w 0x207c3d14091804e 0xa2419b852b0696 0x33429c8625073e 0x9c0488bd501be) (w 0xedc0db8a9c8123 0xb14092409d851e 0xa24329824512a6 0xb0431281670616)) (q (w 0x95412084de815f 0xb141b6812509d2 0x54415f40b9866e 0x2bc54e80b912a6) (w 0xba41aa86a3019e 0xb0436880a30fca 0x1417280c31046 0x33407b809d0e3e))) (q (q (w 0x1cf43a9877f01be 0x52c048874b0e9e 0x24601385ad0006 0x3340288ae703d1) (w 0x1b9437180df0de2 0x164c01385990122 0x19e02c802500ce 0x50a023c0470b01)) (q (w 0x19c11b409182ea 0x164c1e9409d8006 0x1c8402340a3813a 0x1e43ef825d0e46) (w 0x84082808500fe 0x2be2c980de808f 0x11c58c821914e9 0xf1c01040478296)))) (q (q (q (w 0x11bc3b18b19092e 0x33402385e300a2 0x9c3bc88cb015e 0x1e410f8090808f) (w 0x84082849300fe 0x1d3c1a2877f00f3 0x1e203fc5930e96 0x2f541b988ab095e)) (q (w 0x28c03f80471702 0x232c02c84c9004a 0x164c00180670ef2 0x11e04e8599004e) (w 0x33441280510aa1 0x1bb45c886f101be 0x164c01380470dca 0x11e02c8025013a))) (q (q (w 0x11c01281c50245 0x244401681f080cf 0xb7c104809705ca 0x164001806700c6) (w 0xc11b80470056 0xc32016c00304c2 0x5ec0a68bcf120e 0xc0c04b813903e2)) (q (w 0xb7c3bc82c90412 0xac001806700c6 0x712016c02d008e 0x48c001802d170e) (w 0x422016c025008e 0x824008892d04aa 0x19ca033c14b1456 0x234415540798006))))) (q (q (q (q (w 0x68403fc6d11222 0x8403680850cd6 0x52c0af8079031a 0xac27180f70006) (w 0x232c2d680250246 0x11c016859900ce 0x1fc3d2407980b2 0x1cfc1a2802100da)) (q (w 0x16b403388cb00f2 0x138c09180f7005a 0x9402c80470056 0x43a016c0030296) (w 0xbec001812d1596 0x166107810e808f 0x11e0018025008e 0x5340888a6509f1))) (q (q (w 0x43c2818b7901be 0x82c01b8003004a 0xcc2023c047005a 0xc9203cc35d012e) (w 0x9fa023c037008e 0x68a03fc0030296 0x8e2048ca4b05ca 0xb400183970416)) (q (w 0x107c1d184bc813b 0x24417286a303b6 0x82c0128a4b013a 0xc1cb812b005a) (w 0x24403c827e8123 0x82c0a58025025e 0x43c0018047005a 0x4bc02883e28123)))) (q (q (q (w 0x53406f80cd00fe 0x11c095810f0122 0x2a6c5aa89008123 0xc0128091013b) (w 0x246016820b008e 0x38a051c2e50f85 0x76a05cc003072e 0x2e9a063c02502ee)) (q (w 0x11c048802d072e 0x34606f80cf8006 0x3a6028814d0ec5 0x1d8c1a484290ce5) (w 0x3340748741029a 0x43c407850b01a2 0x232c0238003019e 0x4b433840918122))) (q (q (w 0x82c04e40cf8122 0xb40678003004a 0x2443a5805b008e 0xd5c00840478006) (w 0x43a048c14b0416 0x11c01680910046 0x1e4064864c8123 0x24b40d684c304aa)) (q (w 0x940a5820b0022 0x18c19a880e813b 0x24404e88cb021e 0x11c016800302c6) (w 0x2c4403c81a48123 0x1d2c012820b013a 0x11c048874b00b6 0x52023c02d0006)))))))) (q (q (q (q (q (q (q (w 0x3dc55b86f100a2 0x37c0668027004a 0x9c49c84f880b7 0xf044ea80a880f3) (w 0xf5c0ce81bb041a 0x82c0a584f11536 0xdcc5b58bb68123 0x24606f80cd0122)) (q (w 0xdcc278882d0a59 0x16c03c809102f2 0xc10580df019a 0x11c00b85990b26) (w 0x164c02d4079805a 0x214010405b8b32 0x16b45c88bb71156 0x2db413b40858b32))) (q (q (w 0x9404280a9974e 0x232c02d85930006 0xb4023801700f2 0x14e401980208193) (w 0x3340bc8b911156 0x232c02d80c901be 0x16b4001802500f2 0x5c2cc80270b26)) (q (w 0x8e2019c02d008e 0x82c1068513017a 0xf0a02dc4f107ae 0x1e9410a8021015a) (w 0x16c4658277068a 0x94372873f02f2 0x164c2d680030296 0x1e60168047002e)))) (q (q (q (w 0x19e03c80670065 0x21413b82151455 0x3dc2c980030296 0xcc091802b09c6) (w 0x19c465802500f2 0x19e0168047002e 0x1e8a056c59302f1 0x59403380ad066a)) (q (w 0x11c00b80790066 0xee4016c003005a 0xb413e40338006 0xb422440478006) (w 0x334028823c80cf 0x2f6c0a680df0e0e 0x1bec001814b021e 0x265203cc033005a))) (q (q (w 0x232c0c68075048a 0x3dc3158047013a 0xac271816502c6 0x1b6c00186ff00f2) (w 0x1e601686fb004a 0xb43e182cf0751 0x11c0018079072e 0x1e41cb80a30066)) (q (w 0x43c0238bdb0066 0x2732019c003005a 0x208c3f380f5052e 0xb9406181d51302) (w 0x11e1cb84d90706 0x33402381d501f5 0xe5c26c838300a2 0x11e01387070296))))) (q (q (q (q (w 0x11c1ed80df0479 0x9c38386fb0296 0x11e001802d0066 0xa1c3f3803f01d5) (w 0x296c1de838f070a 0x13640098b330332 0x293432485ad072e 0x1c1c38180470dea)) (q (w 0xc37f8033004e 0x3dc06680ed0df6 0x1124012802d0db6 0xec426f403f805a) (w 0x76c009861b059e 0x16b437d8025072e 0x1bfc25780470dea 0xcc01387070006))) (q (q (w 0x2f0c5714051805a 0xfc02880df019a 0x1bec02386f50372 0x9c00186ff0e06) (w 0x36a01fc02d0066 0x89c066835501b2 0x1eac57f854b01be 0x1c1c37d8025007e)) (q (w 0xfe0168033004e 0x29cc143804301d5 0x9b41f0838f070a 0x178c37a84dd0332) (w 0x1bec1cb84d90026 0x63401987030b5a 0xc37f803f1196 0x192407b80cd01da)))) (q (q (q (w 0xb401286db01de 0x1362021c02d0892 0x178a028c3970bc6 0x10141c9407987be) (w 0x37c0668bc3076a 0x16b402880790df2 0x1bfc465818d004e 0x15420381e080f3)) (q (w 0x21ac30d839d05f2 0x6e45bf858707d6 0x132402180790dea 0x16b437d86fd0296) (w 0x9c3838703095e 0xfc465818d0066 0xb437f80250db6 0xe9420e403f8006))) (q (q (w 0x89c066835501b2 0x1eac57f854b01be 0x9c012802d007e 0x2dac37a403f8066) (w 0x52c1ad803e8087 0x19a01fc02d0df6 0xc019804700a2 0x1d42bd88c480a3)) (q (w 0x270c0fa852f066e 0x1e425689d70c56 0x11c465818d00a2 0x9436d80030dfe) (w 0x9c38385ad0df6 0x11e01f802d0066 0x82c11c84b71115 0xe5c26c84f1174e)))))) (q (q (q (q (q (w 0x3bc3248449004e 0xcc01286db0006 0x1460168047007e 0x4c1678a251191) (w 0x2e9c06387c30416 0x19e37a85ad072e 0x14437d80910dfd 0xcc01f804700ce)) (q (w 0x89203ac003005a 0x177c08281710002 0x91c12485c50bb6 0x2224137886b03a6) (w 0x1d4465818d16fe 0x11c37a805100ce 0x1bfc35086fd0296 0x16b401286db0006))) (q (q (w 0xb401980270e0e 0x10a000c4c9007e 0x59407b862b066a 0x1bfc000802b09c6) (w 0x1bec01286db0006 0xb401980270e0e 0x67c37d4001807e 0x37c06680271786)) (q (w 0x40198aff0f56 0x10c012802d0db6 0x9c38386fb0dfe 0x2bfc06f80cd01ee) (w 0x1b6c00180010066 0x1bec1ad8025005a 0x37a000c14b005a 0x3341f38469098e)))) (q (q (q (w 0x1b6c00080f70096 0x13741d9402d804a 0x37c1e6403389b2 0x1924454824c807f) (w 0x9436d80df0fe2 0x1bfc0138707095e 0x25dc381810f0066 0x942019c0010006)) (q (w 0x426c81f704f2 0x9c38380250db6 0x16bc418402d805a 0x1c1c18d86488087) (w 0x16bc1f44047819a 0xa3c02180468097 0xc37f80df019a 0x10e01380250db6))) (q (q (w 0x222429883ed14e5 0xb402188cb031a 0x1c1c25780330dea 0x25dc381810f004e) (w 0xc01286ff0db6 0x1b1c0ed402d8002 0x9417287ed155a 0x43a019c0030002)) (q (w 0x13bc08740478522 0x2f3a028c0030b5e 0x1942b0810f134e 0xc02882210002) (w 0xac416b4051805a 0x121417c8055073a 0x103c176839904ca 0x43c164892106f6))))) (q (q (q (q (w 0x88402880cd025e 0xc188802d0992 0xc01280470066 0x3c2019c003046e) (w 0x40a580250fe2 0x1563f8800080a3 0x19627e81030cb5 0xa540c885d90be1)) (q (w 0xc2c00c82b70356 0x9a4125831b0236 0x2f3c032865708ea 0x15402380cd021e) (w 0x75c06f814d00a2 0xcc1888003004a 0x3c40248aae8033 0x9406f80c3133a))) (q (q (w 0x52c00080050006 0xc00c8236808f 0x79200cc0030552 0xb940234015802a) (w 0x2ada00ac025002a 0x56012801501be 0xb42c98003007d 0xb201fc0010032)) (q (w 0x2022023c019015e 0x11a404483c90d5a 0x3340008519086e 0x166400a803f008e) (w 0xfe00c802d0b26 0x2574024c4d704e1 0x26e41a981930832 0x11a447b8b2b07fe)))) (q (q (q (w 0x14621b88db0f82 0x11c01f80558296 0x640168593004e 0xf540f2403f8002) (w 0x43f88b8f049a 0xb40128b910b26 0xc5c08373095e 0x11e00c803f17aa)) (q (w 0xf543d18863171d 0x33414783b701ca 0xdcc0238bb7015e 0x5401f8b8117aa) (w 0xb400c85930b32 0x86a00ac0010006 0x117415e80a70416 0xb9c21a87e90f7e))) (q (q (w 0x145a18abb12a6 0x40f3801986b2 0xb600a80030296 0x43c03f82fb039d) (w 0x640018025005a 0x660a58001002a 0xb6087814d058d 0x5400080030032)) (q (w 0xbc2ba85f28033 0x4001805d021e 0x6405c402f802a 0xb200cc015005e) (w 0x6400a80010006 0x2f4c00989188033 0x72c0638975066e 0x10243e184670766))))))) (q (q (q (q (q (q (w 0x13742788ba701fe 0xc1cb84d9098e 0x9c2d680150002 0x1b3c00040138032) (w 0xf72017c015005b 0x37c21b84f101c2 0x9c00a80010932 0x90201fc0130032)) (q (w 0xbc01f80e30036 0x6401380150002 0xcc15440138026 0xb340ed40158006) (w 0x94009802b0002 0xb407180150006 0x560018397002a 0x43c3bc80530241))) (q (q (w 0xc00080130296 0xb3c30e89908033 0xfe455782150846 0x1f2403e804f08d6) (w 0xf3400c835900ba 0xac00080030296 0x51c04a40198026 0xb1431088610b5e)) (q (w 0x11b423488d906e2 0x64154402f8296 0xc044b340338006 0x6f44e883530832) (w 0x9d4496884103fe 0x1264012820b04b6 0x71201fc001059a 0xcc01f88cb101e)))) (q (q (q (w 0x9400981230006 0x264200ac019002a 0x24b408989d10382 0x52c10580b304ea) (w 0x4c019821d002a 0xc00c824f0002 0x5402186f4802b 0x52c28c80508033)) (q (w 0xac1e684bf004e 0x5400180010026 0x18840cd837c8067 0x52c25f8033005e) (w 0x4c01583cd002a 0x17a017c0030002 0x9c00980010b26 0x1540004033802a))) (q (q (w 0x5401380130056 0x39c31540338066 0x19ca01fc6ff0dea 0x84402818d02ba) (w 0x14640988081007e 0xf3401788cb0066 0x3dc00180010296 0x4c091802b09c6)) (q (w 0x8600a85ad004a 0x2e3c2cc815b0cdd 0x4c02988630032 0x66000801509b2) (w 0x1e8c059815d11bd 0x6600a80130032 0x1fc44318085007d 0x232c0c68269171e))))) (q (q (q (q (w 0x2e045ea83730032 0x3dc00080030042 0x4c091802b09c6 0x2009c015004a) (w 0x27ea00cc01306ca 0x13642788a5d077e 0x400180130032 0xb6a009c015004e)) (q (w 0x4c0008015862e 0x200cc003004a 0x62000cb79006a 0x4c0018001005a) (w 0x25c1048b0a8003 0xe2c0d788648007 0x75c04b820903e2 0xc553800c8027))) (q (q (w 0xa6a001c8cb0716 0x1f5c45983c501fa 0x6618888cb0d3e 0x243405083c51221) (w 0x178c058817d0d52 0x94172801903ae 0x20fa00cc0050806 0x1f4405287d7064e)) (q (w 0x1f5c28f81448043 0x464012802d8fa2 0x7b40308020805f 0x147c14d40338fa2) (w 0x12841ed40358fae 0x9c0008b750d2e 0x64085854a8087 0x11c021868c808f)))) (q (q (q (w 0x34c0a240438002 0x37c290867f0ee6 0x2e1426c87ab0232 0x11843d1404f8002) (w 0x37c06683d1009e 0x10c1b9873f09b2 0x15944d0824080a7 0x2f5402ac02f174e)) (q (w 0x13643d58b8500a6 0x1a5a021c0010086 0x1a3c2af856b07b2 0x4346869309fa) (w 0x13c4513895280a7 0x43c029822d06ce 0x240c49640538086 0x21b42a0820b03a2))) (q (q (w 0x4029803717ba 0x14e0028043021e 0x1760108541006d 0x10c08780530032) (w 0x16bc5824053800a 0x1e441e882b30836 0x15ac0098697019a 0x140434788cb0abe)) (q (w 0x1a2c346869309fa 0x82c06e405f8002 0xe5a033cba700cb 0x49a03ac0670776) (w 0x402f807500ca 0x17e0298043021e 0x82c13a8aa71305 0x17c01b886d0a82)))))) (q (q (q (q (q (w 0x17e0008043021e 0x1961cb811f0ef1 0xa8c03085250595 0x1d1202bc7d100ae) (w 0x232c280874f0196 0x1942b580cd00ae 0xbc3bc4061804a 0x10c08780610232)) (q (w 0x152017c05f00a6 0x17c029802f00ea 0x2644b78360805f 0xdc02e85411072) (w 0x17c021810f005e 0x82c5508156805f 0x10e01280a5006a 0x14e16f800103d5))) (q (q (w 0x35c30688150cb5 0x17601782a880ab 0x232c01f80090199 0x94424185af096e) (w 0x2e8c5dc8bbf149a 0x14c02e80270b26 0xbc16f83af005e 0x241cb80668013)) (q (w 0x425082f48013 0x14e40a8610807f 0x2f4c5dc84a707d5 0x1762b5855f021e) (w 0x1e24400813b00d5 0x17e4a288cb02a6 0x80c386800f00d5 0x9140c28275106a)))) (q (q (q (w 0x232c11088c3020a 0xc402f80ed128a 0xbc004803f00ba 0x3c03483ae801f) (w 0x904033400f805e 0xbac26d4031972e 0x3a005c00b027a 0x19aa007c0090062)) (q (w 0xdec03d84ff15aa 0x27c0a28154807f 0x1764a288cb00d6 0x1741c684a51069) (w 0xd344a288cb007e 0x33400081ef0446 0x22c2b5855f04b2 0xbc004800f09b2))) (q (q (w 0x21ec28689da801f 0xc4007403f8302 0xbc08340098012 0xda2007c00915fe) (w 0x742a0805d8416 0x260078009006e 0x430f80df0659 0x3c09f8696801f)) (q (w 0x24017868d08ca 0x16c054400f8002 0x3c2708b85003b 0x43438adf0d1e) (w 0x21ca007c009005e 0x298202dc08f05ba 0x9a4316864d096e 0x16c4658a7508c2))))) (q (q (q (q (w 0x1cac06f80cd07a2 0x99a02dc0250e4e 0x17e450f860d15e6 0xf44041807b0586) (w 0x3c02d80df019a 0x15da02fc02f0012 0x12bc06f80cd07a2 0x17c5ea8b810676)) (q (w 0xbc004810f00b6 0x14e28f805280bf 0x39c31e84b71731 0x2b4c46380531196) (w 0xcec06f80cd0586 0x17c3b1876d06e6 0x3c087805b004a 0x215a007c02f0012))) (q (q (w 0x16e0db8293096e 0xa3c02d831b0ca5 0x1c7c3a980df019a 0x24017800f0e96) (w 0x3e0048119027e 0x7407182d10481 0xbc007801d89e2 0xbc102400f8012)) (q (w 0xbc00e8009001e 0x1384347400f8012 0x17e0008b750d0e 0x17c2c281290175) (w 0x2de401e811916f2 0xbc004800f0232 0x3e5c2810e8013 0xdda02fc0250075)))) (q (q (q (w 0x940048263005e 0xb0c0a6882480c3 0x18401286e501be 0x2401786e515ce) (w 0x3041204061804a 0x1a0400e805f174e 0xbc03080250002 0x1e2c08e40618012)) (q (w 0xbc0048061004a 0xbe5ee810e8013 0x1fb432083c90499 0x7aa030c0010fe2) (w 0x4349868f09fa 0xe601c88ca80cf 0x188c06f80cd01ce 0x1ae000868f10c6))) (q (q (w 0x1ac00780df00a1 0x13f4030868700ce 0x1a5c349868f095e 0x1a3c27e83a70002) (w 0x14600080250d26 0x940ed831f0445 0xb7c00c806480c3 0x37c030c05100c2)) (q (w 0x2e3c134837280cf 0x334087818d00d7 0x1fc401688cb07ca 0x19c02880250032) (w 0xe84024841880eb 0xdf41438b2b11f2 0x1f0409d819b044e 0x9421b846911ee))))))))) (q (q (q (q (q (q (w 0x12e02588ca8093 0x2f545db87a301ce 0x1d40668863021e 0x14403080670092) (w 0x19c02483e500f3 0x1ee004806100a2 0x2edc5c7817f06e5 0xf9403ec0cd021e)) (q (w 0x19c03a804900f6 0x19e004806100a2 0xb7c3bc80190059 0x24028802500ce) (w 0x560048025002a 0x5401387ef0551 0x82446540158012 0x5541d582a0805b))) (q (q (w 0x15d41af881080cf 0x1ee27889ad14ba 0x1ec18b86cf017d 0x5dc00a8009004a) (w 0xb4c0874015802a 0x11a414284130766 0x42508437063e 0xf2403780cc80ff)) (q (w 0x943f887ed0ad6 0x1a2c17a800115be 0x456f84a100fe 0x232c11a800680df) (w 0x19c02b809b0142 0x6426c80250fe2 0x4ca03fc56b0232 0x10dc0fb80890502)))) (q (q (q (w 0x15ac1f9807f097e 0x3417740818232 0xfd44b08241117e 0x212409a8ab0801b) (w 0xc1c04f8007003e 0x88c1a689451196 0x15ac066800d00ce 0x1e040807f0232)) (q (w 0x3608c80810445 0x1de200fc1951195 0x294465407f83ae 0x20e0eb88928103) (w 0x232a042c8151195 0x25bc4654089925a 0x23e0eb8aec8117 0x232a048caa11195))) (q (q (w 0x16bc46540959676 0xee01d88ca812f 0xa4a04cc3fd1195 0x75c2b2409b83ae) (w 0x27e0cb88ca813b 0x302050c51f1195 0x216446540a383ae 0x17e02f88ca814b)) (q (w 0x8a02ec05d1195 0x14c465402383ae 0x24e04988ca80a7 0x232a010c0211195) (w 0x1544654035806a 0xce01988ca80ab 0x232a008c0111195 0x10c46540138026))))) (q (q (q (q (w 0x15e02b88ca8087 0x232a043c0871195 0xac27140a7821a 0x150c25b80c48153) (w 0x434682e50212 0x125401c40ad8012 0x2a405686870212 0x1a3c34b8693095e)) (q (w 0x1982056c0090002 0x11bc06a82cf05e6 0xe1c11584930ee6 0x25c41228011031a) (w 0x13f425780ad0d16 0x1a3c341802b0d26 0x2a4000868d0d2e 0x28c05a40118012))) (q (q (w 0x4242a180730072 0x44000868d0012 0x21bc00980628023 0x3a009c68f0a16) (w 0x1a3400480130022 0x4c087400f8002 0x1a34004800f004e 0xc515400f8002)) (q (w 0x3c00b802e8007 0x242007c0010d06 0x20401a81570116 0x4e0078011804a) (w 0x1bec087804f029d 0x2400c801300fe 0x2dc0094017801e 0x18c40b5866e8027)))) (q (q (q (w 0x4c39f8599009e 0x3c0048019002e 0x2b4400f80888027 0x5e04a8093005a) (w 0x7e04a80990289 0x15425781b10111 0x45c4638053012e 0x17e401280a105be)) (q (w 0x5c0228087002e 0x5b40258b8e805b 0xb400f873f0f46 0x2401280a10552) (w 0x183200fc013001e 0x12dc5308611060a 0xb650f88c715e6 0xbe09d89e902a5))) (q (q (w 0x262c04689e902ad 0x2a45cd828f005e 0xb45698071143e 0x24054802b004a) (w 0x5ac335402d801e 0x183201ac62d005f 0x55a025c1f30572 0xa3c02580fd1292)) (q (w 0xd646380a9006a 0x1b455c802f0575 0x2a401a813d02aa 0xb42fc809b008a) (w 0x4c00780090152 0x2bcc2ff402d803e 0x19ca017ca1f118e 0x19ca01ac65702d2)))))) (q (q (q (q (q (w 0xd4017863502d6 0x3c004802d0e96 0x29842578bc6805b 0x12dc5cc81b50cc6) (w 0x24054802b00b6 0x1ac154402f85be 0x39c3d14035831a 0xbc1548bb717aa)) (q (w 0xbe00480a9006a 0x1d7c5c081410e45 0x7c016802f0e96 0x8444d940138026) (w 0x10c03b809d0482 0xac01281db003a 0x4e009800f0012 0x5dc0a68065021d))) (q (q (w 0x4c013800f0032 0x4c01381770552 0xcc00280208027 0x4a417182da800b) (w 0x1402e80a90b0a 0x240078013004a 0x2c240428b06803b 0x2de400e803c803f)) (q (w 0x4c012800f000a 0x76023810e800b 0x742c281290711 0x3c00280370a0e) (w 0xf400480a90026 0x4c01b80050a0e 0xa401c8640800b 0x24000868d021e)))) (q (q (q (w 0x27c1298092801f 0x2c24463801e8027 0xc402b8068803b 0x140098063004a) (w 0x3e007810f0012 0x120405380170039 0x46400784d90942 0x3e00280090002)) (q (w 0x43c000800310e1 0x3c00289410012 0xc00983908007 0x240078941054a) (w 0x8d43494003800a 0x2b7c25080030062 0x43a007c001000a 0x3c5ba80030046))) (q (q (w 0xfa007c0090002 0x193403188c715e6 0x143402089450e3e 0x231c57987e68027) (w 0x53c334816904a2 0x4c08785930902 0x2401580190016 0x3c00281190006)) (q (w 0x1408c82230017 0x18c2e485208027 0x25143a2874f177a 0x2c00480a90056) (w 0x140400780050232 0x1401880030026 0x43a005c0050abe 0x2c01180370b1e))))) (q (q (q (q (w 0x12001c0090006 0x22001c0030232 0xe00180250246 0x1fbc367806f00e9) (w 0x3403a40058006 0x1400187ef0d9e 0x160018025074e 0x26001807b00a1)) (q (w 0xc4005c06f0005 0x1f2004c13f0012 0x1240878b8100f2 0x24002800300c2) (w 0xc03d80150056 0x14018800c800b 0xe9c09f80030012 0x2a002c003004a))) (q (q (w 0x21b427e868f0abe 0x2600280010d26 0x24001800700c1 0x11443f88066800f) (w 0x5240c480a50102 0x2400280070106 0x1fc00840078006 0x1a005c2df0a3a)) (q (w 0x2400581190abe 0x1ec0014007800a 0x260038031000e 0x2e00186cf000d) (w 0x240058b2700b9 0x1c0bb8007000a 0xa4400c80aa800b 0x9400086810db6)))) (q (q (q (w 0xa2c13a4007800a 0x18a4431804d03be 0x17c00386df08fa 0x1bc437686e9095e) (w 0x1401280010d02 0x156c4d640078006 0x2601280050006 0xefc408808f1115)) (q (w 0xec278801b14ba 0x434080070012 0x1e01280050006 0x140038b7b00b1) (w 0xa4409f8007804a 0x1c0bb8025000a 0x140411d86e2800f 0x156c234805f086e))) (q (w 0x1c37680250232 0x9400080050d02 0x144442840018006 0x156c234846d0002) (w 0x9400380030232 0xa 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h80 h94 h95 h96 h97 h114 h123 h125 h126 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u166 := (R Z3679 u216 216)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have good : Claims4 f s2260909 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z1204 u32 32),Z2274,Z3773⟩,⟨Z318,(R u98 Z1735 98),(R u34 (R u18 Z2557 18) 34),Z3964⟩,⟨Z545,(R Z1929 u166 166),(R u63 Z2815 63),(R Z4060 u93 93)⟩,⟨(R u82 Z901 82),Z2088,(R (R Z3094 u59 59) u188 188),(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z118 65),Z1248,(R (R Z2328 u111 111) u125 125),(R Z3896 u78 78)⟩,⟨Z344,Z1790,Z2630,(R Z3985 u93 93)⟩,⟨(R Z613 u80 80),(R Z1982 u167 167),Z2897,Z4106⟩,⟨Z964,(R u98 Z2145 98),(R u126 (R u94 Z3223 94) 126),Z964⟩⟩,⟨⟨Z184,(R u123 Z1387 123),(R u63 Z2385 63),Z3919⟩,⟨(R Z401 u80 80),(R u98 Z1836 98),Z2692,Z4017⟩,⟨(R (R Z667 u78 78) u93 93),Z2025,(R u123 Z2940 123),Z4127⟩,⟨Z1023,(R u123 Z2210 123),Z3317,Z1023⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1470 u30 30) u157 157),(R Z2460 u176 176),(R Z3940 u78 78)⟩,⟨Z459,Z1886,(R (R Z2748 u119 119) u125 125),Z4039⟩,⟨Z782,Z2052,(R u127 (R u123 Z3050 123) 127),Z4155⟩,⟨(R Z1155 u151 151),Z2253,Z3613,(R Z1155 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1216 96),(R Z2297 u173 173),Z3813⟩,⟨Z329,Z1746,Z2600,Z3970⟩,⟨Z555,(R u98 Z1942 98),(R u63 Z2823 63),Z4079⟩,⟨Z926,Z2096,Z3111,Z926⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1283 u90 90) u93 93),Z2333,Z3901⟩,⟨Z348,(R Z1795 u97 97),(R u123 Z2640 123),Z3994⟩,⟨(R Z617 u80 80),Z1988,(R (R Z2906 u119 119) u128 128),Z4111⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),(R u63 Z3235 63),(R u18 Z985 18)⟩⟩,⟨⟨(R Z188 u66 66),Z1403,(R u63 Z2394 63),(R Z3924 u93 93)⟩,⟨(R Z405 u80 80),(R u98 Z1840 98),Z2700,Z4023⟩,⟨(R (R Z695 u30 30) u142 142),Z2029,(R Z2963 u125 125),Z4131⟩,⟨Z1048,Z2223,Z3328,Z1048⟩⟩,⟨⟨Z261,(R u63 Z1568 63),(R (R (R Z2484 u80 80) u111 111) u128 128),(R (R Z3945 u78 78) u93 93)⟩,⟨Z489,Z1894,Z2753,Z4044⟩,⟨Z790,Z2056,(R u127 (R u123 Z3057 123) 127),Z4160⟩,⟨(R Z1176 u95 95),Z2257,Z3639,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u96 Z1226 96),Z2307,Z3824⟩,⟨Z333,Z1764,(R (R Z2615 u59 59) u179 179),Z3976⟩,⟨Z561,Z1958,Z2859,Z4091⟩,⟨Z940,Z2109,(R u63 Z3136 63),Z940⟩⟩,⟨⟨Z146,Z1341,Z2344,Z3908⟩,⟨Z353,(R u34 Z1801 34),Z2656,Z3998⟩,⟨Z625,(R (R Z2008 u111 111) u119 119),(R Z2911 u128 128),Z4116⟩,⟨(R u82 Z999 82),Z2170,(R u63 Z3240 63),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u96 Z1426 96),(R u63 Z2401 63),Z3930⟩,⟨(R u65 Z441 65),Z1854,(R Z2722 u181 181),Z4028⟩,⟨(R (R Z772 u80 80) u111 111),Z2041,(R Z2990 u62 62),Z4138⟩,⟨(R (R Z1074 u86 86) u93 93),Z2229,Z3495,(R (R Z1074 u86 86) u93 93)⟩⟩,⟨⟨Z307,(R u63 Z1573 63),Z2499,(R Z3952 u78 78)⟩,⟨Z519,(R Z1901 u97 97),(R u126 Z2781 126),Z4048⟩,⟨(R u18 (R u1 Z836 1) 18),Z2060,(R u123 Z3068 123),(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2265,Z3651,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1235,(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨Z340,Z1778,(R u123 Z2622 123),Z3981⟩,⟨(R Z588 u140 140),Z1964,(R Z2880 u184 184),Z4099⟩,⟨Z951,(R u34 Z2119 34),(R u63 Z3140 63),Z951⟩⟩,⟨⟨Z172,(R (R Z1366 u59 59) u155 155),(R u126 Z2361 126),Z3914⟩,⟨Z385,(R u98 Z1826 98),Z2679,Z4009⟩,⟨Z634,Z2016,(R (R Z2933 u59 59) u185 185),Z4121⟩,⟨(R u82 Z1009 82),(R (R Z2196 u59 59) u171 171),(R (R u63 (R Z3247 u59 59) 63) u191 191),(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u96 Z1439 96),(R Z2456 u176 176),Z3935⟩,⟨(R u65 Z449 65),Z1877,Z2733,Z4032⟩,⟨(R (R Z776 u95 95) u111 111),Z2045,(R u126 Z3003 126),Z4147⟩,⟨Z1142,Z2240,Z3506,Z1142⟩⟩,⟨⟨Z314,(R u34 (R u1 Z1666 1) 34),(R (R Z2537 u97 97) u114 114),(R Z3958 u78 78)⟩,⟨Z539,(R u34 Z1910 34),(R (R Z2802 u86 86) u114 114),(R Z4055 u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2067,Z3087,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1186,Z2269,Z3697,Z1186⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u96 Z1213 96),Z2276,Z3774⟩,⟨Z319,(R u98 Z1736 98),(R u34 (R u18 Z2560 18) 34),(R Z3965 u93 93)⟩,⟨Z547,(R u98 Z1932 98),(R u63 Z2817 63),(R Z4061 u93 93)⟩,⟨(R (R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90) u114 114),Z2089,(R (R Z3096 u59 59) u188 188),(R (R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z125 65),Z1251,Z2329,Z3897⟩,⟨Z345,Z1791,(R u123 Z2634 123),(R Z3986 u93 93)⟩,⟨(R Z614 u80 80),(R Z1983 u167 167),Z2898,Z4108⟩,⟨Z967,(R u98 Z2148 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z967⟩⟩,⟨⟨Z185,(R Z1388 u95 95),(R u63 Z2388 63),Z3921⟩,⟨Z402,(R u98 Z1837 98),Z2693,(R Z4018 u93 93)⟩,⟨(R (R Z668 u78 78) u93 93),Z2026,(R u123 Z2941 123),Z4128⟩,⟨Z1025,(R u123 Z2212 123),Z3318,Z1025⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1471 u30 30) u157 157),(R Z2461 u176 176),(R Z3942 u78 78)⟩,⟨Z460,Z1887,(R Z2749 u119 119),Z4040⟩,⟨Z784,Z2053,(R u127 (R u123 Z3051 123) 127),Z4156⟩,⟨Z1156,Z2254,Z3632,Z1156⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u96 Z1217 96),(R Z2299 u173 173),Z3818⟩,⟨Z330,Z1751,Z2604,Z3971⟩,⟨Z556,(R u98 Z1943 98),(R u63 Z2824 63),Z4081⟩,⟨Z934,Z2097,Z3117,Z934⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1286 u90 90) u93 93),Z2336,(R Z3902 u93 93)⟩,⟨Z349,(R Z1796 u97 97),(R Z2643 u119 119),Z3995⟩,⟨Z618,Z1997,(R (R Z2907 u119 119) u128 128),Z4112⟩,⟨(R u18 Z986 18),(R u98 Z2158 98),(R u63 Z3236 63),(R u18 Z986 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1404,(R u63 Z2396 63),Z3926⟩,⟨Z406,(R u98 Z1841 98),Z2712,Z4024⟩,⟨Z724,Z2031,Z2965,Z4135⟩,⟨Z1065,Z2224,Z3359,Z1065⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R u63 Z1569 63),(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z3949 u78 78)⟩,⟨(R (R (R Z510 u66 66) u78 78) u90 90),Z1898,Z2763,Z4045⟩,⟨Z792,Z2057,(R u127 (R u123 Z3061 123) 127),Z4162⟩,⟨(R (R Z1177 u95 95) u119 119),Z2258,Z3641,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨Z88,Z1227,Z2309,Z3847⟩,⟨Z334,Z1768,(R (R Z2616 u59 59) u179 179),Z3977⟩,⟨Z562,Z1959,Z2865,Z4093⟩,⟨Z948,(R Z2114 u97 97),(R u63 Z3137 63),Z948⟩⟩,⟨⟨Z158,Z1343,Z2356,Z3909⟩,⟨(R Z376 u136 136),(R u34 Z1802 34),Z2665,Z4000⟩,⟨Z628,(R (R Z2009 u111 111) u119 119),Z2912,Z4118⟩,⟨(R u82 Z1000 82),(R (R Z2191 u59 59) u171 171),(R u63 Z3244 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u96 Z1427 96),(R u63 Z2402 63),Z3931⟩,⟨(R u65 Z443 65),Z1866,(R Z2724 u181 181),Z4029⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2042,(R Z2991 u62 62),Z4139⟩,⟨(R u18 Z1077 18),Z2230,Z3496,(R u18 Z1077 18)⟩⟩,⟨⟨Z308,(R u96 (R u94 Z1643 94) 96),Z2511,(R Z3955 u78 78)⟩,⟨Z522,(R Z1903 u97 97),Z2782,(R Z4051 u93 93)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2063,Z3071,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2266,Z3661,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1236,(R Z2324 u111 111),Z3866⟩,⟨Z341,Z1779,Z2623,Z3982⟩,⟨(R Z590 u140 140),Z1965,(R Z2881 u184 184),Z4103⟩,⟨Z960,(R u34 Z2122 34),(R u126 Z3220 126),Z960⟩⟩,⟨⟨Z173,(R (R Z1367 u59 59) u155 155),(R u126 Z2363 126),Z3915⟩,⟨Z386,(R u98 Z1827 98),Z2680,Z4010⟩,⟨Z657,Z2019,(R (R Z2934 u59 59) u185 185),Z4122⟩,⟨(R u82 Z1010 82),Z2198,(R u63 Z3269 63),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1444 u90 90),(R Z2457 u176 176),Z3936⟩,⟨(R u65 Z450 65),Z1880,Z2736,(R Z4034 u93 93)⟩,⟨Z778,Z2046,(R (R Z3015 u90 90) u114 114),Z4149⟩,⟨(R Z1151 u151 151),Z2242,Z3517,(R Z1151 u151 151)⟩⟩,⟨⟨Z315,(R u34 (R u1 Z1668 1) 34),(R (R Z2538 u97 97) u114 114),(R Z3959 u78 78)⟩,⟨Z542,(R u34 Z1912 34),(R u63 Z2808 63),(R Z4056 u93 93)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2076,Z3091,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1189,Z2270,Z3706,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1214,Z2282,Z3794⟩,⟨Z320,(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3967⟩,⟨Z550,(R u98 Z1936 98),(R u63 Z2820 63),(R Z4062 u93 93)⟩,⟨Z917,Z2091,(R u123 Z3100 123),Z917⟩⟩,⟨⟨(R u65 Z126 65),Z1260,Z2330,Z3899⟩,⟨Z346,(R Z1793 u97 97),(R u123 Z2635 123),Z3991⟩,⟨Z615,(R Z1984 u167 167),Z2901,Z4109⟩,⟨Z970,(R u98 Z2151 98),(R u63 Z3232 63),Z970⟩⟩,⟨⟨Z186,Z1394,(R u63 Z2390 63),Z3922⟩,⟨(R Z403 u80 80),(R u98 Z1838 98),(R Z2697 u114 114),Z4020⟩,⟨(R (R Z669 u78 78) u93 93),Z2027,Z2946,Z4129⟩,⟨Z1037,(R u123 Z2216 123),Z3319,Z1037⟩⟩,⟨⟨(R u65 Z239 65),(R Z1473 u157 157),Z2472,(R Z3943 u78 78)⟩,⟨Z471,Z1892,(R (R Z2750 u119 119) u125 125),Z4041⟩,⟨Z786,Z2054,(R u127 (R u123 Z3055 123) 127),Z4158⟩,⟨Z1158,Z2255,Z3633,Z1158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1218,(R Z2300 u173 173),Z3820⟩,⟨Z331,Z1752,Z2606,Z3972⟩,⟨Z557,(R u98 Z1944 98),(R u63 Z2826 63),Z4083⟩,⟨Z935,Z2102,(R Z3123 u128 128),Z935⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),Z2338,Z3906⟩,⟨Z350,Z1799,Z2647,Z3996⟩,⟨Z621,(R (R Z2005 u111 111) u119 119),(R (R Z2909 u119 119) u128 128),Z4114⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),(R u63 Z3238 63),(R u82 Z997 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1414,(R u63 Z2398 63),Z3928⟩,⟨(R u65 Z434 65),Z1850,Z2713,Z4025⟩,⟨Z739,Z2039,Z2968,Z4136⟩,⟨(R (R Z1070 u86 86) u93 93),Z2226,Z3488,(R (R Z1070 u86 86) u93 93)⟩⟩,⟨⟨Z300,(R u63 Z1571 63),(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z3950 u78 78)⟩,⟨Z512,(R Z1899 u97 97),Z2769,Z4046⟩,⟨Z795,Z2058,(R u127 (R u123 Z3062 123) 127),Z4163⟩,⟨(R Z1178 u119 119),Z2261,Z3642,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u96 Z1228 96),Z2311,Z3848⟩,⟨Z335,Z1769,(R (R Z2619 u59 59) u179 179),Z3978⟩,⟨Z563,Z1961,Z2871,Z4095⟩,⟨Z949,(R Z2115 u97 97),(R u63 Z3138 63),Z949⟩⟩,⟨⟨Z159,(R (R Z1363 u59 59) u155 155),Z2357,Z3912⟩,⟨(R Z377 u136 136),(R u34 Z1811 34),Z2670,Z4006⟩,⟨Z630,(R (R Z2010 u111 111) u119 119),Z2919,Z4119⟩,⟨(R u82 Z1007 82),(R (R Z2193 u59 59) u171 171),(R u63 Z3245 63),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u96 Z1437 96),Z2435,Z3932⟩,⟨(R u65 Z446 65),Z1867,(R Z2726 u181 181),Z4030⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2043,(R u126 Z2992 126),Z4143⟩,⟨(R u18 Z1089 18),Z2233,Z3500,(R u18 Z1089 18)⟩⟩,⟨⟨Z309,(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2513,(R Z3956 u78 78)⟩,⟨Z525,Z1905,(R u126 Z2787 126),(R Z4053 u93 93)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2064,Z3085,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2267,Z3665,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1242,(R (R Z2325 u111 111) u125 125),Z3868⟩,⟨Z342,Z1781,(R u123 Z2628 123),Z3983⟩,⟨Z599,Z1970,(R Z2883 u184 184),Z4104⟩,⟨Z961,(R u34 Z2128 34),(R u126 (R u94 Z3221 94) 126),Z961⟩⟩,⟨⟨Z175,(R u123 Z1376 123),(R u126 Z2367 126),Z3916⟩,⟨Z398,(R u98 Z1828 98),Z2690,Z4012⟩,⟨Z659,Z2020,(R (R Z2935 u59 59) u185 185),Z4124⟩,⟨(R u82 Z1011 82),(R u123 Z2199 123),(R u63 Z3270 63),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1465,(R Z2458 u176 176),Z3937⟩,⟨(R u65 Z452 65),Z1881,Z2745,Z4036⟩,⟨Z779,Z2047,(R u127 (R u123 Z3045 123) 127),Z4153⟩,⟨(R Z1153 u151 151),Z2250,Z3546,(R Z1153 u151 151)⟩⟩,⟨⟨Z316,(R u34 (R u1 Z1669 1) 34),(R (R Z2539 u97 97) u114 114),Z3962⟩,⟨Z543,(R u34 Z1916 34),(R u63 Z2811 63),(R Z4057 u93 93)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2077,(R (R Z3092 u59 59) u188 188),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,Z2272,Z3756,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1215,Z2284,Z3799⟩,⟨Z328,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2594,Z3969⟩,⟨Z551,(R u98 Z1937 98),(R u63 Z2821 63),(R Z4063 u93 93)⟩,⟨Z922,Z2094,(R u123 Z3105 123),Z922⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1282 u90 90) u93 93),Z2331,Z3900⟩,⟨Z347,(R Z1794 u97 97),Z2636,Z3993⟩,⟨(R Z616 u80 80),Z1985,Z2904,Z4110⟩,⟨(R u18 Z972 18),(R u98 Z2154 98),(R u63 Z3234 63),(R u18 Z972 18)⟩⟩,⟨⟨Z187,Z1398,(R u63 Z2392 63),Z3923⟩,⟨(R Z404 u80 80),(R u98 Z1839 98),(R Z2699 u114 114),Z4022⟩,⟨(R (R Z694 u30 30) u142 142),Z2028,(R u123 Z2952 123),Z4130⟩,⟨Z1038,(R Z2218 u111 111),Z3327,Z1038⟩⟩,⟨⟨Z249,(R u63 Z1566 63),(R (R Z2482 u111 111) u128 128),(R Z3944 u78 78)⟩,⟨Z472,Z1893,(R (R Z2752 u119 119) u125 125),Z4042⟩,⟨Z788,Z2055,(R u127 (R u123 Z3056 123) 127),Z4159⟩,⟨Z1161,Z2256,Z3635,Z1161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1225 96),(R Z2302 u173 173),Z3823⟩,⟨Z332,Z1763,Z2613,Z3975⟩,⟨Z558,(R u98 Z1948 98),Z2829,Z4085⟩,⟨Z936,Z2103,(R u63 Z3135 63),Z936⟩⟩,⟨⟨Z139,(R u18 Z1303 18),Z2342,Z3907⟩,⟨Z351,(R u34 Z1800 34),Z2652,Z3997⟩,⟨Z622,(R Z2006 u111 111),(R (R Z2910 u119 119) u128 128),Z4115⟩,⟨(R u82 Z998 82),(R u98 Z2161 98),(R u63 Z3239 63),(R u82 Z998 82)⟩⟩,⟨⟨Z194,(R u96 Z1425 96),(R u63 Z2399 63),Z3929⟩,⟨(R u65 Z437 65),Z1852,(R Z2721 u181 181),Z4026⟩,⟨Z761,Z2040,Z2969,Z4137⟩,⟨(R (R Z1071 u86 86) u93 93),Z2228,Z3489,(R (R Z1071 u86 86) u93 93)⟩⟩,⟨⟨Z306,(R u63 Z1572 63),Z2488,(R Z3951 u78 78)⟩,⟨Z518,(R Z1900 u97 97),(R Z2778 u62 62),Z4047⟩,⟨(R u18 (R u1 Z833 1) 18),Z2059,(R u127 (R u123 Z3063 123) 127),Z4165⟩,⟨(R (R Z1179 u95 95) u119 119),Z2262,Z3644,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z1231 u86 86),Z2320,Z3849⟩,⟨Z336,Z1777,(R (R Z2620 u59 59) u179 179),Z3979⟩,⟨Z565,Z1962,Z2872,Z4097⟩,⟨Z950,Z2117,(R u63 Z3139 63),Z950⟩⟩,⟨⟨(R Z165 u2 2),(R (R Z1364 u59 59) u155 155),(R u126 Z2358 126),Z3913⟩,⟨(R Z378 u136 136),(R u34 Z1815 34),Z2678,Z4008⟩,⟨Z632,Z2011,Z2922,Z4120⟩,⟨(R u82 Z1008 82),(R (R Z2195 u59 59) u171 171),(R u63 Z3246 63),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u96 Z1438 96),Z2453,Z3934⟩,⟨(R u65 Z447 65),Z1875,Z2732,Z4031⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2044,(R u126 Z2997 126),Z4145⟩,⟨Z1129,Z2235,Z3505,Z1129⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1663 1) 34),Z2525,(R Z3957 u78 78)⟩,⟨Z531,(R u34 Z1906 34),(R u126 Z2793 126),(R Z4054 u93 93)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2065,Z3086,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1185,Z2268,Z3670,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1247,(R (R Z2326 u111 111) u125 125),Z3895⟩,⟨Z343,Z1789,(R u123 Z2629 123),Z3984⟩,⟨(R Z612 u80 80),(R Z1979 u167 167),(R Z2884 u184 184),Z4105⟩,⟨Z962,(R u34 Z2131 34),(R u126 (R u94 Z3222 94) 126),Z962⟩⟩,⟨⟨Z176,(R u123 Z1377 123),(R u126 Z2369 126),(R Z3918 u78 78)⟩,⟨(R Z400 u80 80),(R u98 Z1829 98),Z2691,Z4014⟩,⟨(R (R Z665 u78 78) u93 93),Z2021,(R (R Z2938 u59 59) u185 185),Z4125⟩,⟨(R u82 Z1012 82),(R u123 Z2204 123),(R u63 Z3272 63),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1469 u30 30) u157 157),(R Z2459 u176 176),Z3938⟩,⟨Z455,Z1882,(R (R Z2747 u119 119) u125 125),Z4038⟩,⟨Z781,Z2051,(R u127 (R u123 Z3049 123) 127),Z4154⟩,⟨(R Z1154 u151 151),Z2252,Z3553,(R Z1154 u151 151)⟩⟩,⟨⟨Z317,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2551 18) 34),Z3963⟩,⟨Z544,(R u34 Z1922 34),(R u63 Z2814 63),(R Z4059 u93 93)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2080,(R (R Z3093 u59 59) u188 188),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1198,Z2273,Z3771,Z1198⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
