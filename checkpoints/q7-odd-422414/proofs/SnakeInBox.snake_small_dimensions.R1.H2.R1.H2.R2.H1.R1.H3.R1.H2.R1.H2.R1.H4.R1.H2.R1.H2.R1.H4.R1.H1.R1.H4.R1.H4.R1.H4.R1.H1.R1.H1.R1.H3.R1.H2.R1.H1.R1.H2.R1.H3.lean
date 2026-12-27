import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (lf 155655) (lf 102816082665643) (lf 14832804051) (lf 3293509)) (node (lf 96216999387271) (lf 8855234388183685070992) (lf 14967070935) (lf 85772107743256)) (node (lf 84628054252200188107210772) (lf 1414163272303001642) (lf 62129722712109) (lf 128654538260526)) (node (lf 35736342700049) (lf 14027399305) (lf 8121032761) (lf 131956025983066))) (node (node (lf 9597689991) (lf 7315234859) (lf 122609976631495) (lf 3514795)) (node (lf 114910844559497) (lf 6863008549520194945170) (lf 1859683) (lf 10201530392)) (node (lf 1946378251) (lf 35738221977629) (lf 1974511) (lf 12214796342)) (node (lf 1466531) (lf 7315529805) (lf 3293443) (lf 16107110512))) (node (node (lf 110511187435657) (lf 97318524477583) (lf 1558296054712647754) (lf 3285391)) (node (lf 10403111059) (lf 3825655831) (lf 15235342503) (lf 10469965852)) (node (lf 981886983818403978) (lf 680003) (lf 1085498367650955440) (lf 117660629778496)) (node (lf 100617059377319) (lf 183623408467982) (lf 3473695) (lf 100617059377319))) (node (node (lf 9887797121270329483274) (lf 97318524526737) (lf 14832853205) (lf 83572547584016)) (node (lf 3691192343) (lf 66524816023605) (lf 59930564976683) (lf 15704809578)) (node (lf 990878240020267148) (lf 1026937276964864194) (lf 112434528969722038816768052) (lf 16241942642)) (node (lf 11879653543) (lf 63228026216531) (lf 3309875) (lf 11879653543)))) (node (node (node (lf 1204359) (lf 129205167038635) (lf 16443449557) (lf 3408207)) (node (lf 95667109314694) (lf 1466419) (lf 14967054545) (lf 100065759117336)) (node (lf 101715094462601) (lf 102816283967642) (lf 139104396091627) (lf 138550143057966)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 1711436585662906428) (lf 15705350250))) (node (node (lf 10134610055) (lf 15906218155) (lf 999917878962077846) (lf 3342691)) (node (lf 7674638256168252850316) (lf 4094107701) (lf 827491) (lf 95667980976156)) (node (lf 6107127819) (lf 1581121) (lf 1958063) (lf 13087752250)) (node (lf 1384611) (lf 14832738507) (lf 3514795) (lf 16912449656))) (node (node (lf 1812062219) (lf 1071952929991475342) (lf 121510733439179) (lf 3482023)) (node (lf 14161240211) (lf 101717107859607) (lf 127558517047462) (lf 12214255651)) (node (lf 51129237069837) (lf 1728707) (lf 134706483716275) (lf 131954281152576)) (node (lf 11342766215) (lf 5436416017) (lf 3195173) (lf 11342766215))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 139103053766861) (lf 100065222246416)) (node (lf 5838921751) (lf 94300641405253634983526424) (lf 1630361895557480490) (lf 16241680498)) (node (lf 157232310468622) (lf 118210990497927) (lf 139104664330421) (lf 16913031292)) (node (lf 12416589993) (lf 133605092925651) (lf 3473723) (lf 12416589993)))) (node (node (node (lf 1335435) (lf 129204361715851) (lf 16443416725) (lf 3277139)) (node (lf 82209907429036952849072136) (lf 133602945179827) (lf 14832771233) (lf 13087473688)) (node (lf 119309428007061) (lf 102816283967642) (lf 139104127639725) (lf 13087719478)) (node (lf 12953329817) (lf 6107521035) (lf 16980541676) (lf 983141))) (node (node (lf 13355901063) (lf 1433647) (lf 119311441764505) (lf 3359083)) (node (lf 5570207763) (lf 12148170901) (lf 1876195) (lf 13087506460)) (node (lf 102814874558603) (lf 1441187618644951072) (lf 1657386792527921200) (lf 15369453626)) (node (lf 1482921) (lf 15906513101) (lf 3457297) (lf 1482921))) (node (node (lf 11476770955) (lf 35737416622097) (lf 999920078253867210) (lf 3187075)) (node (lf 99516339626131) (lf 828762948696850582) (lf 66528037642313) (lf 12886237248)) (node (lf 86322065875085) (lf 1679555) (lf 134156727894194) (lf 14362001475)) (node (lf 12282290311) (lf 132505178579089) (lf 3211559) (lf 12282290311))) (node (node (lf 139279) (lf 132504104607917) (lf 16980353229) (lf 117657408552976)) (node (lf 118207768879239) (lf 106115288719513) (lf 130307900137643) (lf 100067235512366)) (node (lf 2214830105) (lf 5436416071) (lf 991347) (lf 128657222615126)) (node (lf 15637881001) (lf 120410953375891) (lf 3375425) (lf 15637881001)))) (node (node (node (lf 873787397950750854) (lf 8633913990596238000266) (lf 5839151127) (lf 3473755)) (node (lf 114910844559503) (lf 102816619585683) (lf 122060556402848) (lf 15369175064)) (node (lf 7969822190145161576596) (lf 68723839311931) (lf 8855504637150434525356) (lf 15369420854)) (node (lf 417827) (lf 129207314768011) (lf 1958111) (lf 133056611369066))) (node (node (lf 92918464454791) (lf 1360113478899384334) (lf 14564368537) (lf 3539307)) (node (lf 10134659219) (lf 16443154581) (lf 15638225095) (lf 15369207836)) (node (lf 120409073868939) (lf 106115221553312) (lf 132507057660081) (lf 12483231802)) (node (lf 1876149) (lf 5436432399) (lf 3375389) (lf 1876149))) (node (node (lf 13624270987) (lf 35737416572945) (lf 1810525) (lf 3416479)) (node (lf 954862087519248530) (lf 35737953558553) (lf 16175145129) (lf 14362632278)) (node (lf 720662262378037388) (lf 1876169) (lf 68727597867123) (lf 1876163)) (node (lf 3825541159) (lf 16174948497) (lf 3457327) (lf 3825541159))) (node (node (lf 3154239495) (lf 132503030800529) (lf 139103053652125) (lf 131951059927056)) (node (lf 819738705199775878) (lf 864792845495992488) (lf 1071986469458493610) (lf 13087653934)) (node (lf 4362346521) (lf 14564270279) (lf 942135) (lf 138552827412566)) (node (lf 32438747504683) (lf 8929206032956583854226) (lf 3522881) (lf 32438747504683))))) (node (node (node (node (lf 548871) (lf 96218878664843) (lf 16443416787) (lf 3342661)) (node (lf 79174434898054) (lf 8855301943827497320592) (lf 14967087321) (lf 10200834072)) (node (lf 84628054252200188107210760) (lf 1414163272303001626) (lf 68726792478765) (lf 131953073193006)) (node (lf 88521223381137) (lf 15638143177) (lf 2072701) (lf 133055537627226))) (node (node (lf 10134560903) (lf 4094042157) (lf 999917878962176198) (lf 3162467)) (node (lf 6493974569610265067656) (lf 8929061900174174208146) (lf 13060808269526108487714) (lf 138548666662936)) (node (lf 3959660571) (lf 68723839311925) (lf 16175194287) (lf 138550679928886)) (node (lf 1859747) (lf 7315628109) (lf 3326211) (lf 138554572243056))) (node (node (lf 110512261243017) (lf 1071953480082866342) (lf 1558296054712647706) (lf 3375473)) (node (lf 12013723795) (lf 3691307031) (lf 16040648871) (lf 138548935098396)) (node (lf 981886983751221386) (lf 811075) (lf 1085497268139327664) (lf 119859653066816)) (node (lf 11745435815) (lf 1712209) (lf 3490079) (lf 11745435815))) (node (node (lf 86321394720907) (lf 132503030849709) (lf 14832853197) (lf 85771570872336)) (node (lf 5838675991) (lf 35737953443865) (lf 1630362445917470794) (lf 16107044899)) (node (lf 990879889489035404) (lf 1630279) (lf 139104664576213) (lf 983107)) (node (lf 12416524455) (lf 50033618214931) (lf 3211577) (lf 12416524455)))) (node (node (node (lf 1335431) (lf 129204227498123) (lf 14564368533) (lf 3457359)) (node (lf 1187857) (lf 92487031301390908245950482) (lf 14966988961) (lf 102264782405656)) (node (lf 119307280507017) (lf 12550815914) (lf 132507057873101) (lf 102266795671606)) (node (lf 10805813393) (lf 1663051) (lf 1711436585126035516) (lf 16107044965))) (node (node (lf 11208351879) (lf 11879686285) (lf 999917328870719638) (lf 3178857)) (node (lf 7674638256168252850312) (lf 3825639445) (lf 860261) (lf 100066027552796)) (node (lf 6107389979) (lf 1441187618913452080) (lf 1974385) (lf 117660227125306)) (node (lf 1417379) (lf 15906480331) (lf 3547567) (lf 1417379))) (node (node (lf 2885902347) (lf 1450033) (lf 121510733439131) (lf 3539313)) (node (lf 14161436819) (lf 100617327796375) (lf 130857454583974) (lf 12215148598)) (node (lf 85835946946058649289785356) (lf 1859779) (lf 134706483585203) (lf 133053792796736)) (node (lf 100617059360903) (lf 7583965201) (lf 3309861) (lf 100617059360903))) (node (node (lf 918828892453707914) (lf 106114751783057) (lf 139103053766813) (lf 102264245534736)) (node (lf 100615582834835) (lf 106115288719541) (lf 131407546245291) (lf 983075)) (node (lf 157232310435854) (lf 14430036103) (lf 1135041812513980596) (lf 119861129461846)) (node (lf 11879653513) (lf 118211795902611) (lf 3506491) (lf 11879653513)))) (node (node (node (lf 1597579) (lf 129205167022219) (lf 1761367) (lf 3342675)) (node (lf 79724190736521) (lf 102816485367955) (lf 14564335777) (lf 117657945423896)) (node (lf 119309428007049) (lf 35738222026805) (lf 139104396091597) (lf 117659958689846)) (node (lf 12953329809) (lf 129207314784459) (lf 16980541660) (lf 1876088))) (node (node (lf 13356032135) (lf 11142049619144025096206) (lf 14564384969) (lf 3391851)) (node (lf 1812127763) (lf 16443154611) (lf 1908965) (lf 117658213859356)) (node (lf 120407060603019) (lf 12953518256) (lf 1657386792527724592) (lf 128655343566906)) (node (lf 1876137) (lf 14027432077) (lf 3522833) (lf 1876137))) (node (node (lf 13624254603) (lf 62126769446959) (lf 999920078253867162) (lf 3219847)) (node (lf 99516339658901) (lf 101167352037526) (lf 66528037642281) (lf 1335363)) (node (lf 121506572230805) (lf 1745091) (lf 134156727763122) (lf 14362894422)) (node (lf 6715398561535624495238) (lf 16174948553) (lf 3309863) (lf 6715398561535624495238))) (node (node (lf 3154255887) (lf 132503030833297) (lf 14832738461) (lf 119856431841296)) (node (lf 118209782161559) (lf 101717107875993) (lf 131407411962027) (lf 102266258800686)) (node (lf 2214830097) (lf 7047028807) (lf 991319) (lf 131955757547606)) (node (lf 15637749897) (lf 133605092909203) (lf 3408193) (lf 15637749897)))) (node (node (node (lf 2617368583) (lf 1417261) (lf 5839052823) (lf 3490139)) (node (lf 97316510998665) (lf 133603213631667) (lf 122060556337312) (lf 128653061865496)) (node (lf 7969822190145161576584) (lf 68723570860085) (lf 9298226494919463764140) (lf 128655075131446)) (node (lf 811043) (lf 981896882577490058) (lf 1949918) (lf 15704457322))) (node (node (lf 110510650499207) (lf 1360112928808026126) (lf 14564270233) (lf 3178861)) (node (lf 10403094675) (lf 1499191) (lf 15637995687) (lf 128653330300956)) (node (lf 837755303000948874) (lf 1597507) (lf 1085498367919587536) (lf 138550948364346)) (node (lf 1026919682631073954) (lf 183623811153990) (lf 3359007) (lf 1026919682631073954))) (node (node (lf 11476885643) (lf 62126769446953) (lf 51133398294557) (lf 3473789)) (node (lf 1237015) (lf 66524816023607) (lf 132506789159081) (lf 14630469667)) (node (lf 8117288054694580748428) (lf 1745101) (lf 68727329415253) (lf 15705071722)) (node (lf 7046766631) (lf 1080978823225868432) (lf 3506479) (lf 7046766631))) (node (node (lf 122887) (lf 132504104607889) (lf 9298154428528259072156) (lf 133050571571216)) (node (lf 963853893275631750) (lf 833265998702641304) (lf 1071985919098699946) (lf 117659421818926)) (node (lf 4362346513) (lf 15638012103) (lf 712759) (lf 14630559834)) (node (lf 58827831877675) (lf 6241820755) (lf 3547567) (lf 58827831877675))))) (node (node (node (node (lf 9518817198302440800262) (lf 129204361732267) (lf 14295916693) (lf 3342663)) (node (lf 95667176464522) (lf 8855301943827497287824) (lf 14967087313) (lf 10939990040)) (node (lf 101715094462613) (lf 1414163272302936090) (lf 110016824868412175078228012) (lf 133052584837166)) (node (lf 106113677893785) (lf 14564270217) (lf 1711436585663037532) (lf 14630715482))) (node (node (lf 11208302727) (lf 11879686315) (lf 8191327264458147414166) (lf 3260771)) (node (lf 7674566190327676371080) (lf 3825639475) (lf 16309379299) (lf 10469269532)) (node (lf 6107144219) (lf 68723839311917) (lf 1958123) (lf 105565599039546)) (node (lf 434217) (lf 6241755149) (lf 3350935) (lf 16241328242))) (node (node (lf 900812294115631238) (lf 1071953480082866318) (lf 1558296054712582170) (lf 3408241)) (node (lf 14161207443) (lf 101717107957927) (lf 130857454813382) (lf 11677319203)) (node (lf 1286173) (lf 1630403) (lf 1990771) (lf 15369502784)) (node (lf 100616656707719) (lf 7583965261) (lf 3522847) (lf 100616656707719))) (node (node (lf 95118293082253) (lf 106114751783081) (lf 16980353243) (lf 10939924496)) (node (lf 5838659603) (lf 66524816023593) (lf 1630362445917470762) (lf 16107462768)) (node (lf 1288047087359016974) (lf 12027664485213765386246) (lf 139104664576181) (lf 1597560)) (node (lf 11342766217) (lf 102158438002440724053245970) (lf 3359035) (lf 11342766217)))) (node (node (node (lf 1597575) (lf 102816082649227) (lf 16443482325) (lf 3490127)) (node (lf 44533509398537) (lf 102816619602099) (lf 14832836817) (lf 105563317338136)) (node (lf 101715094446217) (lf 12550815898) (lf 132507057873069) (lf 105565330604086)) (node (lf 12953329821) (lf 6107537483) (lf 139104664527069) (lf 16108003440))) (node (node (lf 13355835527) (lf 15906250925) (lf 1777753) (lf 3211625)) (node (lf 7674638256168252833928) (lf 7852204085) (lf 893029) (lf 102265050841116)) (node (lf 102814874558611) (lf 1441187618913452064) (lf 62129722499121) (lf 119859250413626)) (node (lf 1482915) (lf 13758980237) (lf 3383707) (lf 1482915))) (node (node (lf 9597722763) (lf 35737416622125) (lf 121510733373595) (lf 3342709)) (node (lf 86321931657363) (lf 101167352135846) (lf 130857051930790) (lf 12482723875)) (node (lf 85837127663781805736280084) (lf 11953940565911115726914) (lf 133605898215603) (lf 12885884992)) (node (lf 12282355879) (lf 16174948557) (lf 3326245) (lf 12282355879))) (node (node (lf 1171471) (lf 132503030849681) (lf 16980353237) (lf 105562780467216)) (node (lf 118207768879251) (lf 101717107974297) (lf 130307900334283) (lf 1335416)) (node (lf 157231907782670) (lf 963880284776317062) (lf 1103514964915290292) (lf 14362124374)) (node (lf 15637815465) (lf 133605361361107) (lf 3522875) (lf 15637815465)))) (node (node (node (lf 1335443) (lf 6862972516324592599178) (lf 5839151175) (lf 3359067)) (node (lf 97316511015053) (lf 133603213615283) (lf 122060556402896) (lf 119856968712216)) (node (lf 6789122479188201341064) (lf 35738222026797) (lf 139104396091565) (lf 119858981978166)) (node (lf 864779649611399312) (lf 120410282221707) (lf 16980476124) (lf 16913309820))) (node (node (lf 1122313) (lf 1360113478899417126) (lf 14564384921) (lf 3457387)) (node (lf 5570224147) (lf 12416622741) (lf 1941733) (lf 119857237147676)) (node (lf 120409073885339) (lf 12953518240) (lf 1657386792259289136) (lf 131953878499386)) (node (lf 1482925) (lf 15906611405) (lf 3375385) (lf 1482925))) (node (node (lf 10403045515) (lf 62125695688721) (lf 999920078253801626) (lf 3375485)) (node (lf 117108525703317) (lf 100617260679318) (lf 13282196222757233557544) (lf 1597603)) (node (lf 121506572230797) (lf 1679561) (lf 133605831098546) (lf 14630469699)) (node (lf 1384489) (lf 14027399313) (lf 3359023) (lf 1384489))) (node (node (lf 3154239499) (lf 106114751733905) (lf 16980353181) (lf 15369109520)) (node (lf 118209782145171) (lf 106115288703129) (lf 1071986469458690250) (lf 105564793733166)) (node (lf 4362346525) (lf 7047094345) (lf 991287) (lf 133055269191766)) (node (lf 8560118009301034123400) (lf 133605361344659) (lf 3473729) (lf 8560118009301034123400)))) (node (node (node (lf 2617434119) (lf 3288703019) (lf 119311441748167) (lf 3539291)) (node (lf 114908697043081) (lf 133602945163411) (lf 122060287901856) (lf 131951596797976)) (node (lf 7969822190145161560200) (lf 68723570860077) (lf 9298240007367613317292) (lf 131953610063926)) (node (lf 1368227) (lf 1053954476615417994) (lf 3162371) (lf 138554169589866))) (node (node (lf 110511187370119) (lf 97318524510375) (lf 977398781112287384) (lf 3260781)) (node (lf 12013707411) (lf 3825655859) (lf 16040878279) (lf 131951865233436)) (node (lf 981870491076804746) (lf 581699) (lf 1085498367919587504) (lf 12885450816)) (node (lf 1368103) (lf 183623811153934) (lf 3408159) (lf 1368103))) (node (node (lf 13624369291) (lf 62126769446929) (lf 51133398229021) (lf 3539325)) (node (lf 1677910035) (lf 66524279136281) (lf 1080992018976014504) (lf 14631067738)) (node (lf 990879889489084564) (lf 1876173) (lf 68727597867093) (lf 16107724912)) (node (lf 3825606697) (lf 1728595) (lf 3522863) (lf 3825606697))) (node (node (lf 385039) (lf 7084346957107568115856) (lf 1827035) (lf 9664659472)) (node (lf 963870385950048390) (lf 864792845361676440) (lf 1941613) (lf 119858445107246)) (node (lf 35736342732825) (lf 14564335817) (lf 8121131113) (lf 15369715802)) (node (lf 58827831894059) (lf 7852433429) (lf 3178821) (lf 58827831894059))))) (node (node (node (node (lf 1138823) (lf 102815948431499) (lf 14832836821) (lf 3359055)) (node (lf 95667176464518) (lf 8855301943827363070096) (lf 14967087265) (lf 95667712540696)) (node (lf 119307280507029) (lf 1414162721943142426) (lf 110016824881924623227781164) (lf 11677925422)) (node (lf 10805813401) (lf 15638012041) (lf 1711436585663037500) (lf 138553095848026))) (node (node (lf 13355786375) (lf 11611234445) (lf 999917878962176150) (lf 3309923)) (node (lf 7674638247921714299016) (lf 4094074931) (lf 8929278099347788546210) (lf 10940022812)) (node (lf 50031738724379) (lf 68723839311901) (lf 16040943791) (lf 12482797626)) (node (lf 10773348927599370633250) (lf 14027432139) (lf 3482023) (lf 138554706460786))) (node (node (lf 900812294652502150) (lf 1071953480082833550) (lf 1558295504352788506) (lf 3457393)) (node (lf 12013756563) (lf 101717107957911) (lf 130857454813350) (lf 11678277678)) (node (lf 33537051025421) (lf 1663171) (lf 134706483716307) (lf 128655746220096)) (node (lf 12282306727) (lf 7583965257) (lf 3178789) (lf 12282306727))) (node (node (lf 112710479126669) (lf 97318524493969) (lf 14832853149) (lf 95667175669776)) (node (lf 5838659591) (lf 66524816023577) (lf 1630362445917274154) (lf 16241279011)) (node (lf 157232310468630) (lf 14430052551) (lf 134706483601589) (lf 16912449603)) (node (lf 15637749927) (lf 120410953392339) (lf 3391803) (lf 15637749927)))) (node (node (node (lf 1204363) (lf 129205167055019) (lf 14832803989) (lf 3539279)) (node (lf 82209907429036952849072140) (lf 100617462112403) (lf 14832836769) (lf 10201096216)) (node (lf 119307280490633) (lf 12550750362) (lf 139104127639757) (lf 12214362166)) (node (lf 10805780625) (lf 7181393995) (lf 139104597410012) (lf 16242221170))) (node (node (lf 11208417415) (lf 15906218125) (lf 14564384981) (lf 3342697)) (node (lf 1204243) (lf 12416622771) (lf 958565) (lf 105563585773596)) (node (lf 120407060603027) (lf 1441187618913386528) (lf 1657386792527921232) (lf 12483076154)) (node (lf 1417385) (lf 14832771277) (lf 3178765) (lf 1417385))) (node (node (lf 10403029131) (lf 35737416622121) (lf 122610245066907) (lf 3449251)) (node (lf 99516071190675) (lf 101167352135830) (lf 1908841) (lf 12483584058)) (node (lf 121506840682651) (lf 1646787) (lf 134156727894226) (lf 138551351017536)) (node (lf 11745419399) (lf 14027432081) (lf 3162407) (lf 11745419399))) (node (node (lf 3154255887) (lf 106114751766673) (lf 14832803997) (lf 13087408144)) (node (lf 100615582834823) (lf 106115288719529) (lf 130307900334251) (lf 16912769148)) (node (lf 1318945) (lf 1646665) (lf 1135041811574325428) (lf 15369683030)) (node (lf 12416524425) (lf 133605361377491) (lf 3350935) (lf 12416524425)))) (node (node (node (lf 1597587) (lf 8633859947400709554314) (lf 47834326425623) (lf 3391835)) (node (lf 114908697059465) (lf 133602810945683) (lf 999920078052524192) (lf 10201374744)) (node (lf 7969714099905612644488) (lf 35738222026781) (lf 139104127393965) (lf 12214640694)) (node (lf 319523) (lf 129206375243915) (lf 139104597410012) (lf 131957099724906))) (node (node (lf 84122371432583) (lf 1360113478899417102) (lf 119311441666201) (lf 3506539)) (node (lf 3422773267) (lf 16443187381) (lf 2007269) (lf 10469810204)) (node (lf 120409073868947) (lf 12953452704) (lf 132507057856689) (lf 133053390143546)) (node (lf 1876141) (lf 15906480269) (lf 3424537) (lf 1876141))) (node (node (lf 11476787339) (lf 35737416605713) (lf 999919527894007962) (lf 3391869)) (node (lf 954862087250813074) (lf 1515577) (lf 16175145161) (lf 14362001443)) (node (lf 121506572181645) (lf 1745097) (lf 2007157) (lf 14631329882)) (node (lf 3288670247) (lf 132505178546321) (lf 3408175) (lf 3288670247))) (node (node (lf 122891) (lf 132504104607913) (lf 139103053717661) (lf 128652524994576)) (node (lf 118209782145159) (lf 106115288604825) (lf 1071986469458690218) (lf 11677491246)) (node (lf 2214797329) (lf 14027399367) (lf 942167) (lf 14362280022)) (node (lf 1400875) (lf 8043744303020015894674) (lf 3506497) (lf 1400875)))) (node (node (node (lf 4765048839) (lf 4094009387) (lf 119311441748119) (lf 3318163)) (node (lf 114910844559501) (lf 133603213598867) (lf 120960776274080) (lf 133051108442136)) (node (lf 1269787) (lf 68723570860061) (lf 16175194347) (lf 133053121708086)) (node (lf 1400995) (lf 6241755211) (lf 3187075) (lf 133057014022256))) (node (node (lf 92919001391241) (lf 97318524510351) (lf 1794139) (lf 3309933)) (node (lf 14161191059) (lf 3825655847) (lf 16040878247) (lf 133051376877596)) (node (lf 981886983818403986) (lf 614467) (lf 1085498367919390896) (lf 13087801408)) (node (lf 10846928731713944436742) (lf 183623811121166) (lf 3440927) (lf 10846928731713944436742))) (node (node (lf 13624500363) (lf 106114751783085) (lf 68725718605853) (lf 3383707)) (node (lf 1677910023) (lf 35737953542169) (lf 1925227) (lf 1876131)) (node (lf 990879889489084556) (lf 1876181) (lf 68727597867061) (lf 16241279043)) (node (lf 7046897705) (lf 50033618231379) (lf 3162419) (lf 7046897705))) (node (node (lf 96216999387275) (lf 8855301943827497320616) (lf 1827031) (lf 138548129792016)) (node (lf 1253401) (lf 1531963) (lf 68727060930667) (lf 15369355310)) (node (lf 35736342732817) (lf 15638077641) (lf 8121131065) (lf 128657491050586)) (node (lf 58827831861259) (lf 14564368595) (lf 3195205) (lf 58827831861259))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14123d5c3ef0845 0x97437a4505895a 0x94c33647ad84aa 0xd823d7c7ad0cce) (w 0x197c2dd47b186fa 0x59c3d9c5f10b77 0x1ede32f85f08f6b 0x59a3dcc7b3065d)) (q (w 0x16ac2fc47bb8256 0xcc42d485f68bf3 0x47c18647bd8b86 0x1f0625284c48f7f) (w 0x17523e1c43706c1 0x197c2f247c58cbe 0xb540f182ce8bcb 0x17563db85d48f8f))) (q (q (w 0x13723e4c2d7059d 0xfbc22847cb83ce 0x1f3e1d387b08f9b 0x17123e8c65f0c85) (w 0x4ac0b485c58b56 0x1f5610782488fa7 0x190a3ebc1f7061d 0x94c19847d98f8a)) (q (w 0x176432485c08fb7 0x1f7e18b86bc8fbb 0x13d23f0c0db059d 0x10a23f1c3470696) (w 0x4ac0b447e581e2 0x1c1c2b986fa8fcf 0x15cc2bd87208fd3 0x1ddc2ba87128fd7)))) (q (q (q (w 0x7f411b47ed8fd6 0x68414f80188fdf 0x171c32885de8fe3 0xcaa2efc1a70516) (w 0xadc2b747f38632 0x157c18d85868feb 0xddc1be84288fef 0x166c26184288ff3)) (q (w 0x1ff63ee81688ff7 0x169c2e087bf02d1 0xabc15047ff8bb2 0x200e11485909003) (w 0x14ea402c5e50be1 0xffc3e748078a12 0x115422984990936 0x734263480988fa))) (q (q (w 0x1d4c36c80189017 0x182e324860a901b 0x127213bc2770671 0x1884306480f87a6) (w 0x17ca408c5db0c1b 0x1852409c6570cb2 0x16a42f548158cbe 0x206632c85e6902f)) (q (w 0x205c30d481b8b7a 0x1d5c36e8018902f 0x207640a86548dbb 0x1b4639f86d10031) (w 0x1b3e39486cf0031 0x17341a685a50c05 0x11c42368360903f 0x165411683369043))))) (q (q (q (q (w 0x1f0e21887c29047 0x1762412c1cd0485 0x17d411c85d98b4e 0x12d425b8590904f) (w 0x504007813e9053 0x4c00b813a827f 0x1b7e36f80188283 0x20ae1a3834908a1)) (q (w 0x163e25a84b70b1d 0x20b63bc85730f51 0x1c32417c0c101f9 0x62418c7410af6) (w 0x1772365c7110d96 0x97c19b45dd8b56 0x20d60e682d49067 0x170a32bc6590cad))) (q (q (w 0x194c2e445a98b52 0x6ea2e1c1a70bc6 0x6ea2f1c76f0db2 0x1ce236cc7950dde) (w 0x1fb2377c72b0ae6 0x16942e64837886a 0x15412445a5834e 0xc2c06382c50032)) (q (w 0x15422e6c201061e 0xc2a41cc4b1096e 0x109a41dc30d00b6 0x68416a483d87e2) (w 0x83c121483f833a 0xd141a4842a9083 0x1c342ba874c9087 0x1d042bb874a908b)))) (q (q (q (w 0x212625284f6908f 0x181a425c827065d 0x196430b484d8cbe 0x21461f08442909f) (w 0xefc429c60b0b81 0x215e138833690ab 0x21663c985730edd 0x216e0e685290995)) (q (w 0x1b0a42ec1cd0491 0x1cda42fc319062e 0x1c22430c6bf062e 0x1332431c6a9064e) (w 0x5aa432c3450696 0x170c17448678f7a 0x1be400c42e98f22 0x20fc00c45c38d8e))) (q (q (w 0x54c06c483f9086 0x362434c0bb081e 0x12dc2a742b18562 0x1f740b5486b8962) (w 0xfac213486d8472 0xc2a437c43107d7 0xe0c2a04871851a 0x169c323487386fa)) (q (w 0x197e32f863090eb 0x21de18f81fd0609 0x21e60d781b505f5 0xcc243dc2510661) (w 0x6d417c487d904e 0x12d428d487f835e 0x2206157830c8a37 0x220e19688050605)))))) (q (q (q (q (q (w 0x171c442c6510b39 0x14fa443c1a7000a 0x175419748898496 0x1674002488b846e) (w 0x18c4272459d8b3e 0x195c322459f8b5a 0x191611282188c63 0x179c2ebc6590bad)) (q (w 0xb6416d86a08bcf 0x20164028304911b 0x223e39c81fd0e0d 0xb6e37882db0de9) (w 0x19522d5c5ab0bd9 0x17427d45ed8bca 0x13f427b489180b6 0x15c02c84fa9127))) (q (q (w 0x181e3e8860680b3 0x169e32385a70be9 0x15b2323c5330662 0x4dc22947d18812) (w 0x225e3248634912b 0x7f427348998bd2 0x226644c83049137 0x1964319489d89ce)) (q (w 0x14e629c8518913f 0x8da450c4fd0b29 0x175c31947d98fb2 0x18ce20685948baf) (w 0x228e1a3834908ad 0x229638182510cf1 0x2292453c23104a6 0x13fc2c548a58f5e)))) (q (q (q (w 0xb7616e874c9153 0x14ca455c3ef08ad 0x118c1b048ad89fe 0x22c618f86ae915f) (w 0x22ce01780330855 0xd8245ac40706c1 0x10cc1b048b78812 0x13f444448b9885e)) (q (w 0x22ee0d782fc9113 0x22ba45ec40106c1 0x6bc14148bf88c2 0x1a1400c4283850a) (w 0x19542c542858d22 0x22142fe45ad8b5a 0x12622fec34d000a 0x62342c4270802))) (q (q (w 0x7a417d41a98352 0xd8217dc337066a 0xa6c16a488587a6 0x12741d784989183) (w 0x231614d83109187 0x126240fc81f034d 0xc32463c49b06fa 0xfbc21348c98536)) (q (w 0x1f963e187e49197 0x19a2466c40d0a9d 0x149442448cf80de 0x115c1d484529093) (w 0x234e071816691a3 0xb3a46ac29b0aa9 0x19642de48d7851e 0xc0c40d81688cb3))))) (q (q (q (q (w 0x126a46cc31902f6 0x132a46dc193079e 0x153a46ec37f06ee 0x206c18248df894a) (w 0x238e09188d311c3 0x114c228805d0739 0x239e193832c91cb 0x23a6159854b0ad9)) (q (w 0x125424c818b07b5 0x1852475c35b06ae 0x138a2d6c4410b5a 0x61419a48ed89fe) (w 0x185e32c861691df 0x196609584450f76 0xf8e1f183df0bf9 0x17f621d843906c1))) (q (q (w 0x1112442c3cd1109 0x1862478c38f024a 0x59a31ac6350c92 0x5cc34048f38246) (w 0x96c29848f58cc2 0x23de14d855084b7 0xa8212dc4d304b5 0x15ba47cc2b3061e)) (q (w 0x71c47dc1bb0a22 0x153c2aa82b311f2 0xd5c1bd83f7098e 0x12942cc84f706da) (w 0x6ec28684dc91f3 0x23f247fc56711fb 0xd8447f85510522 0x11fc1fb48fd83ce)))) (q (q (q (w 0xacc47d49018df2 0xd5c480854f0aaa 0x13340f381d311fa 0x1be437f86c7098a) (w 0x23e247dc4a50b32 0xe5c02e88fb08fe 0x1b1c27d84f70732 0x12942cc86f90dfe)) (q (w 0x159c1504397801e 0xe5c2a785550426 0x23e600786c7094a 0x23ee1de885302d5) (w 0x71c47ec4d9098d 0x159c2b181bb0a3a 0x12941cb854f0416 0x16641ad86ff0d8e))) (q (q (w 0x8a410a420b91f2 0x16642aa84fb0fe2 0x1b1c37c820b094a 0xa742ba86f0872f) (w 0x155438386c70032 0x82c1cb86f909da 0x71417982d28417 0xe5e301834c838b)) (q (w 0x6ec28e81c911f9 0x13b601984c68393 0x7240d788ff098a 0x12942a785670ac6) (w 0x1b1c2cc820b06b6 0x3cc343420b8dfe 0x204e409858a8c07 0x109a47cc5f911cd))))))) (q (q (q (q (q (q (w 0xcd247ec4230062 0x82c2cd48ff8322 0xc4169420b8a4a 0x1554159856e9203) (w 0x241625289038a9e 0x1bfc10583610a1e 0x3a40b3420b8df2 0xed41d88494920f)) (q (w 0x242e0c786869213 0xb32486c51f0b35 0x314167490f85de 0x244e292859a9223) (w 0x131a48ac21509f5 0xcc1b64917838e 0x133248cc4c5098e 0x1fa23e5c4c50f96))) (q (q (w 0x1f2c10589130842 0x108637f84a50a4a 0x161a48dc3ef0fd1 0xe6c48a491d8afe) (w 0xdb40e984cc922b 0xa4414a8915000e 0x129448c84d90376 0xfa420185510a4a)) (q (w 0x1434285836107da 0x1be437f86c70842 0xc1a105c4a50416 0x118c22843078256) (w 0x62c33344218726 0x24561e183cb0936 0xd3248fc12b0889 0x5f419646018c02)))) (q (q (q (w 0xf4429f492185ce 0x186e310861a87a3 0xe6a30ac7b70c29 0x188627b84f500be) (w 0x1bd416d82e70c05 0x1ede2ca890285b7 0x109c47e80c30031 0x1b1c1cd87e90902)) (q (w 0xd6c204805f0df2 0x13d442485550a9e 0x1b1e292820b094a 0x1b1c1b083a90f6d) (w 0x129427a86ff0df2 0x199a363c5250416 0x5a23dbc6f50326 0xbc166492380e2))) (q (q (w 0x21540b44925859e 0x1c4333485580e2 0x2f605e82b0924f 0x74a151c1a10545) (w 0xd241fb41d3833a 0xfde25b856c8563 0xdb2253c1a3094d 0xd241fc436d868a)) (q (w 0x8560cf821487f3 0x85a10cc19f0431 0xd1c1cd4217833e 0x15ae25b856a8737) (w 0x1fd2150c1a10541 0x12dc2b7456d896e 0x146625a85188adf 0x1f3a1cec3470739))))) (q (q (q (q (w 0x12cc26e47cf868e 0x147625a851c89bb 0x22aa3fac1a11001 0xca445248018902) (w 0x1f4625b87d08653 0x23a2322c19f0c89 0xcf41b248a5896e 0x135625584d486cb)) (q (w 0xa2a2b0c4af0ac1 0x12b4283428b8332 0xf961a083e48a0f 0x128a0cbc197037d) (w 0x3b443741bf8336 0x14e625a85388947 0x177a0e2c0ef0389 0x1bac17445df8332))) (q (q (w 0x21be23788ea85d3 0x17321f1c34107c5 0x2c0e445cd8356 0x16862d080048393) (w 0x69a002c5a30009 0x17240d345a38b8e 0x69e2e581a68b8f 0x16da1a6c5ff0699)) (q (w 0x19242d845b78c9e 0x16ce2fd85b28b63 0x173a2e4c6510c45 0x194c2e345cb8ca2) (w 0xd36329834c8b8f 0x18f22e7c6410c49 0x187c2d045fb8c82 0x17fe30f86008b43)))) (q (q (q (w 0x62002c5ef0009 0x6b400c419d833a 0x68e0d18018835b 0x620cfc19f0031) (w 0x6ac00c41a18342 0x17be36980188357 0x62300c6e90031 0x1a9c00c461f8dca)) (q (w 0x189637680188c47 0x6231ec6e10031 0x2c0dd40198cca 0x4600881ba8017) (w 0x6ea00ac0150375 0xd0c0df41bb8daa 0x1d6436f41bf8952 0x129e25884a68687))) (q (q (w 0x68a320c4031149 0xcec2f741a38696 0x6ee3ac81ba8bdf 0x180229cc3b10a71) (w 0x1d7430f46018ec2 0x188e35886228c3f 0x18f2312c7650c49 0x19bc00c463d8eb6)) (q (w 0x19260b888e28033 0xac20e4c4b50391 0x193e06581a106d6 0x74c16785950ad9) (w 0xdb42a884cd03ce 0xac400480c50196 0x24641cd835b0752 0x17c489847f08fa)))))) (q (q (q (q (q (w 0x1294424852509ea 0x194637c820b0d8e 0x682329c2c70fe9 0x111a332c0110016) (w 0xc5c19646a7871e 0x19661c786588da7 0x85a36ac2e70661 0x32418646df80b6)) (q (w 0x1b9630b81688dc3 0x1ba6354818b124d 0x1552376c4011199 0x5a23acc5510806) (w 0x1fd61e0875d90a6 0x166a452c4130fd1 0x233638188ab8a42 0x238e21184bd0b35))) (q (q (w 0x1bb4474c8a50df6 0x1fa2475c4070802 0x1bfc1b088e9085e 0x8b428d48e98df2) (w 0x1bca28dc53b0a82 0x15d4378829b0f76 0x36c1dd860f0b8a 0x1bec211842706c6)) (q (w 0x239437e838f0ae6 0x5bc24a83c30e0e 0x1d6447584090932 0x1bfc1b088e90a9e) (w 0x23a632887010df2 0xd8447483e90fd1 0x56a37cc6f90dfe 0xc942d2405180a2)))) (q (q (q (w 0x39e07383e291d3 0xf8e3d78863065d 0x49c2c5881d0889 0x207a475c31f08be) (w 0x1fa2268c4d309a2 0x1be637c881f88fe 0x1eda493c45f11e1 0x5a42c58071064e)) (q (w 0x187440a85c50caa 0x5bc27f812511e2 0x11cc35484591186 0x6343d647b7919a) (w 0x190c49385330d52 0xef4304884d109e 0x199c38184ff00e2 0x12541e183cf079a))) (q (q (w 0x1eb61c788c30f6e 0x1ebc17383cb0c8d 0x61c0c586870cce 0x1be2323c16f0dea) (w 0x1eb632887010f5a 0x1eb23dbc0c50561 0x32c15847ad903e 0x24ae25085549253)) (q (w 0x18a2496c1d105a5 0x1dc06e81bf000a 0x5a40b388ed00f6 0x187430c85c5112e) (w 0x117c09288f102e2 0x2314378407b871e 0x139c2ba811f03ee 0x18242e2889f02d2))))) (q (q (q (q (w 0x1c40bb83bd0c1e 0xf3c0c5849a925f 0x1f4c307493188e6 0x5dc49783bd0de6) (w 0x2454498866700e2 0x1a1c03d86a908e6 0x1bdc38387e9086a 0x1c0c27f85450d8a)) (q (w 0x161a03dc701071e 0x1ec37c46c58c62 0x22ac40f86510f5a 0x1eb61ee855280f7) (w 0x207c03d47d38512 0xc2c28b86de80f7 0x24562388595061a 0x1c43aec75d0779))) (q (q (w 0x24ce1d88594925f 0x1be403d870908e2 0x1c41e5875c926b 0x1aa409288cd126f) (w 0xe3c46d818d0cce 0x24e6238849b02de 0x1ec38484710b29 0xa6c48a493b8df2)) (q (w 0xa241ee892a922b 0x197c181844709c6 0xcb42f885e5102a 0x1bc448a86f3062e) (w 0x191c35481250aea 0x5bc1c7893b09fa 0x24e437a82e70936 0x10d434387070e02)))) (q (q (q (w 0x1be42388935092a 0x1c0c3f4807b0e12 0x144c2ca46f38ca2 0x1c2423886f3122b) (w 0x1ee40f86f900f6 0x23aa379c177126d 0x1f2240fc4ff071e 0x13fc47547c98512)) (q (w 0xe9c48d84509257 0x1ec37e846308fa 0x1bcc466491b8df2 0x2344228811f0716) (w 0x199c343843d07de 0x126c1ad88db0322 0x10f623e8463092a 0x191c31c88f90d51))) (q (q (w 0x1bd40b784ff11da 0x3d407b85c2919b 0x148429d84b90856 0x15d437888cd0e06) (w 0x1bfc38489030942 0xeac2ca87070e02 0x1144173838b072a 0x1fa421a83ef0d0e)) (q (w 0x126c24a843d0dea 0x118c23e835b0ca2 0x1c1c37c807b0dfa 0xdac215407b9236) (w 0x19461258336887b 0x1be638285710e0d 0xe3c2d648cd80f6 0x185c22145ad89fe)))))))) (q (q (q (q (q (q (q (w 0x246e30583c091f3 0x24d60b387b30659 0x24e627d82290a39 0x67249dc0db0851) (w 0xa243f0493d8056 0x30402e85c28fc3 0x109c47e845108a6 0x24fe0bb88d28b87)) (q (w 0x110a297c4ff0a5d 0x1a1a4a0c12508be 0x61c37a87af0daa 0x1b560c5816f031a) (w 0xcd24a1c2f111dd 0x884283494585e2 0x158c2c9494789c6 0x11e41b0494986c2))) (q (q (w 0xf74220447788ee 0x252628989489297 0x10a421180c507f1 0x148426b84c4929b) (w 0x9ec19b494f86ce 0x254e252894e92a3 0x255629f837f0a79 0x13d23e0c5250f81)) (q (w 0x25662928957894a 0x256e2b183e90a9d 0x257614885650aa1 0x10f2403c51f100d) (w 0xe7c271443d81ee 0xfbc2e1439f8746 0x169431743a38902 0x257e1b384228b87)))) (q (q (q (w 0x1bfc48283570d8d 0x8a41aa851c8d8f 0x12944ab84fb0416 0xdec263420b8a4a) (w 0xea431046ff899a 0x10a2310c4a512ae 0x4c4187496186d6 0x126a4b2c21312c7)) (q (w 0xe2c4a54967910a 0x1b82105c20b0d8e 0xf8c37a46c78196 0x1aa4431892087c7) (w 0x1bd40bf83e28dc3 0x242a1f1c6670d52 0xf8e37a83e30dc2 0x14cc3e084ff0e01))) (q (q (w 0xf541bf83770f5e 0x1472370c07b0786 0x1b541f148638412 0x13ec43184f487c7) (w 0x259c21784988dab 0xf4c466486388fe 0xddc4a6490b892a 0xd9c4a6492186ae)) (q (w 0x180c378494b86ae 0x17e419885750302 0x192c33387af05b6 0x11fc37083d50ff2) (w 0x5aa0c0c07b0dea 0xf7406d89410dd2 0x20541b384230852 0x5bc1f185f10b76))))) (q (q (q (q (w 0x1bf43818181092e 0x1c2438383a31216 0x1be403d843308fe 0x60424e42db8fd2) (w 0x1c24383880f0e06 0x1be403d843308fe 0xfbc4af41818fd2 0x148426b851a892f)) (q (w 0x1be403d895306aa 0xb6c0c084910fd2 0x13fc10587008a37 0x125c37e847b0c8e) (w 0x1c0c1f185f1102a 0xb6c22c81810a36 0x1ec1aa83570866 0x11fc38487070df2))) (q (q (w 0x1c41de41818fd2 0xe3c22086190c16 0xfbc37e87c10e02 0xddc333842307ba) (w 0x11641e1837f07aa 0x10cc23f8499093a 0x82e3f486f900f6 0xf742de884f1281)) (q (w 0xddc09284231246 0x11fc1d184950dfa 0x11ea16dc07b0866 0x1aa433382db092e) (w 0x82c0b7818d0326 0x1ec1aa83570866 0x1fa423f81810df2 0x135c40341818e12)))) (q (q (q (w 0xf8e14d82cc85b7 0x46c08e80b901b1 0x125e21987e88173 0x125c37c83a30fd1) (w 0xef21d1c6f900f6 0xe3c47d451b90a6 0x1f04333870100e2 0xf0c1bf83d501b6)) (q (w 0x11fc1b384950852 0x5bc37c807b0fd2 0x125c1d186fd0416 0x59a1d1c6f900f6) (w 0xf7406d812511f2 0x1bec1b384230852 0x5bc37c807b114a 0x82c247848708b2))) (q (q (w 0x119437e84750d52 0x19320c0c1810746 0xb5c196420b8b4a 0x125e1b484288747) (w 0x180e1de86070a65 0x131c262803303a5 0xb4c15782a28c8f 0xebc3d8464d85aa)) (q (w 0x14442ca4667880e 0x1b8618c832c8d53 0xcba374c12f08a5 0xa6416a46f98632) (w 0x1c0e146830c8dfb 0x201a13ec22504f9 0x11fc48947b1910a 0x229628b85948fd3)))))) (q (q (q (q (q (w 0x23e614d82090615 0x1f0247dc3f50aa9 0x1efa485c3790706 0x3840b347bf8536) (w 0xed41d58450929b 0x24b6077892c92a7 0x15424b4c5150b21 0x852494c54f1252)) (q (w 0x4ac0b6496b8452 0xd84287859492db 0x25c608f816892df 0x22d2152c2a50bbd) (w 0x133c26549738752 0x82e105856092eb 0x15861f980f5084d 0x5b2012c0250089))) (q (q (w 0x25de09584450c2e 0x1462374c3f50dd1 0x1fc4186497986b6 0x205e40b830492f7) (w 0x18da4bec5650b25 0x8b42c8497f8c1a 0xe0c0f684dc9303 0x261609384429307)) (q (w 0x6724c3c4a50f95 0x1c824c4c02f018a 0x10d4214498b8ae2 0x263e1738720931b) (w 0x67a4c8c317065d 0x129427d499380b6 0x265e1938722932b 0x11124ccc31f0b15)))) (q (q (q (w 0x169c456499b871e 0xcb41568588933b 0x201437c42ad8646 0x11bc1b0499f8632) (w 0xe8428349a188e6 0x93412781a68743 0x5400886ca834f 0x265c35545078e32)) (q (w 0x141a4cbc47308e2 0xffc2a745078016 0x20412349a38812 0x269e1368244934b) (w 0x9124d4c4a51345 0x101c45749ab84c6 0x91c3228248915f 0x26b613682468c8b))) (q (q (w 0xe724d7c1c3098d 0xc444688457041e 0xffc3db49b1818a 0x1ede1c784e887ff) (w 0x13ec27b83ab0735 0x141e38c85069367 0xc324dac26f066d 0x4b40ae49b7853e)) (q (w 0x2ec0b140d181a2 0x129449c40bb82be 0x1fc447d493992ae 0x90a4abc7110d96) (w 0x31c18549b98386 0x49c43b49bb861e 0xbd417b8506937b 0x26fe09281688a0f))))) (q (q (q (q (w 0xc7c43b85ed1151 0x27060de82388bdb 0x262621189890851 0x1f6244cc89909d1) (w 0x114a3ecc8ad03fa 0x6824e1c361080e 0xacc15049c58186 0x15524e3c5550a9e)) (q (w 0xacc2aa49c987de 0x221a4e5c3ef0a9e 0xa842aa421f843e 0x270a443c3ef1396) (w 0x73416949c391a2 0x67c0ce8248939b 0x13340f381d2939f 0x5fc19749d1898a))) (q (q (w 0x25ac27a417f862e 0x175c273496b89f6 0x27561b3836093a7 0x14c24ebc2550cd5) (w 0xb426646c58d8a 0xd9c4e149d98056 0x276e421842b084e 0x109a4eec3670851)) (q (w 0xc426649df8196 0x13dc1d584fa93c3 0x27961e5853493c7 0x1af24f3c25310cd) (w 0x13da4f4c7350246 0x1802286c51f0a1a 0x27ae3c780110016 0x1cc4008800b0d9d)))) (q (q (q (w 0x27b629482448d9f 0x2c0cf819d0485 0x24f24f7c1bb0022 0x24f6122824300aa) (w 0x24f2367c0150d9d 0x544f749f19376 0x27c64f8830e93df 0x10041fc49f38402)) (q (w 0x181c1de49f58896 0xf2c303c38f115a 0x164420683f693ef 0x4400a86d093f3) (w 0x15b24fdc7450016 0xdb24fec5510eb2 0x129426649ff8dfe 0x7a40f182429403))) (q (q (w 0x14444fc86a89407 0x281620082b093f3 0x281e22b88d10739 0x45a319c63307ed) (w 0x144427b4a09807a 0x283629382051417 0x15aa507c2af0615 0x22142a0456b8c66)) (q (w 0x169431481be8c67 0xeee1c783ba9423 0x58a509c38f0779 0x2856239849b0766) (w 0x26ca0e5c1cb05a9 0x14942654a178a4e 0x1264461847a9433 0x28761da85189437))))))) (q (q (q (q (q (q (w 0x1f5250bc20f142d 0x83c27d47d58a4e 0x1eb62ab87ac943f 0x28861aa835708f5) (w 0x26de4db80c90aa5 0x28762c88a1d0b25 0xac2511c44b1409 0x3e2512c47d08fe)) (q (w 0xd82513c42711fa 0x91a514c3cf07aa 0x1664515c029005e 0xb4c16689c5145b) (w 0x28c6102850c945f 0x1664114822d0485 0x91c02b82189467 0x78c0d78a03146b))) (q (q (w 0x11fc4c64a0383d2 0x28de4108594931b 0x4ea51cc47d11c9 0x14242c8413b80ba) (w 0x7c41c184dc9477 0x65c0d2828a947b 0x2dc2d085d30bc2 0x8dc18083050036)) (q (w 0x17c43e285e5046a 0xc1200dc1fd0656 0x1f142f282370092 0x7f4195801b0be2) (w 0x1260fe84e48037 0xac20d2c48113b5 0xb3a145c36d0012 0x135c1b045e193fa)))) (q (q (q (w 0x1d642b74a3f8a16 0xdfc26e4a418aa2 0x291617783389487 0xacc2a580cb0545) (w 0xd5c1ad83da948f 0x292e1c7879c9493 0x217241fc83f1019 0x15c121485d8a52)) (q (w 0xb3406182a2949b 0x14642cb42a385a6 0x112527c35b08da 0x29341234a518702) (w 0x13c1db8068949b 0x294e0ae81630b2a 0x203e1aa85fd101d 0x27ba4a6c1711299))) (q (q (w 0x271252ac4b10386 0x295e186830f041a 0x65a52cc5290b35 0x18b42e5834d0006) (w 0x12ac0ed84d50c56 0xd3645085328007 0x2022315c1f709f1 0x22e424e462d88ce)) (q (w 0x221451482809013 0x2976069811c94b7 0x5a252fc07d02d5 0x10cc4574a6180fa) (w 0x129e1a584a6915f 0xffa29cc22d0a71 0x3244fa43ff883e 0x1eae24087aa883f))))) (q (q (q (q (w 0x25ca283c2f10a0d 0x543324973868e 0x26e629489b88ccb 0x193a0e5c0f70395) (w 0xdf4490464f8692 0x27d60da89f89243 0x1f924fcc4b5147d 0x20ac47247e5801a)) (q (w 0x240e435890291cb 0x21a4e1c8a31385 0xe6a042c085000e 0x21e27a84f700be) (w 0x1992210c47d0841 0xa7c4db46658376 0x24e62928938936f 0x261a310c5250c41))) (q (q (w 0x8a428c49878a4a 0x298e43c8332947f 0xdb2367c7310d9d 0x13b63e084a509da) (w 0x862532c2eb0665 0x299e1218a4d0452 0x29a61ae84b5010d 0x12d429e4a6b8962)) (q (w 0xa41694a6d8966 0x131c37f84dc94df 0x29ce376892894e3 0x256402f82250429) (w 0x170c26a4a759092 0x29de20880d68b87 0xb3253cc4750b25 0x29f61488a7b839a)))) (q (q (q (w 0x29fe27b89e30a39 0x18924e7c015139d 0x1e4c0058011002a 0x13364ff84cc8c4b) (w 0x4f24ffc403084d 0xe3c28d4a818182 0x11520b2c1650a37 0xedc0354a8388fa)) (q (w 0x2a1e060830c950b 0x21c4544c6df0619 0x11942ca4871836a 0x2a3607982ce9517) (w 0x27f2547c47f0b35 0x18d42744a918536 0x2a4e28a85948c6b 0x25a254ac4810b35))) (q (q (w 0xc2a4b4c5150ad6 0x11cc45c4a978452 0x2a6e1e588ac9533 0x2c00880150345) (w 0xa343324a9d8962 0x2a861e5867a953f 0x2a8e360845f0f09 0x26ec187805d0279)) (q (w 0xd1c1a886d4954b 0xfbc2a746d58696 0x2aa61f788fc954f 0x1152555c0df0009) (w 0xe3c2734aad826a 0x22a431888ac955f 0x269e29189a68c63 0xc2a558c52509f1)))))) (q (q (q (q (q (w 0x4b41844ab38536 0xf8c01782ce8613 0x15ac2c84ab58536 0x190420f85928ad7) (w 0x210c1bc88b4883f 0x2a6a55bc4270856 0x25e41fb4ab990ea 0x2a924bcca1d0ad6)) (q (w 0xac537444d889a 0x2aee06082ce94df 0x15aa55ec52709f5 0x13da55fc979045a) (w 0xb3a53fca7f045a 0x71c2664ac181ea 0x110c3d685889587 0x2b160e684cc8f5b))) (q (q (w 0x2b1e02d805f1001 0x1a6400880150509 0x18f2564c6990016 0x1e2400a80110016) (w 0x2b2e10089ba8c7b 0x2b3600a800b033d 0x2b3e1778a9d1481 0x1f9c568c1230d69)) (q (w 0x274c3f74ad382d2 0x48c35d49d383fa 0x2064180830303fa 0x227256acad30b7a) (w 0x4ac568489d83fa 0x3a4070869295a3 0x2b662bc872095af 0x15d438f4adb8f4a)))) (q (q (q (w 0x1a7a56dcadb0ae2 0x15c43c24add8ae2 0x2b8609286ac95bf 0x2b5c34480e30e25) (w 0x2b8e509871a8e27 0x2b9611b87dd0fcd 0x27aa573c0110031 0x20441de49eb802a)) (q (w 0x15c439c4811846e 0x2bae0378ae495d3 0x2bb63cc85710f35 0x276e24083ef13b5) (w 0xe0e1bd83830f55 0xdf61bb837d0f55 0x25cc37684b90f55 0x228c400838306c2))) (q (q (w 0xfbc240845311a2 0x4c00b81428973 0x2bbe03e83c092e7 0xcba505c2091415) (w 0x76c26a4af184a6 0x21b603e886c89ab 0x2bce128806f10cd 0x1ebe45387af0e91)) (q (w 0x9fa409c8130fe5 0x1d4c2fe4af583d2 0x10d43b786b308e6 0x2be600782a095ef) (w 0x2a405281eb04fd 0x9ae135833684ff 0xd2c1a483531205 0x2bf61038ab295f7))))) (q (q (q (q (w 0x109a57fc29b0aa5 0x13cc10b4b018186 0x6d445d44f38a52 0x2c0e40b84449177) (w 0x1aca2dac5bb0b69 0xc6418b877914f2 0x28ce0e68a3294f3 0x172432181bf0b3d)) (q (w 0xb942c085a30a62 0x6f4538459f8ae2 0x7dc10a8235035e 0x14944ac884900be) (w 0x57a11ac231094a 0x1bc0b445a388b2 0x2baa582c12b0b93 0xc8c4744b0783fa))) (q (q (w 0x98413385e28647 0x15642af8a1091d3 0x24622afc5870ab3 0xc32508c4c506ee) (w 0x157426842938526 0x161c3fb853103f6 0x195c43a84e5073e 0x17c42f985f50cbe)) (q (w 0x13fc18c87f31026 0xe7e096880c83f7 0x13462c0857f0d89 0x1dd2272c6ff06c1) (w 0x15763bb8571094a 0x7ea362c3f51129 0x7ee18c84ff09a2 0x462268c12b0ed5)))) (q (q (q (w 0x5140c3815b15ee 0x1fde4fc853e828b 0xcba409c1230d65 0x14fa444c58b1112) (w 0x27e6338889587b2 0x2c2613482630bc5 0x127424c846f1451 0x1acc585c9310bfa)) (q (w 0x5bc0bd81750ce2 0x5e434987530ede 0x2c3e12e89e4961b 0xac2588c05b1019) (w 0x2c42589c5550eb2 0x2c4606082451456 0x1eb632b884f0f59 0x26e258ac5230b35))) (q (q (w 0x185c4784b17946a 0x17c42dd89229633 0x178a58dc25d065e 0x48c1814b1d92fa) (w 0x2c8623e8452963f 0x58a591c8370931 0x10e4514440b8816 0xc0a592c4990936)) (q (w 0x23fa15ec32d057a 0x24dc3384b2785ea 0x22761c7889c9653 0xed41b04b2b89fe) (w 0x14fa439c53f10e6 0x19c41ec85090a3e 0x92c12982510ee6 0x12942b184e4965b))))))))) (q (q (q (q (q (q (q (q (w 0x101c43944e58a4a 0x1f763ee8236880f 0x1dd2439c38f1605 0x12942664b2f8ae2) (w 0x1dd42b88776899b 0x89411684f89663 0x2cd60fe83009667 0x9e613c82730bc5)) (q (w 0xc1418080b70549 0x1b40fb885c816f 0xc0603280a8854b 0xb345268a2b1389) (w 0x161a59bc1cd139a 0x14843b948939126 0x1f9c15283049673 0x1f8418142a58256))) (q (q (w 0x17c42dd85e50f76 0x16423f0c12b065e 0x29345174b3b856e 0x29f45848b36945f) (w 0x2cdc3f64a7d8ea6 0x15744054b098ea6 0x245e0f88916967b 0x13924aec4a512b9)) (q (w 0x179405b44e58a1e 0xcbc00d85f105ca 0x17e41d140b783fa 0x12401c863903ea) (w 0x13f446e836d0942 0x14f42a084c70996 0x150201cc4d9038e 0x22f20fac4d707ae)))) (q (q (q (w 0x154c2c885930a26 0xe42f182910aca 0x1fb439587530ede 0x25242ca403983ea) (w 0x1dbc18b86b308ee 0x145451b43a38ea6 0x1d4c3b783a30072 0xfda01cc1f50e56)) (q (w 0x160429843a38822 0x2dc00d850107af 0xcbc2fa857110ea 0x1f43f7401b84a6) (w 0x135e23e88aa88ef 0xcb412582d7166d 0x1daa280c3190df2 0x1fb4395847d054a))) (q (q (w 0x17c42dd85e50b36 0x1de418c87530a02 0x1bec3f687410e56 0x7dc2bf8892854b) (w 0x195c2f88305065a 0x5a42de85bb1032 0x135c3b5812b00fa 0x12943a0872b0632)) (q (w 0x14062be853089af 0x21d411a84fd0b0e 0x17cc2fa87c50cae 0x1dcc12986f90be2) (w 0x1d04395831909ae 0x11f426844d78eee 0x92c12889f889a3 0x1d4427e8503016e))))) (q (q (q (q (w 0x1fb415d86d70eda 0x2de3a0872b0632 0x140e39584d10b35 0x225c32a855f0091) (w 0x17a42f2824f049a 0x7f418c8305133e 0x6c3b980b70a06 0x1d442a284d70ee2)) (q (w 0x1fb415d86d70eda 0x1ddc3a0872b0632 0x1ddc5978779054a 0xa9603e87e6816f) (w 0xd8226bc07d15c9 0xabc47444db89b6 0x7344e6824705aa 0x1f406d86710df6))) (q (q (w 0x1f9c3dd892300da 0x1cac3b587ed0b76 0x19c401c87748a07 0x9442b887710ee6) (w 0x2c2437d8b2d04a6 0xcbc196824b05ae 0x1ddc28185f1016e 0x11f439584d10e82)) (q (w 0x280c58e40398b36 0x269a281c7ed14fa 0x140c597453d83ee 0x140e3bb85090a2a) (w 0x299c1c782671651 0x1dbc58e84e50ee2 0x2cbc3f681cd0ea6 0x1fb428187731466)))) (q (q (q (w 0x11f426887770ed6 0x1acc23a859514f2 0x2dc3a0872b062e 0x226a281c59b0072) (w 0x2704272455f871e 0x17642af8771165a 0x1dd42de85c1113e 0x1bec03e857102d2)) (q (w 0x11d42ca84fd0a06 0xe418b8a790d66 0x1d043a9876f0eee 0x11f43b584d1016e) (w 0x1dc201cc72b0b36 0x14a429286fb0036 0xaec36b876d0ea2 0x1dcc39583190fda))) (q (q (w 0x1ddc3a080390a42 0x7f426b40b78ef2 0x14a437d85250ee2 0x140e3b580390e56) (w 0x2ce2449c5290071 0x224c44dc6fb04a6 0x140e28180390e82 0x14ca449c5291135)) (q (w 0x21d43f784e70772 0x17c42fa87c50cbe 0x165427e859f0662 0x7f400d83150626) (w 0x14843b985250ee2 0x1db43a885290df6 0x1fb415d872b0dae 0x2dc28184650072)))))) (q (q (q (q (q (w 0x2c9200dc7410eee 0x224c00d40b7831e 0x2cda00dc0390e82 0xe613680ad0226) (w 0x142c29f8a75165d 0x179c18243b98eee 0x1dc4281c1fd0fde 0xe437d807d0772)) (q (w 0x1d4c3b785fd00ce 0x1de418c816f0fda 0x5d4359872b09a2 0x19c41ec81790d26) (w 0xee600d874102f6 0x7d22cfc2ed14b9 0xd84020859f04f2 0xee424f846f08e6))) (q (q (w 0x1acc338869307b2 0x166c0ba817b02f2 0x5bc3f687530ede 0x2c321dcc7410036) (w 0x227437d45e788fa 0x19c28580390ee2 0x1cac3a9876f0bfa 0x179c3b5816f0fda)) (q (w 0x14fc27e87410036 0x7d41b0403987b2 0xe424f846f08e6 0x1acc338869307b2) (w 0x13440ba817b02f2 0xc641dc824b161a 0x1cac3a9876f0ef2 0xe63a0801b02de)))) (q (q (q (w 0xf6424f89150bf9 0x1acc338869308ea 0xe40ba817b02f2 0x5bc3a087530ede) (w 0x34c0b140398036 0x31c40641f591d2 0x43c03f82cf028a 0x2a408980370216)) (q (w 0x17f403381f5015a 0x1fe3a9876f093e 0x28647480a10b3d 0x1fb41798a431679) (w 0x274588815a8217 0x25e08c811d012e 0x42c3f9899d0ee1 0x354050809705ae))) (q (q (w 0x1fc1e184891452 0x1fb439587530ede 0xe43b9877902de 0x5ec33881750d66) (w 0x6c2cd81790d26 0x4440b140a18e82 0x22402a815e8217 0x43c0b1414594de)) (q (w 0x19c0858145014a 0x2462085c49f0bfa 0xbcc087ca430aba 0x5e434987ed0ea6) (w 0x11f43b58b2b0ee2 0x1dcc3bc831909a2 0x19c41ea872b0072 0x6c3a0859b02f6))))) (q (q (q (q (w 0x47401f810e828b 0xf5451480d5028a 0x2cac3b8810b0912 0x1d4c3b780a10df6) (w 0x1de418c816f0fda 0x11f43b5872b09a2 0x5d435980390ee6 0x5e4349817b0ce2)) (q (w 0x2863a0801b0b36 0xbb42f1806502c5 0x35404b810b85e6 0x1bec03f84891452) (w 0x1dbc050824b04a6 0x1dcc0b787ed0ea6 0x19c40ba86b30072 0x166c0bc869302f6))) (q (q (w 0x1dc204bc7410036 0x24a425284a103f6 0x1ddc2b785710eea 0x1de436b876d0ea2) (w 0xe43b9847d0e56 0x11bc1b080410b3e 0x19c43a9876f08e6 0x1a4c04b848302f6)) (q (w 0x166c0ba86b302f2 0x1fb400d816f0e82 0x178c179811c8143 0x92c056806502ae) (w 0xd84020859f0142 0x120c242846f08e6 0x1acc3388693012e 0x166c0ba817b02f2)))) (q (q (q (w 0x1d043f687530ede 0x25ba04bc01b02de 0x274a050c7530ede 0x2843b8838f1142) (w 0x10ec21c86fb00fa 0x5bc3f6849f00fe 0x19c40ba86b30e56 0x6c0bc869302f6)) (q (w 0x2740b140a18e82 0x28a406a810b023a 0x42e3a9876f0912 0x1fc37d82530141) (w 0x1acc33886930216 0x1dac0ba817b02f2 0x1d043f6859b08fa 0xe43b9801b02de))) (q (q (w 0x5d43594039812e 0x25c01c847500ff 0x2c3201cc01b0e82 0x6c3a080390b32) (w 0xbbc4da85e28037 0xcd43f6801b05d6 0x15dc3d240398036 0x8344b140978ae6)) (q (w 0x42e2b987848143 0x1d32087c225061d 0x67416a41458ae6 0x6ec00a800b0022) (w 0x8a418741f5953e 0xee63d685bc83f7 0xcc2268c7b302d1 0x43c199425984b2))))))) (q (q (q (q (q (q (w 0x15762bd871c821f 0x279a2cfc1e9048d 0x263c34445e780fa 0xb743464775911a) (w 0x38c52f42dd911a 0x99c0e082468fe7 0x224e56e86a0911b 0x226e0dd80111599)) (q (w 0x227600a80110279 0x22f63d085090f35 0xb3c17982ed03e9 0x2376544830a83eb) (w 0x19ea4a4c78f13d5 0x1cc445496f80e6 0x674166498f84a2 0xa6c0fd856a833b))) (q (q (w 0x6bc414830d0cca 0x1f14161823883f7 0x15409e499d8be2 0x1af40928780934f) (w 0xc3c2e289709383 0x1e142ba871492e3 0x1ea42ba872293cf 0x27e658c89be93d7)) (q (w 0x227644d889d0621 0x26fa53ac5750d81 0x15c43d34a798b8a 0x2a262b8878294fb) (w 0x1e6a151c1c70545 0x51400d4acd8ae6 0x6f416b82d295bb 0x1aaa584c2390662)))) (q (q (q (w 0xd142624a7594ea 0x21d42984b118696 0xc061398300963b 0xa6c55a81a31625) (w 0x2ca6103830e964b 0x57a1cfc131073d 0x2409e4b2b80ca 0x199444e4b2d800e)) (q (w 0xc3c1138158913b 0x2ce607e8118965f 0x19ec59ec5710cf9 0x2c00a8ae6967f) (w 0x2d06159866495cf 0x2d0e36083270f51 0x22925a2c06702b5 0x34c0ae447988f2))) (q (q (w 0x6760d0819c968f 0x164a0f2c1e505a5 0x223c3cd4b499682 0xafc160886c9697) (w 0xb064ce8866857f 0x7d2436c2bf0662 0xc5c33141f58536 0x20642f882bc933b)) (q (w 0x1c2a15ec5bd0b76 0xcfc3fa4b4d8aea 0x12945614b4f867a 0x78c2634ac38b32) (w 0x11025a8c59903e2 0x16644d946158c2a 0x164c2778a729367 0x25c5984a738b22))))) (q (q (q (q (w 0x7d647c81f49663 0xf4247cc5710c01 0x188a1e8c5990a16 0x2d4e008800b002a) (w 0x4400580150c3d 0x2d5e0e28ac296ab 0x79617981e50235 0x282a0fac1f513e9)) (q (w 0xd544c34a0b8b32 0xc1e0fe830696b3 0x2d6e3a685730e81 0x18d60fe8635123d) (w 0x226a5aec1f70615 0x15c456c4b5f844a 0x2d86091816895b3 0x18725b1c969157d))) (q (q (w 0x49449b4a7994f2 0x2c1433b4b65871e 0x15d43124b678e66 0xbd617a82f70a0e) (w 0x2c4a5b4c1b51439 0x48c43b4b6b8cca 0x2db639c87a90d82 0x2dbe39a81fd0f2d)) (q (w 0xa0253cca79124d 0x1cd25b8c1b1036a 0x15d439c49d793ae 0x29a444d4b738e16) (w 0x29a654e85991366 0x2cc25bac57b0bc5 0x204c3954b77894a 0x2d9e5b3877e9027)))) (q (q (q (w 0x2de60da85651439 0x2dee186883b0279 0x1c745bec5750f41 0x9d4175862496ff) (w 0x2e0619b833504de 0x2dae00a8a9d16d5 0x54008800b0db9 0x15cc07186a09707)) (q (w 0x2d563c68b54970b 0x1e825c3c5730d41 0x15cc2f14b898ae6 0x226c1854b8b8c4a) (w 0x2e3e0c489b4971b 0x2e463c2812b0e71 0x14d25c1c77d1705 0x15cc338497592ea))) (q (q (w 0x42c3b54b938cfa 0x20a454f8b8c8217 0x2e5e0398b92972b 0x2562573c67515cd) (w 0x1a825ccc9950452 0x19c25cdc5730fe6 0x15c44a44b9d8b92 0x1b0c03e89be973f)) (q (w 0x9c61388b8a9743 0x1aca13bc2ef04ed 0x1dca5d1c6c10ae6 0x2e643a34ba59712) (w 0x266a5ccc38b071e 0x35a5d3c1690c2e 0x2ea60ac815f081e 0x23024b4c1b512d1)))))) (q (q (q (q (q (w 0x6c41514bab8052 0x2eb625f85548547 0x130e16984c30855 0x240a5d6cbad0599) (w 0x10243d54baf9346 0x27f42a984bd0ada 0x10344724bb187de 0x1f625d9c56d06b6)) (q (w 0x62401c4bb584aa 0xbac3328ace8073 0x2ede260842a8313 0x2b3a487c1c7121d) (w 0x12fc5484acf85d6 0x2ee614d82cf1182 0x2eee07a80f70345 0x2e3c5decb9f0c49))) (q (q (w 0x2db65b6879a977f 0x6925e0c5710f3d 0x2f0e32682d50196 0x2f1639d81fd0f39) (w 0x2f1e32681d1107d 0x21c25e4c2ef0545 0x28f4264428d851a 0x81c41f836b12c2)) (q (w 0xc341878299058a 0x21c65e087a0858b 0x2cb25e0c5710f41 0x2872225c14f0896) (w 0x100c47249819302 0x164c2ca83f70a2e 0x1f444ff83f68807 0xcdc225819e93ff)))) (q (q (q (w 0x2adc2c9444b8b2a 0xb1c20f8b3113fe 0x145c114830b061e 0x2afc4bc856b0666) (w 0xc0a20fc28d1052 0x32422545178256 0x235418682250452 0x112e14d8afd1566)) (q (w 0x19e418f806f0a05 0x1cd43cb89e90d7a 0x204c5ce4ab78f46 0x2e7606d8a5e9027) (w 0x4943964bcb8b8a 0x3ac46b4bcd8d5a 0x46420280bc91af 0x2f3e0798a8d084e))) (q (q (w 0x21ca5e8c07d046d 0x26041994bd38256 0x3cc54684c3148e 0x23cc3dd86b48667) (w 0x244c1788332948f 0x2902199c59b0a42 0xf8c2cd828d097e 0x131a546c9130536)) (q (w 0x8da5eac1c703da 0x1ae45a947fd8ffa 0x2f5e12a87fc96a7 0x1e025ecc5730ee1) (w 0x157c35d4bdb9152 0x12fc4fe4bdd8d6a 0x6ac0c44bdf85aa 0x6261a182ef15f6))))) (q (q (q (q (w 0x2a125f0c0730cf9 0x12045544a85845e 0x1ebe11887ae9553 0x265225cc4b30971) (w 0x4c459449958a4a 0xe601c801a9653 0x13b2405c5291015 0x30c54344ed8a4a)) (q (w 0x203e1a7880e950f 0x2cda47fc2f711fd 0x16645174b378a52 0x7ee0da81fa945f) (w 0x170a5f1c46d0b25 0x14a452a44ab8956 0x66e0cd85588b87 0x2c2a272c4b709c9))) (q (q (w 0x5ec57945598306 0x2bce0b98b6494ab 0x130a0fac1b703e9 0x113418744c38b32) (w 0x203e1ac880e889b 0x66a585c56317c5 0x29b4203419b895e 0x12be2bb85e2880f)) (q (w 0x226a536c2eb1779 0x2dc45324b658452 0x2dc65ec879a94cb 0x1fba5f1c3630711) (w 0x1dc43b98be584aa 0x1e845f2879a97cf 0x2e5c5c98be70ae6 0x89410b4be78dde)))) (q (q (q (w 0x9d613a8a4497d3 0x2a6a522c2eb0669 0x22ac3d08a9b84aa 0x1e6c0b585c110ea) (w 0x1bc4898573170a 0x22ac54d877297d7 0x170443a89130ee2 0x36c5dc4a9b905a)) (q (w 0x2a6c409816b0b36 0x20b45c9806f17d6 0x2cc40c681930322 0x11944944a9b82de) (w 0x112c25f82d497d7 0x119409e80170182 0x16c10b82290b2a 0x112e14d8ab3061a))) (q (q (w 0x114c228829d0275 0x2e6c4094bed8aaa 0x22ac5f385db0b52 0x64c0c8859b0896) (w 0x2a6c5988913031a 0x153a409c16f0462 0x2ae42e04a9b8692 0xe6c5584ab982d6)) (q (w 0x2fbe09386c29737 0x2fc6396845f0d59 0xc225f9c2eb1715 0x5dc33b43098532) (w 0x102c24c4bf58d36 0x5dc34a440b88de 0x5dc3314bf78ce6 0x2fee0b886bc97f3)))))))) (q (q (q (q (q (q (q (w 0x12725fec17111e5 0x5c45fc4bff8bfa 0x10e44b348f591ea 0x1f442c944398932) (w 0x25bc3f749678932 0x3006177833497f3 0x8945674c039026 0x1f62567c29b1566)) (q (w 0x301e5cb8c058796 0x244c41686ef0ee2 0x301c3cd4c099726 0x20b43778c090ae6) (w 0x9bc5d28b931226 0x92c1758c031716 0x204c19a8337159e 0xbac1384acf9662))) (q (q (w 0x300c5678335066e 0x15cc5a542719026 0x301e09187fc959f 0x30261de838f16e1) (w 0x2acc19b82251729 0x18346044b95948a 0x11941e585db0216 0x208c5cb8be71726)) (q (w 0xcdc5c58ba504de 0x9c46018b95148a 0x9c648988131662 0x163a409c4650935) (w 0xd7e25b835f17d6 0x9c62cd852104e1 0x2e5e2cd85290301 0x21060e085271081)))) (q (q (q (w 0x2f9e0e6852914e1 0x149c10786d513e1 0x14a44328b368dab 0x291454e4beb839a) (w 0x97e12f826517ce 0x2e5a132c52709ed 0x97c19b4c0384e2 0x2fee5fd869c84bf)) (q (w 0x592604c1770cf9 0xd8c49d4165824a 0xc0c3e989849277 0x276a3e9c5e5102a) (w 0x95455c4985823e 0x1f42b88b3f0f32 0x4e40878b9e9573 0x1fec261842f07f2))) (q (q (w 0x20fc0e38913051a 0xa6420982d303a2 0x2ae406d859b059e 0x300c489816f0326) (w 0x248a087ca7d0302 0x192c16285c5023e 0x252412a83cb115a 0x36c2b88b3f0f32)) (q (w 0x5bc20981931572 0x29f417782eb094e 0x300c489810f0302 0x2f5459b410f90e2) (w 0x2f9c294886505de 0x244c253810f039a 0xb1612a8c04821f 0x15c459f87990e6e))))) (q (q (q (q (w 0x244c3fdca7d00fa 0x296408781810326 0x2bf40c4410f90e2 0x3dc07a8a41153a) (w 0x2ee4487828d151a 0x244c2cd829b0a52 0x192c5e584c28313 0xf2c39688ad07de)) (q (w 0x1ccc4eb866b15e6 0x117c3d6428d8d5a 0x2b5443b82890efe 0x16f440c831f0246) (w 0x13fc5ee47ad95a6 0x16f444f87ad0d76 0xc7c58f47ad95a6 0x1aec5f28662921f))) (q (q (w 0x170440c85d9121e 0x36c1448a5f0b7a 0x1eb41f784c3175a 0x244c2cd807d051a) (w 0x21d42808584851b 0x26fc2de85c10cae 0x2fc439684ff00de 0x1ab439989d70cd6)) (q (w 0x5bc0c9828c8987 0x300c08781890302 0x19e42d485c8851b 0x27a443b81930bd6) (w 0x140639a86bd0f2e 0x6240c0816f051a 0xa36601810f1226 0x9542e4c06f0ff9)))) (q (q (q (w 0x2f1409181930cfe 0x21de3d1873b0d86 0x604489816f051a 0xa36601810f0312) (w 0x171416389851245 0x22b4261864b1762 0x1ccc398859b0796 0x5bc33589d71226)) (q (w 0x12f4215490f8302 0x2ec45d982c70a9e 0x1f43d6898587de 0x64c48789130b36) (w 0x6240c0828d02de 0x5bc2808c03021e 0x43c0c481811226 0x5bc0c088771806))) (q (q (w 0x300c08781891226 0xa3619a810f94b2 0xf2c45689710c95 0x1f42b88b3f0f32) (w 0xcdc1258281044a 0xbc44388a7d11ea 0x244c146818105de 0x26d45de4501821e)) (q (w 0xbbc175810f0a02 0x1fec4384501851a 0x48c03e85028ff7 0x2d4c31e86cf063e) (w 0x1a1243bc24b04de 0xf3c4218a291172 0xbac43b83368d0b 0x29f443bc18105de)))))) (q (q (q (q (q (w 0x604146810f0ff6 0x130a146c9130a02 0x194455b807d0f5a 0x2bcc3c344c391ea) (w 0x1e8c3ce86c30cfe 0x261454a44c38986 0x26d436c45019226 0xbbc28084c310ee)) (q (w 0x60419a82eb05e2 0x300c14689130312 0x23e2087ca59021e 0x4c420583f9087a) (w 0x8941848ba9026a 0xbac4a182810456 0x63419a833705de 0xcd417582ef177e))) (q (q (w 0x43c6018189031a 0xc260c6810e851b 0x2a22261c5710e6d 0x1e623d6c1fd15ca) (w 0x274a3d6c7ad0ae2 0x2fdc5fa84ff071e 0x130e03e84c30f5a 0x130c2b882550cf5)) (q (w 0x19ec5da87988987 0x126c1e185710e6e 0x60403e84c308ce 0xbc4087887114fa) (w 0x244c1468309066a 0x2f2453683348987 0x130c5c7828d0612 0x5dc57244c3821e)))) (q (q (q (w 0x2f14351867f0f0e 0x27dc39647ad8e76 0xd823fdc7330cd6 0x35c50a88b913ba) (w 0x153c4fe83f3058e 0x1dfa43bc56d15f6 0x16f43ec884f0886 0x12740b684590786)) (q (w 0xf741ff811f02c6 0x3d42a98ba901ae 0x35e20580db058e 0x35c215854d17bd) (w 0x102c2b68877097a 0x244c140822b036e 0x140403e82f105d6 0xd8206bc59b05de))) (q (q (w 0x230c4ea428192be 0xcda3ecc8430852 0x140403e87fb01ae 0x6044898c03066a) (w 0x9543d640d78ca2 0x1f417880d70cfe 0x244c60183350a02 0x92c58340d78302)) (q (w 0x19e43c08177066e 0x35c39a87970d3a 0x60419a82f10a02 0x2a0a06bcc031226) (w 0x19444e947ad823e 0x2e0c27f807d071e 0x1b3c5aa86d90c7a 0x2e3c19a82eb0a02))))) (q (q (q (q (w 0x130c48980d704ea 0x300c14681810612 0x18c206bca59021e 0x248c0478149028e) (w 0x22b432585c50b66 0x1f433e82550796 0x5bc0c681930d82 0x248c08f830e811f)) (q (w 0x5dc19b85c5044a 0x22b435086250c96 0xf2c17582f105de 0x23c33e833504aa) (w 0x1c1c3d089130f36 0x244c3cd808f1702 0x2d2a087c7070f42 0x95403787fd1226))) (q (q (w 0x64c360867d0246 0x1ce43d0816f031a 0x35c3d48707021e 0xb145c0867c828f) (w 0x1c1c3d0879b00fa 0x43e3d4810f0e72 0x5261788435179d 0x35c0a38913021d)) (q (w 0xf241b240d794b2 0xbc419c410f8c0a 0xa363768902828f 0x177c2e88001032d) (w 0x122000c1990b8e 0x75c00084a9095a 0xc1411d8223054e 0x17640fe87ef060e)))) (q (q (q (w 0x16f42e08819113e 0x22ac06b40498256 0x666232840281af 0x1722111c46517d9) (w 0x1b0433e82a78246 0xc1a184c1811696 0xfbc11144038512 0x19f412a83088447)) (q (w 0x90a184c1810f42 0x2bcc3c244a9946a 0x12b63cd86c10cfa 0x130e03e80490549) (w 0xcd455f82ef1729 0x107a280ca45066e 0x35c489859b0896 0x664396441f831a))) (q (q (w 0x1ab433586cf15e6 0x301a0ccc7350e66 0x15c459f86bf04aa 0x1f40fe830910e2) (w 0x66457683098302 0x6340b789131792 0x107c06b819314ca 0x47c1c586f28897)) (q (w 0xfbc232845308a2 0x1a2c3358af30e5a 0x16ce39a87330d5a 0x171e5688bd70ce5) (w 0x12f402e8bbb0855 0x1194111845308a2 0x171c3c0422387de 0x6340b781fd0986))))))) (q (q (q (q (q (q (w 0x171e0c9807d0a8a 0x134c0cb85cb0c75 0x14cc11c801f0a0a 0x21540fc838d13ca) (w 0x7e37988750bb2 0x170412a83cb15d6 0x1e6c34d86770256 0x171c3bf8b670f2e)) (q (w 0x166c03e85b30446 0x107c0c082710896 0x5bc0c681910326 0x35c48985830576) (w 0x9bc23a819883f3 0x666367833712ce 0x259a137c8f50611 0x9bc576430988ea))) (q (q (w 0xc240a48bbd136a 0x9c45228bc90332 0x244c0fc85010302 0xec445c419981ae) (w 0x11d424c849b0b2a 0x9d44da86ce84df 0x1ca4199826f0b66 0x9be52289130e62)) (q (w 0x7f43288ad10ff9 0x7c2e0430980fa 0x194456883cb15d6 0x1a6c33b877f16ce) (w 0x23d418487970f36 0x160c15d81490446 0x9c42cd807d04de 0x244c0fc85010302)))) (q (q (q (w 0x165200fc0d70332 0x11d424d83370a72 0x5c40248ad28613 0x2d4c5648b8300fa) (w 0x7c13a89b50c7a 0x9bc18481490446 0x9c40cc85450b36 0x7e452285010302)) (q (w 0x296406b89130576 0xa64560401f9156 0x666100889a8293 0x8ea0fcc0f51079) (w 0x3cc41f422380fa 0x3340c1811484df 0xcc42c085348307 0x9be137828484e3))) (q (q (w 0x6a40d680ff05f9 0x1d0a137c26f033a 0xc1214cc7470d4e 0xa7447d43339696) (w 0x9661728258883f 0x1a6c33082510fdd 0x112e1d4839a85cb 0x164a065c0cb1221)) (q (w 0xea404344d38566 0x31c06485548753 0xcb43e483028a0b 0xc2229ac5f70bd6) (w 0x2f408b4309831a 0x9240f481988a73 0x8341884199848e 0xa741f985548b67))))) (q (q (q (q (w 0x17264ce866a8b8f 0x45a1cac39508a1 0xd1421145cb880a 0x172419645d18692) (w 0x12cc25a853a8b93 0x1f6c12988268a77 0xe561ca88e48bef 0xa8a318c2530a61)) (q (w 0x1d941b042a3922e 0xb1231dc4330f26 0x17b439642c580e6 0xfb4472463d8efe) (w 0xda421243ed86b6 0x1b3e115806a884b 0x275236cc3271151 0x1c72379c7ab0ba2))) (q (q (w 0x139a383c669161e 0x1b6439d47c989fe 0x1fee35687330e6a 0x271a2d3c5a70655) (w 0x209e1a58349002e 0x45c08d82b501b1 0x20fe2848086907b 0x1ab2438c85d0301)) (q (w 0x1c3243bc68b02fa 0x17b436042dd85ba 0x17b63cd87a90f42 0x23e63ce899b0f0d) (w 0x1dfa47dcbef0f0d 0x23e4221890f97b6 0x14fa488c657109e 0xa4214495f94ce)))) (q (q (q (w 0xa943bf4967805a 0x267c2f881fd0b76 0x207c3a74971865e 0x1d2435787430e8e) (w 0x261603e8180903f 0x16f432b885f1111 0x198a444c5bb0be2 0x1e4a4cec17b02ea)) (q (w 0x15d43cd499f8aea 0x27a6095844293af 0x19a230bc7bb0c2e 0x1cc5f089f78aea) (w 0x110430e85dd0fde 0x275c38d49fd871e 0x275c4fe89e693af 0x604136866c93fb))) (q (q (w 0x1be435789bd1246 0x1d3a4dec12b0496 0x16ac4de86c31322 0x266c30e85f90b8a) (w 0x19ca4c8c24b0256 0x25c4491818104da 0x1d0c56883191112 0x19da4dec24b0f0e)) (q (w 0x25c4491818104da 0x1e743a383191112 0x92c4de812b1322 0x10cc29d84071342) (w 0x2dfa33bc459091a 0x222640a86551152 0x217c5e981750d69 0x1abc0b8868c92e3)))))) (q (q (q (q (q (w 0x25c60fe89709323 0x26444b881750d75 0x268447a826d0302 0x10d4219853b080e) (w 0x1a02203c459091a 0xc7c581448d82f2 0x26f61c78971824e 0x243a51ac01f13d5)) (q (w 0x275a533c7430632 0x5e439f4a6d803e 0x2a0e2ba86ca94fb 0x11ea544c47f1155) (w 0x188425283b50dda 0x2a560fe8bd2951b 0x2b5415282890771 0x2a5435d807d02ea))) (q (q (w 0x21dcc3190256 0x5b411d81d70586 0x1adc183807d0fde 0xc742ee85c50b56) (w 0x2a5430e89710636 0x4ac1c7899b03fa 0x21ca000c54514da 0x27a20ebc79b1696)) (q (w 0x266a11dc12b102e 0x21ac14042c39112 0x11bc23989d48503 0xf7453a886b0846) (w 0xe3c27f85ad11d6 0x21145bf831913ae 0x2e5a183c47f08b2 0x11fc22c831b8772)))) (q (q (q (w 0x1b403e88708773 0xd9c21480db02da 0x155c2a884b11342 0x195418185890512) (w 0x20540fb85bd0b56 0x27a411d89110c3a 0x11bc239828107ba 0x2a2422c83190772)) (q (w 0x2f9a11dc47f0256 0x12840cd818103aa 0x138c2af8585063a 0xf7444b86550b5a) (w 0x266c1408619102a 0x11bc239838f09fe 0x207c3a4874d0e8e 0x116409583070476))) (q (q (w 0xb4211dc47f1512 0x60416b80db039a 0x5d447388f30512 0x2b4435a83030c7a) (w 0x1b82183c31905fe 0x3cc34a817905ce 0xc1c4d083670852 0x17e42e285ab13ce)) (q (w 0x1d0c53387850cba 0x116411d877d0f02 0x22b211dc47f1512 0x110430c88750ca2) (w 0xa0424e83dd0786 0x29d42378473031a 0x2dfc27f838f11d6 0x116423f801f14da))))) (q (q (q (q (w 0x279a183c23b1512 0xc1c23f831d803e 0xf5424e423b8476 0x6e42588a40860f) (w 0x8ee3f4823a8773 0x266a31ec0c30ca5 0x1542328c8a9103a 0x187425085ab0806)) (q (w 0x4ac1c7899b0c6a 0x1b406d816c8807 0x27ac0e6885d05aa 0x2f1418181810512) (w 0x2c0c2e285ab03ee 0x1e7447c838f0c3a 0x116454688fb10be 0x18d611d878705fe))) (q (q (w 0x3cc35181790c2d 0xf7421489eb01b6 0x11cc4d0828106ce 0x1e5422c863508de) (w 0x8ec3a7823b0f0e 0x8ec51a463588fe 0x19da11dc47f0c6a 0x207a203c521080e)) (q (w 0x2a3422c84070636 0x22ac533431b8476 0x5f447385f30cae 0x1a543a186b505ce) (w 0x1164546831b0f0a 0x1e3218dc23b086a 0x1e242d684c50a42 0x18841ee841d0632)))) (q (q (q (w 0x12d43be886b0e8a 0xc6c54c84b10966 0x123218dc23b08b2 0x40c0440782ea) (w 0x1164546831d14b2 0x7c15040018636 0x6e443583b907e6 0xc7454c8000863b)) (q (w 0x611d82ff0636 0x218dc4ff0abd 0x23b2000c23b0906 0x2a3447c431d871e) (w 0x5f419685f1102a 0x1b0c22c885f05ce 0x28d43a7417d91f6 0x2a643d486a302fa))) (q (q (w 0x1e5411d847f086a 0x1ebc4fe40018002 0x275a0bec3dd172e 0x179a11dc9e70cb2) (w 0x1a543a1878105ce 0x29640c086170f0a 0xd9c1ee842901b6 0xc1c47a43b98502)) (q (w 0x8ea183c3b902de 0xd9c21480db01e6 0xf540c7849c8477 0x108c079817c8773) (w 0x5bc24e83770ff2 0x22ac18383b90476 0x2084236847108b2 0x5f600084751052)))))))))) (q (q (q (q (w 0x26b211dc3690fc9 0x3b408b4307839a 0x11fc0be448d819a 0x147c4aa417d9226) (w 0x11fc0be44c58a12 0x125e07b849682fb 0x11644f3840314d9 0x100e0be8b97003e)) (q (w 0x100c25b88210001 0x8dc29683bc8bcf 0x6040fe855f00fa 0x29b45bf838f14b2) (w 0x18642ee860b112e 0x279c09584430c3a 0x157e0b980188a5b 0xd5414083dd0a59))) (q (q (w 0x116445585e7003e 0x4201856302fa 0xbc4e8417d9226 0x12941b386ff0852) (w 0x11fc0be44038a4a 0x14b6219882082fb 0x1f7c3a445e79052 0x194e07989cc8c6b)) (q (w 0x60be85e70001 0xcc20bec85b0301 0x49c3e946778eea 0x1f4e59b8180824f) (w 0x1cfc40c83170605 0x1a445fe83350b7a 0x10d424780db058e 0x188c23f85d11086)))) (q (w 0xa2400b800d0026 0x2bea247c7570256 0x209c2aa848f08ea 0xbfc000834b0692) (w 0x3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1094496220117393467),(1,36271648783038509220282407),(2,15089733908562725388294),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(13,117660630597718),(15,14899749047),(18,900812295659192457),(28,963872585375948886),(36,710612040883680386502728474638),(40,66497229585940075653529739),(44,1071985919098216587),(61,133604085973038),(63,963856087936147489),(66,11678122127),(67,8781713157805590659276),(71,58336611211013523858350127),(75,1982551),(80,102816082534539),(91,8412715217688131215505),(92,534854176828936409132123234440),(93,990879889489027212),(94,116560246309013),(101,116010826260627),(104,8117409665079062012051),(107,138553364848823),(115,2028466291749516060052333485285386),(133,14631485530),(135,15052930518249933774854),(147,1022612225890252600466699935773),(157,914332989407846546),(159,119859250954395),(160,107214867234971),(162,12885614656),(163,869295345208918169),(164,968376736571383955),(178,32342123342418309883805710),(190,127556637876270),(191,11806208973588706598929),(192,1425454),(193,55616380669045303061651592),(196,76171292753258788578353335),(203,1324087979945549830),(204,589328374371474593181169139854),(205,4612231018310374096936),(206,7158165463545855164550),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(210,8412701704141543784598),(211,122105197422654854925770786),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,107214464712872),(223,23757471843),(226,100616656593031),(228,623993719630873345601433862279),(229,968374537145409671),(233,819750800968704134),(235,4746544413541805826861176191410202),(242,7969817691493806317718),(250,76473228902613686032736406),(252,8191340775807120760979),(253,1139513522344272026),(261,2434178864865468816020628893401122),(266,837765199746654346),(267,1053937981860438154),(268,1053944578930204810),(271,16616688737389691836617105506075492358),(273,166029410254886),(282,747789234827411408859177549871),(285,68916963040788673559994503),(300,11806461178465904492561),(301,13577348635934797078569),(303,1080970025723355296),(306,1062978719843737770),(309,106114617442449),(311,4503227304867550172907321269731414),(312,911220587444230069240163860512),(314,869295344739156113),(315,1085473625350676640),(316,8892294512816187121750),(318,7084346957107501006992),(319,4868293345967603203088656224075916),(320,601705962445645255844908597442),(321,1080969475564880016),(322,684627416971264024),(325,8043744303020015943879),(326,1135040711928553682),(329,102816485163155),(332,104580717454782197068726298),(336,837769598330101906),(337,8929296112644034846889),(338,1288079525166833696),(339,17833426938439130822189073),(342,114859759342597481028821024),(344,981902380739747986),(350,86742825904327642453377050),(351,256735418551492640),(352,794777152332065934835735330830),(353,594266229593942951750187581466),(354,4612194984013112664081),(365,1139543212648169673),(366,864791194214334521),(370,6125867102185684126416274194628622),(372,36269877760486248263516184),(378,106115288629401),(381,869294795721539736),(384,72845455256526777952116878),(387,8892402600856377237646),(388,1139539363484934301),(397,109412398870107955571154991),(398,13356005721448725102683),(401,123617277192009961460531234),(404,1080959577744744497),(409,777497073694638756173210673178),(417,125903880405126),(422,13577943169909817737264),(431,1139544311757291734),(434,1468220762355195910),(438,117661167575174),(446,1094495120404390089),(449,1094502817254269129),(458,8634076146574324023435),(459,15052993570294320398402),(461,119860459298954),(462,128656552321162),(463,7896048723000072126550),(464,13429788193594314203180),(465,134706416222357),(468,71939794188743398882230475),(476,999917878022185105),(477,1504261105521393734),(488,8892389112049741201553),(491,13577348635934797013040),(497,1094477526137757862),(498,12470512451469814947858),(501,8191327264458348347539),(502,8966171584196203208917),(507,134706416484532),(508,1089990970819895442),(511,119861331779735),(513,601709891675924437522531664046),(515,85772108046369),(517,999916226003312780),(527,1094498968963309715),(528,129207314825421),(530,67103352950441143818174599),(540,72846193346999095907319961),(542,999917328870596743),(549,121510666264714),(550,995407130629849244),(571,1360145915297792047),(572,139101979648157),(582,65289927079803932852248712),(587,8191327264457543311495),(593,999917329071677587),(595,16242262243),(596,71939720181063231424790694),(597,36271648728982117673140258),(598,8634058096986408550513),(599,963869287847886963),(604,1094502817254269082),(609,34458333872108710631170080),(610,1139543212648112304),(614,8966189605741135184006),(616,176473763954702),(617,139102986346675),(618,1621361843598065703),(619,3357573160184586780704),(621,72846377841457033391915177),(622,131957033337000),(626,76473598089726430331551910),(630,1094503917638303944),(633,1076485117055426698),(640,76473413581729104112574624),(641,32340979549718945017839630),(642,133605830647955),(643,869296444452053046),(646,1085496717980573866),(651,1414180314800414770),(652,1080994218401956012),(653,1292591923034980366),(654,1135039063399170220),(662,9335079443522672844994),(663,13577366650333239771216),(666,1059731987518848873676346228762),(668,534854176644378894203255701640),(669,132507124932816),(670,1085463727195668523),(684,8412715203391997026449),(686,131953610063959),(687,5387097863744825597981),(688,8966117537701804040339),(693,139104463192244),(694,138554908508345),(695,138554908508340),(711,16980418780),(718,14351864145614343323654),(719,8781483441235420299406),(720,14942159955973048975366),(721,720662262377971805),(722,15089887040847405711394),(723,1661864000654606384),(724,3514655),(725,3547451),(726,37783101309053563839332412),(728,3481873),(729,842270998598467723),(730,2351385),(731,3449113),(733,3383583),(737,8375632554165831827623),(738,3547423),(739,1094498968694874259),(740,792337845949288161273671057424),(741,65289853522512868277403784),(742,589318098502007870482451636358),(743,3285347),(744,122060287959235),(746,2629935),(747,2973999),(748,3481903),(750,3547439),(751,282280554095039643588122443794),(752,9298253512116161364118),(753,963869287847886934),(754,3383611),(755,1139532216323989698),(758,5111761502066994301455999783264282),(759,80273610948675),(763,34154552733070276633559054),(764,3547457),(765,3285357),(766,1026940025743884441),(767,14942313105852063088706),(768,1089951383434608754),(769,4169450593403546238990),(771,37783101309053013345042446),(773,3481935),(774,3514703),(778,1445706064028385354),(779,3394610782212584636438),(781,3514715),(783,1080944184179867760),(784,8966180598542350631106),(785,702641815480746012),(786,98967590600824),(789,1071986469458493483),(790,8412701692593316274330),(792,13577312604388730609711),(793,72846562326920965626806448),(794,8855301932278463569979),(797,977399330868134008),(798,102266997989527),(800,16443400371),(802,71939720181062681064751242),(803,8781695138456325701800),(804,3210003717241516040217),(806,8929061901822569136274),(807,8043735295270199910538),(808,37783101309053563839152154),(809,968375087236767897),(811,3416445),(812,3948017612971300880406),(815,3383659),(818,1026919683100868776),(819,1026942225639678146),(827,11806735945873540644896),(834,68916963040791419587575953),(851,1558304301049856026),(852,139103993299117),(866,8966117539901095764115),(867,14161502355),(869,819735405792378934),(871,918831641232777354),(872,864771402066083904),(873,11806208973589243494429),(874,9298240006265349996719),(876,114852565058373786924490781),(878,981864992377716826),(879,1053937981860438171),(880,11806479192865622130720),(882,190767415115790),(884,8966117539901095518355),(886,133605831188693),(887,14362820666),(889,601707776055753623271053623500),(892,11806479192865622065184),(894,842273746773524627),(895,130857051955366),(897,102816619602074),(899,111230030661435568656228406),(905,117659959230487),(940,133605831123122),(942,360328654267564046),(954,100065759207481),(981,1094495120471548102),(982,120960977551387),(983,1080969473349263407),(984,76473450479742294387491010),(985,2629919),(986,176473763954710),(987,1630361895557619754),(988,1292568831210160160),(989,1288079525166710806),(990,1292568830941724704),(991,133603213631515),(992,133606435258566),(993,8412692696941886718105),(994,3383599),(995,100617260703894),(996,13356005721448724906026),(997,8855509137451392762054),(998,8966117539901095993546),(999,1026940026280878283),(1000,134706416525492),(1001,873799495061995566),(1002,1058448728514674830),(1003,12550619179),(1004,68916963045298321239572630),(1005,11806425149669892284448),(1006,1292559484488859662),(1008,455617246170867498827846647840),(1009,130857723322563),(1010,68916963040788673358667911),(1011,1288079525166710798),(1012,1925335),(1013,1491031),(1014,1753270),(1016,8965991420966902775942),(1017,1288077325338148889),(1018,333304857480085518),(1019,596759038692839532856132255920),(1021,7707939643711617683618049972248634),(1022,1771099123350495248398),(1023,1364693503376097294),(1024,1094495120404332698),(1025,139104596893867),(1026,1445688469694529562),(1027,1139543212648366288),(1028,68916963040790872784912544),(1029,127558516924591),(1030,963850593868234838),(1031,1085489569477165209),(1032,2951812344557387202574),(1033,1139532766213963936),(1034,3383643),(1036,3416379),(1037,2580767),(1040,1139536064882999490),(1041,1139531664957218976),(1042,1071957328440713386),(1043,133603750527158),(1044,2072805),(1045,122060556427459),(1046,16913186940),(1047,963870386218524806),(1048,117660630564928),(1049,106114617548960),(1050,100617260753046),(1051,14564114585),(1052,16309330098),(1053,12550815883),(1054,534854175943384603354314457224),(1055,76473450493254742402875596),(1056,8670811988390934077609),(1057,122060220686486),(1058,12886392896),(1059,133055269830720),(1060,133606502391978),(1061,19647258394225192422604814),(1062,3383631),(1063,3416411),(1064,12765664863547799822362),(1065,2744607),(1066,360326455244308497),(1067,132504104575136),(1068,1876182),(1070,100617059385486),(1071,1134992872366907451),(1072,8929061886975671803965),(1073,8892357585203753402528),(1074,15973507238),(1075,2398328957551801188366),(1076,121508115734677),(1078,2398324453953180532750),(1079,1080985970856861853),(1082,3481969),(1083,6862891440529069260833),(1084,101717040799896),(1085,11806208971939372072977),(1086,19647110820272602746191886),(1087,105565532897453),(1088,102816753819802),(1089,19647258443769736931311642),(1090,1085492868750647490),(1091,73450582456316567458594962),(1093,19647258394225192691040270),(1094,8781474434036165386382),(1095,837765196256469035),(1096,1071985919098314891),(1097,16241590296),(1098,1085498367919128721),(1099,3481963),(1100,32342381569829139229523994),(1101,1026919682631098536),(1102,68916815340722098231640220),(1103,3416427),(1104,16980344941),(1105,122060489121946),(1106,139102986543277),(1107,1080943079768596527),(1108,14020088508102268911676),(1109,1974494),(1110,13577366650333239574576),(1111,8412710713540292042946),(1112,7084252354570109820987),(1113,999917328870465671),(1114,8412710712439907877058),(1115,9039931536143424225474),(1116,1026940026482163906),(1117,105565532823704),(1118,1139541005906608234),(1119,1026942225773822146),(1120,1094477526070509718),(1121,122060287877280),(1122,1094477526070542490),(1123,122060556279968),(1124,133603213631642),(1125,8966117539351138853014),(1126,13423198254),(1127,819734300642893839),(1128,999919527894032538),(1129,1288077324331466777),(1130,1094498968359362743),(1131,828762948898070675),(1132,37781330205426611501801486),(1133,999920077314203793),(1134,1053945129088696492),(1135,134156727967954),(1136,1292566082363932698),(1137,1022439175701061842),(1138,8634076146574324023500),(1139,11806479192865420607517),(1140,7896017208799139078230),(1141,4612172457219889520669),(1142,13356005721448725102666),(1143,106115221397657),(1144,1558304301117038621),(1145,1288061931168702486),(1147,1099011914909311159),(1150,999917878962176135),(1151,12953395353),(1152,896317493198766215),(1153,1135040711928479954),(1154,9298253517066983866578),(1155,1288077325875019802),(1156,130307027828941),(1157,133606435135689),(1158,16175161566),(1159,940906974040123966614305194044),(1161,1925342),(1162,139104395952333),(1163,1071980968544755881),(1164,8781695138458473398466),(1165,233651187531790),(1166,14020088512500382269497),(1167,1558296054712582203),(1168,8929224050653896777929),(1169,157232310468625),(1170,101167352135815),(1171,1558314197728321565),(1172,9003105606939157643476),(1173,37783101309053012942479389),(1174,101167351931015),(1175,360328654267564049),(1176,122059549286545),(1177,139102986576077),(1178,2398346976348357214230),(1179,508947441970790417),(1180,9298253519816232632522),(1181,999917878961037335),(1182,71938244396500788295458962),(1183,1288077323928805393),(1184,1558314196654506013),(1185,106115154288793),(1186,106115154313369),(1187,7383693401798483610300883088785451),(1188,1089970077414260850),(1189,8929224050653963935945),(1190,1288059731944095769),(1191,132506319511753),(1192,132504104468625),(1193,1067475172176052429),(1195,601707171482019217629267410998),(1196,133606502392010),(1197,1139544311555875029),(1198,1139544312159592629),(1199,596759038655833440422230089894),(1200,999917878961684615),(1201,102815746990219),(1202,129205166907531),(1203,999917878961627271),(1204,139104463233197),(1205,71939757254709658328088714),(1206,1288079525166628878),(1207,1089950282311655439),(1208,37782326473734976247775261),(1209,119859855179931),(1210,111229956946528963087958064),(1211,3394610777814538043406),(1212,9335142504363957059756),(1213,8965991420965225054342),(1214,139104530170037),(1215,2974031),(1216,1139544862251368625),(1217,131957033476273),(1218,1425423),(1219,8966198612941329727686),(1220,67103352950434546278785162),(1221,12214755382),(1222,118210788794518),(1223,2398346971401226027025),(1224,864776900563173409),(1225,873792346357121158),(1226,133606435012778),(1227,8154384218563153469494),(1228,14020088505352482938909),(1229,1558304301117038618),(1230,85771571175457),(1231,1876023),(1232,1026942224498704541),(1233,133605831155925),(1234,8781442908838572466311),(1235,981870491076804751),(1236,133606435135701),(1237,8892402596458196713614),(1238,8892402596457726746766),(1239,1071984269831037097),(1240,4503237206271727726765457439613066),(1241,8670987650769452613770),(1242,106114483224721),(1243,134156727574675),(1244,96768768688297),(1245,12550750355),(1246,37782879880570133010530333),(1247,1288079523354746894),(1248,1080983767806246939),(1249,68916963058810219499421850),(1250,873796744135131270),(1251,8966135548799832473746),(1252,1094498968963571890),(1253,1094498968963571893),(1254,101167352111254),(1255,39549157744366023161490262293113553030),(1256,8781668101465398689926),(1257,32644945066125572801159182),(1259,15704965226),(1260,130857051480199),(1261,8966144560948835467414),(1262,999917878962102422),(1263,8191327264456066646163),(1264,1071980967269425287),(1265,1071985919098724522),(1266,1657386792259026961),(1267,14631223386),(1268,1558296054712647739),(1269,16912924796),(1270,96768768688270),(1271,71939498793112749145948328),(1272,8781523980229606236330),(1273,8781523980229606236333),(1274,139104463184045),(1275,100065222795280),(1276,3948017612969488916494),(1277,864790096045736000),(1279,9039994589287724515478),(1280,1094505567106941094),(1281,8781704123665549222057),(1282,995415378779332754),(1283,8634076146023963771018),(1284,65289410570967669760229511),(1285,9335110971469245931693),(1286,1139539913509036205),(1287,102816753819818),(1288,8781695138458473472194),(1289,1504261105521393678),(1290,999911827956801684),(1291,8670987648018593210506),(1292,129208187142310),(1293,76170517971993845298364572),(1294,1139544862251368620),(1295,8781708649256550097071),(1296,1135028616763613340),(1297,995413179554291858),(1298,122609775304850),(1299,67103352950441142543122578),(1300,1026937277300359313),(1301,1071953480082710663),(1302,1004399485672153223),(1303,67404772608979124358602918),(1304,1085496717980590253),(1305,1067475719515660461),(1307,1139540463399272642),(1308,8634067138824709439682),(1309,139104597450987),(1310,131957033476281),(1311,1080994218401956011),(1312,1135040711928217778),(1313,131957033410728),(1314,106115154485408),(1315,10552519480646496944150),(1316,131955691233424),(1317,1135035757280059467),(1318,1071953480082833547),(1319,9335151511563212071084),(1320,941344690761965702),(1321,76472675432724834878128272),(1322,292764765258956817),(1323,7158178969947227742342),(1324,1818799),(1325,564564738694185799157019934888),(1326,65288783476248604570755208),(1327,157233317150742),(1328,157233317150746),(1329,869294795453210776),(1330,8855306450726129352848),(1332,71032620132100024831377546),(1333,130857656164570),(1334,128657760198762),(1335,101167351849095),(1336,1080994767620604070),(1337,76473561196237182260134059),(1338,12215091228),(1339,1103480874954039442),(1340,4612167953617443332110),(1341,101167352135855),(1342,107215268880409),(1343,76171182144862937689759914),(1344,981870491076845706),(1345,819735405792379001),(1346,130302598029450),(1347,12550594707),(1348,1974487),(1349,16980476123),(1350,76171292811808883946832028),(1351,1949911),(1352,9298253512116429856951),(1353,139104395952301),(1354,3948017612971368210479),(1355,130304678707373),(1356,8412710712440646025373),(1357,134156727894211),(1358,124806650757288),(1359,8412557571359201657000),(1360,1089950282312196177),(1361,981870489063325789),(1362,981896331747737756),(1363,1099011914909573335),(1364,1094495120471548039),(1365,123615100178949695544115210),(1366,8191345281055143190685),(1367,1630362445917413418),(1368,129758144315562),(1369,133603213631658),(1370,1094477526137757831),(1373,828762948696760467),(1374,1058470170803429546),(1377,73450914515723742782759046),(1378,8781668110261558829190),(1379,1094495120404078731),(1381,102816082665619),(1382,15704342615),(1383,1053944579063734315),(1384,119857236893723),(1385,10552519480646496944142),(1387,117657945169943),(1388,1491059),(1389,1982646),(1390,117660630597696),(1391,14630674522),(1392,837755298705260571),(1393,100953939833753197487767566),(1394,27505239328232134907527182),(1395,810742502202146832),(1396,12483190842),(1397,27505239328232134907527185),(1399,183623408468015),(1400,11806425149670160719904),(1401,508965587872096273),(1402,8855301948225745174700),(1403,995414824928854044),(1404,837769598330101899),(1405,16913424579),(1407,1099011913835569335),(1408,8191327264458147258515),(1409,27808651491857247890653210),(1410,10551947470166701637649),(1411,32342123247851515010088977),(1412,6491118844266153468700924303376398),(1413,16980533461),(1414,999916770792316961),(1415,1657386792259166225),(1416,15973810371),(1417,8966135553199758000274),(1418,16175055023),(1419,589330187723269991831885389990),(1420,1292591923102179357),(1421,4169256927621634277393),(1422,1914091971288039472),(1424,120960977617050),(1425,999920075770429593),(1426,601704753445912548736354107530),(1427,12953493657),(1428,102815948316811),(1429,8117346603139205382289),(1430,119857237680263),(1431,6899861494274374975636),(1432,1982678),(1433,1071985917487882413),(1434,11585037196439035723823),(1435,873799495061995695),(1436,4381530368342877992106098368331910),(1437,139104060121269),(1438,9664618512),(1439,16241524752),(1440,1103507265045233832),(1441,1134992876057927741),(1442,66498483964537087903039633),(1443,8117382631936224346265),(1444,9335079442970366541992),(1445,1053944579064004651),(1446,102266796187706),(1447,36835787227150),(1448,124259780731049),(1449,810742502202245148),(1451,73450914515723742782759065),(1452,8966198612941329768646),(1453,14362869824),(1454,12550815787),(1455,1026919682966642856),(1456,1288061931168702478),(1457,9335142501061798273197),(1458,1067478468093370536),(1460,1139544862251368629),(1461,73450656238788712510881960),(1462,94909975052706117684494383),(1463,8855491099955487432747),(1464,15705227370),(1465,12483739706),(1466,963869287847886903),(1467,15772442838),(1468,1139544312495554741),(1469,981887535050621074),(1470,16107044919),(1471,16107618416),(1473,981883686357368922),(1474,10201260055),(1475,10201260056),(1476,16107044951),(1477,117659825176744),(1478,8412557569709867106472),(1479,106114483200145),(1480,119859250659355),(1481,14362476560),(1483,1818670),(1484,73451025056554050428428352),(1485,8707921668563799457930),(1486,157240296595488),(1488,86447493964088853303517216),(1489,14362574876),(1490,16107880560),(1491,3948017612969488891918),(1493,8965959893569615552647),(1495,1135040711928520914),(1499,8375821726793006899350),(1501,1022435325195247754),(1504,16107069552),(1505,4908907690938239937623378380406934),(1506,9298212957725321977899),(1507,599230081260125701595305427030),(1510,981886983817609243),(1512,166029477404714),(1516,128657222738026),(1521,8560262142083443261511),(1523,1080988167665213608),(1524,1053939631262097546),(1525,101167352119471),(1529,7896075759992878497960),(1532,747788929053632133517843759151),(1533,1080949682677350433),(1535,68916963009263475698696345),(1536,106115154387104),(1540,79172890533913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c48184a10639 0x1fec2d6865507ba 0x1ab43928735064e 0x29d2247c7330e76) (w 0x27ac4eb8b7f0db2 0x1dd419685f30cae 0x15d45a145f3908a 0x11642f98845132e)) (q (w 0x1e7458c8ba08be7 0x22ec0a4465f8d86 0x2cb402d819f042e 0x17cc14d8ab3061a) (w 0x42478a5908f6 0x526544847f08b2 0x524203c4071321 0x29d419389ea8293))) (q (q (w 0x27ac16189d688f7 0xb0c0928a748587 0xb0e22c884508f6 0xb5421484c10bc1) (w 0x11fc161829b01e6 0x42478149086a 0x238a0a4c4591512 0x52420086ed085e)) (q (w 0x2cda0a4ca8d08fe 0xcb44f3824b05ae 0x2884578807b065e 0xc9c487865d0bf2) (w 0x11643a187870d6a 0x1ad454481750f02 0x52654681490e86 0x439c80d71699)))) (q (q (q (w 0xa32161c14908fe 0x27da146c423097a 0x2dfc53a808f15e6 0x5bc0c9865f14da) (w 0x11fc52c807b08b2 0x10bc146408f9442 0x283a146c47f0802 0xbec19a84e703ee)) (q (w 0xe3c4788619112e 0x29b45bf8a7509fe 0xa3450d843513d6 0x166c22c8189011e) (w 0x5241618a8908fe 0x23c06b89e6811f 0x23e546814908fe 0x19aa06bc6150fb5))) (q (q (w 0x1ccc356873515e6 0xa5410086648293 0xa365808a268313 0x2f42161c0f112c1) (w 0x275a23dc5f10f8a 0x624186448f871e 0x73c4d24189861e 0x74407b88c08983)) (q (w 0x16c096819e8bc3 0x17842f9cab31192 0x197e39689e70c2b 0xc742c2825b0335) (w 0x205443a88970caa 0x16b422083250c32 0xa020cdc4ff071e 0x11fc23784731532))))) (q (q (q (q (w 0x1ce40cd83dd04b7 0x1ccc39d87250e6a 0xc722c2c4590e62 0x11045bf8619112e) (w 0x12844f589d7071e 0x1e4a2d6c3dd08b2 0x1e243a2878d0336 0x1b0e23f8a588337)) (q (w 0x12c412d86150b59 0x8dc2ea867684b7 0x1ebc03e81f7108a 0x53c0c3818b061e) (w 0x123c408414f82de 0x4c4187807d03ee 0xdfc3d784c91312 0x53c24e83c31452))) (q (q (w 0x96c23786c30302 0x11fc54c89a106ce 0xf7422c89eb0336 0x1854237825b1206) (w 0x66e09681a2829f 0x23c000814f0b09 0x67c185414f9512 0x66a12dc7f1025a)) (q (w 0x78c265419b8262 0x96e098825a891f 0x23c000814f0cbd 0x81c17a82fa829f) (w 0x96c4bd830f1102 0x21e452d425b866a 0x11fc54c87e5093a 0xbd60f4847308de)))) (q (q (q (w 0xbd42c2c99f0e31 0xcdc19a825b06d6 0x63400f8a5916e6 0x53c047800108fe) (w 0x103457f408f8fd2 0x5ec491414f8802 0xbd6038866a84b7 0x100a206c00116e5)) (q (w 0x27e43a344039216 0xafc43345ad8d5e 0x1e84129807d02ea 0x36c2ba86c10e9a) (w 0x208429683670852 0x29640c08a89133e 0x297a2eac08f08fe 0x110430e85c502ea))) (q (q (w 0xa0421483dd01b6 0xe3c410852d06ce 0x1c64355871b0e1a 0x29640c085d50e2a) (w 0x11b4238847f08b2 0x97443345d5811e 0x100c1b0461580e2 0x11fc23884b514b2)) (q (w 0x23c252862112b6 0x23c23a85d50807 0x28744c08a628bab 0x23c41488208cbf) (w 0x152c596830c8fbf 0x13222a5c65f01f2 0x74c4c0837f0a8e 0x8ec47f8337093a)))))) (q (q (q (q (q (w 0x10a41f9854b0322 0xd9c52c88ab0502 0x20a41aa88b906ae 0x23c2ea840d0fbe) (w 0x11fc04784750806 0x6041ee80d683a7 0x1a2c1738a590502 0x1ce4392838f10ee)) (q (w 0x2a2439a847f0e66 0x11fc1dc814881af 0x179c4108a8901ae 0x1cc422c847108da) (w 0x11d4000872d011e 0x125c4c940d7811e 0x208429688c91566 0x5262e388f7096e))) (q (q (w 0xf8c07988bb1439 0xa0425f84290a8e 0x1484410852d06ce 0x23c23881490962) (w 0x35c0e9859b029e 0x232402d8ab2811f 0x244c23f808e80b7 0x11fc00f408f88fe)) (q (w 0x2a0a047c1d3011e 0x34009801711aa 0x1ca43b2834b0692 0x1e92000c001011e) (w 0x252a047c5750af2 0x67a06bc9a11532 0x52616a81cb01ea 0xb5416b82891105)))) (q (q (q (w 0x6020a7c1cd139a 0xd2c54d41cb848a 0xa0622f897083a7 0x1cb439989f90d59) (w 0x10360a088a28807 0x14b60b387bb15c1 0x2af22a3c07102d5 0x2fe22a5c20f154a)) (q (w 0x1e7c382879904aa 0x22c29085290a4a 0x138450c87988117 0x171e455879e89c3) (w 0xafc12982c10fb5 0x162215fc07d04a6 0x24ec1df42c1864e 0x100620087d88b13))) (q (q (w 0x1e3c06bc46701ad 0x1f4a2eac47f0ec2 0x1f4a2f3c2d70496 0xcb232fc24b04aa) (w 0x179e1978af10bce 0x277a3ccc0db0a8d 0x90c300814901ea 0x23c38f8761149a)) (q (w 0x1c144b782388fa7 0x23c38f81bd039a 0xef41b184e08fb3 0x1f644b78237077e) (w 0x21d45878533099e 0x17c42fa87c5109a 0x1e7c33d825d1542 0x24241ed44e19156))))) (q (q (q (q (w 0x208445584950b2a 0x10d44c687a706ce 0x1afc0ca832701e6 0x7c3a587610f1e) (w 0x23c38f8b3108fe 0x2a7c0ea81968cf7 0xb4c16a85d31176 0x8dc02581bd0b42)) (q (w 0x16ec3e281690472 0x17c406d80dd01be 0x1bc128833114aa 0x2104253419782f6) (w 0x22ec54f81e9122e 0x73429489cd05aa 0x2174036886683ab 0x1804526820d0496))) (q (q (w 0x75406d80f701ea 0x65c0c08529039a 0x1d7c3c7869f05ce 0x1d2c0bd87a50dce) (w 0x1c7c598847f003e 0x1541874197811e 0xbb43008199041a 0x14a40e689cd0dfa)) (q (w 0x11fc21a89610f1e 0x2cc4047871f01e6 0x944270832e83ab 0x61c33d81d50e0a) (w 0x1d2c59f817b032e 0x1c7c598847f003e 0x16a429a41d5811e 0x1afc43081231246)))) (q (q (q (w 0x1d2c0bd818701e6 0x1c7c598847f003e 0x12a2270c737011e 0x2cdc0e689131176) (w 0xcc443d824b0302 0x16ec2ec85f10116 0x1cdc0bd87610b82 0x7c3a5869f05ce)) (q (w 0x23c38f8b3108fe 0x20c2cf408b8f4a 0xabc004800f05fa 0x7344e682d50c9a) (w 0x6f45e1459f8a52 0x17c408f87c50472 0x2c1443d81690f06 0x167c382806f04a2))) (q (q (w 0xb9c39b817b0f1e 0x11fc00f874b0d3e 0x1e94047871f1662 0x22c3cc8b3f0116) (w 0x5ec0ea84e10117 0x11fc00f874b167e 0x756047871f1662 0x5fe09184d102fd)) (q (w 0x10d424c8401084d 0x22a200c47f01e6 0x1d2c59f817b032e 0x1c7c598847f003e) (w 0x1e3c0ea8401011e 0x22e047871f1662 0x2cc43c7818f0801 0x65e045808f0e3e))))))) (q (q (q (q (q (q (w 0x7c3a582530b8d 0x23c38f81cd0e0a 0x21f20eacb3108fe 0xb9c0bc81d500fa) (w 0x7c3a581970d3e 0x6f43d28b3108fe 0x23c38f81cd0e0a 0x10065448b3083ab)) (q (w 0x22c0c585d50935 0x2772268cb3108fe 0x36c3c188bf0866 0x1d843c7816b137e) (w 0x2e5a270cb3108fe 0x1d2c17381790fb6 0x1c7c598847f003e 0xd922cfc7a5011e))) (q (q (w 0xe2c1de83c1078e 0x1e0c00284550c0a 0x47c059812101be 0x5a40b589bf09c2) (w 0x167c2f885bb109a 0x1b9c3af84d10d7e 0x65c34f8179012e 0x2cc423f801f0e96)) (q (w 0x10043cf808f0e3e 0x21342c4816a8243 0x14a43e943658b76 0xd942f887db0302) (w 0x28a404c842f12ce 0x10043cf81210786 0x22c3b0878f00da 0x65c34f82e702f2)))) (q (q (q (w 0x2cc423f801f0e96 0x7543d2808f0e3e 0x60429482468133 0x17c419887db0496) (w 0xf0c514842f06ca 0x1e3c20081210f3e 0xb9c0bc808b0ec2 0x7c3a581970d3e)) (q (w 0x23c38f8b3108fe 0x48604c81d50f4a 0x2eec5e3828f0291 0x252425387d50422) (w 0x91c136826114e2 0x604294888d10ba 0x75404c812100fa 0x25c047871f0ec2))) (q (q (w 0x22e0458b3108fe 0x26aa047c0f507d5 0x1f740b540998a46 0x1c00780fa8243) (w 0x740ec821e81f7 0x8e411b80b30096 0x17142ee816b02d2 0x12c00241978552)) (q (w 0x8e411b80b3003a 0x16ec3e28a5f02d2 0x77c255401d80fa 0xcc40cb832e8097) (w 0x177458441978bf2 0x27c0b141d58bf2 0x7662fe849e813f 0xc9c57841df831e))))) (q (q (q (q (w 0xa3e2268ab0843f 0x111a1b2c1770d19 0x3c4d843eb909e 0x285c050854a8803) (w 0x2c4e7444d88fa 0x1dd416e400b8022 0x11560bc87f285bb 0x12ae23a818b0931)) (q (w 0xe6a268c5d10ea5 0x147c3f144e1801e 0x95c2d2454b8eb6 0x167e232800084af) (w 0x182c24a83c30779 0x5a45d385c108b2 0x14b439645a1871e 0x1f8c51b45a5948e))) (q (q (w 0x98c4f945c78a12 0x268424f45d38a46 0x19405680410226 0x11b42c689288227) (w 0x129423f847d0c42 0x18062b68afe8bab 0x1132302c12d1625 0x5e4469444d894a)) (q (w 0x47c22c84428c43 0x19ee54b830d0b2a 0x1a7e14d8abb1649 0x47c33d8a4b088d) (w 0x1edc5b8467b861a 0x7dc33d8619112e 0x128414d847f0616 0x1c040de82228cf7)))) (q (q (q (w 0x80454087b71182 0x1654185847503ee 0xc3423e883b152e 0x225c30e85dd0536) (w 0x2d743db42238c32 0x186444b82230f3a 0x59a111c4a10536 0x105c1e044198832)) (q (w 0x1f42e2860d02da 0x1edc38486390c6e 0x47c18581f70402 0x1de43ce838f061a) (w 0x8ca20bc4a108fe 0x5d412981bd0ffe 0x1aec5cc88c100fa 0x140454087970e02))) (q (q (w 0x7dc100899b088a 0xc2c22c848708ea 0x105c41d8a970b2a 0x11f42cc867b0446) (w 0x88e14d830d023e 0x8ce23f847d0215 0x8cc11185051625 0x11fc23e829b061a)) (q (w 0x1e0c2bb876a8447 0x11d40c68822882f 0x177623f8b308a03 0x1d82111c5830446) (w 0x252233dc7530aee 0x178c5b586e78aee 0xd6425989188dfb 0x1bf654e81bb0dfa)))))) (q (q (q (q (q (w 0x151a382c18d1489 0x644331868101c6 0x2532384c16f0326 0xdc055471f824a) (w 0xe7c14947378102 0x9b40508737101a 0xfc0f881828527 0x174c52b880d1136)) (q (w 0x1d4c05089f10526 0xe7c29185410ede 0x1fc0b7826d0e6e 0x2860b7826b0e82) (w 0x51e00d81470fd9 0x5bc0a383d90141 0x25443a040a184da 0x1a4c0a3c16f02f2))) (q (q (w 0x5c434940a18142 0x9ec359833905e2 0x5bc00d87ed0072 0x60e0b789508073) (w 0xf44056815503bd 0xabc1cf88dd006e 0x15040f885e31102 0x2c342cc83d90226)) (q (w 0x2840b7876f0ea6 0x1a4c0c187410072 0x60c3a0807f028e 0x44e0ba874080ff) (w 0x15c187427b8306 0xbc603180a90527 0xedc02089a103bd 0x22219cc0a90156)))) (q (q (q (w 0x1dbc19c839f05e2 0xedc2fe43d18ea6 0xdc01480ad0236 0xf6429f833907a2) (w 0x9ec3598b0d0b32 0x1d4c0a3869300fe 0xe4050816f0ede 0x45a03fc1830e82)) (q (w 0x25401481630906 0x55444040a1806e 0x19c2fe81df14ba 0xdc05080a5028f) (w 0x26c0a340a181a6 0x34c050839f02b2 0x1dbc3a981790d26 0x9e40c1874102de))) (q (q (w 0x2c341ec803900fe 0x1aca01cc1830e82 0x178a01cc03904f6 0x5bc4da8275148a) (w 0x26e089807f8fda 0x295c0ac8093022d 0x28617987ec8127 0x6c0b787530125)) (q (w 0x24e04d86b300fe 0x44e2418b450bf9 0x203406680930111 0x26c35981790d26) (w 0x2d12049c07f0e82 0x295c08b414788e6 0x4720c1c9a10082 0x23a404e824703c6))))) (q (q (q (q (w 0x60c06881df0bc6 0x6c597859902b2 0x1d4c3b781130126 0x20340668147161a) (w 0x1fc3a081790d26 0x60e0b7809b0d66 0xdb408e81f1091d 0x77c2f183d5013a)) (q (w 0x51c3b7875301a2 0x2a1c08b40d1819a 0x166406889a10082 0x334089801b165e) (w 0x1acc0bc8693101a 0x1d4c3b7816f0136 0x34603f8741161a 0x3440ad848504fd))) (q (q (w 0x2cbc08980930306 0x1dbc3a9880d019a 0x26c359801b02de 0x5e43498b0d0072) (w 0x562049c07f0e82 0x26c359806302de 0x7ac14980a481a3 0x34c51485e305e2)) (q (w 0x18c59480d101aa 0x5bc3b787530126 0x1a4c04d86b30036 0x24e03f874102f2) (w 0x127c068c9830995 0xb458685990072 0xdc05280ad0056 0x5e434980d51452)))) (q (q (q (w 0x26c359807f0e82 0x24c0b7876f0ea6 0xc3c1128af4828f 0xa40a38af70236) (w 0x5bc05280ad0102 0x24c01b801b0072 0x5e434980d51452 0x26c359807f0e82)) (q (w 0x77a0a3c76f0ea6 0x28a40a3806702ae 0x1acc3b7875301aa 0x1d040bc86930136) (w 0x7c4265414780fe 0xbc01885e30307 0x44c08e81171102 0x24c01b8147165e))) (q (q (w 0x2c340bc85990d26 0x6c0b7876f0ea6 0x26c359807f0e82 0x170443a89748127) (w 0x44e129807d02da 0x44c0c0809f1455 0x45c06d802f0062 0x1dcc0b783c30912)) (q (w 0x2c3401c8599023e 0x1d040bc8693006e 0x26c3598093073e 0x58a04fc07f0036) (w 0x1d4c04f81df00ce 0x5e4349816f0ede 0x1fc04d86b30e82 0x45c01480a4813f)))))))) (q (q (q (q (q (q (q (w 0x27c57b848502aa 0x1a4c01b8b0d02de 0x24c1cf874102f2 0x1fc00d809b0d66) (w 0xb401580d0813f 0x28a405280ad093e 0x27c06a815102a6 0x5e42cc8693006e)) (q (w 0x1d4c049839f161a 0x6c01c816f0ede 0x26c359807f0e82 0x1d044a187ec8073) (w 0x1fe01c867102f6 0x19c403f81730d65 0x5dc349407f8072 0xe601c867100fe))) (q (q (w 0x10e203fcb5f061d 0x362049c80f1342 0x11ec3ed409b881e 0x113c158409f84a6) (w 0xc342aa87590192 0x8b436a40d1852a 0x10ec1dc41139416 0x54605b8821028f)) (q (w 0x236c1f688c706c1 0x61c04941538326 0x220428486de8127 0x154a0aacb3b141e) (w 0x6c414a81891446 0x1c1c3864189936e 0x9ee45f849884f3 0x266418284fd0c55)))) (q (q (q (w 0x16d4080427f863e 0xf9405a80b102ce 0xcd40f48b5e8163 0x12944d940b5866e) (w 0x114409d84528203 0xa4e0ba86d28277 0xbc607a80f70c3d 0xce635a891f0d59)) (q (w 0x45c57a80eb10fd 0x5d4360439f823a 0xf462b983b98e9a 0x103e3c0812b0e69) (w 0x1aa21cc3dd088d 0x1b1c503443b809a 0x582227c00f026e 0x61c24d447b880a))) (q (q (w 0x31c4d3448f88ea 0x4641c288b48b6b 0x4b40ac4115822a 0x174e1318664870b) (w 0x2f422f1c527143d 0x94c456462b8f5e 0x29c11382168ccb 0x1ad623888a4814f)) (q (w 0x1e02109c213051d 0x2bba147c797174e 0xc3a363ca5f10a6 0x83c13246df9122) (w 0x134e2698a7a84cb 0x13d40fb838b0501 0x2502140c59909ee 0x20542dd81250832))))) (q (q (q (q (w 0x82a27bc5f10833 0xb04156824d07fa 0x16e432a8181029a 0x1d940928419166e) (w 0x15ec39087910dd6 0xb5c22f85730aee 0xc9c19781dd0496 0x15cc27b874d11ce)) (q (w 0xbf407788c083bb 0x1d942f98ab503a2 0x25c0ee85730d82 0xefa105c1af036a) (w 0xdd402542ad8796 0x82c39042c18a62 0x19a2105c5730af6 0x16ec469437580e2))) (q (q (w 0x220435085f1023e 0x664176824b0662 0x7341f1824705ae 0x32a1dfc4b10a52) (w 0x235458987590ada 0xefa065c29b11ee 0x25a1dfc0970ae6 0x66c36043fd894a)) (q (w 0xff446e441983a2 0x25c14d806d077e 0x32c2b98418877f 0xff620980970b06) (w 0x92c2798a2b042d 0x16c55984a50336 0xb5c06d86c110ce 0x15cc1fe83e31182)))) (q (q (q (w 0x25c2c180cb077e 0x220444d40cb8826 0x32c46443bf83c6 0x10fc04b820b0fd6) (w 0x23b2065c14503ba 0x152416a420b8716 0x15cc065873887fb 0x1066424879a8197)) (q (w 0x10fe4f781c10951 0x12a63388b070ee1 0x13ce01980311181 0x235227bc02b1755) (w 0x1c1e0cf81a30692 0x141239bcab3150e 0x2a1c16a88c9097e 0x136c319475f8536))) (q (q (w 0x1de62dd8a6089b7 0x19f23c1c4b516c9 0xfbc5db479980e2 0x5cc336479d9392) (w 0x18ea3cfc99d0d5e 0x12040fc463b885e 0x1e9624087cc83f3 0x235a3d3c2090a19)) (q (w 0x11a448a47cd85da 0x130629484c088d3 0x1cda3e9c47d1025 0x14a44d7473780b6) (w 0xd7e258835e8fb3 0x8ea3eec45f1379 0x44c132423b86aa 0x9965888a108227)))))) (q (q (q (q (q (w 0x2022005c1bb0015 0x5d40bf41bb88fe 0x5560da815482ff 0x257a342c47f0d09) (w 0xe425447df8a46 0x84e4b282128953 0x44a11dc3590475 0x5ec30a41138f4e)) (q (w 0x1f9628f883e8c2b 0x54a379c4810de5 0x1ee40b4415388fa 0x29623dcc06f04a2) (w 0x4e42d947ef88fa 0x1fce0c684988b67 0x1aca3fcc47d003d 0x26fc23f818d0e12))) (q (q (w 0x2354377470982de 0x2dc459884a504fe 0x250422283dd0716 0x2e8c22f8125124e) (w 0x20644278657105a 0x2e4c03887090b7a 0x64c0c687f90216 0x9fe00f847f0b32)) (q (w 0x1b043c289270f35 0x116c2ff44458f52 0x8841d045ff88ba 0x121c2ca422189c6) (w 0x1dcc284890d0743 0xbac17786248ff7 0x24bc1e485fe8fff 0xf26092838f174e)))) (q (q (q (w 0x202626f88bd0b29 0x1aa43ff865f0699 0x170443a88090796 0x1b0433e8785137e) (w 0x6340b787f90eca 0x7c13f84870326 0x7c1d0827e869b 0x12944f082d28743)) (q (w 0x2dac17781c71586 0x163c23f85990ff2 0xe84288801f090e 0x7c23f8b3104fe) (w 0xbac2698a6485df 0x9fc0c9852b05de 0x1fea175c01f090e 0x11fc1a682eb0ae6))) (q (q (w 0x1eda175c01f04fe 0x18fc44f81bf0442 0xf242de892f0c4e 0x1dc43848125071e) (w 0x1dac338876d0d66 0x5bc3fc85730ea2 0x9fc2c18193031a 0x1514175801f08fe)) (q (w 0x10541f542218a56 0x26fc1c785bd0fea 0x1e143bb879b024a 0x2bcc3b8427f8d82) (w 0x2e945c98ba30ae6 0x11fc13f81930216 0x9fc110816f031a 0x63400f847f05d6))))) (q (q (q (q (w 0x11fc59887f902de 0x11fc5c94221803e 0x884038801f04ff 0xbae42b82218326) (w 0xbac13b8bf30669 0x9de00f847f0442 0x42175c47f1715 0x1bf2177ca6914d6)) (q (w 0x1fe400f859908fe 0x2acc2ee801e869b 0x88452281b7016a 0x2d4600834c816b) (w 0x168a05ac221148a 0xd362238441023e 0x1e6c29984fd0469 0x17641e582550636))) (q (q (w 0x1bbc2b9889f10ea 0x16f42e08ba51726 0x2e4a11aca5f0216 0x2e1c071823502ee) (w 0x7dc1c58994846b 0x12a4575831b926e 0x1cac01c82550256 0xe863b586710ee6)) (q (w 0x8841d089450469 0x1fe405a827708fe 0x9dc12f42358bba 0x8d412fc1810442) (w 0x9ae110826b046b 0x1fe43828b8f0df9 0x8d413a847f0b32 0x88452242358442)))) (q (q (q (w 0xfae5ec85ec8793 0x24e41e4835b0add 0x23ac32a838b024e 0x129414084fd0b16) (w 0xc7c22f8a9507d6 0x42c3778ba315a2 0x1fe42c1827708fe 0x8d405a826b0302)) (q (w 0xbba093c47f1662 0x26d45b542358b32 0xd7c11087f904ea 0x2bcc3cd426b88fe) (w 0x9ac1d08b930ae6 0x20b40858ba51746 0x2d413b87f90792 0xa062ee812708fe))) (q (q (w 0x9540b9831b054d 0x25741358ad11726 0x20b45d286ef1746 0x11fc05a82770ff2) (w 0x97c14085dd024e 0x7a45b583a2816b 0xcd4414859314a6 0x11fc23a8501066e)) (q (w 0x11fc11087f9105a 0x49e05a8705024e 0x49c13a8b8f1715 0x88423f80b50e0a) (w 0x3d40d5401f803e 0x78c1fe40b581ee 0x1f62093c599122e 0x886518823509b2))))))) (q (q (q (q (q (q (w 0x28340808af91481 0x8d45f382050226 0x110a089c4a50442 0x147404342218dca) (w 0x9ae18789c684bf 0x9d62cc86df1365 0x50c09f804f02c5 0x1a2c1738738809f)) (q (w 0x9de261879a827f 0x1a220c2c1851065 0xa9e35082818aea 0x7b63ec81ed1371) (w 0x1a9a177ca970b29 0x814080431b8256 0xedc1d684f48203 0x2f340b442058b32))) (q (q (w 0xa7c2aa431f95a6 0x1540a1433787e6 0x191410182488743 0x3c04142038b32) (w 0x2b8c38a43a38012 0xf265258786875b 0xfae271897f0779 0x2c5a1fec7c30919)) (q (w 0x11060d785990b86 0x217c35683270e75 0x13e027815c8953 0x13ea269c2690ba5) (w 0x13d227dc4f50f06 0x12742cc849f0752 0x13d602180b88753 0x6c295c01f0fd9)))) (q (q (q (w 0x3040d185548037 0xe642138453138a 0x11fc3d283ef11fa 0x16c10b8ab28733) (w 0x168e55a85f28b17 0xbea2e1c1350c59 0xf5c19545d3803e 0x197432d85f910ea)) (q (w 0xe1606683848657 0x22e451483d910dd 0x22da0ddc9310376 0xf5e23a84ab118e) (w 0x4c00b855f0c45 0x2bcc38d44ab801a 0x157e38e86ab0cd2 0x2daa2f6c00115b5))) (q (q (w 0x29cc18544f589ea 0x2f8a313c29516f2 0x24415684cf006a 0x21d42d8860b161e) (w 0x2dea01ac25d0796 0x2e408e80bd019e 0x2b428a843a8123 0x45a21dc8950156)) (q (w 0x5b2267c11b056a 0xe441c6836f01ce 0xce441089e90256 0x1a9435c86b10d5a) (w 0x11d422c847d0d6e 0x11fc00d88150b76 0xe4639f85d481cf 0x1d1c1c888510e95))))) (q (q (q (q (w 0x1abc3a0812511e2 0x8cc23a845908fe 0x11d423f8ba28723 0x8ac0f480148b63) (w 0x2ac08d84cf107a 0x59c03680db014a 0x18fe0928175137e 0x11fc04b835f0b62)) (q (w 0x121c242846d08ea 0xe442dd82330906 0x18fc35945b1902a 0x11fc1c885b10ede) (w 0x121c242846d08ea 0x20542dd82330906 0x2e4559887e8723 0x13d2112c1b5044a))) (q (q (w 0x2dea27ac89d03d2 0x27cc38045b1950e 0x2e9c14784030fb6 0x2d6c5d181750526) (w 0x4ac18786ac851f 0x13e4147811f024a 0x1ac542843b044e 0x166402680950896)) (q (w 0x11d422c847d08fe 0x1b4243848508e2 0x1ab4440807e812b 0x7a408f81250256) (w 0xc3c2da830a80ff 0xa3e31e8538844f 0xf741f085530d7d 0x213c27c84430b1a)))) (q (q (q (w 0xe2c1c785bd0d76 0x11642cc897702da 0x3c130808887c3 0x133c41e8b530012) (w 0x2ccc1c583388877 0x89e5af8b53044e 0xe7c356823f07c1 0x3f44178509061a)) (q (w 0x89c1768b3b055e 0x16f4427899b0d76 0x36c082802902da 0x11642cc86b30876) (w 0x1fe03f81e900da 0x2d6c113c1750661 0x254056824b00fe 0x11b423a847d08fe))) (q (q (w 0x8cc2418487090a 0xd641a783910be2 0xbb407e423f85ae 0x1c0078011107a) (w 0x2ac0f4822b0d9e 0x11d423f823f014a 0x121c242847108da 0x25a008c3590906)) (q (w 0xac400d822b8aa6 0xae405e80cf0122 0x11fc008811d0172 0x121c236847508fa) (w 0x90405640118906 0xb34009806b0112 0x6d40dc80fd1042 0x2e405e80cf0052)))))) (q (q (q (q (q (w 0x11d423f811d0236 0x121c242847108da 0x89c39f406b8906 0x11f423f882100fe) (w 0x120c243846d08ea 0xb5c1c885f10466 0x1fe125801100d6 0x1fc35c82270e89)) (q (w 0xe442f884750496 0x1fe008806b05ae 0x4940ba8ba70eb5 0x2a14358873f0fc6) (w 0x1fc056804d012a 0x1664036806b05ae 0x121c242847508b2 0x441c885f10466))) (q (q (w 0x1e3c2bb876e80d7 0x1b3c009882106be 0x4403580a50156 0x1214238847508fe) (w 0x14ec1434011890e 0xa0a035c1b3036e 0x1ca43ad85e30fca 0x64038817f174e)) (q (w 0x4c00b83470e7e 0x494125834b001a 0x1cd401a866a80ff 0xcbc16b83170122) (w 0x17042dd85f1044e 0x1c45c94089937e 0x121c236847f0112 0x1fc410824b0906)))) (q (q (q (w 0x11c411984750f3e 0x44035847d08b2 0x1d2a044c599090a 0x2562d685770baa) (w 0x2243a0866d00e2 0x11d43cf807f08fe 0x116423882330022 0xb6c2d6408988fa)) (q (w 0x121422c866d00e2 0x2ae41084750f3e 0x24415c8a3b0805 0xb5c18b811d0172) (w 0x16ec2f88227065e 0x24417a423f937e 0x89c19782d7062e 0x36c0b385bb0be2))) (q (q (w 0x9a4131800b099e 0x2ac11f807d0302 0x11f4092807f0112 0x121c238846d08b2) (w 0x11d43cf82330906 0x1214008806b0496 0x196435d400b8b32 0xae406d86ad1476)) (q (w 0x47408d80b90122 0x133a03fc33105ae 0x151c11284f501b6 0x11f42dd809701ce) (w 0x8cc241848708da 0x208423f86b30f3e 0x1664242806b0d62 0x11d4008866300e2))))) (q (q (q (q (w 0x36c2e085a48113 0x1af408d8091006a 0x17c4198807f05ae 0x198c41080710112) (w 0x11f400586b10d5e 0x120c243846d08b2 0x92c23a879f0466 0x1664242801100d6)) (q (w 0x2f4434830c8017 0x8aa035c117099e 0xae405e80cf0562 0x11b423e811d0172) (w 0x6c23a8483090e 0x20d417c407f88fe 0x4142cc824703c6 0x13e42d64089856a))) (q (q (w 0x1ebc315833103ee 0x121422c85990a7e 0x33e03e84750f3e 0x17c4067858d0455) (w 0xc7c2e085bb0bb2 0x11d43cf847d00fa 0x602067c47f0036 0x3c22580cf0112)) (q (w 0x11f415a80d9017e 0xb5c119846d08ea 0x1c34369870a8113 0xb5c164857b0d56) (w 0x36652a85c8819f 0x1d2430b84150559 0x1d1433680ab0e4a 0x60403e80d90e7e)))) (q (q (q (w 0x182c2f880cf048e 0x36c29685c10b76 0xb5c1478089022e 0x11fc2cc801b00fe) (w 0x120c243846d08b2 0x11d4008879f0466 0x2543a0407f8016 0x1e7c22c847f0e7e)) (q (w 0x2260c0807d08ea 0x14540aa81f11139 0x229c33a853f0a82 0x1e7c2cc833110f6) (w 0x1aaa04ac18105ae 0x3a408f80971192 0x26fc0b581690d66 0x22404a85f10b76))) (q (q (w 0x11f423f818100fa 0x22623a879f090a 0x20a40358a81077d 0x914100820d0122) (w 0x1fc0488089048e 0x11b423e85990016 0x441198483090e 0xb1c188400b88ea)) (q (w 0x2f4115406b8122 0xac408e80b90572 0x15402b806b0036 0x20f401480fd0106) (w 0x120c008800b0746 0x11f423a846d090e 0x219c5ad406b88fe 0xb5c16482430496))))))))) (q (q (q (q (q (q (q (q (w 0x3f4041805700d6 0xe8c41e80db0052 0x1e7c005806d010a 0x11d423f85990022) (w 0x2e241848708da 0x100c01a87b10e69 0x4649180710b82 0x15e23f80970035)) (q (w 0x2082035c47f0fd9 0x208203fc73f0e8a 0x24623a86b90d62 0x25639887291041) (w 0xe1c02080110cd5 0x1ab43928095024a 0x116423e87310e52 0x120c242846d08ea))) (q (q (w 0x95a008c00b0466 0x5fc1cb825905c2 0x1e2c37187a10da6 0x5fc35d40958d7a) (w 0x2542a088070496 0xd041ef891f071a 0x88442780350be2 0x16f42e085bb174e)) (q (w 0x2e4c1b7892300e2 0x121422c847f0b32 0x11d4119812b0906 0x6c0058041070e) (w 0x60201ac01108fe 0x2a54581806d0a7a 0x1f943ad838f174e 0x11426e834b0256)))) (q (q (q (w 0x12cc0f98821001a 0x256238845908fa 0x2c44410835f0f1d 0x11fc00d85990aee) (w 0xd40488317012a 0x514008800b0466 0x242008c47f0036 0x1e7c020807f02ea)) (q (w 0x1b9c3b7403588ea 0x11fc0dc81b706be 0x34417c8b3880ff 0xc3405e80970e0e) (w 0x5c3a9813d061e 0x1fc410834b0026 0x11f423f803f006e 0x120c243846d08ea))) (q (q (w 0x25600580350022 0x3402281f31621 0x6cc03f40458b32 0x2c04a80451042) (w 0x6b40d5889c808b 0x15ac434897a80ff 0x9f40448783022a 0x22745438acb1376)) (q (w 0x104119848708e2 0xd64021803d00fe 0xd40088045069e 0x25623e84750016) (w 0x1fc04a87cd0fd9 0x4423a847d08fe 0x10c1ac834f006a 0x1fe0058045007a))))) (q (q (q (q (w 0x2a7c15780fd0229 0x2560da8b7b017a 0x2acc4b489f50445 0x81c04d811501fa) (w 0xf40078095113a 0x11b42388487069e 0x11d4021847d08fe 0xd4008804506b2)) (q (w 0x2d8c04440978016 0x16642e68ab303ea 0xf4020834f0466 0x11d4021847d113a) (w 0xd4008804506b2 0x25c17c800b0212 0x3c04a889d040e 0x11d423e847f00fe))) (q (q (w 0x44243847108da 0x10c1ac834f006a 0x2e0058045007a 0x2c008c01f00d5) (w 0xd65688bcc8017 0x1fb40fd805b0d3d 0x2c0088b6b05fa 0x11fc2ee835f08fa)) (q (w 0x1f456787fc807b 0x1bbc32c879a8087 0x6c2b9810b170a 0x442038459008b) (w 0xf423f807f8016 0xea201ec47d08ea 0x121401e8511094a 0xd7c5b58483090e)))) (q (q (q (w 0xf623e847f0bba 0x116423e847f0089 0x11d40058011080e 0x16c40e082d48017) (w 0x2c3f6829b0b16 0x6bc23a847d08fe 0x2192005c5dd007a 0x17742cc85d5038e)) (q (w 0x11fc3f6800b007a 0xf62b286268017 0x14242a582db1041 0x137c00581b9090a) (w 0x11401e8b30808b 0xf6005847d08fe 0x159414a818911b9 0x6d423f803d0bba))) (q (q (w 0x1fa01ec00b0372 0x11f423f803d08ea 0x2c2b281d30baa 0x2bc0ce400b8bba) (w 0x3ec14485df124a 0x14d41978517043a 0x1e1436083170c92 0xb7409f87910eca)) (q (w 0x17c42de88190b52 0xd400d88d30b76 0xb7c16c82d7080e 0x11f423f82e705c6) (w 0x1b041498738807b 0x16ec2f8803d0ae6 0xd423f801b11a6 0x6c2bb840708fa)))))) (q (q (q (q (q (w 0x11fc00d814508fe 0xf45c3801a807b 0x1f40e5403d88fe 0x1cfa022c59900da) (w 0x28a40ef407f82ea 0x1fe03f86b08113 0x179a04ac79f0112 0x5145d287ed062e)) (q (w 0x25e23f801b0dde 0x6c04dc5730ec9 0x2ac04b8ba28157 0x11f418f85bb0be2) (w 0x11fc00d83d108fe 0x63c13380a8812f 0x11fc1d883b71726 0x1b403e818100e2))) (q (q (w 0xf40058595012e 0x22444688268157 0x11fc2cc80ab1726 0x1f40c080710b1e) (w 0x164c2b1809700da 0x2ae01e80570016 0x2dac3c1822d0089 0x159404b80ab008b)) (q (w 0x11f423f85950b26 0x25e02b800b0b1e 0x9a421f882709b5 0x10a055c1af0362) (w 0x60404d84db0496 0x144c2b180950156 0x16642ca85930a12 0x11fc00d800b0b1e)))) (q (q (q (w 0x15c01e847d006a 0x25f45b5403d812e 0x11fc005858f0a2a 0xf404b805708fa) (w 0xf6008800b0b2a 0x2e0c2c982b902b9 0x1b40c5888d1656 0x151c0b581810ce6)) (q (w 0x7c3a1817908aa 0x166408f812b0e2a 0x11fc00d800b08fa 0x22340c04043807a) (w 0x1b4386807d0cda 0x2540228594812b 0x5b449f816f0ba6 0x38c021862111a6))) (q (q (w 0x6c2c7847d0b32 0x2c02b897d08fe 0x71c09382d28087 0x1e6c4478aae808b) (w 0x25627e86a91466 0x138c5a584a103d9 0x1e6c10c838f09ce 0x71c02284e501f6)) (q (w 0x42c3b2809516d6 0x16542c984fd0fda 0x6c2b9897d0b1e 0x15c02185bd113e) (w 0x1a8423f847d0016 0x15ec23f801b0ae6 0x11fc377847f0036 0xfdc06a804e8087))))) (q (q (q (q (w 0xbdc2c98b6b002a 0x11fc4778501164e 0x61c005858f08fa 0x5202bc03d0086) (w 0x8bc0348117007e 0x5740b1800f0182 0x1f441ad80d5009e 0x19c044401587ee)) (q (w 0x2c2c7816314a6 0x13e01e8043030e 0x1a6021847f0141 0x1f1432185331749) (w 0xdfc26581bd0472 0xddc03e87af0786 0x28c1b08181093e 0x25cc49e810d0222))) (q (q (w 0x57c05d81630742 0x2a4c23c822d045e 0x16640348b6b0f06 0x158c27e805708fe) (w 0x10c0c38595002a 0x164c23e858f007a 0x16a40b640698016 0x36c0de82390bb6)) (q (w 0xdfc1c0811b0996 0x127c1bb807d0f5e 0x17f41b080890302 0x2ec08f8973127a) (w 0x8b4117822902be 0x11f42cc8a9308f2 0xf402181870b1e 0x164c2b1859500ae)))) (q (q (q (w 0x1143f640578016 0x14641d8849f020e 0x762022c18708fe 0x26c0228513110a) (w 0x165423f801b0b1e 0x61c52985930ac6 0x11601e800b0086 0x1142528b57138d)) (q (w 0x294c0668a2508fe 0x158c01e8043030e 0x15c5b5800b0b26 0x164c00a847f00d2) (w 0xf402181870b2a 0x116005858f08fa 0xe82044c09b0111 0xedc052815f0176))) (q (q (w 0x11401f80890762 0x158c034805716d6 0x11f42ca8593002a 0x11fc00d800b0b1e) (w 0x5601e8043030e 0x19a201fc17b1635 0x13a022c70d02f6 0x34c2c989730ad2)) (q (w 0x2c23e81b5168e 0x5401e8043030e 0x163c5a48b8c802b 0xd5c1fb8592807b) (w 0x13e04d87528087 0xf8a02bc4f306d9 0x1af2034c1c70306 0x169c299408982ea))))))) (q (q (q (q (q (q (w 0xa6c2d887c6812b 0x11f423f87ed012f 0xa6c30288c88137 0x11fc277809b00d6) (w 0x17742c98565007a 0x2c2ca847d002a 0xc2c2a482748137 0x5423e809b0143)) (q (w 0x26e2ee800b0b26 0x168c2f981e91455 0xa6c3e3858b012e 0xf404d804f00d6) (w 0x16642ee85930aca 0x54005847d08fe 0xbbc14d85dc807b 0x1ac0058015007a))) (q (q (w 0x1aa435a8a388017 0x1654114830b0c82 0x6d42c983f706a6 0xf61298532802b) (w 0x1e6c360807d02c9 0x233404585710f0a 0x36c05a89630a52 0x5459889ff0b36)) (q (w 0x125424c83c302de 0xfdc3e8804306a6 0x1aa42c981b50016 0x2e6a00ac5950452) (w 0x1ad428882090426 0x252a021c01508ca 0x6d41fb404f9172 0x12a04bc01508da)))) (q (q (q (w 0x1f6c2f385310552 0x18642fc88750ae2 0x1bec129899b0c3a 0xe43a087730ee2) (w 0x47c2bb801f0dae 0x200c2c8830f09fa 0x14a422c821b012e 0xdbc021800b0b36)) (q (w 0x22c00a81b71042 0x19ec00a8465082e 0x1d842b8863a8087 0x13c41040978ba2) (w 0x6dc0058043012e 0x22ac00a84650d6a 0x119409e40158016 0x1d7c114859508ea))) (q (q (w 0x166c559805b1192 0x53a00ac00b002a 0x7c3a683170246 0x59c06d86c10e72) (w 0x10e36087390246 0x1c84483847f0035 0x1b0439c81230086 0x1b0439c8b61130a)) (q (w 0x25e25285048087 0x26e18b88050525 0x1de2051c17b0f71 0x2ae0c086ef0246) (w 0x5342d783a500c1 0x394155859d0296 0x59c174807900ea 0x1bac3b1862102d2))))) (q (q (q (q (w 0x22f42c387a880c3 0x7dc20c407589fa 0x12942a8855700ea 0xc0c0fe8b4b0512) (w 0x1842de8819060a 0xcb4578824f049a 0x17c42dc8655065e 0x2cc409180a30156)) (q (w 0x1fb400f874d0576 0x18637781810eee 0x11fc1f48431084d 0x1e62b8874c80eb) (w 0x22fa055c5251401 0x24c1b240b5828e 0x2e63a2873f0cda 0x198433786750125))) (q (q (w 0x2e605c817902f6 0x2f64d4890b06c1 0x111a067c06302bd 0x1bc0cb40d38256) (w 0x2fa405340d984a2 0x3960bc86a0814f 0x39e37087b30f75 0x235458980c91191)) (q (w 0x5d435c40c98536 0x127434280e98e8a 0x10d423f879f02de 0x15c41dc40fb880e) (w 0xf3c1b080750116 0x3cc3cf884307aa 0x7c074840708fe 0x4162b8808a81fb)))) (q (q (q (w 0x3f423f84350939 0x41e00f840702de 0x42636881750c45 0x43623e814704f5) (w 0x23f208ac00b02a1 0x7c4538411b975e 0x15c43604127898e 0x51e1f7826a827b)) (q (w 0x1fb20a5c1d70e71 0x284a0a6c2bb1512 0xaf20a8c3cb00e6 0x3843dd41558632) (w 0x58e1488b1282bb 0x293a0b2c18b0375 0x28a41eb840b00ca 0x11d4005849b1262))) (q (q (w 0x149c53f86d482d7 0x148c4d6416d841e 0xbc01487d482ff 0x67640d8b60805f) (w 0x20d20ddc4c50b8d 0x6445ff41c1855e 0x72e2338498838f 0x1e4c55183ed1451)) (q (w 0x15fc0e9c76508b2 0x14bc32585f911ce 0xc9c27f858709be 0x1b6422c849902de) (w 0x75c2be81d283af 0x13fc26f86d90b0e 0xfb422241d3864e 0x1d943c98a290922)))))) (q (q (q (q (q (w 0x45f587ec83af 0xb5c0eb8499117e 0x20541ea858311ce 0x75e0ba87930eca) (w 0x75c2c0817511cd 0x22b4297807b0496 0x196c2fc8875007a 0xf540e9865d0caa)) (q (w 0x1dd203dc4ff09be 0x14bc2c087650bce 0x196c2fc8875065a 0x5bc0c786d90cba) (w 0x1ec24a849d08b2 0x5dc2a3407b864e 0x6ac07588ba83a7 0x134a0ebc01f0432))) (q (q (w 0x77e53d8beb0522 0x1d342b98a8f0e81 0x78e00f86f50a52 0x1332024c04912d9) (w 0x408241ed8a4a 0x1a8400f8280820b 0x1d7c02d828483e3 0x1a242b8808b0bc2)) (q (w 0x1a8423f859b0aea 0xc640fe889883e7 0x1a34343811f0942 0x29641c589c31206) (w 0x1a243d283ef003e 0x160c2b885750116 0x1a6c350842f08fe 0x22fc3f481f30d16)))) (q (q (q (w 0x7d621986990d22 0x22c3d283ab0b29 0x22fc35088b90ae2 0x1a8c21986990d22) (w 0x1cc33041f583ea 0x1a641e18a291022 0x5bc26b41fb8d22 0x7f412981fb0936)) (q (w 0x10bc23f8a590d0e 0x1a541c781f30d16 0x20843f4869b03ea 0x1a3421986990d22) (w 0x245434e41fb83e2 0x22e4219882103f6 0x19820fdc6990d22 0x1f744c7868102ca))) (q (q (w 0x11fc348869903fa 0x2e5c18c87e90d36 0x1a540f9868b08fe 0x8060fd86a303ea) (w 0x1a04343807314f1 0x236c0c68a590cc2 0x22e423f82010d1a 0x1fa434d86990d22)) (q (w 0x7ec35181f50d2a 0x1a64348886302de 0x4160fa86a1020a 0x974195891d0129) (w 0x15d434481e30632 0x59433082c50796 0x1a7427f88eb0d02 0xe3c0fd86a3020a))))) (q (q (q (q (w 0x7cc34581f50d2a 0x1a8423f86910d32 0x2c7204ac7e90d36 0x4162c385f50afa) (w 0x22fa0f9c28914f5 0x1a6a0fac00106fa 0x1a440b241fb9226 0x11fc0bd86610d32)) (q (w 0xb92100c68d080e 0x17c427e89590f8a 0xef4138803d0716 0x1f406c860f0c96) (w 0x12541e18a290cc2 0x1a0c58586a10b3e 0x1a4434c86970d1e 0x25434588930402))) (q (q (w 0x1b0c343825308fe 0xf6544869d0d1a 0x297c34a80db1195 0x1be42f885bb054a) (w 0x1a1c129803d0d46 0x804345868d0d86 0x254544869d1126 0x19440fd403d88fe)) (q (w 0x1164544869d08fe 0x6020fdc6a30d2a 0x87c34d80f9005e 0x195c2f888a90bce) (w 0x3140b385bd0b76 0xd9c214842301b6 0x119c45f8681080e 0x11fc348869903f6)))) (q (q (q (w 0x1a34544869d012a 0xbe3518459007a 0xa12062c4670001 0x2aa42b0829b0b66) (w 0x289c146840083f7 0xe2c363818103f6 0x232c400836301b6 0x49434a87ab07de)) (q (w 0x47c01e8681080e 0x224c062847f012a 0x314340402f805e 0x1a8c346802f064e) (w 0x7ee1fc8a26818b 0xc9c34080c501ad 0x1a4434c86a3005e 0x13a017c68d08fe))) (q (q (w 0x1a44410847f08e2 0x401784650d32 0x28fa017c02f08ca 0x2acc2ca890909d6) (w 0xf454482a70b36 0x224c23f802f012a 0x59403d8680809f 0x2a2434e86910d32)) (q (w 0xf0c02786a30d1a 0x25423f802f092a 0x1a5203dc7e90d36 0x180c1c5838f155a) (w 0x19840ca825d00e2 0x1fa434d84ff00f6 0xf43468a890d3a 0x12541e184990d46)))))))) (q (q (q (q (q (w 0x254017804f08fe 0xcac082402f9126 0x7c4017403d865e 0x1c42c48546809f) (w 0x256055808a80f7 0x13a055c9c90115 0x38638980c581c2 0x22a082c4b71681)) (q (w 0xe0c45f41958aaa 0x31456b41f18002 0x211c083870c818b 0x6a100c5450af2) (w 0x81e17f810707a2 0x11fc107c001016d 0x81c41b8831021a 0x3a40b782010116))) (q (q (w 0x80639f84070f3e 0x11fc21a810d041d 0x81e1e88038821b 0x83e23f84d10219) (w 0x5bc1038413086a 0x81e203879f01d2 0x1d3a107c413041d 0x11f4005874303ba)) (q (w 0x1abc103847f0e82 0x60418386708427 0x1b403e80710ee6 0x1fb43b88ba70ca2) (w 0x4940ee832708be 0x2c23f8599105a 0x11fc23e82130216 0x77623f8ba3040e)))) (q (q (q (w 0xb5c5f580611745 0x17c4197832d0496 0x81c2b980430b76 0x2c10984a90036) (w 0x11fc0ee84a50192 0x14dc4f6404388fa 0x84402c87cb010e 0x24a40d6835706b6)) (q (w 0x29ac08982b3052e 0x12ec0e184a50b32 0x97a02cc47f03da 0x12942cc8a6b16b2) (w 0x1e9c26c8b6a80c3 0x346252847f01a2 0x10e23f80430fd9 0x2092089c2010e49))) (q (q (w 0x82405041c38b32 0x157c38a40a188fa 0x74c038851a83db 0xc64095803e83a7) (w 0x5ec0bc86608403 0x1b8416b8a7a8413 0x16ec14481810be2 0x1c449188d90f72)) (q (w 0x4ac08542118632 0x7c00d81450422 0x8440bd81448423 0xb52108c01f0036) (w 0x960f28117004a 0x11fc41682111725 0x11fc377847d0016 0x23120f2c47f0fda))))) (q (q (q (q (w 0x3ac0d1819b00a2 0x221406a802501de 0x122c244848507a6 0x7c021800b15f6) (w 0x11f406484b10536 0x96035847f03ca 0x4c434f8a250c01 0x9452488c9025a)) (q (w 0x11fc005847d0086 0x2cc4035801f03ca 0x7c5ad402588fe 0xe3c3df892e80a3) (w 0x32406584a50ee2 0x7c17f8b31105a 0x14410481e504fe 0x2c23f83c300d6))) (q (q (w 0x11f4085802508fa 0x2d44480402588fe 0x1f2c26e84bb06da 0x16643f6885904ca) (w 0x941ea83d908fe 0x4ac18c830280a3 0x11fc5bb805081d7 0x290c03e817c83cb)) (q (w 0xe3c27f806907d6 0x1dac3b9877100ae 0x12841ea801b0fda 0x11fc1e1802507b2) (w 0x794253859908fa 0x7442f9417d80a2 0x10c0348a430996 0x11fc2cc801f00ae)))) (q (q (w 0xd2c01283d507b2 0xeea02bc051094e 0x183430d8447082a 0xe3c37786370256) (w 0x1ac02b8acd063a 0x79423f83c30942 0x11fc085817d00a2 0x941ec8ba508fa)) (w 0x2c23f882d08fe 0x14618c8304804b 0x15e482856711bd 0x34c8490115))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,133605495619799),(1,36271648783038509220282407),(2,15089733908562725388294),(5,2072799),(8,1827009),(10,139100771770541),(12,657604719695413264),(13,14362820694),(14,124836680609126723541549088),(15,1581239),(18,1827025),(23,118210386133016),(26,119859250954267),(28,14362001441),(30,309521583996838996413585424416),(31,508942496047513617),(33,133605629624476),(34,864791193677381665),(36,282282671080314557490545213454),(37,36271648728984866989113378),(39,14429650968),(40,11585118263981107396634),(43,9298253517066983850165),(44,4929207435933977264048791946125446),(45,133603213631627),(48,623995230898868871174716702892),(52,129758144053362),(53,1826998),(58,1094492921246458006),(60,12885844032),(61,827030392630063734068028375057),(63,107215269888033),(66,11678122127),(67,8781713157805590659276),(68,1080949679992610849),(69,1982578),(71,8191327264458348617875),(72,139103053611036),(73,8892357586301855441049),(74,129205905178738),(75,133606434627731),(76,1085463729074946190),(77,2398342472749400956954),(79,4169256925423617785888),(80,9039999100034714394797),(81,292766964282245137),(83,579418808948415062281202778248),(85,1017933926738837618),(88,56162195234510953839389655133742907417),(90,68916963067818517191663761),(91,8412715217688131215505),(92,8892330548208933666849),(93,990879889489027212),(94,8966176091094164013250),(98,10200997911),(100,8966135553199758074039),(101,7084112724291507142688),(103,8117288054694580723851),(104,601711705544345773724709634235),(105,1558295504352788539),(107,73148424801903304366375069),(108,1072086299601892661338254344209),(112,100065759125527),(114,83570937307169),(115,37782289463144991978422294),(116,125906967560225),(117,11585118278275161350194),(125,968379483471134753),(126,968388831131959329),(128,73450914515725941269176458),(130,134702188298408),(131,118209782186017),(132,7084252366119948566561),(133,14631485530),(134,73450656225266917170159761),(135,15052930518249933774854),(137,864793393506025505),(138,1139536063070675089),(141,76171292771277036855115911),(144,1771099123350495215630),(147,1080994767620743334),(157,67103500542408130997485714),(158,10469924892),(159,837753097937174585),(160,107214867234971),(162,12885614656),(163,601707171482145318420981432466),(164,532372856547274895651708911754),(165,579412159856177469099264671770),(166,1974327),(167,453138950417373309717425946650),(168,12322934006825852723217),(169,601709589665848479346815672465),(170,86745039536134485736423450),(174,10551947470167238508569),(177,73450582451812417874075794),(178,8412715214939352178833),(181,626470204061682450723916456081),(182,9298240006267967332527),(191,1085463728604979342),(192,1425454),(193,1071965575381852326),(194,869290946961055897),(196,604188189827517873662635450543),(202,124258908258418),(203,8782530966338704686193726175051790),(204,589328374371474593181169139854),(205,1022419930287661190),(206,1418666320362446862),(207,873792345753075846),(208,873796743799586950),(209,124804368777350),(210,8412701704141543784598),(211,122105197422654854925770786),(212,873791246241448070),(213,873793445264703622),(214,873797843311214726),(221,9335137999664885563568),(223,23757471843),(224,833266548525621398),(225,1004403334030155946),(226,100616656593031),(227,68916963009263475698966681),(228,623993719630873345601433862279),(229,999919528296317085),(233,3948013103322077773841),(234,1072111387911702669827462397966),(235,4746564224211610338390597006606470),(236,68916889222287180860489881),(238,1094503367278330012),(239,8966203112689713471663),(241,12281446446),(246,72544183234989031347585078),(248,8966167083895177797826),(249,101167352111155),(250,8966144562048347545794),(252,986407080079843475),(253,4908892835355574082264902902415506),(256,4612194975217422393361),(257,70730388533078430749868174),(258,1058470172212961421),(259,133603548954657),(260,83572547919905),(261,13356357008817132494946),(263,73450656229782061669621905),(266,837765199746654346),(267,1053937981860438154),(282,8670974137219241312424),(285,999917328266371207),(301,157234525061137),(311,4503227304867550172907321269731414),(312,911220587444230069240163860512),(315,579392210366413916339117088800),(316,111230030706492458335535158),(325,8043744303020015943879),(329,1441187618846343197),(332,104580717454782197068726298),(336,837769598330101906),(337,8929296112644034846889),(338,1288079525166833696),(344,981902380739747986),(351,508942495712141344),(352,61146921975065661218280809268200701986),(353,999917878961709191),(366,105565331324985),(373,122607627501736),(376,8855405529915917942896),(381,869294795721539736),(384,72845455256526777952116878),(388,1139539363484934301),(397,1558304301049856059),(401,123617277192009961460531234),(404,1080959577744744497),(409,777497073694638756173210673178),(411,1094498968694907027),(417,125903880405126),(422,104577987061911124087291978),(438,117661167575174),(442,100065222246415),(446,1094495120404390089),(450,6899802945829683224716),(458,8634076146574324023435),(460,73450914502215694894686402),(461,119860459298954),(462,128656552321162),(465,9866182799),(470,100953939995932811852169230),(484,1135035763588563019),(491,5132056289260085444836932495581329),(497,1094477526137757862),(498,12470512451469814947858),(502,8966171584196203208917),(508,1089990970819895442),(510,4624921765511848427887129443590280),(511,119861331779735),(515,105563586494497),(518,999919526887243932),(519,1080983769819512859),(527,1094498968963309715),(528,129207314825421),(530,67103352950441143818174599),(540,1558361475654434842),(542,999917328870596743),(543,4827792910523117849955081175556268),(544,579424553153906724231464738985),(549,121510666264714),(550,1094503917034102959),(551,1053964373293752467),(564,139104395944141),(571,1360145915297792047),(573,8117526775161846710412),(582,65289927079803932852248712),(583,1139532765475348633),(587,8191327264457543311495),(593,999917329071677587),(595,16242262243),(596,1135009371148263485),(597,107212853870625),(598,8634058096986408550513),(599,963869287847886963),(604,1094502817254269082),(608,96768768483463),(609,34458333872108710631170080),(616,122060287795286),(618,1621361843598065703),(622,131957033337000),(624,119860459298963),(630,1094503917638303944),(635,1094477526070321287),(637,8781708649256550039720),(641,32340979549718945017839630),(642,133605830647955),(643,869296444452053046),(646,1085496717980573866),(654,1135039063399170220),(661,1753281),(675,157232310435857),(684,8412715203391997026449),(686,131953610063959),(694,138554908508345),(695,138554908508340),(706,1876150),(709,8966171564952266326188),(720,67103352463986951777894414),(722,10552519497145680920598),(724,3514655),(725,3547451),(731,3449113),(733,3383583),(737,8412701692595128238237),(738,3547423),(741,65289853522512868277403784),(743,3285347),(744,122060287959235),(745,106114952986776),(747,2973999),(748,3481903),(752,1094492919501873287),(754,3383611),(755,96721223730091791860858912),(758,121510666363062),(759,80273610948675),(761,8965991420967171367046),(763,34154552733070276633559054),(765,3285357),(766,1026940025743884441),(767,122407429003680743806222365),(771,37783101309053013345042446),(773,3481935),(778,508942495779045393),(783,1080944184179867760),(786,98967590600824),(790,8412701692593316274330),(792,13577312604388730609711),(793,72846562326920965626806448),(794,8855301932278463569979),(802,71939720181062681064751242),(803,8781695138456325701800),(806,8929061901822569136274),(807,8043735295270199910538),(809,968375087236767897),(812,3948017612971300880406),(818,111225787599529898595065903),(819,1026942225639678146),(827,11806735945873540644896),(866,8966117539901095764115),(867,333304858486767638),(869,819735405792378934),(872,864771402066083904),(878,981864992377716826),(880,11806479192865622130720),(884,8966117539901095518355),(886,133605831188693),(887,14362820666),(889,73450656243293413999018188),(892,11806479192865622065184),(895,130857051955366),(897,102816619602074),(911,1288079524898250777),(923,1094477526070386822),(940,133605831123122),(942,360328654267564046),(943,1094506113641406611),(954,100065759207481),(961,130304208887976),(972,9664659471),(974,73450434882363977245188246),(975,105563586428961),(978,1094495670428688586),(981,1094495120471548102),(982,120960977551387),(983,1080969473349263407),(986,176473763954710),(987,1630361895557619754),(989,1288079525166710806),(990,1292568830941724704),(992,133606435258566),(994,3383599),(996,13356005721448724906026),(999,1026940026280878283),(1001,139102919458976),(1003,12550619179),(1005,11806425149669892284448),(1007,72846414644858892733243558),(1008,455617246170867498827846647840),(1011,1288079525166710798),(1012,1925335),(1013,1491031),(1014,1753270),(1015,1794223),(1016,8965991420966902775942),(1017,999920078052401309),(1018,333304857480085518),(1019,596759038692839532856132255920),(1022,1771099123350495248398),(1024,1094495120404332698),(1029,127558516924591),(1034,3383643),(1036,3416379),(1037,2580767),(1043,133603750527158),(1045,122060556427459),(1046,16913186940),(1050,100617260753046),(1051,14564114585),(1052,16309330098),(1054,534854175943384603354314457224),(1057,122060220686486),(1058,12886392896),(1061,19647258394225192422604814),(1062,3383631),(1063,3416411),(1066,360326455244308497),(1070,100617059385486),(1073,8892357585203753402528),(1074,15973507238),(1075,2398328957551801188366),(1078,2398324453953180532750),(1082,3481969),(1085,11806208971939372072977),(1091,73450582456316567458594962),(1093,19647258394225192691040270),(1096,1071985919098314891),(1103,3416427),(1104,16980344941),(1105,122060489121946),(1109,1974494),(1111,8412710713540292042946),(1112,7084252354570109820987),(1113,999917328870465671),(1116,1026940026482163906),(1117,105565532823704),(1119,1026942225773822146),(1120,1094477526070509718),(1121,122060287877280),(1123,122060556279968),(1124,133603213631642),(1125,8966117539351138853014),(1127,819734300642893839),(1128,999919527894032538),(1130,1094498968359362743),(1132,37781330205426611501801486),(1133,999920077314203793),(1134,1053945129088696492),(1136,1292566082363932698),(1138,8634076146574324023500),(1142,13356005721448725102666),(1144,1558304301117038621),(1145,1288061931168702486),(1147,1099011914909311159),(1150,999917878962176135),(1153,1135040711928479954),(1154,9298253517066983866578),(1161,1925342),(1165,233651187531790),(1167,1558296054712582203),(1168,8929224050653896777929),(1169,157232310468625),(1171,1558314197728321565),(1172,9003105606939157643476),(1173,37783101309053012942479389),(1174,101167351931015),(1176,122059549286545),(1177,139102986576077),(1178,2398346976348357214230),(1179,508947441970790417),(1180,9298253519816232632522),(1187,7383693401798483610300883088785451),(1191,132506319511753),(1193,1067475172176052429),(1195,601707171482019217629267410998),(1196,133606502392010),(1200,999917878961684615),(1203,999917878961627271),(1205,71939757254709658328088714),(1212,9335142504363957059756),(1214,139104530170037),(1219,8966198612941329727686),(1221,12214755382),(1222,118210788794518),(1223,2398346971401226027025),(1226,133606435012778),(1232,1026942224498704541),(1233,133605831155925),(1241,8670987650769452613770),(1247,1288079523354746894),(1248,1080983767806246939),(1251,8966135548799832473746),(1253,1094498968963571893),(1254,101167352111254),(1256,8781668101465398689926),(1257,32644945066125572801159182),(1259,15704965226),(1260,130857051480199),(1261,8966144560948835467414),(1265,1071985919098724522),(1266,1657386792259026961),(1267,14631223386),(1269,16912924796),(1277,864790096045736000),(1281,8781704123665549222057),(1282,995415378779332754),(1284,65289410570967669760229511),(1289,1504261105521393678),(1290,999911827956801684),(1298,122609775304850),(1299,67103352950441142543122578),(1300,1026937277300359313),(1302,1004399485672153223),(1303,67404772608979124358602918),(1308,8634067138824709439682),(1310,131957033476281),(1312,1135040711928217778),(1318,1071953480082833547),(1320,941344690761965702),(1322,292764765258956817),(1324,1818799),(1327,157233317150742),(1335,101167351849095),(1336,1080994767620604070),(1338,12215091228),(1339,1103480874954039442),(1340,4612167953617443332110),(1342,107215268880409),(1348,1974487),(1349,16980476123),(1351,1949911),(1352,9298253512116429856951),(1356,8412710712440646025373),(1358,124806650757288),(1359,8412557571359201657000),(1363,1099011914909573335),(1364,1094495120471548039),(1365,123615100178949695544115210),(1369,133603213631658),(1370,1094477526137757831),(1378,8781668110261558829190),(1379,1094495120404078731),(1388,1491059),(1390,117660630597696),(1391,14630674522),(1393,100953939833753197487767566),(1394,27505239328232134907527182),(1395,810742502202146832),(1396,12483190842),(1399,183623408468015),(1400,11806425149670160719904),(1405,16913424579),(1407,1099011913835569335),(1413,16980533461),(1415,1657386792259166225),(1417,8966135553199758000274),(1418,16175055023),(1424,120960977617050),(1425,999920075770429593),(1432,1982678),(1434,11585037196439035723823),(1438,9664618512),(1445,1053944579064004651),(1447,36835787227150),(1453,14362869824),(1455,1026919682966642856),(1456,1288061931168702478),(1460,1139544862251368629),(1461,73450656238788712510881960),(1462,94909975052706117684494383),(1463,8855491099955487432747),(1465,12483739706),(1466,963869287847886903),(1470,16107044919),(1471,16107618416),(1474,10201260055),(1475,10201260056),(1476,16107044951),(1477,117659825176744),(1480,119859250659355),(1481,14362476560),(1483,1818670),(1486,157240296595488),(1490,16107880560),(1491,3948017612969488891918),(1501,1022435325195247754),(1504,16107069552),(1506,9298212957725321977899),(1523,1080988167665213608),(1533,1080949682677350433),(1540,79172890533913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a0bec3ef0115 0xa5c04541e58522 0x84e2a7808a8423 0x22a10cc5530115) (w 0x1fc4045421b894a 0x87e2a284a6843b 0xfe2110c54d0115 0xfa404542238a8a)) (q (w 0x89e1fa808a844b 0x22a115c3f30115 0xa7c045422d8536 0x8ce14e808a845f) (w 0x22a11fc8010115 0x240c045424191aa 0x916460808a8487 0x22a126cb0b0115))) (q (q (w 0x1f04045424f920a 0x966376808a84af 0x22a12fc7590115 0x1eac045426592b2) (w 0x9ae2a2892084d3 0x22a13ac9290115 0x268c045427b930e 0x9fe374808a84fb)) (q (w 0x22a140c8870115 0x151432642839396 0xa1e49c808a850b 0x22a146c9570115) (w 0x2904045428f9522 0xa56276808a8523 0x22a14bcaa90115 0x2ad4045429b954e)))) (q (q (q (w 0xa7e47b808a853b 0x22a153cab30115 0x2bec04542ab87c6 0xad62a28978855b) (w 0x22a15ccaff0115 0x2b1c04542bd938e 0xb1e25c808a858b 0x22a164c37d0115)) (q (w 0x2c4c04542d393b6 0xb6e4ca808a85b3 0x2cc216fc6c50115 0x107c04542e38a8a) (w 0xa8e2a282a285cb 0x22a174c5050115 0x178404540018002 0xbd61f6808a85df))) (q (q (w 0x22a17bc7a50115 0x17cc045405b80b6 0xc0e379808a85f3 0x22a183c8270115) (w 0x1134045430f96d6 0x54e0a9808a8623 0x22a0c4c1890115 0x1cdc045431d9192)) (q (w 0xc9e3ce808a863f 0x22a195c75f0115 0x20e4045433989ee 0x406080808a869f) (w 0x22a1a9c3990115 0x162c045435f92fa 0xcde19b808a86cb 0x22a0b1c1630115))))) (q (q (q (q (w 0x2f40454097812e 0xdbe465808a817b 0x22a03ac0750115 0x324045411b8236) (w 0x51e0a3808a8193 0x22a06bc54501ad 0x15140fd41df83be 0x7d60fa808a83f7)) (q (w 0x22a0f8c1f10115 0x81c045410d821a 0x83e107808a840f 0x22a0eec1dd0115) (w 0x184045405980b2 0x346068808a80c3 0x22a021c0430115 0x15c04540a18142))) (q (q (w 0x22e05a80b680af 0x6ea05ac06b0931 0x41416640b78a3e 0x6ee0da81b1056e) (w 0xa6215bc6350e69 0x50c0af429987ba 0xb0429940bb8176 0xb0608a86688287)) (q (w 0x23941b0842f06a5 0xbdc164817d074e 0xdf60b886aa8593 0xb021c1c68908ea) (w 0xe0c388871902e6 0xb0423a86aa8583 0x1c4438c81148583 0xe0c1be86888707)))) (q (q (q (w 0x24c41eb859286fb 0x1c4438c837d0016 0x28521bec2c102de 0xcd400585fd0222) (w 0x1140bb8689016a 0xb040b787110e32 0x1aaa160c37d0cd2 0xdf433482c102e6)) (q (w 0x1c644c5810c8583 0x19a43f6816f0e22 0x1aac0b8868902e6 0x1c4438c8558821b) (w 0x31c10c4173821a 0x19c04e81d886fb 0x2c8a020c0411342 0x5cc022409d82de))) (q (q (w 0x1c6c56c825683b3 0x1bc403982550c0e 0x1c5408e8507030a 0x119c1bf83770702) (w 0x1c8c0b7871d07b6 0x19a40ec810d0582 0x1c4433383c302e6 0x24c04e83af0e32)) (q (w 0x1ce38c8711021a 0x7640398473038d 0x4343888719013a 0x1c6c2b8825680e7) (w 0x1c8437882550c0e 0xddc38a8507030a 0x2684233833506fe 0x1c8c0b780b5093a)))))) (q (q (q (q (q (w 0xf2c02283750582 0x1c6438880930e3a 0x27608681730cd2 0x11404e81110669) (w 0x1ac039817302de 0x1ce0b287ec808b 0x5dc33487110e32 0x1ac08680450d12)) (q (w 0x1c440358072808b 0xb7437040738e32 0xeb204ec0450e1a 0xeac285808d05ee) (w 0x14a41e6853f0206 0x1c7412585b70c16 0x219c2df85c10302 0xdd42a38a550c2a))) (q (q (w 0x19a4022870d05ba 0x2b64216868900e6 0x1c643888a991172 0x1c52046c0db0fda) (w 0x9ec17b871b03a6 0x126c43183c30f9e 0x10ac06d808d031a 0x2b6434480730cd2)) (q (w 0x1c643888a9908fe 0x2363f6842f0866 0xe3c304884f0699 0xecc13d871b15c6) (w 0x2b641e183cd0926 0x10cc38c87111172 0x43c1e041038fda 0x37c307801d15c6)))) (q (q (q (w 0x21ec52a80d90be2 0xe3c52c86f104a2 0x1c3c36487170e36 0x1c3416e8913008a) (w 0xdd4081849b031a 0x1fac34480730cd2 0x1c643888a9908fe 0x2340be871507ba)) (q (w 0x13a200ec7ed15b2 0x1431481bf0fae 0x2cc09480df0e16 0x1fd42a387e7023e) (w 0x183c30485c5113e 0x11438786c90782 0x2b6434480730cd2 0x2361c7801d06c6))) (q (q (w 0x1c5413f83950d95 0x2a6456c871b011a 0x1c420e87190e22 0x1fb423f801d06d6) (w 0x11fc48980730cd2 0x17b43f6401d8fda 0x1ea059c467011b 0x203dc5bb109a)) (q (w 0x1cc1ba410388ce 0x43638580450fce 0x47c49180730cd1 0x1143f6817d08a6) (w 0x1c5456c847d08ce 0x10d424c410d821a 0x1fb423f8103021f 0x16ec2f8809d030e))))) (q (q (q (q (w 0x2763858ad9021a 0x40c3f984350039 0x2743f68ad908fe 0x165428785fc813b) (w 0x6343f9830905f6 0x1c72086c4750016 0x19dc125825d016e 0x16842dd871b0be2)) (q (w 0xb2438a812b0fce 0x1c2c022801d092a 0x1cc1ba86690016 0x11d41af810d0e1a) (w 0x1c4404e872315b2 0x43a05bc7ed0e32 0x11d43f680b7030e 0x27604e87230016))) (q (q (w 0x2de0058933091d 0x170c04688370169 0x43604e87190e22 0x2d600e808d0169) (w 0x2d2088c16d0c8d 0x1c4438c85c3021a 0x1ec2f8409d813a 0x125437883c310f6)) (q (w 0x1fb4022847f14b2 0x19a400e82dd0166 0x61c0c6870d00e6 0x2c52c401d813a) (w 0x1ee048859680e7 0x2b2048c01707f9 0x652032c27300ca 0x30c169409d817e)))) (q (q (q (w 0x2b614080ab05d2 0x118c059c9530b29 0x5f423f88b90486 0x4e4146829704fa) (w 0x2d638c80ad0e22 0x11fc45980310991 0x5f438c82d3058e 0x1b2c16281468063)) (q (w 0x2b4055822f0062 0x1c72018c0b50e32 0x1c8a05ac8ed1156 0x16f444f80b50b2a) (w 0x10ac06d804502ce 0x254c1c9871b06d6 0xbdc1c580310942 0x5f423f8453023e))) (q (q (w 0xc410d88e4816b 0x2d605a817d08fe 0x1b403e86450de1 0xe4c19387f5097a) (w 0xd8c1bc840906c2 0x31c215836f0432 0x2d436582df0182 0x114c1c5811f00ba)) (q (w 0x1c64388804505ee 0xc6018817d08fe 0xc43888719115d 0x9a41b388be80bb) (w 0x1c44018871900ba 0x1761c787848063 0x2d625488b10e9d 0x12c425b84af053d))))))) (q (q (q (q (q (q (w 0xc5c03d8794817f 0x12d425b83590632 0x150c1ec8ae680f7 0x6cc0dc824b04a2) (w 0x1e3425a84b3036e 0x149404340c384a6 0x1ec09585030f12 0x15c414f873100fa)) (q (w 0xd7425b84b10f26 0x604061877d096a 0x27ec25984b11016 0x16140dc81b70366) (w 0x12dc2b8829a821b 0x4763c984b1021a 0x6cc0dc81b716ea 0x6dc08e80be828f))) (q (q (w 0x51c38c81b30372 0x6cc08e84ae817f 0x1e220b6c1b70372 0x202c14a8181166a) (w 0xa2425983590962 0x1c6419785f10bca 0x27ec398807b028e 0x6dc08e816d069e)) (q (w 0x1ee0d980bf0372 0x1ec061880b0301 0x12cc25881470e32 0x6dc0dc81b313f6) (w 0x2e2a05fc0e900f7 0x6e40e884c906d6 0x12cc0db81b30962 0xd0c2b8827e8187)))) (q (q (q (w 0x119c23e87930186 0x30e0868585017e 0x4cc0bd80cf15cd 0x6cc03d816f13f6) (w 0x2fc23381b9036e 0x161203dc0c3021a 0x20aa03dc07b003e 0x72a05fc14108ce)) (q (w 0xccc37740c38316 0x2d4254872481d3 0x4362248a04816b 0x2b6208ec2230001) (w 0x1ec0b24133803e 0x51e03d83608283 0x93a0b2c07b1171 0x1ec431416d80f6))) (q (q (w 0x61603d827a82e7 0x28a20cac07b0349 0x1ec31941a580f6 0x6de03d8a9e8367) (w 0x6620dcc07b0ab1 0x1ec181419980f6 0x72e03d88be838f 0x26820e9c07b1531)) (q (w 0x1ec18741d980f6 0x24e03d80928447 0x4520a9c07b02a5 0x1ec5af411580f6) (w 0x62603d8188845f 0x18b2127c07b087d 0x1ec2e1425580f6 0x2f603d80bc84e7))))) (q (q (q (q (w 0x22a0b5c07b02d5 0x1ec0f8408b80f6 0x34603d80d083e3 0x35a107c07b041d) (w 0x1ec0fa40d780f6 0x15e03d805683eb 0xb220efc07b03bd 0x1ec020427b80f6)) (q (w 0x24603d80908083 0x22ba056c07b0159 0x15c43b1407b80f6 0xd0419f80d28503) (w 0xa362ba876281a7 0x4bc03e8107169d 0x23441ca811f0bde 0xcec0b2807b0842))) (q (q (w 0x1c3c37b817d08fa 0xd4c1ca4297851a 0x7e41b385ef0396 0x10f43f7829704d2) (w 0xa34387833b02fa 0x15cc3b141f988fa 0x1d420fcc1f90ea2 0x942cd42698ae6)) (q (w 0x1c3c07b831e852f 0xa7e3b18269051a 0xb0612284bf151d 0xb0419b805b0bdd) (w 0x1c3c14f824503a2 0x9a63b18269051a 0x21743b381f700a1 0x4ac00f873d00e6)))) (q (q (q (w 0x2bbc37b861d0b56 0x1d5406986190c16 0xcf4134872703f2 0x146146870f067e) (w 0xf04304884f01a5 0x9a4393805100da 0xcfc19e81f90eaa 0x24c1ed40518502)) (q (w 0x231c08a80b70936 0xa8205bc4750016 0x28615981050142 0x6141cd80d112d5) (w 0x28413a835706b6 0x14942cd847f05b2 0x74412b81e70436 0x1c0048095039e))) (q (q (w 0x34e00589128143 0x149410d8a5913a1 0x73e23f81858142 0xc1c10d805905b1) (w 0x97c3fb806080b3 0x26cc11a823d0422 0xc1c02c800f0202 0x614012800b0622)) (q (w 0x86c29289d1039e 0x28404a825703ce 0xba404e816080b3 0x112c0cf82050466) (w 0x25ac4d983470736 0x11ea030c47f0192 0x29da04eca25021a 0x4060af8161030e)))))) (q (q (q (q (q (w 0x84c08082590add 0x58c27d8053013a 0x10c030800f1122 0x86c292847f0016) (w 0x7c050825703ce 0x244c04a8059039a 0x2c2c6849480a7 0x9d400782b102da)) (q (w 0x51c1bb83670736 0x278c05e82db00d2 0x14c1a2821b0a4a 0x6bc26e829480b3) (w 0x1c1b640618a3a 0x278c16d82250736 0x1641ab80530a4a 0x2a241b640958436))) (q (q (w 0x278c034850d0392 0x1641ab80530a4a 0x15e04a80570436 0x137416581110579) (w 0x6bc23f842714e2 0x1a402b851d00c2 0xd1429289e3017a 0x16412f835700a6)) (q (w 0xb6c27080950436 0x34c10d852513c6 0x5b420e828a80af 0x6b202cc0d300a6) (w 0xa2c148836b0456 0x21c1aa816d0c9e 0x14c1a2821b0a4a 0x15c132805f01a6)))) (q (q (q (w 0x17c1ad808680bf 0x25aa02fc21b0a4a 0xcc29b80d1048e 0xdb414a800713b2) (w 0x14c292849508fe 0x34c1ad828706ae 0x96402b805f09e2 0x149414b821b04fa)) (q (w 0xa2c23f84948067 0xed41d8805902da 0x34c0298345028e 0x85202cc03300be) (w 0x191c16c80c9001e 0x9d40f0823d020a 0xdec1b382870366 0x86c29283550dfe))) (q (q (w 0x13c40698053068a 0xcc02b805f0452 0x4a40b4403380b2 0x374555405380ee) (w 0x11fc0a0405780a2 0xa3a02fc35100b3 0x1ef40b440618436 0x1de0d2849e80d3)) (q (w 0x822043c3e7028d 0x59a04ac4070282 0x15ec022409d91c2 0x5dc33640a1803e) (w 0x1a4205ec2090d1a 0x15ec00e40d194fa 0x236c0b240d38086 0x2643c1853e8203))))) (q (q (q (q (w 0x6a04cc59904c6 0xbbc5bf41058ae6 0x12340f78118821b 0x3360668435030e) (w 0x2d82088c8350301 0xc142f585a900fa 0x1cd408f809716de 0x22409b82b70d7a)) (q (w 0x2f040c0812f0e92 0x22e23e808a8113 0x2dfa04bc01f16fd 0x30404b8089106a) (w 0x12045d24089818e 0x30610d839c812f 0x89c17288d108ae 0x652063c089001e))) (q (q (w 0x4663b983f105e2 0x1c7404b80c70aee 0x30204bc089001e 0x1204056823f11a2) (w 0x15ec2bc8773044e 0x22400780970576 0x15dc08c871c812f 0x306044800f0af2)) (q (w 0x24060821d0619 0x25c044800f002e 0x25e50987968113 0x109a060c1f50931) (w 0x3b411580c7886a 0xcac2cd41198ee6 0x4be0a08ba48253 0x126c01983c3012d)))) (q (q (q (w 0x17043058ba50206 0x4bc33c807104b6 0x1e0400b8129081e 0x1c7400f87490112) (w 0x1bc034407196fa 0xb9c52c81810652 0x103c33c869d0f42 0x1d240c3816f0112)) (q (w 0x1c6038818b031a 0x2dfc038812d0639 0x1c423f8ba480e3 0x2e2408c40719782) (w 0x7c2ae40979782 0x25c23f80430ee6 0x1eda04bcbc100e2 0x15a08cc38f128e))) (q (q (w 0x18e42e2816700a6 0x173c2fd81bf0232 0xf92029c6110c26 0x116c22e80531712) (w 0x2bc49388f1088e 0x1a744e086bd0dc6 0x1e5c1c7807117f6 0x2243c08bc10066)) (q (w 0x36c119811080a7 0x26fc0b3871d00fa 0x14c30e85c50e3e 0x2244e086bd0f02) (w 0x1c45fd869d1782 0x3b42134053812e 0x16028800480af 0x17fa038c051032d)))))))) (q (q (q (q (q (q (q (w 0x14406c408980a2 0x10d4060849c80a3 0x187c02d8b7e812f 0x123a029c053021a) (w 0x2c463405b8016 0x306240836e815f 0xc2206cc11d1409 0x6c4220410d8016)) (q (w 0x35e23f80d68223 0xa1208cc481064d 0x2e43cf411d83a2 0x4a60be84528173) (w 0x166a096c3370159 0x74425f819b0086 0x1cec18e8245003e 0x4bc079882c825f))) (q (q (w 0x1cec147801f1176 0x7340a4882c825f 0x8b43b4830b041a 0x18439d812f06ca) (w 0xc7c16740618e76 0x182097c22d053a 0x52a030c12f05fe 0x15cc08583190256)) (q (w 0x2040a2882d0dde 0x1bbc100810a825f 0x78c5d2882d1726 0x116409780850462) (w 0x11f40058a3d093e 0x132c23f801b004a 0xbf40c3802d0b32 0x29bc0d782d5055e)))) (q (q (q (w 0xa401582850086 0x1f7a097c01f0012 0x4bc032808504c6 0x8401282fd030e) (w 0x10c53782d5055e 0x24014802b050a 0x11f401981af003e 0x24014802b050a)) (q (w 0x840c182228043 0x29bc16a8285055e 0x24015802d0052 0x8623f847d0b32) (w 0x11fc00d801f0289 0x94c03e89d28053 0x1e6c0c0838f09fe 0x15cc5d280330c8a))) (q (q (w 0x2c2cc82e3105a 0x1c23f801b08fa 0x1bbc01481d10042 0x11f423f810b08fe) (w 0x6c2b980e48057 0x19145a5402d88fe 0x15cc5c28033013a 0x1664003802d05c6)) (q (w 0x8423f801b08fa 0x19f2016c12b03a2 0x61c0c083010146 0x2e2c02185730132) (w 0x24b407782ed023a 0xc64095802d038a 0x6c0128009003e 0x20b4015802108fe))))) (q (q (q (q (w 0x1bbc23f800b0052 0x11fc23e810b08fe 0xa9c05380bc8043 0xce4019802301de) (w 0x1c2bb80cb048a 0x74401082ff004a 0x11fc3a0800b0e9e 0x8c400f847d0e86)) (q (w 0x11fc171402983c6 0x5bc3da83308057 0x8640c483ff093e 0x92c38181bb023e) (w 0x942cc8a2d0332 0x36c19c822d0052 0x74415582d7048a 0xac010847f08fa))) (q (q (w 0x9445d8216804b 0xaac01982a701de 0x7c0e8802b048a 0x1e010847d000e) (w 0x126a010c08102fd 0x10d407c402588fa 0x11fc42185d10053 0x11f405f88a2805b)) (q (w 0x20ac235840c80cb 0x2160e089cc8103 0x7c04cc5790089 0x28e23f85d0813b) (w 0x34016c0170059 0x29d2053c01f00b2 0x29c027801f02e2 0x11fc0808498814f)))) (q (q (q (w 0x29c2ba8c08817f 0x13e00f8045009e 0x29e0ec826b0205 0x10d424c8467093a) (w 0x11fc21a85d108fe 0x25e23f809681df 0x13c07784ab013a 0x15e4107409d82de)) (q (w 0x5bc0278435013a 0x109a022c01f008a 0x13e23f883d0b96 0x27621b80f11411) (w 0xa42077c22b06f9 0x127207cc1a30342 0x340b7847f00f6 0x3402f81648203))) (q (q (w 0x10d4203805f817a 0x1140b78101093e 0x40e4b380a48203 0x11fc24f823b03b1) (w 0x40a08ec00d02de 0x2f424f81d90076 0x1140b7847f023a 0x7ec0f84103801a)) (q (w 0x125c1b4803b0712 0x2f424f846f03b2 0x24022816f08fe 0x27201dc101001a) (w 0x3424f81d902ae 0xee0b781030076 0x1e7c0788037009d 0x1140b7803b080e)))))) (q (q (q (q (q (w 0xee21a80378012 0xec203805f006d 0x76424c4037808a 0x11fc05e879f086a) (w 0xe04006804502de 0x10bc214403b806e 0x9c011803b034a 0x8e01b800d08fe)) (q (w 0x2b62013c47f12c1 0x23f4112802701ee 0x11fc05e81a5085e 0x9e01b800d008a) (w 0x91c12481e9045d 0x76406c8424806f 0x11fc06a849908ce 0x3c408b800d0012))) (q (q (w 0x8c0b78027086a 0x9c0788435009e 0x26011800902de 0x6401784350185) (w 0x11fc368817b02f2 0x43a011c009008a 0x9e23f846702de 0x4c01380590179)) (q (w 0x22a011c0450046 0x114203879f0026 0x2402280230212 0x101c21a80568047) (w 0x9e1f8804508fe 0x16424c84350179 0x8c00b802708ce 0x8e022816f08fe)))) (q (q (q (w 0x29405481eb008d 0xee0538498804f 0x101a023c47f02ca 0x4c02c404f80b2) (w 0x17e07e809880af 0x11402b808b840e 0x22e022808a813b 0x6940b2808f04dd)) (q (w 0x24022847f0826 0x10d42e8408f879e 0x11423f808f01a2 0x240168058811f) (w 0xb604e808b011e 0x3b424680cd14a1 0x22e21a800902de 0x6600c817b0da1))) (q (q (w 0x10d4011816f0075 0x2404580190026 0xb423f80bd0f3e 0x11fc215402d808a) (w 0x44c0ba813c8077 0x276072874c811f 0x13e068804f0179 0x127c00080d7011d)) (q (w 0xb4011804502de 0x23e23f841309a2 0x15406740a5886a 0x74c03380270176) (w 0x2f404781650866 0xb405280d1080e 0x24022816f0046 0x11fc2e880408047))))) (q (q (q (q (w 0x17440d64027886a 0x19c0138091005b 0x10d4004816f08fe 0x9c1c2802c804f) (w 0x8c004816f08fe 0x3b407d4027886a 0x114013807f035a 0x69424e40278012)) (q (w 0x104c268816f0946 0xa42016c43508fe 0x68c0d086250ae2 0x134408a802d0356) (w 0x10d4004847f0826 0xb40d44027804e 0x11fc209802709a2 0x1272013c4350012))) (q (q (w 0x9c3cf80190116 0x1140b7847f086a 0x26022804f0012 0x6600981d3019d) (w 0x127c0ad84050349 0x119c23780d8804f 0xd9c0ec4027804e 0x18c00c80270846)) (q (w 0x8c0b7800f0262 0x101c0048013017a 0xb623f804501fe 0x69420880790571) (w 0x289c016849f02b6 0x4c40318019004e 0x11fc07f8407017a 0x3c009802302de)))) (q (q (q (w 0x22007c0450012 0x41c04c401980ae 0x660228019040e 0x230c013c273008d) (w 0x1e7c23f8435093a 0x4c007802f0032 0x1140b780230012 0x126402f81f4801f)) (q (w 0x3c04a8435093a 0x4c0b7847f008a 0x127446180270012 0x5bc23f8095086a) (w 0x240098023008a 0x7c4eb4009801e 0x4e5c38692801f 0xca00cc01f0fd5))) (q (q (w 0x772011c47d0056 0x7c003857105f2 0x1fb43bb801b0ea6 0x734517402788fe) (w 0x130c3f081810496 0xbe439c402d8632 0x1e6c3c282ad005a 0x32a016c7210f52)) (q (w 0x1c01682d701ce 0x1ea423e87850e42 0x7743a680e30016 0x9c015809d0af6) (w 0x8c01380190046 0x4c01180270ae6 0xa8c5f3401388fe 0x16640038ac48033))))))) (q (q (q (q (q (q (w 0x794166402388fe 0xac00981cd05da 0xbe01b89cc804f 0xde23f87eb0035) (w 0x6ac0eb82331069 0x93c52681c30083 0xac0ef826d0042 0x862cc81cd10ca)) (q (w 0x28bc0e184c10081 0x2f9c54e8261149a 0x16640e688650042 0x236433e40218056) (w 0x15cc01640418e72 0x6c00982eb05e6 0x11f4019800b08fe 0x78c00382bb0056))) (q (q (w 0x102016c0270462 0x15cc08586ef0256 0xa2423f801b08fa 0x354502856f0432) (w 0x13402a815902be 0x80c03683a30106 0x61c23f882d005a 0x11f401980130086)) (q (w 0x734003802b0016 0x4e013823103c6 0x8601082670221 0xcc01180270026) (w 0x4e01b802b08fa 0x15cc08582770ddd 0x11f4019847f0036 0x4c0c082bb0056)))) (q (q (q (w 0xb623f8adc8027 0x11fc00d80130fd5 0xd2c17c40138022 0x11f423f80070192) (w 0x11fc3f680078056 0x4401580430026 0x11f401980208023 0x2e4c01380230056)) (q (w 0x8c40f1817b08fe 0x246c2f440138022 0xe3c02480e90836 0x20b43cd812b0632) (w 0xac2b9810b0dde 0x11f423f80110072 0xaec0c0807d0016 0xac23e8033005a))) (q (q (w 0x34a005c06b0026 0xac021800b000e 0x28423f80110072 0x1e23f80110072) (w 0x2e0e68085005d 0x22aa008c0071629 0x1fa400d4013800e 0x8e00482e28043)) (q (w 0x1694013c0db029d 0xb5c0f9402b806a 0x16f440c80e701d6 0x4ac18c80270f76) (w 0xd405a8934804f 0xbe489816a805b 0x21d458783730095 0x170403483150626))))) (q (q (q (q (w 0x9741e58855007e 0x4ac3cc867d0fce 0xac0c040378dd6 0x179c2f885bb054a) (w 0x1643b286c1062e 0x1d943d082e3006e 0x2b640098ae90ae2 0x62c017402b95be)) (q (w 0x8c015402f800e 0x1cc3d1402b80f2 0x15d42618181004e 0xcc3cb87a116fe) (w 0xac00987350f02 0x1060038a58807f 0x14a400540438302 0x11600389128017))) (q (q (w 0x4fa023c0590069 0xb2024c2d70ca6 0x12430a866b00b2 0xb6394803f00e6) (w 0xd8c09f80f31319 0x1f412986c710ce 0xe3c01f802d0302 0xb601580330e66)) (q (w 0x280c11080c705f9 0x27340428835024e 0x1260038529039a 0x19ac21580470871) (w 0xef457783cb06c6 0x94c038860f0c3a 0x36c024818100fa 0x1bbc399838f005a)))) (q (q (q (w 0xfc394872f0d9a 0x1c01580330026 0x2d402c867e805b 0xf2441685e7126e) (w 0x734013807310ca 0xac019803f0a52 0x1aea013c02d0256 0x2f141e1869b00b6)) (q (w 0x2b9413882e7062e 0x1f6c578879b0df2 0x604261825300fa 0x16ec43a85f1004e) (w 0xac019803f0b82 0x2a013c02d0576 0x1eec0c0806d01b6 0xb401382a50fce))) (q (q (w 0x2934125803c804f 0x1e1c36e831909fe 0x12403980f501ee 0x1e143968529039a) (w 0x19ca016c0330efe 0x16043c389e5005e 0x27c3258319006a 0x7f4038888b0ffa)) (q (w 0xb40c0825300fa 0x1cb43c2877f0216 0x9c36d877b0eae 0xac0198013007e) (w 0xb7414986c0804f 0x17c44f5811500b2 0x1d943f685bb02aa 0x1d403b402d8e42)))))) (q (q (q (q (q (w 0x1a8406d8837031e 0xdc016815d0f76 0x4ac3f687650e42 0x1dd408a89ea805f) (w 0x4ac32c893508be 0xfec0584035862e 0x2054309831b123e 0x10b42f881ff000a)) (q (w 0xa4c04d80dd01be 0x69416e8689092a 0x4ac1c7824d022a 0x7435586c90e22) (w 0x24ac3914005800e 0x19a43558035000a 0xbc2ba8711003a 0x2dcc1c7812b126e))) (q (q (w 0x275c4f387eb011a 0xac01f8033004e 0x36c0058b4a800b 0x843a3400b80da) (w 0xaec0f184c30ae6 0xac42287250e86 0x272002c0050e9a 0x15cc5c987650372)) (q (w 0x5ec10380090072 0x86002802b000e 0x9e0c0825308ed 0x2401c80210289) (w 0x1c2cd4005800a 0x2e41ec80248043 0x1fb2012c00702de 0x21c472402b8012)))) (q (q (q (w 0xbe003808108d2 0x2d84479800b0609 0x179c2f885bb0bca 0x2e39c8123062e) (w 0x3a200cc5290031 0x48c18b8b611036 0x68c12140358e72 0x1c17a827f072a)) (q (w 0x1fb42ba8030806f 0x1c04082ac807b 0x11e01887ec807f 0x62c360819d16d9) (w 0x2d2c03e898f167a 0x1ea418c80110302 0x253c0e5802f02e6 0x1ce43b282e3043e))) (q (q (w 0x22843d440118ae2 0xc5418c83130286 0x35c038888b0c96 0x1b0403e8253013e) (w 0x6400581811696 0x1d9439c80110f42 0x15c417187910dd6 0x1e40228005043e)) (q (w 0x5f40598a388017 0x460038465007e 0x2e1408f818704a9 0xd409087fd0d82) (w 0x15cc03e82531696 0x604008801b174a 0x2c01f80450082 0x71a00cc013000a))))) (q (q (q (q (w 0xbe230846300f6 0x3bc08c856d05a1 0x90c09d8bbb0466 0xbd40948395006e) (w 0xfc0be843d005e 0x1040134035800e 0x1e6c2f385f10f8a 0x2e9441685730632)) (q (w 0x6401a801b0dde 0x2c01f80450026 0x4401a4019800a 0x2c00c874d020a) (w 0x8c005c045000a 0x2bc49981468023 0x81c233816f0fa6 0x140c1c587ac8033))) (q (q (w 0x60403e825313a6 0x1e6c18c804109fe 0x15cc41686ef174a 0x94004803908ce) (w 0x81c23382f50032 0x140058011007e 0xe40a28007008a 0x2b64005c00b0012)) (q (w 0x31441b80c08023 0x19f4016816701b6 0x4a41c5811f126e 0x2dfc018802f05ee) (w 0x2c3f68b73007a 0x4c0028011007e 0xac0058845000e 0x64c05f40058016)))) (q (q (q (w 0x1d945c889370cfa 0x15d45bf89e7071e 0x7c000814d13ae 0x7c3f681330066) (w 0x1c6c2618b968017 0xcc00587150e16 0x2e003801f0266 0xe2c0a989370cf9)) (q (w 0x2c84228821b023e 0x2dfc0be80ad005e 0x7c0a6803d0fda 0x1c005813300ca) (w 0x7c0058133008e 0xb0a005c01f0056 0x1c24a4011800e 0x6e00384508033))) (q (q (w 0x254a012c007084d 0x1c1ca4027800e 0xce00388e4805b 0x24a01ac0070b41) (w 0x1c2274037800e 0x106003811a807f 0x4a2023c00704f5 0x8c446e4007800e)) (q (w 0x12e11883648093 0x1d4a01cc0090071 0x40b9404d8af6 0x13fc1928142809f) (w 0x2c00240558552 0x12005c139000b 0xc2c0024057826a 0x17e116800480b7))))))))) (q (q (q (q (q (q (w 0x12031c2410009 0x6dc0024065848a 0x1ae155800480cf 0x12036c2ef0009) (w 0xc7400240498092 0xfe01f800480e3 0x1200ac0150009 0xa9c002404b8096)) (q (w 0x186030800480e7 0x1ea2002c0530009 0x3e2029c79b0f92 0x5f409682830082) (w 0x15bc12c802c8083 0xa0c14d817d0082 0x14c02e879a8083 0xf453c871480a7))) (q (q (w 0x1241598b68807b 0x7c03c405d836a 0xb84190832c80eb 0x17145ce81d480ef) (w 0x212c02a85f680f3 0x19c024405584a6 0xc8c2c34049802a 0x76c001862f0ab6)) (q (w 0x18c41e383c509aa 0xe27f866500aa 0xad202ac07515b1 0x12600a80490362) (w 0x1e4402480030f51 0x192c32e879b0dd6 0xaec03e80790ae2 0x10c56c805504a6)))) (q (q (q (w 0x8c0098bc1008a 0x5a408f80708007 0x8e021807d0006 0x10c15f8a890009) (w 0x1dc0d340498006 0x17c404487210cee 0x1fd45d385bb06e2 0xe3c09289bf0eba)) (q (w 0xc400e87150d56 0x12436487170e36 0x2114021800300fa 0xc601587ed008a) (w 0x8e416b81bd00d5 0xc02182530fb6 0x1560098ba48093 0xc02180150095))) (q (q (w 0xfc01681a2802b 0xc017817d0156 0x139c0fb805a805b 0x1d2201fc38f09fe) (w 0xb43a1803f0026 0x1d1c00a806100da 0x16f444f800300be 0x11401880090046)) (q (w 0x17642f88048802b 0x8c03e85c10b76 0x1400a802d8086 0xc400180090026) (w 0x15201fcb5b002b 0x15cc04e4049805a 0xc400a80490072 0xbc0034015807e))))) (q (q (q (q (w 0x9c01940078006 0x14ac545817d08ca 0x12b42ba81ec804f 0x17400285d30326) (w 0x43401080430a42 0x54013801f0a56 0x6a010c0450006 0xbc0be84a10416)) (q (w 0x19f200dc0030082 0x29e40a88a7500b2 0x27ac2ba801b0f0a 0xc0098005001e) (w 0x182c2de889f00fa 0x3840218a5f0b82 0x7c3f68015003e 0x3e0228021002a))) (q (q (w 0x1c6c00e803d0d55 0x3c03e87210e46 0x10c0228021003e 0x7c0158003002a) (w 0x3b4012400f802a 0x56001800f0456 0x3c079811900c9 0x6200dc00300be)) (q (w 0x3c0018435008e 0x61c05b401988ca 0x643f64021801e 0x10d409280348033) (w 0x1abc3f6874300de 0x11402187470cda 0x64010800f022a 0xbe3d7886c804f)))) (q (q (q (w 0x4540218a8900fa 0xc63f68027001e 0x1fb42c08a8904f1 0x144092864b00d2) (w 0x1aac390871504a2 0x1b2438b8669119e 0x10c00c80270062 0x66010800f022a)) (q (w 0x54003800b0345 0xc21a80410022 0x6402287ed001e 0x27ac03e8606800f) (w 0xf0c12989d713ce 0x63c027849f000a 0x211400c80450086 0x1c00784350002))) (q (q (w 0xdc01740018006 0x27ac53c8a75003a 0x403e89d713ce 0x64022800f0086) (w 0xac3f68845000e 0x2d6c0168ba48003 0x47c14c40078002 0x140388025005a)) (q (w 0x1c21a80f30036 0x3c01185bd109e 0x160018001008a 0x8da003c05700e1) (w 0x15cc12980530bae 0x7dc0038b5b174a 0xe410380b700e6 0x4c002816f0012)))))) (q (q (w 0x10c03e8045001e 0x1fb2000c0030002 0x64400f8003012e 0xd2c000c00f0002) (w 0x1e0068000800b 0x2004c3490001 0x5c000400b868a 0xec01480a2801b)) (w 0x240008007001a 0x415d804d0016 0x1c440018062800f 0x240028001000e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h15 h39 h59 h79 h94 h95 h112 h115 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1051,(R u98 Z2148 98),Z3639⟩,⟨Z332,Z1231,(R u127 Z2420 127),Z3918⟩,⟨Z588,(R (R Z1469 u31 31) u61 61),Z2757,Z4029⟩,⟨Z794,(R u98 Z1838 98),(R u59 Z3080 59),Z4129⟩⟩,⟨⟨(R u65 Z115 65),(R u18 Z1083 18),Z2207,Z3763⟩,⟨Z398,Z1282,Z2488,(R Z3938 u124 124)⟩,⟨(R u15 Z620 15),Z1512,(R u127 (R u115 Z2837 115) 127),(R Z4048 u124 124)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z3325,(R Z4163 u124 124)⟩⟩,⟨⟨Z185,Z1161,(R (R Z2297 u47 47) u61 61),Z3823⟩,⟨(R u65 Z443 65),(R u59 Z1351 59),(R u115 Z2636 115),(R Z3959 u124 124)⟩,⟨(R Z668 u79 79),(R u34 (R u1 Z1668 1) 34),(R Z2910 u128 128),Z4068⟩,⟨Z948,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3464,Z948⟩⟩,⟨⟨(R Z270 u2 2),Z1211,(R u112 Z2356 112),Z3895⟩,⟨(R u15 Z518 15),Z1407,Z2710,Z4008⟩,⟨(R Z722 u94 94),(R u98 (R Z1745 u66 66) 98),Z2989,Z4098⟩,⟨(R u82 Z997 82),Z2076,Z3560,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1058,(R u98 Z2157 98),Z3682⟩,⟨(R (R Z352 u79 79) u103 103),Z1235,(R u112 Z2466 112),Z3923⟩,⟨Z599,(R (R Z1494 u94 94) u95 95),Z2781,Z4033⟩,⟨Z817,Z1850,(R (R Z3200 u61 61) u64 64),Z4144⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z1109 82),(R Z2221 u123 123),Z3774⟩,⟨Z403,(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3943⟩,⟨(R u15 Z633 15),Z1606,(R u127 (R u115 Z2850 115) 127),Z4052⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z3337,(R Z4167 u124 124)⟩⟩,⟨⟨(R u1 Z205 1),(R Z1181 u95 95),Z2307,Z3830⟩,⟨(R u65 Z450 65),Z1375,(R (R u115 Z2644 115) u123 123),Z3983⟩,⟨Z680,(R u98 (R u65 Z1694 65) 98),Z2947,Z4075⟩,⟨(R u115 Z953 115),(R u39 Z2018 39),Z3489,(R u115 Z953 115)⟩⟩,⟨⟨(R Z296 u66 66),Z1215,Z2363,Z3901⟩,⟨(R u15 Z531 15),Z1418,(R (R Z2726 u55 55) u61 61),Z4012⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1781,Z3010,Z4102⟩,⟨(R u82 Z1007 82),Z2093,Z3594,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1065,(R u98 Z2163 98),Z3703⟩,⟨Z378,Z1265,(R u112 Z2476 112),Z3927⟩,⟨Z607,(R (R Z1499 u95 95) u125 125),Z2788,Z4037⟩,⟨(R u112 Z822 112),(R u39 Z1867 39),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4149 u124 124)⟩⟩,⟨⟨(R u65 Z129 65),Z1129,Z2253,Z3801⟩,⟨(R u1 Z415 1),(R u82 Z1322 82),(R u98 (R u82 Z2577 82) 98),Z3948⟩,⟨Z652,(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z4058⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3395,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1190,(R Z2323 u125 125),Z3866⟩,⟨Z491,(R Z1391 u123 123),Z2664,Z3988⟩,⟨Z702,(R u98 Z1731 98),(R (R Z2960 u123 123) u125 125),Z4081⟩,⟨(R u115 Z963 115),Z2053,Z3500,(R u115 Z963 115)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1223,(R u112 Z2369 112),Z3907⟩,⟨Z547,Z1426,Z2736,Z4017⟩,⟨(R u15 Z778 15),(R u34 Z1800 34),(R u63 (R u59 Z3019 59) 63),Z4119⟩,⟨(R u82 Z1011 82),Z2103,Z3614,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1074,(R u59 Z2186 59),Z3738⟩,⟨Z389,Z1273,(R (R u112 Z2484 112) u128 128),Z3933⟩,⟨Z614,Z1504,Z2802,Z4043⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,(R u127 Z3260 127),Z4159⟩⟩,⟨⟨Z173,(R (R Z1154 u31 31) u55 55),(R u112 Z2262 112),Z3809⟩,⟨(R u65 Z434 65),(R u82 Z1334 82),(R u115 Z2623 115),Z3954⟩,⟨Z664,(R (R Z1657 u95 95) u128 128),Z2901,(R Z4063 u124 124)⟩,⟨(R u82 Z914 82),(R u39 Z1962 39),Z3451,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1199,Z2329,Z3875⟩,⟨(R Z510 u66 66),Z1400,(R u115 Z2680 115),Z3996⟩,⟨(R Z718 u94 94),(R u98 Z1737 98),Z2966,Z4090⟩,⟨(R u18 Z972 18),(R u112 Z2057 112),Z3540,(R u18 Z972 18)⟩⟩,⟨⟨(R u15 Z317 15),Z1227,Z2375,Z3914⟩,⟨(R Z559 u79 79),(R Z1442 u124 124),(R Z2750 u125 125),Z4021⟩,⟨(R u15 Z783 15),(R u98 Z1827 98),(R u63 (R u59 Z3031 59) 63),Z4123⟩,⟨Z1025,Z2115,Z3619,Z1025⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1052,(R u98 Z2151 98),Z3641⟩,⟨(R (R Z348 u79 79) u103 103),Z1232,(R u112 Z2462 112),Z3920⟩,⟨Z590,(R (R Z1470 u31 31) u61 61),Z2762,Z4030⟩,⟨Z814,(R u98 Z1839 98),Z3177,Z4130⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1087 18),(R Z2217 u123 123),Z3765⟩,⟨Z400,Z1286,(R Z2512 u51 51),Z3939⟩,⟨(R u15 Z621 15),Z1513,(R u127 Z2841 127),Z4049⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1922 34),Z3327,Z4164⟩⟩,⟨⟨Z187,(R Z1177 u95 95),(R (R Z2299 u47 47) u61 61),Z3826⟩,⟨(R u65 Z446 65),(R u59 Z1361 59),(R u115 Z2639 115),Z3960⟩,⟨(R Z670 u79 79),(R u34 (R u1 Z1669 1) 34),(R Z2911 u128 128),Z4069⟩,⟨(R u115 Z950 115),Z2011,Z3465,(R u115 Z950 115)⟩⟩,⟨⟨Z275,Z1212,(R u112 Z2357 112),Z3896⟩,⟨(R u15 Z519 15),Z1411,(R (R Z2721 u55 55) u61 61),Z4009⟩,⟨(R Z723 u94 94),Z1746,Z2997,(R Z4099 u124 124)⟩,⟨(R u82 Z998 82),Z2077,Z3582,(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1059,(R u98 Z2158 98),Z3684⟩,⟨Z353,Z1259,(R u112 Z2470 112),Z3924⟩,⟨Z600,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2782,Z4034⟩,⟨(R u112 Z818 112),Z1852,(R (R Z3201 u61 61) u64 64),Z4145⟩⟩,⟨⟨(R u65 Z126 65),(R u82 Z1114 82),(R Z2222 u123 123),Z3793⟩,⟨Z404,(R u18 Z1302 18),(R u34 (R u18 Z2557 18) 34),Z3944⟩,⟨(R u15 Z634 15),(R (R Z1628 u31 31) u64 64),Z2859,Z4054⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z3339,(R u82 Z902 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1182,Z2309,Z3832⟩,⟨(R u65 Z452 65),Z1381,(R (R u115 Z2645 115) u123 123),Z3984⟩,⟨Z692,(R u98 (R u65 Z1695 65) 98),Z2948,Z4076⟩,⟨Z960,(R u39 Z2021 39),Z3495,Z960⟩⟩,⟨⟨(R Z298 u66 66),Z1216,Z2365,Z3902⟩,⟨Z541,Z1421,Z2730,(R Z4013 u124 124)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u115 Z1792 115),(R Z3013 u124 124),Z4114⟩,⟨(R u82 Z1008 82),Z2094,Z3595,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1069,Z2170,Z3706⟩,⟨Z380,Z1267,(R u112 Z2479 112),Z3929⟩,⟨Z611,Z1501,Z2793,Z4039⟩,⟨(R u112 Z823 112),Z1886,(R (R (R Z3226 u94 94) u125 125) u128 128),(R Z4150 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1150 u31 31),(R u112 Z2254 112),Z3803⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3950⟩,⟨Z653,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z4060⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z3399,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1191,(R Z2325 u125 125),Z3868⟩,⟨Z497,(R (R Z1392 u95 95) u123 123),Z2665,Z3991⟩,⟨Z704,(R u98 Z1732 98),(R (R Z2961 u123 123) u125 125),Z4082⟩,⟨Z964,(R u112 Z2054 112),Z3505,Z964⟩⟩,⟨⟨(R u39 Z310 39),Z1224,(R u112 Z2370 112),Z3908⟩,⟨Z548,Z1428,Z2739,Z4018⟩,⟨(R u15 Z779 15),(R u34 Z1802 34),(R u63 (R u59 Z3024 59) 63),Z4120⟩,⟨(R u82 Z1012 82),Z2106,Z3615,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1076,(R u59 Z2190 59),Z3739⟩,⟨Z391,Z1274,(R (R u112 Z2485 112) u128 128),Z3935⟩,⟨Z616,Z1507,Z2804,Z4045⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1900 u103 103),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4160 u124 124)⟩⟩,⟨⟨Z174,(R (R Z1155 u31 31) u55 55),(R u112 Z2267 112),Z3810⟩,⟨(R u65 Z437 65),Z1341,(R u115 Z2630 115),Z3956⟩,⟨(R Z665 u79 79),Z1659,(R Z2906 u128 128),Z4064⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3460,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1200,Z2336,Z3877⟩,⟨Z512,Z1401,Z2692,Z3997⟩,⟨Z719,(R u98 Z1739 98),Z2971,Z4094⟩,⟨(R u18 Z974 18),(R Z2060 u103 103),Z3542,(R u18 Z974 18)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1228,Z2380,Z3915⟩,⟨(R Z560 u79 79),(R Z1444 u124 124),(R Z2752 u125 125),Z4023⟩,⟨(R u15 Z785 15),(R u98 Z1828 98),(R u63 (R u59 Z3037 59) 63),Z4125⟩,⟨Z1032,(R u34 Z2122 34),Z3620,Z1032⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1053,(R u98 Z2152 98),Z3651⟩,⟨(R (R Z350 u79 79) u103 103),Z1233,(R u112 Z2463 112),Z3921⟩,⟨Z594,(R (R Z1471 u31 31) u61 61),Z2778,Z4031⟩,⟨Z815,(R u98 Z1840 98),(R (R Z3198 u61 61) u64 64),(R Z4131 u124 124)⟩⟩,⟨⟨(R u65 Z117 65),(R u82 Z1103 82),Z2218,Z3771⟩,⟨Z401,(R u18 Z1290 18),(R u115 Z2525 115),Z3941⟩,⟨(R u15 Z622 15),Z1515,(R u127 (R u115 Z2843 115) 127),Z4050⟩,⟨(R u18 Z891 18),(R u34 Z1923 34),Z3328,(R Z4165 u124 124)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1179 u95 95),(R (R Z2300 u47 47) u61 61),Z3827⟩,⟨(R u65 Z447 65),Z1369,(R (R u115 Z2641 115) u123 123),Z3981⟩,⟨Z671,(R u98 (R u65 Z1689 65) 98),Z2912,Z4072⟩,⟨Z951,(R u39 Z2014 39),Z3467,Z951⟩⟩,⟨⟨Z287,Z1213,(R u112 Z2358 112),Z3899⟩,⟨(R u15 Z525 15),Z1412,(R (R Z2722 u55 55) u61 61),Z4010⟩,⟨(R (R u15 Z746 15) u47 47),(R Z1770 u51 51),Z2998,(R Z4100 u124 124)⟩,⟨(R u82 Z999 82),Z2088,Z3589,(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1063,(R u98 Z2160 98),Z3686⟩,⟨Z372,Z1262,(R u112 Z2472 112),Z3925⟩,⟨Z605,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2783,Z4035⟩,⟨(R u112 Z819 112),(R u39 Z1854 39),Z3220,Z4146⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1115 82),Z2223,Z3794⟩,⟨Z405,(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3945⟩,⟨Z650,(R (R Z1629 u31 31) u64 64),Z2875,Z4055⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),Z3341,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1184,Z2311,Z3849⟩,⟨Z486,(R (R Z1389 u95 95) u123 123),(R (R u115 Z2646 115) u123 123),Z3985⟩,⟨Z694,(R u34 (R Z1729 u2 2) 34),Z2958,(R Z4077 u124 124)⟩,⟨(R u115 Z961 115),(R u112 Z2051 112),Z3496,(R u115 Z961 115)⟩⟩,⟨⟨Z300,Z1218,(R u112 Z2367 112),Z3903⟩,⟨Z542,Z1423,Z2732,(R Z4014 u124 124)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1794 u103 103),(R Z3015 u124 124),Z4116⟩,⟨(R u82 Z1009 82),Z2096,Z3596,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1070,(R u59 Z2184 59),Z3733⟩,⟨Z382,Z1268,(R (R u112 Z2482 112) u128 128),Z3930⟩,⟨Z612,Z1502,Z2794,Z4040⟩,⟨(R Z824 u79 79),Z1887,(R (R (R Z3227 u94 94) u125 125) u128 128),Z4152⟩⟩,⟨⟨Z141,(R (R Z1151 u31 31) u55 55),(R u112 Z2256 112),Z3806⟩,⟨(R u1 Z421 1),(R u82 Z1328 82),(R u98 (R u82 Z2586 82) 98),Z3951⟩,⟨Z654,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2884 u55 55) u64 64),Z4061⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3432,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1192,(R Z2326 u125 125),Z3873⟩,⟨Z498,(R (R Z1393 u95 95) u123 123),(R Z2671 u51 51),Z3992⟩,⟨Z706,(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),Z4083⟩,⟨Z970,(R u112 Z2055 112),Z3536,Z970⟩⟩,⟨⟨(R u15 Z314 15),Z1225,(R u112 Z2371 112),Z3911⟩,⟨Z554,Z1432,(R Z2747 u125 125),Z4019⟩,⟨(R u15 Z780 15),(R u34 Z1811 34),(R u63 (R u59 Z3025 59) 63),Z4121⟩,⟨Z1021,Z2109,Z3617,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1077 18),Z2198,Z3741⟩,⟨Z392,Z1277,(R (R u112 Z2486 112) u128 128),Z3936⟩,⟨Z617,Z1509,Z2805,Z4046⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1901 u103 103),Z3317,Z4161⟩⟩,⟨⟨Z176,Z1156,(R Z2273 u124 124),Z3814⟩,⟨(R u65 Z440 65),(R u59 Z1345 59),(R u115 Z2632 115),Z3957⟩,⟨(R Z666 u79 79),(R u34 (R u1 Z1663 1) 34),(R Z2907 u128 128),Z4065⟩,⟨Z917,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3462,Z917⟩⟩,⟨⟨(R u65 Z238 65),Z1202,Z2338,Z3879⟩,⟨(R u15 Z513 15),Z1404,(R Z2699 u124 124),Z3998⟩,⟨(R Z720 u94 94),(R u98 Z1740 98),Z2977,Z4096⟩,⟨(R u18 Z981 18),Z2064,Z3543,(R u18 Z981 18)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1229,(R u127 (R u112 Z2411 112) 127),(R Z3916 u124 124)⟩,⟨(R Z564 u79 79),(R Z1446 u124 124),Z2753,Z4024⟩,⟨Z789,(R u98 Z1836 98),(R u59 Z3073 59),Z4126⟩,⟨Z1038,(R u34 Z2137 34),Z3632,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1057,(R u98 Z2154 98),Z3680⟩,⟨(R (R Z351 u79 79) u103 103),Z1234,(R u112 Z2465 112),Z3922⟩,⟨Z595,(R (R Z1473 u31 31) u61 61),Z2779,(R Z4032 u124 124)⟩,⟨(R u112 Z816 112),(R u98 Z1841 98),(R (R Z3199 u61 61) u64 64),Z4132⟩⟩,⟨⟨(R u65 Z118 65),(R u82 Z1108 82),(R Z2219 u123 123),Z3773⟩,⟨Z402,(R u18 Z1293 18),Z2539,Z3942⟩,⟨Z628,Z1516,(R u127 Z2847 127),Z4051⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1932 98),Z3335,Z4166⟩⟩,⟨⟨(R Z191 u66 66),(R Z1180 u95 95),(R (R Z2302 u47 47) u61 61),Z3829⟩,⟨(R u65 Z449 65),Z1370,(R (R u115 Z2642 115) u123 123),Z3982⟩,⟨Z679,(R u98 (R u65 Z1692 65) 98),Z2946,Z4074⟩,⟨(R u115 Z952 115),(R u39 Z2017 39),Z3488,(R u115 Z952 115)⟩⟩,⟨⟨Z288,Z1214,(R u112 Z2359 112),Z3900⟩,⟨(R u15 Z530 15),Z1413,(R (R Z2724 u55 55) u61 61),Z4011⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R u115 Z1780 115),Z3001,Z4101⟩,⟨(R u82 Z1000 82),Z2091,Z3591,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1064,(R u98 Z2161 98),Z3688⟩,⟨Z377,Z1264,(R u112 Z2474 112),Z3926⟩,⟨Z606,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2787,Z4036⟩,⟨(R u112 Z821 112),(R u39 Z1866 39),(R (R Z3224 u125 125) u128 128),Z4148⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1121 82),(R u112 Z2250 112),Z3800⟩,⟨Z406,(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z3946⟩,⟨Z651,(R (R Z1630 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),Z4057⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3372,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1187,Z2315,Z3861⟩,⟨Z488,(R (R Z1390 u95 95) u123 123),Z2647,Z3986⟩,⟨Z701,(R u98 Z1730 98),(R (R Z2959 u123 123) u125 125),Z4078⟩,⟨(R u115 Z962 115),(R u112 Z2052 112),Z3498,(R u115 Z962 115)⟩⟩,⟨⟨(R u15 Z308 15),Z1222,(R u112 Z2368 112),Z3905⟩,⟨Z546,Z1425,Z2733,Z4016⟩,⟨Z777,Z1799,(R Z3017 u124 124),Z4117⟩,⟨(R u82 Z1010 82),Z2102,Z3613,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1072,Z2185,Z3735⟩,⟨Z386,Z1271,(R u112 Z2483 112),Z3932⟩,⟨Z613,Z1503,Z2799,Z4042⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,(R (R Z3229 u94 94) u128 128),Z4158⟩⟩,⟨⟨Z172,(R (R Z1153 u31 31) u55 55),Z2258,Z3808⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),Z3953⟩,⟨Z663,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2898,Z4062⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z3434,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1196,(R Z2328 u125 125),Z3874⟩,⟨(R Z509 u66 66),Z1394,(R u115 Z2679 115),Z3995⟩,⟨Z715,(R u98 Z1736 98),Z2965,Z4084⟩,⟨(R u18 Z971 18),Z2056,Z3538,(R u18 Z971 18)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1226,Z2374,Z3913⟩,⟨Z558,Z1437,(R Z2748 u125 125),Z4020⟩,⟨(R u15 Z782 15),(R u98 Z1826 98),(R u63 (R u59 Z3030 59) 63),(R Z4122 u124 124)⟩,⟨Z1023,Z2112,Z3618,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u18 Z1081 18),Z2200,Z3756⟩,⟨Z395,Z1280,(R (R u112 Z2487 112) u128 128),Z3937⟩,⟨Z618,Z1510,(R u127 Z2834 127),Z4047⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1910 34),Z3318,Z4162⟩⟩,⟨⟨Z184,Z1158,Z2276,Z3816⟩,⟨(R u65 Z441 65),(R u59 Z1350 59),(R u115 Z2633 115),Z3958⟩,⟨(R Z667 u79 79),(R u34 (R u1 Z1666 1) 34),(R Z2909 u128 128),Z4066⟩,⟨(R Z941 u51 51),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3463,(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z239 65),Z1210,Z2339,Z3881⟩,⟨(R u15 Z517 15),Z1406,Z2700,Z4004⟩,⟨(R Z721 u94 94),(R u98 Z1742 98),Z2978,Z4097⟩,⟨(R u18 Z985 18),Z2065,Z3553,(R u18 Z985 18)⟩⟩,⟨⟨Z329,Z1230,(R u127 (R u112 Z2414 112) 127),Z3917⟩,⟨Z565,Z1447,Z2755,Z4027⟩,⟨Z791,(R u98 Z1837 98),(R u59 Z3075 59),Z4128⟩,⟨Z1043,(R u98 Z2145 98),Z3633,Z1043⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
