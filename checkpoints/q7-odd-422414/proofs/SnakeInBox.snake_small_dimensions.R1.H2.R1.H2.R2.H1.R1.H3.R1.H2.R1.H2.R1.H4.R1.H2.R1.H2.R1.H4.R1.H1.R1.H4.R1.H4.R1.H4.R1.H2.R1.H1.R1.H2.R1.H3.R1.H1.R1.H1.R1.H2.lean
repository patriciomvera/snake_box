import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2574829 : Store4 := (node (node (node (node (node (lf 548871) (lf 133603213598867) (lf 9150666052578913616040) (lf 131953073193006)) (node (lf 5570256915) (lf 1597507) (lf 1135041812513980628) (lf 13825253454)) (node (lf 14966513807) (lf 8781650092016033906830) (lf 3350935) (lf 14966513807)) (node (lf 3825541159) (lf 123709890977997) (lf 136349106503696) (lf 3825541159))) (node (node (lf 13355835527) (lf 66524816023607) (lf 1941613) (lf 133053121708086)) (node (lf 10268893331) (lf 1745097) (lf 16712106216) (lf 123159932829786)) (node (lf 53330676293657) (lf 14564368595) (lf 3490139) (lf 53330676293657)) (node (lf 129205167022219) (lf 9298167940976811278492) (lf 131951596797976) (lf 129205167022219))) (node (node (lf 11476885643) (lf 102816283967642) (lf 1958123) (lf 13087801408)) (node (lf 1269787) (lf 15638012041) (lf 1949918) (lf 16644874360)) (node (lf 123708011454621) (lf 136904298930389) (lf 3539307) (lf 123708011454621)) (node (lf 1071952929991475342) (lf 1859683) (lf 128653330300956) (lf 1071952929991475342))) (node (node (lf 113811198697611) (lf 138551351550138) (lf 134706483716307) (lf 14631329882)) (node (lf 85837127663781805736280084) (lf 893005) (lf 3211559) (lf 85837127663781805736280084)) (node (lf 15302197410) (lf 122610245066907) (lf 85771570872336) (lf 15302197410)) (node (lf 132504104607913) (lf 130857454813382) (lf 15704809578) (lf 132504104607913)))) (node (node (node (lf 1335431) (lf 3825639475) (lf 1630362445917274154) (lf 102266795671606)) (node (lf 12013707411) (lf 811075) (lf 991287) (lf 133054732320846)) (node (lf 122056529363086) (lf 7584096333) (lf 3506497) (lf 122056529363086)) (node (lf 11342766217) (lf 139103053766861) (lf 100065759117336) (lf 11342766217))) (node (node (lf 92919001325703) (lf 94300641405253634983526424) (lf 110016824881924623227781164) (lf 12482797626)) (node (lf 100615582834823) (lf 1876181) (lf 2072701) (lf 136354072559706)) (node (lf 12953329821) (lf 16443449557) (lf 3490145) (lf 12953329821)) (node (lf 7315267629) (lf 1843423) (lf 10940022812) (lf 7315267629))) (node (node (lf 112709673787531) (lf 35738222026781) (lf 1958063) (lf 123158187999296)) (node (lf 12550643867) (lf 129206509478091) (lf 3326211) (lf 138554169589866)) (node (lf 123708011454609) (lf 123709622395033) (lf 3482023) (lf 123708011454609)) (node (lf 35737416622097) (lf 827491) (lf 138548935098396) (lf 35737416622097))) (node (node (lf 13892968591) (lf 1581121) (lf 134156727763122) (lf 15704342595)) (node (lf 121506572230805) (lf 15906611405) (lf 3457327) (lf 121506572230805)) (node (lf 10846928731713944436742) (lf 999920078253801626) (lf 102264245534736) (lf 10846928731713944436742)) (node (lf 1080969475564880040) (lf 130857051930790) (lf 16912769148) (lf 1080969475564880040)))) (node (node (node (lf 1597579) (lf 3825655847) (lf 130307900137643) (lf 113261912113206)) (node (lf 12013756563) (lf 1859779) (lf 1684412238985347126) (lf 15033172054)) (node (lf 18143888220177) (lf 50033618231379) (lf 3293509) (lf 18143888220177)) (node (lf 15637749897) (lf 139103322218701) (lf 13087473688) (lf 15637749897))) (node (node (lf 900812294115631238) (lf 1414163272302936090) (lf 139104396091597) (lf 123157785346106)) (node (lf 1253401) (lf 927851487757353094) (lf 1711436585126035516) (lf 131956428636256)) (node (lf 15100813465) (lf 16443416725) (lf 3309923) (lf 15100813465)) (node (lf 1360113478899384334) (lf 1843297) (lf 105563585773596) (lf 1360113478899384334))) (node (node (lf 9731956875) (lf 35738221977629) (lf 132507057856689) (lf 133053792796736)) (node (lf 14698111123) (lf 129207314800843) (lf 3547567) (lf 136355683172466)) (node (lf 1368227) (lf 1117012018828214424) (lf 3187075) (lf 1368227)) (node (lf 62126769446929) (lf 1876195) (lf 12483584058) (lf 62126769446929))) (node (node (lf 97316511015049) (lf 1441187618913452064) (lf 68727597867061) (lf 16241942642)) (node (lf 6936696433977169445004) (lf 1695823) (lf 3309875) (lf 6936696433977169445004)) (node (lf 100616656707719) (lf 53332555816989) (lf 113259361976336) (lf 100616656707719)) (node (lf 1466419) (lf 13282196222757233557544) (lf 11677491246) (lf 1466419)))) (node (node (node (lf 2617368583) (lf 12282380438) (lf 1071986469458690218) (lf 12214640694)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 8121032761) (lf 16107044950)) (node (lf 53328528777233) (lf 981901281160872082) (lf 3162451) (lf 53328528777233)) (node (lf 58827831894059) (lf 139103053652125) (lf 123155503644696) (lf 58827831894059))) (node (node (lf 10403029131) (lf 102816351084699) (lf 16175194347) (lf 133053390143546)) (node (lf 720660063086346376) (lf 15638012103) (lf 139104597409980) (lf 15705350250)) (node (lf 88521223381137) (lf 66526963769431) (lf 3359083) (lf 88521223381137)) (node (lf 97318524477583) (lf 123709958095064) (lf 10469687324) (lf 97318524477583))) (node (node (lf 11745239183) (lf 139101174472891) (lf 132507124957360) (lf 13826023502)) (node (lf 120409073868947) (lf 8043708269824413548682) (lf 3195173) (lf 120409073868947)) (node (lf 434217) (lf 1558296054712582170) (lf 3416479) (lf 434217)) (node (lf 106114751783057) (lf 16040927459) (lf 13825761358) (lf 106114751783057))) (node (node (lf 792721505079378060) (lf 12953551024) (lf 139104664576213) (lf 16913031292)) (node (lf 10805797015) (lf 999912930287337614) (lf 3391803) (lf 10805797015)) (node (lf 11745419399) (lf 68725987057749) (lf 15369109520) (lf 11745419399)) (node (lf 92487031301390908245950482) (lf 16712016073) (lf 119858445107246) (lf 92487031301390908245950482))))) (node (node (node (node (lf 9518817198302440800262) (lf 837769598262853778) (lf 1925227) (lf 133052584837166)) (node (lf 5570453523) (lf 581699) (lf 1135043461982748884) (lf 15369617486)) (node (lf 87971266216078) (lf 7584096335) (lf 3375425) (lf 87971266216078)) (node (lf 7046766631) (lf 139103322218715) (lf 138548129792016) (lf 7046766631))) (node (node (lf 11208417415) (lf 66524816023605) (lf 68727060930667) (lf 136351656640566)) (node (lf 100615582834835) (lf 1876169) (lf 16712106200) (lf 128657491050586)) (node (lf 53330676293649) (lf 14832804051) (lf 3318163) (lf 53330676293649)) (node (lf 837765199679471754) (lf 9298154428528259072156) (lf 133051108442136) (lf 837765199679471754))) (node (node (lf 13624369291) (lf 1548349) (lf 16040943823) (lf 113262583201856)) (node (lf 50031738724379) (lf 1663051) (lf 3162371) (lf 131957099724906)) (node (lf 106113677861009) (lf 123709622493337) (lf 3342701) (lf 106113677861009)) (node (lf 1450033) (lf 13060808269526108487714) (lf 131951865233436) (lf 1450033))) (node (node (lf 11745222791) (lf 1135012671898730652) (lf 134706483716275) (lf 15033172035)) (node (lf 121506840682651) (lf 7315628109) (lf 3309863) (lf 121506840682651)) (node (lf 1368103) (lf 999920078253867210) (lf 10939924496) (lf 1368103)) (node (lf 132503030800529) (lf 130857454813350) (lf 16107462768) (lf 132503030800529)))) (node (node (node (lf 1597575) (lf 7852171315) (lf 1630361895557480490) (lf 105565330604086)) (node (lf 10403111059) (lf 1630403) (lf 942167) (lf 136353267253326)) (node (lf 122056529330318) (lf 7584096329) (lf 3522881) (lf 122056529330318)) (node (lf 15637749927) (lf 139103053766813) (lf 102264782405656) (lf 15637749927))) (node (node (lf 92919001391241) (lf 1531963) (lf 139104396091627) (lf 13087752250)) (node (lf 12282159251) (lf 1026937276964864194) (lf 1711436585663037532) (lf 138553095848026)) (node (lf 15100813469) (lf 14564368533) (lf 3514795) (lf 15100813469)) (node (lf 1433647) (lf 14967070927) (lf 95667980976156) (lf 1433647))) (node (node (lf 112710479126669) (lf 68723839311931) (lf 16040714415) (lf 15369502784)) (node (lf 14698127515) (lf 129207314784459) (lf 3350935) (lf 133057014022256)) (node (lf 319523) (lf 136904298930329) (lf 3309941) (lf 319523)) (node (lf 62126769446959) (lf 860261) (lf 11678277678) (lf 62126769446959))) (node (node (lf 7600842263877932630150) (lf 35738221944865) (lf 133605831098546) (lf 15705071722)) (node (lf 121506572230797) (lf 14832738445) (lf 3506479) (lf 121506572230797)) (node (lf 100617059377319) (lf 999919527894007962) (lf 105562780467216) (lf 100617059377319)) (node (lf 1080961229026295952) (lf 1908841) (lf 100067235512366) (lf 1080961229026295952)))) (node (node (node (lf 1335443) (lf 3691405351) (lf 131407411962027) (lf 12214517814)) (node (lf 14161240211) (lf 598083) (lf 2039929) (lf 827478)) (node (lf 35736342732825) (lf 102158438002440724053245970) (lf 3162443) (lf 35736342732825)) (node (lf 1044931881915957384) (lf 123709890863261) (lf 113259898847256) (lf 1044931881915957384))) (node (node (lf 900812294652502150) (lf 1414162721943142426) (lf 1080994218402152652) (lf 15369453626)) (node (lf 119307280507029) (lf 729161) (lf 139104664527037) (lf 133055940280416)) (node (lf 12953329809) (lf 5973401683) (lf 3342691) (lf 12953329809)) (node (lf 1360112928808026126) (lf 6510321697) (lf 10469531676) (lf 1360112928808026126))) (node (node (lf 96216999387275) (lf 35738221912093) (lf 132507124990184) (lf 136352327729216)) (node (lf 12550627467) (lf 120410416439435) (lf 3383707) (lf 138554706460786)) (node (lf 1400995) (lf 1794139) (lf 3219847) (lf 1400995)) (node (lf 106114751783081) (lf 1908965) (lf 12886237248) (lf 106114751783081))) (node (node (lf 97317584773263) (lf 1441187618913386528) (lf 112434528969722038816768052) (lf 16643981379)) (node (lf 8117288054694580748428) (lf 5302214671) (lf 3326259) (lf 8117288054694580748428)) (node (lf 12282306727) (lf 68725718605909) (lf 9664380944) (lf 12282306727)) (node (lf 32439284441139) (lf 16712081641) (lf 13087653934) (lf 32439284441139)))) (node (node (node (lf 9597689991) (lf 12282282134) (lf 1071986469458493610) (lf 15369420854)) (node (lf 117108525703317) (lf 1646787) (lf 8120901689) (lf 16241279062)) (node (lf 53330676293661) (lf 1089987672217763986) (lf 3359067) (lf 53330676293661)) (node (lf 102816082649227) (lf 9298167940976811344076) (lf 10201374744) (lf 102816082649227))) (node (node (lf 10403045515) (lf 103366643826858) (lf 1974511) (lf 136351925076026)) (node (lf 972865490711134356) (lf 13490512009) (lf 139104597278908) (lf 16107044965)) (node (lf 106113677893785) (lf 53332287348761) (lf 3391851) (lf 106113677893785)) (node (lf 1071953480082866342) (lf 1013431976714764448) (lf 119857237147676) (lf 1071953480082866342))) (node (node (lf 13892722831) (lf 139100906021021) (lf 132506990739632) (lf 704579)) (node (lf 120409073868939) (lf 8634004080183119200394) (lf 3309861) (lf 120409073868939)) (node (lf 10773348927599370633250) (lf 1558295504352788506) (lf 3506557) (lf 10773348927599370633250)) (node (lf 132504104607919) (lf 15638225095) (lf 704547) (lf 132504104607919))) (node (node (lf 792721505079378056) (lf 12953551008) (lf 139104933028053) (lf 13825130574)) (node (lf 14966595739) (lf 1071970524325265550) (lf 3473723) (lf 14966595739)) (node (lf 12282290311) (lf 68725987057741) (lf 128652524994576) (lf 12282290311)) (node (lf 102816619585683) (lf 16712016041) (lf 123156980039726) (lf 102816619585683))))) (node (node (node (node (lf 1138823) (lf 1089971177395601554) (lf 1630362445917470794) (lf 136351119769646)) (node (lf 10134659219) (lf 614467) (lf 991347) (lf 128656685744206)) (node (lf 999887088542466190) (lf 6510206993) (lf 3408193) (lf 999887088542466190)) (node (lf 3825606697) (lf 123709890977949) (lf 85772107743256) (lf 3825606697))) (node (node (lf 13355901063) (lf 66524816023593) (lf 62129722712109) (lf 138550679928886)) (node (lf 10268893319) (lf 1745101) (lf 136905574121688) (lf 131956025983066)) (node (lf 10805813401) (lf 16443416787) (lf 3375457) (lf 10805813401)) (node (lf 1053937981793255562) (lf 15101321435) (lf 136349643374616) (lf 1053937981793255562))) (node (node (lf 13624500363) (lf 35738222026805) (lf 16040943791) (lf 12885606464)) (node (lf 10537361555) (lf 58829979639883) (lf 3187075) (lf 133056611369066)) (node (lf 123705863905425) (lf 136903762026649) (lf 3375473) (lf 123705863905425)) (node (lf 35737416622125) (lf 16309379299) (lf 133051376877596) (lf 35737416622125))) (node (node (lf 13892706439) (lf 138551150198940) (lf 134156727894226) (lf 15033983072)) (node (lf 86322065875085) (lf 14832738507) (lf 3359023) (lf 86322065875085)) (node (lf 30239724216359) (lf 8191345281055680184474) (lf 95667175669776) (lf 30239724216359)) (node (lf 132504104607889) (lf 127558517047462) (lf 16241680498) (lf 132504104607889)))) (node (node (node (lf 1204363) (lf 1499191) (lf 131407546245291) (lf 12214362166)) (node (lf 12013723795) (lf 1663171) (lf 942135) (lf 138552290541646)) (node (lf 122056126677134) (lf 7584096273) (lf 3178821) (lf 122056126677134)) (node (lf 11879653513) (lf 139103322218709) (lf 105563317338136) (lf 11879653513))) (node (node (lf 110511187435657) (lf 1414163272303001642) (lf 132507057873101) (lf 113262180548666)) (node (lf 12282159239) (lf 13893181639) (lf 1711436585663037500) (lf 15369764960)) (node (lf 10805780625) (lf 16443482325) (lf 3539297) (lf 10805780625)) (node (lf 1360113478899417126) (lf 1827035) (lf 100066027552796) (lf 1360113478899417126))) (node (node (lf 1171471) (lf 68723570860085) (lf 1974385) (lf 128655746220096)) (node (lf 102814874558603) (lf 120410282221707) (lf 3482023) (lf 136355548954736)) (node (lf 417827) (lf 136903761928345) (lf 3342709) (lf 417827)) (node (lf 62125695688721) (lf 893029) (lf 12214255651) (lf 62125695688721))) (node (node (lf 1187857) (lf 35737953509409) (lf 2007157) (lf 16107044931)) (node (lf 121508719763613) (lf 15906480269) (lf 3522863) (lf 121508719763613)) (node (lf 96218610196615) (lf 1810525) (lf 9664225296) (lf 96218610196615)) (node (lf 1080969475564880016) (lf 66528037642313) (lf 102266258800686) (lf 1080969475564880016)))) (node (node (node (lf 1597587) (lf 100617327796375) (lf 129207851638955) (lf 119858981978166)) (node (lf 14161436819) (lf 630851) (lf 8121131097) (lf 1876054)) (node (lf 53328528777241) (lf 133605361361107) (lf 3408207) (lf 53328528777241)) (node (lf 1400875) (lf 139103322218653) (lf 10201251864) (lf 1400875))) (node (node (lf 1812062219) (lf 103916399648939) (lf 1135037413930598604) (lf 128655343566906)) (node (lf 88520954929289) (lf 860233) (lf 139104664395965) (lf 136354475212896)) (node (lf 15100813457) (lf 5973401671) (lf 3178857) (lf 15100813457)) (node (lf 97318524510375) (lf 1585320401323098144) (lf 13087506460) (lf 97318524510375))) (node (node (lf 9731956871) (lf 68723839311901) (lf 1085498367919587504) (lf 138551351017536)) (node (lf 14698111115) (lf 129206509461643) (lf 3490077) (lf 138555109113976)) (node (lf 1466531) (lf 1558296054712647754) (lf 3375485) (lf 1466531)) (node (lf 97318524493969) (lf 1941733) (lf 1335363) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 1441187618644951072) (lf 139104933028083) (lf 16644595832)) (node (lf 8117414157133615939732) (lf 1504245711217672206) (lf 3211577) (lf 8117414157133615939732)) (node (lf 100617059360903) (lf 68725718605901) (lf 119856431841296) (lf 100617059360903)) (node (lf 32439284424723) (lf 16175145161) (lf 113261375242286) (lf 32439284424723)))) (node (node (node (lf 10134610055) (lf 100617260679318) (lf 1062978719843958954) (lf 128655075131446)) (node (lf 116558434312338) (lf 1745091) (lf 136905641238745) (lf 16643981398)) (node (lf 35736342700049) (lf 7852433491) (lf 3391835) (lf 35736342700049)) (node (lf 129205167055019) (lf 8265136760400524181660) (lf 15369175064) (lf 129205167055019))) (node (node (lf 11476787339) (lf 103366643826842) (lf 16175194319) (lf 138550948364346)) (node (lf 972865490711134344) (lf 15638143177) (lf 139104060407996) (lf 16108003440)) (node (lf 106113677893777) (lf 66526426882073) (lf 3457387) (lf 106113677893777)) (node (lf 1071953480082866318) (lf 123709958095008) (lf 123155772080156) (lf 1071953480082866318))) (node (node (lf 11745222795) (lf 139101174472861) (lf 1990771) (lf 1597526)) (node (lf 8043618171440365453450) (lf 6241755211) (lf 3326245) (lf 8043618171440365453450)) (node (lf 1384611) (lf 121510733439179) (lf 3383707) (lf 1384611)) (node (lf 132503030849681) (lf 15638225063) (lf 1335382) (lf 132503030849681))) (node (node (lf 792721505079361672) (lf 106115489988768) (lf 1135043461982863588) (lf 119860592590926)) (node (lf 14966595735) (lf 1071978770998050958) (lf 3506491) (lf 14966595735)) (node (lf 6715398561535624495238) (lf 68725987057693) (lf 131951059927056) (lf 6715398561535624495238)) (node (lf 133603213631667) (lf 136905372803273) (lf 15369355310) (lf 133603213631667))))) (node (node (node (node (lf 1204359) (lf 1089973376418857106) (lf 1630362445917470762) (lf 138550143057966)) (node (lf 10403094675) (lf 680003) (lf 991319) (lf 131955220676686)) (node (lf 122056529363094) (lf 7583948817) (lf 3473729) (lf 122056529363094)) (node (lf 11879653543) (lf 139103053766869) (lf 10939990040) (lf 11879653543))) (node (node (lf 13356032135) (lf 66524816023577) (lf 68726792478765) (lf 105565599039546)) (node (lf 12282175639) (lf 1876173) (lf 16712007896) (lf 133055537627226)) (node (lf 10805813393) (lf 14832836821) (lf 3408225) (lf 10805813393)) (node (lf 1053944578863022218) (lf 15101321423) (lf 138548666662936) (lf 1053944578863022218))) (node (node (lf 86321394720907) (lf 35738222026797) (lf 1958095) (lf 119859653066816)) (node (lf 10537361547) (lf 99739700883462732043010058) (lf 3293443) (lf 136355146301546)) (node (lf 123708011454617) (lf 136904298930377) (lf 3457393) (lf 123708011454617)) (node (lf 62125695688745) (lf 8929278099347788546210) (lf 136349911810076) (lf 62125695688745))) (node (node (lf 113811198697607) (lf 138551351550108) (lf 134156727894194) (lf 1876163)) (node (lf 103914386186389) (lf 15906480331) (lf 3408175) (lf 103914386186389)) (node (lf 30239724199943) (lf 999920078253867162) (lf 100065222246416) (lf 30239724199943)) (node (lf 864788446912512144) (lf 130857454583974) (lf 16644333688) (lf 864788446912512144)))) (node (node (node (lf 1335435) (lf 3825655859) (lf 130307900334251) (lf 13087719478)) (node (lf 14161207443) (lf 1728707) (lf 712759) (lf 14630469718)) (node (lf 1318945) (lf 1728595) (lf 3195205) (lf 1318945)) (node (lf 15637815465) (lf 123709890928797) (lf 10201096216) (lf 15637815465))) (node (node (lf 110512261177481) (lf 1414163272303001626) (lf 139104127639757) (lf 12482953274)) (node (lf 819738705199775878) (lf 13893165191) (lf 1711436585662906428) (lf 128657893703776)) (node (lf 12953329817) (lf 14832803989) (lf 3162467) (lf 12953329817)) (node (lf 1360113478899417102) (lf 1827023) (lf 102265050841116) (lf 1360113478899417102))) (node (node (lf 43433863553039) (lf 68723570860061) (lf 1657386792527921200) (lf 131954281152576)) (node (lf 12550627475) (lf 129206375243915) (lf 3514795) (lf 138554572243056)) (node (lf 811043) (lf 1008925627771322520) (lf 3342711) (lf 811043)) (node (lf 62126769446957) (lf 958565) (lf 12215148598) (lf 62126769446957))) (node (node (lf 2214731791) (lf 1441187618913452080) (lf 68727597867093) (lf 16107724912)) (node (lf 121508719730837) (lf 1062970472097464460) (lf 3162419) (lf 121508719730837)) (node (lf 11745435815) (lf 68725987057755) (lf 13087408144) (lf 11745435815)) (node (lf 1080969475564830864) (lf 66528037642281) (lf 105564793733166) (lf 1080969475564830864)))) (node (node (node (lf 873787397950750854) (lf 12282380454) (lf 1071986469458690250) (lf 123157516910646)) (node (lf 29139004497941) (lf 696387) (lf 8121131065) (lf 15704342614)) (node (lf 35736342732817) (lf 133605361344659) (lf 3490127) (lf 35736342732817)) (node (lf 58827831877675) (lf 139103053717661) (lf 119856968712216) (lf 58827831877675))) (node (node (lf 9597722763) (lf 103916399583387) (lf 1135039063399366860) (lf 131953878499386)) (node (lf 119307817394327) (lf 14564270279) (lf 139104597410012) (lf 138553498501216)) (node (lf 15101075617) (lf 1777753) (lf 3211625) (lf 15101075617)) (node (lf 97318524510351) (lf 123709890961569) (lf 113260167282716) (lf 97318524510351))) (node (node (lf 96216999387271) (lf 106115557187741) (lf 132507124990128) (lf 13825065027)) (node (lf 14698373275) (lf 129207314768011) (lf 3178789) (lf 14698373275)) (node (lf 1859747) (lf 1558296054712647706) (lf 3391869) (lf 1859747)) (node (lf 132503030849705) (lf 2007269) (lf 1597603) (lf 132503030849705))) (node (node (lf 720655664502898824) (lf 106115557105825) (lf 136905641320661) (lf 16912449603)) (node (lf 8117414157133615939724) (lf 122609439662223) (lf 3359035) (lf 8117414157133615939724)) (node (lf 12282355879) (lf 68725718605853) (lf 123154966773776) (lf 12282355879)) (node (lf 63225878470707) (lf 16175145129) (lf 11677646894) (lf 63225878470707)))) (node (node (node (lf 11208351879) (lf 35737953558553) (lf 1071985919098699946) (lf 131953610063926)) (node (lf 116558702747794) (lf 1679561) (lf 136905574121688) (lf 16912449622)) (node (lf 53328528744465) (lf 7852433429) (lf 3473755) (lf 53328528744465)) (node (lf 129204361715851) (lf 9298167940976811344028) (lf 128653061865496) (lf 129204361715851))) (node (node (lf 13624270987) (lf 103366643761306) (lf 16175194287) (lf 12885450816)) (node (lf 972865490711117960) (lf 14564270217) (lf 1958111) (lf 16242221170)) (node (lf 123705863938193) (lf 66526963769369) (lf 3506539) (lf 123705863938193)) (node (lf 1071953480082833550) (lf 123709958062240) (lf 15369207836) (lf 1071953480082833550))) (node (node (lf 13892706443) (lf 105565801365660) (lf 7852679251) (lf 14630469699)) (node (lf 1286173) (lf 7315497035) (lf 3162407) (lf 1286173)) (node (lf 1876137) (lf 122610245066955) (lf 83572547584016) (lf 1876137)) (node (lf 106114751733905) (lf 16040878247) (lf 15033720928) (lf 106114751733905))) (node (node (lf 3422773267) (lf 12953452704) (lf 1117027414004498644) (lf 123159127523406)) (node (lf 14966546575) (lf 1071978770998018190) (lf 3522875) (lf 14966546575)) (node (lf 1384489) (lf 123709890978005) (lf 133050571571216) (lf 1384489)) (node (lf 133602945163411) (lf 136905372803241) (lf 128654538260526) (lf 133602945163411))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7460e681d10bdd 0x7442b281cb0ad5 0x1b5e01e82fc83a3 0x168236cc55d0a05) (w 0x1b6e36686b1067e 0xf82285c4d10a15 0x157427246dd878a 0x13de2ae84f68dbf)) (q (w 0x148c26d46e18a4a 0x136e14c815b0a22 0x105a272c6d909c9 0x1512371c28d0522) (w 0xb2417e46e58aba 0x6740e046e78556 0x1bae12485c28dd3 0x1bb630284870bed))) (q (q (w 0x1bbe243848f0c45 0x1bbc34e84890c25 0x3e00781608de3 0x5a379c199035d) (w 0x42a37ac1550402 0x154427746f7826a 0x13be0ad81f909ae 0x12b237cc24b04dd)) (q (w 0x113a238c471049a 0x140a0e3c1c707de 0x4dc08546fb89ee 0x10ac22946fd8752) (w 0x1c061d283bc8dff 0xefa381c17707c5 0xd2c1df47058692 0x41c05386128e0f)))) (q (q (q (w 0x424034867a8e13 0x1c3603481088e17 0x1c3e32e85dd002d 0x14ac294471180ba) (w 0x9fa389c5090a53 0x14ac28b471583c2 0x155c2ac85048a2f 0x146a38cc2730e2f)) (q (w 0x133c27e471b8aba 0x1c762ac84f8899f 0x1552267c4cf0a41 0x19e400b471f8e36) (w 0x174c00b45e98bd2 0x199400b45d38c82 0x174400b45df8bbe 0x31406385d18c56))) (q (q (w 0x1c8e132827a8e43 0x1c961c8838d0555 0x6c4274c4cd09d1 0xa3c1b147278a0e) (w 0xf5c25b4729851a 0x121c36a472b87aa 0x123c305472d8d3e 0x5a398c6450e5f)) (q (w 0x2e2399c60f0b9e 0x13442764735814e 0x184c110869c89db 0x123c31242218c8a) (w 0xe261c482aa8e6f 0x5822abc5590aad 0x154c26c47398316 0x1ad227ac15b09ea))))) (q (q (q (q (w 0x42239dc691090e 0x1cfe069873d80be 0x183c2e78611002e 0x1a542ee81608b9f) (w 0xf541eb84b88bbb 0x1d0e1d484c08e83 0x1d1631784870c75 0x13723a3c34b0de1)) (q (w 0x41a265c15b0996 0x1d2606784dd8142 0x5823a5c4750945 0xf5c39c474d83a6) (w 0x1ce60a884a3094e 0xf443a7c3d708cd 0x1d4e09787348ea3 0x1d5611e80410475))) (q (q (w 0x174a3abc71304e5 0x4323acc64300be 0x19423adc069075e 0x1aca3aec6450916) (w 0x11d4233475f8916 0x1d8e1e284188ec3 0x1302393c72704e5 0x156428e4765874e)) (q (w 0xff439283b88a3b 0xfcc34c4767894e 0x5440aa82168ed3 0xcbc077809e8ed7) (w 0x2fc05e83bb010a 0x1d363b5874c81df 0x1dae36084870d29 0xcac04380e7013d)))) (q (q (q (w 0x29c39a80ef020e 0x3be0a3827b0752 0xf9a39ac2d306c5 0x7023b6c1770892) (w 0x9242e4476f82ee 0x92431c47718496 0xa441f447738b8a 0x13d411447758516)) (q (w 0x172c2f980168453 0x19642ec801689eb 0xf441eb84648bb3 0x1de60c584588eef) (w 0x1dee0b581d3037d 0x1df61e983d70941 0x1dfe05181fb0431 0x151a3c0c2bd08b1))) (q (q (w 0xddc3504783899a 0x14e23c2c5bd0d6e 0xabc17f455d8aba 0x93c0cc82308f0f) (w 0x113c37285388f13 0x1b6429c46e5880e 0x1e3638b82708f17 0x10d23c7c55d0aa9)) (q (w 0x6640d9479187aa 0x1e4e21084528367 0x27a038c0710171 0x1394139432b8656) (w 0x130c0014795835e 0x14e420344c3898a 0x11b425644c589a6 0x13e42ac84e689a7)))))) (q (q (q (q (q (w 0x14e637d823089f3 0x181631d81990c09 0x1552268c4d109fd 0x19408544ff89ee) (w 0x104021841e8df7 0xf401f841e8f2f 0x1e6e18686868f33 0x13362a384cd0a0d)) (q (w 0xe222a3c30d0ae5 0x152429e4387870e 0x14f60c381bc8713 0x14ea2a4c1990811) (w 0xc9418d453b8ab2 0x1e761fa84528ab3 0x12f23cfc1c308b1 0x154428c47a1865a))) (q (q (w 0x154428945198a1a 0xb1e14c82c70a1a 0x12ea286c137020d 0xae40c9451388f6) (w 0x116432742bb8576 0x18040e4857c8f47 0x1e9e0d581cb0f4b 0x12c23d2c1d10f49)) (q (w 0xc1c32747a98846 0x1eb622582fc8f57 0x16c23d7c3810555 0xc9c15547b1849e) (w 0x1eb603487ac8f67 0x1d6632180650eb1 0x13023dac3070ad5 0x4ac1de47b7887a)))) (q (q (q (w 0x1eee1a382aa8f73 0x1eba3dec1f10439 0x63c25347af86fe 0x67e0cf81c08f7f) (w 0xc0622580690601 0x161e2c88587002d 0x5a3e0c4b50905 0x144084415d82ba)) (q (w 0x1f161f584a08f87 0x1f1e084808b0df9 0x1a5a3e4c1fd0481 0xca425b47cb8882) (w 0x1a3c06185b88f9b 0x14409a81088f9f 0x57c01782aa8fa3 0x1f4e15b82b0805f))) (q (q (w 0xe823abc7570769 0x8721cfc39f054a 0x7f410c43a183fa 0x1f5e19684648fab) (w 0x1f661d481310e91 0x1d8a3edc3830975 0xb941b347638882 0x7f423547dd86d6)) (q (w 0x1f860a483bc8fbf 0xd9c1b1804305b5 0xd9e17484348087 0x101221ac0d70479) (w 0xfcc22c47e38846 0x9ea3f3c4bf0fcb 0xd0c15547e98276 0xd043dd43438692))))) (q (q (q (q (w 0xd9e1b384528683 0xca3ddc16f02c1 0x1fae03e80790036 0x7023f6c36f06b1) (w 0x4b4085453d8a7a 0x1fc60fe84668fdf 0x17ea3f9c0cb0211 0x4b408147f58606)) (q (w 0x1f223fcc0510fef 0xfdc1f147fb8342 0x77c13f47fd82e6 0x200612e827a8fff) (w 0x86a17dc4bf05f5 0x95c3f4417182e2 0x201601383e29007 0x1302403c463042d))) (q (q (w 0x1c5c25848098886 0x20360a283be9017 0xef2407c24f045d 0x78413c4811821e) (w 0x205618385649027 0x130240bc08f0431 0xfec25348198882 0xfec0b983e29037)) (q (w 0x123c2f58161103b 0xf142fe85cb0bee 0x9c15845cb8882 0x1bb240fc3e107c6) (w 0x11d425b45cb8b96 0x654161841a9043 0xb2c1c083629047 0xef409f8564904b)))) (q (q (q (w 0x144414c4827860e 0x20a624184648a23 0xa62415c4390981 0x14ac29045198a32) (w 0x146e36c851a8a43 0xefa1c6c38d096d 0x8f236cc3bd064e 0xee2416c0c904ae)) (q (w 0xfcc229482f874a 0x41c01d810a9063 0x22404f4833897e 0x81e0aa8206813f) (w 0xc620bec15102f9 0xf5c23f4319851e 0x12061eb848088ff 0xac21e3c157078d))) (q (q (w 0x55410242b18516 0x68e0a981a2840b 0x6920d3c153034d 0xa3416c41a582a6) (w 0xc6e147831a85b3 0x80a23ec3d708f9 0xf5c241420382aa 0x10ce1ea84328907)) (q (w 0x100216dc28d05b5 0xf5421b440187a6 0x1eb61d787ac886f 0x15623d2c2690f49) (w 0xebc1804559851e 0x1f4e14587d28603 0xfc23e0c32d0f81 0xf3c23943f18796))))))) (q (q (q (q (q (q (w 0x7e60a681f888e7 0xc4a1e6c3cd0851 0x52c0b44313850e 0x53e0a783c28297) (w 0x1f420b4c3ab0e69 0x1740cf43c38752 0x5c60548170833f 0x13ba214c3a7077d)) (q (w 0x54c3dd414d829a 0x1cd61d483bc89df 0xa3b3c77d0ecd 0x132400144c7898e) (w 0x132626b815a8007 0xa620adc4d902b5 0x153c24842998a1e 0x135629584d48923))) (q (q (w 0x137a26bc5510a5d 0x154c0ad44d98aa2 0xa662a9829882b7 0x1442263c523098d) (w 0x140427944df8a46 0xe280800289e7 0x5a0a8c151002d 0x54c00b415782ae)) (q (w 0x5560aa801682a7 0x5a280c5d5002d 0x178c00b450f8bca 0x148e2d480168a23) (w 0x5a295c5e7002d 0x158c00b452f8bc2 0x260048160802f 0x582009c01302c1)))) (q (q (q (w 0xa240a741618bae 0xf441e3414f8792 0xf261eb87c0878f 0x14020abc29102ad) (w 0x199c0b045018502 0x67e222819e82c3 0x1442287c6710a1d 0x16d429145118cde)) (q (w 0x14ae33a852a8a47 0x5a297c66b0a5d 0x25418c40178ade 0x1546061880e8a9f) (w 0x154e007800902a9 0x6922b1c36d0779 0x69412045a98082 0x175e00680930bab))) (q (q (w 0x1f5a2f0c1630435 0xc9423545e38646 0xf64260432588ce 0x13022f2c6ed093e) (w 0x199e30085e78876 0x17d43ddc4470981 0xcb42f285e28f83 0xd0437645e3864e)) (q (w 0x178c2fe85f30772 0x178e2f985fd0556 0xe322f2c79108a5 0x1e3c3f1438d8866) (w 0x1e3e064823c8be7 0x30c258871f06b1 0x3ca38fc24f06ee 0xde0638109006e))))) (q (q (q (q (w 0x3ce05680ab02ad 0xfb61f783ed09b5 0x20521f7c3a90bc5 0x199c1df84db826a) (w 0x199e40582728bc7 0x178e1d485e30f81 0x1f8a3e8c3f3094d 0x90c13d47d78782)) (q (w 0x16ac1c98826901f 0xe4c09f83bc8b57 0x7f424785ea902b 0x20d601e81a4904f) (w 0x1f5a41bc1090482 0xc6428f846b0712 0x20dc06080cf06b2 0x17b41bb8353104e))) (q (q (w 0x17dc2ff84230e3e 0xfbc1de82a5076e 0x136c2e586010bc6 0x172c2ff82c50c02) (w 0x1f0430083ef0b56 0x4c18c8464876f 0x179c1d483b689b7 0x4c00484f4876f)) (q (w 0xc3c23444f5801e 0xede1d483b6861f 0x12841ec83fb09b5 0x17d226dc4750982) (w 0x15942608447060e 0x136c37645ab826a 0x181c1a982a50bfa 0x3721dbc3ef076e)))) (q (q (q (w 0xea41db44db800e 0x7fc0558218876f 0xd9e1f983668b97 0x116421081c30ccd) (w 0x18022f1c3f308a6 0xe941c083bd0b56 0x86a2d5c3a50bce 0x16ac2fc45ed82f6)) (q (w 0x12ba1dbc3ef076e 0x122c2fb43ef8aae 0x26c07a45ab8c06 0x95438c84ae8137) (w 0x17fe02a810a8bf3 0x13d2303c1eb04fd 0x46c3ab44f58bfa 0xc4e28c83128bfb))) (q (q (w 0x14661cb83990555 0x6543b14667897a 0x1f3619387cc8e33 0x12aa3ebc12104e1) (w 0x79413e44ab8846 0x1b7622086dc84fb 0x105a413c3c51051 0x86a41bc441078a)) (q (w 0x79413f483982e6 0x1bfe21c86fe9077 0xb7617182dd0809 0xb8e13887130769) (w 0xae61f482b907c5 0x17f2389c259047d 0xaf437f45fd8492 0x684066823e907b)))))) (q (q (q (q (q (w 0xda4049831a819b 0x20fe04882188637 0x105a2ebc0950bad 0xfd42f24841886e) (w 0x1bfa421c29f0876 0x7f410b484587ea 0x105c1748436908f 0x110421588309093)) (q (w 0x21361d685e69097 0xf8c1f0802702f9 0x17b605685ec909f 0x128a1b3c43b06cd) (w 0x10b42294851866e 0x21561fc83e090a7 0x215e1f082b7103d 0x21661a683450555))) (q (q (w 0x9c218dc31b06c5 0x92c139485b8496 0x217e1ff84a690bb 0x86a430c43b08b1) (w 0x943e9486387ba 0x219e060810290cb 0x11aa3c6c78d095d 0xaf436e4317862e)) (q (w 0x92c2f14869856e 0xba4173836290d7 0x15940f184f490db 0x10ec1f9830508b2) (w 0x1bb42fd87f50c02 0x18060fe823c8acb 0x1fd6232854f08cd 0x16ac2b283f9076d)))) (q (q (q (w 0xedc1a384a70dda 0xede37685ab0aca 0x159602d81270211 0xaaa2d5c3b70f81) (w 0x8240a646ed885a 0x137c2a58472829b 0x137e17287b28413 0xbf22a5c52106b1)) (q (w 0xb9c22947b385aa 0x20f43e682aa8f83 0x1f042f2483d8856 0x21be10082408f83) (w 0x16aa438c10f04f5 0xede1db85f5075e 0x215216ac2d50345 0x1eea2d5c447055a))) (q (q (w 0x61c0be45f58756 0x21561fd84a082fb 0x41a439c2a50865 0x133c11848758156) (w 0x21de0f88216899f 0xefc1de83470e49 0x21ee194848090f3 0x29c085487d8942)) (q (w 0x2206061835690ff 0x220e011808f02a1 0x159a442c3050c21 0xc0c3084887861a) (w 0x222e06287329113 0x159a446c3070c3d 0x2246308888f860e 0x224e30f83030c2d))))) (q (q (q (q (w 0x1d5a44ac3030c3d 0x159a44bc25506fa 0x22142b34899860a 0x227602a88989137) (w 0x187a44fc3c5083d 0x31c44548a19112 0x221e443861e9117 0x228e19f822705c5)) (q (w 0x2296125853910b9 0x229e1c9838f0555 0x1cca2fec3710bf9 0x22a630d8013001e) (w 0x5f600f81b902f9 0x1192454c0091151 0x6fa455c3290642 0xf14455405780ae))) (q (q (w 0x22be1d582fc915b 0x185a190c3210631 0x69c0e048b1877a 0x214e42983409167) (w 0x32445ac12b0211 0xdb41da48b78752 0x34c06787329173 0x106417382d89177)) (q (w 0x186c45448bd883e 0x22fe100823c9153 0x1f40c882c10fd5 0x230615e82aa8fd7) (w 0x1e22461c13304fd 0x223c30f48c58186 0x1e2427f87a8918f 0x58c0d844ff849e)))) (q (q (q (w 0x23400e81549193 0x14e629c82729197 0x22ca466c08d02a9 0x15da467c1c10082) (w 0x5dc10d48d1860e 0x54c0a881c091a7 0xa2c146830091ab 0x1e1e22387868603)) (q (w 0x107a46bc4f90459 0xaf41f348d98346 0x237606a810891b7 0x1b0246fc2e90739) (w 0x13940d648e18efa 0x12d625a848089cb 0x238e00f802107d1 0x239605680ab0e1d))) (q (q (w 0x2ba473c44705f9 0x21da474c005001a 0x21de0d6822d02c6 0x2332475c4ed09a2) (w 0x23b610d8217015a 0x8b2477c3f307c5 0x236a0f9c1f3049a 0x1bb2126c447055a)) (q (w 0x422376c4570f02 0xff422948f1818e 0x114e46084a087fb 0xb9420e82350405) (w 0xb9621784b70972 0x12e41ae82350839 0xa3c229435d896e 0x119c232809505ca)))))))) (q (q (q (q (q (q (q (w 0x1fd2172c8ab08ea 0xb941ea820306ba 0x119c23280951156 0xb9623a84a308ea) (w 0xb9e20c82e7083d 0xd7631683070ad1 0x19fa20ec3030c85 0xc0c327445391a2)) (q (w 0x23ce18186909183 0x1a42449c8930c21 0xdf41da48f5891e 0xf541fd855291ef) (w 0xd7c1d5883710ae 0xa3c40c84410fea 0x22ac2338465012a 0x1854247868e86bf))) (q (q (w 0x1cde39b869e9157 0x128a47ac8f50c2d 0xc0c33d435f86be 0x194247dc69911f3) (w 0x143a47ec57f03b2 0x23fe35f800f0012 0x154a480c1d30011 0x242e8490383a6)) (q (w 0x902482c633001e 0x18c085490781ae 0x34426e4909814a 0x54c0a881ba9217) (w 0x24360b0800f0012 0x243e2ec83030a21 0x1a0c488c3030d79 0x245618285689227)))) (q (q (q (w 0x1bea482c0131209 0x34c11f46fb875e 0x2436009890c922f 0x190a48cc0130ba5) (w 0x192248dc56b060e 0x3c48c491d861a 0x87248cc64b0012 0x174a48fc1750152)) (q (w 0x174a490c05d00c6 0x15aa491c0cf01a6 0xae41584925860a 0x247648e856a924f) (w 0x190a494c3c507d1 0x4b42ff4925924a 0x11a419183189257 0x1e8423f43238976))) (q (q (w 0x24b6048821c8f43 0x11f2497c3050c59 0xc143cd447d8f42 0xdbc1b885c88f37) (w 0x24c621e84588f43 0x5a499c43b0f01 0x24d6031805900ba 0x15f220ec41d0c9d)) (q (w 0x1f7416d49378606 0x11041f342db86d6 0x24e618185928fbb 0x1e842dd837d0d55) (w 0x42401e823e8d57 0x232c11e47a181a6 0x11d425c48cb8212 0x1e863d088ca9277))))) (q (q (q (q (w 0x2e2465c3bf0c2d 0x29401480bd0656 0xcae17484328053 0x24f606780a10205) (w 0xc3a374c4450dd1 0x2344358430f88da 0xc142b9493f8cfe 0x15c24a1c67b1283)) (q (w 0x24fc49bc79b126e 0x6fc0c4807a927f 0xa7c15083a28313 0x1aae35587848543) (w 0x12ea150c2a10779 0x15a195c4b90656 0x8c0df405782da 0x233425f816d803a))) (q (q (w 0x128a3c2c21b042e 0xf40d349458682 0x5241df4947837e 0x252e12c82789293) (w 0x11523cec43b0f39 0x11624a6c3f30876 0x75c22c494f87fe 0x52c0ac81f892a3)) (q (w 0x1fc26384e309e2 0x6bc11682310032 0x140c36f84f7035a 0x8c20acc19904de) (w 0x1b7c27b81af006a 0x9bc0ac8503006b 0x66401a41598332 0x9be0cc8406806b)))) (q (q (q (w 0x1062271c3fb07c5 0xbe2173c2e7086e 0xea41df42f985f6 0xce419e859885f7) (w 0x169419d86b4867b 0xcfc2ca433d867a 0x74c13f44f18d22 0x2ac496887492a7)) (q (w 0xcf4278869c925b 0x164c19d867a867b 0x1dbe224876e89e3 0x2556357833b0b3d) (w 0x255e2d1833b0d65 0x81a4acc03d0375 0x256e10d8217011a 0xefa4acc959037d))) (q (q (w 0x62c0df495d8686 0x129c19e495f831e 0x5bc4864961866e 0xd3c24f496387a2) (w 0xa8c1eb82a907a6 0x259e22484c092cb 0x136414c80010295 0x60c1f885350a6e)) (q (w 0x95c13d40018796 0xa660f088a88307 0x1c021e5c1df1151 0xe4c4ae43f1870a) (w 0x284052873289b3 0x12c12f84bc8a6b 0x4d41de404b85da 0xa7c152834e84bf)))))) (q (q (q (q (q (w 0xf1e14883c68a6f 0x12d2441c28f1105 0x10ec418432d865a 0x20c60a187fe896b) (w 0x14d226fc28d09bd 0xebc2b24535814e 0x1fce1d687f28acb 0x24aa2a9c0130aa5)) (q (w 0xeb4485492b814a 0x10e39480429217 0xc4a394c7771051 0xf3c1044313850e) (w 0x1dde21c88528413 0xbfa414c11b112d 0x10ec2f142ff875e 0x106402282d88bc7))) (q (q (w 0xe944124853882e 0x154e0b08552904b 0x228a003c0070051 0xeb419140298242) (w 0x12e175804a8647 0x119a44bc6331209 0x42a241c3250906 0xea43e348a38046)) (q (w 0xf1440282b08f8f 0x1426d46dd8dba 0x201629483b489b7 0x241634683050b05) (w 0x25a62b083050b6d 0x6f42088045034d 0x6ea208c0690f5a 0xb1438f4947928e)))) (q (q (q (w 0xa9c1ea88528e3f 0xf4c1ea845490a7 0x25b600e821a92d7 0x21d24b7c5570f51) (w 0x7fc10e4971818a 0x5840a8421d8156 0x12bc4824973801e 0x25d608a85b0920b)) (q (w 0x10061f182b90801 0xef2286c3a90a19 0x20fc43a44df89be 0xeb426049778156) (w 0x25ee053810692f3 0x106420b80450345 0x106609488008347 0x1441e1803900ed))) (q (q (w 0x23b40ba81509003 0x2ac05688d492fb 0x1bde02c86f692ff 0x23524c0c177042d) (w 0x240400789838026 0x14aa480c1d302c2 0x1b04004800f0026 0x249e49383e88a57)) (q (w 0xca41fc0ab107d 0xe941b442c18582 0x174600a85d0930b 0x8f24c3c08b0479) (w 0x10e422b45a98b52 0x262e0b988469313 0x1b2c2bf83070d11 0x3c0098156931b))))) (q (q (q (q (w 0x5424c7c3d10012 0xddc35449918026 0x74c13c49938b8e 0x265e0ee81bc932b) (w 0x110420d4999887e 0x266e0fe823a8837 0x8624cec0250435 0x8e0fe88470046)) (q (w 0x12e24cfc5530431 0x21cc23f447d88fa 0x25b2195c32b08fa 0x7f4240447f803e) (w 0x5d60ba81c08903 0x1ba637484450f31 0x86410d81730aa5 0xd5c18784ae8f33))) (q (q (w 0xd5e43e84a6861f 0x1162439c87d1035 0x51c13f487d87ee 0x1d96223876492db) (w 0xbd24d0c3ab0561 0xb0c3d645178a2e 0x3c00985868f5b 0x268e2ce80090b3a)) (q (w 0x4c00780090a5d 0x240a946b98d72 0x263c24149a58026 0x3c00485d8934f) (w 0x12822ecc6830026 0x85c14c49a987e6 0x26b61f9884e9357 0x5840a8848d1355)))) (q (q (q (w 0x4c007800911fe 0x26a41eb84750aa6 0x23fa4d5c2791026 0x263c2a98761091a) (w 0x26be24988e10026 0x5444d782171151 0x3c2a980130012 0x26be0b0849311c2)) (q (w 0xffc25084b308b5 0x26ae4d781e11356 0x213a4d7c4750941 0x66430e484f8876) (w 0x242ef49b18c12 0x157a4d9c00f0026 0x5a4dac119022a 0x1ab44d949b7801e))) (q (q (w 0x1ad424286b28d5b 0x26e600988fe9367 0x19ea4ddc2c30811 0x10ec1f149bd8916) (w 0x270600e8106937f 0x21624e1c1cb04e5 0x271625384b5085a 0x7e423984f30a99)) (q (w 0x123c34d41f98416 0xd2c17d420b891a 0x2142279c13108e7 0x744327454d88da) (w 0x202c37c47a78f4e 0xe4c32e83429017 0x1ca2428c6950b72 0xa76148828f053a))))))) (q (q (q (q (q (q (w 0x692234c1fd08d1 0x265a209c4490826 0x4c4382499780b2 0x133e26783588e0b) (w 0x184a4e3c4870d1d 0x88c0ac49c9891a 0x88e2428489048a 0x135c2a2814f0989)) (q (w 0x89424c84c9089e 0x4dc0844489890a 0x29408144c58752 0x1516063870e89af) (w 0x1e8408349cb8212 0x1ea24e6c0c90f43 0x140c125885d0766 0x7542ee43b38aaa))) (q (q (w 0x12bc1b7868e939f 0x235e46b81ac93a3 0x274e0bd80a90435 0x6b40d780190295) (w 0xde418182c68297 0x1ea4185836f06f6 0xb1e13985050aae 0x113c0cb846f07d9)) (q (w 0x101c16e84ad08e2 0x141c2ae85570f06 0x1be440585030a0a 0xc4a0cbc4230496) (w 0x12bc18e845f0102 0x1a3c1b787ed06aa 0xc2c181867b05a2 0x140c38d82c30d26)))) (q (q (q (w 0x1e82040c5050aae 0xaaa168c0c90256 0x31426e42dd8572 0xc4e1e2820a8617) (w 0x1a7424283c50d35 0xde602c8108863b 0x249a1bdc4210e31 0x7744a043ed91c6)) (q (w 0x117e495870e880f 0x2012237c0c70f85 0x12bc3c6855b0936 0x125c24a82e288e3) (w 0x10b422b42e388e2 0x12560b784e288e3 0x1162222c445078a 0x1a6224bc6990ed2))) (q (q (w 0x75c2ee44dd9352 0x156e105861289c7 0x1a6238cc81512b9 0x138c22c478d8606) (w 0x25bc34c480b8892 0x1f3a471c5e30a0a 0x1c2a45ac0c1116a 0x1c2e06087cf024a)) (q (w 0x13f429087ad0fd9 0xebc347870b045e 0x1eb62f186988e17 0x45c2ca830b0b71) (w 0x1742b9870f023a 0x25be087805900c6 0x1bc44eac3030f59 0x284062810293af))))) (q (q (q (q (w 0x11ac192831893b3 0x6544cc869893b7 0x125a4eec40b0fc6 0x155437c87a90386) (w 0x27742a0855d0a16 0xf1434b82c50de2 0x1644ec89db0782 0x46c2ca85730b72)) (q (w 0x275c08781210246 0xdbc1d7867b0496 0x1a3c4b383a90d22 0x275224bc44912f2) (w 0x265a4ebc36f0496 0xecc1168699032a 0x83c2a0855d09a2 0xf1434b82c513ba))) (q (q (w 0x1644ec89db0782 0x46c13685730b72 0x16544eb810f0246 0x1a4424b8221043e) (w 0xebc1d4868f0cf6 0x184c224896712f2 0x88631786450496 0x2502136c3050d21)) (q (w 0xece33d869100b2 0x88630982210415 0x125e1b787a90f59 0x15ca385c70b0cf5) (w 0x265e34c87ad860e 0xc3e2ab851d061d 0x82209dc13b04fd 0x12bc17082b3063e)))) (q (q (q (w 0xdf41da84b101c2 0xace0e985dc8413 0xc34348413b8276 0xc7e183867a85c3) (w 0x8824eec3a912cd 0xc1433d42b38566 0x1a624efc4c1075e 0x277c21f89e185c2)) (q (w 0x4dc09986910ae6 0x88611082b304fe 0x19ec21f841108ad 0x15cc17083050d32) (w 0xace09b81330d22 0xf82170c3f508b1 0x275c38543f588c6 0x1bc422489790d1e))) (q (q (w 0x1046322824b03e2 0x19ec34b83af1011 0x25e434789d7092e 0x14142ab86f10892) (w 0x10442ca821f0fae 0x1046322824b0c26 0x88420889dd0d21 0x276410144118c5e)) (q (w 0x16e42ca857300b2 0x88408d81210246 0x115e208810f0c8a 0x25bc08480910405) (w 0x43c22b86910752 0x104632282210822 0x15ca22bc13d04fd 0xeca136c67b04da)))))) (q (q (q (q (q (w 0x24428681030eb6 0x8840948203011a 0x76c4f042218822 0x38404b82088767) (w 0x13dc26a85290aaa 0xecc159409789fa 0x104409b81330ae6 0x88420884a90e46)) (q (w 0x82623a86f081c3 0x26ba110c7e50de1 0x112c47c42b387e6 0xffc42c84a68767) (w 0xfec4d744118862 0x1bc426ac5dd092f 0x386070869f0ab6 0x41c08480a10e21))) (q (q (w 0x276448489ca8ab7 0x174062870e8e17 0x494484870b0ab6 0x1c2e23a84ba8ab7) (w 0x82a388c12f04fd 0x19ea3adc5dd092e 0x84c11647d7875e 0x1da44304809835a)) (q (w 0x108426948618d32 0x1512269c76306be 0x15cc2b2892b018a 0x48409185b90b2a) (w 0x21822a2c3af0236 0x27122b2c1c30396 0x197434a86990ed2 0x20241bd84ac9213)))) (q (q (q (w 0x141436f84f70aae 0x1b9a1bdc24b0a06 0x11041d7805b0b56 0x16542b9890911f2) (w 0xdec42e81210246 0x82c189865d0d2a 0xd7c23684770aca 0x17dc34f820b0626)) (q (w 0x13dc404437b8c26 0x84446b45ab8dbe 0x16ac28186f9041e 0x1a5c0cc85650496) (w 0x18bc34886f106f6 0x1a7c07085f70c26 0x1bb41df420f8c8a 0x15cc21c81350db2))) (q (q (w 0x70c0e581c90d32 0xdee1d4865d0d2a 0x9ba2b2c4e50df1 0x13242988427029e) (w 0x7dc0fa84c3098e 0x157401a822d03e6 0x140c0b3816509ee 0x66412586f90aca)) (q (w 0x59e1fd85dc82cb 0x7dc34d83c507c6 0x184c2b2822d02c6 0x140c27b84410496) (w 0xf1426941f38df2 0x7cc0ca820b03eb 0x184c37c85050aae 0x13cc2ca41f38496))))) (q (q (q (q (w 0xdec0f981f7843e 0x116a0f9c69f0c26 0xd2c17482eb0fd6 0x4d41df83bd0682) (w 0x72c0e486990ae6 0xea432e86950386 0xbac0fb816485d7 0x83c37881f30d2e)) (q (w 0x176c349865b0c8a 0x1a7c07085f70c26 0x114442741658c5e 0x7de0ef85dc83e7) (w 0x8409480250205 0xfa41d787cf0562 0xf1440c89790572 0x1772107c0c10882))) (q (q (w 0x1ea434c827f03c2 0x1e6a1bdc68f06de 0xeb44bc85e7088e 0x4cc09485730f9e) (w 0x9fc0be8102884f 0xeb418c808f02fb 0xc4c40c846b064a 0x11460608613041e)) (q (w 0x9fc2aa81c30b55 0x111c47d437b86f6 0x25e4263c5e70987 0x109c34b837b075a) (w 0x2340be437b8c26 0x18bc10784510406 0xdea0bec0c102ca 0x5f434b8199101e)))) (q (q (q (w 0x3842fb862f084e 0x5f634f869102ca 0x277a04bc37d012d 0x25c3c486970882) (w 0x15cc2dc8595049e 0x43c0998129025e 0x12ba04bc45d0cb6 0x11b44e8420f86de)) (q (w 0xc4c40c835f075a 0x11b426e437b8c26 0x6ba213c4af0f52 0x1fcc13f804d0386) (w 0xdbc1be868f0b72 0x15541bd8697084e 0x8c427d84f709d2 0x1c6c3f6437b8bee))) (q (q (w 0xeb42aa82c30d1e 0x206422081f5083e 0x6540cc86970626 0x203c30985f706f6) (w 0x17dc317817d012e 0x1a440b2869f01c2 0x184c10586f10926 0x5f61a083be812f)) (q (w 0x5f20fac7010702 0x70c13f437b8726 0x1a5c0cc8137035a 0x25c1d481651032) (w 0x114607085f70c5e 0x1554213c563084d 0x155c21344c989ee 0x8b4109845109ce))))))))) (q (q (q (q (q (q (q (q (w 0x66409b869f0992 0x184c37888190d2e 0x18bc04b83a902ca 0xef2070c0e10bee) (w 0x93c2dc821386f6 0x197434a86f101c2 0x59409b862f0d3e 0x262204bc0970752)) (q (w 0xf1417240e18856 0x484402853e82cb 0x216434b859504de 0x127c1e083c5066e) (w 0xe641c583f90fea 0x10841b683970a32 0x1a5423a893b0e16 0x80a172c6910cba))) (q (q (w 0x135404b437b812a 0x25e309820b0de2 0x11041e2847905b9 0xe5e0ef87ac85bb) (w 0x92438583950b71 0x4ac10943998486 0x197434a82490b72 0x52443c44278752)) (q (w 0x1f741e383e488a3 0x10fc22588fa8993 0x43c4b7887e89a7 0xdbc01482e30b2a) (w 0x1a4422489790d1e 0x25c34e862f0496 0x137605388d289ab 0x1a3c1b780290b2a)))) (q (q (q (w 0x92c34884d5075a 0x135604b869d0c5e 0x1a62298c2c5099d 0x1a5c0ac81cb0bce) (w 0x8342ed865b1032 0x25c22e862f0496 0x1c3a2b1c4d50bee 0x159608187f900aa)) (q (w 0x236427e82c30a95 0x159406080c7045e 0xc7410c81f103fe 0x13f604b80a70c5e) (w 0x3042b281ff0431 0x1a5c0cc82c5099e 0x48c2dc857309fa 0x29c171810f0236))) (q (q (w 0x1a3c1b780290b2a 0x12fc1d783ad0cf6 0x25c26a85f70ac6 0x18bc34f824b0d22) (w 0x121434d44d58d3a 0x135634e84d509fb 0x13022a5c3c5124d 0x49438444c7898e)) (q (w 0xdf434785b90196 0xec387456386de 0x42c2b980550b57 0xb8c08781230e12) (w 0x92c348820d0ac6 0x158e04b80a70c5e 0x1594063817b0e1d 0x46c09185b90ae6))))) (q (q (q (q (w 0x1a3c1b782e3021e 0x29c10d8563075a 0x92c34880970b96 0x89c2ca862f0d3e) (w 0x1a72171c69d09aa 0x13f226ac69b090a 0x1772171c69d05c6 0x1e34203845907fe)) (q (w 0xdbc4354407897e 0xd416384088ac7 0x140c2ae81990846 0xb1e12581cb04e6) (w 0x86a041c08303f1 0x158c34741f99192 0x18bc34f869112f2 0x78c2ee456385c6))) (q (q (w 0x8b403f814c8db3 0x10ec2b1414d8462 0x1c3c0b885dc8ac7 0x29c2e58565018e) (w 0x48c2dc85950ae6 0x1b9e087811b0242 0x158e04b86910ac6 0xc0c33d83af0981)) (q (w 0x1bb62b186990d22 0x1a4237cc0c712f9 0x1bb42b186990766 0x1a5c22188f88767) (w 0xecc2fb8443858e 0x1a44349865b0dda 0x158c34c862f0d3e 0xece04b86910dce)))) (q (q (q (w 0x17dc1d9817712b5 0x5b44664563812e 0x5dc469821712b2 0x1b9e0e1886082db) (w 0x15cc1d7805b05f9 0xc24186867b0102 0x1a640e582730606 0x25e4347836f10d6)) (q (w 0x1a7c2b186910496 0x26fa040c62f05c6 0x1b7c3b481ad02c6 0x1a6412582730a06) (w 0xf1c171869f0dce 0x20434b81990766 0x1a5c16385630c5e 0x1a4c32d85630102))) (q (q (w 0x191434f86910c5e 0xc2626986908103 0x110c269c43b0d31 0x196c04083090bee) (w 0x1a7c348862f0d26 0x1be408140818c8a 0xc26053805913b2 0xf1c3b48857094d)) (q (w 0x219a221c65d1212 0x13dc0d8822f009a 0x25dc22f45638dbe 0xc0c22184bf1066) (w 0x15cc2a280a70cf6 0x43c09081230b2a 0x25c17183b30102 0x1e12040c6910c8a)))))) (q (q (q (q (q (w 0x17740b582e392b2 0x25c32e84c109c6 0xebc47c43b38d32 0x5b44e785468887) (w 0xecc34880970cba 0xaf428c43b38bee 0x117e3a589af0e16 0x1c6c118882306b1)) (q (w 0x924139850309ee 0x146434787cf0b72 0xdb432e8695070e 0x17741fb86fe870f) (w 0xb5441b44e38102 0xc0c210867b0ec6 0x6ac2838783089e 0x12ec21782dc85ab))) (q (q (w 0x9242dc8519097a 0xfac16a82730486 0x17740b983e30572 0x72c317865d0d2a) (w 0x13f434c8097078a 0x204322869109c6 0x9ba16ac69d0766 0x9cc281855d0f26)) (q (w 0x102c16f83cc85bb 0x52c273853b04de 0x132c0ad854309c2 0xf8c1e082dd048e) (w 0x17740bf83f702e6 0x176c349865b0446 0x66434e84a9041a 0x88e22680970c5e)))) (q (q (q (w 0x140c11284f70299 0xb760cc827302b2 0xb7e0e1887d0bb9 0x113a111c6970446) (w 0xb740ac84250932 0x9cc28384850f06 0x22e425e41598396 0x9bc13a84210936)) (q (w 0x1b7c29d85290a06 0x53c0a584e709d6 0x132c0ad853309c2 0xbe20a5c45d0332) (w 0x146420582ad0586 0x108420084bd0782 0x71c33d804d02c6 0x1e0c18186f3035a))) (q (q (w 0x140c28386df0aba 0x52c0bf822504ea 0x72c0cc865d0d2a 0x16e412282470486) (w 0x1a7434c81590492 0x176c3178097041a 0x88c27e865b0d26 0x191434e82d50d2e)) (q (w 0x52e1d980810d22 0xc1e3845d0921 0x58c00c807f07c6 0xd40d68231045a) (w 0x1e5428186df09ee 0xb7c001c19904e6 0x83431785db0cb6 0x1a5c04b83f30926))))) (q (q (q (q (w 0xf1c40e85dc8033 0xd612485b905ca 0x18bc42580190486 0x10844104019812e) (w 0xfac3ab844f06da 0x1e0c3a589af066e 0x1fe12182730a0e 0x12c17782c90cf5)) (q (w 0xcb415b82ab0606 0x206c25083e70f9a 0x7b40f483fb02e6 0x1fc0d5865d0d2a) (w 0xecc00c86990396 0x52c32286910102 0xac2b9404b812e 0x1f3415d830d069e))) (q (q (w 0x5cc40d83e70326 0x12c2ee869107f6 0x2041d980190d32 0x12e04b814b0c8a) (w 0x108425987c5089d 0x9cc28387830096 0x6434c81cb0486 0x19141d980810296)) (q (w 0xed419b881a8097 0x1fe25e836d0bba 0x21640b9824d069d 0x128425385dd08f6) (w 0x1084217844f07d6 0x14a4181867b00fe 0x1a5428385090f06 0xf9a03fc6910cba)))) (q (q (q (w 0x5cc40d814f856e 0x12f41c385dd07f2 0xd3a0adc62f012e 0x11ec42c8173029e) (w 0x1a5425084a70bba 0x1464289414f8cba 0x10bc0a783f90556 0x9cc12485b902b6)) (q (w 0x18bc32e869500fe 0x1a640e5804b012e 0x1914040814b0032 0x59c001404b8766) (w 0x8342ed865b0486 0x1a5c0e580970926 0x13dc43b40038c5e 0x72c13985030dbe))) (q (q (w 0x18bc34b807f8332 0x1a640018035012e 0x12c31780970032 0x20432283b30296) (w 0x26407385648007 0x29c2ee802b0172 0xd632e83088033 0x10ac25e88450a31)) (q (w 0x643c6865d0d2a 0x8ca025c67b012e 0x58c08180c10f7a 0x66437981ad009a) (w 0x42c49585aa8297 0x29c10689710e12 0x56e3ce8666829f 0x52e27684d10295))))))) (q (q (q (q (q (q (w 0x1024210815b0f19 0x5fe32e86950a82 0x10c428c809b0555 0x8c40ad82e10182) (w 0x70c0e5826b0d32 0xb140bf84d10296 0x1a5402586970332 0x64053862f0cba)) (q (w 0x151433d80350bee 0x15cc0a783ad0d1e 0x16e409085950246 0x1a4404b810f0236) (w 0xfe41a684a68033 0x191400c8002806b 0x4e40a740038102 0x89c02785950ae6))) (q (q (w 0x25c31782750de6 0xc21d84c28033 0x12e3a180038d22 0xc040c3a91031) (w 0x10844dd831a8137 0xe0c3ed84bd08f6 0x10c41a087668297 0x15220a7c65d0d2a)) (q (w 0x5ac4ad415b858a 0x17dc0ac869682ff 0x1a4c32d84490882 0x92c04b820d0bb6) (w 0x12c21d86990c5e 0x15ca0e3c69d0c8a 0x1340278109026a 0x92c45287950182)))) (q (q (q (w 0x71e0e3869e83d3 0x1a5c0cc82eb03d1 0x10f421c85f70cf6 0x1f2a0f6c4bf087e) (w 0x111c33d81e90332 0x1a6422485f70396 0x12c25f800303da 0x71c322862f0d3e)) (q (w 0x15cc09a81f4838f 0x72c22485f683d3 0x142c276801883db 0x12f4210815b0a82) (w 0x90c12485b9072a 0x1a5c223867b02b2 0x1a6422485f70882 0x1a4c32d869d0876))) (q (q (w 0x191404b820d0bb6 0x71c02584bf0006 0x8c200cc62f0d1e 0x140c02684f7116a) (w 0x66421382730f2a 0x11242fb84410d2e 0xc322862f0032 0x12a00cc04b097e)) (q (w 0x72c26941f58892 0x19140fa82238bee 0x88a00cc0190096 0xbcc20442238892) (w 0x140c36f855d0de6 0x12f4210848904ea 0x5641218247048a 0x1a5c0cc84470cf6))))) (q (q (q (q (w 0x17dc21d86990882 0x176c349865b0892 0x12c04b820d0c5e 0x71c00180190706) (w 0xef20acc6450d3a 0x88c0ac4145828a 0x7a20acc04b0c8a 0x7a632e8695009e)) (q (w 0x90c1cc853b0295 0x7a4379879509ce 0x1a5c0cc84470cf6 0x18bc0fa85f70136) (w 0x12c25f80030c8a 0x26e0ac8019038e 0x116c25b849d0771 0x1a620a5c4bf029e))) (q (q (w 0x26c0e1814b03da 0x191400c838302b2 0x660e3804b0006 0xaac08987050b29) (w 0xe141bf83810b72 0xc40880188137 0x53e42883be8297 0x26e32e86950135)) (q (w 0x52e00183a90295 0x3720acc3a90e09 0x20cc0a780df107e 0x25c10680a70e12) (w 0x12c25f809b021e 0x53e32280030032 0x72c0cb831d0d2d 0x112421d85f70d32)))) (q (q (q (w 0x121434d87290782 0xc64109869d044e 0xe544b8838f0d3e 0x53c2ca81130b72) (w 0x1a4c32d814b0136 0x18bc32e85db0d2a 0x12fc0878003012e 0xe00c86450096)) (q (w 0xc00cc1f704fd 0x26e0e487568097 0x52e243848b0da1 0x1bbc0a7c21903fa) (w 0x122c287419781fa 0x7a62438652838f 0x8f20f6c4870b01 0x7de0fe81f584ce))) (q (q (w 0x88e45483ff0c3d 0x1b2a112c8d3076d 0x122c31042278606 0x88c22c4233891e) (w 0x99c11d42458c3e 0x93623683ee848f 0x123c1d7812d1135 0xaee24585c484d7)) (q (w 0xaea164c5e30d95 0xc0c16442d584aa 0xb26087848b0d12 0xb54164837d0575) (w 0xaee07d81f7075e 0x7f4164c48b0da5 0x2a402085e885ab 0x2a63bf82190476)))))) (q (q (q (q (q (w 0xaec0548237048d 0xb22054c2bb05aa 0x9ac15d80a903ee 0x1cbc054c197024a) (w 0x91e0fe875c846f 0x2dc253818b1231 0x65c1238219042e 0x185a054c0a9046e)) (q (w 0x65e05480b7891e 0x1d7a11bc1fd0ebd 0x65c09280fb03ee 0x122c36540a98152) (w 0x1a24182857e81f7 0x276c4c5898e832f 0x2a609780a883ef 0x24da123c3fb07cd))) (q (q (w 0x123c30f426b87fe 0xc9c15e834e8577 0x1622164c4a30942 0x116449b42d5891e) (w 0x129c194848085bb 0x23fa16fc3f31352 0x3c4d242e58916 0x237c49d42eb82c2)) (q (w 0x133422742ef8e16 0xc260f1855285e7 0x115218dc5a90475 0xc7625f83ff03c6) (w 0x154a193c6bf1371 0x24da196c3d5092e 0x8142a980150822 0x26a102c32d07aa)))) (q (q (q (w 0x159c454881b066e 0x90c1b68925091e 0x814119893b1042 0x9ac250409b876e) (w 0x81623a8761131e 0x9ae0e4804f0f29 0x43c04d82050465 0x2dc09680a9075e)) (q (w 0x154c18d409b8dde 0xc6e0a88216840b 0xb721c3c009001e 0x154c25f81870316) (w 0x13c2b542dd8efa 0xb7411b438f8c86 0x3f409682190436 0x1caa16ec09b075e))) (q (q (w 0xe6615382a9073a 0xb7404d80fd029d 0x27e198809e8137 0x26c1d7812d04d9) (w 0x53e3bc821a8137 0x16b2136c48f0c11 0x123c44d42dd891e 0x26c1d78003016e)) (q (w 0xebc4974331825a 0x8a21d9c09b0ad2 0x6c412882530302 0x13ac284827304ea) (w 0x8a609683b28303 0x94624582b30afd 0x117c1a282910fe9 0x94e3be874b08ea))))) (q (q (q (q (w 0x128c2ab846d1209 0x1d5c13983370a0a 0x43c09286ab0ee2 0x1aac43543b3875a) (w 0x7242c18125075a 0x43c25f83b30f4a 0x9244b443b3825a 0x19f406185b68773)) (q (w 0x15840618574879b 0x6c411783cd009e 0x9cc28186df09ee 0x72412843b98772) (w 0x58c0f883b90f4a 0xeb407e821b0432 0xebc1d9810f024a 0xedc00183310452))) (q (q (w 0x1ac2114c12d0136 0x9460e181cb0fce 0x13c0d884f9045d 0x30c0b181f10392) (w 0x86c10c85770492 0x4b433f85bd0d42 0xebc09283ad01fa 0x26c1db82290c62)) (q (w 0x5cc4ad42298662 0xece19c85fc8663 0x17f21dcc4870b8d 0x16dc33e85710392) (w 0xce409283ad025a 0x245219cc68b0c5a 0x15d21f5c339025a 0xc142c085610766)))) (q (q (q (w 0xfac19c8125075a 0xedc0018229075e 0x7b219cc12d0136 0xedc19c81c9025a) (w 0x1cec114809b0006 0x4b4492409b8452 0x26e04d8649075e 0xf820f6c1ed0ae5)) (q (w 0x26b2114c2910516 0xd141774339931e 0x1b7443d42ef8e96 0x12fc4d484a7069a) (w 0x123c308434d87e6 0x8c0ab89da8767 0xdc42e2402383fa 0x52c26a43eb8d4e))) (q (q (w 0x1774243852a87df 0xee61dc85b887f3 0x5a200c17305d5 0x123c3994409860a) (w 0x2e0058011002a 0x104611e80cd0de9 0x26da212c8e10aa5 0x21ca213c0090026)) (q (w 0x12fc19c4439831e 0x11ec01a82aa8673 0x10f63be88590946 0xe1a227c4970661) (w 0x55418d43878aa6 0x116e00885d088ab 0x1b1a03ac04700e9 0x215c3e8445f8c0a)))))))) (q (q (q (q (q (q (q (w 0x12261d688aa8903 0x124607880b31035 0x206c02380b301e1 0x159411f85dd034a) (w 0x9ca24cc93d0192 0x16e408d825511c6 0x126e1b786970932 0x3342b280a50e1d)) (q (w 0x9341af44b78192 0x9cc10583130a0a 0x12dc2dc811b04aa 0x19ec02785730936) (w 0x24f41d7836f091e 0x123c34f424d809a 0x12442a9424d849a 0x8f40818535008e))) (q (q (w 0x146c1aa44918192 0x20a412a833304e6 0xb1424885ad0236 0xdbc1d786110c36) (w 0x14d408143338c4a 0x2252066c0c9019a 0x16b441483370fa2 0x159c199861d019a)) (q (w 0x184c3088625009e 0x93602683af049a 0x934136c26d0005 0x1bc4244809b076e) (w 0x19ec24c8940849b 0x9544ea4333875e 0x19ec19985b90236 0xcce1d7836f091e)))) (q (q (q (w 0x32408180a50821 0x16e408d85f886ab 0x19741af846d06aa 0xccc247820b0626) (w 0xc343b4433386de 0x7c010857307ce 0x197445f86f50aca 0x8fc01e848f0416)) (q (w 0xccc07f8101047a 0x124444c401f897e 0xcce1d786110c36 0x20a40c083350a2d) (w 0x2c419985ad0236 0x18442e686190926 0x9543ca40b1875e 0x227c2d681950236))) (q (q (w 0xb0c162861d019a 0x184425f82330162 0x227439940b1875e 0x8fc01e8233117e) (w 0x184c30880b101fe 0xedc37883af003e 0x1cdc12684890136 0x12fc45e401f84da)) (q (w 0x3361d686148163 0x60608d81230ac1 0x26c49e832d0645 0x8f2126c93b08ea) (w 0x24ec12680ff065a 0x1a22161c20b049b 0xb0c3784323844e 0x184c12682328587))))) (q (q (q (q (w 0x7c13686f10586 0x9363be8798803f 0x5ec0ab426d814e 0x8f43aa80cf13b6) (w 0xb0e1d681fd0742 0xcb6053826d07de 0x5cc31985cb070d 0x274c22d80a70436)) (q (w 0xccc24586388667 0x7e00f832d0006 0x122c31c825305dd 0x12fc23842538e8a) (w 0xcb6247869885df 0x882199c1cb0c3e 0x1f9c1994221897e 0x1bc400f83b70386))) (q (q (w 0xfdc2a983248667 0xaac25f86dd078a 0xbbc25f896b05c2 0x29402a810285c3) (w 0x1a6416180fa85df 0xc9605381cb0c6e 0xfbc05382df0431 0x1d1216fc0a70586)) (q (w 0xc940e182df0fce 0xb7e1db801f0666 0x86c0a880d30ac9 0x267c10c817103f6) (w 0x25ac053865d0ae6 0x9b40a54151897e 0x7240e182c302a2 0x94c001414b814e)))) (q (q (q (w 0xb7c19283ad0296 0x26c1db801f0666 0x3c4c780b0803f 0x52e1d683af05d6) (w 0x23ec0a8c48f1141 0x1e44176807c82e3 0xc7401581e3069a 0x15ca03ec5671152)) (q (w 0x1f424782210db2 0x1bc412185e30246 0x1cdc1b781710e6e 0xebc00f809b1156) (w 0x4c291401f875a 0x1d6a03ec00f0012 0x125c11941c9891e 0x1bc40e486131152))) (q (q (w 0x1dac3cc401f803e 0x7e00f80a704da 0x14420e4c0c70ff1 0x88600780090026) (w 0x68a129c11b0b6d 0xdec233426d897e 0xc8423242c388ca 0x26bc3a585cb10c6)) (q (w 0x1b2c16fc0a708ea 0x171a176c3ad0c3e 0x1f4c1f0431d8186 0xf1c2f683f30fa2) (w 0xfd2192c3af097e 0x274c4d484a70fa6 0x88c4d7433387e6 0x88e226848f0466)))))) (q (q (q (q (q (w 0x88c42582b30649 0xebc24788888447 0xcd618186888567 0xf742324355875e) (w 0x172c4d7874b0642 0x86c1aa83ad08ea 0x88c17682b3014e 0x22a2111c48b091e)) (q (w 0x48c2b387e703c6 0x225424784bf10d6 0x1cdc066861106de 0xd3419242b3891e) (w 0xebc25f8333075e 0xc8a176c0a70432 0xf743fa4321875e 0xc9625184a1068a))) (q (q (w 0xc404f81c9121d 0xf8424e80bd0176 0xc842e5832508c6 0xd44e981730562) (w 0x29c10d821905da 0x122c25f82230566 0xe1a018c3ad075e 0x19d410d85cb02e6)) (q (w 0x121c1f7876b014e 0x8ac00180310de2 0x120200fc09b003e 0x12d2018c3f3097e) (w 0xb7c359409f8862 0x1cec247848b0c2e 0x2ee00f8691075a 0x1aac35881c911a1)))) (q (q (q (w 0x118c2aa84af0062 0x58c192856308da 0x274c10d81f102aa 0x29c12882190b96) (w 0x123c24586170d66 0x2ec35b824b0e76 0xeb434886650136 0x7c2fd83af0cfe)) (q (w 0x8ec23184b88137 0x102c20281950842 0x23d205dc3c1078e 0x8dc10c4155803e) (w 0x5543488631014e 0x230200fc01f0136 0x7c39840318062 0x55625a88c08137))) (q (q (w 0x190c32080310c91 0xc20e4c3c7003e 0x86410d832508c6 0x19243218641014e) (w 0xc600f809b0392 0xfcc1f381731231 0x107400f809b097e 0xd432480311342)) (q (w 0xc600f809b13a6 0x190421e842f02a9 0xd3420e40358c86 0x7c0188649006a) (w 0x121c3224031875e 0x7c01880358ca6 0xc60ef8936803f 0x12f204dc143126d))))) (q (q (q (q (w 0x12342874155873a 0x88e018827e8393 0x1d0419581e10aa5 0x8cc4e4423784b2) (w 0x8cc10586208467 0x154c00989da8467 0x7c4d586f084a3 0x8cc10482c28567)) (q (w 0x824111898e8413 0x26e00f82b30136 0x9fc0c7818707c5 0x96413d4209897e) (w 0x252c0f082048567 0x24dc102c2590e82 0x7c04d82b30286 0xace2a989da8137))) (q (q (w 0xce2128c3ad04a1 0xbb613f82df83c2 0x1b542e388c50d51 0x1bc2190c63b0d8e) (w 0x1f92176c01f05da 0x9e2192c4bf04ee 0x7c176832505be 0x54404b42df8de2)) (q (w 0x664361415185be 0xf4c2f242df8c6e 0x263c12842ed854e 0x3c20485d884a3) (w 0x7840f280130012 0xc9600f877d04fe 0x263c24182ed0aa5 0xc9425f827f03c2)))) (q (q (q (w 0x50c4a14325803e 0x8cc00f83250152 0x176204dc1510136 0xc412881519222) (w 0x7c119809b0e22 0x1ffc229403191ea 0x26ac0f083f88137 0x29c10c423384fe)) (q (w 0x86a116c22d03e2 0x13a40d68163014e 0x225c0cc822d09f6 0x70c13d82430d72) (w 0x8b6119822304fe 0x8ce0b08013070d 0x20e41fb80b50325 0x12fc4b5823302e6))) (q (q (w 0x7c1db822d016b 0x1dac11941938062 0xc44d5819303c2 0x8b40a18937003e) (w 0x64e00f83b70062 0x9fa116c1431075 0x2d600f8031016a 0x8cc176c4bf05d9)) (q (w 0xc405a81e1064b 0x8ca05ac193003e 0x5460a187ff02a2 0x64e05a801f0062) (w 0x181c195c1870435 0xcce09780a704fe 0x2d605a8193126d 0x8b413f80a91285))))))) (q (q (q (q (q (q (w 0x64c0f082328327 0x7c018820505da 0x54449b40b5816a 0xc600f8031016a) (w 0x4bc13f81e10d59 0x1ffc35640b5803e 0x2d435888d10286 0xc600f80310cfe)) (q (w 0x52c4c783d504d9 0x263c0f9826c816b 0x7c018827f03c2 0x3c16181c882a3) (w 0xf5425980090026 0x1ffc1e5898f04da 0x24dc00f827b04fe 0x1ac20c9c1510062))) (q (q (w 0x5440c986ad0136 0xf54175409b803e 0x263c13682e70327 0xc411181c9897e) (w 0x7ce04d8151003e 0x1acc1e282090391 0x26c0f98617091a 0x4bc00f803102a2)) (q (w 0xc1c2c1409b803e 0x177425f887c82a3 0x2a6070827f0152 0xeb40a5898f10a5) (w 0x26c05481e1097e 0xbaa054c01f0062 0x263c35682e71222 0x38625f82590bb2)))) (q (q (q (w 0x9ec13c814303d5 0x26c00f803101c2 0x20c449f40318152 0xc600f80a90062) (w 0x207a04dc3c507dd 0x584054c2a307a6 0xc425f8233131e 0x1c440f0833281c3)) (q (w 0x7c01880e11062 0xc63be8232803f 0x193a00fc3af003d 0x168a070c5a10242) (w 0xaca0a1c5950916 0x16920a5c013131e 0x8820e4c595090e 0x121c36641f38d7a))) (q (q (w 0x164c19f868a840b 0x19ea104c6db0606 0x7ca110c68b090e 0x78449b42238606) (w 0x12fc18187a2845b 0x3f40e181f884db 0xb920fcc27b04f2 0xe642ee82510026)) (q (w 0xace1d683b10832 0x9ec13c80fd0655 0x18bc3e7822e8587 0x8bc243831c85cb) (w 0x24da176c52d09a2 0x4cc3ff431d875e 0x9fc07e814e8667 0xccc25f831d03c2))))) (q (q (q (q (w 0x47c2b9414f8566 0x15e421342b38b2a 0x161408f85608673 0x45403e433f936a) (w 0x53c48c407d9346 0x3f4080807a868b 0x9b40c581910436 0xc14327856b03c6)) (q (w 0xd141d786430606 0xcec34f414f829e 0x271c354418b8b4e 0xd16242832684db) (w 0xd5a1a6c1df08ad 0xd560c3818f108e 0x8261d882090769 0x95c05ac0b50649))) (q (q (w 0x6ac192c12904f6 0x17621afc1290e2a 0xebc1bdc1f30606 0xccc49b439d86be) (w 0xd7e1d7835f073a 0x3a05ac1ab0169 0x7f401189db07a2 0x2d4011c3ad0b96)) (q (w 0x1e6205ac03107de 0x7c42a8439d81fa 0x4cc02782190ac2 0x3f613d81f901fa) (w 0x14b426882ed05c9 0x1f3c243832083f3 0x7c44ed830f078a 0x172c07e824303f2)))) (q (q (q (w 0x14b426884ed0a4e 0xebc110872d0e8a 0x8241f783ad04da 0xeb41af86ab0062) (w 0x6ac00f80b5075e 0xc41f780230762 0xd541ce827e8047 0x7f40fb40b582be)) (q (w 0x99405a83ef0b96 0xeb41af80230586 0xebc192837a8047 0x8c0878722816b) (w 0x164c08a85b681fb 0x6ac05a80fc83ef 0x3f61028698816b 0x4542df41f98606))) (q (q (w 0x21c412b807d1346 0xec40d5801f016a 0x8b413f407d8046 0x8c087807d0666) (w 0x53c48c8023875e 0x3dc197809c80fb 0x201c42a409d81e2 0x121c3298173103a)) (q (w 0x8c03e84bf0eba 0x53c0118645029e 0x1f613485e70047 0x2d64c785530ec1) (w 0x3c610b83df08d5 0x85a025c13d0095 0x121436540f782e6 0x244c8413d8d9a)))))) (q (q (q (q (q (w 0x154a0a7c00f02c2 0x252c10c821b030e 0xc6a102c2590e82 0x1eec49b40138026) (w 0x8b618685788413 0x1f413480230411 0x26bc1fd80b48587 0x3c4007888285cb)) (q (w 0x7f410c88e10982 0x269a078c84702e6 0xf8a07bc1fd01ee 0x1a62176c173031e) (w 0x1a5a187c5a10676 0xcec317431b92aa 0x11fc22a43218b16 0xc96083810b018e))) (q (q (w 0x172c19280ad08a9 0x9fc0ef8160864b 0xc96099846f064a 0xc94197c1330e45) (w 0xc9613480230586 0x23b21afc05111b9 0x17fa1bdc45502f6 0x122c025439d815a)) (q (w 0x25c41ce846f0a1e 0x9a401182c30266 0x12e161832f064a 0x21d20e3c1c70e1d) (w 0x64416040d181a2 0xc960d587a68583 0x1c0a197c43b0ff9 0xea412f43dd8892)))) (q (q (q (w 0xf861d387e084bf 0x11ba1fac12513b1 0xeb41af43f7824e 0x236046898686bf) (w 0xb8a0b6c44902d9 0x11244b142e3897e 0x4e609c87188813 0x119205dc4030175)) (q (w 0x4dc3e34411878a 0x10be1d486f6884f 0x21aa1c6c4790719 0x124c07844318876) (w 0x3ee07d869881e3 0x10f605680ab02a5 0x1f4104c1330411 0xe1a03ec2690046))) (q (q (w 0x25dc13f835502c2 0x9a401183ef0efa 0x3da1c3c07d0096 0x9a4011838701e2) (w 0x1034260404b8096 0x1c4c11e823708fa 0x12c12c82690046 0x3de07c820481e3)) (q (w 0x3c6025894b01e2 0x114219836b02a9 0xa6c14f88ed0342 0x129c2ac847b069e) (w 0x7ec0c3818f0942 0x1d04389823d05d6 0x252c097812904b2 0xec407880f71356))))) (q (q (q (q (w 0x9ec02582690046 0x822078c04b04b2 0xfbc13480231356 0x61c11940f78096) (w 0x3dc3be827f12b6 0xfe2078c0f107de 0x1f603e82c30ffe 0x3c403e877d05c9)) (q (w 0x3c639d807d8096 0x1fd207bc31f0d31 0x3dc2b940f98706 0x1ac43dd845281ef) (w 0x55603e81330bce 0x552104c28f08c9 0x25dc1bd4155826e 0xa7e1988606846f))) (q (q (w 0x1094004800f0025 0x1df4249835502c2 0xb0e1f983568027 0xb960f683070441) (w 0x5543ff80fd0f76 0xcc618381ec82ab 0x1caa0aac15507f1 0x3e61eb82a901f2)) (q (w 0x556260843b02a9 0x5dc224877502d9 0x5dc22481ba86ab 0xe1e22483b686d7) (w 0xed20aac1550982 0xc1c2bd440d86de 0x122c34c44338d0a 0x8b611686ac889b)))) (q (q (q (w 0x154c10b81b50475 0x8ee0a982e6836b 0x24d2173c11f0ad5 0x162a229c9210246) (w 0x21d222bc6270242 0x4b43a4445b824e 0x11be02c87ee88cf 0x148a180c30111a9)) (q (w 0x9ca238c0cf0192 0xb9c2c6447989ca 0xc5e0ff831685cf 0x1b5a23dc12512f5) (w 0x14c4cc447d808a 0x12060b581ba80a7 0x11aa244c095102d 0x157a048c0910126))) (q (q (w 0x15aa049c1230242 0x6060c085b10232 0xc0622580690601 0xda2235c19b0481) (w 0x1eca166c2cd01b6 0xb5c1b1448d80be 0x45c2af40438086 0x44c08e856086c7)) (q (w 0xd8e1b185848923 0x8ea24cc0a50df5 0x9543d4423b82ae 0x12761f988568937) (w 0x1a5c34c849b0d3d 0x4c41dd44a38b72 0x109c05786fc8777 0x109e06983c2815f)))))))))) (q (q (q (q (w 0xeda25bc1a102a5 0x12441b144b98ede 0x162c08985ae86c7 0x16b427f861e8923) (w 0x1c7a25dc6250c3a 0x193432186550846 0x12f632785b10c8e 0x15ea160c2c100ed)) (q (w 0x44c2dd44c38246 0x93c26744cb8b2e 0x167a127c2c50186 0x1aba266c64d0242) (w 0x4742bb44c38986 0x177a049c0930b32 0xf6c23244d38242 0x50410943db893e))) (q (q (w 0x127e3df827e8283 0x9aa26ac42302b5 0x133435744e18492 0x30c12484ce899b) (w 0x24c173864889c7 0x94e129864285cf 0xeda272c6eb0c9d 0x1c5c4e144e982da)) (q (w 0x13e621d887c89d7 0x69227dc6f50ba9 0xfdc2c344fd808e 0x11240b7824689ff) (w 0x12562248494848f 0xefa275c4eb0f51 0x94c33f4507826a 0x14942ae80ba84a7)))) (q (q (w 0x1804020899a8177 0x5d600e81748a27 0x2672104c2910411 0x30c2674517804e) (w 0x1a9c09387f2899f 0xdf61be836f0b8a 0xef4039813703cd 0x127419783a705fa)) (w 0x11641b387c107ba 0x1afc3e88777078e 0x10ec10586210ce2 0x7387e6))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648783038509220282407),(1,12886425686),(3,761196308426072199),(4,15302197383),(5,13087719511),(7,15302197387),(9,1135044007845879985),(11,657604719695413264),(12,106113610686550),(15,123160269013145),(17,1004403328727646255),(20,4464548965583463874585),(23,7822338328240803946633),(24,16711606440),(26,16644571200),(27,8191345248616529952907),(33,67103500542408132340056203),(37,1135013221251162159),(41,1085463728873414795),(43,8781442908838773792903),(56,53500871165184144330334351),(57,9298280542513911308402),(58,53198639728292136364368008),(62,106115153797167),(63,453120210480749292626196684832),(64,1925345),(65,36272091640008665855344691),(70,103366643605651),(72,133605830647955),(73,1008889889078911009),(75,12483739734),(77,16644923619),(78,56825417187140972361957516),(79,139104932995277),(84,1071982620563849410),(87,8301904127963140571270),(88,71032730835103358228185226),(90,1139547611231715496),(91,123157516910679),(93,106697038655912803757285450),(102,122607761047606),(104,999919526081724563),(112,8855301930079440609313),(119,1013416031312617608),(120,1117015865843703855),(121,124806851911818),(123,131955220938838),(124,1139544311757291745),(125,16242311280),(126,16644964464),(156,68917073752772812697968785),(157,869290945887281238),(158,136355684155504),(160,75264044999740252650741917),(161,16241590296),(162,1013431976714248337),(165,133605965381800),(166,52174511276858908223245567086349860904),(167,15302197415),(168,1134986279256989775),(169,873792345753075846),(170,136354341593271),(171,124804368777350),(172,15101141145),(173,109411771653779054783848495),(174,873791246241448070),(176,1597608),(178,1139547611231772854),(179,16712015958),(180,990912328639307915),(182,106664910258351),(184,131955221250145),(186,8781474434036232544391),(190,75264044999740253321838752),(191,1089973376687399081),(192,864776900026572833),(193,106115422748829),(196,71937580309207235918176398),(197,1134990677303369817),(201,15906201768),(203,1089984369185931361),(207,129204361674891),(209,8781713157805590397102),(210,128654538793098),(211,128655344099466),(217,11142315338119445266446),(218,68915708536079325261586600),(227,133050705985670),(228,16644243480),(232,864786795631353905),(244,136352327458880),(246,16644177936),(249,16107503728),(250,9298023807094353002650),(251,7600761203479598972961),(252,136355548766287),(257,102266796662930),(258,1139516821147672726),(259,133053390676114),(260,16376553667),(261,1982519),(263,14020088509750865256508),(265,75264044999740252650471581),(270,133602945056915),(272,16644685902),(273,131952670416975),(274,12282150958),(275,1090003058870198351),(276,15973810371),(278,1031447471245623409),(281,15302320296),(283,999905782186377354),(285,623994324130717167960246534278),(290,9187550505486041088054),(291,136902486646953),(294,16711606422),(295,309517351981630540618521722909),(296,133605965422760),(297,8265069192108703334433),(303,15101296785),(309,23878683284360327426474001),(310,16644784218),(311,13355929156955920621615),(318,1085473625686147217),(332,1085473625283633206),(334,138555110088899),(335,599235521684581913401228525712),(336,76170628670473784838586524),(344,113263121064070),(345,684626314707779617),(348,130857051955366),(349,131953610063959),(352,70425832635282603967086726),(353,138555177189617),(355,20771479611373918284407259527203119136),(356,1121530462668038296),(358,8191345281055344517259),(360,8302034738951820370077),(362,100065759387672),(364,981897982156300426),(365,70730351788228314701971594),(366,100066027823132),(367,8855491099955487432747),(368,73451135930700772171858096),(369,8228121655819296432294),(370,136353267449969),(371,1008911879848984609),(373,15302221992),(374,1071980968410489001),(375,720660613043462279),(377,1445717610041507888),(380,113813011087502),(381,15101264032),(383,130855776862350),(384,932341339932147846),(388,1085492866535792785),(389,999887088743817363),(391,1080947480969617497),(393,15772442679),(395,1094498968963309715),(396,119860996235410),(397,1053965468308422745),(398,131956361789537),(399,113257281667089),(400,837753100084912186),(401,1090003065044353121),(402,1080969473349263407),(403,16241721458),(405,100617193595030),(406,16107044919),(407,132506319249577),(408,136349106446415),(409,12953395345),(410,1089984367172657249),(412,11275468816),(414,136354475475033),(415,702645114417979425),(416,9187505493132019597506),(417,8412728726838417309849),(418,16241721465),(422,106114214764689),(426,12282364079),(427,138555177189608),(430,927843787484307514),(431,120407261847691),(433,702645114417717281),(437,100617126535338),(444,999895335282360465),(445,106664910012554),(446,73145362282046315054243933),(451,1957934),(452,3481963),(454,76473524289237686672859340),(455,7600923328665922953231),(459,7121240442502248054863),(460,1139536614840287388),(462,999899733328797831),(463,1135030266232520860),(464,1094477526070509718),(473,113261912186958),(475,1425454),(476,16644276252),(477,1013431976714764441),(481,123705394077835),(483,16242262243),(484,136355885326525),(485,869294795520090166),(486,8043708243427744768027),(493,9187577560621595115719),(496,1013430876330533009),(501,8929206002163747922013),(502,1071980969953902735),(503,2031858),(504,123709756276893),(506,86321931640974),(507,122056327962763),(508,2031784),(510,1121528814340243657),(512,125356607889575),(515,9187482947638038020175),(516,124806382346407),(518,12987070831177367224352),(520,134156727967954),(521,131406874632330),(524,16980123805),(525,129758144315562),(526,1080977173152276544),(530,12013863032),(531,123707608670347),(532,123709555335328),(535,123706803404945),(536,75264524164654729448087584),(537,1053955572166959210),(538,120409141239986),(539,138554573168844),(540,1135044011536818345),(542,873798944500670602),(545,122603130593366),(546,1121529913650045097),(550,16107069552),(551,1139547607406141609),(552,626472923923402159351607599249),(553,7084337934513203847201),(554,873798942822842502),(555,7084387477404552478753),(557,8191178613780848468113),(559,9150639005139001606187),(563,999901931882307729),(564,1099011913835569335),(565,842270998598467723),(567,999895334812565649),(568,842258351731556380),(569,136904298463385),(572,19647258394225192691089440),(573,999899733127544985),(574,1071978770997797003),(575,12282093703),(576,8781474434586324058281),(577,1135043461848514738),(580,14161469587),(582,1071985918830305419),(584,6862891440529069260833),(586,136904365695145),(587,139104933011625),(588,113810192146567),(589,114852565058373786924490781),(590,75264524673635164821766338),(591,1121515067424448672),(593,940910601039015814022812057665),(597,14020088509751939129436),(602,16712081644),(603,8670843515787013144710),(604,100616723611694),(605,41875550224940676663520618621694238746),(606,5111761502069282085085689812615227),(609,8634085111984552419361),(610,123708011397262),(611,14898962518),(612,133056477839526),(613,8043483061248158343201),(614,8634085138375918829601),(615,27808651491857247890653213),(616,3547451),(617,67705232969259177191153689),(618,896306371543924372040243961903),(619,720660613043437703),(620,564568668182836499153134264473),(621,981886983818403975),(622,12282355865),(623,68917073752785460169080992),(624,195614173428586314130256011281),(625,27808651491859996669722653),(626,8855301932278463569979),(628,106664910258222),(629,309519165923766780676683456544),(630,3547439),(631,125356071018663),(632,927825092632322126),(633,16711950489),(634,11678318638),(635,3383611),(636,16174678185),(637,601709588411321238805166506118),(638,8633859946850014077069),(639,67101175950878481436426264),(640,80273610948675),(643,123709958062225),(645,3547457),(646,123708011397270),(647,1089951383434608754),(648,1080944184179867760),(649,1094478076094898315),(651,13356163207),(652,9335079443521531822237),(654,3416411),(656,3514715),(657,702641815480746012),(660,3514721),(661,16644374648),(663,1053922586415644778),(664,264946977058585754074440089626),(666,84122774093878),(667,123159866613912),(668,19647258443765338347929626),(670,1071952929991499918),(677,8966189605740598313094),(678,16711065689),(679,119860996235443),(680,11585118278274758623261),(681,15302287528),(683,3416445),(685,999895335081025622),(686,3383659),(707,684627416971264024),(741,16308953235),(743,549701901440111325013126791222),(745,864771402066083904),(746,8633918497494601515146),(747,1053958323832209555),(748,13825802318),(750,1376342),(751,1008886590141939808),(752,12282150951),(755,1974494),(761,14056981996249688064074),(762,1794255),(771,8855306445777454497936),(854,15033761888),(860,15704850538),(879,3383599),(880,2892091),(881,130857723322563),(882,34156139382775536758947882),(884,8670987630975357599883),(887,16644489303),(888,2031798),(889,11142315338119512449038),(890,8965991420966902775942),(894,123708011364494),(899,1121520017172856985),(901,1139547611231649980),(902,999912928475087002),(903,80273610948694),(904,12953452697),(906,132504104542368),(909,3383643),(910,3416379),(911,37782916841612276182507549),(912,837755852756664378),(914,9335079445721964413122),(915,19647258394225192422604814),(918,16913465468),(920,12886392896),(921,819735405792378934),(922,15101296800),(923,16912924796),(924,16711876775),(925,16644833376),(926,999912927468404875),(927,999912929280393355),(928,16980418748),(929,1949921),(930,16644522042),(931,123709622239385),(932,999901932352118931),(933,139104933011672),(934,1026926830194925743),(935,133606032556210),(936,16309330098),(937,869295343665315976),(939,29319845722916825407553568),(940,864771402401169472),(942,16241918016),(944,1139547611231699122),(946,1843407),(948,136904834941014),(949,2031845),(950,127556637876399),(951,100617059385486),(952,1134992872366907451),(953,8929061886975671803965),(957,8781519474430888452238),(958,2040037),(960,1085498366644265136),(963,122059683381383),(965,2974017),(967,103366643826845),(968,138554371817676),(971,1071985919098314891),(972,15302320278),(975,132507124957233),(976,8191228170421394473114),(980,14020088508102268911676),(981,1080969468987310097),(983,8412728729038447247554),(984,7084252354570109820987),(986,864770300876283968),(987,16175055055),(988,123709958095005),(989,1818831),(993,999887088542425227),(996,1094477526070542490),(1000,16712081624),(1001,119310837670022),(1002,133603213631638),(1003,14965981262),(1004,123707608735891),(1007,1094498968359362743),(1008,1013431976714576017),(1009,13356005721448725102666),(1010,136905372844208),(1012,106115489833113),(1016,1099011914909311159),(1017,120407261945998),(1019,693638465322098830),(1021,8966176068551893532811),(1023,106114214789265),(1024,1013397886820507784),(1025,106115422724249),(1029,132506721837142),(1030,1013431976445812881),(1033,132504104698025),(1034,1013431975707648145),(1036,1925342),(1037,16711876777),(1038,1121527164267061417),(1039,8781695138457936527554),(1040,1139547611231781084),(1042,1058469622188753101),(1043,76171477315286115313942738),(1044,4612122915974116933661),(1045,16175161566),(1046,106115422896285),(1047,123709823869144),(1050,128654538793103),(1054,76473450479740094625972418),(1056,76171182144862937689981130),(1057,138554640253129),(1059,133603213631654),(1060,76171182144862937690120394),(1062,1974491),(1064,8302030247994227081244),(1066,16712106153),(1068,9187505488733100589209),(1069,11806479192865622130720),(1070,11806479192865622065184),(1071,136905372663977),(1074,119310837670039),(1076,133606435135689),(1078,1067475172176052429),(1079,1094477525197996179),(1080,12953550881),(1082,999899733328871571),(1084,76473745596118427655225504),(1087,999899733328863374),(1088,12765561280206010277917),(1090,927841585306451985),(1091,1080963975791517750),(1093,819741454247182390),(1094,1080963971429089297),(1095,819734304602578998),(1096,927841588461051958),(1097,1080987069697146934),(1100,819734303528837174),(1104,1080977172481187894),(1105,999890937235751047),(1107,8412728729037172129949),(1108,12215189558),(1109,14631223386),(1110,133606435135701),(1111,1071977121730609294),(1112,8191345260711358758966),(1113,71939720181062681064751242),(1115,123707608768654),(1117,842273196279382070),(1119,1094478076094660755),(1121,12953452689),(1123,1080963975791370294),(1125,8191327246312849276982),(1126,873796744135131270),(1127,71939720181062681064857742),(1128,1008885488952279119),(1129,12282355862),(1132,71939757254709658328088714),(1133,1071976021816295590),(1136,1876088),(1138,100615448510550),(1139,122059683872910),(1140,100065759912075),(1141,130872971751863002314694698),(1142,106664910176394),(1143,1121528814340161702),(1144,999887088743727243),(1145,123152886317135),(1147,12987070831177165439005),(1150,8929021365024385925136),(1152,8781677105915538825358),(1153,68915929924027608517173394),(1155,120409074057386),(1157,120407261913235),(1158,1071982067452338344),(1160,131956764057679),(1161,131956764950625),(1163,103366643761291),(1164,12886278208),(1165,927847086019190848),(1166,1008911879311859776),(1167,824256600088977543),(1169,864793943195304000),(1171,1071980969953902726),(1172,1094505567106941094),(1173,122056059527303),(1174,999899733731573907),(1176,132506722099376),(1177,132505715417264),(1178,96217066496016),(1179,131955220938849),(1180,927825093706129432),(1181,1139547611231781052),(1182,842261101517365390),(1183,131956429406352),(1186,9187577552375861838018),(1187,8781704123664945242278),(1188,1013431976446140561),(1189,139101174456496),(1190,136905372827824),(1191,1121528814339752105),(1192,1085498367650685097),(1193,106114617516192),(1195,8929233021562488823895),(1196,1071953480082833547),(1197,133053390708902),(1198,68917073752778312739192985),(1199,1071984816164249742),(1200,127558382452825),(1202,136904567423128),(1203,1818799),(1205,132507124932784),(1206,123708011577497),(1208,999899733328896147),(1209,1026913085225582726),(1210,7084252339176946802713),(1211,122058072916115),(1212,1949915),(1213,999899733328871577),(1215,71938244428025984411877514),(1216,12282380463),(1217,589328374629683967617544568966),(1218,1013430877135913114),(1221,133603213631657),(1222,1090003065044598898),(1223,1859752),(1225,9150566931049000927325),(1226,106115489980585),(1227,131951059714127),(1229,1094478076094898346),(1236,16712106225),(1239,139104933011688),(1240,8633913996085943459883),(1241,136355684024416),(1246,13825368142),(1248,999887088542408839),(1249,11806425149670160719904),(1253,67101286653860921629261910),(1254,8191228170421394473117),(1261,1094498968896159890)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574829,get4 s2574829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27c1a0885f064d 0x1ce33886bf00e6 0x9cc4e181c309d1 0xd9e039898c813f) (w 0xd1c46980250561 0xc9a158c81b048e 0x4a1eec1490ffe 0x9de13b829f04b2)) (q (w 0xd9c14fc3a90a0d 0x1bf401d823688b3 0x13a61d481370a1a 0x95449681630e4d) (w 0x72c36981130a1e 0x21e42e2804d00a2 0xe7440a810b0c06 0x19441b38135085e))) (q (q (w 0xd2c1a085a309d2 0x188433886bf08b2 0xea403986cb0416 0x66440c86c488b3) (w 0x270c28184f70462 0x18e43b9876f0c06 0x30406980410226 0xfdc1e180510b8a)) (q (w 0x143c1d480730d96 0x29c2d180ad0156 0xf92274c20b0c42 0x146e1fd881b0fa6) (w 0xd9e22c84e906cd 0x9fc3a683dd04ed 0xd9c328813704f6 0x82c31080730d7e)))) (q (q (q (w 0x1942039c3ef0eca 0x82c310807d0396 0x143a13bc0730d66 0x111c17e878705a6) (w 0xc3447e42fd8756 0x1f41db867102da 0x188432880730d66 0x76c0b643678416)) (q (w 0x1f41db83670d96 0x82c31086710ca2 0x1aca1b3c0730d66 0x5b219ac073066a) (w 0xf7610586210ce2 0x1dbc10b819b040d 0x34105862102ee 0x105417c420780c2))) (q (q (w 0xabc0ba83e9078e 0x5dc10b88cd08fe 0x1884338844b040e 0x81e19a81758416) (w 0x81c36581dd032d 0x1cc35983dd02ea 0x5d6105862111a6 0xf9c1e38025096d)) (q (w 0x256c10b81fb05da 0x18843388327031e 0xebc23e42078416 0x103c4a68226855f) (w 0x1acc3448927078e 0x10f415783ef00e6 0x18843388207015a 0x1afc20042078416))))) (q (q (q (q (w 0x81e1058621040e 0x188409080a70b45 0xd9c03986b30416 0x111c21d8322844f) (w 0x81e03986b3040e 0xebc17e83f707d5 0x15fc18180510d12 0x1cc359830d076a)) (q (w 0xd9c48b8772855f 0x11c04e42f98486 0x31c186857f024e 0x142c139824305f2) (w 0x1acc13b82af0a5a 0x89c0ba860306ce 0x2ac056850f040e 0x29c039869b12ae))) (q (q (w 0xc9a13bc20b0c42 0xdf4369825b089e 0x11c04e82430eae 0xd9c35980c7024e) (w 0x1a6c4ab820b0c42 0xabe02883ef00e6 0x1d5c1b889790d4d 0xd9c35985c505f2)) (q (w 0x2b42878207044e 0x1cc34d89570156 0x9dc365843b014e 0xbb2103c20b0c42) (w 0xebc24681e7078e 0x82c31081971262 0xd9c13480730d66 0xabc1f9843b02ea)))) (q (q (q (w 0x2b42878227040e 0x9dc36580a70156 0x1e7c105862107de 0x9dc365843b07e6) (w 0x10ec3f2407387de 0x324093810682eb 0x79e1d787ba832f 0x188403986bf0f31)) (q (w 0x178423c40738416 0x3ae0758076840f 0x41a113c4d90779 0x35c1b4412f825e) (w 0x7ec045824084ef 0x66c29e800e855f 0xbf60bb83e885f3 0x1922191c0550f69))) (q (q (w 0x244c140238046 0x10ec1144335801e 0x8a440f436787e6 0xdf60b582e28453) (w 0x2c4374816f001d 0x6741d283a7078a 0x26540da82788163 0x6d63be876a833b)) (q (w 0x17740a5848b064d 0x2a64c781610152 0x129a1d3c177076d 0xfa610d83dd90ca) (w 0x1c3a09cc3a90271 0x7c49583f708ce 0x4e634a865d0272 0x1f6449584270e1d)))))) (q (q (q (q (q (w 0x621f5c6910752 0xfac2ca4019821e 0x191400181130236 0xd0437843eb8032) (w 0x65c40a850711ca 0x1a5432e83a90786 0xfac2dc80190006 0x16e400c80030192)) (q (w 0xbe4387419787d6 0x12fc08183f5014a 0x4e4064855b00b2 0x65c34881210b2a) (w 0xc32283eb0b72 0x6608786950032 0x7c08783f51395 0x191408c85b90276))) (q (q (w 0x1a4415985730246 0x95c11f41398032 0xec01e847b012e 0x7c18581390e1e) (w 0x191408c85b90276 0x1a4415985730246 0x1fa201ec10f0032 0x6c04b875301ce)) (q (w 0x294097810b0192 0x16e409d801f007a 0x48c08c82b30c8a 0x642b9810f0d22) (w 0x43c42883bc8037 0x43c1df80df0036 0xf600d83a90036 0x43c01e80070bb9)))) (q (q (q (w 0x3244e088b6807b 0x11fc08541398752 0xea409c809711ca 0xf42ca81110b72) (w 0x642b9810f000a 0x84c0aa403d8036 0x3bc2ca81110b72 0x642b986950cba)) (q (w 0x43c13f818d0036 0x17c18f40ef8bba 0x78406986990212 0x16543a4896d0e1e) (w 0x95c2dc85dd0222 0x43c077809710e2 0xf400d80190ae6 0x89a01ec01b0752))) (q (q (w 0x45c2ca85b90752 0x6c01e8645023a 0x197408780190ae6 0x123c30e40198d2a) (w 0x8440d6401b8d2e 0xf628584ed04ea 0x1cdc206854d041d 0x6404b824304b6)) (q (w 0x110c34840ef8de2 0x49c22389368273 0x1a6409c89cd0982 0x4ee34880970cba) (w 0xc2417084fd0139 0x6bc0278573024e 0x87c13a85030dbe 0x7c1d785950cf6))))) (q (q (q (q (w 0x1a5432e813b0bce 0x65411e88bf0356 0x184c04b820b047e 0xea4168404f8032) (w 0x13e04b865d009e 0x1e842f38135132d 0x19743b283a90cf6 0x1da44b0409d812e)) (q (w 0xdc409c813b876a 0x131c00f83ad1156 0x13c2dc809d0d22 0x8fc0ca803d0a5a) (w 0x25c30986f10032 0xc0c09d403d8356 0x19ec07785b906e2 0x7c1d683af1156))) (q (q (w 0x6ac3788691098e 0x142429485050aae 0x13e00c824304e6 0xef443c836d0945) (w 0xc1c2b981350426 0x1a641d486950cba 0xea433d85e71032 0x14142ab804f0eca)) (q (w 0x1bc400c824304e6 0x11d41c88944809f 0x27634a865d0e16 0x3be12a837709d5) (w 0x1a6400d809d0e6e 0x641d485e71032 0x16e4309820b0de2 0xf406b88ab0192)))) (q (q (q (w 0xed204ec097009e 0x1da4284852912c2 0x19ec10f830304ea 0x131c00f83af0b2a) (w 0x22ac04e869106e2 0xf406480d70b72 0x6404b81ab009e 0x19ea01ec6130de2)) (q (w 0x259c37883af080e 0x13e348803d076e 0xf043f189af0d3d 0xb142a085dd092a) (w 0x1a6445587650cf6 0x2c400d81671016 0x13c4b383a50d2a 0x184c105803d076e))) (q (q (w 0x165201ec0970de2 0x25e10f84a70696 0x25c13a850b0079 0x1bc400c804f02ce) (w 0xccc2ee403d8c26 0x1a4433d83050ae6 0x9fa027c3a9075e 0xc0c3488137072e)) (q (w 0x111c33d85e70d32 0xf4322804f0982 0x7c1a7403d8bba 0x72c0278644812f) (w 0xea404b89330d32 0xf41db881b0386 0x11dc250404f8de2 0xfec309820b009e))))))) (q (q (q (q (q (q (w 0x524479404f8de2 0x19ec322857304fe 0x1a6422381cb039a 0xedc02785e70982) (w 0x206a027c03d0386 0x6fc17b80210fa6 0x259c24a8409048e 0x70c378804f0892)) (q (w 0x1d2a010c5dd007a 0xea400f403d90b2 0x1c941a4880c809f 0xdc41ac409d828a) (w 0x4e602d82fe8163 0x41a058c0c30161 0x14d4083413b9116 0x16b408a8588828b))) (q (q (w 0x26040fe813c82cf 0x65e0bb8846827b 0x6be36483770b81 0x9fa0d6c1cb0359) (w 0x101433440138026 0xb6a0e6c2850512 0x36600680d90bae 0x3aa105c25b0f1d)) (q (w 0x122c38740e381c6 0x7ec0fe81c681d7 0x154c1fd84c8838f 0x7f43be8025042a) (w 0x122c03941c7838e 0x83e21d88ee83f7 0x84610a81fd078e 0x106c167883d0fa1)))) (q (q (q (w 0x4410881a10856 0x7f4161877d038e 0x84618786b08343 0xf8c40e83d30aa5) (w 0x7f41e38215088e 0x1428d8552843f 0x8540e3821f078e 0x89e053896503fa)) (q (w 0xf0c07b81fd03f5 0x34c0d0821f044e 0xc74348421f838e 0x7ec22087430982) (w 0x1a442218818844f 0x8fe0908938847b 0x89c1e181fb0479 0x7f410f80fb01a6))) (q (q (w 0x86c07dc1c70342 0x71e07d824c8343 0x26ca10fc0fb0f31 0x89e1db804b8096) (w 0x7f410280fb07dd 0x3ec0fe804a81f7 0x81618683388097 0x7640e9822d0279)) (q (w 0x9e402583b7033a 0x1ab403e84f48097 0x9e4025881303b6 0xc9c24284248097) (w 0x4f40e98480827b 0x8d411381fd097e 0x71c07d81fd0096 0x85c0b980308097))))) (q (q (q (q (w 0x5cc11940fb8096 0x12e0258217027b 0xf5c1e887f10689 0x3ec02586c102be) (w 0x12fc0ed896a8097 0x1d044ca823281f7 0x6760e9837c82bf 0x6ec17186e3034d)) (q (w 0x12fc0e9816b12b2 0x8cc07d8910834f 0x8cc1cc83ab0d06 0x12c0af825d034e) (w 0x5fc10482e281f7 0x12cc11981d302d6 0x8140f9415f87aa 0x12fc48681db03b2))) (q (q (w 0x12c0af83d5132a 0xa7417140fb81f6 0xfe40e9816b02fe 0x3ee02583b701f6) (w 0x57e108830309e1 0x5fe332819d0d59 0x3ee0bf81ab01f5 0x5ac3bd81010435)) (q (w 0x3ee25f80fb0062 0x9e4025812904c9 0x128423182ec8253 0x61c0c78439042e) (w 0x8cc25f812902d7 0x9fa094c49311c2 0x8cc25f812902d6 0x8cc227849311c2)))) (q (q (q (w 0x4a624988e10096 0x3c607d80f1076d 0x12244ed41298252 0x263a0b5c1fd0fbe) (w 0x76413f417f82e6 0x69e1b3866e833b 0x11240d3816d0489 0x188c33a816c834f)) (q (w 0x73c0e283b7034e 0x22c085416d8386 0x22e03483af0e1a 0x4e13d82590025) (w 0x124c46181df0849 0x61c30341a7842e 0x4dc33f41bb84fe 0x259c1db87bb00fa))) (q (q (w 0x26bc0a08264838f 0x181c0dd895b031e 0x19643be81c704f6 0xedc03e87bb0cfe) (w 0x9fa0a0c15512ce 0x1f433f8141026e 0x5064b383b70f76 0x5040a487ff0bb1)) (q (w 0xedc03e87bb0cfe 0x6ee3db814192ce 0x50409b87150bb1 0x1f433f41c78376) (w 0x6ee1db81bb038e 0x5040dd81db06a9 0x5041d481288283 0x1f43dd867e8253)))))) (q (q (q (q (q (w 0x5061db81290096 0x1df40a0821f1301 0x12e094804b02aa 0x50602583a902a9) (w 0x4a0d0c1a1042d 0x4a40a0804b026e 0x9c01283a08097 0x9e4c7874e804b)) (q (w 0x54c0ab828f0fbd 0x2364cd808d0253 0xabc04784130fbd 0x1762047c7d5001a) (w 0x50626084471316 0x6ee21f83ff12a1 0x4320e3c1d709f1 0xeb41b4406580ca))) (q (q (w 0x9e01382ea839f 0x11c2068c3ad01a1 0x11d423241df81a6 0x87e1d68276840b) (w 0xe32113c3af0e19 0x31422d422d854a 0x496092830a8467 0x192046c5130119)) (q (w 0xf4407c4065875e 0x10e0b4804281f3 0xcd20b4c377049d 0xebc473416182c2) (w 0xf741f2405b80b6 0x5cc1f184470436 0xd9c24e423587f6 0x91602e82f8847b)))) (q (q (q (w 0x11aa126c447115d 0x3c40aa40db81b6 0x3c41d2815481e3 0x3c609b80f0849f) (w 0xfe212cc33101f9 0x12c12c80f10e2a 0x12c17880a884b3 0x9643ff84bf049e)) (q (w 0x12a054c15501e2 0x113c054404b91a2 0xc601880a881e3 0x118c11a40f181e2) (w 0x10e410b818f0942 0x2a4018827f030e 0x5cc0184155826e 0x5dc0a481ea849f))) (q (q (w 0x2a40d08013030e 0x3c2009c15501e2 0x4e0aa80131296 0xedc03e866511d9) (w 0x259a078c24f0026 0x3c600980f101f6 0x1ac207dc1a70151 0xedc03e80fb0096)) (q (w 0x240c1aa40138026 0x124c47082170026 0x3c400680110152 0x124c47089728027) (w 0x3c400680050152 0xc2009c01302e6 0x4c0ba801303c2 0x115c31840138152))))) (q (q (q (q (w 0x12e23b83da8063 0x15a03ec26101e9 0x18f202bc1d5097e 0x2a63b885af04aa) (w 0x154a078c1791165 0x49c1ce40f583ae 0x105c0c9841e81f7 0x16c26f8428824f)) (q (w 0x8202dc3af0542 0x15da001c0030026 0x6042de8649022e 0x144c0d2899a8293) (w 0x6061d483ba82ab 0x64e328893b03d1 0x3e435f848b0d29 0x4c37840f98e4a))) (q (q (w 0x69e2458002834b 0x7a62db82490c85 0x19d20f5c1990d09 0xf2c2b3424f890e) (w 0x9660b981a084ab 0xa12dc24f0cb9 0x7ee0fd83ef0342 0x16942c0809d0d69)) (q (w 0x19d408981170236 0xf1404842618d82 0x166408d858c8123 0x44c2de42658b0a) (w 0x9de45387b884eb 0x24a213cc4850ca5 0xd04164429d8882 0xf623a803d0e96)))) (q (q (q (w 0xa9645688690555 0xabe02a80a50209 0x32c1d689c10fe5 0x2761d4809c8567) (w 0x18ec363845f0a61 0xb2624780208587 0x263c10742cf841a 0x112417e420f829e)) (q (w 0x55c03188b285a3 0x4ac1d4810885b7 0xb8e09a837885c3 0x372176c13112f5) (w 0x2461e280910f2e 0x1dbc0dc805d11d9 0x37633a82cf0c46 0x374167836b0c45))) (q (q (w 0x1cd206ec45f032a 0x51c4ae41b9872a 0xbe6009875c85ef 0x1842e981ff1301) (w 0xbe400985ef00ce 0x260407a835480c3 0x19e00985ef0c96 0x1eaa07ac3831309)) (q (w 0x15ac030864300ce 0x4c48e40618026 0x19c1d4847c80cf 0x145c46683070c86) (w 0xcac0c7876d1302 0x15ac320864f03de 0x5dc03081bf0ede 0x19e00985ef0892)))))))) (q (q (q (q (q (q (q (w 0x6fc03381d71231 0x17bc224817700c2 0x75448c40618026 0xd5403080130bde) (w 0x152a030c0130bde 0x30c2d840678882 0xe3c19286f283df 0xa7614e807283ff)) (q (w 0x54e06380c502a5 0x94217cc48f0b29 0x121c2d2817503c6 0x16542ce823f0b42) (w 0x16640498143075e 0xe744b884fe8287 0x8fc17c8588847f 0x9a41328143021e))) (q (q (w 0x123c4d840938126 0xf644d741438042 0x114211fc0730ec2 0xc1c12a42658752) (w 0x4c247861f0c22 0xe8a12ac0130042 0x16c1f082a70552 0x8e011806080b7)) (q (w 0x74c21240618e62 0xb5400c42698926 0xa9e1d8801f03fa 0x60c0fe82dd0031) (w 0x60e1538115021e 0x182153c0930b19 0x60c154c2a70242 0x9420c1c3b1003e)))) (q (q (q (w 0x47c2e9856b00ae 0x12fc15382450242 0x240413f42d58762 0x47c2c342dd897e) (w 0xb74122893500c6 0x43c25f896505aa 0x200c29142d58762 0xb76229806300ba)) (q (w 0x1bd2134c26904fd 0x190412280c909ae 0x46416e864b0292 0xec425f806d0246) (w 0x43c10082d504d2 0x5240ee822280db 0x3240de853d04a6 0xec405281030472))) (q (q (w 0x14c4894223821e 0x2c37a82450336 0x2e25f83af03fa 0x2c2bc8245002d) (w 0xebc03684530446 0xb541348019097e 0x2e08781830402 0x16400bc94f127d)) (q (w 0x21bc49e8027036e 0x12fc1d7810f019e 0xbac064800680a7 0x5e405281c10206) (w 0x14c4ed845302ae 0x43c25f8979048a 0x1e00587510762 0x43c003895304a1))))) (q (q (q (q (w 0xcfa003c00b0ea2 0x14e087882d033a 0x9040ee894f004d 0x15ac18180c901c2) (w 0x45408f86430b62 0x14c15383af0242 0x2c1d884bf000e 0xec400f82a8800f)) (q (w 0xcfc1998250804f 0xec400f8751105a 0x1e0058007004e 0x43c38a834d127d) (w 0x2e4b282510762 0x9e1d8801f075e 0x50c2d681690c11 0x123c00d88ab0e6e))) (q (q (w 0xebc4bc802703ee 0xedc00c84bf0026 0xaa41d8801f000e 0xaa2003c3b1003e) (w 0xec400540278762 0x123c0b3400b875e 0x6401380130016 0x76c0ec88868017)) (q (w 0x123c087801304fe 0x7740ba40278032 0x1844029c3030c3e 0x642478567075e) (w 0x1c01380610246 0x2c00384dd0762 0x12fc0ea8160800f 0x9e25e86268017)))) (q (q (q (w 0x1b6001816b0041 0x1ca070c3c500e5 0x11741e341438dea 0x5d6231807282cf) (w 0x1ca0bcc46100e5 0xc54039418388ea 0x6de0fe80728337 0x1ca0e0c47700e5)) (q (w 0x1fec03941d98fbe 0x776410807283b7 0x1ca0fbc3a100e5 0x209c03941fd845a) (w 0x88e2e580728403 0x1ca116c8ad00e5 0x120c03942398ec2 0x94642380728483))) (q (q (w 0x1ca129c98b00e5 0x11a403942699276 0xb564d780728553 0x1ca16ec70b00e5) (w 0x276c03942f98e96 0x5960b2807285fb 0xfba17fc44500e5 0x1044039430988ba)) (q (w 0xc3618b80728617 0x1ca187c4fb00e5 0x52c03943158f92 0x81610280728297) (w 0x1ca104c20900e5 0x5040394197832e 0xc5e22e83568283 0x1ca094c12900e5)))))) (q (q (q (q (q (w 0x234039431d8faa 0x23e0478072811b 0x1ca012c02500e5 0x11740fd404b8096) (w 0x2d605a807283f7 0x1ca0aac15500e5 0xa94039403d807a 0x2460488072854b)) (q (w 0x1ca0b5c16b00e5 0x19c039421d843a 0xc7e24b807280cf 0x1ca003c00700e5) (w 0x139431b406d80da 0xc9e2aa84ac80e7 0x193432181690b61 0xcc62ab84b082d3))) (q (q (w 0x4ea049c1210125 0xd7c399413b8a6a 0x16242b3892b1216 0x2742b340cd819a) (w 0xcd624580208667 0x22a219cc12b07e1 0xcfe090860b069a 0x11240ea8059037d)) (q (w 0x45430b434582de 0x186c28c87250b5a 0x111c09c43498c1e 0x187c1818611055a) (w 0x159c2d6825d04fa 0x48408f81150c16 0x1bc209cc349021e 0x444305856704ca)))) (q (q (q (w 0x185c1ca85ad0226 0x183c30d85890272 0x9761e588c28273 0x185c1d4839105ed) (w 0x186c12e85670232 0x185a132c1390c1e 0x186c08d81170666 0x99430541178c1e)) (q (w 0x182a132c139022e 0xe5430b81230832 0x38a13ec2650b5a 0x14d2156c2af00aa) (w 0x41403b82af808e 0x4140288144820b 0x146401682ad1116 0x40a0a2c61b0c1e))) (q (q (w 0x1640718077055e 0xb41ca8145003e 0x159c30d860f0a32 0x4e413285ad04fa) (w 0x14d405c402d821e 0x41402380e50173 0x15409d40e380ee 0x22a2071c0e300a2)) (q (w 0x1d429a41398056 0x1d602c81030016 0x1d444580571151 0x43c09c80e3003e) (w 0x1d6307861b013a 0x16b408b825d0c15 0x1cd430b407580ea 0x43c2d68115013b))))) (q (q (q (q (w 0x38e03a8589005a 0x182c090825f0c2d 0x1d42c4802d0832 0x48c04e407581c6) (w 0xb408784190c16 0x272071c0750ace 0x159c07185ad0232 0xb6087802d00ea)) (q (w 0x7a03ac10f0e69 0x1c4461409d833a 0x1ccc097810b010e 0x43c04e892b0a6a) (w 0x4642b381150b12 0x1e2038c5ad0c2e 0x1c402880490796 0x1d430b81190ace))) (q (q (w 0x602024c10f0b5a 0x4642c486170686 0x186c12e85670222 0x12602485ad0c1e) (w 0x45408c83530199 0xb40878617073e 0x952038c5ad0092 0x1241c0805b03ca)) (q (w 0x9fc038810f005a 0x5f43784049821e 0x43c307861b0092 0xefa024c0710752) (w 0x16e2c483a90e8e 0x1c402485670222 0x16a024c10f0b5a 0x46c30b810f0226)))) (q (q (q (w 0x1262d680490c16 0x41202dc10f0171 0x1dc023805b01ca 0x1cca023c049021e) (w 0x16a038c05100aa 0x1c202dc04700a2 0x124023805b0132 0x63405c40478272)) (q (w 0x43c4548711006e 0x48c45840378092 0x43c01b805b8c16 0x229a01bc0470ace) (w 0x182c091861702b2 0x159c024860f0c36 0xbda03ac037008e 0x1cf439940878726))) (q (q (w 0x43c04ec4991116 0x185c4428049024a 0x12401b8075010e 0x11c2b3861b0c1e) (w 0xdc073827a806f 0x12429a810f020e 0x14d408380e900b6 0xdc0238567021e)) (q (w 0x48c465405b8092 0x41c05980470ace 0x124063810f006e 0x22a40f0888c80eb) (w 0x16c03a860b04fe 0x18440238567021e 0x43c01b8099013a 0x254c45440378092))))))) (q (q (q (q (q (q (w 0x13bc0de4047821e 0x12fc30d800b037e 0x185c091856700b2 0xdc00f80470c16) (w 0x1bc2005c0370752 0x186c12f88a7068e 0x9fa01bc0490c1e 0x159c08e860b021e)) (q (w 0x139a023c00b0b12 0xef4379836d0662 0x1894087842300de 0x1872016c3a9005a) (w 0x18242f5802d1032 0x90c454825703a6 0x1241d4810f04f6 0x11c14c861f0386))) (q (q (w 0xdc2b3811d0c16 0xbea016c00b0b12 0x159a016c02d021e 0xb430b811f067e) (w 0x2e024800b0b12 0xea409582130de1 0x171a016c60f0c36 0x18c201bc65304c2)) (q (w 0x11e31385af0236 0x19042da81130b21 0x16e0f786468093 0x1be2e380c30d51) (w 0x236a03ac48b0031 0x48413a4087856e 0x2644ba86488133 0x24ac2e94099854e)))) (q (q (q (w 0x2760d581cb03a2 0x1ed2059c3230eb1 0x1d6405985d300a2 0x270c0e582f28167) (w 0x3361fe861e8173 0x582071c43b0479 0x114c2ef40e592be 0x8a2031c05d00c6)) (q (w 0xcd2073c2a307a6 0xf4407340e98026 0x40e02c87f681cf 0x41619b87d102bd) (w 0xebc073813d03f5 0x15ba073c335097e 0x4b449f410b860e 0x2a43d88654822b))) (q (q (w 0x46610a82fc822f 0x2a608b80a90c4d 0x163208bc3af0e7d 0x62c2c7859b058e) (w 0x84419d831b0642 0x47e0da82aa823b 0x802092c1b50681 0x6d4007412f836a)) (q (w 0x260da8008801f 0x1e6209cc1b510f1 0x6d4109413b836a 0x5160da82ea827b) (w 0x5820acc1b50f5d 0x6d40a5415f836a 0x53e0da814e8297 0xf205ac1b50169))))) (q (q (q (q (w 0x6d4152403d836a 0x5f60da820e82c3 0x9120c0c1b504ed 0x6d4072418b836a) (w 0xba4332803c81cb 0x196a01ec2dd04d2 0xc0c331419d891e 0x30c17085b2836b)) (q (w 0x121c33941bd8182 0x5ec15c811f0382 0xc2c41280430a02 0x110432d83a50502) (w 0x67430680e1061a 0x47c16588d88087 0x5ec14e82b9004a 0xc3422082810a02))) (q (q (w 0x960ce860d01c2 0x9416b87971309 0x38422080430336 0x5cc16b81268087) (w 0x5641bf82b9004a 0xa0422080e10086 0x1752012c19d0c1a 0x17cc24d404381ae)) (q (w 0x19dc42185b30cda 0xdb40ac8383070a 0x18fc1448281050a 0x19a40ce860d0026) (w 0x6dc166804283a3 0x19da021c19d0c1a 0x1b94210842303ba 0x150427681ad0002)))) (q (q (q (w 0x10c31481990816 0xa5414482850396 0x4c31f82970526 0x19a42f8819d0c1a) (w 0x5e425040438ce6 0x12d40be886d065e 0x494021866d07e6 0x74441784870ce6)) (q (w 0x6743068281004a 0xe944b3865b074a 0x10e2fa8656804b 0x19b402180250369) (w 0x121c32d4025909a 0x4963e880438ce6 0x12d4097854f0481 0x3840b0822d085a))) (q (q (w 0x49609280250502 0x9bc236855d064d 0x18a44d485f10496 0x10840be82530376) (w 0x4c31f8289096a 0x19a433b819d0c1a 0xb52092c043024a 0x10e092804307e6)) (q (w 0x49602181b50cd9 0x940b583df04a1 0x1304097c19d0c1a 0xc0c3a1866282f3) (w 0x4be09780430cda 0x5e409783af0cad 0x5e60f38656825f 0x1f8c21082690ced)))))) (q (q (q (q (q (w 0xa241428669039a 0x5e20d6c0430cda 0x6d6021866d036a 0x18a401281bd0cbd) (w 0x6b20ddc1b5025e 0x206409c813d04c6 0xc1c339856d026a 0xd6c28f8389090e)) (q (w 0x6d41d4865b0376 0x4c1438281050a 0x197c097819d0c1a 0x10c3368179004a) (w 0xf0c183856c8273 0x41c4b880ad0a02 0x16cc06083a90256 0x1474143835b0186))) (q (q (w 0x4e402682f50a2a 0xa0c021866d02f2 0x18a4012865f050a 0x4940ce860d025e) (w 0x122c32d402582f2 0xfdc2e94025804a 0xa021c23301f6 0x8ac0ee8653090e)) (q (w 0x100c0cc81690caa 0x90c0c9412585e2 0x4941b684cf0c8a 0x5a432a85b1058a) (w 0x49617884030332 0xea412f85e703fd 0x2c41ac864906da 0x150429f84ed0a42)))) (q (q (q (w 0xb14092842102b6 0xbc41a9805b0b62 0x2c61fd831680b7 0x5cc42a8175042d) (w 0x1ea092c8ab046a 0x2a097c02b00b2 0x640098139891e 0x2104189800a82b7)) (q (w 0x12fc03e830f063a 0x1f61d782d9021e 0x1f404482190271 0x40404c80190736) (w 0x154028815d01fe 0x43c29b802f00f6 0x12fc04b878105ce 0xaf416a815b0752))) (q (q (w 0x25c14d83a9012e 0xca442a402f8752 0x25a017c81b005e 0x129c25081c1010e) (w 0xea40178187031e 0x1640c4402f897e 0x43c25f82e703aa 0xbe017815b0752)) (q (w 0x12fc00f8063037d 0x2fc05e80850752 0x1ce42538191031e 0x1f6017810f093e) (w 0xd2c087812f003d 0x15ba042c02f00fa 0x21e33286410246 0x214043837d0271))))) (q (q (q (q (w 0x43c00f89530032 0x216017807d0696 0x2da043c0a70655 0x21c17f8019000e) (w 0x7c042818f05aa 0xbe017807d0696 0xebc0eb81d5127d 0x4b403d407d803e)) (q (w 0x12fc00b802b00b2 0x5e00f807d075e 0x5e00b834b1035 0x12fc0b983e907cd) (w 0x3341a7402b87f6 0x187423681c10956 0xfec0b084a10f22 0xdbc20685270aae))) (q (q (w 0x12fc30b860f0c4a 0x842478537066e 0xea400b802f024a 0xebc0154017863e) (w 0x103200bc81b002e 0x47435d814d0dc2 0xd541db89c305be 0x21740e1818502da)) (q (w 0xec4009820d10b6 0x412015c24b0456 0x14a41da802f875e 0x124c218802b0a12) (w 0xec4030800706de 0x3740a640078026 0x134410684a9000e 0x12bc1e78003090e)))) (q (q (q (w 0x155c25881a9030a 0x9c4139836f0a4e 0x8c049852d0a16 0x18da003c3b10026) (w 0x27c00387451352 0xdbc257846d0412 0xec400980230126 0x149c2ab852d0a16)) (q (w 0x5e00b814a800f 0xd4c003824b0e8a 0x1e1d880130046 0x1c0b5817f04a1) (w 0xbc19e400786a6 0x24c00383b50057 0xdbc1d880130046 0x9c40c2814c800f))) (q (q (w 0xbe28584d104e6 0x88a030c1770439 0xcb430f86990916 0x1f64c083b680f7) (w 0xb1a042c1470e0d 0xea41764025804a 0x2261d482e2810f 0x80a011c0130045)) (q (w 0x4c02140938026 0x24622080908087 0x2ba04bc3a90301 0xb4c126409f8026) (w 0x18f42758634815f 0x2ba05ec6270c6e 0x228c180405f80be 0x2c412c844e815f))))))))) (q (q (q (q (q (q (q (q (w 0x15ac08885b08163 0x16c32640bf86c6 0x1e40c6803280b7 0x2cc327403380ee) (w 0x12fc0c5804e80ef 0x164027407987ee 0x1e4297893d0e92 0x13a03cc0c905de)) (q (w 0x1ae2059c1070206 0x14bc1fb804f068a 0x14ba059c0b30142 0x2ce05980c7018a) (w 0x15425f80f1009d 0x1e405980051256 0x1334261811b0b82 0x1608783b10c9a))) (q (q (w 0x1600280130035 0x1ab200dc1e30295 0xcf419b881b0056 0x13e12383b68057) (w 0x2ea015c3a90055 0xdc401483b50486 0x1a7c162820b0b72 0xac04d80070d2e)) (q (w 0x6dc00986450d3a 0x1b434787d70006 0x6c27c40078612 0x1b3418285810a56) (w 0xebc11084870606 0x1e1d68309000e 0x1cea00dc38b0b79 0x48439d4007800e)))) (q (q (q (w 0xea437880070046 0x2c42ee40078392 0x8e2458021000e 0xa61f980e3094d) (w 0xeb40038023002d 0x8e0e3893e800f 0xae004814f124d 0xaa036c009124d)) (q (w 0x1bbc001402b897e 0x1e426e800680f3 0x39c00b8007003e 0x1bc4073819680f3) (w 0x5c003801f00f2 0x263c015401781ce 0x251a015c0170756 0x5bc0ea805700ce))) (q (q (w 0x1c00f80e7097e 0xac01180170756 0x5c1d58007003e 0x7641b083148047) (w 0xae07381570252 0x247c01580a30639 0x7c07381b701b6 0x1bc4015c017000e)) (q (w 0x123c44c40578046 0x1e6011802b0042 0x1c00f848f00a5 0x8c03c802b0042) (w 0x5c1d583b300ae 0x2dc011802b0042 0x1e011802b0042 0x1a00bc1c5005d))))) (q (q (q (q (w 0x7e2f380078752 0x6e2011c0071031 0x1c4b3402b827e 0x14e00384c0805f) (w 0xeda02bc2d1076d 0x7c20e402f805e 0xdc427140798c92 0x6e1c1801a8137)) (q (w 0x2d2051c0071055 0x21241b440b1863e 0x47c0cd804a8167 0x8ec0bd829d0572) (w 0xb5c0b082f90146 0x8d418681270596 0x224a025c44101c2 0x2522051c01f091e))) (q (q (w 0x1c04240b5800e 0x1c0ac83bc810b 0x1f841a381588177 0x1aba05ac007016a) (w 0x1c0594005800a 0x22c05788ce8167 0x1c225822700d2 0x81404a80928117)) (q (w 0x30c25d40938472 0x1c540be40958b5a 0x60c1ec84a0815f 0x24e00384c10126) (w 0x1c2f380131125 0xd92061c1e7059e 0x1c08640cd800e 0x376003810681b7)))) (q (q (q (w 0x1d22071c0070211 0x1c2e740e7800e 0x3fe003887481e3 0xa82080c0071255) (w 0x1c4964103800e 0x41e0038976820b 0x8da084c0070279 0x1c1fb410d800e)) (q (w 0x46e003839c8223 0x25ea08ec0070f85 0x1c119411f800e 0x49600388f08247) (w 0xde2093c00708f5 0x1c06c4129800e 0x4b6003814081b3 0x3ea097c00708dd))) (q (q (w 0x1c43f40fb800e 0xde00380368273 0x10a04ec0070139 0xd1c05d4007800e) (w 0x154435140438852 0x27a05dc6c90b82 0x196204fc4c509b6 0x6ac035410b8216)) (q (w 0x17602e83b680d7 0xeda02cc059076d 0x67c1db406980d2 0x5060d588d8827b) (w 0xeda0a3c97f076d 0x6ac0d1414b885e 0x53e17f83b6829b 0xc3a0adc1ab1069)))))) (q (q (q (q (q (w 0xac41db415d8356 0x4a609483b682c3 0x3620afc15f076d 0x4bc1db40d98356) (w 0x5560d58154825f 0xeda0b4c1ab0585 0x2241db416d85b6 0x39607283b68113)) (q (w 0xeda031c063076d 0x1841db416f919e 0x22e04583b680c3 0x1b2050c0a101b9) (w 0x49404f406d931e 0x30c09b80690116 0x183c05a888e80d3 0x18541bb80948117))) (q (q (w 0xb42d6804300d2 0x24c312860f010a 0x694057860901d2 0xb3c06181370046) (w 0x4c04540438026 0x1a438f861480d3 0x189421180430c22 0x8c30e80e90126)) (q (w 0x4dc0d280af0c3e 0xb3c304802d0b5a 0x282021c0130186 0x422034c149018a) (w 0x4ac0844085827e 0x24e021841c8117 0x2ca04fc4370299 0x27a050c2d701aa)))) (q (q (q (w 0x110405081410596 0xb9a04fc0e102ca 0x164087806300d2 0x177c08885bc80c7) (w 0x5c296406985ce 0x11c3908126802f 0xb3c00580430062 0x11e415a80008063)) (q (w 0x66405c837506e6 0x16ec2e084230f52 0x20a000c1cb0b92 0x6bc44084af0622) (w 0x24a023c6a30176 0x79c0b8408383ce 0x286053812e8127 0x2be0f381eb0c59))) (q (q (w 0xf3405781e90a71 0x2be0f380430c5a 0x2ce0f383030441 0x3840a783ed02bd) (w 0x2d61d3838703ce 0x39425287d3009d 0x12e403e8175028a 0x2b4493816d00ba)) (q (w 0xe9c03080b5044a 0x79c04980b3070e 0x2c4346404f834e 0x18b43408685004a) (w 0x14406d402583ce 0x69c011802480bb 0xc0c059804f0106 0x24fa027c0fd004b))))) (q (q (q (q (w 0x35402e406183ce 0x187c03d866f06f6 0x17603082cf004a 0x170c07d81110a21) (w 0x1b0c16f82c50136 0x18402e86a50046 0x1ec31b80430c9e 0x9430f81e70d0e)) (q (w 0x19a02ec02f059e 0x186070804b0232 0x13c0c1885503e5 0x23da033c025034e) (w 0x19c3678829002e 0x193c35d84e50b86 0x29c10886370086 0x174056806105be))) (q (q (w 0x187c337807b009e 0x940f381a7059e 0x144449f8111005e 0x187c03d805d015a) (w 0x5e0f382cf004a 0x6c16e40258e76 0x90c12582490d6e 0x12c3578199040e)) (q (w 0x1ab200dc6170cca 0x1352025c18310aa 0x13e0e5885d0f16 0x1abc027804b0d6d) (w 0x69c00d86a10046 0xb3c0f3867f0c62 0x1924358802f0396 0x6e0128043002e)))) (q (q (q (w 0x90c125803d0d6d 0x2ac03086af00fe 0xbc012801b015a 0x18c433286490d62) (w 0x10c0d380170c2e 0x246a00bc1e7059e 0xd7200dc1e70086 0x46c22a402583ce)) (q (w 0xf609a80d106be 0xacc0e7803f00d5 0x4ac1c280cb0fe6 0x191c040805a807f) (w 0x1ed4025c007007a 0x4e401d810c80b7 0x16a02ec131010e 0x10c313864304f2))) (q (q (w 0x5c01786f103ce 0x92401583b880b7 0x1b1c027807f0e5a 0xc110826d090e) (w 0x1d1437881e7007a 0x8c00b802f00b6 0xae07e81e705ca 0x10c12182dd0151)) (q (w 0x13e02180a901f2 0x16e0f382cf1121 0xa7c1a3815904bd 0x19e14f801680c3) (w 0x1b2203ec0950c29 0x403e807f008e 0x141427b871b0aae 0x2f401389c30a06))))))) (q (q (q (q (q (q (w 0x97c027836d01f2 0x20403383470006 0x10c042802f00c2 0xac24981e7059e) (w 0x16c013c1a7002e 0x9403f843280b7 0x16c033c0810036 0xce40f382f90152)) (q (w 0x69c00b802b005e 0x9aa02dc0270086 0x18442b3809f1362 0x79c16780430c16) (w 0xd1c027802f004e 0xac0d3833900b6 0xd1c0278067002e 0x79c19c802f00b6))) (q (q (w 0x9c0d380170056 0x16b44d884e0809f 0x182401686110ace 0x79c16780430c16) (w 0x5c045802a80b7 0x4023800280cf 0x155c012815100fe 0x140c28284f70e36)) (q (w 0x19c05480af1386 0x124c16782f90036 0xbc02d8043064a 0x69c02780810056) (w 0x1fa033c017004e 0x18b4342868d0496 0x11c000407d83ce 0x155c012815100fe)))) (q (q (q (w 0x140c28284f70e36 0x1f404b80a91386 0xd1c001801b0162 0x204017805b00ce) (w 0x10c0d38027009e 0xac2498017059e 0x133c1b687348003 0x1b0c25c8199058a)) (q (w 0x1441e180810082 0x1cc2e186a50a22 0x4d404280610236 0x1ec31b802b0086) (w 0x187c0f38687002e 0x1b200dc2cf0002 0x79c1c383a702c2 0x430f80170056))) (q (q (w 0x22c0394025859e 0x9404082df04d6 0x193c343801b0afa 0x79c021802b0002) (w 0x5e12d8001802e 0x6e102824b0cf1 0x8c335848b00fe 0x19bc02b80170006)) (q (w 0xa2c30786410c56 0x10c0008291051e 0x54c04c4001859e 0x18c05081290972) (w 0x1152001c10f0236 0x200bc1230222 0xdc054402580ea 0x139c38e8231090e))))) (q (q (q (q (w 0x24400281990366 0x4140688163004a 0x304026803b08aa 0xc04c811f0272) (w 0x5c00c80430062 0x4005810f0236 0x4f40b74003859e 0x2241d38059028e)) (q (w 0xa002c3870296 0x17400140278102 0xae16780010016 0x10c313804b0c85) (w 0x432018c00503ce 0x7f41a882bf1002 0x264c0b44037853e 0x121c110872d00de))) (q (q (w 0x124426580370152 0x9c012802b0062 0x5c001803d000a 0x43c0f380430236) (w 0xb3c000800b0032 0xc0f382e48007 0xec22a400381fa 0x1608f8139020e)) (q (w 0x48c003812100d1 0x14153809901be 0x432003c10f0236 0x5241738127018e) (w 0x2c0878043000e 0xb042504007859e 0x60c0818032804b 0x14408e8039004a)))) (q (q (q (w 0x424030810708aa 0x43c03a811b000a 0xc00382cf0016 0x42400340058002) (w 0x96000810f0006 0x941b180bf0b19 0xc003800508e6 0xe000810f0086)) (q (w 0x4001824f0031 0x8bc245801a800b 0x7c40d884e70e3a 0x864060804d02c6) (w 0x47c09c809d0436 0xa3c14880a70142 0x1e32080150022 0x4606583850199))) (q (q (w 0x66426a88eb0a81 0x20433c866b0496 0x15c0e5848b040a 0xa3c14880110cc2) (w 0x199432c828d0516 0x1400385910242 0x18ac33781e70216 0x43c00c82cf0016)) (q (w 0xc00080430c82 0x42c00280070092 0x2c001862b0cde 0x10c000810f0032) (w 0x600f81e7059e 0xa9c08d811109a5 0x5a001c10f05ce 0x50c000400581f6)))))) (q (q (q (q (q (w 0x4606b8000800f 0x200ac0d30001 0x33c00040178192 0x6e0db80008033) (w 0x2012c0e70001 0x764000402781e2 0xc60ed80008057 0x2019c1f70001)) (q (w 0x22dc00040379176 0xee49180008073 0x201ec2510001 0x77c00040418552) (w 0x11e0fa80008087 0x2024c15d0001 0x87c000404b862a 0x13e06c8000809b))) (q (q (w 0x2028c12d0001 0xc7400040578342 0x16e046800080b3 0x202ec4350001) (w 0x5540004063811e 0x1a60b5800080cf 0x2036c9070001 0xc04c4001822e)) (q (w 0x15e0b980568007 0x11344de848b11e5 0xc03b406f83ce 0x43c07180ff023e) (w 0x1be00f806e8007 0x36a02ac05501c5 0x3da035c13500d6 0x59c014c0290916)))) (q (q (q (w 0x3ac1e1830900e7 0x1aa03ac06f0046 0x1d400680ff0156 0x36037802f066a) (w 0x34035c76500dd 0x15609a8054801b 0x19402a802300e5 0x3419a8309015a)) (q (w 0x44c2c3400d80de 0x6400a80430076 0xcd408d80ea8077 0x6400a806f026a) (w 0x8c0b38029001a 0x1ffc004400d8612 0x36035800c8013 0x1ed200cc0a30041))) (q (q (w 0xbe41a380f904be 0xa6006864f0c86 0x6c036843d00b1 0x340584043801a) (w 0x6c008804680ab 0xf61ef803c80d7 0x1dc01c806b00d2 0x343a180630052)) (q (w 0x1e401a87430876 0x18446340298e62 0x64164801f0c22 0x97c44740358de2) (w 0x3417c834701f2 0x3bc31240398c3e 0x16b430f86150072 0x2c308861d005a))))) (q (q (q (q (w 0xbc01180290592 0x1bc400f8019006a 0x1540fc873a8017 0x99c006801980a2) (w 0x56c02680e301da 0x1b402e8031008a 0x6c01780110086 0x2a016c00d0016)) (q (w 0x2a00cc00d0032 0x15c00740318276 0x11c00281ec801f 0x12c0ca826b001e) (w 0x16c0798243002a 0x640348031015a 0x2c028801b0052 0x16016802f001a))) (q (q (w 0x1404c80170005 0x8fa001c01f0016 0x11407a40058036 0x6c008804300da) (w 0x654135400f801a 0x97c00a804b03da 0x10401983c901e6 0x3c034831907be)) (q (w 0x7f40338243000a 0xa402980630046 0xbc006800b00a2 0xfc13340058006) (w 0x44021805d0786 0x3e017800d0036 0x3c034803d0e85 0xc005800d000a)))) (q (q (q (w 0x12c0ad80e28007 0xd8a002c00d005e 0x1400b803b0236 0x7c001810f0046) (w 0xe0f380290016 0x122002c1330011 0x143426288e9003a 0xc009800d005e)) (q (w 0x7c22388a08013 0xc009861700a6 0x14447400b859e 0x187c3088009006e) (w 0xb3c00f80230eca 0xe00580030026 0x9a002c0a500c9 0x374052848f0606))) (q (q (w 0x45401080110006 0x13c0108003016e 0x140244009805e 0x8415d800900be) (w 0xc006802f0022 0x1c407140058046 0x94080848f006e 0x26010893f0006)) (q (w 0x1264003815705f9 0xc01280090002 0xc08a8005001a 0xa000c01f03ce) (w 0x6378800109e6 0x3400080a700b1 0xe14880018006 0xaa002c28f0001)))))))) (q (w 0x4167860f001a 0x50006 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h40 h59 h79 h86 h90 h92 h95 h107 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2574829 := ⟨⟨⟨⟨⟨(R u1 Z11 1),Z1280,Z2699,Z4030⟩,⟨(R u1 Z424 1),Z1659,(R Z3016 u90 90),Z4106⟩,⟨(R u79 Z768 79),Z2010,Z3613,(R u79 Z768 79)⟩,⟨(R u18 Z972 18),Z2357,Z3916,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1401,Z2753,Z4047⟩,⟨(R u79 Z539 79),(R u98 Z1736 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4124⟩,⟨Z796,(R u98 Z2145 98),Z3739,Z796⟩,⟨Z1069,Z2379,Z3936,Z1069⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1499 u95 95) u125 125),(R u127 (R u115 Z2843 115) 127),Z4066⟩,⟨Z618,(R u98 Z1841 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4150⟩,⟨Z819,Z2261,Z3809,Z819⟩,⟨(R Z1181 u95 95),Z2488,Z3956,(R Z1181 u95 95)⟩⟩,⟨⟨Z342,(R (R Z1548 u86 86) u90 90),Z2946,Z4084⟩,⟨Z694,(R u40 (R u34 Z1917 34) 40),Z3500,Z694⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90),Z2315,Z3896,(R (R (R u82 (R Z916 u66 66) 82) u86 86) u90 90)⟩,⟨Z1226,(R (R u115 Z2641 115) u123 123),Z4008,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1290 18),(R (R Z2724 u55 55) u61 61),Z4034⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1669 1) 34),(R u63 (R u59 Z3025 59) 63),Z4111⟩,⟨(R (R u79 Z774 79) u95 95),(R u40 Z2025 40),Z3618,(R (R u79 Z774 79) u95 95)⟩,⟨(R u82 Z999 82),Z2363,Z3923,(R u82 Z999 82)⟩⟩,⟨⟨Z175,Z1418,Z2779,Z4051⟩,⟨Z546,(R u98 Z1742 98),Z3177,Z4131⟩,⟨(R u79 Z806 79),(R u98 Z2157 98),Z3762,(R u79 Z806 79)⟩,⟨(R u18 Z1089 18),(R u127 (R u79 Z2418 79) 127),Z3942,(R u18 Z1089 18)⟩⟩,⟨⟨Z277,Z1503,(R u127 (R u115 Z2850 115) 127),Z4070⟩,⟨(R u79 Z647 79),Z1881,Z3327,Z4161⟩,⟨Z823,Z2267,Z3830,Z823⟩,⟨Z1190,(R u34 (R u18 Z2551 18) 34),Z3960,Z1190⟩⟩,⟨⟨(R u79 Z346 79),Z1606,(R (R Z2961 u123 123) u125 125),Z4093⟩,⟨Z704,(R u98 Z1948 98),Z3540,Z704⟩,⟨(R Z941 u51 51),(R Z2326 u125 125),Z3902,(R Z941 u51 51)⟩,⟨(R Z1230 u86 86),(R (R u115 Z2646 115) u123 123),Z4016,(R Z1230 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u59 Z1350 59),Z2736,Z4038⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1695 65) 98),(R u59 (R Z3042 u51 51) 59),(R Z4115 u107 107)⟩,⟨Z788,Z2065,Z3639,Z788⟩,⟨(R u82 Z1012 82),Z2369,Z3927,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1471 u31 31) u61 61),Z2793,Z4056⟩,⟨Z565,(R Z1794 u107 107),(R (R Z3201 u61 61) u64 64),Z4137⟩,⟨(R u79 Z810 79),(R u98 Z2163 98),Z3773,(R u79 Z810 79)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2435,Z3946,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u79 Z328 79),Z1512,Z2898,Z4076⟩,⟨(R u79 Z657 79),Z1892,Z3339,Z4165⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2273 u107 107),Z3866,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1202,(R u98 (R u82 Z2577 82) 98),Z3986,Z1202⟩⟩,⟨⟨Z385,(R (R Z1629 u31 31) u64 64),Z2978,Z4098⟩,⟨Z718,Z1958,Z3560,Z718⟩,⟨Z951,Z2333,Z3906,Z951⟩,⟨Z1235,(R Z2671 u51 51),Z4020,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1390 u92 92) u95 95) u123 123),(R Z2748 u125 125),Z4042⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),(R u59 Z3080 59),(R Z4120 u107 107)⟩,⟨Z792,(R Z2112 u107 107),Z3697,Z792⟩,⟨Z1038,Z2375,Z3931,Z1038⟩⟩,⟨⟨(R u65 Z225 65),Z1490,(R u127 Z2834 127),Z4062⟩,⟨(R Z612 u92 92),(R u98 Z1828 98),(R (R Z3225 u125 125) u128 128),Z4144⟩,⟨Z814,Z2229,Z3801,Z814⟩,⟨Z1161,(R (R Z2482 u104 104) u128 128),(R Z3950 u107 107),Z1161⟩⟩,⟨⟨(R u79 Z334 79),Z1530,(R (R Z2910 u104 104) u128 128),Z4080⟩,⟨Z663,Z1900,Z3489,Z663⟩,⟨(R u18 Z891 18),(R (R Z2300 u47 47) u61 61),Z3875,(R u18 Z891 18)⟩,⟨Z1216,(R u115 Z2621 115),Z3994,Z1216⟩⟩,⟨⟨(R Z403 u104 104),(R (R (R Z1654 u92 92) u95 95) u128 128),Z2997,Z4102⟩,⟨(R u79 Z751 79),(R Z2006 u104 104),Z3591,(R u79 Z751 79)⟩,⟨(R u115 Z962 115),Z2341,Z3911,(R u115 Z962 115)⟩,⟨Z1259,(R u115 Z2681 115),Z4024,Z1259⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1282 u90 90),Z2700,Z4031⟩,⟨(R u1 Z426 1),(R u34 (R u1 Z1663 1) 34),(R Z3017 u90 90),Z4107⟩,⟨(R (R u79 Z771 79) u95 95),(R u40 Z2019 40),Z3614,(R (R u79 Z771 79) u95 95)⟩,⟨(R u18 Z974 18),Z2358,Z3917,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1407,Z2755,Z4048⟩,⟨Z541,(R u98 Z1737 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4128⟩,⟨Z797,(R u98 Z2148 98),Z3756,Z797⟩,⟨(R Z1070 u86 86),Z2380,Z3937,(R Z1070 u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1500,(R u127 Z2846 127),Z4067⟩,⟨Z628,Z1852,Z3317,Z4158⟩,⟨Z820,Z2262,Z3817,Z820⟩,⟨Z1182,(R Z2512 u51 51),Z3957,Z1182⟩⟩,⟨⟨(R u79 Z343 79),(R Z1549 u90 90),Z2947,Z4085⟩,⟨Z701,(R u34 Z1922 34),Z3505,Z701⟩,⟨Z917,(R Z2323 u125 125),Z3899,Z917⟩,⟨Z1227,(R (R u115 Z2642 115) u123 123),Z4010,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u18 Z1297 18),(R (R Z2726 u55 55) u61 61),Z4035⟩,⟨(R u65 Z443 65),(R u98 (R u65 Z1689 65) 98),(R u63 (R u59 Z3030 59) 63),Z4112⟩,⟨(R (R u79 Z775 79) u95 95),(R u40 Z2028 40),Z3619,(R (R u79 Z775 79) u95 95)⟩,⟨(R u82 Z1000 82),Z2365,Z3924,(R u82 Z1000 82)⟩⟩,⟨⟨Z184,Z1447,Z2781,Z4052⟩,⟨(R u79 Z550 79),(R u98 (R Z1745 u66 66) 98),(R (R Z3198 u61 61) u64 64),Z4132⟩,⟨(R u79 Z807 79),(R u98 Z2158 98),Z3763,(R u79 Z807 79)⟩,⟨Z1129,(R u127 Z2422 127),Z3943,Z1129⟩⟩,⟨⟨Z288,Z1504,(R u127 Z2852 127),Z4072⟩,⟨(R u79 Z648 79),Z1886,Z3328,Z4162⟩,⟨(R u18 (R u1 Z833 1) 18),Z2268,Z3848,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1191,(R u34 (R u18 Z2557 18) 34),Z3982,Z1191⟩⟩,⟨⟨Z349,Z1620,(R (R Z2964 u123 123) u125 125),Z4094⟩,⟨Z706,(R u98 Z1949 98),Z3542,Z706⟩,⟨Z948,(R Z2328 u125 125),Z3903,Z948⟩,⟨(R Z1231 u86 86),Z2647,Z4017,(R Z1231 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u59 Z1356 59),Z2739,(R Z4039 u107 107)⟩,⟨(R u65 Z450 65),(R u34 Z1714 34),Z3071,(R Z4116 u107 107)⟩,⟨Z789,Z2088,Z3661,Z789⟩,⟨(R Z1021 u92 92),Z2370,Z3928,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1473 u31 31) u61 61),(R Z2802 u86 86),Z4058⟩,⟨Z595,(R u40 (R u34 Z1810 34) 40),Z3221,Z4138⟩,⟨(R u79 Z811 79),(R u59 Z2173 59),Z3774,(R u79 Z811 79)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u40 Z2450 40),Z3947,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z329,Z1514,(R (R Z2906 u104 104) u128 128),Z4077⟩,⟨(R u79 Z658 79),Z1893,Z3341,Z4166⟩,⟨(R u82 (R u65 Z862 65) 82),Z2276,Z3868,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1213,(R u98 (R u82 Z2583 82) 98),Z3988,Z1213⟩⟩,⟨⟨Z387,(R (R Z1630 u31 31) u64 64),Z2989,Z4099⟩,⟨Z719,(R u40 Z1962 40),Z3561,Z719⟩,⟨(R u115 Z952 115),Z2335,(R Z3907 u107 107),(R u115 Z952 115)⟩,⟨Z1236,(R u115 Z2678 115),Z4021,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z2750 u125 125),Z4043⟩,⟨Z498,(R u98 Z1730 98),(R u59 Z3081 59),(R Z4121 u107 107)⟩,⟨Z793,(R Z2114 u107 107),Z3733,Z793⟩,⟨Z1063,Z2376,Z3932,Z1063⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1495 u95 95) u125 125),(R u127 (R u115 Z2837 115) 127),Z4063⟩,⟨(R Z614 u92 92),(R u98 Z1829 98),(R (R Z3226 u125 125) u128 128),Z4145⟩,⟨Z815,Z2230,Z3803,Z815⟩,⟨(R Z1177 u95 95),(R Z2484 u128 128),Z3951,(R Z1177 u95 95)⟩⟩,⟨⟨(R u79 Z335 79),Z1536,(R (R Z2911 u104 104) u128 128),(R Z4081 u107 107)⟩,⟨Z664,Z1901,Z3495,Z664⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2302 u47 47) u61 61),Z3878,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1217,(R u115 Z2623 115),(R Z3995 u107 107),Z1217⟩⟩,⟨⟨(R Z404 u104 104),(R (R (R Z1655 u92 92) u95 95) u128 128),Z3003,(R Z4103 u107 107)⟩,⟨(R u79 Z754 79),(R Z2007 u104 104),Z3594,(R u79 Z754 79)⟩,⟨(R u115 Z963 115),Z2343,Z3913,(R u115 Z963 115)⟩,⟨Z1273,(R u115 Z2682 115),Z4025,Z1273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1285 u90 90),(R (R Z2721 u55 55) u61 61),Z4032⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1666 1) 34),(R u63 (R u59 Z3019 59) 63),Z4109⟩,⟨(R u79 Z772 79),(R u40 Z2020 40),Z3615,(R u79 Z772 79)⟩,⟨(R u18 Z981 18),Z2359,Z3918,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z129 65),Z1412,Z2757,Z4049⟩,⟨(R u79 Z543 79),(R u98 Z1739 98),(R (R Z3121 u92 92) u123 123),Z4129⟩,⟨(R u79 Z804 79),(R u98 Z2151 98),Z3758,(R u79 Z804 79)⟩,⟨(R Z1072 u86 86),(R u127 Z2411 127),Z3938,(R Z1072 u86 86)⟩⟩,⟨⟨(R u65 Z239 65),Z1501,(R u127 Z2847 127),(R Z4068 u107 107)⟩,⟨(R u79 Z645 79),Z1866,Z3318,Z4159⟩,⟨Z821,Z2265,Z3826,Z821⟩,⟨Z1184,(R u115 Z2525 115),Z3958,Z1184⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1551 u86 86) u90 90),(R (R Z2959 u123 123) u125 125),Z4086⟩,⟨Z702,(R u98 Z1936 98),Z3536,Z702⟩,⟨Z922,Z2324,Z3900,Z922⟩,⟨Z1228,(R (R u115 Z2644 115) u123 123),Z4012,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,Z2730,Z4036⟩,⟨(R u65 Z446 65),(R u98 (R u65 Z1692 65) 98),(R u63 (R u59 Z3031 59) 63),Z4113⟩,⟨(R (R u79 Z776 79) u95 95),(R u40 Z2031 40),Z3632,(R (R u79 Z776 79) u95 95)⟩,⟨(R u82 Z1008 82),Z2367,Z3925,(R u82 Z1008 82)⟩⟩,⟨⟨Z185,(R (R Z1469 u31 31) u61 61),Z2782,Z4053⟩,⟨(R u79 Z555 79),(R u115 Z1778 115),(R (R Z3199 u61 61) u64 64),Z4134⟩,⟨(R u79 Z808 79),(R u98 Z2160 98),Z3764,(R u79 Z808 79)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u127 (R u79 Z2424 79) 127),Z3944,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1507,Z2859,Z4074⟩,⟨Z652,Z1887,Z3335,Z4163⟩,⟨(R u18 (R u1 Z838 1) 18),Z2269,Z3849,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1192,(R u34 (R u18 Z2560 18) 34),Z3983,Z1192⟩⟩,⟨⟨Z353,Z1623,Z2965,Z4095⟩,⟨Z713,(R u98 Z1950 98),Z3543,Z713⟩,⟨Z949,Z2329,Z3904,Z949⟩,⟨(R Z1232 u86 86),Z2664,Z4018,(R Z1232 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1381,Z2745,Z4040⟩,⟨(R u65 Z452 65),(R u34 Z1715 34),(R u59 Z3074 59),(R Z4117 u107 107)⟩,⟨Z790,Z2096,Z3682,Z790⟩,⟨Z1023,Z2371,(R Z3929 u107 107),Z1023⟩⟩,⟨⟨(R u1 Z205 1),Z1478,(R Z2804 u86 86),Z4060⟩,⟨Z596,(R u40 (R u34 Z1811 34) 40),Z3222,Z4139⟩,⟨(R u79 Z812 79),(R u59 Z2178 59),Z3793,(R u79 Z812 79)⟩,⟨Z1156,(R (R Z2458 u47 47) u64 64),Z3948,Z1156⟩⟩,⟨⟨(R u79 Z331 79),Z1516,(R Z2907 u128 128),Z4078⟩,⟨(R u79 Z659 79),Z1894,Z3456,Z4167⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2297 u47 47) u61 61),Z3873,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1214,(R u98 (R u82 Z2586 82) 98),Z3991,Z1214⟩⟩,⟨⟨Z400,(R (R Z1631 u31 31) u64 64),Z2992,Z4100⟩,⟨Z720,(R (R Z1984 u47 47) u55 55),Z3582,Z720⟩,⟨Z960,Z2337,Z3908,Z960⟩,⟨Z1247,(R u115 Z2679 115),Z4022,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1393 u95 95) u123 123),(R Z2751 u125 125),Z4045⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1732 98),Z3111,(R Z4122 u107 107)⟩,⟨Z794,(R u34 Z2125 34),Z3735,Z794⟩,⟨Z1064,Z2377,Z3933,Z1064⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1496 u95 95) u125 125),(R u127 Z2840 127),Z4064⟩,⟨(R Z616 u92 92),(R u98 Z1839 98),(R (R Z3227 u125 125) u128 128),Z4146⟩,⟨Z817,Z2233,Z3806,Z817⟩,⟨(R Z1179 u95 95),(R (R Z2485 u104 104) u128 128),Z3952,(R Z1179 u95 95)⟩⟩,⟨⟨(R u79 Z340 79),Z1542,Z2912,(R Z4082 u107 107)⟩,⟨Z669,(R u34 Z1910 34),Z3496,Z669⟩,⟨(R u82 Z901 82),Z2307,Z3881,(R u82 Z901 82)⟩,⟨Z1218,(R u115 Z2624 115),(R Z3996 u107 107),Z1218⟩⟩,⟨⟨(R Z405 u104 104),(R (R Z1656 u95 95) u128 128),(R Z3013 u90 90),Z4104⟩,⟨(R u79 Z757 79),(R Z2008 u104 104),Z3595,(R u79 Z757 79)⟩,⟨Z964,Z2345,Z3914,Z964⟩,⟨Z1274,Z2690,Z4027,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1286 u90 90),(R (R Z2722 u55 55) u61 61),Z4033⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1668 1) 34),(R u63 (R u59 Z3024 59) 63),Z4110⟩,⟨(R (R u79 Z773 79) u95 95),(R u40 Z2021 40),Z3617,(R (R u79 Z773 79) u95 95)⟩,⟨(R u82 Z997 82),Z2361,Z3921,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1413,Z2762,Z4050⟩,⟨(R u79 Z544 79),(R u98 Z1740 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4130⟩,⟨(R u79 Z805 79),(R u98 Z2154 98),Z3759,(R u79 Z805 79)⟩,⟨(R Z1074 u86 86),(R u127 Z2416 127),Z3939,(R Z1074 u86 86)⟩⟩,⟨⟨Z275,Z1502,(R u127 (R u115 Z2849 115) 127),Z4069⟩,⟨(R u79 Z646 79),Z1874,Z3325,Z4160⟩,⟨Z822,Z2266,Z3829,Z822⟩,⟨Z1189,Z2539,Z3959,Z1189⟩⟩,⟨⟨Z345,(R (R Z1552 u86 86) u90 90),(R (R Z2960 u123 123) u125 125),Z4090⟩,⟨Z703,(R u98 Z1937 98),Z3538,Z703⟩,⟨Z934,(R Z2325 u125 125),Z3901,Z934⟩,⟨(R Z1229 u86 86),(R (R u115 Z2645 115) u123 123),Z4014,(R Z1229 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u59 Z1345 59),Z2733,Z4037⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1694 65) 98),(R u63 (R u59 Z3037 59) 63),(R Z4114 u107 107)⟩,⟨Z777,Z2064,Z3633,Z777⟩,⟨(R u82 Z1009 82),Z2368,Z3926,(R u82 Z1009 82)⟩⟩,⟨⟨Z186,(R (R Z1470 u31 31) u61 61),Z2787,(R Z4054 u107 107)⟩,⟨(R Z562 u107 107),(R u115 Z1791 115),(R (R Z3200 u61 61) u64 64),Z4136⟩,⟨(R u79 Z809 79),(R u98 Z2161 98),Z3765,(R u79 Z809 79)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u127 (R u79 Z2428 79) 127),Z3945,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z310,Z1510,(R (R Z2881 u55 55) u64 64),Z4075⟩,⟨(R u79 Z656 79),Z1888,Z3337,Z4164⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2271 u107 107),Z3857,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1197,(R u34 (R u18 Z2561 18) 34),Z3984,Z1197⟩⟩,⟨⟨(R u40 Z362 40),(R (R Z1628 u31 31) u64 64),Z2977,Z4096⟩,⟨Z716,(R Z1955 u104 104),Z3553,Z716⟩,⟨(R u115 Z950 115),Z2332,Z3905,(R u115 Z950 115)⟩,⟨(R Z1234 u86 86),Z2665,Z4019,(R Z1234 u86 86)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z2747 u125 125),Z4041⟩,⟨Z471,(R u34 Z1716 34),(R u59 Z3075 59),(R Z4119 u107 107)⟩,⟨Z791,Z2109,Z3686,Z791⟩,⟨Z1032,Z2374,Z3930,Z1032⟩⟩,⟨⟨(R u65 Z221 65),Z1481,(R Z2805 u86 86),Z4061⟩,⟨Z598,(R u98 Z1827 98),(R (R Z3224 u125 125) u128 128),Z4140⟩,⟨(R u79 Z813 79),Z2223,Z3794,(R u79 Z813 79)⟩,⟨Z1158,Z2474,Z3949,Z1158⟩⟩,⟨⟨Z332,Z1529,(R (R Z2909 u104 104) u128 128),Z4079⟩,⟨(R u79 Z660 79),Z1898,Z3488,(R u79 Z660 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2299 u47 47) u61 61),Z3874,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1215,(R u98 (R u82 Z2587 82) 98),Z3992,Z1215⟩⟩,⟨⟨(R Z401 u104 104),Z1646,Z2994,Z4101⟩,⟨Z721,Z2002,Z3589,Z721⟩,⟨(R u115 Z961 115),Z2339,Z3909,(R u115 Z961 115)⟩,⟨Z1248,(R u115 Z2680 115),(R Z4023 u107 107),Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1400,(R Z2752 u125 125),Z4046⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1735 98),(R (R Z3118 u123 123) u128 128),(R Z4123 u107 107)⟩,⟨Z795,(R u34 Z2137 34),Z3738,Z795⟩,⟨Z1065,Z2378,Z3935,Z1065⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1497 u95 95) u125 125),(R u127 Z2841 127),Z4065⟩,⟨(R Z617 u92 92),(R u98 Z1840 98),(R u127 Z3260 127),Z4148⟩,⟨Z818,Z2242,Z3808,Z818⟩,⟨(R Z1180 u95 95),(R (R Z2486 u104 104) u128 128),Z3954,(R Z1180 u95 95)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1547 u86 86) u90 90),(R u59 Z2915 59),Z4083⟩,⟨Z671,(R u34 Z1911 34),Z3498,Z671⟩,⟨(R u82 Z909 82),Z2313,Z3895,(R u82 Z909 82)⟩,⟨Z1225,(R u115 Z2633 115),Z4000,Z1225⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z1657 u92 92) u95 95) u128 128),(R Z3015 u90 90),Z4105⟩,⟨(R u79 Z765 79),(R Z2009 u104 104),Z3596,(R u79 Z765 79)⟩,⟨Z970,Z2356,Z3915,Z970⟩,⟨Z1277,Z2691,Z4029,Z1277⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
