import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2076535 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136352327729216) (lf 548871) (lf 548871)) (lf 3154468903) (lf 16443449557) (lf 3424567)) (node (node (lf 25840603766799) (lf 138555109113976) (lf 25840603766799) (lf 25840603766799)) (lf 101167352135830) (lf 133606435250403) (lf 3457387)) (node (lf 10330573028832560988168) (lf 139100906021021) (lf 876647) (lf 10201251864)) (node (lf 15302230178) (lf 15772262603) (lf 1711436585126035516) (lf 1335397))) (node (node (node (lf 2617319431) (lf 16241942642) (lf 2617319431) (lf 2617319431)) (lf 35737416605713) (lf 53332287348761) (lf 3473729)) (node (lf 10035389090457605734408) (lf 66524816023577) (lf 6913024071) (lf 3342709)) (node (lf 50029859659795) (lf 106115490054320) (lf 1666395641519685682) (lf 105563585773596)) (node (lf 3825606697) (lf 14832771277) (lf 3482023) (lf 13087653934))) (node (node (node (lf 13356032135) (lf 1876058) (lf 13356032135) (lf 13356032135)) (lf 92484965266054652776169490) (lf 51133398212635) (lf 3244369)) (node (lf 10403111059) (lf 1414163272303001626) (lf 1117020816129425608) (lf 3383707)) (node (lf 10537361557) (lf 1679555) (lf 68727597867061) (lf 12214255646)) (node (lf 129205167055019) (lf 1513254010118275088) (lf 3490073) (lf 12214550582))) (node (node (node (lf 5033385995) (lf 15705350250) (lf 5033385995) (lf 5033385995)) (lf 3825639445) (lf 53332555702301) (lf 3244381)) (node (lf 30238650327059) (lf 68723839311931) (lf 129758144315562) (lf 15369109520)) (node (lf 12886179992) (lf 5973352521) (lf 1693419988130267192) (lf 11678277678)) (node (lf 7315365933) (lf 116562394103954) (lf 3260709) (lf 15369453626)))) (node (node (node (node (lf 1138823) (lf 737347) (lf 1138823) (lf 1138823)) (lf 97318524510375) (lf 9003002018649834406036) (lf 3277113)) (node (lf 96216999387275) (lf 35737953558581) (lf 827491) (lf 3162479)) (node (lf 14563877015) (lf 139100905906333) (lf 15906709713) (lf 15369175064)) (node (lf 88858040197222780681601030) (lf 5436448843) (lf 139104597278908) (lf 15704342563))) (node (node (node (lf 4764852231) (lf 16913031292) (lf 4764852231) (lf 4764852231)) (lf 11879702701) (lf 66526963769429) (lf 3178821)) (node (lf 1204243) (lf 136902151184567) (lf 128108608643239) (lf 3424633)) (node (lf 50031738707979) (lf 680003) (lf 133605898215603) (lf 10469720092)) (node (lf 7046897705) (lf 15906480269) (lf 3293449) (lf 11677769774))) (node (node (node (lf 9740205152083657170950) (lf 16643981402) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 133603213631667) (lf 1558296054712582170) (lf 3359063)) (node (lf 14161436819) (lf 103916399648923) (lf 7315742763) (lf 9663963152)) (node (lf 14832345237) (lf 1876169) (lf 139104933028083) (lf 1597470)) (node (lf 8633859947400709554314) (lf 14027399313) (lf 3391773) (lf 126456051843126))) (node (node (node (lf 11476787339) (lf 16644874360) (lf 11476787339) (lf 11476787339)) (lf 7852171285) (lf 139103053652125) (lf 3440993)) (node (lf 47830836371463) (lf 35738221977629) (lf 13429720636300764741676) (lf 136349106503696)) (node (lf 352291) (lf 5973286921) (lf 136905641238713) (lf 12483584058)) (node (lf 11611234445) (lf 7852433491) (lf 3309863) (lf 136351925076026)))) (node (node (node (node (lf 1204363) (lf 827459) (lf 1204363) (lf 1204363)) (lf 96768768688294) (lf 1540279456911376406) (lf 3473723)) (node (lf 11745222795) (lf 66524816023607) (lf 1876195) (lf 3482023)) (node (lf 7969822186296669536392) (lf 35738222010417) (lf 15839592656) (lf 136349643374616)) (node (lf 127005338427527) (lf 6241787981) (lf 3187075) (lf 16643981347))) (node (node (node (lf 9597689991) (lf 1876054) (lf 9597689991) (lf 9597689991)) (lf 12953460909) (lf 66526963769369) (lf 3293509)) (node (lf 1812127763) (lf 136352328261814) (lf 127558852591782) (lf 3187075)) (node (lf 102814874558603) (lf 1728707) (lf 1099011914909499570) (lf 126454307012636)) (node (lf 90068884478223274941366282) (lf 1712271) (lf 3375377) (lf 133052584837166))) (node (node (node (lf 109961364504713) (lf 15435874400) (lf 109961364504713) (lf 109961364504713)) (lf 1089973376620322978) (lf 53332555817037) (lf 3490135)) (node (lf 117108525703317) (lf 103366643826858) (lf 7181459499) (lf 102264245534736)) (node (lf 157232243359758) (lf 1026937276964864194) (lf 9298276040563618513108) (lf 827422)) (node (lf 3288703019) (lf 63228026200147) (lf 3408159) (lf 138550679928886))) (node (node (node (lf 13624500363) (lf 133056342933606) (lf 13624500363) (lf 13624500363)) (lf 1396146674501828646) (lf 1585320401323098192) (lf 3162467)) (node (lf 100615582834823) (lf 68723570810909) (lf 139104127639757) (lf 10200834072)) (node (lf 1400995) (lf 14564335817) (lf 136905573990584) (lf 1335363)) (node (lf 15906349229) (lf 5973385237) (lf 3457327) (lf 12885606464)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 1450033) (lf 66526426882133) (lf 3350935)) (node (lf 44533509398543) (lf 35737953542169) (lf 1892455) (lf 3506547)) (node (lf 32437673631771) (lf 175926222979120) (lf 1990771) (lf 10940022812)) (node (lf 1035923583015338118) (lf 6241755149) (lf 3293443) (lf 100067235512366))) (node (node (node (lf 11208351879) (lf 16643981398) (lf 11208351879) (lf 11208351879)) (lf 1466419) (lf 136354006204616) (lf 3342663)) (node (lf 5570256915) (lf 33539064487979) (lf 16712016103) (lf 3416479)) (node (lf 51131384569883) (lf 696387) (lf 66528306159701) (lf 138548935098396)) (node (lf 102815948431499) (lf 114362766901390) (lf 3293461) (lf 105565330604086))) (node (node (node (lf 2885787659) (lf 16912449632) (lf 2885787659) (lf 2885787659)) (lf 4094074931) (lf 68725718605853) (lf 3391835)) (node (lf 17044108140551) (lf 1548349) (lf 130307900334251) (lf 9664380944)) (node (lf 12953297049) (lf 15503777927) (lf 1135043461982748884) (lf 16241279006)) (node (lf 4094042157) (lf 102157552558725185994768402) (lf 3522847) (lf 12482953274))) (node (node (node (lf 918828891648401546) (lf 136355146301546) (lf 918828891648401546) (lf 918828891648401546)) (lf 101717107957927) (lf 193520556769360) (lf 3178857)) (node (lf 100065692762246) (lf 106115557187741) (lf 16980484269) (lf 102264782405656)) (node (lf 434221) (lf 1663051) (lf 68727329235005) (lf 737315)) (node (lf 3288719403) (lf 14564368595) (lf 3309875) (lf 15369502784))))) (node (node (node (node (node (lf 155659) (lf 138551351017536) (lf 155659) (lf 155659)) (lf 3154468879) (lf 14564368533) (lf 3506487)) (node (lf 25840603750411) (lf 101167352037526) (lf 8634112179769926238370) (lf 3244397)) (node (lf 10330573028832560971784) (lf 106115557073053) (lf 876591) (lf 10201284632)) (node (lf 1368103) (lf 129206375243915) (lf 139104664395965) (lf 1876131))) (node (node (node (lf 4764803079) (lf 16643981379) (lf 4764803079) (lf 4764803079)) (lf 35737416572945) (lf 66526426882121) (lf 3506497)) (node (lf 11879456905) (lf 66524279021593) (lf 6912794663) (lf 3252619)) (node (lf 32437673615371) (lf 1597507) (lf 1666395090623021106) (lf 10469531676)) (node (lf 3288670217) (lf 15906513101) (lf 3514795) (lf 11677646894))) (node (node (node (lf 7305658333200028598407) (lf 15435874394) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92487031301390908245950482) (lf 1558296054712647754) (lf 3162451)) (node (lf 12013723795) (lf 1414163272302936090) (lf 1925227) (lf 83572547584016)) (node (lf 12684861595) (lf 1745091) (lf 112434528969722038816768052) (lf 12482723870)) (node (lf 129204361715851) (lf 1712333) (lf 3522841) (lf 12214599734))) (node (node (node (lf 5033517067) (lf 16241279077) (lf 5033517067) (lf 5033517067)) (lf 7852204085) (lf 68725987057693) (lf 3318163)) (node (lf 47830836371475) (lf 68723570860085) (lf 129207784521898) (lf 126453501706256)) (node (lf 12886179984) (lf 7047094345) (lf 1693419988130136120) (lf 12214255651)) (node (lf 7315234829) (lf 1744981) (lf 3309861) (lf 126456320278586)))) (node (node (node (node (lf 1204359) (lf 1597530) (lf 1204359) (lf 1204359)) (lf 97318524510351) (lf 48934106587159) (lf 3359035)) (node (lf 9731956875) (lf 66524279136309) (lf 860261) (lf 3211631)) (node (lf 12416393365) (lf 1135011022429847708) (lf 15906709681) (lf 126454038577176)) (node (lf 88859811084653856798556166) (lf 6241755211) (lf 139104060407996) (lf 15704809578))) (node (node (node (lf 2617434119) (lf 737366) (lf 2617434119) (lf 2617434119)) (lf 12953460911) (lf 53332287332377) (lf 3195205)) (node (lf 1543675923) (lf 136901614297241) (lf 128108608413863) (lf 3449251)) (node (lf 85231410240267290920763402) (lf 811075) (lf 134156727894226) (lf 10469769244)) (node (lf 7046766601) (lf 1712331) (lf 3244301) (lf 15369355310))) (node (node (node (lf 84122371432583) (lf 16912449626) (lf 84122371432583) (lf 84122371432583)) (lf 133602945163411) (lf 1558295504352788506) (lf 3408215)) (node (lf 10182981059645284720658) (lf 103916399583387) (lf 59930565173323) (lf 10939924496)) (node (lf 14832607389) (lf 1745101) (lf 136905641320661) (lf 704542)) (node (lf 8633913990596238000266) (lf 1712273) (lf 3490077) (lf 128655075131446))) (node (node (node (lf 13624270987) (lf 16912449637) (lf 13624270987) (lf 13624270987)) (lf 1499191) (lf 121510263619740) (lf 3490145)) (node (lf 47832447049751) (lf 68723839311925) (lf 16980484331) (lf 138548129792016)) (node (lf 417827) (lf 7047028745) (lf 136904835801273) (lf 12885426211)) (node (lf 15906218155) (lf 5704933397) (lf 3244331) (lf 138550948364346)))) (node (node (node (node (lf 1335435) (lf 1597541) (lf 1335435) (lf 1335435)) (lf 96768768688270) (lf 1540278906820018198) (lf 3506491)) (node (lf 11745222791) (lf 31339772715033) (lf 1908965) (lf 3359091)) (node (lf 1269787) (lf 1441187618913452080) (lf 15839592624) (lf 138548666662936)) (node (lf 127005875298439) (lf 7315529805) (lf 3195139) (lf 16644333688))) (node (node (node (lf 11208302727) (lf 15435874390) (lf 11208302727) (lf 11208302727)) (lf 11879686289) (lf 103972048106303450790821912) (lf 3342661)) (node (lf 3422740499) (lf 136351858475160) (lf 127008761233574) (lf 3219847)) (node (lf 85772310036618) (lf 1859779) (lf 133605831098546) (lf 128653330300956)) (node (lf 102816082665643) (lf 1663175) (lf 3457297) (lf 136351119769646))) (node (node (node (lf 1138699) (lf 15704342624) (lf 1138699) (lf 1138699)) (lf 1089971177395601554) (lf 68725987057755) (lf 3539287)) (node (lf 116558702747794) (lf 103366643826842) (lf 7181262891) (lf 105562780467216)) (node (lf 157232243326990) (lf 1630279) (lf 1135043461982863588) (lf 1875998)) (node (lf 4094009387) (lf 63228026216531) (lf 3440927) (lf 105565599039546))) (node (node (node (lf 42333143965709) (lf 136354877866086) (lf 42333143965709) (lf 42333143965709)) (lf 1396146674501828630) (lf 1585320401323098192) (lf 3195235)) (node (lf 83573018345606) (lf 68723570745373) (lf 139104127639725) (lf 10939990040)) (node (lf 1466531) (lf 15638077641) (lf 136904768684216) (lf 1597603)) (node (lf 15906218125) (lf 7852499029) (lf 3522863) (lf 12885639232)))) (node (node (node (node (lf 873787397950750854) (lf 15704342595) (lf 873787397950750854) (lf 873787397950750854)) (lf 35737416622125) (lf 48934106603545) (lf 3375425)) (node (lf 10035244958226898321416) (lf 66524816023605) (lf 7047274595) (lf 3539315)) (node (lf 50029859676187) (lf 106115557171377) (lf 64329148424243) (lf 95667980976156)) (node (lf 1035927981061849222) (lf 7315496973) (lf 3326211) (lf 102266258800686))) (node (node (node (lf 13355835527) (lf 16912449622) (lf 13355835527) (lf 13355835527)) (lf 32439284424723) (lf 119311240331416) (lf 3162443)) (node (lf 5570453523) (lf 33539064487963) (lf 15638257865) (lf 3441021)) (node (lf 10478164998020038606868) (lf 630857) (lf 68727329415253) (lf 286750)) (node (lf 129205167038635) (lf 1712209) (lf 3326229) (lf 12214362166))) (node (node (node (lf 1812062219) (lf 15435874405) (lf 1812062219) (lf 1812062219)) (lf 3557187605) (lf 68725987057749) (lf 3440987)) (node (lf 30238650343447) (lf 35738222026805) (lf 129207851638955) (lf 9664413712)) (node (lf 12953297041) (lf 1035937878814244998) (lf 2039929) (lf 16643981342)) (node (lf 3288702989) (lf 102158438002440724053245970) (lf 3178789) (lf 12482986042))) (node (node (node (lf 1171471) (lf 138554169589866) (lf 1171471) (lf 1171471)) (lf 101717107957911) (lf 1859683) (lf 3211625)) (node (lf 1253401) (lf 139101174472891) (lf 15906480301) (lf 105563317338136)) (node (lf 10773348927599370633250) (lf 50032947060747) (lf 1711436585663037532) (lf 1335386)) (node (lf 26941189316623) (lf 14832804051) (lf 3326259) (lf 126456722931776))))) (node (node (node (node (node (lf 548875) (lf 704579) (lf 548875) (lf 548875)) (lf 3154436111) (lf 16443482325) (lf 3522871)) (node (lf 25840603750407) (lf 100617260679318) (lf 8929260084949279064226) (lf 3309933)) (node (lf 10268893333) (lf 139101174472877) (lf 843823) (lf 10201333784)) (node (lf 30239724199943) (lf 15772246155) (lf 139104597410012) (lf 15435874339))) (node (node (node (lf 1543626759) (lf 16644595832) (lf 1543626759) (lf 1543626759)) (lf 106114751783085) (lf 48934106505241) (lf 3522881)) (node (lf 14026940553) (lf 94300641436780481642561560) (lf 13208337187768711561254) (lf 3375481)) (node (lf 50029859659787) (lf 581699) (lf 134706483716307) (lf 13087506460)) (node (lf 7046832169) (lf 14027432077) (lf 3547567) (lf 11677679662))) (node (node (node (lf 22541666230281) (lf 15704342618) (lf 22541666230281) (lf 22541666230281)) (lf 92487031319405306755432466) (lf 12765561280206010400794) (lf 3277139)) (node (lf 12013756563) (lf 1414162721943142426) (lf 7315742819) (lf 85771570872336)) (node (lf 14832345243) (lf 1679561) (lf 112434676543674628493180980) (lf 12885426206)) (node (lf 129205167022219) (lf 14027432081) (lf 3244315) (lf 12214640694))) (node (node (node (lf 11476770955) (lf 16242221170) (lf 11476770955) (lf 11476770955)) (lf 4094074901) (lf 105181121531399715324264476) (lf 3375457)) (node (lf 47832446984211) (lf 68723570860077) (lf 1941613) (lf 128652524994576)) (node (lf 12886147216) (lf 5436416009) (lf 1693419987324829752) (lf 12215148598)) (node (lf 11879686315) (lf 5973385299) (lf 3326245) (lf 128655343566906)))) (node (node (node (node (lf 1335431) (lf 786499) (lf 1335431) (lf 1335431)) (lf 97318524477583) (lf 1540279456911474758) (lf 3391803)) (node (lf 9731956871) (lf 35737953558569) (lf 893029) (lf 3285391)) (node (lf 14563877013) (lf 1135012671898615964) (lf 15906513073) (lf 128653061865496)) (node (lf 100617059360903) (lf 7315497035) (lf 1139544861982818492) (lf 16241279011))) (node (node (node (lf 4764917767) (lf 786518) (lf 4764917767) (lf 4764917767)) (lf 11879702673) (lf 66526963769417) (lf 3227973)) (node (lf 1812111379) (lf 136902151184537) (lf 127558852821190) (lf 3506553)) (node (lf 85232590957988797898440714) (lf 1630403) (lf 134156727894194) (lf 10469810204)) (node (lf 1400875) (lf 1712327) (lf 3211535) (lf 126455514972206))) (node (node (node (lf 109960827576454) (lf 827488) (lf 109960827576454) (lf 109960827576454)) (lf 133603213598867) (lf 1810525) (lf 3424599)) (node (lf 10182981059645553156114) (lf 102816351084699) (lf 59930564976683) (lf 95667175669776)) (node (lf 8117414155484147122316) (lf 1876173) (lf 139104664576213) (lf 737310)) (node (lf 8633913991695749628042) (lf 1728595) (lf 3522845) (lf 133053121708086))) (node (node (node (lf 11476885643) (lf 16913309820) (lf 11476885643) (lf 11476885643)) (lf 31339772796951) (lf 138553297895580) (lf 3514795)) (node (lf 47832446984199) (lf 68723839311917) (lf 15906726093) (lf 85772107743256)) (node (lf 811043) (lf 14564270279) (lf 136905574121688) (lf 12886237248)) (node (lf 12685025453) (lf 6241853525) (lf 3309867) (lf 12885450816)))) (node (node (node (node (lf 1597579) (lf 1876163) (lf 1597579) (lf 1597579)) (lf 96768768655502) (lf 1777753) (lf 3522875)) (node (lf 783705509597364358) (lf 66524279136297) (lf 1941733) (lf 3391859)) (node (lf 17044376608787) (lf 175926223011896) (lf 15839396016) (lf 10469228572)) (node (lf 819750800901554310) (lf 5436448781) (lf 3227907) (lf 16912449571))) (node (node (node (lf 13355786375) (lf 15704342614) (lf 13355786375) (lf 13355786375)) (lf 12953460881) (lf 136903762026649) (lf 3162439)) (node (lf 5570224147) (lf 136352328261784) (lf 1908841) (lf 3375485)) (node (lf 102264984453258) (lf 598083) (lf 2007157) (lf 133051376877596)) (node (lf 96218878664843) (lf 1663119) (lf 3178773) (lf 138550143057966))) (node (node (node (lf 1006739467) (lf 16241279072) (lf 1006739467) (lf 1006739467)) (lf 1089973376418857106) (lf 53332555816989) (lf 3293529)) (node (lf 1237015) (lf 103366643761306) (lf 13355929156955920744490) (lf 9664225296)) (node (lf 1288046537603203086) (lf 12027736542807803314182) (lf 1117027414004498644) (lf 15435874334)) (node (lf 3020251149) (lf 50033618214931) (lf 3473695) (lf 12482797626))) (node (node (node (lf 9887797121270329483274) (lf 138553901154406) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1396146674501730326) (lf 193520556802136) (lf 3342691)) (node (lf 100065759912082) (lf 95509714816837451367415836) (lf 130307900154029) (lf 95667712540696)) (node (lf 1859747) (lf 15638143177) (lf 2072701) (lf 704547)) (node (lf 8707709976289488486540) (lf 6241820693) (lf 3162419) (lf 12885688384)))) (node (node (node (node (lf 1105927) (lf 15705071722) (lf 1105927) (lf 1105927)) (lf 35737416622121) (lf 53332287348809) (lf 3408193)) (node (lf 10035389090457605750796) (lf 35737953443865) (lf 7047274567) (lf 3178869)) (node (lf 50031738724379) (lf 12953559225) (lf 1666395641519816786) (lf 100066027552796)) (node (lf 3288670247) (lf 14832738507) (lf 3350935) (lf 105564793733166))) (node (node (node (lf 11208417415) (lf 786522) (lf 11208417415) (lf 11208417415)) (lf 63225878470707) (lf 51133398278219) (lf 3342667)) (node (lf 10403094675) (lf 11584825526706189451290) (lf 136904835915977) (lf 3506557)) (node (lf 10478164998020038606860) (lf 11953940565911115726914) (lf 68727329415221) (lf 1335326)) (node (lf 129204227498123) (lf 53331750395921) (lf 3375385) (lf 13087719478))) (node (node (node (lf 2885804043) (lf 15436914790) (lf 2885804043) (lf 2885804043)) (lf 7852171315) (lf 53332555767837) (lf 3490139)) (node (lf 47830836387863) (lf 35738222026797) (lf 129758144512202) (lf 9664462864)) (node (lf 12953264273) (lf 1646665) (lf 66528305946681) (lf 16912449566)) (node (lf 7315267629) (lf 102158438020455122562727954) (lf 3195173) (lf 12483035194))) (node (node (node (lf 17043571204107) (lf 136355683172466) (lf 17043571204107) (lf 17043571204107)) (lf 100617327796375) (lf 63229100089443) (lf 3309929)) (node (lf 48932092846103) (lf 103916399599773) (lf 139104127393965) (lf 10201096216)) (node (lf 1417379) (lf 58829979607051) (lf 1711436585663037500) (lf 786467)) (node (lf 3288719399) (lf 16443416787) (lf 3359031) (lf 128655746220096))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 1597526) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11142049619144025096206) (lf 16443416725) (lf 3211577)) (node (lf 9961448974183116652550) (lf 1515577) (lf 8929278099347788546210) (lf 3342701)) (node (lf 12416393367) (lf 139101174472861) (lf 201217742258222) (lf 10201374744)) (node (lf 56628540203047) (lf 1053954476615417994) (lf 139104597409980) (lf 15436374118))) (node (node (node (lf 2617368583) (lf 16912449603) (lf 2617368583) (lf 2617368583)) (lf 97318524526737) (lf 66526426882073) (lf 3547567)) (node (lf 7674638247921714299016) (lf 106115288719513) (lf 128108608643271) (lf 3408249)) (node (lf 50031738740763) (lf 614467) (lf 134706483716275) (lf 10469687324)) (node (lf 3825541129) (lf 15906611405) (lf 3383707) (lf 11677728814))) (node (node (node (lf 40133852274697) (lf 16241279066) (lf 40133852274697) (lf 40133852274697)) (lf 102816619585683) (lf 1558296054712647706) (lf 3342675)) (node (lf 14161240211) (lf 103916399648939) (lf 7315742795) (lf 9663922192)) (node (lf 121506572230797) (lf 1745097) (lf 112434676557187076642734132) (lf 548894)) (node (lf 6862972516324592599178) (lf 1712329) (lf 3326235) (lf 15369420854))) (node (node (node (lf 10403045515) (lf 16643981413) (lf 10403045515) (lf 10403045515)) (lf 7852236853) (lf 139103053717661) (lf 3408225)) (node (lf 30238650327047) (lf 68723570860061) (lf 68726792233005) (lf 133050571571216)) (node (lf 319523) (lf 7047159881) (lf 136905641238745) (lf 12482723875)) (node (lf 12684992683) (lf 6241820755) (lf 3162407) (lf 133053390143546)))) (node (node (node (node (lf 1597575) (lf 1597536) (lf 1597575) (lf 1597575)) (lf 96218744414351) (lf 1540279456911474710) (lf 3440955)) (node (lf 11745239183) (lf 35737953558553) (lf 958565) (lf 3309935)) (node (lf 14564139161) (lf 1581121) (lf 15638077617) (lf 133051108442136)) (node (lf 127005875364007) (lf 5167996941) (lf 3162371) (lf 16241680498))) (node (node (node (lf 4765048839) (lf 827478) (lf 4765048839) (lf 4765048839)) (lf 106114751766673) (lf 53332287234073) (lf 3260741)) (node (lf 3422724115) (lf 105565532897432) (lf 127558852821158) (lf 3539321)) (node (lf 102814874558611) (lf 1663171) (lf 134156727763122) (lf 15369207836)) (node (lf 58827831894059) (lf 14027382927) (lf 3244303) (lf 128654538260526))) (node (node (node (lf 109961364447366) (lf 1876064) (lf 109961364447366) (lf 109961364447366)) (lf 837769598262853778) (lf 53332555817045) (lf 3473751)) (node (lf 86321931657363) (lf 846779546229620890) (lf 7181459531) (lf 100065222246416)) (node (lf 157232243359766) (lf 1876181) (lf 139104933028053) (lf 786462)) (node (lf 1417261) (lf 50033618231379) (lf 3359007) (lf 136351656640566))) (node (node (node (lf 13624369291) (lf 128658296356966) (lf 13624369291) (lf 13624369291)) (lf 11437233557518980268054) (lf 138553297830044) (lf 3539297)) (node (lf 100615582834835) (lf 68723839311901) (lf 15906726061) (lf 10200793112)) (node (lf 1368227) (lf 15638012103) (lf 136905574121656) (lf 548899)) (node (lf 15906250925) (lf 7852466261) (lf 3326251) (lf 13087801408)))) (node (node (node (node (lf 1335443) (lf 15435874371) (lf 1335443) (lf 1335443)) (lf 96218677297294) (lf 53332287348821) (lf 3277117)) (node (lf 1187857) (lf 66524279136281) (lf 2007269) (lf 3424627)) (node (lf 17044376608779) (lf 175926223011888) (lf 15570960560) (lf 10469269532)) (node (lf 1035927981531652258) (lf 7315628109) (lf 3260675) (lf 16912769148))) (node (node (node (lf 10134610055) (lf 16241279062) (lf 10134610055) (lf 10134610055)) (lf 864788446912544912) (lf 136903761928345) (lf 3211591)) (node (lf 3422773267) (lf 1531963) (lf 13282128667113555558440) (lf 3391869)) (node (lf 1286173) (lf 630851) (lf 68727597867123) (lf 136349911810076)) (node (lf 129204361732267) (lf 1630351) (lf 3277077) (lf 102266795671606))) (node (node (node (lf 1812045835) (lf 16643981408) (lf 1812045835) (lf 1812045835)) (lf 3825639475) (lf 68725718605909) (lf 3359067)) (node (lf 17044108140563) (lf 102816283967642) (lf 130307900334283) (lf 13087408144)) (node (lf 10537345169) (lf 15503794375) (lf 1135041812513980628) (lf 15704342558)) (node (lf 7315234859) (lf 63227757748243) (lf 3490079) (lf 13087752250))) (node (node (node (lf 95118293082253) (lf 133056611369066) (lf 95118293082253) (lf 95118293082253)) (lf 1396146124410372118) (lf 193520556802128) (lf 3457383)) (node (lf 100065759912070) (lf 106115557187757) (lf 16980484301) (lf 100065759117336)) (node (lf 434217) (lf 15638012041) (lf 68727329366077) (lf 1335382)) (node (lf 1433647) (lf 7852433429) (lf 3277107) (lf 12885729344)))) (node (node (node (node (lf 1006706695) (lf 16241279043) (lf 1006706695) (lf 1006706695)) (lf 35737416622097) (lf 66526963769431) (lf 3440961)) (node (lf 10035389090457605750792) (lf 66524816023593) (lf 7047274535) (lf 3309941)) (node (lf 32437673615379) (lf 12953559217) (lf 1666395641519816754) (lf 102265050841116)) (node (lf 3825541159) (lf 15906480331) (lf 3449251) (lf 11677491246))) (node (node (node (lf 13355901063) (lf 827482) (lf 13355901063) (lf 13355901063)) (lf 63225610002451) (lf 51133398278171) (lf 3211601)) (node (lf 12013707411) (lf 1414163272303001642) (lf 16712016073) (lf 3539325)) (node (lf 10478164998020038557708) (lf 1646787) (lf 68727597867093) (lf 11677319198)) (node (lf 102816082649227) (lf 53331750363153) (lf 3424537) (lf 12214517814))) (node (node (node (lf 5033287691) (lf 15704342629) (lf 5033287691) (lf 5033287691)) (lf 4094107701) (lf 68725987057741) (lf 3539291)) (node (lf 47832447000599) (lf 35738222026781) (lf 129758144512170) (lf 9664503824)) (node (lf 10470228112) (lf 5436416071) (lf 1693419988130267224) (lf 11677319203)) (node (lf 4094009357) (lf 133604958691475) (lf 3227941) (lf 12483076154))) (node (node (node (lf 17043571204103) (lf 138554706460786) (lf 17043571204103) (lf 17043571204103)) (lf 101167352135846) (lf 106993846205060452603936802) (lf 3359083)) (node (lf 10330573028832560988180) (lf 139100906021037) (lf 9298226494919463764140) (lf 13087473688)) (node (lf 1876141) (lf 12175328511995280900106) (lf 1711436585662906428) (lf 1335392)) (node (lf 3288719375) (lf 14832836821) (lf 3408183) (lf 133053792796736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x173a441c37106a1 0x221630d85cf8d82 0x1b0430d4887829e 0x222e44283169113) (w 0x1fa4446c127029d 0xb4a447c8490eb6 0x169431248918182 0xc642d186228c4b)) (q (w 0x44c16948938bae 0x225e35586a8912b 0x226e2b088998c3e 0x49c3ee489d8632) (w 0x228624084ac913f 0x1aa4451c6ab0cd1 0x229e2b18479114b 0x1a92454c5cf0cc9))) (q (q (w 0x1b0433248ab8d82 0x22be4548478915b 0x1994305c6c10c15 0x18c433185e29163) (w 0x22d619e88b382f6 0x53a33bc5a10ced 0x92c00d48af915e 0x22ae45585fc916f)) (q (w 0xcbc45cc33309b9 0x22f614382809177 0xf161e283c906a1 0x11e21e4c8a50ac5) (w 0x16942ec48bf8cca 0x230e09381511183 0xa02462c1c1042d 0x63414148c78492)))) (q (q (q (w 0x149426e48c981e2 0x233612482d09197 0x1d0a467c0eb1119 0xa02468c73f0382) (w 0x49c0a848d381aa 0x5cc126801a91ab 0x17d635885f491af 0x23660bd82430bb6)) (q (w 0x130246dc29104e1 0xc4a46ec36f0956 0xb8c2be48df85c2 0xf0c1a848e18a82) (w 0x84c03584e091c7 0x225616c889480d7 0x161a472c0db02a5 0x186a473c1e703d6))) (q (q (w 0x23ae15f88e98c16 0x1442476c5d302a5 0x63c25748ef89d6 0x1ee43fd84b911e3) (w 0x13ac26e48f38f3a 0xc5c442815291eb 0x1adc35c866691ef 0x23ee18082d291f3)) (q (w 0x23f640387770035 0x188c47fc66d0cd5 0x1802481c4771203 0x22a423b49058b3e) (w 0x1adc35c861c920f 0x195a485c3171213 0x243e332890d8d82 0x1832488c5a30c25))))) (q (q (q (q (w 0x244e2e8860d8d72 0x2162488c9110cb9 0x6a48ac7dd0602 0x4c43bdc80b0ef6) (w 0x1ad248bc7db025e 0x20a400d4919921a 0x1db400d48298f2e 0x203c00d476d8fde)) (q (w 0x1da400d477f8efe 0x63c10847698fae 0x247648083169237 0x6a2d0c5a10be1) (w 0x1e0e1a885f18f06 0x158a48fc6c10bf9 0x8e416049219132 0x24962d186029247))) (q (q (w 0x1612493c5d704ea 0x1932494c495092e 0x24b62e9892b8d56 0x1b04324492f8822) (w 0x174a499c6a51263 0x249413b4935920a 0x1d9400d49378bae 0x16942f947658f7a)) (q (w 0x1efc14888388be7 0x63c14249398fe2 0x1efc20f87ce9277 0x24c4332493d8f86) (w 0x1ada4a0c411127f 0x168c2eb49438d72 0x1fd414888568b47 0x1acc2ee45d78f86)))) (q (q (q (w 0x602303c17b0c0e 0x6023bbc8310eee 0x6024a2c86d0f2e 0x21b43cb87b5044a) (w 0x251e314833c8f2f 0x25260b8817305a1 0x252e24a84970b0d 0x12da4a4c9490302)) (q (w 0x16742f2494d8a0a 0x984459459d82f6 0x24410b45e5867a 0x19c10b48b3837e) (w 0x31413c801b129f 0x25460d982d505a2 0x15c2324c6490821 0x79416849538a92))) (q (q (w 0x14b24aac2f70642 0x1b41684957892e 0x6fc3bf495985a6 0x704270495b8f4e) (w 0x257e115832092bb 0x14b24b0c60d0bfd 0x8e416949638a92 0x259e24084de92cb)) (q (w 0x192c4b4c6b90cb1 0x14ca4b6c44712d7 0x12e443a496f8902 0x25ce1e9844692e3) (w 0x20ca4bac5490ad9 0x1aac47649778972 0x63c25846018c02 0x25e60c7821691db)))))) (q (q (q (q (q (w 0x1ce24bdc3d31085 0x1cc24bec2e105be 0x1f9a4bfc7e305be 0x6a4c0c73505be) (w 0x22ce3a487431166 0x260e19683330965 0x8a428a81eb0421 0x224e4498152930b)) (q (w 0x253e0df894f05a9 0x261e3b087a10035 0x20f24c4c47d10a5 0x14aa4c5c72b0236) (w 0x84a4c6c491092e 0x6624c7c091037e 0xdcc260419982de 0x15ba4c8c5150a26))) (q (q (w 0xa024c9c493092e 0x145a4cac0ef048e 0x1eca4cbc37106ea 0x214a4ccc7a3083e) (w 0x20f24cdc7a70a06 0x2676395885908b2 0x267e0f381f109c1 0xc6233fc6c10cfd)) (q (w 0x1aac34b49a1843e 0x1a4a4d1c60f0d2f 0x139428946938d82 0x269e4848314934b) (w 0x1aea4d4c60b0d49 0x167e354857f0b3e 0x1a9a35dc49509fd 0x6cc10949ab9286)))) (q (q (q (w 0x26be30d8314935b 0xc544d8c8e90581 0x26d6358858e9367 0x26de0bd80070bb6) (w 0x158a29cc5390ac5 0x14dc3ad49b98862 0x26f616c82d29377 0x145234ac6b90d29)) (q (w 0xa443fe49bf8432 0x26ec3ae49c190f2 0x16442c780069377 0x169c2fe82728b23) (w 0x9d445585648b4f 0x8540f281ca9387 0xb6418a49c5842e 0x85a4e3c2d30c36))) (q (q (w 0x27164e2816f02e2 0x272614782910e21 0x65a474c8e90585 0xa443ce419782de) (w 0xa3c3db49cb8f32 0x273e1e38350939b 0x18524e8c23d0589 0x13942c045a58b4a)) (q (w 0x26e614b89b88c2b 0x12160ba84910909 0x15ea4e9c60b0d69 0x1bc27149d588c6) (w 0xa4418c49d780da 0x276e27584de93b3 0x16224eec1c10425 0x16124efc53505b2))))) (q (q (q (q (w 0xa443a249e189d6 0x1fbc148882493c7 0x113429a858893cb 0x25864b082be93cf) (w 0x84a340c6910d01 0x84a4f4c1eb03de 0xb024f5c1e703da 0x14d42c349ed847a)) (q (w 0x27c625d851093df 0x162a4f9c4e50a21 0x1ac432149f5880a 0x158a4fbc6290c87) (w 0x1ac431d49f98a6a 0x27ee25a85648c77 0x60c13a49fd8a2e 0x280614b880093ff))) (q (q (w 0xd42501c3570959 0x13042884a0587fe 0x282627289be940f 0x158a505c3fb06a1) (w 0x283e29b8a0d884e 0x1bce37f86f30035 0xcf400389b50c51 0x160e2c18558936b)) (q (w 0xb5a508c2490509 0x10042c24a138492 0x20ac08e8726942b 0x120e2488482942f) (w 0x11ba48ec91d08e9 0x14aa236c46d0696 0x204367446f880a 0x24b42074a198f32)))) (q (q (q (w 0x287645484749437 0x3740a74a1f829e 0x288e17382c29443 0x1742512c2490a65) (w 0x244c0a84a278d72 0x402514c2e10582 0x14aa515c0450546 0x244c1614a2d8902)) (q (w 0x18063008272945f 0xc52518c2ef0629 0xe9c27f49219242 0x12d429a855e89ff) (w 0x145a519c4ad0a56 0x24fc23c4a358972 0x196251cc411146f 0x11244468659944e))) (q (q (w 0x1fc1e04a27824e 0x1acc2c7863f000e 0xcf4314862b0d62 0x26d22c7c38900be) (w 0x145a314c3d5079e 0xc642b28219096a 0x60251ec2a11477 0x28fe0c8801b036a)) (q (w 0x265c28984fb06a1 0x290e08c814e9483 0x288406e8421125d 0x291e2298448948b) (w 0x111c524c90f08e9 0x166c30c863c9497 0x1e6a526c00706fe 0x9242964a4f8492))))))) (q (q (q (q (q (q (w 0x294e277818094a3 0x1e6a492c9250ca1 0x8e41394a5585a6 0x24d649a827294af) (w 0x228c23a4a59829e 0x1ec1dc464d8c9a 0x296e4608a209147 0x180c52ec4a304ed)) (q (w 0x297e075866b0cda 0x294e3d5876114a5 0x2986207892d02a5 0x3ac497c92f029d) (w 0x1ae4333847494c7 0xc0438d46b78d6e 0x297c360864894cb 0x192607584750cca))) (q (q (w 0x53a319c6330679 0x22343cd4a5f8226 0x11d445685fc94cf 0x22b606d85fd84e6) (w 0x17f2484c9090b01 0x11da534c7991396 0x5642364a6b8776 0x29be284856c94db)) (q (w 0x235a328c66d0ca1 0x18945184a71838a 0x189c3024a738cde 0x29ce53984748c0b) (w 0x54253ac2e70581 0xd6c1dc4a779152 0xa0401e819886b7 0x13b41a84a7984fe)))) (q (q (q (w 0x243e487847694f7 0x53a53ec2d50f35 0x198c34f4a7f81d6 0x2a0619e85450c62) (w 0xcf2541c92b081d 0x2924221462d8c5a 0x2a161ac84b29493 0x15b245fc3bb117d)) (q (w 0x15242c24a878972 0x1e6c09382c49513 0x2a3629a857e9517 0xcf2547c1270891) (w 0x156429546318c62 0x2a4e15083149523 0x2a5629782c70b0d 0x145454bc1e50301))) (q (q (w 0xd441c083c309c2 0x1d843d58a530f42 0x44c0938a7c9533 0x2a6e15588c694fb) (w 0x49c08d8a650f35 0x27de4fb833c94cb 0x299a32ec66d0cb9 0x1e6431382490bb2)) (q (w 0x37423a86490cde 0x8e420a84350dea 0x11dc45882c48bb3 0x14543cd83bb024e) (w 0x13840d681e50376 0x195c53e8a469163 0x1e7418c861b0d82 0x145410c823103da))))) (q (q (q (q (w 0x22c41bc84db0756 0x17642b882870302 0x1eac3b084530e7e 0x8e429587ad14a6) (w 0x1e8c54c854b0a5e 0x222432b45d98f4e 0x1e7408e8449062a 0x267c182879b06f2)) (q (w 0x1c6c0c0828705fe 0xffc23382d90ae2 0x1ed45448587089a 0x294c3d587610bb2) (w 0x9ca2ecca990a96 0x17643d2465781d6 0x102606884088bb3 0x1b06229866908e9))) (q (q (w 0x22262b186a90d56 0x2a2a458c8990629 0x114c32487990492 0xaf43cd4a7d8472) (w 0x161c54a82d914ca 0x19b43098a7d0f6a 0x13840d684790cd6 0x266450383bb0756)) (q (w 0x8e43d2873f0f4e 0x17643d687ab0a5e 0x60215ec7a314a6 0x2a5c2894a7d8462) (w 0x19b4356855f096a 0xeac23884e10cd6 0x1e942298a070776 0x15343da87a71332)))) (q (q (q (w 0x1eac3b082bd0a6a 0x294c54c85d90f66 0x176616c8320857b 0xb4a335c113088d) (w 0x12d42894a8b85f2 0xb1c0f381c6952b 0x2a661c08350952f 0x157a54ec2c50f35)) (q (w 0x22dc4e54a9f896a 0x1aa4519856306b2 0x1d844cc86c10d56 0x14ac29a85330f42) (w 0xeac28a8a7d0f66 0x15342a587b50f4a 0x259c03887ab0ec2 0x294c24084dd0a56))) (q (q (w 0x1eac54c87a7057a 0xaf424084dd0f42 0x12e428842bd94a6 0xa0401e827e8d53) (w 0x121619984848d83 0x120a05fc0bf01a5 0x5cc12a40d382ea 0x6560b7819484ab)) (q (w 0xf82241c4970aa1 0x125c2aa43e18662 0x155624b85568aa3 0x94a243c175090d) (w 0x5c40e3425382e6 0x72e0b881ca838f 0x66a0e4c1710391 0x124c46e419b82de)))))) (q (q (q (q (q (w 0x154e24b85528aaf 0x93a128c17304a1 0x125c2ac424f82e6 0x7360b881cc8ab3) (w 0x13021c3c32f070d 0x10142c144c18926 0x1d860b98a968b07 0x12da0b4c1690361)) (q (w 0x123c2a241b18916 0xdfe193837e896f 0x150a2a2c48f0a8d 0x5ac1224543891e) (w 0x90e0b58242848b 0x622120c16b0481 0x1234274418982ce 0xf7619483dc89d3))) (q (q (w 0xf6a1ecc32907b1 0x59c0c543db8652 0xd5619283548317 0x25320b6c16d08fd) (w 0x5ac46c447f8916 0x22de0b88a3e8a8f 0x22ca46cc3271499 0xca431448b38e7a)) (q (w 0x23760be89508c53 0x1a006c00d0301 0x166c00345998b32 0x164e2c980068b37) (w 0x1a2cac595000d 0x176c0bd40078b2e 0x176e2ee817a8b2f 0x5ea2eec5df02f5)))) (q (q (q (w 0x178c0bd45df8bc2 0x1786315833c82f7 0x141a19ec62f0679 0x1a3c28345e38d16) (w 0x141e34485068c57 0x16fa2e4c6b90b91 0x1a442d945bf8d56 0x170633685c08b67)) (q (w 0x170a2e5c66d0b95 0x189c2e645c38c4e 0x189e35886708b9b 0x179a317c6b10c69) (w 0x1ac428345e78d62 0x18d635986728a0f 0x176a2c9c6b30b25 0x1acc2f045db8d66))) (q (q (w 0x165635185948bc3 0x18b22eec6a30bb9 0x1a34003462d8d46 0x177e34685de800f) (w 0x16a219ec68d0679 0x198c2dc45a98cc6 0x195633186548b73 0x18c22ccc6630b31)) (q (w 0x18642dd46318cc6 0x171e30c85c68b77 0x17ea2f7c6190bdd 0x18642cd45fb8c32) (w 0x5be0b7801a8b37 0x6a0bac1750035 0x5cc00d417182e2 0x5f60be801a82e7))))) (q (q (q (q (w 0x6a30cc7710035 0x1cf400d46638f02 0x19c63c3801a8cdb 0x6a339c78f0035) (w 0x1e4c00d46898e32 0x1a363c5801a8d17 0x60200dc6cb0035 0x5c0c040138026)) (q (w 0x6063b98180802f 0x5b6244832b02d9 0x34a244c8150be1 0x124424345f18666) (w 0x160e24b8582890f 0x18620bac33302e9 0x204c33146198646 0x60640a81808cc7))) (q (q (w 0x19c2336c7490cd9 0x208433946719032 0x1a2639286888ce7 0x1a32345c8250d15) (w 0x1b5c00d468d903a 0x1a3e17d89488037 0x106621184190c61 0xb02348c193049d)) (q (w 0x47453a46a38c1a 0x1ac6460888c8d57 0x1ace009800d02e5 0xc5235cc1271441) (w 0x32429646cb85be 0xe9c28a46d787c2 0x1c9603681c88e33 0x17e239ec65902a1)))) (q (q (q (w 0x24cc20745f98b32 0x14043d647718ac6 0x1e0620c817a8ee7 0x1592351c6a30ba1) (w 0x46c53f4787912e 0x1e3e38d873f0f17 0x11ba3c9c4f7140d 0xff4299446f87f6)) (q (w 0x7bc35d43fd8a5a 0x112a409c5110a2e 0x38c2cd49498cb2 0x25460a980e9129b) (w 0x2a1a4e5c2ed0b39 0x242418b4a338a96 0x28fe0f782369213 0xc5a526c2d90b01))) (q (q (w 0x22642b24a758432 0x144410c84b50632 0x344c34a7d8a2a 0x14ba54bc013002e) (w 0x2a8e11c8aa1879a 0x22f2552c11b1441 0x86448448bd8472 0x12e4288851709ca)) (q (w 0x2a9e14e85469213 0x2a0e2e984271505 0x1762554c2fb0b15 0x3ac44945d9850e) (w 0x2ab631283149557 0x103a557c919088d 0x109c06e844712d6 0x37c3b84ab187a6)))))))) (q (q (q (q (q (q (q (w 0x2a5e3d58a968ee3 0x1452559c659088d 0x2ade2c08ab589ca 0x15ea557caaf0afd) (w 0x250c221851d0996 0x1aac28d84468997 0x221418a4ab98afe 0x2af627785149577)) (q (w 0x1622485c90b0afd 0x3745414abf8602 0x2b0606f840e9507 0x234a561c03902dd) (w 0xa5c3b84ac58472 0x167e2cf85628ee3 0x19f2563c5350a39 0x3745304ac98c62))) (q (q (w 0x3742074acb884e 0xc544ef8562959b 0x194c49886250d4a 0x13a43188684959f) (w 0x6c2569c1e115a3 0x14722edc5db0cf6 0x2b5e2068ad58942 0x2b66139851b0ac5)) (q (w 0x173c44b861b1479 0x28fc2884adb8ba6 0x2b762778512947f 0xa1c56fc5350ae1) (w 0x116408e8ab895c3 0x46c22c84469573 0x2596089896495c7 0x1372572c5510b09)))) (q (q (q (w 0x23fc23c4ae7873a 0xc2454b4ae98c46 0x14540f68a9695d7 0x13dc2c285870742) (w 0x27de4fb83da95db 0x149450383a113c1 0x6a40d84aef8902 0x119c234835095e3)) (q (w 0x299438d858b15e7 0x2bd63d587a10236 0xf3426e83790885 0x285257bc2bd0902) (w 0x2be65728a1587fe 0x15ec2bf81e109d1 0x1a0e34184e895f7 0x157c2bd84b513e5))) (q (q (w 0x2bfe1e6844695fb 0x144a580c16d0a3d 0x5ea1b9c51506e6 0xc643ce4b0385da) (w 0x2c1e47f8474960b 0x12da584c48109b9 0x2c2e2af856504c6 0x103420880b507b9)) (q (w 0x157c5788562961b 0x9b6136824095e3 0xbb42be81dd062d 0x2c46326840c961f) (w 0x11d2589c6b70afd 0x2c5e18a8b159202 0x1a16318868515f5 0x72257dc5e90315))))) (q (q (q (q (w 0x2bea58cc2d705fe 0xb7c48e4afb8b32 0x2c7623184749637 0x232e27588cb13c1) (w 0x62258fc28713f5 0x94c16b41898bce 0x2c8e483814e9643 0x2c961b8837511dd)) (q (w 0x9243cc829704e5 0x4c416a4b278472 0x12b2595c1c51653 0xb642bf4b2d86a6) (w 0x2cc60dd82d4965f 0x12ec4094b3385ee 0x225c57e4b35868a 0x5b428e4afd9286))) (q (q (w 0x17444b48ae2966f 0x2b9627b8ae49673 0x231a59dc24904fd 0x8644d248c7850e) (w 0x18944a183170b02 0xeec23b866f0cce 0x14d42b749099212 0x17ae2f58168934b)) (q (w 0xc82484c4b91211 0x1040ca4b3d8552 0x2d0627b8584967f 0x2cfe2578b3f0959) (w 0x15c25a1c2550509 0x13b426e4b45882a 0x2d2625f8350968f 0xd4225ec4bd0959)))) (q (q (q (w 0x220a5a5c437086a 0xc52441c3ff0742 0x2b86170857f15c2 0xc525a6c2ad0ae5) (w 0xb8418b4b4f85c2 0x13cc17f858a96a3 0xb54062825296a7 0x37451c4b5585a2)) (q (w 0x2d66123828496af 0x13cc5adc3090b15 0x2b1e0b68ac696bb 0x8da5afc4b511dd) (w 0x121426e4b6183ca 0x2d96170891c96c7 0x15fa5b3c90f0885 0x6ec1684b69934e))) (q (q (w 0xb844844b6b8492 0x2cd61b88b3496db 0x2a5a5b7c1f10b11 0xb645564b7189f6) (w 0x2dce06d814e955b 0xb4a5bac2ab0ae1 0xeec4f94b778492 0x199435a84710af6)) (q (w 0xbac18a49f388a6 0x2dee529851096f3 0x14aa5bec4f90b0d 0xbdc19046d78dae) (w 0x2ae61738ab896ff 0x1ebc28084b90f59 0x2e0e44185849703 0xd525c2c4f71695)))))) (q (q (q (q (q (w 0x166c46c86390676 0x111c01680610162 0xcee207840d0886 0x261a31cc19d1169) (w 0xdfa045c08d0116 0x66231dc9470c76 0x153c1a849878972 0xa1c1568b04970f)) (q (w 0x2a1c31a8ac6960b 0x1a4c563c4990bc6 0x16725c4c3d30cca 0xc5418c82ed0446) (w 0xf0414382ad0f3a 0x14d429e863f0ae2 0x1ea434286330bc2 0x1452342c75f0f3e))) (q (q (w 0x2e362778b8b8466 0x1a141de86cd152e 0x2b02342c4c308ee 0xaac59f4ac18842) (w 0x5643c74b8f8ae6 0x103401683548f1f 0xf4c19d4b91881e 0x27ce54f89f28677)) (q (w 0x2a7e3338afd0cd1 0xe4c23b4afd88ea 0x2c9450a84389727 0x1a944f94b9589d6) (w 0x24c43498ad693e7 0x2b5e1e9853713e6 0x178c3498635166d 0xf4c29b8ad713e6)))) (q (q (q (w 0xde424c8b628bc7 0x2b5e1c08b468c6b 0x15fa47cc8f90afd 0x229423a4b378a6e) (w 0x2d1e2f08636914b 0x9ca5cbc34708d5 0x3ac0a94b998a36 0x2d8e1bc8b629737)) (q (w 0xf4c19d86350885 0x18d648689310986 0x151a57bca5315ed 0x1a7c2a14b9d84ae) (w 0xe745024b9f8c62 0x2234527852e940b 0x2e8e25a84b09743 0x15ec13383ef173d))) (q (q (w 0x27fc25842678b02 0x10442b78353050e 0x1bd421d80df0a96 0x14d45974ba58f46) (w 0x273e1e189ce965f 0xd441e384bf1025 0x2ea650e88d4974f 0x12e42888b711025)) (q (w 0x2c9450a835096e3 0xfec15e4bab89d6 0x34c2374bad93c2 0x29bc1a88a89175a) (w 0x2a1c3d587a10786 0x34e2a4856d097e 0x2eb61a2834b0871 0x17dc16288e10485))))) (q (q (q (q (w 0x112400384d3098e 0x235409380e900fa 0x238405a8a4a91c3 0x2d64678127111a) (w 0x280a470ca4f0f31 0x235a501c4810976 0x22942b24a4f9656 0x24c4486833a975f)) (q (w 0x111a19dc4750cca 0x17dc120473d8e7a 0x3ac29e80070a46 0x13942bd802d0942) (w 0x18d44a1840d081e 0x199433389310d26 0xcec0908125024e 0x130c1e98a4b08ea))) (q (q (w 0x14f625c8b7a8483 0x138c26e81eb152d 0x1994486844306f2 0x2ece1c488d89763) (w 0x110c07480e3024a 0x173c486815302a2 0x186c35a8684976b 0x111c090858e8d0b)) (q (w 0x163e4868bb50886 0x12145d884770d0a 0x108437a87a90a7a 0x90420a841d082e) (w 0xf4c261879f0ebe 0x1e943da87b10f46 0x12145d8453d8e7e 0x14f41dd84771712)))) (q (q (q (w 0x1e7c2618241082a 0x1ed439f87a70ebe 0x1e8c3d287b107a6 0x1eb4596840c8a7b) (w 0x19942808b811262 0x1a163d783d308ea 0x1dcc596c4b9171d 0x10543b9c4210dea)) (q (w 0x14f43d784870d0a 0x1e943d887a70f42 0x133c28e453d8f46 0x178c48686930886) (w 0x1ecc4cc853713e6 0xf4c3da87a70a7a 0x14f63d187a50f62 0x2dea2f1ca0315ed))) (q (q (w 0x1a1615e83c7097e 0x1e6c3cc8a9b0de9 0x49c06a80eb01ba 0x1a141e68a4b081e) (w 0x27ce23a86651262 0x2932501c4811659 0x18ec3cd82d3071a 0x44c09281270a52)) (q (w 0xf3422184471762 0x199c342890d1286 0x130c3cf87a90cca 0x1a1656b83508a53) (w 0x2c142b8854b0a4a 0x145410c858f0c36 0x12fc15e8a53079a 0x14a423b83bb16f6))))))) (q (q (q (q (q (q (w 0x107420b84210dea 0x1e8426189f3082a 0x1d7c3cf87a90f56 0x2e843cc45298f6a) (w 0x10ec5d280dd0a96 0x15ea2c7c7a30dea 0x8642728b05134a 0x2e9c1e18a350a22)) (q (w 0x1ed43d587a1086a 0x10ec1fc858e8f53 0x23043128b350f52 0x1994498866f0c0a) (w 0x2e0423a86671286 0x14a43d785010f5a 0x1e8c39f87a50a7a 0xf0c5d3458f8f4e))) (q (q (w 0x163c51987a996e2 0x1eac3d085010f5a 0x1e9429e85290f5e 0x163e3d387a30e7e) (w 0x15b43d6854b0f51 0x1eac3d08b810a02 0x14a42c784150f5e 0x14f43d2873f0f46)) (q (w 0x16542f545298f4e 0xb04074805f03a6 0x49c4468449058a 0x1e64124879b11aa) (w 0x14d429782390c92 0xf5415e83c7153e 0x23043af879f079a 0x1eb4261866f0b4a)))) (q (q (q (w 0x11d4332890d0bc6 0x1e6446385648b1f 0x354075849d0f36 0x292c207840d024e) (w 0x24c42f187ad0b1e 0x19a444b8665121a 0x1e3c534458f88ea 0x1e6c124879901d6)) (q (w 0x14ba2f1c239024e 0x2c9a2f5c2d3165e 0x17ac2f186f501ba 0x17ae08981270f36) (w 0x21c12480b50f35 0x165429a85af0a5e 0x131c3cc80e90af6 0x29fc0a8814f06fa))) (q (q (w 0xf341ea85eb0892 0x230428c875f0f3e 0x243433785a50c0a 0x11d433389430cca) (w 0x160412489bc816b 0x3ac263879b0f32 0x103c2218113024e 0x163c3d780b51496)) (q (w 0x199c498890d1286 0x1ecc4cc84750cca 0x1cfc3d187a70a52 0x2d629e87a50f6a) (w 0x14a623a86350cc9 0x1a4c2218ac716c5 0x14f626187b1121a 0x2c1456b8b870ae1))))) (q (q (q (q (w 0x12e425f8219090a 0x11dc1dd88ef0a2a 0x1e8429e861b0cca 0x1bd44cc84eb0f56) (w 0x13ac29484150842 0x1ec41e9875f0f3e 0x8e4291453d8f46 0x1e6c22182d3099e)) (q (w 0x2994093890d0d26 0x11d452586650226 0x17ae318869e8b1f 0x163c20a87731331) (w 0xf4c29e87af090e 0x1cfc3d187a10f62 0xf8415e453d8f4a 0xa045928a150496))) (q (q (w 0x1bd406a82ab0ae2 0x29fc510814f0f32 0x1e8c2a4858714ca 0x11aa2c7c4eb0f4a) (w 0x14d44f0858715d6 0xf1c47784b50abe 0x18d62758345068e 0x13744658aef1415)) (q (w 0x2bd41e6844506f2 0x163c3d98635057a 0x19a4460890d112e 0x1e8423a866f0cca) (w 0x13ac3d2873f0f56 0xaf605a87a70a7a 0x173c10c861b1609 0x163c37a85150ae2)))) (q (q (q (w 0x266421080d30a92 0x1e8c27582bd082a 0x1e9c05a853d0e7e 0x22b444688e081a7) (w 0x103a15ec23901ba 0x1bd406e82bd1542 0x15bc57682871696 0x2e0446089310ada)) (q (w 0x1e8423a866f0cca 0x15b215ec5490f56 0x152415e84151702 0x3745938a66857b) (w 0x134c1248a9c888b 0x178c53f84490f32 0x111611c84450dea 0x44c532812714a9))) (q (q (w 0x14bc14389f88b1f 0x1e6406a83cd0502 0x163c53f814f088e 0x16944868897088a) (w 0x199433488c10c0a 0x1ecc4cc84750cde 0x14f406987af057a 0x1e9439f87a30f4e)) (q (w 0x13bc0e340b5816a 0x2a12069c4dd09c6 0xd6425842bd8326 0x1e9229ec193088b) (w 0x2d43d387b508a6 0x178e16c83168b1f 0x137426f8385038d 0x192632886988c6b)))))) (q (q (q (q (q (w 0x2b9237ac5350a41 0x13e454b475f8696 0x1c6c2268aeb0b16 0x1e9c05a858f08aa) (w 0xd5c25e40b58f4a 0x13dc5448a06897b 0xeec457458f86a2 0x1dce1e9840e8e37)) (q (w 0x24823c7c3d30819 0x235c169479b8a6e 0x3741e98a608f4b 0x110c4b584128f53) (w 0x1ebe48882c28f5b 0x15b2456c0dd02a5 0x1802463c5851106 0xe9c28848cb81b6))) (q (q (w 0x159c2c248e186a2 0x29fa4ccc4f70a22 0x26f61e989a59566 0x2c4a4f9c4010aa9) (w 0x47422349f988c6 0x242e29b890a9417 0x11543e883010e39 0x114c5b24a4d88a6)) (q (w 0xe541f885e494a7 0x4f409d81a103b6 0x29562318a728bcb 0x2472532c52f0f99) (w 0x1f3a533c2ef08c6 0x70416b4a698542 0x114c4818b5094e7 0x2a7630a84e09537)))) (q (q (q (w 0x160254fc48109c5 0x6b41094ac785ce 0x32a575c2c315cb 0x2992576c5910b6a) (w 0x2c5a532c5350a6e 0x1f2a577c4310542 0x48c2cd4af58a06 0xa6c5bc411f823e)) (q (w 0x98e131857e95ef 0x2d42582c2eb062a 0x84a474c2e111d2 0x4942cc4b27811e) (w 0x115458d4b2f8242 0xb6c14c8314966b 0x86c10e817a8533 0x5c009876496c7))) (q (q (w 0x114c3e04b658f8e 0x12c40c88b6496e3 0x1f2428881ef16f3 0x265c28185010f32) (w 0xdb41ba88ef0f96 0x2dc43e88b7b86e2 0xe4106819496e3 0x1f2425885171703)) (q (w 0x1efc29487c0970f 0x1f345c383b909ae 0x10543b187bb1142 0xdd42568b7106e2) (w 0x204a294c7c906da 0xdc41ba834516f6 0xde445145298a52 0xb540898a4702a2))))) (q (q (q (q (w 0x1edc460890d0382 0xb64170866f0cca 0x8ac3dc891d08ea 0x145c3a087c10432) (w 0x1f2c3cc88ef0fa2 0x2dc429485010a0a 0xdc41b68375082a 0x14045c343718f86)) (q (w 0x8ac10845298f96 0x14441cf83b89147 0x1f245d684b90a52 0x4a1cfc7cb0a02) (w 0xe1c03882130452 0x26145b24b71876a 0xee404985290952 0x1e643e3852b16e2))) (q (q (w 0x1f2c28087c90a06 0x14dc2298afc8a53 0x2bf622a8a4a930b 0x2dc63e884f916c9) (w 0x2dee5c08515130a 0x142c57c89850fa1 0xee41c380710426 0x12e40c887cf16f6)) (q (w 0x1f3424384ad0966 0xffc20083f90a52 0x1f0c3e0839f06a2 0x140c28087990f92) (w 0x10543e387bd0f96 0x345b2439f86e2 0x1d0412087be8a53 0x1d8c3dd87c308a6)))) (q (q (q (w 0x1f043e6839f082a 0x121457389e095f3 0x2e54573c4b90ace 0x1f4447784eb1756) (w 0xe7c3e387bd15f2 0x13ac5738baa95f3 0xfe42954ae791de 0x340cd4b7b8802)) (q (w 0x136c28a82170452 0x10041fc852b09ae 0x1ef41da838106a2 0x14143cc83710f8e) (w 0x2ea43db4b818f92 0x14bc3e888d708a6 0xd2c20083f91756 0x2e1e20a87c70f7a))) (q (q (w 0x13b428a820b09c1 0x2440498b8706a2 0x1f0c5c083b900f6 0x1f2428287990e82) (w 0xe7c1b887c70f7a 0x1a125c0caf90f82 0x2e045c3c48116f6 0xdc43e387bd15f2)) (q (w 0x114c19d439f873e 0x2e060e082d495f3 0x27843df8af90fa1 0x126426187630f76) (w 0x2574286821295f3 0x5a4162450d8382 0x160429782e50472 0x16641c687cd0bda))))))))) (q (q (q (q (q (q (q (q (w 0x1fc07188d907a6 0x2234547844700fa 0x14343db812711aa 0x23042d2890d1286) (w 0x11e433786650cce 0x278436787d108a6 0x1eec28287990796 0x17b626183bb0ec6)) (q (w 0x1f425c4c48116f5 0x2be43e64b8f9756 0x1efc2f687c91712 0x10041fc83ab0762) (w 0x1f1c1cf8883082a 0x17b63e187410f7a 0xdc43e387bd11c5 0x22322f6c5ed073e))) (q (q (w 0x1f02471c3d31436 0x13e45bc45ed8bda 0x140c3cc8a150a12 0xf0c1a885010f92) (w 0xe7c3de87c706e2 0x157a50dc5ed0f96 0x12d425c87cf0a6e 0x1ef43e68487095a)) (q (w 0x2be63e585010f92 0x49c54784d30589 0x12a4287821496f3 0x2e861148212972b) (w 0x64445b8ba596ca 0x1f1c3de8b950962 0x2440498764916f 0x2de43db824d116e)))) (q (q (q (w 0x2be45bd852f0472 0x14043e485030f32 0xf0c1a883f90802 0x16943de87c706e2) (w 0x225c50d87d108a6 0x19bc332890d0cd2 0xe7c3e183bb08f2 0x1d0420a85ed0f96)) (q (w 0x17b65ca84b0873f 0x1f0245bc9e90a25 0xfe41f0439f873e 0x1f3451b878e93d3) (w 0x28de0cd82169437 0x1f4257cc22916c9 0x8ac27b87b911d2 0x12e451a85110432))) (q (q (w 0x1f1c3de83510872 0x2dec3e64b7986e2 0x204c4c284a7172b 0xd2c1cf84150fa2) (w 0x2dec23d84d4930b 0x1e3c23a87cd087a 0x1a0432888ff081a 0xb6416186110c26)) (q (w 0x261450a858909ca 0xffc20084350f9e 0x49c52286f716f2 0x70c0df87cb0f6e) (w 0xd4c20a8ba5035a 0xdc41d6835b0f82 0x1efc04887bd0012 0xecc3e18741073e))))) (q (q (q (q (w 0x2b9c3af443d873e 0x113422987d11756 0x1f1c3de87cd0676 0x1f2c20a87630f76) (w 0x1ef43e087c3170e 0x140c3e583710f8e 0x1e6428287c90f7e 0x2e2450d4611887a)) (q (w 0x1f241cf8353082a 0xf0c3e183510f82 0x1f2c3df86110776 0x10f43cc85030a0a) (w 0x10f61b887c70f7a 0x163a238c45308e1 0x23a438e87d108d2 0x1f0c3e08127166a))) (q (q (w 0x6b410c822b0f72 0x138428a87410f6e 0xf0c276848512ba 0x1f24282879915ae) (w 0xe041a587c70f7a 0x13b4253851088d3 0x25b22c7cad70786 0x11a2308c78f07a6)) (q (w 0xe7c20a83710b1e 0x1f0c229824088d3 0x1f0420a87630f76 0x11a45c787bf0f9a) (w 0x2bba120c7bd0f8e 0x9043a0458f85c2 0x1a0622984748483 0x6840ee80bb0a8d)))) (q (q (q (w 0xb045258581062a 0x2c1409382e116a2 0x282418b454788a6 0x15943e7475f8b02) (w 0xb6419082870ad6 0x145425a84e50b02 0x25b620a822b0a2e 0x235c01d8041042d)) (q (w 0x1edc16c81c105a2 0x25b43dc85470ebe 0x14641cf87c50f7a 0x19bc2d2862508a6) (w 0x19a444b86671286 0xe7c1d684150d02 0x1e645d587d1087a 0x9045c487c90a0a))) (q (q (w 0x1f1c1b883510f82 0x1f0c3a084690f7a 0x90629b88f88077 0xd441d386a90871) (w 0x1f1c3de83ff1106 0x1f2c28087c906e2 0x114c5b844698076 0x24c43c78b948a8f)) (q (w 0x129c2a384750cca 0xc5c10c84a78a2e 0x1efc1ac8353082a 0xec3e585010f92) (w 0x1eda2a3c7c1073e 0x14bc11c824d0582 0x103423a87cd087e 0x182c49888ff0f1e)))))) (q (q (q (q (q (w 0x26fa3afc61b0c46 0x1f0c3af83170a8e 0x1d943df8353082a 0x1f2c28087c906b2) (w 0x1f0421e839f0076 0xdc41a883f90802 0x85221ec7bd0f8e 0x8ac28b84ab076e)) (q (w 0xd4c20a84a68957 0x14043e487bf06b2 0x1f041cf803b0f96 0x8a42c486ba894f) (w 0xd442008469094e 0x1e643de87c706e2 0xdc601d87cb0a06 0xb641b88af90a29))) (q (q (w 0x1ee41ac843d0f86 0x1e6428087c90956 0xe7c01d87cb0a06 0xeb41cf4371975a) (w 0xe7c1ac8b64887b 0x1f2425c85170452 0x1e6421e83710a02 0xee01d87cb0a06)) (q (w 0x15ea1b8c22d0429 0xb843cd439f88a6 0x112c4b5840c887b 0x129e2f58b0a88d3) (w 0xb4a255c7c70a51 0xbdc2554529849a 0xb5406282d08a8f 0x1d7e0f685148bd7)))) (q (q (q (w 0x5423ccc4b90961 0x8f428f48f98236 0x12d40c189c292db 0x26424c2c4ad0966) (w 0x7b418649bf8452 0x285606181729413 0x2c8250dc24f0a65 0x63c1414ae7837e)) (q (w 0x5c40b7821695f3 0x2d960ca84b29643 0x2dc610f83cb0db5 0x2de610f83cb0db9) (w 0x14825c3c3a708d5 0x13942704b8f847a 0x2e964c98868972b 0x9c25d4c6950a41))) (q (q (w 0x8c45bf4bb1847a 0x186c48f8270976b 0x16542d58074976f 0x16ae10f8b5080eb) (w 0x2e5258ccb1905a5 0x26ac2be4b95835a 0x2ee625c84ae9357 0x167e29b84310b3d)) (q (w 0x29ea5ddc2ed1169 0x28fc28b4a7b932e 0x2ef625f8510947f 0x2efe5bd85490dad) (w 0x1acc27982ff0b0d 0x2efc2b6824f0926 0x14b429583310192 0x3ac2074bbf8a92))))) (q (q (q (q (w 0x2f0e177872a9783 0x6ec5e2c4ef09bd 0x2f260758600978f 0x2194009800d0ce5) (w 0x2f36112800c9797 0x1f84009800d0ed1 0x5c40b78210979f 0x2f460c08013001a)) (q (w 0xe403385eb0cd9 0x2b0a5e9c2130422 0x2b0e109821100ce 0x2f3a5eac3d31495) (w 0x6040b84bcf802e 0x2f662f58ac297af 0xb525e8c01717a1 0x2f6e0d98bd997b2))) (q (q (w 0x2f763a4875317a2 0x1d4c00680130cd9 0x15425efc753002e 0x162c5f0c587080a) (w 0x26ae4d5856097c7 0x345f2c0170ed9 0x2f9e3fc81b3037e 0x1fe4006801317c9)) (q (w 0x2fa61148ac297cb 0x2fae0c680f10509 0x2fb629683fd0ab1 0x144c28b83a30d75) (w 0x2296452856297df 0x2fc616b81e705a5 0x12ca5f9c1f105a1 0x12042574bf58902)))) (q (q (q (w 0x13cc5f08b5297ef 0xd4c2594b5385fe 0x2fe617f8b5497c3 0x16122a8c9f50aa1) (w 0x13e44df49f596de 0x2fee27984de96df 0x27ac16a4bfd836e 0x15442a94bff8366)) (q (w 0x114c22a87388aa3 0x1f7422a871e9803 0x301622987d09807 0x212a603c1b905a9) (w 0x3006600872908c6 0x302637585370dcd 0x1dca605c5490b0d 0x250c30a464d8c9a))) (q (q (w 0x30360e084e28c2b 0x2672550c5351541 0x235c5f6499d9802 0x303e00880190016) (w 0xc4a608c1910429 0xf410a4bb7976e 0x285650a8c13806e 0x2f7a60ac28304fe)) (q (w 0xe842354c178452 0x239c60cc40515e6 0x306e0f381eb0b16 0x1cfa60ec4ef09c1) (w 0x64c0c687550a0a 0x2d40c78754983f 0x2f12610c5030a02 0x5c2428c23836e))))))) (q (q (q (q (q (q (w 0x7bc1084c258496 0x1a40e54c2783d6 0x8cc5ef4c29842a 0x95c059826c9857) (w 0x161c60c858a84db 0x30b625c85129833 0x1d5a617c4a90421 0x11241bc84d3133e)) (q (w 0x19942d2890d0586 0x115408e84770cde 0xb641dd874f0e9a 0xbfc3a183090e2a) (w 0x1d4c27c83c71832 0x14043ab4c318e92 0x30d627585869867 0x1d8261bc4b90ea9))) (q (q (w 0x30e64b38b0900e2 0x11d461dc4530e99 0xdd41b688a0987b 0x1d245c4868486db) (w 0x30fe1ab84810ea6 0x1d4c3a4854b0d09 0xd5c61f8a870902 0x13c42ac86d68d0b)) (q (w 0x12041a583811612 0x114c20f8b10987f 0x2c24275875d0e9e 0xf7c3a6866d070a) (w 0x2f7a1efc74b079a 0x2c242718b1183d6 0x26a42af4c418902 0x2cfc38a84b50d56)))) (q (q (q (w 0x71c3b081e9029a 0x2f7a3b0c7430472 0x1d863b089a99846 0x1d84621cbc517bd) (w 0x3141c2874f083e 0xe1433688d70496 0x15343a6875d1882 0xf7c2958535080e)) (q (w 0x30fc1a8846f07fa 0xd5c3a586850eb6 0x12043a9874906b2 0x109c3b8435786a6) (w 0x6f60de8bde87bf 0x324342c6910cd9 0xff425c85588d23 0x6ec0de86910a5a))) (q (q (w 0x12042598bdf0aea 0x2d922acc3571142 0x12cc342800b0496 0x1a46226858a8d0b) (w 0x1d743b0cc310a29 0x6ec34285330ab2 0x2c445ef81e5036e 0x310c1ab8481037a)) (q (w 0x15cc3ad41bd8902 0x2dfa1abc415083e 0xc242c645598552 0xf4c3d6458d95e6) (w 0x1dc617b82d48d0b 0x2c46427841f1749 0x30fe20f84270e09 0x30fc388842110ad))))) (q (q (q (q (w 0x20b421887009883 0x311662088391887 0x311e42984210e19 0x3126387842110a9) (w 0x312e11283050641 0x2f7a034c0690421 0x30c12a4c4d844a 0x1aa627c28304fe)) (q (w 0x1a410a406b8386 0x31461d4807880d3 0x1d62629c23117bd 0x315e3aa8c55837a) (w 0x2fbc2b7840114f5 0x19242914a7b8ae6 0x2f42324c3d30ee6 0x10ec2b64c598922))) (q (q (w 0xd2424b834f0926 0x18f62f7863c8693 0x12aa14ac2950ac9 0xccc2434c5b8462) (w 0x13fe24a84fe890f 0x12aa045c08f0115 0x30fc6214c5d854e 0x28161978a04987f)) (q (w 0x2ef2359c0170d65 0x5fc5b74c43878e 0x30760db8c1c96df 0x27da548c98d1521) (w 0x123c5cf49f78652 0x2d5e2108b56973f 0x163231dc3270c75 0x5fc520458d82fe)))) (q (q (q (w 0x3d400580f69483 0x3de0c086b281eb 0x2b9a359c17f137d 0x16bc04349bf8022) (w 0x1f845e74ae78b2a 0x2f3e1778b688fc3 0x72a62fc2b30641 0x3186108806903d6)) (q (w 0x1db235dc3450d75 0x27ea631c0150032 0x2c0cc4c65912e 0x1254289419984aa) (w 0x246c35942558926 0x264248dc1f103ce 0xdc1414c67831e 0x130635d84c098d3))) (q (q (w 0x23b235dc06d1585 0x1b5a635c4b506a6 0x7940e3446f88de 0x1c64b38b0900e2) (w 0x19b20e3c4b90add 0x2c82636c0930122 0x2f340098c6f802e 0x1a2a5e6c2250302)) (q (w 0x31c60068013002e 0x121426f4c7390d2 0x20f43b9882c98eb 0x14dc41d4c7790aa) (w 0x204a63dc83718f3 0xb52409c5110752 0x1d825e9c1c117a6 0x304099476189f2)))))) (q (q (q (q (q (w 0x2b8c48c857e98fb 0x13e1bb804e9233 0x2f4263fc3cb02bd 0x8c42ac4c8185ee) (w 0x1c9639282d28ab3 0x2fb2554c4eb1551 0x13e42c54c838492 0x13e42a88b7c990b)) (q (w 0x321e0f582d08aa3 0x21a4432853710d9 0x20a429b8bca9913 0x3400980170d16) (w 0x5c0ba4c8b9912 0x3236248800d0026 0x2dfa647c01702dd 0x11644234c91844a))) (q (q (w 0x185e2ef86169927 0x1f3464ac5370f9d 0xb540378132992f 0x3743b9406f8bd6) (w 0x326e0e08bd89933 0x327608b81150b35 0x327e4ca88c90cd9 0x32864a18a8d0ae1)) (q (w 0x328e07b82fd05a9 0xb5a652c22d0425 0x8bc07b4ca79946 0x32ae06082d69953) (w 0xf41404cad8502 0xa0259dc2491676 0x32c601e8caf81ee 0x2d4a659c1b30421)))) (q (q (q (w 0x32d617b81bb119a 0x1dca65bc2d905a1 0x3c40884cb9884e 0x31a601c8c689977) (w 0x27aa65ec2490aa9 0x85a65fc2d700ce 0x32fc1684cc1831a 0x32b61238cac997f)) (q (w 0x330e0c680f704fd 0x9fa260c4c117dd 0x24c43b94cc5831e 0x3326231874e998f) (w 0x2a862238aa10afd 0x2f7a120c24108e9 0x6f43ab4ccb85ee 0x27cc2b94ccd8eb2))) (q (q (w 0x270a668c56f199f 0x270e14b842701be 0x2cfa669c23d04e5 0x5c3794cd58972) (w 0x1c2400687090026 0xda420b88b499af 0x11dc1cc81df034e 0x27c18b831908f2)) (q (w 0x16cc30d8665013a 0x1a3204fc5d50b9e 0x218400b8013001a 0x77e0d985ea834f) (w 0xda600b800d02e1 0x306428a4cd98302 0x1414281886e99b7 0x337e08c872899bb))))) (q (q (q (q (w 0x69a670c15111aa 0x142c2b74ce38a06 0x338a672c3210b0e 0x3454b817113b6) (w 0x32340c080170026 0x8c44af8ce5092e 0x228c54b4ce38642 0x276c0d388a38a06)) (q (w 0x340b78c8d02e2 0x156c5d280170026 0x338e67183050302 0x337a672c5490add) (w 0x14043f14cdf824e 0x5bc0b888a299cf 0x5c00681a70302 0x125427584f90026))) (q (q (w 0x33a628286709147 0x2172675c2fb0b0d 0x33a40068ced8a0a 0x33a4676801299d3) (w 0x33a4676801699d3 0xaa40fb8cd519d3 0x2f42676cce3191a 0x2a5c1158cef84aa)) (q (w 0x66c0344ced99da 0x144c2b48b7c99e3 0x33b4182823119c6 0x232c3df48a39146) (w 0x36c3804ced8e02 0x11543bd4cf381d6 0x5c00686890efe 0x343bf4cf58026)))) (q (q (q (w 0x1c5267bc013002e 0x1c7a67cc11d024e 0x3743ec4cfb8236 0x1efa67ec6f90e86) (w 0x33ce67986f701ba 0x19c267bc84f19ed 0x21740098017001a 0x340600b8bca99ff)) (q (w 0x145a681c08111a9 0x87c18b4d058796 0x9d2683c7f50dba 0x4645b94d0981d6) (w 0x2fee0dd8bfa9a17 0x9fa686c28f0629 0x2ce40a74d0f8552 0x20f40ac872b1316))) (q (q (w 0xb0c10082749673 0x17442e9860d120a 0x87c04088929a23 0x2e3e1e98b8e9a27) (w 0x3456282895f0f4d 0x23ba68bc95f1335 0x1a82241c483139e 0x97412185430bf6)) (q (w 0x2d1629a8b448bf7 0x15b268cc57f08ea 0x84268dc4970926 0x2a4268ec2d104f2) (w 0x2a4619983310686 0x246617784591231 0x112268fc2490a5d 0x63c61347af8f5e)))))))) (q (q (q (q (q (q (q (w 0x348e28187a29a43 0x11dc692c4551055 0xb6418b862311fe 0x349e393882d0776) (w 0x1d2a694c08102a1 0x116c3184d2b8102 0x139e27385809a5b 0x1e8a4e5c2eb1395)) (q (w 0x7c45ec4d2f8a0a 0x117c22d86329a63 0x34b622f8d2c9a67 0xa0a5c9cb930af5) (w 0x14646274d3581e2 0x2a160c88a849a6f 0x1b6269cc9390629 0x6fc65f4d3b82ae))) (q (q (w 0x34f609788fc997f 0x1dda69fc51f106d 0x31ec4b64d4185fe 0x269c2be496d906e) (w 0x179e2f3818a934f 0x84a6a1c1590e4d 0x14144194d458122 0x352628088329a8f)) (q (w 0x24c4e24d4b906a 0x31a40c682149a9b 0x190411183c098d3 0x1906319862d0b3a) (w 0xe241b081dd15a1 0x11dc23a858107ca 0x197447f86b5088e 0xb0c3d786130c16)))) (q (q (q (w 0xb84229812711d2 0x20146a8c82b1a9f 0x354e3f881ad105e 0xb0c6aac1271055) (w 0x24e44d78d578c16 0x9c0a949af8fe2 0xb0c08f80e704ea 0x34cc2e7891f0c16)) (q (w 0xc545b4842d0c36 0x201441c89391242 0xb843df8775105e 0x17743414d598fe2) (w 0x1d2c6a9882c8bbb 0x6b417089ae8d07 0x7ac5f749af8fe2 0x12644bb8d53985a))) (q (q (w 0x357611487769ab7 0x15d44d78d5f9ab6 0x130c2f8874b0986 0x26be3ec86830a5a) (w 0x15d46ac8d5f1a91 0x20b429a84c3035a 0x1f643a58683135e 0x1fc41708d38935f)) (q (w 0x356c10484ae9a73 0x15d4280883312ee 0x182c30d8d390986 0x20dc243823d057e) (w 0x6b434184c3135e 0x1f643f882e10f7e 0x20ac0938a468d07 0x114c41549af86f2))))) (q (q (q (q (w 0x13946acc5811a73 0x24344a189af09c2 0xb8418a861b0c3a 0x24e43a58d5f905a) (w 0xe042704d618fe2 0x152c5a44d6389da 0x358c5a585710ae6 0x357c143828f0e02)) (q (w 0x1dda6afc8071062 0x357c3a54d6589de 0x1fc43df8d61106a 0x26bc4164d5f906a) (w 0x49c16086130cba 0xb8424284e31056 0x19d26b0c837047a 0x25b4015816d023e))) (q (q (w 0x1a4c46d8cd30582 0x1dd4402891f0c16 0x20dc11e82e10aea 0xd9c1cb8ad08057) (w 0x2cdc2be81dd07da 0x1ad446f85630ac2 0x31ec015861b0d4a 0x20bc40288391272)) (q (w 0x20dc3f882e10aea 0x34e4484402b8f7e 0x20b41f6c2e106cf 0x1fc46b084990056) (w 0x357c3a587bf106a 0xb842648d5691bf 0x18744a182e11ab2 0x20b43f882e1062a)))) (q (q (q (w 0xfb61f6883292db 0xb8418a896d0c35 0x13ec3bb496d8fe2 0x152c5d389cf0d52) (w 0x25b41438939038e 0x201c41885011066 0x237c3a584c30aea 0x191c29d83d892db)) (q (w 0x49c08f851f0a46 0xb0407080e709a2 0x182c3498cd3057e 0xb8418a861b123e) (w 0xd9c41643d9847a 0x1dd440283d91272 0x1efc41b87f105c2 0x1a0c46f896d1a92))) (q (q (w 0xf6a1b3c74b0fb2 0x1124225864708ae 0x39c02e84d30b36 0x223446a82c301c2) (w 0x49c2e7860b121a 0x115e229890887b3 0xf8629983fd07c1 0x1122268c18304ed)) (q (w 0x1742266c581099a 0xec446a85150c2a 0x17c5d9453b80f6 0x235423b80e101ce) (w 0x184c2d188ff111a 0x84c0d682c30f5e 0x20b411584530a76 0x49c3ba88330a02)))))) (q (q (q (q (q (w 0x18561b089f68a77 0xef4223857f07de 0x1b64229847508ee 0x8ec417808f105a) (w 0x25a44a186650582 0x23542e885cf0c1a 0x20ac093851900f6 0x14d4557423b8e96)) (q (w 0x1a0e299852d079a 0xeec3d7c4a90a2d 0x19941158477042a 0x1a0c240883507b2) (w 0x14643ba880508a6 0x14ec11d882d024e 0x138a11dc74b1056 0x8ec3ec41c38386))) (q (q (w 0x223211dc3670f7e 0x99a1ecc453143a 0x10ac1de894315a2 0x2c8c2e88c3f085e) (w 0x1c04679888d07b2 0x114c0ad81590db2 0x20144198501105a 0x1852217c127105e)) (q (w 0x11d423b838907ca 0x25a43328a47088e 0x23f42e885cf0152 0x1ec048809311aa) (w 0x14ee2298127105e 0x1856446815919e5 0xf34223865f1182 0xaca341c1270a66)))) (q (q (q (w 0x257c10981591ab6 0x14ec34184810456 0x14642ba882d08a6 0x1d2c28c882b085e) (w 0xb6417382e50e4e 0x8ee1b387d90476 0x1a0e4a189691541 0x2b9246fc3030eed)) (q (w 0x25b60a882c300f6 0x25b24fbc07b0429 0x2362550c8c10b4a 0x39c02f8389098e) (w 0x291c23b858101c2 0x23fc35a888d11aa 0x184c30585a30cba 0x2abe22981270582))) (q (q (w 0xe241e883610c75 0x11d423b806309a6 0x19941628a47088e 0x17442e7860d12d2) (w 0x2abc17387270c2a 0x8f43ba882f08a6 0x1f6441681270f7e 0x134e3a588371056)) (q (w 0x55211dc3670476 0x20aa0aac2c31226 0x1efc1b3c775155e 0xb8411d8239155f) (w 0x1d2c41687d90fe2 0x941b089b495cb 0xe5402a83f70156 0x53c23a84770afe))))) (q (q (q (q (w 0x1ad409e813b02a2 0x182c2e585a311fe 0x46423182c10c26 0x131c3154ba785ce) (w 0x12644a182670c62 0xe241b0842b187e 0xf6421785d11646 0x49c30a8453144e)) (q (w 0x7dc41788051056 0x1d2c0ac8cf30e02 0x2e9c3938aaf05ca 0x1d2c402882f0eea) (w 0x114c591442b8a32 0x8e4215442f824e 0x134c57287d90476 0x1dda11dc82d15ca))) (q (q (w 0x182c4b6442b8612 0x186c6aa84d38b9e 0x15c45c28c0a8c2b 0xc5414389390a92) (w 0x18543f888071062 0x2bca30acd5d0856 0x18ae27c858b06e6 0x12ca4b6c8071062)) (q (w 0x1dda557c215076e 0xb646ae896d92da 0x8ec41d87d90c2a 0x25c0b146158e96) (w 0x1742c985ad010e 0x54416180e101ce 0x186c2e7860b1486 0x1efc3ba8805062e)))) (q (q (q (w 0x4643f882df03ee 0x185410c874b0e4e 0x11344cc45938fb2 0x20b423c84750776) (w 0x15242b884151696 0x199418a82871272 0x201c41884d30c36 0xe40cd44d38fe2)) (q (w 0x8ec269883a8073 0x1c9c08c87f105be 0x164c3ec874b0c2a 0x173c446882a89a7) (w 0x86414783190c36 0x20ea2c9c74b0f7e 0x20ec4b6823b0856 0x33cc2c985ad8476))) (q (q (w 0x1fc426987010e96 0x2aec68545938fb2 0x343230ac2df051e 0x25b65b985cf0c36) (w 0x1c042c986150e4d 0x1fc43df87d909a6 0x115450544d38e96 0x15161f485448b27)) (q (w 0x16b230ac4f90eed 0x29d43f845ad9aba 0x79c0f5858a9417 0x8ec41d82130eee) (w 0x186c505815100f6 0xb0430985a30c16 0x4643df8837047a 0x1f643f8872705be))))))) (q (q (q (q (q (q (w 0x16b6269874b0b5a 0x1f6411e84d3106d 0x1a8c68544d38f7e 0xe244da46a38232) (w 0x39c02f8a0b87ca 0x111c23a847701c2 0x23fc44688d5151e 0xb0430985a30cba)) (q (w 0x20ac1ae882d024e 0x20c4417880515e6 0x11343a588070eea 0x26c608c89b094eb) (w 0x38407380550b21 0x2b9608c8a4302a2 0x168c09e81db0b2e 0xa2416086130b96))) (q (q (w 0x201418b8315051a 0x1fc43df8775105e 0x1c9c4d88119089a 0x26c63a587bf14ea) (w 0x384073805d1415 0x2a3c223847508ee 0x23fc0a78151058a 0x188c2e7860b121a)) (q (w 0x2a3a505c1270c36 0x17402f82c51222 0x54407080e70b22 0x10ca02ec127029e) (w 0x1994223847507a2 0x1742e885cf12d2 0x5ec32a8953106e 0xa4414684370b2e)))) (q (q (q (w 0x20bc40282871272 0xd7407d87bf0eea 0x34ea1e8c7f1024e 0x201402e85970446) (w 0x190202ec775105e 0x11d423b83e50712 0x25a43328a8f088e 0xc6402e85d10b9e)) (q (w 0x20b40938a0b07a2 0x1c9c579882b06ba 0x26c416e82df05b6 0x1dd4418882f100a) (w 0x1d2c3f887bf100e 0xf9431c405d889a 0x111c137847505ba 0x343414c83190712))) (q (q (w 0x2c8c4b489050cca 0x17442e985cf1416 0x20b4093888d144e 0x2014579882b06ba) (w 0x201c3ba8831105e 0x1a8a137c28f089a 0x33cc137872705be 0x134c2d6805d0e02)) (q (w 0x8ec41d87bf0fb2 0x278202ec74b0fe2 0x15242c4426f8a6a 0xf46535851486bb) (w 0x10ce33785a513d9 0x134e27c837319b5 0x20da2d6c8071062 0xc143bb4639847a))))) (q (q (q (q (w 0x19042d687768c83 0x8ec41d805d0456 0xe541b0894680bb 0x11d423b83f115ca) (w 0x168c47f813b027a 0x354211dc1190b96 0x26bc24084e3035a 0x243441a88330056)) (q (w 0xc5430d85030a0a 0xb8441788051272 0x120466a402b8fe2 0xfb628283ec87e3) (w 0x11e427283bb0d51 0x15cc29a84150afa 0x16b64198977038e 0x11e429a8415150d))) (q (q (w 0x145c27283bb0afa 0x172e4198977185a 0x29ec2b984011481 0x20c44bb8c2d038e) (w 0xaa32ac833100e 0x1fc43d1882d07da 0x1743ec874b1076 0xfb625a8d048057)) (q (w 0x14544cb83a706a1 0x8ee11d8612874f 0x1a8e08c84630586 0x20aa488c96104e1) (w 0x5646228cf307b2 0x2014351872707b3 0x20ec3df8775105e 0x258601587d9105a)))) (q (q (q (w 0x26bc32f88c31055 0x2e9c6a18cec9187 0x230c54f8837047a 0x1efc3ba882f100a) (w 0x25840d68203105a 0x20d441d802b0fb2 0x1e8c28288330a06 0x1a8c393496180ba)) (q (w 0x1dd4417880502b2 0xac3ec883b105a 0x1d2c4b082970e02 0x2e9a351c7bf1072) (w 0x230c3938a9f0c72 0x1dd4417880502b2 0x1c0435181ad0406 0x1f643df8961052e))) (q (q (w 0x20ec416874b0056 0x14144198503106a 0x18e641c805d0f46 0xf6641683d91075) (w 0x1204038850b167d 0xb9c1ec87268d47 0xac41d87d90c72 0x8d468243d98e96)) (q (w 0x8f41b3883a8c73 0x20d441983f1106e 0x1e8c28287bf0a06 0x19d429a8b0086cf) (w 0x17442ce81c70d2a 0x33b44728293050e 0xb9417181590e02 0x2e9c39387a30102)))))) (q (q (q (q (q (w 0x8f441686390db2 0x20d441983f1106e 0x20bc3ba883b0f7e 0xf644bb8367100a) (w 0x1e8c3ec85030a0a 0x20b43a5802b00ba 0xa4e4bb8d048057 0x15fa171c2311579)) (q (w 0x189c0b6436788a6 0x17469743d98b2e 0x306461c83fc8ceb 0x1c428a8373139e) (w 0x140c41a84eb0902 0x1743d188071062 0x7e448849618056 0x258441b823d176e))) (q (q (w 0x1743d187bf0fb2 0x26c64b088329223 0x7f410088eb0625 0x24444d88837047a) (w 0x1743d187bf0fb2 0x19d43f889391066 0x23ae2a789ce8627 0x25dc27586a9118e)) (q (w 0x231e41988071062 0x5b428f85450a45 0x165c2ce86270d42 0x20d22a2c28d0512) (w 0x1e8c463c503118e 0x2efa488c02b00ba 0x24441894a0b8902 0x14144d843138cea)))) (q (q (q (w 0x120a488c05d0f46 0x161c2338af30976 0x140c41a84eb0b16 0x2444241c8071062) (w 0x1743d185051066 0xb7c39382d90056 0xc4e3f887d90626 0x231a488c5031069)) (q (w 0x1e8c18989b18a0a 0x120a189c02b00ba 0x8ec4f64a41860e 0x162c226874b142e) (w 0x13ac52087270c82 0x140c4b08835106e 0x1f643ba882f100a 0xac02e87a30f7e))) (q (q (w 0x1414419882d0626 0x166211dc05d0f46 0x8ea320c0850106 0x8ee189802b1146) (w 0x2f8a064c0c9049d 0x140c4b0883509d6 0xb64015805d0f46 0x15342c4423b8476)) (q (w 0x19d411d88328627 0x1e8c33a88c68477 0xae015823b00ba 0x1d2a02ec4eb0a29) (w 0xffc1d3423b99e6 0x114c0938682874f 0x8640d688e88ceb 0x231e0c78979042a))))) (q (q (q (q (w 0x353c0d68d5d0425 0x20b43ec882f100a 0x20b428c853b0986 0x231c41949618fb2) (w 0x14ec4b088350a02 0x14643ec882b024e 0x14ee015882d0e96 0x6b410188c3153d)) (q (w 0x14144198503106a 0x20bc40285031aa2 0x1d2c29d87a30fb2 0x2a8229dc83b105a) (w 0x2cdc48586bf0432 0x20ac1708453024e 0x20e441b87d9105a 0x353c0fc890a9187))) (q (q (w 0x231e28182e108a6 0x20aa485c0310221 0x201446187a3118e 0x20e43ec882d105e) (w 0x20ec29d874b106e 0x49c49186748a77 0x7940f784e09187 0x145c27d8b48918f)) (q (w 0x248e1e284fb8a2a 0xafa1e8c4e507a1 0x5e412e8ad1035e 0x15fc1c983ef173e) (w 0xd8430589430b02 0x2a6c529861b0c3a 0x5e622982e1062e 0x23fc1e8c3d10b01)))) (q (q (w 0xfbe30e86231286 0x2e724b0c2330eed 0xafe16182bf016e 0x18c03f80b311b1) (w 0x2a3c2c082c10726 0x2a6c6a788d5111a 0x250c4158453024e 0x18742e7860b121a)) (w 0x8b418b86d90c36 0x1dd441788050432 0x1f6441d82e1105a 0xb38986))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,15302230151),(9,15302230155),(11,15302230163),(13,657604719695413264),(21,12483739734),(28,126456052375695),(29,14564114486),(39,128103306305670),(46,139103993200816),(52,96768768655499),(53,1062978716488294539),(55,914334090999971996),(56,73450951463264431780536494),(58,1541626551262151097847801211600902),(69,80274080784430),(79,3200293065054567012813739536248985118822244366),(89,623992811054720046780209700895),(90,1425454),(95,116560246309013),(100,116010960470195),(105,8670987639222433071242),(122,12215058583),(123,15302287532),(143,123615100291544634567647238),(170,18136064199188363872485390),(180,10994736874783114616842),(182,194620672491619),(183,873790146729820294),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(188,170161124192848317613737095556240901537839),(189,14905419600110310195234),(190,873793445264703622),(192,1597612),(196,14351810109017361276934),(197,10847144907794660253702),(202,100067236438150),(203,126456052433063),(204,8929260061856313491623),(205,126456052375686),(211,15704883306),(216,1621353597059530792),(222,133606435250206),(225,1058470170803429515),(227,136905574113464),(228,1053937981860438154),(229,1053944578930204810),(230,1053944579064422538),(239,846779546028318867),(285,100065759379479),(288,37783396492990289057349692),(289,11289920813158069854226),(290,11289920815357093109778),(295,102266796662930),(296,133053390700723),(297,133053122240658),(298,1876144),(305,14020088496554242416693),(307,517249969341432039186687935647780430217282),(310,1378133375638200343),(311,139103993299061),(329,1121493073970118742),(330,13872496536165005320233),(332,1441187618846318617),(350,127008761110663),(351,52174511276858908223245567086349860904),(369,129206576488621),(393,1139544311153205436),(413,19109802627395240610011181250073083938),(414,14794739153262386675778),(420,16711983256),(426,1468229558448218118),(427,8560117965864955469854),(429,69520909383212929630978182),(430,1139547611231649980),(435,14020088509750865256508),(436,1026927379212492938),(438,1094503917571219657),(440,96218408689806),(441,15839338672),(447,1486246156249423882),(451,128656552321162),(463,14020088509751603503195),(467,8412710712440176263344),(482,1026937277300359313),(484,1589837196700614712),(488,114860940163919923525681212),(492,262474119626695491017844785186),(493,12470512451469814947858),(494,12470512453668838203410),(495,4464634531228745654297),(496,133605830836370),(502,11812348009),(503,11843602397581936394300),(504,9187573052624927637678),(510,133605831123122),(516,73752592536779443454320793),(524,122408203798455938494070850),(533,139100905775190),(535,37782510941179011878084630),(537,13023919262985399754778),(542,37783396492985339442847800),(546,127558852329607),(555,75264155229776005781004348),(564,27506309415048039130251290),(566,16913244316),(567,134156727894237),(568,12987070831177367224400),(575,1621353595046060072),(577,626472622208483092661764014127),(578,16242229475),(579,16242262243),(580,125903880405126),(595,511805285337479959051515661745160391819330),(597,12215222326),(603,13724936101522781667380),(606,136904701657289),(608,76171477288263967927828652),(613,69293514628534381390676508779802746962),(614,7708172341677700124820318760296474),(616,1396207697397170198),(617,9335079428677319393453),(627,14020088496555383291949),(628,1639370194860736556),(637,75264044941185760913391789),(639,1135037413930541228),(643,213862125977646),(646,8670911078028834889870),(660,1094478076094660755),(668,13872496542212319518776),(669,1135043458022162497),(670,127558852468871),(673,13724918087124272185396),(674,33798608172834084806772845579824859166915435003938),(675,869298644482179126),(680,1139547061408465069),(681,138555110105330),(682,138554908754132),(683,136355079839911),(684,1121502422638190765),(705,136355885326525),(710,76473561164692741804105885),(711,37783396411922745173434393),(712,14351864145614343323654),(713,12765583798204147130397),(714,14647012050793696149510),(715,14315123789751604543522),(716,14942159955973048975366),(717,15089733908562725388294),(718,15089887040847405711394),(719,309521584070576447955929595929),(720,3481903),(721,3514655),(722,3547451),(723,1860017436120989718),(724,3318025),(725,11806479192865622056977),(726,7708187234437712904649310737186876),(729,3481873),(732,3318037),(733,3350805),(735,3449113),(736,3514649),(737,3547417),(739,3350811),(740,3416349),(741,7708187234437417756744131384361020),(742,3547421),(743,3383583),(747,1116998272918749241),(748,106114683740217),(749,259998239548003133278107533346),(750,269902968788123804504984715298),(751,14794739135668052885538),(752,14499591248083033849922),(753,175934544551984),(754,25942769225122153660684405521167855167062856146970),(755,14352026281799475060742),(757,103366643761299),(758,69823841845915484492710030),(759,3350827),(760,15705358563),(761,3547439),(762,3186995),(764,11326598117525976858630),(765,36272091640008663909163026),(766,29319845722911877269700630),(768,2066283061724846407694),(770,3547447),(771,11548112178695171801122),(773,3383611),(774,3416379),(776,34760011924706101771681818),(778,16980484182),(779,11695686131284848214050),(780,80273610948675),(786,3547457),(787,3187043),(788,2028466291749516060052333485178886),(789,76472970679724600471167133),(790,14647165200672710262850),(791,3187015),(792,14942313105852063088706),(793,15052993570294320398402),(794,8707921672960638042284),(796,15570837649),(797,32040223946946570214768650),(798,2711851),(800,122406174417886809864421391),(801,3187027),(804,34760233285634986286137366),(806,34760196396652087829258262),(808,3514711),(810,9298280510623711019094),(811,11437373169657520209951),(812,2842911),(814,3514715),(817,80273610948709),(821,1558330689396105298),(822,80273610948638),(824,1035908187906162790),(825,1089951383434608754),(826,8458366497383650357368226083987487),(827,3481959),(831,3383659),(832,1585335794821455960),(833,1032515441575152628765896966170),(834,34760011924705551143452694),(836,702641815480746012),(837,1116972981198831736),(838,1053922586415644778),(839,139101174456492),(840,139104060145757),(841,3383667),(842,3416435),(843,3449203),(849,73450914551737146571890862),(852,136905037242576),(853,11585118278274758623261),(856,1950108670390165526),(857,1117022465396433069),(859,209463475404888),(860,10551947485560669724697),(861,7158129430351393734795),(864,101167352135815),(869,1441187618846343197),(875,134156727894228),(889,684627416971264024),(890,1666466560019677234),(908,121509995192496),(909,7711175920355039723542),(914,70729097265498520043225259),(926,3394610782210705539086),(943,129756332269741),(944,139100033490974),(946,819735405792378934),(948,837749804301860922),(950,864771402066083904),(952,869297544030929050),(953,12618090910408166268950),(955,1409110),(957,80273610948698),(959,80273610948704),(960,20106601897586841678289148997976522786),(961,64080595611984007657504902),(963,1896081970556502072),(965,10551947485560401289245),(967,12618090910408166268998),(969,76473708711639127818870984),(971,1135013220848730158),(972,136904701427878),(973,37783396492985339442855992),(978,73449401725068866288173190),(980,34759975017706601956188174),(982,27808651550416138681237526),(983,1040456322452422823),(1008,12483657786),(1033,1135035764528775309),(1044,1134987379708313724),(1089,1026942225639678146),(1090,2629919),(1091,176473696845846),(1092,37783396497493888617611320),(1093,157784281153584),(1094,1288079525166702614),(1095,1288165845353037846),(1096,846779546229465235),(1097,2398328957551734079502),(1098,102816283074587),(1099,3449209),(1100,3088705),(1101,1445722008624889912),(1102,4464634540573453647920),(1103,837722313356206107),(1104,1094503917638443206),(1105,16980582593),(1106,4464634536726975152184),(1107,4464634536726706651192),(1108,2892063),(1109,3088695),(1110,1288077324264349710),(1111,3579064711049407315990),(1112,207262304403512),(1113,6457108103609828458526),(1114,2028448957264014187371642338213922),(1115,1044931882318667918),(1116,129758144315587),(1117,15839617219),(1118,100615380738099),(1119,226513421869144),(1120,3547423),(1121,8458542304514273450104985848602655),(1122,1058448728514674830),(1123,129206173704365),(1124,828762948495417479),(1125,2066283061724846432270),(1126,1094478076094898346),(1127,10551947485560669921311),(1128,1058439924568932382),(1129,101167352135703),(1130,1288079525166702606),(1131,8965991420966902775942),(1133,11437526296992653131814),(1134,480377561656164984347566645382),(1135,106115556941910),(1136,70126110248358183530201282),(1137,34759975017706603835285526),(1138,1288059732078305294),(1139,139104596893867),(1140,4611978784841981575194),(1141,9335174032309725307074),(1142,1044962120432017583),(1143,139103993397456),(1144,1044962122311065775),(1145,75263971064079190686351406),(1146,139103993348298),(1147,2398346971950243561486),(1148,1288079523287638030),(1149,1139513522008596634),(1150,80273610948694),(1151,3514721),(1152,2892097),(1153,176478126571600),(1154,3449143),(1155,157786428899408),(1156,75264155229776005848113212),(1157,65288783350142316842180743),(1158,3383643),(1159,190771777732688),(1160,15704178735),(1161,2580767),(1162,851266649558089786),(1163,707150362641645626),(1164,37783211917454912755327005),(1165,9150436341506637160621),(1166,3579082729848245289008),(1167,3383607),(1168,4464634531777360658488),(1169,75264044941178063124013201),(1170,2810167),(1171,1292563883072208918),(1172,16980418780),(1173,3449175),(1174,2810143),(1175,3247018808625449877526),(1176,3383639),(1177,3088727),(1178,1292563883072307222),(1179,1292563332980850710),(1180,1116998272918667321),(1181,1040432131183337622),(1182,136351656386614),(1183,2892119),(1184,1589819052812451862),(1185,3416445),(1186,16912842876),(1187,14315123807345938333762),(1188,1292583126337929242),(1189,16980418748),(1190,1012661248707141040212998701062),(1191,846779546028261515),(1192,1012721393541574235948121702410),(1193,1139547611231617208),(1194,869297544769192109),(1195,133606032556210),(1196,103366643826827),(1197,6899852479376994861102),(1198,1062978718233223343),(1199,106115490054319),(1200,11879456854),(1201,1139547611231699122),(1202,103366642786331),(1203,1094504467595583658),(1204,3416411),(1205,2842967),(1206,2398346975798534291481),(1207,1094503917571162290),(1208,1135044010932404326),(1209,12765664863547799822362),(1210,1139547611231748312),(1211,136904834859094),(1212,1040432130981970062),(1213,1035891143059628115),(1214,1134992872366907451),(1215,8486340029205837258813),(1216,8929061886975671803965),(1217,15503745190),(1218,571996609764109550677930729494),(1219,1121524411998199942),(1220,1053905541636317280),(1221,85768349671451),(1222,16309330130),(1223,102816149790859),(1224,1117022465396867248),(1225,16711983288),(1226,842274297670213779),(1227,14564270256),(1228,9335174018565091754189),(1229,15704899680),(1230,16912711773),(1231,129206173802669),(1232,1441187618644942865),(1233,3039547),(1234,27808651550416137405849626),(1235,4612208495362153349176),(1236,129207784300574),(1237,37783396497499936803749944),(1238,842269899086995598),(1239,104579573337762635197145119),(1240,139104931725359),(1241,2398346977999235465242),(1242,2028448957264014187361744988487686),(1243,2028404384168011861222355525255174),(1244,13872496542762679066649),(1245,1135043453391888414),(1246,34760011924705549868064794),(1247,8929066404873044705419),(1248,9150639008432972570679),(1249,4464580488031405129753),(1250,8633913992245169733770),(1251,15200959387733858983992),(1252,1116976274834137143),(1253,123617277192009961460531234),(1254,6863008486290155315225),(1255,125358554357954),(1256,11585073224686030372890),(1257,3121467),(1258,14020088509751603503133),(1259,129207784136843),(1260,1441218405574565936),(1261,139103993348266),(1262,1058448728581857422),(1263,139102985822269),(1264,139104597401820),(1265,864757652734271518),(1266,1116999922856960055),(1267,139100838338653),(1268,14564352146),(1269,103915594293390),(1270,11585073225236054728730),(1271,139104060145781),(1272,129757875929289),(1273,138554908754137),(1274,139104597278893),(1275,96768768655375),(1276,4612208489316382900253),(1277,1693481561116835896),(1278,13872888388917220016184),(1279,1396207697464320022),(1280,9150449786876590481433),(1281,75264598447103409489559705),(1282,1026942225639629000),(1283,9150648036531136757960),(1284,1135012671898656924),(1285,9335174031210683621558),(1286,13872496542762007986201),(1287,113643639274792352479641625),(1288,1094477526070509718),(1289,1094477526070542490),(1290,7158142941701373878410),(1292,6715398548333900587023),(1293,8966135548799832473746),(1294,157786428899416),(1295,3579082729845963309078),(1296,1288077324264357913),(1297,11585118260681431556122),(1298,1094498968359362743),(1299,3394610777814538117142),(1300,37781330205426611837419534),(1301,84629271881429188815798289),(1302,1099011915513651410),(1303,1292566082363932698),(1304,1441220604597829661),(1305,1121529913381945557),(1306,136904701509808),(1307,8486322025257252274310),(1308,3579064714900986707990),(1309,113650833896797565388070968),(1310,113650833896797565388070937),(1311,1044949475645571216),(1313,1288061931101593622),(1314,3579060201952221806617),(1315,12765709902292852490266),(1316,3579082731499056414794),(1317,3579082731499056414746),(1318,57128644878783260614418486),(1319,601709890642780653210591010950),(1320,1099011914909311159),(1321,37782510941183410327478320),(1322,4612122915974116999197),(1323,1396214294534086678),(1324,2066283061724846440470),(1325,1950106469487820825),(1326,11437445235497895346198),(1327,157240564899862),(1328,3247018815222519611406),(1329,3247018808627060531226),(1330,63475320946320323218677814),(1331,4612122915974116933661),(1332,9150404751430072582169),(1334,138553297739929),(1335,1121530463540412625),(1336,73450914385104509913620614),(1337,1058448728716075162),(1339,194065882890254),(1340,1035929081647349934),(1341,5111783785897200194555966939070636),(1342,8707800018039761018936),(1343,1288077325875011610),(1344,2515308503280075497729613917339700),(1345,10588976081698453446681),(1346,127008761045127),(1347,136905574113496),(1348,1139547611231781084),(1349,869297544366366874),(1350,1711502556964552764),(1351,12765561280205473407007),(1352,138555110088899),(1353,1441218405574606873),(1354,15839133801),(1355,11678351406),(1356,8670996651920387014850),(1358,114856623742925006692909116),(1359,1094503917571096746),(1360,130872714015360478022459418),(1361,134156726722611),(1362,10551947485558790660121),(1363,18943527341844850648433164718503567378),(1364,1139539913106530491),(1365,26296534905579585715560462),(1366,238056951521336),(1367,1040455770549117094),(1368,299616249518986732073845473305),(1369,1292583676697788442),(1370,13960085613),(1371,14020462341507164897340),(1372,940939013525403965817992208413),(1373,157784281153592),(1375,1139544860908806301),(1376,12618009843415447429145),(1377,7158129430352400441490),(1378,101167351095319),(1379,14020088505352482938909),(1380,13318999627365622546498),(1381,4464503924087350042638),(1382,12617969311018800898073),(1383,103674724075314193145274424),(1384,269902968788159846498022473772),(1385,269902968788159846498022473789),(1386,13651113095330674655303),(1387,15772434637),(1388,7626953570371634206016490371997718),(1389,10589367913558135283737),(1390,129208186962093),(1391,136903694680181),(1392,940931153109909574209830920251),(1393,12765709898993713274909),(1395,163421989087055435124835434502),(1396,176478126538832),(1397,94907170881870340119027738),(1398,1703885830509216127492984450138118),(1399,4464548965583463874585),(1400,113652309244507546731610184),(1401,9335079443521531822237),(1402,128655074705455),(1403,1441220608355999797),(1404,1040432681274695830),(1405,2068969201561778894192116961984518),(1406,3579078226249758515226),(1407,1558361475721682970),(1409,1000293334364091801536485982242),(1410,14020966716625669070901),(1411,235851754471512),(1412,1094504467595583690),(1413,931043344219167655751412547668),(1414,846853145309220565352855535686),(1415,14020966716627279683629),(1416,125906430140503),(1417,4612208489316651565116),(1418,176478126571608),(1419,3579082729848245289016),(1420,76473192009122789901680778),(1421,29319845722916825340444701),(1422,1585335794821431325),(1423,1693481565412073560),(1424,7158124910807975280774),(1425,3579082725447916797974),(1426,139103993274569),(1427,96768768688273),(1428,846779545692643467),(1429,1058449279075721355),(1430,9187519004480590168217),(1431,122407096840658888262115334),(1432,1058449279075852442),(1433,1058452027854921882),(1434,29319808829428677921341469),(1435,14020088512500852293692),(1436,58336316063095148284993558),(1437,1094477526137757831),(1438,1121502422705299632),(1439,1044962122311057582),(1440,139104597278925),(1441,8929061901822569136274),(1442,136901546647641),(1443,12064621030353373036610),(1445,9187505488733100589209),(1446,1121523865061171353),(1447,1441220604597854264),(1448,1441220604597854256),(1449,9335169527061300076717),(1450,1089974476467519658),(1451,3579060207452397232153),(1452,842273746773524627),(1453,1139540462862180509),(1454,1139539913106366621),(1455,139103993200745),(1456,864788446912536720),(1457,122105197422654854925770786),(1458,8523413684433464967302),(1459,3579082731498653745226),(1460,4612208486566060326968),(1461,8966176069101918019757),(1462,75264155229776005848113211),(1463,1139547060603052205),(1464,941301804506161199),(1465,1288059732078313497),(1466,1121530462130856089),(1467,1094478076094898330),(1468,941305103041044527),(1469,133605831155925),(1470,139104597016749),(1471,869297544769175725),(1472,1058449279075868826),(1473,76473561164708136510693570),(1475,130306960687260),(1476,1094503917571219669),(1477,129756332138641),(1478,129206576324753),(1479,111829918476942290041921591),(1480,103375185313602399407587400),(1481,114860939934231394727460941),(1482,129206173147179),(1483,121509726724252),(1484,93696068076206599713513494),(1485,1288077325875011598),(1487,297140974714950986839901093940),(1488,96218878656654),(1489,127006881923177),(1490,15369437304),(1491,2535548817783202240660741470543901),(1492,1878064824006098994),(1493,9335110972568355045570),(1494,16644776141),(1495,4464580493531446706232),(1496,11437499272096421175334),(1497,32039522930116279035576326),(1498,106115422945453),(1500,136904701657254),(1501,170157800514327138535910310766060564185122),(1502,136905037054153),(1504,12617969311018801094687),(1505,702630267789516861),(1506,129207784284330),(1507,129207784399021),(1508,3209985700644520189966),(1509,133052450881650),(1510,1026926829792256142),(1511,4612208486566060294173),(1512,125356138160300),(1513,8670816494189584703518),(1514,34760196396652087829258266),(1515,774713153950924934),(1516,7158183480145401471146),(1517,7158183480145401471149),(1518,846779546095443998),(1519,1409054),(1520,127008760971335),(1521,1139547061408858300),(1522,12886310976),(1523,864793944537784384),(1524,7158124925653261443218),(1525,824256600088977543),(1526,1135043461848514738),(1527,1135035764528513196),(1528,102816283992218),(1529,1067455927970799786),(1530,1094503917571063974),(1531,1094503917638443174),(1532,9335142475223409205418),(1533,1139539913509134509),(1534,1139539913509036205),(1535,842269349196808334),(1536,138548934877277),(1537,837755298839748666),(1538,9297978721614351261750),(1539,846779545893945483),(1540,9298248963432396005392),(1541,1139547611231781052),(1542,1058470170803527855),(1543,9298276039463032807571),(1544,1040428282691043463),(1545,96768768532615),(1546,58639691477384140665700490),(1547,11879702558),(1548,76473265980763713637466300),(1549,76472970747285193159450795),(1550,129206173687981),(1551,100616522227742),(1552,100616521998366),(1553,129207784300717),(1554,71032878431554702776066195),(1555,130303873360038),(1556,70729023428980979902275750),(1557,11879456798),(1558,136905037242544),(1559,8597223194668955984042),(1560,139102248083486),(1561,15704317982),(1562,139104597401788),(1563,136904834859038),(1565,68725987057694),(1566,1585335794821431326),(1567,10201538649),(1568,136349643120727),(1569,16712040649),(1570,16644243545),(1571,1053925882802675799),(1572,1089954680358510679),(1573,1139516820946280621),(1574,106114751782942),(1575,1089973376754573478),(1576,1067447679351627914),(1577,12953460766),(1578,129208119345182),(1579,129200267509790),(1580,124806382346412),(1581,106115087343670),(1582,869296444452053046),(1583,9150454358654328373400),(1584,8744810635517526139046),(1585,107215269707840),(1586,1896143544348508216),(1587,74962108706231131907154087),(1588,828762948562706567),(1589,1040432130981437511),(1590,96217066496030),(1591,68915929842958964584693894),(1592,136354744074360),(1593,16644407416),(1594,1090000867968204970),(1595,1540364119910842390),(1596,1134973634403524694),(1597,1135040155125456982),(1598,85772310077578),(1599,14027030680),(1600,8412584596256037666991),(1601,9298276039463032807607),(1602,139102986404013),(1603,1067456478330634413),(1604,1135043461781430389),(1605,1135043461780963445),(1606,1859756),(1607,8412589090508473712774),(1608,869297544769167533),(1609,1089939836951568413),(1610,9150404784419448447030),(1611,9150675031733708955702),(1612,103367400738063698075312153),(1613,8670843516337842946223),(1614,123615100178952994481725446),(1615,56524071293057988377526302),(1616,126039704146252481790967868),(1617,8412557569159574298778),(1618,96218677125262),(1619,1026923530787463322),(1620,1026926829926490257),(1621,842270998262898835),(1622,842274297670353043),(1623,1026921882392559766),(1624,8412544060559849742471),(1625,842269899086995622),(1626,76473708734137883092770989),(1627,102816283967549),(1628,103367622207080622914215958),(1629,65288783485251954930679943),(1630,9298262511619103187123),(1631,842270998598623371),(1632,824254950485901447),(1633,8412544060560051110023),(1634,1040432681274720431),(1635,15237528568874922598422),(1636,68725718106141),(1637,106115557187614),(1638,127001244287006),(1639,9298280544163245916344),(1640,1135044011537268920),(1641,11437499272096421175318),(1642,1121523315976356014),(1643,11543969816),(1644,125355869692042),(1646,15705358383),(1647,85765866643483),(1648,1288115259294605326),(1649,139104932602040),(1650,1139547611231748280),(1651,126456320319546),(1652,15436447791),(1653,1139544861982597307),(1655,11812593836),(1656,8486322025807343607942),(1657,100065758928919),(1658,125355869569117),(1659,1409120),(1660,85768014356507),(1661,6862891406993494630427),(1662,102264782405655),(1663,15436447846),(1664,133056209191026),(1665,10551947470166701629457),(1666,15570698385),(1667,11806780977473848311855),(1668,11437373169657520111647),(1670,1441187618913443865),(1671,1121502422369714342),(1672,710595718614070529746301829142),(1673,2398328957001978265617),(1674,869298094524391520),(1675,1053948428294750304),(1676,940940824516322376055488479292),(1677,16711983320),(1678,56826413437437686773571754),(1679,1099011913835569335),(1680,1067480117562171565),(1681,11677818966),(1682,53332555776029),(1683,7711590288907844460592),(1684,1288055334031802385),(1685,47282154250255),(1686,122408351372412926619615298),(1688,71636012991137276994363562),(1689,123315045737123898500644930),(1690,828762947891437703),(1691,837770698042949747),(1692,68725987057750),(1694,6899789433930282745942),(1695,13651680549433143640114),(1696,139100906020950),(1698,96768768688267),(1699,15435743279),(1700,15435915350),(1701,15705358422),(1702,8633913992245169700999),(1703,20771337617174625256993328191460687903),(1705,76171514168240217020301483),(1710,11879702614),(1713,15772262570),(1714,15906725974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076535,get4 s2076535 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076535 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x197c35f89af1539 0x49c6a78aa1035a 0x20bc402882b08a6 0x2cc26182e1105a) (w 0x2ce3d187d91076 0x250c47f85010b95 0xb84416861d0c46 0xa1c28086548b97)) (q (w 0x20d46ae85cb062a 0x1f6441d82e10166 0x2ce3a587a30a76 0x2be413f80691429) (w 0x8cc0b245cb831e 0x14ec01582ab0eee 0x14142d646558fe2 0x188c4a188ff0caa))) (q (q (w 0x20b410c83170c3a 0x14ec3ec883b05c2 0x351a2d6c7f10166 0x14ec3bb84ef185a) (w 0x24443f880b30b5a 0x1dda059c7f10166 0x308c3bb453b96de 0x85229dc53b0902)) (q (w 0x13e411485150762 0x1404419818f0eee 0x14ee015853b106a 0x1ddc2a882291235) (w 0xb0229dc53b0056 0x173c305888d158a 0x16b609383170c36 0x2ca32ac0691829)))) (q (q (q (w 0x11344fa453b8a76 0xc5431188ff08ee 0xeec2c6872705be 0x144c28a83730ad2) (w 0xa1c3bb8d5d0c2a 0x2c8a2c6c7d9100e 0x46414080d51a4a 0x10ac47e8727184a)) (q (w 0xeec60a8c19031a 0x172c02e806b06e6 0x201c41884eb1aba 0x1ae2c6802b0fb2) (w 0x201c01585cb1a91 0x16340358d5d106a 0x1fc4416853b0e96 0x3bc47e406b8166))) (q (q (w 0x16361da89ea8a77 0x1542035c06b0f45 0x1aa30ac77703da 0x79c60c48d99a8e) (w 0x259c02e83730eee 0x13ac403883100e2 0x1b6230ac1f70c2a 0x10ac693821f0796)) (q (w 0x185402e83731832 0x201c41884eb11b2 0x24443f880b300d6 0x2cc03589b100d6) (w 0xa4e14986d880d7 0x340a215c9b10f45 0x144a30ac453143a 0x78c03a48d994f6))))) (q (q (q (q (w 0x35c06c839b00b2 0x290c09e82c30b02 0x23042e685a51286 0x464173866f0cce) (w 0x1cd429b873880eb 0x1ffc46d87cc81b3 0xe6e148831483c7 0x1c722e6c21f1239)) (q (w 0x6cc67748db8522 0x17e4122491b8426 0x16c090807f0bf3 0x2e6c14582770ee6) (w 0x1ee468480eb14fe 0x1dac3f687450fe6 0x24c433786051182 0x114c424428b8cca))) (q (q (w 0x158a50ac881135f 0x285e35283150af2 0x2ada520c0330221 0x29ae23a86671286) (w 0x29ac16c81df0955 0x204c0a64a6b8eca 0xb6425a80cf17a6 0x2e6c18a856518da)) (q (w 0x263c03d8a6b0522 0x230431280930762 0x11d433488970cde 0x1d145cd87b89027) (w 0x11d433788c11026 0x8e44e3481380f6 0xa445cd8bc90b9e 0x1fcc3e0874d138f)))) (q (q (q (w 0x204e03d881308a6 0x2f4c535c1b317dd 0x159416c84b505aa 0x1d7253ac291062a) (w 0x204c40187d1138e 0x26bc23a481380f6 0x1d6c5cd85cf0cca 0x28724d7c8810f9e)) (q (w 0x29ee5cd89c788a6 0x31b441489170eca 0x204c098812f0126 0x204e03d82b7135e) (w 0xb640ef8c510299 0x33c28a84e50b02 0xec404984530d16 0x5ea54dc849131e))) (q (q (w 0xc5c144828d0442 0x88c04f4a9d862a 0x2a7417682eb0b3a 0x186c23b8d331a5a) (w 0x2a765cd85cf0cca 0x24c54d812f0d15 0x2e6c2e88943131e 0x107c49e88810eb6)) (q (w 0x58c48d807b1026 0xb540dd84aa9027 0x173428182d90f96 0x2a6e3e087b908a6) (w 0x173c47f8b9b1879 0x2762550c61b0c46 0x29ec3f949d9843e 0x29ee55089d90e8a)))))) (q (q (q (q (q (w 0x114c0898a7708e9 0x29ec3e087411536 0x276253bc7410102 0x1d343a28453162a) (w 0x29dc53dca7b0102 0xa440408aaa94ef 0x1f443ae8a9b843e 0x26ba53bca771006)) (q (w 0x29de53b875b0102 0xef4144828d1775 0x3ac54e889311ee 0x1d6c10f80811557) (w 0x219c3c888011102 0x107420b893d1046 0x204c05a8a77083e 0x2af61e985209027))) (q (q (w 0xb6416a81e50955 0x1f0410c8453123a 0xa7c03e89b6958b 0x1894460831902a2) (w 0x19bc17682eb07aa 0x114c23a891d1496 0x4bc3b287c1003a 0x1d0456281130262)) (q (w 0x1f143b187bb0f72 0x2e40964ac58432 0x1f453f8bc10b8e 0xefc404874d0c66) (w 0x122c1f9845f08a6 0x15942b1847508f2 0x173c498889711fe 0x186c30f86231542)))) (q (q (q (w 0xa52550c2910632 0x17a4258818b096a 0xd4c25185990ff6 0x104403e807f0242) (w 0x225c0c18b9b14fe 0x19a414588c11262 0x114c23a866f0cca 0x1fb43a287f301d6)) (q (w 0x2b140c5caa10ed6 0x7dc10c8137056e 0x11d421f884a852b 0x24c447f8a7f1782) (w 0xc6430d86230b9e 0x200c3e8875d0522 0x48407489b68bd3 0x5440a9829f024a))) (q (q (w 0xbac31288c10632 0x11d42e6866f05da 0x1f042e6c08108a6 0x1d8c3dd87b90e82) (w 0xa5405a8a7b0f8a 0x5ea14ac2190bd2 0x29fc14685e9965e 0xbac31288c10632)) (q (w 0x11d448e866f05da 0x26bc03f884908a6 0x200444087cf0eb6 0xa5441188670f22) (w 0xbb42f442958432 0xc5c53f8b05051a 0x189446089430632 0x2692550c66f0cce))))) (q (q (q (q (w 0x18cc314859b0242 0x114c5508477077a 0x2aac03e807f1092 0x1e4440088810eb6) (w 0x105c49e882310ce 0x86414a841f083a 0x3da409c1631026 0x122465389a58366)) (q (w 0x3541408283031a 0x26540a881530226 0x6346138cc28913 0xeec420877b0a2a) (w 0x199423a847908a6 0x26544c784890b9e 0x2b160c182068913 0x35416a8283035a))) (q (q (w 0x5440a982d90226 0x18942f988c1062e 0xb4282835495cb 0x14dc2bc8b0d11ee) (w 0x12d432286370abe 0x202428b833d0bc2 0x114c1dd83bf107e 0x11d423c845f08b6)) (q (w 0x2b94329866f0d5e 0x18de24480b5043e 0x315a322c98f193d 0x140c28287570676) (w 0x114c32280b51603 0x2c3639d87470e9a 0x2c5633885010d19 0x84c0c6818f0382)))) (q (q (q (w 0x2d44c782151693 0x2c3431b807b0102 0x9243ff4637932a 0x140c28282810676) (w 0x12240a980b501aa 0x19bc46087ed0ed6 0x2c363f9845308ea 0x263c10a818d0ed9)) (q (w 0x2c3403d80810f3a 0x18de31b8745132a 0x2d4586c21f15c9 0x63434544898912) (w 0x2043d9898f042a 0x11d4337848900f6 0x1d6c4ca884908a6 0x329a244c6371002))) (q (q (w 0x1ece0df86378262 0x2e164368c691052 0x9b45c884a10a45 0x17d41e987730f1e) (w 0x113c4a384a70c5e 0x145c25a884b0aca 0x11e41dd83bf0722 0x19bc34d86af08ea)) (q (w 0x20410f8ae50ca6 0x22043ae8b85016a 0x1224413886b1006 0x329a136c995056e) (w 0x2fac13f89170412 0x114c420822901ee 0x2ca2244c2b708ea 0x1dcc3394b29837e))))))) (q (q (q (q (q (q (w 0x82414180d501e2 0x265416982d50492 0x9240c68672970b 0x3541e982810506) (w 0x2e14089814f088e 0x327c3bd899508a6 0x2e1646489951652 0xb640f6831717c9)) (q (w 0x2304498890d170a 0x122433786650c4a 0x21b43d944898432 0x265446484891052) (w 0x7bc63a8cdc8913 0xa0c11b819303ca 0x2e1605a8b3b01e2 0xc5c57b829f1605))) (q (q (w 0x25442e7861b0632 0x34b45c2877b00a6 0x20243bc88491a66 0x114c10c8995107e) (w 0x8dc0f28ca692a3 0x11e41df89509607 0x204572866f08ea 0x31525cec0b50432)) (q (w 0x114c5804bb78676 0x2c063a3873b0e9a 0x9b424480b5173a 0x2eee0988b02973b) (w 0x2e744368b851052 0x2e161368489132a 0x1ffc0a9824911a5 0x1414337833b1182)))) (q (q (q (w 0x1fcc22984750a06 0x2043a287ed0ed6 0x2d45c287451006 0x1a2a136c26d0912) (w 0x234e63484898f66 0x111c28180610c75 0x139413383d30886 0x11dc1dd83bd0a2a)) (q (w 0x105c20e884908a6 0x197c20f88671046 0x2b945c2c6bf0cde 0x234c05a821f0102) (w 0x234e20f875b1622 0x12264ca88c90911 0x21f458183d30cd5 0x2eec345466b9676))) (q (q (w 0x265442489510cd6 0x20410c8ae50cbe 0x234c4008489016a 0x2004440875b0913) (w 0x9b420f841d1622 0x19ae0b18813132a 0x158c18a857908e9 0x225c30d866511a7)) (q (w 0x234a4a8c5d30b9e 0x247c47f861b0d4a 0x150412248d38c06 0xb642fb879b1242) (w 0x8e405b82d3000e 0x9cc089805b004e 0x3ac5cd8a7f1a12 0xa444a888d30d8e))))) (q (q (q (q (w 0x1b2436a82b70d9e 0x1e20f86d30dd6 0x31a42fbc7b30035 0x12041f047b38dc2) (w 0x1b8c19d86e70492 0x114c28185050dca 0x248636486d50db6 0x1ece3d98b9d8d9a)) (q (w 0x265437088c90bed 0x17de4ca8163173a 0x1bac374841f000e 0x2c140bd466b8cd6) (w 0x88c4a1861b0c62 0x17442e783bd0442 0x114c5cd8a9d1556 0x1e4443388231092))) (q (q (w 0x1e00386e88443 0x24c5eb48139026 0x2d6410882150366 0x303c4324a9d931e) (w 0x1e6c0c08c8d1642 0xb6417e820f19b2 0x9e40c682d305ae 0x83e143898f153a)) (q (w 0x54403d8b491539 0x83c0898131025e 0x2f2a54ec28712a2 0x2aae5ac8a110452) (w 0x634104891705ad 0x14dc2298aab04f2 0x225c47f856308ea 0x86418c861f0c46)))) (q (q (q (w 0x2f72555c287056e 0x2aac1078a9d0286 0x12d41dd8a3e841f 0x225c47f856508f2) (w 0x87c18c861f0c46 0x58c143820f016a 0x6cc17e8d1c841f 0x5bc1424a3f97a2)) (q (w 0x60400b800d0026 0x8a451f4a9d81ee 0x2c0c28b4a3f90da 0x11e408984b50776) (w 0x225c47f81510aca 0x186c30f86230b9e 0x2d410f80810632 0x21b43ae8a9d147e))) (q (q (w 0x58c143841f041e 0x28fe0498216841f 0xbf40d988dd031a 0x2c860f4814c9557) (w 0x5440898b49994e 0x20418c861b0b9e 0xbf455580b5043e 0x21a4412875b18e6)) (q (w 0x2e760b18287041e 0x2ca4555800f0ed9 0x2d225ddc2fd03be 0x271c3f94b4985fa) (w 0x2045a4811302a2 0x2f9420f8bbb016a 0x1fe43a288031002 0x42c0838163173a)))))) (q (q (q (q (q (w 0x1b325cec66b1026 0x6c490800f1556 0x58c5a48131025e 0x1bac3748a9d083e) (w 0x42c4098b9d0dc2 0xc52335c66b020e 0x186c53f84750272 0x180c48f85a311fe)) (q (w 0x29fc4b282728273 0x3ac148895111a6 0x107c1868bdf0956 0x89c0d98b268d9b) (w 0x79c18646cd8d9a 0x28ea409c2d305ae 0x173c1dd88970c36 0x25960a788af0ba6))) (q (q (w 0x3ac4b2811b1095 0x1f4439c875d0522 0x1b3620f86cd1477 0xf42593c78b1091) (w 0x17442e789430cca 0x1cdc231875b164e 0x2204177888102ae 0x55c36687370f9e)) (q (w 0xe5445a43d18cd6 0x19ac11683d0872b 0x23043c587f287a3 0x107c23184750cde) (w 0x200c40087210f72 0xf2c55b46cd8e8a 0x8643338943156f 0x118c1778a6708ea)))) (q (q (q (w 0x4b25cec41f0e3a 0x54a5ddc5950b8a 0x25444698d09040a 0x107c5ce829101d6) (w 0x1c541488a5491a7 0x28ec20f88d30e82 0x45432048d3883e 0x2d8c4608b9b14fe)) (q (w 0x295423a82890cde 0x160251dc46314ce 0xa245b186310726 0x199418b84771462) (w 0x17442e789430c36 0x28ec20e8417164e 0x1f3c3ad846305de 0x219c3c888810e6e))) (q (q (w 0xf4405a88d31046 0xf4633581570d9a 0x234e0df80891949 0x2245ff4b9d8d12) (w 0x204c1248bcb0ce6 0xa0416682128ce7 0x53c0a880d500f6 0x19cc3228bbf8226)) (q (w 0x199c4608943166e 0x299c23a82190cde 0x26545ce846305de 0x267448e46459192) (w 0x89c07b82d105b2 0x6fc04482130432 0x107c322886d1052 0x297a322c8c9132a))))) (q (q (q (q (w 0xb5c2e7867381aa 0xc5c07b861b0502 0x2241098219044e 0x1d6c34582ef037e) (w 0x191443488810e6e 0x204a044c9951192 0x2cdc39a82278492 0x15ec26287328c8b)) (q (w 0x1cd406c81bb0a3e 0xb4c11c824901ee 0x250c32282d905aa 0x11d433286670d26) (w 0x1cd2322c99d0e5e 0xa04124872917aa 0x19bc460814f01aa 0x107c089899d08ea))) (q (q (w 0x191620f87150c8a 0x13845cec3ab0a29 0x21dc07b84ef0376 0x2f4e409824910ca) (w 0x218c40f859916c5 0x38c14082490f1a 0x53c041808501aa 0x2f4c0898b0102a2)) (q (w 0x23044a18b370a06 0x86414d866f0cce 0xbbc5338a5508ea 0x22405a864508c6) (w 0xf3468f4083883e 0x2f4e0f582d48c8b 0xe144cf4c0f83e2 0x30560e282d5061a)))) (q (q (q (w 0x64c0dd84851789 0x20a4078828301ee 0x204c281887b182a 0x21b405a8995044e) (w 0x21fa612c0830112 0xa04124884b17aa 0x19bc460814f01aa 0x3094089899d08ea)) (q (w 0x20e20f80830eba 0x21ca612c50310f1 0xa0c0c98c278a0a 0x30546124c3981e2) (w 0x2d44ca8c390d16 0x30e60ab80830112 0x53c42486830ba1 0x44c124828101aa))) (q (q (w 0x31462808878987b 0xc5c62bc1ff02a1 0x2b8c32f86251182 0x30f443e884907a6) (w 0x118c1778c390226 0x20c44087370eb6 0x20e0ab8089016a 0x13140d4849b07b1)) (q (w 0x147c2af82f305e2 0x14dc59b89d50ac6 0x1fdc11c82490ffe 0x250c33286930ed6) (w 0x11d433488970cce 0x19cc409408988c6 0x19bc46080890502 0x1c84231841f08ea)))))))) (q (q (q (q (q (q (q (w 0x1d14044c8011006 0x19ac0ab83d10106 0xb540f58a7c87a3 0x1e6c45382d90776) (w 0x204c124873501b2 0x17c26a43d994aa 0x1ccc2cc847b035a 0x5ec1248bed119a)) (q (w 0x15dc0d280d916d6 0x2bdc2b2856305b2 0x19fc44b83150632 0x19bc33286690c4a) (w 0x1c5c3968723050e 0x267423a405f839e 0x3a4071805f01b3 0xf64089814f02a2))) (q (q (w 0x1cbc38a82b1153a 0x107c1438a5512a2 0xf3457187f280bf 0x14d429b87ff1a3e) (w 0x19a448688970ac6 0x1b3423184750cca 0xa1c02f87450e42 0x8e4409405f883e)) (q (w 0x1356139811307b3 0xa1c075813912ca 0x15de39c8803083e 0x2d4339c50310f5) (w 0xb5433fc1b30376 0x19bc312831505b2 0x1ed2366c80301b2 0x1ec0bd8641135a)))) (q (q (q (w 0x15941748219034a 0x225c18a831902a2 0x19bc33486251182 0x73c3ca886b104e) (w 0x44c4b280e301b2 0x15dc3e88a9d0d9a 0x200c43687390eba 0x17e143841f00be)) (q (w 0xeec2c084e51715 0x23fc23b8c7305d3 0xbbc30e86231286 0x220439b8a3108c6) (w 0xa1c083805f1002 0xf46335815707a2 0xb4c2bbc2fd19ed 0x88c2f4883c8c83))) (q (q (w 0xc5418c8af705da 0x1fc2d1861b14fe 0x9cc5e48603123e 0x3ac406877d109a) (w 0x8e432045e98e9e 0x17a642b88590bd2 0x864335c0930429 0x276418c8183016a)) (q (w 0x173c482861b1a12 0x4bc53f877f0ba6 0x175c2f481130262 0x1fd43a788570f86) (w 0x14841e9883c8bd3 0x1223dac6930d9b 0x15c04d809d06ca 0x54c07480e30b32))))) (q (q (q (q (w 0x256a04dc5a902a2 0x20405a85999192 0xc4416a817b0136 0x2cdc4a8c2d905da) (w 0x3ec3da85b10d6a 0x8e4406877d109a 0x92442a8537048e 0x259614f829b0c82)) (q (w 0x19524d6c7b50d49 0x139405a821918ce 0x213c2be8d07062e 0x1ad430d87f5101e) (w 0x1ed42d8895113ab 0x20343be884d01f6 0x215429b82470472 0x1b743a786410492))) (q (q (w 0x215c3fa829f0536 0x5b4261899a92a3 0x165c428862711e2 0x147c176847b0936) (w 0x17442e7869513aa 0xa6c14f84b512a2 0x21344d685630abe 0x215429b82390efa)) (q (w 0x215c3fa86410492 0x42c5a48cf682db 0x7743c0449b909e 0x1ad42be8317072e) (w 0x2821cbc61b15ee 0xe441cc807f0092 0x5ec2d484190136 0x25941cb82ed0622)))) (q (q (q (w 0x1df442680fb053e 0x2bdc2d88423101a 0x215429b87b50c36 0x12632082390492) (w 0xb6405a859905a9 0x186c02483151342 0x14dc12382390f6a 0x126320824910aa)) (q (w 0x1242e886950d99 0x215429b849b02da 0x215c32082390492 0x26e3fa874f0dba) (w 0x2042908ae50d35 0x1e9c29b83d3043e 0x2cec464823910aa 0x542050c0f10502))) (q (q (w 0x1e9c04089a1110a 0x2841438cf71556 0x4c4097877f107a 0x1d3c2f4809b0226) (w 0x216440788570fea 0x26e0b183d10dba 0x173c48f84d514fd 0x175c0758a310c36)) (q (w 0x1fd4395874f0f86 0x2a542af40a190b2 0xa7c10c84e5072e 0x28c418b857f0afa) (w 0x1ed430d86a50d6a 0x8e412488550a6e 0x1df442688130623 0x1fd439582ef101a)))))) (q (q (q (q (q (w 0x1a0c42a439790b2 0x267441e8b370733 0x3540a785d11286 0xc4408988590502) (w 0xbbc406877d109a 0x2bb2188c8590e56 0x4ec2a0853f00aa 0x17241778b69027a)) (q (w 0x3ec4ce8a310c3a 0x2164089880d0efa 0x54407480e30e56 0x28c430d85cf029e) (w 0xe5c0898311050e 0x55c395874f0142 0x1fd442b88590136 0x2f4405a405587a2))) (q (q (w 0xc4610c809b83fe 0x105401d891d1736 0x2e6a1cbc9930ae2 0xc5c10c84ab0136) (w 0x15fc35f86250137 0xe5e4c983970a6a 0xf7409685c70c8d 0x2dc52e43d18172)) (q (w 0x171c317812d06aa 0x15f42468633128e 0xc4418b861d1286 0x10741928029173e) (w 0x16c1e88bc10826 0x3ac1448b9b14fe 0x117c22d84530f82 0x156c48f8931072e)))) (q (q (q (w 0x26436d43d19326 0x106623c87c11736 0xf4404dc61b0135 0x250c68c43d19326) (w 0x108e2e786650ba2 0x2e7c24dcab50af9 0x10441dd832906be 0x117c10c84791782)) (q (w 0x104a26ac0eb08b6 0x1e122ccc3250652 0x34b4280817b0972 0x12340ee859915a2) (w 0x15c42b985350afa 0xa2426a8415083a 0x116c22987c101d6 0xc5c0d0842308be))) (q (q (w 0x250c495861b0cca 0xf442e885d30b9e 0x59c13b43d18ab6 0x4b42e2859502d6) (w 0x104402d802907ae 0x2e6c53f8bc10b32 0x247c49887c101d6 0x199420c831689ab)) (q (w 0x148220cc4d50c36 0x171409683d7016e 0x250c2be848d0c5a 0x16c18883170c3a) (w 0x3ac5cd8a7f0b32 0x264c49886930f82 0x10742b885350136 0x116c2298419082a))))) (q (q (q (q (w 0xf444c9839708be 0xbc25183548137 0x146c4a382770c5e 0xeec1af849b091e) (w 0x117c23c8bc10822 0x3ac2cc821908b6 0x13140b5851e825b 0x7746998ad10b3a)) (q (w 0x15c429a857d091a 0x16640968415083a 0x1f040d080eb0512 0x117c22d8453062e) (w 0x2414495861b0cca 0x173c21186951286 0xf4404d85d10ba6 0x9c05b8bba8137))) (q (q (w 0x9cc2cc805b02ce 0x3ac5cd8a7f1a12 0x24c41cb84530f82 0xc5430d85cf123e) (w 0x85405a409b8136 0x86403d818303f6 0x5ac05b85f8825b 0xc4604086da83f7)) (q (w 0xb4c16c82fd0135 0x33721e8c137056e 0x106629383d799aa 0x43406885710aaa) (w 0x6ec0f480b5029a 0x26c17e82d50366 0x55c1e88137056e 0x116e0498c108137)))) (q (q (q (w 0x3da04dc09b00a9 0x135602a849b9326 0x33c2b8841904a5 0x7a405a814d021a) (w 0xf4426a81b30376 0xb6416a805502ae 0x2bd405a409b8136 0x2d21e8c1b30376)) (q (w 0x106610c821f1586 0x107420b83bd0c65 0xefc69944d588ee 0x245a2bec47508f2) (w 0x16a64c982b7001a 0x2f2c2d8cc8d07c1 0x16a4229844707a6 0x33722d4c12f0226))) (q (q (w 0x6ec05a85c7985a 0x16a40d981eb03ca 0x29fc2e8896905a2 0x84405a45a98226) (w 0x17e60c1821903fa 0x105c6998b930c65 0x105c2a18627883a 0x20fc2ce86a10afa)) (q (w 0x123445a46cd8db6 0x107420b8b9f0af6 0x291c23a84770712 0xc5c17686cd08a6) (w 0x59c0cf82890bf2 0x94c13b82730a32 0x156c2d48239059a 0x17444a18969025e))))))) (q (q (q (q (q (q (w 0x173c332861b120a 0x29fc2e9892b0b32 0xc622d4c0eb0226 0x15f2111c28d0446) (w 0x1de4111859d0c4e 0x2b42366c6db107e 0x105c2468781898e 0x11dc2bd8389083a)) (q (w 0x1b342298a4708ea 0x55c2d446cd961e 0xf3c3c045a98286 0x250c52384470af6) (w 0x17441de83bf12d2 0x2546229814f1646 0x1f244b2c5050169 0xc401984b3042e))) (q (q (w 0xbb42114031806a 0xce229814f12a2 0xb3412985270061 0xc41e882d08063) (w 0xcc06a81110956 0x1f0401d85710a6a 0x1f143dd86cf0eca 0x4bc0a081430b52)) (q (w 0x55c04d81130262 0x2fa44b2403180aa 0x1d2425c8bdf0eaa 0x2d460b85168137) (w 0xd5c2a58b01139e 0x1d244c9809b0ade 0x2d428187568137 0x2f7c2d4c1b30376)))) (q (q (q (w 0xb4404d825292a3 0x26e097814312a2 0xb524d6c5030169 0xbf45ef495192a2) (w 0x15404d895113ab 0x24d453f40318062 0x102c23a409b81d6 0x23fc0a78a5d888e)) (q (w 0x186c31185cf121a 0x3c22984190632 0x26c36787650f82 0x2ad60898239059a) (w 0x2c141e98b9f0d99 0x186c33284470b32 0xef44b489431256 0x2c8c2e885d30b9e))) (q (q (w 0x105c20e80eb14fe 0xf442554aed88a6 0x15b42498bd087a3 0x1b3405a85350366) (w 0xc64175821903fa 0x19946848599062a 0x250c482892b0c36 0x17442e985cf12d2)) (q (w 0x1b361e880eb14fe 0x50c0898ab505a2 0x169a55ac131025e 0xc54255861b01d6) (w 0x1e22d3c2d905fa 0x7a403280f7069a 0x8e42d382d5029a 0xef4247863283d3))))) (q (q (q (q (w 0x11dc5b4841d082e 0x16bc229808708ea 0x8142cd85951776 0xadc36680b700b6) (w 0xc5431188ff02d6 0x2e6c6848599004e 0x3ac2e7891f1262 0x169c18a84ab0c36)) (q (w 0xb5c16982d905fa 0x21e09b8ab503d2 0x243447f8a5d04e5 0xc6430d8623123e) (w 0x16a416884190472 0x44c097874d08a6 0xb5205bc2fd0e92 0x2f7c17e80b71642))) (q (q (w 0x42c04386c70e82 0x1540188287021e 0x185c17a403182ae 0x2de5a38354810f) (w 0xc5c04381cf01ed 0xb3404d84190512 0x21b443582b70472 0x186c111800f0f2a)) (q (w 0x1f440898a7f0b9e 0x21b433f800c8217 0x50c414810b05a2 0x1bac09b8131025e) (w 0xc5a085c75d02ae 0x241430d82770bf2 0x3da0f4c5d30b9e 0x21b465142f585fa)))) (q (q (q (w 0x21b433f80f68833 0xbf44a244198832 0x42c20c859b85a6 0x141442140318062) (w 0xa0c05a81930217 0x26543bd80f11192 0x218c5cf80328833 0xf4c205841d077a)) (q (w 0x11d423b8327079e 0x19941758a47088e 0x17442e7842312d2 0x3da2d3c4530ab6) (w 0x2d45df85af8452 0x44c4c981510102 0xaac2d384188bf3 0xaac2fc82490226))) (q (q (w 0x105452082828833 0x106400d85f701e2 0xca20cc2ab132a 0x245c30c86630a6a) (w 0x42407885710036 0x50420c828101aa 0x55c15b81130262 0x337200dc2ab132a)) (q (w 0x329c05a81bb0326 0x3c4464800d0506 0x87c4c780b48067 0x2d2407b41418432) (w 0xaac4c98571021a 0x10665a4800c821b 0x19616a80650299 0x10640b982f585ea)))))) (q (q (q (q (q (w 0x43465e834301a2 0x169e15589951326 0xbf4078801317ad 0x169c16b82d30502) (w 0xaac4ca89930036 0xa0a00dc03100aa 0x4c433680f1183e 0x275403245a7932a)) (q (w 0x32f406884190cda 0xaac4ca8993021a 0x185c4ea82d28c2f 0xc4155801b0b4e) (w 0x141443a401b80aa 0xa0c05a81930b4f 0x4c441480f11192 0x23da30bc2ab132a))) (q (q (w 0xbd441446cd8102 0x43465e80d10832 0x166c15589951326 0x154018801b0c2e) (w 0x4442a580be8037 0x13d427040318ae2 0x13d6062813285eb 0x29405184fb01ed)) (q (w 0x264c2b880310a96 0x230453f40a3802a 0x105423a866f0076 0x3e44ce82530146) (w 0x44c06284f50012 0x28e02a801b02c6 0x264c297854b1245 0x24645a28a4a814b)))) (q (q (q (w 0x1c743e687c107a6 0x15c227ac42314fe 0x5405289e90a4a 0x44c27a813307c2) (w 0x6406380a48a4b 0x44c4ce84f50a4a 0xb4416c830d03da 0x264c0f28922814b)) (q (w 0x152c00c8993002e 0x26f439445258a5e 0x13d4177871d0e6a 0x267409980c70a4a) (w 0xe5a27ac06d0226 0x13d405243978846 0x6c0b180550146 0x178431f83c08147))) (q (q (w 0x21ac41384490712 0x9840d08394814b 0xc5c18a813d039e 0xe5616c830d0276) (w 0x212c04b81130149 0x2c8c23a841d082e 0x17444b480eb133a 0x1f4453f85cf0cca)) (q (w 0x7b449143c18226 0xf0227ac2d1061a 0x28e00d81630146 0x24340a7840b15c5) (w 0x2954518861b0b9e 0x17721e0c71d0f82 0x1c5c133819d098e 0x291c1c48d090b32))))) (q (q (q (q (w 0x1ca417682eb083a 0xc6418a84750e5a 0x24ac30d86651462 0x173c4b48943120a) (w 0x29fc59185d10ba6 0xbae4ce83c101d6 0x186c51889730e51 0x29fc2e885cf12d2)) (q (w 0xbae4ce83c105d6 0x21d21e0c1130ab6 0x7ac05a8187185a 0x86416c82d10366) (w 0x186c6848319062a 0x174c2e78239120a 0x1f444a28a7f0136 0x15405182870782))) (q (q (w 0x3292051c01b0226 0x2d43ab808f11a2 0x24243aa85050a02 0x1c5415b8cc905de) (w 0x28c292c75d0783 0x28e00d805502c6 0xbb4246859d0c4d 0x17444a184230af6)) (q (w 0x11d420a85710a6a 0x9dc0b385cf0cca 0x24ac2cc88130472 0x174c1468289120a) (w 0x3ac2ad8a7f05d6 0x259c39942eb933a 0x2d428285030e62 0x108c5cd807b13d6)))) (q (q (q (w 0xb5416c830d03e2 0x185e0df86888b37 0x6ec0d989ad0e65 0x166c48bc49b0c7f) (w 0xa242cb459b9026 0x15c429a8b69051a 0x28ec04284150b22 0x73c03d8bff016a)) (q (w 0x20fc3bc88091736 0x45408d8423072e 0x166c042c2ef022e 0x1cc208bc2eb133a) (w 0x272a1cbc5051212 0x9cc2bf8627051a 0x1a4c30288ff0d6a 0xf64290869b0d32))) (q (q (w 0x193420a85710a6a 0x1c5c39a872907a6 0x3ac04287230e5a 0x2164ce82eb022e) (w 0x21208bcbff0169 0x21602a801b0146 0x246435e840b160d 0xec2b885350afe)) (q (w 0x108c3e0811b029e 0x21438e846305de 0xb52042c01b00aa 0x1cbc16c80f70c7e) (w 0x247c30d8a31062a 0xbae11c80eb04e6 0xf4416a81ed156d 0x28c430e89430956))))))))) (q (q (q (q (q (q (q (q (w 0xbac38e846305de 0x58c04282871026 0x27e2042c0a30036 0x15bc2b98535082a) (w 0x1414484875485d7 0x23c5ff8bde87b3 0xbbc0b183d9016a 0x28c00d80550e2a)) (q (w 0x118c38a440b810a 0x6c042840b0b37 0xb5433f8944810b 0x1074052440b85b2) (w 0x4ec223847507d6 0x173c2e489690cca 0x46c3c58b230ba2 0x30b2052c0eb1096))) (q (q (w 0x292313c1f103da 0x1ce40b180970816 0x2e6a052c99d0eba 0x2943e8440b943a) (w 0x21600d80a3010a 0x196c2b886970de9 0xf4c5258447082a 0x1ca411c87350147)) (q (w 0xb6417782d1119a 0x1c5c1cb8ae6814b 0x328430e46f58e46 0x7fc5338317082a) (w 0x38c65280b50dea 0x108c0a7815101d2 0x14c033806d014a 0x25c089899d0266)))) (q (q (q (w 0x58c1e082ab132a 0x26544648616812f 0xb4c1558916814b 0xf0616c82ef05aa) (w 0x2ffc052830d05a9 0xe5c4ca80b50116 0x3da052c3c10556 0x264c05a808b17fe)) (q (w 0x32ea045c2ab132a 0xd0c20381730096 0xaac4ca8571197a 0x1dec0c98842872f) (w 0x247414181ff11f2 0x26541cb84150212 0x21ba1cbc5050556 0x140c1cb8c151212))) (q (q (w 0x108c0b1808b0a0a 0x22c1ec82ab133a 0x2940b1899d1026 0x25c4ce81630782) (w 0x15cc28289708117 0x234c52580b5082a 0x44c425813307a6 0xaac4ca824910fe)) (q (w 0x3c40368828812f 0x2964ca828105a2 0xe5204bc99d012d 0x11dc23a83e3083a) (w 0x186c33284f5133a 0x17442e780150b92 0x3c4165814f1052 0x264c14080a501aa))))) (q (q (q (q (w 0x21ac41382ab132a 0x58c08987390f2a 0x58c04b808b0eba 0x46c05140978116) (w 0x8e439c884b0147 0xaac3ae899d014b 0x25c113887f1026 0x15400d80850116)) (q (w 0x25742828a968037 0x14543fe87fb118e 0x99c27284c70d52 0xe241dd83bf07a6) (w 0x2c8c223847506f2 0x25a44a186650892 0x1fcc2e885cf08a6 0x1fdc2ad8113029e))) (q (q (w 0x6ec3fe40858fda 0x2f9c05a8503001a 0x26b43fe40978ff2 0x318c5388b29044f) (w 0x21416a80970eda 0x9343dc80eb0da6 0xb2e17e8be4812f 0x1340884097812e)) (q (w 0xd1c068800b0186 0x10542b8855504a6 0x1fcc04b87ff0c9a 0x1ee43a280eb1006) (w 0x2045ff879c812f 0xa1c5e48be500f6 0x21411c80970f72 0x1b4c40187b901d6)))) (q (q (q (w 0x114c3f940978e8a 0x25e4018097068f 0x21404b82cb05a5 0x1d1436987b901d6) (w 0x58c042c1571006 0x67c20e88b4812f 0xbcc17883cf0712 0x2b8c224827708ea)) (q (w 0x25a448286650846 0x17442e985cf050e 0x46c3c58b230136 0x8e43f980eb08c6) (w 0x1c843f6876b0fee 0x7843c042cb9006 0x1ffc178c2670d06 0xf3c1e98389083a))) (q (q (w 0x1994571844908ea 0x17442e789691286 0x1fdc08d878b1646 0x1fcc07584630fda) (w 0x200c390855b0596 0x1543dc80850e8a 0x2acc2fc40858036 0xb6403242cb8226)) (q (w 0x106435a876d0afe 0x32f429080d10d26 0xf4c165810d0a6a 0x1fe411c82490ffe) (w 0x19615589951006 0x1db40988b4917c9 0x1fe4140810501e2 0x192068c2ab132a)))))) (q (q (q (q (q (w 0x1fcc068880308a6 0x21402a81630e8a 0x1fca032c01b0da6 0x8e412487ff0146) (w 0x1c8423187450556 0x108a051c80302ae 0x1db40a7806d196e 0x204c06a80f10226)) (q (w 0xaac4ca80a30502 0x55c39084630e8a 0x21403280a39006 0x15ea00dc0550036) (w 0x150c1bd837d0bba 0xf541e783d30b22 0x1962cb84470892 0x1414428835917e9))) (q (q (w 0x2152042c7a71336 0x15e451f8085157a 0x9dc350818300ca 0x250c48289cb05da) (w 0x7a400e89690d2a 0x17442e9828d0512 0x53c04d877f107a 0x44c098812f059a)) (q (w 0x3ac406877d109a 0x134200ec2390e9e 0x174c0428065920a 0x3ac3d380811736) (w 0xb64595899a810b 0x3463d3808111ee 0x50406885771651 0x24c5ff8cf681a3)))) (q (q (q (w 0x934068877f010a 0x71a042c23901d6 0x1a5442885210a6a 0x18042e882870a0a) (w 0x34607580811736 0x2142082c5770bd5 0xe9428083a90d52 0x7040a6885300f2)) (q (w 0x33c08282c70366 0x34405a89bf04a6 0x20f4042885507a6 0x8e43e1874f0dba) (w 0x763e1855b003a 0x21440c183590f31 0x87c0408505040e 0x12e40c8844480f3))) (q (q (w 0x704429850110a2 0x6b42d08079016a 0x53c3bf82d10baa 0x44c098812f0286) (w 0x21610f86cc80f3 0x743a780790c81 0x1543a7816301d6 0x1b743e188590fea)) (q (w 0x8e4268401d8036 0x71a03cc2d70422 0xa1c4a18851151a 0x1e2c04d85d10a0a) (w 0x21644ce883d1316 0xf4c42a40cf8e56 0x25a43418ae301a3 0x1e2c11c81058ba2))))) (q (q (q (q (w 0x267441e898b019e 0x214a067c72b10b2 0x7042248581098e 0x17440f489691286) (w 0x267441e898b0f16 0x3ac42c872b05de 0x1cac17780cf016a 0x4143c5410d90b2)) (q (w 0x21644ce883d1316 0x43411c81058e56 0x43642c872b05de 0x1f0c00e81570e9e) (w 0x7600d87f500aa 0x141429a81c710a1 0x92442a83d30a42 0x1dfa0a0c69b0472))) (q (q (w 0x1904140813101e2 0x50441e41e9932a 0x93610f808115ca 0x23243bf895b0c6d) (w 0x1d3c0f4824d016a 0x265400d884f0fea 0x58c00e80550556 0x23e20f4c01b0dba)) (q (w 0x1894460831703fe 0x20f417781410597 0x2324469877e85e7 0x265442c82f3016a) (w 0x26742bf42f38556 0x15c42e885351286 0x3540848113029e 0xaac17982811026)))) (q (q (q (w 0x55c39582ef0e9e 0x7a4179c8590fea 0x6e00e80550036 0x2d34018836f0099) (w 0x19941dc8475082a 0x53c59185cf0776 0x3ac62d401d855a 0x19c07c8253003a)) (q (w 0x4cc190806f0012 0x44c16680c50592 0x1dc407b401d855a 0x3da018c2ad1326) (w 0x264c163832103ca 0x7600e8031055a 0xc643d83f110e9 0x15643f85030a0a))) (q (q (w 0x174a00ec99d0039 0x4cc0a7894f00ca 0x8e408980c50592 0xb5418f821280cb) (w 0x7a4163895e83d3 0x324424d41e980f6 0x5640ae801c86df 0xdee6298320803b)) (q (w 0xdea1bec95f0169 0xab400e837b9996 0xc4420f840a803b 0x28743c543959092) (w 0x2c446384397883e 0x199423a83a5883e 0x20436243a98b9e 0xea21e0c78b1736))))))) (q (q (q (q (q (q (w 0x11d44608b850462 0x1ba444085cf0cca 0x173c3328475083e 0xf8e4ce83950782) (w 0x1f0423a88a911f1 0x106649e871d1432 0xf8c1e082871269 0x2d420c80eb072a)) (q (w 0xea21f1c99d0472 0x7a45cd43a99922 0x111620f847483d3 0x1944ce83a903d1) (w 0x111463941e981d6 0xb5430181b311fe 0x7a4143831d04e6 0x267411c80eb00ca))) (q (q (w 0xf44109406582b2 0x230447c807b179a 0x1c743e084750cde 0xf8c03287c7127a) (w 0x740ae8159133a 0x7a61158bdc80cb 0x107c0f48b010e7d 0x1943ae8ccb0eb6)) (q (w 0x10545a6401d803a 0x199442184750972 0xc445cd85cf0a0a 0x6404a835a80cb) (w 0x12e425f83790016 0x44c0368a470266 0x108c16c82d305a2 0xeec2e88969055a)))) (q (q (q (w 0x11d420a8b4d08ee 0x25c404ac5cf0cca 0x11d42828415169a 0x1941e085cf0cca) (w 0x25447c4065816a 0x1f4450c87c1012b 0x1964ce80650e3a 0xab421182d912bd)) (q (w 0xd6e18f8c8083d3 0x7a453f811305a6 0x7a6156855b174a 0x7a43cb8c8112bd) (w 0x7dc156855b174a 0x7a42a3895e83d3 0x74032899d055a 0x132032c15902ba))) (q (q (w 0x30405e811106ee 0x4cc20a83570016 0xb44036837d1602 0x1943ae8ccb05a6) (w 0x740ae8159055a 0xf4c4b7887c809b 0x220439b8ae3079a 0x141420f887910e6)) (q (w 0x25a433284750a06 0xe541e085d10b9e 0x19605a899d0832 0x2cdc2bf853f07b9) (w 0x3274169864705b2 0x103c03f8113022a 0x24c44a18b9b14fe 0x19bc33286671182))))) (q (q (q (q (w 0x1de4404841f08ea 0x3ac42487290db6 0xf4c178887c817b 0x46c57183bd148e) (w 0x105c43387370dd2 0x11dc23a841f083a 0x250c49586650b32 0x17442e985cf12d2)) (q (w 0x2fb431f8c58822b 0xb4c326831f0e6a 0x1cdc089841f05ae 0x2f408a878b14fe) (w 0xe342ee40bd81d6 0x97c0d481e1098e 0x158c2af857b0afe 0x225c1e68a4714ca))) (q (q (w 0x19a4525890d1286 0x11d408d86650cce 0x24f438e87cf0f82 0x267405e87c50ec6) (w 0x1f441cb884a817b 0x267405e88810e72 0x2c7c5f740bd80ca 0x2d4468895f0456)) (q (w 0x19a42d488971602 0x166c168841f08ea 0x2f43ae8ccb0eb6 0x56415b801d009a) (w 0x156407b401d82ba 0x1dc2026c2a71326 0x2f607b8b7f03ca 0x3c4009818102dd)))) (q (q (q (w 0x2654140827f12aa 0x1340d4c2a71326 0x2532026c01b003a 0x5440a7802500fa) (w 0xf4c571865f1182 0x21f442486330236 0x208c43387910e6e 0xef41df841f082e)) (q (w 0x2f42012c47708ea 0x20405a8c91179a 0x44c05e41e980f6 0x19bc46081e902a2) (w 0x2f5205ec249004a 0x1b9c20f82f18236 0xc7e37486c50db6 0x219448683d315c5))) (q (q (w 0x2f433288410e5e 0x9244ce831f004a 0x2674178884a804b 0x220420f887f0e72) (w 0x53a012c249004a 0x1cdc424811b022a 0x7a418f40bd883e 0xb642bf85b11912)) (q (w 0x54c0a7811305a6 0x19bc33388c11286 0x3544aa80bd08ea 0x2f6012899d0502) (w 0x107c08ac11b143d 0x2f439c88811096 0x9414080d5133a 0x26540ae8159009a)))))) (q (q (q (q (q (w 0xdec00d801d054e 0x7600d801d054e 0x32445bf88c71335 0x25a4224837919ee) (w 0x20f44c5878b0ba2 0x1d3c3e1872b133a 0x1ec1888116804b 0x2f2467b81130236)) (q (w 0x8e401282870136 0x963e1874f0e56 0xf4c428896f10a9 0x345c59c8d15079a) (w 0x216441e810505b2 0x943a787c301d6 0x6c0ac815d003a 0x2f60dd899a809b))) (q (q (w 0x45e67b81058366 0x94026831d05a2 0x6c00e815d02b2 0x23e44608140804b) (w 0x1e9c42781e9107a 0x2ea42e8404d86de 0x14dc41e88f907a6 0x213c0f4804d10ae)) (q (w 0x215442c8239054e 0x33da026c74f0492 0x9402682a712aa 0x57400e872b0dba) (w 0x71a00dc01b02b2 0x121c1eb8cdd0a4e 0x6cc0dd80b507ae 0x102c01d401d8936)))) (q (q (q (w 0x128c57d4025882a 0x1fc03e80b902ce 0x9dc5e085990822 0x24c41118b9b14fe) (w 0x199431288c10c0a 0xec23a80eb0cde 0x7416a404d882a 0x6c0b1814b028a)) (q (w 0x24f41108800803b 0x29dc20f841d082e 0x5060d980b50102 0x242a0b3c3a50529) (w 0x235c0b3891b1826 0x113405a804d037e 0xb540a081490472 0x58c00d814b028a))) (q (q (w 0x31ca026c01d1522 0x1340408bc90522 0xb5400e81410472 0x58c00d814b028a) (w 0x5060968b9a809b 0x62c337828b1182 0x200420f847514f6 0x6c22682b7009a)) (q (w 0x13600e8163026e 0x6fc48d809311ad 0x24f414a8a77016a 0x51416a8a91009a) (w 0x7400d81630296 0x5261de89b4809b 0x2a8457684770242 0x208c43387911092))))) (q (q (q (q (w 0xa5420f841d082e 0x1fc03e891b0432 0x6c226816300f6 0x107420b822080fb) (w 0x1f45e48291135e 0x107c32687f280fb 0x135203fc8010ffe 0x219c3c889af1396)) (q (w 0xa4414686651046 0x2145cd8bc90b9e 0x1fc03e80b50102 0x1f600d844d01d6) (w 0x147c2bd84c50f95 0x2d434989430382 0x11d453b86650cce 0x1f43e6893d192e))) (q (q (w 0xb5411c844d009a 0x6c0b1814b028a 0xa442fe404d803a 0x1f4444080eb083e) (w 0x107c424407d9006 0x1f20c5c47502cf 0x113411c801d009a 0x1e00e80070036)) (q (w 0x1c00ec15708d9 0x305c61640078036 0x1d5c27f85010eaa 0x2c02026c0b511a2) (w 0x14143aa84b906ae 0x1d7415b85a9009a 0x1360a5814505aa 0x55c292407d82c6)))) (q (q (q (w 0x1c3a2801b00fa 0x86453a80b480fb 0x51418c86c714f6 0x1c54312889702ae) (w 0x11d452a866f0cd2 0x1f43ad841f0522 0x1c3ae87450e82 0xb4a003c01b089a)) (q (w 0x11b403ec14b028a 0x1e00d800703d3 0x1b8407b81eb0a29 0xc641dd82190132) (w 0x247c47f861b08ee 0x3ac5e482730c06 0x51416a83d10472 0x11340b180970296))) (q (q (w 0x7400382870036 0xac400d81e90036 0x5144a84007800e 0x6c003846d0296) (w 0x762028cbc800f 0x140c0408b0d0ff9 0x19cc23a866f0f66 0x7940d981bb016a)) (q (w 0x2e942b8841501ee 0x91c226855b0556 0xb540ab8007003a 0x25e00d81450296) (w 0x1ba2110c41f04d9 0x107c20e8b110912 0x1c13685f68447 0x88c400426d82ae)))))))) (q (q (w 0x1c0ab826d083e 0x1bac11088808447 0x8860ab80070446 0x2aac0dd8c250169) (w 0xf22111c82518e6 0x107c10784751812 0xb540ab844d0446 0xa1c00d81450296)) (q (w 0x25c1248221020e 0x89a04bc007048e 0x25c5f28be70376 0x6c0a2814b05aa) (w 0x1c04580a2812f 0xa382c6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,76169411027719138619170903),(6,15302230151),(9,15302230155),(11,15302230163),(13,1135028064927031383),(14,9298262516566905512115),(18,65590940765836210233139214),(21,12483739734),(24,623997044398040039836141568102),(25,564557181985426453446840754311),(28,126456052375695),(29,14564114486),(36,1753314845572651025144915772806809015948264303104241164305),(38,5111783781059836510952085971984414),(39,128103306305670),(42,76171513934021143378673711),(46,139103993200816),(47,41875712380232054804386022078227947607),(50,41875712355470533529755910742846660639),(52,96768768655499),(53,12886425686),(55,914334090999971996),(56,73450951463264431780536494),(58,58654720843010786032086032033536745488),(60,767579348133044891700750114838),(62,121508585685149),(63,614091406581621925466731970582),(65,343045835818860992656294975665159390552129),(66,2398346971400487747601),(67,2515266397298923014271456770277404),(68,343045835818860992656294989149569322319903),(69,343046001972360465467551509546409199853633),(74,1526509995531505182917726362783511102966019064671255109646),(75,5111642645619193241371831171735583),(77,3209985700644520189978),(79,3200293065054567012813739536248985118822244366),(80,623996740285039763058804392023),(81,5111783772295124192643037744865367),(82,343046001810081373436279534898789124595743),(89,138551351525462),(90,1425454),(91,252569994259103259350857695238),(94,842268799441133664),(95,116560246309013),(100,116010960470195),(103,5111783761411434197890453756829727),(104,1089923892489412691),(105,8670987639222433071242),(108,1585405617769291864),(122,12215058583),(123,15302287532),(130,102815948431456),(133,15435776047),(134,5111783770782822949739915731460127),(138,29319845736440266727071766),(139,12550758496),(143,123615100291544634567647238),(150,3288653839),(156,6308069573702868923376358681468957),(160,10551929453569303175199),(164,136129065361747252246513225262754831613958),(170,18136064199188363872485390),(179,1116946039942357079),(180,10994736874783114616842),(182,22655416504729840584813443261618259394236519219287),(183,873790146729820294),(184,873792345753075846),(185,873796743799586950),(186,124804368777350),(188,170161124192848317613737095556240901537839),(189,14905419600110310195234),(190,873793445264703622),(192,1597612),(196,14351810109017361276934),(197,12987624773931600920663),(202,100067236438150),(203,126456052433063),(204,8929260061856313491623),(205,126456052375686),(211,15704883306),(212,9187347846252058787993),(216,1621353597059530792),(222,133606435250206),(225,1058470170803429515),(227,136905574113464),(228,1053937981860438154),(229,1053944578930204810),(230,1053944579064422538),(239,846779546028318867),(241,767595971453391901467280293926),(244,138553297690802),(253,282270278373146871828672757766),(275,128655746777152),(285,100065759379479),(288,37783396492990289057349692),(289,11289920813158069854226),(290,11289920815357093109778),(294,338952311890072689247308637144695173275665),(295,102266796662930),(296,133053390700723),(297,133053122240658),(298,1876144),(305,14020088496554242416693),(307,517249969341432039186687935647780430217282),(310,343045835818860992655335744962331377598551),(311,139103993299061),(329,1121493071084306448),(332,1441187618846318617),(350,127008761110663),(351,52174511276858908223245567086349860904),(357,130869577573471987582623773),(369,129206576488621),(372,114854336089929946722082876),(373,75264192388991924780367901),(377,5111783772295124314240229026037847),(378,1058458625931321514),(392,648567827518971919),(393,1139544311153205436),(399,5030636791838048453355482888003600),(413,19109802627395240610011181250073083938),(414,14794739153262386675778),(419,864759854442192960),(420,16711983256),(426,1468229558448218118),(427,8560117965864955469854),(429,1026926830597660847),(430,1139547611231649980),(435,14020088509750865256508),(436,1026927379212492938),(438,1094503917571219657),(440,96218408689806),(441,15839338672),(447,1486246156249423882),(451,128656552321162),(458,5030394137756774186594208221356063),(460,8458205549159870315165983231672346),(461,1441218405574606903),(463,14020088509751603503195),(467,8412710712440176263344),(482,1026937277300359313),(488,102816552411190),(491,9187532515277190578223),(492,616531922075065051264999350302),(493,12470512451469814947858),(495,4464634531228745654297),(496,133605830836370),(497,343045835839131021348064489884993536581663),(502,11812348009),(503,11843602397581936394300),(504,9187573052624927637678),(510,133605831123122),(516,73752592536779443454320793),(524,5030488244473943329518026909728799),(529,86749614864629408065093692),(533,139104932446294),(535,37782510941179011878084630),(537,13023919262985399754778),(542,37783396492985339442847800),(546,1585333595798208599),(555,75264155229776005781004348),(557,127005405601927),(564,27506309415048039130251290),(566,16913244316),(567,134156727894237),(568,12987070831177367224400),(575,1621353595046060072),(577,626472622208483092661764014127),(578,16242229475),(579,16242262243),(589,136901547155628),(595,511805285337479959051515661745160391819330),(597,12215222326),(603,13724936101522781667380),(606,136904701657289),(608,76171477288263967927828652),(613,69293514628534381390676508779802746962),(614,7708172341677700124820318760296474),(617,9335079428677319393453),(627,14020088496555383291949),(628,1639370194860736556),(637,75264044941185760913391789),(643,213862125977646),(646,8670911078028834889870),(660,1094478076094660755),(668,13872496542212319518776),(669,6752197464743073595478),(670,127558852468871),(674,33798608172834084806772845579824859166915435003938),(680,1139547061408465069),(681,138555110105330),(682,138554908754132),(683,136355079839911),(684,1121502422638190765),(702,1010265462141132823407404531729),(705,136355885326525),(710,111613115228333),(711,37783396411922745173434393),(712,14351864145614343323654),(713,12765583798204147130397),(714,14647012050793696149510),(715,14315123789751604543522),(716,188022327369750),(718,15089887040847405711394),(719,309521584070576447955929595929),(720,3481903),(721,3514655),(722,3547451),(723,138553901154351),(725,11806479192865622056977),(726,455617246170867498827846647839),(727,125356339503279),(729,3481873),(732,3318037),(733,3350805),(735,3449113),(736,3514649),(737,3547417),(739,1121526065292247087),(740,3416349),(741,8523269561548874842287),(742,93547158510479406325004745381055144379267519898443793),(743,3383583),(747,1116998272918749241),(748,106114683740217),(749,259998239548003133278107533346),(750,269902968788123804504984715298),(751,14794739135668052885538),(752,14499591248083033849922),(753,175934544551984),(754,25942769225122153660684405521167855167062856146970),(755,14352026281799475060742),(756,5111781296415045738978275335266321),(757,103366643761299),(758,69823841845915484492710030),(759,3350827),(760,15705358563),(761,3547439),(762,3186995),(765,36272091640008663909163026),(770,3547447),(771,11548112178695171801122),(773,3383611),(774,3416379),(776,34760011924706101771681818),(778,309514329630174494103362068497),(780,80273610948675),(786,3547457),(787,136904701354157),(788,2028466291749516060052333485178886),(789,76472970679724600471167133),(790,14647165200672710262850),(791,3187015),(792,14942313105852063088706),(793,15052993570294320398402),(794,8707921672960638042284),(795,1026923530787463307),(796,15570837649),(797,32040223946946570214768650),(798,2711851),(801,3187027),(802,1099011912292032595),(804,34760233285634986286137366),(806,34760196396652087829258262),(808,3514711),(810,7158165463547868733606),(811,11437373169657520209951),(812,2842911),(814,3514715),(817,80273610948709),(821,96768768655495),(822,80273610948638),(824,1035908187906162790),(826,8458366497383650357368226083987487),(827,3481959),(831,1135009922045796476),(832,1585335794821455960),(833,1032515441575152628765896966170),(834,34760011924705551143452694),(836,702641815480746012),(837,1116972981198831736),(838,1053922586415644778),(839,139101174456492),(840,139104060145757),(841,3383667),(842,3416435),(843,3449203),(849,73450914551737146571890862),(852,136905037242576),(853,11585118278274758623261),(856,1950108670390165526),(857,1117022465396433069),(859,209463475404888),(860,10551947485560669724697),(861,7158129430351393734795),(864,101167352135815),(869,1441187618846343197),(875,134156727894228),(889,684627416971264024),(908,121509995192496),(909,7711175920355039723542),(914,70729097265498520043225259),(926,3394610782210705539086),(943,129756332269741),(944,139100033490974),(946,819735405792378934),(948,837749804301860922),(950,864771402066083904),(952,869297544030929050),(953,12618090910408166268950),(955,1409110),(957,80273610948698),(959,80273610948704),(961,64080595611984007657504902),(963,1896081970556502072),(965,10551947485560401289245),(967,12618090910408166268998),(969,76473708711639127818870984),(972,136904701427878),(973,37783396492985339442855992),(978,73449401725068866288173190),(980,34759975017706601956188174),(982,27808651550416138681237526),(983,1040456322452422823),(986,15237533085669226373170),(1008,12483657786),(1044,1134987379708313724),(1089,1026942225639678146),(1090,2629919),(1091,176473696845846),(1092,37783396497493888617611320),(1093,157784281153584),(1094,1288079525166702614),(1095,1288165845353037846),(1096,846779546229465235),(1097,2398328957551734079502),(1098,102816283074587),(1099,3449209),(1100,3088705),(1101,1445722008624889912),(1102,4464634540573453647920),(1103,837722313356206107),(1104,1094503917638443206),(1105,16980582593),(1106,4464634536726975152184),(1107,4464634536726706651192),(1108,2892063),(1109,3088695),(1110,1288077324264349710),(1111,3579064711049407315990),(1112,207262304403512),(1113,6457108103609828458526),(1114,2028448957264014187371642338213922),(1115,1044931882318667918),(1116,129758144315587),(1117,15839617219),(1118,100615380738099),(1119,226513421869144),(1120,3547423),(1121,8458542304514273450104985848602655),(1122,1058448728514674830),(1123,129206173704365),(1124,828762948495417479),(1125,2066283061724846432270),(1126,1094478076094898346),(1127,10551947485560669921311),(1130,1288079525166702606),(1131,8965991420966902775942),(1132,623997043992418846796533858476),(1133,6715317470896962609180),(1134,480377561656164984347566645382),(1135,106115556941910),(1136,70126110248358183530201282),(1137,34759975017706603835285526),(1138,1288059732078305294),(1139,139104596893867),(1140,4611978784841981575194),(1141,9335174032309725307074),(1142,1044962120432017583),(1143,139103993397456),(1144,1044962122311065775),(1145,75263971064079190686351406),(1146,139103993348298),(1147,2398346971950243561486),(1148,1288079523287638030),(1149,1139513522008596634),(1150,80273610948694),(1151,3514721),(1152,2892097),(1153,176478126571600),(1154,3449143),(1155,157786428899408),(1156,75264155229776005848113212),(1158,3383643),(1159,190771777732688),(1160,15704178735),(1161,2580767),(1162,851266649558089786),(1164,37783211917454912755327005),(1166,3579082729848245289008),(1167,3383607),(1168,31074416443951894197774155277465411600),(1169,75264044941178063124013201),(1170,2810167),(1171,1292563883072208918),(1172,16980418780),(1173,3449175),(1174,2810143),(1175,3247018808625449877526),(1176,3383639),(1177,3088727),(1179,1292563332980850710),(1180,1116998272918667321),(1181,1040432131183337622),(1182,136351656386614),(1183,2892119),(1184,1589819052812451862),(1185,3416445),(1186,16912842876),(1187,14315123807345938333762),(1188,1292583126337929242),(1189,16980418748),(1193,1139547611231617208),(1194,869297544769192109),(1195,133606032556210),(1196,103366643826827),(1197,6899852479376994861102),(1199,106115490054319),(1200,11879456854),(1201,1139547611231699122),(1202,1425511),(1203,1094504467595583658),(1204,3416411),(1205,2842967),(1206,2398346975798534291481),(1208,1135044010932404326),(1209,12765664863547799822362),(1210,1139547611231748312),(1211,136904834859094),(1212,1040432130981970062),(1213,1035891143059628115),(1214,1134992872366907451),(1215,8486340029205837258813),(1216,8929061886975671803965),(1217,15503745190),(1218,571996609764109550677930729494),(1219,1121524411998199942),(1220,1053905541636317280),(1221,85768349671451),(1222,16309330130),(1223,102816149790859),(1224,1117022465396867248),(1225,16711983288),(1226,842274297670213779),(1227,14564270256),(1228,9335174018565091754189),(1229,15704899680),(1230,16912711773),(1231,129206173802669),(1232,1441187618644942865),(1233,3039547),(1234,1026923531391590571),(1235,4612208495362153349176),(1236,129207784300574),(1237,37783396497499936803749944),(1238,1425515),(1240,139104931725359),(1241,2398346977999235465242),(1242,2028448957264014187361744988487686),(1243,2028404384168011861222355525255174),(1244,13872496542762679066649),(1245,1135043453391888414),(1248,9150639008432972570679),(1249,4464580488031405129753),(1250,8633913992245169733770),(1251,1292601819042373720),(1252,1116976274834137143),(1254,6863008486290155315225),(1255,125358554357954),(1256,11585073224686030372890),(1257,3121467),(1258,103916399468574),(1259,129207784136843),(1260,11806461178466844139537),(1261,139103993348266),(1262,1058448728581857422),(1263,139102985822269),(1264,139104597401820),(1265,864757652734271518),(1266,1116999922856960055),(1267,139100838338653),(1269,103915594293390),(1270,11585073225236054728730),(1271,139104060145781),(1272,129757875929289),(1273,138554908754137),(1274,139104597278893),(1275,96768768655375),(1277,1693481561116835896),(1278,13872888388917220016184),(1279,1396207697464320022),(1280,9150449786876590481433),(1281,75264598447103409489559705),(1282,1026942225639629000),(1283,9150648036531136757960),(1284,1135012671898656924),(1285,9335174031210683621558),(1286,13872496542762007986201),(1287,113643639274792352479641625),(1288,1094477526070509718),(1289,1094477526070542490),(1290,1135043453593067613),(1291,1020159311048953521966351392824),(1292,6715398548333900587023),(1293,8966135548799832473746),(1294,157786428899416),(1296,1288077324264357913),(1297,11585118260681431556122),(1298,1094498968359362743),(1299,3394610777814538117142),(1300,37781330205426611837419534),(1301,84629271881429188815798289),(1302,1099011915513651410),(1303,1292566082363932698),(1304,1441220604597829661),(1305,1121529913381945557),(1306,136904701509808),(1307,8486322025257252274310),(1308,3579064714900986707990),(1310,113650833896797565388070937),(1311,96218677297287),(1313,1288061931101593622),(1314,3579060201952221806617),(1315,12765709902292852490266),(1316,3579082731499056414794),(1317,3579082731499056414746),(1318,57128644878783260614418486),(1319,601709890642780653210591010950),(1320,1099011914909311159),(1321,37782510941183410327478320),(1322,4612122915974116999197),(1323,1396214294534086678),(1324,2066283061724846440470),(1325,1950106469487820825),(1327,157240564899862),(1328,3247018815222519611406),(1329,3247018808627060531226),(1331,4612122915974116933661),(1332,9150404751430072582169),(1333,76170960756886063776391339),(1334,138553297739929),(1335,1121530463540412625),(1337,1058448728716075162),(1340,1035929081647349934),(1341,3894532165484527174524028871630865),(1342,8707800018039761018936),(1343,1288077325875011610),(1344,2515308503280075497729613917339700),(1345,10588976081698453446681),(1346,127008761045127),(1347,136905574113496),(1348,1139547611231781084),(1349,869297544366366874),(1351,12765561280205473407007),(1352,138555110088899),(1353,1441218405574606873),(1354,15839133801),(1355,11678351406),(1356,8670996651920387014850),(1357,36573216069575573500059665),(1358,125356607897750),(1359,1094503917571096746),(1361,134156726722611),(1362,10551947485558790660121),(1363,18943527341844850648433164718503567378),(1364,1139539913106530491),(1365,58639802166859630468505757),(1366,238056951521336),(1367,1040455770549117094),(1368,299616249518986732073845473305),(1369,1292583676697788442),(1372,940939013525403965817992208413),(1373,157784281153592),(1374,13651113095329869389874),(1375,1139544860908806301),(1376,12618009843415447429145),(1377,7158129430352400441490),(1378,11142585548049773576206),(1379,14020088505352482938909),(1380,13318999627365622546498),(1381,4464503924087350042638),(1382,12617969311018800898073),(1383,103674724075314193145274424),(1384,269902968788159846498022473772),(1385,269902968788159846498022473789),(1386,13651113095330674655303),(1387,15772434637),(1388,7626953570371634206016490371997718),(1389,10589367913558135283737),(1390,129208186962093),(1391,136903694680181),(1392,940931153109909574209830920251),(1393,12765709898993713274909),(1394,8782746403573205529156259024199694),(1396,176478126538832),(1397,94907170881870340119027738),(1398,1605823815418052891259584667974495270785466385),(1399,4464548965583463874585),(1400,113652309244507546731610184),(1401,9335079443521531822237),(1403,1441220608355999797),(1404,1040432681274695830),(1406,3579078226249758515226),(1407,1558361475721682970),(1408,4612122915975593320478),(1409,564558693253354423923852394640),(1410,14020966716625669070901),(1412,1094504467595583690),(1413,931043344219167655751412547668),(1417,4612208489316651565116),(1418,1053968766440915078),(1419,3579082729848245289016),(1420,76473192009122789901680778),(1421,29319845722916825340444701),(1422,1585335794821431325),(1425,3579082725447916797974),(1426,139103993274569),(1427,86447346227986333660602397),(1428,846779546028187787),(1429,1058449279075721355),(1430,9187519004480590168217),(1431,122407096840658888262115334),(1432,1058449279075852442),(1433,1058452027854921882),(1434,29319808829428677921341469),(1435,14020088512500852293692),(1436,58336316063095148284993558),(1437,1094477526137757831),(1438,1121502422705299632),(1439,1044962122311057582),(1440,139104597278925),(1441,8929061901822569136274),(1445,9187505488733100589209),(1446,1121523865061171353),(1447,1441220604597854264),(1448,1441220604597854256),(1449,9335169527061300076717),(1450,1089974476467519658),(1451,3579060207452397232153),(1452,842273746773524627),(1453,1139540462862180509),(1454,1139539913106366621),(1455,139103993200745),(1456,864788446912536720),(1457,122105197422654854925770786),(1458,8523413684433464967302),(1459,3579082731498653745226),(1460,4612208486566060326968),(1461,8966176069101918019757),(1462,75264155229776005848113211),(1463,1139547060603052205),(1464,941301804506161199),(1465,1288059732078313497),(1466,1121530462130856089),(1467,1094478076094898330),(1468,941305103041044527),(1469,133605831155925),(1470,139104597016749),(1472,1058449279075868826),(1473,76473561164708136510693570),(1475,130306960687260),(1476,1094503917571219669),(1478,129206576324753),(1479,111829918476942290041921591),(1480,103375185313602399407587400),(1482,129206173147179),(1483,121509726724252),(1484,93696068076206599713513494),(1485,1288077325875011598),(1486,15839355056),(1488,96218878656654),(1489,127006881923177),(1490,15369437304),(1491,2535548817783202240660741470543901),(1493,9335110972568355045570),(1494,16644776141),(1495,4464580493531446706232),(1496,11437499272096421175334),(1497,32039522930116279035576326),(1498,106115422945453),(1499,2620651999348723156388571114450831416106434590),(1500,136904701657254),(1501,1825580289944514897476308764278790),(1502,136905037054153),(1504,12617969311018801094687),(1505,702630267789516861),(1506,129207784284330),(1507,129207784399021),(1508,3209985700644520189966),(1510,1026926829792256142),(1511,4612208486566060294173),(1512,125356138160300),(1513,1067456478330593434),(1516,7158183480145401471146),(1517,7158183480145401471149),(1518,846779546095443998),(1519,1409054),(1520,127008760971335),(1521,1139547061408858300),(1522,12886310976),(1523,864793944537784384),(1525,824256600088977543),(1526,1135043461848514738),(1527,1135035764528513196),(1528,102816283992218),(1529,1067455927970799786),(1530,1094503917571063974),(1531,1094503917638443174),(1532,9335142475223409205418),(1533,1139539913509134509),(1534,1139539913509036205),(1535,842269349196808334),(1536,138548934877277),(1537,837755298839748666),(1538,9297978721614351261750),(1539,846779545893945483),(1540,9298248963432396005392),(1541,1139547611231781052),(1542,1058470170803527855),(1543,130304678666394),(1547,11879702558),(1548,76473265980763713637466300),(1549,76472970747285193159450795),(1550,129206173687981),(1552,100616521998366),(1553,129207784300717),(1555,136354877866031),(1556,70729023428980979902275750),(1557,11879456798),(1558,136905037242544),(1559,8597223194668955984042),(1560,139102248083486),(1561,15704317982),(1562,139104597401788),(1563,136904834859038),(1565,68725987057694),(1567,10201538649),(1568,136349643120727),(1569,16712040649),(1570,16644243545),(1571,1053925882802675799),(1572,1089954680358510679),(1573,1139516820946280621),(1574,106114751782942),(1575,1089973376754573478),(1576,136355146301543),(1577,12953460766),(1578,129208119345182),(1579,1288056434617212954),(1582,869296444452053046),(1583,9150454358654328373400),(1584,8744810635517526139046),(1586,1896143544348508216),(1587,74962108706231131907154087),(1588,828762948562706567),(1589,1040432130981437511),(1591,68915929842958964584693894),(1592,136354744074360),(1593,16644407416),(1595,1540364119910842390),(1596,1134973634403524694),(1597,1135040155125456982),(1598,85772310077578),(1599,14027030680),(1600,8412584596256037666991),(1601,9298276039463032807607),(1602,139102986404013),(1603,1067456478330634413),(1604,1135043461781430389),(1605,1135043461780963445),(1606,1859756),(1607,8412589090508473712774),(1608,869297544769167533),(1609,1089939836951568413),(1610,9150404784419448447030),(1612,103367400738063698075312153),(1613,8670843516337842946223),(1614,123615100178952994481725446),(1620,1026926829926490257),(1621,842270998262898835),(1622,842274297670353043),(1623,1026921882392559766),(1624,8412544060559849742471),(1625,842269899086995622),(1626,76473708734137883092770989),(1628,103367622207080622914215958),(1630,9298262511619103187123),(1631,842270998598623371),(1632,824254950485901447),(1634,1040432681274720431),(1635,15237528568874922598422),(1638,127001244287006),(1639,9298280544163245916344),(1640,1135044011537268920),(1641,11437499272096421175318),(1642,1121523315976356014),(1643,11543969816),(1646,15705358383),(1647,85765866643483),(1648,1288115259294605326),(1649,139104932602040),(1650,1139547611231748280),(1651,126456320319546),(1652,15436447791),(1653,1139544861982597307),(1655,11812593836),(1656,8486322025807343607942),(1657,100065758928919),(1658,125355869569117),(1659,1409120),(1660,85768014356507),(1661,6862891406993494630427),(1662,102264782405655),(1663,15436447846),(1664,133056209191026),(1665,10551947470166701629457),(1666,15570698385),(1668,11437373169657520111647),(1670,1441187618913443865),(1671,1121502422369714342),(1672,710595718614070529746301829142),(1673,2398328957001978265617),(1677,16711983320),(1678,56826413437437686773571754),(1679,1099011913835569335),(1680,1067480117562171565),(1681,11677818966),(1684,1288055334031802385),(1685,47282154250255),(1688,71636012991137276994363562),(1690,828762947891437703),(1691,837770698042949747),(1692,68725987057750),(1694,6899789433930282745942),(1695,13651680549433143640114),(1696,139100906020950),(1698,96768768688267),(1699,15435743279),(1701,15705358422),(1702,8633913992245169700999),(1703,20771337617174625256993328191460687903),(1705,76171514168240217020301483),(1710,11879702614),(1713,15772262570),(1714,15906725974)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076535 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113405180a510fd 0x25c00382ab0492 0x20c04440a38036 0x28c04b8163000e) (w 0x23fc17484768107 0x28c430e86231286 0x2004440873705de 0xa1c083805f18e6)) (q (w 0x25c0b1844d0106 0x6c0f480a30036 0xaac026808a80bf 0x6c00387450eba) (w 0x9b438a404d80be 0x2cdc2b182ef050e 0x199c3348943112e 0x1d6c4dd841f08ea))) (q (q (w 0x11341248759009a 0x17c3a2875d000e 0x29b400d81e90036 0x45c16a40078036) (w 0x6c003814b028a 0x1d3c08687f4809b 0x256a026c04d000e 0xa0c16a80b5031a)) (q (w 0x4240a58145049a 0xbcc2b881630dba 0x1f0c123801d0556 0x1c3fa874f009a) (w 0x55c36e401d8036 0x13600380a10bd2 0x13143bf8b2b10a5 0x15ec34a851f0066)))) (q (q (q (w 0x1ed402486b50ba2 0x1fd43a7884f02da 0xce36e88570a6e 0xcc67b8aab0179) (w 0x52c0ab814505aa 0x2154236880f089a 0x740268249048e 0x6c00388590472)) (q (w 0x6c536801b03d2 0xffc1ba843a800f 0x193200dc5710ade 0x29a437b401d88a6) (w 0x280437d40339392 0x114c5d740499392 0x33cc06f86ee809b 0x20e25c857280bf))) (q (q (w 0x230418c81ff02a5 0x22623a866f0c4a 0x71c2b984011979 0x7fc18c408b8972) (w 0x1fcc00e87fe812f 0x60400983688143 0x152424383d68147 0x2d4052c8e70376)) (q (w 0x3da083c0f7017b 0x252c129854916fa 0x43600382c9018a 0x41e4a5810705a9) (w 0x302a08bc4eb0391 0x1a0a5c35d170e 0x346c07b4107820e 0x5b4087849a82db))))) (q (q (q (q (w 0x434003810705fe 0x1e2c22a8a1c820f 0x162c0f58116821b 0xc0403e82d112b2) (w 0xb4405280a2822f 0x1054052cd1b016a 0x5c009813282db 0x83e17f8d1b03d3)) (q (w 0x88626e832f1531 0x83c111c0a305ad 0x346c0b682ff041f 0xcec3e6416d882a) (w 0x29fc3b187bb0f82 0x11d424c866f1182 0x162c110844d090a 0x2f40e484c309e2))) (q (q (w 0x24b43b9424d9296 0x1f0c42a80eb14fe 0x2d2c0a5824d107a 0xb440528437086a) (w 0x4cc00c81131296 0x2f7a052c2d312b2 0x29616880a5017a 0x29417f8d1b041d)) (q (w 0x1c083811702da 0x52e0f48222817b 0x2f4087899305fe 0x41c08b816d014a) (w 0x88466e40a5800e 0x13e462184b9090a 0x9244c980bd816a 0x3dc2b985710a9e)))) (q (q (q (w 0x30da083c2ab1326 0x514581416d8a0a 0x2f427c85130b16 0x10d407b83011326) (w 0x55c1558993020e 0x2f605280070492 0x162c0b881eb0301 0x1b0403e82d112b2)) (q (w 0x26540038301017a 0x138205ec0a50556 0x1be0dd84f300de 0xf2c11984f90a29) (w 0x1c155899301ee 0x41e05280bd02c6 0x7a64ac82ff0025 0xb5c58c81bb0301))) (q (q (w 0x1b040f4813302de 0x265405e810704fe 0x1c05282ab1326 0x27cc2938b3e814b) (w 0x20cc4bb81c70ae6 0x14d43498d3e817b 0x2a1c30d847b0a4e 0xa1c08789a1165a)) (q (w 0x8e42828833017a 0x22c6a34107816a 0x26c405a81070556 0x22e05a81570db2) (w 0x20b428284571065 0x20ec083c72705de 0x22c4d887f11056 0x22e05287f1016a)))))) (q (q (q (q (q (w 0x175425885a11589 0x6b40b8815106b2 0xb444ac8113025e 0x20cc48482d905a6) (w 0x87c040850512ee 0x1d2c40381570db2 0x20b4083882b08a6 0x2d441d882b0fe2)) (q (w 0x294215808b014a 0x4e40ab87288117 0x3ac5e482730622 0x1f043f9841f0522) (w 0x2f22052c74d1092 0x21cc37182910102 0x7a61d58a7c820f 0x107c14884eb1612))) (q (q (w 0x2bca107c6e90dca 0x13ac1dd858b13e2 0x219c3c88879013e 0xa444f282891046) (w 0x87c040889302a6 0x14142818107041e 0x13ac348410781d6 0x1b9c372841f0c9a)) (q (w 0x27bc290420f8dd2 0x21f434a84eb07a6 0x54c14885d110f2 0x83c10f80811126) (w 0x252c0758503020e 0xf4416a420f8602 0x1f2c275858b028a 0x2d410783010a06)))) (q (q (q (w 0xefc05b420f8472 0x6140c383cf077a 0x9dc207841108f2 0x173c482892b0cca) (w 0x2040758b9b0ba6 0x200436987b9083e 0x2d410787f70fda 0x279c23a40b78472)) (q (w 0x188c44b88ff0ac6 0x107c14889d90c3e 0x1d143a0875b0d8e 0x1c0ab8301016e) (w 0x2d40458239014a 0xc641488736816f 0x247c2d1861b0f16 0x7fc10282770c06))) (q (q (w 0x2c2443e418581d6 0x111c22483d306f2 0x13ac22a811b041f 0x21e439b887312d2) (w 0x2f245cd82910ba2 0x6162828503030a 0x13ac58442218472 0xde43e487cb03c6)) (q (w 0x1414281820507a6 0x19bc30284470892 0x78e23a8665121a 0x23e2111c23301ed) (w 0x11d433788c103c6 0x1f3c38e84550236 0x78e11c8221127a 0x1ee4110c41f0219))))) (q (q (q (q (w 0x78e0f188010e42 0xc642b2821907d9 0x19bc3348625112e 0x107c148845508ea) (w 0x1d143a0875b0e2a 0x29405b816303c6 0x8e4003808b016a 0x140c2758844814b)) (q (w 0x2b9414389a0816f 0x2d20f1c21f0c4a 0x13ac43c424d816e 0x1b92136c50304a7) (w 0xca45c8428b89d6 0x19e433d862f0bc2 0x14d42af8af10916 0x114422783bf0b12))) (q (q (w 0x1abc23a8479089a 0x2040f186530cde 0x107c28285030516 0x2d4126826d051b) (w 0x1ff214ac30117c6 0x1d5a158c50309d6 0xa54164c50309d6 0x55c1808be30562)) (q (w 0x2d4c07b4295816a 0xba64208503108a 0x2d2178c38509c1 0xcea174c24905d2) (w 0x206c3c482f388aa 0x13ac18ec8770e66 0x137a1b4c253083e 0x31cc20f831d191a)))) (q (q (q (w 0xda45f182ff058e 0xba412485050a06 0x92414a8007016a 0x2960458007014a) (w 0xa4414ac3cb14f9 0x1fcc05b841f05d3 0x83a1b7c8490f82 0x115408d85d112d2)) (q (w 0x94c4398879164e 0x83e3e7875b0e6e 0x3ac14884550111 0x22620f87cb0e66) (w 0xdee28182c909d6 0x1f22044c0890ead 0x2c5b242e985d2 0x120458483e10766))) (q (q (w 0x1f34179871c86fb 0xa441be87630f76 0xdec0448a7d05d2 0x1414281820f083e) (w 0x1fa044c0b50796 0x1ff4075845506fa 0x1c843dc82b10ff6 0x140c1b780890e8a)) (q (w 0xc6203fc0b50a0a 0x22631288c10282 0x10442b283531745 0x210c04486530d5e) (w 0x4e46848183030e 0x1ca4075841f0522 0x1d3442487c10fe6 0x45c03f81628113))))))) (q (q (q (q (q (q (w 0x45e05280070116 0x1f4180824d0b15 0x1dec0e284de8273 0x265413f86c10952) (w 0xf2c4778295050e 0x140c05b8843108a 0xbfc64341418a0a 0x83e0e282f0830f)) (q (w 0x58a126c2ff00dd 0x1fcc20f81390282 0x1c04580b51092 0xb2209cc117014a) (w 0x162c158826d051a 0x2d40ab807d0602 0x31cc12688788283 0x14ca146c0b50a06))) (q (q (w 0x292c14ac3cd191a 0xba639984550236 0x140c164836909d6 0x61e0c380b50a0a) (w 0x61a08ac4550229 0x8cc1744187883e 0x141418e83cb0a2a 0x1a22174c0b50a06)) (q (w 0x1cbc54e80f101de 0x2a744c6886485e3 0x292c06a83cd07a6 0xbc422a811b022a) (w 0x83e174820f049a 0x162c29a844d1149 0x107c10742e98b0e 0xf2c615805c841f)))) (q (q (q (w 0x61c10785030eae 0x5040b180b5051a 0x22c05281170272 0x7f418c40a5800e) (w 0x241430d81179a12 0x1cac3c585d30b9e 0x3ac68986dd02ae 0x4e63fa87c30bae)) (q (w 0x2f8c0a0c4eb1335 0x7ac67b41878492 0x61c03e82d10b16 0x61e2ba82b7122a) (w 0x61c4cd824d19ed 0x2943a7883d0272 0x29604580b5000e 0x494214842d0291))) (q (q (w 0x23fc0a8847508ee 0x188c07380e10b9e 0x2044ec8d130c36 0x28c44b083ee8293) (w 0x1b640ab872705de 0x20143df89390292 0x20e43f88775105e 0x29420c3c83b08a6)) (q (w 0x83e29a8c7b0902 0x15fc2bd82ed15a1 0x140c4198835041e 0x20ec41788050a0a) (w 0x11dc214842d077a 0x78c33786bf08ea 0x78e41d84530102 0x83c2bf82cb0d7d))))) (q (q (q (q (w 0x14142818833106a 0x1b640ab872705de 0x20ec229818703c6 0x26d20c3c8390fe2) (w 0x5442b18125085a 0x16242e788970a6a 0x114422780e701c2 0xc0430d861f089a)) (q (w 0x2044ec81491a26 0x20bc40286d902c6 0x1d2c3f8882d0eea 0xf2c4b0805c8293) (w 0x5240f1c503106a 0x61c41c87bf1272 0x294416882b0e96 0x1f20a4c0b50116))) (q (q (w 0x13ac241858b0492 0x14142818833106a 0x1d2c0c381630602 0x22c052882d1056) (w 0x61c0f18149016a 0x294416882b0e96 0xb4203ec0b50116 0x2194680408b8e4a)) (q (w 0x323405184de814b 0x61e17f8b308293 0x32120f1c2ff17a5 0x5bc13f420f85fe) (w 0x2f8a146c00d0026 0xb4c07b824903c6 0x11ac49441e39296 0x21ca165c34d069e)))) (q (q (q (w 0x114c36d42ed98a2 0x101c05f42f18dd6 0xbce61d875c817f 0x18ca1a6c0670265) (w 0x1baa1a7c46108ba 0x1b5436f86d11a9e 0x140c04083110406 0xb84075808486d3)) (q (w 0x1f0436d884b06df 0x12e45fb437b8fb6 0x21ea1c6c7e30fca 0xb841bc8875153e) (w 0xb141608449035a 0x23542e8860d12d2 0x2c0ca838d024e 0x140c2828239049e))) (q (q (w 0xfc43f2438d816a 0x1aa466e43978fc6 0xccc27d81ef118e 0xeec29785330a96) (w 0x111c23b8379079a 0x173c4b486650892 0xe5c09388d50ba2 0x2d42818505071a)) (q (w 0x25a414a8446871b 0x3dc09388d50ba2 0x2d42818505072e 0x9468d838d052b) (w 0xe342298030871b 0xda4281850506f6 0x2bb430a4031816a 0x1b9c3e6887f024e)))))) (q (q (q (q (q (w 0x15ca1c6c37b0fce 0x3ac25c8d13050e 0xe5e3db87e30da2 0xe5c0938ab311a9) (w 0x15121d2c505004a 0x344c042869505ba 0x2354075823d0ba2 0x21ac3f587950fa2)) (q (w 0xf4c1d282f108a6 0x156c1b48031071a 0x2d4281850506f6 0x1b741b787dc8063) (w 0xc41b7c8590f86 0x27a018c07d016a 0x1aa468983bb0512 0x210c0758b9b043e))) (q (q (w 0x202436d8311016e 0x14143e0883f0ef2 0x1b9c30689d0871b 0x22340938a0b0ba2) (w 0x3ac36886e30dca 0x141450c80810406 0x24ac3b943a98a06 0x282c2e984150fce)) (q (w 0x1f940758b9b072e 0x1721cbc7b70fc6 0xde414a8cdd118e 0x112468d8a870776) (w 0x2d41d4802508ee 0x2d2c54340258a92 0x278427b8cdd103a 0x9422689291512)))) (q (q (q (w 0x9605a85030a92 0xa2447783bb013d 0x21dc10f89a10972 0x1e3440f886310e2) (w 0x173c30d86e70f9a 0x9dc10082c48513 0xa56075823d0403 0xa543e58b5d0955)) (q (w 0xa241e983a5089a 0x25a44828665004a 0x17442e985cf0c1a 0xea41cb812711aa) (w 0x2d42828503071a 0x310c60c402580d6 0x50416c88510d52 0x1b7407580850a0a))) (q (q (w 0x94427880f0f86 0x1ac0188163016a 0xb841ec402580fa 0x2f7a018c75d05e6) (w 0xb243aa86a91862 0xc601880858a0a 0x2d4012874f0e86 0x2db4421402580fa)) (q (w 0x2d428287db1096 0x1f8c17789088513 0xc5a1c6c7eb0e3e 0x183430d82c303f2) (w 0x353a1cbc5d10b9e 0x1f143dd87d10406 0x49c1cb8a7f02a2 0x140c144838d12fa))))) (q (q (q (q (w 0x33a1d2c0b50a0a 0x21643e1872b05de 0x1ac05a899d074a 0xe9627586a8819f) (w 0x1f8c3f283a98796 0x210c1e586a88783 0x26021e4c505016e 0x25fc14a87331416)) (q (w 0xe5c306890505be 0x141446785d10ba6 0x1f2a1e8c1270a06 0xf241e887c90752) (w 0x2d428285030782 0x1d72067c06b019e 0xb7c22a83d9010a 0x1d3c3a687150e86))) (q (q (w 0x2d40128157019e 0x107c53d402580fa 0x1edc3f486d10fd6 0x1bac4ec8880819f) (w 0x173c30d839705c2 0x3ac1bd888d024e 0x1d7420f8b008783 0x24f430a43d18eb6)) (q (w 0xdec1e086cf0fa2 0x33e03580cf07a2 0x1ac067836f0e9d 0xdbe1488d12819f) (w 0x1d0c3f48a9b0da1 0xdbc36d437b8f6e 0x8e4083436f9092 0x21cc43c887d06fa)))) (q (q (q (w 0x140c282886904da 0x41c1488116820f 0x49c1cb82d9052a 0x174c48285d10c1a) (w 0xdbc46785cf0c36 0xeec53e410781d6 0x23fc1b7c479022f 0xa444ec86230592)) (q (w 0x41c3ad86c7083e 0x113c1df88b4820f 0xb6c16e829f08a2 0xc5c4d0847508f2) (w 0x340c2e7861b0cca 0x1b3c3e7893d043e 0x1d8c3dd87c10e82 0x20f2083c1070f8a))) (q (q (w 0xdec083874f0272 0x9405a8163019e 0x1c7a067c07d00d6 0x1fa083c7e90442) (w 0xe5c4be81850472 0x2240838127119e 0xb7c688407f816a 0x1cac41e898b119e)) (q (w 0x3ac03f85d70fba 0xe5c62b407f816a 0x49c59a82df0113 0x1edc49e871d0f82) (w 0x1ac05a807f0f86 0x107c1488b1680ff 0x1d3416f84550273 0x1d6c3a787410e86)))))))) (q (q (q (q (q (q (q (w 0x55c035807f0e2a 0x9603e8025019e 0x1fec3fe83f10ffd 0x24142828503052a) (w 0x233c2e885d30c1a 0x1ee43f98745024e 0x17403887fe80ff 0xeec14a87fb0ffa)) (q (w 0x241428285030562 0x17442e988af0c1a 0x49c467880301d6 0x2d43f98a7b0e8a) (w 0x1fc400841f0fa6 0x1b4c3e987b9016a 0x1f401287f500d6 0x1ff450187fe80ff))) (q (q (w 0x140c14a84150ff6 0x1744306810d0a0a 0x46453f85d3120a 0x33e3a287b90fe6) (w 0x107c0c2c10d0fe5 0x1ee439080cf1002 0x1f4c03f81570e8a 0x1ac05a80250fea)) (q (w 0x6b45e2402580fa 0x149c3f085f3040e 0xa042aa866f0306 0x42421a84750506) (w 0x12e40e38573082a 0x141428187e30fca 0x1f6c3f584530556 0x273a03fc7430102)))) (q (q (q (w 0x23bc2a783ab1172 0x12e40e384eb019f 0x141428187e30fca 0xaac03f82959326) (w 0x9405a86d1043e 0x14141c6407f80fa 0xaac3ed8c03052a 0x1f405a807f02ae)) (q (w 0x12e4421407f804a 0xe5c46a42958a0a 0x25c41708295024e 0xcb45a5437b8a0a) (w 0x21141bec8a115ae 0xe3628185051086 0x28a443a837d10f5 0x8e4293838d024e))) (q (q (w 0x42421a82810aaa 0xda41bd85730ade 0x140c28282ab1326 0x12e4067437b816a) (w 0x1b8c372828b038e 0x12e443840cf9326 0x168410382b9157a 0x60c2e885d50d2a)) (q (w 0x14d462788d50b5a 0x15cc2b88953052a 0x8da103c5050556 0x144461683ab118e) (w 0x2dc4218845052a 0x207214ac5030a0a 0x26642c58b4b09d6 0x11e423a83bb089a))))) (q (q (q (q (w 0x16b42e782d90cca 0x81c20a829511aa 0xdec067821f0102 0x264c05a85050a06) (w 0x9403e806b0556 0x49c04440cf80fe 0x26744be82890b5a 0xea43994207816a)) (q (w 0x16b2144c2df12fe 0xf2409382890112 0x2d42828503040e 0xaac03e80cf02ae) (w 0x1d52044c07f004a 0x22401840cf999a 0x2142018c0b500fe 0x2de451a807f8a0a))) (q (q (w 0x216417085ad0432 0x1aa2044c83d0556 0x50442881c711d6 0x2d4044880f0a0a) (w 0x1f7401282ab1326 0xc43a7807d0062 0x107c10f85cc8063 0x23e40ff8a668113)) (q (w 0x22436881570e3e 0x114c23a866f1182 0x107c3ef87d50ece 0x2c240388b9c8113) (w 0x2d743f0407189d6 0x1f9c19d844d1806 0x1f9404487eb00e2 0x2d428285030fc6)))) (q (q (q (w 0x107c3ed87d50ece 0xc403e806b0fd2 0xa7c22788b48113 0xefc1de89a108ea) (w 0x173c04f861b0cca 0x212c375841f11aa 0x209c43587951102 0x27e17082db05ba)) (q (w 0x1b7c3758d4f0db5 0x140c10f81f90daa 0x47c20f857c840f 0x20fc3bc88091096) (w 0x23540a888490db6 0x186c31185cf11fe 0x27c47b831701d2 0x2ae204fc369040e))) (q (q (w 0x1cdc305890d1286 0x219c424888102f2 0x107c30d861d1046 0x25f4600891d062e) (w 0x338466f8396823f 0x55c4be811f03fe 0xc240a4409f813e 0x5e6038811f97c6)) (q (w 0x210405b8843108a 0x1b8a103c5030a0a 0x1b8414586e502f2 0x21cc0bc88788513) (w 0x140c282886904da 0x1e2442f88b482f3 0xefc2c584eb1036 0x11e42268451089e)))))) (q (q (q (q (q (w 0x5e420f829f08ea 0x173c30d86651342 0xb6c16e82891a06 0x140c28285ad05b2) (w 0x107c1b74179816a 0x23fc68186e90516 0xc6430d86230b9e 0x2d42818179050e)) (q (w 0x14542e788be82f3 0x1ba414588d5083e 0x5e410c821f03fe 0x27c0128163040e) (w 0x140c03580310112 0x33d20bcc07d016a 0xf2c58d85150466 0x212439480b7083e))) (q (q (w 0x113419d42078596 0x107c27589810b16 0x1c5c39b873300e2 0xb6416f897f0e46) (w 0x182c10182c284db 0xc5c1cb861b11aa 0x1414103812704da 0x1452103c0b50a06)) (q (w 0xa2610c80b716e2 0xa24093826d072d 0x55c10381ff19c2 0x27c282850302f2) (w 0x2d403580310112 0x80c474408980fa 0x49c1cb88d503fe 0x47c0b1409f85c2)))) (q (q (q (w 0x8cc67b4179909e 0x5040bc83cb0a2a 0x266c282885100e2 0x27c42c807d016a) (w 0x2d404487dd107a 0x157a044c03100fa 0x1c520a0c48f0916 0x1d6419d8455023e)) (q (w 0xb243aa8757037a 0x1cec3a685050a06 0x1d6c20f87530e8e 0x1f403580b507a2) (w 0x2243a780890062 0x4244c385728063 0xaac140827f0d82 0x2d2c0d68d628113))) (q (q (w 0x12e411c8573058a 0x1fe428287fb0112 0x140c3fe82ab0fde 0x340c2e8860d024e) (w 0x200a084c6d30fe6 0x12e411c88ef174e 0x1fec3fe80890796 0x55c39085050a06)) (q (w 0x1fb43b587f70212 0x1f4c3fa8025016a 0x522012c07d0062 0x140c22687fd16ba) (w 0x200c33282b108ea 0x58c68186150b9e 0x2263fa87f90da6 0x1c41018a231005))))) (q (q (q (q (w 0x23042d287ff11aa 0x19bc1e987fb0ffa 0x11d452585050a06 0x2240ab872108aa) (w 0x1f4c05a87f3024e 0x1ac0128801083e 0x1d1401887f500fa 0x25640ba40258062)) (q (w 0xc61248b3b07c2 0x1f641580eb0f81 0x15ec2bf839315a5 0xccc19684ac8113) (w 0x17411981488213 0x4c469e411f89d6 0x24005813282f3 0x211420f831c83ff))) (q (q (w 0x3dc0a5420790f2 0x9b617e8c068297 0x4d2144ca4f05a5 0x19c209ac0090016) (w 0x5c646801319aa 0x8cc56e428b801a 0xa3607b828c852b 0xae627983091815)) (q (w 0xb6e098812f0efd 0xc7614080ef07c1 0x1dc0dd84ef03e9 0x16542e2812a86d3) (w 0x162426c846e8257 0x3bc336436f8b0e 0xdf6229887486f7 0xe36148841f0ac9)))) (q (q (q (w 0xe4e00a80190ce1 0x1a221cbc8db0e6d 0xea6009800d002e 0x2eca1e0c4ed0d51) (w 0x11c401680b10252 0x1e3c3b984470886 0x1af4498890d11fe 0x1d6459b83d30d6a)) (q (w 0x1d543ab8453037a 0x1cec28285030e9a 0x7c45f7402d883e 0x114c42240b18a26) (w 0x79c31a412990f6 0x32429641bd89be 0xcbc06940c98a56 0x137a1e4c333002a))) (q (q (w 0x181c15243d783e2 0xf760c18be087b3 0xf021f6c4550e41 0x15cc21a8b4b139e) (w 0x5ca1e0c2ab0972 0x2e744cf43ef8496 0x102e0f280a2880f 0x1cca215c3050aa1)) (q (w 0xbdc051445782b2 0x20b222ec2d305ae 0x4640a84461800e 0x21ec451887888db) (w 0x120e1188c8c88e3 0x23e2244c3051919 0x22a247c455120e 0xf82045c23101ee))))))) (q (q (q (q (q (q (w 0x23543ae449b81ee 0x5c14644c58fd6 0x190c1ed428d8302 0x2244a380030a6e) (w 0xe23a83e50c76 0x5ba1edc1590049 0xa0413f86c101de 0x13561e1851489a3)) (q (w 0x954638882509a5 0x1f2c086873289a7 0x107c28188450eae 0x13b6451815909a6) (w 0x1f2c23882210e65 0x56428188450eae 0x942ba802b016a 0x230c43b42219336))) (q (q (w 0x2e9c2e8823d0c1a 0x1ccc07582e71486 0x1d5c3e587e510f6 0x206c42f8789108a) (w 0x13c601581590a06 0x554040815d0db9 0x49c0ac872b05ce 0x20f442c81af01d6)) (q (w 0x214c3e187dd0e9e 0x9405a822109e2 0x12240de41558056 0x1741188148835f) (w 0x161c2028497139e 0xf2427581af0b16 0xab425c8356835f 0x1d741e88b010eaa)))) (q (q (q (w 0x8862778406837b 0x56418543578462 0x940aa8357035e 0xa2e4c9828a86af) (w 0x174c30689050401 0x41c09388cf0ba2 0x106411c80eb072a 0x8c40de828b00ca)) (q (w 0x2674015815d0642 0x6bc1ab83db0a0a 0x41e01280b502aa 0x1d743ad82e70059) (w 0x1dea016c7430e2a 0x3400b83a9021a 0x18d420f84950026 0xab462e8c8d18e6))) (q (q (w 0x2c241288064837b 0x14544c8815d0756 0x6f40bf823109de 0x2d408382ad005a) (w 0x940aa81af0056 0x1a8c068402d87b6 0x3ac41e83211672 0x344444640d18f86)) (q (w 0x141442880d1050e 0x262c39580eb05ce 0x1f743a7883d10b2 0xd5c1ed802d0f86) (w 0xac01280b5035e 0x22c276402d82aa 0x9417d894b016a 0x2d42818835005a))))) (q (q (q (q (w 0x13ac03781488117 0x1be0ac82fb1296 0x140c037808b10a5 0x1be0168025016a) (w 0xb403780071221 0xf8c032408b816a 0x1bc01280b507a2 0x2f4040809480cb)) (q (w 0x1d2c41d882b0db2 0x267415680070e4e 0x1bc05a850502b2 0x256012802d02ba) (w 0x199457180030891 0x17442e789691286 0x123c47c83bd077e 0x20e436c811b0102))) (q (q (w 0x20ec402882f1056 0x25403287270e96 0x2d40ae8159133a 0x22c261806f004a) (w 0xe016806f08c2 0xb63a684550e29 0x20d2032c3050519 0x8c4146406f840e)) (q (w 0xb2c03283210117 0x9400182a702b2 0x2564548ce080cb 0x1d5205ec3d10e95) (w 0x5b417540d18a0a 0x1c3a182e7017a 0x1c54032875d0e96 0x9400182a702b2)))) (q (q (q (w 0x340c1738422820f 0x1c9c41d86d90fb2 0x5b61e483c082ab 0x1cca0d7c6e30dca) (w 0x2220b6c73102da 0x12e44b8853510b6 0xf3c20a8b4d0ae2 0x11242238475064e)) (q (w 0x173c4b489430cca 0x123c47c83bf0ba2 0x6bc040816d0236 0x5740aa85050a06) (w 0x33820aac2a71326 0x212c18882e70846 0x5740aa87db0e52 0x3dc0d44155854e))) (q (q (w 0xa9c4c981550ab2 0x8e418e415582b2 0x1b8c3728ba70902 0x1b7c364831f0da2) (w 0x5b636286eb0daa 0x1c7c39b841f0c29 0xb9c46141a98e72 0x107c43e88810fd2)) (q (w 0x1994223847507a6 0x17442e7860d12d2 0x2040d4811b11f2 0x5b6281850502da) (w 0x19d44a18c7b0111 0x8e42e88429085a 0xb9c6818615091e 0x1f6441c8081174e)))))) (q (q (q (q (q (w 0x1dd4402882f0db2 0x140c0b687271076 0xc4404a818a82db 0x2560b687db1056) (w 0x92401882d90d05 0x31ec28180888063 0x111c23a83e50062 0xefc4b489430cca)) (q (w 0x54424785d10b9e 0x201441d87270236 0x20ac0408839105e 0x2544ca80070db2) (w 0x41c153815d02aa 0x940018159133a 0x8c4190400380ca 0x1e00387dc8063))) (q (q (w 0x1aac55c82390731 0xb9c30689691286 0x57468186dc812b 0x20b400380950ba2) (w 0x564395898b133a 0xc3a7883d10b2 0xe0128065016a 0x1d5c3a58c45176d)) (q (w 0xb4042874d0eaa 0x140c282873b0e8e 0x965ae8be4800f 0x9457983c713e1) (w 0x140c15887fb0ffa 0x108408a87210a0a 0x1fc43fc87ef01ba 0xc3f987450df6)))) (q (q (q (w 0x323424d402583ee 0x343bd402d802e 0x1cda032c0170026 0xa02042c849022a) (w 0x32a4169895918fa 0x69a04ac32102be 0xc1424480a313b6 0x452083c2cb0a06)) (q (w 0x8d40af415581ba 0x1c42a8416d8642 0x1ccc1d48071996a 0x2dc174418b8e62) (w 0xc6228085022a 0x1c4386408583ee 0x20d205bccd70e16 0x3743bb883300e2))) (q (q (w 0xa1c0c58085016e 0x140c282810702da 0x7dc00180070596 0x1c61548ce2800f) (w 0x252c1464007800e 0x21618383210462 0x31cc0d384eb05d1 0x13e417484d2816f)) (q (w 0x311418380b70462 0x7dc04282870006 0x9403880070a06 0x964208064800f) (w 0x19654f81eb1611 0x1c605e8d030db1 0x199423a84531075 0x1c63ec80710b9e))))) (q (q (q (q (w 0x56c361408582b6 0x2de0938d031442 0x114c09482e31289 0x11e423a85030776) (w 0x1b42083c5cf0cca 0x56c0c5c1530102 0x2f408380b719fa 0x2160fb8003010a)) (q (w 0x2de38984311101 0x7dc0018c450109 0x340c03a40858552 0x20ec3ba88050e4e) (w 0xc05e87d90e02 0x19bc460899d03ee 0x311203ac99d08ea 0x1c4a0d4c1f70006))) (q (q (w 0x288410186ed1446 0x1c7a0d7ccf911aa 0x2f40d786f9154a 0x1d433788c10b4a) (w 0x2144ce81a908ea 0x1d615481f70006 0x1672042c15b0db5 0x158c515857d0a82)) (q (w 0x173c44b85bf0cca 0x73c04081530ba6 0x2124042882b01ba 0x1c0c404883f004a) (w 0xc05e884b0ef2 0x1d4154828703ee 0x1ca406e8a428353 0x23043a687030fb6)))) (q (q (q (w 0x7dc001882b0cde 0x31140d480d981b2 0xaa40fb800300ea 0x340c51086c280eb) (w 0x2040a941a9824e 0x6a467e818a835f 0x28ac33d847e8317 0x3742f08cb9094e)) (q (w 0x209c4358881077e 0x113c22982f10e26 0x199423c84750722 0x173c44b85bf1256) (w 0x1c405e818b0ba6 0xc62281f70006 0x264c045407183ee 0x22a038c0710317))) (q (q (w 0xc840ad80711082 0xc03a816d00ea 0x8c4012407183ee 0x62c62240758642) (w 0x8c44a2845308ea 0x108441d408b8642 0x22c03a416d8e26 0x145a03ac1f70006)) (q (w 0x54c2e9823118ca 0x212441580dd0102 0xeec3818025010a 0x311423a899d08f2) (w 0x297a042c1f70006 0x37433f82d5020e 0x114c389883b128a 0x2f46228475010a))))))))) (q (q (q (q (q (q (q (q (w 0xc03a82870552 0x54a03ac07103ee 0x25406e815b0622 0x1d3442087031056) (w 0x6ba042c1f70006 0x314c66b86e101ba 0x22e1188777051a 0x62e36c8d290e95)) (q (w 0x22e0fb80030115 0x1c243978aa51061 0x22c0ad80950ea6 0x7dc0018321010a) (w 0x322c50640859182 0x323463987771906 0x1c32045c28719ae 0x2ccc281883501ba))) (q (q (w 0x2560a881530226 0x248408985291811 0x1b643748a21141a 0x6a662286eb0d86) (w 0x924282850300dd 0x29a037c2d31666 0xf2c027851503e6 0x8bc03781ff0c72)) (q (w 0x1ec04081a902b6 0xaa405e808b012a 0x230444b8085050e 0xc03a866f0cd2) (w 0x1452037c07103ee 0x7b4038c1f118fe 0x264c146830300eb 0x21603781f70006)))) (q (q (q (w 0x22e012830301b1 0x1f8406e81071119 0x311418188df19ae 0x25403a830a812b) (w 0x1d605e8c450116 0x1bc0fb8003010a 0x10c41208864810b 0x1cbc5d28a5108c6)) (q (w 0x251466b8c8d092e 0x21417c82f7051a 0x1bc16c81f70006 0x7dc0018074810b) (w 0x2944ce859e80eb 0x335c6468c731906 0x1d417c82f7128a 0xc04282870552))) (q (q (w 0x1be03782d903ee 0x288203ac4210e15 0x2cc0938453143a 0x1f4c37d88030fe6) (w 0xc003806f0e8a 0x10843f8408583ee 0x1c03786fb010a 0x200a042c1f70006)) (q (w 0x44c510408b868e 0x92446082fd05a6 0x454050866f0e42 0x1fcc21080dd08ea) (w 0x1d145f2808b0fe2 0x7dc00186fb1006 0x1e042800700de 0x1a037c0f712c5))))) (q (q (q (q (w 0x2043d44085861e 0x256262884a8117 0x2863f581271095 0x219c4408ba70e6d) (w 0x2ce3f488230f22 0xc205ec1c509c5 0x346474031860a 0x1f6a06cc0130302)) (q (w 0x1c2a083c71f0236 0x66462741a98a0a 0x2234394419994f2 0x4bc37941bd9486) (w 0x806623883483ff 0x80e37c84210fb1 0x81e37684210e4d 0x9b202fc26b00bd))) (q (q (w 0x228c215422f8262 0x9460bf8c1a8483 0xda2136c0c31121 0x9544c8428b8466) (w 0xb8e2468ad08563 0x13ea174c48d0bb9 0x5fc49142eb82fe 0xc2e0bf862a85e3)) (q (w 0x129a188c25511b1 0xbf4145431f8282 0xd1e12a83a68517 0xc2a178c23305e1) (w 0x1e3c402430b8612 0x28a1abc325103e 0x47457e436983d6 0x7260f281c8872b)))) (q (q (q (w 0xe664b486950995 0x20121d3c2f718e5 0x47442143a98b32 0x91c0b943c18e62) (w 0x1f6420f87dc8793 0x215c059875a87a3 0x63c4c185ca87b7 0x21ec280887487c7)) (q (w 0x101e610875687cb 0x106643b850110e1 0x20ea214c4c10561 0x1f92215c859083e) (w 0x1404399442d99ce 0x140442244618e62 0x89419044899086 0xb02253c3030937))) (q (q (w 0x131617384c18232 0x2d2265c0850e9d 0x30a410844d399ba 0x13c61e887e889db) (w 0x1d32279c4551091 0x28a27accf919be 0x12743c344fb8366 0xd9a290c5d309ff)) (q (w 0x19321b3c4530d6e 0x91c0b8452588aa 0xb5a293c2d505a6 0x1fca294c1c1048e) (w 0xc0429343ed87da 0x15162d28aea8a87 0xc322a3c5010ff9 0x151c3fd4555978a)))))) (q (q (q (q (q (w 0xf0c3c983508a8f 0x252446a455f8696 0x15de27786b28adf 0x1d522bcc50510e1) (w 0x22f4160457d9866 0x15fe3118613062a 0x85a2cac18d1a99 0x125428844fb89f6)) (q (w 0x268c4f6459b8926 0x17e02f823a8b3f 0x286a11dc1bf146d 0x168619983310032) (w 0x1452024c0490f71 0x49c22345a998c2 0x16c644686590b5b 0xe7446383a10e31))) (q (q (w 0x171630688c2873b 0x249c0a745cb8ba2 0x175627583728b9b 0x290a2eec345172d) (w 0xb022f0c2df1576 0xcc18c45e999f2 0x17a455184468be7 0x243433785a519f2)) (q (w 0xb1c29645e98cca 0x17e659487a48bef 0xb4e16a89a505a5 0x4c409781711585) (w 0x1b409781708bfb 0x5d2300c8cd16ee 0x5c41684607825e 0x17e430bc8d7025e)))) (q (q (q (w 0x4c430345f99652 0x4c609886168c0f 0xaca117c22f0025 0xb645ec461782b2) (w 0x18ae18c83150432 0x2332037cc8d00dd 0x2cda036cb7700da 0x26ca31ac2c113a6)) (q (w 0x2be414282870472 0x13e4667463f831e 0x190661681c70972 0x9f40b98037042d) (w 0xdc6604643848e 0x1966451887e8c8f 0x19ce0c184ef18c1 0x17e679805f0e81))) (q (q (w 0x19d627788c70a29 0x84a33cc92d0825 0x33ea01cc2110072 0x3ca33dc14f111a) (w 0xa046878cb1002e 0xaa42ac899301ee 0x1a2669586d88cff 0x19ba0fac1b303e9)) (q (w 0xa742ce4691955a 0x29c03b81608d43 0xf9c05c89b480ef 0xfd405689b4814f) (w 0xf9e27c875e8173 0x2f3a351c54f150d 0x7bc51a46ab88c6 0x2ba44d046b78d52))))) (q (q (q (q (w 0x1b162778c2c8d7b 0x35c07f80ad029d 0x225c25a838c815b 0x1b1e14887cc81af) (w 0x21da35dc0110d75 0x2b6c51046c98a06 0x196443e46cd884e 0x1b3e22984428cb3)) (q (w 0x1fca36ac18d1189 0x2440b946df8ee6 0x91c65546e1947e 0x634123816e8dd7) (w 0x283237ac2830502 0x1c2665c85371266 0x1c5e32589690885 0x12ca322c5350c89))) (q (q (w 0x1c3fa4719831e 0x4c60988288800f 0x24ac13b83dd0825 0x2e844cd4289920a) (w 0xf761d583b1133e 0x2e3a392c50110a1 0x34637459f8b3e 0x6dc5d0472d8026)) (q (w 0x8a445b472f8e5a 0x11ce33284728e7f 0x4223a9c08b0e09 0x75c161475f8972) (w 0xcc02441d783c2 0x78645d881c8093 0x2d6a25fc4bf0a2d 0x49c2b7478189f2)))) (q (q (q (w 0x13dc25e87828adf 0x323400b8013001a 0x125c4e786b70d52 0x2a1c35184b90212) (w 0x4c0068b148213 0x166c27c84eb002e 0x28c4ed8b148d47 0x323400b8013001a)) (q (w 0x8a426947878b36 0x302c24289db0f27 0x1e1c1f3851503ca 0x2c52351c1090d46) (w 0x1e1e00c8015001e 0x1e1e3c384eb1175 0x2c523cbc50103c1 0xf723cbc79709d6))) (q (q (w 0x23fc23b8cf704a2 0xf1c1dd83150c46 0x20405a425185b2 0x1fd436989eb091e) (w 0x1d145f287f30e42 0xec41e583bb04a2 0x30642c2844d15e6 0x153c2b88a6f050e)) (q (w 0x9461e38d1b139e 0xf76428850110a5 0x1fd43ee86cb0e55 0x6f433d87da891f) (w 0x4243c38250837b 0x262c4b641098d46 0x9463fa87c30e0a 0x19ee27588bb1831))))))) (q (q (q (q (q (q (w 0x162a351c22917b5 0x13e44ed839d03ce 0x1e960e0862a8da7 0x2b323d3c1b70145) (w 0x8e404d47b3884e 0xdfc31e81688f6b 0x112c0e980630716 0x197416282c10b5a)) (q (w 0x148c34d86990b4a 0x11643414063824e 0xdfe5e6821483a7 0x230418a88951441) (w 0x6dc1eb463d8c4a 0x1a6e08d8b7287af 0x30ba3e3c3cb0a29 0x35943e3450f8a1e))) (q (q (w 0x2b743bb481392c2 0x7046ae82110952 0x224617e8776905f 0xa4e10c821f0525) (w 0x6cc17b822517b1 0x225617b87769127 0x15ca45ac0030875 0x189c3514573855e)) (q (w 0x22e65a58952916f 0x138a45ec191147d 0x6cc3bb48bf876a 0x23465fc87769187) (w 0x276a469c02b1186 0xeb428b48d98382 0x6942ed45578aae 0x6cc1d78212834b)))) (q (q (q (w 0x12b46ae8777146a 0x20a2edc8390972 0x176c01548db93e6 0x225449c89aa8bb7) (w 0x12d42858bd905b2 0x13942ad88070056 0x138c1d984ac8a17 0x137c285802b0382)) (q (w 0x2fba285c02b0382 0x18aa46fc5131a62 0x1fc449c85611132 0x2f6446f8895096a) (w 0x156c01588071aba 0x28c2285c83b0a16 0x156c3f889391136 0x142c461802a9133))) (q (q (w 0x142e46985db18f6 0x20aa2edc1c11a95 0xe7e4a1882d073e 0x176e6ae85db0071) (w 0x1212285c50b0056 0xac2858487105e 0x20be468802a8a17 0x144410c84b51139)) (q (w 0x6ec3bb489b8a2a 0x121c015882f113b 0x121c44e8b54905f 0x227601588950056) (w 0x20ec1488c7b134d 0x189414983169187 0x34e441642938d7e 0x230c41c82930b02))))) (q (q (q (q (w 0x20ec242849909ca 0x71a149c2d90fe2 0x258411b46bf91b6 0x230e41c8c2d0c4e) (w 0x273c4ce8409187d 0x1134349851d079a 0xc545b484150c36 0x31ec2a9879b1136)) (q (w 0xa4c461855b0522 0x20dc418880705b2 0x20ec242847b0f46 0x15c5dd42938fe2) (w 0x147404e8477087e 0x23fc07380e10316 0x344c2e786930b66 0x1a2430d86210c46))) (q (q (w 0x1b6410f89d90e96 0x20b44538c3f02ae 0xac15b88050eea 0x11ec28587a3106e) (w 0x22743f887bf0522 0x1aac393882f18f6 0xa4441d83bb105a 0x31ec44e87f10f7e)) (q (w 0x13645aa4057905e 0xa4463d80571136 0x227414987f1090e 0xac3df850b105e) (w 0x2765aa802a80af 0x6ec26c82371859 0x22741498487013a 0x20e401587bf0a16)))) (q (q (q (w 0x204c242882f00ae 0xe7c3534057890e 0x142459f409d8ac2 0x1e8c282883300ae) (w 0x20d41d584dd0a16 0x15c28587a30a06 0x62e120868e81c3 0x20cc02b850b167d)) (q (w 0x15e28587a30a0a 0x14d463d8d410b0d 0x13ac48842939136 0x31ec04e439f8f46) (w 0x13941cf809d9076 0xac3f889390526 0x20e425a80e10a16 0x272149c0570972))) (q (q (w 0x139425c8839096a 0xc8414380e10a2a 0x62c0158057112a 0x8c43bb40578056) (w 0x1e8c6a3829300ae 0xc15940578a16 0xbec40386a30062 0x2763bb88a30056)) (q (w 0x5440a980e71939 0x20b448189d881c3 0x11341dd83c50db2 0x20c4403858b1136) (w 0x15343d188391272 0x2df43518c0b0a6a 0x201c3bb82ff09f2 0x1fc401580570f7e)))))) (q (q (q (q (q (w 0xb1c2aa409d813a 0x141441984810a5a 0x15c4488503106a 0xac44a802b013a) (w 0x62e44a802a81cf 0xa4e2c084c70891 0x20ac4ce874b0236 0x186c30e890d1286)) (q (w 0x17da1cfc7271076 0x8640e380390be2 0xc5418b82871272 0x15c2618891073e) (w 0x39c05a82d9013a 0xe7e0c587f10056 0x62c04e8a090071 0x2d41cf88350382))) (q (q (w 0xf16015889101ce 0xf1424083d70619 0x2d404e80571122 0x20d40c5802b01ce) (w 0x226439340e7873e 0x25dc41c88951122 0x12d404e883b0056 0x1414073c0e70a6a)) (q (w 0x62c2ed80b48317 0x39e07384990056 0x20cc41a8481178d 0x1ddc0c5c5050a06) (w 0x1dda186c02b00ae 0x201c18680b50d46 0x348a073c0e70056 0x2cfa1cfc8351aba)))) (q (q (q (w 0x39c02b88330902 0x1e8c282839f1aba 0xbe419040579aba 0x29ac46f439f850e) (w 0x84c1d88516878b 0x27407383c50382 0xc343d18057100e 0xbf45e8402b8056)) (q (w 0x334c2ae8b8e80af 0x197c30280eb1782 0xf4c32d86971256 0x2b1c5ca82c2813b) (w 0x1a9451e40e785ce 0x14043e5430d8c36 0x11e449f8772878b 0x9944db43d78842))) (q (q (w 0x3fc0d1801f03b2 0x54c0808319015a 0x996314840c8347 0xc520d1c1a30629) (w 0x19c3214409910e 0x2a0a033c27d042e 0xf4c38b44d987a6 0x1f43a6450b8f1e)) (q (w 0x1f4a296c78f0822 0x1cca2a9c7e90522 0x13e415845558236 0x6cc17b8d1c8abb) (w 0x334a2d9cc91044a 0x17de20885db924a 0x20a310cbab0211 0xa44387887d1696))))) (q (q (q (q (w 0x20844328287051e 0x190e07588368c53 0x1cd20e1c3850385 0x56c39a468982b2) (w 0x1a9e11880a48d2f 0xd3229dc0f10a75 0x24c4560434d818a 0x3ac33c8b9a8d57)) (q (w 0xd1e44183468eeb 0x19c23cdc5af0421 0x30343d047978f2e 0x5d424c8b150a0a) (w 0x260c1c947a1865e 0x91c0b9827d0f42 0x31a4205864682e7 0xe4e13d899302e6))) (q (q (w 0x323d0c98910a1 0x264c66e87a3978e 0x9240b9848504f6 0x20f21c9c393016a) (w 0x1efe42a882d0c92 0x1d2c41d89c7029d 0x9f43cc83929027 0x1d2a0b9c173007e)) (q (w 0xe4e3ac86ef07ae 0x1e6a36fc6df0fe1 0x264c2698799837e 0x2ee413e817304f6) (w 0x1e6e13e8249090e 0x12141c18bab0105 0x7144ed84eb09c2 0x5cc00a82490f36)))) (q (q (q (w 0x134a0e2c27b1326 0x3dc0dc8485178a 0x1e6412481c50d7e 0x9f40b9827b1326) (w 0x21543d087be8373 0x9f6179874e838b 0x5821c1cbc30fe9 0x264c3964161845e)) (q (w 0x24410b8ba104f2 0x58235fc015037e 0xc33f83490006 0xaac1a441618d7e) (w 0x1c2441e467f9326 0x2164382882d01ba 0x21442b874f10aa 0x2ed414380b50006))) (q (q (w 0x15662d982490ab2 0x15662ac82490481 0x156417d894b01ed 0x33dc0428a968d7f) (w 0x1564190822b0f33 0x262c558882c8f37 0x215442b883d133a 0x92404287050e9e)) (q (w 0xc05a82f90d7e 0x1efe12a8c808f43 0x1e6c3d0882f8456 0x21840e084de8f37) (w 0x1a94349851f08fa 0x10c442e8a970ac6 0x124c24a84af010a 0x33dc6398c8b19ae)))))))) (q (q (q (q (q (q (w 0xa9c07b80a5191a 0x8e43cd828704f2 0x11f635f85590492 0x156c1548ba501ed) (w 0xa3223ec55908fa 0x147e154855b174a 0x147a21dc9970875 0x1566154847d12aa)) (q (w 0x1afe23e89550519 0x32b429482090851 0x8ac35d42098182 0x8240b781bf05ae) (w 0x2054360828104fe 0x125c24a8ceb12aa 0x213c04287ab198a 0x8262ac847d0d7e))) (q (q (w 0x2a5c214c22b04a9 0x15660bf884f010a 0x2f44051831b05a1 0x2144cd45b38b66) (w 0x1e6417b82d10376 0x82423e85590b66 0x8242ac85b3016a 0x312c146420988fa)) (q (w 0xa1c29a88a488fb 0x11f41538c4508fa 0x252c2c3858b089a 0x2f4418d828c88fb) (w 0x11f418283070596 0x12541158bd08597 0xb2e16584f90596 0x23043ad86b91091)))) (q (q (q (w 0x1fa418dc4750cde 0x20e422687110412 0x13e42c58c450596 0x11f662582a7060a) (w 0x31ca2acc14f0eb5 0xc6a165c2cb08fa 0x5643888839188a 0x8243f4884908a6)) (q (w 0x18ea18dc2cb1102 0x14041b083bd079e 0x2c8c51385b1022a 0x14c41c80d510e6) (w 0xa9c2688281198a 0x219c059815f0472 0x1cdc08e8453104a 0xb2c44088490636))) (q (q (w 0x1d6c37482090fd2 0xfa428d85fa88fb 0x114c1ca8b130176 0x5741ed8c4505ce) (w 0xc6c39b826b08fa 0x1fa416588811092 0x296c3bb431b8412 0x10c409384750cde)) (q (w 0xa321edccd717be 0x114c1ed82a70852 0xb2c18d87e1128a 0x1f621edc209016a) (w 0xfa6104831b083e 0xf540bd85b90199 0x28ac07f853f0a82 0x1be467e8a0d0f66))))) (q (q (q (q (w 0x56c0ac82870da2 0x1f7c0e78137094e 0x24c433785c30ece 0x19943ec8669112e) (w 0x2d43f5845308ea 0x10a655286f882f7 0x27ac341809107dd 0xa9c464832105b2)) (q (w 0x2b8c1e987e70852 0x8940bd871f0236 0x19bc46086670fae 0x11d4332890d0fb2) (w 0xf6c3f5845307d2 0x82405a82cb0636 0x319a0bdc2090e86 0x5fc1bf821303d6))) (q (q (w 0x34842be42a7844a 0xec41da85150cea 0x14546908d4a87d3 0xde41dd841f0cea) (w 0x1994547847708ea 0x23542e885cf12d2 0x89418d807b07d2 0xeec4fe43e9854e)) (q (w 0x225c332847907df 0x174c2e78287016e 0x267404a84a702b2 0xb2c10483e908a6) (w 0xa9c03d82250636 0x25605a83db02f6 0xdfc0bdc3b10a29 0x8940bf8d21031e)))) (q (q (q (w 0xb2c2bb84888597 0x27aa165c1f7012a 0x2cf418dc1f102f6 0x22b4381437f844a) (w 0xb2a1edc74d1056 0x8940bd42cb86fe 0xf72153c37f054e 0xb2c1538d2109de)) (q (w 0x16c2165ccf7054f 0x2c721bfc3d308a6 0xa9c28f43e9883e 0x7dc04a80248853) (w 0x25621482cb054e 0xa9e44680dd1059 0x8c4190830300e1 0x147c15480950006))) (q (q (w 0x3740328c7680e3 0x1454622882d0756 0x14144cd885109de 0x174c4958cf70462) (w 0x1c4265883d054e 0x1c1410487dd016a 0x2d404280950006 0x100421d4071812a)) (q (w 0x1042042c1c70106 0x826210809581be 0x28420dcc1b90505 0x9b201fc041007e) (w 0x255a020c6eb03ce 0x79c153c0a3191a 0x2892154c2491426 0xb2e0b881750662)))))) (q (q (q (q (q (w 0x1bea136c8cd04da 0x186c18a8801141a 0xc0e2e985cf112e 0xe32154c2a916ed) (w 0x6e413f4429912e 0x1b6036826c8373 0xdea136c49506d1 0x228c084427f81e2)) (q (w 0xdee007879686d3 0xd1a21dc75f116d 0x166c503434784aa 0x132e4a58c1888fb) (w 0x692268c1810e59 0xb3403341a58916 0xb36451862080cf 0xdea053c329014d))) (q (q (w 0xd042af4015802a 0x87c445815086f7 0x16c5cd421f8102 0x12e4188451f9776) (w 0x1506567840e8623 0x32322afc41f1149 0x278c3a0457785fe 0xc5448084448b67)) (q (w 0x16222dcc7450e9e 0x67404345fb8aee 0x3422043c25903b2 0x8644fb412d825a) (w 0x76608e872a833b 0x9663af86270621 0x87610e8b050bbd 0x10840b684530e05)))) (q (q (q (w 0x2352188c47908ee 0x1f422e5c2e10b96 0x216444087131372 0x188618085f88bbf) (w 0x54231dc1b70071 0x173235ccce1020e 0x95c0fd46bb81b6 0x16ce2d9875a84af)) (q (w 0x5922a9c5530f6d 0xeec35b46bf971a 0xd740f88a888da3 0x1bae1488b4e8dd3) (w 0x1cb63fa82e112d9 0x1c4a3cbc11315fd 0x1b8410b4799861a 0x1e6e10687ae8dc3))) (q (q (w 0x137626e826d09c5 0x113422989e11005 0x1f2407587548f43 0xffc44188e08f57) (w 0x1ac038802a8f5f 0x6041fe878280d7 0x3dc0068c8d002e 0x7742cb47838026)) (q (w 0xc540d08581160a 0xd842f247d7862e 0x32c0ed813e86c3 0xcf431985b70b3a) (w 0xd4427b858a8197 0xf4c1ef413f95e6 0x1796148889a83b7 0xd3616a834d05a1))))) (q (q (w 0x53a083ccdf020d 0x109c18647d99566 0x334c2ec89ec902b 0x174c48285d10c1a) (w 0x27b44ef8b8e8bb3 0x1f3a418c6950c1a 0x18bc2da488781d6 0x96c02380cd06aa)) (w 0x16fc07f810107d6 0x54c56585d30176 0x47884e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425561),(3,105565397712943),(6,15302230151),(9,15302230155),(10,139103657549970),(11,15302230163),(13,1121530462466408600),(14,37783175050993312446734358),(18,1409114),(21,1491030),(22,16309321900),(24,139101174431917),(25,1116992773347090489),(28,1035927981665935530),(29,14564114486),(31,1094484123408851079),(32,842273747243294867),(35,11053743588750140103585978341384064889176195186694),(36,1116998272919207993),(38,37783396443450693089165368),(39,128103306305670),(42,76171513934021143378673711),(43,8412566580757278351517),(46,139103993200816),(47,12215058455),(49,2332739577330310856679650824142879),(50,1094503917571096749),(51,58639802157850232190361751),(52,96768768655499),(53,1523798),(54,8965964399369407094918),(55,1139547611231715500),(56,1581239),(58,8486186877131357364311),(59,515041091276092816812334497928),(60,767579348133044891700750114838),(62,100061598179351),(63,15435825199),(65,136904701575352),(66,1121523313157734552),(67,2515266397298923009770605854867484),(68,63140865388218089759925032312006836290),(69,284753715345052492021589286929),(74,12617969311017995788313),(75,1441187618644942863),(77,3209985700644520189978),(78,859166961513258265664530341919),(79,4612095881731566329887),(80,1135009369000501275),(81,15302230187),(82,16241754226),(83,2028471242300489109506482273075206),(86,86448526675474818955157523),(88,1135035764528619696),(89,623996740063539188497021026335),(90,1425454),(91,9298275989428407902297),(92,16617236399593237087901235419493253126),(94,1058470170803527819),(95,134702188167317),(100,1099011914909302966),(101,1740989771712052234733328252064278093857697229139720994834),(103,62679277158430),(104,15435423774),(105,8670987639222433071242),(107,127248039242166956353658935),(108,15302230183),(112,1012721392766761445256419581966),(115,7708093146764150929878369727389722),(122,12215058583),(123,15302287532),(130,102815948431456),(131,102265050619931),(132,139104932790464),(133,15435776047),(134,29319808829440772280672285),(138,3579078226246335963158),(139,8707408186729768165432),(143,1139539913643524241),(148,1135035756072149085),(149,1338782645162543749576811622776838),(150,93694961005834405492809743),(152,73450914385105060206190726),(154,12483518599),(156,36573585126071831024336951),(159,76472970760795992041685149),(160,206716307021912),(164,129758144528556),(165,125356876333212),(170,29319808829440770670043161),(176,1121499123834839179),(179,1116946039942357079),(180,10994736874783114616842),(182,1134990677303369817),(183,873790146729820294),(184,873792345753075846),(185,9187320822455002652810),(186,124804368777350),(188,842259452384034902),(189,15839133839),(190,873793445264703622),(192,1597612),(194,475398294783730485647275974685),(195,1139539910891774106),(196,14351810109017361276934),(197,1094477525398765615),(202,100067236438150),(203,126456052433063),(204,8929260061856649109678),(205,126456052375686),(206,96218407903247),(209,29233222134314316329596799643072931737703702249482),(210,31738066224962816346259490),(211,15704883306),(212,126454038126616),(215,1288055334031769617),(216,1621353597059530792),(220,1121499123901980838),(222,1288131758478581782),(225,129207784300683),(226,73148646198792257899216918),(227,136905574113464),(228,1053939631262097546),(229,1053944578930204810),(230,1053944579064422538),(233,1032515441575152628214060523546),(235,1414190210337841178),(236,702614324535320603),(237,36574286205931623916429337),(239,846779546028318867),(240,15839289450),(241,9335169497371264868506),(244,8707777500041624166456),(250,71333560175304735186067596),(253,282270278373146871828672757766),(255,56523075042764573104979992),(256,128653061865561),(257,837753100084912186),(259,702645111263797276),(260,12618009843414642122777),(263,139102986395821),(270,545876061361665667304111665923973613715490),(271,2398346971400487780369),(272,129205301280941),(273,125356339503249),(275,128655746777152),(279,125356876210315),(285,69520134529876093897367686),(288,139104462839981),(289,11289920813158069854226),(290,11289920815357093109778),(294,1139539910891774108),(295,102266796662930),(296,58035154658990141859135519),(297,1139547061072363626),(298,1876144),(299,282270278373169389826809610246),(300,9298280536463107358896),(305,14020088496554242416693),(306,465522895143708307142464802077541291606022),(307,517249969341432039186687935647780430217282),(310,1941675),(311,139103993299061),(318,16912195614),(319,824242854582894622),(324,1042415336882693115867868577814),(325,1058448728380383377),(326,125356675096748),(329,940939006552453628518105317402),(330,129208186937489),(332,1441187618846318617),(339,133602609561771),(340,133603213631642),(344,136355281420464),(348,9335174031210683146397),(350,127008761110663),(351,52174511276858908223245567086349860904),(356,139104126099486),(357,73449143448125039587704966),(358,9335174026812167127234),(361,1026924081684275354),(365,842259452384034912),(369,32947139672586426409041964),(372,32947139636544433371283490),(373,9187433426190589100205),(374,136355147202680),(376,1121512868468334737),(377,138544975421470),(378,1058458625931321514),(385,710652543034858720026270597176),(389,1139517370165207197),(390,15201053931985523187737),(392,12987642818567015686224),(393,1139544311153205436),(397,103915661418669),(398,8966135534505979953305),(399,62476231120297846563851675032787419202),(413,19109802627395240610011181250073083938),(414,14794739153262386675778),(419,121510599082160),(420,16711983256),(422,846779545692635279),(423,123314123386407213708361757),(427,1540364119575298115),(429,1026926830597660847),(430,1139547611231649980),(432,3166841946426044148030950735741819418986127386),(435,4612208489316584456252),(436,16980582616),(438,1094503917571219657),(439,9335151513212546416811),(440,96218408689806),(441,15839338672),(445,9335169520463760695496),(446,9298194897145512566875),(447,309519770017737215012013072406),(449,864776898751496253),(451,128656552321162),(454,113643491624268673533354039),(457,73145620333782669776371734),(458,3579078226249758760989),(459,9150404801458388541468),(460,1032479775976032704315389599826),(461,1441218405574606903),(462,129207449002157),(463,869297544232149049),(466,1139547610694869200),(467,1116998823145070712),(468,22951780374),(480,1035913683047768091),(482,128655075106870),(484,7158178974346951868550),(488,102262702284858),(491,34760196392146288641253398),(492,2434136759790973803798492227059736),(493,157240364056590),(494,15705358432),(495,4464634531228745654297),(496,133605830836370),(497,1040432681274704047),(498,138554170458236),(499,139102181105837),(500,12987070844371909402653),(502,864776896872423488),(503,13872744243490359746616),(504,9187573052624927637678),(510,133605831123122),(515,128655142739998),(516,2398346976348290105366),(517,15302271147),(524,133056612319346),(529,86749614864629408065093692),(532,127243907094933251748798519),(533,138546787590233),(534,128658297012282),(535,37782510941179011878084630),(537,13023919262985399754778),(541,1121523313359052973),(542,37783396492985339442847800),(546,1585333595798208599),(555,1053948425945301020),(557,127005405601927),(558,1026926830463369370),(560,128658296766492),(564,27506309415048039130251290),(566,1288061931101593614),(567,134156727894237),(568,1053948423999258730),(569,1855536378965327952),(574,1117022465396703432),(575,1621353595046060072),(577,15235293361),(578,16242229475),(579,16242262243),(580,15705358426),(583,11806781000567619321912),(589,869298094524981421),(595,869295894897729693),(597,12215222326),(603,13724936101522781667380),(606,136904701657289),(607,136903157948592),(608,11584825526706189361181),(610,11585118260681968443421),(613,9335115465721481019580),(614,7708172341677700124820318760296474),(616,125356071026830),(617,15705358510),(618,15839371440),(620,86744892187379471762055193),(622,15772434634),(627,14020088496555383291949),(628,1639370194860736556),(630,8633913992795529773222),(632,136351924822074),(633,1116958684795871261),(634,10469466139),(637,1026923531123081358),(639,15532703502249109282872),(643,213862125977646),(645,34760011924706101771714630),(646,8670911078028834889870),(647,8597223194671170576554),(655,3189129079498663883898924197566310466168438790),(656,10588976090494949449784),(658,34760196392146838866862102),(659,58639839069354975732777094),(660,8670811988390866796691),(662,12618392664777339625542),(668,13872496542212319518776),(669,824242854582894678),(670,127558852468871),(672,5131994359914411246737367526473750),(673,626456299680560257235109888134),(674,130872714015405558066536474),(675,128658297061440),(680,1139547061408465069),(681,9150449853955188408377),(682,8633778846318163386395),(683,136352797950119),(684,1288165840923082774),(686,1139547060603060397),(687,4464634536726975143992),(695,3357676757270472679438),(697,9187523502581048852632),(699,139103456174267),(700,133056342933551),(702,15705358366),(703,129361814882671981649944602),(705,136355885326525),(710,111613115228333),(711,37783396411922745173434393),(712,14351864145614343323654),(713,12765583798204147130397),(714,8633913996643820191879),(715,14315123789751604543522),(716,188022327369750),(717,1876176),(718,15089887040847405711394),(719,287236849089221411937397956634),(720,133603750527158),(721,3514655),(722,3547451),(723,138553901154351),(724,8634013077484957196454),(725,11806479192865622056977),(726,12765561280206010277919),(727,125356339503279),(728,3394610782212584628246),(729,1116998272918429726),(732,58032903867947036598272030),(733,3350805),(735,3449113),(736,3514649),(737,3547417),(738,1032515439619671655611281924127),(739,1121526065292247087),(740,3416349),(741,601676641603635984366515249166),(742,2066283055127776673814),(743,3383583),(746,139103993143472),(747,1116998272918749241),(748,710635919714376543991970873366),(749,12654984380961251581974),(750,14832705692),(751,113648325319781065383968884),(752,2398342472748662759446),(753,175934544551984),(754,8707800018041640067127),(755,14352026281799475060742),(756,874059421176295198406792937531),(757,103366643761299),(758,69823841845915484492710030),(759,3350827),(760,15705358563),(761,11807033199947460124720),(762,3186995),(763,284752808613717738307371589654),(764,73449401725068867697614982),(765,1139544861378838715),(766,58639802126322834567553158),(768,73449401725068868234485894),(770,3547447),(771,1022419930287661190),(773,3383611),(774,3416379),(776,34760011924706101771681818),(778,309514329630174494103362068497),(779,1116998822876594333),(780,80273610948675),(784,76473524082046261934661766),(786,3547457),(787,136904701354157),(788,73148535401244119391477815),(789,96721223748140282277273656),(790,14647165200672710262850),(792,14942313105852063088706),(793,15052993570294320398402),(794,309521584070553912365539541018),(795,1026923530787463307),(796,15570837649),(797,8671005642625155195053),(798,1072112597870639041122626953241),(799,571983612963129057768741756954),(800,9187568546823122845869),(801,1089933785677684759),(802,1094477526070108243),(803,824254950485975175),(804,34760233285634986286137366),(806,34760196396652087829258262),(808,3514711),(810,7158165463547868733606),(811,11437373169657520209951),(812,1089977221018222706),(814,3514715),(817,80273610948709),(821,96768768655495),(822,80273610948638),(824,1035908187906162790),(825,8744594457237787090983),(826,129206576562349),(827,3481959),(828,1292580927314640918),(829,9335110972567818141884),(831,16711983287),(832,1585335794821455960),(833,1032515441575152628765896966170),(834,34760011924705551143452694),(836,1089977222964330524),(837,1116972981198831736),(838,1053922586415644778),(839,139101174456492),(840,194076486410296),(841,3383667),(842,3416435),(843,1089977222427459612),(845,10551947467966604615705),(848,1012665177679264893948108488729),(849,873801694353678509),(851,133053860421746),(852,136905037242576),(853,15237447501882203758617),(856,1950108670390165526),(857,1117022465396433069),(859,136904701509805),(860,1288131758478581774),(861,2066283055127776673817),(862,29319698112935438443733009),(863,1058460274527674520),(864,101167352135815),(866,1121525515335106733),(867,8929043853335708835897),(868,133056611369007),(869,1441187618846343197),(870,62868607123875458585935897),(871,12765709902292852555850),(872,136904701222993),(873,1139539913509281965),(874,8670811988390866698375),(875,134156727894228),(879,12618437700773613142038),(880,7158142941151282643090),(884,1139547611231649965),(885,11806479223652350386231),(889,684627416971264024),(890,58639802162356030840946826),(900,309521584070549423609117614102),(907,1544785255830536266),(908,1040455772025577647),(909,7711175920355039723542),(914,15435915360),(918,475406757559489587491872391193),(919,1058471269778186382),(926,3394610782210705539086),(927,127555094290574),(937,3083211014981666916440323444170769),(943,16711999683),(944,139100033490974),(946,819735405792378934),(948,837749804301860922),(950,864771402066083904),(952,869297544030929050),(953,12618090910408166268950),(954,3210102802481504575502),(955,1409110),(957,80273610948698),(959,80273610948704),(960,139102986281117),(961,1094500067468443820),(963,16980426947),(965,10551947485560401289245),(967,12618090910408166268998),(969,128658296938669),(971,1558361479949549659),(972,1020138762372319218139260452929),(973,8523418193530180657295),(976,73753145830951484157288512),(977,1058471271925768327),(978,96722736412686121257410616),(979,129207918518443),(980,34759975017706601956188174),(981,1035927976699158551),(982,27808651550416138681237526),(983,8560316192426871554242),(985,12618117929806504124441),(986,6604326222345617530906),(991,869298644482130095),(995,15839133841),(1003,7870515857365382719099762832277538),(1004,3394610782210705539094),(1008,12483657786),(1033,76165905713947888033415190),(1034,15201053931985456078873),(1044,1134987379708313724),(1047,106115557187759),(1048,8458391268877788209022059355234330),(1089,1026942225639678146),(1090,2629919),(1091,9150404781668655423511),(1092,37783396497493888617611320),(1094,1288079525166702614),(1095,1288165845353037846),(1097,873804443132747949),(1099,3449209),(1103,837722313356206107),(1104,1094503917638443206),(1105,16980582593),(1106,4464634536726975152184),(1107,4464634536726706651192),(1108,2892063),(1109,3088695),(1111,3579064711049407315990),(1112,207262304403512),(1113,6457108103609828458526),(1114,119311240331438),(1116,626472924476817982466171535513),(1117,15839617219),(1118,127005338452103),(1119,129207784259727),(1120,3547423),(1122,1058448728514674830),(1123,129206173704365),(1124,828762948495417479),(1125,2066283061724846432270),(1126,1094478076094898346),(1127,10551947485560669921311),(1131,8965991420966902775942),(1132,1139539913509134511),(1134,480377561656164984347566645382),(1137,34759975017706603835285526),(1138,1288059732078305294),(1139,139104596893867),(1140,4611978784841981575194),(1142,1044962120432017583),(1143,139103993397456),(1144,1044962122311065775),(1145,75263971064079190686351406),(1146,139103993348298),(1147,2398346971950243561486),(1148,1288079523287638030),(1149,1139513522008596634),(1150,80273610948694),(1151,3514721),(1152,2892097),(1153,176478126571600),(1154,3449143),(1158,3383643),(1159,190771777732688),(1161,2580767),(1164,37783211917454912755327005),(1166,3579082729848245289008),(1167,3383607),(1170,2810167),(1171,1292563883072208918),(1172,16980418780),(1173,3449175),(1175,3247018808625449877526),(1176,3383639),(1177,3088727),(1179,1292563332980850710),(1181,1040432131183337622),(1182,136351656386614),(1183,2892119),(1184,1589819052812451862),(1185,3416445),(1186,16912842876),(1187,14315123807345938333762),(1188,1292583126337929242),(1189,16980418748),(1193,1139547611231617208),(1199,106115490054319),(1200,11879456854),(1202,1425511),(1203,1094504467595583658),(1204,3416411),(1205,2842967),(1206,2398346975798534291481),(1209,12765664863547799822362),(1210,1139547611231748312),(1211,136904834859094),(1212,1040432130981970062),(1213,1035891143059628115),(1217,15503745190),(1218,571996609764109550677930729494),(1221,85768349671451),(1223,102816149790859),(1228,9335174018565091754189),(1229,15704899680),(1230,16912711773),(1231,129206173802669),(1232,1441187618644942865),(1234,1026923531391590571),(1236,129207784300574),(1238,1425515),(1240,139104931725359),(1244,13872496542762679066649),(1245,1135043453391888414),(1248,9150639008432972570679),(1249,4464580488031405129753),(1250,8633913992245169733770),(1254,6863008486290155315225),(1255,125358554357954),(1258,103916399468574),(1259,129207784136843),(1261,139103993348266),(1262,1058448728581857422),(1266,1116999922856960055),(1269,103915594293390),(1270,11585073225236054728730),(1272,129757875929289),(1273,138554908754137),(1274,139104597278893),(1277,1693481561116835896),(1279,1396207697464320022),(1282,1026942225639629000),(1286,13872496542762007986201),(1287,113643639274792352479641625),(1288,1094477526070509718),(1289,1094477526070542490),(1290,1135043453593067613),(1291,1020159311048953521966351392824),(1292,6715398548333900587023),(1296,1288077324264357913),(1298,1094498968359362743),(1299,3394610777814538117142),(1302,1099011915513651410),(1303,1292566082363932698),(1304,1441220604597829661),(1305,1121529913381945557),(1306,136904701509808),(1308,3579064714900986707990),(1310,113650833896797565388070937),(1311,96218677297287),(1313,1288061931101593622),(1314,3579060201952221806617),(1315,12765709902292852490266),(1316,3579082731499056414794),(1317,3579082731499056414746),(1318,57128644878783260614418486),(1321,37782510941183410327478320),(1322,4612122915974116999197),(1323,1396214294534086678),(1324,2066283061724846440470),(1328,3247018815222519611406),(1329,3247018808627060531226),(1331,4612122915974116933661),(1333,76170960756886063776391339),(1337,1058448728716075162),(1342,8707800018039761018936),(1343,1288077325875011610),(1344,2515308503280075497729613917339700),(1346,127008761045127),(1349,869297544366366874),(1352,138555110088899),(1353,1441218405574606873),(1354,15839133801),(1358,125356607897750),(1363,18943527341844850648433164718503567378),(1364,1139539913106530491),(1367,1040455770549117094),(1374,13651113095329869389874),(1375,1139544860908806301),(1376,12618009843415447429145),(1377,7158129430352400441490),(1380,13318999627365622546498),(1383,103674724075314193145274424),(1386,13651113095330674655303),(1387,15772434637),(1388,7626953570371634206016490371997718),(1389,10589367913558135283737),(1391,136903694680181),(1392,940931153109909574209830920251),(1399,4464548965583463874585),(1401,9335079443521531822237),(1403,1441220608355999797),(1404,1040432681274695830),(1410,14020966716625669070901),(1413,931043344219167655751412547668),(1418,1053968766440915078),(1425,3579082725447916797974),(1426,139103993274569),(1429,1058449279075721355),(1431,122407096840658888262115334),(1434,29319808829428677921341469),(1437,1094477526137757831),(1440,139104597278925),(1441,8929061901822569136274),(1445,9187505488733100589209),(1447,1441220604597854264),(1448,1441220604597854256),(1449,9335169527061300076717),(1450,1089974476467519658),(1451,3579060207452397232153),(1452,842273746773524627),(1454,1139539913106366621),(1455,139103993200745),(1456,864788446912536720),(1457,122105197422654854925770786),(1458,8523413684433464967302),(1459,3579082731498653745226),(1461,8966176069101918019757),(1462,75264155229776005848113211),(1463,1139547060603052205),(1465,1288059732078313497),(1466,1121530462130856089),(1467,1094478076094898330),(1469,133605831155925),(1470,139104597016749),(1472,1058449279075868826),(1473,76473561164708136510693570),(1476,1094503917571219669),(1478,129206576324753),(1479,111829918476942290041921591),(1484,93696068076206599713513494),(1485,1288077325875011598),(1488,96218878656654),(1493,9335110972568355045570),(1494,16644776141),(1496,11437499272096421175334),(1498,106115422945453),(1500,136904701657254),(1501,1825580289944514897476308764278790),(1502,136905037054153),(1504,12617969311018801094687),(1507,129207784399021),(1508,3209985700644520189966),(1512,125356138160300),(1517,7158183480145401471149),(1518,846779546095443998),(1519,1409054),(1521,1139547061408858300),(1522,12886310976),(1523,864793944537784384),(1525,824256600088977543),(1526,1135043461848514738),(1527,1135035764528513196),(1528,102816283992218),(1529,1067455927970799786),(1530,1094503917571063974),(1532,9335142475223409205418),(1533,1139539913509134509),(1534,1139539913509036205),(1535,842269349196808334),(1536,138548934877277),(1537,837755298839748666),(1538,9297978721614351261750),(1541,1139547611231781052),(1542,1058470170803527855),(1543,130304678666394),(1547,11879702558),(1550,129206173687981),(1553,129207784300717),(1555,136354877866031),(1558,136905037242544),(1562,139104597401788),(1567,10201538649),(1568,136349643120727),(1569,16712040649),(1570,16644243545),(1571,1053925882802675799),(1572,1089954680358510679),(1574,106114751782942),(1578,129208119345182),(1583,9150454358654328373400),(1587,74962108706231131907154087),(1589,1040432130981437511),(1593,16644407416),(1595,1540364119910842390),(1596,1134973634403524694),(1598,85772310077578),(1599,14027030680),(1604,1135043461781430389),(1606,1859756),(1608,869297544769167533),(1609,1089939836951568413),(1610,9150404784419448447030),(1612,103367400738063698075312153),(1613,8670843516337842946223),(1614,123615100178952994481725446),(1623,1026921882392559766),(1625,842269899086995622),(1631,842270998598623371),(1634,1040432681274720431),(1635,15237528568874922598422),(1638,127001244287006),(1640,1135044011537268920),(1641,11437499272096421175318),(1642,1121523315976356014),(1643,11543969816),(1646,15705358383),(1650,1139547611231748280),(1652,15436447791),(1655,11812593836),(1656,8486322025807343607942),(1657,100065758928919),(1659,1409120),(1662,102264782405655),(1663,15436447846),(1666,15570698385),(1668,11437373169657520111647),(1670,1441187618913443865),(1673,2398328957001978265617),(1677,16711983320),(1679,1099011913835569335),(1680,1067480117562171565),(1690,828762947891437703),(1691,837770698042949747),(1698,96768768688267),(1699,15435743279),(1701,15705358422),(1705,76171514168240217020301483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076535 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x174c01185bf0201 0x36c4658153008e 0x137a023c297084e 0x2ee28985150a1e) (w 0xc5423b836108e9 0x172430d8665062e 0x96e16f85d10b9e 0x704199832f09c5)) (q (w 0x103a1f5c7a506ab 0x137e498891f1732 0xe8e61683a31469 0x12fe1a889cf097d) (w 0xc4a287cd1b00dd 0x26c3a7431388ce 0xe4001462f8f86 0x22461b280b89117))) (q (q (w 0x143a44ac8d714e5 0x22e400d450f8dd2 0xaac69a48998a92 0xf4c04e85ac9137) (w 0x2e241b68350813b 0x227633d88ee86db 0xdc2456c3af11d9 0x49c22548b7831a)) (q (w 0x1fcc1e9856e8897 0x22e603880068adf 0x1c4461c7f90815 0x28fc04988d1842a) (w 0x234e038876d031a 0x234e46988b90169 0x59236ac0930da9 0x2356038824917d6)))) (q (q (q (w 0x20d43ab8a210e19 0x237e49480f691b7 0x157a470c41f0819 0x21b44348c8908a6) (w 0x134a420c841109e 0x121c15e87930cd6 0x19fc1428a1101ee 0x6340c984d28cd7)) (q (w 0x7ac2e3466b8cd6 0x31f417e82d10392 0x3427d8bf1016a 0x19ac01b803d02e6) (w 0x2cea01ec67f0012 0x1c415e8487056a 0x2d466e81738006 0x78c43641c9807a))) (q (q (w 0x352c2d7864d08a6 0xb1c0e284190912 0x2cec360823900ce 0x19e06a8c45001e) (w 0x12246a58cc70c35 0x9ec18c83e10832 0x2c06a8067050e 0x19e62285f10432)) (q (w 0x1c403382b50de9 0x63410a800f0012 0x1ddc4a5884080cf 0x284454e82c7050e) (w 0x19c0788beb1192 0x121a033c1b3031a 0x28fc03382bd11aa 0xf40e48093031a))))) (q (q (q (q (w 0xf6004800b11a6 0x19e24980f70509 0x7163ac88af10a9 0x1b5400180710569) (w 0x3dc36041c9807a 0x14f424981bb0392 0x142427041c9807a 0x1b3438741e38756)) (q (w 0x204c324887d0eb2 0x2124366870284f7 0x44c13d874d1056 0x7b436082d50472) (w 0x145411b8b53056a 0x9ee0018c4500e2 0x215441687530e9d 0xa0a142c6dd107a))) (q (q (w 0x9ea163c071056a 0x7240f183b909ae 0xa1416380d5006e 0x2400588d3188a) (w 0x14f436a8003016a 0xf40c9835917ea 0x14f425c82bd08f6 0x72624287a2806f)) (q (w 0x2dac5f882fd0265 0x19fc0e48249001a 0xad40e4c00b0012 0xdc59d80710006) (w 0x1c2a0f1c03d0daa 0x20cc43887550116 0x311428286e31086 0xc01b81c903c6)))) (q (q (q (w 0xde01e86d5016a 0x284c46681430265 0x2c00483b909b6 0x17c41e5803f011a) (w 0xdc005824907c2 0xfe1e58036807b 0x21243888c990eb5 0x342045c83910fa)) (q (w 0xc32068c3d30f66 0x351c2bc80d11262 0x234c0d48c450216 0xfc61380090016) (w 0xf6001803d016a 0xfc0b98b8d0019 0xdc01e853d0926 0xf601b808d116e))) (q (q (w 0x4440ab80bf0ae1 0x10dc21a88b4807f 0x1bd401b804b007e 0x3c4140800f0012) (w 0xee201fc03d0556 0xd2c1c38077006a 0xf2c1788bc70446 0x3c0388249090a)) (q (w 0xdc01f808d0012 0x2fca01ac03d001a 0xd411987c703d6 0x14f201ac037001a) (w 0xf401a803f8972 0x5fc15e8ce8806b 0x22dc05a80350922 0x59201ac037011a)))))) (q (q (q (q (q (w 0x24c0c6807106e2 0xc01bc18d1136 0x141401f87e2807b 0x2d3c442888c8097) (w 0x1d740508a20811b 0x1afc66e40bf8e26 0xdc05a803f00e2 0x3462cd800d007a)) (q (w 0x3c63aa809f1085 0x1fc03584210351 0xb342d588748217 0x12c2828cdd0dc6) (w 0x19bc31283cb0786 0xd24085807f08f2 0xf401b80b5001e 0xd4004800b11a6))) (q (q (w 0xde06883bb007e 0xaa201ec0090b29 0x92451283e1018e 0x24048823a807f) (w 0x72c0048cf08097 0x257c115803903ce 0x1fe53f87148013 0x2e6a063c3770961)) (q (w 0x189450b40d1825a 0x2d3a085c6531262 0x32345dc41119202 0x36c446412d81b2) (w 0x1d603a885082af 0xe20b2c22b13b9 0xd320b9c1b30876 0x2e840b982b302b2)))) (q (q (q (w 0x2fbc0d98c9105ee 0xd345d0417380e2 0x33bc0ac81b305ee 0x257c03882b30393) (w 0x10c402641cb85f2 0x7240e5815e809b 0xe40d98bd08393 0x95403881c90972)) (q (w 0xe20e4c57502e6 0x33bc0d982b30972 0x5cc0e4815d00e2 0xd6c4af41738aea) (w 0x5ea0b9c25502e6 0xc6c4af417b83e2 0x1aea0e4c25517a2 0x1f743e18705024e))) (q (q (w 0x10bc21641cb8e9e 0x17c06481cb0726 0xab40b982870306 0x14541dd85f10ad2) (w 0x1c425c803903d6 0x7260e4825517a2 0x14540e483b11389 0x2f4401c81b503d6)) (q (w 0x5cc12a80710972 0x8440c788728393 0x24434541cb8a02 0x232c1cf815e83c7) (w 0xc387422381f6 0x1c43e686a70446 0x1d6437380810472 0x1a6c42342238f62))))) (q (q (q (q (w 0x36c13986030b46 0x8d404288708467 0xa5c43e87b10a0a 0x56c39a8233050e) (w 0x1f34111815d0e1e 0x2163ac823900e2 0x21f414b804d10a9 0x21c427584b910fe)) (q (w 0x12d4281850510ee 0x1f3431c82350f8e 0x576423870f00e2 0x88e3d8800302be) (w 0x1a04119cc49106d 0x2a2c0a28aa910fe 0x140c2e788770cca 0x1d6442a808111ca))) (q (q (w 0x1c3c03887cd0446 0xc0ae86e7108e 0x1a5a042c7b1010a 0xc41b8c49021a) (w 0x1d6442a80710f9a 0x11c32c4145908e 0x31245228615021a 0x1f34001870f106e)) (q (w 0x204282812700e2 0x211c42a81450dce 0x1ec43ac80850fce 0x40c05580cc808f) (w 0x6941b5853f0202 0x1342b185b71462 0x21f4582821d0542 0x86c02e8a3510fe)))) (q (q (q (w 0x1ec4431878d0432 0x170c3128499108e 0x225c33389430cde 0x11c3ff84750cd2) (w 0x14d42bd887e810b 0x1aa40e388ef09ca 0xa1c150887d0972 0x18944a180850632)) (q (w 0x1ffc23a866f0cce 0x47c43f4085808e 0x211c432808508a6 0xf2c2bc87b10d92) (w 0x21638782330f62 0x71c04188ef13e5 0xa1c150887d0972 0x140c43b80470ffe))) (q (q (w 0x47e3d8850510e2 0x51651a86b7046d 0x15941f98ac908fd 0x11d40a2887d0ac6) (w 0x187c311889711fe 0xefc119811f1342 0x218c40f83bb077a 0x1b9c02387ff0e1e)) (q (w 0x1ec42828871010a 0xa8421886bc823f 0x11dc229884682bb 0x100404141a590fe) (w 0x18944d08287038e 0xf0c16681a50cde 0x57443e8145139e 0x141443b8871023e))))))) (q (q (q (q (q (q (w 0x1ec441088650a06 0x1b9c02387ff0e1e 0x295425b411f810a 0x18c42dd869f019a) (w 0xfd405585630c66 0x11d4080810310fa 0xef41df8233028a 0x5dc431881f0776)) (q (w 0x187c2df8897008a 0x21c44d0862311fe 0x47c14e86e70a0a 0x1ffc3d8870f010a) (w 0xda40d24045808e 0x57423c887d082a 0x268431188ff008a 0x214373811f053a))) (q (q (w 0x1c3c02387ff0f62 0x5ca022c00310aa 0xa5c13a40478456 0x1314489846c810b) (w 0x168c3218a428157 0x63c16187cd0c26 0x1141098215035a 0x20da081c11905ce)) (q (w 0x6dc052411f94fe 0x40c02282130832 0x1f9c43f87350eb2 0x8ac11681628207) (w 0x8ac3ff4145808a 0x40e0a2810282bb 0x11410c831702b9 0x13a42f78686828b)))) (q (q (q (w 0x16403984c902d2 0x324c09e858103aa 0x17240fb808f0dce 0x174430682c31286) (w 0x11423682e70232 0x1d6443f873500f6 0x25202cc7e70206 0x5443ac4073884e)) (q (w 0x47c3ac409580f6 0x30b433985cc8207 0xa1c38782b301b6 0x1d6405284a702b2) (w 0x1c43e68045056e 0x15d415b80590d4e 0xe40db841880b3 0x1a9c0528071008a))) (q (q (w 0x1b1c43e405980b2 0x7ac20c8c2d031e 0xba208fc045036e 0x16041c481dd098e) (w 0x291c2298b0508ee 0x1ad442383150342 0x182c32e88ff0c36 0x23a417082c30c26)) (q (w 0x1e3442a80590ffe 0x84c08f80a480b3 0x11418a8095042a 0x1f342d18102823f) (w 0x107c41b415d80e2 0x47c0ae87fe82c7 0x182c30d81450b46 0x1f3208fc2c30c26))))) (q (q (q (q (w 0x1064081c18f0206 0x516022805d0b52 0x10541b4816310f9 0x58e2ea867a82bb) (w 0x8520aec15d08f1 0x58c20c80950206 0x2560228865028a 0x40e1dd815d10a9)) (q (w 0x40c28a84f90149 0xb6404a85cf0cca 0x11411480a4812b 0xadc08f80950207) (w 0x1f3202cc05910fe 0xa1c0228629198a 0xdcc2658514812b 0x5161558280823f))) (q (q (w 0x49c39a80570fcd 0x15e02288650236 0xb543f38127108d 0x57608981e503da) (w 0x1f9a05dc4ef0175 0x211c093805717b6 0x294022882102ba 0x11461180a480af)) (q (w 0x84a052c4850832 0x1643f3415d917e 0x15c02281ad0382 0x5741d8879a80b3) (w 0x11402c82130422 0xd7c18f4059814a 0x22bc340844f08a2 0x12d420f8445125e)))) (q (q (q (w 0x207c51a851710fa 0x312434487fe82d3 0x2c8c0e2809508aa 0x8e40b483bb0786) (w 0x225c482866504ee 0x29fc2e685d30b9e 0x60c0c787cd01d6 0x20dc02c8487155e)) (q (w 0x15c0228855108e 0x1163ac8103014a 0x2d6202bc4b91aa5 0x58c02e4059831e) (w 0x1a40c780f8812b 0x12b2034c45b0022 0x29651a84b9075e 0x19a07cc1ed1919))) (q (q (w 0x19e0c788f11966 0x40e1a284f708f9 0x63c10880f905a1 0x1fbc12386e081f3) (w 0x58e03881c1031e 0x30432389d70ed9 0x58c49d8a7301f2 0x1120b1c0710382)) (q (w 0x7bc1bc89670ade 0x2f943a2807b118e 0x63c4bc82110fe2 0x1e9c03881630fa6) (w 0x1c43ce80710ff2 0x121c0c78aae82c7 0x82c038879d02c6 0x23ca0b4c0710f3a)))))) (q (q (q (q (q (w 0x58c243849904d6 0x107c497417380e2 0x1fcc3a287f5024e 0x5cc0bbc8010fe2) (w 0x27140088b4301aa 0xd4c0c787d302d2 0x1e740b184870e32 0x1e743fc89a500e2)) (q (w 0x1c45f3401180e2 0x1f4c06a817682d3 0xd4c008893b02d2 0x1e740b184870e32) (w 0x2f92008c17300e2 0x440c782110452 0x1ada008c0710f3a 0x58e25c812d115a))) (q (q (w 0x109c2b28c6b0821 0x225c49581631002 0xa1c37d81530ba6 0x33143f880d501de) (w 0x1d143b6824b1276 0x1e743fc80930122 0xf8a008c01100e2 0x8520b1ccc50b5e)) (q (w 0x63c00889791186 0x2342008c0710f3a 0x4403d8979031e 0x1c82008c0710f3a) (w 0x147c0a74169823a 0x8ac0588c5e82e7 0x63c0dc417780e2 0x10542b98c40834b)))) (q (q (q (w 0x7565fa8044838b 0x82e2278451128d 0x2f4210dc5c50089 0x87617d894b1126) (w 0x44c11c809b0e91 0xa1c0d982d305a2 0x87434780710f7a 0x252c038802b0642)) (q (w 0x876001822b05f6 0x87401888a30565 0x6a405a421d80e2 0x87610e868e8353) (w 0xf4c38184271091 0x31da111c4110826 0x3da116c70501be 0x14cc0224233892e))) (q (q (w 0x1c430b8030846b 0x17640a740319146 0x8ee28c8be2846f 0x54a12ac44d1061) (w 0x324022427b924e 0x8e41d382d08193 0x1f3c2e989050cae 0xe9c4af428580e2)) (q (w 0x11a142c285050e 0x87414288810382 0xa163ad80710056 0x8ac40085e30bd5) (w 0x8640a885cf0c36 0x54610b821100f6 0x2a740f681f118cd 0x5440cd85eb10d2))))) (q (q (q (q (w 0x32a005c00b0932 0xc541c782610342 0x4f409d8449062e 0x17244b4861b1002) (w 0x105c2e885cf050a 0x43453f8421083a 0x2c439893b0f9e 0x44c3c888671046)) (q (w 0x1d6c06280c10152 0x11542f582d91072 0x2124097873710ae 0xe9c18b88008017) (w 0x9dc11c82d105b2 0x174c2e789050c36 0x30608985588153 0x31603d81530eb5))) (q (q (w 0x1e2065c9eb18e5 0x2c47b89050432 0x314345875b0ba6 0x32c03d80910126) (w 0xe9c40082d90f9e 0x8640e5887880f3 0x1d6c00588f70a52 0x1ec04880930d16)) (q (w 0x173c0608a72818b 0xc5c280861b10f2 0x27ac10c887301ee 0x1e4062821312f2) (w 0x21a416c83a71002 0x1404397887880f3 0x25e4439882510d2 0x2c12382ce8183)))) (q (q (q (w 0x30404880930d16 0x1e416a40c580f2 0x60c054855880f3 0x86408980c50f9e) (w 0x209403c800b1586 0x28fc0f182168153 0x1e603c800b0152 0x1d6c054c83901d6)) (q (w 0x2c16b82470f9e 0x3514049817c8017 0xb5463981ed13d6 0x20e2062c00b104a) (w 0x1e406a8a9d110e 0x2c561886903da 0x3043e74079904a 0xb44370820d0152))) (q (q (w 0x2c0628ac300f2 0x28a005c75b104a 0x1e600581b310d2 0x2004054c6b70259) (w 0x434591841f0776 0xfb43dc811b01d6 0x151c28180110fe6 0x1fe439087450ffa)) (q (w 0x1c82060c7f50fe2 0xec433a40c5830a 0xc3978be5076a 0x1ee406284210df6) (w 0x1fd43f887f90fde 0x13bc1da84e0818b 0xaac146872f036e 0x107c21088010df6)))))))) (q (q (q (q (q (q (q (w 0x32e3f887f90fde 0x230447c807b0e5d 0xfb406584750cde 0x31400380b50fe6) (w 0x1fd43fc87ef0e42 0xa4a060c7450182 0xaba062c9691286 0x13f45ed88990006)) (q (w 0x15dc2fd858703de 0x228c2488333191a 0x1ecc3228a0c8197 0x92431e86530d5e) (w 0xfc015412f808a 0xb84160413b80d6 0x259c022413d824e 0x616295804482a3))) (q (q (w 0x1120cdc52f0089 0x120402241cb8a62 0x83646b804483c7 0x112123c519090d) (w 0x153402242618a92 0x9261248044850b 0x112149c54b0089 0x1464242424b8496)) (q (w 0xb1e5088044857b 0x112167ca330089 0xff402242e99142 0xbee36b804485e3) (w 0x2d0a186cb7b0089 0x14645a9431b8a32 0xd6e5f680448693 0x1121b8c5190aa1)))) (q (q (q (w 0x233402243739676 0xe1e605804486ef 0x1121c7ca910089 0x339402243939a3e) (w 0xe9e5b58044873f 0x1121aec35d0089 0x1a0c02243af92a6 0xefe1f88044877b)) (q (w 0x1121e1c51916a9 0xdbc022431d863a 0x196032804486df 0x1120ccc5190331) (w 0x146412043e1945a 0xd5e28c83568483 0x1121f8c5f90089 0x17a402243f38c02))) (q (q (w 0xae615c804487eb 0x19021fec5a10089 0x284c02244138a32 0xb601680448833) (w 0x112098c1310089 0x62c022442792ea 0x10de5bb80448317 0x3342236c46f0089)) (q (w 0x74c022446f8a32 0xa9e153804483a7 0x112165c2cb0089 0x1b402242a98552) (w 0x11f628c8bf880db 0x11223fc6e90089 0x1bc02244818c42 0x12163c1804480df))))) (q (q (q (q (w 0x112243c5cb0089 0x226402243138626 0xdb61b68044896f 0x112045c5190115) (w 0x225402244c58a1e 0xfe01f80448993 0x112116c5190459 0x4ec02240cb8196)) (q (w 0x4ee0e88316808b 0x3dc6468493095d 0x8ac12c895e83a3 0x13cc42b42599146) (w 0x2de05b8858895f 0x116417384cd0585 0x151433742c3823a 0x116648e84750432))) (q (q (w 0x1e3a0b3c1671079 0x115420f8445127e 0x133626c8a208997 0x135e25581b308f9) (w 0x273a26cc21d0fa1 0x162c10783e707fa 0x1ff226dc285092e 0x276c28188790bca)) (q (w 0x8c4114840b016a 0x125c29a811f139e 0x13a61308583050a 0x16bc0fa814705a5) (w 0xd041fe8b6508d6 0x13a407b800f065a 0x3dc26d8583050a 0x3de11a8261092e)))) (q (q (q (w 0x2df40e582ff049d 0x51e00c83310666 0x520e5c1ed0ab9 0xda20fac0190ebe) (w 0xdc2127c5130ace 0xbfc11d44978612 0x30b41148cd48477 0x7d60fa888289b7)) (q (w 0x1adc3c38c4315e5 0x5fc3c0836903ea 0x125e24b84e989f2 0x134e2748b6f09a5) (w 0xcfe19f89cf13e1 0x9ac199833101ed 0x13e418484970b0e 0x13ce11480b481ef))) (q (q (w 0x134c07b833f027d 0xc2424b831302fe 0x17943fd40f789f2 0x309c0a889cf0a0a) (w 0x8a420580b502a2 0x3dc261809503c2 0x14d418984e902fe 0x13e418484970b0e)) (q (w 0xd0423540318062 0x162c2c38405023e 0x3de182823109f2 0x1f741e8810d0e85) (w 0x9ac015871f0fb6 0xc1601880f6823f 0x351219fc2291359 0x6cc01c41b5836a)))))) (q (q (q (q (q (w 0x1b4c0f082cc87a3 0x125e27c817f0986 0xbfc66e86a30169 0x134e3f1881917f6) (w 0x8a461183d10859 0x9ac2698505016a 0x2e0c1b443d1857a 0x1acc127c24f0a2a)) (q (w 0x14140f080b50452 0x78627c817f0a02 0xa4410c824f10e5 0x182c30d86cb062e) (w 0x1fec40c82df13da 0x5fc0f083c10e62 0xf44182803109f2 0x5a60b487f283c3))) (q (q (w 0x91c44e85dd0b15 0x5fc26d84b90c4e 0x11dc3ee424f89f2 0x158429a8585089a) (w 0x187c311889711fe 0x1fa42a987d3062a 0x20f21e0c513096a 0x27b423b81d983b2)) (q (w 0x186c311860b11fe 0x11dc08e843287a3 0xc5424787f30e42 0x47442443d187a2) (w 0x5a41cb8291023b 0x11dc33785a513da 0x113413583d10bae 0x7b41f383bb0782)))) (q (q (q (w 0x93c11d837105b2 0x13e418281e10062 0x22c42b043d184d6 0x1fcc214883c8867) (w 0x27b42cf860f1092 0x27d429a802b09ea 0xeec25a83c107a2 0xb640f683e70a26)) (q (w 0x78412783710476 0xc1401884f904d6 0x93e148843283c3 0x476127811d0e6d) (w 0x11fc1fe834706d1 0x11dc14283f486e3 0x212425783c1939e 0xf021e8c3bb0e6e))) (q (q (w 0xf4412787f307da 0x12d4182803102fe 0xff428a83bb0a26 0x78427c82b704d6) (w 0x215c12787f48783 0x13e428984b50782 0xf9c1c343c1860a 0x7d41b443e789f2)) (q (w 0x5fc1e0847f07ce 0x140c46d41f583c2 0x2d400180490606 0xac1ce83050452) (w 0x101423581e1070e 0x7d40f6858b0b0e 0xc0e135803109f2 0x12d4181811d02d1))))) (q (q (q (q (w 0x7841c383050a22 0x161c202846b0742 0x7d40f6858b0062 0x2a54127411d89f2) (w 0x83c2c587e903da 0xcfc54a41f589f2 0x83e3f487e5049e 0x12d44d6824f10f1)) (q (w 0xd041d086a30a22 0xbfc2c3840508d6 0x7d401884f9041e 0xf840e5420f823a) (w 0x11ac14283fb186a 0xc40fa820f073a 0x89a0e5c11d03c2 0x161c202846b073a))) (q (q (w 0x1f4c17f858b0d46 0xc427c81cb0fde 0xdc208ec11d060a 0xe1c0e5c2ff03da) (w 0x78427c826b023a 0xc541dd8902823b 0x1f740e585530a2a 0x7b417f84f90fa6)) (q (w 0xb041c681688397 0x19a41e885a5112e 0x11340e584770cde 0x66c11c83bb060a) (w 0xac28984b507f6 0xc428a83a108d6 0x13e42c28b7d03da 0x47429a814702fe)))) (q (q (q (w 0x18ba0a3c26b03c2 0xac0a385d703b2 0x11ac1fd819b0472 0x72c0f685150742) (w 0x13e42c2844d0062 0x78408e853516fa 0x7b41b8826b060a 0x47429a8b7d05fe)) (q (w 0x270208ec1e104d6 0x8a41ce8305135a 0x101423583a10a2a 0xe1c018858b0b0e) (w 0x78427c811d05b2 0x26b42af8878828f 0x1134135802b1336 0xe8428a8229028e))) (q (q (w 0x14d4202846b073a 0xb642c58587070e 0x13e401881e1023a 0x51e27b84d4823b) (w 0xd1c32a89f501b1 0x20640a384bf0a9e 0x13e4289416990ba 0x5a60b4856b19fe)) (q (w 0x5a43e4811d19fd 0x5a64378369135a 0x26b40b4822919fd 0x14dc1ef416990de) (w 0xc5415d852282ff 0x199426786250d26 0x292c19d8a490cde 0x72e20f83d3088a))))))) (q (q (q (q (q (q (w 0xd420eccadf171d 0x78621c875f0746 0x1502003c0070021 0x4b2008c64d089a) (w 0x11d411641f58452 0x12b2107c65111fe 0x285442b4227848e 0xa161aa8c9a849f)) (q (w 0xc0e31286b515c1 0x144424883ab09b9 0x12b219fc4950926 0x2184280885d075a) (w 0x124c2888491067e 0x9f42c7433f892a 0x24cc2b243418eba 0x49c4a44347881e))) (q (q (w 0x26b43464371911a 0x1d5c0d786e4870f 0xe362158880835f 0xe763e083710f6d) (w 0xd421d1c9650ce1 0xcfc00b4351867e 0x4e19f8012802f 0x2eaa006c33f0019)) (q (w 0xcfc5a543c1867e 0xf7e19f8af287a3 0x28121f0c33f139d 0xcfc65743e7867e) (w 0xfd619f8a9c87db 0x52a0a4c33f0291 0xcfc051414b867e 0xa3619f828c8147)))) (q (q (q (w 0xdea1fdc33f08b9 0xcfc169437b867e 0x8be19f822e85a7 0x1342202c33f0e5d) (w 0xcfc0164429867e 0x10ce19f867a805b 0xb32205c33f0815 0xcfc31b42cd867e)) (q (w 0x36619f80d888bb 0x4fa037c33f00dd 0xcfc3d7413f867e 0x121619f848488d7) (w 0xdb2248c33f096d 0xcfc44e436d867e 0x4b619f812c8927 0x58a04ac33f0129))) (q (q (w 0xcfc0544163867e 0x78619f81e08153 0x2120fac33f03e9 0x60c13d408581be) (w 0x15c5d0821100f6 0xab438280db0e4a 0x1f0c429828719de 0x228c115874f00e2)) (q (w 0x2c425c872480af 0x214c451805712be 0x8f41ad40578456 0x1ec05584a90472) (w 0x2c43ee872b0422 0x129c0f389eb10b2 0x1c43e183051922 0x257c02b822b0e9e))))) (q (q (q (q (w 0x33da055ccf707ba 0x2c603887c3023a 0x9ee058804710b1 0x31401585d1119d) (w 0xb9c08c883d133a 0x1f7415981590e56 0x214c058885904f6 0x1c402b874f0f86)) (q (w 0x14d40cd40578156 0xb5c0d982a68157 0xfc2058c6570472 0xc6416c821908b6) (w 0x2c448f861b062a 0x31607585e08163 0x2df42358c8d0979 0x203c1ae83690972))) (q (q (w 0x2244080411984c2 0x33a13dc39101fe 0x33e05a89ad0a0a 0x1d0c3a4889317bd) (w 0xace4ea8bdc854f 0xb5e66a84831859 0x195a182c2d90735 0xa3c6868a210576)) (q (w 0x29fc08982d2867f 0x209c39188c10602 0x115432989ad0faa 0x1eb42cc837108a6) (w 0x2024406880501d6 0xca419383250e8e 0x23145ff80d886bb 0x2d4147809687e3)))) (q (q (q (w 0x113455487ec812f 0x1a0423a8097104e 0xfc400186fd0842 0x29fc03d87d50226) (w 0xca41928775119e 0x1894404835d1036 0x24c433286531182 0x203440280eb0b32)) (q (w 0x8ac3628cee812f 0x86416c809486bb 0x25614883190736 0xdb60f18ad706d9) (w 0x112a241c7bf0509 0x1d1a225c329064e 0xc9c3674097812e 0x140440d44958652))) (q (q (w 0x8ac18c87ec894f 0xeec25a85170432 0x199435284790aca 0x103432989310c4a) (w 0x12be1948325083e 0x1d1a25bc9311029 0x14143cf44bf8896 0xca419288e089a3)) (q (w 0x13564d6881a89a7 0x136e60e8c8d09c5 0x243a051cc1d0146 0xeec406849508a6) (w 0x12e421388270152 0xc9c5b344e99012 0x4c30c44fb8652 0x1c8c3c08017001a)))))) (q (q (q (q (q (w 0x11342298455104e 0x202440684fb001b 0x3440440138776 0x12544b584d2801b) (w 0x13f6413880d09f7 0x13540b18287095d 0x201404b87bb101a 0x172257c4e91046)) (q (w 0x1760f189db0816 0x4c40284af09fa 0x12be40484e91046 0xdb6257832306d9) (w 0x1eec038810f0569 0x1eec4d68163012e 0xdb440d84af012e 0x2434239410f8152))) (q (q (w 0xeec406849508a6 0x10544048827021e 0x1adc037410f895e 0x144427c802c80df) (w 0x12121b6c10f0026 0x2eb420083ff13ea 0x1bc1b684bb0872 0x4e257810f0026)) (q (w 0x159434e829f0311 0x19dc35284a51616 0x107c269864f1262 0xce4000832b064a) (w 0x25c3dd80710fda 0xca4193871680df 0x10845ba86fc821f 0x62604b87bb082a)))) (q (q (q (w 0x624006810f04c9 0x12d4037882304c2 0x1dbc4088337064a 0x202419a80050002) (w 0x362ba8013102e 0xf042f8830d05f5 0x205a037c42704c2 0x13ac0a4410f894e)) (q (w 0x340378b6f021e 0x7dc40280130646 0x6241ca400d901a 0x15dc08187230faa) (w 0xbec2c383a107be 0x202419483231682 0xd1440688050026 0x1be00684f70696))) (q (q (w 0xd14037826106f5 0xd42006c013001a 0xf842728381177a 0x1ad4149857b0146) (w 0x114c27d890d1046 0x2024191880d092a 0x624132406f8a6a 0x13ec32d88231256)) (q (w 0x206c037880d092a 0xc9400688270a02 0x43b78811066e 0x20144048335000a) (w 0x205c2688013102e 0xaac04140018026 0x105421088230dfa 0xc94402840d09a6))))) (q (q (q (q (w 0x1604b87bb0652 0x512006c2df0981 0x208c37e81890466 0xea41ab84d301ba) (w 0x20346118809100a 0x206c00082bd0e8e 0x205c282879f0a02 0x1f52009c0970f76)) (q (w 0x202414384bf0f4a 0x1c43f683230502 0x148c11c80970f76 0x192c31289690d2a) (w 0xca419580130ca6 0x1e7c280881b0002 0x209a009c8170a0a 0x1a1422987d511b2))) (q (q (w 0x354404880506e2 0x141440d879f0026 0xca419383250a02 0xaf440b880d0e8e) (w 0x24ac00240138002 0x1d1c225806f8cb6 0x1f544048013101a 0x2d5c1dd83a48147)) (q (w 0x203419280030dfa 0x40e0fb80130e8e 0x44c087cb2b0a4d 0x107c39184690602) (w 0xc9408188230996 0x20341948323064e 0x25c3dd80351012 0x28e00080a3100a)))) (q (q (q (w 0x28c413806f0929 0x1354009880d1012 0x1944002406f83ee 0xcac11c85230d32) (w 0x4c40680010652 0xc640ce81528003 0x12051c6251182 0x35414380a30ca6)) (q (w 0x1d1c000893b198a 0x63c40680710fda 0x1bc3cf80970f76 0x8743fa40018026) (w 0x92c0b7400590b2 0x2002009c34305e2 0x1e84401831f04c2 0xd7c24e83cf08a2))) (q (q (w 0x22bc20784750d02 0x1fc4210892f0dbe 0x173c44b892b0cca 0x49c44685470ba6) (w 0x1be00087fb0fe6 0x52204bc14306ed 0x40e2758c2d0476 0x33ba0a1cbff0851)) (q (w 0x5160f1815d036e 0xadc27a8a2f0379 0x576517814e8293 0x95a0b7c1ed0441) (w 0x2e6c13b8d0900b6 0x4460860514fe 0x354141805e8313 0x576093815c833b))))))))) (q (q (q (q (q (q (q (q (w 0x294c18c89cd0df1 0x6f6340866f0c4a 0x4228844f1501 0x8ee0f1835a8443) (w 0x88212bcbc70059 0x159407f836304d2 0x2dc2ef847508f2 0x156c07d886b10b2)) (q (w 0x1560fb8054816f 0x17c41ba83e705e9 0xe7c1d788e70922 0x996130847f08da) (w 0x1224141c2290c75 0x6dc0f7815085e3 0xbf40164145828a 0x131c46d415187e6))) (q (q (w 0x19bc4608113148e 0x28a17ac665121a 0x1d0c0c78163050e 0xbee3f289ad19fa) (w 0xbec21b87970725 0x15ec16c82e10a6a 0x1994486866f0b02 0xaa2186c6671286)) (q (w 0x1c4003830d05ea 0x7e405a42f588a6 0x6840ee83e3057e 0x2d3c5a882870432) (w 0x123417a82fb05c2 0x1c229826b061a 0x19bc2d2862500e2 0x2a61dd80a88343)))) (q (q (q (w 0x68423a8477188a 0x140403a41a188a6 0x1162f88201008a 0x13bc0eec2290a29) (w 0x20ca0fcc505016a 0xeac60e407580ea 0x1d428281f9016a 0x1012022c02d008a)) (q (w 0xafe60e81f9876a 0x6dc60e83b51741 0xbee210847885eb 0x29fc03d811307e1) (w 0x2d8c05a430d9736 0xf0a191c3190f4a 0x1112192c2fd0376 0x22ac2b143279152))) (q (q (w 0x290c489800c8653 0xe6c4428b9a801b 0x1a0412e82208657 0x225c332856308ea) (w 0x26c2e985cf06be 0x3ac53f8a63115e 0x9741b18220866b 0x158c2b284750d02)) (q (w 0x174c2e788970cca 0xcde0a788af14b2 0xcf219cc0010c59 0x4318433d8002) (w 0xd1600089468687 0x16421a5c0010c65 0x413343578002 0xdb60008b2e84cf))))) (q (q (q (q (w 0xc7a19dc0010675 0x464e431f8002 0xb8e00082e286eb 0x2eea1a7c001069d) (w 0x4044437b8002 0x7ee00081fa8113 0x2e2095c0010255 0x407040b98002)) (q (w 0x68e00081a281c3 0x96a1b0c00106c1 0x40b9425b8002 0x82e000820a82e7) (w 0x9ea0e5c0010395 0x25c20c40018002 0x65e0cb8042812f 0x19bc0cd860514ad))) (q (q (w 0xadc035427b8a6a 0x5e60bc806a8737 0x742003c071000d 0x62c03541d181b2) (w 0x8b6116882c8317 0x29fa004c0710011 0x1d6a1cfc0eb0cf2 0x21d0c5b30b72)) (q (w 0xd5c1a243a5852e 0x8fe1398539047e 0x9241b9806d0501 0x46c1e987d8868b) (w 0xdce39c884b133a 0x16021d4c29115b1 0x5ca0ebc2e503ae 0x40405684110046)))) (q (q (q (w 0x180c2e085a30ca2 0xdea011c0db0cae 0x16c08080ad003e 0x7c22880b8815b) (w 0x3fc23a847906ca 0x180c2e088ff0202 0x232c1398a5900b6 0x49400040b981b6)) (q (w 0x239423a8479003e 0x168c47f8101029e 0x292a00fc0db0b82 0x91409284510a36) (w 0x16dc2fa8357067a 0x2bc1fb80cd0b6a 0x40407f836b0042 0x8fc0fd40af84ba))) (q (q (w 0x494013845106c6 0x53c472847508f2 0x16f42e185cf0cde 0x159413a825d015e) (w 0x7c35686031372 0x9e21880db0172 0x5c2057cc8d09b9 0xcb425940db87fa)) (q (w 0xb14093880a82e7 0x3ac13b85ff0c1a 0x6b40b981830cda 0x36c11e817102ea) (w 0x36e13587690eca 0x1aa069c0d30399 0x1c6406940db81b6 0xcb40ba80db0f7a)))))) (q (q (q (q (q (w 0xe1a069c171065e 0xcb438c80d30376 0x5c40c0817502e2 0x12cc0d980d881b7) (w 0x34c0ba832d16ca 0xe8c069c0db02e2 0x8d4119818481b7 0xcc40ba8b15036e)) (q (w 0x5ce0b880db01a6 0x49c229890f12e5 0xee41dd877b11fa 0xf4c39e41758efe) (w 0x23f4093818188a6 0x1dfc0ba807b0ef6 0x2c5441481c10ed2 0x34c197832d002a))) (q (q (w 0x5cc06d81710cda 0x11342c5827c802b 0xb52069c1ed03de 0x2b6a06dc1e503da) (w 0x60c13841718776 0x6b41908211050e 0x184c4f682c505b2 0xc2a0b9c23d0c06)) (q (w 0x114c31a41758452 0x1be43898127047a 0x61616c82f9060e 0x2d20e6c2f90509) (w 0x102c10b41ef840a 0xd401e41fb842a 0x211408a84568423 0x1c43e5883501d6)))) (q (q (q (w 0xab404142178eae 0x85c20a841f10f2 0x250c0444233906a 0x1e2c08d85d11646) (w 0x15c40ac85350e66 0x107c20e8879055a 0x21ec0948415082e 0x3ac42f821d042e)) (q (w 0x1d5c03887cb106a 0xab40044089908a 0x1ccc086841f10f2 0x22466e80b502b2) (w 0x1c43e588350466 0xcf2004c8450eae 0xf6430482e509ce 0x97c1314089854a))) (q (q (w 0x67c20b841d0112 0x334c13b844508ea 0x173c4a189050cca 0x22611e85d10ba6) (w 0x11e41af8029014d 0x16c07585f71782 0x23fc328809b1792 0x16e11e86570c06)) (q (w 0x26e23a827b0abd 0x1f9446081570ead 0x11c434080470cde 0x1f2c004870d108a) (w 0x127c2f3415780e2 0xd9401081ab0416 0x40404284450aca 0x170c30286650d4a))))) (q (q (q (q (w 0x1cc51c86531262 0xcd2039c29701be 0x9c3018cd3024e 0xa5c3ab810d003e) (w 0x211442f878902ae 0x24386883501be 0x2410080710f96 0x19bc46081ae810b)) (q (w 0x11c425c86810c72 0x80406f884519ba 0x1c3403887cb106a 0x156c04280b50012) (w 0x55e3028272810b 0x14d431283050b11 0x67e23c88a70cde 0x1c4c41d80dd06e5))) (q (q (w 0x108466b41ab8eba 0x6be14a8d0512c2 0x133c23d84dd0401 0xf4c221851d06f2) (w 0x1a4c48687010e06 0x85e38284770cca 0x8ce20a83691889 0xdda11ac70502da)) (q (w 0x15dc2c380cb04da 0x3542bf40cb88da 0x16b417085b10cba 0x5841e4423f824e) (w 0xeec03b86c282c3 0xc6418882190132 0x197c48686250cca 0x44c39e844700f6)))) (q (q (q (w 0x13c1438cd717e2 0x1c14380856d0ae2 0x1c437d86ef0e06 0x13e37f803702c2) (w 0x335c11781ff17e1 0x13c29a89190dda 0x1bec11f820302c2 0x311420a8071006e)) (q (w 0x1c1422985750dfe 0x1c0c38083d3046a 0x26b4623404f8dde 0x335c15783251126) (w 0x1bfc62284150ae2 0x303c28a40778e02 0x85c66b83bb01b6 0x80c08980770a6a))) (q (q (w 0x1f6408d86ed0b62 0x1c14229870107a6 0x1c0c027805f046a 0x2db437d404f8dde) (w 0x1c0c2298071008a 0x311402782350e0a 0x75c26382e280ef 0xe24306894304ce)) (q (w 0x233c513842f0ba2 0x1c1c377805f024e 0x114c380841d082e 0x1c1461f80770dee) (w 0x1de02782350e06 0xfc02281e30341 0xbac28284f2808b 0x311425c83e100ea))))))) (q (q (q (q (q (q (w 0x71415785710526 0xb438086ff0133 0x1c1403b8203008a 0x311420a8703046a) (w 0xefc03a41c5809e 0x26b4282820100eb 0xb40e28893016a 0x80c0228c450dfe)) (q (w 0x8d4381804f00ee 0x23740d240458e0a 0x13e403806b0056 0x1ac0c381790499) (w 0x5e4117854280ef 0x61e403806b0056 0x11fc065c2610195 0x53a0d2c06b0eee))) (q (q (w 0x18742e8831501fa 0x54410382ef03a6 0x1fc4403874b006e 0x1ddc5f8811300e2) (w 0x5b4035802b0492 0x10844158c45034a 0x4642f840fd808a 0x32e06584c4834b)) (q (w 0xae418481a508d9 0x352a0d2c4c504c2 0xbfc03b80b5009e 0xac01b806b1362) (w 0xaf426e8d4a809f 0x31f44f58059076a 0x6cc65f82d10266 0x1ac3bb8bf10056)))) (q (q (q (w 0x25dc0d786d880b3 0x26b4282821f106a 0x81c1778059016a 0x5845f8811302f2) (w 0xdc3a5804f02da 0x201c03887770fe2 0x3114210802b00d6 0x1b2c2324059808a)) (q (w 0x1674330829d169e 0x186c1a583390532 0x22342d885cf0716 0x57203bc0dd06e2) (w 0x173c16e861b0276 0x1df43fa888d00ee 0x1de3a780dd109a 0x1744143869503b1))) (q (q (w 0x49c416888d0c5e 0x1c43e1823d0e9e 0x1094622841500ee 0x37441e83d30836) (w 0x16441680450e9e 0xb6c4ce87d88277 0x8cc0b08bf10226 0x203c622803719ee)) (q (w 0x1d3c06e883d07a6 0x4ec3ee882d008a 0xbdc128415d80b2 0x4141e182d905fa) (w 0x1f7467b816d8e9e 0x1660ae80590276 0xebc0d28287091d 0x2d3c553813c8277))))) (q (q (q (q (w 0xa641ea813b10b2 0x9ac03887f500ee 0x183401681cf109a 0x22342e7861b0ba2) (w 0x1f7441e882d01ba 0x1cb442c40778e9e 0x173c30d81270276 0x20f441680dd111a)) (q (w 0x51431d413b8fba 0x1d209ec057044a 0x4f405a899b0a0a 0x1d3c03b87c30276) (w 0x20b4212841b005a 0x311420a804501fa 0xef42e8407580b2 0x44c4ce83831442))) (q (q (w 0x1c41248419012e 0x1de42c883d105a 0x1dc416880f0131 0x1d420a80cb020a) (w 0xb402280fd0e9e 0x1ed204cc059188a 0x2ed41688113050e 0x1f0c04c82f70ee2)) (q (w 0x114016810500ee 0x32c07e874f105a 0x1054622805900ea 0xe7c2508062808b) (w 0x1d63b9884880b3 0x1de41d8c791111 0xd408a81870e4d 0x20ac416806b0e96)))) (q (q (q (w 0x86403389ac8133 0xc646a58247106a 0x19bc29a8625186a 0x2bbc23a88a505b2) (w 0x3540c3872708aa 0x20ac03b8099006a 0x1c43f882a100d6 0x2af2033c839105a)) (q (w 0x23ec55f82390a6a 0x44c226824f0e6e 0x1a543268525111e 0x192c06e88c11442) (w 0x2124045875b0ca6 0x1de022806710ae 0x68a008c3d30021 0x26631288c10b86))) (q (q (w 0xbec457866f0246 0xd4c38c89ac8197 0x13ac2088247108a 0xeec40a8a7d1262) (w 0x20fc3a687db0196 0x1c15080110ef2 0x1be03787d281fb 0x13ac08b41058e8a)) (q (w 0x1d343ed84890196 0xa840088779107e 0x3f603880fd020a 0x1c2449883bb0f31) (w 0xa84022877307ae 0x1f6c21e884a822f 0x4ee02282a1022e 0x4ec3a2800700dd)))))) (q (q (q (q (q (w 0x1be038804501fa 0x72c226878117bd 0x1c43a2873b0932 0x1d341e983950e2a) (w 0x23d427581e881fb 0x1d1407e82bd0afa 0x10f43ae40fd80e2 0x33f43a282a101fa)) (q (w 0x1dc03780dd00e2 0x1382037c04500ce 0xeac1e5850d16c2 0x40c2758a7d0762) (w 0xd4c329822281fb 0x26b40c787190146 0x11407e8247108a 0x23644b2410380e2))) (q (q (w 0x40c15e84891086 0x11415080110e9a 0x2d415e88d88207 0x40c45c80070a8e) (w 0x1dc022806700e2 0x2b4510410380de 0x1abc46085c307b6 0x1d344258a0f14aa)) (q (w 0x11415081170ef2 0x1fcc00e8802822f 0x19c0388103022e 0x1bc15b8077008a) (w 0x26b45ac88b28207 0xd415b8757080e 0x5161d588f4827b 0x13ac07e8a7d057a)))) (q (q (q (w 0x26ec13e88a481fb 0x1d14150813d01fa 0x1c408180d501ba 0x1bc03b804500ce) (w 0x49404c865280df 0x37426682a1081e 0x20f43a787f507a6 0x1dc037877d109a)) (q (w 0x19e022806700e2 0x87411c80490171 0x223408987e911f6 0x230439b824f14fe) (w 0x37c329810d0c9a 0x1e443e7808b0eb6 0xac022884910ce 0xeec40a406f80ce))) (q (q (w 0x1de66980cb123e 0xd4c1d684b70a59 0x3f41238489130a 0x1d343e080770fb6) (w 0xac0088779107e 0xadc08b4077861e 0x11401980770276 0x1eda03bc05f0056)) (q (w 0x1934093845309b2 0x1243a087c1099a 0x22e02f802b052e 0x122c1ce8767004d) (w 0x13341a38441024e 0x2661e9864d0a4a 0x83c17d839100b5 0x1f6c669860311fe))))) (q (q (q (q (w 0x2643bc883f0f82 0x1d0c2ed877280b7 0x16e02d87410e9a 0x1ee43fb8525004d) (w 0x2663a287f30ed6 0x2e63ca886b004d 0x40e29287090fa2 0x118c53f80ad1735)) (q (w 0x1abc45288c10b86 0x1f044258a0f0a6e 0x76a056c1030ef2 0x2b43a0874d1376) (w 0x16c15b8099043a 0x11402f80770116 0x16e03780670056 0x16f446081a30009))) (q (q (w 0x137c32987dd0c36 0x8b40bf8127024a 0x13340ed805f052e 0x1d3c42b87c307a6) (w 0x16c3be884d107a 0x16033802b008a 0xfca02dc2410955 0x44434040678602)) (q (w 0xb7435080fe80df 0x90c2db82c1019a 0xe442fa833d0696 0x11d410583cf07aa) (w 0x19941af840f0532 0x18342df892b0c36 0x174c2e78a45115e 0x1fa444781270ba2)))) (q (q (q (w 0x20043c8886704d6 0x212406e811500e2 0x181c15440778eb6 0x1dc045c03f006a) (w 0x1d6c06e81150e6e 0x41203bc8491072 0x1c4003874501ba 0x51402e409980d6)) (q (w 0x5c406540ad83c6 0x33c3c4885f111a 0x58a066c2a1135a 0x332081c071056a) (w 0x26b406787e501ba 0x33603580450206 0x40c4d640ad815a 0x32c1dd805d108a))) (q (q (w 0x20fc3a687db01ba 0x11403580ad0ef2 0x1894549405d8542 0x10cc17d82d90cde) (w 0x13ac53e83bb078e 0x1c6c56d40ad8542 0x45e44681270223 0x2b42be842d01ba)) (q (w 0x2b4244413b80d6 0x114035805d0276 0x225c1d68a3c80bb 0x19bc33482e90c4a) (w 0xa840268681096a 0x28408880be8277 0x11462a80dd0276 0x12744a040a180d6)))))))) (q (q (q (q (q (q (w 0x1fac0268681017f 0x45c1a041118fc6 0x446150806b0222 0x1ac06e834119f9) (w 0x44405080cc828b 0x1dc04c805d028a 0x2050c045000a 0x48c1ed84110052)) (q (w 0x102456d89310b7e 0xeec30d861f15de 0x212c0658b4f05c2 0x1de441f874d0fb6) (w 0xa8402e81450142 0x11403b806b0132 0xf341c94001800a 0x46c4528a4b0a6a))) (q (q (w 0x114c577405d88aa 0x19c1f9883b05b2 0x1d2c150805d0e4e 0xccc03887f11056) (w 0xa84097405d807e 0x2bbc16c806c8133 0x1c540568455027a 0x1b604c803500ce)) (q (w 0x295416c83f30e29 0x1b413e875d15de 0xccc15080990e9a 0x17601a805d007e) (w 0x2d404b81c10a8d 0x17445c80c1000e 0x1403b80710002 0x27ec1744001808a)))) (q (q (q (w 0x24bc2e98353112e 0x17606e8127111a 0xa84416806d8e9e 0x20f403887f510ae) (w 0x2234290892e80ef 0x21443a780dd024e 0x40c4cd4097905a 0x1143ee809700ee)) (q (w 0x1fd442b82a1000a 0x1de000883d00e2 0x1403b80990e9d 0x43fa8857105a) (w 0x55c329400180e2 0x2660f1898480ef 0x60c25181d510e5 0x49c53185cd06a6))) (q (q (w 0x13b2050c8490eb6 0x17342f981830432 0x7c093811d0c46 0x28443c89ad0eb6) (w 0x1fa406f806f1102 0x212443387910f9e 0xcc0158005008a 0x4dc01340a18002)) (q (w 0x1f7c08f8743019b 0xb2088c7b70ece 0x1d043ae811b823a 0x284088806f022e) (w 0x17c0028033008a 0xe9457741178002 0x187c01782bb0b7e 0xcfc13a82730412))))) (q (q (q (q (w 0x29fc48f89310246 0x32c1dd8adb102a 0x20fc3a687c10fb6 0x11402f81170ef2) (w 0x28400080330056 0x19941e686aa8143 0x162a04dc4750136 0x1134127830704a6)) (q (w 0x173c39b866508ea 0x2124261888d022a 0x20043f480df0eb6 0x6c2065c02b0f9e) (w 0xd0c18f867d093a 0x11d434083cf08a2 0x24ac332835f081e 0x173c52288af112e))) (q (q (w 0x1d0444681270ba6 0xa8c3e287c10f6e 0x13fc3e44117852e 0x49c02e85d3148a) (w 0x1f043db8741111a 0x225c0a0405d822e 0x223409385d3066e 0x4be27582b0823b)) (q (w 0x4de24e84a31385 0x33c3aa81f700e6 0x44408e875118aa 0x1ce015805d022e) (w 0x9d423a80210749 0x170c30286650202 0x2d5c32989310246 0x210a010c20914c6)))) (q (q (q (w 0x841a98099026e 0x1de441f874d0fb6 0x17c08b805d00e6 0x88202ec02b008a) (w 0x504506826906ca 0x3fc08084750d02 0x24c42e186650d4a 0x37c1048a390ca6)) (q (w 0x11402e80ca80e7 0x1760508001000a 0x16a412784f901b1 0x19941dd84750a2a) (w 0x49c11585cf115e 0x21e43ad89ad111a 0x32e42488010fd2 0x22bc115889707dd))) (q (q (w 0x223409389ad0ba6 0x1edc3dc87410f96 0x1e0464640ff8f82 0x15f413e8715130a) (w 0x1cc08e845506a6 0xac08b80ff0222 0xec42d44101889a 0x46c0bb84a9042a)) (q (w 0x26b41a9822b130a 0x1f6c42284890042 0x1de441f874d0fe6 0x45c07f809b0202) (w 0x14022805f0196 0x17405080010056 0x9d40fe80b48043 0x188c30185f30f4a)))))) (q (q (q (w 0x1e443e7875b003e 0xcc412884910ce 0x1a0405f87c8803f 0x2b43e8813b009a) (w 0x2da02ec02b0f82 0x225c2df88ff0d02 0x9a050c61f0c46 0x141408a885b0f0a)) (q (w 0x282013c0b5019e 0x9c1aa87a5015a 0xac03983530132 0xf3405540b7856e) (w 0x194c3578ac11372 0x295401182390c7a 0x1de43a680ad1096 0x17c00f805d016e))) (q (q (w 0xadc0158005008a 0x7e00080330042 0x8e43c80791359 0xd6402180c7027d) (w 0x120418980930322 0x86453540438602 0x1342f9862b096a 0x1f2402187d10142)) (q (w 0x45428089ad0e3a 0x1ef43e087410f96 0x17c0028033008a 0x8400f802301ea) (w 0x4d8002 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351724011545),(1,1425561),(2,136349643333657),(3,15503646784),(4,1053948425945301089),(5,1116995523670524024),(6,2398342469450127876118),(8,42039289823015535177171099898522042390),(9,68312167945452498931728498),(10,94018043199622),(11,1409171),(13,1121530462466408600),(14,37783175050993312446734358),(15,9150643490041763471385),(16,1116994972370608153),(17,136355146850424),(18,1409114),(19,2564822554465284505576720908827948542689746966),(21,1491030),(22,1409138),(24,139099832033335),(25,1116992773347090489),(26,12550856839),(27,16711606407),(28,1035927981665935530),(29,14564114486),(30,1053944579668435079),(31,124257364795506),(32,842273747243294867),(33,626467482502664133881225199730),(34,1245273),(35,1053948428227567741),(36,1116998272919207993),(37,1035930730847658123),(38,9150269661033974382617),(39,139104932438102),(42,9298280509520709828655),(43,128655813894240),(44,1282437145754741668977888429077720855931510810),(45,1139516820811571254),(47,12215058455),(49,2332739577330310856679650824142879),(50,1058472919582482546),(51,76471716269599640775606386),(52,1040428282691117195),(53,1523798),(54,319903808818514286489788790952137375285273),(55,37782510941183410327478328),(56,1581239),(57,20106885871129542798877226544669319193),(58,103372307702606537484328982),(59,1544765462205054998),(60,136351992635512),(62,100061598179351),(63,10552240219536180346906),(65,136904701575352),(66,1121524963028582497),(67,2515266397298923009770605854867484),(68,26217079572744485360425486128742550890240347930646),(69,102816619405426),(70,37782289463144991978414102),(74,11807055747080574738487),(75,569488991619503007086928134169),(76,4766938245002585091763329097457686),(77,20106885871129845030332122505314246678),(78,299616249518986732075724759071),(79,4612095881731566329887),(81,130872677081342682534764566),(82,1121523315976306831),(83,2028471242300489109506482273075206),(84,16711999569),(87,15772237996),(88,2576000160621271833007790796551000861897580575),(89,623996740063539188497021026335),(90,1425454),(92,343025231344652387281787569148786353864729),(93,8671010142926180556970),(94,1058470170803527819),(96,12886179904),(98,26296534919090934823247901),(100,1099002566376079474),(102,213717433028266750145567800494174752727065),(103,11677876254),(104,93702302949587880501452831),(105,97318389653534),(107,127248039242166956353658935),(108,1409191),(109,102816216883354),(112,123623216840922668260892686),(115,7708093146764150929878369727389722),(120,8486065279939270631471),(122,12215058583),(123,139101174341788),(124,69823841746828046554751146),(126,5132031519577675714772407658487864),(129,1117019713463247000),(130,69520319015288343313457174),(131,102265050619931),(132,139104932790464),(133,103670001262959567227592760),(134,29319808829440772280672285),(135,581890458303198084178522620038),(138,3579078226246335963158),(140,9335174024610458779744),(142,20106885871129542798751118058454245398),(143,837755300718526519),(148,1135035756072149085),(149,143611321533501596293037899782),(150,16711999660),(151,1139547060939047088),(152,71031550085839608140054642),(154,12483518599),(156,36573585126071831024336951),(158,1053945129424044062),(161,102816082509966),(163,16980222128),(164,5755654399413434179606),(165,12550766748),(168,7158178974345475440754),(170,29319808829440770670043161),(176,9187352349851686166662),(178,1058452027854938254),(179,136345482371159),(180,1139547610627752038),(182,6899902033817511026784),(183,15772131501),(184,10588976082248142430233),(185,1059735010793124028277760385050),(186,1139517370098098333),(188,86322065752150),(189,103915661402255),(190,873793445264703622),(192,309519770017737215010133983246),(194,262729393459079590550726792921093025030168),(196,8782565635006407006921443971874822),(197,95115406917679),(202,100067236438150),(203,569512266614744402236087009415),(204,8486340044604436758643),(205,134154512908402),(206,101166211072023),(207,5131994359914743292633194414145591),(208,579425760603833660335813566555),(209,3568508561317665567577431767834423411974782986),(211,15704883306),(212,126455515381784),(213,1134992878205894771),(218,96768768712843),(220,1121499123901980838),(222,3772978842397303845547785587269680),(225,129207784300683),(227,136905574113464),(228,616564870321618862551986053211),(230,8670839012187721556125),(232,15503614124),(233,1032495794575179479080858001434),(234,1058472919313989746),(238,129756332155053),(239,846779546028318867),(240,1040450825162916016),(241,129208120270962),(247,11677261839),(250,136904701255855),(252,129206240952495),(253,11745411214),(260,12618009843414642122777),(261,14315123814493904920648),(262,7158178972145177116786),(264,128655142805639),(269,1032479775902164654429017956383),(270,16980123835),(275,1053969871657287795),(279,12550643851),(283,477898052143236709364611104790),(285,9298276035065321767026),(287,453123836704922919987776544799),(288,139101174341747),(291,15705333875),(292,102816619585650),(293,100617327632498),(295,138555109081181),(298,8458391237142673787398800298926106),(299,129207784398962),(300,1121523313761779887),(301,5821299173575732107058574642094106),(304,139104933027954),(306,76473745605108581929427058),(310,1941675),(311,139103993299061),(318,16912195614),(319,824242854582894622),(321,1058472368484507821),(324,1042415336882693115867868577814),(325,1058448728380383377),(326,12349530284),(329,136905641074802),(330,129208186937489),(339,106114616606750),(344,136355281420464),(345,842269899086864414),(350,15436898419),(351,129205636817069),(353,940939013525403961419945697309),(355,842273746773524594),(356,139104126099486),(357,56524034345510701504708722),(358,1139547610694648002),(359,1121523315305521266),(361,103366643802266),(363,9187541525225962651822),(365,842259452384034912),(374,136355147202680),(376,1035927981598810202),(377,138544975421470),(378,15772016813),(385,1072180602568011019820156330043),(389,1139517370165207197),(390,86446866914429972905386015),(393,1139527816330846322),(397,6863013045421294633075),(398,8338757084265414074482),(399,7626493056676983223126425174900808),(401,67132504740101878382090637650126340130),(403,1292599620019126359),(404,1400686012351053880),(405,36573216069578322816000014),(410,164715609117155299606560010449384571658266),(411,164715609117155299606559870837244756705302),(413,2332739578539458082276755523690530),(418,846779546632380530),(420,9335169523209788039283),(422,846779545692635279),(423,15052993577442286829597),(424,116561924391106),(426,129205704024239),(427,1751918947952836614),(429,1135043460707270770),(430,1121525515335245999),(432,386577386038335467288713041540026365878298),(435,4612208489316584456252),(436,16980582616),(438,14942272545964605792262),(439,9335151508811345649778),(442,15089589791726120427526),(443,846779546565165170),(446,9298194897145512566875),(447,309519770017737215012013072406),(454,138555109113945),(455,138555109695602),(458,3579078226249758760989),(459,9150404801458388541468),(460,1032479775976032704315389599826),(461,704571),(464,74960485185537028854874142),(467,8670816494190054449266),(468,7626953570371634206016490975977494),(479,9187537021625597018226),(481,846779546498056307),(482,128655075106870),(488,1121515617918664857),(491,34760196392146288641253398),(494,15705358432),(496,14228791490),(497,1040432681274704047),(498,138554170458236),(500,12987070844371909402653),(501,11806974655902626881592),(502,101167352086678),(504,1058448728514576526),(506,12282331286),(509,106115422896282),(510,107214867447922),(514,129205636817038),(515,128655142739998),(516,2398346976348290105366),(517,1450155),(521,9187518981388161622131),(529,86749614864629408065093692),(532,11745460366),(533,138546787590233),(534,128658297012282),(537,1139539912368390332),(541,1121523313359052973),(546,1585333595798208599),(556,3549773284930045095105665733976090),(557,127005405601927),(558,102815746990219),(560,128658296766492),(565,1044956624149086402),(567,1135044010865786995),(574,9334894774494520754291),(575,1139547609687761010),(577,1058452027854946479),(579,309519467786282299260091490318),(580,15705358426),(585,1139539913911894204),(587,1139547610694828205),(589,869298094524981421),(597,12215222326),(606,136904701657289),(612,581890458266250536891381235826),(613,36574249231378683204780061),(619,9334894774494654521398),(620,869297544634531894),(621,129206173687978),(632,136351924822074),(634,10469466139),(643,213862125977646),(645,34760011924706101771714630),(658,34760196392146838866862102),(662,12618392664777339625542),(669,824242854582894678),(672,5131994359914411246737367526473750),(675,128658297061440),(681,9150449853955188408377),(682,8633778846318163386395),(683,136352797950119),(702,15705358366),(710,111613115228333),(713,12765583798204147130397),(715,14315123789751604543522),(721,3514655),(722,3547451),(723,138553901154351),(726,12765561280206010277919),(729,1116998272918429726),(736,3514649),(737,3547417),(740,3416349),(742,2066283055127776673814),(743,3383583),(747,1116998272918749241),(758,69823841845915484492710030),(760,15705358563),(761,11807033199947460124720),(766,58639802126322834567553158),(770,3547447),(771,1022419930287661190),(776,34760011924706101771681818),(786,3547457),(787,136904701354157),(789,96721223748140282277273656),(797,8671005642625155195053),(799,571983612963129057768741756954),(803,824254950485975175),(806,34760196396652087829258262),(814,3514715),(817,80273610948709),(832,1585335794821455960),(837,1116972981198831736),(840,194076486410296),(841,3383667),(849,873801694353678509),(856,1950108670390165526),(859,136904701509805),(860,1288131758478581774),(866,1121525515335106733),(872,136904701222993),(879,12618437700773613142038),(885,11806479223652350386231),(889,684627416971264024),(908,1040455772025577647),(918,475406757559489587491872391193),(927,127555094290574),(943,16711999683),(944,139100033490974),(946,819735405792378934),(953,12618090910408166268950),(957,80273610948698),(960,139102986281117),(965,10551947485560401289245),(967,12618090910408166268998),(978,96722736412686121257410616),(980,34759975017706601956188174),(981,1035927976699158551),(991,869298644482130095),(995,15839133841),(1003,7870515857365382719099762832277538),(1004,3394610782210705539094),(1008,12483657786),(1044,1134987379708313724),(1047,106115557187759),(1090,2629919),(1093,1035927981665894553),(1094,1288079525166702614),(1097,873804443132747949),(1099,3449209),(1103,837722313356206107),(1105,16980582593),(1107,4464634536726706651192),(1108,2892063),(1109,3088695),(1111,3579064711049407315990),(1113,6457108103609828458526),(1116,12281446447),(1117,15839617219),(1118,127005338452103),(1120,3547423),(1122,1058448728514674830),(1123,129206173704365),(1127,10551947485560669921311),(1135,139102986330284),(1137,34759975017706603835285526),(1138,1288059732078305294),(1146,139103993348298),(1149,1139513522008596634),(1151,3514721),(1154,3449143),(1158,3383643),(1167,3383607),(1170,2810167),(1173,3449175),(1175,3247018808625449877526),(1176,3383639),(1179,1292563332980850710),(1182,136351656386614),(1185,3416445),(1186,16912842876),(1199,106115490054319),(1202,1425511),(1206,2398346975798534291481),(1212,1040432130981970062),(1213,1035891143059628115),(1217,15503745190),(1218,571996609764109550677930729494),(1221,85768349671451),(1223,102816149790859),(1228,9335174018565091754189),(1229,15704899680),(1230,16912711773),(1231,129206173802669),(1236,129207784300574),(1238,1425515),(1258,103916399468574),(1266,1116999922856960055),(1269,103915594293390),(1279,1396207697464320022),(1292,6715398548333900587023),(1296,1288077324264357913),(1306,136904701509808),(1311,96218677297287),(1316,3579082731499056414794),(1317,3579082731499056414746),(1318,57128644878783260614418486),(1322,4612122915974116999197),(1324,2066283061724846440470),(1328,3247018815222519611406),(1329,3247018808627060531226),(1331,4612122915974116933661),(1342,8707800018039761018936),(1343,1288077325875011610),(1346,127008761045127),(1367,1040455770549117094),(1376,12618009843415447429145),(1383,103674724075314193145274424),(1386,13651113095330674655303),(1387,15772434637),(1389,10589367913558135283737),(1403,1441220608355999797),(1404,1040432681274695830),(1418,1053968766440915078),(1425,3579082725447916797974),(1426,139103993274569),(1434,29319808829428677921341469),(1454,1139539913106366621),(1455,139103993200745),(1462,75264155229776005848113211),(1463,1139547060603052205),(1465,1288059732078313497),(1470,139104597016749),(1472,1058449279075868826),(1485,1288077325875011598),(1488,96218878656654),(1496,11437499272096421175334),(1500,136904701657254),(1504,12617969311018801094687),(1507,129207784399021),(1518,846779546095443998),(1519,1409054),(1527,1135035764528513196),(1528,102816283992218),(1534,1139539913509036205),(1535,842269349196808334),(1536,138548934877277),(1537,837755298839748666),(1538,9297978721614351261750),(1542,1058470170803527855),(1543,130304678666394),(1547,11879702558),(1553,129207784300717),(1569,16712040649),(1574,106114751782942),(1578,129208119345182),(1593,16644407416),(1599,14027030680),(1608,869297544769167533),(1610,9150404784419448447030),(1634,1040432681274720431),(1638,127001244287006),(1641,11437499272096421175318),(1643,11543969816),(1646,15705358383),(1655,11812593836),(1657,100065758928919),(1659,1409120),(1663,15436447846),(1673,2398328957001978265617),(1680,1067480117562171565),(1691,837770698042949747),(1701,15705358422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076535 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x17656d804300fd 0x17453f82c90169 0xeec21f8adb14fa 0x1154226819f0a82) (w 0x1cc1a989850666 0x2e43ae405d8056 0x15f456d8a7e80ff 0x150402e83bb087e)) (q (w 0x114c22a807f033e 0xac04d844d056e 0x384014837480bb 0x2b6c1af8b73069e) (w 0x10c1dd82090e52 0x1de4226819f159e 0x29fa050c80b107e 0x2c408988af02e2))) (q (q (w 0x12244d680a1133a 0x174405874d108a 0x3d4011804d0136 0xac002804500be) (w 0x7c00080330042 0x8ec05e820c803f 0x78c04c83590766 0x13626c87b88047)) (q (w 0xd4c11c80770411 0x37c0f1809906b6 0x8140c4405d852e 0x2e6c10480b50052) (w 0x19944608931061a 0x22043ad86810cde 0x1f3c40080df043a 0x286203bc2b70056)))) (q (q (q (w 0xbe40ad81131702 0x230438e8a2102a6 0x17c3a0866f022a 0x1143dc804d0d02) (w 0x7c01080010056 0x30406687448143 0x2ae14b876b0fee 0x23c264860702bd)) (q (w 0x95c05581650126 0x11401383550096 0xa5c01580df056e 0xa5c03983530132) (w 0x11403b80a101be 0x84000802b000a 0x11c4d64027803e 0x1363dc87cb009a))) (q (q (w 0x8744d680471101 0x1fa039c80110f2 0x114c22a80ab043a 0x37c03982970136) (w 0x140228027009a 0x8415b80010056 0x7340af4027803e 0x2d40b2822b011e)) (q (w 0x174421804d8a0a 0x21240158005008a 0x17610e80010f82 0x20bc169845b0bf9) (w 0x26c4d6899d0456 0x87402e88450912 0x1f043f9829701be 0x7c013880b1092))))) (q (q (q (q (w 0xac00280450042 0x1b404b401f8002 0xa5c015883d0fba 0xc4c42c40218f86) (w 0x1cb439582d907c2 0x49c062896d15b6 0x15c3fa874f111a 0x203c3ee80211336)) (q (w 0x1f0c14b80df107a 0x78c12b40218056 0x1e94442830c804f 0x9c4288505016a) (w 0x1f0c407802b0e9e 0x8c0268850804f 0x203c01387f5043a 0x8e02288570f86))) (q (q (w 0x60c1d885ed1309 0x298c2e68adb06a6 0x20f4395898b0f16 0x9e3a780df052e) (w 0xd640c885ed15b5 0xb6c53f8a850126 0x1d3c01380b10226 0x266c1ee80570fea)) (q (w 0xa5c06f80210046 0x7c40788570f86 0x40158005008a 0x1617e82d28003) (w 0x1be41808035021d 0x23040a7888d0226 0x443b980330ca6 0x1bb438087110dfe)))) (q (q (q (w 0x7e0008045022a 0xf3c2288b5f063d 0xd7c1dd840f08ea 0x22bc44b892b0cca) (w 0x49c2e985cf125e 0x19a010c575111a 0x14d41944023806a 0xb5411c836f04e6)) (q (w 0x12419b811311f6 0x1be418080230dee 0x1bfc383801f0042 0x1bb437d87010e22) (w 0x40228703022a 0xa1c1a28032803f 0xdb43eb832305b2 0x48401486f906ae))) (q (q (w 0x54c4468411024a 0x24c44a18af7029e 0x199433386251182 0x114c340864d0cde) (w 0x1c1c022801f0e26 0x1c0438886ff0de2 0x7e00087030df6 0x1bb42268b5d11bd)) (q (w 0x1be409383951496 0x438083d3008a 0x8c1a483ec8047 0x1bbc06a82870502) (w 0x9ba011c05f0002 0xf8437688a708ce 0x1be453e83950776 0xf4c01180fd09d6)))))) (q (q (q (q (q (w 0x1c0438886ff008a 0x335a011c0010df6 0x1bc43838597039e 0x64c0c681a8804f) (w 0x9c1ab80530de6 0xa6c0ce82810496 0x1c443788287053e 0x3a4071805f01aa)) (q (w 0x9e00087010dde 0xf1c23c86910865 0x9c2758a7d0776 0x1bec38880450046) (w 0x2b543c740238002 0x114c1e985370676 0x1a0433286931262 0x1be404586ec809b))) (q (q (w 0x134013806f14aa 0x7c02f80230e26 0x1c0437880450e0a 0x1bbc37d84c30e22) (w 0x103a00fc0010e06 0x225c482892b0752 0x1742013c5d30047 0x49c010809d04aa)) (q (w 0x1c0c377805f119e 0x1bdc3888701008a 0x87437c870500e2 0x132010c001003e) (w 0x1c4c26187110de2 0x1c0402287050042 0x7ba029c0010e06 0x44c37c818907e2)))) (q (q (q (w 0x2234208807b0052 0x23044988153029e 0xa6340866f0cca 0x1c0c377805f00a6) (w 0x1bdc01087130e0a 0x1c04022801f00e2 0x1e0446f401f8002 0x14044d6870b198a)) (q (w 0xa1c01986ed089a 0x11400881150c9a 0x7c38687010e22 0x438187050dde) (w 0x1c2c15a8af88043 0x35402f8501135a 0x7c37d870d0042 0xe6433340218002))) (q (q (w 0xf4c019c4530d02 0x1c3438080450e06 0x43888537003e 0x401087130e0a) (w 0x47402186f88043 0x40c37b804901ea 0x1bfc02281150dda 0x1c0c38280210e22)) (q (w 0x140438589ad0dde 0x10e000801f0e1a 0x1c2c021810300bd 0x7c3868501135a) (w 0x3442f940438002 0x1c2c0d086f70092 0x140431288c10c0a 0x1c0c37786810cde))))) (q (q (q (q (w 0x7c3868701008a 0x10c38980210df6 0x8600087050002 0x1bb4143818512bd) (w 0x1c142ab810d130a 0x1c2c1158aaf0e06 0x1c040228501135a 0x91c37b870d0e22)) (q (w 0x402f86ef003e 0x472021c02100e2 0xc1c37c8321050e 0x8ac0218711043a) (w 0x434376805f135a 0x1c0437780450e0a 0x1bdc00f870d0e06 0x10e000802100e2))) (q (q (w 0x11c33786b10df1 0x17c02187130d02 0x26b438187050dde 0x400f870d008a) (w 0x1022000c02100e2 0x2954393401f85b2 0x2fc41408179050e 0x11401b882d02c2)) (q (w 0x201c035802b0002 0xb645be40219076 0x7a021c625062a 0x21443ee8119024e) (w 0x10c3378475107a 0x11fc226801b050e 0x7e000804504c2 0xecc1a8801303a9)))) (q (q (q (w 0x12f41978381070a 0x4e01b81e300ca 0x71c021c29307c1 0x79432340498d6e) (w 0xf8c66280c301e6 0x3cc18d405395f2 0x1faa02ec0d9002e 0xf9200ec7db003a)) (q (w 0xdc02e406586fe 0x1b441eb405d8002 0x2c9424940678fb6 0x12e43138083108a) (w 0x238c03387dc80db 0x14c4d6806d00cf 0x1ac06e8001008a 0x1224471842c80db))) (q (q (w 0x1b415e819917fa 0x1b603580dd008a 0x17403684b908dd 0x1941ee40738002) (w 0x6646118489085a 0x3740368073057a 0x1ada032c05d00d6 0x1b60c781fb0762)) (q (w 0x12e414a40738002 0x344c03388450db6 0x1c03980b5135a 0x1ac06e8001008a) (w 0x125c00e4067850e 0x1222039c2bd085a 0x1cc3ee40779846 0x210c03b896480e7))))))) (q (q (q (q (q (q (w 0x19c15e807311c6 0x374000804500ca 0x66a02ec05d00d6 0x12c41e6824b0ad2) (w 0x2441db8a6102fa 0x63c4c181fb00f6 0x401b804500a6 0x21140d0887a80a7)) (q (w 0x7c02989ad1336 0x1ac24c80070026 0x10b2003c001005a 0xbd41f2401385ea) (w 0x1a0423a844d08fe 0xf72029c001008a 0x22a4029406585ea 0x1222029c0dd111a))) (q (q (w 0x4c032805305ea 0x1ac06e8007005a 0x7c04f85a680a7 0x22e428288430fc6) (w 0x3740038053016a 0x1e02e802d00d6 0xa3c51081250345 0x1f7c31288c10b86)) (q (w 0x194c3db87d30ece 0x7e06e877311c6 0x17042d1861b0345 0x2964301891f0246) (w 0x1f6c147823d19a6 0x1de441f87f30f82 0x28a00fc0dd003e 0x4143fa405393fe)))) (q (q (q (w 0xb41fe804880bb 0x18ea032c001055e 0x14140de80b50432 0x10b43ed87e30fd6) (w 0x1a041f240678fba 0x1994114863b07ba 0x114178888d0b9e 0x1414078805480ff)) (q (w 0x994033807f016a 0xff406e806500ba 0x1c00f82af005a 0x1e000804500d6) (w 0xdc00b80f307e9 0x10407940178002 0x40278020803f 0x91c46386c48043))) (q (q (w 0x1061d683ab095a 0x400b86b70972 0x1761be864c809f 0x20644288843059a) (w 0x2d466e850515ae 0x8601087f080cb 0x1dc3d4807b1741 0x3372033c2bd0366)) (q (w 0x8403380b5178e 0x13c15e8017003e 0x1c0008045006e 0x10a403d87a8802f) (w 0x5c0158045004a 0x860968000803f 0x13e60683b50851 0x8415e801f00c9))))) (q (q (q (q (w 0x33cc0158001008a 0x108c0a9401f802e 0x27ac4ce81ab00f6 0x11f41e182d905fa) (w 0x8667980010366 0x189c20981e50785 0x2f1a032c2af0002 0x2d40328cdd057a)) (q (w 0x7c0b682af0042 0xb200bc017000e 0x400b80070876 0x21140aa8732803f) (w 0xb40a8818b1336 0x11401f803703c6 0x405a875f135a 0x19615780488043))) (q (q (w 0x7c3af8021005a 0x7e0008017000e 0x17c4010c2f50059 0x8a401c4067807e) (w 0x19c016807f8366 0x7c00b800700cf 0xecc07a81968107 0xe9c0988051076a)) (q (w 0x6ec1458c4309c2 0x1cc401684ef02de 0x214442180dd022a 0x337428288331032) (w 0x11400f8083016a 0x1e0008017000e 0x9f406981470599 0x44d687570676)))) (q (q (q (w 0x1d343a7873b0e92 0x2f7c03680450e96 0x9d200bc4990002 0xc646698273010e) (w 0x114c3128605062a 0x2b0432685250ca6 0x5c3a0805f051e 0x1d143a6874f07a6)) (q (w 0x1143a587510e76 0x26a405a4017800e 0xaf43aa857d0a0a 0x1d8200bc007002e) (w 0x19bc31283190432 0x113400d8475050e 0x6843ae826108fe 0x31543a78001008a))) (q (q (w 0x5c3a6802d00ca 0x1c3a287490002 0x15f401080ce8037 0x1e00380170036) (w 0x1f7200bc8a30001 0x7441fd401b803a 0x238c51081130036 0x1dcc32988c1002e)) (q (w 0x1c4015805f008a 0xbcc326401d800e 0x303c16b401f8e9e 0x1ec00d811317fe) (w 0x1ea44718a21003a 0x1dcc32988c1003e 0x17c0158001008a 0x76003801700e2)))))) (q (q (q (q (q (w 0x8c41d686c5044d 0x94010c4b90d6e 0x760038001003a 0x100c0a681350329) (w 0x12c439f82cf07fe 0xec41f08c7f03e6 0x189c1188513075a 0xff400084b90d6e)) (q (w 0x214429405180e2 0x1c421d89ad077e 0x1c01680510002 0x174421401d803a) (w 0x238c00f405190a2 0x33bc0d9807300ee 0x141405a822b0072 0x402288a300a2))) (q (q (w 0x1c402f82bd0056 0x144a028c01d000e 0x18ec0f583e50392 0x228c03882f10072) (w 0x204472405d8462 0x1f1c33786e31182 0x21443e488430d02 0x3374282805509de)) (q (w 0x8c402e80b5019e 0xb403880451146 0x1440008007003a 0x335c02086b6800f) (w 0x7600380010972 0xde40938c0d0df1 0x1c4a020ca491496 0x10456b8453059a)))) (q (q (q (w 0x141428080b50e1a 0x1bbc38286ff0002 0x114380870307a6 0x1c00e870b057a) (w 0xfe413c819a803b 0xf842588293059e 0x12435b82af075a 0x12e400386ff19ae)) (q (w 0x1c32000c01d0002 0x141428080b5057e 0x438586ff19ae 0x11c37c4001800e) (w 0x1c3446089ad119e 0x1c4c34080290cde 0x114377805f002e 0x403886f70e0a))) (q (q (w 0x1c381801d0e02 0x1e013830c8003 0x2fba00bc75f0809 0x12e40fa83690e7e) (w 0x9e44f883c803b 0x7d41b4843b17dd 0x6dc05d40298972 0x22141f540418452)) (q (w 0x429d83f4808b 0x23141da84da808f 0x63c17a87e10382 0x25e2024c0010006) (w 0x1c6455783b70816 0x63c0248051848e 0x1faa024c0010006 0x1edc02680eb0022))))) (q (q (q (q (w 0x1fa43e987670aa6 0x15601587db09e2 0x1b7a003c0eb000d 0xc3400385d31256) (w 0x29341e1400781d6 0x1c3e087630676 0x1540e0800b083e 0x126400080030986)) (q (w 0x6a003c0490056 0x154c3db80eb0022 0x1f6c27887e90fa6 0x107c03c40118056) (w 0x6e01580010006 0x1f42019cc950065 0x1f2c1e9803309ae 0x4400d802b0f82))) (q (q (w 0x1240008003000e 0x24ac0118074800f 0x50a011c92b0dbe 0x53c5cd811300f6) (w 0x1c07580230ba6 0x4001802b0036 0x2ba003c0490022 0x63c4c182f503f2)) (q (w 0x4001818f00a2 0x219c10587d88037 0x107407583d3024e 0xe6c49e8167083e) (w 0x1bac04a884a8093 0x8c42487f30c3e 0x8e1cd80eb11c6 0x11343e887810955)))) (q (q (q (w 0xe5419d804d0e3a 0x1f043e7876307a6 0x130c28380490046 0x1264000800303ee) (w 0x126003801b0736 0xf4c46782890ba5 0x24f40b380eb047a 0xc2c3e840518736)) (q (w 0xe5411480330e3a 0x1ef43e584ab07a6 0x2aba019c39b0f82 0xa4411489850aae) (w 0x238c42487f3004a 0x91c028803301d6 0xe6c00080030092 0x18a003c0070036))) (q (q (w 0x14411e83d308f6 0xc0fb893d02ce 0xc32019c39b0002 0xcc4714045808a) (w 0xc26180450fba 0x1f0c075883d0002 0x1ec1954033905a 0x6cc3518ba105b2)) (q (w 0x20b4000800319ee 0x238a022c7c3101e 0x91c02287dd00a2 0x1f0c2eb80eb0066) (w 0x215c41e87f50036 0x34da003c007105a 0x4155818f0372 0x7d41d88a348037)))))))) (q (q (q (q (q (q (q (w 0x16344cf4017802e 0xc00b80068067 0xec01440458002 0x29400e40298f6e) (w 0x15543ec401d83ea 0x11f41e1812905fa 0xac1e981a70366 0x114123801c8093)) (q (w 0x1460008003000e 0x24c433280a908f1 0x3ac02884150ee6 0x6c01580450052) (w 0xa60008003000e 0xa43ed843b0259 0xa60008003000e 0xa43ee843b19ed))) (q (q (w 0xa600380010006 0x8f4296892504ed 0x105401d835301d6 0x2ee400e84ad0306) (w 0x11412380290972 0xc003801b0056 0x2d745ef40078002 0x113413e84550e2a)) (q (w 0x1cec24c84c30676 0x1d3c3a5841f0e9a 0x3bc459401b800e 0x1d0c000818f027a) (w 0x12b406b86688053 0x132c22a8353088a 0x27543518bde808b 0xa43a080450e2a)))) (q (q (q (w 0x1d343a587490e86 0x2ec2014c247150a 0x1d0425a85651156 0x60c20384ad0b66) (w 0xa460b8aaf0aae 0x1d6c20f801b048e 0x1d3c3a280010006 0xa00dc0070e96)) (q (w 0x5e00d8001002e 0x39407680610255 0x18442858a6716da 0x86413e875d003e) (w 0x7841f0899906a6 0xec1e8846b095a 0x12e42038415086a 0x91c25e8bb9003a))) (q (q (w 0x1d2c3a6801b002e 0x1d2439d87450e9e 0x1e0008003000e 0x138a00bc0470055) (w 0x3c00c832f002a 0x23d445d81f8801f 0xb843b5401589d6 0x107c29b804d06ce)) (q (w 0x6e155828c8033 0x1f84000801918e6 0x251467b8017004a 0x308c0e184c3002a) (w 0x40018007057a 0x1c15e80148033 0x1d0a00ac0010006 0x3ac1bf40118022))))) (q (q (q (q (w 0x24f420f838d0eb6 0x8c6028a4a803b 0x1343ae401f824e 0x7400f873b0eb6) (w 0x1f0200fc4c307a6 0x7c3a681670046 0x70c61180170022 0x40018007057a)) (q (w 0x162008c0150032 0x21d43e8801f847a 0x1ee2011c12707a6 0x3ac32f890d0606) (w 0x8c229837f0b5a 0x1c000800303ee 0x5c5ef83d30986 0x1c15e81c31846))) (q (q (w 0x62011c0010006 0x1c15e8c23009e 0x9200cc0010006 0x443f083d10046) (w 0x2b5c0e1800f002a 0xc00382bd1846 0x7a007c0190002 0x21443ee87c307a6)) (q (w 0x3c41e874f004e 0x308c00b84c303ee 0xc00382bd0386 0x308c02780190002) (w 0x1c15e80010006 0x46229823e801f 0x12241f28129047d 0x33fc28081a6802b)))) (q (q (q (w 0x2dba00bc00f000e 0x1f8c008887502d2 0x1d543fd884312f6 0x3c00380010006) (w 0xf42008c01700d6 0x545b78109028e 0x151c2be881d07a6 0x44280801300ee)) (q (w 0x400180170452 0x1ac0078007057a 0x46007800707ba 0x6c34581bf0015) (w 0x41fa80ef083e 0x6fc22e84608027 0x4c2448b150a4a 0x8441fa80d501de))) (q (q (w 0x4e00080031a96 0x2f7441481811015 0x13e408986a303be 0xec428a8c0f03e2) (w 0x6cc4c7821300f6 0x8446a580130452 0x441ee80010006 0xf12008c00f000e)) (q (w 0x4e2be87ab01d6 0x107c1f2810905d9 0x4c471837f082a 0xac21684890afa) (w 0xf74008800f000e 0x33fa00ac00f000e 0xc03f80490a02 0x15f41ee80150002)))))) (q (q (q (q (q (w 0x1c00784890026 0x1faa003c0110056 0x3e42587d1119e 0x24f402d8c011495) (w 0x1c401583d30f86 0x300c3ec4011800e 0xf4c00880eb046e 0x41c00380710056)) (q (w 0x1f411b87da8023 0x120c08380110f82 0x40ac835d0456 0x13c2008c00700e2) (w 0xac1e98a4b003a 0x212c0448a7e802b 0x20fc3e0807d0fb6 0x9044ce80150ef2))) (q (q (w 0x3ec0838cef0042 0x15c038802b061e 0x1c115800102b2 0x6cc1e140118022) (w 0x8ac00887bf19de 0x4001800700e2 0xac4156849a8023 0x222c677826d03ce)) (q (w 0x4001822b00e2 0x460038011002b 0x164c32e8c4d02e5 0x1d0c38a83d309ea) (w 0x1d3c3a6874102b2 0x4400380710056 0xa9a00bc0010006 0xadc00080030022)))) (q (q (q (w 0x1ae2003c007002e 0x115422c825b00f6 0x1d8c38e893d05be 0x41c00080030f8a) (w 0x1cdc20f811c8023 0xd8200bc0eb072e 0xc5c591816b10ce 0x1154086800d0522)) (q (w 0x186c00b80c505be 0x29fc2e885cf0b92 0x1ac003801101d6 0xa44062400d820e) (w 0x463e087291092 0x1f0c2eb80c50e55 0x360358011001a 0xec41148d210a29))) (q (q (w 0x63c00381fb005a 0x1fa2008c0010006 0x3400bc7b7023e 0x1cfa006c0110182) (w 0xb435b84b90762 0x4001800d0033 0x92c0be400d800e 0xf41c781b506b6)) (q (w 0xbd45b782290be2 0xc00dc007005a 0x92c58a401d8002 0x8a42f881b5063a) (w 0xc003801f85ea 0xaac01b802d0002 0x860008007003a 0x522011c2830859))))) (q (q (q (q (w 0x6b4009846105be 0x4001888b0c76 0x8401680230452 0x1ac0008003001a) (w 0x72006c0070182 0x7c00040138022 0xdc016801d800e 0xc00880130556)) (q (w 0x14a009c0070002 0x1fac340866f0c0a 0x13c407587e10062 0x1f743db87d30aa6) (w 0x4c03580010006 0xb8410d401f801a 0xb8403d84588043 0x1c440824f090e))) (q (q (w 0x8e09380010006 0x199c4608021001d 0x3e03580070cde 0x21ac0758291066d) (w 0x233a010c6810fa2 0x1ee44008453064e 0x86c2e840259006 0x24f41c688cf05c2)) (q (w 0x840114027800e 0x1ac003800f004e 0x3e0358025024e 0x8600381750059) (w 0xff40008003001e 0x8442c400f800e 0x1f0c2eb80eb011a 0xc00f800f0fea)))) (q (q (q (w 0x4c1fe806b0002 0x29a007c007001a 0x9d423c835f005e 0x247c47f84111782) (w 0x188c085845f0246 0x1bac09c84090c36 0x212a00fc29105c2 0x21240b3801f0042)) (q (w 0x20f43e0807d0fb6 0x3c3f98779107e 0xff400680010006 0x36009806b000e) (w 0x3e0038b6f0059 0xc00cc0070031 0x8e006801f8002 0x17c40ee80430191))) (q (q (w 0x8a4445863b04da 0x1c1fe80010006 0x34011802d004b 0xe82006c0070026) (w 0x1d3c3a282df08aa 0x864034827e8027 0xb7c59a80130c7e 0x4001871509ea)) (q (w 0x1d6c20f874d0e8a 0x843ae40138e9e 0x4c00885b300de 0x1d243a280010006) (w 0x1d6c20f87430e9a 0x46006874f00d6 0x16cc037800f0eb9 0x400180110036))))))) (q (q (q (q (q (w 0x107c3a1874d0e8a 0x343a7806b0eb6 0x72008c01f001f 0xc5ef82ab006e) (w 0x445ef80250002 0x432006c00f001a 0x1f4439c88810856 0xb9c11c81d2801f)) (q (w 0x233c39b80b30ba2 0x3c003893d083e 0xb0c38e401180d6 0x1694486894314fe) (w 0x19bc33286671182 0x1ac00780110d02 0x29fc45483e8801f 0x1f0439488491096))) (q (q (w 0x1ac0008009001e 0x5c02b810700e2 0x8ac67780f70082 0x1c4000800302b2) (w 0x260068015001a 0xb0c5ef80f70eb9 0x1d0c3a68007199a 0x3e00081590e2a)) (q (w 0x15f409780e70eb9 0x8ac2248379001e 0x199c2d2890d1286 0x115423a866f0cca) (w 0x1d6c38a84f5083e 0x1d3c3a6874302b2 0x1ac00080030012 0x96400a4009801a)))) (q (q (q (w 0xc0068009055a 0x24416540098002 0xb1c0fd80f901de 0x63c01f8249006a) (w 0x84a006c0070002 0x6cc11482ff069a 0x5ec5d0400f8296 0x52c0d982290d46)) (q (w 0x4001800f071e 0xcd2007c0070012 0x1d9420f811313ca 0x77c15986630ef6) (w 0x22f400582d30d46 0xb40d982fd0452 0x1c006802b045e 0x3c00080030012))) (q (q (w 0x2e00080030032 0xfc1bb80330be1 0x4ca007c1b3000e 0xe406d81ed03be) (w 0xb40d9800f0096 0x240008003000e 0x2400580668023 0x2e00380010006)) (q (w 0x1600380050059 0x6cc31580190bad 0x24006880f0fea 0x52c00580010006) (w 0x1cac3c585cf0c36 0x1f0c3a7883d105a 0x40018009001a 0x6cc45e400d8016))))) (q (q (w 0xc0028cf705b6 0x3400580090002 0x29fa008c011001b 0x60c11c80eb126e) (w 0x3c51f82d10f86 0x44c16d81b305fa 0x20b43a7800519ee 0x4400080030012)) (w 0xe3a002c00b001a 0x46488893055a 0xc016821d000e 0x2400280070002)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h55 h59 h80 h84 h90 h95 h103 h120 h123 h125 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076535 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4077,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u55 Z1142 55),(R u98 Z2157 98),Z3575⟩,⟨⟨Z308,Z4167,Z308,Z308⟩,(R (R Z1390 u95 95) u123 123),Z2525,Z3806⟩,⟨(R Z590 u16 16),Z1536,(R u63 (R u55 Z2817 55) 63),(R Z3929 u107 107)⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R u103 Z1881 103),(R (R Z3201 u61 61) u64 64),Z4003⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4098,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1196,Z2230,Z3617⟩,⟨(R Z379 u16 16),Z1413,(R u55 Z2606 55),Z3849⟩,⟨Z631,(R (R Z1654 u95 95) u128 128),(R (R Z2935 u59 59) u61 61),Z3946⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z3335,Z4021⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4126 u109 109),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1256,Z2285,Z3691⟩,⟨(R u65 Z443 65),(R (R Z1470 u31 31) u61 61),(R Z2697 u84 84),Z3881⟩,⟨(R u80 Z698 80),(R u98 Z1731 98),Z2978,(R Z3964 u79 79)⟩,⟨Z1064,(R (R Z2034 u39 39) u56 56),Z3437,(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4144,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1302 18),Z2344,Z3745⟩,⟨Z524,Z1504,(R (R Z2750 u119 119) u125 125),Z3911⟩,⟨(R (R u80 (R Z826 u79 79) 80) u112 112),(R u34 Z1810 34),(R (R Z3093 u59 59) u64 64),Z3982⟩,⟨(R u18 Z1094 18),(R (R Z2112 u107 107) u109 109),Z3493,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4083 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1156,Z2166,Z3585⟩,⟨Z329,Z1395,(R u34 (R u18 Z2551 18) 34),Z3818⟩,⟨(R u80 Z598 80),Z1546,(R u120 Z2897 120),Z3933⟩,⟨Z938,(R u34 Z1906 34),(R (R Z3226 u125 125) u128 128),Z4007⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4102,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u120 Z1212 120),Z2235,Z3632⟩,⟨Z406,Z1427,Z2624,Z3860⟩,⟨Z638,(R u34 (R u1 Z1668 1) 34),Z2958,(R Z3951 u109 109)⟩,⟨(R u18 Z985 18),(R u98 Z1950 98),Z3357,Z4026⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4131 u109 109),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1274,(R (R Z2300 u47 47) u61 61),Z3716⟩,⟨(R u65 Z452 65),Z1479,(R u55 Z2704 55),Z3898⟩,⟨(R u80 Z710 80),(R u98 Z1737 98),Z2992,(R Z3968 u79 79)⟩,⟨Z1072,(R u103 Z2044 103),Z3452,Z4044⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4150,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1308 18),Z2375,Z3760⟩,⟨Z530,Z1512,(R Z2776 u56 56),Z3916⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1814 34),Z3112,Z3986⟩,⟨(R u82 Z1108 82),(R u34 Z2125 34),Z3505,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4087,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3594⟩,⟨(R u103 Z342 103),Z1401,(R u98 (R u82 Z2577 82) 98),Z3830⟩,⟨Z615,Z1617,(R (R u120 (R Z2906 u119 119) 120) u128 128),Z3938⟩,⟨Z962,(R u34 Z1916 34),Z3318,Z4013⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4117 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1223 120),Z2242,Z3639⟩,⟨(R u1 Z417 1),(R (R Z1442 u84 84) u90 90),(R (R Z2645 u119 119) u123 123),Z3866⟩,⟨Z652,(R u98 (R u65 Z1694 65) 98),(R Z2963 u125 125),Z3955⟩,⟨Z1046,(R u111 (R u103 Z1993 103) 111),Z3392,Z4031⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u84 84),(R Z4135 u112 112),(R (R Z193 u66 66) u84 84),(R (R Z193 u66 66) u84 84)⟩,(R Z1283 u90 90),Z2331,Z3722⟩,⟨Z498,(R (R Z1495 u95 95) u125 125),(R u55 Z2713 55),Z3902⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 (R Z1745 u66 66) 98),Z3012,(R Z3973 u79 79)⟩,⟨(R u18 Z1077 18),Z2070,Z3462,Z4049⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4155,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1363 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3765⟩,⟨Z546,Z1519,Z2787,Z3920⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1836 98),(R (R Z3120 u123 123) u128 128),Z3991⟩,⟨(R u82 Z1120 82),(R u34 Z2132 34),Z3540,(R Z4068 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4092,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1182,Z2226,Z3613⟩,⟨Z363,Z1406,Z2594,Z3840⟩,⟨Z621,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2912,Z3942⟩,⟨(R Z966 u84 84),(R u34 Z1923 34),Z3325,Z4017⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4122 u107 107),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1235,(R (R Z2270 u107 107) u112 112),Z3651⟩,⟨(R u1 Z424 1),Z1452,(R u120 Z2678 120),Z3875⟩,⟨Z681,(R u34 Z1716 34),Z2968,Z3960⟩,⟨Z1057,(R (R u103 Z2007 103) u119 119),Z3418,Z4035⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4140 u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1293 18),Z2339,Z3735⟩,⟨Z517,Z1500,Z2733,(R Z3907 u107 107)⟩,⟨(R u80 Z815 80),(R u103 Z1791 103),(R Z3017 u90 90),(R Z3978 u79 79)⟩,⟨(R u18 Z1087 18),Z2086,Z3467,(R Z4054 u107 107)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4160,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1369,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3793⟩,⟨(R (R Z564 u79 79) u107 107),Z1529,(R u120 Z2794 120),Z3924⟩,⟨(R u18 Z894 18),Z1852,Z3196,(R Z3997 u109 109)⟩,⟨(R u55 Z1133 55),(R u98 Z2145 98),Z3560,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4078,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u55 Z1145 55),(R u98 Z2158 98),Z3578⟩,⟨Z314,(R (R Z1392 u95 95) u123 123),Z2537,Z3813⟩,⟨(R Z591 u16 16),Z1540,(R u63 (R u55 Z2821 55) 63),(R Z3930 u109 109)⟩,⟨Z917,Z1888,Z3222,Z4004⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4099,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1199,Z2231,Z3618⟩,⟨(R u80 Z396 80),Z1414,(R u55 Z2613 55),Z3854⟩,⟨Z632,Z1659,(R (R Z2938 u59 59) u61 61),Z3947⟩,⟨(R u18 Z982 18),(R u98 Z1943 98),Z3337,(R Z4023 u107 107)⟩⟩,⟨⟨⟨Z139,(R Z4127 u109 109),Z139,Z139⟩,Z1259,(R (R Z2297 u47 47) u61 61),Z3697⟩,⟨(R u65 Z446 65),(R (R Z1471 u31 31) u61 61),Z2700,Z3895⟩,⟨(R u80 Z700 80),(R u98 Z1732 98),Z2989,(R Z3965 u79 79)⟩,⟨Z1065,(R u120 (R u103 Z2040 103) 120),Z3439,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4147,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1303 18),Z2345,Z3756⟩,⟨Z525,Z1507,(R (R Z2752 u119 119) u125 125),Z3912⟩,⟨(R (R u80 (R Z827 u79 79) 80) u112 112),(R u34 Z1811 34),(R (R Z3094 u59 59) u64 64),Z3983⟩,⟨(R u18 Z1095 18),Z2117,Z3495,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4084 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1158,Z2174,Z3589⟩,⟨(R u103 Z330 103),Z1398,(R u34 (R u18 Z2557 18) 34),Z3820⟩,⟨(R u80 Z603 80),(R Z1551 u90 90),(R u120 Z2898 120),Z3934⟩,⟨Z940,(R u34 Z1910 34),(R (R Z3227 u125 125) u128 128),Z4008⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4114 u107 107) u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1217 120),Z2236,Z3633⟩,⟨(R u1 Z408 1),Z1430,Z2630,Z3861⟩,⟨Z639,(R u34 (R u1 Z1669 1) 34),(R (R Z2959 u123 123) u125 125),(R Z3952 u112 112)⟩,⟨(R u18 Z986 18),(R u111 (R u103 Z1986 103) 111),Z3375,Z4027⟩⟩,⟨⟨⟨Z172,(R Z4132 u109 109),Z172,Z172⟩,Z1277,(R (R Z2302 u47 47) u61 61),Z3718⟩,⟨(R Z483 u2 2),Z1481,Z2706,Z3899⟩,⟨(R u80 Z713 80),(R u98 Z1739 98),Z2994,(R (R Z3970 u79 79) u107 107)⟩,⟨Z1074,(R u120 (R u103 Z2047 103) 120),Z3456,Z4045⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4151,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1341,(R (R Z2377 u109 109) u112 112),Z3762⟩,⟨Z531,Z1513,(R u120 Z2781 120),Z3917⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),Z3117,Z3987⟩,⟨(R u82 Z1109 82),(R u34 Z2126 34),Z3521,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4089,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3595⟩,⟨(R u103 Z345 103),Z1402,(R u98 (R u82 Z2583 82) 98),Z3833⟩,⟨Z618,(R (R Z1628 u31 31) u64 64),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z3939⟩,⟨Z963,(R u34 Z1917 34),Z3319,Z4014⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4118 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u120 Z1224 120),Z2247,Z3641⟩,⟨(R u1 Z420 1),(R (R Z1444 u84 84) u90 90),(R (R Z2646 u119 119) u123 123),Z3868⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R u65 Z1695 65) 98),(R (R Z2964 u123 123) u125 125),Z3956⟩,⟨Z1051,(R u111 (R u103 Z1995 103) 111),Z3395,Z4032⟩⟩,⟨⟨⟨Z194,(R Z4136 u112 112),Z194,Z194⟩,(R Z1285 u90 90),Z2332,Z3724⟩,⟨(R (R Z510 u66 66) u90 90),(R (R Z1496 u95 95) u125 125),(R u55 Z2716 55),Z3903⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1746,(R Z3013 u90 90),(R Z3974 u79 79)⟩,⟨(R u18 Z1081 18),Z2076,Z3463,Z4050⟩⟩,⟨⟨⟨Z262,Z4156,Z262,Z262⟩,(R (R Z1364 u31 31) u59 59),(R (R Z2457 u16 16) u47 47),Z3767⟩,⟨(R (R Z560 u79 79) u107 107),Z1520,Z2788,Z3921⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),(R (R Z3122 u123 123) u128 128),Z3992⟩,⟨(R u82 Z1121 82),(R u34 Z2134 34),Z3543,(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4093,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1184,Z2227,Z3614⟩,⟨(R Z374 u16 16),Z1407,(R u55 Z2595 55),Z3841⟩,⟨Z622,Z1643,Z2922,Z3943⟩,⟨(R Z967 u84 84),(R u34 Z1924 34),Z3327,Z4018⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4123 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1247,(R (R Z2271 u107 107) u112 112),Z3661⟩,⟨(R u1 Z426 1),Z1453,(R u120 Z2679 120),Z3876⟩,⟨(R Z694 u16 16),(R u34 Z1719 34),Z2971,(R Z3961 u79 79)⟩,⟨Z1058,Z2011,Z3420,Z4036⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4141,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1296 18),Z2341,Z3737⟩,⟨Z518,Z1501,Z2745,(R Z3908 u109 109)⟩,⟨(R u80 Z817 80),(R Z1796 u107 107),Z3071,(R Z3979 u79 79)⟩,⟨(R u18 Z1088 18),Z2088,Z3488,(R Z4055 u109 109)⟩⟩,⟨⟨⟨Z300,Z4161,Z300,Z300⟩,Z1370,Z2488,Z3794⟩,⟨Z565,Z1530,(R u120 Z2795 120),Z3925⟩,⟨(R u18 (R Z900 u2 2) 18),Z1861,(R (R Z3198 u61 61) u64 64),(R Z3998 u109 109)⟩,⟨Z1135,(R u98 Z2148 98),Z3561,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4081 u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u55 Z1148 55),(R u98 Z2160 98),Z3579⟩,⟨Z317,(R (R Z1393 u95 95) u123 123),Z2538,Z3816⟩,⟨(R u80 Z592 80),Z1541,(R u63 (R u55 Z2824 55) 63),(R Z3931 u112 112)⟩,⟨Z934,(R u103 Z1894 103),(R (R Z3224 u125 125) u128 128),Z4005⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4100,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1210,Z2232,Z3619⟩,⟨(R u80 Z397 80),Z1420,(R Z2618 u59 59),Z3858⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),Z2946,Z3948⟩,⟨(R u18 Z983 18),(R u98 Z1944 98),Z3339,(R Z4024 u109 109)⟩⟩,⟨⟨⟨Z158,(R Z4128 u109 109),Z158,Z158⟩,Z1260,(R Z2298 u47 47),Z3703⟩,⟨(R u65 Z449 65),(R (R Z1473 u31 31) u61 61),(R u55 Z2701 55),Z3896⟩,⟨(R u80 Z701 80),(R u98 Z1735 98),Z2990,(R Z3966 u79 79)⟩,⟨Z1069,(R u103 Z2041 103),Z3445,Z4042⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4148,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1305 18),Z2355,Z3758⟩,⟨Z528,Z1509,Z2753,Z3913⟩,⟨(R (R u80 (R Z828 u79 79) 80) u112 112),(R u34 Z1812 34),(R (R Z3096 u59 59) u64 64),Z3984⟩,⟨(R u82 Z1103 82),(R u34 Z2119 34),Z3496,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4085 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1161,(R (R Z2191 u47 47) u59 59),Z3591⟩,⟨(R u103 Z333 103),Z1399,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u80 Z604 80),(R Z1552 u90 90),(R u120 Z2901 120),Z3935⟩,⟨Z960,(R u34 Z1911 34),(R Z3229 u128 128),Z4011⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4115 u107 107) u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u120 Z1218 120),Z2240,Z3635⟩,⟨(R u1 Z411 1),Z1439,(R (R Z2641 u119 119) u123 123),Z3863⟩,⟨Z643,(R u98 (R u65 Z1689 65) 98),(R (R Z2960 u123 123) u125 125),Z3953⟩,⟨Z1023,(R u111 (R u103 Z1989 103) 111),Z3384,Z4028⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4133 u112 112),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1280,Z2329,Z3719⟩,⟨(R Z484 u2 2),Z1490,Z2710,Z3900⟩,⟨Z722,(R u98 Z1740 98),Z2997,(R (R Z3971 u79 79) u109 109)⟩,⟨Z1075,Z2064,Z3458,Z4047⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4152,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1344,(R (R Z2378 u109 109) u112 112),Z3763⟩,⟨Z532,Z1515,(R u120 Z2782 120),Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),Z3988⟩,⟨(R u82 Z1113 82),(R u34 Z2128 34),Z3524,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4090,(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1180 u95 95) u119 119),Z2223,Z3596⟩,⟨(R Z347 u79 79),Z1403,(R u98 (R u82 Z2586 82) 98),Z3835⟩,⟨Z619,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R u120 (R Z2909 u119 119) 120) u128 128),(R Z3940 u79 79)⟩,⟨(R Z964 u84 84),(R u34 Z1918 34),Z3321,Z4015⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4119 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u120 Z1228 120),Z2265,Z3642⟩,⟨(R u1 Z421 1),(R (R Z1446 u84 84) u90 90),Z2647,Z3873⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1714 34),Z2965,Z3958⟩,⟨Z1052,(R u111 (R u103 Z1999 103) 111),Z3412,Z4033⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4138 u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1286 u90 90),Z2333,Z3730⟩,⟨Z512,(R (R Z1497 u95 95) u125 125),(R Z2725 u61 61),Z3904⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1769 u39 39),(R Z3015 u90 90),(R Z3975 u79 79)⟩,⟨(R u18 Z1082 18),Z2077,Z3464,Z4051⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4157,(R Z270 u2 2),(R Z270 u2 2)⟩,(R (R Z1366 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3774⟩,⟨(R (R Z561 u79 79) u107 107),Z1525,Z2789,Z3922⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1839 98),Z3177,(R Z3995 u107 107)⟩,⟨Z1126,(R u34 Z2135 34),Z3553,(R Z4070 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4094,Z88,Z88⟩,Z1187,Z2228,Z3615⟩,⟨(R Z377 u16 16),Z1411,(R u55 Z2600 55),Z3842⟩,⟨Z628,(R u80 Z1644 80),(R (R Z2933 u59 59) u61 61),Z3944⟩,⟨(R u18 Z971 18),(R u98 Z1936 98),Z3328,Z4019⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4124 u109 109) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1248,Z2281,Z3670⟩,⟨(R u65 Z437 65),(R Z1468 u31 31),Z2681,Z3878⟩,⟨(R Z695 u16 16),(R u34 (R Z1729 u2 2) 34),Z2972,(R Z3962 u79 79)⟩,⟨Z1059,Z2026,Z3432,Z4037⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4142,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1297 18),Z2342,Z3739⟩,⟨Z519,Z1502,(R (R Z2747 u119 119) u125 125),(R Z3909 u112 112)⟩,⟨(R u80 Z820 80),Z1799,Z3087,(R Z3980 u79 79)⟩,⟨(R u18 Z1089 18),Z2089,Z3489,(R Z4056 u112 112)⟩⟩,⟨⟨⟨Z302,Z4165,Z302,Z302⟩,Z1381,Z2499,Z3799⟩,⟨Z575,Z1534,Z2799,Z3926⟩,⟨(R u82 Z902 82),Z1872,(R (R Z3199 u61 61) u64 64),(R Z3999 u112 112)⟩,⟨(R u55 Z1136 55),(R u98 Z2151 98),Z3572,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4082 u107 107),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1150 u31 31),(R u98 Z2163 98),Z3582⟩,⟨(R Z323 u39 39),Z1394,Z2539,Z3817⟩,⟨(R u80 Z597 80),Z1542,(R (R u55 (R Z2829 u39 39) 55) u56 56),Z3932⟩,⟨Z935,(R Z1903 u109 109),(R (R Z3225 u125 125) u128 128),Z4006⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4101,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1211,Z2233,Z3620⟩,⟨Z402,Z1426,Z2623,Z3859⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),Z2947,(R Z3950 u107 107)⟩,⟨(R u18 Z984 18),(R u98 Z1948 98),Z3341,(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z159,(R Z4130 u109 109),Z159,Z159⟩,Z1273,(R (R Z2299 u47 47) u61 61),Z3706⟩,⟨(R u65 Z450 65),Z1478,(R u55 Z2703 55),(R Z3897 u79 79)⟩,⟨Z706,(R u98 Z1736 98),Z2991,(R Z3967 u79 79)⟩,⟨Z1070,(R u120 (R u103 Z2043 103) 120),Z3449,Z4043⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4149,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1306 18),Z2374,Z3759⟩,⟨Z529,Z1510,Z2773,Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1813 34),Z3111,Z3985⟩,⟨(R u82 Z1107 82),(R u34 Z2122 34),Z3498,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4086 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1167,(R (R Z2193 u47 47) u59 59),Z3593⟩,⟨(R u103 Z336 103),Z1400,(R u34 (R u18 Z2561 18) 34),Z3824⟩,⟨(R u80 Z610 80),Z1606,(R u120 Z2904 120),Z3937⟩,⟨Z961,(R u34 Z1912 34),Z3317,Z4012⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4116 u107 107),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1222,Z2241,Z3637⟩,⟨(R u1 Z414 1),(R (R Z1441 u84 84) u90 90),(R (R Z2642 u119 119) u123 123),Z3864⟩,⟨Z650,(R u98 (R u65 Z1692 65) 98),(R (R Z2961 u123 123) u125 125),Z3954⟩,⟨Z1038,(R u103 Z1991 103),Z3385,Z4029⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4134 u112 112),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R Z1282 u90 90),Z2330,Z3721⟩,⟨Z486,(R Z1494 u95 95),(R u55 Z2712 55),Z3901⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1742 98),Z3003,(R (R Z3972 u79 79) u112 112)⟩,⟨Z1076,Z2065,Z3460,Z4048⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4153,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1362 u31 31),(R (R Z2379 u109 109) u112 112),Z3764⟩,⟨Z541,Z1516,(R u120 Z2783 120),(R Z3919 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),Z3989⟩,⟨(R u82 Z1115 82),(R u34 Z2131 34),Z3525,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4091,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1181 u95 95) u119 119),Z2224,Z3602⟩,⟨Z353,Z1404,(R u98 (R u82 Z2587 82) 98),Z3837⟩,⟨Z620,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z3941⟩,⟨(R Z965 u84 84),(R u34 Z1922 34),Z3323,Z4016⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4121 u107 107),(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1229 u84 84),Z2269,Z3644⟩,⟨(R u1 Z423 1),Z1447,(R Z2670 u56 56),Z3874⟩,⟨Z671,(R u34 Z1715 34),Z2966,Z3959⟩,⟨Z1053,(R u111 (R u103 Z2002 103) 111),Z3417,Z4034⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4139 u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1290 18),Z2335,Z3733⟩,⟨Z513,(R (R Z1499 u95 95) u125 125),Z2732,Z3905⟩,⟨(R u80 Z814 80),(R u103 Z1778 103),(R Z3016 u90 90),(R Z3976 u79 79)⟩,⟨(R u18 Z1083 18),Z2080,Z3465,Z4052⟩⟩,⟨⟨⟨Z287,Z4159,Z287,Z287⟩,(R (R Z1367 u31 31) u59 59),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3789⟩,⟨(R (R Z563 u79 79) u107 107),Z1528,(R u120 Z2793 120),Z3923⟩,⟨(R u18 Z891 18),(R u98 Z1841 98),Z3195,(R Z3996 u107 107)⟩,⟨Z1129,(R u34 Z2137 34),Z3559,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4097,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1190,Z2229,Z3616⟩,⟨(R Z378 u16 16),Z1412,(R u55 Z2601 55),Z3848⟩,⟨Z630,(R u80 Z1646 80),(R (R Z2934 u59 59) u61 61),Z3945⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),Z3333,Z4020⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4125 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1251,Z2283,Z3690⟩,⟨(R u65 Z440 65),(R (R Z1469 u31 31) u61 61),(R u120 Z2690 120),Z3879⟩,⟨(R Z697 u16 16),(R u98 Z1730 98),Z2977,(R Z3963 u79 79)⟩,⟨Z1063,Z2029,Z3434,(R Z4039 u107 107)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4143,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1299 18),Z2343,Z3741⟩,⟨Z522,Z1503,(R (R Z2748 u119 119) u125 125),Z3910⟩,⟨(R (R u80 (R Z825 u79 79) 80) u112 112),(R u34 Z1800 34),(R (R Z3092 u59 59) u64 64),Z3981⟩,⟨(R u18 Z1093 18),Z2100,Z3491,Z4057⟩⟩,⟨⟨⟨Z305,Z4166,Z305,Z305⟩,(R (R Z1389 u95 95) u123 123),Z2511,Z3801⟩,⟨(R Z588 u16 16),Z1535,Z2804,Z3927⟩,⟨(R u82 Z912 82),(R Z1875 u39 39),(R (R Z3200 u61 61) u64 64),(R Z4000 u112 112)⟩,⟨(R u55 Z1139 55),(R u98 Z2154 98),Z3574,Z4076⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
