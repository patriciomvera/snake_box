import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1414163272302936090) (lf 128108608413863) (lf 3539321)) (node (lf 10403111059) (lf 98531217785703672605851654) (lf 1085497268139327664) (lf 15436464230)) (node (lf 811043) (lf 7583965261) (lf 8658067577) (lf 811043)) (node (lf 1450033) (lf 51133398278219) (lf 3424585) (lf 1450033))) (node (node (lf 11208417415) (lf 35738221912093) (lf 132506789404873) (lf 102264245534736)) (node (lf 118207768879251) (lf 12101532530700077023240) (lf 133605831098546) (lf 128655746220096)) (node (lf 127005338443943) (lf 50033618214931) (lf 3350935) (lf 127005338443943)) (node (lf 63225878470707) (lf 6241869901) (lf 3539287) (lf 63225878470707))) (node (node (lf 13624270987) (lf 1581215) (lf 129758144512202) (lf 12483543098)) (node (lf 87421711769747) (lf 99739700883462732043010058) (lf 134706483601589) (lf 87421711769747)) (node (lf 15637749927) (lf 981902380739747986) (lf 3211559) (lf 15637749927)) (node (lf 16443220149) (lf 778327) (lf 3359079) (lf 16443220149))) (node (node (lf 113810124955783) (lf 869298094524989600) (lf 139104396091565) (lf 12482723875)) (node (lf 10671579279) (lf 12322848423588720623686) (lf 68727329366109) (lf 10671579279)) (node (lf 4094009387) (lf 1540282755446358038) (lf 3350935) (lf 4094009387)) (node (lf 66524816023605) (lf 133606435250403) (lf 3482023) (lf 66524816023605)))) (node (node (node (lf 1335435) (lf 12550824107) (lf 127008761233574) (lf 3391869)) (node (lf 14161240211) (lf 113812943986823) (lf 1990771) (lf 16644423800)) (node (lf 1859747) (lf 101553901283135817486237712) (lf 8658034801) (lf 1859747)) (node (lf 11215908654132547092496) (lf 12765570287955624935450) (lf 3359055) (lf 11215908654132547092496))) (node (node (lf 84122371432583) (lf 139100906021045) (lf 136905372803273) (lf 105563317338136)) (node (lf 118209782145171) (lf 13490512009) (lf 66528306159669) (lf 136354072559706)) (node (lf 127005875298439) (lf 102158438002440724053245970) (lf 3547567) (lf 127005875298439)) (node (lf 6863008549520194945170) (lf 6241820701) (lf 3490139) (lf 6863008549520194945170))) (node (node (lf 86321394720907) (lf 1499311) (lf 129207784521898) (lf 14362591318)) (node (lf 120407194820755) (lf 129206509461643) (lf 1135043461982863540) (lf 120407194820755)) (node (lf 1400875) (lf 6241820755) (lf 3211569) (lf 1400875)) (node (lf 1396146674501828646) (lf 6376054863) (lf 3211625) (lf 1396146674501828646))) (node (node (lf 1187857) (lf 811075) (lf 1974385) (lf 15704342563)) (node (lf 35736342732825) (lf 114912858300615) (lf 14020102025498824769596) (lf 35736342732825)) (node (lf 7315365933) (lf 118211661586583) (lf 3506497) (lf 7315365933)) (node (lf 136901614297269) (lf 827491) (lf 3424627) (lf 136901614297269)))) (node (node (node (lf 1543626759) (lf 35738222026805) (lf 66527500755017) (lf 3383707)) (node (lf 117108525670547) (lf 118211393151111) (lf 1666395641519816786) (lf 105565599039546)) (node (lf 1482921) (lf 132505178546321) (lf 8657969217) (lf 1482921)) (node (lf 132503030849681) (lf 120410684874907) (lf 3162451) (lf 132503030849681))) (node (node (lf 1812062219) (lf 139101174472877) (lf 1117024664621220008) (lf 11678220316)) (node (lf 6715326495144419672198) (lf 15638012041) (lf 112434528969722038816768052) (lf 138554169589866)) (node (lf 3288670247) (lf 118211795902611) (lf 3293467) (lf 3288670247)) (node (lf 4094107701) (lf 105181121517887267174711324) (lf 3318163) (lf 4094107701))) (node (node (lf 43431850270727) (lf 1581121) (lf 68726792478765) (lf 15704768618)) (node (lf 1286173) (lf 128657491845258) (lf 1693423836756607080) (lf 1286173)) (node (lf 10994736873683535806474) (lf 1745107) (lf 3424567) (lf 10994736873683535806474)) (node (lf 1515577) (lf 12987084340327048937504) (lf 3391851) (lf 1515577))) (node (node (lf 7674638256168252850316) (lf 11953940565911115726914) (lf 13577380161132188991568) (lf 12215238710)) (node (lf 4362346521) (lf 114363102445710) (lf 139104127525053) (lf 4362346521)) (node (lf 12685025453) (lf 16711868617) (lf 3195205) (lf 12685025453)) (node (lf 136901614280857) (lf 1892455) (lf 3277173) (lf 136901614280857)))) (node (node (node (lf 13355786375) (lf 68723570860085) (lf 108807456308923179341512744) (lf 3506559)) (node (lf 47832447000599) (lf 1035945575462789254) (lf 134706483716307) (lf 113262583201856)) (node (lf 56628540153895) (lf 50033618231379) (lf 3195139) (lf 56628540153895)) (node (lf 132503030800529) (lf 120960977551514) (lf 3408215) (lf 132503030800529))) (node (node (lf 5033517067) (lf 7084401006900703232156) (lf 1630362445917274154) (lf 1294371)) (node (lf 50031738724379) (lf 58829979639883) (lf 136905641320661) (lf 50031738724379)) (node (lf 3825606697) (lf 133605361377491) (lf 3260709) (lf 3825606697)) (node (lf 12416622771) (lf 139103053717661) (lf 3514795) (lf 12416622771))) (node (node (lf 113810124972175) (lf 11806492703664571351088) (lf 110016824881924623227781164) (lf 16912728188)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 16712114409) (lf 8117414157133615890572)) (node (lf 6862972516324592599178) (lf 2007253) (lf 3391803) (lf 6862972516324592599178)) (node (lf 35737953558553) (lf 63229100089443) (lf 3285391) (lf 35737953558553))) (node (node (lf 5570224147) (lf 47834058006599) (lf 132507057856721) (lf 13825851470)) (node (lf 106113677893777) (lf 5436465225) (lf 139104060407996) (lf 106113677893777)) (node (lf 11879702695) (lf 16711753881) (lf 3342661) (lf 11879702695)) (node (lf 33539064487979) (lf 1612345848116068390) (lf 3375481) (lf 33539064487979))))) (node (node (node (node (lf 1138823) (lf 1414162721943142426) (lf 127558852821190) (lf 3187075)) (node (lf 12013723795) (lf 98531217821732469624815622) (lf 132506990543024) (lf 15704899690)) (node (lf 1368227) (lf 7583965257) (lf 8658067569) (lf 1368227)) (node (lf 62126769446957) (lf 51133398278171) (lf 3162443) (lf 62126769446957))) (node (node (lf 13355901063) (lf 68723839311917) (lf 132506789404841) (lf 10604445720)) (node (lf 87421443301511) (lf 14027399367) (lf 2007157) (lf 133053792796736)) (node (lf 127005875314855) (lf 63227757748243) (lf 3449251) (lf 127005875314855)) (node (lf 133602945179827) (lf 8389369947) (lf 3359067) (lf 133602945179827))) (node (node (lf 11476885643) (lf 1532087) (lf 129758144512170) (lf 12886196288)) (node (lf 120407194837147) (lf 99740291233316286277107722) (lf 139104933028053) (lf 120407194837147)) (node (lf 12416589993) (lf 1089988771796639890) (lf 3260711) (lf 12416589993)) (node (lf 1499191) (lf 778319) (lf 3424615) (lf 1499191))) (node (node (lf 113811198697607) (lf 581699) (lf 131957302050988) (lf 12483584058)) (node (lf 10671546511) (lf 12322848423588720623630) (lf 68727329235005) (lf 10671546511)) (node (lf 7315234859) (lf 1540282755446259734) (lf 3375425) (lf 7315234859)) (node (lf 35737953443865) (lf 128658297348258) (lf 3506545) (lf 35737953443865)))) (node (node (node (lf 1335443) (lf 12550824091) (lf 1908841) (lf 3416479)) (node (lf 14161436819) (lf 127008023060679) (lf 64329148555347) (lf 16912859260)) (node (lf 434217) (lf 132505178595529) (lf 1056889) (lf 434217)) (node (lf 11216124826914660876304) (lf 12765570287405265141786) (lf 3457359) (lf 11216124826914660876304))) (node (node (lf 110510650499207) (lf 139100906021037) (lf 136905372803241) (lf 136349643374616)) (node (lf 118208171532423) (lf 1712329) (lf 68727329415221) (lf 15704342629)) (node (lf 6715398561535624495238) (lf 102158438020455122562727954) (lf 3383707) (lf 6715398561535624495238)) (node (lf 1482805) (lf 8389369933) (lf 3539291) (lf 1482805))) (node (node (lf 94567664820362) (lf 1499295) (lf 1941613) (lf 14631026778)) (node (lf 120407194820747) (lf 129207314768011) (lf 1117027414004367540) (lf 120407194820747)) (node (lf 58827831877675) (lf 7852433491) (lf 3326257) (lf 58827831877675)) (node (lf 1396146674501828630) (lf 6241787937) (lf 3309929) (lf 1396146674501828630))) (node (node (lf 114908697059469) (lf 630857) (lf 62129722695761) (lf 16241680498)) (node (lf 2214830105) (lf 113813078204559) (lf 14020102025498287898684) (lf 2214830105)) (node (lf 11879686315) (lf 118211594469526) (lf 3522881) (lf 11879686315)) (node (lf 136901614297257) (lf 860261) (lf 3506547) (lf 136901614297257)))) (node (node (node (lf 4764852231) (lf 35738222026797) (lf 66527500754985) (lf 3408255)) (node (lf 117108525703317) (lf 127007486173319) (lf 1666395641519816754) (lf 12483076154)) (node (lf 1482925) (lf 114912791167120) (lf 1056833) (lf 1482925)) (node (lf 132504104607917) (lf 120960977617098) (lf 3277139) (lf 132504104607917))) (node (node (lf 2885804043) (lf 139101174472861) (lf 1925227) (lf 100066027552796)) (node (lf 10330428900450345598996) (lf 1663051) (lf 112434676543674628493180980) (lf 10330428900450345598996)) (node (lf 3825541159) (lf 133605361361107) (lf 3178789) (lf 3825541159)) (node (lf 7852204085) (lf 139103053766869) (lf 3375457) (lf 7852204085))) (node (node (lf 113809185431691) (lf 35738222010417) (lf 68727060930637) (lf 16107421808)) (node (lf 8117288054694580748428) (lf 5436448843) (lf 13872528070710125199416) (lf 8117288054694580748428)) (node (lf 129204361732267) (lf 14832804051) (lf 3473719) (lf 129204361732267)) (node (lf 35737953558581) (lf 1585337443887480864) (lf 3457387) (lf 35737953558581))) (node (node (lf 7674638256168252850312) (lf 1745097) (lf 13577380161132188991536) (lf 12483674170)) (node (lf 4362346513) (lf 113813011087502) (lf 139104597410012) (lf 4362346513)) (node (lf 15906250925) (lf 14430052505) (lf 3227973) (lf 15906250925)) (node (lf 136902151184553) (lf 57731273482311) (lf 3309941) (lf 136902151184553)))) (node (node (node (lf 10134610055) (lf 68723570860077) (lf 108807751456828358694338600) (lf 3539327)) (node (lf 47832446984211) (lf 1646665) (lf 134156727894226) (lf 117660629778496)) (node (lf 56628540137479) (lf 63227757764691) (lf 3260675) (lf 56628540137479)) (node (lf 132504104607889) (lf 120410617757850) (lf 3424599) (lf 132504104607889))) (node (node (lf 13624254603) (lf 1581243) (lf 1630361895557480490) (lf 1335454)) (node (lf 50031738707987) (lf 50033081278475) (lf 136905641320629) (lf 50031738707987)) (node (lf 7046832169) (lf 120410953375891) (lf 3309861) (lf 7046832169)) (node (lf 12685058227) (lf 121510666338460) (lf 3539297) (lf 12685058227))) (node (node (lf 113811198713999) (lf 11806492703664571351072) (lf 139104396091627) (lf 1425443)) (node (lf 10805829787) (lf 7315628109) (lf 136905641238713) (lf 10805829787)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 3506491) (lf 8633913990596238000266)) (node (lf 66524816023607) (lf 106993846205060452603936802) (lf 3375473) (lf 66524816023607))) (node (node (lf 5570256915) (lf 56630687899719) (lf 132507057856689) (lf 14362722390)) (node (lf 864779649745649816) (lf 7583965263) (lf 1139544861982818492) (lf 864779649745649816)) (node (lf 11879702671) (lf 136353804878024) (lf 3162439) (lf 11879702671)) (node (lf 32439015923739) (lf 1612345298024710182) (lf 3408249) (lf 32439015923739))))) (node (node (node (node (lf 1335431) (lf 12685107379) (lf 127558852821158) (lf 3219847)) (node (lf 14161207443) (lf 118211393167559) (lf 132506722107568) (lf 16107552880)) (node (lf 1400995) (lf 5436416017) (lf 1056893) (lf 1400995)) (node (lf 62126769446953) (lf 51133398212635) (lf 3244363) (lf 62126769446953))) (node (node (lf 13356032135) (lf 68723839311901) (lf 136904835915977) (lf 10939990040)) (node (lf 118208171548823) (lf 1646791) (lf 68727597867123) (lf 138551351017536)) (node (lf 127005875364007) (lf 63228026183699) (lf 3482023) (lf 127005875364007)) (node (lf 133603213615283) (lf 6241869853) (lf 3391835) (lf 133603213615283))) (node (node (lf 13624369291) (lf 1532079) (lf 1062978719843958954) (lf 1294403)) (node (lf 120407060603027) (lf 129207314800843) (lf 139104933028021) (lf 120407060603027)) (node (lf 11879653513) (lf 1089990970819895442) (lf 3244331) (lf 11879653513)) (node (lf 31339772796967) (lf 6376087639) (lf 3457383) (lf 31339772796967))) (node (node (lf 113811198828687) (lf 614467) (lf 138554371817644) (lf 12885426211)) (node (lf 720663361889681550) (lf 12322848423588720590862) (lf 14020102025498824900700) (lf 720663361889681550)) (node (lf 4094042157) (lf 14430134471) (lf 3408193) (lf 4094042157)) (node (lf 66524816023593) (lf 133056343859362) (lf 3359091) (lf 66524816023593)))) (node (node (node (lf 89070240874630) (lf 12550758555) (lf 66528037642343) (lf 3506557)) (node (lf 7748434236364146507923) (lf 118210990497927) (lf 64329148555315) (lf 102266795671606)) (node (lf 10773348927599370633250) (lf 114912858284177) (lf 8658034753) (lf 10773348927599370633250)) (node (lf 132503030849709) (lf 121510733439179) (lf 3490127) (lf 132503030849709))) (node (node (lf 92919001391241) (lf 139100906021021) (lf 132506789159081) (lf 10604478492)) (node (lf 118209782210711) (lf 15638077641) (lf 68727597867093) (lf 16643981413)) (node (lf 8486322021408760414342) (lf 120410953392339) (lf 3375385) (lf 8486322021408760414342)) (node (lf 3825639475) (lf 6241755165) (lf 3244381) (lf 3825639475))) (node (node (lf 94568470126730) (lf 1433759) (lf 68727060930667) (lf 1294437)) (node (lf 120409073868939) (lf 119860593516682) (lf 1135043461982617780) (lf 120409073868939)) (node (lf 58827831861259) (lf 7852499029) (lf 3359031) (lf 58827831861259)) (node (lf 1396146674501730326) (lf 1585337443887579216) (lf 3342697) (lf 1396146674501730326))) (node (node (lf 7674566190327676371080) (lf 696393) (lf 62129722499121) (lf 16644333688)) (node (lf 2214830097) (lf 114363102478534) (lf 139104664527069) (lf 2214830097)) (node (lf 12684992683) (lf 16711868629) (lf 3547567) (lf 12684992683)) (node (lf 136901614297241) (lf 893029) (lf 3539315) (lf 136901614297241)))) (node (node (node (lf 2617434119) (lf 35738222026781) (lf 66528037642313) (lf 3441023)) (node (lf 1237015) (lf 127008023044231) (lf 1666395641519685682) (lf 136351925076026)) (node (lf 98967590600866) (lf 131955422724240) (lf 3162371) (lf 98967590600866)) (node (lf 132503030833297) (lf 990912328639266970) (lf 3342675) (lf 132503030833297))) (node (node (lf 5033287691) (lf 139100905971869) (lf 1630362445917470794) (lf 105563585773596)) (node (lf 6789122479188201341064) (lf 50033081294923) (lf 112434676557187076642734132) (lf 6789122479188201341064)) (node (lf 2751782921) (lf 120410819158163) (lf 3195173) (lf 2751782921)) (node (lf 4094074901) (lf 121510733455517) (lf 3440993) (lf 4094074901))) (node (node (lf 87420906365063) (lf 35738222010401) (lf 68727060930605) (lf 16241639538)) (node (lf 8117414157133615939732) (lf 6241755211) (lf 1693423836756607032) (lf 8117414157133615939732)) (node (lf 129204227498123) (lf 16443416787) (lf 3522871) (lf 129204227498123)) (node (lf 66524279136309) (lf 1585337443753263136) (lf 3244397) (lf 66524279136309))) (node (node (lf 1812127763) (lf 1736904) (lf 13577380161132188794928) (lf 12886327360)) (node (lf 88521357631633) (lf 1712209) (lf 139104597409980) (lf 88521357631633)) (node (lf 15906349229) (lf 16711868569) (lf 3260741) (lf 15906349229)) (node (lf 136901614182553) (lf 1612345848116297798) (lf 3342709) (lf 136901614182553)))) (node (node (node (lf 11208351879) (lf 68723570860061) (lf 108807751488355205353373736) (lf 10604380176)) (node (lf 47832446984199) (lf 7047028807) (lf 134156727894194) (lf 119859653066816)) (node (lf 10846928731713944436742) (lf 63228026200147) (lf 3293443) (lf 10846928731713944436742)) (node (lf 1466419) (lf 1810525) (lf 3473751) (lf 1466419))) (node (node (lf 10403045515) (lf 1581239) (lf 130307900334283) (lf 1425566)) (node (lf 50031738707979) (lf 58829174300683) (lf 139104664576213) (lf 50031738707979)) (node (lf 7046897705) (lf 133605092909203) (lf 3326245) (lf 7046897705)) (node (lf 16443154611) (lf 138553297895580) (lf 3162467) (lf 16443154611))) (node (node (lf 113810124955787) (lf 11806492703664571285536) (lf 132507057873069) (lf 1425571)) (node (lf 10805829783) (lf 1695823) (lf 136905574121656) (lf 10805829783)) (node (lf 1417261) (lf 1761367) (lf 3522875) (lf 1417261)) (node (lf 66524279136297) (lf 106994141352965631956762658) (lf 3441009) (lf 66524279136297))) (node (node (lf 5570453523) (lf 56630687948871) (lf 132506990739664) (lf 14631157850)) (node (lf 319523) (lf 5436465169) (lf 1056863) (lf 319523)) (node (lf 11745419407) (lf 136353670561944) (lf 3211591) (lf 11745419407)) (node (lf 1414163272303001642) (lf 128108608643271) (lf 3424633) (lf 1414163272303001642))))) (node (node (node (node (lf 1204363) (lf 12685107355) (lf 127558852591782) (lf 3375485)) (node (lf 12013756563) (lf 127007486189767) (lf 1085497268139327664) (lf 16241770610)) (node (lf 1466531) (lf 7583965201) (lf 8658067521) (lf 1466531)) (node (lf 62126769446929) (lf 12765570287955625001034) (lf 3342667) (lf 62126769446929))) (node (node (lf 7305658333200028598407) (lf 95507501207548606221221916) (lf 136904835915945) (lf 11678187544)) (node (lf 118208171532435) (lf 15638012103) (lf 66528306159701) (lf 117661569302606)) (node (lf 127005338427527) (lf 102157552558725185994768402) (lf 3514795) (lf 127005338427527)) (node (lf 133602810945683) (lf 8389369941) (lf 3440987) (lf 133602810945683))) (node (node (lf 13624500363) (lf 1532063) (lf 129758144315562) (lf 13825720398)) (node (lf 120407060603019) (lf 120410416439435) (lf 139104664330421) (lf 120407060603019)) (node (lf 15637815465) (lf 1744981) (lf 3309867) (lf 15637815465)) (node (lf 31339772698647) (lf 6376087631) (lf 3506535) (lf 31339772698647))) (node (node (lf 6420178585566483398790) (lf 680003) (lf 138554573168812) (lf 15435874339)) (node (lf 1318945) (lf 12322848423038629232654) (lf 14020102025498824900668) (lf 1318945)) (node (lf 7315267629) (lf 14430036119) (lf 3440961) (lf 7315267629)) (node (lf 66524816023577) (lf 133056612294818) (lf 3391859) (lf 66524816023577)))) (node (node (node (lf 1006706695) (lf 1548349) (lf 62129454243913) (lf 3359103)) (node (lf 86321931657363) (lf 127008023109831) (lf 64329148424243) (lf 105565330604086)) (node (lf 1417385) (lf 132505178595473) (lf 1056881) (lf 1417385)) (node (lf 132503030849705) (lf 121510733373595) (lf 3211601) (lf 132503030849705))) (node (node (lf 900812294652502150) (lf 139101174472885) (lf 1117020816129196200) (lf 10940022812)) (node (lf 118209782145159) (lf 1908937) (lf 68727597867061) (lf 138553901154406)) (node (lf 1384489) (lf 133605092925651) (lf 3277083) (lf 1384489)) (node (lf 7852171315) (lf 8389369885) (lf 3342685) (lf 7852171315))) (node (node (lf 1171471) (lf 864793395251757214) (lf 62129722712109) (lf 15436333158)) (node (lf 6862900449933387776138) (lf 128656686538890) (lf 2039929) (lf 6862900449933387776138)) (node (lf 10994520700901422022666) (lf 6241820693) (lf 3408183) (lf 10994520700901422022666)) (node (lf 12416639143) (lf 1585337443887579168) (lf 3359083) (lf 12416639143))) (node (node (lf 7674638247921714299016) (lf 696397) (lf 62129454063665) (lf 16912449571)) (node (lf 4362346525) (lf 114363102478478) (lf 139104664527037) (lf 4362346525)) (node (lf 15906218155) (lf 14430150809) (lf 3178821) (lf 15906218155)) (node (lf 136902151184565) (lf 958565) (lf 3178869) (lf 136902151184565)))) (node (node (node (lf 4764917767) (lf 68723839311931) (lf 66528037642281) (lf 3473791)) (node (lf 47830433718291) (lf 963883583378350214) (lf 1666395090623021106) (lf 138550948364346)) (node (lf 1368103) (lf 1728595) (lf 3187075) (lf 1368103)) (node (lf 132504104607913) (lf 120960977617050) (lf 3359063) (lf 132504104607913))) (node (node (lf 2885902347) (lf 139100905906333) (lf 1630362445917470762) (lf 136349911810076)) (node (lf 1269787) (lf 58829174317131) (lf 139104933028083) (lf 1269787)) (node (lf 7046766631) (lf 133604958691475) (lf 3227941) (lf 7046766631)) (node (lf 7852236853) (lf 139103053766813) (lf 3490145) (lf 7852236853))) (node (node (lf 113809185431687) (lf 35737953509409) (lf 110016824868412175078228012) (lf 16644292728)) (node (lf 8117414157133615939724) (lf 7315497035) (lf 1693423836756508728) (lf 8117414157133615939724)) (node (lf 129204361715851) (lf 1810645) (lf 3359035) (lf 129204361715851)) (node (lf 35737953558569) (lf 1859683) (lf 3342701) (lf 35737953558569))) (node (node (lf 3422740499) (lf 1630279) (lf 13577380161131920359472) (lf 1425475)) (node (lf 88521223381137) (lf 5436465229) (lf 139104597278908) (lf 88521223381137)) (node (lf 15906218125) (lf 16711852185) (lf 3293509) (lf 15906218125)) (node (lf 7084382990303170461848) (lf 1612345848116297766) (lf 3252619) (lf 7084382990303170461848)))) (node (node (node (lf 13355835527) (lf 68723839311925) (lf 136905372803303) (lf 11678122000)) (node (lf 87421443301523) (lf 7047094345) (lf 134156727763122) (lf 126456722931776)) (node (lf 10847144904496058220550) (lf 63228026216531) (lf 3326211) (lf 10847144904496058220550)) (node (lf 32439284441139) (lf 6241869909) (lf 3490135) (lf 32439284441139))) (node (node (lf 11476787339) (lf 1581231) (lf 130307900137643) (lf 12215107638)) (node (lf 10404368996933625331722) (lf 58829979607051) (lf 139104664576181) (lf 10404368996933625331722)) (node (lf 11879653543) (lf 133605361344659) (lf 3162407) (lf 11879653543)) (node (lf 12685090997) (lf 778331) (lf 3309923) (lf 12685090997))) (node (node (lf 113811198697611) (lf 11806492703664302850080) (lf 139104127639725) (lf 12215148598)) (node (lf 10805829775) (lf 44535523139655) (lf 2072701) (lf 10805829775)) (node (lf 3288703019) (lf 1540282755446358086) (lf 3244349) (lf 3288703019)) (node (lf 66524279136281) (lf 106994141370980030466244642) (lf 3457393) (lf 66524279136281))) (node (node (lf 14161191059) (lf 47834057990151) (lf 132506990739632) (lf 1425509)) (node (lf 352291) (lf 62127843434513) (lf 25636634718) (lf 352291)) (node (lf 792729753094504590) (lf 1794139) (lf 3293511) (lf 792729753094504590)) (node (lf 1414163272303001626) (lf 128108608643239) (lf 3449251) (lf 1414163272303001626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb8222bc3ed08ad 0x1ad617d86b38786 0xbba35bc2ab04e9 0x170235cc2f30546) (w 0x18442b146bb8c22 0x15ae294856a8d7b 0x17fc2fe46bf84be 0x1772361c5670d83)) (q (w 0xdf22eec5fd0bfe 0xf8420146c58556 0x1b261b982748d8f 0x17f62fe85ff0b69) (w 0x103426846cb87a6 0x14ac30784fe8d9b 0x1b46308860e8d9f 0xf4c369c4ff0b66))) (q (q (w 0x1aee35d85f88dab 0x1b5e20686cd07ea 0x18722abc6110aad 0x171236cc653060e) (w 0x1b761fd86db8a4a 0x13fc368c6d10bf1 0x1b8616283928dbf 0xbc2371c1410861)) (q (w 0x18442ed46e58d6e 0x1ba618682748dcf 0xbca375c61909fd 0x9dc1af46ed84ee) (w 0x1bc61df864a8ddf 0x962379c1db0391 0x86427346f5842e 0x170237bc501095e)))) (q (q (q (w 0x6a22e0c4710dce 0x5bc27a41b98372 0x155c2b146e782da 0x1bee22d847c8df3) (w 0x110237ec4b7093d 0x8fc31e46ff88b6 0x16e42db47018482 0x162a382c5690e07)) (q (w 0x1c2630b87078bc2 0x1632385c5130c85 0x148c2a8458d8b72 0x182430585648a47) (w 0x15961e2864a8aa3 0x1c3606280c70019 0x3622d1c6110b45 0x149c2ad470f8466))) (q (q (w 0x156630585588a4f 0x32293c5270b51 0x14842bc455b8cc6 0xbb2331c53d04e2) (w 0x185427f4711851e 0x1b261b786c88e27 0xf0435380650cf5 0x1c56308854c8d4f)) (q (w 0x166a38bc19d03fd 0x18442cb47198bfe 0x197e32f800c8e37 0x182238ec71b0b65) (w 0x15bc138471f8c16 0x434290853c8e43 0xda61b482f28a43 0x110a29ec4b70939))))) (q (q (q (q (w 0x18442c4472387c2 0x169630585a48e4b 0x101a393c28505e1 0x48609087298846) (w 0xbc4176804100cd 0x15962b286488e57 0x183a396c2c70725 0x1cbe27f825d0d7a)) (q (w 0x1922398c65d0019 0xf6432847338782 0x121239bc6550e6b 0x10ba39cc13f0282) (w 0x1cee241847f055a 0x121230cc5b90c31 0x177a39ec2ab055e 0x5d422345258a4a))) (q (q (w 0x9cc18a473f82da 0x1d0e30885ce8e83 0x177426b47458bf2 0x17fc2f445dd88e2) (w 0x1d1e30885e48bd3 0x173a3a4c29105e1 0x181a2e7c25b0d7a 0x176a35ec4350e86)) (q (w 0xcb413a47438e8e 0x179c305854e8e97 0x1d362fc84d68a9f 0x1d3e05580a70019) (w 0x13f4226840d0bb9 0x96c37c81fe8ea3 0x1d4e30185148df3 0x195a3aac4a709a9)))) (q (q (q (w 0x182c2f34757894a 0x124c2a781ca8bcf 0x1d5e3ab86588a9f 0x145628b85150001) (w 0x145e295854d0395 0x18aa2a6c5f9033a 0x19d2315c1d903b6 0x9d23acc67103b6)) (q (w 0x14a42ae475b8616 0x1d760ef84d48a53 0x181a1f2c10907c9 0xb14179475f8aae) (w 0xfc02084488ec3 0xf542fe84d68ec7 0x17f6206874c87ab 0x110a3a6c40d09ad))) (q (q (w 0xf0c323476588b6 0x1da637882c50ecf 0x1be23b5c4a309e5 0x13da37cc4fd042a) (w 0x13ca3b6c4a3041e 0x68437c476f88b6 0x1dc60ed86428df3 0x323b9c3b304e9)) (q (w 0xd64265463b8c76 0x1244225876a8eeb 0x174e2f085d28ed7 0x17423bbc1a103fd) (w 0x14a40fe45d18c16 0x1dee210847c8ef3 0x12123bec44b08f9 0xd6c27c477f8302)))))) (q (q (q (q (q (w 0x164630185908f03 0x10341ea47838ade 0x180c2c143d5860e 0x9c4160856f0b07) (w 0x18403287308f0b 0x196162839a80c3 0x19d23c3c44d09d5 0xa1c1784789849a)) (q (w 0x1e361a882748f17 0x170a3c7c3390735 0xf417745c38bfe 0x84012836a8f23) (w 0x1e4e1ab82748043 0xa1417647958556 0x1e263c486428f2f 0x10ba3ccc2ab05e1))) (q (q (w 0x51e23e8483028e 0xdaa3cdc35904e9 0xd5c1cb479d8522 0x1794248479f84ea) (w 0xf6435045e58a56 0x1dac21a47a18d3e 0x13f435e84ea8ed7 0x1896312800c8d7b)) (q (w 0x14ae295860709d5 0x9c400087530add 0x198e331810c8adf 0x13ca3a9c181090d) (w 0xf2433d47a386b2 0x14a40ff47a58cf2 0x19ec1e2867c8f4f 0x19c40ec86268f53)))) (q (q (q (w 0x1eb61e186788f57 0xbca3d7c30707a5 0x1ec602e80e5008a 0x126a3d9c5b90bc5) (w 0x1ed6199839706b6 0xdaa3dbc2c505d9 0x13dc34547b9854a 0x5d421e84628f77)) (q (w 0x1ef627b84f30936 0x1b4627f86d109a9 0x1b4c1e747bf894a 0xe1c2d286128f83) (w 0x14141d187c389fe 0xaec2b747c5877e 0x5d427942b5856a 0xe4c02282ce8577))) (q (q (w 0x7ec24b42cf872e 0x128c26841fb8876 0x1f1e201849b0816 0x10d23e4c19708fd) (w 0xaa401747cb889a 0x107c242402f8032 0xd8c38e83d28553 0xc8418c856e8f9b)) (q (w 0x1f4630b84fe8f9f 0x17162e287d38bc2 0x135c0c0840b0909 0x11923eac1e704be) (w 0x1f5e242847d02e6 0x1f661e7825509a9 0xe223edc28f06d5 0x7439547dd8746))))) (q (q (q (q (w 0x1143c8472b85e2 0x12943ec84e88f23 0x1ece3d985b68fb3 0x103e207830308e1) (w 0x189a3efc19b0ce9 0xbec34247e18132 0x16cc22d87e387a6 0x183c1d186110d16)) (q (w 0x167a3f2c4ff0f82 0xd8c30cc4ff0c32 0x1fa630984fe8fcf 0x18c23f5c3af0f81) (w 0xe9434587ed845a 0xe8c3dd87ef8746 0x1fc61d187c08f77 0x184a3ddc39d0f75))) (q (q (w 0x13fc304c6090c16 0x15e4138460b89ca 0x184e30384e68af3 0xfd23f9c24b0c79) (w 0x1716342840d0b8a 0x10341fa86bb09ad 0x13aa35dc6810d0a 0x3c412d85518aa2)) (q (w 0x1c0433a47f5842e 0x91c33987f50fef 0x116c34583a30c7a 0x112c1b582770d76) (w 0x17417947f583be 0x20c1b3800d0162 0x19741b786270fea 0x126c1eb849f0ce2)))) (q (q (q (w 0x1fcc1b6868906b2 0x171434040b18cfa 0x17062e083f48b8b 0x16431e47f5881a) (w 0x19ca3fdc3150ff3 0x1c041238675042e 0x183427587fd8c7a 0xe8c1e685b70b72)) (q (w 0x112c3fd845b0d16 0xa6417682f305ea 0x177e3e985de8c1b 0x19f405887a90c19) (w 0x103417d85dc8163 0xf1c07887e48bbb 0x18f2306c6270fee 0xdbc30647d3815a))) (q (q (w 0x1f961bb86268c1b 0x1f3604c80f10f99 0x166c1bb87e106c5 0x19c427f86150bfe) (w 0x1fcc340827d078e 0x103417d85c08b37 0x18562dc859e8b83 0x19cc30782170a55)) (q (w 0x1c0412384ff0cea 0xe8c1e3852b8c7a 0x1704342845b0d16 0x13aa3f0c44b04fa) (w 0x186a304c4ff0c12 0x14ac1c182170f4e 0x91c1af867309fe 0x116c2dc868b0b3e))))))) (q (q (q (q (q (q (w 0x19d43ac86bb0dd6 0xf5c0ce863d0e02 0x112c1ac849b093e 0x1a0433c827d078e) (w 0x19ec2cd86890fe6 0x19f405886790c1a 0x166e294861a8163 0x13aa2cfc4ff0406)) (q (w 0x19cc10e81ff0ebe 0x674043800d019a 0x19743868631016e 0xecc1ad868b093e) (w 0x2c41cd8393073a 0x1b7c36640b18896 0x91c31e40cd8d0a 0x18361ac849a843b))) (q (q (w 0x2c605886bb887a 0x186c2aac56d0aa9 0x19d2386c4ff0396 0xe8c295475f8faa) (w 0xbb2295c3bf0896 0xf3200fc2ef003e 0x1ffe17a87a78da6 0xbca295c52b0cf9)) (q (w 0x20063ce82910036 0x9dc33880af06d5 0x1a242ee85c103be 0xdbc1b686790c4e) (w 0x1f3431345c19002 0x18f412083770cea 0x17743fa86888bbb 0xc5402b82f304ee)))) (q (q (q (w 0x1a04225801f05ea 0x1a2218ac45b0d0a 0x9f43f082fb0bba 0x1a0433883150cf2) (w 0x19ec3f9845b0d0a 0x12f424d83d70b82 0x1a04058845b0d0a 0xf5c2e087a90896)) (q (w 0x116c25e86850936 0x1a04225852b0d16 0x2c635d867d0162 0x2c418ac3570725) (w 0x1ecc1e640b18d76 0xf84306452b88e2 0x1a12058c0b10b83 0x141434545dd8a1e))) (q (q (w 0x2c605885dd08b6 0xa622eec7f90c3d 0x19d2306c2ed003e 0x2c413a46bb847a) (w 0x18641af40b18f1a 0x109c09184048fc3 0x15ce2b982708feb 0xa5a3d3c2fb0f4d)) (q (w 0x100c401c405004a 0xf4a403c40b100b 0x1b8c204480981ce 0x7417846e38806) (w 0x203625b84f29017 0x18f2407c3750c4d 0x1fda3a7c65d0e9e 0x204e30f881181e6))))) (q (q (q (q (w 0xf3240ac2470ce5 0x9c238ec3630e3a 0xf5c24d45778aee 0x133240cc4a3102f) (w 0x206e24d84a1037a 0x1fda36fc6df09ad 0x3cc2ee481d81e2 0x1d64079825a903f)) (q (w 0xad2410c24b0cea 0x104400a83210632 0xfd41fd82e106be 0x18442e385890b2e) (w 0x1c742db85b30b72 0x162613e850b079a 0x19d22cbc78304e1 0x3c43f245c784ba))) (q (q (w 0x1ea43f887010cea 0x16e42d4478386fe 0x1ea61ab880c8b53 0x1ea434585050f05) (w 0x1e0e13a836d0162 0x15b42ae87fd03fd 0x82c33984ff0c36 0x6741ab8397016e)) (q (w 0x15761d9880c8417 0xb143d285050415 0x13fa105c36d062a 0x82c345456d8b36) (w 0x2c43c1867d0aba 0x82e13a84b9093e 0x1a12066c0cd0d01 0x1b8433e455d828e)))) (q (q (q (w 0x15722cdc81d0fe2 0x16cc1e982f505f6 0x207427f860f0c22 0x1b24313859b0cf2) (w 0xd5c279868b0416 0x1576058879b04ea 0xc1c2cdc5dd05e1 0x18442d983cd05ea)) (q (w 0x171427f82770c1e 0x20822eec3a30d0a 0x15a431e87010ffa 0xf3430f85b70b72) (w 0x51c2dbc2f5061e 0x1a2405883a30bba 0x126c1eb86e10cfa 0x2c41ab84f30d16))) (q (q (w 0x16e613a820b0f36 0x51c17a83a30b11 0x19fc32d86770b8a 0x1776340827d0d12) (w 0x178417a858b05c1 0x13fc2e28617028e 0x177433e83930566 0x19ec2dc867904fa)) (q (w 0xd5c279868b0aba 0x82c34482750162 0x1e6c24d83d70d02 0x92c08981a88abb) (w 0x10c04380cf02b2 0xed4223839b0412 0x13ca067c6e1058a 0xefc33e44478766)))))) (q (q (q (q (q (w 0x15743d680cf0b17 0x2c432e879b093e 0x11c16640cf84ea 0x7fa166c4430882) (w 0x13cc345455d8ada 0x16e61ce83a30adb 0x19fc32d86770b12 0x1a2428580ce8b13)) (q (w 0x9f417040cf8416 0x201420584d08417 0x170406745dd8d12 0x1c2427f40cf84ea) (w 0x178610086728b83 0x4aa1f1c10907c5 0x4241f3412b8206 0x566082815887cf))) (q (q (w 0x4b20adc10502b5 0x41c0d441038206 0x6a608381b8825b 0x54202ec05d00c1) (w 0x1424366406181fe 0x6e61f5841882a3 0xa0a20cc3ef0965 0x994161428384c6)) (q (w 0xb0613282c08587 0x107220dc3eb0835 0xfbc25a441d87d6 0x12c61f784b08967) (w 0x116208ec0fd0239 0x99c195445987da 0xc9e13383268657 0x53a194c2670651)))) (q (q (q (w 0x3f408f414f81fe 0x98e1318280823f 0xf6a140c10107b9 0x4041ef43db8202) (w 0xf7e353873287bb 0x1f7225ac50b0eb9 0x142436b460f877e 0x185e28787ae8c23)) (q (w 0x1fc2132c2650569 0x99c3e742b5877e 0x19761e0871c84cf 0xf52295c50f0a55) (w 0x147400043d58a1e 0x147e28f80008a3b 0x228cc5190001 0x14cc08640018a36))) (q (q (w 0x14ce29a810c8a37 0x43229ac5370219 0x14ec08645378a72 0x14e62b88270821b) (w 0xa82138c57504e1 0x186c27f42a18b02 0xa862ff82a089ff 0x15ea29dc6030b79)) (q (w 0x180c29f45718c06 0x146630285188a7f 0x14e2299c6050a65 0x17dc29a45398c0a) (w 0x15ce2fb85728a6b 0x22a1c5d90a85 0x176429b40018bb2 0x9c62ec82708a6f))))) (q (q (q (q (w 0x15fa298c5b10a61 0x16c428e45758b62 0x15de2d885768a3b 0x147a2a5c5610a95) (w 0x424006451f8ac2 0x416082800c8213 0x32083c1070019 0x18bc00645618cd6)) (q (w 0x36336800c8af7 0x452002c0050229 0x2c08a40098012 0x45613482808017) (w 0xf72140c26907b5 0xfa408a426984d2 0xa061f48280822b 0xf7a134c3e904d1))) (q (q (w 0x141c37a43db8786 0xad628282b487bb 0x1f821efc78d019d 0x334344457f862e) (w 0x16c613b82ec8b03 0x1212105c2b90415 0x11940b9810f085e 0x16f61f1849a885f)) (q (w 0x41e0048005020d 0x12722ecc21504b5 0x13422fbc3410116 0x1b3c2b145ff8d82) (w 0x177e2ef84748c07 0x181631e824b0ce1 0x15540e5461b8132 0x19ae01882668c5f)))) (q (q (q (w 0x19b624e83550941 0xb42353c23d0ce1 0xbc417686cd8082 0x1bd605d814e8daf) (w 0x1a143e585d30fa1 0x1bd428a47098d06 0xb6c2bb87210a8e 0xcc13f827902c6)) (q (w 0x10d421d83870716 0x174c2d482e305c2 0x19fc3e886eb0e0e 0x151e15c865b0cee) (w 0x13dc37ac17508c5 0x1d7611185208e3b 0x1e0e13f82790add 0x205a3d2c2930e61))) (q (q (w 0xf5c21a47a9862e 0x1f3e301825e8f5f 0x201a2a8c55104b9 0xc5c37747dd87ae) (w 0x2c00287308fcb 0xc5c24f47f18012 0x45c2034807833a 0x25407248218816)) (q (w 0x20960a586629047 0x1a0c342844d0c11 0x112c0c085508c13 0x154620f847d090a) (w 0x1a122efc44d0bbd 0xe4160482788fa 0xc5c1cb42c1886e 0x15ac12d4829816e)))))))) (q (q (q (q (q (q (q (w 0x7bc0f987f09057 0x180e301825a905b 0x104001829905e1 0x1b8a14cc60d05a2) (w 0x12441eb860d8dde 0x1fa437585e70c2a 0x11240b784668ddf 0x1a02418c441105f)) (q (w 0x112c23848338dc6 0x594331483589e6 0x139c37b8415082e 0x176c303847108ea) (w 0xb8c018838a906f 0x20ee2bb85ca9073 0x134241ec51f0b99 0xb323eec4910fba))) (q (q (w 0x17240dc483f88b6 0x1d143e548418a66 0x1d1625283d902a2 0x20ce13b827d1065) (w 0x1c2437183d90d01 0xacc174868307ce 0x210e34383930dc2 0xe443c8801f0e61)) (q (w 0x211e11980d4908b 0x212622a84530cc5 0x212e06580c90e61 0x13ca426c44d08e1) (w 0x213e261871d8e3a 0xe4a428c4c309e5 0xb1441848538566 0x128c252856c9063)))) (q (q (q (w 0x21560e084ca8adb 0x215e268840b08f9 0x1c4c2f486c10fb9 0x215427c47dd819a) (w 0x2c437a485589e6 0x12f41ce85b909ee 0xcc13346f584ea 0x10ec35a82e304fe)) (q (w 0x196c33f82b90a8e 0x16343f485d105f6 0x13c17345478dd6 0x45413d835e90b3) (w 0x43429d83170aee 0xf5c0f0851b0936 0x10e421a86750296 0x18c422586730466))) (q (q (w 0xe942dc87bb09ee 0x19dc33f839d0742 0x6e242dc6870cb6 0x126c2e483e307e2) (w 0xa7c17b83170a72 0x12f442d83cd070e 0x134409e8275068e 0x1b042d285d10e06)) (q (w 0x1fa437586d10e32 0x19fc34182b90e26 0x1a1c33e86790cee 0xbd42c4485b88d2) (w 0xf8424c8681028e 0x33c058868907ae 0x216c2c4c0b1059a 0x1a1c33e86790d12))))) (q (q (q (q (w 0x2ec3c1485b8cf6 0x67418b81ff06be 0x5341eb866d0936 0x83c21c843504ea) (w 0x1eec27b844b0ce6 0xe741d0834d0b72 0x128c32d86770cfe 0x58c22c47838572)) (q (w 0x17540b1c43b086a 0xbdc24d857307ae 0xf3418b831905f2 0x17443818783070e) (w 0x1bac29487190b4a 0xae427f87130fd2 0x11a434586770cfe 0x162434147838946))) (q (q (w 0x19e433d885b0f06 0x1626343868b0cfa 0x13e242dc5970651 0x20ca3f7c39d0fde) (w 0xd7c13e868107c2 0x1f72419c0cf062e 0x1d428f47dd8ada 0xae421c838b006e)) (q (w 0x99441c851e90bb 0x2174140849700ee 0x15e42df87dd0896 0xe741d0839f0aee) (w 0xf3413e827904fe 0x1634381835f06c2 0x1c642f485a50ba2 0xbec38987e90dd6)))) (q (q (q (w 0x196c33b867f0d0a 0x1f7633d831f0cf2 0xf323e1c2b90f85 0x1c0c1af838705be) (w 0x1fa437587190b4a 0x4c14148398e26 0xbec17186b50027 0x83c0af82008507)) (q (w 0x1eec27b810d0ce6 0x196c33f84a30952 0xe04248485f873a 0xae41c2828110be) (w 0x15dc2be85bf0506 0x103420b84150a72 0x19dc33f847108ea 0x14a417d839f0742))) (q (q (w 0x163438985e909fe 0xa0e36785db0dd6 0x1bcc20581170809 0x19d433981a109ae) (w 0x1c0412386710eb2 0xf64340863d0496 0xf9c15c844b086a 0x6e21c2c4890866)) (q (w 0x2186268885f827a 0xf6424588638da2 0x58c432c7130d82 0x14e42b985c90baa) (w 0x174415c87c3063a 0x68433841638fd2 0x10d22eac24b0ce6 0x116c34182b907b2)))))) (q (q (q (q (q (w 0xc7c41c48678896 0x21ae12d867490d3 0x13e4436c3b904e9 0x21c6159838690df) (w 0x33c1f083170882 0x21d618b836a90e7 0x1f7243bc7a70d09 0x1a14344828306ba)) (q (w 0xd6442a42838cf2 0x1224141844b0b72 0x1bd43434283873a 0x1a2c33c88770506) (w 0x1b042e883848507 0x13fc38987e90aaa 0x1a2c1c2c45b0d06 0x8d427a46f58d12))) (q (q (w 0x134407784a30c62 0x66c20587f10cea 0x120c23e8199032a 0xf3417a82fd0c3e) (w 0x1c4c3e087030d82 0x1e8a3eec68b0dd6 0x1bd43ee47a386ae 0x205c21a46f58d12)) (q (w 0xd4415c87e90ba2 0x2c43418275097a 0x21cc0a348178896 0x39413b885890ef) (w 0xe2418b80b706d6 0x21dc34182b90f86 0xf3431e82f5014a 0x1bac2d2858d0e06)))) (q (q (q (w 0x6543f840a58fd2 0x205c05248598332 0x205c3d1837d06f6 0x1a2c33c86f50d0e) (w 0x2152052c67d0506 0x12241c286f58f46 0x173c21a43858d12 0x189c1eb80f103ce)) (q (w 0x19d42c486c90936 0xd4427b820f0466 0x1a0c13a82b9097a 0x19e4344844b0162) (w 0x162634586870cfa 0x16242e7c7a304e9 0xe741d28631070a 0x19f433c8283014a))) (q (q (w 0x7ec1c540a58d16 0xbe417b816283f7 0x4e42694163879a 0x1392141c41708ee) (w 0xe8c3d34385889a 0x12a40f086d088ef 0x10540c18577021a 0xbec2388475082e)) (q (w 0xe7c1d087d10a4a 0xdfc16e80a48b13 0x16243fb481788ee 0x9cc24488550896) (w 0x1bac3818809102e 0x1a2c3d3839d05f6 0x19dc32d868908ee 0x108420144778cfe))))) (q (q (q (q (w 0x116c3ee45898516 0x102c3be47dd8d16 0x1f7425284d109ca 0x1fa438f87130d82) (w 0x1bac38183cd05ea 0x4f4228810c8fbb 0x134427284e90362 0xc7425287bf0aee)) (q (w 0x1f7434187c302c6 0x1c7c1e682f905ee 0x1c4c3f487030d82 0x196c33b867f0dd6) (w 0x58e23b86850d12 0x3dc07c875f0c4d 0xf4c17a82fd0c3e 0x1a042c480a501ce))) (q (q (w 0xb7422d886707ce 0x1c0c345848906fe 0x215218ec6890dd6 0x1f76052875f84e6) (w 0x1f7240bc68b01ce 0xf4c17e861f01ee 0x1f7634582dd102e 0x1f5624187d50fbd)) (q (w 0xf4c17a82fd0c3e 0xc743ee8627103a 0x1bac381848906fe 0x2174341431d8d12) (w 0x196c33b844b08b6 0x3dc3ea86268fbb 0xf4c17a82fd0c3e 0x1f743af80a501ce)))) (q (q (q (w 0xd7c13f82790af2 0xc7433d831f06c2 0x1c0c2b586c10ba2 0x1c4c3f486150b52) (w 0x19dc33f86eb09fe 0x1a24244837f05ba 0x18c41cf83a1073a 0x58c1d1868b074a)) (q (w 0x100a07bc4770d0a 0xc761f081638516 0x162223bc2b90d05 0x1ec194475f87c2) (w 0xa9c151847c8653 0x120c156847e8fab 0x1f7e3af80b08fbb 0xca63078329070d))) (q (q (w 0x4e171801305c1 0x19d440bc19b0909 0x104c086822310bb 0x9a416f83f50816) (w 0x187c2c985bf0652 0xbdc17e82710aee 0xf3425784ad05ea 0x1c7c38184e509d6)) (q (w 0x1fa437585c30b4a 0x1a2c340829b0e26 0x10cc22d87df0162 0x1a1c32d86770cfe) (w 0x9d2194c44b06ba 0xdcc3134867868e 0x216c433881d10f3 0xf3403d82f905ee))))))) (q (q (q (q (q (q (w 0x1f042d287030712 0xae43e187e90dd6 0x19dc33f83290d06 0xbd443b432986ba) (w 0x1bac2d28703079a 0x1a1c34483290fd2 0x21de3d3868501ee 0xf3417a82af08f9)) (q (w 0xca443b86eb0e06 0x1a2407b87a70d0a 0x216c1a5885690ef 0x1ec17a82f905ee) (w 0x16943818389079a 0x1c4c3f486eb0d82 0x21dc34182b90f86 0x19dc33f835d0652))) (q (q (w 0x1e9c34280f70d12 0x1f0e1f0881a8653 0x14541c4803105cd 0xd8c1fd801504ca) (w 0x15dc39085bf04d2 0x163438183cd05ee 0x1bac38c85c30b4a 0xc6419087130fd2)) (q (w 0x1a04132c27d1072 0x9cc14d87c304d3 0x19fc219845b0162 0x3dc343865b0cee) (w 0x20e418b87a70d0a 0xb9a42bc3290cf6 0x216e13f83630022 0xdc17c82f704ce)))) (q (q (q (w 0x1c0c1c48439079a 0x1c642d285d10b1a 0xae438987e90dd6 0x19fc22588570d06) (w 0xca433d88390cb6 0x9941f0868090af 0x10cc067829b059a 0xb7432d86770cfe)) (q (w 0x20e418b868706fe 0x10ec13e811484cb 0xc401b887785ce 0x1c842df885b0a2a) (w 0xf3417c82f70aee 0x17442c687030712 0x1fa437587190b4a 0x99434182b90e26))) (q (q (w 0x20e4190831910ae 0x19dc33f83290cf6 0x1a0a132c0f70cb6 0xf8422043218d8e) (w 0x1a0c18e80b08653 0x14e42be80130572 0x112c238840b082a 0x1a041ae86770cfe)) (q (w 0xb361f082cc863b 0xc74009847705ba 0xd741bf86890d02 0x14e42be868505f6) (w 0x106218ec6770cfe 0x54423bc4d70366 0x9c42f8831d081a 0x149440480a50536))))) (q (q (q (q (w 0x1f44360858d0e06 0x1a1417d87130dd6 0x1a2416e86770cfe 0xe8c1cf83a106fe) (w 0xc7607b868704ca 0xd642bec32f0935 0x10d41eb858904ea 0x112c3ef86830572)) (q (w 0x202609184068fbf 0x9d421187590516 0x128c25e87f10da2 0x16e411b8233046a) (w 0x1fa42e887df09f2 0x1a2c1d28631073a 0x3dc34386890746 0x15f2145c265063a))) (q (q (w 0x11dc268457d897a 0x6dc119886a88ef 0x1b44251841909ee 0x6de27f856b0d16) (w 0x1f7e33a81e710f1 0x66c42bc23304c1 0x6dc0e887df01f2 0xb8417e83cb0c3e)) (q (w 0x9c42f8847707e6 0x10d42be82750536 0x116c34183e30572 0x1a1c33b867f0896) (w 0x18c41cf83a1073a 0x1b041d1868b074a 0x16343f485d10e26 0x29207cc6810dd6)))) (q (q (q (w 0x29634480e70fbe 0xf4c12e82f50ea5 0x1b44268840b014a 0x83c11984a30cea) (w 0x1c0c07c84f90b72 0x1c4c375856b0d82 0xb7418e828b09fe 0x18c41ce837f0d12)) (q (w 0x9941d1868b074a 0xe0435a40a581ee 0x151c19040f986be 0x16fc3438681022a) (w 0x9f433b867f0aee 0x9c42f884770816 0x163407c827704f2 0x1c4c37587190d82))) (q (q (w 0xe8c1d086770cfe 0x1e0c2ee41b7873e 0x4542df85770536 0x1a0c15c843507ae) (w 0x19dc33f844b08b6 0x1a2c1cf83a105ba 0x1a1434086870746 0x994052867b036e)) (q (w 0x1c4c360868901ee 0x2022145c7e90ba2 0x9d421187590faa 0x128c25e87f10da2) (w 0x16e411b8233046a 0x18c41ce828b09f2 0xe8c3458687074a 0x19ec0db86850d02)))))) (q (q (q (q (q (w 0x1a2407b8265014a 0x116c21c86828517 0x83c2f0431d8896 0xcc18e84f90fde) (w 0xb8417382f904ce 0xd7c1c0838310b6 0x14a438c85d10b1a 0x13fc38987e90dd6)) (q (w 0x6dc342828b04fa 0x196c33f80a50cf6 0x1a2c1d0839d0d12 0x29607b82650746) (w 0xb7407bc45b059d 0x3c0e3811c836f 0xb941fc84d7026a 0x9c417c84110542))) (q (q (w 0x170c33b867f0a86 0x88c3fb400f8d82 0x10440d88577021a 0x1efc26884e7027a) (w 0x3c2c9832b094a 0x112c0db868b0756 0x19f432d86770cfe 0x1fa438f86c1073a)) (q (w 0xd2418b86eb0b1a 0x1c641af836300f2 0xb8208ec27d0e26 0xc4a09ac2d905aa) (w 0x9cc23e847f10b2 0x704268840b10aa 0x1a2427c84f30946 0xd4028851e838f)))) (q (q (q (w 0xc4417282e10c3e 0x196c33b847d05ea 0xfc417a814680a3 0xd4008851e84cb) (w 0x992008c2e505c2 0xd7c03c801100a2 0x196c33d827d06c6 0x102c20885790cee)) (q (w 0x71c34584a509a2 0x3c2c9832b0912 0xd2403c811d026a 0x1b042c6835f06c6) (w 0x9f438986eb0e32 0x1a2416e86770cfe 0x3e33d839d014a 0x42c09e84190da1))) (q (q (w 0x17242f984770372 0x1c4c36085390aee 0xb7c3d7840280a3 0xd7c085c42104ee) (w 0x1441a3834904ea 0x1a0423486770cfe 0x1fa42e887130e32 0x8840f2810c823b)) (q (w 0x1fc412e825f0356 0x6040cd81990cea 0x10da110c65b0cfe 0x62c0af81fd091a) (w 0x19cc33a825d03ca 0x13dc1078229045e 0x134426b87f10946 0x884242840b0846))))) (q (q (q (q (w 0x15dc2a485ad0762 0x19dc33f85390ae6 0x137c30f8469073a 0x108413b84028443) (w 0xd1c1a4827506be 0x12241f3822104cb 0x118422d8683023a 0x14a42b5868109be)) (q (w 0x1c4c360871909fe 0xbd422587e90ba2 0x1f0c3f286c6823b 0x88613984210fae) (w 0xd7c1b180790655 0x1a0c21a82df0517 0x1a1c08a82210162 0x88617a844b0d02))) (q (q (w 0x88425288610f7d 0x1c842e485bf0b22 0x1a2c1d385390aee 0xbdc17e83cb023a) (w 0x1a2433b867f05f2 0x3c234867b014a 0x174438986c10e32 0xccc0db411d8fd2)) (q (w 0x19fc028829b04ea 0x1a1c26f84690cee 0x88604d8604836f 0x172c21a82bd0a3a) (w 0x4f420181b907ae 0x1344210801704ee 0x9d41b0835f0da2 0xd1c1368349069a)))) (q (q (q (w 0xe7432d8677036e 0x1b0438c868108d2 0x112c3f485d10e26 0x1fda0dbc45b0d06) (w 0xc8c00841b981de 0x15cc13c835f06c6 0x9b61d885ad0b5e 0x6dc24483e704ca)) (q (w 0x19f432d86770cfe 0x163438987190d02 0xf4c0dc845b09be 0x11da0dbc6eb0e06) (w 0x14ec20185ef0816 0x9961eb8681022a 0xa86191883d10c9 0xc8631e80c301c9))) (q (q (w 0x9941508361012a 0x10d413b804f0066 0x4d4171885b063a 0x6dc135826f05aa) (w 0x116c34181b90c62 0x19f432d867709be 0x1c4c360871908d2 0x112c2c687e90ba2)) (q (w 0x1bac38183d301ce 0xcac00885948067 0x1e61af836300f2 0xf8434188530869) (w 0x1c4c36083170f8e 0x1a1c33e87e90ba2 0x108436341b784ee 0xaf421a426b8162))))))))) (q (q (q (q (q (q (q (q (w 0x88428f826b0d06 0x16fc08a81b706c2 0x9e413f85770af2 0x19fc343807904ee) (w 0x1c64340865b0cee 0x16343f485d10e26 0x139a150c44b0dd6 0xe9c15084a50ffa)) (q (w 0x474019868b0756 0x19ec1ce80a50d12 0x112c3f4871f001e 0x9ac21a86828067) (w 0x454145827705be 0x15dc39085bf0b22 0x1a0433b867f05f2 0x1e208ec6870896))) (q (q (w 0x972135c2f904f2 0x66c268867509c6 0x11f4241840b0302 0xbd417e83cb0c3e) (w 0x1c4c36084ff0ad6 0x1c4c36088628543 0x39c02783208657 0x30c1cc4321812a)) (q (w 0xaf4110851e87f3 0xb8c15983290d06 0x13840db83610642 0x9fc15083d30656) (w 0xebc08a828b0c62 0x1442e485bf0b22 0x14e42bb85790e42 0x1a04234839d0cfe)))) (q (q (q (w 0x9ac33e86870e06 0x1c4c38c86eb0b1a 0xd82150c6770cb6 0x9dc1908265036e) (w 0x4d431883d305c6 0xeb416d82d905aa 0xe7433e82a10756 0x1c4c36087190d02)) (q (w 0x6de37587030b1a 0xa8629c85c90655 0xf4c1b1832105c9 0x18c415082f904f2) (w 0x1a2c1d783ab094a 0x19fc0db8489038e 0x19f434482dd0cee 0x11a433d839d014a))) (q (q (w 0x1c4c3608719001e 0xcc37587030b1a 0x101c09f87f0836f 0x102c23f8237046a) (w 0xd7c26884f904ee 0xd241a686310d16 0xcc0db83a9074e 0x1a2438987190d82)) (q (w 0x3c340867b073a 0x108c3ea86c6801f 0x70425e87f104ea 0x13e4279872302da) (w 0x165c145403388b6 0x33c14d8270836f 0xd7c14583170b26 0x70634386770cfe))))) (q (q (q (q (w 0x106613a8333019d 0x18f4271c0c3072d 0x134442f84d48a87 0x164e35386748a8f) (w 0x151e29c85c90a8d 0x139a042c0850e61 0x43422a847502ca 0x16fc1408493035a)) (q (w 0xa0c26884150aee 0x1b042f484a50f7e 0x14943f4871f0e26 0x138426841ad8fa2) (w 0x9dc363428388e2 0x10cc0d686870382 0x1c6432d86770cfe 0x89a22ac6810e26))) (q (q (w 0x20dc12b81b102ca 0x89e25287bf09ce 0x57c08686f7029d 0x4543848437057a) (w 0x1a0c2268475044e 0x196c33b867f08aa 0x1fa438f85d10d9e 0x16fc34287d10a4a)) (q (w 0x15dc2a2855f081a 0x102c20b84150ae6 0xebc1d583a70506 0x1c4c36086770cfe) (w 0x1c0c1e987d10a4a 0x53e34282fb0dd6 0x60412b88570ce9 0x115616d828388ea)))) (q (q (q (w 0x7440dc863104da 0xbec32d86770cfe 0x9b22cac68b01ce 0x196c33b867f0372) (w 0x117c11a87f084db 0x165e251856d09ee 0x165a2d7c0c50e61 0x72c33884070246)) (q (w 0x9dc1908361091e 0xb5409a863105c6 0x102c136839d075a 0x19f42ca86d109ae) (w 0x1b0438c84ff0aaa 0x1f44292858d0e26 0xbec375870307a6 0xabc20141358d16))) (q (q (w 0x1e41f082771066 0x196c33b81350d0e 0x1bac2c687130e32 0x3c0a7868505f6) (w 0x4d605286890cf6 0x10d4190848b06c1 0xb6c16a863105c6 0x1654368826d075a)) (q (w 0x174438987190cfa 0x1f44292858d0fd2 0xbec375870307a6 0x15cc2d683b084db) (w 0xb541328434875b 0x19fc0dc83ad05b6 0x9ac03c82770cee 0x1a0409a868304da)))))) (q (q (q (q (q (w 0x1b0438c865b0cee 0x16343f485d10e26 0xbec375870307a6 0x19ec007814f0d0a) (w 0x1e209ac0a50d12 0x5442e2835f0916 0x19dc09a83f104fa 0x19ec05286890cb6)) (q (w 0x1c4c360871905f6 0x3c34286eb0b1a 0x12441eb8402826b 0x18f44258398829f) (w 0x1c0420387590252 0xc8420582e30566 0x33436884d104ee 0xd34318835f06c2))) (q (q (w 0xf4c09a83a90692 0x1c64360858d0e06 0x1a1417d87130dd6 0x19f4344867b001e) (w 0xc9a007c39d014a 0x1f6249849100fa 0x4d619c875f019d 0x1cc414a8021080d)) (q (w 0xe4c1cb82cb018a 0x31c39842658e96 0x9b61c983990676 0x9941f38403052a) (w 0x102c14e82e10566 0xa84268829b05f2 0x19dc33f8489094a 0x1bac2c687130d82)))) (q (q (q (w 0xb3a132c3f108d2 0x9943438339026a 0x3c1ce868905ba 0xe9c1d580a50cfa) (w 0x97209ac3af0c62 0x43411184e702ce 0xf2c30f885d03c2 0x196c33f82f505fa)) (q (w 0xb8401a82c282cf 0xfcc1ec803585ca 0x16142c8816700fa 0x10442b985770e42) (w 0x1294268840b0826 0x15ac33b867f0f7e 0x1c4c36085e909fe 0x1bac2c687e90e3e))) (q (q (w 0x189a03ec3a70756 0xce42a141678d92 0x88e1d78631073a 0xbec150807d0d09) (w 0xeac33b867f05f2 0x1a02132c4a5074e 0xd74344813500fa 0x19f400782230d0e)) (q (w 0x89c23a407d814a 0x6b42b9844d0abe 0x1f43428151082a 0x1294268826507a6) (w 0xeac1d382230d0e 0x196c33b867f075e 0xd74052867d0d12 0x1c4c36086cf001e))))) (q (q (q (q (w 0x1bac38187e90e3e 0x9a03ec7d10a4a 0x2ac02a828d0056 0xfec08b863d1096) (w 0xf4c17e82df0c3e 0xadc1cc83ad0372 0x124421a84a70566 0xa6c2c4868107b2)) (q (w 0xb3c18b832d04ea 0x112c22d868307ce 0xb7433b867f038e 0x170c007839d0d12) (w 0x174438986c10bd2 0x1a2c37587030fd2 0x1224052867d00fa 0x18c422a83ac8057))) (q (q (w 0x13440e884150372 0x1b0433b867f0da2 0x1a2c3e885250e26 0x1bac38183d301ce) (w 0x10342ba8012826b 0xb5433a8183021a 0x6e431883ad0466 0x11c423a8417082a)) (q (w 0x12a42b684f70896 0x19dc33f81350946 0x14942c6839d0cb6 0xbec1e9868b0fa2) (w 0xa0a009c6eb0e06 0x215431881d10896 0x4c1a383a90eaa 0x1a1417d83d301ce)))) (q (q (q (w 0xe7434484890056 0x1c4c360800f06ba 0x1f4429286eb0e06 0x4e052807d0d16) (w 0xae20586fb059d 0x19fc2bb85f308ee 0x1a2c33e839d0cee 0xd3401584d0826b)) (q (w 0xbec17b8685026a 0x1a2416e82f505f2 0x1a1c19c868b073a 0x2ac31e402b8cfa) (w 0x9dc3a7836a826b 0xacc022802b05c2 0x1a1c19c8393072e 0x1b042c6807d0026))) (q (q (w 0x3c1ce87130dd6 0x982007c0a50cfa 0x4e10786750336 0x129427487d903a2) (w 0x8b4339402b8f7e 0x128c28f84f7029a 0x19dc33f85470af2 0x10840a740458cb6)) (q (w 0x1141a384a704ea 0xb7c34084390442 0xd8413b827d04fe 0xb3c318831706be) (w 0x112c22d86830372 0x187c015868b038e 0xf3417c82f705fa 0x174438f870301ce))))))) (q (q (q (q (q (q (w 0x1f0438c85e90d82 0xb7438987e90dd6 0x19ec052867d0d12 0x122400787a70d0a) (w 0xedc0dc8630808b 0x187c015868b00fb 0x1c0c07383cd05fa 0x1bac3e086c10e3e)) (q (w 0x1a2402287130fd2 0x1e9c34280a50cfa 0xa6c420402b801e 0x17740b481b1027a) (w 0x139427484d109aa 0x1a04344865b0cfe 0x1b1c2108418808b 0x9dc25681c0829f))) (q (q (w 0x1a241f0814f008a 0x1a04343867b0cfa 0x6c429040458d0a 0x134409e85cd08a2) (w 0x1b4419584e509d2 0x1fa438f87130d82 0x135c0f28674827b 0x11f4241840b0336)) (q (w 0xb7c21a8451021a 0x16fc2c881150516 0x12b408e85770e42 0x114341813d095e) (w 0xb7432d86770cfe 0x1a1433d80a50d12 0x1b0438c802b0f4e 0x1fa438f85d10e26)))) (q (q (q (w 0x187c17b82f905ea 0x1bac38183cd05fa 0x9540094045801e 0x1c7c36884e903a2) (w 0x6da009c0e70fd2 0x11413e8013095a 0x29434486770cfe 0xac3d386850cf6)) (q (w 0xbe438987190f82 0xf3417e861f05ee 0x4e00786eb0e06 0x205c022c7f30eb1) (w 0x1b0436884d10816 0x112c085413d8e26 0xd2c279835f04ea 0xd1c341813d0946))) (q (q (w 0x19fc34080510066 0x1c4c38c86870cee 0xbe417a87e90ba2 0xf3417e861f05ee) (w 0x1a1434586eb0e06 0x214c17340338f4e 0xc5c0dc86310642 0xcc13e835f06c6)) (q (w 0x163438987190f82 0x4c345807d0dd6 0x1a2433d802b0f82 0x4e00780a50cfa) (w 0xef2015c81d02cd 0x1f02019c78f018e 0x13b423e40518056 0x4c007805080fb))))) (q (q (q (q (w 0x4e41585ba801f 0x2963e18273019d 0x33c16582730065 0x12941c240338672) (w 0x42e0778630818f 0x4f61f0882f0651 0x28c061805501c9 0x3cc31386310c3e)) (q (w 0x18f4073881d01de 0x101202ac7010cea 0x1bea0a7c409054e 0x97a0a8c2ab055e) (w 0x2241a141678ac6 0xabc3eb41698732 0x127c05b8716835b 0x85c39741c7872e))) (q (q (w 0x89e15286c68443 0x189c0ef81e70b25 0x8b613e835e83cf 0x962130c31706bd) (w 0x12b442481e5030a 0x99627584e9095e 0x1f5a13fc45308e1 0x1db412d42838842)) (q (w 0xfe4318428b8da2 0x201423e83af087a 0x9d2146c41f0aa2 0xa86007829586ee) (w 0x1c0433a87fd0519 0xc5c271428d8c7a 0x1c641d7835f0c62 0xade13e87130f82)))) (q (q (q (w 0x92c1e987ab0025 0x1c0417a86750ffa 0xa8415b8681051a 0x3c1ae863d05ba) (w 0x68404c85168027 0x19c43d586270ac6 0x1ff4125837904ba 0x1a2c31e87010cea)) (q (w 0x10a424281810d0e 0x1a2c00982ab001e 0xf4a009c63d102a 0xbec36a428d8e06) (w 0x4c15bc6850543 0xa561bc82948027 0x3c161c81d0c4e 0x394051808485ab))) (q (q (w 0xacc16582e3009e 0x189c06183970732 0x39c07780f10c62 0x4a051c7f7010b) (w 0xde413a401385aa 0x3bc3138631076a 0xb563808675103a 0x3a16fc3b504e9)) (q (w 0xb561ce87c105aa 0x151403040138026 0x74c0af80618a6a 0x96c12e80370272) (w 0x15642b581fd03fe 0x19c40d087e909fe 0x1ff4123824b0ce6 0x196c33f87010cea)))))) (q (q (q (q (q (w 0x1a2c219863d0d0e 0xb8c40e880e85c7 0x1b4c1e842e3801e 0x4c171867a85cb) (w 0x11f426186b68027 0xb8e22d876f083e 0x171a17ec00f056e 0x10a43ee87c90302)) (q (w 0x83c0b682750fe2 0x13e422184c3098a 0x7fa190c45b0ede 0x19cc33881a1042a) (w 0x904123824b0cea 0x15ac19087e2864f 0xf9437584ff0e06 0x21217ec00f05fa))) (q (q (w 0xb8c34282fb0b82 0x3c31e87010cea 0x6e43f68158810b 0x110422182cb02da) (w 0x28a0b6c45b09f2 0x1c1c0b6868505f6 0xbf404283e50fa2 0x1bea042c67d0c7a)) (q (w 0xbd417d86850852 0x28c0dc83d08147 0xedc31886eb0e06 0x4c042839d0ee6) (w 0x11fa009c67d001e 0x43c09f808588ca 0x101412580250256 0x106a0b6c41f0806)))) (q (q (q (w 0x5b415b42e39076 0x20a424b42b7801e 0x19cc33881a103fe 0x18f43fe82470496) (w 0x1244270843485fb 0xe5c1cc83170566 0xc861d786310186 0x1fa42f4855905f9)) (q (w 0xcae34083d90e26 0x1a0c31e867d056e 0x4c1f386870d16 0x1a140b6832a856f) (w 0x1a0c31e800f05f6 0x95c0e443438d16 0x19d4338848d022e 0x92c17e840509ce))) (q (q (w 0x102c31e87fd0482 0x1c7c292847108ea 0x1f4429185e90ab2 0xbf622687130fd2) (w 0x5b4341835d8d0a 0xd0c345863d001e 0xadc34586830656 0x4c1f3867d0d0e)) (q (w 0xcae012812a856f 0x1014201824b0e72 0xc5c1674343883e 0x91c2ea4385892e) (w 0xc5c159876a8753 0xe121d8c3970732 0xf6438985e90752 0xbec34283430d02))))) (q (q (q (q (w 0x3c34182dd05ea 0x101419584028687 0x1a1c1a186d48657 0x13721a1c67d07ce) (w 0x1fc4231842b03ea 0x13dc279823502ea 0x18c418b84950946 0x212c31380ef072e)) (q (w 0x15440e83a90cea 0x1c4c2f4863d0482 0xadc1a18687001e 0xb54009867d0c7a) (w 0xdb413a40138cfa 0xb560e884dc856f 0xada1a1c42904e9 0x10c0ac42b786e2))) (q (q (w 0xe1621284028087 0xf320b1c42502c5 0xa9440243b5874e 0x83402143f98806) (w 0x5a60b483928087 0x83622f873f09f1 0xe6410680430891 0x83610b825a8087)) (q (w 0xe5a171c13b05c5 0x85c12e4413818a 0x102c26c88348837 0x13140f484dc88a7) (w 0xd261a4857883d3 0x13da22ac2b70cf5 0x19c2245c4c50452 0x7ac33a86270f9a)))) (q (q (q (w 0x123e3f8882d03ea 0x138e238840b0805 0x117c28bc23709f1 0x14d626287f08a47) (w 0x7d431380990ce1 0x8dc3f8454583d6 0xc9428f4551846a 0x15e433981fb029a)) (q (w 0x19fc1d0839f0fde 0x112c21d865b0cee 0x21a422a41fb886a 0x4c1d18687001e) (w 0x18c42a884f6864b 0x18c222ac39d074a 0x148e1ce83a50a46 0x18c42afc55109f5))) (q (q (w 0x11c41ce83a50896 0x1a142ed82fb0f4e 0x136420f84270d9e 0xc9434580130816) (w 0x1bec3424573801e 0x1b522bac2f505f6 0x3c1ba8627103a 0x2f42b745758aea)) (q (w 0xe2c03a809d04f2 0x18542d4836106be 0xe841cf84970bd6 0xfe418f886907ae) (w 0x19c433985750cf6 0x18f412583a9048e 0xb7432d86770cfe 0xc9434586870026)))))))) (q (q (q (q (q (q (w 0xadc00740758ae6 0x15cc16e83f884f3 0x121203ac07507ce 0x9e403a458585ea) (w 0x125c2f387e880eb 0x19ec1fc831f07ae 0x1a0c31e83a90aea 0x4c16e80750572)) (q (w 0x15cc192868b0d0e 0x8b618f822c80eb 0x185411682790cf5 0x4c03a86810dd6) (w 0xd9406740138d0e 0x1b1c1f082a507f2 0x109405882cc80eb 0xb363b9880c845b))) (q (q (w 0x65424343258162 0x15ce155828286cb 0x18c42f181b90519 0x1a142a882fb08a6) (w 0xad2146c41f084e 0x3c1ba8627103a 0xbe417b866a88a7 0xf3442d860f05ce)) (q (w 0x18542d4827d0572 0x1a0434185b30b1a 0x107c06786cf0dd6 0x3c32d867f055e) (w 0xc5c3d386850026 0xe8c229867b1072 0x1d414d82688aeb 0x19dc33f8433019e)))) (q (q (q (w 0x4c24482dd0cb6 0x21da134c839062e 0x15dc01b80310b7e 0x183c17c82f704ce) (w 0x16a42e883cd10b6 0x1fa42d9858d0c2a 0x1a0c15c86cf0dd6 0x20e418c857504d2)) (q (w 0x19fc1d184530cf6 0x4c244865b0cee 0x99e20c867c8063 0x126a229c2fb1099) (w 0x1a041f1827d04c2 0x18542298685083e 0x1a0c36786eb0bb6 0x102c15784d904ce))) (q (q (w 0x19ec0098031001e 0xe9c03c426184f2 0x1bac3d3858d0c2a 0x189a133c2fb04fa) (w 0xc5c06783790c36 0x9f430c835f06c6 0x3c16e80750d02 0x98413c867b0026)) (q (w 0xeac13582e28aeb 0x99c3d383b508ea 0x16cc17d844d08a6 0x18542c686cf0bb6) (w 0x15409542678dd6 0x189c26e81ed03ea 0x101c167881d0932 0xed41ce807904ee))))) (q (q (q (q (w 0x196c33b83cd07a6 0x7b633e848905ba 0xbdc23e88670239 0x15cc1fc81ed05ea) (w 0x19ec24482dd0d02 0xed403c411d8d16 0x181c3be84e483db 0x6da135c2f50d9e)) (q (w 0xbe417b826b074e 0xc5c24d84a303da 0xfc413e83e306be 0x17441338685023a) (w 0x1fa42d9858d0c2a 0x15d434186cf0dd6 0xc413c867b04c2 0x196c33b867f0d16))) (q (q (w 0x3c0098489099e 0xf5c36d83f48063 0x22c1af849d0b3a 0xc5c1a8834104fa) (w 0xabc11680cf0d02 0x19ec25b82dd0816 0x163430a80f8823b 0x1a0413e86eb04d2)) (q (w 0xc41bf811d00ea 0x19ec16e8013001e 0x1dbc34240f984f2 0x47413480f9073a) (w 0x4c018800f096e 0x3e61bf82790cf6 0x1e42c3826f0069 0x25c392871b0022)))) (q (q (q (w 0x461e6865d0b66 0x13dc22f81bf091d 0x9f4008839d101a 0x189c26e80750d02) (w 0xc941bc82af0146 0x9e433d80f90cfa 0xb7432d86770866 0xc400784b70912)) (q (w 0xb0c3e040118026 0xd8203ac00f006b 0x1c5438d81cb100e 0x19c4078825b0ac6) (w 0x7d42a281eb0c4e 0x6fc41687f10cea 0x5d414684dd03a2 0xe7440684f7041e))) (q (q (w 0xadc33d84b700ea 0x1d600780130062 0xf8c13e857f0935 0xadc33d80750d02) (w 0x4c01884b70022 0x118427a400f801e 0x4e2fb849a8023 0x16c2018c3e102c5)) (q (w 0x38431e40758566 0xd7c18b839b012f 0x28e1e785b30e36 0x1e1207cc28f0805) (w 0xd44370411d8072 0x6de3ca84f282c7 0xd7c1c382f500e9 0x16cc30a85a9079a)))))) (q (q (q (q (q (w 0x3c33c86cf0dd6 0x18f20f5c31f00eb 0x212c31e41ed80ba 0xd7c18b839b045b) (w 0x986176801f04ee 0x1522133c16f02b1 0x1cc20c5c18b0a66 0x12ca134c05700a6)) (q (w 0xa042488497035e 0x9c42bb85f10b7e 0xd6c1aa86e0835f 0x73e0e7812a84d7) (w 0x5a41c9833504d1 0x213c13a416985de 0x1dcc428827484df 0xd7c00b826284f3))) (q (q (w 0x38c31e426386c2 0x1f04015867a851b 0xb0e33e868703d6 0x112401fc03f05dd) (w 0xf5c2f242dd8592 0xf3437183170b66 0xbd415587951086 0x19e4066828f0e22)) (q (w 0x1a2434384a5001e 0xb8e0078679058a 0xaac3ca878d0dc1 0xa143b9804285ef) (w 0xb1438882ed07ca 0x19e4171868b05ee 0xd5c0b142e3801e 0xbde40f87f682c7)))) (q (q (q (w 0xbb417782770146 0x28e33d800f0cf2 0x3c33c82c50ffe 0xb0c01a82e305f3) (w 0x58c36486c485c7 0x3c33c82c50e22 0x1a2c252860a85f7 0xf94220844b08b6)) (q (w 0x1a1c01a868905f6 0x3c33c82c3058a 0xb0e16182f905c6 0xb8e370833b03d9) (w 0xe6417cc0891089 0x1bb217dc2c50dc2 0xc5c044835f03da 0xc9616286e10732))) (q (q (w 0xa3c38886cd05e1 0x3c33c82c30683 0x12943d1868a86f3 0x3e420583b589a2) (w 0x16d4360800f0cf2 0xbd43438689079a 0xa3c371827508f2 0x3e41bc82ad006a)) (q (w 0x3c33c82c307ce 0xcb405487da86f3 0x7413a87310256 0x1c4417882af058e) (w 0x9d2229c141051e 0x16d423c86c1076a 0xbd415683cd0dc6 0x1024205837908a6))))) (q (q (q (w 0xd4344828f01f2 0x19e416183e70d0e 0x7ac33e4379801e 0x1a1c33d80a303d7) (w 0x207c35d812a8147 0x100c1788141003a 0x31408543b58812 0xc5c38083970cea)) (q (w 0xa1c1af87310ee6 0x1a2c1da82770526 0x1bac3038615018e 0x1a0c34287c10d9e) (w 0x31e0f5800f0cf2 0x50400e87f30255 0x102420182f10217 0x13a2247c00f0cf2))) (q (w 0x13442fd871f0ffa 0x1a2c3eb84a50816 0x1516064863c89d3 0xcd42748773072e) (w 0xa4c143873104ea 0x28c16380c7091e 0x19ec0f5800f0cf2 0x51c68707ce)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(2,98967590600839),(4,98967590600843),(5,98967590600851),(6,1116972981198831736),(7,95666102321231),(8,1139544862318100653),(9,9003105606939157643476),(15,114363102478471),(16,118211594215559),(21,14429831201),(23,109412682498185),(24,9187573052624927908041),(25,623995230714338377843613221003),(26,1121491973317574748),(31,936862535503929483),(33,76473229078274415552708782),(34,105564794200121),(40,968369585986977884),(42,120408201289761),(46,113810124980367),(48,262473513392650549699564290058),(50,1058466323049865370),(58,52592995943108187360256082),(60,3813882065134348640283093646355903765662941218),(62,9335156015712461103312),(66,9298244509318241452204),(75,11678212239),(81,40213893528333943002043668269724581980),(82,76171477315286115515252910),(88,1094505017351143598),(102,72544035462848368903880798),(103,1094503916161794222),(123,76473450488742895968469198),(124,1044962122311327951),(129,1035927981128999046),(130,94018043199622),(131,810746350761476242),(132,124804368777350),(133,128104782946447),(134,14905419600110310195234),(138,194621209362531),(142,2028463814962558657141726528421931),(143,1324114368224616454),(144,1085494517078286505),(149,819750800968704134),(150,837769598330101906),(154,118209178165383),(158,9298253519816232853706),(163,9150670557827942711496),(167,127008761258150),(168,139104396075209),(172,837765199746654346),(173,1053944578930204810),(177,129207314849999),(179,15200693613226860347424),(180,4908887883897574577143220933083281),(182,623997044324487282064853680287),(197,277328793864097631546246447120),(212,837771247731761298),(214,1135039612953690313),(215,4125806661722910743014263376529046391998709826),(219,139104597410001),(220,11677212701),(224,56829263616899603234751989685663924294),(227,777500098112323837167787278395),(231,833261599850815622),(243,95667713155129),(244,1139547610493149365),(246,113811131613327),(253,276899940508884174517193856664947793233092460054904838),(261,826976288808761382545797021775),(262,96718788498638895130804256),(270,1532078),(272,38690238337060664039047200),(273,8966104026350414176349),(275,1094503917638443209),(278,120408201453702),(304,846817183234601899826707415127),(305,846849518089057877544720253000),(306,34714232180086052712446159812967899255549509206050),(307,1067455377946534026),(308,932340790176391311),(309,1103511116020621519),(310,66499000721093871629738118),(311,9335174029561348980936),(312,14794739153262386675778),(316,1139547610761879752),(319,111225898334040836526440525),(320,194620672491619),(321,9298244509318174605513),(325,6490997537324055928356929943306272),(326,11678179471),(330,2039961),(332,70730646931632093585334472),(336,576522881019273248),(340,1121528813870252208),(346,8389353504),(347,2040023),(349,1139544860908822701),(352,7343049349592778218679346689310795),(353,8929282573253957369948),(358,9335174031210750632136),(359,1053963273782313166),(362,136905574121529),(366,1058470171206344843),(367,121510733349021),(369,71032509456158426003783823),(370,576512435524599840),(379,113811131588641),(380,8080624278169261031579),(381,8670960626971994349742),(382,21102950172657218878247374696919375796262782238753),(394,120410819150026),(398,109417121813123051345756202),(400,503678055072470576503757586962286996373597),(402,846822019380656262056742994007),(403,11585338992043653046298),(404,1094504467595583690),(405,8560329705972183711912),(416,8634116677871190278351),(417,136905372803284),(420,123314123368387317909225538),(430,21925100603685791968719121047225802832530335465505),(434,8892393620597372199057),(436,7933050325029493072014),(444,73148535450816704869548124),(450,1121523315976511686),(468,95668182868019),(470,2515266406971510306941989988876316),(472,7505387898412236316570225952514146),(474,69823804947928686792130593),(490,36574175471424533805924369),(493,14362468447),(494,11806479192865622130736),(495,133606434996398),(497,15705358563),(498,16242229475),(499,16242262243),(508,1044962122311319758),(519,13577380161132188983369),(521,990912328638898323),(524,1094503916765773998),(525,96718788498638895130738720),(526,13282196226605859799080),(535,623996742093045890855978270920),(547,1139544861982810325),(553,576949881853712245505601683623),(554,9335151475274898186331),(555,13429788191944845393964),(556,13429788193594314162220),(571,931043344366755122988932989012),(581,1139547609687875765),(600,13724918087124272185396),(601,13724936103172250435636),(602,1693419988129865753),(625,911193692718942731579859763280),(639,28992077918),(650,14351864145614343323654),(651,1139540462862180509),(652,14499438098204019736582),(653,14315123789751604543522),(654,14942159955973048975366),(655,15089733908562725388294),(656,15089887040847405711394),(657,9335110942878587396187),(658,3481969),(659,2842939),(660,3547451),(661,4169450606599028310096),(664,3318043),(665,14499591230488700059682),(666,9335174032306101125288),(667,14794739135668052885538),(668,14499591248083033849922),(669,3187043),(670,1139547611231699122),(671,3186983),(673,990912328639037597),(674,120408201453715),(675,511805949951482805687534735418538844553282),(677,3350833),(678,1697955469567909910),(679,35063091961344752762634262),(680,1139514621251879069),(682,3547447),(683,3383611),(684,3416379),(685,837749804301860922),(686,4722789854223926706202),(687,76473561164703735578165405),(688,1089951383434608754),(690,119861130018911),(693,3547457),(694,8707854090374562619507),(695,2028448957264014187361744988487686),(696,3187015),(697,1135039612953878729),(699,14942313105852063088706),(700,15052993570294320398402),(701,702641815480746012),(702,1139544311555875029),(704,74962256289185969814274142),(705,3187019),(706,132506721845329),(708,1085494518957662409),(709,14631157855),(710,3514703),(717,936862535235518480),(719,4722789853673566847002),(721,3383643),(722,3416411),(724,3514715),(727,8080457616942011859078),(731,4888578235984805069650386009964636),(732,1099008063128182875),(734,1099011915446534354),(737,3449191),(738,594280738511653838059383537734),(739,96721149902591346377883680),(743,16980476104),(744,3416427),(745,3481963),(748,96718788228419618752167965),(751,38690238422652149052342320),(755,3416435),(756,3449203),(766,15200693644017011580984),(767,1896085819988279400),(769,4722789856972772933664),(772,594281947437473454887313047612),(774,6937198175252429424169587458105426),(776,4464634545523806453830),(777,15200693646216236204092),(778,3514711),(779,1585329197549879313),(786,684627416971264024),(789,1116976274834137143),(791,1950089428668399638),(797,86871217619078),(815,819735405792378934),(817,2028448957264014187371642338213922),(822,133605831123122),(857,1504246261309063238),(860,113813011112078),(862,309517654766519300482801418300),(863,15975456864322661515296),(864,3449209),(865,3088705),(866,136353670635672),(867,1094503917638443206),(868,1761433),(869,1697927434571743264),(871,27717009502),(872,576527280542302264),(873,23690477662),(874,70375053066272),(875,1053962173532463302),(876,131951999713361),(877,3481959),(878,1914086473058533414),(879,576527279736995896),(880,1058466873409683663),(881,9150666051479267770566),(882,116562125701262),(883,139104596893867),(884,116562259992721),(885,28723642462),(887,41210936219626017624635148325777760338),(888,14631026783),(889,11437526296992653131814),(890,1139547061408858332),(891,14020088512500382261301),(892,2332712332674627857776404397793306),(893,1139543212648366288),(894,1139547611231568050),(895,1139543212648317130),(896,193),(897,3514721),(898,2892097),(900,594281947437473454887581499466),(901,12886196353),(902,4722789852024635015190),(903,76472675527300427052908684),(904,1040449725382910154),(905,28186771550),(906,3383607),(907,1414228693312036890),(908,3449175),(909,3383639),(910,1139544862251368668),(911,3416445),(912,14315123807345938333762),(913,1094504467595583658),(915,968388282987126926),(916,1085494517078237350),(917,62871780463815627778539664),(918,990912328639307915),(919,4722789856972772868128),(920,95667310641286),(921,14362591327),(922,1053929181941653603),(923,1089999763288154211),(924,132505111175335),(925,9150670557827942449320),(926,16174882992),(928,131955691233424),(929,3039601),(930,37783396492999086157127754),(931,3383667),(932,968388282986643591),(933,120410953375944),(934,13872528070709923864632),(935,118209178165386),(936,309521583996834513707028054072),(939,1135043456143368307),(940,864791195691196473),(941,132505379938511),(942,1012672734756945604285477224482),(944,1058466322848465038),(945,129207784038539),(946,1139543212648317098),(947,13825720415),(948,129206240657503),(951,1139544862318485724),(952,864777997994369079),(953,139103053766856),(954,136355885498548),(955,11585073225236054728730),(956,1950091627960090666),(957,1085497268072218825),(959,132506722107441),(960,1139545411738575036),(963,114852675792884724251983932),(964,1572928),(965,1040445877025054862),(967,1094495120404332698),(968,114363102093451),(969,1810632),(970,1810641),(971,968388282987135177),(972,113812943978638),(973,2007240),(974,968389382498336903),(975,120410617741466),(976,8634112159971199967296),(977,16980476117),(978,8523328116589763641482),(979,576522881019379791),(980,134156726853715),(981,819750799894126649),(982,13825851487),(984,7637843847213575487627),(985,3023201),(986,1094498968963555482),(987,1058466322915647686),(988,118211594494102),(989,1098981125093302363),(990,76473561196239931173388491),(991,4722929499351238295608),(992,70375053164576),(994,68725584314442),(996,1085497268139204777),(997,13356005721448725102666),(999,4722789856972504432672),(1000,28455207006),(1001,118209782333591),(1002,132506990485703),(1003,1135039612953886928),(1005,1040449725517127830),(1006,132506990485680),(1008,576512435189071942),(1011,576512435188973590),(1012,27918336094),(1013,576529478088654877),(1015,9335115453625107456091),(1016,98967724851368),(1017,1499310),(1018,1121523315976364201),(1020,113811131605135),(1021,8855378521515581882511),(1023,114907555807324),(1024,968389382498762887),(1025,70126220951341723301773511),(1029,936862535235461255),(1030,1139547611231781084),(1032,11677212689),(1033,11678122017),(1035,1085495067505336465),(1036,133604756594787),(1037,9298276039463033012434),(1038,11677212697),(1039,932340789974409249),(1040,127006881423399),(1041,720663361889615895),(1042,145657470096019569166547312004427082432546),(1043,1062977069368328304),(1045,15975456864322930016288),(1046,1121502422503899308),(1048,9298240006267967594703),(1055,9335137998015014060238),(1059,76472675527300427052957844),(1060,20771479616325677961960456857401491490),(1066,9335169527061367455956),(1078,139103053611165),(1079,1139540461520126109),(1080,12766061181414587195474),(1081,57494040027610030316901101398695575643),(1082,118210788769875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12942b687730d15 0x31e205847909a2 0x28a0f5c2e90725 0xd434483790ffe) (w 0x1d3c43a40a38586 0xbc41598041070e 0x57c21b437985da 0x4cc086844f08e6)) (q (w 0x12a426b83f70aee 0x10341818301094e 0x19dc33f8685019a 0x17e42ed83d90cb6) (w 0x174438985c30d9e 0xbc2227c6810fd2 0xbde1e682f505ee 0x10dc16980390add))) (q (q (w 0x104423e844b086a 0xc6c19180150816 0xfec1af836307ea 0xbd422782f704ee) (w 0x14433d87c1079a 0x19e432d86770cfe 0x1b3c2d983d9001e 0x1c4c2e186eb0c2a)) (q (w 0x1a2434087e90ba2 0xb0c05186870d06 0x8bc3f84039806a 0x9cc1dd40a38462) (w 0x60c0c285208587 0xb4e05184f68307 0xbba17bc0b110e5 0xcf43e282690566)))) (q (q (q (w 0xde414280cf062e 0xde614380ce86c7 0x1cc4067833704e9 0xe1a208c293050e) (w 0x12c2227c7cb0f52 0x9d2247c5770be6 0xf8401884a78afa 0xa3614686e48063)) (q (w 0x13a614787db06da 0x1a222a4c2770fc1 0xc5c03a4035806a 0xbba2b7c67b014a) (w 0x113c2bac2b30ff2 0xbd418384a30c3e 0x16a42e883cd09ca 0x1bac3f485b30c0e))) (q (q (w 0x15bc341844d0d9e 0x3c33c868b0d0a 0x15be162813c889f 0x160c08a82c10e11) (w 0xc0c25687210a76 0x17441e684e50602 0x1b3c3f485b30c0e 0x19f42b78683089a)) (q (w 0x19fc1f88051089e 0x122400786790cee 0xd434584cf0d0a 0x4e40c442c18072) (w 0x113412a847302ca 0xd8c2a586830c12 0xc04181861f0af2 0xf3426b82f5060e))))) (q (q (q (q (w 0x16cc2ed85f90b52 0x33436786eb095a 0x19e433b867f056a 0x1a14340840d001e) (w 0xcc2d783bc8313 0x1b84400839b04e6 0xce19c82c5019e 0xf8c24d84a30199)) (q (w 0x62433e83390066 0xd4345800f0cf2 0x11ca019c2c10072 0x212408684eb02ca) (w 0xc0c1fb85770266 0xf3426b83d70602 0x17e430385c30936 0x128c25785b30bb6))) (q (q (w 0x1b3c38983170632 0x19dc33f8075019a 0x1a14340840d0cb6 0xbb413b81c08313) (w 0x18541e682f50602 0x1b3c37584ad0b66 0x19f41628685019a 0x706244800f0cf2)) (q (w 0x135c0b281390a41 0xc04181857908e6 0x12bc25685db0bf2 0x33436786090a56) (w 0x6240e08683089a 0x1a0420680330cf6 0x19dc33f868b0582 0xd434280390cb6)))) (q (q (q (w 0x62615786e28067 0x70614783e10d8e 0x4c18b82730c19 0xa1c17b42558936) (w 0x128c268840b0d8e 0x1c6c2d186c104aa 0x3c33c85b30b6a 0xf841bf84cf0cf6)) (q (w 0xb7420883b484ab 0x9541e783cd05ea 0x956007867907c2 0x11dc23585750869) (w 0x9c429d85f1022a 0xc04181861f0e42 0x17441e682f5060e 0x1fa418c85b30bf2))) (q (q (w 0x95434180750d9e 0x1a1424486770cfe 0x3c33c83f109be 0xab417640758cf6) (w 0xb1420c82870d8e 0x9c641084d684ab 0x127c160c087072d 0x1cc425e82f78666)) (q (w 0xa1c163877304ea 0x1fe417882ef0526 0xf3417a83070c3e 0x14403a867d0da6) (w 0xd4342800f0cf2 0x1d62019c0390066 0x17e426b80758e02 0x1a0420687f30d9e)))))) (q (q (q (q (q (w 0x1fe417843198d0a 0x33440c85c486c7 0xd40198318819b 0xc660e881c88067) (w 0x9a439882c905dd 0x106625c849a877b 0xf7a227c351019d 0x1f5a1efc6c7050e)) (q (w 0x11de13a830b0852 0x173a272c30b0f2d 0x16ea295c45b02a2 0x50c242454b8d7e) (w 0x1cc400e84088aeb 0x77c13881cc8aff 0x25431e80ad0ce2 0xdea056c28f0fb6))) (q (q (w 0x2941ef8351055e 0x1b5c1608268814b 0x127c24d83fd05e2 0x9c61ac835706a2) (w 0x187c138857306f5 0x29605287d71022 0x204a138c44f06f5 0xbc440f8675102e)) (q (w 0x16f2160c2a5055e 0xdec138835906a2 0x19e43e080a50582 0x133c0198039001e) (w 0xcc2db8051006a 0x1a2c01a800f0cf2 0x29614286d680a3 0x104419b857f05e1)))) (q (q (q (w 0x33c1f082dd04ea 0x10bc0a34271828e 0xf7e1f184a685bb 0x13da138c45b04e1) (w 0x2841b544118772 0x10be1788269067a 0x9c4217828f07bd 0xc3c1b143df861e)) (q (w 0x18c40dd8410885f 0x11840cc81b90fe2 0x126c1fe847d090a 0x21c21fec4bd093e) (w 0x19f42cc82ef0b4a 0xcdc199835f04d2 0xff41f14337862e 0x9d425e83370936))) (q (q (w 0xf7c33d842f04ee 0x189c30f830f04e2 0x133c3e0881d1022 0x127a138c00f0cf2) (w 0x1fc439884bf034e 0x101c2308739003a 0x1f7219bc42108fa 0xb043e043df88b6)) (q (w 0xd402882710616 0xe400786790066 0x11c43d983d28067 0x1024205845305ea) (w 0x47201ac28f01f2 0x17442928437081e 0xf643f487d10e12 0x113400786770cfe))))) (q (q (q (q (w 0xbca01cc6830d0a 0x9b4148805185c6 0xebc318839d058a 0x19e401983a30cfa) (w 0xd4340411d801e 0x1a0c1f38039089a 0xe9c0078679023a 0xcc1d1867d0756)) (q (w 0xd634586850d0e 0xf4c2d9871b0649 0xcc1ce82fb05ea 0x151a08ec00f0cf2) (w 0x17e41e984d1053e 0x16cc30b426d8b66 0x10ea138c6850d9e 0xc2c393414d829a))) (q (q (w 0xcb419d827500ba 0x18f40618397006a 0x19e41ce83af0c62 0x1a2c1d1867d001e) (w 0x208c1b040358066 0x187c30a805901ea 0x3c33c82710dd6 0x125207ac67d0186)) (q (w 0x129413687470752 0x19fc1f8816d0d12 0x3d423483e70cee 0xe5c18b80350cf6) (w 0xe740618399058a 0x18f400786790cfa 0xeac1d786310d0e 0x1a2c01983a3074e)))) (q (q (q (w 0x17442f38320806b 0xb1434183d90fd2 0xebc31880c30732 0xcc1d1867d073a) (w 0x1a0207ac00f0cf2 0x1a1c31e80f5006a 0x19f411180358d16 0x5b6019868b0746)) (q (w 0x101a111c33f0825 0xa4c18584211016 0xb1c199873104ea 0xbc2138c399072e) (w 0xb061af827703da 0xbd416083170a85 0x1bac2d9861507a6 0x88c0b6867b0d9e))) (q (q (w 0x18c40078679006a 0x1a2c1d1867d075e 0xd1201ac033073a 0x1cc400d87db06a2) (w 0xa3c38882f10082 0x13a41b683448083 0x1b941a880ac82db 0x16d436085bb0aaa)) (q (w 0x1b24313828f0d12 0x1f6c1a886c48583 0xb2439880ab0d92 0x5b431e805d05e6) (w 0x3c33c828f0082 0x3e421e88548083 0x1f6c1a88275055e 0x1c4415b863d014e))))))) (q (q (q (q (q (q (w 0x19e401a8033073a 0x1fec160416d801e 0x1040b682b70556 0x10600786790cf6) (w 0xf4c30b82f50b35 0x19ec14786850082 0xd02020c00f0cf2 0x1b3c2d983d305ea)) (q (w 0x19ec00786790082 0x11fc09f84068083 0x116c27c85510846 0x9d41ac84fa82db) (w 0x5042a8834108f2 0xf9c20484030b12 0xd41ce804102da 0xcc33e83a50c62))) (q (q (w 0x19ec0078679051e 0x22404087da8083 0xef4134874882db 0x135c36481e68583) (w 0x9d41b68689081a 0x19e43fc82f1050a 0xbd42fc8681001e 0x16cc30b861f07a6)) (q (w 0x79e33d86850d9e 0x110422182c902b1 0xb8e22d85230fde 0x19c1b380c10119) (w 0x1c1988091033a 0x1a417781ed092e 0x9d418482b30702 0x14e4225858f086a)))) (q (q (q (w 0xfd4205829f08fa 0x1b5c13b82850522 0x179c2e183d305ea 0x1fa438985b30ba2) (w 0xb8c34183d90d9e 0x1a041f281e708d2 0xe8433b867f0082 0x18c433d8687073e)) (q (w 0xcc01a867d074a 0x1152003c00f0cf2 0x17b2020c42709b2 0x19d424887ab1056) (w 0x154411984a30246 0x10f427c85b9041e 0x104201840707ae 0xe94318839d052a))) (q (q (w 0x19e0c484028083 0x1c6c25185f909a1 0x102c0a0826308aa 0x1c8420484030ae2) (w 0x9d442a829b087a 0xe841ce86770cfe 0xfc4343831f073e 0x15b4377408d8d12)) (q (w 0x23413986e3087a 0x1c18f8033073a 0xd4007867d0d0e 0xbb4020808d8d12) (w 0x1c18f800f0cf2 0xcc01a86870cfa 0x1043fd82f28313 0x19fc26781af0536))))) (q (q (q (q (w 0xe8401a84df0cee 0x19e42198033073e 0x98a020c3f1001e 0xbca0d7c7210ae2) (w 0x9d43a087f9011a 0x1c6c0d7829b0cf2 0xcc1d0839f07e2 0x10433f8677001e)) (q (w 0x1c18f85b30e8e 0xbd41e986870cfa 0x8cc2e340418312 0x1524020408d841e) (w 0x19f43438007063e 0x6260c0808c8083 0x108c2f6847f0ad6 0x13e425185510922))) (q (q (w 0xb8c22d876f07ae 0xe94318839d0082 0x1a1c003831f0066 0xd400786790cfa) (w 0x187c13b83628083 0xf4c30b835f05ea 0x1b3c37585b30c2a 0x1041f282e30d0a)) (q (w 0xcc01a800f0cf2 0x19f43438007063e 0xf4c18181ae8083 0x1b3c37585b30c2a) (w 0x3c33b867f0d0a 0x1fc40f4812a83cf 0x121423e813f02e6 0x1c642da83d305ea)))) (q (q (q (w 0x101413b829306be 0x1dfa09fc41f0806 0x13dc22a808d0846 0x1c6c2b5826d0946) (w 0x1b5c13b835f0b42 0x18c41ce86770cfe 0x4fc3448469074a 0xe841cf83f103ce)) (q (w 0xc7c02083e70066 0xd400386870cfa 0x157a0f4c00f0cf2 0x1024201812308f2) (w 0x134425187010eb2 0x6bc13b829d09ae 0x16d438d86c106be 0x19fc17a83d30b66))) (q (q (w 0x4fc34483f10cee 0x11843f841238cf2 0x115413a84f9098e 0xe7421184210aa2) (w 0x7a209fc3a50c62 0x3c1f881e70246 0xe7c1d08035073a 0xc7c01983a50c62)) (q (w 0xf9c33e8687000e 0xafc28f41238082 0x9ec03b857903f6 0xd841af8497002e) (w 0x18542d485d10bce 0x1a041ec86eb0fd2 0x19fc02086830246 0xe8401a865b0cee)))))) (q (q (q (q (q (w 0x1c18f8033073e 0x142003c67d0d0e 0xa3c019839d058a 0x4aa00bc00f0cf2) (w 0x1d2c3ed80210fa6 0x10242298141055a 0xa3c00b83e701f2 0x5e0078679000e)) (q (w 0x5c33d811d000d 0x14614383848083 0xa4c1748739039d 0x130c201840509ba) (w 0x1441378275083e 0xeb4193863c80a3 0x15641e982d90606 0x1a1436787e90b66))) (q (q (w 0xdfc26f86770cfe 0x1a1c00b867b0636 0xe7418b8397016e 0x1de01a80070066) (w 0xe7418b8097072d 0x31a04bc0070066 0x25c17882f50d96 0x1a2434384030842)) (q (w 0xf9c18b839300a2 0x1dc019839d0082 0x3c33c8007006a 0x144149822c80a3) (w 0xcc1ce8317072e 0x1460078679000e 0x100a03bc54503d9 0x1041f384090216)))) (q (q (q (w 0x1524007867905e2 0x5e02880170cf6 0x5c020c2f50da9 0x102c2358826802f) (w 0xbc4225827707ea 0xf4c03b843505ea 0x1c4c2d985d10b86 0x1a0c1ec86cf0fd2)) (q (w 0xe4c1cb86e10566 0x3c33c8033073a 0x1a1c00b8681000e 0x10e162804280a3) (w 0xf4c1d882f505f1 0x1fa42d985d10bce 0x10c34183d90d9e 0x1c01a8033073a))) (q (q (w 0x1a041f2800f0cf2 0x1e0288687002e 0xbc200bc0310381 0x6bc3fc831706f2) (w 0x185c17a83030c3e 0x1bac2d9861507a6 0xe8433b867f0d9e 0xb8c34283f1073e)) (q (w 0xcc01a800707c2 0x1fc2018c00f0cf2 0x53c0de84030282 0x33c250849b050e) (w 0xc433d404387c2 0x19e41f082e3002e 0x1c33e8033001e 0xa343dc4017806a))))) (q (q (q (q (w 0xc60678273050a 0x1a1417184990edd 0xcf4160861f060e 0xc617a839d0062) (w 0x9dc25b80cd0d11 0x1fe417782f10f7a 0x19e434286170c3e 0xd4003839d001e)) (q (w 0x1461e982f50066 0x13e423e842d0aa1 0xe74067805108b6 0xe943188035000e) (w 0x25e1e982f50066 0x37c02e807f01a5 0xb2431e804b01c2 0x9dc17882ed0ff2))) (q (q (w 0x19ec04b831706be 0x18541e982f50062 0x19e436786eb0b66 0xe94318839d001e) (w 0xd400380330a46 0x10b418586fa8063 0x13e424c8551019e 0xe74171845b0ede)) (q (w 0xc2025c3a50c62 0x13e200bc67d002e 0x10d4225846d011a 0x14ec17781150566) (w 0xc0c30f87210ff2 0x17441e9861705ea 0x1b3c3f487030ac6 0x19dc33f86850dd6)))) (q (q (q (w 0x12241ce800f0cf2 0xe7c1d08035000e 0x1a0c01983a50c62 0x155436080ac8063) (w 0x1a242dd85b5065e 0xadc1e982750c4e 0xd0417a830b0d92 0xfc4018800f0cf2)) (q (w 0x1fe33e8007002e 0xc5c1c18717093d 0x158c2ab871b06be 0x1eec107808d0ce6) (w 0x60413a84bd09ee 0x1b5c2428277050e 0x18c41ce800f0cf2 0xfc4018813f074a))) (q (q (w 0xd433e8007002e 0x1fe03f867b0066 0x74426e80450d11 0x83c380867504b6) (w 0x16ec25e856b09ee 0xbd418583d304ea 0xfc4018813f00fe 0x1c1ce800f0cf2)) (q (w 0x5c019867d006a 0x11614282748063 0x9dc1af867b0afa 0xc5c30f87f905e2) (w 0x1c34280510c2e 0xbd40078679006a 0x29413a405187a6 0xa6403fc3e30afa)))))))) (q (q (q (q (q (q (q (w 0x6c40b08520811b 0x604368812f04ba 0x1a243f883810872 0xd7c2258461090a) (w 0xa9c25184b7097e 0x4c2bc82770faa 0x234139829b0dae 0x1fc33d87010cea)) (q (w 0x17441e982f500a2 0x1fa430a87030ac6 0xc41f186eb0d9e 0x19e432d86770cfe) (w 0xe8401a8007001e 0x5c3418033073e 0x12dc2c040178cfa 0x11bc12f40318946))) (q (q (w 0x1b042b183d309ae 0x1bac38986cf0e06 0x5b409a873080a3 0x4d41b5407f8fb6) (w 0xdf404382850e62 0x1fc1f1857d0942 0x1cb41cb86e10d92 0xcc1ce8339056e)) (q (w 0x19e400b8035000e 0x95438e407f801e 0xcfc03b8396812f 0x1b4c30b861f04d2) (w 0xe7413a828705e2 0x19e400b80070066 0x25c25e8041001e 0xd4019839d0d0a)))) (q (q (q (w 0x3c33c8017000e 0xa4c094872880ef 0x6ec398812d0fe2 0xe5c24f8207010e) (w 0xc2c17c40978e5a 0xccc19f827504e2 0x13cc27b8461012e 0xb1c24c8336812f)) (q (w 0x108417682f10806 0x1d6c25e8275050e 0xe7403b8097097a 0x19e400b80350066) (w 0x62203bc007001e 0x1b3c11c84850ac6 0x4b43f8823d085a 0xcfc10281bb04ea))) (q (q (w 0x118c24d849d0666 0x10427984f702ea 0x4741f18033073a 0x1fc33d8035000e) (w 0xc2020c077002e 0xd4003804100ee 0x14841a4835e812f 0xc7421a814b07e6)) (q (w 0xb64205847d0896 0x9841e984d10566 0x1b042e881e503c2 0x1fa436886150e06) (w 0x19cc33a86eb0e26 0x19dc33f8243047a 0x1a0c00786790cb6 0x5c03f867b023a))))) (q (q (q (q (w 0x12dc34484a30d02 0x10425e82750536 0xd40038077012e 0x1d436840178066) (w 0x12dc34484a3002e 0x1d6c01a80070082 0x19e402084bd012e 0x1e0038035001e)) (q (w 0xbec34183cb06b9 0xcc1d1867d073a 0x5e0078679000e 0x1cc413a83350825) (w 0xa4c30f8169058e 0xf9c01583b51022 0xf9c00b828305f6 0xebc318839d05f6))) (q (q (w 0x1a2c1d1867d000e 0x1a1c00786790066 0x1a0c1f382fc802f 0x187c186827502c6) (w 0x1c1e5839d1022 0x19e401983a30cfa 0x5c3458687001e 0x3d431e40358d0a)) (q (w 0x1a2c34380170d02 0x1a040b18038802f 0xc3c186803504ea 0x19e4408861f002e) (w 0xeac1d38007001e 0xcc34583a30cfa 0xb1c3d240178d0e 0x138a01ac2ef05e2)))) (q (q (q (w 0x1b3c38485db07ae 0xccc1c982b305d2 0x9a401a830d04ea 0x1c1e588110c3e) (w 0xe741d786310446 0x19f42b78683089a 0x19e400b80330746 0xe63458685001e)) (q (w 0xd401c830f1025 0x18c400b822303da 0x1a2c1d1867d075e 0x19e40038033073a) (w 0x1d343444035801e 0x1c4c1bb81d10d82 0x8c13a8093016a 0xb1c39882890032))) (q (q (w 0x189c07382ef05e2 0x5c11181ed103a 0xe8c33e83af0c62 0x1c019839d0d16) (w 0x1a14340800f0cf2 0xccc2a14019806a 0x187c186802384ea 0x19e41d78631002e)) (q (w 0x1a2c1d1867d001e 0x204400c8033073a 0xa240114019800e 0xbbc17882c70e62) (w 0x204430f8019061e 0xe7400b822303da 0xebc318800f0cf2 0xcc34583a30cfa)))))) (q (q (q (q (q (w 0x155418c4017800e 0x9c2d580b5022e 0x2dc398838b0052 0xbcc07287b10566) (w 0xd7c1b08277012a 0x93c06080e48033 0x1542011c0950e02 0x35c038806d028a)) (q (w 0xd7a013c7910092 0xdbc13a4029863e 0x9dc014867b050a 0x207431387f905e2) (w 0x18540078679000e 0x6412740358dd6 0xc7c1b087010046 0x684049802b0cf6))) (q (q (w 0x87433886270ce6 0x1c07387f3103a 0xc3413a86eb0c2a 0xcc1d28631006a) (w 0x3c33c867d0d0e 0x19d4048870e8033 0x6440f826900d6 0x39c01a830d04ea)) (q (w 0xe943188687000e 0xcc1ce80170cfa 0x204c00cc00f0cf2 0x8c3f3402b800e) (w 0x9c13b82930e62 0x1fcc10e80e705e2 0x207431386c90cf6 0xcc1ce8017000e)))) (q (q (q (w 0x118a011c00f0cf2 0x13cc27b80b1046e 0xd61868275097a 0x2240bb804308c5) (w 0x8cc27c80d501b2 0x207c1348675011e 0x39c40e86270046 0xe943188035000e)) (q (w 0x19e4019839d002e 0x207c0394023801e 0xb423a86750302 0x11542ed844b0466) (w 0xc436784f309ee 0xd4011881d0c4e 0x18c41e580e7073a 0x19e40038033074a))) (q (q (w 0x204c00b8685001e 0x8e33e80070056 0x9e177802705a1 0x205c153813f0119) (w 0x1b5c013881f0cea 0x187c18780190096 0xe9431880231022 0xe7400786790cfa)) (q (w 0x5c019800701ce 0x8e16387308033 0x39402a8399013e 0x39c380824f0186) (w 0x2074313821d0fe6 0xe7400c800f0cf2 0x211a013c0070066 0x9a433a80c5011e))))) (q (q (q (q (w 0xcc1ce8027103e 0x2074313801701ce 0x3c33c8019000e 0x204c00381b90c62) (w 0x1b3c2fe4007800e 0x5e2938200801f 0x6621584d905a5 0x1fc405184c509ed)) (q (w 0x11f42428461032e 0xabc13a40278032 0x1372016c3570057 0x11f42768461105a) (w 0x144c33a8027005a 0x143c342850b0d12 0x28a013c5050d16 0x1372018c4f90f92))) (q (q (w 0x118413a882d06b2 0xaac3ca80190062 0x142c34485130cea 0x1414345850f0d0a) (w 0x732003c007004e 0xb400c40278aaa 0x12bc25688488033 0xc61f086e2805b)) (q (w 0xcec1b582eb0735 0xa441c882f28067 0xd4437240358f3a 0xbda01cc79d0522) (w 0x10636b835706b2 0xdec050833d0fb5 0x126a021c04106fa 0x19c2024c35906a2)))) (q (q (q (w 0xf84024404b849a 0xe64044839280ab 0x1ce11a84f680d7 0x1b40388145005d) (w 0x1b60a08102805f 0x1d60d284bb0939 0x9d203bc1710905 0x1c043c4407f850e)) (q (w 0x2dc07586f90113 0x1b9422587a2811b 0x154c3ab85d3086a 0x25400d81cb0a9e) (w 0x31431d82910f3a 0xacc0d0808d0c5a 0x195c0ef8391058e 0x1d9c3648623056e))) (q (q (w 0x19441ec87330de2 0x91431e408d8ed2 0x18ba046c08d0c82 0x12d43ce8601012a) (w 0x67404384a30c76 0x23432a84a10936 0xb1c3b483f107c6 0xadc32b81df0722)) (q (w 0x1bc43b386c90c46 0x153424f408d8e66 0xf9c205835909ae 0x6c20484070dca) (w 0xa3c04a863b0042 0x23432787db02da 0x1b2432b862303be 0x1da41638391056e))))))) (q (q (q (q (q (q (w 0x1bc43b3873309fa 0x236031863c8043 0xa3c179803d0c76 0x23e3b3873302da) (w 0xbca048c0ed0c59 0x1d9c3998291011a 0xdac3ca81ea811b 0x9d419683148127)) (q (w 0x18fa04bc7330de2 0x204010863b015e 0x25c1638795072e 0x9d419687670126) (w 0x1d9c18686f10e66 0xe54040863a8127 0xf643ab86108103 0x16c31e40978cae))) (q (q (w 0x24c3b382ef013f 0xa4402b82f08143 0x13407d802e8147 0x13dc0a38175047a) (w 0xd64010863f05ba 0xa3c1c780c5056e 0xa1413a836f0ed2 0x24c051863b05e2)) (q (w 0x1bc405082c70e66 0x1dcc1cb402f8ece 0xa14017879e809b 0x28c31d833b05e2) (w 0x1d9c05082c70126 0x1332017c6f10e66 0xf9c095849f0222 0x12d2052c403080e)))) (q (q (q (w 0x27c01740ad8bf2 0x27c178402f8ece 0x18ea04fc7670126 0x2a639980a9015e) (w 0x1ccc3b38285013d 0x2be054863e813f 0x2ba058c0a30c75 0xb1c399836b0042)) (q (w 0x18f2057c7670de2 0xe5c010863f0492 0x27c13a8773065a 0x27e37880a10e66) (w 0x128415b80970ca9 0x18b2043c33b010e 0xb7c3c486bd044a 0x1cdc1cb8701073a))) (q (q (w 0x9d419d80870f6a 0xa1432783e30c76 0x1ccc13b828f0522 0x1d9c37882c70566) (w 0x194c04f8659089a 0x2843b48651005e 0x1d142508654812f 0xdac15b80830cae)) (q (w 0xfc41f180b10676 0xb1c15980930e66 0x1da432887670de2 0x196401786530142) (w 0x292058c097013e 0xf9c0208043055e 0xadc054808300ce 0x18ec02d833b06d6))))) (q (q (q (q (w 0x1d9c39980a305e2 0x2c432740418de2 0xbc04f80970082 0x24c0508769058e) (w 0x1d42017c6f10ece 0x6b416e4041860e 0x24e39982b70087 0x1d9c39988010101)) (q (w 0x2bc1cb40818de2 0x194c04987950102 0x2a431f81df0082 0x1964017861d0de2) (w 0x195c1b583f10ca2 0x1ccc3648623056e 0x1e5401e83948083 0xf616382ed05e6))) (q (q (w 0x10637887670082 0xa143c983930de1 0x2063b387330082 0x104049c2850f25) (w 0xb7204bc7670e66 0xe5c0438653056e 0xfc41f18651012e 0x18ec14282e904ee)) (q (w 0xa443788081058e 0x1063b387330082 0x11c2040c1a10925 0x1d5c20684910e86) (w 0x18f2043c4fd0cae 0x11dc021409780be 0xfc43b3875b0ece 0x1ccc3788041065a)))) (q (q (q (w 0xc1c15b80868087 0x1964226802f0c3a 0x1cdc02186530ca2 0x1ccc37883390caa) (w 0x9d2020c041062e 0x11240b7846709ca 0xce419683e50882 0x1da437887670e66)) (q (w 0x1b843ca87b68087 0x10c3708093010f 0x1bc43b387330082 0x25c31d404187e2) (w 0xcec3b382f3011a 0x1d9c02287330de2 0x10e3788733065a 0xb1c31d80630f31))) (q (q (w 0xcb413a82850676 0x1ccc37887670086 0x841cb40438c7a 0x194a010c6f10726) (w 0x18ac0bd83d50e7a 0xdc41b986e50cae 0xe743b983b3050a 0x18fc3c4802101e6)) (q (w 0x10c31e8249047e 0x1bc43b387330082 0x1caa020c02f0c3a 0xabc372840702fa) (w 0x843b983b30f2a 0x1f6c01e80a90c7e 0x104327828f005e 0x8637887330ece)))))) (q (q (q (q (q (w 0xadc13a858900cd 0x193c147876907ce 0xcb419c87670082 0x82017c6f10e66) (w 0x77c01340218086 0x2a4268863f0c02 0x195c3ab8623012a 0xbc15b86c90fb6)) (q (w 0x100c204840b022e 0xa3c27e865507ce 0x8439980410c9e 0x1d9c37882c70ed2) (w 0x1c5425180ac8043 0x45c04181cd093e 0xabc00d84070c76 0x18fc13a86e503be))) (q (q (w 0x2a432b862306ae 0xadc3648397012a 0x8419c87db015e 0x193c14786f1058e) (w 0x6e39987670082 0x1e5431d833b0729 0xbcc38886f1003a 0x23c3b38733051e)) (q (w 0x76020864f0036 0x21c046833b0c75 0xa3c00e840907ce 0x193c047878f0ece) (w 0x1ccc378801b0082 0xa3c00d82f3012e 0x1d9c020864f0e66 0x43c0c6873a8037)))) (q (q (q (w 0xe641a98274803b 0x114427340218736 0x126c0de84a0804f 0x4b4250402f8672) (w 0x6a017c339005e 0x504095403d849a 0x162a020c4030812 0x99c2204043807a)) (q (w 0x1ee43cf40458892 0xf0c01e867880c7 0x17602e801a80cf 0x19a041c0e30035) (w 0xcc1ed405d80ba 0x19c021805d0192 0x32019c0830036 0x7640ed862506ea))) (q (q (w 0x3407786f8801b 0x15ec084802f0ac2 0x19e2006c65f0ab6 0xf0c01e800d006a) (w 0x30c05b82470496 0x1e2402180e50196 0x3600d80330482 0x19ea017c27707f5)) (q (w 0x361e0803d001a 0xd61e0803d0cf5 0xbcc17782a30041 0x32c1b4839a8043) (w 0x19e40558731058e 0xf400d800d006a 0x3601983c30086 0x32407280a70cf5))))) (q (q (q (q (w 0xf400d8033001a 0x6a006c3c10086 0x32019c00d01b6 0x722021c01b01ba) (w 0xcec011405d8342 0xe433e80630042 0xcc01e8043077e 0x6c06f803d0f5a)) (q (w 0x1012006c035001a 0x8640fe401b883e 0x1cf413a4023833e 0xe3415b80128067) (w 0x824102844909ee 0x4e25b849b093a 0x4c0d4802b09b9 0x12dc24e849b0116))) (q (q (w 0x117422140138092 0x85c3bc84fe8057 0x14004863a806b 0x53c14b40398016) (w 0x1a7c13e869a807b 0x18e3c084ca8087 0x1322033c4610039 0xae4170406380c6)) (q (w 0x21e25b84f48107 0x13d2046c44d0ca1 0x63401c408f88c6 0x1dcc1dd4093831e) (w 0x18ea04ac35b10da 0xe2029c05300ae 0x13e202bc1950332 0x11fa04ac4f5012a)))) (q (q (q (w 0x118403b4097883e 0x131411484f480ef 0xdfc1ab83ba813f 0x21b4325862d01a2) (w 0x122c24284290ee6 0x3c42a583ce8143 0x7bc31186430a26 0x3426e829503a2)) (q (w 0x11ec051c39d098a 0x27c3ca80a10302 0x10ac2ba409f8916 0x1f426e40a18f2a) (w 0x1f621587950142 0x15a4381858507a5 0x188c28980f104b6 0x7d40a1820f0c86))) (q (q (w 0x137427b81d103e6 0x198a050c00d0856 0x5941a781b505b2 0x97c05983d3079e) (w 0x158c29685b304b6 0x76404c80f10d9e 0x9d432486230536 0x191431c82b7052a)) (q (w 0x18fc289800d0c9a 0x284261812f0486 0x8ec32140a180fa 0x27e04f80390142) (w 0x198a050c45b09e9 0xfd40a581e304f6 0x158c36d843704b6 0x1f443e082d90ba2))))))))) (q (q (q (q (q (q (q (q (w 0x144c36a87e90d9e 0x1cdc316864301d2 0x1241078235045e 0x1924311834709ee) (w 0x112c15b829504ea 0x1934322863909e6 0x10a400681ab0816 0x13643b7865107c6)) (q (w 0xe43c9841f0c9e 0x27c320842b0852 0x12140c080a28093 0x1f401c409f8f2a) (w 0x18f203ec049013e 0x27e24280938126 0x16ec2b582d504b5 0x28e28980f107a6))) (q (q (w 0x28c32181f309b9 0x3426184f7041e 0xbd414a82750c46 0x12401c809f0556) (w 0x6fc26e409f80fa 0x1f404f84c509ee 0xc4413a40498092 0x27e1d1864a80fb)) (q (w 0x9d2051c2af044d 0x54c31e40a580aa 0xb2c31d40a78072 0xa9405240a9867e) (w 0x117c3738722814b 0x12740d187f50072 0x4e1f084b70026 0x4f4055c42104e9)))) (q (q (q (w 0x127433680ad897e 0x55402080390346 0x504001804702ae 0x29436383e10812) (w 0x22c093863a8007 0x1d424d849d02b2 0x49c0ac40418976 0x127404581a50c76)) (q (w 0x130405640758936 0x5bc21f803900ea 0x1b1c1f084090282 0xe1a056c003014a) (w 0x17fc2d340af8746 0xcf43258565015e 0x18f4093863b0152 0x206c32c83170a02))) (q (q (w 0x195c25184c1097e 0x1024089804100ea 0x294363840b07c2 0x2b419482b30006) (w 0xf842048141014e 0x1872001c0a50d8e 0x11c40c082ff00de 0xf1c36785db08e6)) (q (w 0xb2401d864b0c8e 0x49c31d80a90ec6 0xac425f849b0c7a 0x10c401c8509055a) (w 0x116c22f86570ca6 0x10240a0840b0026 0x112c22480a50d8e 0x4e1f080030886))))) (q (q (q (q (w 0x44c09282450259 0x133424e803b8c7a 0x10240a0843104e6 0x119c08980a50d8e) (w 0xf8400184430026 0x9d401d866c8083 0x1b1c2338041084a 0xc22180a50812)) (q (w 0x2aa009c01307c2 0x294363801300aa 0xe40d3866c8027 0x10240a0802b0156) (w 0xf8400180a50d8e 0x12e4018402b8026 0x109413a403184e6 0xe422f80311036))) (q (q (w 0x50404581a70936 0x110c05286c70812 0xac00983e10006 0xe422f84cc8027) (w 0x44c25f84668063 0x19b413a84250062 0x110c0158013093a 0x1b1c20481410006)) (q (w 0xbba001c3e1014a 0x1b743e84013858a 0xd64019402b87b2 0x3cc30e403189ba) (w 0x1e543cd84f68077 0xec32140418556 0x14e02c80528077 0x106a02cc4bd088d)))) (q (q (q (w 0x2c083406f8a0e 0x296281878680eb 0x123a053c3c70415 0x14043df40a987de) (w 0x2b628787a68157 0x103a016c3ed0059 0xf1401440af8a1e 0x2b61e180ac8053)) (q (w 0xd2058c5070441 0xf8440140358a0e 0xb1401040b38d8e 0x94200806c8043) (w 0xf601e8408804b 0x1b623080630021 0x14004800b0211 0x18e03184f4816b))) (q (q (w 0x1e2060c5e70925 0xc328407984fa 0x6840e540038caa 0x31e15d84f68187) (w 0x2e00580050209 0x32626e84ef08fd 0x10ac020c0410909 0x6402040cb832e)) (q (w 0x11ec26e4019847e 0xcaa020c01909ea 0x14d402040cd883e 0x640c980cb047e) (w 0x10611f87f08033 0x32e00c822f0462 0x322067c4b709b9 0x6406581970856)))))) (q (q (q (q (q (w 0x7bc23080408033 0x102064c01903e6 0x10600c81f303de 0x6423f84db0021) (w 0x32402082310326 0x10618784848033 0x432064c5030fa1 0x32e1f781330366)) (q (w 0xe22069c1db0f9d 0x5cc0384017802e 0xe9c2bb407182ee 0x35e10f875c81ab) (w 0x15e206cc30104fd 0x35206dc3ab074e 0x5408f40d58756 0x3762e98436802b))) (q (q (w 0x7a06fc2c500d5 0x107c26e401f858a 0x113406e80c881c3 0xd6006803481bb) (w 0x15ac071c00d09fd 0x1f7443640e584ba 0x1dca075c46109f2 0x144c30140ed8fba)) (q (w 0x144c39740f5801a 0xd2c25940f9801a 0x40e29f851a81f7 0x1564083c00d0fd1) (w 0x128c3b7410b83fe 0x47625b84f68223 0x1dda091c24d0c91 0x1072092c5bb0a52)))) (q (q (q (w 0x49e1fb83fb053a 0x125a091c1230cf5 0x4b207dc49301f6 0x116c241408b8116) (w 0xce1ab80328253 0x4ae03e83430909 0x21b2096c3d9092d 0x4be067811d055e)) (q (w 0x1162099c3110ef5 0xc44242413585ae 0x4cc437413d8842 0x4fe0ed86328267) (w 0x5060ba8171012d 0x2a0a1c0990c45 0x102c2c240098012 0x27e04f86588017))) (q (q (w 0x5161f783eb09a1 0x195c31f81db0c05 0x35e06b80da828f 0x1572054c29f0151) (w 0x76c26b40db8342 0x9f41fd414f8a26 0x4fe09f863682a7 0x5560fa842709b9)) (q (w 0x55e0d0831f092d 0x2ee05d80bd0a39 0x2205ec3a50c69 0x24430e400982d6) (w 0x3c607886228123 0x112203ac0750a79 0x3f40654105820a 0x20e1e380828197))))) (q (q (q (q (w 0x1b206cc50301b1 0x1444132406d8226 0x34e28680d282b3 0x4aa0b0c5030bbd) (w 0x8dc075412b832a 0x1e61e4807881d7 0x190a0b4c3a50d51 0x924003416b81e2)) (q (w 0x2f605e869c82db 0x190c0b9c0ef0c59 0xfe023803e82ef 0xa2a023c31f0259) (w 0x3b2096c6cf0ac6 0x10c34c40ed89e2 0x5ee12680068087 0xb3a062c0c50c75))) (q (q (w 0x107c1fc417d8666 0x51e00681468313 0x5ea0cac00d0f81 0x34058417b801a) (w 0x5b6006816c8163 0x1a046c08d0ca5 0x64409e4007801a 0x65e1228006827b)) (q (w 0xd7a03ac0b500e9 0x341e94199801a 0x69600683ce8347 0xf320d3c00d07a1) (w 0x341b041a9801a 0x6be00682e6835b 0x1c32055c00d0155 0x3436741b1801a)))) (q (q (q (w 0x6d600686d08367 0x1baa0dcc00d0e25 0x343e841bd801a 0x706006859e837f) (w 0xaa0e6c00d0da9 0x34172402b801a 0x5e0068016839f 0x322069c00d01a5)) (q (w 0x3406e40c9801a 0x586006816081bb 0x3a06dc00d01b5 0x3436f400f801a) (w 0x78600687ea83bf 0x1420f1c00d0541 0x340964051801a 0x4b60c68006801b))) (q (q (w 0x11d200bc0b9002d 0x16cc2ed81a705b6 0x1c0c0d441e58602 0x5620d4c50b037a) (w 0x38c0d9856b0c0e 0x41a0acc507042e 0xa943db41e78e3e 0xc4413c41e98556)) (q (w 0x63e0c7800683d7 0x1a0f6c17b0e15 0x5e400341ef8322 0x7ce09687dc82f3) (w 0x145a0fac4290909 0x6cc0b341fb88c2 0x80622d809482cf 0x81624985e90371))))))) (q (q (q (q (q (q (w 0x120a07bc0f709e5 0xe8c0d24207861e 0x6fe2e981be8413 0x113428181b30c25) (w 0x1ba403f82f08417 0x44c262808e80ff 0x49e0e28126811f 0x13aa10cc58d0379)) (q (w 0x86405341e783ce 0x79e10b81e6814f 0x10ea10ec1ed020d 0xa432541bf837e) (w 0x1a540ed86908053 0x8862528492843f 0x88e08784610e75 0x56a0e0c1a10381))) (q (q (w 0x5fc01f816f087e 0x139c1a684b0807f 0x6cc303821703ce 0xbc4012803e82b7) (w 0x16c020820705de 0x9618782490322 0x1dba01fc17b0ca9 0xc2c3ad877304d6)) (q (w 0x5fe374878a82df 0x872102c3d90409 0x195432787370182 0x3841bb81f68183) (w 0x43c089812b0972 0x1a7c10286a281c3 0x126a0fbc1ed0d42 0x1c040f64205896e)))) (q (q (q (w 0x836283820c844b 0xb3a104c5050411 0x143c0f242278e5a 0x18607f806083cb) (w 0x7820bfc27302fd 0x144c02841e18a0a 0x36286800c80a3 0x8a612881ed04b9)) (q (w 0x79a007c509001d 0x143c0f141e78a0e 0x25c070846483c7 0x8b63b8863e81c3) (w 0x9a090c121000d 0x8b432b40278436 0x87e10f868c8437 0x5d608e81751019))) (q (q (w 0x61e32981870c39 0x12fc039422f8c86 0x66613e819880e7 0x7f401b815f00c1) (w 0x61c072406183fe 0x7d2072c1ed0c86 0x9d20c3c2750eb6 0x6ba0b1c16303d2)) (q (w 0x16c00341af8b1a 0x154051827483d3 0x28e1d181a880ab 0x193c32580470ca1) (w 0x73c23681e683db 0x1c1410641f58162 0x8e60bd86568467 0x12340adc5f502b5))))) (q (q (q (q (w 0x8c21b80350306 0x14a406485d3089a 0x8ee10b820b01c6 0x11ca0adc18302b5) (w 0xd411d848d0152 0x174c2928023086e 0xd3407185290192 0x79c16c82170416)) (q (w 0xa7c4124023889a 0x11cc0eb82d90046 0x32429283dd02c2 0x82c1a680e30ad6) (w 0x8e22681e7042e 0x802054c0ed0edd 0x2e431a418387be 0x20e10c80828417))) (q (q (w 0x3c210cc1910081 0x79a078c627049a 0x142c0d1423b8896 0x2563ee8094847b) (w 0x18a211fc6fd007d 0xf7432040f181e2 0x182120c6430cb2 0x90e09c81a103a6)) (q (w 0xf9a123c4bf007d 0x89412f42498912 0x93e11282588497 0x6920d1c2250345) (w 0x12dc01f41a5844a 0x95625e803e84a3 0x134212cc22509a9 0x894269425d844a)))) (q (q (q (w 0x986199803e84bf 0x11d2131c33f007d 0x8942384265844a 0x9a611284ea84cf) (w 0x139a135c22508e5 0x8940d3426d844a 0x96e112825a834f 0x1dd2137c48907c9)) (q (w 0x8940ca42718912 0x6c611281b0832b 0x6d20d9c2250365 0x89407141b5844a) (w 0x6e611281b881c7 0x6f2083c225020d 0x16401f41bd844a 0x71e0e3803e80b3))) (q (q (w 0x732139c4890de9 0x89401541cd844a 0x9ee29e803e8057 0x73a059c0b3007d) (w 0x122403641cf844a 0x21e043803e80db 0xfa031c48900c5 0xb3401f40cf819e)) (q (w 0x42e112810a84ff 0xfa08ec11d007d 0x8940a3412f825e 0x5161128144828f) (w 0x77a06dc22501b5 0x5f401f41df844a 0x59e112816682fb 0x702102c205007d)))))) (q (q (q (q (q (w 0x8942ec41c1844a 0x6fe11281be8507 0xfa053c225014d 0x12240fb40e181c2) (w 0x30624480c083ef 0xfa013c225004d 0x5d401f42858832 0x1d603a803e82eb)) (q (w 0xfa039c073007d 0x8940fa403f80aa 0x8e112802280ab 0x20a0adc22502b5) (w 0x76407a4083844a 0x194c36c826483eb 0x1a3c0d081f6844b 0x9961ce819483ef))) (q (q (w 0x60a025c04b0c7d 0x11840f94287841e 0xbd40d441f38ee6 0x1d6c03e83128513) (w 0x13e40b887dd00ee 0x166230805903e6 0x11fa145c31106c9 0x1364063428d89b2)) (q (w 0x13e40b8847f03e6 0x9ca0f9c46103e6 0x1b40b8846101da 0x5da02cc05903e6) (w 0x5c403640ed82f6 0xd5c13a82af090e 0x9c406384610f2a 0x8ac03140c78226)))) (q (q (q (w 0x64c04a40638226 0x5ec01d409588c2 0x1a0c9c0950227 0x64c1dd813300ce) (w 0x13d412a84f900b2 0x3b2033c0c708c2 0x19e03382370462 0x31e033801901d9)) (q (w 0x7ea076c4290515 0x44c23080ed10da 0x660338019018e 0x43c04b818d0199) (w 0x31e09680ea80cf 0x190204ac2310129 0x49c07d40cd80ba 0x14dc29085f10b9a))) (q (q (w 0x120a075c1d303ae 0x63400e828d036e 0x25a00ec461000e 0x3d407c813f0302) (w 0x3b6105869c812f 0x92410082c309f1 0x19e23080670282 0x128c279839d034d)) (q (w 0x15a4360870304be 0x87c348825b0ace 0x43e23f840b0d2a 0x49e2b48703034d) (w 0x18d40d380b90249 0x496093825b0d3a 0x4fc0ed80b90d51 0x16ec294877701da))))) (q (q (q (q (w 0xe740e18125034e 0x5c403b82f5021e 0x19c031806d041e 0x25400e8059018e) (w 0x18e0e184610032 0x1b612f86c304b5 0x74033806304e5 0x31c02c84610386)) (q (w 0x18e0ed806c803b 0x2f40318169012d 0x6402c81c3039e 0x11fc2058095018e) (w 0x1184111848305ea 0x118403b808680cf 0x7403381750f2a 0x640e6401d825a))) (q (q (w 0x440b8848305ea 0x4600e84a308c2 0x13e427a835b0775 0x1640638011041e) (w 0x540e4401188c2 0x66c01940158396 0x1cf200cc1770122 0x1c0401d827503de)) (q (w 0xea00cc0190772 0x1c040bb401d83de 0x116c0a8827e8067 0x19e0ed825a80b3) (w 0x1b6071856b049d 0x1de052871f020d 0x8fa043c39d039d 0x18540ce81ad062e)))) (q (q (q (w 0x24604c81bd0362 0x256321822f0451 0x85c106824300dd 0x19c0c0828680df) (w 0x18a033c1db0496 0x102c107886d0222 0x116c23f818307be 0x1914126867680c7)) (q (w 0x2661308284812f 0xa0a052c07d0905 0x54c33340b981d2 0x194a05ec0fd0202) (w 0x76405c40c782f6 0x604b80008173 0x1452074c0970aed 0x25c28c40ed812e))) (q (q (w 0xb604b802c821f 0x1e206ac09701a9 0x25c05d4079812e 0x44604b81588177) (w 0x35a011c0970045 0x9140124097812e 0xd443ca8226804b 0x17c17786b904ea)) (q (w 0x17e0038163058e 0x42402f80df0209 0x532035c06b00be 0xdc0ff40d7857a) (w 0x3b428d403783fa 0x7c162806a81db 0x12e0b6804a80d7 0x18e410d80ab00f1)))))))) (q (q (q (q (q (q (w 0x28c0de858d0c2a 0x9f40d781bc80f3 0xc620f80308147 0x432006c39d0019) (w 0x1b240b5410581aa 0x1a084c17b0e02 0x5941344025804a 0x99c135810d0796)) (q (w 0x12b406c802d01d2 0x6a42708266805b 0x75412e802d0606 0x1c7c2ed85f903ba) (w 0xb608381b303be 0x77a06cc17b0ca1 0x7d2005c1cd0016 0x340ca40e9842e))) (q (q (w 0x4961198208801b 0x49e17a81810551 0x862096c2530485 0x6040054133883e) (w 0x86c02886528017 0x1ba028c6430cae 0x41c2ac81b30ac6 0x16002803c80df)) (q (w 0x1da01ec40d0059 0x190c32c809f042e 0x50604f8054827f 0x2820a6c6d9039d) (w 0x2920a8c247046a 0x85c0a341538322 0x560818014828f 0x1ab2081c1470cb1)))) (q (q (q (w 0xd540264145828a 0x60c1ef82750152 0x5bc3b9806a809b 0xa6c08886588153) (w 0x5dc1ce82df076e 0x51e0a581fc8223 0x71a0acc0250075 0x16c03f416384c2)) (q (w 0x5a60ed823882cb 0x5e1d28215002d 0x1c72005c00b01a5 0x10da069c4930946) (w 0x6fa0a5c14b08a2 0x3ec0fc8437026a 0x84c29085d70bea 0x4d60dc85e90422))) (q (q (w 0x1aa0a9c153000d 0x69411e839d05ea 0xfbc1f6826c80d7 0x5c612a876e82db) (w 0x1aa0c1c191040d 0x92a035c5690e06 0x4a20c2c1d7030a 0x1ac2094c45b03d6)) (q (w 0x19ba0c6c6ab00de 0x3fc080866901ba 0x4f405980e081bb 0xca059c41f0322) (w 0x9bc0224033876e 0x84029805b04c6 0x8602f82c500ca 0x14c17a808701bd))))) (q (q (q (q (w 0x1eda022c7610f6e 0x5bc054845b0faa 0x191c0f1865280a7 0x9ec045820480b7) (w 0x1cd43ab808080cb 0x1a040c6410c9e 0x2cc00340878266 0x2a60b280068117)) (q (w 0x48a003c183000d 0xf432c40b38212 0x1201ec64d0c72 0x6841104005816a) (w 0xe1f880030502 0x52c01387570229 0xc22686f7021a 0x181c2f480d50b7e))) (q (q (w 0x6e42e98415082e 0x2b4064802d0366 0x193431c83f10c8e 0xe32b86590ca6) (w 0x70c10d800f0ca5 0x9e38086570c9e 0x46410980bb0219 0x7f410181ab0236)) (q (w 0x1c542ab809300ba 0x19c316856300c6 0x1c325803b002e 0x190c326863900a6) (w 0x132003c1a108b6 0x158c05b8067003a 0x1c41f81b30382 0x1bfc22182b30292)))) (q (q (q (w 0x193c32b864104de 0x70c380821b0c86 0x292003c02708b6 0x5cc01d815100ae) (w 0x640b8845b0c86 0x1c0d9856300ce 0x1c043218657004e 0x85c01e80f4800f)) (q (w 0x1c0432186410cb2 0x195c035820c802f 0x1c0432186410436 0x8400f80c4803b) (w 0x740b9803b061e 0x76380864300be 0x190c325821b0249 0x190432c801d02b2))) (q (q (w 0x120200ec7010ca6 0x1e417a83cb0476 0x66420581b50696 0x18540598181029e) (w 0x6f407a806d0bf2 0x194c00e86470366 0x1c32c8217002e 0x195c32786430436)) (q (w 0x5ec38081c30c82 0x1bec1ce8288800f 0x77c251840b0ede 0x1c043214017836a) (w 0x7e14a8006803b 0x190406182950285 0xa2010c0e30aaa 0xbd40f483f30026)))))) (q (q (q (q (q (w 0x115c0d1822504d6 0x14842f885d701f6 0x79407c82130a6e 0x19343278653025a) (w 0x74c32081a10c72 0xadc091802103ae 0x7426f84cf0866 0x1c0410e85e70ab2)) (q (w 0x18540d985db0b66 0x472009c007037a 0x8607a820f04ca 0x764013c2950c45) (w 0x7400980210053 0x78c3234013800e 0x4e009805a8043 0xb61ce820f0239))) (q (q (w 0x4c01ec29502d5 0x4e0bd80070e02 0x1361f783e90925 0xa540e8809101e1) (w 0x1902029c0b3019e 0x1bc32c405782f6 0xacc225844480bf 0xd43e281e70292)) (q (w 0x192c18f8643013e 0x18e0d086590166 0x6e42f4804d00bd 0xbc02240678342) (w 0x1840e2864f012a 0x8340b6813903a6 0xf5c32c82170162 0x181c2b184331062)))) (q (q (q (w 0x170c07185290366 0x4c32c402f8372 0x1140a08652808b 0x740098701005e) (w 0x4e0bd805b0c82 0x4c00387010079 0x14ac32c401382f6 0x14ac2198066805f)) (q (w 0x11604486410026 0x188a017c02f0025 0x2c40c0818706ee 0x4c017801d01d2) (w 0xbe0bd8057000e 0x1c0401780250225 0x1314050402f8026 0x7f40c78009041e))) (q (q (w 0x1d9413c814907be 0x17c321400988b6 0x14a42f4804d0012 0x9bc21980e30372) (w 0x1c38086410342 0xf2c35940098026 0x112422582b303ce 0x190c01a81490886)) (q (w 0x4a40de86590b1a 0x191c13e81a103de 0x2cc32786410076 0x4c00387010012) (w 0x1902004c26f005e 0x2441f804500c6 0x9bc01780130e02 0x3a4311400982f6))))) (q (q (q (w 0x22402b801f0cb2 0x1c009817b00b2 0x4402440098012 0x196415a864a803f) (w 0x4c0bd8009003e 0x42974009800e 0xdc04d809d017e 0x38c29481b10216)) (q (w 0x5ec01e80088003 0x142003c0070e02 0x2638081c302f6 0x84409880fd0029) (w 0x3d40b3805d0426 0x17a402680e30aaa 0xda009c1a10372 0x150408785330426))) (q (w 0x105c25480cd023e 0x15642aa809d0136 0x38c0d881df036a 0x560d08701043a) (w 0x8b400480b307e2 0x190432981c30cae 0x1c32686390c86 0xfc17b0e02)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825632284031550256575039469273116),(1,5111781310923778995919250201698337),(2,69823362217048873356296358),(3,129208052826167),(4,136355548422176),(5,8891875614820802158624),(6,1139477230540750880),(7,66528037625912),(8,139104395567159),(9,34760380742478040651980832),(10,16991718457558205877684497191025123630615309508642),(11,1139543212647456824),(12,1139543211708235809),(13,1121528813870399654),(14,1294400),(15,9150666053675605975095),(16,113260301787168),(17,170161124172583240076370522944585802842146),(18,16174932113),(19,16711401496),(20,1121483172996390967),(21,517972787932479526),(22,1139547602573566013),(24,1121528813870055600),(25,1139532216457740321),(26,562985691509047338),(27,1414163272303001611),(28,98967590600862),(29,105563720646689),(30,136902083854369),(31,15772475506),(32,1085495067438088337),(33,8486466157489234174016),(35,111829881547431942942285874),(36,1139547611097039006),(37,54),(38,203417369485362),(41,76473745614114676973953057),(42,4612194975767178207264),(43,1523770),(50,76473745587089785239273586),(56,8744693534779314937998),(57,1139531664151781490),(58,9335173996571838972018),(59,563012083009683516),(60,337592013149259568437031938208624085172303),(62,132505379938449),(63,1040448076047851662),(64,7505115550092952816782716517113911),(65,481935193277063238),(66,9298244509318241452204),(67,1121528813870243985),(68,64),(69,41875732783973081560175833236875911282),(70,1080992564033593453),(71,9335174029561348718773),(75,309515236398254127075517857826),(76,1121520566727778418),(81,463918595677175822),(83,3948067152569081397327),(84,127007821783185),(85,68727597850680),(86,7584055375),(87,1657386792527913033),(88,562985691509030944),(89,704545),(92,11806208973589176360985),(94,1612415116274950179),(96,70730646814507710773354546),(99,1966192),(101,1819518574713471015),(103,1139547610493157490),(105,916152102484763147368038940722),(107,13355924648407215857675),(108,1917034),(109,517946946456313882),(110,138554169499683),(113,432),(114,8855301933380122673184),(116,4611978784842451255321),(117,276899572657911084732245871725231149004965029429477410),(118,247603725516224686323537100806),(122,35738154893344),(123,76473561187221736735260878),(124,35738154827808),(129,76171477040524195906674720),(130,309515236398254119927551426594),(131,416),(132,1761313),(134,14905419600110310195234),(136,300846003869108083301354254151590361710625),(137,12886081569),(144,132506654916777),(147,1121528813869211697),(149,1121528812594897041),(151,9335174000970690699378),(154,33067857354168633469377840186987115144480955891746),(159,76170370280915772828901435),(162,25234964581),(163,11585037196439035723821),(165,13356005718149585920045),(166,1080950781651943456),(167,1693419987324641335),(169,132506990575761),(170,1121530463137374361),(171,111829881506892948957519927),(173,170161124192880507379636556270046649131042),(176,563012083009585200),(177,777500097263769102872543199291),(179,35737886392352),(180,136343804387383),(181,105563720712225),(182,208915598712892),(186,1139547609687761010),(187,105563720744993),(188,1450151),(189,159),(190,8634067138824910782578),(191,1040445326866129038),(194,11806425149669825126432),(196,9187564043226314358990),(197,277328793864097631546246447120),(198,623992506203507668607664840736),(202,753696),(203,187),(217,413),(218,8121122872),(220,420),(230,655392),(239,8121024568),(240,8388870173),(243,563009333223759931),(244,13892722831),(246,916146359718113004726369574962),(247,16174686353),(251,579425458704555253046377447483),(262,11806479192865622130720),(269,1116998272919257145),(278,864791194617454649),(284,2031736),(288,96723363592976877230686256),(292,15705333875),(296,139104933027954),(300,206716307144760),(306,1810464),(317,1139547610090455154),(346,8389353504),(494,11806479192865622130736),(497,15705358563),(660,3547451),(664,3318043),(682,3547447),(737,3449191),(744,3416427),(756,3449203),(889,11437526296992653131814),(896,193),(910,1139544862251368668),(922,1053929181941653603),(964,1572928),(976,8634112159971199967296),(1078,139103053611165)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x8b400b80ab0cb1 0x7c38081c30cae 0xfc003401782f6 0x4c3204017802e) (w 0xa4003801d07e2 0x7e0bd801d002e 0xbe380817b0079 0x1c01f801f002e)) (q (w 0x1cd413280d2800f 0x1c32781b90bd2 0x41200bc6410342 0x154255814b015e) (w 0x1cd40608659011a 0x1e240c681850c9e 0x176c2b180c701ba 0x13408385d10366))) (q (q (w 0x5c0dc85e90342 0x5e00387010c82 0x85c01182570001 0x12ac32186530c72) (w 0x1342498157094a 0x6840dc85e907b2 0xcc069401f8166 0x55c325801f0cb2)) (q (w 0x5dc1ec81a101a2 0x2cc328864f00ae 0x6e42f48701002e 0x3a00bc17b000e) (w 0x46c076400f83b6 0xac1fa8323026e 0x52c06b84970956 0x1a843d081f70086)))) (q (q (q (w 0x199434f86a50d32 0x41c2e885c30386 0x6e42f481a1009a 0x8e0bd8080803f) (w 0x70c380817b0435 0x4a019c3f10026 0x15c01983f10052 0xa60bd80170112)) (q (w 0x86c31c80150ca5 0xfc40e187010cae 0x1340598089002e 0x17a401480570342) (w 0x5ec014802f0372 0x7a41bb807e802b 0x6ec04740178c46 0x1c0e1827b00ca))) (q (q (w 0x10940294029802a 0x3c32b402f90da 0x1c040bd86430c9e 0x21b438e400f818e) (w 0x128c019c1e902fe 0xe7438e403d836a 0x128c01e8647015a 0xec32b821b036a)) (q (w 0x3c0bd81c302ee 0x31c38080070012 0x53401680e4807b 0x18b405c8016805b) (w 0x6cc2b182510066 0x190c016802102f6 0xf8c02b870102f6 0xf400a80070052))))) (q (q (q (q (w 0x8d40024017818e 0x33c09783ff046e 0x1d40178174800b 0xcc0aa800503e2) (w 0x4240bb803b02d6 0x944380817b002e 0xf401483e3002a 0x5ec32c4005800e)) (q (w 0x4440b180a8802f 0x196409f803b042e 0x128c0bd80e30a52 0x17e406c814504b2) (w 0x8e406e81690366 0x1c04004800f0112 0x1c00a8057000a 0x5ec0014021818e))) (q (q (w 0x1402b800f0042 0x1400b40038012 0x56c23681cc8013 0x5b405884cf01ba) (w 0x31c10b81b30c0e 0xc10b80f503a6 0x15c0448009002a 0x2004c007000a)) (q (w 0x58412b815b033e 0x113403b83cb0746 0x85c0b680ef01ba 0x31c05981b30c0e) (w 0x22400480d9002e 0x1c0028003099e 0x2c001c057002a 0x102c02080f6800b)))) (q (q (q (w 0x640a781ed03de 0xc5c00280b30076 0x193c25183d9092e 0x70c10d86510182) (w 0x6e42f481b30bf2 0x1c0432b80070006 0x1602b81a10112 0x9240a7840b0809)) (q (w 0x1bcc08b81b30bf2 0x195c00380e30aaa 0x15c04480050342 0x3432b400582f6) (w 0x22438081c30436 0x9dc090400982f6 0x192c05380830c9e 0x121417a807d02fa))) (q (q (w 0x191c01c81df0816 0x640f7802500e6 0x86c32b81770076 0x240bd80d90166) (w 0x1c0400880070386 0x59a002c0050006 0x2fa004c1cd024e 0x5ec024400b80f6)) (q (w 0x1600180050022 0xf6409a814701d5 0x17442e180e30a52 0x17a40d0804d020e) (w 0x8a006c1d70372 0x1c00281b90bd2 0x158c1068658801f 0x3435740118366)))))) (q (q (q (q (q (w 0x2c24b400d8cde 0x193c39a82b503c2 0x3fc0af810d0a62 0x2c401a80db006e) (w 0x74c0eb800d042e 0x11a4321818d0022 0x13426780e30a52 0x5ec0dc85e90342)) (q (w 0x14001870100ae 0x2fa005c00f000e 0xac06d80cb0a62 0x35c13e82170002) (w 0x191c00f8323017a 0x940a58493092e 0xec1ec804701a2 0x5ec32c864f02ee))) (q (q (w 0x2cc08480030e02 0x17a42e1800b01b2 0x1408385d10372 0x602b81a1000e) (w 0x2e00281c30205 0x2c32c80e9004d 0x5ec02b8005003a 0x11441e581e6801b)) (q (w 0x12bc256818b00f2 0xf74323813b036a 0x19340128069029e 0x193c32b821b0c72) (w 0x11a40e1803b0cb2 0x2cc0d985f90ac6 0x14001817b01b2 0x1c04044800d000e)))) (q (q (q (w 0x4ac232400f80ae 0x4601d809902a6 0x120c027807108c9 0x29c15c82f50146) (w 0x7bc32380110c96 0xf8c01d864f004a 0x5ec06c80b301ce 0x1400080030e02)) (q (w 0x6007800d000e 0x2240bd800b0c81 0x62c0ae80848017 0x102c09d8259095e) (w 0x17e423480f3029e 0x196412081810366 0x86c32b86390c9a 0x6cc2b187010386))) (q (q (w 0x2c00380050006 0x22a005c17b0112 0x222007c113010e 0x2c00080030012) (w 0x188418280968013 0x7bc0e6819501f2 0x7440eb80310302 0x198434986970012)) (q (w 0x2c0018089000a 0x5e401840098002 0xfc4004801303a2 0x1c124801b0112) (w 0x2600580010006 0x5ec0c480870075 0x1c0412480090212 0xc0058001000e))))) (q (w 0x34084800e800f 0x140e18701000e 0x12c00580030002 0x32e) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h15 h23 h48 h55 h59 h61 h95 h97 h102 h108 h112 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1471 u31 31) u61 61),Z2630,Z3864⟩,⟨(R u65 Z443 65),Z1769,(R Z2908 u119 119),(R Z4028 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2025 48),(R u63 Z3265 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,Z2281,Z3654,Z1182⟩⟩,⟨⟨(R u65 Z128 65),Z1514,Z2679,Z3902⟩,⟨Z542,(R Z1824 u44 44),(R (R Z2964 u123 123) u125 125),Z4074⟩,⟨Z950,Z2077,Z3328,Z950⟩,⟨Z1248,(R u48 Z2331 48),Z3724,Z1248⟩⟩,⟨⟨(R u65 Z233 65),(R u127 (R u95 Z1589 95) 127),(R (R Z2747 u119 119) u125 125),(R Z3965 u15 15)⟩,⟨Z645,Z1874,Z3001,Z645⟩,⟨(R u82 Z1000 82),(R Z2112 u97 97),Z3500,(R u82 Z1000 82)⟩,⟨(R u82 Z1332 82),(R u63 (R u48 Z2388 48) 63),Z3784,(R u82 Z1332 82)⟩⟩,⟨⟨Z344,(R Z1658 u128 128),Z2794,Z3985⟩,⟨(R u95 Z764 95),(R Z1979 u55 55),Z3194,(R u95 Z764 95)⟩,⟨(R u18 Z1081 18),(R (R Z2193 u44 44) u59 59),Z3613,(R u18 Z1081 18)⟩,⟨Z1407,Z2525,Z3830,Z1407⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z1484 95),(R (R Z2646 u119 119) u123 123),Z3874⟩,⟨(R u65 Z450 65),Z1779,Z2912,(R Z4032 u23 23)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2034,(R u63 Z3269 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1203 u23 23),(R Z2300 u61 61),Z3680,(R Z1203 u23 23)⟩⟩,⟨⟨Z172,Z1533,Z2690,Z3925⟩,⟨Z554,(R u98 Z1829 98),Z2969,Z4131⟩,⟨Z963,Z2088,Z3339,Z963⟩,⟨Z1282,(R u48 Z2342 48),Z3739,Z1282⟩⟩,⟨⟨Z275,(R u127 (R u95 Z1597 95) 127),(R (R Z2752 u119 119) u125 125),(R Z3970 u15 15)⟩,⟨Z657,Z1894,(R Z3013 u114 114),Z657⟩,⟨Z1023,(R u34 Z2122 34),Z3546,Z1023⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 Z2399 63),Z3794,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1669 1) 34),Z2859,Z4007⟩,⟨Z789,Z1985,(R Z3200 u61 61),Z789⟩,⟨(R u18 Z1094 18),Z2211,Z3618,(R u18 Z1094 18)⟩,⟨Z1424,(R u34 (R u18 Z2551 18) 34),Z3837,Z1424⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1501,Z2655,Z3881⟩,⟨Z492,Z1790,(R (R Z2933 u59 59) u61 61),Z4050⟩,⟨(R u82 Z907 82),Z2056,(R u63 Z3273 63),(R u82 Z907 82)⟩,⟨Z1218,Z2320,Z3697,Z1218⟩⟩,⟨⟨(R u1 Z205 1),Z1541,(R Z2699 u114 114),(R Z3943 u23 23)⟩,⟨Z559,(R u98 Z1841 98),Z2989,Z4161⟩,⟨(R u18 Z971 18),Z2094,Z3447,(R u18 Z971 18)⟩,⟨(R u18 Z1299 18),Z2354,Z3756,(R u18 Z1299 18)⟩⟩,⟨⟨Z307,Z1606,Z2762,(R Z3976 u15 15)⟩,⟨Z671,(R (R Z1903 u97 97) u102 102),(R (R Z3092 u44 44) u59 59),Z671⟩,⟨(R Z1046 u23 23),(R u108 (R u98 Z2145 98) 108),Z3575,(R Z1046 u23 23)⟩,⟨Z1394,(R u48 Z2459 48),Z3803,Z1394⟩⟩,⟨⟨Z403,(R u34 (R Z1729 u2 2) 34),(R Z2880 u55 55),(R Z4017 u23 23)⟩,⟨(R u48 Z796 48),(R (R Z2009 u111 111) u119 119),Z3223,(R u48 Z796 48)⟩,⟨(R u82 Z1113 82),(R u108 Z2257 108),Z3633,(R u82 Z1113 82)⟩,⟨Z1436,Z2594,Z3847,Z1436⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1507,Z2670,Z3885⟩,⟨Z522,(R Z1796 u97 97),Z2946,Z4067⟩,⟨Z926,Z2065,Z3319,Z926⟩,⟨Z1227,(R (R Z2326 u111 111) u125 125),Z3718,Z1227⟩⟩,⟨⟨(R u1 Z213 1),Z1547,(R (R Z2724 u55 55) u61 61),(R Z3961 u15 15)⟩,⟨Z628,Z1866,Z2994,Z628⟩,⟨(R u18 Z981 18),Z2102,Z3493,(R u18 Z981 18)⟩,⟨(R u82 Z1316 82),Z2374,Z3763,(R u82 Z1316 82)⟩⟩,⟨⟨Z335,(R Z1628 u31 31),Z2779,(R Z3980 u15 15)⟩,⟨Z723,(R u34 Z1916 34),(R u108 Z3111 108),Z723⟩,⟨Z1070,(R u108 (R u98 Z2157 98) 108),Z3591,Z1070⟩,⟨Z1400,Z2499,Z3823,Z1400⟩⟩,⟨⟨(R u1 Z421 1),Z1751,Z2897,(R Z4022 u23 23)⟩,⟨Z817,(R u48 Z2016 48),(R (R Z3227 u125 125) u128 128),Z817⟩,⟨(R u95 Z1160 95),(R u108 Z2269 108),Z3641,(R u95 Z1160 95)⟩,⟨Z1452,(R (R Z2619 u55 55) u59 59),Z3858,Z1452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1473 u31 31) u61 61),(R (R Z2641 u119 119) u123 123),Z3866⟩,⟨(R u65 Z446 65),Z1770,(R (R Z2909 u119 119) u128 128),(R Z4029 u23 23)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2028 48),(R u63 Z3266 63),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1197,Z2283,Z3661,Z1197⟩⟩,⟨⟨(R u65 Z129 65),Z1515,Z2680,(R Z3919 u15 15)⟩,⟨Z543,(R u98 Z1826 98),Z2965,Z4076⟩,⟨Z952,Z2080,Z3333,Z952⟩,⟨Z1265,(R u48 Z2332 48),Z3733,Z1265⟩⟩,⟨⟨(R u65 Z237 65),(R u127 (R u95 Z1592 95) 127),(R (R Z2748 u119 119) u125 125),(R Z3966 u15 15)⟩,⟨Z648,Z1877,Z3003,Z648⟩,⟨(R u82 Z1007 82),(R Z2114 u97 97),Z3503,(R u82 Z1007 82)⟩,⟨Z1341,(R u63 (R u48 Z2390 48) 63),Z3787,Z1341⟩⟩,⟨⟨Z345,(R u34 (R u1 Z1663 1) 34),(R (R Z2802 u102 102) u114 114),Z3986⟩,⟨(R u95 Z767 95),(R Z1982 u55 55),Z3196,(R u95 Z767 95)⟩,⟨(R u18 Z1083 18),(R (R Z2195 u44 44) u59 59),Z3614,(R u18 Z1083 18)⟩,⟨Z1411,(R (R Z2537 u97 97) u114 114),Z3831,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u95 Z1485 95),Z2647,Z3875⟩,⟨(R u65 Z452 65),Z1780,Z2920,(R Z4033 u23 23)⟩,⟨(R u18 Z891 18),Z2043,(R u63 (R u48 Z3270 48) 63),(R u18 Z891 18)⟩,⟨(R Z1205 u23 23),(R Z2302 u61 61),Z3684,(R Z1205 u23 23)⟩⟩,⟨⟨Z174,Z1535,Z2691,Z3938⟩,⟨Z556,(R u108 (R u98 Z1836 98) 108),Z2972,Z4143⟩,⟨Z964,Z2089,Z3341,Z964⟩,⟨Z1288,(R u48 Z2343 48),Z3741,Z1288⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R u127 (R u95 Z1598 95) 127),Z2753,(R Z3971 u15 15)⟩,⟨Z659,Z1898,(R Z3015 u114 114),Z659⟩,⟨Z1032,(R u34 Z2125 34),Z3551,Z1032⟩,⟨(R (R Z1364 u31 31) u59 59),(R u48 Z2450 48),Z3799,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z383,(R u34 Z1719 34),Z2871,Z4012⟩,⟨(R u48 Z790 48),Z1997,(R Z3201 u61 61),(R u48 Z790 48)⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3619,(R u82 Z1103 82)⟩,⟨Z1429,(R u34 (R u18 Z2557 18) 34),Z3840,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1502,Z2656,Z3882⟩,⟨Z498,Z1791,(R (R Z2934 u59 59) u61 61),Z4057⟩,⟨(R u82 Z910 82),(R (R Z2059 u102 102) u112 112),(R u63 (R u48 Z3274 48) 63),(R u82 Z910 82)⟩,⟨Z1223,(R (R Z2323 u111 111) u125 125),Z3703,Z1223⟩⟩,⟨⟨(R u1 Z206 1),Z1542,Z2700,Z3944⟩,⟨(R Z588 u44 44),Z1852,Z2990,(R Z588 u44 44)⟩,⟨(R u18 Z972 18),Z2096,Z3488,(R u18 Z972 18)⟩,⟨(R u18 Z1303 18),Z2361,Z3758,(R u18 Z1303 18)⟩⟩,⟨⟨Z330,Z1617,Z2767,(R Z3977 u15 15)⟩,⟨Z719,(R u34 Z1906 34),(R Z3093 u59 59),Z719⟩,⟨Z1053,(R u98 Z2148 98),Z3577,Z1053⟩,⟨Z1395,(R u48 (R Z2460 u44 44) 48),Z3806,Z1395⟩⟩,⟨⟨Z404,(R u98 Z1736 98),(R Z2881 u55 55),(R Z4018 u23 23)⟩,⟨(R u48 Z797 48),(R (R Z2010 u111 111) u119 119),(R (R Z3224 u125 125) u128 128),(R u48 Z797 48)⟩,⟨(R u82 Z1115 82),(R u108 Z2258 108),Z3635,(R u82 Z1115 82)⟩,⟨Z1438,Z2597,Z3848,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1509,Z2671,Z3886⟩,⟨Z528,Z1799,(R (R Z2959 u123 123) u125 125),Z4068⟩,⟨Z937,Z2067,Z3323,Z937⟩,⟨Z1228,(R (R Z2328 u111 111) u125 125),Z3719,Z1228⟩⟩,⟨⟨(R u65 Z227 65),(R u127 (R u95 Z1583 95) 127),(R (R Z2726 u55 55) u61 61),(R Z3962 u15 15)⟩,⟨Z637,Z1867,Z2995,Z637⟩,⟨(R u18 Z983 18),Z2103,Z3495,(R u18 Z983 18)⟩,⟨(R u82 Z1319 82),(R (R Z2377 u102 102) u112 112),Z3764,(R u82 Z1319 82)⟩⟩,⟨⟨Z336,(R Z1629 u31 31),Z2781,(R Z3981 u23 23)⟩,⟨(R u95 Z753 95),(R u34 Z1922 34),Z3112,(R u95 Z753 95)⟩,⟨Z1074,(R u98 Z2160 98),Z3595,Z1074⟩,⟨Z1401,Z2511,Z3826,Z1401⟩⟩,⟨⟨(R u1 Z424 1),Z1754,Z2898,(R Z4023 u23 23)⟩,⟨(R Z826 u112 112),(R u48 Z2019 48),(R Z3229 u128 128),(R Z826 u112 112)⟩,⟨(R u95 Z1163 95),(R (R u108 Z2270 108) u112 112),Z3642,(R u95 Z1163 95)⟩,⟨Z1464,(R (R Z2620 u55 55) u59 59),Z3859,Z1464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u95 Z1474 95),(R (R Z2642 u119 119) u123 123),Z3868⟩,⟨(R u65 Z447 65),Z1777,(R (R Z2910 u119 119) u128 128),(R Z4030 u23 23)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2029 48),(R u63 (R u48 Z3267 48) 63),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1200,Z2285,Z3665,Z1200⟩⟩,⟨⟨(R u65 Z130 65),Z1516,Z2681,Z3921⟩,⟨Z545,(R u108 (R u98 Z1827 98) 108),Z2966,Z4078⟩,⟨Z961,Z2083,Z3335,Z961⟩,⟨Z1268,(R u48 Z2333 48),Z3735,Z1268⟩⟩,⟨⟨(R u65 Z238 65),(R u127 (R u95 Z1594 95) 127),(R Z2749 u119 119),(R Z3967 u15 15)⟩,⟨Z651,Z1892,Z3004,Z651⟩,⟨(R u82 Z1008 82),(R Z2115 u97 97),Z3521,(R u82 Z1008 82)⟩,⟨Z1343,(R u63 Z2394 63),Z3789,Z1343⟩⟩,⟨⟨Z346,(R u34 (R u1 Z1666 1) 34),(R (R Z2804 u102 102) u114 114),Z3987⟩,⟨(R Z772 u111 111),(R Z1983 u55 55),(R Z3198 u61 61),(R Z772 u111 111)⟩,⟨(R u18 Z1087 18),(R u108 Z2198 108),Z3615,(R u18 Z1087 18)⟩,⟨Z1412,(R (R Z2538 u97 97) u114 114),Z3833,Z1412⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u95 Z1487 95),Z2652,Z3878⟩,⟨Z455,Z1781,Z2921,Z4034⟩,⟨(R u18 (R Z900 u2 2) 18),Z2044,(R u63 Z3271 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1212,Z2307,Z3686,Z1212⟩⟩,⟨⟨Z184,Z1536,Z2692,(R Z3940 u15 15)⟩,⟨Z557,(R u98 Z1837 98),Z2977,Z4149⟩,⟨Z967,Z2091,Z3432,Z967⟩,⟨(R u18 Z1290 18),(R u48 Z2344 48),Z3745,(R u18 Z1290 18)⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R u127 (R u95 Z1599 95) 127),Z2755,(R Z3973 u15 15)⟩,⟨Z664,(R (R Z1900 u97 97) u102 102),(R Z3017 u114 114),Z664⟩,⟨Z1043,(R u34 Z2134 34),Z3572,Z1043⟩,⟨(R (R Z1366 u31 31) u59 59),(R u48 (R Z2456 u44 44) 48),Z3800,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z401,(R u34 Z1720 34),Z2875,Z4014⟩,⟨(R u48 Z792 48),(R (R Z2005 u111 111) u119 119),Z3220,(R u48 Z792 48)⟩,⟨(R u82 Z1107 82),(R u108 Z2252 108),Z3620,(R u82 Z1107 82)⟩,⟨Z1430,(R u34 (R u18 Z2560 18) 34),Z3841,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1503,Z2664,Z3883⟩,⟨Z512,Z1792,(R (R Z2935 u59 59) u61 61),Z4063⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2063 u102 102) u112 112),Z3317,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1224,(R Z2324 u111 111),Z3706,Z1224⟩⟩,⟨⟨(R u1 Z207 1),Z1545,(R (R Z2721 u55 55) u61 61),Z3946⟩,⟨Z612,Z1854,Z2991,Z612⟩,⟨(R u18 Z973 18),Z2097,Z3489,(R u18 Z973 18)⟩,⟨(R u18 Z1305 18),Z2362,Z3760,(R u18 Z1305 18)⟩⟩,⟨⟨Z331,Z1618,Z2768,(R Z3978 u15 15)⟩,⟨Z720,(R u34 Z1910 34),(R (R Z3094 u44 44) u59 59),Z720⟩,⟨Z1059,(R u98 Z2151 98),Z3579,Z1059⟩,⟨Z1398,(R u48 (R Z2461 u44 44) 48),Z3813,Z1398⟩⟩,⟨⟨(R u1 Z417 1),(R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u114 114),(R Z2883 u55 55),(R Z4019 u23 23)⟩,⟨Z805,Z2011,(R (R Z3225 u125 125) u128 128),Z805⟩,⟨(R u82 Z1120 82),(R u108 Z2259 108),Z3637,(R u82 Z1120 82)⟩,⟨Z1440,(R (R Z2615 u55 55) u59 59),Z3849,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1510,Z2673,(R Z3897 u15 15)⟩,⟨Z532,(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z4069⟩,⟨(R Z938 u23 23),Z2070,Z3325,(R Z938 u23 23)⟩,⟨Z1235,Z2329,Z3721,Z1235⟩⟩,⟨⟨(R u65 Z231 65),(R u127 (R u95 Z1586 95) 127),Z2732,(R (R Z3963 u15 15) u23 23)⟩,⟨Z638,Z1868,Z2997,Z638⟩,⟨(R u18 Z985 18),Z2106,Z3496,(R u18 Z985 18)⟩,⟨(R u82 Z1323 82),(R (R Z2381 u102 102) u112 112),Z3765,(R u82 Z1323 82)⟩⟩,⟨⟨Z341,(R Z1630 u31 31),Z2783,(R Z3982 u23 23)⟩,⟨(R u95 Z756 95),Z1958,(R (R Z3119 u123 123) u128 128),(R u95 Z756 95)⟩,⟨Z1076,Z2170,Z3596,Z1076⟩,⟨Z1403,Z2512,Z3828,Z1403⟩⟩,⟨⟨(R u1 Z426 1),Z1763,(R (R Z2906 u119 119) u128 128),(R Z4024 u23 23)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2020 48),(R u63 Z3235 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u95 Z1172 95),(R (R u108 Z2275 108) u112 112),Z3644,(R u95 Z1172 95)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2623,Z3860,(R (R Z1469 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u95 Z1476 95),(R (R Z2645 u119 119) u123 123),Z3873⟩,⟨(R u65 Z449 65),Z1778,(R Z2911 u128 128),(R Z4031 u23 23)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2031 48),(R u63 Z3268 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1202,(R Z2297 u61 61),Z3670,Z1202⟩⟩,⟨⟨Z139,Z1521,Z2682,(R Z3922 u23 23)⟩,⟨Z551,(R u98 Z1828 98),Z2968,Z4103⟩,⟨Z962,Z2086,Z3337,Z962⟩,⟨Z1271,(R u48 Z2341 48),Z3737,Z1271⟩⟩,⟨⟨(R u65 Z239 65),(R u127 (R u95 Z1595 95) 127),(R (R Z2750 u119 119) u125 125),(R Z3969 u15 15)⟩,⟨Z653,Z1893,Z3010,Z653⟩,⟨(R u82 Z1009 82),Z2117,Z3524,(R u82 Z1009 82)⟩,⟨Z1349,(R u63 Z2396 63),Z3791,Z1349⟩⟩,⟨⟨Z347,(R u34 (R u1 Z1668 1) 34),(R (R Z2805 u102 102) u114 114),Z4005⟩,⟨Z777,(R Z1984 u55 55),(R Z3199 u61 61),Z777⟩,⟨(R u18 Z1089 18),(R u108 Z2205 108),Z3616,(R u18 Z1089 18)⟩,⟨Z1413,(R (R Z2539 u97 97) u114 114),Z3835,Z1413⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1500,Z2653,Z3880⟩,⟨Z486,Z1789,Z2922,Z4035⟩,⟨(R u82 Z906 82),Z2047,(R u63 (R u48 Z3272 48) 63),(R u82 Z906 82)⟩,⟨Z1215,Z2311,Z3690,Z1215⟩⟩,⟨⟨(R Z191 u66 66),Z1539,(R Z2697 u114 114),Z3942⟩,⟨Z558,(R u108 (R u98 Z1839 98) 108),Z2978,Z4157⟩,⟨Z970,Z2093,Z3446,Z970⟩,⟨(R u18 Z1297 18),(R u48 Z2345 48),Z3749,(R u18 Z1297 18)⟩⟩,⟨⟨Z300,(R u95 Z1600 95),Z2757,(R Z3975 u15 15)⟩,⟨Z665,(R (R Z1901 u97 97) u102 102),Z3071,Z665⟩,⟨(R Z1044 u23 23),(R u34 Z2135 34),Z3574,(R Z1044 u23 23)⟩,⟨(R u95 Z1372 95),(R u48 (R Z2458 u44 44) 48),Z3801,(R u95 Z1372 95)⟩⟩,⟨⟨Z402,(R u34 Z1723 34),Z2878,Z4015⟩,⟨(R u48 Z793 48),(R (R Z2008 u111 111) u119 119),Z3221,(R u48 Z793 48)⟩,⟨(R u82 Z1109 82),(R u108 Z2253 108),Z3632,(R u82 Z1109 82)⟩,⟨Z1433,(R u34 (R u18 Z2561 18) 34),Z3842,Z1433⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1504,Z2665,Z3884⟩,⟨Z516,(R Z1794 u97 97),(R (R Z2938 u59 59) u61 61),Z4064⟩,⟨Z917,Z2064,Z3318,Z917⟩,⟨Z1226,(R (R Z2325 u111 111) u125 125),Z3716,Z1226⟩⟩,⟨⟨(R u1 Z211 1),Z1546,(R (R Z2722 u55 55) u61 61),Z3959⟩,⟨Z618,Z1855,Z2992,Z618⟩,⟨(R u18 Z974 18),Z2100,Z3491,(R u18 Z974 18)⟩,⟨(R u18 Z1306 18),Z2365,Z3762,(R u18 Z1306 18)⟩⟩,⟨⟨Z333,Z1623,Z2778,(R Z3979 u15 15)⟩,⟨Z721,(R u34 Z1911 34),(R (R Z3096 u44 44) u59 59),Z721⟩,⟨Z1065,(R u108 (R u98 Z2154 98) 108),Z3589,Z1065⟩,⟨Z1399,Z2488,Z3817,Z1399⟩⟩,⟨⟨(R u1 Z420 1),Z1746,(R Z2884 u55 55),(R Z4020 u23 23)⟩,⟨Z814,(R u48 Z2013 48),(R (R Z3226 u125 125) u128 128),Z814⟩,⟨(R u82 Z1121 82),(R u108 Z2265 108),Z3639,(R u82 Z1121 82)⟩,⟨Z1441,(R (R Z2616 u55 55) u59 59),Z3854,Z1441⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1513,Z2678,(R Z3900 u23 23)⟩,⟨Z539,(R u34 Z1811 34),(R (R Z2961 u123 123) u125 125),Z4073⟩,⟨(R Z940 u23 23),Z2076,Z3327,(R Z940 u23 23)⟩,⟨Z1236,(R u48 Z2330 48),Z3722,Z1236⟩⟩,⟨⟨(R u65 Z232 65),(R u127 (R u95 Z1588 95) 127),Z2736,(R Z3964 u15 15)⟩,⟨(R Z640 u15 15),Z1872,Z2998,(R Z640 u15 15)⟩,⟨(R u82 Z997 82),Z2109,Z3498,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R u63 (R u48 Z2385 48) 63),Z3773,(R u82 Z1325 82)⟩⟩,⟨⟨Z342,(R Z1631 u31 31),Z2788,Z3984⟩,⟨(R u95 Z758 95),Z1959,Z3177,(R u95 Z758 95)⟩,⟨(R u18 Z1077 18),(R (R Z2191 u44 44) u59 59),Z3601,(R u18 Z1077 18)⟩,⟨Z1404,Z2513,Z3829,Z1404⟩⟩,⟨⟨(R u65 Z441 65),Z1764,(R (R Z2907 u119 119) u128 128),(R Z4026 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2021,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1178 u119 119),Z2276,Z3649,(R Z1178 u119 119)⟩,⟨(R (R Z1470 u31 31) u61 61),Z2624,Z3861,(R (R Z1470 u31 31) u61 61)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
