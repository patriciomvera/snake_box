import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2576631 : Store4 := (node (node (node (node (node (lf 1138823) (lf 136901614297269) (lf 136905372803303) (lf 126455514972206)) (node (lf 945853788350218387) (lf 1646787) (lf 4501537042520553046098) (lf 133055269191766)) (node (lf 1026919682631073954) (lf 936862535504150670) (lf 139104664527069) (lf 1026919682631073954)) (node (lf 62126769446929) (lf 977398781112287384) (lf 9664462864) (lf 62126769446929))) (node (node (lf 11208417415) (lf 9150418326558640242840) (lf 15906726115) (lf 131953610063926)) (node (lf 118209782145171) (lf 127008023109831) (lf 136905641320629) (lf 16644874360)) (node (lf 7046766631) (lf 133605092925651) (lf 974943) (lf 7046766631)) (node (lf 8855234388183685070992) (lf 16980353229) (lf 117657945423896) (lf 8855234388183685070992))) (node (node (lf 95117487743115) (lf 16980123837) (lf 139104127639757) (lf 13826023502)) (node (lf 51131384569869) (lf 14564270217) (lf 7986798647) (lf 138555109113976)) (node (lf 15772000427) (lf 14832803989) (lf 3326245) (lf 15772000427)) (node (lf 12685090997) (lf 576514084792107088) (lf 10469769244) (lf 12685090997))) (node (node (lf 11745222795) (lf 576496490592567344) (lf 1925295) (lf 16913031292)) (node (lf 105563586494608) (lf 14832771277) (lf 136905573990584) (lf 105563586494608)) (node (lf 279249568330498086) (lf 53332287348821) (lf 3309929) (lf 279249568330498086)) (node (lf 101167352135846) (lf 1892455) (lf 1876131) (lf 101167352135846)))) (node (node (node (lf 1204363) (lf 101717107875993) (lf 136905372803273) (lf 136351119769646)) (node (lf 1237015) (lf 1876169) (lf 134706483716275) (lf 1876064)) (node (lf 96218610196615) (lf 53331750412305) (lf 139104597410012) (lf 96218610196615)) (node (lf 97318524493969) (lf 14832787659) (lf 131951059927056) (lf 97318524493969))) (node (node (lf 92919001391241) (lf 12617924778) (lf 130307900137643) (lf 13087801408)) (node (lf 118209782145159) (lf 8486430125394151096454) (lf 9298276040563618513076) (lf 133056342933606)) (node (lf 15637749927) (lf 14430134419) (lf 8658067577) (lf 15637749927)) (node (lf 12148170899) (lf 139103053652125) (lf 128653061865496) (lf 12148170899))) (node (node (lf 918828891648401546) (lf 16980091053) (lf 139104396091565) (lf 1597536)) (node (lf 990895282651824268) (lf 12175328511995280900106) (lf 66528440164409) (lf 990895282651824268)) (node (lf 8633859947400709554314) (lf 4353854988144777773078) (lf 3227973) (lf 8633859947400709554314)) (node (lf 16443220149) (lf 106994141370980030466244642) (lf 133051376877596) (lf 16443220149))) (node (node (lf 13892968591) (lf 12953559217) (lf 1080992568866095278) (lf 15369617486)) (node (lf 1466531) (lf 8707854109071898132620) (lf 8389615731) (lf 1466531)) (node (lf 97318524510375) (lf 66526426882073) (lf 3277175) (lf 97318524510375)) (node (lf 1515577) (lf 531481387455791142) (lf 16241680498) (lf 1515577)))) (node (node (node (lf 1597587) (lf 136901614280857) (lf 9150666052579048063176) (lf 13087719478)) (node (lf 10268893319) (lf 1026937276964864194) (lf 134156727894194) (lf 16241279072)) (node (lf 100617059360903) (lf 114912858284177) (lf 1139544861982818492) (lf 100617059360903)) (node (lf 132504104607917) (lf 1720522) (lf 85772107743256) (lf 132504104607917))) (node (node (lf 900812294652502150) (lf 1458346) (lf 129207851638955) (lf 15369502784)) (node (lf 10268893321) (lf 5973352521) (lf 8121147507) (lf 133056611369066)) (node (lf 12416524425) (lf 7852466261) (lf 8658034801) (lf 12416524425)) (node (lf 133602945163411) (lf 6376054863) (lf 138548666662936) (lf 133602945163411))) (node (node (lf 43433863553039) (lf 139101174472877) (lf 9298226494919463764140) (lf 15704342595)) (node (lf 1286289) (lf 15772278987) (lf 4722911483303528431672) (lf 1286289)) (node (lf 11611234445) (lf 119311441649815) (lf 3211591) (lf 11611234445)) (node (lf 4353710855362368126998) (lf 8929278099347788546210) (lf 12215148598) (lf 4353710855362368126998))) (node (node (lf 7674638247921714299016) (lf 614467) (lf 16175177905) (lf 133054732320846)) (node (lf 1417379) (lf 423382350740144142) (lf 68727732084829) (lf 1417379)) (node (lf 96218744414351) (lf 103972048106303450790821912) (lf 85771570872336) (lf 96218744414351)) (node (lf 31339772715033) (lf 15638257831) (lf 105564793733166) (lf 31339772715033)))) (node (node (node (lf 13355786375) (lf 136901614182553) (lf 1925227) (lf 12214640694)) (node (lf 118207768879239) (lf 98530627489893313900199942) (lf 68727597867123) (lf 15705350250)) (node (lf 8486322024707362447522) (lf 1728595) (lf 1056831) (lf 8486322024707362447522)) (node (lf 132503030800529) (lf 53332555702301) (lf 105563317338136) (lf 132503030800529))) (node (node (lf 11476787339) (lf 68723570745373) (lf 68727060930637) (lf 133053792796736)) (node (lf 119309428007061) (lf 13490512009) (lf 7986896999) (lf 136355548954736)) (node (lf 1400875) (lf 14832836821) (lf 8657969217) (lf 1400875)) (node (lf 12416622771) (lf 436900847076180048) (lf 105563585773596) (lf 12416622771))) (node (node (lf 9731956871) (lf 4228309039) (lf 1974479) (lf 16241279043)) (node (lf 1581201) (lf 1679437) (lf 136905641107641) (lf 1581201)) (node (lf 12684992653) (lf 118761685926038) (lf 3318163) (lf 12684992653)) (node (lf 101717107957911) (lf 1876195) (lf 13825761358) (lf 101717107957911))) (node (node (lf 14161191059) (lf 1663171) (lf 132507057856721) (lf 15369683030)) (node (lf 1876137) (lf 13893198023) (lf 4722929499901061333084) (lf 1876137)) (node (lf 1450033) (lf 119311441666201) (lf 105562780467216) (lf 1450033)) (node (lf 66524816023577) (lf 1044962122311188646) (lf 117659421818926) (lf 66524816023577))))) (node (node (node (node (lf 1204359) (lf 106115288719529) (lf 136904835915977) (lf 128654538260526)) (node (lf 954862087250813074) (lf 1745091) (lf 4501537042520553046066) (lf 136353804124246)) (node (lf 1368103) (lf 1712209) (lf 139104664527037) (lf 1368103)) (node (lf 106114751783085) (lf 1117012018962530456) (lf 15369109520) (lf 106114751783085))) (node (node (lf 13355901063) (lf 9150449853405433495704) (lf 15906726091) (lf 133053121708086)) (node (lf 12282159239) (lf 118211393151111) (lf 139104664576181) (lf 16913309820)) (node (lf 11879653543) (lf 16309199059) (lf 974911) (lf 11879653543)) (node (lf 1466419) (lf 14832738461) (lf 10201333784) (lf 1466419))) (node (node (lf 95118293049483) (lf 12685058205) (lf 139104127639725) (lf 14362001475)) (node (lf 12684861589) (lf 15638012041) (lf 7986667575) (lf 12684861589)) (node (lf 11745452171) (lf 16443416725) (lf 3162431) (lf 11745452171)) (node (lf 12416622741) (lf 1859683) (lf 15369207836) (lf 12416622741))) (node (node (lf 13892706443) (lf 576496490592534576) (lf 1892559) (lf 117661569302606)) (node (lf 811043) (lf 15906513101) (lf 1121530463204868280) (lf 811043)) (node (lf 279249568330498062) (lf 53332287348809) (lf 3285391) (lf 279249568330498062)) (node (lf 101167352135830) (lf 531481937547378758) (lf 15436374118) (lf 101167352135830)))) (node (node (node (lf 1335435) (lf 136901614297257) (lf 136905372803241) (lf 138550143057966)) (node (lf 47832447000599) (lf 1745101) (lf 134706483585203) (lf 15435874400)) (node (lf 100616656707719) (lf 62127843434513) (lf 139104597409980) (lf 100616656707719)) (node (lf 106114751783057) (lf 14765670602) (lf 133050571571216) (lf 106114751783057))) (node (node (lf 110512261243017) (lf 12617924778) (lf 15772442827) (lf 113262583201856)) (node (lf 7896026202252887867526) (lf 8486466154191170060422) (lf 9150688575524852891828) (lf 136354877866086)) (node (lf 12416589993) (lf 133605092909203) (lf 8658067569) (lf 12416589993)) (node (lf 16308936883) (lf 1135028616360984732) (lf 131951596797976) (lf 16308936883))) (node (node (lf 918828892453732493) (lf 16980091037) (lf 132507057627309) (lf 1876163)) (node (lf 1237135) (lf 13893214411) (lf 66528305946681) (lf 1237135)) (node (lf 1417261) (lf 4353854988144777674774) (lf 3260741) (lf 1417261)) (node (lf 1499191) (lf 133606435250403) (lf 136349911810076) (lf 1499191))) (node (node (lf 7600842263877932630150) (lf 12953526449) (lf 1974385) (lf 126457662455886)) (node (lf 1859747) (lf 1695823) (lf 8389615723) (lf 1859747)) (node (lf 97318524510351) (lf 53332287332377) (lf 3187075) (lf 97318524510351)) (node (lf 31339772813337) (lf 15638257891) (lf 16644333688) (lf 31339772813337)))) (node (node (node (lf 873787397950750854) (lf 106115288604825) (lf 8855486620552901755048) (lf 113261912113206)) (node (lf 12282175639) (lf 1630279) (lf 134156727763122) (lf 16643981408)) (node (lf 127005875364007) (lf 132505178579089) (lf 1056891) (lf 127005875364007)) (node (lf 132503030833297) (lf 1810525) (lf 10939990040) (lf 132503030833297))) (node (node (lf 5033287691) (lf 1548349) (lf 1062978719843958954) (lf 126456722931776)) (node (lf 12416393367) (lf 14027399367) (lf 8121147495) (lf 136355146301546)) (node (lf 15637881001) (lf 14564368595) (lf 8658034785) (lf 15637881001)) (node (lf 16308920467) (lf 1576312652513853518) (lf 10940022812) (lf 16308920467))) (node (node (lf 9731956875) (lf 9298023808193998979228) (lf 9298240007367613317292) (lf 15705071722)) (node (lf 1581213) (lf 13893197963) (lf 4722911483302723125304) (lf 1581213)) (node (lf 15906218155) (lf 118211661586583) (lf 3244363) (lf 15906218155)) (node (lf 4353710855362368028694) (lf 827491) (lf 12886237248) (lf 4353710855362368028694))) (node (node (lf 5570224147) (lf 680003) (lf 16175145169) (lf 136353267253326)) (node (lf 1482915) (lf 423382350740111374) (lf 68727732084797) (lf 1482915)) (node (lf 11745452199) (lf 136903762043093) (lf 10939924496) (lf 11745452199)) (node (lf 66524279136281) (lf 15504007367) (lf 11677491246) (lf 66524279136281)))) (node (node (node (lf 10134610055) (lf 7084382990303170461848) (lf 58830516477995) (lf 15369420854)) (node (lf 118209782161559) (lf 118211393167559) (lf 112434528969722038816768052) (lf 16108003440)) (node (lf 8486285992611741450374) (lf 12470386349580669698066) (lf 1007735) (lf 8486285992611741450374)) (node (lf 132504104607889) (lf 68725987057693) (lf 10201096216) (lf 132504104607889))) (node (node (lf 13624270987) (lf 12953559221) (lf 68727060930605) (lf 136352327729216)) (node (lf 14564139161) (lf 14564335817) (lf 7986896983) (lf 138554572243056)) (node (lf 11745468587) (lf 16443449557) (lf 8657838145) (lf 11745468587)) (node (lf 12685058227) (lf 576514084926357592) (lf 13087506460) (lf 12685058227))) (node (node (lf 96216999387271) (lf 1432179870104207406) (lf 1974447) (lf 16241942642)) (node (lf 10537345169) (lf 14027432139) (lf 136904835801273) (lf 10537345169)) (node (lf 15906349229) (lf 118761685827734) (lf 3342687) (lf 15906349229)) (node (lf 101717107859607) (lf 1908965) (lf 14362632278) (lf 101717107859607))) (node (node (lf 12013723795) (lf 1728707) (lf 1085497268139327664) (lf 126458199326806)) (node (lf 1482925) (lf 113813078204559) (lf 4722929499901061333052) (lf 1482925)) (node (lf 35737416622097) (lf 136903762043033) (lf 13087408144) (lf 35737416622097)) (node (lf 66524279021593) (lf 1908841) (lf 11677728814) (lf 66524279021593))))) (node (node (node (node (lf 1335431) (lf 106115288719513) (lf 136904835915945) (lf 131953073193006)) (node (lf 954862087519248530) (lf 1679561) (lf 4501537042520552914994) (lf 138552827412566)) (node (lf 56628540203047) (lf 53331750412361) (lf 139104664395965) (lf 56628540203047)) (node (lf 97318524526737) (lf 1117012018962432152) (lf 126453501706256) (lf 97318524526737))) (node (node (lf 13356032135) (lf 9150449853405299277976) (lf 15906726059) (lf 136351656640566)) (node (lf 14429642887) (lf 127008023044231) (lf 139104933028053) (lf 128658296356966)) (node (lf 12416524455) (lf 14295916691) (lf 778303) (lf 12416524455)) (node (lf 12282405043) (lf 16980353181) (lf 15369175064) (lf 12282405043))) (node (node (lf 112710479126669) (lf 16980091061) (lf 130307900154029) (lf 14362894422)) (node (lf 14832607389) (lf 8560262142083443769480) (lf 113038991888536552793096246) (lf 14832607389)) (node (lf 15772016811) (lf 1761367) (lf 3178821) (lf 15772016811)) (node (lf 16443187381) (lf 63229100089443) (lf 128653330300956) (lf 16443187381))) (node (node (lf 11745222791) (lf 576496490458316848) (lf 1892527) (lf 13825212494)) (node (lf 1368227) (lf 15906611405) (lf 136904768684216) (lf 1368227)) (node (lf 279249568330465294) (lf 66526963769431) (lf 3309941) (lf 279249568330465294)) (node (lf 101167352037526) (lf 531481937547378726) (lf 15704809578) (lf 101167352037526)))) (node (node (node (lf 1597579) (lf 136901614297241) (lf 132506789159081) (lf 105565330604086)) (node (lf 10268893331) (lf 1876173) (lf 133605898215603) (lf 15704342624)) (node (lf 127005875314855) (lf 62128917192781) (lf 139104597278908) (lf 127005875314855)) (node (lf 132504104607919) (lf 1802450) (lf 136349106503696) (lf 132504104607919))) (node (node (lf 756688309946753158) (lf 1540274) (lf 15772442795) (lf 117660629778496)) (node (lf 1253401) (lf 8486466157489704943750) (lf 9298262528114529304756) (lf 138553901154406)) (node (lf 11879653513) (lf 16309182611) (lf 8658067553) (lf 11879653513)) (node (lf 12282388627) (lf 6510338135) (lf 133051108442136) (lf 12282388627))) (node (node (lf 1171471) (lf 139101174472885) (lf 139104127393965) (lf 15435874371)) (node (lf 1228942) (lf 15772262603) (lf 4722911483303528562776) (lf 1228942)) (node (lf 11879686315) (lf 4353854987594686316566) (lf 3293509) (lf 11879686315)) (node (lf 65424767508519) (lf 8634112179769926238370) (lf 11677319203) (lf 65424767508519))) (node (node (lf 1187857) (lf 106115490054320) (lf 16175177961) (lf 128656685744206)) (node (lf 10773348927599370633250) (lf 44535523139655) (lf 8255332459) (lf 10773348927599370633250)) (node (lf 11879702699) (lf 53332287234073) (lf 3219847) (lf 11879702699)) (node (lf 35737953558553) (lf 128108608643271) (lf 16912769148) (lf 35737953558553)))) (node (node (node (lf 10134560903) (lf 136902151184553) (lf 9150634525732254580904) (lf 117659958689846)) (node (lf 14429659287) (lf 47834058006599) (lf 133605831098546) (lf 16912449632)) (node (lf 127005875298439) (lf 132505178546321) (lf 1056887) (lf 127005875298439)) (node (lf 106114751733905) (lf 68725987057749) (lf 95667712540696) (lf 106114751733905))) (node (node (lf 11476770955) (lf 68723839311901) (lf 1941613) (lf 128655746220096)) (node (lf 14563877015) (lf 14564270279) (lf 8121147479) (lf 138554169589866)) (node (lf 15637749897) (lf 14832804051) (lf 8658034753) (lf 15637749897)) (node (lf 8929043885775664726162) (lf 53332555800657) (lf 95667980976156) (lf 8929043885775664726162))) (node (node (lf 96216999387275) (lf 4362592311) (lf 1974507) (lf 16107044931)) (node (lf 1253521) (lf 15772246155) (lf 136905641238745) (lf 1253521)) (node (lf 12685025453) (lf 118761685926086) (lf 3277139) (lf 12685025453)) (node (lf 4353710854812276670486) (lf 893029) (lf 1597603) (lf 4353710854812276670486))) (node (node (lf 5570453523) (lf 811075) (lf 16175145137) (lf 138552290541646)) (node (lf 1417385) (lf 423381800648753166) (lf 68727731888189) (lf 1417385)) (node (lf 11745452175) (lf 119311441764505) (lf 95667175669776) (lf 11745452175)) (node (lf 35737953542169) (lf 15504007335) (lf 13087653934) (lf 35737953542169)))) (node (node (node (lf 11208351879) (lf 9150449853405433594024) (lf 549498535348551754) (lf 126456051843126)) (node (lf 12282159251) (lf 127008023060679) (lf 139104933028083) (lf 16241279077)) (node (lf 8486322021408760414342) (lf 12470512450370236071954) (lf 1007711) (lf 8486322021408760414342)) (node (lf 7084346957107568115856) (lf 16980353237) (lf 13087473688) (lf 7084346957107568115856))) (node (node (lf 13624500363) (lf 12953559213) (lf 139104396091627) (lf 138551351017536)) (node (lf 7969822186296669536392) (lf 15638077641) (lf 7986896951) (lf 136355683172466)) (node (lf 96218878664843) (lf 14564368533) (lf 3350935) (lf 96218878664843)) (node (lf 12148170901) (lf 576514084926357584) (lf 113260167282716) (lf 12148170901))) (node (node (lf 11745239183) (lf 1581121) (lf 1925351) (lf 16643981379)) (node (lf 12953297041) (lf 14832738507) (lf 136905574121688) (lf 12953297041)) (node (lf 1433647) (lf 118211594469526) (lf 3162467) (lf 1433647)) (node (lf 100617327796375) (lf 1941733) (lf 786467) (lf 100617327796375))) (node (node (lf 14161207443) (lf 1859779) (lf 1990771) (lf 128657222615126)) (node (lf 1876141) (lf 13893197967) (lf 4722929499901061201980) (lf 1876141)) (node (lf 62126769446959) (lf 136903762026649) (lf 113259361976336) (lf 62126769446959)) (node (lf 106115288719541) (lf 66528037642343) (lf 11677769774) (lf 106115288719541))))) (node (node (node (node (lf 1597575) (lf 136902151184567) (lf 128108608430249) (lf 133052584837166)) (node (lf 954862087519273109) (lf 1745097) (lf 4501537041969656250418) (lf 827488)) (node (lf 100617059377319) (lf 62128917192783) (lf 139104127525053) (lf 100617059377319)) (node (lf 106114751783081) (lf 1117012018828214424) (lf 128652524994576) (lf 106114751783081))) (node (node (lf 7305658333200028598407) (lf 12685041835) (lf 130307900334251) (lf 138550679928886)) (node (lf 14429905047) (lf 7896134315035445444742) (lf 139104933028021) (lf 131956831289446)) (node (lf 11342766217) (lf 16309215443) (lf 576527830432333886) (lf 11342766217)) (node (lf 133602945179827) (lf 139103053717661) (lf 126454038577176) (lf 133602945179827))) (node (node (lf 112711552966797) (lf 12684992669) (lf 139104396091597) (lf 786499)) (node (lf 121508719730837) (lf 1663051) (lf 2039929) (lf 121508719730837)) (node (lf 15771984011) (lf 4353854988144777773126) (lf 3195205) (lf 15771984011)) (node (lf 12685058197) (lf 106994141352965631956762658) (lf 131951865233436) (lf 12685058197))) (node (node (lf 13892706439) (lf 12953559225) (lf 1695919) (lf 13825253454)) (node (lf 1400995) (lf 14832738445) (lf 1121530463204868280) (lf 1400995)) (node (lf 279249018239107086) (lf 53332287348761) (lf 3252619) (lf 279249018239107086)) (node (lf 100617260679318) (lf 531481937547149350) (lf 16107462768) (lf 100617260679318)))) (node (node (node (lf 1335443) (lf 136902151184565) (lf 136904835670185) (lf 12214362166)) (node (lf 100615582834835) (lf 1876181) (lf 134156727894226) (lf 16107044960)) (node (lf 127004935774343) (lf 62128917192721) (lf 139104060407996) (lf 127004935774343)) (node (lf 106114751766673) (lf 1802442) (lf 138548129792016) (lf 106114751766673))) (node (node (lf 900803498022609030) (lf 1540266) (lf 15772246187) (lf 12885688384)) (node (lf 10268893333) (lf 1646665) (lf 9298276040562678857908) (lf 131957099724906)) (node (lf 15637815465) (lf 8929188018558074372242) (lf 8658067521) (lf 15637815465)) (node (lf 16308953267) (lf 6510338127) (lf 136349643374616) (lf 16308953267))) (node (node (lf 25839664226311) (lf 106115557073053) (lf 8855504637150434525356) (lf 15436636262)) (node (lf 1286297) (lf 13758980235) (lf 4722911483303528562744) (lf 1286297)) (node (lf 12684992683) (lf 119311441748119) (lf 3342661) (lf 12684992683)) (node (lf 4353710855362368127014) (lf 8929260084949279064226) (lf 11678277678) (lf 4353710855362368127014))) (node (node (lf 360314359609671692) (lf 581699) (lf 16175177937) (lf 131955220676686)) (node (lf 1384611) (lf 423382350740144198) (lf 2072701) (lf 1384611)) (node (lf 11879702695) (lf 66526963769369) (lf 83572547584016) (lf 11879702695)) (node (lf 66524816023607) (lf 15638257863) (lf 100067235512366) (lf 66524816023607)))) (node (node (node (lf 11208302727) (lf 136902151184537) (lf 9150666052578913616040) (lf 12214599734)) (node (lf 100615582834823) (lf 56630687948871) (lf 2007157) (lf 15436914790)) (node (lf 6715398561535624495238) (lf 941365585509941392) (lf 1056863) (lf 6715398561535624495238)) (node (lf 132504104607913) (lf 68725987057741) (lf 100065759117336) (lf 132504104607913))) (node (node (lf 13624254603) (lf 68723570810909) (lf 68727060930667) (lf 131954281152576)) (node (lf 14563877013) (lf 15638012103) (lf 8121147447) (lf 133057014022256)) (node (lf 8560118009301034123400) (lf 16443416787) (lf 8657969249) (lf 8560118009301034123400)) (node (lf 7852236853) (lf 4722803383716721393744) (lf 100066027552796) (lf 7852236853))) (node (node (lf 113809185431691) (lf 4362592303) (lf 1974503) (lf 16107724912)) (node (lf 1581209) (lf 8634004080183119200394) (lf 136905641238713) (lf 1581209)) (node (lf 15906250925) (lf 972895731106496662) (lf 3211609) (lf 15906250925)) (node (lf 101717107957927) (lf 958565) (lf 13825064995) (lf 101717107957927))) (node (node (lf 12013707411) (lf 1630403) (lf 16174948529) (lf 14362083414)) (node (lf 1482921) (lf 114912858300559) (lf 68727329366109) (lf 1482921)) (node (lf 792729753094504590) (lf 136903762043081) (lf 100065222246416) (lf 792729753094504590)) (node (lf 35737953443865) (lf 15503777959) (lf 113261375242286) (lf 35737953443865)))) (node (node (node (lf 13355835527) (lf 9150449853405433594008) (lf 549498535348551722) (lf 128655075131446)) (node (lf 14429642899) (lf 118210990497927) (lf 136905641320661) (lf 16242221170)) (node (lf 8486322024707295297670) (lf 14430150867) (lf 1007679) (lf 8486322024707295297670)) (node (lf 8855301943827497320616) (lf 14832803997) (lf 113259898847256) (lf 8855301943827497320616))) (node (node (lf 909820592747806859) (lf 12953559197) (lf 132507057873101) (lf 13825065027)) (node (lf 1286173) (lf 15638143177) (lf 7986798679) (lf 138554706460786)) (node (lf 11611234443) (lf 16443482325) (lf 3178789) (lf 11611234443)) (node (lf 16443154611) (lf 576514084926324816) (lf 117658213859356) (lf 16443154611))) (node (node (lf 13892722831) (lf 576496490592567352) (lf 1925327) (lf 16644595832)) (node (lf 12953264273) (lf 15906480331) (lf 136905574121656) (lf 12953264273)) (node (lf 34637770743847) (lf 1777753) (lf 3309923) (lf 34637770743847)) (node (lf 828762948696850582) (lf 2007269) (lf 1335392) (lf 828762948696850582))) (node (node (lf 14161436819) (lf 11953940565911115726914) (lf 63228563054643) (lf 131955757547606)) (node (lf 1876149) (lf 13893165199) (lf 4722929499900524331068) (lf 1876149)) (node (lf 62125695688721) (lf 136903761928345) (lf 117657408552976) (lf 62125695688721)) (node (lf 101717107974297) (lf 108807751488355205353373736) (lf 15369355310) (lf 101717107974297))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ea361c32706a9 0x17c2362c58102fe 0x15e2363c17f0302 0x1b26363857502fa) (w 0x1b2e18383af05dd 0xf8a366c2bb0521 0x5ec13146cf8966 0x1b4e08283e88da3)) (q (w 0x1b5634583fd0d25 0x16aa36bc36f0b4d 0x1b6635c868f06de 0x1b5e35586d70d15) (w 0x17ea36dc2bb070d 0xa4236ec257028a 0x12cc26646df86f2 0x9542f746e187fa))) (q (q (w 0x12cc29346e384ae 0x9540f781ce8dcb 0x78408183e48dcf 0x1bae08281608dd3) (w 0xefa376c17d04c5 0x12d433d46ef861e 0x12fc34146f18966 0x17e2379c6f10d56)) (q (w 0x189237ac609096a 0x185237bc4b50986 0x1bde37b8683096e 0x1be625984b70c39) (w 0x1be431284c10d55 0x1bee1b283be8df3 0x1bf607481b30025 0x12ba37fc0a70199)))) (q (q (q (w 0x5c0184701838a 0xacc15d835a8e07 0x1c1e1fe84d28e0b 0x142a384c4b30a52) (w 0x1392385c14f02a6 0x8fc31e470d86f6 0x176c009470f8496 0x1a430947118c8a)) (q (w 0x18400947138bde 0x1c562f786110ba2 0x4a38bc52f0d29 0x4a38cc5ed0cc2) (w 0x4a38dc6290ba6 0x18aa2efc5df0c92 0xb2c1c7471d85a6 0xdd436f42cb8742))) (q (q (w 0x177c031866486eb 0x198c03180128dbf 0x1b7c1d686450bb6 0xebc1d886768e3f) (w 0x74a38fc71f0e43 0xeb4316472383d2 0xeb42fd47258c5e 0x119c2f847278bf2)) (q (w 0x178400947298c56 0xf741ef85088bc3 0x18b4261860c8e57 0x18442e880128e5b) (w 0x18540f786828ba3 0x130c313472f8c5a 0x1cce1d082908e63 0x185c30a83650c49))))) (q (q (q (q (w 0x1cde09481008e6b 0x185c31781ef0d25 0x1cee03480cc8e73 0x1cf633b84b50d25) (w 0x40239fc4e909f9 0x142a2edc6790bb6 0x4023a0c3dd07be 0x15022f6c6a30bda)) (q (w 0x138229ec0ed0a7a 0x5341154541893a 0x1cda3a1c23d04da 0x138427283df0942) (w 0xf7c248473781ca 0x8b23a3c3d90e8b 0xca41ac47498482 0x1d36031871a8e97))) (q (q (w 0x17da3a7c62b0652 0x79a3a8c06300c2 0x3323a9c0e501d2 0x18406647558166) (w 0x1d363a6862a8eaf 0x1d6613b827b06b9 0x1a43adc2590be1 0x1c4a3aec62b0c1a)) (q (w 0x1d763ae825704aa 0x1d7e31782550c2d 0x1d8630684b70c75 0x1d8e30b84b70d25) (w 0x1d9631684bb0c71 0xef23b3c49d0921 0x127426e4769875a 0x14b429486928ed7)))) (q (q (q (w 0x14c429b86928edb 0x18bc299863a8edf 0x14ec29a86928ee3 0x14cc31247718ee2) (w 0x31c04247738c2e 0xaaa063c1c70682 0x13a429342ab84ee 0x16d411a860a8683)) (q (w 0x171411a86b48eeb 0x173c2fa80128eef 0x1d643a980128ef3 0x19042ec80128ea7) (w 0x1dee1e2868c8bb3 0x1aaa042c1bd0109 0x123a0dec68b0a66 0x46a3bec3d907be))) (q (q (w 0x12e4340411b81ca 0x14cc35c477f897e 0x8aa3b7c76f0d1e 0x137a3c0c23b034a) (w 0x78a3c1c3db07be 0x18223c2c08f035a 0x13423c3c5f906ca 0x8d412f47898932)) (q (w 0x88c07b821e8f17 0x3d407d8220843f 0x149428b86d08447 0x1e3e06782528f1b) (w 0x87607a80fb0439 0x6723c8c1ad0459 0x49408c419d8256 0x1e4e18c84808233)))))) (q (q (q (q (q (w 0x13e23cac36f09a1 0xb841d54797886e 0x1e6e0d184828f33 0x4a110c0d70441) (w 0x11423cec0a5013e 0x145c383445187ba 0x6e40e0822c8e0f 0x8c40a781488f3f)) (q (w 0x7cc2d147a1845a 0x72c349873901ae 0x18ac06b859e8f47 0x1e9e06b85a08f4b) (w 0x1ea635981ef0c69 0x1eae11e814d04d9 0x1e523d6c23309fd 0x10dc27f479583e6))) (q (q (w 0x1ec624c84fc8f5f 0x12123d9c49709f5 0x9a411747b58932 0x1ee60f981d28f6f) (w 0xeaa3ddc23304bd 0x7bc2d747bd866a 0x7bc2f847bf83da 0xebc33847c18bde)) (q (w 0xebc30947c38d22 0xebc33947c58c2e 0xebc34a47c78d26 0xf41c847c98cea) (w 0x1f3601e82308f97 0x59a3e7c10503a5 0x19c38f47d1820a 0x3ac1ec83ce8fa7)))) (q (q (q (w 0x1f560d18230879f 0x1f5e33283ad0cc5 0x98a3ecc10502c9 0x4140e747db83de) (w 0x1f7e24b85088fbb 0x1902399c39d0e65 0x1f5a3f0c649075e 0xca41c847d78e42)) (q (w 0x1f9629287d08fc7 0x1f7a3f3c33b0955 0x1cca3efc481086a 0xebc2ec47e98536) (w 0x7cc3d347eb8bbe 0x168a3d3c1cb0e5e 0xcdc19747ed8f72 0x1fc6101826c8fdf))) (q (q (w 0x73a3f9c30f0781 0x8cc13047f58346 0x1fe602f80e08fef 0xe423fdc33f0a1d) (w 0x19aa3fec27904f6 0x1e923ffc68b075e 0x1e8c0f781f3075e 0x22c2d147a58f8e)) (q (w 0x19c03487789003 0x201616883909007 0x8c43d0c0e70f41 0x2026120850c900f) (w 0x202e302817b0b11 0x202a406c36909a5 0x202a407c15d02fa 0x1484383480b8d92))))) (q (q (q (q (w 0x204624b84ce8e0f 0x8406648138a1a 0x7cc31d481580ce 0x70c19e8086902f) (w 0xc9c1c848198102 0x20761d7862e9037 0x1d3e066874f0721 0xa4240fc3fd099d)) (q (w 0x19c3a648218672 0x137431d474d8c56 0x1c72411c4970932 0x740664825875e) (w 0x20a6151835c904f 0x20ae29285210f71 0x1d32416c2fd0199 0x892417c35d0652))) (q (q (w 0xb741c6483181ea 0x20b440e862a9067 0xa4241bc38f106b 0xb841ae8705066a) (w 0x20de41b86310c52 0x18ac41b882f0601 0x2076392881d106a 0x137427281c50959)) (q (w 0x20de24c84ce905f 0x18ac41a82a30e9d 0x1c9440e862f075e 0x208c3ca863a8547) (w 0x3841d2863d105e 0xb8414882bd0622 0xd4c1a783350602 0x183431885210a2e)))) (q (q (q (w 0x2542cc8063014e 0x20941c7881b0c72 0x18ac2e986290f3a 0xe44151862f075e) (w 0x18a4317879d104a 0xf92151c2a30ba6 0x6e4116474f820a 0x208e270863a903b)) (q (w 0x1e72412c3270719 0x107241ac5d30c52 0x41441547df8fbe 0x20e60dc821a9057) (w 0x137427081330825 0x20f629083e69077 0x1e7441fc2d50721 0x1f522e9c5d30c52))) (q (q (w 0x1e760b081d50272 0x46a151c2a30e49 0x21060f18725824a 0x164c009484383ce) (w 0x11841e645938b3a 0xff43a7459d88ca 0x14140e484ae8e9f 0x1d3e290874e908b)) (q (w 0x20ba077c0ef0025 0x1242423c4dd07be 0x6bc0f348498786 0x21360bf81649097) (w 0x6bc118484f8afe 0x214e11e822e90a3 0x75242ac49d0a11 0x215e08285210a4a))))))) (q (q (q (q (q (q (w 0x94a42cc40f09b9 0xf3242dc5050392 0xebc34643cd87b2 0xebc2fd485d8cda) (w 0x14ec31e485f8bee 0xad415348618a5a 0x218e1938358854f 0x21961d082cd071d)) (q (w 0xe34433c33f091d 0x20fc30148698646 0x144c12f486b89da 0xddc26e486d8a3e) (w 0x4cc270486f881e 0x1f040e8487189ba 0x1c23e0c5ef0c12 0xe42439c2e105ce))) (q (q (w 0x12dc3ca48339066 0x21d60d784948f2b 0x1e2a43bc4b10a4d 0x122c255478b8a5e) (w 0x14d412f4879837e 0x21f629c852690f7 0xe44218c4310461 0x220618382f090ff)) (q (w 0x220e27584370839 0x4c400c82b90061 0x6fc0e4822a8033 0xff41b784d2910b) (w 0x2226150835c910f 0x1242445c1f909a5 0x22c1a5488d835e 0x224618482f0911f)))) (q (q (q (w 0x2142449c233045d 0xdbc1dd4895828e 0x22661fd83e2912f 0xeea44dc309077d) (w 0xa5c1a5489d8726 0x22861cd83ba913f 0x228e085820903c9 0x18122a7c54f04fd)) (q (w 0xff436748a58dc2 0x22a603180cc914f 0x1bf2455c421091d 0xbc09b48ad828e) (w 0x22964528600805f 0xd62457c0b50199 0x1382458c3550046 0xcfc45548b3841a))) (q (q (w 0x9b2455c4230716 0xaa41aa48b5832e 0x125c27c48b79162 0x22ee1af83b69173) (w 0x7840f180210235 0xb9416f838a917b 0x17d44558291117f 0xc1c1db48ab8bfe)) (q (w 0x230e14b83469183 0x2262462c3ad068d 0x8642af84e50792 0x12842a681010ab2) (w 0xd8441d859504fe 0x23141af836306ce 0x17cc22f85f7052e 0x17fc2fe85cf0b9a))))) (q (q (q (q (w 0x22ac18c841908fa 0xb642228601097e 0x10fc2fd83270bf2 0x17d445583230522) (w 0x117c2fb43c98bfe 0xf243c388c30abf 0xc9c2fc84bf075a 0x180445583190bf6)) (q (w 0x15742b585448793 0xb1c177454584fe 0x173e09581e48abb 0x78a44cc20303c1) (w 0x11741e448ab80fa 0x15262a4827e8793 0x2152462c40109b9 0x20cc14848c7913a))) (q (q (w 0x2152464c5ff0bea 0x4a420948cb8e66 0xe1a467c4e5119b 0x23461aa835d0136) (w 0x12ba2a6c54d04fd 0x234e2478495037e 0x97a367c2970d9d 0x14c426648d583f2)) (q (w 0xffa46bc3fd0966 0x4861f183e90242 0x10ac41d83390715 0xa5c36543ff88aa) (w 0xb1c16885f711b3 0x123c2ff83fe91b7 0xf8a1ffc8c9093e 0x115430243e3852e)))) (q (q (q (w 0x17e414b86cb11bb 0xb1c16885f7116e 0xcec30085f50716 0x237e2fd88c9067e) (w 0xce4247842b0715 0x1b3a464c8df1192 0x22dc30285f907fa 0x17d422f84550bee)) (q (w 0xf0c1ff86090c02 0xffe46488df091e 0x1b8a367c1af0dc5 0x14cc2fd48c9814e) (w 0x23861c983bc91bf 0x8b2471c23304d9 0x236c1c848e5847e 0x239e3c383be91b7))) (q (q (w 0xd521ffc45d07fd 0x14ac29348e98542 0x23b625f88c291d7 0x1822477c1f910f5) (w 0xa4c17948a5914a 0x23ce0f6826291e3 0xf3a47ac20709c1 0x49c38143cf84fa)) (q (w 0x21603b80848e07 0x45a1e6c0eb0799 0x39408f411781ca 0x12ae1ef84aa823f) (w 0xf42256c3df0959 0x9dc15643d181d6 0x6d607481b4855b 0xcba0a4c0e70291)))))) (q (q (q (q (q (w 0x39408e432f84f6 0xaa613b82a8823b 0x1c02254c3df0951 0xf7c257470187be) (w 0x113e1ee844e895f 0x104216bc27905ad 0xf6c209441187b6 0x105e1ed84168827)) (q (w 0x1052229c3dd08a5 0x974405441587b6 0x200e03188029017 0x1fba08cc0e50231) (w 0xf7c3f347ef84f6 0x1676075859c8fcf 0x21e2153c277054d 0xcfc422487987be))) (q (q (w 0xb2613882c8908b 0xc7224dc3d70935 0x9cc18d431d84e6 0xa6613782988637) (w 0x1e52071c0e3078d 0x25c45143c78a66 0x1e5629b86ee812f 0x1b823d3c7a70d05)) (q (w 0xeb41a546e18a6a 0x23de29d83ba9147 0xeda47cc3af077d 0x14bc1a048fb8a6e) (w 0x221e29988868683 0x149a447c367111d 0x14dc3f948fd8986 0x3b629f80ec8fe7)))) (q (q (q (w 0x9fa12dc54304b5 0x152c13f453f8a8e 0xece2ad83b284ff 0x96a262c5690989) (w 0x15b429f425b8ad6 0x150e2b385488a7f 0x153213fc56304fd 0x39400945478ab2)) (q (w 0x3ce079801281cb 0x4a075c0eb0025 0x3a400940e781ce 0x3c6078801281d3) (w 0x4a2a4c5e30025 0x179c009454b8bd2 0x15662d980128a9b 0x4a2adc5eb0025))) (q (q (w 0x15cc00945638bca 0x1600281008027 0x402005c00b0201 0x1754080400f801e) (w 0xf4c13a80e28203 0xf4e32585e081c7 0xf422b3c27d0799 0xf642ce43d187b2)) (q (w 0x15ae19b88788ad3 0x3aa2b6c3df1089 0x192c08040eb84fa 0x152632785488203) (w 0x15322a5c65b0a95 0x16ec2ac454d8cae 0x156e32f855a8ab3 0x4a2b1c6530ac5))))) (q (q (q (q (w 0x12dc37340138af6 0x15ee1d788808ae7 0x223a2cec4b3110d 0xec447645b38986) (w 0x5e00b811a8b77 0x3a22eac01d03cd 0x9b22f0c00b000a 0x1f442145e389ae)) (q (w 0x53c0a445e58006 0x17a600488068bcf 0xd222f5c2cf071d 0xb3c2f346e78116) (w 0x21161c78231045a 0x219a43cc4eb0a4d 0xcdc24a4867866a 0x118c2fb48878922))) (q (q (w 0x1bd637a8526911f 0x23fe286815b089d 0x522480c4570c09 0x143bc49038072) (w 0x2122482c00b001e 0x2740f148498346 0xbc2484c1b1120f 0x904287490b858e)) (q (w 0x2840548778921b 0x244609181e0921f 0x2142489c3190719 0xe3a3d0c1af0f42) (w 0xf14240491585be 0x83c10a8904922f 0x2743bc49198bfe 0xcdc286491b8146)))) (q (q (q (w 0x247e24b8480923b 0xe3a17cc2f906a9 0x1174300492185a2 0x249624c88d69247) (w 0xe32493c4630c01 0xc641a349298666 0x24b627685269257 0x7a4131492f8c06)) (q (w 0x24ce18f838c9263 0x149a49ac93109c1 0x24e630089378972 0x129447fc8ff0a11) (w 0x24f625285089277 0x1792497c45f125d 0x72425545e580fe 0x250600f835c927f))) (q (q (w 0x24fe284893f0a1d 0xee2482c5ff1209 0x230430249438612 0x251604a83589183) (w 0xe9e1d383a90521 0xd6a4a3c09506b5 0x128c24849498136 0xd2c039831c9297)) (q (w 0xb7c16b4073868e 0xffc157827e863b 0xd1c03983190aaa 0x1ce30385f30bfa) (w 0x120c24080750635 0x10f4499893e80eb 0xbbc01982c8855f 0x2094303403385e6)))))))) (q (q (q (q (q (q (q (w 0xe4c30485270962 0xa4c1ad42c98dea 0x12cc22b86008637 0x182429382c91182) (w 0x1bd616a881a8593 0x218a3cbc4990f2d 0x12c42f786070136 0xdbc2ca8527096e)) (q (w 0x1824164835f0f0e 0x24ce1c9838c8593 0x2536276845d0c05 0x181a4a7c2d5071d) (w 0x180a4a6c2c9129a 0x254e276895188aa 0xc1c1db892b1265 0x180414b89530c0a))) (q (q (w 0x1e1c2fc851b129a 0x2f24a6c2c90c0e 0x1344854955810a 0x23ea485c0cd071e) (w 0x25663028957860e 0x5224adc307077d 0x8c24aec2310492 0x122c4ae495f8292)) (q (w 0xb5c16f85090a1e 0x180c275860b071e 0x35c0d187c092c3 0x33411880890156) (w 0x90411747c18a36 0xec42887c092c7 0x2584000838f007a 0xb2422e82eb065a)))) (q (q (q (w 0x8b23e0c94d071a 0x23024a6c50d0916 0x1e1c3e0839308ae 0x230644e838c8f83) (w 0x72425749618f0e 0xa5c495896092cb 0xb2428d87c10c02 0x18123e0c7870bf2)) (q (w 0x180c157896192b6 0x181c274860b09da 0xd6a4b3c2c90f82 0x6ec0da4969854a) (w 0x8c44b6c22f12d7 0x264183890a92df 0x16541c683290ef2 0xabc302896706de))) (q (q (w 0x13b43058603129e 0xb24304860709d2 0x2663e088250f82 0xabe16489530c0d) (w 0x18144a9c3070779 0xabe04c8393055e 0x254630584eb12a1 0x141440d803d045d)) (q (w 0xf3424a848f0dfa 0xc9c22a829f053a 0xd541af889c92cf 0x17d44a8873312ce) (w 0xd524a8c3270bfe 0x22ee18383931176 0x22ec149855d1035 0xc9c4a88605060e))))) (q (q (q (q (w 0x1f041648099055e 0xabe0a3822e8133 0xcbc164c07f0bd1 0x8f40a0822e8abb) (w 0x68c18c84848bd3 0x22ee16b838e8f83 0x25461c6832f0012 0x142a4b3c1af03c1)) (q (w 0x7a426948119022 0x25c6124890489a7 0x17ea4b9c1af0459 0xe6c1de40998132) (w 0x25de0f4825e92eb 0xe7e1d1839f0521 0x20ba4bcc0a512d1 0x117449c497b856e))) (q (q (w 0xa7c1ad497d8c0e 0x25fe18388dc853f 0x242a4c0c20704d9 0x12f42fc85ef014e) (w 0xc1c485c5270976 0x10724c1c4570c0a 0xd04305441d89ee 0x13dc06c85f089ef)) (q (w 0x13de25c83090aea 0xc64163841d0901 0xef24c2c38d071e 0x12e41e2898509ee) (w 0x182c30189830c02 0x13de4be85fb0c0e 0x121a4c1c4470a11 0xb1c3ef49139226)))) (q (q (q (w 0x1f7e1c6838f0632 0x115c30084b9078a 0x261630183070c0a 0x181c4c2890b0c0d) (w 0x13de4be85fb09ee 0x24e447083071201 0x13de2fd860709ee 0xa440538377053d)) (q (w 0x1de419781b511c3 0x14240dd807f094a 0x10bc211822f0462 0xe341c785ff0bea) (w 0x242e04c8865129e 0xa5c46dc92b11b5 0xd6404f87789273 0x23c2435c86b1162))) (q (q (w 0x23c6066835b009a 0x10cc4bec507045d 0x23c40528779028e 0x182c43583890652) (w 0x21ae276860309d2 0x1654066808d065d 0xb1c1b3804d0722 0xa5c46c893905e6)) (q (w 0xddc43548d98bf2 0x146c22a860511b2 0xe7422e83cf0c02 0x17d42ff873312fe) (w 0x13b430184e90c16 0x182c301890b0c0e 0x26427b84e909da 0xa4227bc5fb0c0e)))))) (q (q (q (q (q (w 0x25a2435c37706e6 0xd841db48d98152 0xdf41484361872a 0xb84366437d86fe) (w 0x102441746cd8672 0x12b4270490b850e 0x26160e089049273 0x1d24c3c21709c9)) (q (w 0x48414b82ed083a 0x4940ed811680eb 0x13941ad83f90042 0x9242874121853a) (w 0x91428642ed8886 0x16cc2f7441d894e 0x241410c820b0b2a 0x262e22e83ce9313))) (q (q (w 0x263614382bd105d 0x13824c7c1ad03cd 0x72425649918402 0x265610584e49327) (w 0x3dc2564997880a 0x12fc49149998826 0xc9c1ff499b8bf2 0x180425f85f906ee)) (q (w 0x267604c84f708ba 0x26424cfc2b706a9 0x13042f749918942 0x11741ac8601121e) (w 0x125237ac3270dea 0x1bd44cd490f865a 0x232a37ac4f7133a 0xf262ff85f50792)))) (q (q (q (w 0x112e225819308f5 0xf324cdc15b0a19 0x255c24786050802 0x26761af85f509aa) (w 0x268624784570799 0x15d40cc844b1209 0xedc181830908f6 0x255c30289a10942)) (q (w 0x21ac45f835f133a 0xc9c2fa85ff0132 0xe8442a499d89ee 0x256620089589343) (w 0x1804480835f12ad 0x1bd44ce85f9097e 0x151407149578bf6 0x38e1778883052a))) (q (q (w 0x17ec183835f077d 0x17e425f86011202 0x255c1c984f7104a 0xc9c45f886a852b) (w 0xd7c20089608a8b 0x123c21b88b89107 0x22dc20083ed0c0a 0x180c17585f5056e)) (q (w 0x22fe1aa83930c16 0x20941c988b909b9 0xa4245cc60b086e 0x7642f7495785c2) (w 0x18041e684c1092a 0x22e430284e508ae 0x20941938359117e 0x22e6301851b0bea))))) (q (q (q (q (w 0xd9c24b88b30b29 0x181421b895909f2 0xe4c1c548b38802 0x22cc1cb80e3058e) (w 0x13dc23e85f30bfa 0x1004302830706c2 0xefa071c6010132 0xd86106859506ce)) (q (w 0x32404180af03c5 0x125c24584fb0466 0xe6c2da804709c2 0x264445989050726) (w 0xc8c148832d080a 0xd842fa85ff0806 0x10043028307086e 0x180427b809901c6))) (q (q (w 0x13941b08098808f 0x130c2f78047060e 0x13dc45c85f9097e 0x146c301860b0132) (w 0x17e425f86011202 0x11e04c84f71172 0x2094193899f0e65 0x2152057c5ff0bea)) (q (w 0x100c48287331336 0x12fc2f786011322 0x21c405785f90986 0xa54023849d09ba) (w 0x13dc2ff85f50dea 0x180a023c5fb0132 0xddc1ff80af90f2 0x13dc0238099064e)))) (q (q (q (w 0xa5c495848e81c7 0x17ea14ac601079a 0xa5c1af804711b6 0x38c2fc845d0c02) (w 0x11c30580af11ba 0x21ac22088c681c7 0xd7c2fd85ff0bea 0xd8627b80e30132)) (q (w 0x143422181c11311 0xa5c1db839310aa 0x25fc26f845d0c02 0xd842fc83c9057e) (w 0x26424e835f0bf6 0x26821b0c4f701c6 0x17ea1dbc86b0a8a 0xffe1af83c98776))) (q (q (w 0x7a448c825f0be1 0x8cc0ad888309be 0xffc1c988550a1a 0x13dc071849d0bf6) (w 0xedc2fc82950132 0xd7c071849d06c2 0x26427b85ff0bea 0x11c29340e3808e)) (q (w 0xd8614b8922852b 0x1cc2a983630a85 0x17f420c83610066 0x1ca019c47d0be6) (w 0x11f41b08033076a 0x1ce4a985fa8067 0x182c275860311ba 0xe540194361852a))))))) (q (q (q (q (q (q (w 0xe4c41285f9072e 0x182c275860306c2 0x13dc2fd8047052a 0x11e224850a8067) (w 0x215214ac1c112e1 0xc8c3998291088e 0x11541e6848f06c3 0x1cc30284010812)) (q (w 0x127426e85ff0bea 0x26427b80e30066 0x14340ad898480e7 0x1384039839310aa) (w 0x38c019849d10e2 0x9b2019c09909ee 0x6bc45e4073847a 0x38e06985b48133))) (q (q (w 0x104a1b1c0330abd 0x129441d43b5825e 0xcdc14843ff850e 0x102c200811a89ef) (w 0x151625282908a87 0x249a2a9c4430a15 0x157e01985f70972 0x223a373c3670dcd)) (q (w 0x24ec14846f58066 0x1ccc49e829090f3 0x223e18783bc9107 0xcc2fb855f125d) (w 0x724116455f8c0e 0x22e61cf838e9167 0x1cfa45fc56b0a21 0x14fc2a8473f8932)))) (q (q (q (w 0x94412689048aa3 0x236e120822a918f 0x126e2a385650935 0x73a2b2c2dd1041) (w 0xcc424d48dd83d2 0x2841ac41b7836e 0x127c247449b8656 0x13e2491c3211203)) (q (w 0xac418684ff036e 0x117c3018437077a 0x11f42f985fd0a36 0xcb41c841b78c0a) (w 0x2be1b180ae861b 0xcc2fb860b036e 0x6de1e4855f0bf6 0x24143858295045d))) (q (q (w 0x1bd41e684910372 0x1274270887106c6 0x157c2fa8609036e 0x25220dbc3c906be) (w 0x12dc30085ef0542 0x2bc30543cd8966 0x1e1c1b78595079a 0xcc2fb835f098e)) (q (w 0xf360db85fb0792 0x17d436187e91049 0x131c3c383cd0bfe 0x17dc1e4835f036e) (w 0x6de2af85fb0066 0x6dc01984590bed 0xf260d98230836f 0x24da1e6c3230719))))) (q (q (q (q (w 0xcc2fb892709d2 0x209227fc60b0c0e 0x6dc27f87e98726 0x180425f80ae89ff) (w 0x182c27f85f90dea 0xd6c03e88e8815f 0x111c49f44ff8542 0x86427248e98516)) (q (w 0x12744524927880a 0xa2c22748a5892e 0x157c3f481b69257 0x24be3ca85748fd3) (w 0x21c427082950a19 0xa561af8787093a 0x14340ad82cb089d 0x229401985f70a12))) (q (q (w 0x1bd414a836308b2 0x17dc057855f0fd2 0x6dc1c985fb0066 0x2be1ba89468067) (w 0x6de193829b06a9 0x142a14ac4a709c1 0x135414888c705ca 0x17fc2fa82bf0816)) (q (w 0x111c2a2429b8672 0x102c463850f0a1a 0xd8e2ff85f50812 0xb84285833f0521) (w 0x11e42058363118e 0x11e62ff85f5057a 0x142a281c50304d9 0x11b423a88c70bc6)))) (q (q (q (w 0x129c26f45458816 0x6440cb8919120a 0x246428184de8abf 0x1372281c55f0892) (w 0x11ea2f1c5090d9a 0xd8c281c55f0a06 0xd8c14d850286c7 0x14cc304853b0be2)) (q (w 0x14b430585370c0a 0x111c49482908537 0x180c18c891686c7 0x181c24b838b0c02) (w 0x142416d845708aa 0x1b341b1888310aa 0x1814305829b0576 0x14cc29b852d0c12))) (q (q (w 0x145428985ff0bea 0x182214dc5fb0066 0x1514281436391be 0x17c430486050c16) (w 0x14ec29985370a5a 0x17ea281c0330bf6 0x1516019860b0a5a 0x231c2afc21509c9)) (q (w 0x246427246f58a1e 0x1bd623c86f50892 0x181c159879306a9 0x17e41b383b88fd3) (w 0x180c30383c50fd2 0x115424b849d0c02 0x261c26e859508ae 0x11e418185150a26)))))) (q (q (q (q (q (w 0x17c437a87330726 0x17fc2a2829b0a76 0x14dc30285030bea 0xcc1b185fb0066) (w 0xd8e0ab850a8067 0x12b21dcc30f12e9 0x140e26f84798676 0x13ea2a2c39b09f9)) (q (w 0x1cfa27dc51f0a32 0x223c2ba46f58a32 0x231e28c83ba914b 0xcc28c80d91149) (w 0x38a452c5fb0c0a 0x17ec30588a50736 0x8403e80e481c7 0x237e05280cc914b))) (q (q (w 0xe3a43fc87f0929 0x50c1174937913a 0x24f609c81629277 0xca41ae82fb0721) (w 0x25260fc8624928f 0x8c24acc0950b2d 0xdbc4ac4961828a 0x1e524acc6250e6a)) (q (w 0xeb41df497186de 0x51c118497f86ce 0x261e0c08260930b 0x9823d7c4eb0f5d) (w 0x6ec118498982fa 0x2c2e84991845e 0x15da4cec61b001e 0x144ce499f8612)))) (q (q (q (w 0xcec199848e933b 0x268e125822e9343 0x3324d2c145045d 0x6ec28649a7811a) (w 0x26ae19c89289353 0x8aa4d6c30911f1 0xa1c1c249af8356 0x186c4ce43838706)) (q (w 0x26760d9822c870b 0x124247dc51d11f5 0xe124d8c1ab0942 0x8c24d9c23d0476) (w 0x1744cf49b5927a 0xb12389c5ef0e26 0xe4416b82fb05ee 0xbde1c687330742))) (q (q (w 0x5924cfc7330719 0x14843ef49b78206 0x266441d47df8a3a 0x6fc0da482f905e) (w 0x247e48f84dc9333 0xd6a4dcc3fb07c9 0xe324ddc355114a 0x14940b249bd8672)) (q (w 0x270648f8692937f 0xc6428e8521090d 0xb6e16d83169387 0x3324e2c9bd0521) (w 0x7b412f49c7813e 0x94a4e4c5250a2e 0x27360aa89cb8376 0x8c24e7c1ed03a1))))) (q (q (q (q (w 0x1ec07449d183ba 0xe3c19a895693a7 0xf141f449578722 0x275e47982a293ab) (w 0xd644ecc2b50551 0x1fac19489db86ba 0x119403080650196 0xf9a4eec4670fae)) (q (w 0x47409284e50daa 0x20424efc5210206 0x113c3e387a30daa 0x9a4135818309ca) (w 0x148428b80d30756 0x116c347846108ca 0x5dc0bc89d708ce 0xe441c6803d13be))) (q (q (w 0xd441428287056e 0x145c14982a906a6 0x1a3c23287ff0a4a 0x1f1404a85a308b6) (w 0x271c3f580cd014e 0x204623387d713ba 0x147429087d5090d 0x1ffc230885d078a)) (q (w 0xc640a1846708ca 0x1fac36183550f86 0x119c3eb89dd138e 0x1e8c38347d59022) (w 0xd3c419886b0f8e 0x29c3e287d506be 0x1ffc3248689019a 0x277422d868f08ca)))) (q (q (q (w 0x1252383c4670fae 0x6fc24a47d5864e 0x1c1a408c327091e 0x119c3eb89dd11be) (w 0x275e03288de8e0f 0x1c1c1d683af0cc6 0x27860a1896e93bf 0x198c4ee89c70bb2)) (q (w 0x72c38383ad075e 0x14944e749e393be 0xad44e249cf8a42 0xca41ae83591066) (w 0x21fc16b49e5813e 0x123a4f3c8330dfa 0x55413480c510b6 0x50c0bb822f0ad2))) (q (q (w 0x206c1c689e70076 0x1f844ef89e3064e 0x1c1c1d683af0cc6 0x271641989c493c7) (w 0x198c33489e501c9 0x1f8438383ad075e 0x1fca4efc9df13c6 0x15a443447f386de)) (q (w 0x31415182410756 0x8cc1c688331392 0x50c4f0822f064e 0x18406680950b3e) (w 0x198c0e589df0012 0x1f8438383ad075e 0x29c4ee80cc93bf 0xebc33189df0f8a))))))))) (q (q (q (q (q (q (q (q (w 0x792383c707075a 0x119c38349dd8226 0x4140bf89be8e0f 0x148429281d293bf) (w 0x8c411d81b493c7 0x27c2c949e5845e 0x4144f149e78b42 0x27ae14e829093d3)) (q (w 0x18ba4f6c0d90545 0x17ec362817d01b2 0x1b5441b49ef8e0e 0x27c64158692906f) (w 0xe423d9c7b309c1 0x8e421d87b3069e 0xb4c0f881eb0a7a 0x25405285df0b46))) (q (q (w 0x7a43d180cd013e 0x1774343851d0a2e 0xd1417583b30d2a 0x33404489e283d7) (w 0x1c1c2fd810503d6 0x27a430b41eb8b82 0x22438385fb0dfe 0x18bc06981ea83e3)) (q (w 0x2542d181f103da 0x7ae06686ff0c2e 0xa620f8c7830d41 0x10e4027826f0aa2) (w 0x13e44df883d07aa 0x1384272849707f6 0x145c1af836d06d6 0x7a41e0804f8a3a)))) (q (q (q (w 0xc3c28b810513d2 0x107c09c89e48533 0x180c21b83b3878a 0x1de4169881b0c0e) (w 0xd1428e829907ab 0xf5214cc45f05d6 0x38422f829902fe 0x224383851d017e)) (q (w 0x1b40528095013e 0xa8c36388f2817f 0x149428b85b501a6 0xf04391804e8533) (w 0x2fc14c810502fe 0x14842928517061e 0x22417583450e0e 0x10dc1d9858a809f))) (q (q (w 0x117c16985871036 0x23ca05fc0d90026 0x2fc151829982fa 0xece28e85250a2e) (w 0x34415187751391 0x13c1d9857501b2 0x13e052809f0e0e 0x8cc11681a310ad)) (q (w 0xf5629285171312 0xd7c0f489b909c9 0x16a41e089e9078a 0xa8c05f845f061e) (w 0x41440d85ad07aa 0x13c4f3859505a6 0x1c1c28e85210a2e 0x25404f8089068a))))) (q (q (q (q (w 0x5fc479404f814a 0x1de429285170766 0x164c2ac80d30546 0xe4c1cd838f05a6) (w 0x7ac37f8707009e 0x3340528095013e 0xc7c3cc8300809f 0x34c05fc39106a6)) (q (w 0xb4c1c782990546 0x1c6430585b10767 0x27c38385250a2e 0x10e606680a5012a) (w 0x156c2d783b30c11 0x27c38385250a2e 0x13c06680a5012a 0x2fc1c743b38872))) (q (q (w 0x1de44158592817f 0x1c1c06980bf05a6 0x29404a809f0112 0x1de221dc3b3019a) (w 0x1e5c30144f98dda 0xe3c1c983d50c0e 0x117c27c82d31036 0xecc21d82a30f7e)) (q (w 0x2540528439009e 0x145c0668089013e 0x13e383851d0a4a 0xece1b781f90e11) (w 0xc7c180898d105d 0x18941c8834f06a6 0x186c1f0846b0766 0xece31382d31036)))) (q (q (q (w 0xecc15180d3017d 0x2942e8859705a6 0x13c0f5809f012a 0x188a027c0cd0dfe) (w 0x25641e041eb923e 0xc0418182bd03d6 0xc641a78353078a 0xe4431183930e66)) (q (w 0xb4c30f881b071e 0x27c05285d108be 0x184430d8617019a 0x1bfc28e85210a2e) (w 0x68c3a441eb809e 0xf1448f43b390ae 0xa641d982a287ab 0x16ba1d9c5250a2e))) (q (q (w 0xf1415e891f0e9e 0x16942d485ad0e66 0xece28e85210766 0x182426e84970fd1) (w 0xaf418885750fe6 0x181c3018733078a 0x14841d985ff0b2a 0x25404487070a3a)) (q (w 0xaf44e043b38726 0x1a34399882b078a 0x1a242fd85a30d22 0xd4c180845f0766) (w 0xe3c1c88319069e 0x147429082d31036 0x2240f5804f0e0e 0x8c2027c00d012a)))))) (q (q (q (q (q (w 0x1ff40f5c0e713a6 0x13e04f80a5009e 0xece29285170531 0x1a5a027c04f0199) (w 0x68c4e7443988c6 0x34c06282a3045a 0x6d40df850a8877 0x4fc116844f09f3)) (q (w 0x2fc07089e50482 0xb844ab83110876 0x117c1c883530602 0x169c169881b071e) (w 0x118c2a4864f0c3a 0x271c0448095014a 0x10e423586ff019a 0x4141f3404f809e))) (q (q (w 0xc460c88072817f 0xaf41ea86d90781 0xd4c180830312ae 0x1adc1c98319069e) (w 0xb4c40d838f0722 0x1a6c353854d0d5e 0x145c3fe84590d1e 0x118c04a851d0a42)) (q (w 0x13c22f809f014a 0xebc344404f819a 0xadc1ad43d58cd2 0x1c1c23443e7857e) (w 0x167c1d785a28873 0x15463d281d08877 0x219c36183f30acd 0xa8c12083ab0672)))) (q (q (q (w 0x8cc06281b51392 0xf4118822f0376 0xe441c6883305aa 0x2943f580a70f8a) (w 0x33404a843b013e 0x100c2a8443b809e 0x224290852507f2 0x3341a980a70f8a)) (q (w 0xf54148832707a2 0x13c3f0843b063e 0xa1427084168aa3 0x1ffc1fc855108ae) (w 0x8bc0a383d110ae 0x6ec0dc81bf022e 0x1f840d181b501ee 0x1f14044870710be))) (q (q (w 0x27c05287eb014e 0xc9c0668353069e 0x2a08bc04f0876 0x101e3998245080e) (w 0xfe4203873f0f91 0x1f1c3d281d30206 0x1f8429085250a2e 0x101e1c9823307aa)) (q (w 0x21c40e082670435 0x14144c9455189c2 0x101c3e787fe8bbb 0x217c29085250f4a) (w 0xe3c2ee85510e0e 0x51c01e813f07a2 0x1f8408b8231045a 0x29c3e280950112))))) (q (q (q (q (w 0xd3c04f80a50fd6 0x1f0c18f80cd06a6 0x13e027843b064e 0x45e34783af0cdd) (w 0x27621a9c7e50f89 0x101e1ae8359003e 0x10ee15182070f8d 0x13c06589c3080d)) (q (w 0x15463e187ff078a 0x8c411680390bcd 0x13c38385510346 0x79c1a945518832) (w 0xe43f5801d0bcf 0x1340d182310272 0xca43ff870710be 0x193e02780cb080e))) (q (q (w 0x1c1c42f804d0bcd 0x1fac00e81390ffe 0x32c20383290072 0x1341a945e7809e) (w 0x13c3ff870710be 0x82c3c487c686a7 0x7940d281e9000a 0xd6c1af85e706a6)) (q (w 0x5043f5801d003e 0x148428b81390072 0x1f243e1832907aa 0x101c193855110ba) (w 0x1ed21a9c04f0196 0x1f0c18c851d0a42 0x101c193864f0f92 0x10ca2f3c04f0196)))) (q (q (q (w 0x193e166838f05ca 0x211a229c15b08a5 0x193c148886b07ce 0x1d641a985e70f8e) (w 0x21741e7831f07aa 0x32c20383270aa2 0xe843ef4353809e 0xe3c2ee822e8aa3)) (q (w 0x7c3f5803b0072 0x21ac1f3835b09ba 0xc7c1ea87590522 0x32c20383270652) (w 0xf142a845e7809e 0x1ffc2f3886510ba 0x32c20383270f86 0x11a22a8c353009e))) (q (q (w 0x1c1c43283a111d2 0x13c0658407064e 0x3822f3c55106a6 0xb5c057838f074a) (w 0x1d640008059003e 0xd4c1ea804f0196 0x15ac28546878bce 0x1b1e117822d084a)) (q (w 0x8cc12089890545 0x145c08b84390d8e 0xd4c383885f0a4a 0x13c06584070aa2) (w 0x67409680bc8873 0x38423d800b06ea 0x31c28381bb0492 0xe3c118822f074a))))))) (q (q (q (q (q (q (w 0x1fac029803b0072 0x115419487070d0e 0xa441f387050872 0x101c18f83d50bce) (w 0xd4c02780cb0eb2 0x5242b5870a825b 0x904117822d0072 0x154421c8455025a)) (q (w 0x32c383840706a6 0x67622b812d809e 0xd4e2c083af0af9 0xd741ac829d1389) (w 0x26dc1fc44398eb2 0x149439983e7053a 0x217c0bf83d5009a 0x45c02983530e0e))) (q (q (w 0x11741e8838f033a 0x1d6401d881b025a 0x1eba14ec04f0196 0x217414e87c91126) (w 0x145c1c7839308ba 0x45c01c803b025a 0x79214ec04f033a 0x6d413084990876)) (q (w 0x68c0dd8233090a 0x58c09c8231045e 0x148429285170f92 0x1f0c18c804d0a3a) (w 0xd4c0bf801d064e 0x10e419487eb00b2 0xa7406583d5025a 0x217c0ce8117009e)))) (q (q (q (w 0x135428441178e0e 0x1ccc1c782df127e 0xf441fc83e70522 0x25a400f801d0eb2) (w 0x1fac08b845d033b 0x10e4193831f0652 0x32c1ea812d053a 0x39c1184117809e)) (q (w 0x1d644a3812d81d2 0x45c03380630196 0x1c1c393404f809e 0x1f40664117809e) (w 0xd4e1d2838e853b 0x18543c685410f4d 0x38405a80930166 0x1b408b804f04ba))) (q (q (w 0x6bc3f2861487ab 0x9044b1822d0272 0x118c33d83d50546 0xe3c14e839d065e) (w 0x45c3eb83530722 0x45a1eac04f019a 0x274388443b93be 0x118c33d45218146)) (q (w 0x148430a843b0aa3 0x3343eb83d505a6 0x4142a843d5809e 0x1f5c21dc52502ca) (w 0x13c30a804f022e 0x8b421b87ac8bcf 0xcbc44a81af0cfa 0xe441c78393066a))))) (q (q (q (q (w 0x179c04e852105a6 0x145c06683d50d0a 0xeb402787d70a3a 0x263a1eac11702fe) (w 0x5fc29281650206 0x257411645e78196 0x5fc1d6843a8d0f 0x19c38f85e70c2a)) (q (w 0xeb43eb811707aa 0x117c3eb43d5809e 0x6bc4da443b809e 0xe441c78335065e) (w 0x185404e852105a6 0x16840be80cd0766 0x17c06c80d50546 0x1f5c29283d50afe))) (q (q (w 0xece1d68117009e 0x216c24884630acd 0xcbc0d7822d018a 0xe4409f838f066a) (w 0x33404e852105a6 0x179e42b855087ab 0x18543fb822d0346 0x224292851707aa)) (q (w 0x179a1eac25d019a 0xe3a2f3c0cd0112 0x1c261c8832f066a 0x14840d7871f85a6) (w 0x68c03d85e70c2a 0xf5606683d50462 0x8cc12087af0d09 0xcd419781af045a)))) (q (q (q (w 0xb4c1c8838f0726 0x2aa2f3c09d0a42 0x1f5a391c0010012 0x522393c04f08c6) (w 0x68c0f482310e86 0x1544082885713c6 0x35c2f386150e46 0x1c1c28b83d50546)) (q (w 0x10ec33e81170fae 0x1340668089075a 0x15fa1d9c04f0766 0xf560bf817d13da) (w 0xeca2a8c5210199 0x45c02783ad07aa 0xf561c9838e8767 0x7940f080a313a5))) (q (q (w 0x177c03f81e28bcf 0xb4c2f38815114a 0x19243eb838f071a 0x3323a7c04f0766) (w 0x4e4026823103ba 0x1e26081816102ca 0xe443ccc335065d 0x179c04e81af05a6)) (q (w 0x1d3c3c481e503c2 0x27bc02787d70c92 0x1d3e29281170766 0x6b40ec87d30199) (w 0x12423c4c04f0fae 0xcbc2b687a38ace 0xe3c19a820b08c6 0x27416983910016)))))) (q (q (q (q (q (w 0x13421d80cd0292 0x70409c814f02c6 0x1d3c3c4822d0462 0x45c3eb87070a4a) (w 0x13c1d989ef0d12 0x3d40d1895e8e9f 0x704151821b139e 0x1c9c345478984ce)) (q (w 0x1e2411681a310ae 0x22405985a30e46 0x45c383843b019a 0xecc3a78617009e) (w 0x1fc17e83908e4f 0x1b7c3c4c22d05fb 0x13c39087d700ce 0x1e3415147a58766))) (q (q (w 0x17c2c087a504ce 0x45c3eb81e90e4e 0x1b7a393c3b3009e 0x1c843eb806705fa) (w 0x1344da83b3009e 0xecc4f781170a4a 0xcbc42d87a285fb 0xcd406780d708c6)) (q (w 0xb4c1c88723071e 0x8c40a781490012 0x5640254721819a 0xe3c06780d505ce) (w 0x12e1698723007e 0x10dc20783810f65 0x1a544f88869026e 0x9a43458567000a)))) (q (q (q (w 0xa8c23188530482 0x8400a85a31392 0x6d402589d30122 0x1c8403d82270376) (w 0x1c1c28e85170466 0x1d3c30b81170fae 0x192421d868d0e4e 0x33404483b30d12)) (q (w 0x1a2a025c04f05fa 0x8b40d1885708c6 0xbf406680890096 0x1f5c1d9874f0c2e) (w 0x1a3a025c117009e 0x12c027867f075a 0x45e082868a8097 0x1f5a0acc39f01c1))) (q (q (w 0x12e025804f08b2 0x13e1488323133d 0xa1c1ce891d133d 0x22c3dc42a38ffa) (w 0xece0bd826085fb 0xaaa21dc44d0a1d 0xf1424142ab856a 0x145e24e888c889b)) (q (w 0x142c1c482270865 0x25f41c7451d8a12 0x123c28e8423084a 0xe3a211c49d0922) (w 0xa5c179451d90e6 0x1c9e183857c8e0f 0x14723a7c6c902c5 0x5840b3880b009a))))) (q (q (q (q (w 0x188431b86a7020a 0x29404883808a3b 0x1d3c28e478d857e 0x4d41ed827b0522) (w 0x13415f8413025e 0x26843c680cd00b2 0x12c019451d891e 0x183228ec51d0e9f)) (q (w 0x14743adc6e30eb6 0x22b4113826d059a 0xa4426d8139028a 0x4bc1ed827b1342) (w 0x124424782bf0826 0x1e3629b895a8a3b 0xa4208bc1170c2d 0x9ec4d082bf0c9e))) (q (q (w 0x147628e83db091e 0x23b23d1c0bb0701 0x130c37347a586be 0x1a2c30e85a70f5b) (w 0x1b9c2cf47b38cf6 0x198c260845f0cca 0x1f7414d46e78c26 0x1d6c12c80e28537)) (q (w 0x1e9430a84c10536 0x118422f87b30dce 0x108c19387a306fe 0x7a44d083190346) (w 0x123c28e84df0096 0x8542f0429b8922 0xa6a28ec1b90bd2 0x4ac26f429b88ba)))) (q (q (q (w 0xa6e22a829a8dcf 0xbd23d1c327091d 0x19bc35387a5852e 0x16f43c5862a8f67) (w 0x1ed63d988810cea 0x1ed433f88810cc5 0x1e9433b47b58096 0x1343da868b0cca)) (q (w 0x91c0258091004e 0x8bc074821b0eb6 0x7a416382d50a3a 0xf6c0dc85e10282) (w 0x9e08c807f04f6 0x9c219815b045d 0x20ec15b82c30f46 0x1154230845f08ba))) (q (q (w 0x6e41ed85e10282 0xa6c270887109ba 0x123c03f827b0846 0x114c11740278922) (w 0x162c0c586388233 0x2c002854a8317 0x60c002429b8d3e 0x60c2f0451d830e)) (q (w 0x119408e47a5830e 0x14641de411d82ee 0x53411747b58a4a 0x142c19f84aa8f73) (w 0x133a3e2c50f0f87 0x1c6a3e3c5230a32 0x146440f47c9801e 0x2c3e447cf8a46)))))))) (q (q (q (q (q (q (q (w 0x1c023e4c631000a 0x1c6a380c491110e 0x24c42547d380ca 0x147c3cd81e68faf) (w 0xf1424c80930a46 0x18ec31987d70c72 0x1bd61cd86f48faf 0x18dc22d88270235)) (q (w 0x1c0431c84990f9e 0x82404987d703ae 0x159c31984ef03d2 0x1f3e06b863b0832) (w 0x13bc3e7821d0f1d 0x33210ec0d70382 0x1f3e032878f8122 0x18dc18589750c5d))) (q (q (w 0x1743ae845b0af2 0x91c2dc87cf023a 0x1d6c3e4814f02aa 0x70410e820d0432) (w 0x87606b85250a32 0x5d44d3878f01cd 0x874314822f0286 0x1f4a3c7c0d70eb6)) (q (w 0x24c0f347d380c2 0x212c24286388faf 0x251418c85230a3e 0x24c1af83650c5a) (w 0x1f7e291851909a2 0x1f7c24c884b0c71 0x1f5c0d1862f0126 0x7a43c7820d0c76)))) (q (q (q (w 0x1a408d47d781ae 0x24c06647df803a 0x46c0b882288fc3 0x1e3c0eb87e1003a) (w 0x8763eb8125043a 0x1e3e118814f0459 0xef23ebc07f0721 0x118c31547e18612)) (q (w 0x15e4317839b0fc2 0x146406780d50b72 0x87610e80d70a4a 0x18ba3f2c1d70461) (w 0x8cc28f85190a8a 0x126411782470b72 0x83431d884b0c72 0x87431a81410fca))) (q (q (w 0x1d6c10481ff0f92 0xa5c31647e981ae 0x118431a47eb8c66 0x1fa63f480d7043a) (w 0x1fa404984610eb5 0x87606b821d0c6a 0xbb23f4c1c10455 0x1f0e12484430f86)) (q (w 0x504124822b035e 0x7fc10682090f92 0x87431e84610eb6 0x54c11747f381ae) (w 0x205618486fa8fff 0xb5a40fc249045d 0x209e1c8883300d2 0x6b44d381750eb5))))) (q (q (q (q (w 0x1fee3fd84aa9057 0x8243e4870b02a6 0x8b441581b5041a 0x35c10e863d045e) (w 0xb9422d844e9057 0x1c2c286850b0292 0x207640e882a905f 0x18403f80bb05ed)) (q (w 0x18c41188177036a 0x4c409987f30c52 0x4ac09282090eb6 0x87431e82490f92) (w 0x20ae06b881d0382 0x269c06680910e35 0x20ac41ec1750286 0x9243e482090eb6))) (q (q (w 0x87431e881d0382 0xe4066421d81ae 0x20f43ad80930f42 0x1d6c3e98754903b) (w 0x35c40e83c910a2 0x142210ec21d0fe6 0x1e3c48247559336 0x8240ff821d04ae)) (q (w 0x269a0ffc98f03ae 0x75c0ff823102e2 0x19406641ff931e 0x1c4440a85de8f1f) (w 0x17642ad80130ea6 0x194030805d1006 0x95c2928519019a 0x1fce0ff820d043a)))) (q (q (q (w 0x23c4292851911cd 0x17dc2fd83090a4a 0x2ec06a85751006 0x87412b81ff041a) (w 0x8c20ffc0cd0fe6 0xe4403f87f382ea 0x13429282f1058e 0x1943ae87130e2a)) (q (w 0x1b8c12b80d7019a 0x185c10e825503fe 0x2cc10e825503fe 0x8760dc87e883ff) (w 0x1b8e095812502ed 0x19ba254c7fb0951 0xefa389c309061e 0x149428c87950e4e))) (q (q (w 0x1fa629287948e4f 0x1fee203811300d5 0x12423efc8890fbd 0xf9c20a48158ad2) (w 0x149428c889a882b 0x17ec2ce8604903b 0x20ae30485950c02 0x20f6232846713b5)) (q (w 0x215e1ac835f1039 0x19402e80610025 0x95406c871a90bb 0x86a42fc5d10026) (w 0x474135821d843a 0x217c0a188738dc6 0x21740ff80a5014e 0x1fea42ec85d019a)))))) (q (q (q (q (q (w 0xc0d681e70652 0x20641ac485f8012 0xe4441982d69033 0x8b4444c07f1103) (w 0x15e4133822f028a 0x17442f857704aa 0x2404f80cd00d2 0x209c4e3485d90ba)) (q (w 0x275c073885f8652 0x22b60a281430ffa 0x1d4a3dac3090f69 0x4440f348e7814e) (w 0x83c10a800491db 0x1f4c12a871491e7 0x21ca38ac15d00ca 0x21ce00080610dfe))) (q (q (w 0x22b438a86e30439 0x275c3a9421d83fe 0x22b4439821d014e 0x99c117421d83fe) (w 0x876456821d123b 0x1d7a48ec8ad1239 0x263a42bc75d10ae 0x1b442b80030ff6)) (q (w 0x1a4456887310ba 0x247410e809f019a 0x1fc118485783fe 0x22b410e885710bb) (w 0x1f2412b8904843b 0x8743f2875a90af 0x14c02c87528fcb 0x226c3a64873814e)))) (q (q (q (w 0x149428c85790c5e 0x17dc44d85fa923b 0xd7c48e82570aea 0x1d4c033801f06b6) (w 0x384062838f0076 0x33443985250a32 0x1d6c0ff80a7131e 0x1f94117889b843a)) (q (w 0xe400f87528fcb 0x29c1ae86ff123b 0x1f7c06887fa923f 0x263c40c80cd024a) (w 0x247c0018009035a 0x1f9419487df814e 0x1fee0ff821d0eb6 0x3f40a8839f0191))) (q (q (w 0x89442b80e106ee 0xeec317439f83fe 0x1b7240cc5250a32 0x3241c988190776) (w 0x14641c382850092 0x3840a4835f0a4a 0x20c1cf80f50416 0xccc0f3889b0372)) (q (w 0x24743a9835b003a 0x1d64066803910e6 0x1d6c3f287df014e 0x1263fd81ff043a) (w 0x81c1c282591231 0x3321cfc215041e 0x6d411646dd803e 0x81c19483270fcb))))) (q (q (q (q (w 0x1fee0248267041e 0xf443582f905ad 0xe44419822f0bd2 0x33217cc0fd0ffa) (w 0x1b7240cc9d300d6 0x1fec17c46dd814a 0x874024839f04ce 0xe7e3cf87e485f3)) (q (w 0xf407347e5864e 0x1fee3fe8391045e 0x39c01c86ff0fc9 0x1f963fe822f0ff6) (w 0x1fee2fd82590c2d 0x1f9602482670fc9 0x6b4111845f0291 0x240ff822f045a))) (q (q (w 0x225e1cd88969137 0x165c2db86250c4e 0x7fc292851904b2 0x33444d806a9233) (w 0x8743f28009013e 0x12413380d905f2 0x182c44b86088fcb 0x149428c85950b6a)) (q (w 0x34c17c821d03fe 0x10b42b348978092 0x8ac38081151137 0xb5a48ec1af1096) (w 0xeac002838f0bd2 0xd6c1c382850512 0x40ff831f0dba 0x7f410187e5014a)))) (q (q (q (w 0xbe406988971232 0x1f7c117491f8092 0x225c48c81ff123e 0xbe4024826701a6) (w 0x163c24c858a8fbf 0x148c28c84d0923f 0x1f7c03386fe92bb 0x34c17c88971232)) (q (w 0x13423efc7e50092 0x146436e835b06be 0x1a4424c81e90a46 0x29410e87fb123a) (w 0xbe434982670fca 0x87602487df0d2a 0xd74363856b105d 0x87411786dd045a))) (q (q (w 0x99c3f28001014a 0x142a024c2f90092 0x115c2b3421d88e2 0x6d411842f988aa) (w 0x188412c86048d8f 0x185412c85f88fbf 0x225e24e850a8fcb 0x231a48cc05105e5)) (q (w 0x16541b388c78a4a 0x1f943fd81ff04b2 0x1fc3f7491d8092 0xe34286822d129a) (w 0xe4c1cd860b129b 0x34c12c85b5123a 0x2476024875b0ff6 0xe4c1cd894d0c4d))))))) (q (q (q (q (q (q (w 0x257e1e2861c929b 0x34c2db894d0775 0x24742cb83670a32 0x1f94292875b0ff6) (w 0x206a48ec1ff0092 0x9642bb494d8076 0xb94227498d8aea 0x143428581451327)) (q (w 0x26d603e88809337 0x1872463c393118d 0xe124dbc63304aa 0x228a4dcc7c904aa) (w 0x9542bc49bf8116 0xd9c45149c18aee 0x271621b84fa9387 0x264e28589930a19))) (q (q (w 0x1ccc28749c9838a 0x138415f88cc939f 0xa1c46749d989be 0x233e4ec84ad0676) (w 0x9b24efc28b062d 0x91428549e38482 0x12c47b49e9894e 0x278a4f7c36713db)) (q (w 0x14ec12f49f1842a 0x27d60cb89e293e7 0xa424fbc43d0a15 0xafc20b49f9862a) (w 0x1ca099c4db0266 0x14cc3604417840e 0x18ba26dc76d0d2a 0x78238bc8610e2e)))) (q (q (q (w 0x1e1c2fd476d840e 0x27ee10384e490c3 0x7c24fec0e50bcd 0x168a4ffc68906ca) (w 0x1a4a500c36506d2 0x280650085af06ce 0x1a0c33b836f0b41 0xd9c3314a039402)) (q (w 0x1d4c3884a058b3e 0x28260b7826c940f 0x282e1aa82b7116d 0x283634683670b51) (w 0x283e2d683670d21 0x28460c1825104d9 0x23cc005800f0ac5 0x23ce10a820f0d32))) (q (q (w 0x334509c1710461 0x228a50ac09d035a 0xa5c4ea4a17852e 0x286e12a86129433) (w 0xa3c1ed838109b9 0x286a50ec28907be 0x1ca60ae872908ce 0x8b4117814313a5)) (q (w 0x185412a862c9437 0x18841838612943f 0xf4613e83d09443 0x22922b4c27d0ad1) (w 0xcfc2ee48a584f6 0x23361ed88cc8bbb 0x1592290c0a70a41 0xc4c225456584f2))))) (q (q (q (q (w 0x178600785e08897 0x1eba39fc5290e7d 0x1c543ad4a238a56 0x23b605488ec8e2b) (w 0x38a485c2891215 0xebc3c640e38096 0x154637f85508f1b 0x1f0a4a9c53712a5)) (q (w 0x1df446947c381f6 0x16ce1d685b291a7 0xffa3cbc4ed0f2d 0x9ec1b043ff851e) (w 0x255e3fe895686c3 0xa8a14cc2550531 0x1e0c4ec42a3851e 0x2896294887693b3))) (q (q (w 0x2352297c52f09f9 0x14b42a248d58a66 0xf361ce83cc944f 0x1eba514c25702c5) (w 0x14ac1e047af8a6e 0x28ae1d883468783 0x382516c533077d 0x95c3764a2f8176)) (q (w 0x67600d819c9463 0x1eb22f0c1010bc1 0xebc4a947ad875a 0x1e5e2988796875f) (w 0xa624a9c00913c1 0x13a451242998a72 0x25d6296897493c3 0x24b2475c4eb11d5)))) (q (q (q (w 0x14e45184a258972 0x28ce25d892c9463 0x246251ac153089d 0x24661d682970612) (w 0x124251bc22300e5 0x250251cc887095e 0x88c13649418036 0x149428c88a09477)) (q (w 0x19d4184858e947b 0x15c418485bc947f 0x290e0fe826c9483 0x2412413c8270199) (w 0x28aa522c20303fa 0xa5c3564a2b852e 0x6ec0f14a478cea 0x147c28c85449493))) (q (q (w 0x292e08989d88a8b 0x293604e81b103cd 0x77a527c30711f1 0x27407344d389a6) (w 0x294e40e858c94a3 0x29562928523113d 0x124252bc523142d 0x4440724a5987ea)) (q (w 0xc2c3324a5b8bce 0x3c2ad4a5d8b02 0x297e35080050016 0x1c38885210eb1) (w 0x298e02481e294c3 0xc24aec36f12b9 0x75c11542c38586 0x299e0c8841694cb)))))) (q (q (q (q (q (w 0x1fc2534c23b0459 0x26c0f147f1832e 0x17ec37a860a94d7 0x6bc38046f58b6a) (w 0x29b6224850e8e03 0x29be51c810d0acd 0x29c622484a9008d 0x259a52ac36914a9)) (q (w 0x1a8a539c0990246 0x29d6350869f0932 0x156c38c84990535 0x29d4002800b001e) (w 0x2996532817694eb 0x14005800f01d5 0x6942f04a7787b2 0x29ee00780e494f3))) (q (q (w 0x1ca53ec1010016 0xcdc2564a7f8306 0x162c18586709503 0x2a161e284869507) (w 0x2a1e35d84990d6d 0x8ec3c0816904d9 0x148c28f844c82d3 0x8540c3826c889b)) (q (w 0x2a2623285668f03 0x22c23ebc7d70459 0xe6c1d74a8b864e 0x2a3e1cd8a22951b) (w 0x14962928519111d 0x8ba548c2351445 0x2a4e1188a79048e 0x8aa4c5c98b0865)))) (q (q (q (w 0xd9c51e4a95835e 0x2a6601181e4952f 0x6bc4b3802103c5 0x42c53c81e29537) (w 0x3ec4e44a9d8042 0x1d6415a88209393 0x1f0a410c35906ba 0x1f0e11e8141152a)) (q (w 0x264c3e2892b0955 0x2a7e2b487a29257 0x2a8600e801b03c9 0x2a8e15e82bb09c9) (w 0x12b2552c03b071d 0x2712553c1af034a 0x55c3e249c58932 0x2840f14aa99256))) (q (q (w 0x2ab608981e09557 0x29e2557c3191265 0x2ac60f181e5021a 0x24aa559c22704d9) (w 0x140c4fd4ab5834a 0x139255cc40b156f 0x101455dc4df08f2 0x82c53b4abd842a)) (q (w 0x9141164abf8402 0x22ce459888c9583 0x279a561c03d1035 0x164a4f3c345014a) (w 0x164a562c09d0146 0x142d2800b001e 0xb242494ac78b4a 0x2c00285629593))))) (q (q (w 0x8ba565c699001e 0x140734acd8276 0x29dc51c4acf801e 0x1762568c2070406) (w 0x19a4007800b000a 0x19ac082861295a7 0x13b41dd869095ab 0x177a56bc04b0a26)) (q (w 0x1456980131286 0xd7c025800f0016 0x137c2728393094e 0x1164238850f03e2) (w 0x9b40cd819108ea 0x66e12084c7116a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,657604719695413264),(11,1035923583082487945),(12,109413823348873),(19,9187577560622870315190),(23,4706014259679983407852216439144582),(25,95663820357678),(35,1139544862318100653),(36,14429921343),(37,95),(39,9335147001364501561538),(57,106115221553325),(58,148112384208340102012529485600803426861523084094229770030329487432),(66,116560246309013),(75,100616656593031),(76,8966153548904489402536),(87,8412683683694915371161),(95,4353900032386247614511),(99,121508719665298),(113,1135039060446134318),(114,873790146729820294),(115,873792345753075846),(116,873796743799586950),(117,124804368777350),(118,14315123789751604543522),(119,873791246241448070),(120,873793445264703622),(121,873797843311214726),(128,107214464712872),(139,1035927976296177703),(140,1135039063399170218),(141,1035923583082487942),(142,55012618834602977764950150),(143,1035927981531652230),(144,616564265785070719723181252782),(150,106662426919046),(153,131957033476281),(164,1053937981860438154),(172,68916926079741033568206992),(180,7121271975400785174695),(197,8929021365024385925136),(205,1139547611097211064),(206,5132048863433570611468493053354119),(218,1089971177462849682),(219,1094493471136932041),(222,136354877939814),(245,873781350636798086),(248,15369437304),(255,12416393279),(270,1139544862318100657),(271,1116998273120780440),(272,9150454357005060964520),(273,1116994424628682904),(301,1751935443647512622),(319,14794739153262386675778),(330,1139547609419415733),(332,508942495712141337),(333,8929034874177625145458),(334,14161174670),(335,972895730502123655),(337,16980287676),(339,977398780709625990),(340,1035941177416278150),(341,1035947225669755014),(342,1035945575865442438),(343,15772123275),(353,1049431082355728518),(356,128657021845651),(357,16980238541),(363,1053955576194228362),(365,941365585442832528),(374,139103993299117),(379,42041582025018313941535885780818411656),(380,1974499),(382,36574359866791184122036249),(390,16309108883),(392,132504104665261),(397,118761685434439),(398,1067481768373346442),(407,1089988771796639890),(416,4612217506411644985406),(425,16980197533),(432,76473745663681218561597640),(433,1139544858761240749),(442,8412692696941886718105),(446,9187505488733100589209),(449,136354006220952),(450,819754099772031030),(463,1089974476333301906),(467,9335079443521531822237),(471,62128917282895),(473,4722659250934311673873),(474,1080992019110232241),(475,76473745663674070997852354),(476,38690238422646651493785617),(480,4612194978517769453648),(483,544999333096251417),(484,16308846739),(486,16980533461),(487,16242229475),(488,16242262243),(489,125903880405126),(490,1654877),(497,4353900032388126924879),(499,128107534688406),(511,9335174029561080512725),(515,8486470663288824971407),(520,1117024664621465800),(521,1080992019110232232),(522,9150634525731381903510),(523,1121502422369697965),(526,139104932823221),(529,1139547611231772898),(536,129207851638962),(540,1040456872678277270),(541,1139531665762648237),(549,1085495067303846033),(550,4280162597888548397106),(551,1080994218401956012),(552,1135037413930401964),(553,1135039063399170237),(572,1135041812513890484),(589,1094493471136735379),(596,9150688575525389566132),(597,1117027414004367540),(598,1135041812513849524),(599,1135043461982617780),(610,120897009716031642428686390),(617,3712121714298197396716715365957720),(621,16913465473),(635,9039931532844889342146),(636,76473487377709849090875538),(637,563013732343996476),(639,1040450275608486035),(641,76171514204269013099806900),(651,1139547611231699127),(654,8412584591307564245127),(656,100615448510550),(658,508960090381344785),(663,4612235521359776063548),(670,15089887040847405711394),(671,14499591248083033849922),(672,1139547611231617208),(673,9187564044322335940742),(674,4612208489314705178653),(675,14942313105852063088706),(676,1035908187906162790),(677,1089951383434608754),(678,1080944184179867760),(679,15052993570294320398402),(680,100614844530774),(681,1139544861915447469),(684,702641815480746012),(685,1116972981198831736),(686,8929278091650200658094),(687,1121523865061171369),(689,1053922586415644778),(690,1026942225639629000),(691,15705358563),(692,1859759),(693,136355885244595),(694,136355885326525),(697,544971292731129894),(701,508960089509019662),(713,684627416971264024),(718,4464621029226963206169),(729,436896997308817433),(733,463919145969926223),(743,824256049930616982),(744,819735405792378934),(745,8670938104024980971584),(746,824256598411174023),(748,927821796849270862),(749,963869287847886934),(750,134706416558269),(751,80273610948704),(752,1026919683100868776),(753,626472924513747514806054297794),(754,1035943925054292115),(755,873799495061913738),(756,15772164269),(757,14765629579),(758,1135006073687965820),(807,129207784546474),(835,1139539360531988618),(865,133605160050886),(866,783705507583754289),(867,1089971177462775954),(868,864786795631353905),(869,508960089509019718),(870,1026942225639678146),(871,1094473127419191359),(872,4722659250934043238417),(873,4353895526037841174575),(874,1117019159009239136),(875,1117019161626460249),(876,1117024659184681049),(877,1117012018828288152),(878,14430036103),(879,657604169670852686),(880,4464634545523806371905),(881,833262149740863630),(882,4722915988551550877758),(883,1121530463204548777),(884,55617340012309531570528354),(885,3800308532600855978026),(886,4722875425365827190831),(887,4722875442960160981009),(888,126458199482487),(889,136354878636151),(890,623974373828914044696697208878),(891,136353804632183),(892,136354878374007),(893,4722911471757179936848),(894,1094481374092542086),(895,14429905038),(896,9298276039463032791223),(897,109962371203209),(898,118211527385238),(899,3800452665383265624078),(900,133055269912722),(901,139104596893867),(902,1121523864993988761),(903,103914385932352),(904,963850593868234838),(905,1080977166776803345),(906,864791193812328511),(907,16913006721),(908,1134987379708313724),(909,864771402066083904),(910,914336286801248320),(911,1089988771460563083),(912,579420623554710678226469240974),(913,963870386017198219),(914,1035929630799093894),(915,7600707138843593867327),(916,864791195757953087),(917,16980418780),(918,963875885588340800),(919,9150548936445525671993),(920,1135007169977966679),(921,1139536064882999490),(922,1117010367546597430),(923,9187573042176412975271),(924,1116998272918749241),(925,13892968598),(926,136353804116064),(927,563016481593065532),(928,16980418748),(929,106115221569709),(930,133606032556210),(931,16309330098),(932,16980123826),(933,118761685434515),(934,864771402401169472),(935,11677450286),(936,78624410157102),(937,7932924192900087103622),(938,139104597278893),(939,11745280139),(940,14430003350),(941,105565331505215),(942,864791193610469439),(943,105565330866239),(944,1116998272918937664),(945,136351656632416),(946,1089988770453708864),(947,1139547611231699122),(948,576514084792098896),(949,1139547611231748312),(950,1121502422369714342),(951,16644964481),(952,16644571265),(953,136351656714294),(954,9297942725251046023214),(955,9298212941231439749181),(956,783706608773414958),(957,1053905541636317280),(958,16309330130),(959,133055269232743),(960,1121502422705234089),(961,16711983288),(962,101167351931027),(963,9150548926544216793134),(964,113812071145615),(965,562985691710423069),(966,62128917250127),(967,11745280135),(968,12617965715),(969,7785075503138941591650),(970,508960090515767313),(971,4612231017211802509404),(972,1089992620221554834),(973,6604483882421530288226),(974,35665599322621071577104406),(975,1515701),(976,1094503364593827978),(977,134156727894231),(978,564559297937638673671957897362),(979,1117010361103884343),(980,9150639008432972570679),(981,106115221528747),(982,436896998114123801),(983,4612194984015663169596),(984,38690238463192243689455676),(985,594280739692173386338611576846),(986,436899746691932177),(987,12953460906),(988,12617916589),(989,851250702679785528),(990,1135028616293875868),(991,1116976274834137143),(992,7785332210516859191411),(993,9335169523210190774445),(994,9335169527061367193780),(995,544999333566079032),(996,864790096045736000),(997,14094262411),(998,13624557707),(999,11745304711),(1000,3800308532600788828174),(1001,864787345521631296),(1002,133605831139506),(1003,13557530771),(1004,3800308532600855977998),(1005,4722911454162846146608),(1006,35667111987164711735410735),(1007,1080963977804906559),(1008,4722803383716721319953),(1009,14430060691),(1010,963870387493060671),(1011,1117027414004408500),(1012,508960090112909329),(1013,8486466149785069477952),(1014,376370346302662927150102134806),(1015,1103514963975757970),(1016,1085473625686335657),(1017,11946811535),(1018,6604465837232668205094),(1019,851250702679785520),(1020,932350686452187279),(1021,100067235856447),(1022,195),(1023,15906341037),(1024,684599925757370391),(1025,113809252540462),(1026,15772303567),(1027,128654807253130),(1028,139104597278913),(1029,1080959577744744497),(1030,38690090871215907775381529),(1031,1080943079768596527),(1032,133605831139509),(1033,626464157735033522699033706552),(1034,1099011912761753775),(1035,9150449786876590481433),(1036,62266837853094002279137414),(1037,16309215434),(1038,436897547668676625),(1039,16979959978),(1040,8412710711340798935190),(1041,9002983991055238496320),(1042,16309256407),(1043,1053957773270892682),(1044,968389382498336903),(1045,74962256289185971424395310),(1046,13893197974),(1047,9335151508261589835914),(1048,9150449853405299318936),(1049,1720525),(1050,968379483135492160),(1051,41210733140491665397779388095615729720),(1052,7084382990303103352984),(1053,75264635363109006095352008),(1054,968389380350853254),(1055,15772303499),(1056,69519986937908557633470598),(1057,8486326530506415587462),(1058,1053963272842526894),(1059,9298280542513307254996),(1060,134156726853683),(1061,133602945056918),(1062,4169243409676329164814),(1063,529881862313000388621442007054),(1064,16308953258),(1065,12953428138),(1066,1139547611231781084),(1067,7084360467906450227263),(1068,1121530462131003561),(1069,9039899997201130422428),(1070,14161363091),(1071,1053960522049937546),(1072,1117010367009726510),(1073,133605160050838),(1074,16980467917),(1075,133605831188693),(1076,16309305557),(1077,9187505488733838868674),(1078,67624327675960),(1079,1121530462063894697),(1080,136905573990569),(1081,968374534997680271),(1082,133605831098551),(1083,4722915988552356184126),(1084,5132066196407620016681475903127746),(1085,544971293200973880),(1086,4501537040869876047934),(1087,133606435078322),(1088,128656954998922),(1089,76473745632148872733720770),(1090,16443154602),(1091,133605831123122),(1092,1053955574516048010),(1093,38690090871215907842564121),(1094,134156727894199),(1095,4722875442960161013777),(1096,3579091732100301332494),(1097,1392701),(1098,133606434857099),(1099,1139547611231781052),(1100,869295345343209638),(1101,15436898475),(1102,995365892903387224),(1103,35667112131297494145032214),(1104,4722929486155689426973),(1105,4353868498943659786262),(1106,116009685147786),(1107,544997684231815238),(1108,13892763787),(1109,950360688727310483),(1110,14429839531),(1111,14563877006),(1112,118761685926023),(1113,1094498966547374258),(1115,69521204589670402503540930),(1116,1026931779138240669),(1117,1053963272909848714),(1118,8486331036855090659496),(1119,76473708738656327737770163),(1120,945826297002311768),(1121,35667112131297494145056847),(1122,1121530463808970968),(1123,121502545150015),(1124,968369587530244159),(1125,76473745663678469782438082),(1126,1080992019110232231),(1127,5111783787408652626005323712725159),(1128,74961333870937287085834423),(1129,9298276039463033012434),(1130,4464548950739855573017),(1131,544999334170386520),(1132,1040450275608289415),(1133,139101174382762),(1134,6825826766117115674662),(1135,14429569159),(1136,616563056268892237742038507655),(1137,106115221553213),(1138,12953469085),(1139,968374534997622918),(1140,9335169527061703000269),(1141,4612217505313006010430),(1142,968374537145409671),(1143,544971293200973849),(1144,7969961796232091926607),(1145,9187532497135450030186),(1146,1121530462130938039),(1147,436900847076180033),(1148,576514084523606095),(1149,4538408002222931247184),(1150,4722915973707069898807),(1151,9335151511563212128460),(1152,1121529913046376658),(1153,1053937981860438159),(1154,810743601982406702),(1155,101167352135827),(1156,133603012305043),(1157,9298280542513911234761),(1158,139104060408001),(1159,133605830836371),(1160,828762948696940713),(1161,8117116896465646272562),(1162,15906603213),(1163,36876591452328371157786706),(1164,3800466176182080364561),(1165,824254399454986286),(1166,846778446986461247),(1167,9298248963432396005392),(1168,15772385487),(1169,1121529913046393045),(1170,4612231017211802476632),(1171,1121523315305160857),(1172,14765727957),(1173,626472622208523650349258932396),(1174,4722897970854774947902),(1175,52593586324489687966351406),(1176,833236304170303536),(1177,1720413),(1178,75264635254966529005436976),(1179,909797499983347800),(1180,76171514204260216671240372),(1181,12617900171),(1182,770149624362426382),(1183,9335169527061367455956),(1184,118211594018951),(1186,118761685926041),(1187,968387729405665423),(1188,9150404751430072582169),(1189,1139544311555596466),(1190,133605092352139),(1191,15772385419),(1192,73148646153821141134328012),(1193,133053122207883),(1194,534854176828931903333271257224),(1195,125358352974024),(1196,9150404798711757217846),(1197,4722875442960160981071),(1198,4464634536725028732953),(1199,8486321992267675230262),(1200,15772041391),(1201,16980123818),(1202,1135043461982617789),(1203,133603012305062),(1204,1040450275608019079),(1205,1089975025887764626),(1206,1089971177395667090),(1207,133053122166930),(1208,4464621025928226742289),(1209,16308994231),(1210,563003286044147741),(1211,833236304170303548),(1212,127008090284167),(1213,623997044361353740367232049351),(1214,139104127525034),(1215,576514084456497177),(1216,1121502422705299632),(1217,1139544862318362829),(1218,15772041355),(1219,4722875425365827223569),(1220,4722875425365827223599),(1221,1090000867967975594),(1222,819750799357239312),(1223,100616455241875),(1224,1482922),(1225,9335151511563211866284),(1226,1121523865061089449),(1227,1121523315305275561),(1228,1103514961828012178),(1229,76473561182700541968744619),(1230,16308994195),(1231,1139536064144801986),(1232,133605831155925),(1233,16979935389),(1234,15772123311),(1235,10268860558),(1236,1139544860908757171),(1237,1777877),(1238,576514084523597841),(1239,133603280724138),(1240,136905506963637),(1241,869298644146520118),(1242,1053955572636999818),(1243,1035933479626129471),(1244,7084369478404239851583),(1245,7969961822627082592394),(1246,14564368594),(1247,35666890743346460969328665),(1248,864791193677455376),(1249,4353868498392762753046),(1250,37783396492999086156800060),(1251,14429610126),(1252,9335133493863080468661),(1253,9298023808193931870364),(1254,9298023808193931911324),(1255,9335115476166841483452),(1256,100616723816599),(1257,873796744135131270),(1258,4353949574183386660902),(1259,14429839495),(1260,9187577558973266985127),(1261,8486470663288824971398),(1262,1040432681274695830),(1263,959381633421082768),(1264,563016481593081918),(1265,139101174431920),(1266,1089977224910946450),(1267,968357492902936600),(1268,139104932954293),(1269,69823878766432928203858114),(1270,53332488683585),(1271,436899747228819481),(1272,1139547607875846313),(1273,436884902144081976),(1274,1139543209829400745),(1275,1139544862318485692),(1276,72846193301957052991029393),(1277,1121523865061171383),(1278,7158165463545855164550),(1279,125906430140503),(1280,136349643120727),(1281,136353804386393),(1282,7896134288640320413774),(1283,6752183951195412414550),(1284,869298094524981415),(1285,70428415467721786926940354),(1286,1053925882802675799),(1287,1089954680358510679),(1288,1139516820946280621),(1289,97868280291471),(1290,100617059360915),(1291,35667112144808293027143702),(1292,35667554911710304667295782),(1293,873801693548175494),(1294,136904567341208),(1295,963875885588070463),(1296,8855364996965891448886),(1297,563012083009683516),(1298,4722884455657577889854),(1299,4612235521360111566877),(1300,292760367212609550),(1301,4353895520541424107599),(1302,544988887534731344),(1303,977386684672082064),(1304,62126769504303),(1305,4722884455656973852734),(1306,1080994218401956011),(1307,9150454355355390812312),(1308,9298276039463032750258),(1309,74960522106096258035064984),(1310,563003285641355293),(1311,9298086833846011830353),(1312,7600761199081552486428),(1313,869298094457921712),(1314,7121276478999942758446),(1315,9298194954321929101383),(1316,851281496925184150),(1317,75264635363083714307678375),(1318,133602945056915),(1319,576522881220673615),(1320,7158160953349493571718),(1321,74958714018885524687282239),(1322,36573806464478319221088278),(1323,31133418919791602168225814),(1324,1099011915244781735),(1325,7158165463547801387146),(1326,927820695659610193),(1327,1116991675178483832),(1328,878302542450212950),(1329,968374537145204799),(1330,56826339641450344322777230),(1331,1121528811319910573),(1332,12953493682),(1333,968375087236792473),(1334,1139543211641372845),(1335,5111781311830583937523975525310631),(1336,76473708765689468830515373),(1337,8966153548904489427118),(1338,76171477310752275358351477),(1339,124806650757288),(1340,1026921332368310440),(1341,564559297457987292910505246854),(1342,8412526040113757872262),(1343,106115221545133),(1344,1135041812513841332),(1345,8929151952371149840465),(1346,36876591447820373215297586),(1347,9298249016208954138736),(1348,15705333935),(1349,133605160050823),(1350,563012082338488349),(1351,4612194984015662907421),(1352,4612194984015327404061),(1353,1026921331764297885),(1354,133603280740522),(1355,4612122915424226746393),(1356,896317493198766215),(1357,133603012305031),(1358,8412544060559849742471),(1359,134156727804079),(1360,101167351849095),(1361,136903225057464),(1362,14765121675),(1363,1135041810500346035),(1364,626472622208523650349258932401),(1365,968375087236792467),(1366,1040432681274720431),(1367,761939),(1368,8523422683936205406358),(1369,869295895166189739),(1370,5132063721132225743661129375572140),(1371,623997044361371742119478616244),(1372,5111783787408689352836095596200105),(1373,9298280542513306992820),(1374,76171514204268461733347497),(1375,1121521114201645228),(1376,16980025522),(1377,133605092581515),(1378,824242304827080728),(1379,810742502202212376),(1380,9003105611334519472275),(1381,1053941280395296874),(1382,12617900205),(1383,68915929865476964667949194),(1384,623995229164649726271867469996),(1385,927840490828922958),(1386,8486430115490425069607),(1387,1089938736970170456)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576631,get4 s2576631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x236a45ac49d09bd 0x3c002894381ce 0x2b66080800b0bc2 0x85410783dd0892) (w 0x3a44a14adb8336 0x66c10782150202 0x2b76120850a9287 0x250c0028adf87be)) (q (w 0x2b6c0cd8215041e 0x250c56f800a9287 0x66c107821515b6 0x250c56f800e9287) (w 0x66c107821515b6 0x8b4444839e9287 0x115422c822f027e 0x94444b819b040e))) (q (q (w 0x19c24a1cadb1286 0x13043544adb80a2 0x2b8629983bc95bf 0x2c00780050bbd) (w 0x1441784ae38d12 0x3c002854895cb 0xa6a573c6970016 0x20841c6429b801e)) (q (w 0x1b0a574c3271066 0x1b0a575c2b7057e 0x282a576c2b30576 0xfb403d80e905a6) (w 0x219c54586c30926 0x2bac1488565067e 0x20cc3fe8ae91036 0x8aa2b2c327071a)))) (q (q (q (w 0x125c4244aef8fea 0x133e267857307ca 0x2a52424c1ab1295 0x41417e4af18282) (w 0x2bd6202855e95e7 0x2bde38b84a70ee1 0x1a0257cc09d14b5 0x137257dc4bd0986)) (q (w 0x18da57ec3df07b6 0x234a364c80f0d92 0x2bfe13e827b0506 0x2c0611e813f1529) (w 0x2c0e108821915a5 0x522582c1af0925 0x20c2583c569085a 0xe542a3483181f6))) (q (q (w 0x6140c485da8a8f 0xe5e1cb85469613 0x7822a3c1e91461 0x22ac24a4b0b94f2) (w 0xe6c2df4b0d8362 0x2c3e119823f1446 0x137a588c7930719 0xee433b4b138802)) (q (w 0x83c27043b98096 0x14ac1dc4b158942 0x2c5e22d867e8773 0x143258cc53b04c1) (w 0x140426e4b1b893a 0x223e447857e963b 0x223a58fc4610cf9 0x12c33b853701b2))))) (q (q (q (q (w 0x2c861e58422911f 0x15fa591c1050ae5 0xf441fc4b2581b2 0x9fc2624b2788ba) (w 0x14fc2ab8370898b 0xc4e18989f886e3 0x14fe4ec81bf119d 0x155e0e281c10a15)) (q (w 0x1c424fcc4b10d01 0xafc1da4b29811e 0x252a1dac541116a 0x129c4c94b2b834e) (w 0x2cbe1af878c965b 0x782598c393075d 0x243a599c1bb0382 0x7bc12f490f8362))) (q (q (w 0x2cde4e6822e966b 0xd9433983090ed1 0x12ec35e47698776 0x4ec53c4b39896a) (w 0x2cf60a880c89677 0x8b4118814f04a5 0x13ac27486b0967f 0x2d0e14b86d29683)) (q (w 0x2d16245848d004d 0xa445a3c40f09c9 0xeec1b2858c9693 0x290437d47698ed2) (w 0x28fc37d4b4b8b96 0x1da45a5839b0d82 0x15f418385888df7 0x53442947138e26)))) (q (q (q (w 0x13a42a5476980e6 0xc3c1b286b89697 0x14925a6c3bd0776 0x13ac3464b4f8736) (w 0x2d4e275862696a3 0x1a3a5aac33f154d 0x12fc30e4b578a56 0x7b44364b598986)) (q (w 0xce415f838096b7 0x1ada5aec4e109be 0x1e343104b5f8532 0x25242cb4b618c26) (w 0x205c2cc49498f7e 0x95c2ca47bf8f7e 0x2c56748178b32 0x86405e4acf8202))) (q (q (w 0x111c28740298052 0x17821d3c3a70522 0x1aca5b1c1930332 0x1bb25b2c6b9087a) (w 0x1df434f46ed83de 0x2da6026816696cf 0x2dae33684ed0ce1 0x29b214dc69f0535)) (q (w 0x7bc2bb4a6d8492 0x97c0bd8b6d8b1a 0x10a418e4b6f84c2 0x13b435b431d807a) (w 0x18ac028857896e3 0x2dd6276869896e7 0x2d9635e84ed16c9 0x2dde31782570bf5)))))) (q (q (q (q (q (w 0x2de63bc82570e35 0xd9443082570c75 0x1a025bdcb77068a 0x14ec3164b7d89d2) (w 0xa5c05f4b7f8cee 0x40c0f481e4817f 0x13925c0c16504c6 0x4e45144b838802)) (q (w 0x2e1608689669453 0x22f25c3c4f510f5 0x29e45604b8994f2 0x17825c6c00b1717) (w 0x12c43384b8f837e 0x1bb629a86ec9723 0x1a0a5c9caa709c1 0x13824fccb3913f2))) (q (q (w 0x1aba108c2110942 0x2d0a59cc6bb09d6 0x6ac1164b438986 0x2da609c8b68972b) (w 0x1852398c7310d09 0x2e5e5ac867b0982 0x2c002800f0ab1 0x86420284de9733)) (q (w 0x19ec25d86a89737 0x95c130477f8efe 0x14007854c973b 0x49c00b4b9f8016) (w 0x2e8620588b4802f 0x2d22542c4bb1509 0x1d8429343ff87fe 0x2d2625084de8ec3)))) (q (q (q (w 0x137a496c4b31259 0x53456744898912 0x18725d2c12f1747 0x188a5d3c4bd0972) (w 0x178256fcba715be 0x9043a0892b032e 0x1a04276867c9753 0x2eb61288a709757)) (q (w 0x1aca5d7c4ed0d69 0x1ad635a86af1286 0x2ec6128824d14ed 0x2ece07d824d1325) (w 0x29025dac1c90921 0x2ede1df8a3f1142 0x2ee629b852d0d75 0x29aa5ddc09303c9))) (q (q (w 0x6824aac09b12aa 0x3ba535c0f701f6 0x25525dec27905aa 0x2d40f24bbf850e) (w 0x2f0e0c8826c9783 0x2f1631084b70d71 0x19ca5cfc69b173d 0x15ba5e3c59f06de)) (q (w 0x2f1c184858d06de 0xa525e4c3bb077a 0x2b3c46d4bcb8402 0x1b0246dc74114f2) (w 0x172a5e6c5b106de 0xe6c33a4bcf8736 0xd9c3424bd18b7a 0x2f3c3604bd38b62))))) (q (q (q (q (w 0x4bc4b38ab6979f 0x2f5610180f70246 0xef45e383070db1 0xd9c2d346d98776) (w 0x2f660f885e097af 0x2ec45edc5e10ecd 0x127458d8755049a 0x268420783808eab)) (q (w 0x1e825eec8b50a82 0x17941e48875085a 0x2ec44d0442d8012 0x2d7415f8b1b0702) (w 0x268624e88b50a82 0x2bc25d6c0fb1759 0x2ebc35f4af1847a 0x944ed4b419682))) (q (q (w 0x12525d7c1e506ba 0x2f7e3b68bb187ea 0x1b0a244c3eb0911 0xd721f7c9fb07de) (w 0xd441fc435d87ee 0x1e8c1f784d503ba 0xfbe1938bdf0912 0x2b421fbcbb103c1)) (q (w 0xd6a244c1fd0bc2 0x6601880190582 0x2262160c28b070d 0x2b42537c0f714de) (w 0xfd42b34ad183fa 0x78c42582070e02 0x12cc3544bb1835e 0x12e435e4bdf8962)))) (q (q (q (w 0x2f8e258858c97c3 0x2f9633883090b15 0x2f9e35d89e10d6d 0x2fa633889e10ce9) (w 0x2e225f5cbdf0a4d 0x2fb6103878314ce 0x401283871375 0x176c08d8289051e)) (q (w 0x7940d28a790202 0x26ee5f688bd0622 0x1aaa5f7c4551681 0x29a25efcbdf17c2) (w 0xfc455b4a69834a 0xfe25f0c20714d2 0xa944b48bf18266 0x6b40eb813f140e))) (q (q (w 0x19ca4b4c22d045e 0x2f9c35c4be997d2 0xa1c15f893897cf 0x22f40d28ab70826) (w 0x2f7c2934939840e 0x2fd65a0852697e7 0x2ae610180f71571 0x2f9e5f4830717cd)) (q (w 0x19ca5f4c4b10d71 0x12e43534b919722 0x19c25fcc6b717ef 0xd6a5fdc66b0972) (w 0x9445e142a18542 0x11ec38289ce9787 0x210a4e7c4490322 0x273a5fec5e1000a))))))) (q (q (q (q (q (q (w 0xbe45958bfd04a2 0x115c4a184150eb2 0x4040028a7a882b 0x80c4fa47598016) (w 0x26841f781e4939f 0xfbe45a840507e2 0x154a1b1c3631325 0x12744ec455384a2)) (q (w 0x22f4091826c93eb 0xcdc1c64a7b83c2 0x110c25485529657 0x9044b944a984a2) (w 0x7940918a788aa7 0x9043a089e303c6 0x2ff61018bfc97ff 0xa9a600cab917d9))) (q (q (w 0x6821a8c02306a2 0x10044fd415782ae 0x29ac0e489809807 0x301e012811a980b) (w 0x8142a089f51781 0x9ec399875493eb 0x101420183eb091e 0x81445a849d13ea)) (q (w 0x22920cdc2050336 0x1d0c53483f70016 0x4340d781e303e2 0xfd451c43eb92ce) (w 0xfde0d7896714d2 0x1d0e4a78799107d 0x2efc15447559682 0x27d627485ec8f33)))) (q (q (q (w 0x170c5cc4bbf8536 0xe3c3de83908b87 0x1d041888b888f7b 0xb4c4fe4b898482) (w 0xe6c5204b9984f2 0xd9c33f4a41947e 0xc3c2e34bc18b56 0x283433e45c78ae2)) (q (w 0x1a9c25f867e941b 0x302e0ae84689813 0x171e1df88a10b8d 0x171c2c786ef0d75) (w 0x16441b385be8b8f 0x2adc60284de8b23 0x27f408a85e68ddf 0x303e1cd873e981b))) (q (q (w 0x2ba22e3c0d30b8d 0x12223bec3270efa 0x80c1038aff01e2 0x114423d43d387a6) (w 0xe041428aa30913 0x1db4539840b0e6e 0x24c1038bed14ce 0x2ec451c8887014e)) (q (w 0x115c22a8a6905f2 0x115c6004c11835e 0x163402886729803 0x2b6e56d858a9827) (w 0x280c0698459176d 0x57460880d71802 0x4d609a82c2976f 0x1d6a161c0a714c5))))) (q (q (q (q (w 0x57436447298e52 0x279e04a89e68d93 0x1592531c0931589 0x35c3ad456587b6) (w 0x29860068a60958b 0x27221d8c3b10e0d 0x250c5d647078382 0x12a607d84a89393)) (q (w 0x2af25d6c07b0459 0x6944594abd81ee 0x1b4612b86d09167 0x1d5255cc9431571) (w 0x70452447558012 0x29c607d8a709493 0x2b2217ec4b705f9 0x9643ec4ac98366))) (q (q (w 0x1bb612c86ec8fb3 0x134245cc7fd1171 0x9543ed44d18a66 0x305612c81668fb7) (w 0x7525a6c3ad1699 0x81c55b4c1784b2 0x2a162768a84956f 0x14fa467c783119d)) (q (w 0xeb437d453f8f06 0x1bee0088a60875b 0x5a205fc4bf017d 0x14d43ed416983fa) (w 0x298606c8bb68fb7 0x1c225dbc3090761 0xa1c4ef4c198076 0xb94170847a93bf)))) (q (q (q (w 0xec18f838f0756 0x65c09486ff01de 0x7944dd8baf0216 0x149c1618049035a) (w 0x300422b8bdf08b2 0x1bec05380d701a6 0x5746088bef068a 0x12429349bb94c2)) (q (w 0xf4180846894c3 0xad455189fd112a 0x276424f83810502 0x2a6c263873707d6) (w 0x8b411e823112ce 0x226c51c4c1b835e 0x8c411d8c1b07ee 0x78c48480cb045a))) (q (q (w 0x8b244dc1af01ae 0x226e0d7889b04ce 0x2c2e55e8be11615 0x1c225decbbd0e11) (w 0x2745de84691732 0x24e409481e50146 0x287437787691616 0x26ec44d80d701b2)) (q (w 0x3642e3493982ba 0x24e42e3c0d71406 0x28c52849399376 0xcd414588ba943b) (w 0x171a45dc881065e 0x171e49c89bb040e 0x18c01d83d50db1 0x1bec37f8aa101ca)))))) (q (q (q (q (q (w 0x6b40f280d7068a 0x233a49cc0a703c6 0x7940d2893917c2 0x11a249cc0a703c6) (w 0x6b44b4875300ce 0x8bc11689030072 0x25a637f80a7068a 0x2946133815d07a2)) (q (w 0x2f7c29385e9177d 0x1241038a5108ba 0x26ec49c820303fa 0x8f411645e98b8e) (w 0x17a40d781e315a2 0x1f122e3c5c7014e 0x5340d28ba9084a 0x171c1208963045a))) (q (q (w 0x179a2f4c5c713c6 0x12941c082810f96 0x4bc26f84e50fde 0x1da456781ad0246) (w 0x9043a08963045a 0x29ac3e5c9e301ae 0x5744f185e91286 0x2b3a2f4c0d90b8e)) (q (w 0x26ee117893982a6 0x80c0fe82070f8a 0x171c12087410bd2 0x29465358aa88bd3) (w 0x2e661268a6b1485 0x17a62e385530bd1 0x2f7442a84210acd 0xfbc24e89a116ba)))) (q (q (q (w 0x10860a6814887df 0x29441e8896904d9 0x36412089730482 0x25a60ae85c70bd2) (w 0x1f0c4d0cbfd17fd 0x25a422e82410e82 0x17a405380d91732 0x26823e1c15d0b8e)) (q (w 0x29c24b4c2410e82 0x115c4b480f5082a 0x1f0c120874114d2 0x5742e385e9014e) (w 0x1f0e3b48bfe882b 0x10541038969814e 0x133220ac5e90b8e 0x1e5a266c6930daa))) (q (q (w 0x14427d806f0182 0x16043328a5d11d6 0x10dc24c815d0d8a 0x1174346806f88c6) (w 0x1a5424c85c1099a 0x280434880d90d26 0x34c06b873d0cee 0x226c20a868f082a)) (q (w 0x227c33240c182ba 0x1336044867708b2 0x220427dc0091831 0xa5c06683470632) (w 0x133433b84590cca 0x115c20a868b08aa 0x19dc06b8a010e7a 0x30460880c1082a))))) (q (q (q (q (w 0x109411740c182ba 0x9043e289e314a2 0x26ea212c0d91732 0x9043e284250406) (w 0x57406c8b990d12 0x80c4f144cd882a 0x29a44e78ae28b8f 0x304266824114e2)) (q (w 0x1441d844cd882a 0x199452e868b0bd3 0x3042a984cc8d8b 0x163c27585868183) (w 0x54c5d485c6899b 0x1d044b1822d1272 0xf922e3c2410f8a 0x57e1e2841f02be))) (q (q (w 0x81c3c187691615 0xfec293815f0d16 0x300434786ef086e 0x1a4434a84e9040e) (w 0x36420a868d02ba 0x1b1434743e58182 0x160422a845f08ba 0x19dc1f280d9082a)) (q (w 0x81c3e543e5882a 0x3041f289431732 0x226a1f2c0d902ba 0x1b160ae83e51822) (w 0xf94362819b07dd 0x66e06082070f06 0x1a2c263820707d5 0x66c25d84bf0d22)))) (q (q (q (w 0x30606084150cee 0x149a0cdc27b091d 0x57e274843702be 0xf9611e823b14bd) (w 0x2c00780e50ed9 0x2f540808bd9000a 0x81c3c184c70476 0x4bc55b410182aa)) (q (w 0xc2c1d843eb81ee 0x1b1652c8b3287df 0x5da377c18701c5 0x7840f282270196) (w 0x1bbc13680e3020e 0x182a377c2030182 0xcc3048603138a 0x3a239ec6070c0a))) (q (q (w 0x25745634797835a 0x287406647cb94ea 0x1ff40a1816b1137 0x304071826d045e) (w 0x8bc09d87ca82d7 0x7a45a089f90a4e 0x1f1a3e5c20503fa 0x1a3c24c89e10daa)) (q (w 0x7a43e586950d22 0x1f1c5668a5e8f8f 0x38c377816b03fa 0x30407184650182) (w 0x5ae06080e308c2 0x29d42f6854517d5 0x8ec11e8ae30b86 0x2fca2a2cb410466)))))))) (q (q (q (q (q (q (q (w 0x1a4c36085cb147a 0x34c06b8a030a8a 0x38c23284611682 0x5ae0b586ef0182) (w 0x151611d823d1209 0x126407681fb12b9 0x181c2fe85cd0bf6 0x96c076c2370472)) (q (w 0x16d424c8a270066 0x181c30585fb0b2a 0x147c12e81cb08b6 0x34c22d80330c12) (w 0x5ae060816b01ae 0x7ee30386f50065 0x8de51c816912cd 0x6bc07185690e02))) (q (q (w 0x22f211cc16b0182 0x6bc380845b14de 0x8e42e1c4550ace 0x5ae11c845702d6) (w 0x1a5434686d502bd 0x2f7c348868f0d16 0x68c374415f882a 0xff424c83c5089a)) (q (w 0x182c30086070c06 0x57c30280330c12 0x1cf211ccbdf04d6 0x57c019804911c6) (w 0x1aea0afc16b0472 0x13a4360423989d2 0x126427487c0889b 0x1a4c34a81e3175e)))) (q (q (q (w 0x117c5ef80a70d22 0x57e20a816b02be 0x1a3c34988370d29 0x57c0f48bdf0d22) (w 0x28e20afc0e3082a 0x172e0d7856714d2 0x259c555889501c9 0x172c5788ad11536)) (q (w 0x5ac0af81af15fe 0x172e03086fe82bf 0xb0c02481ad14b6 0x149c2e6c3450df6) (w 0x2d045ef815f02d6 0x9dc14188d08bfb 0x1c040d782368dab 0x57c23085670bfa))) (q (q (w 0x93c0c1826c82bf 0x93e20a8692846f 0x1a342e0806f0d21 0x1be20a852301b2) (w 0x11745a088770d21 0x57c22e806f082a 0x105434a406f81c6 0x1be03785c18c16)) (q (w 0x1bc30284150d1d 0xf4a037c15f08ca 0x28451c8a771602 0x29bc53483f70152) (w 0x1bc22e81af1762 0x1be069816b02be 0x1bc127c24f0c11 0x1164037c15f08ca))))) (q (q (q (q (w 0x29c3c98bae82bf 0x1a2c22a868d078a 0x1a4424c815f14c2 0x1bc5ef8bef082a) (w 0x3b4513415f82d6 0x17ec2ca825b0932 0x57c01985b50c0e 0x2fbc12e81cb01ae)) (q (w 0x93c06985c100de 0x1ba076c06f08ae 0x1bc22b80ed0b86 0x1652037c06f08b6) (w 0x1cc0f48205101a 0x904534892b1552 0x3b6304860507fa 0x3b42548a450849))) (q (q (w 0x180403780c10bf2 0x171a060cbdf0182 0x9ac4b440ed94d2 0x236a060c06f0182) (w 0x3044f18a430406 0x1bc12080ed0952 0x2e22060c06f0aa6 0x1fc453888db03fa)) (q (w 0x90406089730482 0x290c2e340c180de 0x2e2c554415f8482 0x1d040af8183030e) (w 0x118403780c10482 0x226446d415f8182 0x159c4a581730276 0x57c23081af152a)))) (q (q (q (w 0x1bc12080c108b6 0x57e48888bc8183 0x176c52f836515c5 0x19fc1b2868e82d7) (w 0x117407641fd8d72 0x9044b980c100de 0x6b4555406f80de 0x81609d8ace81db)) (q (w 0x93e140827b0da9 0x1d2a12dc1b11555 0x34459b426b8142 0x1bcc3aa852687a7) (w 0x10960fc8a3087ef 0x12a638d854d0b26 0x154e38d81f90b25 0x95c31b87950af1))) (q (q (w 0x17c40fc882a8b83 0x16e22e1c8170b82 0x7ea2e3c63d1142 0x3442e382570eea) (w 0x1d545a541fb8b86 0x49c08d45c78a4e 0x17f603e88c0824f 0x7ea36ac2d3071d)) (q (w 0x2f9c1df46e980de 0x1ba45f98b4108be 0xb4c39346e99406 0x1e5400946ef8e12) (w 0x1bbe50186ef0deb 0x2a1c2d581f909a1 0x1bcc03786ef0c6e 0xf4c0bb46ef9406)))))) (q (q (q (q (q (w 0x3340a1823103ba 0x1ff452d83d380ba 0x1c9e374806f0dde 0x6b404e8a1503bd) (w 0x1ff4077822483bf 0x1c9c377879f07a6 0x2a1a1e9c06f0dd2 0x174268891f0f2a)) (q (w 0x77c04e81e9019a 0x1ba450186f307a6 0xfdc2e3871887a7 0x5145fa43f78de6) (w 0xfdc0d686f30462 0x94a1e9c6e907a6 0x8b409f85671166 0x6bc0688851112a))) (q (q (w 0x274392884a87ef 0x170c1fb8b791212 0xfde1e98a0300de 0x28e44b381731109) (w 0x6bc2b488150e02 0x22cc51c45c795fe 0x1ba60d788950ace 0x1bbe0d788411095)) (q (w 0xcc21686e90951 0xf4c03785c707ee 0xb54169846887a7 0x205c1b781fa87ef) (w 0x7ee1e985cd00de 0x51c4c5864f0231 0x210a08cc3cf07ee 0x2d02216c1ad0142)))) (q (q (q (w 0x2fcc25487278232 0xf4c037842d0066 0x2f7c5fa473d83f6 0x1d2c230873c8e97) (w 0x29c42141fb83f6 0xf4c0fd81af0b8e 0x182c5a7860483f7 0x33c2e085750b6a)) (q (w 0x126437043d381aa 0x1c6c2a585490e32 0x7fc04981df0eae 0x1d5c2a646e187a6) (w 0x7fc049873d83be 0x7ec1e986e10eab 0x272c11743d380de 0x3d406680cf0072))) (q (q (w 0x78c0f28b790236 0x1b8604981ff0f0a 0x1dd631b82570c09 0x24c0ef8757140d) (w 0x7fc1e983650dc2 0x1c621e9c1fb00de 0x1b862a58549124a 0x1c963c28725131d)) (q (w 0x1c92393c72717e5 0x1c9c370408f811e 0x1b860fd808f07a6 0xeec1c983f7071d) (w 0x7ec04786e10a9a 0x1c963fb822c8dc3 0xf4c393c4610e95 0x26c50346e18dc2))))) (q (q (q (q (w 0x23c08c87110e97 0xf4c0fd8bf31682 0xf4c39386e106ca 0x3ac38089fc8233) (w 0x23c1e9c6e915fe 0x4660fd81190b8e 0x18ca0fdc39311ed 0x21044c745c78dca)) (q (w 0x14c5bc86e1835a 0x1c743844701819a 0x27431684a914ae 0x170c3808089014e) (w 0x170e03786330be2 0x170238ec95b0c55 0x1bc2f885c301aa 0x18c09387988b83))) (q (q (w 0x1243a981e5019e 0x23c04d86ff06b6 0xdbc31685990b87 0x1bc2e0835f06ca) (w 0x148c44588168b83 0x95c30083fd00de 0x35449747278b82 0x1c9e2e082570e4e)) (q (w 0xec3c9c3d5075d 0x26c37f87530ea2 0xdbc4308817011e 0x1bc2e082570e4e) (w 0x1c9e282838e8b83 0x8c42b3803d111a 0x2de43ccc895045a 0x17040d786ef013a)))) (q (q (q (w 0x2e322e0c11900de 0x2b9a3e0c22f0492 0x2c240c48ad314ae 0x774070817708ce) (w 0x8c412582450492 0x1d5c03080891436 0x1f1e2e6800d0286 0x164c2a9859d0a91)) (q (w 0x92c02e80e08aa7 0x2743e5c22d019a 0x154e3e38553035a 0x77c3ab80d50de9) (w 0x154e2a981ff0126 0x24c0ef87570e21 0x17341b28a0303fe 0x50c11845538aa6))) (q (q (w 0x1bc2a985c08deb 0x6240bb45538232 0x1f0412581dd01c2 0x50c0308a1b0462) (w 0x1a6c04e854d001a 0x15340d687ca8b83 0x18143aa85c10eae 0x1bc2a9863704ae)) (q (w 0xb4c38e45538232 0x6bc3cc45c18e12 0x29c38d85c10e3b 0xf449b45c1813a) (w 0x16641b785c08eab 0xb544be898a8b83 0x13b431a8755129e 0x1c6c37786390b8e))))))) (q (q (q (q (q (q (w 0x17062cc836f0b82 0x256c315845f0d0d 0xdbc2e08009035a 0x23c43a645c18b32) (w 0xd7c1b2862d011e 0x3542bc830f0f2a 0x2f2047c093019a 0xe3c2e3c375018e)) (q (w 0x2e323ccc2d30596 0x17023e0c7c1027e 0x154c08c806f011e 0x1e540fc856e811f) (w 0x1c7c2cf45c19462 0x28c40fc800912b6 0x170238fc0a70e3a 0x46438f80cd00a6))) (q (q (w 0x170604785530066 0x170425481ad0e49 0xcc047817d00de 0x29c50144a98aa6) (w 0x1c7e4d180e08b83 0x1c9606680530072 0x280c21685930b82 0x46403784a906de)) (q (w 0x170651482308953 0x8b40a3813f1569 0x293c5b547c7845e 0xb54169887d0f97) (w 0x2404785530e12 0x12a404d871d0de6 0x1fdc3e3480d8232 0x2034377803302fa)))) (q (q (q (w 0x1f1e08c8553011e 0x8bc11681ad01cd 0x1ff4415c7f7101b 0xcc047817d0f8e) (w 0x262c23447c78aa6 0xe41c7822f0a0e 0x20de06680630076 0x2552420cb750d3d)) (q (w 0x20da43bc2090056 0x12a408c80930dde 0x221604d8b28906f 0x221450380111055) (w 0xcc047817d106e 0x1f1c1b284a90aa6 0xb5451986ae811f 0x19fc38e86b70e12))) (q (q (w 0x154c39280a70012 0x12a6047806f0232 0x1c2416a892d0d5d 0x1aba3e3c6b70012) (w 0x149c432882b89da 0x276c18f895506ea 0x1d5411789a30f32 0x1adc004800d0966)) (q (w 0x1bbc3e381e5024e 0x1a6c3e082090d4e 0x92c15786ae8eab 0x2f418f8085144a) (w 0x1d54421835f06b2 0x1adc3e381e5024e 0x12a410480930dde 0x1a6c08c85530f82))))) (q (q (q (q (w 0x2e72042c08f0d4e 0x23542d580d5101e 0x1534008880d0466 0x18dc2a98033010a) (w 0x228a019c08f00de 0x28c2042c62b0fd6 0x244a047c5270992 0x13b41e28ae10726)) (q (w 0x11843158635060e 0x68c319863908ce 0x12a60a18231035e 0x30640f2809b0add) (w 0x5e40c0817700aa 0x235412f826103d2 0x6bc11782330012 0x1f0408381430462))) (q (q (w 0x12a429384611082 0x50c11881af17be 0xcc2a9811900de 0x12a6050898e80ab) (w 0x2b3c08385270de2 0x20341188ac10492 0x1a5c2a48011035a 0x1d2c2c944c98dca)) (q (w 0x154c26481188b27 0x8c2264c0550066 0x1d2e0a286f1835a 0x892096c7fd0259) (w 0x27f407780f3015a 0x3ce1a2824f0b26 0xf7c4c78107159d 0x93e43a888d00fa)))) (q (q (q (w 0x164e31a84ed0c71 0xd940d685fd09a5 0x2eac4208acf020e 0x2b042b38249049e) (w 0x6b43a5880d0462 0x134e1fe80110a36 0x41c567824f1081 0x8c456085670492)) (q (w 0x6b43a5880d131e 0x1aa22fec0a10022 0x1a9412484ed049e 0x20341188ac10ace) (w 0x134c00881ad0e96 0x464264812d0bfa 0xe3202ac0550066 0x154c37244c9874a))) (q (q (w 0x20aa269c0550d4e 0x8c40d786b708c2 0x93c5b845538286 0x92411885670d5e) (w 0x20340d6874b048a 0x134c2a9854d0022 0xce02a80330232 0x1bc31d82570a4d)) (q (w 0x29c57440558c12 0x1a8402a86f317be 0x295c33940558066 0x22404982d31406) (w 0x17343ab86830e12 0x50c11881af0012 0x15401986ab0a4e 0x134e4288bde8233)))))) (q (q (q (q (q (w 0x46602a81430232 0x280c339805d14a5 0x2740ff873b019a 0x3a2a9c5cd03be) (w 0x212c3cf813b020e 0x2f7c05080ed0792 0x156c2a985270de6 0x15401986a10232)) (q (w 0x70c05c822480ab 0x126c0f38081020e 0x2840d8832b04b6 0x46638e86e88173) (w 0x1c2427682d50d65 0x46600481190d7a 0x93a0d8c9890c11 0x13b436086bd048a))) (q (q (w 0x1d2c2b386b309d6 0x8cc118814f0362 0x147c32f880d035a 0x18ec02a81190ab6) (w 0x46601986b900de 0x1af4276845f0d65 0x1af20d8c2d31036 0xe34359832709da)) (q (w 0x6c43398b31129e 0x17f405c8b408363 0x6c42ad842d0e96 0xcc35c80550232) (w 0xd0c064403380de 0x2e621680f280ab 0x3ce31589190af1 0x18d208cc74d0dfd)))) (q (q (q (w 0x2438441b188aa 0x2034127c03d0387 0x203212dc7fd045e 0xe4c58843439276) (w 0x18d41e283bb0937 0x1bc31c863317be 0x18e424c803308aa 0x245c31a455380de)) (q (w 0xd6418c84550c66 0xdbc31685990136 0x12642a9835f06ca 0xcc03786390c7a) (w 0x126c27e455397be 0x182c30083c50932 0x126e12b86070c06 0xcc12d823308b6))) (q (q (w 0x2f7c293855317be 0x17f6004874289fb 0x13f6019845509f9 0x2e424d80391125) (w 0x2f7c03785cd0dfe 0x11545f984fd0aa6 0x170c43040b98066 0x126e1af8257102e)) (q (w 0x18ac27ec08914ad 0x1c2460c82d3019a 0x154e31686330012 0x170e34381ad0e35) (w 0xe3c09383a10b8d 0xec0f28725045e 0x12437f80a70072 0x1ff42e180090aa6))))) (q (q (q (q (w 0x13f42fb41278c62 0x1c2460c82d3019a 0x13f612b85f90012 0x154e34381ad16f1) (w 0x1c043a8881d0ae9 0x154c27e88c90dfe 0x115409382570c02 0x13f60748686824f)) (q (w 0x2f7c05c81270a4d 0xaa205cc06f0066 0xd6c22c89550572 0x7fc0678945063e) (w 0x126c40b862d0136 0xd941b7852706be 0xcc5ef806f0172 0x22aa05cc03308b6))) (q (q (w 0x6fc4d4412780fe 0x1d5c39d82d68937 0xad415c80bc8aa7 0x171e3f5862a8b87) (w 0xe34374c32d07a5 0x15b458247018172 0x6bc1e9822d065a 0x1a1a1e9c7010172)) (q (w 0xcc0d784550e3a 0x116c05c83d30e03 0x2df434240b98066 0x2e45f7803287a7) (w 0x4b60d6812c8e87 0x13b42d6474b8d0e 0xd6404d87558b52 0xd7c1b2836f1756)))) (q (q (q (w 0xe3422a859303f6 0x7ee05c803300de 0x1e6635484ed0d49 0xc6428d88c31755) (w 0x2eaa3e3cb6b0dfe 0x1e643e383650dfe 0x7ec3a5803b05a6 0x115405c8743071e)) (q (w 0x21dc3aa47c78066 0x1f0444e835f06de 0x1d2c16487330e12 0xe9405c87fd1082) (w 0x1f1c1c48743073a 0x116c019845503f6 0x1ba446940b98066 0x2e443487010ace))) (q (q (w 0x1154019845b0ace 0xe6c2dc40b98066 0xe437f41fb8c7a 0x2ba2374c25b045e) (w 0x19c06647018142 0x504222898a8e87 0x1d2e0d68686888b 0x229a3e3c7ef11fd)) (q (w 0x9dc1aa480f878a 0xec3a9427784f6 0x276c066838f0652 0x216c3624753814e) (w 0x2144116813f04a6 0x117423281af0f42 0x1e86194838c8d8b 0x2b3a415c2d30385))))))))) (q (q (q (q (q (q (q (q (w 0x68c59148378322 0x21de456823090c3 0x332442c7230199 0x2524131488b93a6) (w 0x1b0c13b89ea9133 0x21c441c8490913b 0x86c3c1483989c2 0x33244fc0ff01f2)) (q (w 0x20a453c7230076 0x2943a148ab80f2 0x230e25b861e9183 0x1832293c04b0a4d) (w 0x14a435d47bf8f7e 0x6c1ad48d18a62 0x14ac35c48db803e 0x12cc33545298a52))) (q (q (w 0x130431948e38ce6 0x236c15448f18c1a 0x23de05386ff06b6 0xf023b0c04b0ec1) (w 0x12c1dd43c1860e 0x230e46186b28777 0x1f82488c0a513a5 0x2b942c747e18096)) (q (w 0x244e0258675147e 0x184a48cc40b1329 0x187a48fc66b0982 0x20ea492c6a50982) (w 0xfb4247483b95fa 0x130431043ed89ba 0x2344360492d8d4e 0xef602583bc91a3)))) (q (q (q (w 0x1b62009c0510025 0x2a414f46d98096 0x14dc29d8636853f 0x24ee2608616925f) (w 0x251633285330ce5 0x23424a5c2571311 0x102c5f645298a52 0xa642d848d193f6)) (q (w 0x255631e86bb0c4e 0x256e2c281050aed 0x1a2a4b4c6fd100d 0x14b433a493b9276) (w 0xa642cf49898cca 0x4340f049a18c26 0x39a4d4c1af157e 0x122c41d49bb8286))) (q (q (w 0x7bc26749c5916e 0xcd419c88b6899f 0x1a9c0828620866b 0x2ee45ab86948673) (w 0x264c1b18a36939f 0x65c41b49eb8482 0x4ae09583b4906f 0x1af2500ca7717b5)) (q (w 0x189250ac4b7097a 0x289e50a86230962 0xefa1a3c04b068d 0x12c3ca43bf8096) (w 0xd2e025834a8f2b 0xd221a6c04b0699 0x12c17843498096 0xbce02582f285e3))))) (q (q (q (q (w 0xbd2177c04b05dd 0x12c1a042f58096 0x278602589e08683 0x25d247ec04b11f9) (w 0x12c3d949758096 0x23ae02588ea8f67 0x28b2512c04b1449 0x12c4b84a298096)) (q (w 0x28b60258a3292e3 0x21f2519c04b1791 0x12c372487d8096 0x105602584148dcb) (w 0x2282448c04b1121 0x12c03748a18096 0x2e602580b880df 0xca060c04b0181))) (q (q (w 0x12c04740338096 0x12e0258936811f 0x14b435b89430d7d 0x102c2af49378a6e) (w 0x102c10a85030abf 0x66a281c94301ee 0x111c148819b84fa 0x9f63958855093a)) (q (w 0xd2a395c319068d 0x9454c4a378116 0x28fe0828c16804b 0xbc2522c3190699) (w 0xa5c1a54a4f858e 0x294e02683b094a3 0x258c10787410409 0x8164f1824113e2)))) (q (q (q (w 0x29860e5846315bd 0x2a0c56d829305e5 0x19c404a80d506b6 0x285457d837b14c2) (w 0x119430384570d6e 0xef2149c1cb15be 0x8cc4a54a158726 0xdac1b6854e94df)) (q (w 0x7160e2821a8a9f 0x16b406c82990c71 0x2b7c23286070526 0x11943a74a758396) (w 0x148c53a8adb150f 0x29d653081cb15be 0x19c254cc3af0d21 0x1a445308aab875e))) (q (q (w 0xbc4163838e956b 0x2ad41c98a610ce2 0x29d453080d91506 0x148c14c8a8694c3) (w 0x298431c81cb15be 0x2b7a149c2930b5a 0xa4c35b81cb08ae 0x29864a58a868527)) (q (w 0x181a080c2410201 0x14544984a759462 0x592498c1810a46 0x2774081860715b6) (w 0x148c0c0893103ca 0x5962c582930c46 0x10144cb82a707f1 0x24c622b86b6854f)))))) (q (q (q (q (q (w 0x145420a817d0c71 0x265e34882930c46 0x7940bb820b1675 0x2ad6054811111da) (w 0x5dc03881db0031 0x83414d813d0082 0xa4c3118ab50402 0x102427b40198d3e)) (q (w 0xa6a27bc4e509c2 0x14fc0df8ab59422 0x1d3c0f289dd03c6 0x148c3488515082a) (w 0x27761498623040e 0x2a1a55bc4650efd 0x148c3488515082a 0x2afe14986230c72))) (q (q (w 0x7244c087950315 0x145431c84150e9e 0x1a4429182930c46 0x2ad423c418b86be) (w 0xddc20984df0316 0x10543a78abf0efe 0x11ac29186910a2a 0xa4c3118639040e)) (q (w 0x79408389dc8317 0x1a4428a84150e9e 0xa4c31182070a46 0x18e447a846b014e) (w 0x1d3c55b82930c46 0x148c3488515082a 0x23d614986230c72 0x41c3bf80a703c9)))) (q (q (q (w 0x81c47a818b157e 0x145431c84150e9e 0x148c34882930c46 0x145403786388317) (w 0x62e0c582930c46 0x62c47ac45b0d6d 0x145431c84150e9e 0x1a4414986230a46)) (q (w 0x50c4e881768317 0x1194053877e93bb 0x14fa55ac2930c46 0x78c22d869f0f82) (w 0x2ad40f2810708ca 0x20f255bc2930c46 0x44455b80e5024e 0x79432d84650efe))) (q (q (w 0x2ad61498623156a 0x2b324f9c23313e5 0x80414d8ab78492 0xa4c3118ab50416) (w 0x62c291878a957f 0x1b42338be48f17 0x162c0c2801880db 0x1dfc348830300da)) (q (w 0x82c100829b08ca 0x661498623156a 0x5dc04181550191 0xd6c1aa81db063e) (w 0x1b6021813d0012 0x1b4154828712f5 0xd7c1c9803f05a6 0x145434f83bf077a))))) (q (q (q (q (w 0x172402180010d22 0x4f4232877f0f16 0x7a41068abf0d7e 0x2ad410582010536) (w 0x18400c82930c46 0x1b60c086b68033 0x162a09ec1ad0451 0x152c02d845b00da)) (q (w 0x97c119813b027a 0x7a4291851504c6 0x2ad410582010536 0x640c582930c46) (w 0x1a4429189f28033 0x16e55a81e90316 0x1454131817914c9 0x188c55a81e90a46))) (q (q (w 0x16c00c818b0526 0x82c100829b0276 0x661498623156a 0x6600c846517bd) (w 0xefc18384630ce1 0x1dfc02dc6910a2a 0x24c0538681141e 0x1dfc49882930c46)) (q (w 0x1b61498623014e 0x4f61b7836b0989 0x60637f82ff11ed 0x92436e87c11019) (w 0xd6c60381e714f2 0x1a7c3bf8bdf1232 0x188c03680190cb6 0xd6a0c2c4570526)))) (q (q (q (w 0x1dfc5ef890b0302 0x188c036818508ae 0x17944ed41818526 0x7a436841858006) (w 0x14544398aa10b16 0x188c00c86070316 0x5620edc8df0526 0x152c37f85eb10e6)) (q (w 0x97422c818503b6 0x188c03680190316 0x1a7c435837b0526 0x6045ef83770cb6) (w 0x1a020acc4570efe 0x22a42a541818542 0x8340f281150f0a 0x1b41498623141e))) (q (q (w 0x1a443ca835f0302 0x5642c586b700da 0x145404783be8303 0x592047c51b0a46) (w 0x23c35e818100da 0x1adc348858b061e 0x62c00c860702b2 0x56402d86b682cb)) (q (w 0x4f41cc83ae80b7 0x3542e485ad06da 0x196434e834501a2 0x1a4402d816507c2) (w 0x4f614981590d6e 0x60634080d5141d 0x4f602d8165027a 0x4f433882a10301))))))) (q (q (q (q (q (q (w 0x1b40b2805b06be 0x188c02686fe80b7 0x2e0402d877f0526 0xa4c31185230a2a) (w 0x1adc4cb806d0316 0x6600c860702b2 0x139415b88cd03c9 0x16e1bd820d06b6)) (q (w 0x2fa036c0190a4d 0x27ec03740bf87f6 0x56622a86b6827b 0xefa0b2c25710f9) (w 0x252a0c0c3070a72 0x24dc35e418b846a 0x1fe406641db8a66 0x1e143ab8a5a8527))) (q (q (w 0xbd2150c1ff0126 0xfbc31b42a9809a 0x1c6c44a85fc856f 0xbfe053809d0146) (w 0xd9c2cc81ff1541 0x1d3402c8579103a 0xdae31481ad01d2 0x208a1b6c5d51085)) (q (w 0xda41a5439986ca 0xfbe0d688ba87c3 0x392262c0b90c75 0x7940f18111035a) (w 0x51423389b481cb 0x1d6c03d80090462 0x295c31945d5813a 0x19663ad84650e52)))) (q (q (q (w 0x254c34ec4671175 0x1ca63ad85d5068a 0xd323c5c4670eb5 0xd1429184650b8e) (w 0x220418c875b0112 0xe6432c478b8f16 0xe3424e83aa8733 0xd94245863b1066)) (q (w 0x15a432c839910d2 0x7fc06780b50c5e 0x1e2c0a187230462 0x1d6c04483450e52) (w 0xe3a1ccc75b08c2 0x1c7432cc253018a 0xd14415471d92e6 0x28c42885d50e36))) (q (q (w 0x17741c647298732 0xd7c438878b8fde 0x1ca42e3834b068a 0x175404483450a46) (w 0xd2e1cc8851045e 0x1ca631d80b90c5d 0xe6405185190696 0xda43c6862e8697)) (q (w 0x18dc31582a70c76 0xd141a5845708c6 0x21441e880930b32 0x28c11881dd05fe) (w 0xd9c3c6434b8732 0x166454b862e8ff3 0x1f042dc863d0126 0x1c6c318834b1526))))) (q (q (q (q (w 0xd2e2ea83990146 0x16e62b388b30e39 0xd14411c47d0385 0x175438d834b007a) (w 0x12a421c3990146 0x1f0431789a916f6 0x31442d86c50922 0x6bc4b985b9071e)) (q (w 0xf409f88430c72 0xbfc38d834b0286 0x18c42ea83990146 0x53c42b42ff8a32) (w 0x25cc089810d1492 0x22ea1a5c84b10a2 0x3064175839988ba 0x1f24086898f0e9a))) (q (q (w 0xd143188ab10f3e 0x175617f80cd0696 0x400180670731 0x6b460c80e88733) (w 0x1b1612d814f0462 0x18a41a585d50732 0xd2e17f80cd068a 0xade2bc8455056d)) (q (w 0x19c02c874d1176 0x18a436280010006 0xbfc066804d068a 0x18ba1ccc34b0c66) (w 0x334118836b86d6 0x79a2eac00105fe 0x33400e85d5044e 0xdac11645d585fe)))) (q (q (q (w 0xbfc06680010baa 0x175660c871a86d7 0x1ca4421c20b03c5 0x17540d68a490f92) (w 0x14641cc836b04b6 0xd2c17f80cd068a 0x21440b8836c86d7 0xd2c1b581af1096)) (q (w 0x1d6a1a5c2ff019a 0xbfc066834b0fe6 0xdb6230888086d7 0x18438a836b00fe) (w 0xd2c3ad873b019a 0x43415342ff85fe 0x273407a811c8697 0x1efc2ce411d9396))) (q (q (w 0x18cc04a85990c76 0x1d6c22d863708ca 0xbfc31680a70c5e 0xe661db854086d7) (w 0xbfc316834f0719 0x16745a389c48b3b 0x47406282471372 0x116c233836b0732)) (q (w 0x286c4a981bb08ca 0x32c05280490c62 0x1d6c31489110286 0x6ee17f862d014e) (w 0x15e41c683930f69 0x1c543ae805d00fe 0x6ec066875b0c5e 0x146450a838e86d7)))))) (q (q (q (q (q (w 0x18a455088190076 0x15e418485cd05d6 0x6ec08c80cd10e6 0xbfc316804901da) (w 0x1d6a08cc62f06d6 0x18b408c82c310ee 0x144c240411985fe 0xa7419741bb8a2a)) (q (w 0x1f2429d8ae285ff 0x1a3c29c862e86d7 0x3f41b54399925e 0x18a2240c0ff01f2) (w 0xdaa2cec6490a76 0x1c5c4f4850b0492 0x21c40a78ace8bab 0x175238ac4e10382))) (q (q (w 0x14ec31947298816 0x14ec31a475d8d16 0x11641cc47b58d1a 0x1a4429d863890fb) (w 0x6ee1e281ba91bf 0x21f4315853b0cc9 0x23de12781488a77 0x24be24e850112a1)) (q (w 0x141c117824f105d 0xe6422a892f12a2 0x93e38b887d0ee2 0x24bc127872b091d) (w 0xd7c43e87170a2a 0xa5c17c84550ee2 0xe6422b875d16fe 0x1b9c2ea424f8a76)))) (q (q (q (w 0x23dc11745d58ee2 0xe6422d845501ea 0x1b9c3dc836a8dcf 0x175424e89510a0a) (w 0x1dc443e871713d2 0x11ec127839908aa 0xa1c15f8377049e 0x93e1cc8771050a)) (q (w 0x167424087331089 0x1c5c1cc845b08aa 0xa4446f83c50f36 0x144c24b84a5093a) (w 0x12043b887170a2a 0x1ed422b875d0b3a 0x1b9e127839908aa 0xe6423a84710ba9))) (q (q (w 0x1dc4394847a8bab 0x26ac14847298732 0x1b9c2ea8729088e 0x16742408717049e) (w 0x24a4189424f8732 0x167412786cd0732 0x125c48b45d58902 0xe2c28487b50632)) (q (w 0xb6c28a851308aa 0x9f446f831705c6 0x1c5c1cc887d13be 0x115c3ae827d8ee2) (w 0x167436683990baa 0x93e12782bb0902 0xb6e2cc808b0c19 0x1d3a171c9490f7d))))) (q (q (q (q (w 0x282c26e438b88c2 0x155c27345d5918a 0x155e127871715ee 0x8bc01e81411101) (w 0x1b1a373c3910492 0x2202363c009007a 0xdac48c86c708aa 0x21f42ab83910dce)) (q (w 0xe3439984090ed6 0x1dc4127859d0902 0x2c7438b83990632 0x16741c687330812) (w 0x1c5c18c87710902 0xe62394c399049e 0x24641b547b988aa 0x1dac43e86e70d8e))) (q (q (w 0x167424087330812 0x1dc41c68717049e 0x120439984090aae 0xe843dc82d70b3a) (w 0x1c5c1cc8771071a 0x102458e839110fa 0x93c38b838d0e66 0x167424087710732)) (q (w 0x1d7424b81ba8dcf 0x237c3da845709ba 0x10f43b8824f0ed6 0xf8c5bf41bb8e2e) (w 0x1d7418f88df078a 0x1024200829106c2 0x10f43da81bb07f6 0x1ca41cc8515088e)))) (q (q (q (w 0x1c5c2ce84810ee2 0x245c3da41bb8dce 0x260c22a88df092e 0x220c39983610eba) (w 0x145428984090802 0x1c5c2ce84810ee2 0x1d7413e847a87c7 0x112c287845702aa)) (q (w 0x9f638b82850742 0x139405780a70435 0x1154159895106b6 0x21f4287815508f6) (w 0x3d42ab824f0ed6 0x1c5c13e8883050e 0x9f6240859d0ee2 0x116c1648999100d))) (q (q (w 0xdac48c86c708aa 0x1dac284827d071e 0x1b9c1f18557049e 0x1c5c0dd83990e52) (w 0xa7c074427d8ee2 0xe7c11689190f82 0x1394164855d0a0a 0x1dac22a845b09ba)) (q (w 0x9f4399839d0567 0x1c5c37381bb07c6 0x1dc43948399049e 0x11ea0ddc59d0902) (w 0x6ec29d424f963a 0x1a44276868c8377 0xdae0dd83bc84fb 0x11a1ccc75b0e9d)))))))) (q (q (q (q (q (q (q (w 0x2f2c56980478492 0x1b442be43e39232 0x68c26b88bc8803 0x64c1898483049e) (w 0x19b41e286d10afa 0x1124287866908aa 0x19c4124845b0bee 0x125c252849d17f6)) (q (w 0x2f2c569866b07c6 0x2daa0c9c6411232 0x12740c9824f88aa 0x153c4f6419387c6) (w 0x18fc28783930cca 0x175c0fb853d0892 0x2b4c0a5866703ea 0xa4416c89191796))) (q (q (w 0x102433484a50c82 0xf8c0c981e909ca 0x11640dd84570c56 0x24645e58ad30492) (w 0x1e6c45e414b88b2 0x115433683c508b6 0x52c2cf820d049e 0x2fec24b89190cd6)) (q (w 0x115c1f1849d0ce2 0x11c581414b88b2 0x52c2a0849d1072 0x954293404788b2) (w 0x52c309891f0c56 0x52e0dd845708b2 0x11542b3804716d5 0x11e22b84590296)))) (q (q (q (w 0x10ea0a5c2570a4d 0x1bdc29341938492 0x7de1c989ec83eb 0xeea127c3930775) (w 0x130c30f43c58376 0x7340b043e38cfa 0x736291851504c6 0x10dc3428249112d)) (q (w 0x3ec0cf443b886a 0x118c331419f81ee 0x5244818884887b 0x8bc09c81cc8897) (w 0x14543fb41cd8c2a 0xef20e6c1cd0a46 0x27a42ed4481861e 0x10d421b843b0d0a))) (q (q (w 0x148c0e68a86886b 0x83c5a441cd972e 0x19dc1cd83c0886f 0x2bd445a835f0e62) (w 0x16fc22b867f042a 0x1bdc231866301a6 0x185457d81cd0c5a 0x4e411743c1972e)) (q (w 0x129602881630877 0x176c11e80d90afe 0x1d3c23186630782 0x2e5c291843708ca) (w 0x18b430a8afb0dee 0x148c25243c1839a 0x8ec11e85da894b 0x364252857e8a77))))) (q (q (q (q (w 0x14ec23285230e9e 0x2e5c1e08405087a 0x7360e6862d0dee 0x5f40bf8b250c59) (w 0x148c3a784570cfe 0x2e5c2328b97039a 0x13740e284e4839b 0xf0619680e6838b)) (q (w 0x107a21ec20f04d9 0x264c09c868509d6 0x128407d846b0456 0x19f421a83c30356) (w 0x8ae07b89b10796 0x1a1420fc4eb0a4d 0x8ec12281bb143e 0x26c41e5867d0456))) (q (q (w 0x14ac293422b839a 0x9044758684886b 0x6ec4a5862c8943 0x17e422e867d0942) (w 0x73411984650fca 0x1a1424e89928943 0x594252c67d09d6 0x14ee07a846b08ba)) (q (w 0x1d3c23084a50a4d 0x18b407a846b0a76 0x12840e681bb143e 0x1a14475867c894b) (w 0x119445a87e508ba 0x73420284a5042a 0x1f940e688ea894b 0x2c6c1c9888e8a77)))) (q (q (q (w 0x128433e853b0d0a 0xdf45ae453b88ba 0x127433c86450a82 0x24d41be821a8a7b) (w 0x2c6c44b82e50a7a 0x19f44758685093a 0x6ec316817d08ba 0x19143f285f90a76)) (q (w 0x129425081cd0cf2 0x149a115c4650456 0x8ac3418531039a 0x15fa172c67d09d6) (w 0x36433b85a112e2 0x1a141728a1f01ae 0x1f92172c22b0d06 0x125c26844a188ca))) (q (q (w 0x1e9c33b8a0313d6 0x1a0c0e6861501ae 0xb9623582e50456 0x2a1a252cba3045d) (w 0x1cbc31684a11462 0x8ae22e822b05ca 0x1b52172c2990b41 0x3340488711142a)) (q (w 0x15fc18780510cc6 0x185417289a701aa 0xb9629b804d0bf2 0x3642bf817f0f39) (w 0xb9431680cd0112 0x185408287e5039a 0x1502172c04d0bf2 0xb9433b44a186fa)))))) (q (q (q (q (q (w 0x18b40be87d885cb 0xb9406c85f90c2a 0x185408282e5109e 0x1a0a172c5f90fca) (w 0xad41c0453b92e2 0x2bd426f8b270676 0x2e8c091812f0a76 0x15fc2d08a6b045e)) (q (w 0x36406b89e30482 0x19ec115846b0cf2 0x59215ac67705ca 0x18b42fc845d1756) (w 0x19ec11581cd056a 0xf4c29342b585ca 0x19dc29b82b507a7 0x19ec3f281cd0456))) (q (q (w 0x12842d042b585ca 0x1854322872f03da 0x19da172c62d0cf2 0x6d21d7c393075e) (w 0x28c42fc44a180fe 0x18b229ec2b503d2 0x2c922a7c53d01ae 0x14ec33b417f82fe)) (q (w 0x153c2d080d90afe 0x243229dc53d0c5a 0x14dc18787ff142a 0x176c06c857f0cee) (w 0x90429d8215041e 0x14ee15a853d0c5a 0x17e43f2817f02c1 0x19ec11583d282ff)))) (q (q (q (w 0x1a1429587e5039a 0x17e430a81050a76 0x18520bfc17f07a7 0x7a43f281cd15de) (w 0x5fc09c83d3056a 0x18b20bfc2b504ce 0xad40f4817f1462 0x2eac293417f8bf2)) (q (w 0xf4e24b895c856b 0x14ae1208b0f0d09 0x2e8a29dc46102fd 0x264c1028781094e) (w 0xee41df86851406 0x4ec29d846b0cf2 0x34c2df80d7045e 0x14dc06c857f061e))) (q (q (w 0x2b3a1dcc17f0cee 0x264c0df892b0f02 0x14ac33b453d8276 0xee61dc853b0cfa) (w 0x204a295c0fb1659 0x8cc2338663075e 0x13ac342862d04be 0x8ac33d83fd0a4e)) (q (w 0x6ec50f8419056a 0x8ae0bf81cd0772 0x127442a891511fd 0x119c33183af07fb) (w 0x1a14235822b0d06 0x287c15a852709d6 0x5fc0e683b90376 0xe841fe422b8832))))) (q (q (q (q (w 0x8ac0f4872f05ca 0x149c15a84eb0d0a 0x6ec23581cd0832 0x5fc58f83b9143e) (w 0x8ae299867682ff 0x2e0a172c17f162d 0x21ea1d7cb1308f2 0x115415a43b983de)) (q (w 0x1f940e6817f0cfe 0x14b433b42b585ca 0x250c115868287fb 0x5fc33f83fd0d0a) (w 0x112a115c2b50376 0x90413684550426 0x258c0bf867f032e 0x5fc33f85db08b6))) (q (q (w 0x11643f086628427 0xe4c2bf86770a66 0x2f0c111890d01be 0x19fc4a186830892) (w 0x6ac56040df82fe 0x37e11580df0426 0x19fc0f48ba10e5d 0x84e06f822b02fe)) (q (w 0x1854111c7f50459 0x84c3dd8a1f039a 0x19ec42481050bb6 0xb942fc845705f2) (w 0x8ac0bf867f0c2a 0x37c3168a1f0376 0x19ec08282228427 0x225c2fc872f08ae)))) (q (q (q (w 0x84c124844908b6 0x5fc33f81cd0c2a 0x37e06f8a1f0456 0x116c33e87e5083d) (w 0x1a141fe81cd08aa 0x37e0bf867f01be 0x8b2039c8dd00e5 0x5fe0d582f9176a)) (q (w 0x73619483270369 0x189c109c52d1141 0x8ae2b6838c8447 0x29ac13642b58926) (w 0xce232803285cb 0xd0e08886570685 0xd0c1228249173d 0x70439e43fd820e))) (q (q (w 0x11e60888107173e 0x2fe435b83410d75 0x173436280cc8683 0x53c31b88510682) (w 0x44432b8479047a 0xd061a183fd0226 0x1d5c0d6878f0a99 0x24aa1a0c34103ce)) (q (w 0x1bd42a643438e0e 0x7641a0809d0146 0x90429443fd8682 0xcc34740c18182) (w 0x119406081bb0146 0x2872060c22f0682 0xd0432b84798286 0x2a42a640c18182))))))) (q (q (q (q (w 0x195c57c45298142 0x292a29dc3fd0682 0x8a43e088cf0392 0xd0434d81dd020e) (w 0x119442880c107fa 0x137a2a7c53b0286 0x5545cf812f0f16 0x7840bb81a5045e)) (q (w 0x29c03088510a9e 0x2406083fd0682 0x1af2060c53b0286 0xd0631186390dda) (w 0x25b21fec32715bd 0x2cfa29dc985028e 0x290a2a7c2470492 0x1fec086800b0476))) (q (q (w 0xda451b45578d12 0x15fe25c80188afb 0x22022cec3650775 0x1e322dfc0090592) (w 0x1e405e45d786ca 0x864386832f00fa 0xa1c142802b06fa 0x10544cc4079881e)) (q (w 0x92c11640bd95ba 0xa1c15f8b928c2b 0x6940d78abb0826 0x199e55c8bec8827) (w 0x2d72362c77b0d15 0xccc27046e796aa 0x15ba383ca81065e 0x2abc1a4471786ce)))) (q (q (q (w 0x13a42d647298776 0x2acc0bb472f8b62 0x5440a4473d8f4a 0x28c096475d80e2) (w 0x2d5402a8aa6825b 0x6b438389bc80ab 0x6bc0ec81a5014e 0x1dee12b81188ee3)) (q (w 0x102404987710701 0x7640d28abb014e 0x24c0704771835e 0x6941d7845b0cce) (w 0x1521d7c1d9035e 0x1c2021c2470086 0x2d8c029804108e6 0x17840008093026a))) (w 0x138402183af034a 0x2aec20585e10ee2 0x7643c181a5035e 0x41825a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1026919682631073927),(5,1026919682631073931),(7,1026919682631073939),(9,44131105699797614385815567),(11,126455515504777),(12,16241320050),(18,109413756493959),(19,9187577560622870315190),(20,75263602025642968384438417),(23,4706014259679983407852216439144582),(25,74962256077517337486426209),(32,9298280541960262803607),(35,9335174030109896605774),(36,14429921343),(37,111059265134680),(39,9335147001364501561538),(45,75264487744112170787610774),(54,1089941486756053054),(55,136352395354240),(57,477898054283324738142835458086),(58,148112384208340102012529485600803426861523084094229770030329487432),(60,616567287988871729611703394457),(66,38219645824560841782241852097319927830),(71,36574396877392164984201263),(75,100616656593031),(76,8966153548904489402536),(87,8412683683694915371161),(92,74961887142613322904313953),(94,5132048864036631348011885184950319),(95,8596646656944328073263),(96,131953677688944),(99,121508719665298),(111,14362787926),(113,1135039060446134318),(114,7158165463547801419914),(115,873792345753075846),(116,873796743799586950),(117,124804368777350),(118,118209849516179),(119,873791246241448070),(120,873793445264703622),(121,510089329938044392780948045871),(128,1121502422772408497),(139,1035927976296177703),(140,12885426239),(141,1035923583082487942),(142,41874576557865098696580131602163679366),(143,1035927981531652230),(144,616564265785070719723181252782),(147,116010826260627),(149,76473745663680668939722921),(150,100617327665290),(153,131957033476281),(154,128103306305670),(158,1044953873759264896),(164,1053937981860438154),(165,576527830432096303),(171,8855504605810728960144),(172,133056678477936),(175,8486331036855090684078),(178,549504033309073455),(180,869295345544585383),(181,9150548929847785488473),(191,16309428405),(192,508960090113040449),(194,69521167655635012883234963),(197,4722929494949835956253),(201,139102986543277),(205,16376553667),(206,5132048863433570611468493053354119),(207,1080969475833340078),(216,132504036917312),(218,1089971177462849682),(219,1094493471136932041),(221,1572993),(222,136354877939814),(225,133055269912715),(226,75264192533143952200892568),(230,968389930576674995),(237,1089977221353717857),(239,101167352111251),(245,873781350636798086),(248,15369437304),(250,9150548930944343949374),(251,121502545150017),(253,9298023790046486437952),(254,1117024663345430617),(255,12416393279),(258,1139547607875846319),(264,1121529912375025817),(265,68725987016733),(270,1139544862318100657),(271,1116998273120780440),(272,9150454357005060964520),(273,9297978721614015414301),(277,136355885236413),(283,869295894897729693),(284,1135039055748030576),(295,121504625598552),(301,1089988770185797766),(309,118761685704851),(315,14497276099),(318,133056611442784),(319,14794739153262386675778),(329,932350686452187286),(330,1139547609419415733),(332,508942495712141337),(333,1089970077414260850),(334,14161174670),(335,972895730502393991),(336,873798944769122367),(337,16980287676),(339,5050891987919620723782104919621766),(340,78620383592518),(341,1035947225669755014),(342,1035945575865442438),(343,15772123275),(345,344407132433993718106686374143065895542978),(346,1117026312345067698),(347,581889852216596443227002241038),(352,1117012018358452376),(353,118209782366271),(356,128657021845651),(357,16980238541),(363,1053955576194228362),(365,7084369463005371957271),(369,1116998272919207993),(370,72542670466868099532832912),(374,139103993299117),(375,43985767317574),(376,43985767317518),(377,43985767284750),(378,43435675926542),(379,42041582025018313941535885780818411656),(380,1974499),(382,4464503913093844484121),(383,1089988771796639886),(390,16309108883),(392,132504104665261),(393,8892357580805304238225),(397,118761685434439),(398,130305953980587),(407,1089988771796639890),(410,69521389057112788866498754),(412,8855473083357954695207),(416,74962329905029875919364143),(417,626472622208523650349258973356),(419,531473140380483654),(420,531473140380483606),(421,616563963369094326633557729414),(422,531472590289027094),(424,119310837670039),(425,16980197533),(430,1040449725516800150),(432,76473745663681218561597640),(433,9335151511563211866289),(437,105559626580048),(438,115462546776202),(440,2434136767347830231678982132613144),(442,8412692696941886718105),(446,9187505488733100589209),(449,136354006220952),(450,819754099772031030),(453,15771090990),(459,122408351372412926619615298),(460,105565331505198),(463,1089974476333301906),(467,626470506071704371203474423965),(470,623996740801408964641623384151),(472,463918595744325646),(473,4722659250934311673873),(474,76473745663680668939780273),(475,76473745663674070997852354),(476,544971293200973879),(477,70375254491224),(478,70375254491216),(479,70375254458448),(480,8966067986008321900678),(482,105559626580056),(483,544999333096251417),(484,16308846739),(486,16980533461),(487,16242229475),(488,16242262243),(489,9039449585003134386201),(490,1654877),(496,4464643538427194843158),(497,1053959972763656298),(498,1116998823144915064),(499,128107534688406),(501,76171514204247570341306537),(502,75264635376620353927921863),(503,73148646126795143377215626),(507,1080990368030638219),(510,1035946125956661367),(511,42041886280970014250817021570335572137),(512,62264992948950268467675183),(515,8486470663288824971407),(520,1117024664621465800),(521,623997044287575753677516202152),(522,869295341987176495),(523,1121502422369697965),(526,139104932823221),(527,576529479699882046),(528,1053939631262097546),(529,1139547611231772898),(530,544997681681260569),(534,8486470648443270488198),(536,129207851638962),(538,563017031550378046),(539,1121529913448865973),(540,1040456872678277270),(541,1540139),(542,1121502422705283248),(546,1090000316198895789),(549,70730056473670155645575320),(550,1135043453794582643),(551,1080994218401956012),(552,1135037413930401964),(553,1135039063399170237),(572,873798944769269911),(576,576522881220706321),(580,623994626214584615929455706284),(589,139102986346675),(592,1089987120515678387),(594,1026924081214529704),(596,118209782268051),(597,1117027414004367540),(598,1135041812513849524),(599,1135043461982617780),(610,614087779804550414239657631808),(612,16980263069),(614,1135035758622498832),(615,4928942482911772913744474685235238),(616,4464643554371925901368),(617,1117019163707392119),(621,16913465473),(635,616566985757439349450776002744),(636,76473487377709849090875538),(637,133055269429387),(638,76473192040645786390839430),(639,1040450275608486035),(641,1121529364297031849),(651,1139547611231699127),(654,8412584591307564245127),(656,100615448510550),(658,508960090381344785),(659,70376932425790),(660,8855405529915917942896),(661,9335174029561348718773),(663,4612235521359776063548),(669,1090000314654933131),(670,42041744304103997614840076980222025899),(671,623997044361407791257462661287),(672,1139547611231617208),(673,9187564044322335940742),(674,869298643609649198),(675,101712409403439),(676,1035908187906162790),(677,1089951383434608754),(678,1080944184179867760),(679,864795044385013933),(680,100614844530774),(681,1053954476615262358),(683,4685714516497856329410215177617471),(684,702641815480746012),(685,1116972981198831736),(686,8929278091650200658094),(687,1121528812863496361),(689,1053922586415644778),(690,16309362903),(691,15705358563),(692,1859759),(693,136355885244595),(694,136355885326525),(697,544971292731129894),(701,508960089509019662),(702,4464643538427195088921),(703,16241320039),(712,7895909108658951888924),(713,1089999765570019392),(718,576527279267217495),(729,436896997308817433),(732,601709589739554376004215865483),(733,463919145969926223),(735,128656686301331),(736,801676471021461518),(737,7416487435122425118868),(739,8486466157489234174016),(741,118209782341771),(742,118209782341695),(743,824256049930616982),(744,819735405792378934),(745,8670938104024980971584),(746,616567892931419408538531381442),(747,544997683829071951),(748,927821796849270862),(749,963869287847886934),(750,134706416558269),(751,80273610948704),(752,1026919683100868776),(753,626472924513747514806054297794),(754,1035943925054292115),(755,873799495061913738),(756,3800421136337515962385),(757,14765629579),(758,1135006073687965820),(766,133056679297163),(778,16980000925),(807,129207784546474),(812,9298068845840144171180),(835,1139539360531988618),(846,8929278091647717097610),(858,8633945489401927565418),(865,133605160050886),(866,1053968764360220768),(867,1089982722469167243),(868,1080969473349263407),(869,508960089509019718),(870,1026942225639678146),(871,1094473127419191359),(872,576496490189807633),(873,4353895526037841174575),(874,14765645963),(875,1117019161626460249),(876,74962256181087484129321052),(877,1117012018828288152),(878,14430036103),(879,657604169670852686),(880,8486326528305781694598),(881,833262149740863630),(882,576527830633734206),(883,623997043586527421282515312792),(884,1089974476198731910),(885,3800308532600855978026),(886,544997681681326127),(887,8966153548354129412230),(888,12282314899),(889,136354878636151),(890,11946811531),(891,136353804632183),(892,136354878374007),(893,13087727702),(894,1094481374092542086),(895,14429905038),(896,1094500068206502035),(897,109962371203209),(898,118211527385238),(899,623997044361290687221790572690),(900,133055269912722),(901,139104596893867),(902,1121523864993988761),(903,103914385932352),(904,963850593868234838),(905,1080977169931051089),(906,9187577552375257735339),(907,5608458770086332391440),(908,1134987379708313724),(909,864771402066083904),(910,601708379780672052303028912267),(911,1139516270250754192),(912,579420623554710678226469240974),(913,963870386017198219),(914,1139516269042778251),(915,139104664240317),(916,4722897960957895172118),(917,950324398467506246),(918,963875885588340800),(919,1135040157205880856),(920,1135024766056366199),(921,1139536064882999490),(922,1117010367546597430),(923,9187573042176412975271),(924,1116998272918749241),(925,13892968598),(926,37886933145233683195313913124984340622),(927,563016481593065532),(928,16980418748),(929,13892763783),(930,133606032556210),(931,16309330098),(932,16980123826),(933,9335106444226829901962),(934,864771402401169472),(935,11677450286),(936,78624410157102),(937,8486493184035741163654),(938,1089999762885664792),(939,11745280139),(940,1026919682631073959),(941,105565331505215),(942,4746598883509989897574609851596936),(943,105565330866239),(944,74960485185556822413017150),(945,136351656632416),(946,1089988770453708864),(947,1139547611231699122),(948,12953518253),(949,1139547611231748312),(950,1121502422369714342),(951,16644964481),(953,136351656714294),(954,1080969475363045439),(955,9298212941231439749181),(956,783706608773414958),(957,12885418031),(958,16309215382),(959,133056343752823),(960,1121502422705234089),(961,16711983288),(962,101167351931027),(963,9150548926544216793134),(964,113812071145615),(966,62128917250127),(968,12617965715),(969,111058258501711),(970,62128917250065),(971,873798945037435014),(972,1089999768120156262),(975,1515701),(976,14765711507),(977,134156727894231),(978,564559297937638673671957897362),(980,9150639008432972570679),(981,106115221528747),(982,436896998114123801),(983,4612194984015663169596),(984,38690238463192243689455676),(985,72544035606954758604668942),(987,12953460906),(989,851250702679785528),(990,138552156962972),(992,1139536062332600459),(993,1139516820946346134),(994,9335169527061367193780),(995,5132048865247069985325532231336082),(996,864790096045736000),(997,599233708775206595606084329560),(998,13624557707),(999,11745304711),(1000,3800308532600788828174),(1001,864787345521631296),(1002,133605831139506),(1003,13557530771),(1004,463901001410535438),(1005,66524816007216),(1006,35667111987164711735410735),(1007,1080963977804906559),(1008,576514084792033297),(1009,14430060691),(1010,963870387493060671),(1011,1117027414004408500),(1012,508960090112909329),(1013,8486466149785069477952),(1014,376370346302662927150102134806),(1015,1103514963975757970),(1016,1085473625686335657),(1017,11946811535),(1020,508960090045931545),(1021,100067235856447),(1022,195),(1024,684599925757370391),(1025,113809252540462),(1026,15772303567),(1027,128654807253130),(1028,139104597278913),(1029,1080959577744744497),(1030,873801694084939910),(1031,4464630041924447559750),(1032,133605831139509),(1034,1099011912761753775),(1035,864786796167815192),(1036,62266837853094002279137414),(1037,16309215434),(1038,436897547668676625),(1039,16979959978),(1040,8412710711340798935190),(1041,117661301301363),(1042,16309256407),(1043,1053957773270892682),(1044,968389382498336903),(1045,133055269953675),(1046,13893197974),(1047,9335151508261589835914),(1048,1116998273120706712),(1049,1720525),(1050,968379483135492160),(1051,8892357570357997478059),(1053,9187577558973267247304),(1054,968389380350853254),(1055,15772303499),(1056,133056612311163),(1057,1121496924475957398),(1059,9298280542513307254996),(1060,139104530219189),(1061,133602945056918),(1062,4169243409676329164814),(1064,16308953258),(1065,12953428138),(1066,1139547611231781084),(1067,7084360467906450227263),(1068,1121530462131003561),(1069,9039899997201130422428),(1070,14161363091),(1071,1053960522049937546),(1072,6604479370572142665775),(1073,133605160050838),(1074,16980467917),(1075,133605831188693),(1076,16309305557),(1077,9187505488733838868674),(1078,67624327675960),(1079,1121530462063894697),(1080,136905573990569),(1081,968374534997680271),(1082,133605831098551),(1083,14429864111),(1084,5132066196407620016681475903127746),(1087,133606435078322),(1088,128656954998922),(1089,76473745632148872733720770),(1090,963870386017124491),(1091,133605831123122),(1092,1053955574516048010),(1093,873796743531151494),(1094,134156727894199),(1096,436892599530430478),(1097,1392701),(1098,133606434857099),(1099,1139547611231781052),(1100,74960116115567355575648304),(1101,873798944500596874),(1102,73450766964290252902662348),(1103,1121522214183026840),(1104,576529478290440221),(1105,4353868498943659786262),(1106,116009685147786),(1107,963881932902563979),(1108,13892763787),(1109,954879131560116373),(1110,14429839531),(1111,14563877006),(1112,118761685926023),(1113,133605830877365),(1114,1139547611231748280),(1115,69521204589670402503540930),(1116,125357883195549),(1117,8929278091649797472394),(1118,8486331036855090659496),(1119,76473708738656327737770163),(1120,14430101639),(1121,1117021362663121002),(1123,121502545150015),(1124,968369587530244159),(1125,76473745663678469782438082),(1126,1080992019110232231),(1127,623997044361407791257462669479),(1128,75264524637600868633862318),(1129,9298276039463033012434),(1130,4464548950739855573017),(1131,544999334170386520),(1132,1040450275608289415),(1133,118761685377159),(1136,616563056268892237742038507655),(1137,1117019165250478158),(1138,12953469085),(1139,968374534997622918),(1140,9335169527061703000269),(1141,563014832191529022),(1142,968374537145409671),(1143,544971293200973849),(1144,1035933479626268736),(1145,9187532497135450030186),(1146,133052651946096),(1147,8929278091647650201771),(1148,576514084523606095),(1149,4538408002222931247184),(1150,576527828351696951),(1151,9335151511563212128460),(1152,1121529913046376658),(1153,1053937981860438159),(1154,810743601982406702),(1155,101167352135827),(1156,133603012305043),(1157,9298280542513911234761),(1158,139104060408001),(1159,133605830877331),(1160,968380584526274698),(1161,76169927342866528914194479),(1162,15906603213),(1164,1121528812863414441),(1165,824254399454986286),(1166,846778446986461247),(1168,15772385487),(1169,1121529913046393045),(1170,1053968768856678506),(1171,1121523315305160857),(1174,1080990366620901488),(1177,1720413),(1180,1067478468093370536),(1181,126456051982432),(1182,770149624362426382),(1183,9335169527061367455956),(1184,118211594018951),(1185,139104932995265),(1186,136353267327054),(1187,968387729405665423),(1189,576522879072960559),(1190,133605092352139),(1191,15772385419),(1192,73148646153821141134328012),(1193,133053122207883),(1194,76171181937668212806090799),(1195,125358352974024),(1196,9150404798711757217846),(1197,8486322008206566809616),(1199,8486321992267675230262),(1200,15772041391),(1201,16980123818),(1202,1135043461982617789),(1203,133603012305062),(1204,8966171568799952748678),(1205,1089975025887764626),(1207,133053122166930),(1208,544997683828563985),(1209,16308994231),(1210,68725986951197),(1211,833236304170303548),(1212,127008090284167),(1214,139104127525034),(1215,576514084456497177),(1216,1121502422705299632),(1217,1139544862318362829),(1218,15772041355),(1219,4722875425365827223569),(1220,138552290582606),(1221,1090000867967975594),(1222,819750799357239312),(1223,100616455241875),(1224,1482922),(1225,9335151511563211866284),(1226,1121523865061089449),(1228,1103514961828012178),(1229,76473561182700541968744619),(1230,16308994195),(1231,1139536064144801986),(1232,62266395009605503776464943),(1233,16979935389),(1234,15772123311),(1235,10268860558),(1237,1777877),(1238,576514084523597841),(1239,133603280724138),(1240,136905506963637),(1241,869298644146520118),(1242,1053955572636999818),(1243,1035933479626129471),(1244,7084369478404239851583),(1245,873794546454118534),(1247,35666890743346460969328665),(1248,864791193677455376),(1249,4353868498392762753046),(1251,14429610126),(1252,1139543762806513837),(1253,9298023808193931870364),(1255,16913399937),(1256,100616723816599),(1257,873796744135131270),(1258,4353949574183386660902),(1259,14429839495),(1260,9187577558973266985127),(1261,8486470663288824971398),(1262,6752301060729515131019),(1264,68727597850686),(1265,139101174431920),(1266,1089977224910946450),(1267,118207634554904),(1268,139104932954293),(1271,436899747228819481),(1272,1139547607875846313),(1274,9297969755651815989363),(1275,1139544862318485692),(1276,136355683942519),(1278,7158165463545855164550),(1279,125906430140503),(1280,76473745663674068514472104),(1281,136353804386393),(1282,7896134288640320413774),(1283,6752183951195412414550),(1284,869298094524981415),(1285,70428415467721786926940354),(1286,1053959970750283865),(1287,1089954680358510679),(1288,1139516820946280621),(1289,97868280291471),(1291,35667112144808293027143702),(1292,35667554911710304667295782),(1293,873801693548175494),(1294,873798944500670602),(1296,8855364996965891448886),(1297,563012083009683516),(1298,576523981403512894),(1299,136355683680375),(1300,66526963761232),(1301,4353895520541424107599),(1302,576523981403381822),(1303,977386684672082064),(1304,62126769504303),(1305,74961001559291693955293276),(1306,1080994218401956011),(1308,9298276039463032750258),(1309,74960522106096258035064984),(1310,563003285641355293),(1311,4353895502396998934550),(1312,76169927396920719559073873),(1314,950324398400258070),(1315,9298194954321929101383),(1316,103916131229846),(1318,133602945056915),(1319,111605799575566),(1320,4353895520541424082966),(1321,644071377401937999),(1322,36573806464478319221088278),(1323,31133418919791602168225814),(1324,1099011915244781735),(1326,927820695659610193),(1327,1116991675178483832),(1328,8522972284932885823548),(1329,100615448510488),(1331,1121528811319910573),(1332,12953510069),(1333,1080963428250927248),(1334,139104395952301),(1335,851250705901035567),(1336,9335169527061702738093),(1337,8966153548904489427118),(1338,8929007820690332065848),(1339,124806650757288),(1340,1026921332368310440),(1341,69520355917831526730317998),(1342,8412526040113757872262),(1343,106115221545133),(1345,8929151952371149840465),(1346,4243233078744013488178),(1348,15705333935),(1349,133605160050823),(1350,563012082338488349),(1351,4612194984015662907421),(1352,4612194984015327404061),(1353,1026921331764297885),(1354,133603280740522),(1356,1089933789570498639),(1357,133603012305031),(1358,8412544060559849742471),(1359,134156727804079),(1360,101167351849095),(1361,136903225057464),(1362,14765121675),(1364,626472622208523650349258932401),(1365,8929151935878408183900),(1366,1040432681274720431),(1368,8523422683936205406358),(1371,16979976365),(1372,9187568552321285021865),(1373,9298280542513306992820),(1374,9298280542513239957673),(1376,16980025522),(1377,133605092581515),(1378,100067236323391),(1380,1099011915446075539),(1381,1053941280395296874),(1383,1026919682631098536),(1385,927840490828922958),(1386,8486430115490425069607),(1387,1089938736970170456),(1388,9335079428127026675880),(1389,8929151952371149299727),(1390,139104597409985),(1393,98967590600800),(1395,1035926881885814886),(1396,133605965357206),(1397,133606300901577),(1398,133605092892873),(1401,299617156619161784526542594073),(1402,1121523315305357481),(1406,16711983320),(1407,138555110088899),(1410,134156727763127),(1411,124806113878154),(1414,1094498966614499475),(1417,1121530463808970936),(1418,1121529912375124149),(1420,436884902144081968),(1421,1139547611231649980),(1424,1139547611231772903),(1427,1089998668676251814),(1429,16443474133),(1431,119304595710031),(1432,121503618965583),(1433,103916131229862),(1434,4722911454162846187575),(1436,1135039063197180016),(1438,8117414164281381068948),(1439,1135012671294685340),(1440,138554707361915),(1441,3800470679781707800623),(1442,9187573052623585460403),(1446,74962255829776474208657425),(1448,128651250065504),(1449,1135007169910759478),(1452,126456051982423),(1453,553978492321456153),(1454,9187577548526832779416),(1455,73148867037286540994011161),(1456,8855364996965891506230),(1457,8892357563211104788625),(1458,76473708765687265444692080),(1459,15369650290),(1460,770194155522875430),(1461,1089999766509543502),(1462,9150404794861318774800),(1463,614073270923579871696358178863),(1465,7600923328665922953231),(1467,105564793995327),(1468,7084333430913241235519),(1472,453131393819343980140637315086),(1473,1121528813870317752),(1474,1094501715393568937),(1475,37783470306985980824371256),(1479,1103507265045233832),(1480,1117025762320244814),(1482,16308994229),(1483,126458199982199),(1485,1121530463137374361),(1486,576496490458251311),(1487,1080962878159519856),(1489,1026919682966642856),(1490,1049464069583937707),(1491,126456051982451),(1493,1089999767046414422),(1494,12617703571),(1497,9335151511563211907253),(1499,3800466176182080118798),(1501,101167352037529),(1504,8855401009271242760281),(1505,1139543209829400749),(1506,1117024661198004336),(1507,9150512885652569923662),(1510,9298275989428407902297),(1511,9298275991627162722397),(1512,9298086840441269624910),(1513,9298122867041077305433),(1515,8486186877131357364311),(1516,6789212565475876470904),(1518,626472924476808980763803721880),(1521,1116971880411979792),(1522,8929151952371149709393),(1524,1117024656970113136),(1528,72544072590572630381633702),(1531,1080990362393010288),(1537,9187564043225643098295),(1538,616568195125877223662843969680),(1539,1035937327380496551),(1540,1080990368768385136),(1541,1080992568866095151),(1542,8523269561548874596490),(1543,4612231017210728382493),(1545,9150512881256066572303),(1546,247723820847513614),(1548,1089988767366897803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe32021c77b0a4d 0x250c11789a310b6 0x154113825a80ab 0x3d420584df0fde) (w 0x1e0c05380410f82 0x40ec81ad035e 0x6ec0214041825a 0x1565e0868e8087)) (q (w 0x7640d287690bc1 0x32c39e8468875f 0x7740ec81a5035a 0xebc1a58041001a) (w 0x6bc1e8812d0002 0x1c7c55d434b814e 0x181a0c4c12f0312 0xebe35b863902ca))) (q (q (w 0x17f40ec87830695 0x4b40d780a71056 0x1c1c373838c8697 0x1e0c1fb82a70f82) (w 0x7740ec81a5035a 0xf4404980410002 0x29c41581c30bfa 0x1782153c12d035e)) (q (w 0xa9c4ee81550312 0x89c60c834b0f06 0x6bc053809304b6 0x40ec81a5035a) (w 0x4bc2094189825a 0x2aec030846502ee 0x7740ec81a5035e 0x10609681430082)))) (q (q (q (w 0x4b635d817d0c79 0xa9e3898a5d0d1d 0xd2e105840b1575 0xd2c0f28ab10a7d) (w 0x6940d785e10416 0x1b14241434b8312 0x25144a1898887ef 0x120e1058b8488e7)) (q (w 0x14fe092879f159d 0xef2333c3ab0719 0x2b4c29586bb97a2 0x1b160c3818304d2) (w 0x1aec12a82050231 0x1c4c06985190d8a 0x95408c866501b2 0x2f1c1df46bb88c2))) (q (q (w 0x36428c87130d76 0x95408c80d70cca 0x241235dc46708b6 0x9a40cb822d0356) (w 0x116407146c58322 0x95408c82590dcf 0x8ba383c2590bee 0x9b414a84e5174a)) (q (w 0xdbc3f286090092 0x16542ff835f06ce 0x1c4e12085fb158a 0x250c38fc7950c09) (w 0x8bc41b8aa88e7b 0x93c24d47718482 0x146439e8771045a 0x17ec06c85750bfe))))) (q (q (q (q (w 0x904024826d0e26 0x93c362871e849f 0x3642ba804904da 0x93e38982410bf6) (w 0x90436283d306c5 0xf4c48e89e287a7 0x17ec562859503e6 0x96412a81190482)) (q (w 0x231c58d43d38396 0x9042fd83d30c12 0x95408c845f0e26 0x1eaa1e9c2590396) (w 0xf4c11788f7123a 0x117c3838241049e 0x96408c86bb0bee 0x332127c1cb04aa))) (q (q (w 0x57c0d681891006 0x90423182071302 0x96a1e9c51900de 0x200c06686ff0146) (w 0x15d62fb822d035a 0x3b4392806701d1 0x232402482c30dfe 0x246c14946bb8232)) (q (w 0xf4c2fa86bb1056 0x210c05c86088527 0x3340338803035a 0xa4c0ff80931562) (w 0x241412585ff0a32 0x17dc2ba82450492 0xf438e42938bf6 0x117c231880707a7)))) (q (q (q (w 0x21440a781af1582 0xa4c2fb89730482 0x15d623e882a8527 0x1aee2f7891b014e) (w 0x53c01e84630b71 0x181c4288973112a 0x16e62f7891b0d76 0x182405c810d131d)) (q (w 0x53c0078b771086 0x20340d68a490462 0x22a406680671006 0x17d42ff85190b72) (w 0x17dc14986e70bde 0x1dea007c24f0bde 0x1b34180429381ae 0x2144155803d0daa))) (q (q (w 0x2b8c0948abb09ca 0x90411e823b0aae 0x81c26381f104d2 0x8b428c806f0c92) (w 0x78406586650bbe 0x28c04e80a70312 0x32e28c806f040e 0x78c55081ad0dbd)) (q (w 0x1bc10380cb019a 0x1dec28c84150a32 0x9b4210822e8197 0x24cc3d786208557) (w 0x26cc12085030c4e 0x6cc03f82ab0466 0x201c30f80090c2e 0x24722abc0090ef6)))))) (q (q (q (q (q (w 0x117c2ab45b984ce 0xaaa2abc77b0b72 0xf2431145f78012 0x189c0a4839b0f62) (w 0x17dc1198241047a 0x242ab862508be 0x16dc30b851f0a32 0x93c30985b901a6)) (q (w 0xf26007877b0196 0x185c0698a8f0b6d 0x155c22c87de8aaf 0x1dec11982410c4e) (w 0x18822abc45f0c3e 0x1b52292c4590a4a 0x14942bb45f78726 0x185c2e885f701b2))) (q (q (w 0x32c30983c90ef6 0xaaa1e4c24f001e 0xf24000845f0aae 0x93c3bd86130b72) (w 0x184a065c00f0196 0x93e065824f08ce 0x32a155c4670195 0x17640d681e71426)) (q (w 0x32c15580cd00ca 0x1d4406643c9849e 0xf26065815d0792 0x8c40c480330cc9) (w 0x17640a1851908b6 0x93c1e480a3013a 0x29e2065c2ab0196 0x7940f18a7f020e)))) (q (q (q (w 0xaae25f8728849f 0xd8a1e4c4bf0ced 0x129c5d94525893a 0x81c5088ad30aaf) (w 0x1db415f88cc8bef 0x69e0d38b15086e 0x163215fc4db00dd 0x17da21bc5810a66)) (q (w 0x199429b806f0f02 0x904060846108ce 0x125c27683f68bef 0xd8c2bf86910346) (w 0x29cc0af868b0d1a 0x2604332846308be 0x9040378415040e 0xfde06585f70e9e))) (q (q (w 0x118c0af81890f85 0x260410386650aff 0x15fc33746bb8482 0x81c4c086bb0a6e) (w 0x9042fb83f70ede 0x29cc1f5841287ef 0xfae103898114f6 0x21d421a834f0791)) (q (w 0x78409488cf027a 0x8f4571834b1086 0x29a4345856707d6 0xafc103878308c6) (w 0x117c34684eb0d1e 0x273c3a784150d2a 0x32c3a784150cca 0x29f209ec3f7139e))))) (q (q (q (q (w 0x784083811102d2 0x4f453f834b02d3 0xfdc15f82070f06 0x93c0c48168827b) (w 0x5a6103878314fe 0x1db4127c18903c9 0x11cc15543c9840e 0x19ac1a786630cca)) (q (w 0x116417c845710ea 0x250c1a581e30112 0xf2439b835f0f06 0xaae103813d14ce) (w 0xaac55c8a6914f9 0x1e0c1e48a67153a 0x11ca155c13d040e 0xaac037813d08b2))) (q (q (w 0x6bc124822c827b 0x11ec18984008557 0x6ec54a81531746 0x19a432080cb0e9e) (w 0x7a4443813d0c56 0xaac51c849109ae 0x3d445e817f05f2 0x116422b845b035e)) (q (w 0x91c5e8852e87d7 0x19d427583eb0466 0x199422a866d0556 0x125c09e84590c56) (w 0xfae0d782f90922 0x198c48c834f1085 0xfde33584bf11c6 0xfdc0dd80cb0a4d)))) (q (q (q (w 0x21d40bf83eb15a6 0x4f40d7845705f2 0x23bc33943f788b2 0xfdc27586750a2e) (w 0x4f4315866d0196 0xbe422a822d0466 0x78a1fbc1af08b2 0xfdc2cf82090126)) (q (w 0x11640bf83eb15a6 0xf402543eb835e 0x1bc40a78bac87ef 0x10d653b87448803) (w 0x6bc428814f0a7e 0x21d2297c1c1024a 0x15fe07380eb04f6 0x1f42008b0710e9))) (q (q (w 0x25ca2fbc0090de2 0x6bc0f181e70a5e 0x153a2fbc5f70a5f 0x153e0d7813d01f6) (w 0x66c40a8a590235 0x190607b81c91666 0x19ca1e9c3d310a1 0x2b4c2cf8483084a)) (q (w 0x118c3a7866f0c56 0x153c09e80cb08ca 0x28c320809307d6 0x15fa1f5c1af0a5e) (w 0x19041f5885107a6 0x17dc0d7813d0146 0xf4e4b9852f0a9e 0x281a1f5c1890e85))))))) (q (q (q (q (q (q (w 0xf9c14f89950f82 0x120e1a2829110d6 0xe841c782df0a1d 0x6b40c4848285bf) (w 0x2d9405c827c8907 0x28d4000846b08ae 0x144c25587c5105e 0xa8c11681a5045e)) (q (w 0x9f64b98b4105be 0x96c00083eb07dd 0xa8c16f827d0906 0x8b45a088410ffa) (w 0x2cac47f427d92e6 0x6d2151cb410596 0xf434382df8936 0xe3c164896f07d7))) (q (q (w 0xb241f543ef871a 0xdf21f5c38d071e 0x21045b580470596 0x25ba023cb411286) (w 0x120e2df82d7007a 0xace204886b0565 0xdbc5f280d50b59 0x1a442898ad7077a)) (q (w 0xe442ae82b30d7a 0xe84399839d0906 0x196c42083ef0726 0x116c22c8b410d62) (w 0x162c0bd8b808567 0x29c37f804d10e6 0x1a421f7c51f0a26 0xfbc45d80010172)))) (q (q (q (w 0x147c3a785130d7a 0x116c22c85bf08ae 0xacc13e82410b26 0x2a843a943ef9682) (w 0x17741c6855d0dfe 0x246410589ab09be 0x92414d83ef0816 0x2d04159827d048a)) (q (w 0xace22c845708b6 0xfbe51a881f089d 0x19445d819d08d1 0x405180cd00ce) (w 0x3ec0da40678006 0xc00086870292 0x674456869c833b 0x2d04143806712de))) (q (q (w 0xc00082b31082 0x1fbc3dd851080cf 0xc28f8513133e 0x1ccc486859303de) (w 0x196c5a0884100ce 0xacc43c83ef0d7a 0x2d0442080670e66 0xe32227c6230cb6)) (q (w 0xc227828b065e 0x2d0442080670e66 0x6744b7444f8cb6 0x126e5a0819d8006) (w 0x113c00188ad12dd 0x245449f444f8936 0x126e32d828b0e66 0x126c10581930535))))) (q (q (q (q (w 0x2a447680e5034a 0x210403387330002 0x22ec227865b1682 0x64e23380030002) (w 0xa441c6831f0f8d 0x19c39980030566 0x64c32d8b411082 0xa945f881e48327)) (q (w 0x2a423488d9022a 0x415983d11176 0x64e0c9844f0006 0x64a165cb410596) (w 0x1ccc16582910546 0x196c4208b4100ce 0x29bc13e40678566 0x64e15986b70a26))) (q (q (w 0xa6c11685dd10b1 0xfbc43589e9036a 0x23dc1f583a10e66 0x196c004896f027e) (w 0xb2441683908537 0x152c34385bf00f6 0x57403388410536 0xd045a081930566)) (q (w 0xacc35b825d0326 0x1f5c41685be8327 0x57432d854b13a6 0x64c31c8241045a) (w 0x1a4214dc0671682 0xe3c4c98501017a 0xa6c004803d027e 0x18e41208963045a)))) (q (q (q (w 0xacc5a085130326 0x1adc1c98a98817b 0x6242b588fe8327 0xe3c01d86e303ca) (w 0x2dac0c9838d0bd6 0x1f04118810708ce 0x21045a089530286 0x147c05e874f0566)) (q (w 0x8c40ba829c8327 0x1fc28f80bd0e9e 0x19c0c9854b071a 0x283c06a858a8537) (w 0x1ac42898ad70902 0x1a441c982b30d6e 0x1d3c42f829b1756 0x64c2a5851f017a))) (q (q (w 0x14f4116406780ce 0x78205ec24112c6 0x243a54193849e 0x17ac43587ee849f) (w 0x177412789fd071a 0x2a7409484e509be 0x21041058193020e 0x13b41248acb0ca6)) (q (w 0xa6e5a0824500ce 0x2e422b8a610d5d 0x8cc28f85130d1a 0x13b4000829b0d66) (w 0x2d04120859300ce 0xace47787548547 0xa8c04b878501dd 0x92456582090ca6)))))) (q (q (q (q (q (w 0x2d04122806709da 0x164c119851f0566 0xa6c3598b410482 0x2d6a04bc06709da) (w 0x2d0412085930466 0x19c27680970c3e 0xb2436384fc8537 0xa8e0ce838d071e)) (q (w 0x8cc28f83b90d65 0x187c5a082410b26 0xace03384ed012e 0x116c35784670f95) (w 0xb2e03384ed0a26 0x25ba1f5c5dd0545 0x1c3417588f70b7e 0x25c329840b008e))) (q (q (w 0x92456582b30432 0x16a41658b41048a 0x11e03384ed0536 0x1d3c023894b0d5d) (w 0x8cc28f85130596 0x13b45a082410b26 0x19c276868d00ce 0xace2898b34808f)) (q (w 0x3344d3809101dd 0x249c1d8879881df 0x2d0412282491596 0x19c276829b0b52) (w 0x2eac5b5804706be 0x2eac18483650d66 0x22042c383290d1a 0x1a402e856316d6)))) (q (q (q (w 0x254c077804d00ca 0x9141248acb0ca6 0xa6c2d480971682 0x3be023806709da) (w 0x25c30f82330565 0x13b412085930a3e 0xa8a159cb4100ce 0x91404b80ef0e66)) (q (w 0x210403384ed0ca6 0xfac27342a39682 0x1acc10c82a3081e 0x3bc04b86530566) (w 0xa6c2d4804706be 0x13b412282491596 0x332023cb4100ce 0x8b204bc0650146))) (q (q (w 0x11c13e40ef808e 0x42c10581928433 0x674456822e84fb 0x2d0410c80471176) (w 0x13e20cec0030002 0x116414dc22d07de 0x11c10c8003033a 0x3320cecb410742)) (q (w 0x20ac2b182a3975a 0x67403384ed008e 0x2084164829a8567 0xa6a165c3a108b2) (w 0x119c1658459175a 0xe8402382190566 0x158a159cb411082 0xacc0ce809f00c6))))) (q (q (q (q (w 0x1aba165c06709da 0x15c22c8587109a 0x414159804d0a3e 0x19c27682190c3e) (w 0x15c4a3856280af 0x147c3a784630f32 0x19c27682b3033a 0x15e15980690596)) (q (w 0x20ac2b180470f11 0x13b40ce82b300ae 0x22242b1405780ce 0x16fc159c953045a) (w 0x11c10c819d00ae 0x1e62165c06709da 0x26644c9845710c2 0x3bc0da80fb1682))) (q (q (w 0x15c159874f0596 0x187c28f8047033a 0xfae03384ed0432 0xfac359886b09ed) (w 0x264c24181c30722 0x6d44cc80fb0372 0xacc165856301de 0x2d041d0819d00ae)) (q (w 0x19c27686531082 0xb7a02bc219008e 0x15c1c6822d00fe 0x15e10c80471682) (w 0x3be11684a10719 0x3bc0cec1bf0459 0x8640238b411012 0x19c27680570c6a)))) (q (q (q (w 0xa6c2388adc8387 0x1e7c0d481bf13c6 0x18d410c8047045a 0x2d040e183a100ae) (w 0x1ca14dc06709da 0x1d3c0a48421020a 0x116423180bd0f32 0x6d400487d705ae)) (q (w 0x146c28f822d0346 0x2d040e183a10c3e 0xa6c4208219045e 0x13b402b8635008e) (w 0x2a6c320404780ce 0x15e023822d0382 0x144c086897712cd 0x53c56582330a3e))) (q (q (w 0x1962033c635008e 0x159c248838f0a0a 0x53c02b804700ce 0x1a3202bc807007a) (w 0x1d3c2898057082a 0x15e02388510a3e 0x15c297847910a1 0x11c4b98653008e)) (q (w 0x1bc4200814880af 0x21d42b380eb0226 0x2b3a033c047114a 0xfd424888b307be) (w 0x25cc0a78967021a 0x105434a4073808e 0x11c4b985130482 0x196205ec51f0e9e)))))))) (q (q (q (q (q (q (q (w 0x159c05e88b3029e 0x19c0a1803d00e6 0x78c54d897312ce 0x1c9c02b84eb008e) (w 0xf403985670922 0x259c0f1806712e6 0x11c42880471536 0x19e428804680af)) (q (w 0x2b3a039c3dd1271 0x12c31740bd886a 0x15fc01e8a0304be 0x144c12080a7013a) (w 0x82c11981e90a3e 0x7040a780bd0412 0x11c03380a312e6 0xf432c40eb80ae))) (q (q (w 0x11c4b9814f143a 0x82c075820315fe 0x25cc0e0814f017a 0x14bc02b804700ce) (w 0xd942684057808e 0x3ae1af834880cf 0x44e2b184eb0e31 0x1d3a0e1c1db0375)) (q (w 0x1274247400f801e 0x80e23981ba83b7 0x252a10cc0030859 0x964375429b8a72) (w 0xb2e40e80ca8567 0x1b8205cc5330171 0x14e40c542df8006 0xfae00489b48317)))) (q (q (q (w 0x22da019c45b0065 0x9dc50543ef84ee 0xfd652b80ca84ef 0xefa200ca550195) (w 0x300c468442d8a6e 0xcd61438334886b 0x2942227c1bb0989 0x3e403c4471897e)) (q (w 0x11ce12b8b6e80f3 0x14ea23cc5331141 0x6ec3b044818012 0x123e29a84ce8907) (w 0x149a12bc2571701 0x1c8411644918a6a 0x9740dd82608937 0xfe41a8899484c3))) (q (q (w 0x434231820b03ca 0x131c05c4351880a 0xfe629886e48173 0xcd2255c2590fa1) (w 0x2bf438a42838506 0x1e61408078866b 0x612140c5b90eb5 0x46424141858142)) (q (w 0x16e04d805a8907 0x187a247c4c1091d 0x2f4c3c644c596a6 0x22b45618806899f) (w 0x4da273c231008e 0xa745678113002a 0x135426c8495019a 0x5d40b681730392))))) (q (q (q (q (w 0x53c3fe88150ad2 0x50c0238747045a 0x53c02b844b0462 0x5ce2738231045a) (w 0x13b60a187cf0225 0xcb42768903115d 0x1ff40b9837d1066 0x1d1c118822d029e)) (q (w 0x216c19a4173808e 0xf41c780cf01ae 0x53c0b984ed100e 0x154a0b9c231045a) (w 0x23418688071066 0x11c0b98009065a 0x11c544849482e7 0x53c02b81730896))) (q (q (w 0xc3611884e7045a 0x285a19acb510d29 0x13b633686a5141a 0x13ac5e98a471145) (w 0x146c19a846709da 0x19406684650112 0xc340a1832d0226 0x139c06f81730896)) (q (w 0x8c4116814f00ae 0xad40234173808e 0x1b0215ac173045a 0x201a186c6b309d6) (w 0xd94118851307ee 0x139c06f8173061a 0x259440a833500ae 0x1ff40b982b50646)))) (q (q (q (w 0x11a0b9c047045a 0xa1420842b5902a 0x119c0b682d7026e 0x2b3c232845b071e) (w 0x50c12483df0a0a 0x2b0402b821f056a 0x5cc11682410462 0x33400a8021000e)) (q (w 0x1c5838766800f 0x5cc1168249008e 0xd1405582310286 0xe32003c0cd00ae) (w 0x1f424980218a0a 0x8b402380cd000e 0xf04440400782e6 0x1c03480650ffa))) (q (q (w 0x1e1188143008e 0x8b411882490895 0xd140b98057000e 0x18bc1b2804a800f) (w 0x2cc2a084730c76 0xf406680d5016a 0x144c3a786871206 0x1c02b80470a3e)) (q (w 0x8b412082490466 0x209a0b6c23102e6 0x1f3c073808d065a 0x1ff4118816d0286) (w 0x159a003c007008e 0x4240bb408d880a 0x91453b410980ca 0x87e286816d8492)))))) (q (q (q (q (q (w 0x124c0b980210459 0x11c00380df064e 0x236c078400780ae 0x59a010c9030072) (w 0x1fc4571405780a2 0x9041558a7082e7 0xaac5348a5e8557 0xad615f82410fe2)) (q (w 0xad41e0c76f00dd 0x9041558172856b 0xf040378533057e 0x2b62037ca69056a) (w 0x6820b9c2410e82 0x64c4f1812302de 0x7820b7c06f040e 0x131c0f88bd90eb2))) (q (q (w 0x5ba155c06f040e 0x81c06c89cf0ed2 0x1442c4416f80de 0x260411d82aa856b) (w 0x278a15fc06f082e 0x258a1e0c06f040e 0x64c0918a691746 0x81c26381f10782)) (q (w 0x10ac1c843c180de 0x177c093890f0ace 0xf0407b810b119e 0x22f2085c06f040e) (w 0x1bc103810b0826 0x5bc1e080e3082a 0x192403782070bce 0xf040b780e3082a)))) (q (q (q (w 0x1bc10385e68217 0x5bc07184150c92 0x6b448343f78782 0x42c1fb81150bbe) (w 0x1bc10380e3082a 0x1ba085c3c102de 0x81c586416f8792 0x2a342ac43c980de)) (q (w 0xf242ef87190a9a 0x4f40d382ab046e 0x41c1e0806f040e 0x11942b3816f0222) (w 0x72450441118216 0x119408888cf13b2 0x81c1e0816f0216 0x42e085846100de))) (q (q (w 0xefc5e989750b21 0x8a413482be8223 0x1d5c0a18041020e 0x1bc10381930782) (w 0x225423440418216 0x27640208c05119e 0x81c09e82eb0326 0x36408583c100de)) (q (w 0x25cc00086e88083 0x5bc08682bf0202 0x106085806f0082 0x115c228815f08f5) (w 0x250c10382851546 0x1ba080c06f0082 0x29c1c0410b82d2 0x2d426f81010676))))) (q (q (q (q (w 0x78c08584350a86 0x299c54e84550696 0x81c26381f10326 0x106020806f1286) (w 0x1be02880d90b1d 0x4061df8a410775 0x149a085c49f07d9 0x6cc24a413d896e)) (q (w 0x48c2e7415f8656 0x21540ad85e08247 0x1ae20b4c7671636 0x5be310863703de) (w 0x69e58d815b10a9 0x11a103ca030691 0x1184023422988aa 0x187404585a6846f))) (q (q (w 0x18aa134ca2b0692 0x1eb2155c637060e 0xec435342bf8632 0xa9c1df43498cde) (w 0xf0654d86ee8697 0x149a1e4c175045d 0x5e43ec43ed808e 0x101614b880e87ef)) (q (w 0x2804208c49d10e1 0x10560c989f88827 0x1a20bc47d1215 0x28020d5c0470356) (w 0x15042088afd0382 0x257c30f41c19636 0x11460a0853e886b 0x8cc22b8a230c6d)))) (q (q (q (w 0x18f41c786e90726 0x18c407a87c10236 0xec31a80a70a5e 0x1bc43e9801d0e36) (w 0x113c31744698dfe 0x1ccc558886f089f 0x17744e581d714f2 0xe3c3748231018a)) (q (w 0x29c29786290c62 0x124e37f803b003a 0x74378871b08d2 0x82407044698dfe) (w 0x18f4387824914f2 0x278431d449f8c62 0x382273c1190416 0xe4c39f863b041a))) (q (q (w 0x236c38d803b071e 0x127c2738a93145e 0x794439822f0466 0x18c4234898f03ce) (w 0x29c29786390dfe 0x236c01d871a88d3 0x2a4c0ad8a2f1316 0x18c453c8141045e)) (q (w 0x18dc4b8862e893f 0x82431d85990362 0x1064297849f0416 0x21cc2bc81e503ce) (w 0x6c637f80a7131e 0x124c157815b1315 0x14bc37f80390076 0x8c220cc1b1014e))))))) (q (q (q (q (q (q (w 0x1c6c07681ad08a2 0x18c40d8801d0832 0xe8c06441b18dfe 0xccc418808311c2) (w 0x250455080bb145e 0x544439871b0042 0x240c0d681a5044e 0x11a401c88ad100e)) (q (w 0x18a431886ff0362 0x12ac20d8b428043 0xdaa041c29705ea 0xe3c22b82ab0726) (w 0x32616382eb0c5e 0x15e43a681bb0fc1 0x2a941c9862f00a6 0xcb440241518012))) (q (q (w 0x171a0d8c62b0e9a 0x15ec17a863708ae 0x1f842bc436b85d6 0x106631783930376) (w 0x2ba220dc6fd10fd 0xb1c1b58451906a 0x14c38d832d0722 0x134318841900b2)) (q (w 0x18c4228436b8c5e 0x11743f582f48833 0xbd616381b1009a 0x16422e82b70c65) (w 0xbd41c8832d0e36 0x40d8862d009a 0xbd64a68418856f 0x6c401d836b071d)))) (q (q (q (w 0x1c6c196841a8363 0xbd431482b70362 0xade19389408363 0x2e520e0c1a70381) (w 0x8ec4d742f58476 0x178409589f086d7 0x28a2095c74906d6 0xd94514441986de)) (q (w 0x114605187428837 0x1a234c4210eb9 0x117c249c047035e 0x12ae603835a893f) (w 0x156a047c08f0295 0x8ba0a5c0a5013e 0xc9c1c687a30ada 0x115c36c876289cf))) (q (q (w 0xe341c980950a2a 0x52c193839105a6 0x1be425b86a115d2 0x130c06f84bd0032) (w 0xc841f7414b8396 0xd52190c28706e6 0x42e43582910216 0x1a4a1aacbd70d15)) (q (w 0xbf630b85a305fa 0x13b602381bb00d9 0x173435483b10d01 0x13b412a862308ca) (w 0x1a402e86711506 0x28740668639009a 0x9544b086f50c46 0x6432d8639075e))))) (q (q (q (q (w 0x1a6118846b0a3e 0x25841cd87af0d61 0x172412c80e30d22 0x1a402088e50c46) (w 0x8b4119846b0d7e 0x41c50e81e680d3 0x95430386230286 0x90456786390ef6)) (q (w 0x8c40a780691582 0x1a632d869f045a 0xebe03280610a95 0x1aa435e84010b59) (w 0x119404480930312 0x6b434083af019a 0x95430386230b9a 0xebe03486390ef6))) (q (q (w 0x1fc4b788ad1175 0x181c23089531102 0xebc020862304b2 0x23d406582eb00d2) (w 0x1dec020862280d3 0x1a6034860704b2 0x2014023406d80da 0x1a440e18526875f)) (q (w 0xef416383d489db 0x162c5f28adb1122 0x70c30382eb01b2 0x117c33843d58d22) (w 0x1a427643d587aa 0xf561ea8019008e 0x29d2276c0690a4d 0x13de1ea863903f2)))) (q (q (q (w 0x1afa27cc1bb00d9 0x125c11984f313ee 0x13e402384d111aa 0x7e41b784f70d6e) (w 0x18e42d680690032 0x127c55544f787aa 0x18e430382990c46 0x16b4023815907aa)) (q (w 0x6ec03480190a4e 0x6ec27644f987aa 0x96a276c01907aa 0x11741768a9d0ea6) (w 0x1a7c11984f50d7e 0x64c24f80470726 0x6ec0f48b9d04b7 0x181c1ea863902fa))) (q (q (w 0xf54518863885db 0x11c0ac82ed0c0e 0x2d7c11484ec82b3 0x13e427681590c46) (w 0x16b430384f70d7a 0x56634883d50c72 0x562114ca4f0721 0x33c2e442ed81aa)) (q (w 0x5641ea8639046a 0xbb41d9858a846b 0x18e40dd860700d2 0x8d611a83b387aa) (w 0x24c24f8adb04ad 0x5ec0ac81bb0682 0x181c1ea86390b16 0x96c25380ee82b3)))))) (q (q (q (q (q (w 0xef41c981590a1a 0xc3c36881e90a4e 0x1a400c84550d6e 0xecc11986910376) (w 0xbb42c582350d7e 0xfb430383d50c72 0x6403483d50376 0x1a60e1806c8033)) (q (w 0x78a036c31d0a1d 0x128440240ef841a 0x1a20acc047093e 0x663488019046e) (w 0x862034c0410041 0x236c503806b09fe 0x206c00c41c3868a 0x96e2118018846b))) (q (q (w 0x16aa176c7d50031 0x14cc29b85af1286 0x1d242b588808683 0x4941e481770286) (w 0x9b44c98173093a 0x116c233824108c2 0x214a092c5691092 0x266a092c1250276)) (q (w 0x60c0b9836b0946 0x904092818d030e 0x9042308992824b 0x9040ce4183831a) (w 0x60e0c381730306 0x8bc0a2845b0685 0x4940c1826d040a 0x332092cab70482)))) (q (q (q (w 0x2eb406c802d05ee 0x3d41cf80030022 0x136426b8741027e 0x9b407d87c5042e) (w 0xcfc2ae8241029a 0x5043858153121a 0xb60928041103e 0x1c2c0a6849d1475)) (q (w 0x1a4a0a9c2410082 0x60e3b7858d169a 0xb406b8153045d 0x109c095402d8482) (w 0x225c4c98b210846 0xb41208741093a 0x10a41c8412b9286 0x2b74020822f0942))) (q (q (w 0x54e4a182411326 0x6e44f180d902ad 0x2b743a4815301ee 0x201440c41539286) (w 0x44004814902af 0x8b44cc84a10006 0x54c253822f01b2 0xb409282410082)) (q (w 0x17a4332412b8256 0xa9c2fd868b0b02 0x61e08b82fc82a7 0x12c16882d30291) (w 0x280c0168241045e 0x4943a781870ede 0x63602080df0256 0x524074807f1009))))) (q (q (q (q (w 0x8bc3fe88a90e86 0x22c3104205845a 0x6341a542178b56 0x37c3a7818701b2) (w 0x4ac3b78a030082 0x1e343ef418d824a 0x1040c680cb0ff6 0x6360958a03024a)) (q (w 0x1fec06c82cb1319 0xefa17ec04105ef 0xd060958a030682 0xd0418482050b3d) (w 0x224092802d0ade 0x184a1a0c0d90482 0x9040168309040a 0x15dc1df81250082))) (q (q (w 0x280c1a0808b0ee6 0x36404480df0256 0x200430b42058082 0x81602080df040a) (w 0x1a4c08b87ed0c2d 0x280c17e874f0dee 0x81409280410256 0x7cc22c86728683)) (q (w 0x1bdc0828a5103a6 0x280c0c682fd0e9e 0x49402080df0256 0x26b43354343840a) (w 0xd0c0de858508b2 0x4ac501818d01b2 0x11642cf43438682 0x169c10286f714a2)))) (q (q (q (w 0x4ac501818d0686 0x184a1a1c04101be 0xd0c30e8a1708b2 0x280c0c682050682) (w 0x10409586f701be 0x8bc22e844a8257 0x10401681250482 0xd22016c0d70256)) (q (w 0x4ae175858900a2 0x816571852d0bd9 0xd060dd8963139d 0x14b435643438272) (w 0x14b42c043498d16 0x8ec102434b8b1e 0xf263ee81bc8767 0x6ec09c896309b5))) (q (q (w 0xfb620380cc87ab 0xfb4052811f005d 0x157c26f83770916 0x8bc10282670816) (w 0x35c4a1804110a6 0x11641b5845701b2 0x57409c802f8376 0x8121b5c3d50686)) (q (w 0x101e0dd899110a6 0x250c09c836b0a06 0xdae0dd834307aa 0xe0414282bb0911) (w 0x102c2af84df0676 0x8bc429840704ce 0xdac15dc1bb1286 0xd0c1ea80d70272))))))))) (q (q (q (q (q (q (q (q (w 0x8f41d9433b8376 0xcec11843438376 0x4e43db433b8272 0x189a19dc33b0376) (w 0x6ec02086170a5a 0x2c4c1a482b306d7 0x136c102820f037e 0x6ec0c8819702f2)) (q (w 0x5e428c81608323 0x6f622b81bc840b 0x250c3b98205020a 0x6ec020833b0322) (w 0x8161ef8b8e8323 0x1082159c191139d 0xd8c11789990012 0x1dbc29281bb0082))) (q (q (w 0x646159819102ba 0x146428a84570791 0x250c0dd80410ee6 0x6ec13681e90346) (w 0x1cc1a042b38322 0x1dbc10a81b9112e 0x13641ac40738376 0x258c0b98bad0e16)) (q (w 0x1cc0da84a1005a 0x104159876f042a 0x6440dd826d0372 0x14422c898880e7) (w 0x6ec06c834b139e 0x14640b3419180e6 0xace22b83488373 0xdac0c881b9020a)))) (q (q (q (w 0x1ce039833b139e 0x6460dd8241139d 0xaea0dcc2410375 0x65c06b8503005e) (w 0x6e426d82270686 0x5740dd80730322 0x262402b834a805f 0xcec28c845901b2)) (q (w 0xacc1b581050376 0x1ce24a801880af 0x10da0c8c4590405 0x14640b3805101b2) (w 0x1dcc08281910676 0x6ec02080571286 0x6ec02b8943037a 0xbc3a481ba80af))) (q (q (w 0x59e2928018805f 0xbe02b802f139d 0xc641e1847f00e5 0x2e7c29b8ae280af) (w 0x6ec0c781950323 0x195c29b8648831f 0x6e61078190832b 0x6e20dec455005d)) (q (w 0x6420dcc1bb042a 0x4be14a84e5025e 0x110c22081b910d6 0x6544e7802f07ba) (w 0x4bc4e74203837a 0x5044b1412f8372 0xbc4e7826d0372 0xffa107c1bb037a))))) (q (q (q (q (w 0x644432878310d6 0x6ec128824d0372 0x11740de8195139e 0x271c07841b9805e) (w 0xe2416a88b100d6 0xddc097814d1316 0x225c2538733031e 0x83c101850b0a1e)) (q (w 0x57422f81b90e82 0xbc0de89cf032a 0x4ae095866e81e3 0x6f44e780f10059) (w 0x11543b740f18376 0x1dba017c02f01e2 0x1464017874f08b6 0x1d3c09d834081e3))) (q (q (w 0x155c0c88519005e 0x1464017874f0f02 0x11840dd80f11286 0x90428c802f0e9e) (w 0x1d3c22d89cf0376 0x7d4017c519005e 0x4be017852681e3 0x53623284d30df1)) (q (w 0x63e3d181cd0455 0x35c2c689870c75 0xbc35c872301aa 0x8bc119885109ce) (w 0x6463ab856908b6 0x46406b84e70e45 0x18943ab819104aa 0xf920c8c56910a2)))) (q (q (q (w 0x426350851d0212 0x149c3e782e310d9 0xbc312863b04aa 0x8cc0c886fd0212) (w 0x21441188991045e 0x25aa084c14d0cbe 0x8bc0018109012e 0xbc0a685268323)) (q (w 0x28ca0a6c109046e 0x90406b8693179e 0x95408c80d9047e 0x6b4312822f029a) (w 0xbc0c884670ab6 0x254c0198692829b 0xbc084814d0322 0x17406640338462))) (q (q (w 0x42642e888080bb 0xc00386fd008d 0x13ec45d414d8012 0x16a427585b08323) (w 0x19d4275866c832b 0x6ee27586a48373 0x6f60dc8297148e 0x2b52009c0130bb1)) (q (w 0x19ba0fac95b00a2 0xbc09e4203856a 0x83e1938018827b 0x12b210ac3cb0031) (w 0x1bf400c423788fa 0x93623e83d0847f 0x98a128c48d0031 0xbc1324263805e)))))) (q (q (q (q (q (w 0x6d623e81b484cb 0xeea14ac02f077d 0x127400c42b3805e 0xaee1918018856b) (w 0x62191c47d065d 0xcac00c4327865a 0xcb624580188657 0x62197c02f0779)) (q (w 0x6cc00c41af835e 0x97e017825e8367 0xf3a19dc47d0ec9 0x11f43f3434188fa) (w 0xd2623e88468687 0x621a5c8750031 0x234c00c436390d2 0xece367801886d7))) (q (q (w 0x23e21ddc8950031 0x215400c43bd805e 0xf0e4258018877f 0x621e4c02f11f9) (w 0x219c00c43cb9212 0xf464918018879f 0x25421eac6c30031 0xedc00c43e588fa)) (q (w 0xd861b08018876f 0x23a204cc0990031 0x6dc00c43ff88fa 0xf361e68018836f) (w 0x62203c8110031 0x9c00c44238a2e 0x109e4d88018804f 0x2792027c04f0031)))) (q (q (q (w 0x11f44a9442988fa 0x112e23e85dc886f 0x6223fc02f1449 0x11f41cf448b933a) (w 0x123651c8018873f 0x6224ac02f1459 0x1e8c00c449d9516 0x129e54d80188947)) (q (w 0x62256c88d0031 0x225c00c44d392ce 0x136657f801889af 0x6226dc47d1579) (w 0x22d400c44df960a 0x13d6561801889db 0x6227bc8cb0031 0x2bb400c44f98aca))) (q (q (w 0x1406564801889ff 0x62286c47d1315 0x150400c450f95d6 0xed61da80188a23) (w 0x1b42289cb210031 0xbc1d64515805e 0x145e01786d8875b 0x2e7228cc47d13f1)) (q (w 0x11f43bf451d805e 0x149e23e8b908a4b 0x2722296ca590031 0x2f7400c453188fa) (w 0x14d63be80188a67 0x12a27dc47d09f5 0x1c0400c404b805e 0x14e623e86e88a6f))))) (q (q (q (q (w 0x289a222c47d0889 0xbc3f0453b88fa 0x150601788988a7b 0x622a1c9730031) (w 0x123c00c454b913a 0x153e5a28018891f 0x17f22a9c9690031 0x11f4281455788fa)) (q (w 0x156623e8b268a07 0x23da2aec8510031 0x11f445d456588fa 0x95e01782568ad3) (w 0x620edc1db0031 0x1dac00c419b8336 0xbfe23e82fe8ad7 0x11ca2b7cb150031))) (q (q (w 0xbc4bf4473805e 0x5fe0bf80188af7 0x107a240c47d0901 0x11f403c441f805e) (w 0x1616017859c80f3 0x622c5c02f0e51 0xbc08843d387a6 0x2f605e80188223)) (q (w 0x622bfc57f0031 0x11f44b7452f8a5e 0x11e23e80468b27 0x4022cec47d0e5d) (w 0x1d1c00c4101805e 0x16be48080188b5b 0x10522dcc47d0e11 0x69c00c441588fa)))) (q (q (q (w 0x104e2098018834f 0x622e4c8250031 0x104400c416982d2 0x57e0af80188823) (w 0x621e0c3c10031 0x6c400c42f585ea 0x42e08580188363 0x62047c02f011d)) (q (w 0x218c00c41c18382 0x128623e84a08b9f 0x26b21d7c47d075d 0xc8400c402f805e) (w 0x139e27380188643 0x622ecca4d0031 0x11f40ac42b7856e 0x177654f801882b3))) (q (q (w 0x6420c7c18f0031 0x84400c419188fa 0x8465b685788033 0x4ba1f8c3f109c9) (w 0x95408c447d8972 0x1a522efc12f04ab 0x22b44b145e7979a 0x122c4dd822e8bef)) (q (w 0x159c0c7848c8bfb 0xbd426c85fd08ca 0x17dc230804113ae 0x1236023812e831f) (w 0x22b421484370211 0x119c26cc4610082 0xb3c333418f831e 0x1ff411a820f01d2))))))) (q (q (q (q (q (q (w 0xc840af89d710ee 0x34c26c84650ace 0x119c0c785f708c2 0x63e25e812e82bf) (w 0x2202167c15f0bbd 0x71c04344d9841e 0x20405b833d0186 0x7b412f408186b2)) (q (w 0x5d442e883c810f 0x122c1958080816f 0x1522040c09f0366 0x130425e808108ca) (w 0x1742061c9d7059e 0x275c05b41c791ce 0x30c0e3809f019a 0x11c26c40b793ae))) (q (q (w 0x2de05b846708c2 0x31408e85050bb9 0x57c4eb820f071a 0x8c42e5843700c2) (w 0x2de05b8143045e 0x18aa061c3290871 0x14ec09742cf8a7a 0xcf61c982b28657)) (q (w 0x15da245c78d0c25 0xacc30b4505805e 0xcf22e5c35f0726 0x1fcc17f433d86be) (w 0x1d6c1c683330942 0x1fa42bb45dd805a 0x1d6c4a180d90c42 0x10742ee8617016e)))) (q (q (q (w 0x185a2eec35f0b96 0x4222fbc35f0426 0x15a419982ff02ea 0x42623084371102) (w 0x16dc2ee85f70c4d 0x32c175810885ff 0xccc56283828667 0x15dc01786168667)) (q (w 0x32c1af875b01b2 0xbfe17f8333016e 0x11a199c62513c2 0x6d4116438390ca) (w 0x2e9a2eec41d0f42 0x6040b2861308c6 0x15620c0c4470c42 0x4ba087c2a5021e))) (q (q (w 0x142426a810f174e 0x177412483850302 0x6d42e887490c1a 0x1d3c1af87a10bd6) (w 0x21ac1c1841d0c2e 0x172c087c61b0c22 0x185c11182ff016e 0x11a0c0c5b706be)) (q (w 0xd7c23c422388ba 0xd0a1c1c6250b6e 0x189c1208809033a 0x11c248419d8706) (w 0x165c212862108aa 0x1894308861b06ea 0x12321a1c60d0a76 0x10b4183861308be))))) (q (q (q (q (w 0xd0c1ff86210707 0x185c0ce83330c4e 0x2dc3a781810a76 0x60617f835f0b96) (w 0xb020cec45516c1 0x115424642c1850a 0x60406f84bb05fe 0xbfc1af83830c42)) (q (w 0x185c0c080df0976 0xbfe4f086248303 0xcce02980590ba1 0x128c15a84570df1) (w 0x72c26180df097a 0x554117434385f2 0x3f407a80fb1746 0x16346098bb68707))) (q (q (w 0x2fc23d43858ce6 0x1aac3398385062a 0x72c06f86930c12 0x112422b845b08b2) (w 0x3ec1108bc2817f 0x11ea110c1cb01ea 0x1441fd8581062a 0x45c3458083091e)) (q (w 0x72c317868d0cca 0x2fc11083990b0a 0x115422c845b08ae 0x11240e580df0706) (w 0x2fe07e87330726 0x128c23d856d0949 0xbe405f850f09fe 0x3f407a80fb0e66)))) (q (q (q (w 0x2fe53687fd0892 0x220c20485e308f5 0x135c1d0819b02aa 0x3f405f81a7056a) (w 0x14c42ef40bf8892 0x11a0aac343017e 0x2fc0aa819b88aa 0x18bc1678578817f)) (q (w 0x8452785b882ab 0x7400d804d0786 0x1d3402c85790616 0x46449e85928043) (w 0x18cc06482f0834f 0xadc31a80df0106 0x1b2402681a70362 0xc2c3e985f108d6))) (q (q (w 0x18343a680590af2 0x54438d40218042 0x13d421040218042 0xb8c4f1822f0f4a) (w 0xdac30b84d103d2 0x21ac31286f90ada 0x101c308835f06ea 0xbb40d984a3092e)) (q (w 0x20cc2b383630c36 0x1c2041c20f071a 0xc24310857716c6 0x185c197861b060e) (w 0xae4309803b006e 0x12741ea81b70ba2 0xa441c984ff0106 0xd8c1c682351066)))))) (q (q (q (q (q (w 0x6cc203820f0c22 0x20fc30d856705da 0x21ac24e854b0ba2 0x6cc10786111066) (w 0x127201bc61b05da 0x139a041c617067a 0xdc04185d109ea 0x17241e782ed0366)) (q (w 0x20e2e585c8806f 0xfcc2b3842b0469 0xde01b808307aa 0x13a423e84630c39) (w 0x115c31040838c4e 0x54622c86208193 0x12ec29d886b01bd 0x69e097861b0c22))) (q (q (w 0x1d6a0d8c45f008d 0x69c0c080d3016e 0x34c084875a836f 0x69c06582eb036e) (w 0x6c40ce41098302 0x185c1af8109008e 0x11c16688b88213 0x42414281810c36)) (q (w 0x12ec149812e833b 0xa2c14280df0702 0x69e08485ef033a 0x42416080db0301) (w 0xea408781a681b7 0x32c08486270302 0x188430b835f0f1a 0x189c145824b074e)))) (q (q (q (w 0x42414286110302 0x36c2bb410f8c36 0x18840878295061e 0xd7c313824b074e) (w 0x185c0c0861b0c22 0x36e084828b050a 0x424160829305fd 0x122a087c0db0bde)) (q (w 0x20e06d84ef0106 0x10d20d3c61706be 0x69c31084550192 0x32403a861c836f) (w 0x6dc08784c70c3e 0x9fc2aa83970ac2 0x69c0a88613060a 0xacc1ca8619052a))) (q (q (w 0x36c30b819d06be 0x1d6307810905b2 0x1d4166843f05d1 0x184c1848577008a) (w 0xc0c0d3862102a2 0xd7c15982950726 0x11608486170302 0x20c02280c9174d)) (q (w 0x1d6a022c61706be 0x1160c0804501a6 0x119c30980d10a09 0x604022861706be) (w 0x1d65028664808b 0x3a041c7170b01 0x1c8a064c3690f1a 0x32a06dc75701ae))))) (q (q (q (q (w 0x128444041098f1a 0x205c0648b76821f 0xd4404986050c12 0x29e4066804108ae) (w 0x16fc11881910b26 0x17fc3a7824d0aca 0x119400782eb0bf2 0x3261b38212801f)) (q (w 0x1692007c45d001d 0xf94150839313de 0x192c147828d0d12 0x17342ed80cb05d6) (w 0xf641ef84ad08c2 0x215c07f80f901fa 0x3fc07c87c91372 0x606097815181fa))) (q (q (w 0x4ba0cec4650d2d 0x22406641a7897e 0xec4082804d03aa 0x186c3a7830715ce) (w 0x19a422e85db0346 0x128c2d684ad08c2 0xf7c1ec89f508be 0x54407e80ff01f2)) (q (w 0x6de34d851b0d12 0x1f243a082331631 0x54407e80ff01f2 0x11843a7817d0d12) (w 0x3f407f80f90f92 0x6de0db869b02a2 0x15ac1df835f03ed 0x3e43e483dd07b6)))) (q (q (q (w 0x3fc023868901fa 0x6dc34c84eb0d46 0x54411983b883ef 0x12b43e486a10c36) (w 0xf7c02380ff03ee 0x3e407e83d9036e 0x1a6427586a30e82 0x2ec2b541b7836e)) (q (w 0x2d6c35081f10b4a 0xf6c256861b0772 0x3e407e81510f92 0xf643a0823301fe) (w 0x66e1ef81b70336 0x17b427584550d31 0x3fc07c81b70336 0x7a44ff419b81fa))) (q (q (w 0x19a40828a2b039e 0x115c22c874f15ce 0x186c2ed84c308b6 0x12b425181a30632) (w 0xf6407f85ad16ce 0x54407e83df01f2 0x54423f8698836f 0x6dc22a845715ce)) (q (w 0x6de07f80fd01f2 0x227a0c0c19b0301 0x6720cdcafd06f6 0x128c33c419d8972) (w 0xf7c2a384e2839f 0x3fc07c87c907b6 0x2cbc0db869b01fa 0x1a8434b84630cd2)))))))) (q (q (q (q (q (q (w 0xf6425684b10972 0x6dc34d868907be 0x19e40cd86a0836f 0x66e30d84c3096e) (w 0x5460a8874f036e 0x5440ce84ad0335 0x5460c083df07b2 0x3f407c80ff02e5)) (q (w 0x13c447d417382a2 0x19a4573830711ae 0x117c350816b08ba 0x2d9c34c854f039a) (w 0x1044fa84eb0b5a 0x3e40b985ed02a2 0x1a6c09780ff01fa 0x36c16b87bc82d7))) (q (q (w 0x17fc0698461016e 0xa34065825905d6 0x5cc0a880410c36 0x12f426181ce82e7) (w 0x10430d83df07b2 0x5cc0b5418182a2 0xfdc23d416b8302 0xa242c1831700a2)) (q (w 0x186c1ee83db051a 0x115c57381510082 0x17fc07f80fd01f2 0x3640b582eb08b6) (w 0x11640b540f982a2 0x3e634480f90cd2 0x9ec00d806303d5 0x15d41e9401b80fa)))) (q (q (q (w 0x202c130406385d6 0x52407d81b481fb 0x148207fc593100e 0x18a0a8c0a700c6) (w 0xcdc41d4063814e 0x69c2a4416b850e 0x127c17580cb08c6 0x544051807d00c6)) (q (w 0x174414c874e80c7 0x153441a89e708ce 0x18c03e82eb0196 0x54622c82d3014a) (w 0x5ce0318463172d 0x13ac0ca82990c69 0x4bc4aa8b39098a 0x3ac0b583230382))) (q (q (w 0x1d3c10380df0632 0x22417580cb08ce 0x5cc1c480df0632 0x54422c846300fa) (w 0x652075c2d100c6 0x63419a84c50f5a 0x1164231812f01be 0xbac06582d102e6)) (q (w 0x3ae07580630632 0xb4c4888467100d 0x3ae16880eb04f6 0x244169827b03d5) (w 0x2e5a075c0eb00fa 0x12c0c3415187fa 0x1b3415e84dd1406 0x8c048830112ae))))) (q (q (q (q (w 0x83c2a9832d01be 0xe3c03e80ff100e 0x32c233874f08be 0x9ec075846305d6) (w 0x60a011c0f900c6 0xe3c1c9804b06ca 0x145431740ff81be 0x138407f85810e72)) (q (w 0x35405a80b3065a 0x2ac2dc849b01ae 0x1d3c22c845f00fa 0x3ac17580cb08ce) (w 0x8e011800100c6 0x117c011848d041d 0x118c0a882eb0196 0x1c3200dc01b00c6))) (q (q (w 0x7d40b140238816 0x3e4148406382c2 0x3fe07c873281d7 0x12005c0f90015) (w 0x3e4435400581f2 0x58607c887882a3 0xd820b5c0f9076d 0x3e41be417381f2)) (q (w 0x2be07c80ae8303 0x13a0c1c0f90bc1 0x3e44cf404f81f2 0x63607c8438830f) (w 0x20820cdc0f91539 0x3e4558419d81f2 0x6de07c84f6834f 0x22e20e7c0f9159d)))) (q (q (q (w 0x3e429b41eb81f2 0x7d607c854a83e3 0x2a4a0fbc0f90625 0x3e43e0420781f2) (w 0x88607c87588427 0x104a13fc0f90a7d 0x3e40b4428981f2 0x42e07c810a82d3)) (q (w 0x24ea061c0f90185 0x220207cc04108ca 0xa5c06d80f9148a 0x1994020815f01be) (w 0x57c06f808b0d16 0x168c020861708ca 0x64a06dc46701ae 0x3e607d82010336))) (q (q (w 0x1b4a0afc6d30be5 0x1934260827504de 0x130422d815e851b 0x9d413784570c9a) (w 0x9bc365864682bf 0x57e0af865504e2 0x57c31f84630519 0x9bc365428d8be6)) (q (w 0x119c146428f84e2 0xa340af863e851b 0x9cc13a848682bf 0x9cc1378346851b) (w 0x197404480ee8523 0xd9c1b2834d0b36 0x6bc139826f0522 0xf4a149c15f0c1e)))))) (q (q (q (q (q (w 0x191c0af860f051e 0x5861ce81608543 0x14d2150c2a10ca9 0x57c30782b7814e) (w 0x12fc22b864c8573 0x190c15086470526 0x12ec14842938572 0x115432842918526)) (q (w 0x9cc5c1864d150a 0x1952139c1a30526 0x9bc13982a18d96 0xa34149427384e2) (w 0x127c139863e851b 0x83407781a3051a 0xd9c32e859b0126 0x12ec148835f06ca))) (q (q (w 0x3be0af860f0526 0x11c31f84550541 0xa4c138826f093e 0x1952139c15f0c1e) (w 0xa82147c28f08ae 0x9c4137863f08ae 0x9cc14684b90c9a 0x118c14986470346)) (q (w 0x9cc14684b90c9a 0x9c632382930346 0x1934139c4b907d1 0xa4c13a826f08c6) (w 0x183c05381e70206 0x9bc139428d82be 0x1932137c29304ea 0xa3431f826f051e)))) (q (q (q (w 0x29c13881e70206 0x57c30780ef0c86 0xb431740ef8c8e 0x9f4002415f8d2a) (w 0x13a4052871883cf 0xd7c1ac426f813e 0x164c5b480cc84e3 0x1d3c08282710652)) (q (w 0x1ab428f804708c2 0x9bc27486270446 0x10ca137c0470902 0x1154327822f08a6) (w 0x179a138c14705aa 0x111400281e70412 0x94075879f059a 0xa7c458835b063e))) (q (q (w 0x11c13887190152 0x88c1a084e90cc2 0x161af826f04d6 0x7e411881890899) (w 0x26c38c859d028e 0x10431e80470152 0x960f480ed09d2 0x51c0a0819b01cd)) (q (w 0x147422a812c8137 0x26c020863d1126 0x7a4076802503ca 0x9602384e90cc2) (w 0x61419480a10319 0xc7c141838c8137 0x18f428a858e8153 0x26c43941858082))))) (q (q (w 0x57437f8025030a 0x147c1c5849f09d2 0x6743d04025808e 0x26442c9807b0942) (w 0x11c16680250462 0x1f8c012859280f7 0x1174356407b80f6 0x13460a409b820a)) (q (w 0x1d3c09c80a5019a 0x1f8c073851f028a 0x1ec02381470cc2 0x61627480250c4e) (w 0x29402cc0590199 0x1d3c04d81848337 0x1ec023851f028a 0x9627480250c4e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1135025311852683353),(3,15704932475),(5,98967590600843),(7,1040449173210423342),(9,62265066808017147323080719),(11,126455515504777),(12,1121515066619011186),(13,14161666199),(16,864771402401456192),(17,9187564034427402395801),(18,1135025317154349171),(19,9187577556224219463794),(20,75263602025642968384438417),(22,16980295873),(23,53332220174353),(25,136351187288184),(27,118209714733110),(32,1581239),(33,105561304514607),(34,119309226369078),(35,15704481907),(36,14429921343),(37,13556785240),(39,1139522869334130802),(42,1080981568514555993),(43,97863179329587),(44,10067517575),(45,9187559539076192723097),(46,11745280145),(49,569514684466248475120794722346),(51,4464643554371925893176),(52,14429904960),(54,9335043406478376927403),(55,9298028276052719427599),(57,124258908258418),(58,963883580156223566),(60,9187428918740993122419),(64,14429610098),(65,684626314170916880),(66,38219645824560841782241852097319927830),(67,292768064666525721),(70,1121524965713928361),(71,36876702119272117116084271),(75,12282355847),(76,8486331036854822174834),(84,126458267345102),(87,968386083359834265),(91,1761455),(92,1035928528602734689),(94,6641629601838587510898),(95,139104395567159),(96,131953677688944),(97,127008022642835),(99,121508719665298),(100,563003285573967897),(101,639039),(109,128655813894240),(111,14362787926),(113,1135039060446134318),(114,7158165463547801419914),(115,873792345753075846),(116,873796743799586950),(117,116561924391106),(118,118209849516179),(119,67),(120,1117010367546867774),(121,510089329938044392780948045871),(124,136901480063111),(126,8855220860884947025980),(127,139103053611202),(128,9298086840444423774296),(132,62128917250111),(133,616563962963247941515067539570),(135,70729761325768275297124467),(136,9298122869241979609168),(137,9298212935736029659259),(139,1035927976296177703),(140,12885426239),(141,1035923583082487942),(142,41874576557865098696580131602163679366),(143,1035927981531652230),(144,616564265785070719723181252782),(145,100617193595030),(146,16980123823),(147,116010826260627),(149,594280739692317511422292131887),(150,9298239982621621100591),(151,8188248126),(153,131957033476281),(154,128103306305670),(158,67078329974839),(164,1053937981860438154),(165,16643973175),(166,128655880773755),(168,1121515618656944322),(169,72544035606988847290515543),(170,927847086019018816),(171,581895294227801437834042228870),(172,932344090925686899),(175,117656066457664),(176,626472924366164544570151993538),(178,549504033309073455),(179,76473745650166568704155762),(180,76473745587108476802629746),(181,9335174016915689980018),(182,139103456174248),(183,9150666030035837517881),(185,9335174030109561127026),(191,16174719090),(192,1121515617918664857),(193,98968060395688),(195,139102315413698),(196,136901480046743),(197,563012080190742557),(198,127008023134358),(199,67077927321655),(200,8634040110075824169075),(201,136901547188390),(202,1135035759159369752),(205,14429593735),(206,995413729243398294),(207,1080969475833340078),(211,1040432681274671254),(213,15704957051),(215,12282388594),(216,13892542579),(217,12013690994),(218,819754100241612915),(219,9335174027360043810930),(220,1135035762783248462),(221,1053968765031506022),(222,76170960747889306324623431),(224,1139547609688113266),(225,534855083486380604860457410698),(226,75264192533143952200892568),(227,968354193495605302),(230,968389930576674995),(231,98967590625448),(237,1139547610090717298),(239,101167352111251),(243,1121496924610199687),(245,13557629085),(248,118209782112370),(250,8523368657785053610098),(251,1085484072456175761),(253,9298023790046486437952),(254,1117024663345430617),(255,12416393279),(257,8855364976076176875535),(258,134702188298408),(259,100616723824797),(263,14430134386),(264,9150449851753615007760),(265,139100503212171),(266,129208120270962),(267,8855256894083166822423),(268,1035946124077547667),(270,1139544862318100657),(271,1139544861378838696),(272,98967590600871),(273,15503155315),(276,115454090272782),(277,136355885236413),(282,14430060658),(283,1135041810500321395),(284,1135039055748030576),(287,873796743262683250),(294,15705333875),(295,1139539360867532947),(296,124808731189362),(298,12885418039),(299,6752183906659150979086),(301,1139547610694828146),(303,35738289143864),(304,35738289143856),(305,35738289111088),(306,35738154893360),(308,569507429804409063629130448975),(315,8597218685024632193230),(318,136901479964807),(319,101716369694887),(320,101717040807999),(321,1035949424760234190),(324,9335174016363585175666),(330,6510280784),(332,508942495712141337),(333,62126769537071),(334,14161174670),(337,12617670798),(339,131955220938833),(340,78620383592518),(341,8855365002463449587776),(342,1035945575865442438),(343,15772123275),(345,6510313560),(346,139104933027954),(347,14429905010),(349,14295916658),(351,950312853528043545),(352,136354006147224),(353,118209782366271),(356,128657021845651),(357,53332220043281),(363,1053955576194228362),(365,7084369463005371957271),(367,1035928531287326867),(369,1116998272919207993),(370,72542670466868099532832912),(374,124259243802738),(375,43985767317574),(376,43985767317518),(377,43985767284750),(378,12953493618),(379,869294795318296639),(380,1974499),(382,106114549743679),(390,1135043461243691128),(392,132504104665261),(397,118761685434439),(398,130305953980587),(400,9187514494833447780466),(403,14161174642),(405,1116992771334234174),(406,134704335839346),(407,6510313552),(409,819735406262214710),(410,138554169581664),(412,8855473083357954695207),(413,963875881360449600),(420,9298280537014675341427),(421,124258908299378),(422,531472590289027094),(425,16980197533),(426,1035911484024758359),(430,1040449725516800150),(433,15168348274),(437,9298276030116244635762),(438,115462546776202),(440,2434136767347830231678982132613144),(463,846778446986231923),(470,76171477148609492753850455),(471,115462613459059),(472,463918595744325646),(473,806239998461878335),(474,76473745650164369412464754),(476,544971293200973879),(477,129204898324594),(478,53332220182607),(480,8486331036854822027378),(482,105559626580056),(483,544999333096251417),(484,67076048273463),(485,101167351881842),(486,16980287602),(488,1121520566459342962),(489,12281856078),(496,4464643538427194843158),(497,1053959972763656298),(499,128107534688406),(501,128656686112915),(502,1035946125889749142),(503,8486475169637500305608),(504,1121523315305283751),(506,3800466176732373180438),(508,549505682576826430),(512,4464575984432314523670),(514,36574249303445074409611343),(520,1139547609419292786),(522,7896035226495579250803),(523,9298280541962477576307),(524,66526963695641),(525,66526963753040),(527,68727396458558),(529,1139547610090496114),(531,136904365744242),(532,869294795050336371),(536,129207851638962),(539,100067303317619),(541,1540139),(542,1121502422705283248),(549,134705007009907),(551,9150620994039631102016),(552,13893034119),(564,579418808948415062281202778248),(568,463919145969901590),(569,9150404794861318799407),(575,63229100089406),(576,129204831215731),(577,1116998272918962240),(580,623994626214584615929455706284),(585,15704973435),(586,63229099958334),(590,118761685311602),(592,950359589014364275),(593,134155586953330),(595,101167351783538),(596,118209782268051),(597,69521204589650608743833750),(598,134155586691186),(599,1135043461982617780),(610,1135035761172635702),(612,16980263069),(614,1135035758622498832),(615,76170222526800506359914575),(617,101167352037490),(619,1139547610761625714),(620,1053960524130238578),(621,9298280536463375671411),(623,134154512949362),(630,1139547610493157490),(634,118208976740466),(636,15638126706),(637,117657341878387),(638,76473192040645786390839430),(640,1099006963616997490),(641,1121528811319795827),(646,1062978718233084019),(648,1139547609419415666),(649,1139547610694869106),(651,9150666037730405523548),(652,136353804116083),(654,35738154827823),(656,100615448510550),(658,126458199466099),(659,1117005965272440910),(660,8855405529915917942896),(661,9335174029561348718773),(662,1099005314618155122),(663,12282151026),(665,626472923849565622568469332082),(666,14429634674),(668,846777344588824691),(669,136351656632435),(670,53332488609809),(672,9150404799259365326896),(673,12617965682),(674,869298643609649198),(676,1035908187906162790),(678,1080944184179867760),(680,100614844530774),(681,8633950020490553770098),(683,129206978699379),(684,1044962120431878259),(685,1116972981198831736),(686,12282314866),(687,1121528812863496361),(689,1053922586415644778),(690,8634040092485383184499),(691,15705358563),(692,8634040110075824128115),(693,1139547610493419634),(694,136355885326525),(695,1121515067424546930),(697,544971292731129894),(701,53332153073689),(702,4464643538427195088921),(703,6752278526787587194994),(709,531478088249958422),(712,7895909108658951888924),(713,100066967830643),(718,1134990677236408344),(727,1121520566325100658),(729,436896997308817433),(732,117661301358707),(733,463919145969926223),(735,128656686301331),(736,801676471021461518),(737,7416487435122425118868),(739,8486466157489234174016),(740,14765711474),(743,118761685434482),(745,8670938104024980971584),(746,616567892931419408538531381442),(747,544997683829071951),(748,100616455217266),(754,1035943925054292115),(756,3800421136337515962385),(757,14765629579),(766,873801693548036210),(778,16980000925),(819,1135023668424442012),(835,1139539360531988618),(858,8633945489401927565418),(868,1080969473349263407),(875,1117019161626460249),(877,1117012018828288152),(878,14430036103),(886,544997681681326127),(889,136354878636151),(890,11946811531),(891,136353804632183),(892,136354878374007),(893,13087727702),(895,14429905038),(897,109962371203209),(898,118211527385238),(904,963850593868234838),(908,1134987379708313724),(917,950324398467506246),(918,963875885588340800),(920,1135024766056366199),(922,1117010367546597430),(924,1116998272918749241),(925,13892968598),(927,563016481593065532),(929,13892763783),(932,16980123826),(934,864771402401169472),(935,11677450286),(937,8486493184035741163654),(939,11745280139),(941,105565331505215),(943,105565330866239),(945,136351656632416),(954,1080969475363045439),(955,9298212941231439749181),(956,783706608773414958),(957,12885418031),(963,9150548926544216793134),(966,62128917250127),(968,12617965715),(969,111058258501711),(970,62128917250065),(971,873798945037435014),(975,1515701),(976,14765711507),(980,9150639008432972570679),(982,436896998114123801),(985,72544035606954758604668942),(990,138552156962972),(998,13624557707),(999,11745304711),(1004,463901001410535438),(1005,66524816007216),(1007,1080963977804906559),(1009,14430060691),(1020,508960090045931545),(1021,100067235856447),(1022,195),(1027,128654807253130),(1035,864786796167815192),(1039,16979959978),(1041,117661301301363),(1044,968389382498336903),(1047,9335151508261589835914),(1048,1116998273120706712),(1049,1720525),(1055,15772303499),(1065,12953428138),(1067,7084360467906450227263),(1069,9039899997201130422428),(1074,16980467917),(1081,968374534997680271),(1088,128656954998922),(1090,963870386017124491),(1093,873796743531151494),(1101,873798944500596874),(1106,116009685147786),(1107,963881932902563979),(1108,13892763787),(1109,954879131560116373),(1119,76473708738656327737770163),(1120,14430101639),(1121,1117021362663121002),(1126,1080992019110232231),(1130,4464548950739855573017),(1132,1040450275608289415),(1139,968374534997622918),(1141,563014832191529022),(1144,1035933479626268736),(1145,9187532497135450030186),(1153,1053937981860438159),(1154,810743601982406702),(1160,968380584526274698),(1161,76169927342866528914194479),(1165,824254399454986286),(1168,15772385487),(1170,1053968768856678506),(1174,1080990366620901488),(1191,15772385419),(1196,9150404798711757217846),(1197,8486322008206566809616),(1200,15772041391),(1201,16980123818),(1208,544997683828563985),(1210,68725986951197),(1212,127008090284167),(1214,139104127525034),(1217,1139544862318362829),(1218,15772041355),(1222,819750799357239312),(1223,100616455241875),(1224,1482922),(1225,9335151511563211866284),(1226,1121523865061089449),(1232,62266395009605503776464943),(1233,16979935389),(1234,15772123311),(1235,10268860558),(1237,1777877),(1241,869298644146520118),(1243,1035933479626129471),(1245,873794546454118534),(1247,35666890743346460969328665),(1248,864791193677455376),(1249,4353868498392762753046),(1251,14429610126),(1253,9298023808193931870364),(1256,100616723816599),(1257,873796744135131270),(1258,4353949574183386660902),(1261,8486470663288824971398),(1265,139101174431920),(1268,139104932954293),(1281,136353804386393),(1282,7896134288640320413774),(1283,6752183951195412414550),(1286,1053959970750283865),(1291,35667112144808293027143702),(1292,35667554911710304667295782),(1293,873801693548175494),(1294,873798944500670602),(1296,8855364996965891448886),(1304,62126769504303),(1310,563003285641355293),(1311,4353895502396998934550),(1314,950324398400258070),(1315,9298194954321929101383),(1321,644071377401937999),(1329,100615448510488),(1333,1080963428250927248),(1334,139104395952301),(1350,563012082338488349),(1352,4612194984015327404061),(1360,101167351849095),(1366,1040432681274720431),(1376,16980025522),(1378,100067236323391),(1381,1053941280395296874),(1386,8486430115490425069607),(1401,299617156619161784526542594073),(1402,1121523315305357481),(1432,121503618965583),(1433,103916131229862),(1436,1135039063197180016),(1438,8117414164281381068948),(1439,1135012671294685340),(1441,3800470679781707800623),(1452,126456051982423),(1453,553978492321456153),(1454,9187577548526832779416),(1465,7600923328665922953231),(1467,105564793995327),(1468,7084333430913241235519),(1475,37783470306985980824371256),(1483,126458199982199),(1485,1121530463137374361),(1487,1080962878159519856),(1491,126456051982451),(1494,12617703571),(1497,9335151511563211907253),(1501,101167352037529),(1506,1117024661198004336),(1513,9298122867041077305433),(1521,1116971880411979792),(1524,1117024656970113136),(1531,1080990362393010288),(1540,1080990368768385136),(1541,1080992568866095151),(1542,8523269561548874596490),(1543,4612231017210728382493)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c684550471 0x11c01282d10cea 0x16274869509d2 0x1472012c04d0199) (w 0x39c2c9407b8466 0x29c04f87fd0137 0x10bc1184145804a 0x940528144830b)) (q (w 0x253c4be850c828b 0x514104c2d5028e 0x13b20a2c005008e 0x1882046c533011a) (w 0x9ae35c86370fb6 0x9be12e86f90085 0x9c602080c10ee9 0x9ce020845b0501))) (q (q (w 0x165a13aca0305f9 0xa06562859504b2 0x1fec06f836705f9 0xa36020845b0502) (w 0x24141e3849902fd 0xa3e2f7860b0c12 0x26cc1a4847504d9 0xa460208037008a)) (q (w 0xa4e020845b05ed 0x96410285450459 0x9cc188829109c2 0xa34054829306be) (w 0x116c22b80cb05d6 0xa3612c86248153 0x9cc18880a9051e 0x1fec140829306de)))) (q (q (q (w 0x8b2054c45b0082 0x9044f1821d040a 0x2a613983110152 0x16d43058c0f0c11) (w 0x189c60785b6840b 0x140c10282590c4a 0x8cc4f187fb01a6 0x9cc054819704da)) (q (w 0x9d2102c04108b6 0x3dc56284af0946 0x278c17c820506c6 0x116c13980a9032e) (w 0xd7c17e41978082 0x116c05481970abe 0x189c4ba85b68153 0xa9c06980e304b2))) (q (q (w 0x36405480cb05d6 0xa8a0cbc0410ff6 0x7340da8229009a 0xa9c0cb82410e92) (w 0x2a406582eb01b2 0x8ec17241978082 0x2a402480d9032e 0x8160168197816e)) (q (w 0x32c0848a8d0b21 0x162402a82ca8213 0x87408484ce843b 0x81405480cb01b6) (w 0x65c06980d701b2 0xd9c3ca410988c2 0x1f7c140898d0ff6 0x36406f80a90212))))) (q (q (q (q (w 0x442084c1970082 0xa9c09280d301ae 0x36405480cb05d6 0x65e23080db016e) (w 0x25c4102c28d0c11 0xb402489e3076a 0xa0405487df0212 0x65c3fd80d9131a)) (q (w 0x1fe406f421d8082 0x8740718259006e 0x32c14087df0212 0x65c02087fb0152) (w 0x1040cb82f6843b 0x1240b3826c8453 0x2a401682410a26 0x37a0b3c21d0212))) (q (q (w 0x964114803706ce 0x424054816701c6 0x65c02087fb0502 0x38c20c820481c7) (w 0xa0406c82a70ff6 0x10406582eb032e 0x8345dd40a98152 0x2f40e4852c81c7)) (q (w 0x134c2ae810d027e 0x49c6068543035e 0x1e1c51e40bd84f6 0x182c2da8b770312) (w 0xec59f8465019a 0x14e407d8249048e 0x405e800f1046 0x1dec13d8127181a)))) (q (q (q (w 0x2a442da40bd8152 0xe3410386030726 0x4fc109860b0aae 0x2f408c81ad181a) (w 0x1dec2fa800f01ea 0x4fc11841098152 0x3c08481e31236 0x42623280a90ef6)) (q (w 0x7244e8813f0441 0x2ab408687790a86 0x134c1e584a703c6 0x2f408484df035e) (w 0x9c205ec0a90ef6 0x2f605e810988ae 0x14343018a910211 0xe3c0ad85b50726))) (q (q (w 0x182c01d8539040e 0x4fc08a82130dfe 0x7941d98c0d01ea 0x2dc07686fb034e) (w 0x2f41a280a70586 0x2f605481190ef6 0xde438285c30589 0x3144e580ff01c2)) (q (w 0x14e407a8129018e 0x21cc3bc811b0ea6 0xf0400b86ff003a 0x2dc07686fb03ca) (w 0xbac1a280a70586 0x2f4054877b0196 0x5c27d80cc802f 0x26144ea8602803b)))))) (q (q (q (q (q (w 0xa5c291801d03ba 0x1dec30080170bf2 0x40c06580bd0152 0x2de455080cc803b) (w 0x2a43bd801d1236 0x24c1f08816803b 0x64c0f286090112 0x17e414b8523003a)) (q (w 0x2a43bd8601002e 0x216a00ec0cb017a 0xf4256838f018a 0x3d41dd855d0ace) (w 0x129c04c87790a86 0x7405e80a90ef6 0xbac0c880cc803b 0x27416f40998196))) (q (q (w 0xdb200ec0bd003a 0x1d5c07280c784f6 0x39600e80cb05d6 0x15242b18a190695) (w 0x32c29188a50a42 0x159c08180a303be 0x3940ee801d12c2 0x77400e86f5017a)) (q (w 0x31c4e940ed81ca 0x28c00e80cb05d6 0x31e07681e101ca 0x32c20084050b51) (w 0x4260fc82648207 0x2a408c81030b4e 0x1682081c23302f2 0x286c11981030212)))) (q (q (q (w 0x116c019817904e2 0x50c030846102ee 0x64c26980c7001a 0x5c05e811901da) (w 0x24c0518089003a 0x79a006c0a901ca 0x26ec118401781f2 0x1914066809d03b2)) (q (w 0x1243bd85f9012e 0x1c4200ec0a9001a 0x740308521131e 0x1243bd85f9012e) (w 0x8c205ec0a9001a 0x191400e80610f2e 0x1243bd85f9012e 0x2f2063c0a9001a))) (q (q (w 0x17e400e80c702e2 0x2a400680490ef6 0x25c2ec857e803b 0x1e7c00640bd8286) (w 0x82c200855a818f 0x22404e8a630a92 0x3c06381cf019a 0x4ec0a180bd02ea)) (q (w 0x34024877b012e 0x17ea007c01d0152 0x82c30483690096 0x246c09f803d0016) (w 0x743bd80cd0f3e 0x2a400681ff102e 0x1e342fd400b801e 0x2f6054877b0196))))) (q (q (q (q (w 0x2f605e845504e1 0x5240a787910321 0x14bc006804905d6 0x1dec00580391236) (w 0x2e065800f0152 0x215c1b4820b0c11 0x2c0a080bd817a 0x340ff8817003a)) (q (w 0x1e7c00780a90ef6 0x2f440b400b801a 0x74054877b03fe 0xaa2007c00d0f3e) (w 0x56c28680cd058e 0x8c411781d9001e 0xa5c005855d001a 0x74054877b0c02))) (q (q (w 0xbac0c8400f8196 0x33400680490196 0x3c005898f0aba 0x33422e8190801f) (w 0x8c40d681d9001e 0x157402480cb05d6 0x262007c00d0016 0x8c40d681d908c2)) (q (w 0x2c2ae800d0092 0x53c13f400b801e 0x2c0eb8231045a 0xd9c1fa400b801a) (w 0x37c02e875f0112 0x1d6c23289b7016e 0x2912006c00b0152 0x3341c8800f8112)))) (q (q (q (w 0xec4177804d058e 0x116c31085230616 0x95423289b7052e 0x2a43ad80b701be) (w 0x165a00ec0cb0016 0x95400580d5001a 0x744e0400d8152 0x2e00580a9001a)) (q (w 0xd5433d400d825e 0x4041848082803b 0x106c33940498222 0xd1402a804a80bb) (w 0x2c0e840838d1e 0xca4294818c8133 0x2fdc0f840a98cfe 0x188205ecc09125a))) (q (q (w 0x2425e84bb0152 0x30440340a9817a 0x19fc23184d88183 0x85406086210986) (w 0x2a411f832700e6 0x2f400480110006 0x1ca05ec12f0153 0x44001823f0862)) (q (w 0x30600483270722 0x1cc2b38465100d 0x44001823f0182 0x32039c009064e) (w 0x6a403980a902b2 0x444e9819c8183 0x24419838d0006 0x2c05e40c780fe))))))) (q (q (q (q (q (q (w 0x55c06a80548197 0xe4c0018011078a 0x1fc0048881071a 0x60401440558d1e) (w 0x2d6c1dc85ab0d72 0x8bc40f8233173e 0xa600582390c42 0xa4113831d0a15)) (q (w 0x8e431b83911066 0xb4347853d0b12 0x19bc06380cb0472 0x6b40d483930182) (w 0x1dc4e9807f071a 0x1cc00480110006 0x440c2814c8053 0x2e203bc0290722))) (q (q (w 0x2c1dc862108ba 0x1ae403c80828183 0x1e611983890182 0xe3c490831d0a11) (w 0x19fc039800300f2 0x4419280eb0652 0x5045cf868f10ca 0xa4118822d1582)) (q (w 0x1dc194802d0c6e 0x1cc11c8011029a 0x1e6005847e80ef 0x30603e873b0591) (w 0x2f603983af0179 0x8cc07e807d0e75 0x31e005807f045a 0x31c31b80d70105)))) (q (q (q (w 0xca433f80c105a2 0x1f402f80cc8107 0x17e00580bd0106 0xcfc11b802d00a9) (w 0x1fc02f8073071a 0x276a014c1a90052 0x2400889d3031a 0x220202ac07f0006)) (q (w 0x1fc02a8029134a 0xa6116800900be 0xe3202ac00b010d 0x1cc06580770896) (w 0xb1c3d9407d8052 0xa741c7845d009a 0x112c194867f00be 0x440a6807d00ee))) (q (q (w 0x2a4097802900e6 0x2c1e440118016 0x17e0058af28053 0x1882039c00b0771) (w 0x2c0b140778052 0x1fe005826280fb 0x74a041c00b04c1 0x2c12f40878016)) (q (w 0x2f600581d48153 0x1d3a060c00b11a9 0x2c47540c78016 0x39600584948197) (w 0x1502076c00b07f1 0x3bc1b840f98016 0x3f6005841e81df 0x2e1a081c00b0279))))) (q (q (q (q (w 0x2c19541098016 0x18e00580628223 0x63a078c00b01e1 0xce4043400b8016) (w 0x4664968621018e 0x32093c4f5045d 0x90409341299672 0x4a432b81b301d2)) (q (w 0x8c2094c45d0002 0x442a6812909ea 0xd3c41981508253 0x49c11e8b9f15ea) (w 0x10432b8129178a 0x49e17a80110a9a 0x258c16982830755 0x13d41c8838d1066))) (q (q (w 0x34c2a68127041e 0x262093c5350022 0x29429a41298346 0x138a093c127025f) (w 0x272c19f80f50436 0x4640a8856b03ea 0x3140f680c10d72 0x8bc4c885ab0466)) (q (w 0x195c05b80950462 0x20cc34781270c6e 0xe3429a808909f2 0x13d42ae8621041e) (w 0x46609780110a9a 0x10a2093c4b50af9 0x12d4033412f8082 0x4f629c854280cf)))) (q (q (q (w 0x9a202fc4b300bd 0x12fc50b415796b2 0x56e25d800c82b3 0xb4c454801b0721) (w 0x59e023800c82c7 0x2a20bbc2330151 0x2f4c0ac418d83d2 0x16c404581598d0a)) (q (w 0x26ec01f418f8d0a 0x1f3c3de82e70e32 0xb1c4d38661071e 0x31c067829705de) (w 0x1a14184818f0bd2 0xfe342830914a6 0x224012c0250761 0x920c7c6850612))) (q (q (w 0x189c0c781590126 0x961848685007e 0x3201fc461018d 0x22405e41598de6) (w 0x39e3fe80e6831f 0x3ba061c09f0185 0x119406340ef8562 0x65e08280868323)) (q (w 0x320cec7fd1221 0x45c04341a78296 0x726002800c8367 0x8c20e8cba702cd) (w 0x7b4043419d833a 0xbcc1af831a810f 0x18bc31582ab0f1a 0x756008816503a7)))))) (q (q (q (q (q (w 0x4d427281310389 0xca404f83588263 0x35c05b8a0c826b 0x364017858683af) (w 0x1a0ebc66d03ae 0x119c0eb41298252 0x118c492800c83af 0x73441441dd8082)) (q (w 0x187c044808b0cfa 0x11c0b1823f017a 0x35c2d481ab0ca6 0x75c06386a5020a) (w 0x10423189250c3e 0x7760ee80070346 0x13e4117826709c9 0x283424e856309ea))) (q (q (w 0x11c329814d06be 0x54447984e483bf 0x13d441984f910a6 0x1c0e680470ca6) (w 0x77426c81ab0082 0xafc44041e1808e 0x78433e804b114e 0x16a4020861f03be)) (q (w 0x1aba0efc1dd01ae 0x11c43c686a508ae 0x187c33e8a0d0116 0x19b406b85a90082) (w 0x3742e241e183ba 0xacc2c386b50736 0x19b4263802f0f1a 0x13d4429402f83ba)))) (q (q (q (w 0x15bc57a85631596 0x187c25e8925093a 0xbc1af800d0082 0x7840eb81dd0b7e) (w 0x40c359402f83be 0x376020861f005e 0x19f406e80470a69 0x10430f80890116)) (q (w 0x4a206ec0d70b52 0x374006810383e6 0x16a401786b31186 0xbe020861f01ae) (w 0x7206ec13b018d 0x100c07f4129852e 0x15a09dc1c10ad6 0x4145a180bd0346))) (q (q (w 0x304279806680af 0x19e25a800d03f2 0x18ca05eca310c41 0x42415940c188e2) (w 0x70601681948213 0x31a0ebc2bb0b5d 0x56c06f41dd88b6 0x1a3403c868a82b7)) (q (w 0x156c0a1803280f3 0x77e11980828067 0xdfc0c08441036d 0x7865cb800c836f) (w 0x2620bcc1790a39 0x942c740998112 0x79e23380c6804b 0x7d2090c3770241))))) (q (q (q (q (w 0x7b6142828706ee 0x7c618f837307dd 0x83c15a816b0ba9 0x5ac13b84dc83e7) (w 0x31a0b5c20f056a 0xdec2e740db81b6 0xbe017868c83eb 0x126080804900e9)) (q (w 0x167a0ffc08b0205 0x31a102c7ad02ae 0x57408f4107820e 0x19603280c6823f) (w 0x522035c15d00d5 0x50c063414982ba 0x18603080c68287 0x31a0bac175018d))) (q (q (w 0x5740d0417182e2 0x46e0ae811a8343 0x179210ac15d0591 0x10dc063421d82ba) (w 0x89e0ae86868443 0x1402114ca1b018d 0x574535423782ba 0x9560ae8902847b)) (q (w 0xb7a10cc15d0431 0x57427e425982ba 0x9863ab80c684bf 0x154a131c15d100d) (w 0x5742b2426582ba 0x47608e80c684cf 0x67a134c15d0b7d 0x25c063419f82ba)))) (q (q (q (w 0x9c63e780c6812f 0x12aa127c15d049d 0x574234427382ba 0x54e0ae815284eb) (w 0x31a0e1c15d0385 0x17f406342779376 0x2de05b80c684ff 0x31a092c125018d)) (q (w 0x57409040338066 0x48601480de818f 0x54420b81f101d5 0x18dc2eb862a82bb) (w 0xa0631d862f03e3 0x582135c6c904d5 0x1cb40064161850e 0x58614581608507))) (q (q (w 0x3207ec0fd0c79 0x100c06342878a4a 0xca401d81c6818f 0x61e07f8187071e) (w 0xa2e06a806b134d 0x13443986c904ad 0x1cd43c6428d814e 0x14c066428f8c26)) (q (w 0x8c13981e48523 0x16e2011c20d06f6 0x1ab20f2c391043a 0xc7445f4025804a) (w 0xd4c30a83a50992 0x884087421d8496 0x1b2087c9910462 0x1b61258353074a)))))))) (q (q (q (q (q (q (q (w 0x7be27581ef0c79 0x64a125c28f0c41 0x18ba083c20b020e 0x36e06d87390152) (w 0x9ce34a80250ce9 0x64a147c0cb0d29 0x3740b881cf0402 0x11c0ac40dd820e)) (q (w 0xca083c0b7007e 0x2dc1b28a0304e2 0x56605b815882e3 0x8fc18c82710409) (w 0xfc05b80df1102 0x8cc03980848403 0x98401982290112 0x77412582010002))) (q (q (w 0x1c0f386f3024a 0xfc0ac814d02e2 0xce05b80df020e 0xcc1b581bd0e55) (w 0xd8c0ac814d02e2 0x159c05b80df0de6 0xce0f38107007e 0x49c13f82710b45)) (q (w 0x2dc06f80db0466 0x1a4c30b8107007e 0xcc3458665052e 0xce05b80df03ce) (w 0x1bcc006803f0925 0xa72019c033016e 0x88413b888102ea 0x1ce0f3803f021e)))) (q (q (q (w 0x33c05985110239 0x2ac1af823101ae 0x2241f5858b04ee 0x9fc05b80df019a) (w 0xc9c13b8230810b 0x2140308881047e 0x2dc5cb803300e6 0x2812030c1e7007e)) (q (w 0x37c1a6858b0252 0x1b44d14073972e 0xc64044807280db 0x1941388881019a) (w 0x79c01f80610002 0xd7c2dd4061816e 0x76c12483190512 0x9fc347828f084e))) (q (q (w 0x37c019807903ba 0x1a342b386650d16 0x2dc5cb81e7007e 0x3c066407980c2) (w 0x1e400080651102 0x79c01f8665052e 0x2e5c06f80610d16 0x91c0e7400f816e)) (q (w 0x226a01fc2070486 0x1e5a030c14301ba 0x184118818904c2 0x3e019800f012e) (w 0x1ea2019c4eb0c79 0x106c06f406183de 0x18dc065863c80cb 0x21625d816680f3))))) (q (q (q (q (w 0x2eca007c191001d 0x10f204bc749037e 0x39406f40ab8476 0x32e10e89a2816f) (w 0x36e105810d0325 0x233206ec141103d 0x82c4ca8193081e 0x7a41f8819281cb)) (q (w 0x41e3c68a3106be 0x28410a835d0951 0x41e08386768143 0x1562087cbe90019) (w 0x14aa08ec115054a 0x1f341c84125848a 0x1e5c13141279102 0x113a094c00f02c6))) (q (q (w 0x4d404d41418082 0x4d606f819b02a2 0x148402c8259140d 0x1aa0a1c00f026a) (w 0x25405780cd0dba 0x2a8408d40af801e 0x834071855101ca 0x3840c080af01be)) (q (w 0x2194104845d0286 0x2be007804700da 0x164c12f803d071d 0x3c134819b01fe) (w 0x93400780df018e 0x66c12f40e388ba 0x396007824f0ad2 0x198c33f81070c59)))) (q (q (q (w 0x36c10980e4820f 0x4d2071c0e308ba 0x752072c8650412 0x46e04f80cd009a) (w 0x38c00780e51815 0x29c43980cc81cb 0x38c07282870432 0x3aa071c0af001e)) (q (w 0x58407f825f0bd6 0x934063800f04d2 0x39606f845d001e 0x400181b5044d) (w 0x49400780e501d7 0x4cc60640e588ba 0x284473811d11b2 0x39406d8213020e))) (q (q (w 0x164a050c00f08ba 0x18c09c8ba70236 0x38206dc6c901be 0x36c143805b00da) (w 0x3c05780e30142 0x354029888480b7 0x286007825f00a7 0x3c075800f04d2)) (q (w 0x1ac44540af868a 0x117404240db801e 0x270a071c05b010b 0x18bc2e3859905b6) (w 0x77c5d640e5868a 0x8ba075c00f02fa 0xe44217817d00f6 0x6a40be85c10942)))))) (q (q (q (q (q (w 0x3ac066804d0b82 0x4406a80e502fa 0x16c25d800f0136 0x188203dc48101c6) (w 0x8cc14d85ab00aa 0xc744f481b5045a 0x3542c985b901ca 0xd14007807b0006)) (q (w 0x156071805b0976 0x15402d8125015d 0x18544d380e080ab 0x3c06d806b0136) (w 0x164c09c806280f7 0x120403d8003015f 0x16c25d8167001e 0x3c02a86c901c6))) (q (q (w 0x7943cb818480ab 0x3c605800f0412 0x1ec06e801680f7 0xd1407180551816) (w 0x72402ac00f00b6 0xe6c548405b81be 0x189c310861f00f7 0x12f430b860d0b6e)) (q (w 0x154068845d00b6 0x3ec0a4405b810a 0x2161318593036a 0x3c03589c70135) (w 0x36c13140d18902 0x31c0f540dd801e 0xe4066809501c2 0x241268593007a)))) (q (q (q (w 0x117402d800f01ba 0x25e4005804480b7 0x56c22e804700b6 0x46a005c45d008e) (w 0x2f4c4df4045800a 0x167434a8a470c4e 0x16e06f8ba709d2 0x11406f80e502ca)) (q (w 0x1165d3801101aa 0x3540cd805b0019 0x3c24080450136 0x59c0058ba700aa) (w 0x36a022c00b174e 0x4e42c982310012 0x114364800b00c6 0x1b24057405b801e))) (q (q (w 0x2c022805b0006 0x5f4008400b801e 0x1340538257051a 0x1140e98636808b) (w 0x16e05386ff009a 0x18da031c2230019 0x3545e940af8042 0x1a541398307077a)) (q (w 0x13a411c80050cea 0x15602a8063001a 0x18e37f804500d1 0x5f404182330279) (w 0x18c19d867f0e22 0x1a419d40638976 0x2740f181e91462 0x18e03181ad0022))))) (q (q (q (q (w 0x15640998979020d 0x4546068551003e 0x3c03180010006 0x7e02a84bb0016) (w 0x18cc10c828d0dfd 0x15425c801f0a4a 0x118c005c00b001e 0x2c22f8166803f)) (q (w 0x4a200fc01f174e 0x2c228805588be 0x1bb430b400b803e 0x145c34786930c5e) (w 0xe3c0668393012a 0x164c01e80390b72 0x7e005800f0136 0x27c061832907d9))) (q (q (w 0x276005828080c7 0xa2a061c17d01f1 0x30c04e40c78012 0x3c06380110016) (w 0x27403180de813b 0x294032401f803e 0xaac31d8021019a 0x8600186370c5e)) (q (w 0x244066804d00f9 0x3c010817d0186 0xc2c981390016 0x66c1354021803e) (w 0x84005801f001e 0x19610b858a80c7 0x80c03e409d8a76 0x7f404e80d50d92)))) (q (q (q (w 0x84347806301be 0xc00785930272 0x10a00fc00b003e 0x2c29d800f0362) (w 0x154140401f803e 0x7c00580690c5a 0x8243cb85c08043 0x11c0078005028a)) (q (w 0x8c4026889a800b 0x142ab87970b82 0x1532002c047001e 0x5f409680110412) (w 0x3c2748047000a 0x16c28c8164800b 0x84002800b001e 0x2c002810f003e))) (q (q (w 0x1bfa002c021003e 0x1540024011808a 0x8cc21d4005803e 0x134010c29b00fa) (w 0x1b240518043819a 0x28c06680af00b2 0x440fe40458006 0x2bc022868f052a)) (q (w 0x1d0c0668059054e 0x3c00280030146 0x712002c01f0016 0x2e038819908ea) (w 0x115c03683a302b9 0x3840fb800a8023 0xc7c04a81310022 0xe441c780cd069e))))))) (q (q (q (q (q (q (w 0xf401a80390b72 0x2e00285930136 0x7e56a80870b3d 0x2c022c45504d1) (w 0x1b5a005c00f000a 0x2241598959032e 0x1540d9861680ab 0x22404a82e308ae)) (q (w 0x16e41c780cd0726 0x164c04d803d0072 0x15629d8005001e 0x15202dc4810135) (w 0x114002400b8016 0x165a005c00f0016 0x1d400e836700ae 0x7606f80730b16))) (q (q (w 0x214022c4550009 0x2c0018001001e 0x1c141f3847a8017 0x1d4c0c381230a0e) (w 0x115c0e580a70dfe 0x2e42c5868280ab 0x2a40fc869280af 0x50402b80638b46)) (q (w 0x22404981891406 0x149413380cd0462 0x8cc124805509f6 0x9a412f813d0426) (w 0x2a8202ac457001e 0x3340e180e10176 0x405180590ad2 0x2c002806d00aa)))) (q (q (q (w 0x156007804504d2 0x3ba011c4570045 0xcbc1eb83310996 0x1b624280a90202) (w 0x1b4293853d17c5 0x1cfc34a406d808e 0x2b4011806d0d26 0x68c1d580e105b2)) (q (w 0xc6418f8393018a 0xe441c782310466 0xa4401d8039027a 0x29c37f8069038e) (w 0x8e13481cb068a 0x18ba02bc45700ad 0x280c20a805700c6 0x24c4e881d90312))) (q (q (w 0x33411982310112 0x16e427d813d007a 0x8e13480230ad2 0x4401f8b3d040d) (w 0x1222008c27d002e 0x89441883e70246 0x4416086db070e 0x2a8405d80e11156)) (q (w 0x3340e1831f034a 0x164440856904c6 0x15401180010146 0x2c002800f04d2) (w 0x160028459008a 0x2e00789d3044d 0x3c0b189d304c5 0x5e0bd80828023))))) (q (q (q (q (w 0x8e02080d901a1 0x54a01fc9130d29 0xb406980d90092 0x3c002804101be) (w 0x31c011845d08aa 0x14020800f00b6 0x25c0da87488047 0x2ac0e740458082)) (q (w 0x36408884db0342 0x104097809b027e 0x140118045008e 0x59a022c457001e) (w 0x1140208ba70046 0x3640354045800a 0x114004809f019a 0x10405b8005001e))) (q (q (w 0x260028023005e 0xe7c136823d0369 0x72402082410e92 0x21422e8ba70336) (w 0x2400780030002 0x21422a80050082 0x40028041001e 0xfa011c0090006)) (q (w 0x16e4163800d09d2 0x10406f84bb005a 0x2406c80230006 0x117c001c005001e) (w 0xbec4d583568013 0x1e843f188330756 0x98c07480cd042a 0x3c0b1801101a6)))) (q (q (q (w 0x1040e840239182 0x14001800908c6 0x1610f81688007 0x2615a808d16ba) (w 0x14d201fc1950019 0x116001820f0ba6 0xaac19783930b91 0x2cc42e440478006)) (q (w 0x14d40d1818e8093 0x18cc260810505da 0x11402384570ace 0x18bc306800f0006) (w 0x16642bd862e808b 0xaac22b80c0808f 0xd9c16d862b008e 0x1664317804501be))) (q (q (w 0x1b245b987d8808f 0xc15b804680ab 0x8c450e852e80af 0x1e4a02cc003035e) (w 0x6bc1188059007a 0x11c31586370006 0x224297405b8c5e 0x16c22b863308e2)) (q (w 0xc02b862d06ce 0x18bc02385990c56 0x294073819c808f 0x83c0408535107e) (w 0x7400740578006 0xa6430b401d972e 0x11c00e805b8b46 0x21a00ec089001e)))))) (q (q (q (q (q (w 0x18842d580638672 0x11c0078089003a 0x5f4010401d972e 0x334026800f0043) (w 0x16ac10b8062809b 0x3c00e804d0c42 0x11745cb80df008e 0xc024401d80ae)) (q (w 0x3c02d80030232 0x268402380030232 0x3c02380030232 0x199c062822e8093) (w 0x172426c8833007a 0x264a026c20f046a 0x7a410d80f502ee 0x11c15a81250012))) (q (q (w 0x16e00e80490006 0x1fe42cb81950051 0x185c19a802880c7 0x184c0dc802880d3) (w 0x1da014c06900c6 0x16c01480639672 0x7602480df003a 0x280c51880650d1d)) (q (w 0xb8c02480df0dee 0x76023800f003a 0x11540f983210099 0x55a014c00308ae) (w 0x86c18c841106be 0x2606f800903b6 0xfc00681bd0b65 0xfc262800c807f)))) (q (q (q (w 0x37c0bf82f90012 0x115c0148b9708aa 0x7a004c01d0006 0x242cf86130116) (w 0xa45cb80df001e 0x2600e8457008e 0x185c08b808b010d 0x37c5cb80090b46)) (q (w 0x11c00784570052 0x13d426c4009803a 0x115c00e401f845e 0x128c115801e8053) (w 0xfe00381ab039a 0x115437c8567001a 0x2400e80290006 0x12622a801c8053))) (q (q (w 0x168c349805f0d15 0x7fc0ca405b801e 0x522032c00d061a 0x8cc11780e100a6) (w 0x3c06580bf0152 0x2417180290092 0x37c0328047003a 0xa402480090dee)) (q (w 0x33400a827480cb 0xccc02980a103ee 0x2a4119822f01c2 0x19c31380cb079a) (w 0x1942cb86170c4a 0x74023800304d2 0x3c00480df05c6 0x134a004c0290092))))) (q (q (q (q (w 0xc109810d031a 0x67c0188070802b 0x94c14282e101ee 0x12b42b380150756) (w 0xaec06280e110b6 0xd41198127071e 0xeec0a7803d04aa 0x164118822d0002)) (q (w 0x240d78047001e 0x15b41c740158006 0x164118822d007a 0x115c2b384ad0846) (w 0xc00481af08aa 0x1c0c0bc8070803b 0x2cfc14282e11666 0xe3c06283ab01c2))) (q (q (w 0x95401a82330576 0x8b4093814f007a 0xc0d780590462 0x5400e8455001e) (w 0x117c004c0470012 0x18cc02f863a802b 0x128a00ec5990c1a 0x118c0044029856a)) (q (w 0x6c3a680cc8063 0x3c15a81db046e 0x3f42b3800305d6 0x183431984c10c6a) (w 0x5400182eb07a6 0x97a01ac0090062 0xf600781630e86 0xad40ed82370036)))) (q (q (q (w 0x6e0018567001e 0x13140ca82991671 0x23045cb800d008f 0xbac1e9816304ca) (w 0x6c0018459001e 0x240188015006a 0x58c460823e8037 0x3b401ac003000e)) (q (w 0xf4c00e863701be 0x18ec001800905d6 0x3c01886330036 0x76004801508b2) (w 0x5340d180990079 0x1be4171800d000e 0xbac1e980310036 0x12600a80030012))) (q (q (w 0x7417180bd001d 0xbac1e9801b0092 0x2422c80030012 0x3c22c80468093) (w 0xc00482eb07a6 0x5600a8049003a 0x5400ec6f90019 0xbac1e980310036)) (q (w 0x1ab2004c0090006 0x20cc08540158376 0x6e00181ed041e 0xc1c163806f05e1) (w 0x2f4c33a8b390096 0x13ac00d802d02be 0x118c22e8457005e 0xbe004825d001e))))))))) (q (q (q (q (q (q (w 0xeac118832d0719 0xb3421781d7004e 0xcbc0a940278856 0xe3c1c980d9054e) (w 0x117c069800f004e 0x37c016800308aa 0x9e02b80090082 0x5ac0264031805e)) (q (w 0xc2b381d7006a 0x540458a3e808f 0x11c01680df0382 0xbc01880070346) (w 0x146c0048041001e 0x34c06c83ac802b 0x10406f802d0012 0x16c00a80570012))) (q (q (w 0x2402080df08ba 0xbe22f801500ae 0x9040ca81030619 0xd429a801f0112) (w 0xbc00a851b0006 0x7fc18640318012 0x10401680df0382 0x5401780310a36)) (q (w 0x117401340158012 0x52c00a800c804f 0x6c0904027804e 0x6e00a80090082) (w 0xa400180230099 0x159c004800307a2 0x6c0f080270036 0x69c00480150082)))) (q (q (q (w 0xc01b4015802a 0x6e00a80090082 0xb406f80c90c4d 0x16dc2cb86170036) (w 0x2402080d3002a 0x5b422184d68013 0xc00c84110512 0xc12d81b70012)) (q (w 0xd9408440158012 0x2e6c1d080048033 0x49409d82b50302 0xeaa002c0090006) (w 0x83c1c6839105ba 0x15aa00dc00303ae 0x76c0b9837f0812 0xc32011c0090006))) (q (q (w 0xcc31a402780c2 0x82016c0050053 0x2443a1402f80a2 0xce0b181130063) (w 0x35401ac02f0999 0x1459c80330372 0x534004800f005a 0x7c2016c45d08ae)) (q (w 0x25404880df0022 0x18bc31d80af019a 0x14d2019c14d0012 0xde0048003012a) (w 0x84028821100fd 0x174332402182fa 0x3c06a82a70042 0xb422e80330012))))) (q (q (q (q (w 0x1fa020c03701be 0x1040b780d50d92 0x11740198009001e 0x2440084041805a) (w 0x5340048041007a 0x9c518401188ba 0xcc00884c51672 0x115c016845d001e)) (q (w 0x1cc403d85b68023 0x33c00684c307c6 0xb606f800900d2 0xc60b1803104c9) (w 0x37c141802d00c5 0x11740028011006e 0x140088482800b 0x1894510808e805b))) (q (q (w 0x118c006814b0ec6 0x44001800f0232 0x4401680f1000a 0xc40074005800a) (w 0x12008c0090006 0x44605400588ae 0x56002800f002a 0x18ca016c0d50011)) (q (w 0x1702018c60d00aa 0x31c0018013047e 0x10ca009c00f0012 0x253c0a382510a0e) (w 0x2614157883f05aa 0x4c04880428067 0x24001800f0066 0xb400780310d92)))) (q (q (q (w 0x15c06f812b000a 0x14007802d054e 0x2b542b9401388be 0x4ac12580210ce6) (w 0xfc0d180df02a6 0xa9c018826f000e 0xb400285670006 0x4400780150026)) (q (w 0xbc2b840138026 0x62c00480cf0b7a 0x861398015801e 0xbe08c812b01bd) (w 0x37c13980150255 0x4c153803100ae 0x117c007802d000a 0x18d44788078802b))) (q (q (w 0x24067801a8063 0xc401780210ace 0x4c0028003054e 0x6e007802d002a) (w 0x9bc0dc80351671 0xb400880310036 0x140078013002a 0x7d2009c4550023)) (q (w 0x560018009012a 0x6e31781fb02a9 0x13ac2668777002d 0x2e5c007801b001a) (w 0x159c011801504e6 0xb400280110026 0x7a00ac009019e 0xc02284730466)))))) (q (q (q (q (w 0x54009800f005a 0x18bc0798632802f 0x16344ad85728037 0x5c06f801b0aee) (w 0x3c002802d002a 0x7e00980070346 0xab406680b50589 0xb5c01580010076)) (q (w 0x260c237846d009e 0x29b419681830a12 0x24001838d071e 0xb12000c1ab000e) (w 0x73c206813708ee 0x2d405880b3027e 0xab42398233045e 0x3c048800b023e))) (q (q (w 0x407f81ab0012 0x20bc19688808003 0x1474119822f0072 0x3c0018001019a) (w 0x4400f817b000e 0x5400b80df0036 0x4c0078005005a 0x60028015003a)) (q (w 0x9c012801901bd 0xcd4014803f098a 0x342b3830d0372 0x4c00a86f90002) (w 0x116401680050006 0x24c29740018022 0x600480030002 0x600080d70011)))) (w 0x9e4000400384f6 0x400183908003 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h123 h125 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2576631 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1424,Z2678,Z4028⟩,⟨(R Z455 u77 77),(R u98 Z1730 98),(R Z2933 u185 185),Z4121⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2006 u111 111),Z3220,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1202,(R Z2271 u112 112),(R Z3909 u112 112),Z1202⟩⟩,⟨⟨(R u65 Z128 65),Z1444,(R u119 Z2727 119),Z4046⟩,⟨Z554,Z1789,Z2995,Z4150⟩,⟨(R u18 Z974 18),Z2093,(R u63 Z3242 63),(R u18 Z974 18)⟩,⟨Z1231,(R u109 Z2363 109),Z3929,Z1231⟩⟩,⟨⟨Z276,(R u93 Z1530 93),Z2787,Z4080⟩,⟨Z691,(R u98 Z1840 98),(R u63 Z3036 63),Z4167⟩,⟨(R u93 Z1058 93),(R u98 Z2161 98),Z3496,(R u93 Z1058 93)⟩,⟨(R u82 Z1325 82),(R (R Z2461 u16 16) u176 176),(R Z3952 u112 112),(R u82 Z1325 82)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z1630 u16 16) u160 160),(R u127 (R u119 Z2847 119) 127),Z4102⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1942 98),(R (R Z3120 u123 123) u128 128),(R (R u80 Z829 80) u112 112)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2224,Z3799,(R (R Z1151 u55 55) u151 151)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2594,Z4004,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1428,Z2690,Z4032⟩,⟨Z512,(R u98 Z1737 98),Z2947,(R Z4134 u112 112)⟩,⟨Z949,Z2020,(R (R Z3224 u125 125) u128 128),Z949⟩,⟨Z1214,(R u109 Z2307 109),Z3914,Z1214⟩⟩,⟨⟨Z184,(R (R u93 (R Z1494 u77 77) 93) u95 95),Z2736,Z4066⟩,⟨Z558,Z1795,Z3013,Z4155⟩,⟨(R u82 Z1000 82),(R u109 Z2103 109),(R u63 Z3265 63),(R u82 Z1000 82)⟩,⟨(R u93 Z1267 93),Z2375,Z3935,(R u93 Z1267 93)⟩⟩,⟨⟨(R Z296 u66 66),(R u93 Z1535 93),Z2794,(R Z4086 u112 112)⟩,⟨(R Z722 u77 77),(R Z1877 u45 45),Z3081,(R Z722 u77 77)⟩,⟨Z1072,(R Z2193 u171 171),Z3635,Z1072⟩,⟨(R u82 Z1332 82),Z2513,Z3958,(R u82 Z1332 82)⟩⟩,⟨⟨(R u79 Z346 79),(R u80 Z1646 80),(R u119 Z2855 119),Z4107⟩,⟨(R u82 (R u65 Z864 65) 82),Z1955,(R u63 Z3125 63),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,Z2233,Z3855,Z1156⟩,⟨Z1394,(R (R Z2620 u55 55) u179 179),Z4012,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1436,Z2694,Z4037⟩,⟨(R u79 Z543 79),(R u98 (R Z1745 u66 66) 98),(R (R Z2960 u123 123) u125 125),(R Z4138 u112 112)⟩,⟨Z960,Z2044,(R Z3228 u125 125),Z960⟩,⟨Z1223,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3918,Z1223⟩⟩,⟨⟨(R Z191 u66 66),(R (R (R u93 (R Z1499 u77 77) 93) u95 95) u125 125),Z2745,Z4072⟩,⟨(R u80 Z596 80),(R u34 Z1810 34),(R u63 Z3019 63),Z4159⟩,⟨(R u82 Z1010 82),(R u34 Z2131 34),(R u63 Z3269 63),(R u82 Z1010 82)⟩,⟨Z1277,(R u63 Z2399 63),Z3939,Z1277⟩⟩,⟨⟨Z310,Z1541,Z2804,Z4093⟩,⟨(R u80 (R u79 Z805 79) 80),(R u109 Z1892 109),(R Z3094 u188 188),(R u80 (R u79 Z805 79) 80)⟩,⟨(R u82 Z1108 82),Z2205,Z3644,(R u82 Z1108 82)⟩,⟨(R Z1364 u155 155),Z2539,Z3984,(R Z1364 u155 155)⟩⟩,⟨⟨Z402,(R u34 (R u1 Z1666 1) 34),(R u119 Z2889 119),Z4111⟩,⟨(R u82 Z902 82),(R (R Z1982 u55 55) u167 167),Z3183,(R u82 Z902 82)⟩,⟨Z1167,Z2247,Z3896,Z1167⟩,⟨Z1402,(R u119 Z2627 119),Z4019,Z1402⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1440,Z2700,Z4042⟩,⟨Z547,Z1768,Z2966,Z4144⟩,⟨Z965,Z2064,(R u63 Z3236 63),Z965⟩,⟨Z1227,Z2344,Z3925,Z1227⟩⟩,⟨⟨(R u65 Z232 65),Z1520,Z2767,Z4076⟩,⟨Z607,(R u98 Z1829 98),(R u63 Z3029 63),Z4163⟩,⟨Z1023,(R u98 Z2154 98),(R u63 Z3273 63),Z1023⟩,⟨(R u82 Z1316 82),(R (R Z2457 u16 16) u176 176),Z3946,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1571 63),(R u127 (R u119 Z2840 119) 127),Z4097⟩,⟨(R u80 (R u79 Z811 79) 80),Z1905,Z3113,(R u80 (R u79 Z811 79) 80)⟩,⟨(R u82 Z1119 82),(R (R Z2219 u111 111) u123 123),Z3756,(R u82 Z1119 82)⟩,⟨Z1370,(R u98 (R u82 Z2577 82) 98),Z3994,Z1370⟩⟩,⟨⟨(R u65 Z441 65),(R u98 (R u65 Z1692 65) 98),Z2897,Z4117⟩,⟨(R u82 Z909 82),(R u119 Z1996 119),(R Z3198 u190 190),(R u82 Z909 82)⟩,⟨Z1182,Z2258,Z3903,Z1182⟩,⟨Z1413,(R Z2644 u123 123),Z4023,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1425,Z2681,Z4029⟩,⟨(R Z509 u66 66),(R u98 Z1732 98),(R Z2934 u185 185),Z4122⟩,⟨Z917,Z2011,Z3221,Z917⟩,⟨Z1210,(R Z2272 u112 112),Z3911,Z1210⟩⟩,⟨⟨(R u65 Z129 65),Z1445,(R u119 Z2729 119),Z4047⟩,⟨(R u79 Z555 79),Z1790,Z2998,Z4152⟩,⟨(R u82 Z997 82),(R u109 Z2096 109),(R u63 Z3243 63),(R u82 Z997 82)⟩,⟨Z1235,(R u109 Z2364 109),(R Z3931 u112 112),Z1235⟩⟩,⟨⟨Z281,(R u93 Z1532 93),Z2788,Z4081⟩,⟨(R u80 Z709 80),(R u98 Z1841 98),(R u63 Z3037 63),(R u80 Z709 80)⟩,⟨(R u93 Z1063 93),(R u98 Z2163 98),Z3606,(R u93 Z1063 93)⟩,⟨(R u82 Z1328 82),Z2488,Z3954,(R u82 Z1328 82)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z1631 u16 16) u160 160),(R u127 (R u119 Z2849 119) 127),Z4103⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R Z3121 u123 123),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2228,Z3823,(R (R Z1153 u55 55) u151 151)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2615 u55 55) u179 179),Z4006,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1429,Z2691,Z4033⟩,⟨Z522,(R u98 Z1739 98),Z2948,(R Z4135 u112 112)⟩,⟨Z951,Z2021,(R (R Z3225 u125 125) u128 128),Z951⟩,⟨Z1216,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3915,Z1216⟩⟩,⟨⟨Z187,(R (R (R u93 Z1495 93) u95 95) u125 125),(R u119 Z2738 119),Z4067⟩,⟨Z562,Z1796,Z3015,Z4156⟩,⟨(R u82 Z1007 82),Z2106,(R u63 Z3266 63),(R u82 Z1007 82)⟩,⟨(R u93 Z1268 93),(R Z2381 u112 112),Z3936,(R u93 Z1268 93)⟩⟩,⟨⟨(R Z299 u66 66),(R u93 Z1536 93),Z2795,Z4090⟩,⟨(R u80 (R u79 Z755 79) 80),(R u109 Z1880 109),Z3087,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1076,(R Z2195 u171 171),Z3637,Z1076⟩,⟨Z1341,Z2525,Z3959,Z1341⟩⟩,⟨⟨Z349,(R u80 Z1649 80),Z2859,Z4108⟩,⟨(R u82 (R u65 Z866 65) 82),Z1958,(R u63 Z3126 63),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1158,Z2236,Z3866,Z1158⟩,⟨Z1397,(R u119 Z2621 119),Z4014,Z1397⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1437,Z2696,Z4038⟩,⟨(R u79 Z544 79),Z1746,(R (R Z2961 u123 123) u125 125),(R Z4139 u112 112)⟩,⟨Z961,Z2053,(R u63 Z3232 63),Z961⟩,⟨Z1224,Z2329,Z3921,Z1224⟩⟩,⟨⟨(R u1 Z207 1),Z1500,(R Z2751 u125 125),Z4073⟩,⟨(R u80 Z597 80),(R u98 Z1826 98),(R u63 Z3023 63),Z4160⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),(R u63 Z3270 63),(R u82 Z1011 82)⟩,⟨(R u93 Z1280 93),(R (R Z2404 u15 15) u45 45),Z3942,(R u93 Z1280 93)⟩⟩,⟨⟨(R u79 Z328 79),Z1552,Z2805,Z4094⟩,⟨(R u80 (R u79 Z806 79) 80),(R u109 Z1893 109),(R Z3096 u188 188),(R u80 (R u79 Z806 79) 80)⟩,⟨(R u82 Z1109 82),Z2211,Z3665,(R u82 Z1109 82)⟩,⟨(R Z1366 u155 155),(R u34 (R u18 Z2551 18) 34),Z3988,(R Z1366 u155 155)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 (R u1 Z1668 1) 34),(R u119 Z2891 119),Z4112⟩,⟨(R u82 Z903 82),(R (R Z1983 u55 55) u167 167),Z3184,(R u82 Z903 82)⟩,⟨(R u119 Z1168 119),Z2252,Z3899,(R u119 Z1168 119)⟩,⟨Z1404,(R u119 Z2632 119),Z4020,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1441,Z2719,Z4043⟩,⟨Z548,Z1777,Z2989,Z4146⟩,⟨Z966,(R Z2086 u45 45),(R u63 Z3237 63),Z966⟩,⟨Z1228,Z2345,Z3926,Z1228⟩⟩,⟨⟨(R u65 Z233 65),(R u93 Z1527 93),Z2768,Z4077⟩,⟨(R u80 Z610 80),(R u98 Z1836 98),(R u63 Z3030 63),Z4164⟩,⟨(R u93 Z1051 93),(R u98 Z2157 98),(R u63 Z3274 63),(R u93 Z1051 93)⟩,⟨(R u82 Z1319 82),(R (R Z2458 u16 16) u176 176),Z3948,(R u82 Z1319 82)⟩⟩,⟨⟨Z332,(R (R Z1574 u15 15) u29 29),(R u127 (R u119 Z2841 119) 127),Z4098⟩,⟨(R u80 Z814 80),(R u98 Z1932 98),Z3117,(R u80 Z814 80)⟩,⟨(R u82 Z1120 82),(R (R Z2221 u111 111) u123 123),Z3757,(R u82 Z1120 82)⟩,⟨Z1375,(R u98 (R u82 Z2583 82) 98),Z3996,Z1375⟩⟩,⟨⟨(R u65 Z446 65),(R u98 (R u65 Z1694 65) 98),(R Z2911 u128 128),Z4118⟩,⟨(R u82 Z910 82),Z1997,(R Z3199 u190 190),(R u82 Z910 82)⟩,⟨Z1190,Z2259,Z3905,Z1190⟩,⟨Z1414,Z2647,(R Z4025 u112 112),Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1426,Z2682,Z4030⟩,⟨(R Z510 u66 66),(R u98 Z1735 98),(R Z2935 u185 185),Z4123⟩,⟨Z935,Z2016,Z3222,Z935⟩,⟨Z1211,(R Z2274 u112 112),Z3912,Z1211⟩⟩,⟨⟨(R u65 Z130 65),Z1446,(R u119 Z2730 119),Z4048⟩,⟨(R u79 Z556 79),Z1792,Z3003,Z4153⟩,⟨(R u82 Z998 82),(R u109 Z2097 109),(R u63 Z3246 63),(R u82 Z998 82)⟩,⟨(R u93 Z1262 93),(R u109 Z2365 109),Z3933,(R u93 Z1262 93)⟩⟩,⟨⟨Z288,(R u93 Z1533 93),Z2789,Z4082⟩,⟨(R u80 Z713 80),Z1850,Z3042,(R u80 Z713 80)⟩,⟨(R u93 Z1064 93),Z2170,Z3632,(R u93 Z1064 93)⟩,⟨(R u82 Z1329 82),Z2499,Z3956,(R u82 Z1329 82)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1632 u16 16) u160 160),(R u127 (R u119 Z2850 119) 127),(R Z4105 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1948 98),(R (R Z3122 u123 123) u128 128),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2229,Z3848,(R (R Z1154 u55 55) u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2616 u55 55) u179 179),Z4008,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1430,Z2692,Z4035⟩,⟨(R u79 Z539 79),(R u98 Z1740 98),Z2958,(R Z4136 u112 112)⟩,⟨Z952,Z2025,(R (R Z3226 u125 125) u128 128),Z952⟩,⟨Z1217,(R (R (R u109 (R Z2325 u77 77) 109) u111 111) u125 125),Z3916,Z1217⟩⟩,⟨⟨(R Z188 u66 66),(R (R (R u93 (R Z1496 u77 77) 93) u95 95) u125 125),(R u119 Z2739 119),Z4068⟩,⟨Z565,Z1798,Z3016,Z4157⟩,⟨(R u82 Z1008 82),(R u109 Z2109 109),(R u63 Z3267 63),(R u82 Z1008 82)⟩,⟨(R u93 Z1273 93),(R u63 Z2388 63),Z3937,(R u93 Z1273 93)⟩⟩,⟨⟨Z300,Z1539,Z2799,Z4091⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u109 Z1886 109),(R Z3092 u188 188),(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),(R Z2196 u171 171),Z3639,(R u82 Z1103 82)⟩,⟨Z1350,Z2537,Z3981,Z1350⟩⟩,⟨⟨Z353,(R (R Z1654 u95 95) u128 128),(R u119 Z2886 119),Z4109⟩,⟨(R u18 (R Z900 u2 2) 18),Z1959,(R u63 Z3135 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u119 Z1159 119),Z2241,Z3868,(R u119 Z1159 119)⟩,⟨Z1400,Z2623,Z4016,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1438,Z2697,Z4039⟩,⟨(R u79 Z545 79),Z1751,(R (R Z2964 u123 123) u125 125),(R Z4140 u112 112)⟩,⟨Z963,Z2056,(R u63 Z3233 63),Z963⟩,⟨Z1225,Z2341,Z3922,Z1225⟩⟩,⟨⟨(R u65 Z226 65),Z1516,Z2753,Z4074⟩,⟨(R u80 Z598 80),(R u98 Z1827 98),(R u63 Z3024 63),Z4161⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),(R u63 Z3271 63),(R u82 Z1012 82)⟩,⟨Z1285,Z2446,Z3943,Z1285⟩⟩,⟨⟨Z329,(R u63 Z1560 63),(R u127 (R u119 Z2834 119) 127),Z4095⟩,⟨(R u80 (R u79 Z808 79) 80),(R u109 Z1898 109),Z3111,(R u80 (R u79 Z808 79) 80)⟩,⟨(R u82 Z1113 82),(R (R Z2217 u111 111) u123 123),Z3703,(R u82 Z1113 82)⟩,⟨(R Z1367 u155 155),(R u34 (R u18 Z2560 18) 34),Z3992,(R Z1367 u155 155)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 (R u1 Z1669 1) 34),(R u119 Z2892 119),Z4113⟩,⟨(R u82 Z906 82),(R (R Z1984 u55 55) u167 167),Z3187,(R u82 Z906 82)⟩,⟨(R u119 Z1171 119),Z2253,Z3900,(R u119 Z1171 119)⟩,⟨Z1406,(R u119 Z2633 119),Z4021,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1442,(R (R Z2721 u55 55) u181 181),Z4044⟩,⟨(R u79 Z550 79),Z1780,Z2992,Z4147⟩,⟨Z967,(R Z2089 u45 45),(R u63 Z3239 63),Z967⟩,⟨Z1229,(R u109 Z2361 109),Z3927,Z1229⟩⟩,⟨⟨(R u65 Z239 65),(R u93 Z1528 93),Z2781,Z4078⟩,⟨Z615,(R u98 Z1837 98),(R u63 Z3031 63),Z4165⟩,⟨Z1052,(R u98 Z2158 98),Z3328,Z1052⟩,⟨(R u82 Z1322 82),(R (R Z2459 u16 16) u176 176),Z3949,(R u82 Z1322 82)⟩⟩,⟨⟨(R u79 Z334 79),Z1606,(R u127 (R u119 Z2843 119) 127),Z4099⟩,⟨(R u80 Z817 80),(R u98 Z1936 98),(R (R Z3118 u123 123) u128 128),(R u80 Z817 80)⟩,⟨Z1129,(R (R Z2222 u111 111) u123 123),Z3765,Z1129⟩,⟨Z1381,(R u98 (R u82 Z2586 82) 98),(R Z3999 u112 112),Z1381⟩⟩,⟨⟨(R u65 Z447 65),(R u98 (R u65 Z1695 65) 98),Z2912,Z4119⟩,⟨(R u82 Z912 82),(R u119 Z2000 119),(R Z3200 u190 190),(R u82 Z912 82)⟩,⟨Z1191,Z2265,Z3906,Z1191⟩,⟨Z1421,Z2652,Z4026,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1427,Z2683,Z4031⟩,⟨(R Z511 u66 66),(R u98 Z1736 98),(R Z2938 u185 185),(R Z4133 u112 112)⟩,⟨Z948,Z2019,Z3223,Z948⟩,⟨Z1213,(R Z2275 u112 112),Z3913,Z1213⟩⟩,⟨⟨Z139,(R u93 Z1478 93),Z2733,Z4049⟩,⟨(R u79 Z557 79),Z1794,Z3004,Z4154⟩,⟨(R u82 Z999 82),(R u109 Z2102 109),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u82 Z999 82)⟩,⟨Z1265,Z2374,Z3934,Z1265⟩⟩,⟨⟨Z293,(R u93 Z1534 93),Z2793,(R Z4085 u112 112)⟩,⟨Z716,Z1852,Z3071,Z716⟩,⟨(R u93 Z1069 93),(R Z2191 u171 171),Z3633,(R u93 Z1069 93)⟩,⟨(R u82 Z1331 82),Z2512,Z3957,(R u82 Z1331 82)⟩⟩,⟨⟨(R u79 Z344 79),(R u80 Z1644 80),(R u127 (R u119 Z2852 119) 127),Z4106⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1949 98),(R Z3123 u128 128),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2230,Z3854,(R (R Z1155 u55 55) u151 151)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2619 u55 55) u179 179),Z4010,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1433,Z2693,Z4036⟩,⟨Z541,(R u98 Z1742 98),(R (R Z2959 u123 123) u125 125),(R Z4137 u112 112)⟩,⟨Z953,Z2031,(R (R Z3227 u125 125) u128 128),Z953⟩,⟨Z1222,(R (R (R u109 (R Z2326 u77 77) 109) u111 111) u125 125),Z3917,Z1222⟩⟩,⟨⟨(R Z189 u66 66),(R (R (R u93 (R Z1497 u77 77) 93) u95 95) u125 125),(R u119 Z2742 119),(R Z4070 u112 112)⟩,⟨(R u80 Z592 80),Z1799,Z3017,Z4158⟩,⟨(R u82 Z1009 82),Z2114,(R u63 Z3268 63),(R u82 Z1009 82)⟩,⟨(R u93 Z1274 93),(R u63 Z2390 63),Z3938,(R u93 Z1274 93)⟩⟩,⟨⟨Z306,Z1540,Z2802,Z4092⟩,⟨(R u80 (R u79 Z804 79) 80),(R u109 Z1887 109),(R Z3093 u188 188),(R u80 (R u79 Z804 79) 80)⟩,⟨(R u82 Z1107 82),Z2200,Z3641,(R u82 Z1107 82)⟩,⟨(R Z1363 u155 155),Z2538,Z3982,(R Z1363 u155 155)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R u34 (R u1 Z1663 1) 34),(R u119 Z2888 119),Z4110⟩,⟨(R u82 Z901 82),(R (R Z1979 u55 55) u167 167),Z3177,(R u82 Z901 82)⟩,⟨(R u119 Z1162 119),Z2242,Z3895,(R u119 Z1162 119)⟩,⟨Z1401,(R u119 Z2626 119),Z4017,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1439,Z2699,(R Z4041 u112 112)⟩,⟨Z546,Z1763,Z2965,Z4142⟩,⟨Z964,(R Z2059 u112 112),(R u63 Z3235 63),Z964⟩,⟨Z1226,Z2343,Z3923,Z1226⟩⟩,⟨⟨(R u65 Z227 65),Z1519,Z2755,Z4075⟩,⟨(R u80 Z604 80),(R u98 Z1828 98),(R u63 Z3025 63),Z4162⟩,⟨Z1021,(R u98 Z2151 98),(R u63 Z3272 63),Z1021⟩,⟨(R u18 Z1306 18),(R Z2456 u176 176),Z3944,(R u18 Z1306 18)⟩⟩,⟨⟨Z330,(R u63 Z1562 63),(R u127 (R u119 Z2837 119) 127),Z4096⟩,⟨(R u80 (R u79 Z809 79) 80),Z1901,Z3112,(R u80 (R u79 Z809 79) 80)⟩,⟨(R u82 Z1115 82),(R Z2218 u111 111),Z3726,(R u82 Z1115 82)⟩,⟨Z1369,(R u34 (R u18 Z2561 18) 34),Z3993,Z1369⟩⟩,⟨⟨(R u65 Z440 65),(R u98 (R u65 Z1689 65) 98),(R u119 Z2895 119),(R Z4115 u112 112)⟩,⟨(R u82 Z907 82),Z1988,Z3194,(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),Z2257,Z3901,(R Z1176 u95 95)⟩,⟨Z1411,(R u119 Z2639 119),Z4022,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1443,(R (R Z2722 u55 55) u181 181),Z4045⟩,⟨(R u79 Z551 79),Z1781,Z2994,Z4148⟩,⟨Z969,(R u109 Z2091 109),(R u63 Z3240 63),Z969⟩,⟨Z1230,(R u109 Z2362 109),Z3928,Z1230⟩⟩,⟨⟨(R Z244 u77 77),(R u93 Z1529 93),Z2782,Z4079⟩,⟨Z671,(R u98 Z1839 98),(R u63 Z3035 63),Z4166⟩,⟨(R u93 Z1057 93),(R u98 Z2160 98),Z3488,(R u93 Z1057 93)⟩,⟨(R u82 Z1323 82),(R (R Z2460 u16 16) u176 176),Z3950,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z1629 u16 16) u160 160),(R u127 (R u119 Z2846 119) 127),Z4100⟩,⟨(R u80 Z820 80),(R u98 Z1937 98),(R (R Z3119 u123 123) u128 128),(R u80 Z820 80)⟩,⟨Z1140,Z2223,Z3773,Z1140⟩,⟨(R Z1388 u95 95),(R u98 (R u82 Z2587 82) 98),(R Z4000 u112 112),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z452 65),(R u34 (R Z1729 u2 2) 34),Z2932,Z4120⟩,⟨(R u82 Z914 82),(R u119 Z2003 119),(R Z3201 u190 190),(R u82 Z914 82)⟩,⟨Z1192,Z2269,Z3907,Z1192⟩,⟨Z1423,Z2673,Z4027,Z1423⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
