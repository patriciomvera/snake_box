import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2577435 : Store4 := (node (node (node (node (node (lf 90119) (lf 132503030849705) (lf 1892455) (lf 16644333688)) (node (lf 14161191059) (lf 66524279136309) (lf 132506990739632) (lf 16644595832)) (node (lf 253978) (lf 680003) (lf 3326251) (lf 253978)) (node (lf 7046832169) (lf 7583948817) (lf 10201374744) (lf 7046832169))) (node (node (lf 1237127) (lf 11289650596080848748562) (lf 13282196222757368004648) (lf 105565330604086)) (node (lf 30238650327059) (lf 106115288719513) (lf 7852679253) (lf 15436914790)) (node (lf 105563586494608) (lf 56630151012359) (lf 3211591) (lf 105563586494608)) (node (lf 102815948431499) (lf 1089987672217763986) (lf 117658213859356) (lf 102815948431499))) (node (node (lf 112710479093899) (lf 4094107701) (lf 58830516477995) (lf 1523813)) (node (lf 100615985488019) (lf 12685107379) (lf 16712106168) (lf 133057014022256)) (node (lf 1482921) (lf 15638012103) (lf 3342709) (lf 1482921)) (node (lf 11879686285) (lf 14430126230) (lf 117658348077086) (lf 11879686285))) (node (node (lf 13892968583) (lf 30239992635415) (lf 110016382146554406048989228) (lf 133053792796736)) (node (lf 17044376608779) (lf 103916399665309) (lf 3227907) (lf 17044376608779)) (node (lf 127005338443943) (lf 1679437) (lf 126453501706256) (lf 127005338443943)) (node (lf 35737416622125) (lf 14832795852) (lf 1597475) (lf 35737416622125)))) (node (node (node (lf 1335431) (lf 106114751766673) (lf 56631426072614) (lf 11677491246)) (node (lf 14161240211) (lf 66524279136297) (lf 63779392733234) (lf 128656685744206)) (node (lf 10671595673) (lf 1728707) (lf 3277107) (lf 10671595673)) (node (lf 15637749927) (lf 925713) (lf 131951596797976) (lf 15637749927))) (node (node (lf 13355901063) (lf 133602945179827) (lf 132506789404841) (lf 12214640694)) (node (lf 47830836371463) (lf 136901614297241) (lf 136905641320629) (lf 16108003440)) (node (lf 417827) (lf 12027736550504384708614) (lf 3162451) (lf 417827)) (node (lf 8633913990596238000266) (lf 7852433491) (lf 131951865233436) (lf 8633913990596238000266))) (node (node (lf 13892722827) (lf 12416622771) (lf 58830449360938) (lf 16107651184)) (node (lf 118208171532423) (lf 12550758555) (lf 1990891) (lf 118208171532423)) (node (lf 1876149) (lf 1663051) (lf 83572547584016) (lf 1876149)) (node (lf 1433647) (lf 991319) (lf 128653464518686) (lf 1433647))) (node (node (lf 927837190414745734) (lf 30239925518358) (lf 1080994218402152652) (lf 14362894422)) (node (lf 10404098780955983101962) (lf 851282596235411612) (lf 3326211) (lf 10404098780955983101962)) (node (lf 127005875364007) (lf 630797) (lf 136349106503696) (lf 127005875364007)) (node (lf 62126769446959) (lf 106993846205060452603936802) (lf 14362001443) (lf 62126769446959)))) (node (node (node (lf 1597579) (lf 132504104607913) (lf 127558852591782) (lf 11677769774)) (node (lf 99516071190675) (lf 35737953443865) (lf 16443662547) (lf 14362124374)) (node (lf 12953313433) (lf 1679561) (lf 3326269) (lf 12953313433)) (node (lf 15637749897) (lf 7718232147) (lf 10469269532) (lf 15637749897))) (node (node (lf 2885902347) (lf 133602945163411) (lf 136904835670185) (lf 131953610063926)) (node (lf 100615582834835) (lf 106115288604825) (lf 2039929) (lf 16644874360)) (node (lf 1466531) (lf 127008023060679) (lf 3309923) (lf 1466531)) (node (lf 7315234859) (lf 16443482325) (lf 10940039198) (lf 7315234859))) (node (node (lf 11745353873) (lf 16443187381) (lf 15772442795) (lf 13087801408)) (node (lf 7895918115861830975622) (lf 4362575925) (lf 7852630077) (lf 7895918115861830975622)) (node (lf 56628003282983) (lf 5302214667) (lf 95667175669776) (lf 56628003282983)) (node (lf 3221610534) (lf 696345) (lf 11677319203) (lf 3221610534))) (node (node (lf 1812127763) (lf 100617327796375) (lf 7584161841) (lf 15436636262)) (node (lf 102815008776339) (lf 4362567728) (lf 3195173) (lf 102815008776339)) (node (lf 8486285992611741450374) (lf 15906611405) (lf 10939990040) (lf 8486285992611741450374)) (node (lf 35737416572945) (lf 827491) (lf 15436374118) (lf 35737416572945)))) (node (node (node (lf 1105927) (lf 8855234388183685070992) (lf 62129454243881) (lf 131953073193006)) (node (lf 17044108140551) (lf 106115288719541) (lf 1099011914909499570) (lf 131955757547606)) (node (lf 12953297041) (lf 1876173) (lf 3227973) (lf 12953297041)) (node (lf 10994466657705893576714) (lf 118211795902611) (lf 12483526684) (lf 10994466657705893576714))) (node (node (lf 1269899) (lf 1482805) (lf 1925227) (lf 1523779)) (node (lf 118208171548823) (lf 7084382990303170461848) (lf 8121032761) (lf 136354877866086)) (node (lf 1384611) (lf 127008023044231) (lf 3342697) (lf 1384611)) (node (lf 7315365933) (lf 5839151127) (lf 105563719991326) (lf 7315365933))) (node (node (lf 13892837515) (lf 1499191) (lf 7315742797) (lf 15369502784)) (node (lf 12416393353) (lf 11658630518499183001628) (lf 884796) (lf 12416393353)) (node (lf 56628003266567) (lf 129206509478091) (lf 13087408144) (lf 56628003266567)) (node (lf 11879702695) (lf 671818) (lf 1523747) (lf 11879702695))) (node (node (lf 5570256915) (lf 101167352037526) (lf 132506990739632) (lf 16107724912)) (node (lf 32987295203340) (lf 12953526449) (lf 3162407) (lf 32987295203340)) (node (lf 3288670247) (lf 13893189830) (lf 105563317338136) (lf 3288670247)) (node (lf 106114751783085) (lf 1876195) (lf 16107462768) (lf 106114751783085))))) (node (node (node (node (lf 9518817198302440800262) (lf 106114751783057) (lf 57181517660230) (lf 100067235512366)) (node (lf 10403111059) (lf 35737953558569) (lf 1990771) (lf 117661569302606)) (node (lf 253974) (lf 811075) (lf 3178801) (lf 253974)) (node (lf 7046897705) (lf 925773) (lf 15369175064) (lf 7046897705))) (node (node (lf 1368199) (lf 11289920812058490978322) (lf 13282196226605860028456) (lf 13087719478)) (node (lf 47830836371475) (lf 136902151184567) (lf 7852679221) (lf 15704342629)) (node (lf 1335331) (lf 56630687883271) (lf 3162443) (lf 1335331)) (node (lf 102816082649227) (lf 1089988771729391762) (lf 10469810204) (lf 102816082649227))) (node (node (lf 918820095555379338) (lf 3825639445) (lf 59380809351242) (lf 1876154)) (node (lf 118208171532435) (lf 12685107371) (lf 136905574121656) (lf 136355548954736)) (node (lf 1876137) (lf 13490512009) (lf 3252619) (lf 1876137)) (node (lf 15906250925) (lf 14430027926) (lf 10604027934) (lf 15906250925))) (node (node (lf 13892968607) (lf 30790016974886) (lf 132507057873101) (lf 136352327729216)) (node (lf 2080612379) (lf 103916399599773) (lf 3260675) (lf 2080612379)) (node (lf 100616656707719) (lf 630859) (lf 128652524994576) (lf 100616656707719)) (node (lf 26941189365777) (lf 14832795804) (lf 1597603) (lf 26941189365777)))) (node (node (node (lf 1597575) (lf 132504104607917) (lf 128108608413863) (lf 13087653934)) (node (lf 14161436819) (lf 66524279136281) (lf 63779392602162) (lf 131955220676686)) (node (lf 10671595665) (lf 1859779) (lf 3309875) (lf 10671595665)) (node (lf 12416589993) (lf 1513271052682756112) (lf 133051108442136) (lf 12416589993))) (node (node (lf 13356032135) (lf 102816485367955) (lf 136904835915945) (lf 15369420854)) (node (lf 47832447049751) (lf 106115288703129) (lf 136905641074869) (lf 16241279077)) (node (lf 811043) (lf 118211393167559) (lf 3277139) (lf 811043)) (node (lf 1417261) (lf 958549) (lf 133051376877596) (lf 1417261))) (node (node (lf 10671497351) (lf 12685058227) (lf 15906726115) (lf 16241868914)) (node (lf 118209782210711) (lf 846779546229620890) (lf 1990843) (lf 118209782210711)) (node (lf 1026919682631073954) (lf 5302231115) (lf 85771570872336) (lf 1026919682631073954)) (node (lf 26941189349415) (lf 712729) (lf 131951999451166) (lf 26941189349415))) (node (node (lf 1187977) (lf 101717107957927) (lf 1080994218402152620) (lf 1597541)) (node (lf 102815008792731) (lf 1581121) (lf 3350935) (lf 102815008792731)) (node (lf 127005338427527) (lf 14832738507) (lf 85772107743256) (lf 127005338427527)) (node (lf 62125695688721) (lf 8634112179769926238370) (lf 14362632278) (lf 62125695688721)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 127008761233574) (lf 15369355310)) (node (lf 99516339626131) (lf 66524816023593) (lf 16443662515) (lf 15369683030)) (node (lf 12953313425) (lf 1745097) (lf 3350935) (lf 12953313425)) (node (lf 1400875) (lf 7718199315) (lf 10940022812) (lf 1400875))) (node (node (lf 5033385995) (lf 6863008549520194945170) (lf 8855486620552901755048) (lf 133053121708086)) (node (lf 118207768879251) (lf 136902151184553) (lf 8121131113) (lf 128658296356966)) (node (lf 1859747) (lf 127008023109831) (lf 3178857) (lf 1859747)) (node (lf 4094042157) (lf 16443416725) (lf 95668115193886) (lf 4094042157))) (node (node (lf 13892837521) (lf 16443220149) (lf 1062978719843958954) (lf 113262583201856)) (node (lf 7896026205551422750854) (lf 35738221912093) (lf 950380) (lf 7896026205551422750854)) (node (lf 56628540153895) (lf 58829174300683) (lf 100065222246416) (lf 56628540153895)) (node (lf 3154460710) (lf 991257) (lf 11678277678) (lf 3154460710))) (node (node (lf 3422740499) (lf 828762948696850582) (lf 62129655578672) (lf 15704342595)) (node (lf 102815008776331) (lf 4362534960) (lf 3260709) (lf 102815008776331)) (node (lf 8486322021408760414342) (lf 15906480269) (lf 95667712540696) (lf 8486322021408760414342)) (node (lf 62126769446953) (lf 860261) (lf 15704342563) (lf 62126769446953)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 66527500754985) (lf 133052584837166)) (node (lf 30238650343447) (lf 101717107974297) (lf 2007157) (lf 133055269191766)) (node (lf 12953264273) (lf 1026937276964864194) (lf 3293509) (lf 12953264273)) (node (lf 10994736873683535806474) (lf 133604958691475) (lf 10469531676) (lf 10994736873683535806474))) (node (node (lf 1400971) (lf 3825639475) (lf 59930565173323) (lf 1597626)) (node (lf 100615582834823) (lf 9150449853405433594024) (lf 66528238960696) (lf 131957099724906)) (node (lf 1417379) (lf 7896134315035445444742) (lf 3309933) (lf 1417379)) (node (lf 11879686315) (lf 47834259308566) (lf 10603749406) (lf 11879686315))) (node (node (lf 13892968587) (lf 31339772796967) (lf 7315742765) (lf 126456722931776)) (node (lf 828746454143238280) (lf 106115557187765) (lf 3162371) (lf 828746454143238280)) (node (lf 56628540137479) (lf 113813212455051) (lf 113259361976336) (lf 56628540137479)) (node (lf 11745452199) (lf 671770) (lf 1523875) (lf 11745452199))) (node (node (lf 5570453523) (lf 100617260679318) (lf 132506990739632) (lf 16241279043)) (node (lf 8117414155484147122316) (lf 106115490054320) (lf 3162411) (lf 8117414155484147122316)) (node (lf 3825541159) (lf 647245) (lf 13087473688) (lf 3825541159)) (node (lf 97318524526737) (lf 1908965) (lf 16241279011) (lf 97318524526737))))) (node (node (node (node (lf 1138823) (lf 132504104607919) (lf 57181517660198) (lf 12483674158)) (node (lf 12013723795) (lf 35737953558553) (lf 64329148555347) (lf 13825253454)) (node (lf 1302683) (lf 1630403) (lf 3211569) (lf 1302683)) (node (lf 11879653543) (lf 630801) (lf 126454038577176) (lf 11879653543))) (node (node (lf 1630343) (lf 102816619602099) (lf 136905372803303) (lf 113261912113206)) (node (lf 47832446984211) (lf 101717107875993) (lf 112434528969722038816768052) (lf 15705350250)) (node (lf 319523) (lf 12027664488512300269574) (lf 3342667) (lf 319523)) (node (lf 129205167055019) (lf 1744981) (lf 126454307012636) (lf 129205167055019))) (node (node (lf 10671497355) (lf 7852204085) (lf 59380809351210) (lf 15436562534)) (node (lf 118209782145171) (lf 12550824107) (lf 16712007864) (lf 136355683172466)) (node (lf 1482925) (lf 15638012041) (lf 3187075) (lf 1482925)) (node (lf 15906349229) (lf 118211594469526) (lf 15369224222) (lf 15906349229))) (node (node (lf 783713206245867654) (lf 30790016974870) (lf 132507057873069) (lf 13826023502)) (node (lf 2080595987) (lf 106115557138589) (lf 3285391) (lf 2080595987)) (node (lf 127005875314855) (lf 7315497035) (lf 131951059927056) (lf 127005875314855)) (node (lf 35737416622121) (lf 14832730268) (lf 13825064995) (lf 35737416622121)))) (node (node (node (lf 1204363) (lf 132503030833297) (lf 127558852821190) (lf 113261375242286)) (node (lf 7748434236364146507923) (lf 35737953542169) (lf 63228495937586) (lf 133054732320846)) (node (lf 12953313437) (lf 1459221260487196738) (lf 3326259) (lf 12953313437)) (node (lf 15637815465) (lf 1728595) (lf 136349643374616) (lf 15637815465))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 136905372803273) (lf 126456051843126)) (node (lf 47832446984199) (lf 136902151184565) (lf 1117027414004498612) (lf 16242221170)) (node (lf 1368227) (lf 127007486189767) (lf 3211609) (lf 1368227)) (node (lf 3288703019) (lf 696341) (lf 136349911810076) (lf 3288703019))) (node (node (lf 11745239175) (lf 16443154611) (lf 15906726091) (lf 16644522104)) (node (lf 118209782145159) (lf 1548349) (lf 1925307) (lf 118209782145159)) (node (lf 1368103) (lf 7181279307) (lf 86871082516496) (lf 1368103)) (node (lf 26391433527334) (lf 8120885273) (lf 133051511095326) (lf 26391433527334))) (node (node (lf 1450129) (lf 101717107957911) (lf 1067481769849749676) (lf 1876163)) (node (lf 102814874558611) (lf 35738222010417) (lf 3244315) (lf 102814874558611)) (node (lf 127005875298439) (lf 15906480331) (lf 86871619387416) (lf 127005875298439)) (node (lf 35737416605713) (lf 8929260084949279064226) (lf 1335397) (lf 35737416605713)))) (node (node (node (lf 1597587) (lf 132504104607889) (lf 1908841) (lf 126455514972206)) (node (lf 1237015) (lf 66524816023577) (lf 16309313715) (lf 126458199326806)) (node (lf 10537345169) (lf 1876169) (lf 3178821) (lf 10537345169)) (node (lf 58827026571307) (lf 102158438002440724053245970) (lf 95667980976156) (lf 58827026571307))) (node (node (lf 5033517067) (lf 8929043885775664726162) (lf 9150634525732254580904) (lf 136351656640566)) (node (lf 87421443301511) (lf 136902151184537) (lf 66528306077753) (lf 131956831289446)) (node (lf 827445) (lf 118211393151111) (lf 3211625) (lf 827445)) (node (lf 3288702989) (lf 1098999269653364884) (lf 100066161770526) (lf 3288702989))) (node (node (lf 13892968593) (lf 16443154581) (lf 1941613) (lf 117660629778496)) (node (lf 1253401) (lf 4362575917) (lf 7785513020) (lf 1253401)) (node (lf 30239724199943) (lf 7181262859) (lf 12483428368) (lf 30239724199943)) (node (lf 97318524510375) (lf 1549304248285167640) (lf 12214255651) (lf 97318524510375))) (node (node (lf 5570224147) (lf 101167352135846) (lf 132507057856689) (lf 15705071722)) (node (lf 1286173) (lf 12953559225) (lf 3309861) (lf 1286173)) (node (lf 8486322024707295297670) (lf 1695823) (lf 100065759117336) (lf 8486322024707295297670)) (node (lf 62126769446929) (lf 893029) (lf 15704809578) (lf 62126769446929)))) (node (node (node (lf 4764917767) (lf 63225610018867) (lf 66528037642281) (lf 136351119769646)) (node (lf 47830836387863) (lf 136901614297269) (lf 8121131123) (lf 136353804124246)) (node (lf 86871888822416) (lf 1630279) (lf 3342661) (lf 86871888822416)) (node (lf 102816082665643) (lf 133605092909203) (lf 13087506460) (lf 102816082665643))) (node (node (lf 1663115) (lf 4094074931) (lf 59930565173291) (lf 13825949774)) (node (lf 118207768879239) (lf 9150418326558640242840) (lf 16712106216) (lf 133056611369066)) (node (lf 1482915) (lf 8486430125394151096454) (lf 3285391) (lf 1482915)) (node (lf 15906218155) (lf 118211661586583) (lf 13087522846) (lf 15906218155))) (node (node (lf 11745353863) (lf 31339772796951) (lf 7584194637) (lf 128655746220096)) (node (lf 1269787) (lf 106115557187757) (lf 3187075) (lf 1269787)) (node (lf 88859811120682653817520134) (lf 129206509461643) (lf 117657408552976) (lf 88859811120682653817520134)) (node (lf 96768768688294) (lf 606234) (lf 12885426211) (lf 96768768688294))) (node (node (lf 10134659219) (lf 1515577) (lf 16175169712) (lf 16241942642)) (node (lf 1302559) (lf 581699) (lf 3244331) (lf 1302559)) (node (lf 7046766631) (lf 925775) (lf 113259898847256) (lf 7046766631)) (node (lf 132503030849709) (lf 1941733) (lf 16241680498) (lf 132503030849709))))) (node (node (node (node (lf 1204359) (lf 132503030849681) (lf 57181517430822) (lf 105564793733166)) (node (lf 14161207443) (lf 66524816023607) (lf 63779392733266) (lf 126457662455886)) (node (lf 1302679) (lf 1663171) (lf 3162419) (lf 1302679)) (node (lf 12416524455) (lf 7583932433) (lf 128653061865496) (lf 12416524455))) (node (node (lf 11208417415) (lf 100617462112403) (lf 132506789404873) (lf 117659958689846)) (node (lf 30238650327047) (lf 136901614297257) (lf 136905641320661) (lf 16107044965)) (node (lf 352291) (lf 12027736546106338197510) (lf 3260753) (lf 352291)) (node (lf 8633859947400709554314) (lf 696403) (lf 128653330300956) (lf 8633859947400709554314))) (node (node (lf 11745239179) (lf 7852236853) (lf 59380809154602) (lf 15704997994)) (node (lf 100615985488007) (lf 12550824091) (lf 136905574121656) (lf 100615985488007)) (node (lf 1876141) (lf 127556839325832) (lf 3219847) (lf 1876141)) (node (lf 8707709976289488486540) (lf 712789) (lf 126454441230366) (lf 8707709976289488486540))) (node (node (lf 927828394321723526) (lf 30790016876566) (lf 132507057627309) (lf 14362001475)) (node (lf 2080595979) (lf 106115557073053) (lf 3293443) (lf 2080595979)) (node (lf 100617059360903) (lf 893005) (lf 133050571571216) (lf 100617059360903)) (node (lf 35737416622097) (lf 63229100089443) (lf 13825761358) (lf 35737416622097)))) (node (node (node (lf 1335435) (lf 106114751733905) (lf 127558852821158) (lf 117659421818926)) (node (lf 86321931657363) (lf 66524816023605) (lf 16443662563) (lf 136353267253326)) (node (lf 10671562897) (lf 1679555) (lf 3211577) (lf 10671562897)) (node (lf 15637881001) (lf 7718215763) (lf 86871887822876) (lf 15637881001))) (node (node (lf 1138699) (lf 133603213631667) (lf 136905372803241) (lf 128655075131446)) (node (lf 87421443301523) (lf 136901614280857) (lf 1103514964915290292) (lf 16643981413)) (node (lf 1400995) (lf 113812943986823) (lf 3318163) (lf 1400995)) (node (lf 4094009387) (lf 16443416787) (lf 10603487262) (lf 4094009387))) (node (node (lf 13892722823) (lf 12685090997) (lf 15906726059) (lf 12885450816)) (node (lf 6715326495144419672198) (lf 35738221977629) (lf 16242262202) (lf 6715326495144419672198)) (node (lf 30239724216359) (lf 7181295691) (lf 10939924496) (lf 30239724216359)) (node (lf 3221610538) (lf 991317) (lf 136350046027806) (lf 3221610538))) (node (node (lf 1204243) (lf 101717107859607) (lf 1974385) (lf 15435874371)) (node (lf 102814874558603) (lf 4362567736) (lf 3178789) (lf 102814874558603)) (node (lf 6715398561535624495238) (lf 13758980237) (lf 10200834072) (lf 6715398561535624495238)) (node (lf 62126769446957) (lf 8929278099347788546210) (lf 15435874339) (lf 62126769446957)))) (node (node (node (lf 873787397950750854) (lf 7084346957107568115856) (lf 66528037642343) (lf 128654538260526)) (node (lf 17044108140563) (lf 94300641405253634983526424) (lf 16309182643) (lf 128657222615126)) (node (lf 12953297049) (lf 1745101) (lf 3195205) (lf 12953297049)) (node (lf 58827026554891) (lf 133605092925651) (lf 100066027552796) (lf 58827026554891))) (node (node (lf 1155211) (lf 8929061900174174208146) (lf 9150666052578913616040) (lf 12886425664)) (node (lf 100615985504407) (lf 136901614182553) (lf 8121131065) (lf 133056342933606)) (node (lf 10773348927599370633250) (lf 127007486173319) (lf 3309929) (lf 10773348927599370633250)) (node (lf 7315267629) (lf 1761367) (lf 12483543070) (lf 7315267629))) (node (node (lf 11745353867) (lf 9002857885867424759956) (lf 7584194667) (lf 12885729344)) (node (lf 12416393367) (lf 4362575901) (lf 950332) (lf 12416393367)) (node (lf 56628540203047) (lf 99740291179273090748661770) (lf 105562780467216) (lf 56628540203047)) (node (lf 11879702699) (lf 5570650139) (lf 12215148598) (lf 11879702699))) (node (node (lf 3422773267) (lf 101167352135830) (lf 16175169768) (lf 16107044931)) (node (lf 32987295203348) (lf 12953559217) (lf 3326245) (lf 32987295203348)) (node (lf 1384489) (lf 5302206534) (lf 12483493912) (lf 1384489)) (node (lf 91882494582086001678942224) (lf 958565) (lf 16107044899) (lf 91882494582086001678942224)))) (node (node (node (lf 4765048839) (lf 63225610002451) (lf 13282160193960349040680) (lf 12483739702)) (node (lf 47832447000599) (lf 106115288719529) (lf 66528306159669) (lf 15435874405)) (node (lf 105563720712336) (lf 56630687948871) (lf 3162439) (lf 105563720712336)) (node (lf 129204361732267) (lf 1089988771796639938) (lf 113260167282716) (lf 129204361732267))) (node (node (lf 95118293049483) (lf 7852171315) (lf 59930564976683) (lf 14362820694)) (node (lf 118209782161559) (lf 9150449853405299277976) (lf 136905574121656) (lf 136355146301546)) (node (lf 1417385) (lf 8486466154191170060422) (lf 3309941) (lf 1417385)) (node (lf 12685025453) (lf 14430126278) (lf 113260301500446) (lf 12685025453))) (node (node (lf 13892837511) (lf 31339772698647) (lf 7584194605) (lf 131954281152576)) (node (lf 17044376608787) (lf 106115557187741) (lf 3195139) (lf 17044376608787)) (node (lf 100617059377319) (lf 1053954476615417994) (lf 9664503824) (lf 100617059377319)) (node (lf 1450033) (lf 5503533082) (lf 12886237248) (lf 1450033))) (node (node (lf 12013707411) (lf 35737953558581) (lf 16175136944) (lf 16643981379)) (node (lf 2080587798) (lf 614467) (lf 3309867) (lf 2080587798)) (node (lf 3825606697) (lf 647185) (lf 117657945423896) (lf 3825606697)) (node (lf 106114751783081) (lf 2007269) (lf 16643981347) (lf 106114751783081))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b1e0f581f50c0d 0x1b1c2a881e90aad 0xbf418184028d8f 0x49409584048d93) (w 0x1b361e985848d97 0x1b3e36183d30b11 0x1ae2368c03b00c9 0xe242b046cd8d9a)) (q (w 0xe242a646d38d6a 0x14bc27a46d58b96 0xc3436bc1370a36 0x1b6e08485c08db3) (w 0xc6a36ec189086d 0x55c0e6435b86b6 0x1b860f482f28dbf 0x98a283c5450a0d))) (q (q (w 0x102c21a46e3850e 0x26c08146e58682 0x1ba621284788dcf 0x196c2128169081d) (w 0x198c32f86070c42 0x1bb603186828dd7 0x1bbe33485eb002d 0x1bc630180630c49)) (q (w 0x1bce32885df002d 0x176e31d85db002d 0x5a37ac33306f1 0x1a722ebc6230bae) (w 0x1bde32a8627050e 0x18d237cc16904f5 0x52a37dc6270792 0x151c27846fd8312)))) (q (q (q (w 0x52a37fc1370a1e 0x17ac30782db03fe 0x1c060df863f0d26 0x13cc11184e50a11) (w 0x1a4c2f5814a89cb 0x17ae28a830c89e7 0x13ae09b84eb09ed 0x90e18682430dad)) (q (w 0x13141ff84a90df9 0x1bca27bc12d0982 0x4c413d46d780b2 0x1b5c32946fd825a) (w 0xc1418483c48e07 0x3cc07880168e0b 0x1c2610282fa8e0f 0x1c2e34c84250d29))) (q (q (w 0x192386c3910b99 0xcfa387c379007a 0xb5c1784711860a 0x1c36265870c8e27) (w 0x104a38ac2d70b4d 0x101a38bc3050616 0x1bfc14b4719882e 0x174c30580168dff)) (q (w 0x1c1437e80168ba7 0x19942f380168dfb 0x1c6e1f385c88bcf 0xe641e0471d8b9a) (w 0x5c609681708e3f 0x1c861268493046d 0x1c8e1fd83ff097d 0x2c4392c22d04ed))))) (q (q (q (q (w 0x183c1e4861c8e4f 0xd1e21383468e53 0x109e09f81450579 0x11fa395c1e705e5) (w 0x62c10b472d831e 0x1cc61fe846c8e5f 0x13bc399c54509b5 0x65c39ac1370006)) (q (w 0x12742e74737832a 0x1cee16684d48e73 0x197239ec1110afd 0xa39fc6bf050e) (w 0x122a26dc4dd09b6 0xa1c2c644dd893a 0xba417d4741850a 0x5043a1c21105d3))) (q (q (w 0x55c2044745827e 0x4cc1fc83ec8e8f 0x1d2614382f287db 0x1cf23a5c2870b71) (w 0x1cf612c86f70516 0x14a23a6c29f05f5 0x100a294c5150a8a 0x1514291474f882a)) (q (w 0x18640f385648a47 0x1d4e0e481e90ea3 0x13623a8c6c70ea1 0xa2c331475588ae) (w 0x5c40c382768eaf 0x1d6e19583788eb3 0x1c0e329805f0e05 0x11dc23e818d0869)))) (q (q (q (w 0x1d7e10d827a8ebb 0x12ba3b0c13f057d 0x1d8e25e84c504a2 0x18da3b2c4cb0c6d) (w 0x177e32885df0e0e 0x1c1e32d83e70cb9 0x12f4260818f0865 0x1da60c381708ecf)) (q (w 0x5a3b5c75904f5 0x14522b8c57b0ae2 0x145618680030e66 0x1d8a09cc139002d) (w 0x9ea399c4bd07fe 0xfe41f5476d845e 0xf8c18b83e487d7 0x12f40c784c087c7))) (q (q (w 0x1396272813687cb 0x14523b7c22704ed 0xbba1a5c34b06a2 0xdc4236435185ae) (w 0x11b6108847886e3 0x11fa3b8c4570885 0x38c1ee4773884a 0xccc1e24775869e)) (q (w 0x13a428985248eef 0x103a292c00306ae 0xc323bcc1650852 0xa41e0451d8a3a) (w 0x941bc477b877e 0x1dec19e83be8efb 0xde43be833e8eff 0x9dc0138170867f)))))) (q (q (q (q (q (w 0x2ac07f478184ea 0x1e1620b84028f07 0x13123c3c29f04e9 0x1e26215840f030e) (w 0xc323c5c165081d 0xac19d45198a32 0x104a3c6c40d081e 0x1b74209478f866e)) (q (w 0x109425e46dd881a 0x1e4e15182788f23 0xc323cac1890865 0x5f4211451b8a36) (w 0xc320bec4030812 0x2ac13245298a52 0x1e6619983be8f2f 0x13023cdc42508ed))) (q (q (w 0xc2c1f6479d8546 0xfae09983ea87db 0x5ba11bc131046d 0x4b40ba416f825a) (w 0x12be1ff84ae82eb 0xcea1f7c13307dd 0x4c411a433b860a 0xe8618483a0846b)) (q (w 0x69a0d4c12f0351 0xc241cf41a7825e 0xe8e18483a2873f 0x1b920b9c12d02e5) (w 0xc1419e46e587f6 0x12b61ff84ac867b 0xd7a119c1310465 0xfec219435f860e)))) (q (q (q (w 0x10de1fd84368867 0x11aa234c3fd08d1 0xfec21a446b87fa 0x1c860988720886b) (w 0x107a3a8c2eb0ea1 0xbf4194441f87e6 0xd5e17f83568653 0x10820cdc1270335)) (q (w 0xfcc211442187e6 0x12961fb84a48847 0x882111c1290445 0xfd423042218252) (w 0xe56180839488c3 0x5720ccc1270331 0xbf4193415d824a 0xc9617e8324864f))) (q (q (w 0x1c7a1f4c12b07d1 0xcb41a3479f8166 0xd1e39e869c865b 0x1cda292c2ff0a49) (w 0xbfc1a54737824e 0x139e27380028697 0xa274c4e90005 0x138400144df89be)) (q (w 0xe271800289c3 0x4da271c4ef026d 0x13d409b44ef89e2 0xc3628b830c826f) (w 0x13e2278c5450a3d 0x151427d44f58a8a 0x137e2a384de89f3 0xc32277c54709dd))))) (q (q (q (q (w 0x150c270430d8a8e 0x13ee2a1851889c3 0xa28bc53d0a4d 0x14bc27340038a7a) (w 0x1466297851a89cf 0x1432280c5130a01 0x144c288450d8a26 0x13a628984e88a23)) (q (w 0x5a096c12d002d 0x4cc00b413d827a 0x48e09180168267 0x5a097c12f002d) (w 0x4ec00b41318262 0x144e2f680168277 0x5a28dc5b1002d 0x17f400b451f8be2))) (q (q (w 0x14be2fc80168a4f 0x5a29ec593002d 0x17d400b45438c02 0x5e2a780168a8b) (w 0x52a004c0090295 0x4c0a5400f801e 0x52e2f1814a8027 0xfa61f8830307d1)) (q (w 0xfba1f5c30b07d5 0x62437243ef87f2 0x4ce18581328a8f 0x144a091c5e10245) (w 0x19b40a545138cd6 0x146e2de851a8297 0x149a28fc6710a3d 0x19e429745278cfa)))) (q (q (q (w 0x14f62ce853c8a5f 0x15122a1c6810a85 0x156400b45458cea 0x153e2658604802f) (w 0x11cc26a82ed0975 0x3c00481308ab3 0x16761a783d88b27 0x1daa2d8c41b0db1)) (q (w 0x142a2dec007010e 0x38c3c145e189ce 0x17b601e835e8bc7 0x70c39845f186f2) (w 0x13a22fac47708fe 0x17e608180a90146 0xbc22fec2d509d5 0x109423f860183be))) (q (q (w 0x19b605f83c08cd7 0x1812372c3930695 0x1e8630b873d899a 0x10ec26947a388ae) (w 0x135a21dc3d9090e 0x16ca3d2c49d05ae 0x8c09647a781fe 0x118428c853a8f53)) (q (w 0x107a3d6c1b90f57 0x1b623d7c4ef0a6a 0x12223d8c45f08ba 0xe341e047b38436) (w 0x1ede24d84c08f6b 0xf6a3dcc2a30989 0x22c2de47bb81c6 0xc3429083288b7b))))))) (q (q (q (q (q (q (w 0x14a629483948653 0x134a3dec0b90781 0x21c1d047bf88ae 0x4023e0c3c3077e) (w 0x16542d987c381c6 0xdfc2a88115021e 0x165630e83d30ae6 0x11fa3e2c0bf02dd)) (q (w 0x97411047c7842a 0x25405c87a68f93 0x1f2e27585388f4f 0x103a3e6c49d0f7d) (w 0xf0a3e7c4130682 0x92c11a47d18672 0x2f405985d28fa7 0x1f5605483ba8ba7))) (q (q (w 0x40a3ebc4b709ad 0xcc43e047d9813a 0xe3424543318626 0x3241e147db8436) (w 0x1f7e15182fa8fbb 0x103c206802b02dd 0x9e412482368fc3 0x31c0b687e384f6)) (q (w 0x1f9e13e82f28fcb 0x1f423f4c42d0635 0x10b43b147eb819a 0x12bc260442d8626) (w 0x1fbe15a84c48fdb 0x662280c5010331 0x121a3f8c4e309f2 0x8b413d47f387ce)))) (q (q (q (w 0x1fde20a84068feb 0x12ba3fcc29d0981 0x37407f47fb84a6 0x1ffe15384c48ffb) (w 0x12ba400c1bb042d 0x1862401c4330282 0x116428a480586fa 0x112422183210062)) (q (w 0x109430a83e70806 0xe3c1c983dd100a 0x174430486110b3a 0x185c1a7861b0b2a) (w 0x11dc30c4805882a 0x126c269845508ae 0x201430b8595097a 0xe3c37245958e7a))) (q (q (w 0x1fe625487f88dcb 0x1206233820d0901 0x1302402c09b01fd 0xb4417748078552) (w 0x16562a785949013 0x1032405c2dd05f5 0xf9c201480d8666 0x1bd4407c31d0c2a)) (q (w 0x203c1df481186f2 0xd241ec838d0f32 0x18343d0880f9022 0x1e8630d84150b2a) (w 0x1412408c4ab0981 0xf0a282c1f709de 0x1862409c3350042 0x134c22a84770f46))))) (q (q (q (q (w 0x1e863d084bd0936 0xd5e2f5852306ad 0x1824308843906c6 0x10940b845238066) (w 0x131413c87a3885e 0x180c1c482a90c32 0x136c02980ad0aa2 0x17e404a80710b66)) (q (w 0xde43be831d0776 0x165430685d10c12 0x185c1a685eb0a3a 0x165430486110a46) (w 0xd241e58573078e 0xe441ec83db0066 0x148e3d0860f0c36 0x1546251821d0911))) (q (q (w 0xcae189832b0f81 0xf4c1e185d30ae5 0x15cc00287c48b67 0x6241e985b30786) (w 0x1874199880d0826 0x182c39e83ef0a46 0x135a2d9c5950c1a 0x16cc39445d1893a)) (q (w 0xe341e245b38a46 0x186420b880e8ba7 0x186c30a85950c1a 0xf5c3d383c08c07) (w 0x11542438443071a 0x180c407875d0966 0x184c1e9832b0ae6 0x18541f385950c1a)))) (q (q (q (w 0x185c394861b0c3a 0x15ce18685208967 0x148c39e85b30965 0x7bc0f984ea8967) (w 0x106c0a9840483df 0x106e055810283e7 0xbec20a81df08e5 0x14fc2524523897e)) (q (w 0xeae12383ab0a32 0x14fe1ce80c50781 0xeae26c83ab09a5 0x11da259c54f0965) (w 0xe741e0454f86da 0x62e0c5847e873b 0x17d22cac5ed0de9 0xd042fa454f8a9e))) (q (q (w 0x16ce18884c90be2 0x20322f6c5090441 0x5b43c74603884a 0x5b419b84108c13) (w 0xf0c04387988823 0x20c3bb460b8666 0x6140b7460d8112 0x184e1b683788c23)) (q (w 0x1856110850d0a39 0x9d230bc2b30989 0x21c09647298582 0xcd41e1473d804e) (w 0xda41d682428f1f 0x3e407b817f036a 0x3e614a863481ef 0x6d631a83d30ae9)))))) (q (q (q (q (q (w 0x2022121c41d0f61 0x91426b4369851e 0x138a122c2d105de 0x139a1d6c1e103ca) (w 0x4da3d0c0e501ce 0x175a3d3c1e103ca 0x1f163158013001e 0x184601181d90c21)) (q (w 0x7723e2c0090f89 0x58420748098352 0x774227847c901f 0x205e22a847c902b) (w 0x206607980f10bad 0x5ca315c62b0f89 0x5840ee47c58312 0x20760a681d09037))) (q (q (w 0x1d8e3b188030ecd 0x8d2401c49b0985 0x1cf41e1481f849a 0x84098473d877e) (w 0x7f423e4821810a 0x209604281309047 0x9e2413c1af0e69 0x6240b7482982d2)) (q (w 0x1572415c40d0826 0x30c2b8482d8712 0xccc209482f8afe 0x20ce199882a9063) (w 0x5040c3823704ed 0x1cd241ac7e302e2 0x1ac241bc15902a2 0xfb422948398e46)))) (q (q (q (w 0x15cc19243ed8992 0x203435042fd85fa 0x1cd2229c3f907f6 0x202a181c30307e2) (w 0xd041e145738416 0x93c17a82b88e6b 0x104a1f2c4c107ca 0x12ea406c023004a)) (q (w 0xe24360483b893a 0x31c06086ee907b 0x9d40638824907f 0x1094207484184f2) (w 0x4fc0c282e89087 0x9d406381710282 0x5343af42e984ee 0x21161a087108ebf))) (q (q (w 0x1352423c1c7001d 0xf9c244484988ae 0x66427384fe9097 0x159c1018660909b) (w 0x3c0048526909f 0x7e400448518d5a 0x7e42c9485383fe 0x242ed485583fe)) (q (w 0x77242bc643001e 0x3c004812f025a 0xe43d448598296 0x132c11a47a983ba) (w 0x4c42c485b8596 0x24007851a90b3 0x21762e280130b8a 0x2442fc0130de5))))) (q (q (q (q (w 0x218632c819d0346 0x1964004800f10bd 0x218e16181dc90bf 0x219607880f30de5) (w 0x195219dc7cf0675 0x1a2a433c65b063e 0x4a434c37f0712 0xf4c2b5486b8c86)) (q (w 0x1cd421a486d8b5a 0x14402b80168e6b 0xac1e1486f80ba 0x21ce06586fc90e3) (w 0x1bf243ac16704f5 0x21de06580450096 0x21e618b83a10781 0x1af243dc49d0d19))) (q (q (w 0x21442d487d893a 0xf9c316487f8596 0xb6c11582ca9103 0x75c0fc81ff0026) (w 0x221622b85c89107 0x133426583ef081d 0xc4c3ca84c4910f 0x146a444c4c1095e)) (q (w 0x11ca445c049009e 0x1cc3e4488d882e 0x13c4271423b8476 0x1f261a783dc89e3) (w 0xe843e080070679 0x2246215840e911f 0x17c2449c2a31015 0xdae19f871106d6)))) (q (q (q (w 0xbca44ac2a304e9 0xf9c2044897850a 0x226e015873c9133 0x163244ec1c508f9) (w 0x22861e4889f8796 0x228434e83d30afd 0x15f41e586829143 0x229612682749147)) (q (w 0x161a453c6fd0ddd 0xf2c2c548a98796 0x22b601d81dc9157 0x9e413a8085046d) (w 0x22c61e485c0915f 0x11fa394c729115d 0x30439248b3885e 0x22d626288a08e4b))) (q (q (w 0xffe1ff83fb0979 0x18aa1a1c3430059 0x189245bc2110416 0xfba45cc63106fa) (w 0xff41b843ef8616 0x1e561fd879486e3 0x222a41fc0cb107d 0x4c2c9488b80a6)) (q (w 0x21d606688748b27 0x10b242bc86b10ad 0x4ac181442d862a 0x14a618085288607) (w 0xd5a3f2c0070fc9 0x49c426435785fe 0x1ec61fa87b0909b 0x20da121c3f30485)))))))) (q (q (q (q (q (q (q (w 0xfcc2d84837824a 0x164e0a585928b63 0x1012435c1670fc5 0x102c3e248bb87ce) (w 0xdfc2cf48bd8056 0x6f40d4454b8a96 0xbea45fc1dd115a 0xc4439848c18532)) (q (w 0x2316060876e9187 0x9da463c41508fd 0x1c0b848c98496 0x92c39488cb846e) (w 0xfec1fe8478919b 0x234619e83c2919f 0x10d2469c02104f1 0x11441f748c39186))) (q (q (w 0x103c3e7843691ab 0x10863e58420886f 0x4b23e7c425097d 0x146a420c84102ce) (w 0x9da46bc06100b6 0x1b1246cc4bf049a 0x1afa46dc6b7082e 0x147a46ec6b3082e)) (q (w 0x7e4429800f0026 0x4c2a1485383fe 0x237e3588009001e 0x1c1219dc33b0825) (w 0x238600586ef107e 0x1a6a471c34f07bd 0xd3c22448e5893a 0x67e0cf81dc91cf)))) (q (q (q (w 0x218a474c15f04e9 0xb6c42c48eb8312 0x82c44948ed85ba 0x23c626683ee91df) (w 0x9da3a6c2110e99 0xe4424348f3817e 0x1ac424e86ac91eb 0x150c24e885091ef)) (q (w 0x23dc004800f0026 0x11a402181c691ef 0x3c00981328087 0x10da47cc3f90012) (w 0x8942c948fb82d2 0x23fe009812c91fb 0x202a480c14b001e 0xebc257490383f2))) (q (q (w 0x241e24e86c0920b 0xd4484c1af0fe1 0x127431a490b824e 0xacc0ff82fa921b) (w 0x244620b84ba921f 0x37e07080df09d1 0xb2a489c09909d1 0x23f248ac2e1044a)) (q (w 0xb2a48bc209041e 0x246e16f891981da 0x104a48ec1ef0a39 0xdf42e5491f91e2) (w 0x234e01188d29243 0x248e1178225095d 0x2452492c46708f9 0x1ca43ef491581de))))) (q (q (q (q (w 0xb2c0418276924f 0x2fc2b64929845a 0x230e461847e9257 0x9d2496c0c504ed) (w 0x59447e492f82d2 0x1012498c27704f2 0x1ee2499c71d082e 0x10ac2624935885e)) (q (w 0x32c41449378566 0xa7415388f89273 0x1f041d7877a9277 0xedc064882e927b) (w 0x3040638570905f 0x3c0098570927f 0x25062c180090b06 0x4c00780090a89))) (q (q (w 0x2409749438d4a 0x55c31249458026 0x10943f049478d0e 0x2ac04d857e9293) (w 0x25361e985769297 0x19324a7c3d30b15 0x254e2bb895187a6 0x226e002800b1135)) (q (w 0x252c2ba809d0c4d 0x55c04d85849297 0x4c004851e92ab 0x21424abc6a1001e) (w 0x55c35c48518026 0x2ac13349598c6a 0x25760f482f092b7 0x257e05980bd025d)))) (q (q (q (w 0x211e01d8037108d 0x1d4e3a986c70cbd 0x258602b87251081 0x17f23b0c1450ec1) (w 0x2ec13c45fd85a2 0x258e47284ba8177 0xcea03cc0790a51 0xb343aa4965901a)) (q (w 0xe561d3839492cf 0x40a448c1611121 0x7f42794969812a 0x1504252496b8402) (w 0x15061bf855c894b 0x13024b6c11b0ab9 0x136a4b7c4a9055a 0x9243844971814e))) (q (q (w 0x44c416424b8496 0x25d61a2847e92e7 0x1f124bbc3831239 0x108c20249798046) (w 0x25c6050897092f7 0x4dc1f4849f0911 0x77c0e843e98a62 0x14c64a585c0893f)) (q (w 0xc36186852d07a9 0x11f423f84670fd1 0x9d4456882087ab 0x2222296c1691052) (w 0x12323f4c4c1049a 0x22b4404482187ce 0x1e2e0c7878a9013 0x25ea4bec3e70891)))))) (q (q (q (q (q (w 0x2606275897f8a72 0x260e2d081090afd 0x13724c2c15f115d 0x178411149878722) (w 0x17860f387488447 0x1a3a4c4c03306ad 0x26361e4898b86fe 0x263e315842f0c61)) (q (w 0x88e09480770445 0x26461e383850a39 0xa0c4c9c1f105e5 0x265e16b859e932b) (w 0x7160e281bf0dd1 0x26364c683c90ad1 0x15921a2c3450059 0x21a6434855b06fa))) (q (q (w 0x1b0a4ccc3890b95 0x248a4cdc3890792 0x84c23f499d8762 0x3e42ba499f885e) (w 0x1d5c2bc40f98e82 0x27c2b647418e82 0x131204fc3b71296 0x3c4a24757884a)) (q (w 0xee41ed49458296 0x26860ab81d08773 0x268e10682130b25 0x169a4d2c7c30b59) (w 0xee407f49a78f86 0x26a61c185148773 0x26ae0ab831f1131 0x742428c6ad10a1)))) (q (q (q (w 0xa1c2a949ad84be 0xbc417781e70ad2 0x26c60968274935f 0x16a24d9c2d70b51) (w 0x207413c49b581c6 0x26de14985fc903b 0x26e608180951039 0x22ba14bc50f052d)) (q (w 0x9f413c450f82ca 0x26ee0e882f3029a 0x26f613e821b11e5 0x26424dfc28705dd) (w 0xd9c3d6499189d6 0x10323d6c4d309ae 0x26a2185c30b060a 0x10361e383b901ca))) (q (q (w 0x1e024d4c36307b9 0x1f0c2d049c191fa 0xbbc37089b29387 0x271e0c488ae938b) (w 0x26224d8c1311361 0x7a43a4498986c6 0x272e49184c09393 0x3a627084ed01d1)) (q (w 0xf6a276c14d0399 0x1302372c3dd0dca 0x13124e6c2af0952 0x115c345474f8e9e) (w 0xa1c34749cf8d12 0x4c29749d18c4a 0x1b624e9c00f0012 0x19de2fb86a70cee))))) (q (q (q (q (w 0xf7a36cc4a9097d 0x25124eac0e706aa 0x55c45d49d78376 0xf5e1eb848c93b3) (w 0x1afa4edc1110b99 0x277635986bb1222 0x191432489110c99 0x5040a2821893bf)) (q (w 0x278e3e1859893c3 0x1a3a4e9c6a913a5 0x15224f2c57d07a6 0xdfc4f3c56907a6) (w 0x6343dc49e993ca 0x27941be86ce93d7 0x27be1e5858493db 0x13624f8c37f0ad1))) (q (q (w 0x239426b49f3939e 0x20e42c949f58d3a 0xbec0e080fa93ef 0x27ee08e89f985ce) (w 0x1e724fec11913d1 0x102c3dc44918922 0x12462488895077e 0x12444ffc4930f39)) (q (w 0x280624b83c08923 0x22ca501c9ff0f01 0x280413b4a058422 0x82c44e87de9403) (w 0x7242488a02940f 0x12463ec863f12a2 0x165437a836d08f9 0xe242b44215842a)))) (q (q (q (w 0x124415189508b2b 0x4fc27b87868923 0x12444a889ff053e 0x31406681328923) (w 0x1246265849089ef 0x1e1e2f3837d0a5d 0x1ee2172c2e51181 0x35445049ff884a)) (q (w 0x280c199870e9407 0x280a387c0270392 0x2332501c3ef1062 0x1e72466c2a313fe) (w 0x82c2c98a09849a 0x1c8c0e488cd0fbe 0x9da466c2a304ee 0x18fa504c2a31412))) (q (q (w 0x8dc205808b078a 0x23343f48a090f72 0xa8c13b82790e46 0x1a341bf8566919b) (w 0x282e19983c29413 0x237a506c08b0781 0x23344a84a0f87a6 0x23363ec849112d2)) (q (w 0x72413c887102e1 0x114c19886dc90e3 0x1472229c4010666 0x28461c1895187a2) (w 0x16f43f1802b1069 0x143e0a0850e9427 0x20d42dec5bd0781 0x62445a8103012a))))))) (q (q (q (q (q (q (w 0x5040e488af02c6 0x354466829f0a1e 0x1c3c50148b58922 0x22d424884cd13fe) (w 0x1c8c47789c08e1f 0x245c44948cd8546 0x127c17d48ef91fa 0xfbc22988a0893f)) (q (w 0x282c4504917899a 0x10cc18987ec9383 0xa8c3c082250f72 0x27ac44489268fdb) (w 0xa7c0a18a038282 0x285e16082fa942b 0x3543e189fd10d9 0x85438783c29433))) (q (q (w 0x27fc4508a190666 0x85645a80d5099a 0xddc1b180330a29 0x26408083c3063a) (w 0x27940818095012e 0x19fc06a88a107a2 0x1c3e1e986af0bfe 0x194368891511bd)) (q (w 0x1f1c23f88130416 0x1c3c19589a5086a 0x72410a88cd1142 0xf4c45a849101aa) (w 0x228c1be869880cb 0x12ac20587c0842b 0x1c8c47e800f112a 0x1b4615184c10f72)))) (q (q (q (w 0xecc08e80ef01f5 0x12bc10481c10762 0x1b440a282dd1126 0x8543f580c50f0e) (w 0x27ea0e0c2a30982 0xb1c4ce89230766 0x70413b893111de 0x70615187230982)) (q (w 0x704361837d13c9 0xf4c45a849101aa 0x1a620e0c0650fb2 0x1f0210ac6970f7e) (w 0x8541998799075e 0xa8c26084cd0936 0x124406a81c1122e 0x70603287d9116a))) (q (q (w 0xf9c10ac4cd0d7d 0xcd43b5821b091a 0x25a41e083c3071a 0x228436686c50e1e) (w 0x72403281c10fda 0xf4c45a849101aa 0x70640b84d880cb 0x84417d86d1859a)) (q (w 0x20c2387c065053e 0x1b0c1be868f11e2 0x1f1e0b289371142 0xc740a688990429) (w 0x1b144b483c304f2 0x1f1c50a88a10d9a 0xf4c032829f0e1e 0x19606a8491116a))))) (q (q (q (q (w 0x3c0a5800911fd 0x856214847e8297 0x1942db44918422 0x115c24d84d28e1f) (w 0x1ee426084250b96 0x13342e483d30b9e 0x23323e3c0650e1e 0xb043ef47eb926a)) (q (w 0x1fb40c4818d112a 0xf4c2e787b90fd6 0x1c3c0e484cb0f8e 0xf4c2e7470f80ca) (w 0x196032870f0546 0x1662276c4ed04e9 0x2c43b7470f81c6 0x15dc08b89e28edf))) (q (q (w 0xf2431f47c780ca 0x1b0a45ac64d1127 0x222445745958b2a 0x232c45748cd8e46) (w 0x115c44648cb8f02 0x1aec483884a91df 0x115c43e48ff8d82 0x245624e884890fb)) (q (w 0x134a3e3c7c70b6d 0x162448bc4570f6e 0x1f1c266858713fe 0x161a4f1c2a300ca) (w 0x1f7c16684cd0eaa 0x1fac3f6858913d6 0x7242c689e30996 0x24c23efc7c700ca)))) (q (q (q (w 0xa8441c857312d2 0x278e3e185a89073 0x269c260849b0f7e 0x1f1c26682a1022e) (w 0x279408d859493cb 0x20e63e387df1072 0x1fb24f2c4cb0f8d 0x72439187eb1406)) (q (w 0x27944d287c70542 0x1f7e41c87df022e 0xf0c199837f0af9 0x15244508103012a) (w 0x20e603287df0962 0x4644f2c7c30ad5 0x161a41cc0651072 0xe34266848707ce))) (q (q (w 0x228408180950782 0x1614265858b093a 0x1f7c25887c71072 0x53424f483980ca) (w 0x2fc47982790582 0x45c3ef83c91386 0x127e3e388390542 0x1f7e0b2818d081d)) (q (w 0xf242ae83890d31 0x2fc45885ce9073 0x15cc2e2893113fe 0x19b42e045c58542) (w 0x1ce424383c9071a 0x171c3f5871d0b9e 0x17340e484cd0b8a 0x1f1c032856d0996)))))) (q (q (q (q (q (w 0x127c2a68999093e 0x127c032856d0236 0x22840658a0080cb 0x17164ff8065093f) (w 0x8a42588a0713ed 0x17140e4810d05d2 0x234c0b8466d80ca 0x127a3e3c0cb04f2)) (q (w 0x1d0a24fc0650cda 0x8a424f866d827e 0x7242e2810d05d2 0x27fc45042e980ca) (w 0x32c50589e8893f 0x1944ff849f0b8b 0x2314390879c893f 0x72449a88cb0f02))) (q (q (w 0xba624f82e900ca 0x4343a287c71141 0x127c03281c905d2 0x16241e5869885d3) (w 0x1c864548696893f 0x1d0e2aa83890c91 0xf2c31f42e985d2 0xf2c2d047c78aee)) (q (w 0x44c174456b8ad6 0xba6032811100ca 0xba415082a312a5 0x9bc38b813a9153) (w 0x27fc3f548c58182 0x72408888a10fd7 0x171449ac0651152 0x22a403281110fd6)))) (q (q (q (w 0x18c46b45c58392 0x1d4e0e4875291af 0x24fa417c0b9105d 0x96404f493f816e) (w 0x238600888e0813f 0x2362429c6a110a5 0x93c46448d9853a 0x10861f984209193)) (q (w 0x24223f8c1270fe1 0xfd43d54909824e 0x231606388c48f57 0x22221eac14707a9) (w 0x1c8c3f448898e46 0x238600a88e08fd3 0x17124ccc20d07a9 0x1a3a2e2c0650226))) (q (q (w 0x8440b849c393e2 0x9dc16082fb11a6 0x1cd423f49fb84f2 0x27ec14f82f913ff) (w 0x1fac2e289350196 0x17160e480651152 0x250c4e988f70f7d 0x23fe47f86b48fd7)) (q (w 0x62449349358d86 0x1ee43f6814113d6 0x171426581111142 0x1fb645481c900ca) (w 0x192493c1111141 0xc5c2f849eb820e 0x1e741be84af1146 0x9e4112840b093e))))) (q (q (q (q (w 0x249c3dc89eb04ee 0x171426584cd0222 0x1fb63f680651152 0x4443f682a31141) (w 0x1644f447ed80ca 0xedc47088d3025a 0x8b413c81110226 0xf0a493c0cb04ee)) (q (w 0x1ee444489eb8816 0x9dc13c8225124e 0x283c2c148898196 0xdc01d8847038e) (w 0xf0c2348025114e 0xde06583b710f2 0x8b403489c10ed5 0xdc0e48007001a))) (q (q (w 0xa8c14c829f0196 0xbd417c81110226 0x22a40328889099a 0xf0a01bc7ed0b8a) (w 0x132c01b4065804a 0x6f44a240379152 0x6ee0dd81a6838f 0x1cd40a0829f138d)) (q (w 0x160e38685b688d3 0x237a2e2c22d1235 0x1ca23f6c2dd05b6 0x8b4098484782be) (w 0x10c165830f10f3 0x67402b810500ba 0x1a744cd85688087 0x2282444c2031072)))) (q (q (q (w 0x12cc44482fb0542 0xc2f64889806e 0x15dc1e6863e8bdb 0x46c41c48a98c9a) (w 0x1afa48dc8a11073 0xb3448d86c30eaa 0x193441c88a89237 0x20e6444891b099a)) (q (w 0x22260b487170a59 0x77413581050595 0x11f44678859037a 0x1d3438482050532) (w 0x22a638484b2820b 0x20e4450891b8542 0x6f423e4927806e 0x230e461847c9337))) (q (q (w 0x702016c9750059 0x20e449382cd05ee 0x1d1444e88c28383 0x20223a2c2050e12) (w 0x20e623f88c30312 0x814384874505ce 0xb9e26484cb0c0a 0xbf2493c0370965)) (q (w 0x15824bac405003e 0x1faa4e0c6b503d6 0x9dc13c822502be 0x10c3f549c79206) (w 0xa6414f82f905ea 0x32c0868113138e 0xefa021c9270382 0x211c3f6410d860a))))))))) (q (q (q (q (q (q (q (q (w 0x77413788a68fd7 0x274a423c05b00c2 0x77c429894311de 0x24cc2e3485383fe) (w 0x1ff416548ef8b96 0x5340ea88ef05b6 0x89413b8275012a 0x2122477c90310a6)) (q (w 0x57c4a189d311ee 0xbec16682db0e52 0x1ff2477c90311de 0x1fb413b82cb012a) (w 0x1ff635881ff11fa 0x1ff417d82db0fd5 0xf9c22b84450326 0x1b0c35c86bf0b9e))) (q (q (w 0x249c48188ef0d8a 0x7e442947eb8086 0x12ec20b89568ffb 0x1ea2429c9d311ee) (w 0x1c141e082cb0112 0x1ff40ee826f04d6 0x214c0ce82dd0382 0x1fac13e8299053e)) (q (w 0x2642704705924e 0x13f4080810300e2 0x1dc422280350332 0x237c1f384570356) (w 0x1ae42c686bf0b9e 0x1b142ff867f0d86 0x1fac14c829f0e0a 0x132c49381c90086)))) (q (q (q (w 0x105c45d4035899a 0x274c47e86a10087 0x57c46f894310a2 0x53411289271206) (w 0x23cc11780bf04f2 0x13340e080350542 0x138624e864a806b 0xbea350c0370c09)) (q (w 0x115c44681df12ce 0xd432280350c8e 0x1462382c0350c92 0xa844a94387870e) (w 0x1c1601a87050fd7 0x19321c3c387026d 0x1552382c0350e0a 0x17423fec2030712))) (q (q (w 0x1ff417d8853859a 0xba632582e90c0a 0x19223fec1d707d9 0x1c14264803505d2) (w 0xba401a87ea85d3 0x1c160a0898485d3 0x19323f5c7b109a5 0x14b201ac2e9006a)) (q (w 0x23ec38b829f0fbe 0x13341f7892702d2 0x23be35082e9806a 0x16da287c29f0a1d) (w 0x24e441480950206 0xfbc22881dd05f2 0x704477816911f6 0xba601a82e90a1e))))) (q (q (q (q (w 0x114617484cb0d41 0x14b424a81ff086d 0x143e0b4871704ea 0x22b424a84f704f5) (w 0x143c14f82f911f6 0x704174845102d2 0x7fc2964035806a 0x132c32642e9853e)) (q (w 0x50414f866c85f3 0xa7c476810488a3 0x81446788e112c2 0x1ce440b84d2820b) (w 0xb0413b44958b9a 0x2fc150891b0a1f 0xa843e1886c8543 0x41410281c9092a))) (q (q (w 0xd40e083b7124e 0x23b416088e88543 0x3bc16542f585ea 0x59c135884700ce) (w 0x71c08c81dd0b8a 0x1c24460847d0542 0x81446782f50e9a 0xedc01a8927020a)) (q (w 0x11a423f41058382 0xbd610280cb0543 0x1d1445f826f0541 0x176a150c20508fa) (w 0x24b4479811d008e 0x774125829902ce 0xa84232844f10b2 0x114423e82f5119e)))) (q (q (q (w 0x7044938105040a 0xa7c38242a1806a 0x1194172885885eb 0x11f446782a1099e) (w 0x249c102810505ea 0x9bc4ff4105806a 0x20e414f8823117e 0x41426484cb05ce)) (q (w 0x249c10281c90382 0x71c23e4105806a 0x1c5c174852d0532 0x233c082816903ba) (w 0xd601a8927040a 0x41627983c911bd 0x70636183c90d31 0xc74246875f0811))) (q (q (w 0xa661e083c3071a 0x43214fc22d1259 0xf9c14c410d8612 0x162c20b883a8543) (w 0xb961e986cd0d9e 0xb9e11787590ed9 0xba611680c50ed5 0xf4c36787bf0b0d)) (q (w 0x132c26682e5096e 0x1da43fa42e592a6 0x36a17ac0b10e4e 0x1f6c3b544518122) (w 0x195424e80bf0782 0x2fc45344698cc2 0x11a61e48468892b 0x12de33087cd0cb9)))))) (q (q (q (q (q (w 0x19ec35b891d1119 0x127443e83830bf6 0x1562296c3cf07ee 0x1a5c20b855988ae) (w 0x156435e45c58d2a 0x1f344ee455991b6 0x122c10d88f304fa 0x2fc1e0838d0ab2)) (q (w 0xf241b4852d0b8a 0xa8605f82a08a5b 0xd4266852d096d 0x1aec1c687f2896f) (w 0x70426680bf0782 0x12dc35a89070d82 0x1ec225bc4cb05ca 0xa3c23986390bb2))) (q (q (w 0xf3c37084b90526 0x26f4245452d83d2 0xe34270864b13be 0xf2431f80bf0782) (w 0x9ec04587e289c3 0x12dc27082e48ab3 0x1814296863689c3 0x194a296c035096e)) (q (w 0x171632e859d00b6 0x147413c81ef0fcd 0x1c641c183f1029a 0x105c36486cb0806) (w 0xc741e7864506d2 0xf2431f80bf0786 0x14b426486fd0b8a 0x2fc1e0838d0a7e)))) (q (q (q (w 0x12dc27083c90c7e 0x12dc324803505ca 0x12de3ac87f485cb 0x15b2270c0510241) (w 0x1f0c2d2452d93ca 0x3ac29e45c58b8e 0x4542b0466d81e2 0xf241e0863e8d43)) (q (w 0x1b2e05f89528d93 0x15c238cc0c50fe9 0x35415f4495892a 0x12544d88139027a) (w 0x1a3a24ac3b7021a 0x1b0c2ca837d0092 0x9f40c984ec8b2b 0x257416686e10596))) (q (q (w 0x7a42ca8543045a 0x198c32686c30c3a 0x15a2276c2e5006a 0xe241be868f00aa) (w 0x13b627682e50d86 0xf6a2cac1150b19 0x2a420647278f6a 0x19fc2ff869d01fe)) (q (w 0x254393440d8d5e 0x173c206874581fe 0x37417286c301e6 0x173a206c4ed005e) (w 0x1d363a287270196 0x1036172840d0c99 0x173c3a683b90d39 0x10342a180dd01e2))))) (q (q (q (q (w 0xb9432684ed05ca 0x3c4079854285cb 0x10361e486548773 0x2284341810f0a81) (w 0x3ea276c0590792 0x13b445843b38766 0xe8418988d089db 0x16417385418782)) (q (w 0xb9e00680570196 0x1c741e9892b0531 0xb9c2e384cd0b9a 0x1232173c4cb09da) (w 0x1852276c1290256 0x134c244839306ce 0x27d447282d10876 0xf9c34d86910cce))) (q (q (w 0xf3c34a869b0d2e 0x103620686158792 0x1334265803504b2 0x14b415085aa8e9b) (w 0x269c3a283d301c6 0xb9c26680fd0b8a 0x9f44dc40fd8e9a 0x15e2150c1e70e56)) (q (w 0xa62234c3d308d2 0x1eb2296c3e712d2 0x14b43518673093a 0x162a296c3cf08de) (w 0x1b323acc567022a 0xa843ac852d0d42 0xd425983d308d2 0x3f43a682e705ca)))) (q (q (q (w 0xc4c02d833c81fb 0x14b61e083c30742 0x1d34173800d12d2 0x3f626584cd01fa) (w 0x1252173c22d096d 0x185423444b785d2 0x2082234c03504b2 0x12dc23446158722)) (q (w 0x12de26680fd006a 0x96401a84cd0819 0x198444c865c881b 0x77c23f46a18cb6) (w 0xc7435082f30e9b 0x3143fa814d0786 0x57c39a829f04fa 0x103424a80c50fea))) (q (q (w 0xb9401a84b7099a 0x224c07ec4cb01fa 0x10343658834881b 0x264a25bc0fd001a) (w 0x1b2c29646a18526 0x12dc07e8893001a 0x1b2424b876a896f 0x3f425b88930d96)) (q (w 0x167402d863c892f 0x22d405f83c1071a 0x3f424b8647129a 0xa6224bc4b70992) (w 0xf9c2ed8469018a 0x125c32586450c8e 0x284c364446981fa 0x12de31f86cb0786))))))) (q (q (q (q (q (q (w 0xf2431f853f0929 0x3f401a84970a5b 0xf2425b446988d2 0x11a623484c901fa) (w 0xc4418c836d0eb9 0xde218cc5f106f2 0x119423d44b78692 0xa6c323885703fa)) (q (w 0x191432589531132 0x5340af8547063a 0xf0c0458559125a 0x103424a80c50d92) (w 0x11a424b80fd006a 0xd424b852d05ca 0x57c0ee40fd81fa 0xf9c322440d8402))) (q (q (w 0x17243e485be88d3 0x12561f388e688f7 0x3f42a180591385 0x125e07e8543008a) (w 0x125c06082e70c99 0x1444e142e781fa 0x3f4173849780c6 0x1a741e5859485cf)) (q (w 0x25a42a0452d934a 0xa842b4852d0092 0x198c17385430b9e 0x3f430e803501fa) (w 0x262a150c0fd05f2 0x150c023856900b6 0x1a72150c0fd0542 0x193417482f5113e)))) (q (q (q (w 0x1f5217ac0fd0542 0x88428480030646 0x121c4ea848d047e 0x96426686bf07ce) (w 0x19341c8867f0bfe 0xb9c2e786b90d3a 0x1b14173c2a100de 0x76c165432381fa)) (q (w 0x1fd413e82ef059a 0x198c116829f0a5b 0xc8c32680c5006a 0xbe407e82a105ea) (w 0xc1c1bc42a181fa 0x2dc15f42f5860a 0x4b409889b104f6 0x18fa15fc13d0272))) (q (q (w 0xff423b42f9899a 0xd0419e430787f6 0x1cf409988308647 0x14c2199c3330c16) (w 0x55c371409f813e 0xe72298c6310d6a 0x4e421b439d8186 0xb5c3aa4547825a)) (q (w 0x14c629886188b2b 0x12f430cc49b09ad 0x1b2619a87dc8c3b 0x168434b85950d31) (w 0x1b2e0c288b28b2b 0x1cd64a48425081e 0x14ba3acc1f50aa9 0x18823aec0f101e6))))) (q (q (q (q (w 0x16742e447418e82 0x42c2aa475f8b7e 0x1d6608587588f63 0xf86188831307c1) (w 0x74a3dac7d705dd 0x4642a947d582ae 0x1f6e21787fe8faf 0x1f76144815304cd)) (q (w 0x172a3b3c3ff0ecd 0xd3c3b847e7910a 0x1ffe49085be8fe7 0x2012410c0f905e5) (w 0x173c31a883981c6 0x16fa423c58d0b5a 0x134a2cfc59f0f76 0x55c2a947bb939e))) (q (q (w 0x1f54310487d8ac2 0x2f43e848858cb6 0x3b409787a8911b 0x84c42b489381de) (w 0xf3c294420d841a 0xf041c683d88427 0x227e1be86ba8a53 0x5ae19c816b0825)) (q (w 0xce61bb834f113d 0x171a44fc1a3025d 0x18c2453c15712aa 0x18c2468c6b502ae) (w 0x1d9a46dc6b50faa 0xd3c2e443b18762 0x23be217847691d3 0x4ba479c87b0d1d)))) (q (q (q (w 0x21d613d8875018a 0x16d2408c2ad1021 0x27da04fc94b013e 0x8c0b9491b8452) (w 0xacc1568858923b 0x24ae4bc81dc9243 0x192499c14d12f5 0x94415c49398042)) (q (w 0x109436588869297 0xa7445284c08d97 0x84478833a92ab 0x255e0b48829115e) (w 0x5b60b68337123d 0x1c7a113c2271259 0x4542d54337818a 0x1e3e066878e8e3f))) (q (q (w 0x1f3a48cc22d1231 0x209a452c29d114a 0x1c4018801b02f6 0x40c08081d1039e) (w 0x70c3b948278482 0x119437441c38f36 0x10860c1842088cb 0x209e179882705e1)) (q (w 0x13141a0879504f1 0x149a1a0c2a90786 0xb2a05ac0b5015e 0xb5c4ae47958326) (w 0xbbc0bc85fc923f 0x43c2bc492d85e6 0x25e6266865c92c3 0x104a4c2c2a704ed)))))) (q (q (q (q (q (w 0xe441ed499382d2 0x26e61c883de934b 0x12ca4dec3e70d7d 0xabc4a249c783a2) (w 0x109418542b7856e 0x3e607c874093bb 0x1e323a0c88f073d 0x1e36212830b8616)) (q (w 0x223e32289a10c3d 0x255a4efc3910775 0x194a4abc829017e 0xe442ce49e593a2) (w 0x27de0db84d893eb 0x13ca36cc2ad0db1 0x13124fdc2db05ba 0x7724a5c4bd1296))) (q (q (w 0x38c07f491d923a 0x46408d85a1013e 0x225c4c149ff8b82 0x260e30781e9123e) (w 0x189c4c189730ca9 0x260c4ff882c9307 0x2806045823493ff 0x27fc32a81e9104d)) (q (w 0x17a434889830b82 0x13924c1c60f0cce 0x8f427249ff80e6 0xbe448b86969407) (w 0x226248bc6f704fa 0x42c04f4a07863a 0x16842ae8267022a 0x245c179835103ea)))) (q (q (q (w 0x25b248bc6270caa 0x99c4b9809f0712 0x20b24b6c9170c4e 0x1a5c4b382fb0406) (w 0x245c4c1896d04fa 0x1a72101c63f099a 0xbe434d86970f9a 0x772416c63f0996)) (q (w 0xab4279819d03f2 0x243c3df849b0a46 0x18fc4c18457105a 0xbe434b8203029a) (w 0x80c0a68862905b 0x260c0e4882d0e02 0x24b450847018c7e 0x157408a857f050a))) (q (q (w 0x17a434885950712 0x80c23786270cce 0x80e21c87010caa 0x80c2cac4cd0d2d) (w 0x6043d742038c7e 0x1a744b587728e03 0x20b63c8869c8f5f 0x20b43ab82510f5d)) (q (w 0x1ebe10186990d3a 0x20b625886f70975 0x243e384827d0975 0x1a6431f882d13f6) (w 0x1a6440d88c70406 0x1d2432a48c78406 0x189c46381df040a 0xbca463c2030d32))))) (q (q (q (q (w 0x77c10286550dee 0x1bde25882030d32 0x105441682c3121d 0x239446386f708fe) (w 0x80c34c863f0f5e 0x62443182fa8def 0x674461847f031e 0x1ebe10284b1034a)) (q (w 0x218e102892b08fd 0x80c34c863f0f5e 0x11fc20a882c8f5f 0x1d22463c2030d32) (w 0x1ebc32a88c703be 0x25ea3d7c6f70c4e 0x17f4244853904b6 0xf9c17982f10506))) (q (q (w 0x1a542f486910d2e 0x247212dc1df099a 0x231e10186991166 0x139c2e083530dd9) (w 0x98410f81370206 0x122400f815308b6 0x100c11c8405088a 0xf9c4be841509e6)) (q (w 0x67434b847f1166 0x96c4638193034a 0x199c2f486910caa 0x1a6431f869b0c4e) (w 0x1a7437b86950406 0x27ec17d425b8f5e 0x1a4c0ce88b31242 0x96c1a9c863040a)))) (q (q (q (w 0x1a6431f87af0d3a 0x18fa12dc6f70406 0xd4e101869906a6 0x1a4e1f388170889) (w 0x231c0c981a50d2e 0x1a5410186990c7e 0x1112376c49d0d3a 0xa0c26884431216)) (q (w 0x1a5c1f382f305e2 0x195437681df099a 0x1274251869d06a6 0x1a4437b869504b6) (w 0x72434d863f0c4e 0xd4e0ef82f284b7 0x11f2376c2f907dd 0x77c0e746f786a6))) (q (q (w 0x205e4b1869c8f5f 0x27ec17d827d055a 0x239439d486389e6 0x10bc0c7869d05f6) (w 0x20b239dc41510c6 0x209c36d482d91ca 0xbcc2d082850afe 0x15fe23f81df0e26)) (q (w 0x1b6e22a84750e75 0x87c34e839309b9 0x55434a87371292 0x8e40e889a1029e) (w 0x82c10887af09e6 0x189c333869103be 0x1bb434d82030d32 0x205a0aac25b0c1e)))))))) (q (q (q (q (q (q (q (w 0xd3c22183e70e16 0x115436d880b04fa 0x55423f847d082a 0x1a5c34d82030d32) (w 0x55631f868305f2 0x20b44ec870b0d39 0x1a6c1018627082a 0x19542bf825b0c1e)) (q (w 0x1a4417c869702aa 0x1a6431386670bd2 0x55612d860f0406 0xc4419f8611110d) (w 0x19a431f85f50a9e 0x80c34c847f02aa 0x55631f85950872 0x109434e84151059))) (q (q (w 0x846101869902aa 0x109434e841512c5 0x10a44fd82fb04fa 0x18fc101869902aa) (w 0x17044d6810285f3 0x239434e84bb068e 0x189c10882f903be 0x1a7420a825b0c1e)) (q (w 0x80c34c8155084a 0x1a6c4ec86968407 0x10541018695099a 0x183c313863f02aa) (w 0xd3c223415584b6 0x40c05380de8407 0x132c0aa40df8202 0xaac38441558c7e)))) (q (q (q (w 0xb8c17088588423 0x17341c888e284b7 0x196a17cc5bf0b92 0xf1c28e43478f0a) (w 0x137624e84d2888f 0x9da279c4cb0c91 0x1aa447e89d3049e 0x9f4287457f82be)) (q (w 0xb7432f82cd05de 0xa6434c450f8afe 0xa6c3618589079a 0x23f44e98277053a) (w 0x24d214cc6c10d52 0xb2c10d826b0fd2 0x1aec1f38299033a 0x57c26584cd0d82))) (q (q (w 0xa6628781690d6a 0xf6c18e85d30d31 0x133435d8899134a 0xa6406e86b5029a) (w 0xa6626581690d82 0xbcc32f450f84f2 0x19e40ee81df10aa 0x89413e800d0d52)) (q (w 0xa640d1850f04f6 0xa643c980348aff 0x9f41a981dc8b2b 0x165432f850f0532) (w 0xfbc40688fe8b2b 0x14bc10d8595034a 0x1db4361857f045a 0x6742ca457f8532))))) (q (q (q (q (w 0x143c2bf82a713a6 0xa6614c827b044a 0xa6404a81030b95 0x31c02b852e8a1f) (w 0xa6628782990182 0x143e18f83e70e9d 0x18da2bfc2990c91 0x7322cac64d050e)) (q (w 0x80440d45d383d2 0x183e08c85aa8beb 0x99a035c06b01b5 0x63450b4627850a) (w 0x249a36dc7b904da 0x89436d85931206 0x146a36dc26d0e46 0x63445646ed8206))) (q (q (w 0x1c2e138826d098a 0x15c02d8957023d 0xc4c4e5473b808e 0x1d3e13684c50866) (w 0x7740fe87230b25 0x8bc385873b0e9e 0x68c138826d044a 0x7f42c9470b8db6)) (q (w 0x89420681dd0e77 0x8b404a86ec881b 0x143c2e446ed820e 0x143e2e685c10b8e) (w 0x1854341474f8206 0x1a343b6c6890d0e 0x143e28785be8f27 0x11ca3d7c3cb0a91)))) (q (q (q (w 0x277a3dcc5cb0fce 0x9b44694817863e 0xe4c41b46ed8dda 0x122424684050946) (w 0x170c2dd84cd0e3a 0x68420684b30b9a 0x10bc2e385930356 0x86c2628757082a)) (q (w 0x1bb40178271044a 0x16ee117826d0e46 0x38c2d5884b0b4d 0x1c7407185a48e3b) (w 0x25a42dd471d81fe 0x26741d989228b77 0x16ee08385ba8767 0x127a416c0590dd9))) (q (q (w 0xfbc19d879306fa 0x20b405b80cb000a 0x8bc13886ed0b76 0xe4424540b78436) (w 0x2de26680b684e3 0x1bb238ec71d0b7d 0xebc1d0470b8e16 0x1e4e08085ca8743)) (q (w 0x143a1d9c3b30981 0x13041d783bf0206 0x3bc1d980410636 0x2dc3918011012a) (w 0x14218842b067a 0x9b411784c50dda 0x1c741df874e8083 0x104260849b120a)))))) (q (q (q (q (q (w 0x86c2158431067a 0x2dc3768005012a 0x8bc112826d098a 0xebe1be89b48083) (w 0x1eec1d7837d0f25 0x10ae260849b0ffe 0x10ac077803f0765 0x1bb411280410b26)) (q (w 0x9b439180b70b76 0xe84260403f899a 0xfe160803e8083 0x1d4c077c1030f71) (w 0x105437680950092 0x1b6c259826d098a 0x1c2c01f84cd016e 0x10bc262403f8b76))) (q (q (w 0x9e449887e8816f 0x8bc2c982a70fb6 0x19e2112c03f044a 0x132c43d422f93ba) (w 0x20a424987e88767 0xa8c13c82770982 0x57c404442b806a 0x21242e4443190b2)) (q (w 0x130424d84f30206 0xb3404a84c900c6 0x124e01a82a305f6 0x124c26082531199) (w 0xd4151888905f6 0x7644aa88ae8927 0x2252279c0350546 0x7e4279891b03b2)))) (q (q (q (w 0x10ac31e849303fe 0x249c01a82a30962 0x10ae011817083ff 0x1e72249c2a30069) (w 0xd4249870904a6 0x13cc44e885889e7 0x8142498709119e 0x10c4264872889e7)) (q (w 0x13cc0a0813f02be 0x124c0a0c709119e 0x7fe0ff8927040a 0x240416d81d91181) (w 0x89413a815f02ce 0xa8c39189271206 0x7fe0ff8431806a 0x1982249c03f04f1))) (q (q (w 0x197432d86550c2a 0x196c425866089e7 0x124c13a450f8cba 0x71e1fe81c68927) (w 0x19b20b1c1630855 0xa6c3b745bb81e6 0xba600382e88cdb 0x1dfa36dc10d0e79)) (q (w 0xbd419f410d821a 0x1c02385c03d0ddb 0xffc3b1470187e6 0x3f625880fc8e3b) (w 0x2832365c9dd0d95 0x3142de4085810a 0xd0605f83408b7b 0x1552391c36d06bd))))) (q (q (q (q (w 0x1d2c2da4729821e 0x1d2e0f087008e7b 0x1d3e2d687750d7d 0x124a3b1c9870b9d) (w 0xdf4324476f829a 0xa623bfc1ff0eeb 0x1dfc0ff892706fa 0x1814102814083ff)) (q (w 0x7fc1518431006e 0x61410a4035806a 0x63440d403782de 0x340334141901e) (w 0x2fc08f416f800e 0x61639e85ce823f 0x1b0a0ffc5950c3d 0xa8e318865f050e))) (q (q (w 0x1532218c1170b11 0x16562dc85cb03ea 0x1cea302c2d70b31 0xa44179473b8402) (w 0x147409b81ef0e7b 0x273a0f7c30d0a32 0xd5a3bfc47306fa 0xc74203479386c6)) (q (w 0x18b405585c68f3b 0x1eee1be86528f73 0x80445947e98cbe 0x203e23188ee9013) (w 0x7da40dc75105e1 0x138a0fbc37d13ee 0x5fc26c8245036e 0x173a0bfc2f105de)))) (q (q (q (w 0x1d6a0dbc56d052a 0x106c2cb475b807a 0xf4199482d8f86 0x100a424c8130dea) (w 0x120c216485592ea 0xd8c1b38442885b 0x60c0bd840486c7 0x218e1cb83c08307)) (q (w 0x18ba234c4690c8d 0x125432e487b9102 0x12cc03184cd0ca6 0x108a440c65b0faa) (w 0x12743aa88958a72 0xb2c10e82cd09d6 0xe34045848d090e 0x22640c0831d078a))) (q (q (w 0x177432b83e713b2 0x1f544d081ad02ae 0x196c4bc86210966 0x1bcc02c8540878b) (w 0xf162418939078a 0xf0c457c31d06ed 0x231e32e88c1869e 0x233600684cd0e06)) (q (w 0x197c1e987730cc5 0x43c036857906fa 0x20ca471c65300d2 0xf1446688e311e2) (w 0x231a1e2c4831272 0x23360318653099a 0x22bc20943c5878a 0x19741f7834f1102))))))) (q (q (q (q (q (q (w 0x18c0ed81a50ca6 0x20ca440c1930906 0x1f5432d88e311aa 0x64c01d88810966) (w 0x120c3108939078a 0x1da419988e2878b 0x4bc14f871903b6 0xf1449c86510076)) (q (w 0x7143aa865e8667 0x32c3b585d10cc6 0x93c42f88cd059a 0xa7c11681870596) (w 0x32c265865d0cc2 0x32c46341878046 0x61e0c381c58e06 0x32c0c387f50389))) (q (q (w 0x132c33084cd0666 0x219c1bb41878196 0xcce27f819a838b 0x71632e834f0389) (w 0x239c01883210a29 0xddc1b18393071e 0xd3c2ce83e70f92 0x145620b89d889ff)) (q (w 0x2ea0c8c1910689 0x40c2dc40bb8552 0x1da601a8636868b 0x28c07f4867899a) (w 0x27542f680771103 0x121c11f805f0b72 0x196c1f384f30722 0x132c33083ef0c12)))) (q (q (q (w 0x642ee864f04b2 0x197432a87690de6 0x173203bc03510ce 0x209a327c67b104e) (w 0xb5c2d2476983ce 0x231e24e8488915f 0x17c20b6c4cb02d9 0x23362198311065e)) (q (w 0xde446ac4cd06bd 0xcbe0028311065e 0x1df423e846706bd 0x1842594467800a) (w 0x241a9846691c7 0xcbc21a829d099a 0xfec002800700ee 0x260b6818f04fa))) (q (q (w 0x63c00484cd1199 0x1a7c3b4400982da 0xcbe2b0866f0bde 0xfc435588f50d21) (w 0x24469443587ee 0x119e4c385688013 0x1dc01a875305e5 0x238c13e8005000e)) (q (w 0x1da402f85c08cdf 0x1dc2ae86670bd2 0x10d42598005000e 0x17222f4c4cb00c2) (w 0x209a333c5c70c2a 0xcbc30a86730be6 0x12cc2f4805f0cce 0x1400380770ea2))))) (q (q (q (q (w 0x132c0b68061086a 0x17ec02f864e82db 0x1dc3a884b302da 0x18421a8005000e) (w 0x9c13a416d8996 0x19bc0b6821b04ee 0xdb446a4027899a 0x24002877d08ee)) (q (w 0x1d441794009804e 0x5b626588f0804f 0x1552004c04f0011 0x16dc31c85d90ed2) (w 0x9d623e89a30c82 0x1f1c05dc0230175 0x1094208432f8012 0x1427b87d08823))) (q (q (w 0x9f437044f78c12 0x14003807711a6 0x17a627b80610966 0x2ec2f483cb0b11) (w 0x104427b80090c7e 0x1046003886a8177 0x9d227bc27d004d 0x1f8c13d84c90e46)) (q (w 0x2ec14e82a70856 0x140038077060e 0x17c03084b30012 0x9e213ac0210efa) (w 0x2ec010827502c6 0x207205dc78f00c2 0x72419780cd0ea2 0x2ec0e484f70176)))) (q (q (q (w 0x13e03084b3009e 0x14027878f00ed 0x63c21b4005800e 0xa4c3f5404f881e) (w 0x8f41f44077851e 0x12ec488841d0486 0xb6205dc45f093a 0x144405d80770482)) (q (w 0x117c22e851d0a32 0x16442d185d109ba 0xf3c24e87bf0b36 0x7d432e40bb8b5a) (w 0x23e442141638ac6 0x184441842438296 0x10bc0c584c484eb 0xa3e22d87f08317))) (q (q (w 0x23b216cc0fd0c99 0x239c2f942f785ee 0x216a197c1270256 0x8c033816f0072) (w 0x67416e81dd0222 0x216201cc035028a 0x84646782f70422 0x63c49582c30e11)) (q (w 0xd41f4c2110922 0x84201cc03908fe 0x84645982b50ae6 0x20b420ec3c90b9d) (w 0x173439c843a8857 0x117626585c90e1a 0x35c505842b02a9 0xd40ce89031256)))))) (q (q (q (q (q (w 0x84408b811108fe 0x11fc01a803907d2 0x15ec1e986808073 0x35e07682c90f52) (w 0x2284108c1db1061 0x35c16583ef13d2 0xaf4461824b0996 0xb7c384818f084e)) (q (w 0xe423f8035023a 0x63e03189e881af 0x248201cc03901ae 0xbdc48e8709033a) (w 0xd401c88b3084a 0x162a01cc47f119e 0x132c42383d31076 0x105446780351242))) (q (q (w 0xe408d81130232 0x24aa06bc47f04fa 0x35c0ce8427084a 0x11fc01c811b006a) (w 0x35e36887088073 0x266c49540398072 0x233c4908035084a 0x16c2a140d781ae)) (q (w 0x109e26686bc87d3 0x10ae08b80e30b55 0x18ca22fc9db0202 0x13de2c580350dce) (w 0x17341c481130acd 0x13de360845f09ee 0xd431988390c1d 0x14462c581130b9a)))) (q (q (q (w 0x10540e6843d10a9 0x55c23e847703be 0x180c1d586b708aa 0x133434d83ef0d7a) (w 0x1b141c288ab07a2 0x18cc355867b129e 0x159c1ba858b006a 0x186c22f84f70a22)) (q (w 0x17340898a0888ef 0xd431984770dce 0x117e325845f0b16 0x17f426982d10949) (w 0x77c0f2847d08aa 0x253c44b82ef07a2 0x1b8436086ab0bf6 0x117c330861b050a))) (q (q (w 0x1dbc2e944778b16 0xe0c0f781af0c96 0x1b844ae827d051a 0x186c355867b0bf6) (w 0x1b141e8845f0cc2 0x124c11b41ef87a6 0x13040b88085049a 0x4ea11bc7570f02)) (q (w 0x19f432582e90092 0x8dc14e88510386 0x1e3c0f786c10316 0x22ac1e9869b0d8a) (w 0x7be23b86330b16 0xbbc0f285fd12a1 0x19ec2fd827d05e6 0x117c330861b0d56))))) (q (q (q (q (w 0x192c3b781cc846f 0x25420e6c61b035e 0x73417842e986f6 0x117c330861b03c2) (w 0xa342fe82ee839b 0x1aac17485fb09d6 0xdec11b81cd0cf6 0x7bc346894f0d8a)) (q (w 0x19842c584770c66 0x79439e41ef88be 0x162c30d81ef046f 0x25420f7c45f0cc2) (w 0x1b140e684eb070a 0x9f414a828d0c66 0x19ec2fd872b112e 0x19842b381e70d56))) (q (q (w 0x7bc2c5861b08be 0xa443958566839b 0x186c2c581ef039a 0xf7a0e6c45f0cc2) (w 0xb920f7c0ff00ea 0x3940f742918682 0x7343e1871e83df 0x19ec2fd8768852b)) (q (w 0x117c330861b0d56 0x16aa14ac2950ace 0x43c0e642e58212 0xb921efc2950b9a) (w 0x73422f866105ae 0xbc20e6c2950b9a 0x186c1ef856703ce 0x7360e6845f0cc2)))) (q (q (q (w 0x73207bc0f705dd 0x22ac34d429580ba 0x2d414a85270186 0x2d402b81cc816b) (w 0x2d44b485cc816b 0xe61028038816b 0x88a14ac1d508fd 0x192a172c67b01ce)) (q (w 0x4042e643df85ee 0x9da22fc1cd00c6 0x81441e44778552 0x12960e68661109e) (w 0x3f227bc5fd137d 0xf0c41482790056 0x1a6c19a893c8a23 0x17f406d84470322))) (q (q (w 0x18cc44b82830b16 0xe14126825504ee 0x282442884c1098a 0x81c0fe82010ace) (w 0x734355867b0bf6 0x2d4179827d05e2 0xeac22b8426840f 0x1aac33d86c10706)) (q (w 0x115426943358c96 0x81c260847d0936 0x12c419a82f304fa 0x1a6c2888632840f) (w 0x81c36283c90e92 0x2d4179827d039a 0x159c1c283aa816b 0x12c4355867b00aa)))))))))) (q (q (q (w 0x77c0e6847d08aa 0x2541e14207816a 0x73402885cd0206 0x1adc18e831f0d36) (w 0x1a3405a81df0ee6 0x7da19ac2071412 0xc0c26d81b30a06 0x40408180330036)) (q (w 0x8e429385cd00de 0xddc0e3804d00a2 0x5340bc81dd115a 0xdfc19a84070806) (w 0x1054103868d1412 0x1dcc23e847f0d6e 0x72433d85fb1012 0x7de0e680b503be))) (q (q (w 0xe1409b83cf0a31 0x81e1b486a103da 0x59e0b3816901f9 0x99c05382e50201) (w 0x42c0bc85cd0dc6 0xbbc2d581b30a0a 0x1aac2fd828706a2 0x159c1b481cd0392)) (q (w 0x2c43fa864a8367 0x22b40268527129e 0x159c0d9863302ce 0x11bc0fb86c5040e) (w 0x734355867b0bf6 0x5ac0b503be 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,136903090692231),(4,963884132261617799),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(19,1080959577744744504),(22,8892123369431062618246),(26,1581239),(27,8892371075109162901638),(28,1085496166010282159),(31,1121499123834839191),(32,1121529362283692178),(33,4464630041924447559718),(39,9150666051479267647654),(50,14429634695),(53,828746454143238289),(59,299616552525173350086958587938),(60,34458075595187426402336795),(66,14429872275),(79,963870386419859479),(90,133057081131073),(91,136905372401833),(93,1116978477213294620),(107,9187564044323611082927),(111,15089733920108671393821),(116,163418362162067680691423887366),(119,8855491084561787781142),(123,247607957531446668861408256026),(124,1116998272919207993),(126,126456119214201),(130,1117010367413059752),(134,1035946125889749192),(143,7932964743439480709264),(145,80273610948643),(150,873790146729820294),(151,873792345753075846),(152,873796743799586950),(153,124804368777350),(155,14905419600110310195234),(156,873791246241448070),(157,873793445264703622),(158,873797843311214726),(160,1040455770481967273),(165,1026919682631073959),(170,14362787926),(174,10847144912192706764806),(177,8633940996796946661425),(181,1040455773166362759),(182,1859771),(183,113260302065808),(184,1035923583082487942),(185,1035927981128999046),(186,1035927981531652230),(190,108807751488354105841958982),(191,1747451635363708962),(193,56631425966121),(194,9150449851754554531870),(195,64986847196284368912072768),(197,16712081577),(199,1116988925526868112),(200,128102769434758),(204,1342097980676988938),(205,1342130966025822218),(207,1058442681200779430),(211,1053937981860438154),(212,1053944578930204810),(218,136351656902710),(219,9150296712868308394014),(221,1053939631262097546),(224,136355549724784),(225,136905372786861),(226,8634112172070995091520),(227,130304208887976),(230,16241770610),(247,4966309907),(249,544992186337779753),(255,1116998273187889209),(257,59380809195562),(259,36573695689430587268153361),(262,1085469776858718353),(264,8523413693780991533227),(265,36574212351398585620332562),(266,132506654736553),(272,1378131176279400466),(273,34456821063449881121734662),(274,9187505472239016763564),(275,968375087236817043),(279,136904701403248),(281,837769598330101906),(282,1089971177462849682),(283,35737282355225),(285,168229104672791),(289,75264524642111064458494120),(290,532533),(293,1085473625216540847),(301,68915745429563624255717533),(312,63779392643122),(314,8523413693780991590577),(327,269903271019470618472619507722),(328,8855473101504662151302),(330,1085495065290563751),(331,118479157797546218477649944),(332,1080966727188471920),(335,968376736571383955),(336,1117019163707261062),(337,9150666030035837517881),(347,9187505471138766872729),(351,614076899472173896322188918918),(364,1117019163908825222),(371,74961887282251849790324851),(372,1837523628850692121),(378,1695939),(379,8412584596256037658792),(380,73148646090739951635513370),(382,30226318708691662163992582),(385,29922832695026112912244742),(387,1974501),(389,8560329705974331457736),(390,36271464324609369694552088),(396,9150670556728431075526),(401,1049465170840576134),(402,1468220762757849094),(403,1468229558850871302),(404,252569994332926266641738121222),(405,133055337062601),(406,1085494517682479240),(407,15704121379),(408,133056410869961),(409,1819512526527094794),(411,118211795673235),(412,131957099454534),(413,8523413693231168536710),(414,1035941177416278150),(415,8486466158039662133442),(416,9187559539076192723097),(417,896308694488260742),(418,105563719991318),(419,69520318722563165909467200),(421,30226244899195717102485510),(424,4362534941),(425,11878801464),(427,32040223946947669793529866),(429,68916594069877852527411339),(431,128656552321162),(433,7181451341),(436,8120705077),(437,579425459774610574543091679366),(440,130307833176236),(451,2292159898610373250297334113517585),(458,1522279351986053138),(462,133605092483219),(463,133055269994707),(464,134706416476306),(465,133055269986450),(469,4427732047428152033346),(470,117269494144196338226946082),(471,1080949677777739803),(472,9187559539076595622088),(473,927844335696650318),(476,9150427321111833264248),(482,4361193490284192125157977699016768),(490,9187564032778806100141),(491,517967838250942491),(495,73148424671281320302018674),(496,1810633),(497,1810588),(498,1121530460318908568),(500,9150517401899869716600),(501,15705358563),(502,1062978720112394410),(503,16242262243),(511,2040037),(518,596756014607177867081553363110),(520,8929061901823173116039),(525,5838921759),(526,136350045757470),(527,1621357445551800360),(528,36271648864092855810228258),(529,1621361844068098088),(533,8929093410523795677211),(534,136905372541043),(536,1080970023978008600),(537,1080992019110232232),(538,16242098277),(539,9150666051479267508390),(541,63779392806994),(547,1837523629387644994),(552,6789217054780376113288),(553,74962330121229603585056975),(558,9150639005687683407902),(559,133054799429658),(560,13429734148749316948012),(562,9187564045425672847533),(563,9150233642134036430864),(564,1053968769125081187),(565,131957302050988),(566,1085497268139204777),(571,1121496924475826326),(573,1053955573105803290),(576,1085495067303846033),(584,132506654875817),(585,1121499123901980838),(586,517972787932553258),(587,136351187198072),(591,131955757875312),(594,133052786163776),(598,136355885498548),(599,134706416484532),(601,1425454),(603,13893156939),(621,14351864145614343323654),(622,8121114732),(623,14499438098204019736582),(624,864787346394153112),(625,14315123789751604543522),(626,282280554021248159845097685010),(627,14942159955973048975366),(628,15089733908562725388294),(629,15089887040847405711394),(630,7718191139),(631,14499591230488700059682),(632,12064621012759039246370),(633,73148646198857136064692274),(634,3186983),(635,123617129618057371381465122),(636,3186987),(637,1787984033285242946),(639,34760565381078105119539234),(640,1841997539315113994),(643,3186995),(646,3350835),(647,73148646198845036336513074),(649,80273610948709),(650,36574249303445074409349167),(651,3285329),(653,711649014735487006),(654,1837523629186318402),(655,1035908187906162790),(657,75264635151416730911121516),(658,262466865186225991416331452422),(660,14429634634),(662,3793268689012322036453981262340161),(663,1080944184179867760),(664,594280738807008908822534692914),(670,702641815480746012),(671,133605092679827),(672,73148498557346151113310342),(673,1116972981198831736),(674,1053922586415644778),(675,614090803558139176332473483398),(677,113260167823388),(679,132506856521931),(680,63228495716405),(684,8929174493463661822102),(693,117658214400028),(696,684627416971264024),(703,131953677688944),(705,86867257745438),(713,1026919683100868776),(714,8855301933380122583070),(718,7181320271),(719,927828395126571086),(728,2454431560583041301546289728946210),(729,133606837706953),(733,842260551895662620),(734,1035946124077547667),(738,126454441672806),(744,8121114684),(745,508942495175229478),(747,819735405792378934),(749,102264380407942),(751,864778550032515136),(752,544971292731105297),(753,47832447049757),(755,927821796849270862),(757,1747451636638908482),(758,163424407602926079720237907974),(760,128656753656006),(762,1085494515534741673),(764,15089828501748160126986),(766,15089887047995372142626),(768,11878801468),(770,102265050898493),(773,127008023109779),(774,1040449725315375251),(777,130306021105862),(778,517972787932618802),(779,136904768495785),(780,2007100),(782,16712007740),(787,292764214899187734),(789,819754099772031030),(821,1121528813869080636),(822,100617461899411),(827,72539681625894415052931112),(841,8892123340291521175594),(848,66524815892497),(867,864786795631353905),(868,118211392823431),(869,1121528813870080169),(870,136354878128230),(871,136355549216880),(873,131956831551590),(874,131951999713310),(875,7637816825065182904384),(876,1121529913448865973),(877,118210788909194),(878,74962256293719262832951494),(879,463901001410535466),(880,62126769504303),(881,544971292731129894),(882,4243201540348925132806),(883,3691241497),(884,1121528814205984944),(885,559606930624056423382736355374),(886,1035945575932575944),(887,963850593868234838),(888,819742548590772270),(889,864771402066083904),(890,127008023109834),(891,132506989371448),(892,1040432131183337622),(893,136353804632118),(894,7932924192900087103622),(895,2434136757675242939008448914014232),(896,33853797224860848480419874),(897,864778549428076608),(898,8929061902373466005673),(899,8634112159971199967296),(900,1085473625686343855),(901,1035945575932559499),(903,102265050619931),(904,1035945575462789254),(905,4362469405),(906,1053928081825734717),(907,15503745190),(908,968376736504135827),(909,8633787858466026315806),(910,9187568551774012473544),(912,128657222991978),(914,842274297670262931),(915,14429634586),(916,102265252945936),(917,35737886384145),(918,132503567728809),(919,7084382987553988771984),(920,130307833036972),(921,136905439903956),(922,9187564043226314096814),(923,2170465435547780508135207559380998),(924,1116979576859156510),(925,8892357563211104788655),(927,9150639008432972570679),(928,8929260076152112398536),(929,16107651216),(930,14428659738),(931,463924642386993199),(932,66524816007216),(933,277330306866118619196358516770),(934,16175136817),(935,9150638988642702975007),(936,1080959577744744497),(937,1080969473349263407),(938,7584178236),(939,136905372786872),(940,6862904954079951724593),(941,118211393167499),(942,8855279415932480438384),(943,1053955573106229278),(944,1116998273120706712),(945,9150296692528819617822),(946,16309026880),(947,1121530463741853896),(948,30225580753343275612758033),(949,8486326530506415587462),(950,70730646913613290787160114),(952,62129588420682),(953,136905372786864),(954,16107651151),(955,1040449725517127830),(956,1085494518957400233),(957,14430126215),(958,13893189767),(959,8855491110950671286320),(960,8486331036855090659496),(961,47832447049754),(962,544997684231815238),(963,1080977170065604742),(964,136904701657257),(965,1040455771153162409),(966,75264524642109967228846280),(967,118211393020039),(968,136905574195431),(969,3911160149773885464586),(970,846779546229489707),(971,391843957598208031),(972,127008023134415),(973,136905372827879),(974,109408387129382),(975,118211795427475),(976,14942159955973921529862),(977,9187564044322335940742),(978,66528171532317),(979,122105197422654854925770786),(980,7158129430352400441490),(981,33853944816845430664478764),(982,4280149086539709317186),(983,83572548100112),(984,102265252978704),(985,98414076256354),(986,8120705084),(987,16711614581),(988,8486322015906839584791),(989,113262583488576),(990,118211594150041),(991,7785554027),(992,133055337103558),(993,253981),(994,1049465169229701254),(995,14362820760),(996,7181295642),(997,13318999609771288756258),(998,66528171925611),(999,1121530463808970936),(1001,1089975025887764626),(1002,56628540203050),(1003,869294794177167376),(1004,5838725145),(1005,136905372393641),(1006,544992183451983894),(1007,1040455771018895529),(1008,8560329705972183711912),(1009,8929061901822569136274),(1010,8929264565456209174663),(1011,1080992564033462302),(1012,131955221332032),(1014,9150454359204419666040),(1015,136904768495769),(1016,30225064158939170161885194),(1017,62129588420687),(1019,128100017422374),(1020,136905506611381),(1021,134706416484541),(1022,8707921675160735064239),(1023,131955221053470),(1024,7084346957107501006992),(1025,136904768422005),(1026,30238650351641),(1027,136905573720217),(1028,136905372328105),(1029,869297544769175725),(1030,15503999111),(1031,1121528814138663081),(1032,136903493427381),(1033,14430101639),(1034,1085496714625147046),(1035,517970587835555862),(1036,6899902026121131114550),(1037,1080959577744744508),(1039,1103514961828012178),(1040,1116992773347090480),(1041,132506990272685),(1042,873796744135131270),(1043,30225580753343826241011743),(1044,1040432681274695830),(1045,8523413684433464967302),(1046,100066027823135),(1047,968361341193633816),(1048,1040455773166624934),(1049,69823804979453883109982342),(1050,599232499111764944048062873734),(1051,2089335797133173826439968242941962),(1053,66528171851832),(1055,824246153117778006),(1056,58639691477383589835980938),(1057,1121528813870399654),(1058,1049465171377447046),(1059,9150404802564007854200),(1060,127008023109826),(1061,522480785875066930),(1062,19948973322278186973741062),(1065,12684566643),(1066,257522661701004388670296932428),(1067,102266662387880),(1069,56826413423925238221193362),(1070,810742502202261534),(1071,864790096045736000),(1072,58035339234529919429312576),(1073,133605092925590),(1074,7084391984856363483200),(1075,15772082240),(1076,16107815056),(1078,136349912072220),(1079,96217938935824),(1080,69521167556555820678430767),(1081,7932924197847889428614),(1082,532372856547274895651708911754),(1083,968374535870103697),(1084,7158178974346951868550),(1085,8634112154473641828406),(1086,8486322008206566809616),(1087,56826413423925238221193367),(1088,47830836396051),(1089,68915893003516763687829651),(1090,8486367065094702358570),(1091,1044962120163614886),(1092,1040432681274704047),(1093,113809252556830),(1094,127008022667399),(1095,1035930181090803759),(1096,1121523315976298665),(1097,58639802126322834567553158),(1098,1837534626181881896),(1099,35737819283481),(1100,517972787932479526),(1101,14429773959),(1102,132503836164269),(1103,7158178969948368552070),(1104,16644751512),(1105,117661569843278),(1106,9187564043223428407462),(1107,69519064483545852848431127),(1108,1085473625686343726),(1110,96768768655499),(1111,1035913683047817277),(1112,117658348363806),(1113,136905372336297),(1114,16644751546),(1115,8892199938323725557814),(1116,131955221250102),(1117,517972787999858726),(1118,128106460790951),(1119,8744810635517526139046),(1120,118207567192143),(1121,74962293200719305290121384),(1122,69822292202305957609529482),(1123,66528171802674),(1124,103916131229846),(1125,599232499111769452597506064552),(1127,16175112368),(1128,8855473083357954695207),(1131,113811198722078),(1132,1121523862846480534),(1133,8855473083357954695210),(1134,9150639029324163661929),(1135,1116991675178483832),(1136,107214665932886),(1137,13892640814),(1139,58830449401898),(1140,1053929179525505054),(1141,8597034021494373867689),(1142,68915893012529460567990440),(1145,1117025762320228430),(1147,9150675030637351862389),(1149,74962256293718160435437736),(1150,8412557571359201657000),(1154,134706416476340),(1155,1090003059340124272),(1156,30225396227355194209665034),(1158,1116992770998689846),(1161,1012654900665982928595003260938),(1162,544998784414605372),(1164,6936818045461833425043),(1166,8486322025807343861928),(1167,62126769430557),(1168,75264044855604722401665196),(1170,132504909906093),(1172,6936818046012461760659),(1173,8597218666330316988586),(1175,1040432681274720431),(1177,108809485518330779562426408),(1178,74962330121231253120090162),(1179,136904701386921),(1180,1761415),(1181,1121521114201645228),(1183,824246153117777944),(1184,810742502202212376),(1185,1053941280395296874),(1186,1026919682631098536),(1187,8486430115490425069607),(1188,75264524642109965081100456),(1189,9187523489386238115992),(1190,12483494009),(1191,133051108499570),(1192,1837523628649365529),(1193,16644522136),(1194,136901480063142),(1196,9150620988537844391975),(1197,391843957598109727),(1198,62126769537071),(1199,7932973744041330139274),(1200,864778549360853016),(1202,1040455773099507878),(1204,1237023),(1207,136905506693301),(1208,117570471175457090184601610),(1211,279804675123336585552798818338),(1213,108807751488354105707266086),(1215,123314861323729655803740198),(1216,19940691821695221934719340174572306466),(1218,1121496924475957398),(1219,66528171712562),(1220,3911160149773885464603),(1221,136353267253265),(1222,136353267449943),(1223,75264229273503114548084790),(1224,247614304428857102266599227409),(1225,1040455772025577647),(1226,35737819226129),(1227,927827290380312637),(1228,9187564032778806075537),(1231,136905372278929),(1232,56628540211247),(1234,7718232090),(1235,128653330300959),(1236,630810),(1237,34760565381070958293868591),(1239,9150404794861318799407),(1240,7158165463545855164550),(1241,1080949679992610877),(1242,1080949679992332315),(1243,123617129618057371784257570),(1244,63227757674522),(1245,824241199543353391),(1246,9150638968851158327395),(1247,66524816048183),(1248,8855473062466562695215),(1249,136353267449976),(1250,1080949676838420527),(1251,11677335590),(1252,544997681681326127),(1254,136905506594969),(1255,1080992567254687822),(1256,9150512902143969075257),(1258,58829375266827),(1259,1026919682966642856),(1260,4243233079294842822703),(1262,136905372786883),(1264,1080963428250927248),(1265,131951865233439),(1266,9150512907648506642489),(1267,136349643571216),(1268,136353267515536),(1269,1049465721200107670),(1270,136355549659288),(1271,126454038577239),(1272,136349106503759),(1273,1080992567254433852),(1274,63229099958351),(1276,66498041350774506225090708),(1278,1117005970238840984),(1279,282280554021248159845097685015),(1280,1089987120515678387),(1281,282280554353289553171869614098),(1282,136905372475561),(1283,896279554946818086),(1284,133054732566642),(1285,127008023109782),(1286,118209513701523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577435,get4 s2577435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2434680550acd 0x73405a86c106fa 0x24841ef8708816b 0x1dcc23e892b037a) (w 0x1ab40b3c47f1012 0x1a320d9c035039a 0x6cc360837d00aa 0x198425281cd0ace)) (q (w 0x59c36041b3816a 0x73435681b30712 0x2d43308035094a 0x198408d894e82cf) (w 0x28240b386c5016a 0x6ce373858a82cf 0x17340d9842b08bd 0xd4319816700c6))) (q (q (w 0x2d60e680b50cc2 0x59e01a8865030d 0xfbc0b4847d009d 0xd4303888910ce) (w 0x194c1a78376830f 0x264c18e88670cba 0x19520d9c0350c0e 0x18c41885b90fb2)) (q (w 0xaa42bc81b3039b 0x219c1f78169030e 0x22fc01a86071112 0x181c433816903ae) (w 0x15e20c3c2c5006a 0x195433181b3879a 0x218443a829d0536 0x7de01a86510346)))) (q (q (q (w 0x6a409d80b10ec1 0x7dc328803b006a 0x1be449780290f16 0x219c1f78993030e) (w 0xa601a860702d2 0x217c45688c50689 0x5a432c829d13ae 0x24bc3c586f9012a)) (q (w 0x181c43383ef030e 0xd12014c029006a 0xd4303809500ae 0x2c40d98654830f) (w 0x217c0c3813d018a 0x1944331843703fa 0x20340a0816903ba 0x181c014886707de))) (q (q (w 0x3041a240b1806a 0x155a0c3c095006a 0x7de32981b38702 0x61c379805b008e) (w 0x96405884b10dd6 0x219c1f7880d0802 0x194a058c0350c0e 0xaa42bc8381039a)) (q (w 0x7ec32f804f0aae 0x1be4124885f0e76 0x7740a080b11052 0x5a432c83ef0052) (w 0xa601a88670c0e 0x24bc44482290e75 0xd43b280288163 0x61e26480b48053))))) (q (q (q (q (w 0x2d20e6c4cb0169 0x7ee26583c3140e 0x22ea114c3e70fe5 0x37408042e5882a) (w 0xd1607885cf066b 0xf7e03181030b9d 0x11121f4c06107d1 0x115c16a83e70fe2)) (q (w 0xbc435f80e70482 0x1abc26682f30202 0x132c05a81770392 0xd14441866303be) (w 0x16c03085430d62 0x1b0c35c80630b9e 0x63444381dd0402 0x1dc20bbc68103ba))) (q (q (w 0xf9c44c831d096e 0x133423f86bf0d86 0x5840ec81890d72 0x132c05a8177029a) (w 0x6ac4ca838682ef 0x1b0c2b484a10946 0x15424488df0cc6 0x86c11588830e76)) (q (w 0x24a41658635123a 0x1ac42ff86af0cfe 0x2d41f3840102ee 0x133435f83450996) (w 0xbc40ef825a8313 0xb3435887c30b5a 0x6241c3c7ed0cc6 0x2ac1ef418982ee)))) (q (q (q (w 0x5dc1c343df8d3a 0x22c3bb83de884f 0x24a41658635104a 0x1a040c486b9084e) (w 0x6261a2800d000e 0x24743bb87970d39 0x18d446f82bb03f2 0x8b4412808b0456)) (q (w 0x3400386810436 0xe1c16541f984fa 0xd140bb818903f2 0x5dc03185ce82ef) (w 0x13ec27e417787d2 0xd3c22481898332 0x66401883dc8333 0x116422d859d071e))) (q (q (w 0xf9c1a784490886 0x132c05a84cd0d7e 0x724357867f0d72 0xdda0fcc1770d1e) (w 0x1abc33f80010652 0x19fc22c8189069e 0x110c0d881c90d5e 0x135a000c8e7069e)) (q (w 0x1cec23e4189859a 0x1efc26986c308aa 0x11c4f843298d62 0xb2c194822b0a86) (w 0x5ac00084850312 0x5dc347843907de 0xe4434e838f0906 0x1afc2ce81f90802)))))) (q (q (q (q (q (w 0x1a3c26584cd016a 0x11c2a1400182ee 0xe9c2ce4189809a 0x7407384db0bd6) (w 0x40c1bd83770202 0x173c2ff86af0cfe 0x133435f834f092e 0x15a40c4806f0d1e)) (q (w 0xa6c4a241899316 0x16341168273054a 0x1ac4055809d0c6a 0x37c2d64273812a) (w 0xea4046808f0a3a 0x9842468489071a 0x1abc33f831d0812 0x16c03085430bfe))) (q (q (w 0xde404d858d012a 0xd2438c86350592 0xf9c224844506ca 0x1a7441886b9016a) (w 0x16c030854304e6 0x76c24b85cf033a 0x133435f84cb07de 0xb140c481770326)) (q (w 0x173c081818902ee 0x245432f4061892e 0x27d435d408f8cba 0xa6e46e86ba84e7) (w 0x197a152c0e51101 0x7f40cf4329868e 0xd163fb84c4833f 0x2d21a3c4a90169)))) (q (q (q (w 0x120c25743658932 0xea624183ee870f 0x8d21efc48f0169 0xe5c05a42358906) (w 0xe6e1cd80b4872f 0xe8a1cfc483073d 0x120c26743a38906 0xfbe24184ac87d3)) (q (w 0x2d2213c4a70169 0x120c39942318462 0x117e24187c08857 0x1f92198c4830661) (w 0x1fe405a44858906 0xcae241832a891f 0x20d224cc5b30169 0x120c3f144a58906))) (q (q (w 0x12a6241871c894f 0x241a256c4830ff5 0x120c47b44af8906 0x114e2418452896f) (w 0x24d2264c4831195 0x120c38244cb8906 0x13ee2418558899f 0x1f4a27ec4830a81)) (q (w 0xe7405a45038906 0x141624188f2873b 0x2d2288c4830e81 0x120c40f451992de) (w 0x150624189048a4f 0xbe22acc6d90169 0x120c27942f98906 0x106241804089e7))))) (q (q (q (q (w 0xe82287c4830a1d 0x14fc05a43a18906 0x10d624184348a7f 0x2d2208c4830821) (w 0x120c500456790c6 0x2c605880b48907 0x271a05ac9cd0169 0x7d417945738d8e)) (q (w 0x23b4475847e8af7 0x11fa2c5c205119e 0x6744954591840a 0x233c01a84251242) (w 0x1c242c8818f040a 0x63e08981110b16 0x18c0c7811310d1 0x151406e87c8831f))) (q (q (w 0x3cc03185e7099a 0xbba2c5c0f100ba 0xdfc4374591850a 0x166e02e80630bce) (w 0x22f430e85d10001 0x250c0df81dd0db6 0xb340e6858b04b2 0x1afa000c4cd0586)) (q (w 0x412787a50982 0x12b40c7865d0b4e 0x50406183c10732 0xb0c0e684cd0752) (w 0xb8417189428003 0x13341d481410002 0x1aea000c2c3039a 0x58c35f891d1166)))) (q (q (q (w 0xbbc178828703be 0x96416682c30002 0x133432e859b00a2 0xe042b14001831e) (w 0x11fc191845e82c7 0x75c34481630d76 0xf041cc808b0596 0x30c031805100ba)) (q (w 0xa1c41d41638b16 0x1aec42185a3892e 0x158c44384150702 0x13340e683a900a2) (w 0x76c50682ca8b57 0x63c32e80150b56 0x162c06180630d12 0x40e684cd02c6))) (q (q (w 0xe6422f40018b36 0x21a421283c10646 0x12ea0b1c1cd0186 0xc8e32989d10a0a) (w 0x168a1e2c3c50399 0x18c02e841502c6 0x30c1e281cd00a2 0x58e0c7858b04b2)) (q (w 0x7d416883e70e01 0x1d24177848703da 0x141419183c1071a 0x14403185e50ab6) (w 0x96406183c5039a 0x2304258818f0b16 0xe6421541ed8186 0x7b40fac1890782))))))) (q (q (q (q (q (q (w 0x58c06181cd00c6 0x7b414381f483db 0x9640e683c502c6 0x162c0618063031e) (w 0x175a000c59b0002 0xdfc2a9416390e6 0x7243788051031f 0x59c116852c83db)) (q (w 0x58c06181ed053e 0x15c2c5805d0002 0x7b61f384448003 0x80a0fac6870d12) (w 0x113c0fa819308aa 0x432191c4550326 0xc5c18883c58a22 0xc5e22781bd0e62))) (q (q (w 0x1afc24d82b70981 0x1a5c39083c909a6 0x11540de83fd062e 0x3ea18bc44f0646) (w 0x7543b943238126 0xa5420741d59086 0xff6101863c852b 0x1374282874f0e71)) (q (w 0x76c19d444589a6 0x75422a84450002 0xc3c406812f0646 0x69c14a8429038e) (w 0xdcc23583170752 0xb2416183710e62 0x6f4227803b0352 0x11541fe8646852b)))) (q (q (q (w 0xa540e6844f0326 0xf9c4d3871a852b 0xf0218bc5c50806 0xc5c07d808100fa) (w 0xdcc18883710e22 0x1df40978379063a 0xb0c0e682c9061e 0x11fc20a80630352)) (q (w 0xec0d3836d03ae 0x6f422782950e62 0x25437c882c80fb 0x2063e181030b42) (w 0xc8c040845d0b81 0x8440ea8215038e 0xb1403183a900fa 0x4bc16481cd0586))) (q (q (w 0x1df40d481a703ae 0xc3c1b683730076 0x6f422783710e62 0x113c0de846b052a) (w 0x206210847280fb 0x187a0d4c4fb0781 0x6f6323864513b2 0x196c32e89d90c41)) (q (w 0x846073810083ab 0x247210ac1e51301 0x1ba209fc13f033a 0x714329429583be) (w 0x1c0c02581b2838b 0x1bcc02281b28623 0xc2a0d9c7030622 0xc2e1fc831507f6))))) (q (q (q (q (w 0x90a188c0951375 0x7f43ab879104a2 0xdf432f42018402 0x15141a785e684a3) (w 0xc5606e80f11372 0xbea18bc4cd0751 0xc5c19d43238492 0x261a18bc05d00c6)) (q (w 0xdc618a82cb0436 0x179c0968381045d 0xb2c24b822b10de 0x174266831506e2) (w 0x5a40aa81db00ae 0x93c12984c0845f 0x93c2e88188849f 0xc2c0a5822f059a))) (q (q (w 0x626031831702c2 0x1e32047c08f0cc5 0x624259422f885a 0x94e22b81ec8313) (w 0x1312066c0cd0821 0xffc25b430b8552 0x1a9418386a90f7e 0x50c32181cd099a)) (q (w 0x26820a1c149028e 0x7ac4d0414783be 0x15340f381ce8293 0x47a0f5c88b0b72) (w 0x54437f411f806a 0xbc40d7824103a2 0x3440f580d50e56 0x9642e380fd023e)))) (q (q (q (w 0x79c01085af0b86 0x153404388d70966 0x13c2068c0350b72 0x7c19381af02f6) (w 0x9041dd81cf03a2 0xe340f3872b05e2 0x16e42a685af0b86 0x2542e08401006a)) (q (w 0xf437a40d58966 0x34401080d50a36 0xf61ba808711ae 0x21c2db83a30399) (w 0x146c024803c81a3 0xf606880870f1e 0x50c3ad835b06f1 0xf64b4803c81a3))) (q (q (w 0x34a06ac6050c6d 0x34e043803d0042 0x21c01e8021019d 0x146c1ae83788043) (w 0x25401080bd0206 0x8606983bd010e 0x12d413e84c30b9d 0x55c4ec8267082a)) (q (w 0x1c6c24388d70966 0x2f62e4838d0742 0xe5c06888130a35 0xc2404a85c7017a) (w 0x8406983bd010e 0xc24424803d0b6a 0x1b82010c96901a6 0xf62e585b9030a)))))) (q (q (q (q (q (w 0x21e31883890aa5 0x2262010c1070041 0x175c28f854502ae 0x61c1f58364817b) (w 0x3461058924819f 0x1b72069c1430635 0x50c009411f8286 0x3e0a1800e8027)) (q (w 0x23f20a8c1430b25 0x50c47641858286 0xc1e0a1894483d7 0x248215bc143056d) (w 0x50c12d43158286 0x8960a1822484b7 0x10320a5c1430295 0x50c12143178286))) (q (q (w 0xbde0a182f68487 0x802058c1430161 0x1cb446141438286 0xc6e24d85228403) (w 0x282a193c25f05e5 0xf621adc7990042 0xc5217fc30105fe 0xc06102875708ca)) (q (w 0x244a1aec1e71375 0x40c1b2c2ff012e 0x195c2bc82e90422 0xdc617f85b90bba) (w 0xdce21c87070891 0xe060f081e509d5 0x1eba1d1c11b0b11 0x25da1dec49f0712)))) (q (q (q (w 0x42c03443eb85fe 0x13aa1fcc00d000e 0xbbc11b81e1047a 0xa1444b82e904ca) (w 0xa8c17743fb85fe 0x279437043fd92ba 0x18a441343ff8d16 0x40c0e88125064e)) (q (w 0xdf41ff440385fe 0x1c52208c2eb081b 0x133406e80eb0f92 0x25c2075c2cd0596) (w 0x108617f81010062 0x192421080eb0b95 0x8f41d681d30326 0x99c13187490436))) (q (q (w 0x18c446886c30546 0xffc20886a70bee 0x26ca075c2eb07fa 0xff415180270216) (w 0x402013c1c905d6 0xf44b881d30062 0x99c11e83ad004e 0x23441fe87490a62)) (q (w 0x18c42fb86a70392 0xbfc17582a30d86 0x2545058154804f 0x9c31881030836) (w 0xbae00084b2804f 0x1eba1fec9ef0d29 0x46c434441186fe 0x111629c841e8843))))) (q (q (q (q (w 0x2642227c3e70d75 0x206c4ca827f05a6 0x12cc35385f70e56 0x4242d482ff0aca) (w 0x18c4088865f021e 0x43c034445d8d32 0x21a2235c00d000e 0x117622e8063021e)) (q (w 0x125e22e80010c91 0x268435a446b88d6 0x18c425980af1416 0x125c235810f0ea2) (w 0x1176088865f08ba 0xa460038a0b0521 0x1c23b88790c91 0xa440e0800d002a))) (q (q (w 0x1a2148c45d015e 0x117408782910afe 0x1922148c00d000e 0xb4c33b445d8eba) (w 0x16441e8837b059e 0x44c2d4865f046e 0x1c34580690216 0x12cc1488589001a)) (q (w 0x1aea11bc6490002 0x133435a88d103f6 0x30c12c82371416 0x7ee32480010966) (w 0xbbc166879503a5 0x59c13e814d046f 0x18c4116829f0e32 0x1c00084b303f6)))) (q (q (q (w 0xa4424f864901e2 0x7ee17f87368003 0x139a001c2ff0005 0xbfc274429185fe) (w 0xb4e17f85f8859f 0x1472235c2ff0bd5 0xbfc26d449785fe 0x12d617f84de893f)) (q (w 0x1e821d5c2ff0755 0xbfc42644b785fe 0x136e17f88368987 0x1eaa26fc2ff0b61) (w 0xbfc4b844e785fe 0x13c617f87ac89d3 0x3a2111c2ff0445 0xbfc41340e985fe))) (q (q (w 0x146e17f895089f7 0xc3206fc2ff01bd 0xbfc223430d85fe 0x147617f8768888f) (w 0x1da27fc2ff09fd 0xbfc174407785fe 0x14b617f85ec85d3 0x81a07bc2ff01ed)) (q (w 0xbfc0cc420785fe 0xbfe01a88b68333 0xafa298c0350fad 0xdc0ba42bf806a) (w 0x5d614e84c4806f 0x159645688bd08fd 0x15821ddc0ab0775 0x15fe2b1887d1132)))))))) (q (q (q (q (q (q (q (w 0x239c22181b10985 0x5a4452458b869e 0x166e0a187728b27 0xbcc16a829309c5) (w 0x74a149c36905e2 0x12cc0c98717029a 0x4cc09783051326 0x20ac0ed84128b43)) (q (w 0x168409783050266 0x168e23e86788b43 0x77c01a86f303d2 0x1f43ea81cf0c46) (w 0x147c259812f0326 0x7342ed45ab8b42 0x1cc412985a28b63 0x18ec266819d0a8a))) (q (q (w 0x147c2d8830f0326 0x16ac09781d70b42 0xc3e1e3834a825f 0x168618f82a506ee) (w 0x3de16b80f705e1 0x6da18fc31f06ed 0x1c0425d41b7817e 0x18a416782e88b47)) (q (w 0x1b9c04c80970baa 0x12ca04bc2110206 0xc841bb45ab9112 0x135624d84d48b63) (w 0x16a225ac4b50a41 0x11f43a940bb8176 0x144259452183be 0x33e21380ce80a3)))) (q (q (q (w 0x15425945a9872e 0x16ce275849680ab 0x20ba023c0470965 0x13ea2e2c0950c4e) (w 0xe425945cd83d2 0x169c07187448bd3 0x17ae08885c9022e 0x1a5c08b85e30b4d)) (q (w 0x172401a862f0bd6 0x8143b945eb8222 0x18c37385c88bdb 0x17ac2c380350c5e) (w 0x11e40e3891c8be7 0xfa406b87730a32 0xd410288b30072 0xdf434440398d7e))) (q (q (w 0xf4c01c86bb01af 0x5ca01cc5eb0b0e 0xd444d87c50c2e 0xe62f98038838f) (w 0xefc13e831d0689 0xd1604a802104ce 0xf6c23cc98907b1 0xf441a283c1071a)) (q (w 0xdd42f585870d46 0x12cc1ad86b302ae 0x1c8401a862f0072 0x39c1ab40398bd6) (w 0xdfc089856286af 0x161c01a80970b92 0xe601c86890bd6 0x161c01c83d30d7d))))) (q (q (q (q (w 0xcc22440978bd6 0x2ac13440338062 0x17ae0fe84b28893 0x1a3a0cec19d0965) (w 0x12ca2f9c6bf13ea 0x2a416745f99012 0x4fe0fe813e8bf7 0x7f62e387b90205)) (q (w 0x74a301c9f50c5d 0x1a3a302c127024a 0x18261be86078792 0x6a2307c21b04c5) (w 0x193445a894d017e 0xb542d141a982d2 0x26fc24e836905e6 0x187c2ec81ff0c9a))) (q (q (w 0x6a423784010c6e 0x168e1e784968353 0x13ec0f287b50bfa 0x1904326861186f6) (w 0x6a425986050c6e 0x167230bc1870353 0x193432383c90426 0x84e072837b0c82)) (q (w 0x18f40d486170202 0xf3c0dc84e68353 0x127426e84d706ce 0x6e621c846f0c9a) (w 0x6a21b3c12d1061 0x18f20d4c8b506b6 0x13a427144e78eea 0x6a60d484e68c2f)))) (q (q (q (w 0x6a430dc35b1169 0xfcc1fa84728353 0x188e27584468c3b 0xdec14684eb0a35) (w 0x57401881d2851b 0xf2430486c28c67 0x168e1bd85a28c13 0x17da31cc0a70205)) (q (w 0x7d2092c1250ba6 0xf3c27846438406 0x1dc25d464b893a 0x191420b849d079e) (w 0x1de2ec864d0c92 0xe2a0dcc1b90352 0xa4c26e8459040e 0x143428385170b46))) (q (q (w 0xd8c26f42078a12 0xa4e25d82d5079e 0x81c1108287137e 0x11bc1b4848900f6) (w 0x11a403b849d090e 0x176432686470c8a 0x18dc0dc81a90c82 0x6e63c780fc80ef)) (q (w 0x16b20a9c1530dc5 0x1dc0c34207822a 0x13602684b28717 0x1e5c073815b0445) (w 0x187c0ff878312b6 0x142603b81a90c8a 0x193410981b90c79 0x1dc1c581a90202)))))) (q (q (q (q (q (w 0x280c1324213916a 0x54c271438b8fba 0xe2c05384e90446 0xb543a280e701ca) (w 0x187c0ff8369137e 0x19042ec864d0c8a 0x1de03b82130352 0x18fc32683690a11)) (q (w 0x1de31b821300ee 0x77c179827d0989 0x54e03b84250ee6 0x1dcc3ab81430e5d) (w 0xdfc31e41438386 0x181427d41a98aaa 0x84e1be863c83ff 0xd2a0a9c15309cd))) (q (q (w 0x144419e83a50032 0x88e08683c30a52 0x88c31f80a90b41 0x10b40728103012a) (w 0x1764322863d0202 0xa7411342238c82 0xd2e1118076844f 0x123c22a820d08f9)) (q (w 0xdfc1bd83ab0aaa 0xd2c25886410c7a 0xd2e273807702a6 0x139a1c5c07d08f9) (w 0x88e0a980770446 0xe541ec43ab830e 0x111c31f4395876e 0xc167852b072a)))) (q (q (q (w 0x7bc1bd82110c72 0x18f430f8647069e 0x88c001c6410bb2 0x1d5a111c34b0756) (w 0x15041e0434b8552 0xa9c26743958f22 0x13bc28d82968757 0x3ee1b780fa852f)) (q (w 0x18fa1b3c13306cd 0x13021b7c0ab06b6 0xdbc08144cf884e 0x142608b870e86df) (w 0xd41d485ed0e69 0x11f430985f08a2f 0xf042a087668a53 0x15da189c3131022))) (q (q (w 0xd430f809b0a12 0xc92284c1010206 0x2ac05380a1096a 0x12d60198100864b) (w 0xc40d682910665 0x28405387d51342 0xc4a295c1010667 0x71c40a4313868a)) (q (w 0x18f20e3c20512a6 0xf622d0c645102e 0xe2446845ad8722 0x153c1bc45ed90fa) (w 0x19143a38415063a 0xc3a0dec469037a 0x16841ec80ad014a 0x2961c884ed0c7a))))) (q (q (q (q (w 0x1a1c347849d1095 0x142628485b68b43 0x1d0a309c35b0d99 0x254a327c5090226) (w 0x1e72328c5090222 0x12cc20a83c302ae 0x176c0e384bd0186 0x13c436480590936)) (q (w 0x15dc3e3864507a2 0x193c21c846f0c82 0x71e32885090222 0x24e419e81070785) (w 0x193c328842d0a12 0x104445144f1838e 0x71c278863f0823 0x61c28481130222))) (q (q (w 0x1f84225879a838f 0x19442128301126e 0x71e3278035038e 0x6f4031c0630965) (w 0x71c284864f006a 0xf5411985a8837b 0x1f1c42b839d0416 0xbd45028519006a)) (q (w 0x44432781bd0ca2 0xdfc2a641bd8a12 0xe34086420b8236 0x142408981a88467) (w 0x184c45041bd837a 0xe760e182428603 0x194428b84250ab2 0x71c0de864f0922)))) (q (q (q (w 0x71e06e89a4837b 0x12ca278c1330a8d 0x694259415f82be 0x17602e84b2834b) (w 0x12ca034c1c900d1 0x81425941dd83ba 0x69e0e481a6840b 0x12ca10bc1c9042d)) (q (w 0x5a425941a38346 0x15e02b84b282d3 0x12ca0edc1db0965 0x16c25941d983b2) (w 0x75e0eb84b280b7 0x8620b0c1610965 0x7240b842198392 0x14260e487e082e3))) (q (q (w 0x1daa252c1c90949 0x72441545178392 0x151e0e488328a33 0x12ca2acc7a90965) (w 0x2104259464f91ae 0x19660e487a28ca3 0x1e020f5c1eb0965 0x7244a446618392)) (q (w 0x92e12584b28ccf 0x12ca337c1c913c1 0x724264467391f6 0x19e63fe84b28993) (w 0x12ca33dc1c90e69 0x224c25944e189c2 0x19fe44884b28cfb 0x20020b5c16b0965))))))) (q (q (q (q (q (q (w 0x24ac259468d8392 0x16f60e485bc8d23 0x12ca18ac3150965 0xa64259425b84b6) (w 0x1a6e48e84b28533 0x12ca0ddc1c90375 0x24bc25945f58bea 0xc5e18b84b28d4b)) (q (w 0xda354c1c91035 0x50425940378392 0xbde17b84b28283 0x12ca0fcc1f90965) (w 0x5dc259406180c2 0x2c605884b282ef 0x15ca0cfc19f0965 0x227c25945738392))) (q (q (w 0x4fe09f84b28d57 0x12ca0e4c1c907f1 0x166c25943f98aca 0x164e2c984b28acb) (w 0x12ca2cdc8230965 0x33425943ab8756 0xf2c1ad8154819b 0xd40de861e8967)) (q (w 0x6f403b85b6837b 0xe2439489528d5b 0x1ca42bb46b18c92 0x1af616682f08d6f) (w 0x1ab2360c9610aad 0x6f431b46b18d62 0x195c21c864a8d8b 0x1ac42378187037a)))) (q (q (q (w 0x1b1e03186ac8d63 0xbbc366c10b01a9 0x1b1c0de872b0aaa 0x1b4635882870d5a) (w 0x168c27b81f10f61 0x18f43a482ef01aa 0xa1c0de85d90c82 0x193436886b10d5a)) (q (w 0x55420d85b683e3 0x88c2db46b184b2 0x1b664d086448da3 0x1b761fb83f10911) (w 0x1b6632481e90db1 0x1552374c1bd0c6e 0x6f431b857b00aa 0x1bae12f81028af7))) (q (q (w 0x101c24584151005 0xf0c1e0831d071a 0xc32378c269012a 0x97408146f5874a) (w 0x9f437586f10df3 0x16dc11186b10af6 0x19140f881bd0c6e 0x1d642cc42238c92)) (q (w 0x6f431b835105e6 0x15dc08787428af7 0x1924111857b050a 0x61c37481bd0c6e) (w 0x36c08a83428447 0x1e7c15780b308be 0x215c04986e70aee 0x5cc02d819f0bb6))))) (q (q (q (q (w 0x17e43a2870f1026 0x88c0f882590b6e 0xf6407387928127 0x5541c88783078e) (w 0x19042db80930167 0x24e1ba843904b2 0x10e43a283330205 0x24c05986450bb2)) (q (w 0x10e412c86410b6e 0x1054215409386ea 0x176c18e8399080e 0x1b241a283c30782) (w 0x26941e384788167 0x2cc0aa81738722 0x1914031815700b2 0xdd421c82590c82))) (q (q (w 0x24e0c3809303e2 0x118c1ac867908f9 0x6f436886368167 0x1bd2199c093033f) (w 0x43406a85110b22 0x5542aa842d0216 0x18f41bd80a506fe 0x12c412c81bd0c82)) (q (w 0x7c404983330d8a 0x198a049c1870446 0x4244a940a58792 0xcce06a84d68447) (w 0x6f4326849d0446 0x101e18e85188687 0x24c0de836f02a5 0xdbe0f4847282a7)))) (q (q (q (w 0x139c215c0550e85 0x18dc0a985b688bf 0xe243d84153837a 0x18dc324895d01aa) (w 0x54e22f8153037a 0x1d5c12182af1295 0x9640de84250316 0xabe0a981f10126)) (q (w 0x24c0f881c302a5 0xb444844093855e 0x7c622786b482a7 0x197c32982290cb9) (w 0x1b6422f42af8cb6 0xd6c0cf444f8d8a 0x106c0aa444f889e 0x16dc12c844f08bf))) (q (q (w 0xe2414286b6889f 0x6f431b844f0af6 0x49c092444f8c92 0x11e616a808088e7) (w 0x9fc23c44e788ae 0x27240f486e112ba 0x108e3e5842288f3 0x14460ca81e10dbd)) (q (w 0x1466331849d0a1d 0x6f403b83430b6d 0x13a410f82648687 0x14e44bd815b0522) (w 0xb542fe813709c6 0x12220adc2ef05a2 0x9f437c84e38f6e 0x15544ca84b502b6)))))) (q (q (q (q (q (w 0x11bc2db819f00aa 0x176422783430962 0x6f431b86470c82 0x56e322809308d2) (w 0x22cc34d81930d25 0x6a229cc2f303be 0xa142bb810f00c6 0x18dc322815b0a72)) (q (w 0x24c12c81bd0c8e 0x8520adc44f0686 0x85617782f305a2 0x9fc2bdc2831301) (w 0x19140ab8511042a 0x1904323863708d2 0x113c23781bd0bb2 0xd0c258815b0126))) (q (q (w 0xd0e366855482b7 0x5e409b84b70e89 0x1e5c13180a702aa 0x19042ec825904ca) (w 0xbbc16a82d105e6 0x13920bcc1bd0c6e 0x11a64ca81030142 0x11a42aa80550005)) (q (w 0xbbc16882d502f2 0x1764049815b04b2 0xe0de86370c82 0x13020bcc5eb07a9) (w 0x17e40bc8857068e 0xc13e863b099e 0x6f403b844f02b6 0x26fc11180d48007)))) (q (q (q (w 0x88e0de86370c9a 0xd1e2fc838b0d35 0x225c42b80b50aed 0x17e41a381df0bd6) (w 0x96400185b70446 0x113c0de863702b6 0x2d44cc88568007 0x267c0aa85770ace)) (q (w 0x155404a80ab0136 0x96403b851d0206 0x19042ec815b089e 0xc0de86370c76) (w 0x17841a189be80ef 0x2d60de86370c9a 0x99c16881e513fd 0xd0e17782f304c6))) (q (q (w 0xe2e13e86190981 0x55c32385110686 0x19040de86370c8a 0x16dc05a815b0bb2) (w 0x1de049800300ee 0x96403b82ed111d 0x56c32081570686 0x18dc32280030a22)) (q (w 0x17640498647037a 0x1de11186ac8007 0x15e205ac5fd0889 0x1594227415b8796) (w 0x1dca111c00300ee 0xc22782f303be 0x1f3a1a1c6c500ee 0xea41a1827d07be))))) (q (q (q (q (w 0xc22782230cf6 0xe049807704b2 0x1de099812d1085 0x1dc2049c0030c3d) (w 0x4ce32f865d0e0e 0x34a111c3890aad 0x215a1a1c42d066e 0x11342cd87c70cda)) (q (w 0xf54216833e87ab 0x18ec02d85db0686 0x1ab41d580b3000a 0x18c1f480930856) (w 0x33e1cd80ce8167 0x33c0bc85f90025 0x176c24780150462 0x2cc356800500b6))) (q (q (w 0x2ce03180930856 0x90c1d485eb08c9 0x1b1c2c983ab1086 0x24c05981690856) (w 0x210c0e1893a819f 0x5a406780b10d8e 0x2c621580930166 0x2ce06082310a2d)) (q (w 0x1ab402f82d90125 0xea433d40cf8c36 0x19242e685b68387 0x6f42ec86410c6e) (w 0x90427342318162 0x314042851685b3 0xd242d640c5800a 0x176c062863f0dda)))) (q (q (q (w 0x14742aa842d0092 0x6f42ec86410c6e 0x8c40588093000a 0x77c0ff4049819e) (w 0x6f4320863708fe 0xcfe21280c58162 0x1261188049019e 0x9b41e0439b830e)) (q (w 0x211426085a9072e 0x8344cc8529084e 0x1474217855510ae 0x17642478005018a) (w 0xbd40de86370c82 0x33c04982310162 0x8c419f839b0092 0x1d0a024c5b7019e))) (q (q (w 0x1b02062c0d50216 0x2572106c3cb0712 0x2c43628049018a 0x19da062c649037a) (w 0x3044dd423188b6 0x1a341f6426d83d2 0xd64231880f08fa 0x238425280530686)) (q (w 0x6f41db835b0196 0x1240c380050162 0x19040b9433f819e 0xcfc31f843906ea) (w 0xfa40628093030e 0x14fc02c816282e7 0x1c2c2ed433f800a 0x5cc19f8499000a))))))))) (q (q (q (q (q (q (q (q (w 0x33c02480c50126 0x12405880b30006 0x5cc0678093000a 0x2c608487c68007) (w 0x1240de866b01aa 0x33c062800306b6 0x277403b40038d8a 0x1de001819e8093)) (q (w 0x32c253816909f9 0x26ea059c003019a 0x31606588770ea6 0x33632480030425) (w 0x129a067c8170bcd 0x16f41e184fd0056 0x3f20b9c0030196 0x2dc438404d809a))) (q (q (w 0x63c31240b78552 0x1a241bf8562831f 0x6a600181a8833f 0x6a403b810f12a5) (w 0x194c1bf85568353 0xcfe00181bd0427 0xd662be837f0a91 0xe640bcc1790025)) (q (w 0x32c05983c1044e 0x6a406680930756 0xf2c1ac40b380ee 0x1da1cbc10b0006) (w 0x1612058c0b30162 0xe72059c57d102e 0x129c212816511b2 0x72406680cb094a)))) (q (q (q (w 0xe5c31f439b8006 0x24c0d481090736 0x1eba1cbc0b100ee 0x18fc19f835d86ba) (w 0x31c085810902e6 0x2c40498397090a 0x126c19940b180ee 0x2c404981bd100e)) (q (w 0x6f427043338352 0xcce19980770162 0x1304330824d0991 0x1f1a19fc0cd0fb6) (w 0xccc0b9833f0552 0x5ce03b80930352 0x109406588d90729 0x6a40b98093019a))) (q (q (w 0x112c14a409380ee 0x3541f4822f05e2 0x33400181bd0d8a 0x6a405881730126) (w 0xf2c1bd80788127 0x15dc1ec83dd07a2 0x18f40848647069e 0x24c0c380030c82)) (q (w 0xe2c177400380ee 0xc06a86c50352 0x1334001c63b037a 0xd2418e837880ef) (w 0x1c1c1b9832900f3 0x1ae2049c65d0cc6 0x1cfc41d40b184a6 0x33631786bf0536))))) (q (q (q (q (w 0x94c06ac37d0d0d 0x172c06f85a282e7 0x18c42fb86a70d16 0x2c436140df82e6) (w 0x1c401984c28163 0x7c0d681010206 0x10c3c287ff0efe 0x37c06a83e7082e)) (q (w 0x134c1e78230803f 0x12bc1bd81f3043a 0x1a2c35a81f10996 0x158a00fc01f0c62) (w 0x8ac00141738712 0x6a616d8002830f 0xa0d6c2e10005 0xb1c00141a5834a))) (q (q (w 0x3ce0798002837b 0xa115c2c90005 0xb7c00140f181e2 0x3b607680028463) (w 0xa14ac2cb0005 0xb0c00141cd839a 0x6760ce80028537 0xa0d1c1a30005)) (q (w 0xb1400142c385ba 0x8b61168002858b 0xa160c2c10005 0xb8c00141a18342) (w 0xb264058002858f 0xa165c8190005 0x216c00142db90fe 0xb7e443800285bb)))) (q (q (q (w 0xa0c2c1850005 0x5b400141eb83d6 0xa7e14f800282db 0xa170c7250005) (w 0x16ec00142e38772 0xcce33e80028653 0xa19fc7190005 0x1b2c00143739232)) (q (w 0x96e12d80028717 0xa14cc2990005 0x124c0014225844a 0xfe01f8002872f) (w 0xa18bc3170005 0xbdc001439b8766 0xeae2f4800285ef 0xa004c0090005))) (q (q (w 0x7e4001416782ce 0x186030800283f3 0xa0bbc1770005 0x4fc00143b38d56) (w 0xbae1758002827f 0xa0c4c1890005 0x8dc00143b990f2 0x1d443d848c8007)) (q (w 0xe5a11bc0a100e6 0x121a0afc2a702be 0x1ae21e8c87b121a 0x3f42a143d5937a) (w 0xc06129830087bf 0xfa648a89bf0c61 0xaae15582b1060d 0xaac158c3010d9d)))))) (q (q (q (q (q (w 0x75c17d42ab8326 0x1dc0ce80970556 0x7c410e82928557 0x18c425782a30996) (w 0x3341f485f70d6a 0xa8e129862c8527 0x2c4180c7cd0525 0xa6c15580cd0126)) (q (w 0x27f2155c0770326 0x37c1f6c0bb022e 0x37e03b80970162 0x2c415784570525) (w 0xaac06f80cd0c86 0xa5206fc0770326 0x132c26b821b059a 0x1dc04b87cd095e))) (q (q (w 0xc040fc42ab83f2 0x1372180c077019a 0xc040498133087e 0x1dc15580cd03f2) (w 0x1dc00f83ec8127 0x24c03b809703f2 0x86c1be85a0803f 0xfa414982cd052a)) (q (w 0x1dc06682af03f2 0x7e06f8093003e 0x732049c37d0d09 0x1ce43df401f803e) (w 0x7a155c10101bf 0xe9c17e42af8456 0x121c1308409014e 0x7c407f89a90f06)))) (q (q (q (w 0x172c31884af0996 0x25c3e686a70d6a 0x1dc0bb837501ba 0x197a07fc01f055e) (w 0x3fc06682ab0526 0x5dc00f80dd00ee 0x189207fc1cd055e 0x1a2a130c62d092a)) (q (w 0x16e2149c6b5092a 0x1ffa155c5b50e92 0x3fc00f80dd0202 0x1d540d784c2803f) (w 0xf64276852504a6 0x29c1c183c1071a 0x3941ba8103012a 0x126c3b340ff81ce))) (q (q (w 0xabe359845709a6 0x3fc1c480550aa5 0x3fe1958077055e 0x13a4192853302f9) (w 0x18c40f8817d8206 0x3fc2fb86a70d6a 0x1dc1ba84b101ce 0x141c23540ff8e8a)) (q (w 0xf1c11f8221069a 0x21ec30a8771090e 0x106c07286310c5e 0x10d408081fd0722) (w 0x3fe03b80ff02aa 0x7c07f80550da9 0x273c0fa401f839a 0xdf414986ba81ff))))) (q (q (q (q (w 0x106442a41f581fe 0x91c25087f103fb 0x27cc26983e7035e 0xe0c34389cf0d12) (w 0x39c03b809306fa 0x1aec31c858a847f 0x39c11f81f10d16 0x1dc1db874501ca)) (q (w 0x1dc45c81f508be 0x7e00f81cd0ffe 0x1820fac0dd0e89 0x22a4123c2cd0ba2) (w 0x16ca100c2050402 0x8741e7845b08b2 0x1c1c28c81ed03e6 0x195c2ee865b0cba))) (q (q (w 0x11fc20a883a8527 0xabe143874903be 0x87426e84b5051d 0x1c1c28c829303e6) (w 0xabc32b865b0cba 0xa4e09f820100c2 0x16e217ec69108fd 0xf3c24b830189ee)) (q (w 0x134c22c83ab03e6 0x173c2e487390e36 0xa4c2d785c30b8e 0x13aa149c077003e) (w 0xf3c24b83690d42 0x13741c2862108b6 0x18bc31a85530402 0x15414985d50c52)))) (q (q (q (w 0x73403b801f027e 0xc540f588a88527 0x5f20f5c2051166 0x196c32e8707096a) (w 0x11bc2dc86570bba 0xfd4269417d86ea 0xe3c186431587ee 0xf641b083a78722)) (q (w 0x138a1a4c34906be 0x29c12e80e70606 0xa0c0818101046e 0xbc417982d504fa) (w 0x976122834703be 0x163c16680ed0529 0x1c4c17881d7030e 0x21740ef877d027a))) (q (q (w 0xa142fc83470692 0x170c2e385c90a72 0x12c402d817d04ba 0x4fc03b829303d6) (w 0x17f414b40ed803e 0xd1c0ef82f105aa 0x14e41c28183048a 0x18bc43d85530c42)) (q (w 0x3b42ea86290c5a 0xa4c0f584b100aa 0x73400f813f00ee 0x5f610f82ce81db) (w 0x14642d186390422 0x188432986570bba 0xe4c2c5425d8cc6 0xa0e2ce86390422))))))) (q (q (q (q (q (q (w 0xabc34786bf07aa 0x135c0d785008527 0x243413082110b46 0x18a431786350c4a) (w 0x4fc100825d0526 0x168c0f983008403 0x173c2df871b0756 0x16d42d785c30b8e)) (q (w 0x1dc076801f0402 0xa0c32e4201839a 0xf1212ec6530e0e 0x554186842d074a) (w 0x106c34281cd0962 0xf9c29c8363050a 0x7ac12e86870d12 0x1182141c1cd027e))) (q (q (w 0xe3c16a84d30b3a 0x14ec24b817f0942 0x39425b82cf093e 0xdec31c83150202) (w 0x974141832f0422 0x4fc0f581cd08de 0x110c122828e81cb 0x14e41a782110306)) (q (w 0x21ec312862104c2 0x394314862d0c5e 0x39609f81eb039a 0x1d7c1bd8285074d) (w 0x17242df85b90a72 0x3942da85c30b8e 0x4fc0f581cd0962 0x1dc076801f0402)))) (q (q (q (w 0x238c07e8060803f 0xf2434140e5803e 0x125c1c7859c81db 0xdec10881ef059e) (w 0x67c076834f065e 0x6449c88b1086a 0x7e2026c0fd009a 0x1a3c35f84950326)) (q (w 0x1dc00f804d0d72 0x5ca026c1cd01ca 0x39603b829900aa 0x155c0a984a103f9) (w 0x1d543df8355069a 0xf9c3b8838904a6 0x3b41c4855e81db 0xdd401a83b700aa))) (q (q (w 0xb3406e829482a7 0x86c1ed81738326 0x18541c882530eaa 0x54c21a805501da) (w 0x39401a829906ea 0xfac04082f281db 0x1efc12282d50942 0x1a7c32d84570eaa)) (q (w 0xd407280ed0bde 0x5e2040c2990962 0x3960af8227066e 0x25407284770e41) (w 0x16c08185450772 0x255418340ed800a 0x54e0af819d03b6 0x1dc04080ed0b91))))) (q (q (q (q (w 0x1bf2076c01f009a 0x5e6081809501ca 0x16c0bc80e50c9d 0x25020bcc081000a) (w 0x4f409d82a90796 0x57e0af89b10dde 0x5340ec82e508fd 0x5fe081809504f6)) (q (w 0x1854223850d0441 0x5fc2dc85c1048a 0x16c1dc815f00de 0xd412c83e706c6) (w 0x5e421a8081000a 0x111c4ea82d280b7 0x1a541c283910103 0x16c2e385ef0ac2))) (q (q (w 0x3b40bc8055086a 0x1d1202dc01f009a 0x1fcc1db80ff047e 0x1ffc06a80d707ce) (w 0x27cc0b989a481ab 0x1a0c3b680ff0436 0x16c14c80d506fa 0x5fa06ac01f00ee)) (q (w 0x1a1c34483c3007e 0x1dc49c842d067a 0x11c072854481af 0x16c42c540e58ac6) (w 0xf62076c34f07ce 0xdfc072834f0466 0x24e4216807701ae 0xc41c7819881af)))) (q (q (q (w 0x110c23d859d0362 0x1c6c474849506f6 0x170c2e385c90b7e 0x121c24d880681cb) (w 0xf9c1e583910afa 0x3fe34386890d06 0x205c15285fb088d 0x57e10886b30d2e)) (q (w 0x3b40b9c9f50d29 0xdec0af834f03de 0x10d407f832f0422 0x35403b80e501ae) (w 0x73402d801f009a 0x27a2026c063003f 0x192c35f405b8226 0x11bc06ac3910b3a))) (q (q (w 0x10d40aa86070c12 0x134175807701af 0x2282026c1cd003e 0x1f242f340e5821e) (w 0x3b607880f301ba 0x1a0a07fc05d0541 0xf7a0bcc6970f92 0x3fc07980f100ba)) (q (w 0x1142026c04d003e 0x75c15b8307005a 0x1c4c0e2402d8766 0x17e401682fd03be) (w 0x424434854b027e 0x13402883590222 0x55403180770796 0x147a016c01f05d6)))))) (q (q (q (q (q (w 0x2bc02b80cf819e 0xf2c01680950166 0x7c03182eb02aa 0xf2c059402d839a) (w 0x7c02e802c815f 0x2ce1708650805b 0xaa4177815b0ca9 0xa5416680b304fa)) (q (w 0x54c01a82eb0772 0x134016805700ba 0x71c377402d803e 0x3c407982eb00ba) (w 0x7e00f802d039a 0xb62e382530b91 0x13628183230469 0x80a02bc2ab0b9d))) (q (q (w 0x2ce2e485bf0fce 0x3fe31782a30c61 0x18ba016c02d0b95 0x2454318413f84c2) (w 0x169a0adc6350c5e 0x15f20bfc9b50f7e 0x20fa0ccc9970b22 0x33e04a80c7019e)) (q (w 0x55437d83910775 0xc740ed84128363 0x114c0aa841d0362 0x73400f80770752) (w 0xea440683b28363 0x27b20e3c01f00ee 0xe6a0ecc1b10842 0xb7c20a84bb0672)))) (q (q (q (w 0x4a41f541eb803e 0x5840a586e30472 0x47c18e81eb029a 0x7c04983cf0662) (w 0x24e3a482870752 0x84431c82cf0b45 0x24c2fb86a70d16 0x1b0c1be868e8127)) (q (w 0x182445c81550126 0x6740c987e90166 0x71c03780770362 0x52a049c1cd03b2) (w 0x18208fc1a90586 0x52a0b0c2ef050e 0x23a0d6c2c7035a 0x56c21b811f02c2))) (q (q (w 0x5b40e682cd0282 0x7c03b8093052a 0x552049c2c5011f 0x5dc229811f8792) (w 0x24c00f80770752 0x13c402388688127 0x2141d4801f101a 0x584304815482c3)) (q (w 0x73403b8093011e 0x24e0ed8830811f 0x23c03e81d708f9 0x6c6301862482c3) (w 0x71e2da87c30b2d 0x76632e89f50ca5 0xa520f5c73909ad 0x34a0f7c161048e))))) (q (q (q (q (w 0x5bc1da832d01a2 0x36408b811b07c6 0x1fc0a883ef057a 0xbdc12582fb0116) (w 0x23c2fa8205009a 0x7a045c161003e 0xb6c1e040d186b6 0x25413240d38906)) (q (w 0xa1c1a983f90786 0x270c0238213031e 0x34c0c3813d008e 0x3440b582c10436) (w 0x7bc00f81610116 0x11e04780770752 0x992047c11f02ed 0x7aa055c0ab050e))) (q (q (w 0x3662dc858f05ae 0x7643b180ab0361 0x11c0aa808f0be6 0x5840f7821b0116) (w 0x8ac023c1cd00ee 0x23e4d281548117 0x2ae0aa87830df5 0x37400f8453011d)) (q (w 0x58603b83a9008e 0x58423d8335008d 0x58602380dd00ee 0x18341d580ab01b1) (w 0x1dc06e85590666 0x22c0b0801f11c6 0x9d408f40ab808e 0x7c04581770156)))) (q (q (q (w 0xf02055c0770752 0x35c2ac80890106 0x2ac03b808b008e 0x81408080568107) (w 0x3740b0808303be 0x16aa023c1cd008e 0x5a4339804f0fbe 0x13e00f804702da)) (q (w 0x1a9413e807d0ded 0x6741d48779030a 0x11c0278029034a 0x11d437b4083803e) (w 0x1a9413e816d081e 0xa404181dd062e 0x7c023804f02d2 0xab417d4047839a))) (q (q (w 0x234255839e809f 0x3ba041c18704ae 0x20a044c1030b2a 0x25404f82b70122) (w 0x15420784150112 0xa6c027809303b6 0x6941d4867f060e 0x226023819d003e)) (q (w 0xf0c04182550981 0x6941d4867f060e 0x7c023829b033a 0x20c20584c48107) (w 0x2ca041c01f008e 0x25404481930206 0x6c2041c083034a 0x252a045c0b312b6)))))))) (q (q (q (q (q (q (q (w 0x22c0aa86db0816 0x534041827d056e 0xa6c02781a30326 0x6941d4867f060e) (w 0x224023819d003e 0x1b9c19c857c8107 0x6940c980b31172 0x130412a806b0117)) (q (w 0x6941d4867f060e 0x1ae00f8047033a 0x68c035895f0115 0x1ac15b808a80d7) (w 0x104c19d831d00ce 0xecc0d180890106 0x7c02381a50752 0x7a033c1d7033a))) (q (q (w 0x19c0d283a9101a 0x106c04340678456 0x3440aa80550daa 0x3c30086f280ab) (w 0xb34163823104b6 0x11240d8406b85ba 0xc405680e88107 0x16d405982f904d2)) (q (w 0xcec0a680830b5e 0x86c24183c102aa 0x4c163829505b6 0xea40a0806b00de) (w 0x19c00f80f500ee 0xebc080401380aa 0x1ae3ff82cd13e6 0x4c03580d30529)))) (q (q (q (w 0x22602a807700ce 0x154009806b0529 0x130a035c06700ee 0x2b405982f90062) (w 0x8d4134808300de 0x52c0d5806b0436 0x2240aa833b029a 0x1dc1d48141038e)) (q (w 0x154033801f0026 0x93412484c08027 0x11c009824f052a 0xd6c047401380ce) (w 0xc600980dd003e 0x37403b810108f5 0x2032009c0130062 0x73400f801302da))) (q (q (w 0x7c1c5839c8027 0x11c2b280128063 0xbcc0144013803e 0x54c0ee81df04fa) (w 0x7c0b48047072e 0x17409d40138026 0xa600980f101e6 0x4c028806310d1)) (q (w 0xa5410d8270808f 0x1840aa849d10a6 0xc41758189033a 0x7c0c481450052) (w 0xa6023801305d6 0x732018c10f1319 0xea44b240298052 0x4c175807700c6))))) (q (q (q (q (w 0x73400f802902d2 0x46c15880968027 0x17b40e9401f8326 0x4c03b801f0053) (w 0x115c321401f8326 0x11e46d87d50d66 0x64c009807701fe 0x126c0bf401f803e)) (q (w 0xcac3a2876701c6 0x5542f1856a80a3 0x3fc08d811900a2 0x4c0c9802d0052) (w 0x3fc0238077003e 0x7e009819300ee 0x15a2014c755012d 0x211a023c6b90292))) (q (q (w 0xb342e882310236 0x211c3e6809680a3 0x86c26581190236 0x11a028c051052a) (w 0x1f0c2e540558ba2 0x8c40ad80bb00aa 0xf040aa4055859a 0x11c486405d84e2)) (q (w 0x120c265805d093a 0x15414a82db0436 0x4c03b801f00a2 0xa61668028808f) (w 0x18c44da88050745 0x14611880290b96 0x156159820f05f5 0x17613188a704c9)))) (q (q (q (w 0x824164827d038e 0x86c08c805502a2 0x1dc02882950236 0xa44f185ca80a3) (w 0x63426240298462 0x12fa02ac2b305f6 0xf841d88433070e 0x174043406193f2)) (q (w 0x17608b806104fa 0xe422b831b0f7d 0x51c35a4039856a 0xad401c82c90c62) (w 0x1540a8805d023a 0xa5416e821b00fe 0x11c03b80510052 0x3aa00fc013003e))) (q (q (w 0x2212014c65f004e 0x9c32f403981d6 0x2724129865a804f 0xb407f8039004e) (w 0x40a013c0cd0162 0x145432e402d8a56 0x1dc32d86630c42 0x187427d40398026)) (q (w 0xe4023c1e908e6 0xa400f8013007a 0xa6009801f007a 0x65c08182290649) (w 0x19740ab82531132 0x1aca01cc65b0bba 0x11c01c403d85b2 0x1462e68620808f)))))) (q (q (q (q (q (w 0x11e02385d50c52 0x55c02ac1e903a1 0x171c2da805d8b72 0x98a023c077008e) (w 0x852030c21d04fe 0x7c435d85110af6 0x197c030807700c7 0x1a9c31886b511a2)) (q (w 0x7c00980470bee 0x7ea00fc0290962 0x29c0f288bb07e6 0x40c4d0802d046e) (w 0xb2014c12700c2 0x2d425d402d8c0a 0x98a023c287137e 0x4da030c21d0502))) (q (q (w 0x276414881f307e6 0x29c0cb819507ce 0x18143ea802d046e 0x19e0ab80610206) (w 0xb3c4bf406b8026 0x8dc0538181032e 0x101408189a10faa 0xf5435f808382ae)) (q (w 0x4c237806b0bfe 0x107c25b853680d7 0x12740a7825f0976 0x60425d4089814e) (w 0x7440e981fb0512 0x29c044c08900c2 0x17bc0818101046e 0x1ae424e86b30d3e)))) (q (q (q (w 0x1ae237801300d6 0x99a045c3f30975 0x1f540fd801d0972 0x1d1c2448061043e) (w 0x1c6c0ab89d903e6 0x171c39c85cf0b92 0x186009806b0b86 0x1ec296823d0ba1)) (q (w 0x56400e889880d7 0x40c080803300d6 0x2434317806b8912 0x16d41e8887b0c6a) (w 0x1dc03085d50c5a 0x20a03dc01f0026 0x11bc302802d07ce 0x20e00984b1005b))) (q (q (w 0xbbc2b08115115d 0x9f415a81d50a3a 0x150425e84c1082a 0x26c0aa85850782) (w 0x4c081841b012a 0x20e041869f0bde 0x1f540c081950845 0x2462a8808d9342)) (q (w 0x171c2e4871b13b2 0x1dc04185af0b86 0x1ec258846f0026 0xb3426a4083803e) (w 0x11b417d84c708aa 0x135a049c2ff0566 0x136c2518489047a 0x188204fc6290356))))) (q (q (q (q (w 0x22cc04981df09f6 0x1754237862b131e 0xb3c44a40938c52 0x22ec0e8801d0302) (w 0x27c04940ab9132 0x40411b80330156 0x1754258846f0206 0x1dc317887b0c5a)) (q (w 0x4c03d80830b6a 0x94c04b401f803e 0x46c021858c80f7 0x13404d866f012e) (w 0xa5410d818704d2 0x55c0d4807b0326 0x19e03386c2809b 0x1f34359404d809a))) (q (q (w 0x13602686b90d6a 0x1ee027806d0cdd 0xe2026c1a9009a 0x27641f981270b9a) (w 0x9e066802700ce 0x55c01c80290ba5 0x1a9c031865e8053 0x9c25880290bee)) (q (w 0xf2013c23902ae 0x7a44ae86e1050e 0x9c2f786b50cb6 0x6a403d4027809a) (w 0x55c02185cf00ba 0x9c2e385cb0b92 0x1224260890c804f 0xa5410d824d0492)))) (q (q (q (w 0x21ec0d480ff0326 0x18a42da863100a2 0x4c03b80270baa 0x6a40274027803e) (w 0x65c0a786168053 0x73c0e88103032a 0x1a7c2f782390026 0x38408a85a48073)) (q (w 0x40404d84e90b0a 0xeb42b085ef0206 0x77c014865b0a3a 0x7c11c80610072) (w 0x1a7c2f78013004e 0xe603b86b30b8e 0x260201ec0131342 0x1c6c2dc81e503c2))) (q (q (w 0xa401685af0b86 0x184258803d03be 0x9c237801f0472 0x4c01c815700ee) (w 0x65411b84da805b 0x73c0e88103032e 0x18840f084da8073 0x8e425880290156)) (q (w 0x77c31485d508de 0xf44486806a807b 0x8dc019803d0c6a 0x8e408181010072) (w 0x16d431686290baa 0x1dc016862f10f6 0x7e00f8013004e 0x7a013c49d008d))))))) (q (q (w 0x1d344d0402d866a 0x172401cc9d9082a 0x172c23889a0807b 0x171c03b85c913b2) (w 0x1dc01e8013005a 0xb6009802d0b8e 0xf609381250bb9 0x37401681010b69)) (q (w 0x20342a3401f803e 0x742023c013005b 0x22c013404d864e 0x9a027c287093a) (w 0x16bc2dc805703ca 0x13c5cf0b86 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,131952066846832),(1,6567734480321101815846),(2,136903090692231),(4,117661637206151),(7,98967590600843),(9,1589294),(11,657604719695413264),(15,1035934579138216051),(16,14161666199),(19,41209962542634224293748210846866464798),(20,136902151151792),(22,8523413693780991590447),(24,1117005967957106775),(25,58830448975883),(26,1581239),(27,1085467576962695215),(28,8891848616315936235567),(30,131954280620067),(31,136901480046743),(32,1121512318041210995),(33,4464630041924447559718),(35,8523413693780991688886),(36,9187564043220945027206),(38,292764215570456599),(39,299616250256906022525111435298),(42,62126769430566),(45,1117005970238857368),(50,14429634695),(52,927820697337643055),(53,164715941728415152318235376075719550713887),(59,235),(60,13892149319),(62,1941675),(64,32342455415364324992237599),(66,14429872275),(67,131953610326070),(68,741814653790126570136343081360313081049314093421658521606),(70,19940691831600253590960520227562315810),(71,117659958927386),(72,163354646046384697143590207231703329923106),(75,15705055338),(82,136352327458880),(85,163354646046384696537060982829769856008202),(87,8486430099000234008598),(91,616566985831221806749401137199),(94,4746653354684074017435684610555951),(98,594276205704160788726969540655),(103,569514684503209566197469233267),(106,74962034410309041412300879),(111,9150296692530564915230),(114,136353804443793),(118,927828944815702123),(120,10671579283),(121,10671579275),(123,450395699146891290),(124,1116998272919207993),(125,66498484158208914511577236),(126,126456119214201),(130,1117010367413059752),(134,1035946125889749192),(145,80273610948643),(150,873790146729820294),(151,94018043199622),(152,873796743799586950),(153,72544183289037721682133056),(156,873791246241448070),(157,873793445264703622),(158,873797843311214726),(159,70730646877571299628466218),(161,1121528813870121104),(165,98967590600871),(168,98968060395688),(170,14362787926),(174,10847144912192706764806),(175,38884584360790726509250689651565674527),(177,7932816104309470052406),(179,968374535870005312),(182,227),(184,1035920284480225327),(185,8486466107455751110735),(186,136904768413877),(188,1053959974373998618),(190,123616908054458805644247046),(193,56631425966121),(195,12148170899),(197,16712081577),(200,128102769434758),(204,7600761203478323798071),(205,1342130966025822218),(207,128656686055530),(208,11611234443),(211,1053936882281431087),(214,103915124482205),(217,864778549428363328),(218,136351656902710),(219,614083246000572885404416942110),(220,1035946125688234105),(221,1053939631060500527),(222,1466523),(224,136355549724784),(225,75264524655623512741797935),(226,8634112172071935541312),(227,100066162606134),(228,927828944950026287),(230,114),(234,579425458704555252495883436079),(236,8634004073580142977088),(246,517973337956999210),(248,8855491124144945102947),(250,14429675551),(251,927847086019190848),(253,264949393471234821048244518918),(255,450395700086562847),(259,1116976829959176220),(261,869281599769403422),(262,864778547213557824),(266,163354147403327258089700504103057004740642),(267,7084346956007787855919),(268,8855234387083904811055),(272,1378131176279400466),(273,105562780868672),(274,136901480046764),(275,1121514516997644435),(278,12282388627),(279,75264524642109967228846195),(285,168229104672791),(289,9187564043223227007144),(290,532533),(296,131954280882240),(310,6752224484140136276015),(313,8855491060922824974415),(326,247611886540346902858967564313),(328,1823976541990764550),(330,103366039781530),(335,118209849516179),(336,1117019163707261062),(351,74960558977053760920043654),(352,1548467),(353,12953559213),(357,819742553758810166),(361,1842020078632296458),(364,2434168959229608050065679237644322),(366,6936795525814429106322),(369,1116980129165262968),(370,1049401942277414950),(371,74961887282251849790324851),(372,224307083599897),(378,1695939),(387,98967590625448),(389,136904768413849),(390,4427668984937667199000),(391,30226355579660159359795206),(392,824194469158314007),(393,338961118958614844525422850023400189386790),(396,9150670556728431075526),(399,56630687948874),(404,87421577379868),(405,118211393167475),(415,118209782268051),(416,9187559539076192723097),(417,616566985277769950991540707443),(418,75263565303290504138907686),(420,70729650447112459791400984),(421,1121528813870047385),(424,4362534941),(427,262473514573395310948596834331),(428,113259899387928),(429,15503909071),(430,55313964733186807228276783),(433,7181451341),(434,15089589791725851959306),(435,69823399115048315239088262),(436,8120705077),(437,579425459774610574543091679366),(439,508966138500620335),(440,864778000074924096),(441,846777346669387923),(448,123616354697173141394153506),(458,75264524642103917632733299),(459,136901547188390),(464,134704335569011),(468,15705333875),(470,117269494144196338226946082),(476,873798945037435014),(478,1080981568514818135),(482,8486470664388337008755),(490,9150639029324633497699),(491,517967838250942491),(498,1121530460318908568),(509,247611886540337897308577538070),(510,126458199736422),(511,614090802635648843658031538223),(513,819690869530943519),(515,8523413675634149875759),(518,614090802635648843660380348463),(520,963883580156674135),(525,5838921759),(526,136350045757470),(534,136905372541043),(536,1080970023978008600),(538,14362239077),(541,63779392806994),(547,224307083665484),(558,1080951332146298992),(559,117659958435871),(563,9150233642134036430864),(571,1121496924475826326),(572,34156139360236095259664418),(576,1085495067303846033),(584,132506654875817),(586,517972787932553258),(596,9187559539075991535731),(598,134704403030131),(601,127007486033945),(621,255045873156951779398740230154),(622,8121114732),(623,299613227610234533879222730786),(631,14499591230488700059682),(633,70730646913605594205650994),(634,3186983),(636,3186987),(637,3689641575109122867231),(638,69521167655616869062197363),(639,4243233078744885878818),(642,1117005965138223182),(643,3186995),(644,8560329705972183662639),(647,70730646814484620961644594),(649,80273610948709),(651,8486326530504804843567),(653,224307083575321),(655,1035908187906162790),(656,1062955074839781423),(657,75264635151416730911121516),(659,1103481976277581939),(662,16322417255883433553510406),(663,1080944184179867760),(664,106113408614416),(670,702641815480746012),(675,69823804979453883109654575),(677,113260167823388),(679,132506856521931),(680,63228495716405),(696,684627416971264024),(697,864770300876021798),(703,579425458335449234233570484240),(705,86867257745438),(718,7181320271),(719,927828395126571086),(721,224308493058127),(734,1035946124077326383),(738,64985629549021172175659046),(742,4169414556358378012703),(744,8121114684),(747,819735405792378934),(751,864778550032515136),(755,927821796849270862),(758,8855473083360102178855),(760,128656753656006),(761,9150639016130493964375),(766,15089887047995372142626),(770,385059),(771,136353266982990),(773,127008023109779),(775,98410049232934),(776,36573695747977382289752095),(777,1117010918980649062),(785,30226355566136716765233186),(787,292764214899187734),(793,727939572700663825819802624006),(812,9187564044321865908271),(819,75264524642109965081051183),(829,9187564043226314096687),(852,1080943079768686639),(862,12684107824),(868,118211392823431),(871,136355549216880),(873,131956831551590),(875,7637816825065182904384),(878,7718346802),(880,62126769504303),(882,4243201540348925132806),(886,1035945575932575944),(887,963850593868234838),(889,864771402066083904),(893,136353804632118),(899,8634112159971199967296),(904,1035945575462789254),(905,4362469405),(906,1053928081825734717),(909,8633787858466026315806),(915,14429634586),(917,35737886384145),(924,1116979576859156510),(931,463924642386993199),(933,277330306866118619196358516770),(934,16175136817),(937,1080969473349263407),(938,7584178236),(944,1116998273120706712),(953,136905372786864),(956,1085494518957400233),(957,14430126215),(963,1080977170065604742),(964,136904701657257),(967,118211393020039),(968,136905574195431),(979,122105197422654854925770786),(983,83572548100112),(985,98414076256354),(989,113262583488576),(990,118211594150041),(991,7785554027),(1011,1080992564033462302),(1012,131955221332032),(1015,136904768495769),(1023,131955221053470),(1030,15503999111),(1040,1116992773347090480),(1055,824246153117778006),(1057,1121528813870399654),(1058,1049465171377447046),(1076,16107815056),(1078,136349912072220),(1081,7932924197847889428614),(1083,968374535870103697),(1086,8486322008206566809616),(1093,113809252556830),(1094,127008022667399),(1099,35737819283481),(1102,132503836164269),(1104,16644751512),(1111,1035913683047817277),(1113,136905372336297),(1116,131955221250102),(1117,517972787999858726),(1120,118207567192143),(1123,66528171802674),(1124,103916131229846),(1140,1053929179525505054),(1167,62126769430557),(1177,108809485518330779562426408),(1179,136904701386921),(1183,824246153117777944),(1185,1053941280395296874),(1187,8486430115490425069607),(1196,9150620988537844391975),(1198,62126769537071),(1213,108807751488354105707266086),(1218,1121496924475957398),(1222,136353267449943),(1232,56628540211247),(1234,7718232090),(1236,630810),(1237,34760565381070958293868591),(1239,9150404794861318799407),(1242,1080949679992332315),(1243,123617129618057371784257570),(1245,824241199543353391),(1248,8855473062466562695215),(1250,1080949676838420527),(1252,544997681681326127),(1260,4243233079294842822703),(1262,136905372786883),(1267,136349643571216),(1268,136353267515536),(1269,1049465721200107670),(1282,136905372475561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577435 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17041e6820b0ad9 0x7a446086ba80a3 0x26d202bc095009a 0x15c128837d0862) (w 0x26c20d81550202 0x15e00980770206 0xf0408b838d0b3d 0x1a2c2be85cd0ca6)) (q (w 0x26c0aa80570d0a 0x40c20d8605012a 0x127404440578026 0x1814331865d0cae) (w 0x81a02ec0a70142 0x7ec0e9406186a2 0x18413f825f00c7 0x1afc357858d0ad2))) (q (q (w 0x79c053809b0142 0x4c081804d03ca 0x100402681e5009e 0x13600986050206) (w 0x13402e88c1012d 0x40433d846f0802 0x55408180950026 0x1a3a026c3a90836)) (q (w 0x1a1434485050112 0x181405080a7009a 0x11bc20081030202 0x15c00983a90cf6) (w 0x1ffc026c077003e 0x15b44468406809f 0x12ec474828b06ee 0x12440288509082a)))) (q (q (q (w 0x19ec01387390b9e 0x7c200804f08de 0x16fc03b80130752 0x11c22f4027809a) (w 0x7c01380770752 0xb3415a8522808f 0xf2c3aa849b0ada 0x11e42dc80df0f7e)) (q (w 0x16bc20085cb0fce 0x9c1d4802d0b82 0x11c03b85c9003e 0x19ec20e404d8026) (w 0xea401685c1009a 0x4c013804700ee 0xda41c04027803e 0xdfc29840478806))) (q (q (w 0x168c0238621038e 0x16d431a86290baa 0x22e431283a90cf6 0x9c00f801300ee) (w 0xf1c1ab83d8808f 0x16d41c88383134a 0xd6c0aa83750c52 0x10e4013801f008e)) (q (w 0x25741e482d8809b 0x202027c1e90dc2 0x17542da83910706 0xd6c0aa86310c52) (w 0x11c318804d0c5e 0x1bea026c027003e 0xd6c02680770386 0x4c00f8027008e))))) (q (q (q (q (w 0xa9c0b28396803f 0x11e1888102804f 0x17f428d404d83d2 0x13401a87e880a3) (w 0x1b8416c895c809b 0x4c026801e80af 0xc2c2058396809b 0x146c2c483c30552)) (q (w 0x2fc2c4405d8d4e 0xdec353851b00ba 0x17dc35382ef0bfa 0xd432f81e50d16) (w 0x2fc4f5405d8026 0xa342c440618616 0x17413e839700c2 0x1a9c00981e103ca))) (q (q (w 0xd432f868b0bee 0x197c353801303fe 0x9cc34c405d806a 0xd9428d40678d16) (w 0x40c08085890066 0x1740f8834106f6 0x1aec34585f70d4e 0x17430886c280bb)) (q (w 0x17dc345865f00ce 0x7c01a804d0d4e 0x121a026c0770026 0x12c402b405d80d6) (w 0x13602687fe80af 0x5d4262826f0729 0xea42128843045e 0x19e026801f00ee)))) (q (q (q (w 0x5341cb82a906e1 0x40403880330156 0x197432d87070206 0x12c401a86530bba) (w 0x1ee1bd815e80d7 0xdec146805105dd 0x161405b817280a3 0x25434f86b300a2)) (q (w 0x11c0f281e10206 0x161a040c0770c0a 0xcc26d405180a2 0x1441f382d1042a) (w 0x18140f281e100e2 0x264296408385de 0x1a8c36e85810066 0x22603883f1026a))) (q (q (w 0xcc1cb814d0155 0x14404183e704fa 0x1c425882590112 0x7940f081010206) (w 0x1ea028c605008e 0x53436e84c505ca 0xaa423b83970436 0x18140408051016e)) (q (w 0x1dc2378103012a 0x13d40ae806280a3 0x1eca031c1e5075a 0x53426d827b0946) (w 0x25403880330156 0xf9c0f081030202 0xe5c29a893280f7 0xb4413e818309de)))))) (q (q (q (q (q (w 0x12c417882f305aa 0x1a241f3807b0103 0x14434386850bca 0x1dc258846f00d6) (w 0x13400f801300ce 0xa4427a863280a3 0x18140f287a7075a 0x40c04a88c080d7)) (q (w 0x1952041c0350cba 0x20e01a808303b2 0x1742044c8c10d7d 0xda43a584bb05da) (w 0x1104244408b893a 0x6c110837703a6 0xeb40318507003a 0x11bc0458088803b))) (q (q (w 0x181408180950802 0x2260098077008e 0x22404585f30d39 0x1dc3028083008e) (w 0x134200805108de 0x74a041c013003e 0x181400e40898336 0x74c21e84dc803b)) (q (w 0x18c110801b0912 0x6e1d6850700e2 0x1ce03980750915 0x13ec081801b0201) (w 0x1dc34483690037 0x1a1420082590026 0x127401a86530bca 0x7c04180510d1e)))) (q (q (q (w 0x1974383805c80eb 0x196c331849d00ee 0x7c01a82590bba 0x20e02880750026) (w 0xeb426d84f90111 0x39c30284fb03c2 0x40c03983690202 0x122411d82ee80e7)) (q (w 0xa4425182d10a16 0x784055815909b6 0x1ae41ea84fb0066 0x1c430286af0d7e) (w 0x13ea044c1030202 0x181434f86b3003a 0x76081810100e2 0x181403983e700b9))) (q (q (w 0x564296405d893a 0x1a8c36e88bb0066 0x7402e83f307e2 0x1c4044849d06d2) (w 0x7608181010c0a 0x1a1c342805d0d1d 0x1d40418077003a 0x7c12c801300a2)) (q (w 0xbca00ec04d08de 0x168c04582f1136e 0x100403385cf0067 0x170c2d7804d08de) (w 0x16fc00f80350b72 0x1722026c013003a 0x171c2e185af09fe 0x7403b85bf009a))))) (q (q (q (q (w 0x9f426882ee803b 0x5340e5839703da 0x128c277853512f6 0x2040f281e10962) (w 0xfd41b786a6809b 0xe0c223405187e6 0x195c2ee80e705a6 0xd6c32a80350202)) (q (w 0x86c1eb405d806a 0x40c08080950a2e 0x197c02e81330e0e 0x17601a80050026) (w 0x40c04e834b0af1 0x19e01a835b0caa 0x143c0d584a309b5 0x145c055821b044a))) (q (q (w 0x40404a807101ce 0x195c2ee84b10206 0x19c01a865b0cba 0x14009805d08de) (w 0x17600f801d00ee 0x18c1ad80a90d31 0x1442e68401048a 0x1aec081810100e2)) (q (w 0xf412c80470b9a 0x19e0098051006a 0x19c212874d008d 0x7c00e80770026) (w 0x1343d9406780ba 0x1aec35a81f10a2e 0xf408185cd012a 0x140098051006a)))) (q (q (q (w 0x161403d858680e7 0xb443d382910132 0xe5c13e82a905de 0xee40b886dd005e) (w 0x77c28b88b30436 0x1814023809500e2 0x12c400981030202 0x174033807308de)) (q (w 0x1dc00f801d000a 0x1761358294808f 0x19e1cb86590989 0x13ea038c0a50ca9) (w 0x28c054810100d6 0x1c2035c3690206 0x13ea039c35b006a 0x91405180a900c6))) (q (q (w 0x1afc34e85ff0206 0x18e21a84010026 0xda4035801b0d2d 0x4ac463401b893a) (w 0x10d400d406b8252 0xd6c039806300d6 0x1dc20082590026 0x6e00e8047003e)) (q (w 0x6c3c781f50541 0x18e00f801d008e 0x18c00480fd05cd 0x11c00e801f0036) (w 0x7a42d780568037 0x172c06f80350b72 0x1004009801b0b92 0x72023c01f00ee))))))) (q (q (q (q (q (q (w 0x126c21d405786b6 0x170402385830f22 0x6c03b85c900ae 0x6c02b85c1083a) (w 0xe5c0db8278808f 0xd42dc8055029a 0x130439c405584fa 0x17041c884870936)) (q (w 0x172c370827d00aa 0x171c38d80350b72 0x4c00d8077008e 0x222c2a64055803e) (w 0x170c2d7808103ce 0x11bc2e380350b72 0x6e42e740578b7a 0x15e2e3871b00ae))) (q (q (w 0x16e42e185af0099 0xe442438739006a 0x15423780570b82 0x172402385c70e36) (w 0x7c00e801b00ee 0xaa41cb401b8026 0x7e0348012803b 0x11e297891f0a79)) (q (w 0x664142837d0b11 0x43c3f489c51172 0x21a400d810b0026 0x3140f48000809b) (w 0x1eea02ac0cb1376 0x72413b827d138a 0x15e11680010182 0x1d4c4dd81b30cbd)))) (q (q (q (w 0x21a2031c0c70096 0x13402b8787008a 0x197a02bc0130036 0x12c3a989bb03ee) (w 0x6c0098057018e 0x18400e404d809a 0x18602c836680af 0x48c03b804f1285)) (q (w 0x1bcc09e81390276 0x55402c80130a5e 0x6c026840100c2 0x4c0b68546809f) (w 0x43c259857880c3 0x188a035c0010446 0x73c0e881af02f6 0xf40aa80010706))) (q (q (w 0xbc417980510482 0x4030806b03d2 0x6c0268013009e 0x13e026801b00be) (w 0x18609781310529 0x197c37980450445 0x42c022804680d7 0xb3402c8060808f)) (q (w 0x1ac02386a900e7 0x11e026801b0026 0x14c2b9838910f9 0x13c02680130002) (w 0x6c02f801b008e 0x225c1864047809a 0x26a40f489a5071e 0x177c22e851307b6))))) (q (q (q (q (w 0x3c407980dd0596 0x1ae364808e809f 0x11c02780dd009a 0x13e009801b0962) (w 0x164439860b0b79 0x197a03ac0050026 0x1ca03dc655041a 0x1ce009895d04da)) (q (w 0x1642974081800a 0x1d403d80810002 0x13c026801b000a 0x21cc4d286ee80eb) (w 0x1d406e80f301e2 0x6c026804f000a 0x340878068800b 0x14bc00c86e4809f))) (q (q (w 0x1fa420683ff00a2 0x27242ef4019807a 0x1ac17182cb08ba 0x37407980f10032) (w 0x1400d8013008e 0x6c0b380708033 0x13201ec019000a 0x6c00c803d00e6)) (q (w 0x11c02a81c0808f 0x1400d8013007a 0x1c031403d8032 0x6400d8013007a) (w 0x1343c78008800f 0x1c07980f1057e 0x16002801b0032 0x147c27e81570b89)))) (q (q (q (w 0x1e02481630de6 0xba2004c67b0025 0x15e4134832102fa 0x196c38381570e8e) (w 0x177432b86210ca6 0x17bc1fd85848033 0x189c2be403d8d3e 0x12542c34047928e)) (q (w 0xf40ab8267050a 0xa5201ec13f008e 0x1041f282b90492 0x10b4086818b0742) (w 0x1dc00c803d0326 0x13f404a80b9005e 0x1c03b83a90012 0x1e002801b0026))) (q (q (w 0x147c03b89ab1285 0x4e409d85e70bae 0x660098049027a 0x1c4c26c84550a41) (w 0xd62017c54b05ae 0xf2c01ec02f0212 0x1dc0a18155038a 0x1c0aa8019008a)) (q (w 0x1e002801b0026 0xf041cc842d0789 0x30c034806d0ee6 0xc3c1ec4019801a) (w 0x15d42be80ad0722 0x241e580af0ade 0x55421a80770752 0x1c037804f0032)))))) (q (q (q (q (q (w 0x1e002801b0026 0xd4433183d30af1 0x3e44f4810b10da 0x194c2ce865c8033) (w 0x43c3de802f071a 0x6c00980190212 0x181a00cc077000e 0x640aa843501aa)) (q (w 0x1c002846f00ee 0x55401888a0800f 0xc606480648033 0xf2c025803d0389) (w 0x5541d480050012 0x1c00980770062 0x6c01880190036 0x1742624007800e))) (q (q (w 0x109401d8121035a 0x21dc01380571086 0x32c12c84fd02c6 0x109424082428033) (w 0x89c1a18069130a 0x64006822d0b7a 0x6c06580050026 0x15a4019855a8033)) (q (w 0x26ec30281e70abe 0x32c27e88770802 0x232414a402782ce 0x1d843bc81a70296) (w 0x13c2de833f053e 0x64013800d045a 0x11bc00d80130196 0x1400380770752)))) (q (q (q (w 0xa540df889c8033 0xfc067800f0342 0x1cac2ae40278182 0xee402284f306ba) (w 0x9c28b82a90436 0x19c13e829d054e 0xea400d8013045e 0x64002800700ee)) (q (w 0x4240178654804f 0x9c07289e9131a 0x6600d80130032 0xbcc0f387af0ab9) (w 0xe5c00e81c504fa 0x1a5200ec3a9045e 0x26340cf868309fe 0x7440684350c0a))) (q (q (w 0x12c01280230786 0x1dc1d48019018e 0x1400d8013000e 0x66029801a800f) (w 0x1304293803b0529 0x1cac178827d059a 0xc7405e857f03ce 0x30c00983a90a8e)) (q (w 0x6436b83bf0036 0x8400d80c300ee 0x1cac4f3401d800e 0x2e400e80f90dae) (w 0x4c00d80190186 0xc741e1401d800e 0x2440ea4021817a 0x188432d865d0e0e))))) (q (q (q (q (w 0xa52011c6050cae 0x73c1668193010a 0x2344ec402585e2 0x158c2a98561048a) (w 0x181401281e70abe 0x151c25880210046 0x137a013c0590752 0x15441b183cf03c6)) (q (w 0x1c1c0ea85571342 0x1884331865b0cba 0x183c001402f8c0a 0x79c176855310fa) (w 0xbc4d780250067 0x7402c80270042 0x6c00985470032 0xea4002800708de))) (q (q (w 0x6fc14a401980ee 0x10bc23e81bb042e 0x17c4376854f06da 0x96216801d8e22) (w 0x1af2013c1070035 0x5c03086f303ce 0x1fc07d403b8026 0xdac00e85f10582)) (q (w 0x48421687110dda 0x141d480090026 0x22bc0cb84da803b 0x7440d582410e2a) (w 0x54417982f1039e 0x153c1b6842f0a42 0x1c4437681870be2 0x74084842d004a)))) (q (q (q (w 0x4c25880090046 0x10d41d4800508de 0x164029803b00de 0x6c00380770032) (w 0x1f40dd847c803b 0x79c06d88208047 0x61c03f84670576 0x64401182950436)) (q (w 0xb3401b840f0852 0x1641d480a5135e 0xf244ac402580a6 0xbc4d7803303a2) (w 0x14c01d801d004a 0x640aa802700b2 0x1c002801b0026 0x1c00d805f00ee))) (q (q (w 0x20fc1e5893e8033 0x1c00d80590036 0xc0b3401d8032 0x9f413d814d0026) (w 0x9602c83b904ee 0x4840dd81ad06e5 0x9e3bc84770ee6 0x94013800300e1)) (q (w 0x9dc0a6812d04fa 0xee4029851704f6 0x1dc1d4801d00b2 0x64002801b0026) (w 0x6c003805f000e 0x144c09180f68007 0x3cc06e83290bbe 0xe343bd400581e2)))))))) (q (q (q (q (q (w 0x23c06e800507b6 0x1e00d800301ba 0xf0c01581bd04f5 0x3c412c80f302c6) (w 0x1c001801b0196 0x664d28178800f 0xc06e8077000e 0x6c0028002800f)) (q (w 0xe003801b00be 0x24dc10c8029060d 0xb0c16e40058342 0x3a003c035028a) (w 0x1400382190052 0x44c00f89e9126e 0xc00d81110026 0x14004805a800b))) (q (q (w 0x44403b83a9006a 0x6a002c0030036 0x21a400180098226 0x179c1bf8016803b) (w 0x73c0ef8028803f 0x960c981a1060e 0x3c15680410219 0x281400f8025000e)) (q (w 0x1400e8113085a 0x27a4009801b0006 0xc00d81110226 0x340898068800b) (w 0xc00d8013000a 0xf2c0888358800b 0x140aa801b0012 0x6a002c003006a)))) (q (q (q (w 0x1042002c0050062 0x140aa81130222 0x1600180350036 0xc0768077012d) (w 0x1c9a003c01b000a 0x6c00280dd0192 0x1dc00c4007800e 0x1600280dd000e)) (q (w 0xcac36983130951 0x1e01a80870bda 0x1b3c1c480430ad1 0x25c2f680070c26) (w 0x4c1d48547006a 0x44c03b8111006a 0x6c001800500be 0x147c0ab8344800f))) (q (q (w 0x17c1d485470042 0x17c00980590bae 0x1403b80350036 0x16405e40098006) (w 0xea42a38319063a 0xd400980070012 0xc002807700be 0x11c44ec40078036)) (q (w 0x21c2f681d11382 0x12b41f240098002 0x2140118399052a 0x3600680350782) (w 0xf9c18e87470369 0x25c00686130632 0x1c0618009006a 0xea404b85470226))))) (q (q (q (q (w 0x4c088805f00ee 0x1400180350036 0x2f403c83dc800f 0xb407880f301ba) (w 0x1c03b86c90752 0xc01a801b0026 0x21143f74007800a 0x15c41a483791086)) (q (w 0xf2c1e481050a5e 0x4f409680170712 0x44c21a813b0272 0xd40aa80770752) (w 0xc002800700b2 0xe400040098036 0x1ebc1fe85750712 0xd40aa80970796))) (q (q (w 0x1e2433383bc8003 0xea408981551142 0xd400380770026 0x400d80030222) (w 0x1dc08980090222 0x6c00180070026 0x734002801b00be 0x2001c00b0003)) (q (w 0xc1400040058612 0x260088000800f 0x1e1a005c0150001 0xe00580030012) (w 0x19a40028007077d 0xf2434040058002 0x1418f867113ba 0x1dc33a8665069e)))) (q (w 0x417a80010006 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h29 h31 h45 h48 h55 h59 h62 h71 h80 h109 h112 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u62 (R u48 (R u45 Z2332 45) 48) 62)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u47 := (R u63 (R u48 (R u45 Z2385 45) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3451 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have u44 := (R (R (R u48 (R (R (R Z2458 u16 16) u46 46) u47 47) 48) u64 64) u176 176)
  have u40 := (R (R (R u48 (R (R (R Z2459 u16 16) u46 46) u47 47) 48) u64 64) u176 176)
  have u36 := (R u44 (R u40 (R u34 Z1810 34) 40) 44)
  have u104 := (R u40 Z2011 40)
  have u108 := (R u44 Z2223 44)
  have good : Claims4 f s2577435 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1215,Z2594,Z4014⟩,⟨(R u65 Z441 65),Z1398,(R (R Z2911 u104 104) u128 128),Z4100⟩,⟨(R (R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1668 1) 34),Z3525,(R (R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z983 18),(R u40 Z2021 40),Z3932,(R u18 Z983 18)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1256 u29 29),(R Z2671 u36 36),Z4035⟩,⟨Z524,Z1426,(R u62 Z2971 62),Z4142⟩,⟨(R (R u80 Z829 80) u112 112),Z1765,Z3644,(R (R u80 Z829 80) u112 112)⟩,⟨Z1057,(R Z2115 u109 109),Z3950,Z1057⟩⟩,⟨⟨Z282,(R u18 Z1299 18),Z2719,(R Z4057 u29 29)⟩,⟨Z550,(R u125 Z1480 125),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4162⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z3849,(R u82 Z907 82)⟩,⟨(R u82 Z1114 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3970,(R u82 Z1114 82)⟩⟩,⟨⟨(R u71 Z345 71),Z1355,Z2776,Z4076⟩,⟨Z620,Z1532,Z3321,Z620⟩,⟨Z950,Z1905,Z3912,Z950⟩,⟨Z1184,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3990,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1222,(R (R (R Z2620 u55 55) u59 59) u179 179),Z4020⟩,⟨(R u65 Z450 65),Z1403,(R (R (R Z2934 u59 59) u61 61) u185 185),Z4109⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1694 65) 98),Z3559,(R u80 Z804 80)⟩,⟨(R u82 Z1000 82),(R u48 (R u40 Z2031 40) 48),Z3936,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1265,Z2680,Z4042⟩,⟨Z530,Z1430,Z2995,Z4146⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1770 u36 36),Z3697,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1074,(R u34 Z2125 34),Z3957,Z1074⟩⟩,⟨⟨(R u71 Z330 71),(R u82 Z1316 82),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4061 u29 29)⟩,⟨Z556,(R u125 Z1493 125),(R u127 (R u125 Z3161 125) 127),Z556⟩,⟨(R u82 Z914 82),Z1852,Z3895,(R u82 Z914 82)⟩,⟨Z1129,(R u48 (R u44 Z2229 44) 48),Z3976,Z1129⟩⟩,⟨⟨(R u71 Z349 71),(R (R (R Z1367 u31 31) u59 59) u155 155),(R Z2800 u126 126),Z4082⟩,⟨(R Z639 u29 29),(R Z1551 u126 126),Z3327,(R Z639 u29 29)⟩,⟨Z961,(R u40 (R u34 Z1918 34) 40),Z3916,Z961⟩,⟨Z1191,Z2511,Z3995,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1226,(R (R Z2645 u119 119) u123 123),Z4026⟩,⟨Z488,Z1411,(R u125 Z2944 125),Z4116⟩,⟨(R u80 Z809 80),(R u98 Z1735 98),Z3604,(R u80 Z809 80)⟩,⟨(R u82 Z1012 82),(R u45 Z2076 45),Z3941,(R u82 Z1012 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1277,Z2693,Z4046⟩,⟨Z541,Z1437,Z3071,Z4150⟩,⟨(R u82 (R u65 Z864 65) 82),Z1780,Z3773,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1083 18),(R u98 Z2160 98),Z3962,(R u18 Z1083 18)⟩⟩,⟨⟨(R u71 Z334 71),(R u82 Z1329 82),(R u125 Z2744 125),Z4066⟩,⟨Z560,(R u62 Z1513 62),(R u62 Z3195 62),Z560⟩,⟨Z924,(R u45 Z1867 45),Z3900,Z924⟩,⟨(R (R (R (R Z1154 u7 7) u31 31) u55 55) u151 151),(R u48 (R u44 Z2236 44) 48),Z3981,(R (R (R (R Z1154 u7 7) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z417 1),Z1381,(R u40 Z2878 40),Z4092⟩,⟨Z656,(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3489,Z656⟩,⟨Z966,(R u98 Z1948 98),Z3921,Z966⟩,⟨Z1199,(R u34 (R u18 Z2551 18) 34),Z4006,Z1199⟩⟩⟩,⟨⟨⟨Z88,Z1231,Z2654,Z4030⟩,⟨Z517,Z1421,(R Z2962 u123 123),Z4120⟩,⟨(R u80 Z817 80),(R u98 Z1740 98),Z3635,(R u80 Z817 80)⟩,⟨(R Z1044 u29 29),Z2094,(R Z3945 u29 29),(R Z1044 u29 29)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1288,Z2700,(R Z4051 u29 29)⟩,⟨Z545,Z1441,(R u44 Z3091 44),Z4156⟩,⟨(R u82 Z901 82),Z1792,Z3800,(R u82 Z901 82)⟩,⟨(R u18 Z1094 18),(R u44 Z2174 44),Z3966,(R u18 Z1094 18)⟩⟩,⟨⟨(R u71 Z341 71),Z1341,(R u62 Z2761 62),Z4072⟩,⟨(R u80 Z608 80),(R Z1521 u29 29),(R (R (R u62 (R (R Z3201 u46 46) u61 61) 62) u64 64) u190 190),(R u80 Z608 80)⟩,⟨Z936,Z1881,Z3905,Z936⟩,⟨(R u71 Z1161 71),(R (R (R (R (R u45 Z2297 45) u46 46) u47 47) u61 61) u173 173),(R Z3985 u29 29),(R u71 Z1161 71)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1392 u95 95) u123 123),(R (R Z2907 u119 119) u128 128),Z4096⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),(R u80 Z1649 80),Z3498,(R (R (R Z695 u16 16) u46 46) u142 142)⟩,⟨(R u18 Z971 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3925,(R u18 Z971 18)⟩,⟨Z1210,(R u98 (R u82 Z2577 82) 98),Z4010,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1216,(R (R (R Z2615 u55 55) u59 59) u179 179),Z4017⟩,⟨(R u65 Z443 65),Z1399,Z2912,Z4103⟩,⟨(R (R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1669 1) 34),Z3545,(R (R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z985 18),(R u48 (R u40 Z2025 40) 48),Z3933,(R u18 Z985 18)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1260 u29 29),(R Z2673 u36 36),Z4037⟩,⟨Z525,Z1427,(R u62 Z2972 62),Z4143⟩,⟨Z830,Z1766,Z3661,Z830⟩,⟨Z1063,(R Z2116 u109 109),Z3953,Z1063⟩⟩,⟨⟨(R Z295 u66 66),(R u18 Z1302 18),(R (R (R Z2721 u55 55) u61 61) u181 181),(R Z4058 u29 29)⟩,⟨Z551,(R u125 Z1482 125),(R (R Z3121 u108 108) u123 123),Z4163⟩,⟨(R u82 Z909 82),(R u98 Z1829 98),Z3854,(R u82 Z909 82)⟩,⟨(R u82 Z1115 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3973,(R u82 Z1115 82)⟩⟩,⟨⟨(R u71 Z346 71),(R (R (R Z1363 u31 31) u59 59) u155 155),Z2782,Z4077⟩,⟨(R u45 Z622 45),Z1534,Z3323,(R u45 Z622 45)⟩,⟨Z951,(R u40 (R u34 Z1906 34) 40),Z3913,Z951⟩,⟨Z1185,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3992,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1223,Z2630,Z4021⟩,⟨(R u65 Z452 65),Z1404,(R (R (R Z2935 u59 59) u61 61) u185 185),Z4110⟩,⟨(R u80 Z805 80),(R u98 (R u65 Z1695 65) 98),Z3560,(R u80 Z805 80)⟩,⟨(R u82 Z1007 82),(R u40 (R Z2034 u36 36) 40),Z3937,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1267,Z2682,Z4043⟩,⟨Z531,Z1432,Z3007,Z4147⟩,⟨(R u18 (R u1 Z840 1) 18),Z1777,Z3703,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1076,(R u44 (R u34 Z2131 34) 44),Z3958,Z1076⟩⟩,⟨⟨(R u71 Z331 71),(R u82 Z1319 82),(R u125 Z2731 125),(R Z4062 u29 29)⟩,⟨Z557,(R Z1494 u95 95),(R u127 (R u125 Z3163 125) 127),Z557⟩,⟨(R u82 (R Z916 u66 66) 82),(R u45 Z1854 45),Z3896,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1130,(R u48 (R u44 Z2230 44) 48),Z3977,Z1130⟩⟩,⟨⟨(R u80 (R u71 Z384 71) 80),Z1369,(R Z2801 u126 126),Z4089⟩,⟨Z647,Z1606,Z3328,Z647⟩,⟨Z962,(R u98 Z1936 98),Z3918,Z962⟩,⟨Z1192,Z2537,Z3996,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,(R (R Z2646 u119 119) u123 123),Z4027⟩,⟨Z491,Z1412,(R u125 Z2945 125),Z4117⟩,⟨(R u80 Z811 80),(R u98 Z1736 98),Z3613,(R u80 Z811 80)⟩,⟨Z1023,(R u45 Z2083 45),Z3942,Z1023⟩⟩,⟨⟨(R u1 Z212 1),Z1282,Z2696,Z4047⟩,⟨Z542,Z1438,(R u44 Z3085 44),Z4153⟩,⟨(R u82 (R u65 Z866 65) 82),Z1789,Z3793,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1087 18),(R u98 Z2163 98),Z3963,(R u18 Z1087 18)⟩⟩,⟨⟨(R u71 Z335 71),(R u82 Z1332 82),(R Z2749 u119 119),Z4067⟩,⟨Z564,Z1514,(R (R (R u62 (R (R Z3198 u46 46) u61 61) 62) u64 64) u190 190),Z564⟩,⟨Z926,Z1868,Z3901,Z926⟩,⟨(R (R (R (R Z1155 u7 7) u31 31) u55 55) u151 151),(R u48 (R u44 Z2242 44) 48),Z3982,(R (R (R (R Z1155 u7 7) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z420 1),(R Z1388 u95 95),(R (R (R Z2881 u55 55) u64 64) u184 184),Z4093⟩,⟨Z658,(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3493,Z658⟩,⟨Z967,(R u98 Z1950 98),Z3922,Z967⟩,⟨Z1200,(R u34 (R u18 Z2557 18) 34),Z4007,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,Z2656,Z4031⟩,⟨Z518,Z1423,Z2965,Z4121⟩,⟨(R u80 Z820 80),(R u98 (R Z1745 u66 66) 98),Z3639,(R u80 Z820 80)⟩,⟨(R Z1048 u29 29),Z2100,Z3947,(R Z1048 u29 29)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u18 Z1290 18),Z2706,(R Z4052 u29 29)⟩,⟨Z546,Z1442,(R (R (R Z3093 u59 59) u64 64) u188 188),Z4158⟩,⟨(R u82 Z902 82),Z1794,Z3816,(R u82 Z902 82)⟩,⟨(R u82 Z1103 82),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3967,(R u82 Z1103 82)⟩⟩,⟨⟨(R u71 Z342 71),Z1343,(R u62 Z2762 62),Z4073⟩,⟨(R Z615 u108 108),Z1527,Z3317,(R Z615 u108 108)⟩,⟨Z937,Z1882,Z3906,Z937⟩,⟨(R u71 Z1167 71),(R (R (R (R (R u45 Z2299 45) u46 46) u47 47) u61 61) u173 173),(R Z3986 u29 29),(R u71 Z1167 71)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1393 u95 95) u123 123),(R (R Z2908 u104 104) u119 119),Z4097⟩,⟨Z722,(R (R Z1654 u95 95) u128 128),Z3517,Z722⟩,⟨(R u18 Z972 18),(R u48 (R u40 Z2013 40) 48),Z3927,(R u18 Z972 18)⟩,⟨Z1211,(R u98 (R u82 Z2583 82) 98),Z4011,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1217,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4018 u29 29)⟩,⟨(R u65 Z446 65),Z1400,Z2920,Z4106⟩,⟨(R u80 (R u71 Z752 71) 80),(R u98 (R u65 Z1689 65) 98),Z3546,(R u80 (R u71 Z752 71) 80)⟩,⟨(R u82 Z997 82),(R u48 (R u40 Z2026 40) 48),Z3934,(R u82 Z997 82)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1262,Z2678,Z4038⟩,⟨Z528,Z1428,Z2989,Z4144⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1768 u36 36),Z3670,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1064,Z2117,Z3955,Z1064⟩⟩,⟨⟨(R u71 Z328 71),(R u18 Z1303 18),(R (R (R Z2722 u55 55) u61 61) u181 181),(R Z4059 u29 29)⟩,⟨Z554,(R u125 Z1491 125),(R (R (R Z3122 u108 108) u123 123) u128 128),Z4165⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),Z3866,(R u82 Z910 82)⟩,⟨(R u82 Z1120 82),(R (R Z2222 u111 111) u123 123),Z3974,(R u82 Z1120 82)⟩⟩,⟨⟨(R u71 Z347 71),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2783,Z4080⟩,⟨(R u45 Z631 45),Z1538,Z3324,(R u45 Z631 45)⟩,⟨Z952,(R u34 Z1911 34),Z3914,Z952⟩,⟨Z1187,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3993,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1224,(R (R Z2641 u119 119) u123 123),Z4022⟩,⟨Z455,Z1406,(R (R (R Z2938 u59 59) u61 61) u185 185),Z4111⟩,⟨(R u80 Z806 80),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3561,(R u80 Z806 80)⟩,⟨(R u82 Z1009 82),Z2064,Z3938,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1273,Z2690,Z4044⟩,⟨Z532,Z1433,(R Z3013 u126 126),Z4148⟩,⟨(R u82 (R u65 Z859 65) 82),Z1778,Z3726,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u18 Z1077 18),(R u44 (R u34 Z2132 34) 44),Z3959,(R u18 Z1077 18)⟩⟩,⟨⟨(R u71 Z332 71),(R u82 Z1323 82),(R u125 Z2734 125),(R Z4063 u29 29)⟩,⟨Z558,Z1500,(R u127 (R u125 Z3165 125) 127),Z558⟩,⟨Z917,(R u45 Z1860 45),Z3897,Z917⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u44 Z2233 44),Z3978,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u80 (R u71 Z387 71) 80),Z1370,(R Z2804 u126 126),Z4090⟩,⟨Z650,Z1617,Z3445,Z650⟩,⟨Z963,(R u98 Z1937 98),Z3919,Z963⟩,⟨Z1196,Z2538,Z4003,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1228,Z2647,Z4028⟩,⟨Z512,Z1413,(R u125 Z2956 125),Z4118⟩,⟨(R u80 Z814 80),(R u98 Z1737 98),Z3632,(R u80 Z814 80)⟩,⟨Z1027,Z2088,Z3943,Z1027⟩⟩,⟨⟨(R u1 Z213 1),Z1285,Z2697,Z4048⟩,⟨Z543,Z1439,Z3086,Z4154⟩,⟨(R u18 Z898 18),Z1790,Z3794,(R u18 Z898 18)⟩,⟨(R u18 Z1088 18),(R Z2166 u108 108),Z3964,(R u18 Z1088 18)⟩⟩,⟨⟨(R u71 Z336 71),(R u82 Z1334 82),Z2753,Z4068⟩,⟨Z565,(R u62 Z1515 62),(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z565⟩,⟨Z934,(R u45 Z1872 45),(R Z3902 u29 29),Z934⟩,⟨Z1156,(R u44 (R Z2247 u36 36) 44),Z3983,Z1156⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1389 u95 95) u123 123),Z2898,Z4094⟩,⟨Z671,(R u80 Z1644 80),Z3495,Z671⟩,⟨Z969,Z1958,Z3923,Z969⟩,⟨Z1202,(R u34 (R u18 Z2560 18) 34),Z4008,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1239,Z2665,Z4032⟩,⟨Z519,Z1424,(R u62 Z2966 62),Z4122⟩,⟨(R (R u80 Z825 80) u112 112),Z1746,Z3641,(R (R u80 Z825 80) u112 112)⟩,⟨Z1051,Z2106,Z3948,Z1051⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u18 Z1293 18),Z2707,(R Z4053 u29 29)⟩,⟨Z547,Z1444,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4159⟩,⟨(R u82 Z903 82),Z1795,Z3823,(R u82 Z903 82)⟩,⟨(R u82 Z1109 82),Z2211,Z3968,(R u82 Z1109 82)⟩⟩,⟨⟨(R u71 Z343 71),Z1344,(R u62 Z2767 62),Z4074⟩,⟨Z618,Z1528,Z3318,Z618⟩,⟨Z941,Z1894,Z3907,Z941⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R (R (R u45 Z2300 45) u46 46) u47 47) u61 61) u173 173),Z3987,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z434 65),Z1394,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4098⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),Z3521,Z724⟩,⟨(R u18 Z974 18),(R u48 (R u40 Z2019 40) 48),Z3928,(R u18 Z974 18)⟩,⟨Z1212,(R u98 (R u82 Z2586 82) 98),Z4012,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1218,(R (R (R Z2619 u55 55) u59 59) u179 179),Z4019⟩,⟨(R u65 Z447 65),Z1401,(R (R (R Z2933 u59 59) u61 61) u185 185),Z4108⟩,⟨(R u80 (R u71 Z755 71) 80),(R u98 (R u65 Z1692 65) 98),Z3553,(R u80 (R u71 Z755 71) 80)⟩,⟨(R u82 Z998 82),(R u40 Z2027 40),Z3935,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1264,Z2679,Z4039⟩,⟨Z529,Z1429,Z2994,Z4145⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1769 u36 36),Z3692,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1072,(R u44 (R u34 Z2119 34) 44),Z3956,Z1072⟩⟩,⟨⟨(R u71 Z329 71),(R u18 Z1306 18),(R (R (R Z2724 u55 55) u61 61) u181 181),(R Z4060 u29 29)⟩,⟨Z555,(R u125 Z1492 125),(R (R Z3123 u108 108) u128 128),Z555⟩,⟨(R u82 Z912 82),(R (R Z1850 u104 104) u108 108),Z3868,(R u82 Z912 82)⟩,⟨Z1126,(R u48 (R u44 Z2224 44) 48),Z3975,Z1126⟩⟩,⟨⟨(R u71 Z348 71),(R (R (R Z1366 u31 31) u59 59) u155 155),Z2795,Z4081⟩,⟨(R u45 Z633 45),Z1540,Z3325,(R u45 Z633 45)⟩,⟨Z960,(R u40 (R u34 Z1917 34) 40),Z3915,Z960⟩,⟨Z1190,Z2499,Z3994,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1225,(R (R Z2642 u119 119) u123 123),Z4023⟩,⟨Z486,Z1407,(R u125 Z2943 125),Z4112⟩,⟨(R u80 Z808 80),(R u98 Z1731 98),Z3582,(R u80 Z808 80)⟩,⟨(R u82 Z1011 82),(R u45 Z2070 45),Z3940,(R u82 Z1011 82)⟩⟩,⟨⟨Z194,Z1274,Z2691,Z4045⟩,⟨Z539,Z1436,(R Z3016 u126 126),Z4149⟩,⟨(R u82 (R u65 Z862 65) 82),Z1779,Z3756,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u18 Z1081 18),(R u98 Z2151 98),Z3961,(R u18 Z1081 18)⟩⟩,⟨⟨(R u71 Z333 71),(R u82 Z1325 82),(R u125 Z2735 125),Z4065⟩,⟨Z559,Z1512,(R (R u125 (R Z3175 u109 109) 125) u126 126),Z559⟩,⟨Z922,(R u45 Z1866 45),Z3899,Z922⟩,⟨(R (R (R (R Z1153 u7 7) u31 31) u55 55) u151 151),(R u48 (R u44 Z2235 44) 48),Z3979,(R (R (R (R Z1153 u7 7) u31 31) u55 55) u151 151)⟩⟩,⟨⟨Z406,Z1375,Z2859,Z4091⟩,⟨Z652,(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z3488,Z652⟩,⟨Z964,(R u98 Z1938 98),Z3920,Z964⟩,⟨Z1197,Z2539,Z4005,Z1197⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1229,Z2652,Z4029⟩,⟨Z513,Z1418,(R u125 Z2957 125),Z4119⟩,⟨(R u80 Z815 80),(R u98 Z1739 98),Z3633,(R u80 Z815 80)⟩,⟨Z1039,Z2093,Z3944,Z1039⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1286,Z2699,(R Z4050 u29 29)⟩,⟨Z544,Z1440,(R u44 Z3087 44),Z4155⟩,⟨(R u18 (R Z900 u2 2) 18),Z1791,Z3799,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1089 18),Z2170,(R Z3965 u29 29),(R u18 Z1089 18)⟩⟩,⟨⟨(R u71 Z340 71),Z1337,(R u62 Z2755 62),Z4071⟩,⟨(R u80 Z597 80),(R u62 Z1516 62),(R (R (R u62 (R (R Z3200 u46 46) u61 61) 62) u64 64) u190 190),(R u80 Z597 80)⟩,⟨Z935,Z1875,Z3903,Z935⟩,⟨(R u71 Z1158 71),(R u45 Z2294 45),Z3984,(R u71 Z1158 71)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1390 u95 95) u123 123),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4095⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),(R u80 Z1646 80),Z3496,(R (R (R Z694 u16 16) u46 46) u142 142)⟩,⟨Z970,(R (R (R (R Z1984 u7 7) u47 47) u55 55) u167 167),(R Z3924 u29 29),Z970⟩,⟨Z1205,(R u34 (R u18 Z2561 18) 34),Z4009,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1251,(R Z2670 u36 36),(R Z4034 u29 29)⟩,⟨Z522,Z1425,Z2969,Z4141⟩,⟨(R (R u80 Z828 80) u112 112),Z1763,Z3642,(R (R u80 Z828 80) u112 112)⟩,⟨Z1053,(R Z2111 u109 109),Z3949,Z1053⟩⟩,⟨⟨Z281,(R u18 Z1297 18),Z2710,(R Z4054 u29 29)⟩,⟨Z548,Z1446,(R (R Z3119 u123 123) u128 128),Z4160⟩,⟨(R u82 Z906 82),Z1796,Z3848,(R u82 Z906 82)⟩,⟨(R u82 Z1113 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3969,(R u82 Z1113 82)⟩⟩,⟨⟨(R u71 Z344 71),Z1349,(R u62 Z2768 62),Z4075⟩,⟨Z619,Z1529,Z3319,Z619⟩,⟨Z948,(R Z1903 u109 109),Z3910,Z948⟩,⟨Z1182,(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),Z3988,Z1182⟩⟩,⟨⟨(R u65 Z440 65),Z1395,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4099⟩,⟨(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143),(R u34 (R u1 Z1666 1) 34),Z3524,(R (R (R (R Z747 u16 16) u31 31) u47 47) u143 143)⟩,⟨(R u18 Z981 18),(R u48 (R u40 Z2020 40) 48),Z3929,(R u18 Z981 18)⟩,⟨Z1213,(R u98 (R u82 Z2587 82) 98),Z4013,Z1213⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
