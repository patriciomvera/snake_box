import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2576202 : Store4 := (node (node (node (node (node (lf 155659) (lf 1548349) (lf 3350935) (lf 155659)) (node (lf 47830836387863) (lf 6241755211) (lf 117658213859356) (lf 47830836387863)) (node (lf 783718705347707014) (lf 14564384979) (lf 14631223350) (lf 783718705347707014)) (node (lf 132504104607913) (lf 56631426072614) (lf 1917146) (lf 132504104607913))) (node (node (lf 11208351879) (lf 12953526449) (lf 3342667) (lf 11208351879)) (node (lf 120409073868947) (lf 114363102478478) (lf 14362001438) (lf 120409073868947)) (node (lf 129205167038635) (lf 119311441666201) (lf 1523814) (lf 129205167038635)) (node (lf 3825639445) (lf 132507057873101) (lf 1982565) (lf 3825639445))) (node (node (lf 1171471) (lf 1876173) (lf 12483428368) (lf 1171471)) (node (lf 15100747921) (lf 132506252353743) (lf 14362001443) (lf 15100747921)) (node (lf 1433647) (lf 6510321749) (lf 136352327729216) (lf 1433647)) (node (lf 828762948696850582) (lf 16443662515) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 1204243) (lf 15638077641) (lf 105563317338136) (lf 1204243)) (node (lf 1417379) (lf 120410953375891) (lf 113261375242286) (lf 1417379)) (node (lf 62126769446959) (lf 15101305041) (lf 15705161806) (lf 62126769446959)) (node (lf 106115288703129) (lf 1761463) (lf 106115288703129) (lf 106115288703129)))) (node (node (node (lf 1335431) (lf 106115557187765) (lf 3227941) (lf 1335431)) (node (lf 47832447049751) (lf 14832738507) (lf 15704752156) (lf 47832447049751)) (node (lf 7046897705) (lf 53332287348821) (lf 12214648886) (lf 7046897705)) (node (lf 8855301943827363070096) (lf 108807751488355205353373736) (lf 15033213024) (lf 8855301943827363070096))) (node (node (lf 13356032135) (lf 680003) (lf 3162467) (lf 13356032135)) (node (lf 414364153013288972) (lf 53331750412365) (lf 835614) (lf 414364153013288972)) (node (lf 129205167022219) (lf 136903762026649) (lf 12885450816) (lf 129205167022219)) (node (lf 12148170901) (lf 1974385) (lf 1917030) (lf 12148170901))) (node (node (lf 43433863667727) (lf 56630687948871) (lf 14630912016) (lf 43433863667727)) (node (lf 123155772539024) (lf 132505178579089) (lf 15033720928) (lf 123155772539024)) (node (lf 25841342136334) (lf 123709890977997) (lf 1786051) (lf 25841342136334)) (node (lf 66524279136309) (lf 133605898215603) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 5570453523) (lf 1486229663507824650) (lf 123155503644696) (lf 5570453523)) (node (lf 1482925) (lf 5973385299) (lf 15369355310) (lf 1482925)) (node (lf 62126769446929) (lf 1053967672365564066) (lf 14631485526) (lf 62126769446929)) (node (lf 136902151184537) (lf 66527500640313) (lf 136902151184537) (lf 136902151184537)))) (node (node (node (lf 1597579) (lf 103916399599773) (lf 3162411) (lf 1597579)) (node (lf 1253401) (lf 15906611405) (lf 1335326) (lf 1253401)) (node (lf 12416589993) (lf 53332287348761) (lf 136351656640566) (lf 12416589993)) (node (lf 102816485367955) (lf 1117020815994978472) (lf 131956428636256) (lf 102816485367955))) (node (node (lf 10403045515) (lf 1728707) (lf 3285391) (lf 10403045515)) (node (lf 121508719730837) (lf 62127843434513) (lf 16643981342) (lf 121508719730837)) (node (lf 4094009387) (lf 121510733439179) (lf 14631305280) (lf 4094009387)) (node (lf 1499191) (lf 62129386946608) (lf 16108044400) (lf 1499191))) (node (node (lf 113811198713999) (lf 963880284776317062) (lf 131951059927056) (lf 113811198713999)) (node (lf 417827) (lf 132506252353681) (lf 1982499) (lf 417827)) (node (lf 96218677297294) (lf 995415378645057692) (lf 1917123) (lf 96218677297294)) (node (lf 31339772715033) (lf 8121131061) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 12013756563) (lf 129207314800843) (lf 16241590296) (lf 12013756563)) (node (lf 1368103) (lf 14295916693) (lf 16241770542) (lf 1368103)) (node (lf 106114751783081) (lf 958565) (lf 14362132566) (lf 106114751783081)) (node (lf 103916399648923) (lf 1121530463204868280) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 9597689991) (lf 4362567728) (lf 3350935) (lf 9597689991)) (node (lf 120407060603027) (lf 43985767284750) (lf 12885426206) (lf 120407060603027)) (node (lf 1400875) (lf 66526963769369) (lf 14362820694) (lf 1400875)) (node (lf 8929043885775664726162) (lf 129758144512170) (lf 1876070) (lf 8929043885775664726162))) (node (node (lf 13624369291) (lf 1679561) (lf 85771570872336) (lf 13624369291)) (node (lf 12953297041) (lf 114912858316945) (lf 12885426211) (lf 12953297041)) (node (lf 15906218155) (lf 120960977617050) (lf 12885737536) (lf 15906218155)) (node (lf 30239925518358) (lf 132506990739632) (lf 136355548954736) (lf 30239925518358))) (node (node (lf 927820697673220230) (lf 14564270279) (lf 10200793112) (lf 927820697673220230)) (node (lf 1466531) (lf 120410953392339) (lf 100067235512366) (lf 1466531)) (node (lf 62125695688749) (lf 6510313560) (lf 117661569302606) (lf 62125695688749)) (node (lf 66524816023577) (lf 2040023) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 10182981059645284720658) (lf 8043708269824413548682) (lf 100066027552796) (lf 10182981059645284720658)) (node (lf 56628540203047) (lf 48384350765126) (lf 12214362166) (lf 56628540203047)) (node (lf 132504104607919) (lf 2007269) (lf 136353804124246) (lf 132504104607919)) (node (lf 103366643826858) (lf 63778922922044) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 9518817198302440800262) (lf 4362575925) (lf 3293461) (lf 9518817198302440800262)) (node (lf 47832447000599) (lf 6241787981) (lf 14631010332) (lf 47832447000599)) (node (lf 819747502366670982) (lf 14430134471) (lf 123157516910646) (lf 819747502366670982)) (node (lf 132503030800529) (lf 1908841) (lf 16107913328) (lf 132503030800529))) (node (node (lf 13355835527) (lf 106115490054320) (lf 3162451) (lf 13355835527)) (node (lf 120409073868939) (lf 114363102445710) (lf 1785886) (lf 120409073868939)) (node (lf 102816082649227) (lf 136903762043033) (lf 1917114) (lf 102816082649227)) (node (lf 7852236853) (lf 132507057873069) (lf 1982693) (lf 7852236853))) (node (node (lf 25840603766799) (lf 1026937276964864194) (lf 105562780467216) (lf 25840603766799)) (node (lf 15101075609) (lf 123709085573265) (lf 14362632278) (lf 15101075609)) (node (lf 26391433527334) (lf 6510321741) (lf 13826023502) (lf 26391433527334)) (node (lf 1515577) (lf 16309313747) (lf 1515577) (lf 1515577))) (node (node (lf 3422724115) (lf 15638143177) (lf 113259898847256) (lf 3422724115)) (node (lf 1417385) (lf 133605361344659) (lf 117659421818926) (lf 1417385)) (node (lf 62125695688721) (lf 123709823844560) (lf 131955220676686) (lf 62125695688721)) (node (lf 136902151184565) (lf 136355683942582) (lf 136902151184565) (lf 136902151184565)))) (node (node (node (lf 1597575) (lf 106115557187757) (lf 3260709) (lf 1597575)) (node (lf 100615582834835) (lf 15906480331) (lf 131951865233436) (lf 100615582834835)) (node (lf 11879653543) (lf 48934106603545) (lf 15704965174) (lf 11879653543)) (node (lf 1466419) (lf 136905372803273) (lf 15369764960) (lf 1466419))) (node (node (lf 900812294115631238) (lf 811075) (lf 3260771) (lf 900812294115631238)) (node (lf 12684861595) (lf 53331750412361) (lf 1916958) (lf 12684861595)) (node (lf 6862972516324592599178) (lf 136904298930377) (lf 13087801408) (lf 6862972516324592599178)) (node (lf 12685090997) (lf 62129454063665) (lf 16107044966) (lf 12685090997))) (node (node (lf 113809185431691) (lf 118211393167559) (lf 123154966773776) (lf 113809185431691)) (node (lf 123158188490896) (lf 132506252353737) (lf 1335398) (lf 123158188490896)) (node (lf 96768768688294) (lf 123709890977949) (lf 15033983072) (lf 96768768688294)) (node (lf 35737953558569) (lf 1099011914909499570) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 10403111059) (lf 120410416455883) (lf 10201382936) (lf 10403111059)) (node (lf 1876141) (lf 5973385237) (lf 11677777966) (lf 1876141)) (node (lf 106114751783085) (lf 1089996469384528034) (lf 123159664394326) (lf 106114751783085)) (node (lf 136901614182553) (lf 66528238960696) (lf 136901614182553) (lf 136901614182553)))) (node (node (node (lf 1335443) (lf 864795044384964764) (lf 3244331) (lf 1335443)) (node (lf 7969822186296669536392) (lf 1695823) (lf 11677319198) (lf 7969822186296669536392)) (node (lf 15637815465) (lf 66526426882073) (lf 12886425664) (lf 15637815465)) (node (lf 133603213615283) (lf 130307900334283) (lf 16242180192) (lf 133603213615283))) (node (node (lf 11476787339) (lf 1859779) (lf 3252619) (lf 11476787339)) (node (lf 10537345169) (lf 62128917192721) (lf 11678277678) (lf 10537345169)) (node (lf 3288702989) (lf 121510733373595) (lf 123158187999296) (lf 3288702989)) (node (lf 30790016974886) (lf 132507057856721) (lf 1982698) (lf 30790016974886))) (node (node (lf 113811198697611) (lf 5973352521) (lf 16241524752) (lf 113811198697611)) (node (lf 811043) (lf 8265082710607389065360) (lf 1982627) (lf 811043)) (node (lf 1450033) (lf 1008927826794610844) (lf 1982531) (lf 1450033)) (node (lf 66524279136297) (lf 1103514964915290292) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 14161240211) (lf 120410416439435) (lf 136349643374616) (lf 14161240211)) (node (lf 30239724216359) (lf 14832836821) (lf 136351119769646) (lf 30239724216359)) (node (lf 97318524493969) (lf 1876195) (lf 15705227350) (lf 97318524493969)) (node (lf 103916399583387) (lf 958525) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 11208302727) (lf 4362534960) (lf 3178821) (lf 11208302727)) (node (lf 102814874558603) (lf 43435675926542) (lf 548894) (lf 102814874558603)) (node (lf 1342096881098178570) (lf 123709622509781) (lf 1786042) (lf 1342096881098178570)) (node (lf 1482805) (lf 129758144315562) (lf 1917157) (lf 1482805))) (node (node (lf 13624500363) (lf 1745097) (lf 9663922192) (lf 13624500363)) (node (lf 15100780689) (lf 123709085573321) (lf 12886237248) (lf 15100780689)) (node (lf 12685025453) (lf 120960977551514) (lf 15705047104) (lf 12685025453)) (node (lf 101717107957927) (lf 132506990543024) (lf 16644980856) (lf 101717107957927))) (node (node (lf 1187857) (lf 15638012103) (lf 95667712540696) (lf 1187857)) (node (lf 1859747) (lf 133605361361107) (lf 12483674158) (lf 1859747)) (node (lf 35737416622121) (lf 6510313552) (lf 123159127523406) (lf 35737416622121)) (node (lf 106115288719541) (lf 2039991) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 99516071190675) (lf 8634004080183119200394) (lf 12483526684) (lf 99516071190675)) (node (lf 100617059377319) (lf 48384350765078) (lf 13087719478) (lf 100617059377319)) (node (lf 132503030849681) (lf 57181517660230) (lf 15034171488) (lf 132503030849681)) (node (lf 103366643826842) (lf 3162371) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1138823) (lf 4362575917) (lf 3178789) (lf 1138823)) (node (lf 47830836371475) (lf 5436448781) (lf 123155772080156) (lf 47830836371475)) (node (lf 3825606697) (lf 972895731106496662) (lf 12214640694) (lf 3825606697)) (node (lf 132504104607889) (lf 66528037642343) (lf 1982682) (lf 132504104607889))) (node (node (lf 11208417415) (lf 581699) (lf 3293523) (lf 11208417415)) (node (lf 981870491076804746) (lf 113813011087502) (lf 15033171998) (lf 981870491076804746)) (node (lf 129205167055019) (lf 136904298930389) (lf 1982650) (lf 129205167055019)) (node (lf 12416622771) (lf 1067481769849749676) (lf 16643981413) (lf 12416622771))) (node (node (lf 43432789811215) (lf 1630279) (lf 113259361976336) (lf 43432789811215)) (node (lf 15101075601) (lf 132505178595473) (lf 1786019) (lf 15101075601)) (node (lf 26391433527310) (lf 6510321693) (lf 14362001475) (lf 26391433527310)) (node (lf 35737953558581) (lf 16309313715) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 3422740499) (lf 8560262142083443769480) (lf 117657945423896) (lf 3422740499)) (node (lf 1482921) (lf 8929188018558074372242) (lf 14631157806) (lf 1482921)) (node (lf 62126769446957) (lf 1859683) (lf 16242032718) (lf 62126769446957)) (node (lf 106115288604825) (lf 2039929) (lf 106115288604825) (lf 106115288604825)))) (node (node (node (lf 1204363) (lf 106115557187741) (lf 3309861) (lf 1204363)) (node (lf 118207768879251) (lf 14832771277) (lf 16241623068) (lf 118207768879251)) (node (lf 12416524455) (lf 53332287348809) (lf 131953610063926) (lf 12416524455)) (node (lf 1378130076700524562) (lf 136905372803241) (lf 15033221216) (lf 1378130076700524562))) (node (node (lf 1138699) (lf 1630403) (lf 3211625) (lf 1138699)) (node (lf 14832345243) (lf 62128917192783) (lf 16107044894) (lf 14832345243)) (node (lf 8633859947400709554314) (lf 123709622395033) (lf 113262583201856) (lf 8633859947400709554314)) (node (lf 12685058197) (lf 62129655578704) (lf 1982566) (lf 12685058197))) (node (node (lf 96216999387271) (lf 113812943986823) (lf 9664512016) (lf 96216999387271)) (node (lf 319523) (lf 123709085524113) (lf 1917091) (lf 319523)) (node (lf 96768768688270) (lf 121510733455517) (lf 1876163) (lf 96768768688270)) (node (lf 35737953558553) (lf 2007157) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 12013723795) (lf 129206509478091) (lf 15704719384) (lf 12013723795)) (node (lf 1876149) (lf 14564368595) (lf 15704899630) (lf 1876149)) (node (lf 97318524526737) (lf 827491) (lf 14362124374) (lf 97318524526737)) (node (lf 9150418326558640242840) (lf 66528238829624) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 1597587) (lf 1581121) (lf 3277107) (lf 1597587)) (node (lf 1269787) (lf 43985767317574) (lf 12214255646) (lf 1269787)) (node (lf 15637881001) (lf 53332287332377) (lf 1597626) (lf 15637881001)) (node (lf 102816619585683) (lf 130307900137643) (lf 136354475212896) (lf 102816619585683))) (node (node (lf 13624270987) (lf 11953940565911115726914) (lf 3187075) (lf 13624270987)) (node (lf 12953297049) (lf 123709085573325) (lf 12215148598) (lf 12953297049)) (node (lf 11879686315) (lf 120410684874907) (lf 12885729344) (lf 11879686315)) (node (lf 30790016974870) (lf 132507057660081) (lf 16644915320) (lf 30790016974870))) (node (node (lf 113811198697607) (lf 7047159881) (lf 136349106503696) (lf 113811198697607)) (node (lf 1368227) (lf 1728595) (lf 16643981347) (lf 1368227)) (node (lf 35737416622125) (lf 1843297) (lf 1982659) (lf 35737416622125)) (node (lf 66524279136281) (lf 1117027413064843444) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 14161436819) (lf 129206509461643) (lf 10469228572) (lf 14161436819)) (node (lf 56628540153895) (lf 16443482325) (lf 12483739702) (lf 56628540153895)) (node (lf 132503030849705) (lf 1908965) (lf 131955757547606) (lf 132503030849705)) (node (lf 102816351084699) (lf 761917) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 13355786375) (lf 12953559225) (lf 3293509) (lf 13355786375)) (node (lf 120407060603019) (lf 114912858300559) (lf 1597470) (lf 120407060603019)) (node (lf 102816082665643) (lf 119311441764505) (lf 15033909344) (lf 102816082665643)) (node (lf 3825639475) (lf 129207784521898) (lf 16107044965) (lf 3825639475))) (node (node (lf 15944059559947) (lf 1876169) (lf 95667175669776) (lf 15944059559947)) (node (lf 15101075613) (lf 132505178595529) (lf 1597603) (lf 15101075613)) (node (lf 15906250925) (lf 120410617757850) (lf 131954281152576) (lf 15906250925)) (node (lf 12416639155) (lf 132506722107568) (lf 12416639155) (lf 12416639155))) (node (node (lf 360314359609671692) (lf 13490512009) (lf 100065759117336) (lf 360314359609671692)) (node (lf 10773348927599370633250) (lf 120410819158163) (lf 105564793733166) (lf 10773348927599370633250)) (node (lf 62125695688745) (lf 6510280784) (lf 15369617486) (lf 62125695688745)) (node (lf 106115288719529) (lf 1990871) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 1237015) (lf 8634058123378647646346) (lf 105563585773596) (lf 1237015)) (node (lf 96218610196615) (lf 48384350666774) (lf 113261912113206) (lf 96218610196615)) (node (lf 132504104607917) (lf 57181517660198) (lf 1876186) (lf 132504104607917)) (node (lf 103366643761306) (lf 3285391) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1204359) (lf 4362575901) (lf 3195173) (lf 1204359)) (node (lf 47830836371463) (lf 14027432139) (lf 10469818396) (lf 47830836371463)) (node (lf 7046832169) (lf 1777753) (lf 15369420854) (lf 7046832169)) (node (lf 8855234388183685070992) (lf 108807456308923179341512744) (lf 16644784248) (lf 8855234388183685070992))) (node (node (lf 13355901063) (lf 614467) (lf 3318163) (lf 13355901063)) (node (lf 414364153013288980) (lf 1712209) (lf 1875998) (lf 414364153013288980)) (node (lf 129204361715851) (lf 123709622493337) (lf 16644522104) (lf 129204361715851)) (node (lf 12685058227) (lf 1080994217999302828) (lf 16644874360) (lf 12685058227))) (node (node (lf 43433863553039) (lf 47834058006599) (lf 117657408552976) (lf 43433863553039)) (node (lf 105563586494608) (lf 132506252353741) (lf 15033172003) (lf 105563586494608)) (node (lf 26391433494542) (lf 123709890978005) (lf 14362894422) (lf 26391433494542)) (node (lf 31339772813337) (lf 16309182643) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 5570224147) (lf 1663051) (lf 14630977560) (lf 5570224147)) (node (lf 1876137) (lf 1744981) (lf 123156980039726) (lf 1876137)) (node (lf 62126769446953) (lf 1594329250314862626) (lf 136353267253326) (lf 62126769446953)) (node (lf 136902151184553) (lf 66528305946681) (lf 136902151184553) (lf 136902151184553)))) (node (node (node (lf 1335435) (lf 103916399665309) (lf 3326245) (lf 1335435)) (node (lf 118207768879239) (lf 15906513101) (lf 136349911810076) (lf 118207768879239)) (node (lf 15637749927) (lf 66526963769431) (lf 16241836086) (lf 15637749927)) (node (lf 102816619602099) (lf 132506789159081) (lf 15705309280) (lf 102816619602099))) (node (node (lf 2885804043) (lf 1663171) (lf 3309929) (lf 2885804043)) (node (lf 14832607389) (lf 53331750412305) (lf 1982494) (lf 14832607389)) (node (lf 3288703019) (lf 136903761928345) (lf 117660629778496) (lf 3288703019)) (node (lf 16443220149) (lf 62129655382064) (lf 16643981414) (lf 16443220149))) (node (node (lf 113809185431687) (lf 118211393151111) (lf 15704653840) (lf 113809185431687)) (node (lf 352291) (lf 132505178546321) (lf 16107044899) (lf 352291)) (node (lf 96768768655502) (lf 121510733389981) (lf 1597542) (lf 96768768655502)) (node (lf 66524816023607) (lf 8121131093) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 14161207443) (lf 129207314784459) (lf 131951596797976) (lf 14161207443)) (node (lf 1026919682631073954) (lf 14832804051) (lf 131953073193006) (lf 1026919682631073954)) (node (lf 132503030849709) (lf 860261) (lf 15369683030) (lf 132503030849709)) (node (lf 103916399648939) (lf 66527433523256) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 873787397950750854) (lf 4362567736) (lf 3309875) (lf 873787397950750854)) (node (lf 102814874558611) (lf 43985767317518) (lf 1523742) (lf 102814874558611)) (node (lf 8560118009301034123400) (lf 53332287234073) (lf 13825949774) (lf 8560118009301034123400)) (node (lf 133603213598867) (lf 129758144512202) (lf 835685) (lf 133603213598867))) (node (node (lf 11476885643) (lf 1679555) (lf 3219847) (lf 11476885643)) (node (lf 15100780697) (lf 132505178595533) (lf 1523875) (lf 15100780697)) (node (lf 12684992683) (lf 120960977617098) (lf 15369502784) (lf 12684992683)) (node (lf 30790016876566) (lf 132506990739664) (lf 16242311280) (lf 30790016876566))) (node (node (lf 783705509597364358) (lf 14027399367) (lf 85772107743256) (lf 783705509597364358)) (node (lf 1400995) (lf 1522262859110170642) (lf 16644333688) (lf 1400995)) (node (lf 26941189365777) (lf 53332488683600) (lf 16644595832) (lf 26941189365777)) (node (lf 35737953542169) (lf 2040051) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 7748434236364146507923) (lf 129207314768011) (lf 95667980976156) (lf 7748434236364146507923)) (node (lf 30239724199943) (lf 1761367) (lf 105565330604086) (lf 30239724199943)) (node (lf 106114751783057) (lf 1941733) (lf 16242098262) (lf 106114751783057)) (node (lf 846779546229620890) (lf 7315628093) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 10134610055) (lf 12953559217) (lf 3342661) (lf 10134610055)) (node (lf 120409073885339) (lf 114363102478534) (lf 13825064990) (lf 120409073885339)) (node (lf 129204361732267) (lf 123709622509769) (lf 1876154) (lf 129204361732267)) (node (lf 7852171315) (lf 1941613) (lf 16108003440) (lf 7852171315))) (node (node (lf 24740957921293) (lf 1745101) (lf 100065222246416) (lf 24740957921293)) (node (lf 12953264273) (lf 114912858284177) (lf 13825761358) (lf 12953264273)) (node (lf 15906349229) (lf 1810525) (lf 16241918016) (lf 15906349229)) (node (lf 100617327796375) (lf 16443662547) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 14026940559) (lf 14564335817) (lf 12483493912) (lf 14026940559)) (node (lf 1384611) (lf 133605361377491) (lf 13087653934) (lf 1384611)) (node (lf 35737416622097) (lf 15101305049) (lf 13825261646) (lf 35737416622097)) (node (lf 106115288719513) (lf 1990839) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 30238650343447) (lf 5436448843) (lf 113260167282716) (lf 30238650343447)) (node (lf 100617059360903) (lf 47834259308566) (lf 117659958689846) (lf 100617059360903)) (node (lf 132503030833297) (lf 57181517430822) (lf 1785958) (lf 132503030833297)) (node (lf 102816283967642) (lf 3326211) (lf 102816283967642) (lf 102816283967642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16f6225816309cd 0x16fe0b1816909b9 0x16fc21e81610885 0x170615682948b7f) (w 0xa822e1c25f0485 0x5122e2c2a504ae 0x57c10d45c78086 0xe0607c83808b93)) (q (w 0xa822e5c03300ad 0xc8412142b98572 0x17360ec821a8643 0xcda2e7c1cf0365) (w 0x4940a845d184e2 0x175607c81428ba7 0xd722ebc1610435 0x65c00b45d9861e))) (q (q (w 0xb0c15145db81b2 0x17760b081428587 0xfba2efc38506fd 0x130c00b45e1870a) (w 0x27400b45e38a8e 0x145425b851b0132 0x152426280168133 0x27c04b809b013b)) (q (w 0x12ec00b40998132 0x152c00b44bb8a56 0x12dc00b44c58992 0xaec12144b78a2a) (w 0xc7419044c98692 0xc8615a8242863b 0x152e1178231066d 0x12d627d84b5002d)))) (q (q (q (w 0x14bc27f81cf0af1 0x13fc18785108bcb 0x73c2ca45e78a06 0x3ba2f4c5030a66) (w 0x130c271820902e2 0x17ae09d85190ade 0x102c0c683fd0829 0x15bc26180ee87fb)) (q (w 0x106e20d82348817 0x100606e8401081d 0x68611a81a1083e 0x7f2207c2730675) (w 0x4940a544c38146 0x17be092839a8bdb 0x13822f8c1790445 0x8b412845f38532))) (q (q (w 0x17de17e84e28beb 0x5a2fcc20708ed 0x5a259c4b309be 0x53225fc543097e) (w 0x4022fdc0530246 0x9841c8410181aa 0x53a2fec3bb0772 0x7e22ffc0fb02e2)) (q (w 0xef2300c209031e 0x13ca131c25f04c6 0x6da301c4e3061e 0x81c10b46058106) (w 0x182618983ec8c0f 0x182e28080f90afd 0xe92306c31d0609 0xf742d643a586ee))))) (q (q (q (q (w 0x6ac0fd460f8ae2 0x4640a44611834a 0x7fc09b812c8c27 0x10d41fd412d83f6) (w 0xfee06e8003080a 0x18562da81cf0a75 0xf661eb83d90aed 0xf642dd83dd0af1)) (q (w 0x13fc1ef85768c2f 0xf841ee850e8c33 0x95c2fa46198c32 0x6e230dc2a50542) (w 0x734302461d8316 0x188617783528c3f 0x188e30780f909c5 0x86a312c18b0369))) (q (q (w 0x73c239462782a6 0x73c26e4629839a 0x7541f6462b89b2 0x18be15e82428c5b) (w 0xb64148829f074e 0xc0e19e833b0606 0xdaa318c0f90291 0xe72319c0db06e6)) (q (w 0xa9231ac0370072 0x4e4181463784e2 0x18cc138839d072e 0x984169430387ba) (w 0xe7231cc3b90776 0x86a31dc033006a 0xa40a7463d839e 0x1906092814c8c7f)))) (q (q (q (w 0xdaa321c1cf0931 0xf7c1b5464587ae 0x19260b181448c8f 0x6d2325c0f9028d) (w 0x193e0ea864d80fe 0x532328c0a10671 0x532329c1370276 0xb6c19b46558216)) (q (w 0x19660ee82228caf 0xcf232dc2010431 0x108a32ec22f0462 0xd1c2644423886a) (w 0x197e16083628993 0xfba330c2710679 0x39410946638706 0x4b2333c1890ccb))) (q (q (w 0x45a096c1ff01ae 0x114208bc25d04b6 0x5040b084ef02be 0x19a60ea854088a3) (w 0x90a16fc2df0679 0xd2419b466b8692 0x19be07481888cdb 0xedc1dd81130721)) (q (w 0xc6c18f82428ce3 0x19d619582428ce7 0x19aa144c2890671 0xaec190466b868e) (w 0xc86160829e8577 0x5a1eac1af07a9 0xb2c12140df81be 0x111c0b181468cef)))))) (q (q (q (q (q (w 0x45e08b82508cf3 0xda233dc0f908d5 0x9c414f436986e6 0x19fe18883588cfb) (w 0x67c1fec3fd01b9 0x1a0e19f83588d03 0xdaa144c2890679 0xc9c121436b87ba)) (q (w 0xe0c1de4327865a 0x76410d83ef02a6 0xc961928674865b 0x542163c2c70ced) (w 0xc415046558caa 0xab41d646758072 0x19de1538294875b 0x124c342c08905f9))) (q (q (w 0x1a2618c83588d0f 0xd62345c10b0201 0x107c11a468d868a 0x1a3e1c2837a883f) (w 0xd6a348c4eb09de 0x1a1c26c4693854e 0x124c02285f28d2b 0xd8c06082a7087a)) (q (w 0x180c341469789c2 0xd1c27383dd07ae 0x11da341c4e5066e 0x1a5c22d44778c0e) (w 0x180c18984e70d2f 0x9242704699860e 0x8c14f46918d22 0xa9c1ab469b8542)))) (q (q (q (w 0x1a76160869a86af 0x136434fc2490d0d 0xc4c34b46a187be 0x180c34a4697860e) (w 0x1a5c34a46a389c6 0x92435184e7068e 0x1394341827109c2 0xf741eb84e309e6)) (q (w 0x942341c4eb07be 0xbf2128c29f0d36 0x1a5c34346958102 0xe1412483ad09ce) (w 0x138c12884f309c2 0xf7c1ee83d709b2 0xa44145839f09d6 0x90c1d084ef051e))) (q (q (w 0xeb627484df0d06 0xd6a341c24905f1 0x30422d4687868a 0x1a9e30183588d4b) (w 0x138412486990d05 0xa2c148828f04a2 0x13cc27184eb09be 0x754061845a8d07)) (q (w 0x1392315c4d90c56 0x1a0c34cc24305b6 0xeb416a84df09d2 0x19b21d6c3d707ba) (w 0x107411a466d84de 0xd5e1ab8250846b 0xa5a20ec1d9042d 0x28c19e4683808a))))) (q (q (q (q (w 0xd1c34b869e8d53 0x13cc1ef84d909ca 0x138c270824907ae 0x174234bc4eb07ba) (w 0x1a5c272869f868e 0x1aae10681fa8d2f 0x138c1eb82490d45 0x1a8e1ef84eb07ba)) (q (w 0x1744138833f06ad 0x180c26f86a309c2 0xf741eb869709ce 0x944348435789ca) (w 0xe5c19b8365051a 0x13ac26f84e504de 0xcdc272469189c6 0x1a443388287051a))) (q (q (w 0x137c27483570486 0xf5c27983dd075a 0x1a460e6821a86af 0xda2319c2330c65) (w 0xde41e9436981b6 0x66606c819887a7 0x9e2095c0d70255 0x8c41724279845e)) (q (w 0x40e06a81028463 0x9ea13ec22f04f9 0xddc1d3427b845e 0xe461ba839085cb) (w 0x191a1d3c0db0c89 0xbd41ea464581b6 0xdae06d836a87ab 0x9a21c3c36f070d)))) (q (q (q (w 0x33c08d4227844e 0x9a61b783888237 0xb5a0c6c0d10319 0x34c1b342d78452) (w 0xc0e32e830281a7 0x1a0208bc22d022d 0xffc001436786e2 0xdc620280dc8007)) (q (w 0x3721c4c40701b9 0x103406e43ff8812 0x101621a842881bb 0xe22203c4350821) (w 0x10cc1ff4389886e 0x1026218842a87ff 0x1092201c4270805 0x109c11a440d884e))) (q (q (w 0xe20c8002846b 0x5a06ac0d5002d 0x35c00b40db81b6 0x36606c801681af) (w 0x5a070c0e1002d 0x132c00b44118922 0x109626980168833 0x5a213c4d7002d)) (q (w 0x240774017899a 0x3e00780ee8013 0x3ba009c01301dd 0x8ac06940ef897a) (w 0x8cc1b440d386da 0xdb611983a68457 0xf521d3c2330c89 0x8cc1b5437986f2))))))) (q (q (q (q (q (q (w 0x36e11980da86d7 0x1042077c54d01dd 0x153c20c43d5893a 0x10662aa84248823) (w 0x5a212c557084d 0x3441b340178aa2 0x13a426f869886cf 0x9bc272442786ae)) (q (w 0xeb421383c3072e 0xef21abc4ed06ae 0xe9409e80e30722 0x362213c671075b) (w 0x942214c00f0012 0x2240da426b84d6 0xef409e83a48857 0x8142004431876e))) (q (q (w 0x16fc2fc82188867 0x116c2df85cc886b 0x12461588682886f 0x13c225ec18b0c9d) (w 0x20417d44cb86ae 0x10dc26e44cd8626 0xb9221bc0bd016e 0xe5c1ce84d38272)) (q (w 0x153601080d489af 0x13aa217c235085d 0x10b41c3454f8492 0x9c419d43878712) (w 0x10b621a84dc8713 0xcd433a869b0965 0xb541338336886b 0x135e13884d68aaf)))) (q (q (q (w 0xee221bc0bb086d 0xef2130c3bb04c2 0xa0414a45cd830a 0x19c16b42818506) (w 0xe5a033c2f905fa 0xcea141c3a104de 0xd7214ac0a304ee 0x1a842754645855a)) (q (w 0x191e271860309e2 0x662340c09f03f5 0x7fc0fe8697834e 0x1a861ee84f08d33) (w 0x99c2e046478c8e 0x4a404d81fc8b83 0xcec03982308d47 0x1a942fc841c8d5b))) (q (q (w 0xb92216c4dd085a 0x10dc21645f98242 0xd8c3138262885b 0xd2c23b44378596) (w 0x13cc3158357086e 0x139c27884e507be 0xc4c2fb44378c8e 0x30c249845b0112)) (q (w 0x13ac124843709ba 0x138c27983df09b2 0x10de32384e709e2 0x116e1ce85f9072d) (w 0x191c273842d09e5 0x17ca216c43709de 0x10f402282b10a9e 0x13bc21680c50926))))) (q (q (q (q (w 0x139c14984e3086e 0x90a216c6a10c8e 0x134a1a6c34f069a 0xd3e1cb839d0522) (w 0xe5a21bc2ad06b5 0xca4121443d8742 0xa342e14329865e 0x1ab419b432f85e6)) (q (w 0x7f4038819888ef 0x6bc1e944d383f2 0xf4e11d84ca835f 0x88a146c28d0485) (w 0xf5c27844cb8416 0x8fc23b442d885a 0x174211fc4d7069e 0x4e409542ed85da))) (q (q (w 0x8fe138823e8257 0x17d4013801d0125 0x9e1a6833a803b 0x10f2176c2f305d9) (w 0x1cc21a443d84da 0x10d613885d10676 0xcf213ac2750541 0xae223bc2e30142)) (q (w 0xadc31742b984da 0xaf41c5843089bb 0xa2c1d6438b8486 0x65c0ff43ad8ce2) (w 0xf741eb86a689d7 0x139a277c4e709e2 0xcfc21a82a706ba 0x13b421684e109de)))) (q (q (q (w 0xf5c301443589ca 0x139c27886a1086a 0x93612682a2886b 0x22419e82d505fd) (w 0x92c249867509c6 0xa7c26c84b3048a 0x9c41ef84770d36 0xaec27284ed09b6)) (q (w 0x13a421684e107a6 0x10d4278835709be 0xd5e1b2837c8497 0x4cc14282eb0341) (w 0x2a605480a7020a 0x1442099c1190289 0x4940ff41a183b2 0xbae0b08218850b))) (q (q (w 0xf4e0aa815b06e1 0x10b60aa815b01b9 0x10d60fe81a703fd 0x141c009800f0969) (w 0x12ce0bc814a8927 0x7f2249c0090925 0x40c0a844d9824a 0xa40a844db8caa)) (q (w 0xcec039833689bf 0xda41e583e280e7 0x9f6143827c86d3 0x9e2143c19303f1) (w 0x9e61ce83990516 0x40a249c5070925 0x12c25a44e1821e 0x1c40fc44e5809e)))))) (q (q (q (q (q (w 0x105c0c644e783fa 0xaf414f419f833e 0x13a60d38212882f 0xa32276c06d01b1) (w 0xa3619e833b05de 0x9f415144ef84ae 0x35c06a815084fb 0x153e162844a89e7)) (q (w 0x4ae1ce812b072d 0xa822e1c5e50435 0xe72277c2a509de 0x101c1b845f384e2) (w 0x17e60b086908bef 0x132a1bfc0f906fd 0x4fc172460382fa 0x4ce099839a8c4f))) (q (q (w 0x1aa411882ef0675 0x8c617782308c57 0x862317c0f90b19 0x96c2fa464782be) (w 0xf401f83fa8ceb 0xe64145839c807b 0x11c024843a807f 0x127c02184448517)) (q (w 0x18bc281428b8516 0x11160b0814687f7 0xe62317c08905f5 0x189c0fe46a18746) (w 0x1262313c03f0732 0x14fa352c52d0092 0x10620bbc45302ee 0x1a9e2d1800f0012)))) (q (q (q (w 0x1ab60b8816b0011 0x1abe0b8816b0d4d 0x147c0078009096d 0x35c06a814a896f) (w 0x356077800f0012 0x5340a580310a99 0x12de00984b68a9b 0x352358c4e70a99)) (q (w 0x1ac40fe40d58026 0xf52359c11d0d63 0x4c2538009001e 0x6f40fc44a7894e) (w 0x3c00984ba837b 0xe9235ac5370012 0x1ade1dc83bd051e 0x1ae629c82490a5d))) (q (q (w 0x7e21abc38506ad 0x4340a541ab8356 0x194c0fe410d8222 0x6940d54653823a) (w 0xabc15985628357 0xb1e16383bc8d77 0x9ee19e828904f5 0x78e0f181e70011)) (q (w 0x13f20f3c3450905 0x49413c44838492 0x1af6092839c84f3 0x1afe11c823b06a1) (w 0x53a360c1e70af5 0xf52361c01f004a 0x90a362c04b009e 0x27c19c42cf859e))))) (q (q (q (q (w 0x1b2613882a08d8f 0x1b2e293831308bd 0x1b36288831308b9 0x1b3e187831308d1) (w 0x1b3c23983110b29 0x15ac18c84648d9f 0x1b4e18c84588da3 0x1b3e36786d10af1)) (q (w 0x1b4623883110b25 0x1b560a780330295 0x1b0236bc24905f9 0x13f236cc33f0672) (w 0x13f236dc50d055a 0xdcc1b646dd8092 0xe9e1b983a686db 0x6ba1b5c37306d5))) (q (q (w 0x4c21441af85ea 0xa3632e828c8853 0x10a2135c23904d5 0x147c25b442981de) (w 0x147e13884ee896f 0x11fa36fc02909c1 0x88a21cc439055e 0x8e41d2447f83b6)) (q (w 0xdd41bb83b8874b 0x40607281008dc3 0x15321c8c3a50721 0x9c42e243a5806e) (w 0xe6401f82e48b8b 0x16b41c285ba8dc7 0x13ce00984f28dcb 0x5c407786ad001e)))) (q (q (q (w 0x4c21246e782d6 0x1ba62d38009001e 0x2922fec6e10bf9 0xb0406446eb80d6) (w 0xc402c46ed858a 0x82c10480d48ddf 0x1bce03581fa8de3 0xef232cc1810cb1)) (q (w 0x4c06d46638cc6 0x1bd61b98009001e 0x10a237bc11903f1 0xac42b246f9831e) (w 0x18fc15246fb88a6 0x1b3427f463f80aa 0x1bf609286b08d9b 0x8cc117823708b5))) (q (q (w 0x1bfe04f833a88b7 0x542380c2770d51 0x1b3c1ac4703809a 0x1c1e03581fe8e0b) (w 0x1c26371813d0731 0x1ada385c1630875 0xec15043918722 0x2842a6470d8066)) (q (w 0x127e124849e8e1f 0x9c433e822d04a1 0x1c4e18783588e23 0x6be0d7835f07e1) (w 0x1bd21afc1d50c09 0x191a086c1ab021a 0x2400b4605840e 0x1c562cd8013001e)))))))) (q (q (q (q (q (q (q (w 0x1c5e009800901ad 0x4c0078009097d 0x3e427e44bf8aba 0x10c0a3455f8abe) (w 0x9a621782688e33 0x1192217c0470ac9 0x11c238dc08900fe 0x13fa344c5930d12)) (q (w 0x20638d845d0102 0x3c00980090821 0x4c35345998b32 0x144407c85ae8d4f) (w 0x146404484f48e3b 0xa6a38fc3dd07be 0x6da390c2490092 0x3e41af47238112))) (q (q (w 0x1c9e024855a8e4b 0x14f2394c049028d 0xa62228c4510b7e 0x3f40a742998492) (w 0x1cae02184a08b7f 0x10ca396c3f307d5 0x4fc35844338406 0xbe017811a8e5f)) (q (w 0x1cc61a18341083d 0x51a399c2770739 0x85a017c143005e 0x27c1c441438bca) (w 0x130e09484c28713 0x1a6a39ac27100e5 0xf5c0a1473784e2 0x1a76138869c8e73)))) (q (q (q (w 0x1cee1d0826d0735 0xe6a39ec2d10779 0x1792137c3a104de 0xf402e473f87ae) (w 0x1760f2840a807b 0x40a15ac2b504d5 0x40e0a6814b0042 0xfc2270c02109c1)) (q (w 0x15da0f5c1eb071a 0x50c29743f187ae 0x98c14882428e83 0x20425042638776) (w 0x98e17982628523 0x1922179c2c10779 0xdc27743bb8086 0xe6a324c39d0c76))) (q (q (w 0xb3a09ac135027a 0xc9c1b1413d8592 0xb3e1c782428593 0x85a3a1c0350269) (w 0xabc1ad4745839e 0xd6418785670e8f 0x1d2e0c585ce8e93 0x1ada3a6c0f10c39)) (q (w 0x8a417f474f823a 0x14c32a4225844a 0x7f427481fe8453 0x49438144e9824a) (w 0x91c18682fc8e07 0xc3602a8150848f 0x4940ff874d0295 0xd6418784548e9b))))) (q (q (q (q (w 0x10e42ec47498e92 0x10e63a48345091e 0x1d2608e816d0299 0x117236ec6dd0929) (w 0x11820d0c6290342 0x1162314c6290cd2 0x19a617b80810106 0x1c5a350c1210d41)) (q (w 0x29238bc0ef001e 0x10a2009c013001e 0x1a9a0bfc17f0306 0x73c21f41838b46) (w 0x81c24546a788aa 0x12543a284b08917 0xdfe124837e8ea3 0x2923a9c06906cd))) (q (q (w 0x122a052c005000e 0x1ca2245c2170bae 0x3e42e747558e3a 0xc3c1f747578952) (w 0x10141e94759839e 0x1d6e107840a87a7 0x1d7627e81cf0acd 0xbf230ec61d03f1)) (q (w 0x12b23afc249061e 0x9dc06f470b8e16 0x6140644761845e 0x9242d541858446) (w 0x123e1a2848e8ec7 0xabc22080b908f5 0x11061ae83450a2e 0x9c419d869b0131)))) (q (q (q (w 0x9c409547658a46 0xcfc3b2847a8ecf 0xd741a28441054e 0x1d961ef84ae8883) (w 0x110628d844106b1 0x11023b4c2490d29 0x1da42d644418622 0x612188c3110aca)) (q (w 0x1c5c0ed82090d02 0xe741bb83a30df2 0xe9c2d98271072e 0x1104188809106aa) (w 0xe9c11f468187be 0xc44340876b8b66 0xf7c2c283df05ee 0xcf41e4834e8d03))) (q (q (w 0x8dc128476d8676 0xe3c38883ad084e 0x83437680c90b9a 0x39c0c0822307b6) (w 0x2441aa876b03ba 0xf7c188858505ee 0x114a0eec4410d02 0x1862188c565055e)) (q (w 0x7760ee84278362 0x1d92094c1290739 0x123c1ac41dd83ba 0x1a061ef85248883) (w 0xf7c3b5c3db0b75 0x7741ef84708edf 0xa54118870083bb 0xe72118c5850b66)))))) (q (q (q (q (q (w 0x10c229477181ae 0x11fc08c8153028a 0xf7c0c182090c02 0x77c05f86810c06) (w 0x824111477383ba 0x1c220c3c1870306 0x61a265c4cb0242 0x1dcc2d984cb017e)) (q (w 0x7740ef86810282 0xcf20c3c3df0c66 0x7cc265c33b0c42 0x10e2310c271073a) (w 0x18843b9c61907ca 0x88c2c285b30506 0x1dbc1aa81b10302 0x18cc34081df016a))) (q (q (w 0x7740c380bf07be 0x16cc11f8772830f 0xf8405f81870b0a 0x6c405a83df0c66) (w 0x61e3b281dd0ede 0x11420eec42f08a5 0x6c4334442f8282 0x9ae11b826a88a3)) (q (w 0xad2310c06d0de5 0x341184237846e 0x9e32e80268463 0x98a118c2310a49) (w 0xd431542638dc2 0x7e41bb8428856b 0x114a300c6010732 0x3415a46698566)))) (q (q (q (w 0x61e0c38592856b 0x16142d9823f0ac9 0x11c42d686950492 0x1bce1d38577095e) (w 0x15dc3b2c31308e1 0x19f2379c5bb0de6 0x91433e476f8582 0x9243b785648ee7)) (q (w 0x9142c285b30b5a 0x1bcc25784710d2a 0x30c2dd85770eca 0x27c3554187830e) (w 0x61e1ef81868de7 0x61a24fc49f0951 0x1b2c28c418787b6 0x69c08081c08ecb))) (q (q (w 0x82c10481828203 0xac61588298834f 0x1b8a112c2250a89 0xc4c236413f827e) (w 0x5c4278476f8ae6 0x4942924775830e 0x1dde12580fb0296 0x1dda3bcc0fb0bd9)) (q (w 0x1dd63ba85b3030e 0x1472300c1250c01 0x14923bbc519061e 0x18cc111816b0c02) (w 0x49422d86b08c03 0x1804110852508b7 0x61c12585b30eea 0xfbe37283ee8443))))) (q (q (q (q (w 0x149410581250dc5 0x61c12586330b66 0x17c33142218442 0x76c37080d50e92) (w 0x3240c281790386 0x88432c81870496 0x11042ca40c98d9e 0x92a064c6cf0192)) (q (w 0x7da0c2c1df0be2 0x32407f81bb0132 0x1b8406a81390296 0x17c40bc81db0bfa) (w 0x8840c286590496 0x16ca064c525030e 0x13c437086f10ef2 0x32410f8221030e))) (q (q (w 0x4e61c885fc8193 0x6f2064c0c90a49 0x17c423f80d5023a 0x3560bc86e10cb2) (w 0x16419086ed0759 0x7bc0e086c3022e 0x1adc0a586d5071e 0x1bc43bc80fb0bfe)) (q (w 0x2f406a821d0416 0x5e437080c50186 0x45e33a83bc81ab 0x32412580d50a49) (w 0x16da064c1870442 0xf7c06440d587de 0x1ddc29340c987c2 0x61e334835c830b)))) (q (q (q (w 0x175a0ddc0d70dc5 0x76423841bd83b2 0x1b3c06480d50a7e 0x76e1f083df06aa) (w 0x1614050865b03f5 0xf841188419032a 0x92c064853f02c2 0x18d431341df8b6e)) (q (w 0x7de31981230b66 0x9742cc807b0125 0x9142fa85df04b2 0x3c407d87490546) (w 0xa9c2b281c100a2 0xd740c386450386 0xf84045819501aa 0x76c0ef81f70832))) (q (q (w 0xc3c213407b8b6e 0xf7c29283df00f6 0x7ec0ca80d680f7 0x12c13a40d583fa) (w 0x49e0938732830f 0x4940edc19503fd 0x36406b81fe83bf 0x16ea04ec09d0cba)) (q (w 0x159203dc07b07be 0x184408041f78492 0xe7411780d88203 0x8760ef812503fe) (w 0x52a0fbc1f70b59 0x161207dc17501f6 0x494399422187be 0x1ae4296421d843a))))))) (q (q (q (q (q (q (w 0x1a2c08881c08463 0x60c073824304c2 0x7fc0808137072a 0x2740ca806f05ba) (w 0xce419d829501aa 0x16cc14185250cba 0x2c410941118c66 0x7fc09b80770202)) (q (w 0x22c3824077832a 0x3541f0809d00ee 0x14942d9865d0e02 0x1ec1108111067e) (w 0x7da03bc0c906aa 0xc3c17c8245082e 0xddc01383e10aee 0xcc4177839706a6))) (q (q (w 0xd54088807705aa 0x88403d85b30506 0x14942d9821d0c66 0x9e1ef86330442) (w 0x106203bc4dd053d 0x11f2045c0a10146 0x28420c409d868a 0x18cc01386350b0a)) (q (w 0x1dc2013c5250b66 0xc430d40b18a96 0xf7c01340398072 0x4461628186804f) (w 0x61e00680a30c55 0x7061ba8377076d 0x19b20fbc2e10ca1 0x61a10ec6730602)))) (q (q (q (w 0x9b4339418784e6 0xe843394221845e 0x8841908671045a 0xa42110c65f063e) (w 0x9860db825d88a2 0x38606d80e10375 0x136a0ddc1a10435 0x18cc26b426d8246)) (q (w 0xa3e147839684eb 0x192a148c62909ed 0x11c325429582c6 0xb7634784a8853f) (w 0xc0622680f9087d 0x7ec0c9811d0851 0x192c27b41fd83fa 0x36a198c6a50a72))) (q (q (w 0x35a04dc09b012e 0x80435843758246 0x14321c8c21702a6 0xfaa1cac5ab01f2) (w 0xe4410d436786ce 0xe8612485ac8723 0x976040825d0929 0x6e2041c08305f9)) (q (w 0x3e430f43ad81f2 0xfbe12482fe876f 0xcdc20bc267052d 0x52c270814c884f) (w 0x114639584468883 0xd6a23ec6870919 0xc5c20f447f867e 0x181c2464315862a))))) (q (q (q (q (w 0x7940f08182862f 0x3261ed80c883cb 0x16ca1d2c00d0749 0xebc1cf82670266) (w 0x81c1754133852e 0x97c12c867c883f 0x97e07f85d284b3 0x362022c0450561)) (q (w 0x1c1a270c30d00a6 0x9f4152454b832a 0x52c3a1815084fb 0x6fe09181bf0df2) (w 0x14ba2efc12509b5 0x11fc19d45f187ba 0x3c00484f28beb 0xf2c1d383688013))) (q (q (w 0xa460d08290801f 0x22417f85570535 0xd8c153829686d3 0x5bc35943a7867e) (w 0xe46092839089e7 0x14b22abc1cf0e45 0xf7c39f45fd8eba 0x170e2e1852e8bff)) (q (w 0x1192108c2110eb5 0xacc1ad46018166 0x82c0b586b08567 0x82c2054611823a) (w 0xfc42f2420b8412 0x186e271852f0bae 0x11940ea83d90af1 0x2fc12e81b7017e)))) (q (q (q (w 0x3e4228861b0c3f 0x192a30dc4e309fe 0x138c27f852f02c2 0x138c27f80f90c3e) (w 0x3e430d86790c36 0x186e2b884e309fe 0x180624081cd0c01 0x17230fc0750331)) (q (w 0x98427f405d83c2 0x59c0b2836683c3 0xf5c2bc83850436 0x6dc2b8857700ca) (w 0x13fc2bb85ff0366 0x4ec08141658a5e 0x1b8c1ab861684c3 0x184409283a90ae2))) (q (q (w 0x151c0b2861b0ae6 0x64c2bb41658a32 0x5c42f5840b03f2 0x151c09286110296) (w 0x3c428c861b0282 0x1c221abc57302ca 0x4940a583a906da 0x186c0b2857301e2)) (q (w 0x17941c841658a32 0xd5c297857302ca 0x5962a385190c36 0x1ada083c107070d) (w 0x40a1abc3b90e5e 0x3940748139024a 0x86c103860081d3 0x85a09cc4ff0432)))))) (q (q (q (q (q (w 0x73418a83678866 0xd1424080b308ca 0x1514260856d0686 0xd341c4438789fe) (w 0xe263a38558869b 0x50a219c7390aed 0x14bc0b28575071a 0x34c20484148287)) (q (w 0x6dc1be8065031a 0x14ba032c0f90366 0x17fc10884810c0e 0x80428c85770286) (w 0xe6c13886388287 0x1c441c4418d84de 0x111c2b5818d0766 0x11441a285690c26))) (q (q (w 0x119406180bf0ad6 0xe342bc838f03aa 0x15d42b880f90302 0x6362b984ff02ca) (w 0x6341f583d100c9 0xe342bc838309fe 0x12040b285750ae2 0x14640a1820b041a)) (q (w 0x110409285728287 0x14640a1824b0bd6 0x14bc10084328287 0x1bdc31841438286) (w 0x15c407c81b30316 0x13cc22384e30086 0x13fc2a3805d017e 0x14640a181650aea)))) (q (q (q (w 0x3a4311405d8386 0x17412e81ed036e 0x13fc11181c30942 0x50c28c81650aea) (w 0xe0c396821680bb 0x3a62f2852f0af2 0x80c032405d80ba 0x15cc37e84e30e82)) (q (w 0x15c4111852f0bca 0x13fc2a3805d022a 0xfc40a183830a32 0x4642ea860e80bb) (w 0x196205819303f2 0x15dc27f80e902fa 0x50c28c81650aea 0xfc402e811302a6))) (q (q (w 0x92c0bc85c281d3 0x1740a983f101d2 0x15e202ec1650aea 0x5e429783d70c7a) (w 0x15dc0b2857509fe 0x82c03240e982a6 0x15dc27f818102fa 0x54c28c81650aea)) (q (w 0x1752032c0e909c6 0x196c0a981f90232 0x19428c852f02a6 0x3a427184ff0c1e) (w 0x5fc228864a80cb 0x138c30780650326 0x15bc27f815301d2 0x14640b285750aee))))) (q (q (q (q (w 0x192c09c845080cb 0xe1c1ad40e989fe 0xa9c168856b06ba 0x57c0ad8447077a) (w 0x1740b2857501d2 0x30c23240e980ca 0x62c30b84a10c9e 0x44e27f80e90a5e)) (q (w 0x88c36781e30bb5 0x120410680b50d46 0xe8c1ad835d068a 0xef415383b90ae6) (w 0x3a429781130ad6 0x15d42bb856f0a8e 0x19402e851902ca 0x11940e681e081d3))) (q (q (w 0x14bc32384470166 0xd14240809f0d56 0xef4153835b07ea 0x14640b285750ad2) (w 0x13fc07c806500ba 0xb6c02384268227 0xb1c15383610ab2 0x151c2b483bd05e6)) (q (w 0xb442e640478ade 0x15aa023c047088e 0x19407481130e7a 0x4560b2857500ba) (w 0x57c179829f0ab1 0x11c2978115088e 0x15dc07481130ad6 0x19402e81650aea)))) (q (q (q (w 0xd5a023c60f09fe 0x17c1de40e98e9e 0x1740748125029a 0x5942ba80650a8e) (w 0x44e28c804709c6 0x4560a683a500b1 0xa142ed83c50c75 0x5340108113022a)) (q (w 0x17407481250296 0x5942ba85470aee 0x146402384e300ca 0x178c23b85688227) (w 0x841de85fb053a 0x3a4092814b029a 0x15d42a3857700ba 0x11c271806502ca))) (q (q (w 0x14e2023c1130a32 0xe4c128405d8d1e 0xdcc119822b0ce2 0x19aa032c36b06da) (w 0x34c1bd40e98596 0x4e61ef85b68227 0x50e29381cf0a25 0xce20b2c21b0931)) (q (w 0xf041df81fb06f2 0xc4c041417f87ae 0x63602182948107 0x19220d9c08905fd) (w 0x6040c141e184e2 0x1dac287417d82fa 0x12409941e383b2 0x53408585d28267))))))))) (q (q (q (q (q (q (q (q (w 0x1d2c287410b824a 0x80e197826283db 0x1132105c16f0851 0x84629c84870c0a) (w 0x192128c1250731 0x19611c843d056e 0xa9201cc0050071 0x51a116c22d045e)) (q (w 0x702131c5910b7a 0x7cc38742958582 0xa7e16782c6853b 0x61a15bc6130d31) (w 0x9241b4418787c2 0x15cc3b782fa858f 0xcbe18783ec859f 0x16ca1abc3df0b65))) (q (q (w 0x5c438a436987ae 0x80e370820286db 0x22110c2c10441 0xdbc083400981de) (w 0x9e1f2802681df 0xad2083c01103c1 0xf5c2da41e18146 0x81c15ac217039e)) (q (w 0x16cc29d84890a16 0x1604291809f06ae 0xdee1ee804686f3 0xe1e17d875307d9) (w 0xc3c1c4c0c30b1d 0x18241e6800e8727 0x16cc167846d05aa 0xfb2167c5b505ee)))) (q (q (q (w 0xe6e2da83cd0726 0x3c16a83930c5d 0xbdc2d982cf0736 0x16d2007c5b50112) (w 0x1a341c442cf8726 0x3c0ea846d059e 0x27c24483690b6a 0x28c05080170016)) (q (w 0x3e29183790b02 0x171a167c1530431 0x3e42d4437982be 0x13bc2b043898292) (w 0xcc01d83890092 0x148c0ff812d0232 0xd5c285800f0b02 0xce0a085510b36))) (q (q (w 0x80429d82b50b65 0x142c291800f03f6 0x5fc1e5403b86ae 0xad61f7856082ff) (w 0x16fa1c4c2490365 0x5c15a839380aa 0x16a40bf82d505c6 0x2242c085b30456)) (q (w 0xdb42cd87170246 0x7fc0fd81370412 0x148c1ab850b001e 0xdec01d80330496) (w 0x3e25583570b66 0x1252019c3890acd 0x17c169403b8c86 0x9e431d810a826f))))) (q (q (q (q (w 0xb4e384814c856b 0x14b208fc11f0205 0x1fc0db437b886e 0x1621d2c0f90737) (w 0x12c202cc007001a 0x50c27a403b8076 0x14f40e785b88287 0x1a4c1de43b38a1a)) (q (w 0xefe32584a88773 0x5a625681690875 0x158a1e0c7270949 0x11ea1e5c4ad0092) (w 0x5d410543cd840e 0xf4627081508417 0x9c415d84c90cad 0x10431843eb8cfa))) (q (q (w 0xfc6160870c87df 0x12a2204c7630ac5 0x14b220ac5090112 0x1492213c53d055a) (w 0x120c20a443387ae 0x127c17d82f90c5e 0xaac39842f985f2 0x2a217dc35906ba)) (q (w 0x75421540a984a6 0x10ac0c5800e882b 0xcb6189832c888f 0x12b4258849f05b9) (w 0x8cc117839c85bb 0xe461c8844d824a 0x11462d98193001d 0x96617682590485)))) (q (q (q (w 0x1502176c36b0739 0xa6a232c71307ae 0xf7c27b447b8d72 0x6000811a8903) (w 0x46e1b883fd080e 0x19f415382710be9 0x14dc29583eb0a66 0xcfc37f80ca86e3)) (q (w 0xc3c2a0835b0866 0xa9c1ee852f06ba 0xfac027867d0a66 0x8c295853704e2) (w 0xa642f843eb8a62 0xcdc19f8464880f 0x120e0d9848088cb 0x1c84133846505aa))) (q (q (w 0xabc221804d0496 0x14bc24c8041080e 0xf74118852d0a72 0x11ea026c3eb0a62) (w 0x1a1424042af84ce 0x101e1ee852f0932 0x106c1c184050225 0x9fc129866b04ca)) (q (w 0x99c14c8337054e 0x10416a82e90536 0x14a429a852b0a6e 0x14cc29c852f0032) (w 0x8c40268407060e 0x14c41f5852d07ba 0xfac11884830046 0x8e1ee852f0932)))))) (q (q (q (q (q (w 0x120a026c5db0509 0xb5424c8371048a 0xa62089c035067a 0x108414d822704fe) (w 0xbfc04280870006 0xe24c84b90a52 0xa042c1b309ed 0xb54089852d0462)) (q (w 0x1040168035067a 0xabc296400385ee 0x12ec1718661067a 0xbdc01180410006) (w 0x12ec05085128007 0x14e401180030062 0x82414340038be2 0xf7c064853e805b))) (q (q (w 0x16cc02a825e8063 0xde4229408787be 0x92c319839d0232 0x21c1ab84af04e2) (w 0x8fa018c3df0062 0xf7c3648633058a 0xc60188357009e 0x1612043c207090d)) (q (w 0xec2018c3df0062 0xf84018411382c2 0x152c06d42278d02 0x1bc06b423f873a) (w 0x8fc0f9865d067a 0x16141388227030e 0x1062037c3df0b66 0x1bc31083df044e)))) (q (q (q (w 0x16142d9806f0986 0x2840ed406f87be 0x164a0edc39d01b6 0x84c2dd834b004e) (w 0xcec06a810107b6 0x49409080c90cba 0x9c4037818703b6 0xf7c2d982270b0a)) (q (w 0x89c1ef85850116 0x9b2037c3df0a4a 0x19ba06ac00500a6 0x9140d9410181ca) (w 0x61e18785e08243 0xa6a09fc13f0731 0xb431941db848a 0x19040bc86e705a6))) (q (q (w 0x4740814227824a 0xd7c2ca411d81c6 0xb5a11fc50308d2 0x67e034819f081a) (w 0x89c2788049095d 0x14942d985a30082 0x97e0ea839a84a7 0x30c22987470b25)) (q (w 0x143c12f8471017e 0x143c07c84af0192 0x95c09b425f8192 0xef41b08203060a) (w 0x110417081f700da 0x5e4387869903fe 0x97c1258125044e 0xa4c06485550b46))))) (q (q (q (q (w 0xdac14182f70c1e 0x1b62d985850a4a 0x11c40fd84bd095d 0x123405a820d013e) (w 0x143c2c2806d068a 0x149417b86170192 0x1bb40f28222826f 0x27c0f9869b076a)) (q (w 0xc0c2f983970116 0x1a8409b856504e2 0xdac2c285a30a4a 0x52209bc5930b66) (w 0x46427880f90086 0x183c2d982ed0d7a 0x1b20f2c36b05ee 0x9c42b28253074e))) (q (q (w 0x185c29281e504ce 0x15542d9821d05ee 0x31422985850b46 0x4dc25780c90a1e) (w 0x4fc384845a80db 0x4fe3198137824a 0x7961c686890b75 0x7ce2d986610b09)) (q (w 0x7440e380f70079 0x1234238864d028e 0x154c26880bd0186 0x10c064850f0b42) (w 0xcfc3288584807b 0x1bec01e8593086e 0x13c40b181f30aca 0x1c403084af0316)))) (q (q (q (w 0x1b6201ec45300ea 0x70c111835b041a 0x5f4064850f036a 0x15da030c31106aa) (w 0x18404480bd80da 0x18625780c90a1e 0x16141c681af0671 0x16ec30182230306)) (q (w 0x11c432681d50386 0x143c03085930186 0x1d4038818b0192 0x1860c8817d095e) (w 0x184038807503e5 0x16b201ec03d0b6e 0x1fc0dc806181f2 0x1d6064850f00e3))) (q (q (w 0xf405f807108e1 0x62c064850f09e2 0x147c2b2403d895e 0x4640a280410092) (w 0x168c2d985850d32 0x1a32038c0c90aaa 0x54c03840f7861e 0x1a5c27884af0446)) (q (w 0x32401e8199034a 0xa9c39b8310807b 0x2fc2c9834506b6 0x13c403a84710186) (w 0x22c2d984af0316 0xf42c2809f091a 0x1c61538736807b 0xd1421b835b0aca))))))) (q (q (q (q (q (q (w 0x1d4061859280eb 0x161404585b30b0a 0x30c07b859280eb 0xeec0b1c5b7017a) (w 0x5f624684f10232 0x5f40ff807502c5 0x16ec01e80bf08a6 0x1d625780b5091a)) (q (w 0xacc2db838d0771 0x58e0d3821f068a 0x16b4064864b0a1d 0x88c0a984af0086) (w 0x114c061859302c6 0x13c405a848d017e 0x46a03ac07503d2 0x6dc0ac815d033a))) (q (q (w 0x13440a381490372 0x143c03f80610b42 0x16dc25784710192 0x9d208dc4f100ea) (w 0x1042c285b30572 0x1242b2804308a6 0x46e278811b095e 0xd6c15381e50779)) (q (w 0x1b4405e41598b26 0x1d408d85930d1a 0x2e424680c502bb 0x58e0c0829e8173) (w 0x7e408c80610291 0x143c2788163034e 0xd2408d803d0192 0x1861a385a30aaa)))) (q (q (q (w 0x16b20bec3cf033d 0x18425780bd058e 0x161408d80c90a1e 0x13c42b280b903ba) (w 0x164c1a2815880c3 0x604379848d00ea 0x161401e81fb034e 0xe3c38840758236)) (q (w 0xbcc160812d0606 0x60403a806107e2 0x168c0ff81fb034e 0x1d62c2811b007a) (w 0x22c08d869d00c1 0x57403a85850b66 0xf42c286f3091a 0x1860cd8182807b))) (q (q (w 0x1d9a01ec03d0a49 0xfcc20e4075820e 0x11c40ec831907da 0x16b205cc03d0a7e) (w 0xf6c30b850f076e 0x16ec01e853f09e2 0x78a05cc4710172 0x172429f80bd839a)) (q (w 0x14fc238845309e2 0x2ec18b411b807a 0xf429f80b90b26 0x14fc23880bd0236) (w 0x181424640b9807a 0x114c01e853f016e 0x2f627880b90182 0x2f42c982ad0265))))) (q (q (q (q (w 0x13c401e853f02c2 0x2f434985928237 0x6cc2bb412d867e 0x7cc17082d50267) (w 0x18cc03a4159848a 0x15942c285b30b46 0x70c10d40758236 0x174412782f1003a)) (q (w 0x964121812d0116 0xae431b82a10a3e 0x2e42aa85a30b8a 0x13c401e853f02c2) (w 0x15942d9858504e2 0x19f200ec0750236 0x17c045841902b2 0x1d400e804f0096))) (q (q (w 0x46c2b2806f0a1e 0x132a00ec5850b66 0x10f4045804f8166 0x9c439b86330256) (w 0x161405c80bd0222 0x1be00e85b70b66 0x13e05c80bd009d 0xfe410b83e706b1)) (q (w 0x27c2468345040e 0x164c1cb839f009e 0xa0c01e853f017a 0x16dc2c285b30c66) (w 0x15da027c525003a 0xa6c12282490c1a 0x2e42aa85a3066a 0xa0c2d684f10092)))) (q (q (q (w 0x16dc2c285b30c66 0xada03ac267003a 0x13c430c83e101f2 0x46e17085ad05ee) (w 0xc7408d81db0609 0x99c03a87210aee 0x15542d18525009e 0x1bc2b280490172)) (q (w 0x18cc14185ad09e2 0x742db85850b66 0x106413b8128809f 0x1d7c2bb808f011a) (w 0x18cc027807d0a4a 0x2f42c980b90b5a 0x1bc2b285b30b0a 0xb642ec8576809f))) (q (q (w 0xa9c2c280bd0b26 0x13c2aa85a3027a 0xcf2037c01d0b6e 0x27c23e4075882e) (w 0x124292806f00ea 0x13c15382c50aca 0x16dc05e859309e2 0xcda027c585003a)) (q (w 0x1be14b826708fe 0x81c30380a90431 0x27c246834506b2 0x16842a984d1012a) (w 0xf429f80bd0b26 0x13c2dd84330b0a 0x7ac030842c80fb 0xb9c17a8219046a)))))) (q (q (q (q (q (w 0x13442468353040e 0x2f427885a10aa6 0x2e4194803d0a7e 0x1a8405985550b46) (w 0x1f419c82890c66 0x12403782a90556 0x10cc2c2859309e2 0x16ec05c80bd0b66)) (q (w 0x18600e85b7009e 0xb1439b808b03e5 0x742db80610aca 0x16ec21985850b66) (w 0xb840994061809e 0x1cdc33e8419048a 0x143c2c282c50222 0x13c2dd85b307b6))) (q (q (w 0x18416a801d0b6e 0x185c1d081b2803b 0x13c2dd83db0a1e 0x742b2806105aa) (w 0xd6c1fa8218803b 0x14fc2c984f102be 0x7422980bd007a 0xe72027c2a7007b)) (q (w 0x9c439b85cb0c66 0x164c01e83110d92 0x13c2d9801d017a 0x9a200ec4af0b0a) (w 0xf6084825507d2 0x14fa027c3f7075d 0x6fc0648779059e 0x136414286990402)))) (q (q (q (w 0x74091800d0b46 0x1f610c853e80c3 0x7e012801f0ba5 0x1064276806b0509) (w 0x9600e801f0aaa 0x18cc31a406180c2 0x962d9802500c2 0x1860a9817900f9)) (q (w 0xed406582c9018d 0x1614387833302f6 0x4dc12886bd007e 0x2ac2aa85a30c66) (w 0x72035c01d024a 0x18c03c406180c2 0x1e63a685b280c7 0x13e10c804f06b5))) (q (q (w 0x740b681730305 0x9e07f8026811b 0x23e0a786df0545 0x1c3a054c1170cf9) (w 0xaf4292828d024a 0x168c036863f0152 0x16cc138801d0aaa 0x4fc00e406d8b0a)) (q (w 0x16cc03680a98a4a 0xef4153807480db 0x1040ff810f0c3e 0x1bc42f6870f0412) (w 0x149437e8641024a 0x16cc2c285550b46 0x1b42b280c9003a 0x7b2036c5b30152))))) (q (q (q (q (w 0x52c14280f1004e 0x16142aa81250e1e 0x16ec292801d0b66 0x1b429f82f707b2) (w 0x12bc044807880db 0x8420c81df0a1e 0x4940f0870f0296 0x1b42bb85250c82)) (q (w 0x742d985850aaa 0x16c10c817680db 0x8040368153003a 0x394104818880b7) (w 0x5c403e40758276 0x741d480750306 0x16c09d820102a6 0x1842db405b80da))) (q (q (w 0x16e036820100b6 0x16dc29f86bb009d 0x134c35784530062 0x54c2d1808d0416) (w 0x22c0fc84e700da 0x16cc092805b09b2 0x1d1a018c585003a 0x114c2b2804f868a)) (q (w 0x6e4078870307a2 0xc40c7850f0112 0x22c273855505ee 0x49425781f90316) (w 0x16c26c809f091a 0xc62c2801d0b66 0x136404f804f0919 0x161400e85b300b6)))) (q (q (q (w 0x16ec1918092809f 0x6c34885cf08e2 0x114c0bb870301e2 0x940a985b3003a) (w 0x93c02a82a4804b 0x94287406184e2 0x2340c781ab0352 0x1842b2804f08a6)) (q (w 0x22c0c580310aee 0x49402d84d903f2 0x1b42c285b3003a 0x23c1de40258a4a) (w 0xc7c19583e28063 0x2a42d9404f86c6 0x942c982cb00b7 0x5e40b1810280c3))) (q (q (w 0x13a2036c23b0472 0x8ec11c83510666 0x2bc05684d880eb 0x1a84036804f00ea) (w 0x16c29281250d7a 0x942c985550b46 0x742d981b10c66 0x1a0c257404f80c2)) (q (w 0xa9c168826708a6 0x8841b183370aca 0x90c1f1831b05b2 0x161433580a90506) (w 0x164c2aa85a307ca 0x16cc0d88633004a 0x92433b405b809e 0x99c192856506c6)))))))) (q (q (q (q (q (q (q (w 0x1af430b803f0be6 0x1614219866b024a 0x18cc2d685550b46 0x16ec027801d0b66) (w 0x96012859300b6 0x1be40fc806b0509 0x49409b83a301f6 0x168c2d9852504a2)) (q (w 0x143c0648633003a 0x961ee801d804a 0x7201fc3dd08e1 0x46430e404f87ae) (w 0x8fa02dc0f90292 0x10c131406187f6 0x51a035c3fb0896 0x1b60798723020a))) (q (q (w 0xfa03ac02504b9 0xb04150403f80fe 0x1f614c804680f3 0x161a01fc03f0e35) (w 0xf7c00e407f8142 0x161a046c0d50117 0xa402a85b50c6e 0x2360468425061a)) (q (w 0x1fc047c4eb0039 0x8a432a8055084a 0x65413086e88153 0x1fc27381ff086a) (w 0x16ca03fc08d0152 0x34003800f0bb6 0x12640b48164800f 0x9242d4408d8076)))) (q (q (q (w 0x3340dc40a98ac2 0x17429e40ab81a2 0x12fc02484a680bb 0x12740248542815b) (w 0x2ce36984b0815f 0x7205cc1930039 0xf2400e40bd8bb6 0x3961e1801c81a3)) (q (w 0x72079c3c50039 0xb8c00e40fb85b6 0x4161e3801c81ff 0x72084c1970039) (w 0x11dc00e410f85be 0x45e38f801c8223 0x7208dc76d0039 0x5fc00e412b83fa))) (q (q (w 0xb6016801c825b 0x72001c0030039 0x8c00e404d809a 0x8e3538442803b) (w 0x140c099c2a708fd 0x140427d85070992 0x11c1588508827b 0xb34286843f004a)) (q (w 0x4cc281866b01d2 0x140409e84fd0dba 0x1252074c4fb0a0e 0x13d436382d5099a) (w 0x144402385010696 0x13c05b802508ba 0x4f6153835c8267 0x51209fc44d0df9))))) (q (q (q (q (w 0x3b43708153015a 0x92c08c80eb01ce 0x92c1bf855c815b 0x15f42cd825109ae) (w 0x16640238385096e 0x9041b981b1004a 0x39c02785a706ee 0x5161d480ed01d6)) (q (w 0x5160a2808b0a0d 0x166c1cc82510159 0x39c1bb8373096e 0x167c14a80ed01d6) (w 0x1c442cd40ad828a 0x157411e80250afa 0xa9c0e0859f055a 0x102a0a2c0ad0b16))) (q (q (w 0x2b42c580250bb2 0x3b4073804f0b4e 0x1b1a056c14501d6 0xf3428940e78696) (w 0x113c0c685a881d7 0x1c8a076c5b10a16 0x1c2c325414581f2 0x10402986c50496)) (q (w 0x126401d85d6829f 0x1d4424c4159895a 0x58e228852282bb 0xaea0b2c0ad0485) (w 0x2b41934169815a 0x5fe056838a82ef 0x10a20c0c0ad09dd 0x2b43564183815a)))) (q (q (q (w 0x63605684c88313 0x4a0c7c0ad09b9 0x2b403b4013815a 0x4ae056812a80ef) (w 0x220c8c0ad0cd5 0x2b41a64009815a 0x41e05681068327 0x147a0cac0ad0415)) (q (w 0x2b41134197815a 0x15140448224815b 0x13e20ccc0250936 0x1cda0ccc1990116) (w 0x66e26b8271051e 0x42c32984350011 0x38c08f419d824a 0x47e0a983b081c7))) (q (q (w 0x3be0aa81a301dd 0x67e19c833f0e25 0x38a090c1210cf9 0x66420d41a382d6) (w 0x69e0cc8314834b 0xf20d4c19905f5 0x136a01ec36f0332 0x22c0298005006e)) (q (w 0x14c13980110302 0x14e0d9850a806f 0x60600882730301 0x1ae125806b0949) (w 0x12a20ccc0ed0495 0x19f40cc8495029e 0x22c139800d0642 0x440c6804b006e)))))) (q (q (q (q (q (w 0xefa006c181081e 0x41a0a7c4950e16 0x53c0cc810781ca 0x92c0c080410096) (w 0x10c20a7c08b006e 0x3412d814f020e 0xd24008818d0322 0x1984291400d881e)) (q (w 0x36139800d0d52 0xd62087c273021d 0x9140bf81b30bce 0x3b40c7807704d6) (w 0x340c0804b0022 0xcfc16a810f008e 0x9cc19e833b05de 0x163c01b824b0116))) (q (q (w 0xcf408384ab001a 0x1a4c090400d84e6 0x340128038806f 0x3439a80b0801b) (w 0xe6039800d01b6 0x6e2025c73704e2 0x2bc0a440738112 0x2be156806e80ef)) (q (w 0x92c25a80f900ed 0x35c04581190526 0xfbc11640778822 0x104404584b50232) (w 0x35c03b85430496 0x2c62a480d680ef 0x1972076c51501ad 0x3b4226800f03ea)))) (q (q (q (w 0x2c403bc07701ae 0x35e07c81b68163 0x92a076c20d027d 0x5ec125410780a2) (w 0xc3c02785b4821f 0xd1405a84888233 0x942b9811906b2 0x148c25e86f28233)) (q (w 0x16d4064850b0956 0x122408c846d06d2 0xc641ac83450b02 0x46423683690b6a) (w 0x4861fd81b68233 0x92a09fc6110495 0x42c125414f8ca6 0x5ee1f9832e8217))) (q (q (w 0x92a0bfc19d0495 0x108c0d241818722 0xa041a082ab00ce 0x68a033c35906ba) (w 0x1af4125418d8192 0x8bc058839c8333 0x5bc08e40b1802a 0x33c0668148823b)) (q (w 0x33e07b84b0819b 0x159a0b6c16d01c5 0x19a0b7c4370e26 0x92a033c4fd0a0a) (w 0xd0c1ad414d829a 0x69c0d4419d8552 0x6740eb84010347 0x69e09e804a834b))))) (q (q (q (q (w 0x69a09ec13d0e6d 0x16e20d3c30f067e 0x24a0b7c71302de 0x69c389409382ee) (w 0x1d120d4c503034f 0x149c0c283ed07e6 0xe1c05b86ca835f 0x6dc075820501ea)) (q (w 0x6bc044842b042e 0x13d40a180250a32 0x3ae04585270a42 0x3d601281a70a31) (w 0x14e2075c0eb0a25 0x59c10d41438ebe 0x4642c741678396 0xa9426f84da8233))) (q (q (w 0xb140288030835f 0xb5419f80368063 0xde13886610676 0x149c28e80f50a35) (w 0x61436b40518866 0x145c08b80250a32 0x148c219852100a2 0x1a540b4877280a3)) (q (w 0x39422f87650d3e 0x10cc11b84d70186 0x14428a80250a32 0x30c02840f58a36) (w 0x149c041845e822f 0x146412481170a32 0x32427a8521004a 0x3d408bc5170866)))) (q (q (q (w 0x15c0bc82f281eb 0x12c0c880c504b6 0x3434e86c90cfa 0x4405841858582) (w 0x146a058c2330016 0x45c07a8051030a 0x92a028c5230a2a 0x14424b40f58966)) (q (w 0x174407d818e80a3 0x10241c0404b8096 0x496092824a822f 0x92a02ac0550495) (w 0x50402b40fd81fa 0x52e0a5824a80af 0x92a0bac1750495 0x544125417982f2))) (q (q (w 0x48e091824a82a3 0x92a0b8c1710495 0x5ac125417382e6 0x63e32a824a82d7) (w 0x92a0c8c5ef0495 0x153412541898312 0x6fe13c824a8363 0x92a0e0c5d30495)) (q (w 0x1c3c125410d821a 0x72e186824a8387 0x92a0ebc7030495 0x49c12541d98e92) (w 0x4ae095824a824f 0x92a0edc4410495 0x136412540098012 0x77e142824a83bb))))))) (q (q (q (q (q (q (w 0x92a08ac1150495 0x1bf412541e184a2 0x40e081824a83c7 0x92a0f2c29d0495) (w 0xe4c12541e986da 0x7b615a824a83d7 0x92a0f9c3d10495 0x1341254195832a)) (q (w 0x35606a824a809b 0x92a09bc1370495 0x13a412540ad815a 0x7e00f824a83ef) (w 0x92a03fc07f0495 0xdd41254027804e 0x47608e824a83f7 0x92a0fec5df0495))) (q (q (w 0x50403540e381c6 0x5060c6824a80d7 0x92a076c0ed0495 0x6bc12540318062) (w 0x5b60b6824a831b 0x13c02880eb092d 0x3ae08b85aa80a3 0x9c40cd834f0071)) (q (w 0xc608780308073 0x11a08bc3090079 0xec0c3416f82de 0x66e07d8338830f) (w 0x19a0cec19d0345 0x9dc08d40678492 0x70c07e804d03be 0xb437a81710296)))) (q (q (q (w 0x14409b8125027e 0x27431b837a8237 0x5440fe809f0052 0x14f4299800302fe) (w 0x27602881250236 0x72c0a58427023d 0x14e41c2807b004e 0x32409c85410a66)) (q (w 0x9e0288125013a 0x4440cc805501b5 0x49406a8271031a 0xecc0c0407b80a2) (w 0x79204ec051042a 0x7e40ff8201059e 0x9c092813701e6 0x22c03d402780a2))) (q (q (w 0x9e027802680f7 0x14205cc0b900a1 0x494028411f841e 0x2f605e8050824b) (w 0x142051c0a300a1 0x27c02840a18142 0x4e60fa8050813f 0x1420a8c1f100a1)) (q (w 0x7e40284097812e 0x6660ff8050831b 0x142091c12300a1 0x7bc02841098212) (w 0x44608880508347 0x1420c8c19100a1 0x139c028408f811e 0x7be3548050835f))))) (q (q (q (q (w 0x1420dfc1bf00a1 0x53c02841c18382 0x6ae0d58050829f 0x1420f8c70100a1) (w 0x70c028410d821a 0x75e0eb80508387 0x1420ecc1d900a1 0x4ac028409b8136)) (q (w 0x4a609480508257 0x1420eec1dd00a1 0x64c02841df83be 0x7860f080508327) (w 0x1420f1c1e300a1 0x4fc028410b8216 0x7960f28050827f 0x142096c12d00a1))) (q (q (w 0x60402841ed83da 0xb601680508303 0x142026c04d00a1 0x4dc02840d581aa) (w 0x2b60568050826f 0x1420fac1f700a1 0x1c028401f803e 0x7de21a8050800f)) (q (w 0x14203fc07f00a1 0x7ec028405b80b6 0x47608e805083f3 0x142073c0e700a1) (w 0x5fc02841fb83fa 0x146076805082ff 0x53c004c18f0011 0x2f407f812c81db)))) (q (q (q (w 0x3dc23c40ff83f2 0x4140cf40f78a22 0x16d409c8025008e 0x13c013858f001e) (w 0xce01985ae825b 0x76409f809f0195 0x5c02a8009029e 0x9c006800702c6)) (q (w 0x61c2584007825a 0xcda004c4ad0952 0xd6c16a833f0b82 0x12ac05482ad0366) (w 0x142c2d8858f0ac2 0x9c0038025008e 0x7aa003c02706ae 0xcc258402782ea))) (q (q (w 0x11c17c85e7061e 0x32e092800e8067 0x12942c683890ab5 0xb5402380330a06) (w 0x4ac013827b004a 0x32c09c81a3017a 0x9e00381250246 0x10e42f481810a65)) (q (w 0x5e40878025008e 0x6340cc809f03ca 0x7c407281288197 0x6c407e804d0ec2) (w 0x4240ca81830296 0x47403d80cb0172 0x124a065c027000e 0x5e40a986b50c7a)))))) (q (q (q (q (q (w 0x4140f7412982ea 0x53407e80df006a 0x4240ca81830296 0x9c065800f0172) (w 0x1e0278007023a 0x1a013c2070431 0xa413e40078116 0x1c09285808197)) (q (w 0x27604e853c81bf 0x66406c805501d9 0x4da07ec08f03ee 0x1c2c0810581e6) (w 0x3a06fc0df0332 0x37c09281098272 0x4b60e781808257 0x2f40f980550195))) (q (q (w 0xaca065c18d035e 0x41c04d844903ce 0x4dc056858300aa 0x73c280409b8b02) (w 0x6341008531042e 0x4ac03f813701e6 0x26e00380df0136 0x32c09cc151001d)) (q (w 0x35406f80070136 0x18d40df409b8256 0x125431e84988197 0x940f3816e8257) (w 0x50437a817100a2 0x5360658125005a 0x14c40c081cf0b0d 0x1c280814d029f)))) (q (q (q (w 0x1c2c0809b01be 0x26e02780070af6 0x1a4a06fc12d0a61 0x76c02883bd03ce) (w 0x140406f812502f2 0x49403f80070136 0x146003857b009e 0x17c079811503bd)) (q (w 0x40c1de802103da 0x5e407a80ad03b6 0x53c280405f824a 0x1c04d805100be) (w 0x1c2c04051809e 0x592003c08b00a2 0x66a028c169049a 0x154028409b868e))) (q (q (w 0x8ac01280ff046e 0x26c006807b01fa 0x3940934051800e 0x344073409b83e2) (w 0x4ec0ca81f5026e 0x134010814b0312 0x77c0ee81f70136 0x86003812502fe)) (q (w 0x3b2026c12301fd 0x2a4029409b83ee 0x11c029c2d50956 0x2a60108051004a) (w 0x2a419e80350135 0x134047819901b2 0x9ea01ac0210456 0x8401a800500a6))))) (q (q (q (q (w 0x160288025008e 0x1602010c1db05e5 0x11e201ac125000a 0x9e27b8133004e) (w 0x662026c12b0961 0x3f2028c035020a 0x1442c0405381aa 0x7b42c04051800a)) (q (w 0x1440ca810301e6 0xd40fb819900a6 0x5c40094005800a 0x4ec04c8667005a) (w 0x7040a581cb020e 0x160c1c2837d01e2 0x1fc03d80050afe 0x4e09b8365024a))) (q (q (w 0x49400980f30319 0x1afc0154013826e 0x31c0bb80930cbe 0x47c0d680a50dd6) (w 0x5d405c81ab031a 0xc401081790252 0x1fc009811d0e76 0x14003812500f6)) (q (w 0x424002401381aa 0x4fc0f4402b8026 0x1cc2854031805a 0x3c401482c3011a) (w 0x62c05e81f300aa 0x11c0188139031a 0x1c05080250386 0x4c01580d5000a)))) (q (q (q (w 0x4a2014c0130b02 0xa408e802102c6 0x1c009802b00fe 0x85c0db84f68027) (w 0x3c4060825d0522 0x4ec109810103ae 0x5cc0c140218402 0x1244011402982da)) (q (w 0x99c10d802b8bfa 0xb9408581910006 0x172018c0b90306 0xd610c85410462) (w 0x99c013802b0855 0x19b40148031026a 0x6340c580b901a2 0x4dc0a981250042))) (q (w 0xb740128047013a 0x46c1b28025008e 0x2840e1813701c2 0x14003809f0146) (w 0x72010c013024a 0x6dc07881c10376 0xec291007e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163830185680915),(1,1058466321841381440),(2,106664842969134),(3,15033974830),(4,74962256118053579940093982),(6,14698537099),(7,1917106),(9,1117006520061968430),(11,128652659474566),(14,41210834711013237021364352258645803039),(15,129202750808110),(16,74962256311728711392477230),(17,9150449851753615007760),(18,215),(19,1013415481488883760),(20,71031107327948645387608110),(22,12953493674),(23,1342099080389951526),(25,74961665921335612880461906),(26,614090802930859804731067826224),(27,581898014790398284340425842719),(28,1080993118353580239),(29,1116998272918429726),(30,4132543599405718667321),(34,4169428079254035488785),(35,14362787926),(37,8892389110401413537986),(38,1116998272918355998),(39,249),(43,648596970684858415),(44,113259563843727),(45,6936439672716134629390),(47,596758131371163916291576086574),(48,74961665777190732219211823),(49,10182981059647096684565),(50,132506923425997),(51,510086306110835315618261622838),(53,8855446061762338357295),(54,3209981192646242328590),(55,8080619713538214715406),(56,1058466322847948881),(58,12215058455),(59,986382336437338246),(60,1085491219147604110),(62,7896026175310087708686),(64,963870386016215063),(65,544983388365709337),(66,58035154348203282918801439),(67,85768752603197),(69,183),(73,557134680053386916845965181064),(75,10537361555),(78,74962256311713867179622446),(79,14698127515),(80,14698111123),(81,14698111115),(82,119857237680263),(85,3691274262),(86,129205569437742),(87,8080619722335448588302),(88,1925315),(89,1116976276981882910),(92,1482931),(94,106664641511558),(100,1581239),(101,8670987648019868114990),(102,3154403342),(103,1116946039740547101),(105,2900067),(107,463901551636111382),(109,124804368777350),(110,14905419600110310195234),(112,8855495607955443761286),(113,1058445979802771502),(114,1859795),(116,995410428828237871),(117,72543149739893158991814703),(119,19442231328228242143259605249863049250),(121,1859763),(123,9150404801460536270902),(125,14698586323),(129,819751900614557742),(132,15704875163),(134,1022418831782789166),(135,132503030603822),(136,14698496147),(137,508963937866752047),(139,33853797202363193859080249),(140,15705309377),(142,132503366377518),(143,12685058205),(144,67706560945638418304851990),(146,15771983918),(153,123707273224246),(156,15705022619),(158,8670956116770397364312),(160,129205569691694),(161,58032903890465036010258454),(162,3800421123141765816351),(172,9150666030035836985374),(174,1116998272918454302),(179,62126769496105),(180,1013426478418354370),(181,106114751766574),(184,106114751733806),(186,132503030800430),(187,1013429226861772953),(188,132504104607790),(189,544988887064748088),(190,66528305897523),(194,72846451614926377840033985),(198,12617924778),(201,8670956116774760235165),(203,8670956116774357254286),(206,1837523630058758169),(208,1116992773347090489),(210,2028481144611471677015934701420569),(211,8670956116769457840215),(212,581899526390633397907700244534),(216,7158129427602614665262),(222,544997681681260569),(224,129203757498414),(225,8080547699380926505006),(240,129758144512046),(241,1058452577677869102),(244,8633945520192078839854),(253,1058445977520750638),(264,864776900026613807),(280,963883582840430656),(291,436896997912944662),(302,117659959230487),(311,1085496717511073962),(325,113259361722383),(328,1116998272919207993),(332,463918595744325646),(345,62128917282833),(373,62126769537071),(384,819734300173066256),(406,8892267458776789426201),(408,7600923349556643889199),(431,544983387358937113),(435,15089887047995036598306),(447,3837386685927263756335),(451,299608089085079246812525953046),(452,3800421137437027655711),(458,1080963973643624487),(466,3800281511003024515097),(470,463901001544753174),(480,1008919572671488015),(485,1080977167783157775),(489,107295856132375647535620130),(490,80273610948638),(509,1008906378531954727),(510,30225064181457168097361938),(511,14647165183078376472610),(512,15089887040847405711394),(513,3318037),(522,4464503909245218185241),(527,62126769430557),(530,1116972981198831736),(533,391843957598208031),(535,1080969473349263407),(540,9150512887854747361367),(546,508942495175196686),(547,1053890145319051295),(581,1080949676838420527),(583,1116978477548707933),(591,113255536713758),(602,819735405792378934),(610,1008886590141939808),(613,8265127745504016564378),(614,544983389170819097),(626,7637771781922016583734),(679,8892339564757392293904),(683,4464503914743111925791),(687,927841584031326247),(738,1058466322848489614),(740,35737886384145),(750,508942495175229478),(755,9150593984536427307062),(756,9150593972441799458873),(761,1058470171944542378),(763,11031603344631304355874),(764,508942495712141337),(766,9150512907648506642489),(771,4362534941),(773,119858981625895),(778,1117021363333701687),(786,98410049232918),(790,544999332492271641),(795,1058466322848465038),(803,35738154819601),(818,864795043848069276),(829,684577383084515352),(831,53332488675353),(840,35737819283481),(845,114363102478471),(847,8670983144970466771151),(850,927847080649941007),(864,123159933321309),(868,1058466322915647630),(870,9150548930945954291766),(871,1117015867252736089),(877,8855364996965891448886),(878,927841582420713487),(887,927826745054322822),(890,124806650757288),(905,66526963794007),(908,216198623187427345),(910,1116992771199459367),(912,3800421135787424604191),(913,391843957598109727),(914,4464575984431777832985),(916,355810761995763743),(923,1058466322915647623),(930,66524816048183),(938,74960115971425228323938335),(939,4464404830053416165406),(940,4464580493531110973495),(948,3800425643785433899033)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2576202,get4 s2576202 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2576202 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x3140b880590361 0x2b40a0802d0dea 0x1992015c125000e 0x78c0d88103012e) (w 0x17f2018c12501c6 0xa42158449008a 0x8040c6818b0172 0x11c092857f006a)) (q (w 0x9c0268153013a 0x94015803102a6 0x1c01080cb06ca 0x31a010c013000a) (w 0xccc1da836302ee 0x9bc04f839d03c2 0x4940e1810f02f2 0x6400d81c0804f))) (q (q (w 0x7410b84f68033 0x20c22c401b8522 0x6c24a84b1093e 0x6b410080190126) (w 0x36c37a818d003e 0x5d4013810d01e6 0x70c137815302f2 0x4c00280a30142)) (q (w 0x94023811d024a 0x7ea003c0070042 0x1bd408f80a50dde 0xc40c6810f02ea) (w 0x1c065805f01e6 0x140928021023a 0x1408480078026 0x6600281c30027)))) (q (q (q (w 0xb400c816b03d1 0x10aa00cc013000e 0x6340c5850b0c2a 0x4c00c80470272) (w 0x12ac0028007004a 0x13c0038581000e 0x1b0438940058116 0x4e05080e0800f)) (q (w 0x11c11880850931 0x62c04483ac8033 0x4c42fb802e8037 0x5840b385dd05d6) (w 0x69c288401d838a 0x1c41ad401f8a06 0x340d3848f084a 0x56c0d283668043))) (q (q (w 0x65a013c19d02aa 0x1152009c00d0026 0x115a014c4730182 0x122c0e6846f083e) (w 0x13dc1d285388057 0x672016c4610932 0xcc40a4812f0802 0xb40e881c701f2)) (q (w 0x14b423086a50a72 0x12e429a853309ee 0x11ac2cb8026805f 0x86c0db83fb01f2) (w 0x140c013845c8063 0x86c06680310a0a 0xfd433f40278092 0x9c2ad8463042e))))) (q (q (q (q (w 0x35c2544027800a 0x9e0028027092a 0x9c018c04f0341 0xbc012804704ba) (w 0x41fe4027800a 0x4bc1ff81b90826 0x71c07c83310292 0x14e401681d100ea)) (q (w 0x14d427b84610d4a 0x11e2000c0050972 0x21a017c1330c0e 0x6dc07c83010176) (w 0xbe2e48217005e 0x1401780250101 0x6da013c0270002 0x125425480f900ea))) (q (q (w 0xc40028027005f 0xa42000c08b0002 0x9e002802d009e 0xae00281930055) (w 0x10bc0a386910cf5 0xac2e282bf0082 0x4440708737000a 0xae000800d04e2)) (q (w 0x140400285f908cd 0x22c013402d8b06 0x5541898386804f 0x1c8c10d806d0e3a) (w 0x1b3c17e40318856 0x11c31b8079048a 0x19ea01ac2710116 0xd402087230062)))) (q (q (q (w 0x11c14880050056 0x1432015c0010116 0x6f4272850300f2 0x1174288843f034e) (w 0x11c13881110056 0x404582910b92 0x182c0db402b800a 0xcb2018c0050116)) (q (w 0x1174288843f058a 0x11c015802d0062 0xa44012825d0b92 0x9c000808b009e) (w 0x111c2854001800a 0xa4401280470002 0xa44017808b009e 0x60458005009e))) (q (q (w 0x161c233860b06bd 0x157c1af8566804f 0x13340be81b48057 0x16bc18981d50c5a) (w 0xeac13f803c805b 0xa6439481b70616 0x3e4390876906fe 0xac0028049005a)) (q (w 0x9740278047000a 0xae00080c9004a 0x1c8c17e83e906fd 0x11cc23580f90492) (w 0x11c002802b08c6 0x4064802504ba 0x1c94258402b809e 0x1401584590952)))))) (q (q (q (q (q (w 0x40648025008e 0x1b343b4402b809e 0x125427e845d0a12 0x94023804f0056) (w 0xfea015c0010192 0x82016c71d034e 0x9c40888037013e 0xac00280610043)) (q (w 0x13c00080c9008e 0x3240238005004e 0xbe02780250002 0x3c236818b0829) (w 0x94023802f0b6a 0xbe02780010192 0x36c34f81690e6d 0x9c401c811101ca))) (q (q (w 0x9c018c00d030a 0xbc0128047000a 0x4064802b009e 0x16a40ea8144804f) (w 0x11c01385b508da 0x40648005004a 0x2cc09e4027809e 0xc408884a507aa)) (q (w 0x12ac251800d04e2 0x13c0158001004e 0xc40d48046804f 0xac2858501004a) (w 0x324013804f0a22 0x11142c840018002 0x9e29983fb0782 0x51c06981c507a5)))) (q (q (q (w 0xe542ce80eb0e46 0x12b429e83cb099e 0x6416a80ae8057 0xbe00286a50a5a) (w 0x1d52015c02b0009 0x58410d85fd039e 0x9e0028027005e 0xac01380090949)) (q (w 0x260278025008e 0x142436e86db00f9 0x24281802509fa 0x740db4009800a) (w 0x15042d284d50b72 0x760448005034e 0xb400e85e90e45 0x760128047000a))) (q (q (w 0xe1408982a70d35 0x14442868509096a 0x4440ac801d09ee 0x140048271001a) (w 0x50c2a04009809e 0x3bc1f6401d8a5a 0xc3c3a287590436 0x2ac12385af039e)) (q (w 0x45c17e40278112 0x3e4124837f036e 0xb5403782a9004e 0x22400280490066) (w 0x5ec10b4027808e 0x7401385fd0ace 0x9402380890752 0x48200ec04f0012))))) (q (q (q (q (w 0x14044801d0bd2 0x760278025008e 0x1294258817b02b9 0x11c00e80278076) (w 0x142200ec04f004a 0x140c2f384fd00ce 0x13c0128047003a 0x17242a7869a803b)) (q (w 0x8429985e9098a 0x9c4088800d000a 0x11c0138025008e 0x13c004801d004a) (w 0x740128047003e 0x1402004c08b009e 0x1430585870aae 0x2401280470a62))) (q (q (w 0x22c00484a3009e 0x55c03483fc8013 0x760dc806d0392 0x110c04487230662) (w 0x9406080470032 0x12e400480010d4a 0x3e402785410a6a 0x6600284f70a72)) (q (w 0x5a400fc0fb0d3d 0x2400180190d92 0x51c0af80288007 0xa2c10880f90aae) (w 0x404880b70182 0x191c21f4019800a 0x4cc23c82070182 0x6600080050032)))) (q (q (q (w 0x1cdc03b80db0be5 0x34088801f02d2 0x94023801904e2 0xe02780090006) (w 0x73c38e40198a62 0x6da00fc21b028e 0x7a011c3010046 0x304011804302be)) (q (w 0x1401280470112 0x64004804f0002 0x11d2001c0030a02 0x410c8207016e) (w 0x304002843b02be 0xc24c80090002 0x185431240038116 0x11c2858089001e))) (q (q (w 0x260278003004a 0x14007818b0ead 0x12c424c8003092a 0xe045804f0012) (w 0x2600180bf0001 0x6600180b50001 0xe24394801d0e45 0x16542ad83fb0112)) (q (w 0x1624263844b0b1a 0x241458439094a 0x13c0128047000a 0x7600180190192) (w 0x11c00e80f70a05 0x64064804f004a 0xacc2c1401d8006 0x3a00fc57b0892))))))) (q (q (q (q (w 0x1402b80bd0026 0x4e00e800d0012 0x123a011c1190005 0x14035804f034e) (w 0x32400e8025008e 0xa9c1ad80090006 0x1403580130e6e 0x2400180c9003a)) (q (w 0x2400f40138046 0xc05a80130d82 0x6c2d440138002 0xcfc025850b001e) (w 0x740128047000a 0x1cda007c0030192 0x12c08884b501d2 0x13c00282710042))) (q (q (w 0x340648025008e 0x360018013003a 0x3c00687130b69 0x3240128047009e) (w 0x11d2006c0030026 0x11c027800d019e 0xc00c80c9004a 0x6e42018062801b)) (q (w 0x25417380dd014e 0x7240e981570402 0x1c6402d84cb06a6 0x9c4032804b0e46) (w 0x121400780890086 0x16342c783fb0b2a 0x162426385030896 0x244002800d094a)))) (q (q (w 0x94023804f0002 0x6400480c9003a 0x11a002c0030026 0x15ec0648025000e) (w 0x14001804f0b0e 0x30c0018001016a 0x2c000c0010006 0x1600880008007)) (q (w 0x2003c0150001 0x1c00180170162 0xa 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h61 h62 h79 h80 h95 h115 h123 h125 h126 h128 h143
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u205 := (R u143 Z3460 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u62 (R u61 Z3125 61) 62) 63)
  have u53 := (R u63 (R u62 (R u61 Z3126 61) 62) 63)
  have u45 := (R u63 (R u62 (R u61 Z3127 61) 62) 63)
  have u29 := (R u63 (R u62 (R u61 Z3128 61) 62) 63)
  have u136 := (R Z3392 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2576202 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1500,Z3328,(R u1 Z12 1)⟩,⟨Z519,(R u34 Z1910 34),Z3950,Z519⟩,⟨(R Z966 u115 115),(R u123 Z2199 123),(R Z4040 u45 45),(R Z966 u115 115)⟩,⟨Z1226,(R (R (R Z2620 u55 55) u59 59) u179 179),(R (R Z4128 u45 45) u53 53),Z1226⟩⟩,⟨⟨(R u65 Z126 65),(R u80 Z1649 80),Z3670,(R u65 Z126 65)⟩,⟨Z663,(R (R Z2008 u111 111) u119 119),(R Z3970 u79 79),Z663⟩,⟨Z1058,Z2258,(R (R Z4059 u29 29) u115 115),Z1058⟩,⟨(R u18 Z1302 18),Z2782,(R Z4147 u57 57),(R u18 Z1302 18)⟩⟩,⟨⟨Z300,(R u98 Z1740 98),(R Z3902 u29 29),Z300⟩,⟨(R u80 Z821 80),Z2045,Z3995,(R u80 Z821 80)⟩,⟨Z1129,(R u62 Z2341 62),Z4077,Z1129⟩,⟨(R Z1388 u95 95),(R u123 Z2942 123),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨Z406,(R u98 Z1837 98),Z3925,Z406⟩,⟨(R u82 Z902 82),Z2103,Z4022,(R u82 Z902 82)⟩,⟨Z1191,(R u80 Z2476 80),(R Z4109 u53 53),Z1191⟩,⟨Z1432,(R u127 (R u123 Z3063 123) 127),Z1432,Z1432⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1527,Z3491,(R u65 Z26 65)⟩,⟨Z531,(R u98 Z1936 98),(R Z3956 u53 53),Z531⟩,⟨(R u18 Z985 18),Z2224,(R Z4044 u115 115),(R u18 Z985 18)⟩,⟨Z1234,Z2673,Z4133,Z1234⟩⟩,⟨⟨(R u65 Z130 65),(R u34 (R u1 Z1668 1) 34),Z3765,(R u65 Z130 65)⟩,⟨(R (R Z695 u16 16) u142 142),Z2013,(R (R Z3975 u79 79) u115 115),(R (R Z695 u16 16) u142 142)⟩,⟨Z1069,Z2265,Z4065,Z1069⟩,⟨(R u82 Z1322 82),Z2859,(R (R Z4153 u53 53) u115 115),(R u82 Z1322 82)⟩⟩,⟨⟨Z320,Z1763,(R Z3908 u45 45),Z320⟩,⟨(R u80 (R Z825 u79 79) 80),Z2053,Z4000,(R u80 (R Z825 u79 79) 80)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),Z2357,(R Z4084 u45 45),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩,⟨Z1398,Z2958,Z1398,Z1398⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1877 u45 45) u53 53),Z3931,(R u1 Z426 1)⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),Z4027,(R u82 Z910 82)⟩,⟨Z1202,(R Z2537 u115 115),(R Z4114 u45 45),Z1202⟩,⟨Z1439,Z3091,Z1439,Z1439⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1534,Z3517,(R u65 Z30 65)⟩,⟨Z565,(R u98 Z1948 98),(R Z3962 u79 79),Z565⟩,⟨(R u82 Z1007 82),Z2230,Z4048,(R u82 Z1007 82)⟩,⟨Z1267,(R Z2697 u115 115),Z4137,Z1267⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R u65 Z1694 65) 98),Z3823,(R u65 Z231 65)⟩,⟨Z716,Z2021,(R Z3979 u79 79),Z716⟩,⟨(R u18 Z1081 18),Z2307,(R Z4069 u45 45),(R u18 Z1081 18)⟩,⟨Z1341,(R (R (R Z2884 u55 55) u64 64) u184 184),(R Z4158 u53 53),Z1341⟩⟩,⟨⟨Z336,(R Z1796 u115 115),Z3914,Z336⟩,⟨(R u18 (R u1 Z838 1) 18),Z2057,(R Z4011 u57 57),(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2380 u126 126),(R Z4094 u53 53),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1402,(R u62 Z2978 62),Z1402,Z1402⟩⟩,⟨⟨(R u65 Z449 65),Z1892,(R Z3937 u57 57),(R u65 Z449 65)⟩,⟨Z917,(R u98 Z2152 98),(R Z4031 u57 57),Z917⟩,⟨Z1213,(R u34 (R u18 Z2561 18) 34),(R Z4118 u115 115),Z1213⟩,⟨Z1479,(R Z3123 u128 128),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z1630 u16 16) u31 31) u64 64) u160 160),Z3613,(R u65 Z115 65)⟩,⟨Z651,(R (R (R Z1983 u47 47) u55 55) u167 167),(R Z3966 u79 79),Z651⟩,⟨Z1023,Z2242,(R Z4054 u29 29),Z1023⟩,⟨Z1285,(R (R Z2748 u119 119) u125 125),(R Z4142 u115 115),Z1285⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1735 98),Z3896,(R u65 Z238 65)⟩,⟨(R u80 Z817 80),Z2041,Z3987,(R u80 Z817 80)⟩,⟨(R u82 Z1109 82),(R (R Z2325 u111 111) u125 125),(R Z4073 u115 115),(R u82 Z1109 82)⟩,⟨(R (R (R Z1367 u31 31) u59 59) u155 155),(R (R Z2907 u119 119) u128 128),Z4163,(R (R (R Z1367 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R Z348 u79 79),(R u98 Z1827 98),(R Z3919 u79 79),(R Z348 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2091,Z4017,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1186,(R (R (R (R Z2458 u16 16) u47 47) u64 64) u176 176),Z4103,Z1186⟩,⟨Z1413,(R u127 (R u123 Z3050 123) 127),Z1413,Z1413⟩⟩,⟨⟨(R Z483 u2 2),Z1900,Z3944,(R Z483 u2 2)⟩,⟨Z935,(R (R (R Z2191 u47 47) u59 59) u171 171),Z4036,Z935⟩,⟨Z1217,(R u98 (R u82 Z2587 82) 98),Z4122,Z1217⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R (R u62 Z3203 62) u64 64) u190 190),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u62 Z1513 62),Z3418,(R (R u1 Z18 1) u2 2)⟩,⟨Z522,(R u34 Z1916 34),(R Z3951 u45 45),Z522⟩,⟨(R Z967 u115 115),(R u123 Z2210 123),Z4041,(R Z967 u115 115)⟩,⟨Z1227,Z2647,(R Z4129 u45 45),Z1227⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1654 u95 95) u128 128),Z3697,(R u65 Z127 65)⟩,⟨Z664,(R (R Z2009 u111 111) u119 119),(R (R Z3971 u45 45) u79 79),Z664⟩,⟨Z1063,Z2259,(R (R Z4060 u29 29) u53 53),Z1063⟩,⟨(R u18 Z1306 18),Z2783,(R Z4148 u57 57),(R u18 Z1306 18)⟩⟩,⟨⟨Z308,(R u98 (R Z1745 u66 66) 98),Z3903,Z308⟩,⟨(R u80 Z822 80),Z2046,Z3996,(R u80 Z822 80)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),(R u62 Z2343 62),Z4080,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩,⟨Z1394,(R u123 Z2952 123),Z1394,Z1394⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1839 98),Z3928,(R u1 Z414 1)⟩,⟨(R u82 Z906 82),Z2109,Z4023,(R u82 Z906 82)⟩,⟨Z1192,(R (R Z2482 u111 111) u128 128),Z4110,Z1192⟩,⟨Z1433,(R u123 (R Z3068 u115 115) 123),Z1433,Z1433⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1528,Z3493,(R u65 Z27 65)⟩,⟨Z541,(R u98 Z1937 98),Z3957,Z541⟩,⟨(R u82 Z997 82),Z2227,(R Z4045 u53 53),(R u82 Z997 82)⟩,⟨Z1235,Z2690,Z4134,Z1235⟩⟩,⟨⟨(R Z190 u66 66),(R u34 (R u1 Z1669 1) 34),Z3771,(R Z190 u66 66)⟩,⟨(R u80 Z700 80),Z2016,(R (R Z3976 u53 53) u79 79),(R u80 Z700 80)⟩,⟨Z1070,Z2266,Z4066,Z1070⟩,⟨(R u82 Z1325 82),Z2878,(R Z4154 u115 115),(R u82 Z1325 82)⟩⟩,⟨⟨Z330,Z1777,Z3909,Z330⟩,⟨(R u80 (R Z827 u79 79) 80),Z2054,(R Z4006 u115 115),(R u80 (R Z827 u79 79) 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2359,Z4086,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1399,(R Z2963 u125 125),Z1399,Z1399⟩⟩,⟨⟨(R u65 Z443 65),Z1880,(R Z3934 u115 115),(R u65 Z443 65)⟩,⟨(R u82 Z912 82),(R u34 Z2132 34),(R Z4028 u115 115),(R u82 Z912 82)⟩,⟨Z1210,(R Z2538 u115 115),Z4115,Z1210⟩,⟨Z1440,(R (R (R Z3093 u59 59) u64 64) u188 188),Z1440,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1552 u126 126),Z3521,(R u65 Z31 65)⟩,⟨Z615,Z1958,(R Z3963 u79 79),Z615⟩,⟨(R u82 Z1009 82),Z2233,(R Z4050 u29 29),(R u82 Z1009 82)⟩,⟨Z1268,Z2732,(R Z4138 u57 57),Z1268⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1695 65) 98),Z3854,(R u65 Z232 65)⟩,⟨(R u80 Z814 80),Z2031,Z3982,(R u80 Z814 80)⟩,⟨(R u18 Z1088 18),Z2311,Z4070,(R u18 Z1088 18)⟩,⟨(R (R (R Z1363 u31 31) u59 59) u155 155),Z2897,(R (R Z4159 u53 53) u57 57),(R (R (R Z1363 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z342,(R u34 Z1810 34),(R Z3915 u57 57),Z342⟩,⟨(R u18 (R u1 Z840 1) 18),Z2059,(R Z4012 u57 57),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1182,(R Z2381 u126 126),(R Z4097 u57 57),Z1182⟩,⟨Z1403,(R Z3016 u126 126),Z1403,Z1403⟩⟩,⟨⟨(R u65 Z450 65),Z1893,Z3938,(R u65 Z450 65)⟩,⟨Z922,(R u98 Z2154 98),Z4032,Z922⟩,⟨Z1214,(R u98 (R u82 Z2577 82) 98),(R Z4119 u53 53),Z1214⟩,⟨Z1481,(R u62 (R u61 Z3184 61) 62),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z1631 u16 16) u31 31) u64 64) u160 160),Z3632,(R u65 Z117 65)⟩,⟨Z652,(R (R (R Z1984 u47 47) u55 55) u167 167),(R Z3967 u79 79),Z652⟩,⟨(R (R Z1048 u29 29) u53 53),Z2250,(R (R Z4055 u29 29) u45 45),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1288,(R (R Z2750 u119 119) u125 125),(R Z4144 u53 53),Z1288⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),(R Z3897 u79 79),(R u65 Z239 65)⟩,⟨(R u80 Z818 80),Z2042,Z3988,(R u80 Z818 80)⟩,⟨(R u82 Z1113 82),(R (R Z2326 u111 111) u125 125),(R Z4074 u53 53),(R u82 Z1113 82)⟩,⟨Z1369,(R (R Z2909 u119 119) u128 128),(R Z4165 u57 57),Z1369⟩⟩,⟨⟨Z353,(R u98 Z1828 98),Z3922,Z353⟩,⟨(R u82 (R u65 Z866 65) 82),Z2096,(R Z4018 u29 29),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1187,(R (R (R (R Z2459 u16 16) u47 47) u64 64) u176 176),Z4105,Z1187⟩,⟨Z1421,(R u127 (R u123 Z3051 123) 127),Z1421,Z1421⟩⟩,⟨⟨Z488,Z1901,(R Z3945 u29 29),Z488⟩,⟨Z948,(R (R (R Z2193 u47 47) u59 59) u171 171),Z4037,Z948⟩,⟨Z1218,(R (R (R Z2615 u55 55) u59 59) u179 179),(R Z4124 u45 45),Z1218⟩,⟨(R (R Z1496 u95 95) u125 125),Z3317,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u62 Z1515 62),Z3488,(R u65 Z24 65)⟩,⟨Z525,(R u34 Z1918 34),Z3952,Z525⟩,⟨(R u18 Z981 18),(R Z2218 u111 111),Z4042,(R u18 Z981 18)⟩,⟨Z1228,Z2652,(R (R Z4130 u45 45) u57 57),Z1228⟩⟩,⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1663 1) 34),Z3704,(R u65 Z128 65)⟩,⟨(R Z666 u79 79),(R (R Z2010 u111 111) u119 119),(R Z3972 u79 79),(R Z666 u79 79)⟩,⟨Z1064,Z2261,(R (R Z4062 u29 29) u57 57),Z1064⟩,⟨(R u82 Z1316 82),(R Z2804 u126 126),Z4149,(R u82 Z1316 82)⟩⟩,⟨⟨Z309,Z1746,Z3906,Z309⟩,⟨(R u80 Z823 80),Z2047,(R Z3998 u45 45),(R u80 Z823 80)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),(R u62 Z2345 62),Z4081,(R (R (R Z1153 u31 31) u55 55) u151 151)⟩,⟨Z1395,(R u123 Z2953 123),Z1395,Z1395⟩⟩,⟨⟨(R u1 Z420 1),Z1850,Z3929,(R u1 Z420 1)⟩,⟨(R u82 Z907 82),Z2114,(R Z4024 u45 45),(R u82 Z907 82)⟩,⟨Z1197,Z2488,(R Z4111 u57 57),Z1197⟩,⟨Z1437,Z3071,Z1437,Z1437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1529,Z3495,(R u65 Z28 65)⟩,⟨Z542,(R u98 Z1942 98),(R Z3958 u57 57),Z542⟩,⟨(R u82 Z998 82),Z2228,Z4046,(R u82 Z998 82)⟩,⟨(R (R Z1260 u29 29) u57 57),Z2691,(R Z4135 u115 115),(R (R Z1260 u29 29) u57 57)⟩⟩,⟨⟨Z194,(R u98 (R u65 Z1689 65) 98),Z3794,Z194⟩,⟨(R u80 Z701 80),Z2019,(R Z3977 u79 79),(R u80 Z701 80)⟩,⟨Z1072,Z2267,Z4067,Z1072⟩,⟨(R u82 Z1331 82),(R (R (R Z2880 u55 55) u64 64) u184 184),(R (R Z4155 u57 57) u115 115),(R u82 Z1331 82)⟩⟩,⟨⟨Z332,Z1779,(R Z3912 u115 115),Z332⟩,⟨(R u18 (R u1 Z833 1) 18),Z2055,(R Z4008 u53 53),(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2362,Z4090,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1400,Z2965,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z446 65),Z1881,(R Z3935 u53 53),(R u65 Z446 65)⟩,⟨(R u82 Z914 82),(R u98 Z2145 98),(R Z4029 u53 53),(R u82 Z914 82)⟩,⟨Z1211,(R u34 (R u18 Z2551 18) 34),Z4116,Z1211⟩,⟨Z1444,(R (R (R Z3094 u59 59) u64 64) u188 188),Z1444,Z1444⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1606,Z3559,(R u65 Z32 65)⟩,⟨Z618,(R (R (R Z1979 u47 47) u55 55) u167 167),(R Z3964 u79 79),Z618⟩,⟨(R u82 Z1011 82),Z2236,(R Z4052 u29 29),(R u82 Z1011 82)⟩,⟨Z1273,Z2736,Z4139,Z1273⟩⟩,⟨⟨(R u65 Z233 65),(R u34 (R Z1729 u2 2) 34),Z3866,(R u65 Z233 65)⟩,⟨(R u80 Z815 80),Z2039,Z3984,(R u80 Z815 80)⟩,⟨(R u82 Z1103 82),Z2320,Z4071,(R u82 Z1103 82)⟩,⟨(R (R (R Z1364 u31 31) u59 59) u155 155),Z2901,(R Z4160 u53 53),(R (R (R Z1364 u31 31) u59 59) u155 155)⟩⟩,⟨⟨Z345,(R u34 Z1813 34),Z3916,Z345⟩,⟨(R u82 (R u65 Z859 65) 82),Z2064,Z4013,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1184,Z2435,(R Z4098 u57 57),Z1184⟩,⟨Z1404,(R Z3017 u126 126),Z1404,Z1404⟩⟩,⟨⟨(R u65 Z452 65),Z1894,(R Z3940 u79 79),(R u65 Z452 65)⟩,⟨Z926,(R u98 Z2160 98),(R Z4034 u29 29),Z926⟩,⟨Z1215,(R u98 (R u82 Z2583 82) 98),Z4120,Z1215⟩,⟨Z1490,(R u62 (R u61 Z3187 61) 62),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u80 Z1644 80),Z3639,(R u65 Z118 65)⟩,⟨Z653,Z1988,(R Z3968 u79 79),Z653⟩,⟨Z1051,Z2253,(R Z4056 u29 29),Z1051⟩,⟨(R u18 Z1290 18),(R (R Z2752 u119 119) u125 125),Z4145,(R u18 Z1290 18)⟩⟩,⟨⟨Z249,(R u98 Z1737 98),Z3900,Z249⟩,⟨(R u80 Z819 80),Z2043,Z3992,(R u80 Z819 80)⟩,⟨(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),Z4075,(R u82 Z1115 82)⟩,⟨(R u123 Z1371 123),(R (R Z2910 u119 119) u128 128),(R u123 Z1371 123),(R u123 Z1371 123)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R u98 Z1829 98),Z3923,(R (R Z377 u16 16) u136 136)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2097,Z4019,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1189,(R (R (R (R Z2460 u16 16) u47 47) u64 64) u176 176),Z4107,Z1189⟩,⟨Z1425,(R u127 (R u123 Z3056 123) 127),Z1425,Z1425⟩⟩,⟨⟨Z512,Z1903,Z3946,Z512⟩,⟨Z949,(R (R (R Z2195 u47 47) u59 59) u171 171),Z4038,Z949⟩,⟨Z1223,(R (R (R Z2616 u55 55) u59 59) u179 179),(R Z4126 u45 45),Z1223⟩,⟨(R (R Z1497 u95 95) u125 125),Z3324,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 Z1516 62),Z3489,(R u65 Z25 65)⟩,⟨Z530,(R u98 Z1932 98),(R Z3955 u115 115),Z530⟩,⟨(R u18 Z983 18),Z2223,Z4043,(R u18 Z983 18)⟩,⟨Z1231,Z2670,(R Z4131 u45 45),Z1231⟩⟩,⟨⟨(R u65 Z129 65),(R u34 (R u1 Z1666 1) 34),Z3756,(R u65 Z129 65)⟩,⟨(R (R Z694 u16 16) u142 142),Z2011,(R Z3974 u79 79),(R (R Z694 u16 16) u142 142)⟩,⟨Z1065,Z2262,(R Z4063 u29 29),Z1065⟩,⟨(R u82 Z1319 82),(R Z2805 u126 126),Z4150,(R u82 Z1319 82)⟩⟩,⟨⟨Z310,Z1751,Z3907,Z310⟩,⟨(R u80 (R Z824 u79 79) 80),Z2051,Z3999,(R u80 (R Z824 u79 79) 80)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2356,Z4082,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩,⟨Z1397,(R u123 Z2954 123),Z1397,Z1397⟩⟩,⟨⟨(R u1 Z421 1),Z1852,(R Z3930 u45 45),(R u1 Z421 1)⟩,⟨(R u82 Z909 82),Z2117,Z4025,(R u82 Z909 82)⟩,⟨Z1200,(R (R Z2513 u53 53) u57 57),Z4112,Z1200⟩,⟨Z1438,Z3087,Z1438,Z1438⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1532,Z3496,(R u65 Z29 65)⟩,⟨Z547,(R u98 Z1943 98),Z3959,Z547⟩,⟨(R u82 Z1000 82),Z2229,(R Z4047 u57 57),(R u82 Z1000 82)⟩,⟨Z1262,Z2692,(R Z4136 u53 53),Z1262⟩⟩,⟨⟨(R u1 Z206 1),(R u98 (R u65 Z1692 65) 98),Z3799,(R u1 Z206 1)⟩,⟨(R u80 Z713 80),Z2020,(R (R Z3978 u57 57) u79 79),(R u80 Z713 80)⟩,⟨(R u18 Z1077 18),Z2269,Z4068,(R u18 Z1077 18)⟩,⟨(R u82 Z1332 82),(R (R (R Z2883 u55 55) u64 64) u184 184),(R Z4156 u115 115),(R u82 Z1332 82)⟩⟩,⟨⟨Z333,Z1790,(R Z3913 u53 53),Z333⟩,⟨(R u18 (R u1 Z836 1) 18),Z2056,Z4009,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2364,(R Z4092 u115 115),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1401,(R u62 Z2977 62),Z1401,Z1401⟩⟩,⟨⟨(R u65 Z447 65),Z1886,Z3936,(R u65 Z447 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2148 98),Z4030,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1212,(R u34 (R u18 Z2557 18) 34),Z4117,Z1212⟩,⟨Z1478,(R (R (R Z3096 u59 59) u64 64) u188 188),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R (R (R Z1629 u16 16) u31 31) u64 64) u160 160),Z3560,(R (R u65 Z34 65) u66 66)⟩,⟨Z650,(R (R (R Z1982 u47 47) u55 55) u167 167),(R (R Z3965 u29 29) u79 79),Z650⟩,⟨Z1021,Z2241,(R Z4053 u29 29),Z1021⟩,⟨Z1280,(R (R Z2747 u119 119) u125 125),(R Z4141 u115 115),Z1280⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1731 98),Z3868,(R u65 Z237 65)⟩,⟨(R u80 Z816 80),Z2040,(R Z3986 u29 29),(R u80 Z816 80)⟩,⟨(R u82 Z1107 82),(R (R Z2323 u111 111) u125 125),Z4072,(R u82 Z1107 82)⟩,⟨(R (R (R Z1366 u31 31) u59 59) u155 155),(R (R Z2906 u119 119) u128 128),(R Z4162 u57 57),(R (R (R Z1366 u31 31) u59 59) u155 155)⟩⟩,⟨⟨(R Z347 u79 79),(R u98 Z1826 98),Z3918,(R Z347 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2089 u45 45) u57 57),Z4014,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1185,(R (R (R Z2456 u47 47) u64 64) u176 176),Z4100,Z1185⟩,⟨Z1406,(R u127 (R u123 Z3045 123) 127),Z1406,Z1406⟩⟩,⟨⟨Z455,Z1898,Z3943,Z455⟩,⟨Z934,Z2170,Z4035,Z934⟩,⟨Z1216,(R u98 (R u82 Z2586 82) 98),(R Z4121 u57 57),Z1216⟩,⟨(R Z1494 u95 95),(R u62 Z3197 62),(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u80 Z1646 80),Z3641,(R u65 Z125 65)⟩,⟨Z654,(R (R Z2005 u111 111) u119 119),(R Z3969 u79 79),Z654⟩,⟨Z1053,Z2254,(R Z4058 u29 29),Z1053⟩,⟨(R u18 Z1297 18),Z2753,Z4146,(R u18 Z1297 18)⟩⟩,⟨⟨Z261,(R u98 Z1739 98),Z3901,Z261⟩,⟨(R u80 Z820 80),Z2044,Z3994,(R u80 Z820 80)⟩,⟨(R u82 Z1120 82),Z2329,(R Z4076 u57 57),(R u82 Z1120 82)⟩,⟨Z1381,(R u123 Z2941 123),Z1381,Z1381⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1836 98),(R Z3924 u29 29),(R u80 Z388 80)⟩,⟨(R u82 Z901 82),Z2102,Z4021,(R u82 Z901 82)⟩,⟨Z1190,(R u80 Z2474 80),(R Z4108 u115 115),Z1190⟩,⟨Z1426,(R u127 (R u123 Z3057 123) 127),Z1426,Z1426⟩⟩,⟨⟨Z518,(R u34 Z1906 34),Z3949,Z518⟩,⟨Z960,(R (R (R Z2196 u47 47) u59 59) u171 171),Z4039,Z960⟩,⟨Z1224,(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R Z4127 u45 45) u115 115),Z1224⟩,⟨(R (R Z1499 u95 95) u125 125),Z3327,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
