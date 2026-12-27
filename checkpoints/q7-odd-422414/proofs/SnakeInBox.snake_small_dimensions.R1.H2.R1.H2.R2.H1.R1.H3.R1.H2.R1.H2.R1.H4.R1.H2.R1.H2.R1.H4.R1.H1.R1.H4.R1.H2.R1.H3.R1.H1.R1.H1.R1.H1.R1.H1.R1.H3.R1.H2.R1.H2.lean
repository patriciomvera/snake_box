import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1243021 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 9298010295745849426076) (lf 66527500755017) (lf 3547567)) (node (lf 1286299) (lf 7315529805) (lf 1080994218401956012) (lf 3506545)) (node (lf 3288703019) (lf 135804250415303) (lf 136905641320629) (lf 3288703019)) (node (lf 35737953558553) (lf 139103322218715) (lf 1139548161054703836) (lf 35737953558553))) (node (node (lf 3288440841) (lf 696397) (lf 1117020816129196200) (lf 3408215)) (node (lf 990895282651873420) (lf 62128917192781) (lf 62129722499121) (lf 3506553)) (node (lf 7583834161) (lf 66526963769369) (lf 16577781975) (lf 7583834161)) (node (lf 136901614280857) (lf 9298154428528259072156) (lf 8658067521) (lf 136901614280857))) (node (node (lf 29139004497941) (lf 1646665) (lf 130307900334251) (lf 3490145)) (node (lf 1482925) (lf 63228026200147) (lf 64329148555315) (lf 3506559)) (node (lf 1482805) (lf 136903761928345) (lf 136905641238745) (lf 1482805)) (node (lf 103916399583387) (lf 15101264080) (lf 3383707) (lf 103916399583387))) (node (node (lf 1499287) (lf 8560262142083443769480) (lf 59930564993069) (lf 3441003)) (node (lf 11879653543) (lf 14564368595) (lf 9076897096180008894642) (lf 1917034)) (node (lf 9002857885867424759956) (lf 990912328639266970) (lf 16846250203) (lf 9002857885867424759956)) (node (lf 106115557187765) (lf 13208364209916567371846) (lf 3359031) (lf 106115557187765)))) (node (node (node (lf 4765048839) (lf 1581121) (lf 13282160193960348811304) (lf 3260741)) (node (lf 120409073885339) (lf 15906480331) (lf 7584211047) (lf 3424627)) (node (lf 7315365933) (lf 972895731106496662) (lf 139104933028021) (lf 7315365933)) (node (lf 66524279119897) (lf 139103053766861) (lf 1139544861982818492) (lf 66524279119897))) (node (node (lf 1237141) (lf 1745101) (lf 61030211084363) (lf 3539287)) (node (lf 2214830105) (lf 7584096337) (lf 111225898279995991998988336) (lf 3375485)) (node (lf 131953275011240) (lf 123709622509769) (lf 2039929) (lf 131953275011240)) (node (lf 136901614182553) (lf 6376087639) (lf 8657969249) (lf 136901614182553))) (node (node (lf 12147990677) (lf 5973352521) (lf 129207851638955) (lf 3195235)) (node (lf 56628540137479) (lf 133605092925651) (lf 1666395641519685682) (lf 136349643374616)) (node (lf 3825639445) (lf 9150593986187843141784) (lf 1121531563521933528) (lf 3825639445)) (node (lf 1126003273486385306) (lf 194621209362531) (lf 3490065) (lf 1126003273486385306))) (node (node (lf 84628054252200188107210772) (lf 1486237360156401674) (lf 13429788191944845393964) (lf 3244397)) (node (lf 12416589993) (lf 16443449557) (lf 68727597867123) (lf 2064508)) (node (lf 34638441930791) (lf 1810525) (lf 2072701) (lf 34638441930791)) (node (lf 103916399665309) (lf 128108608643271) (lf 3522871) (lf 103916399665309)))) (node (node (node (lf 13423149193) (lf 96718788228421268288176160) (lf 132506789404873) (lf 3211591)) (node (lf 14698373275) (lf 14027432077) (lf 62129856946281) (lf 3309941)) (node (lf 12685025453) (lf 1777753) (lf 1135043461982617780) (lf 12685025453)) (node (lf 136901614297269) (lf 123709890928797) (lf 909375) (lf 136901614297269))) (node (node (lf 1269911) (lf 56630687883271) (lf 61030076801099) (lf 3473755)) (node (lf 53330676293661) (lf 16174948553) (lf 132507057856689) (lf 3473789)) (node (lf 63225878470707) (lf 119311441666201) (lf 13872528070710125199448) (lf 63225878470707)) (node (lf 34638710399019) (lf 106390194929471084095537232) (lf 3187075) (lf 34638710399019))) (node (node (lf 47830433718279) (lf 14564270279) (lf 1126029664986939562) (lf 3424615)) (node (lf 15436415143) (lf 16309199059) (lf 138005152948451) (lf 138548935098396)) (node (lf 12685058227) (lf 12765570287955625001034) (lf 1121530463204868280) (lf 12685058227)) (node (lf 68723839311931) (lf 16242262243) (lf 3522845) (lf 68723839311931))) (node (node (lf 972861642219094152) (lf 129207314784459) (lf 132507057873069) (lf 3211631)) (node (lf 15637881001) (lf 9003002018649834406036) (lf 68727329415221) (lf 136355146301546)) (node (lf 11437260579666835947542) (lf 53332555816989) (lf 14020102025498824900668) (lf 11437260579666835947542)) (node (lf 106115557138589) (lf 1108013067185963206) (lf 3506491) (lf 106115557138589)))) (node (node (node (lf 1946263563) (lf 12953551032) (lf 136905372803273) (lf 3244363)) (node (lf 85837127663781805736280076) (lf 1712327) (lf 62129856913457) (lf 3408249)) (node (lf 1450033) (lf 53332287348761) (lf 16712130743) (lf 1450033)) (node (lf 136901614297257) (lf 139103053717661) (lf 2048246) (lf 136901614297257))) (node (node (lf 1728667) (lf 15503794375) (lf 13355938164705535475754) (lf 3375457)) (node (lf 6510092321) (lf 1080987069898653896) (lf 132506990739632) (lf 3383707)) (node (lf 133603213615283) (lf 136903762026649) (lf 136905775554793) (lf 133603213615283)) (node (lf 11584834534455804051482) (lf 106390194929471083827036192) (lf 3449251) (lf 11584834534455804051482))) (node (node (lf 14429659287) (lf 15638077641) (lf 62129722712141) (lf 3211625)) (node (lf 7046766631) (lf 16309248211) (lf 135805995344051) (lf 1753174)) (node (lf 16443187381) (lf 121510733439179) (lf 16980598971) (lf 16443187381)) (node (lf 68723570860077) (lf 61029942616135) (lf 3326245) (lf 68723570860077))) (node (node (lf 1269787) (lf 5436448843) (lf 139104396091597) (lf 3408241)) (node (lf 129205167038635) (lf 12617996333166656897046) (lf 13724936101522781667380) (lf 129205167038635)) (node (lf 1107986675685277846) (lf 68725987057741) (lf 139105067180221) (lf 1107986675685277846)) (node (lf 139101174472861) (lf 1108012517094375590) (lf 3408193) (lf 139101174472861))))) (node (node (node (node (lf 2617319431) (lf 4362592315) (lf 66527500754985) (lf 3178821)) (node (lf 12550643867) (lf 7315628109) (lf 1135037413930401964) (lf 3539313)) (node (lf 7315234859) (lf 119311441649815) (lf 139104664576213) (lf 7315234859)) (node (lf 66524816023607) (lf 123709890977949) (lf 1139548161054703804) (lf 66524816023607))) (node (node (lf 1225005489071423496) (lf 178126521466952) (lf 1117024664621220008) (lf 3424599)) (node (lf 8117414155484147122316) (lf 6510223437) (lf 62129454063665) (lf 3539321)) (node (lf 132504104607917) (lf 123709622509781) (lf 16577781943) (lf 132504104607917)) (node (lf 106115288604825) (lf 9298167940976408625308) (lf 8658034801) (lf 106115288604825))) (node (node (lf 46731190542357) (lf 5436416071) (lf 138004616011979) (lf 3514795)) (node (lf 12081004712) (lf 63228026216531) (lf 64329148424243) (lf 3539327)) (node (lf 4094074931) (lf 9150593986187843240136) (lf 136905641238713) (lf 4094074931)) (node (lf 846779546229620890) (lf 1859683) (lf 3326217) (lf 846779546229620890))) (node (node (lf 1761431) (lf 1663051) (lf 68727060930637) (lf 3457387)) (node (lf 12416524455) (lf 14832804051) (lf 9224471048769685307570) (lf 1966192)) (node (lf 1499191) (lf 1126020867820241050) (lf 16846250171) (lf 1499191)) (node (lf 106115557187757) (lf 13208364209916567371814) (lf 3408183) (lf 106115557187757)))) (node (node (node (lf 1677795335) (lf 35738221944865) (lf 13282196222757367775272) (lf 3293509)) (node (lf 1532059) (lf 13758980237) (lf 7449960551) (lf 3506547)) (node (lf 11879686315) (lf 1108004270019068054) (lf 136905641074869) (lf 11879686315)) (node (lf 66524816023577) (lf 121510733389981) (lf 1056879) (lf 66524816023577))) (node (node (lf 1269909) (lf 14228750536) (lf 61030211084331) (lf 3359067)) (node (lf 35736342732825) (lf 15101206733) (lf 111225898279995991730552880) (lf 3391869)) (node (lf 1466419) (lf 136904298930391) (lf 66528306077785) (lf 1466419)) (node (lf 9150418326558640242840) (lf 1843297) (lf 8657969217) (lf 9150418326558640242840))) (node (node (lf 14295474325) (lf 7047094345) (lf 1126029664987136202) (lf 3228003)) (node (lf 1324087979945549830) (lf 14430150867) (lf 1666395090623021106) (lf 1277980)) (node (lf 7852204085) (lf 9150593986187708924056) (lf 1121531563521933496) (lf 7852204085)) (node (lf 1126002723126591642) (lf 133606435250403) (lf 3522833) (lf 1126002723126591642))) (node (node (lf 84628054252200188107210760) (lf 1486246156249423882) (lf 13429788193594314162220) (lf 3309933)) (node (lf 11879653513) (lf 14564368533) (lf 66528306159701) (lf 102266795671606)) (node (lf 34638441930775) (lf 53332555817045) (lf 68727329366109) (lf 34638441930775)) (node (lf 139100906021045) (lf 128108608643239) (lf 3359035) (lf 139100906021045)))) (node (node (node (lf 2885787659) (lf 96718788228421268019740704) (lf 132506789404841) (lf 3342663)) (node (lf 33537319477275) (lf 15906611405) (lf 62129856946257) (lf 3342709)) (node (lf 11879686285) (lf 53332287348821) (lf 16712130803) (lf 11879686285)) (node (lf 106115288719529) (lf 139103322218701) (lf 778303) (lf 106115288719529))) (node (node (lf 1466519) (lf 1468220762355195910) (lf 61030076801067) (lf 3490139)) (node (lf 4362346521) (lf 16175079633) (lf 132507057660081) (lf 3506557)) (node (lf 1378133375436881971) (lf 136903762043033) (lf 13872528070710125199416) (lf 1378133375436881971)) (node (lf 33539064487963) (lf 106389051217826615441096736) (lf 3293443) (lf 33539064487963))) (node (node (lf 47832447000599) (lf 15638012103) (lf 1126029114627145898) (lf 3457383)) (node (lf 1384489) (lf 133605361377491) (lf 138005152948403) (lf 1490998)) (node (lf 16443154611) (lf 12765570287955625000986) (lf 16980599027) (lf 16443154611)) (node (lf 33539064504349) (lf 1892455) (lf 3178789) (lf 33539064504349))) (node (node (lf 972878684850667668) (lf 15772377291) (lf 139104127639757) (lf 3285391)) (node (lf 1400875) (lf 1761367) (lf 68727597867093) (lf 136355548954736)) (node (lf 11437260579666835849238) (lf 68725718605901) (lf 14020102025498824769596) (lf 11437260579666835849238)) (node (lf 139101174472885) (lf 1108013067185963174) (lf 3522875) (lf 139101174472885)))) (node (node (node (lf 3020136461) (lf 12953551024) (lf 136905372803241) (lf 3342667)) (node (lf 846763051944411276) (lf 1663175) (lf 62129856716849) (lf 3424633)) (node (lf 7583703085) (lf 66526426882073) (lf 16577880295) (lf 7583703085)) (node (lf 136901614297241) (lf 9298167940976811344076) (lf 8658067577) (lf 136901614297241))) (node (node (lf 1728691) (lf 127008023060679) (lf 13355938164705535279146) (lf 3408225)) (node (lf 160532187676712) (lf 1728595) (lf 132506990543024) (lf 3408255)) (node (lf 133603213631667) (lf 136904298930377) (lf 136905775554777) (lf 133603213631667)) (node (lf 11584834534455803985946) (lf 123709823844560) (lf 3482023) (lf 11584834534455803985946))) (node (node (lf 12282175639) (lf 14027399305) (lf 62129722712109) (lf 3309929)) (node (lf 3825606697) (lf 1744981) (lf 138005018599603) (lf 1785946)) (node (lf 12685058197) (lf 138003542139083) (lf 16846315755) (lf 12685058197)) (node (lf 68723570860061) (lf 61029942616103) (lf 3326247) (lf 68723570860061))) (node (node (lf 50029725442059) (lf 7315497035) (lf 139104396091565) (lf 3441009)) (node (lf 12483657899) (lf 12617996333166656798742) (lf 13724936103172250435636) (lf 12483657899)) (node (lf 1107986675685179542) (lf 68725987057693) (lf 139104664527069) (lf 1107986675685179542)) (node (lf 139100905971869) (lf 1908841) (lf 3440961) (lf 139100905971869))))) (node (node (node (node (lf 2617434119) (lf 4362592311) (lf 66528037642313) (lf 3195205)) (node (lf 14698127515) (lf 14027432139) (lf 1135039063399170220) (lf 3359091)) (node (lf 4094042157) (lf 118211661586583) (lf 134706483601589) (lf 4094042157)) (node (lf 66524279136297) (lf 139103053766869) (lf 1139548161054572732) (lf 66524279136297))) (node (node (lf 1225023082331209736) (lf 1679561) (lf 1925227) (lf 3473751)) (node (lf 990895282651824268) (lf 62128917192777) (lf 111225898279995991999184976) (lf 3187075)) (node (lf 132504104607913) (lf 136903762043093) (lf 16577650871) (lf 132504104607913)) (node (lf 136902151184553) (lf 6510338139) (lf 8658034785) (lf 136902151184553))) (node (node (lf 10537345173) (lf 5973286983) (lf 130307900137643) (lf 3539297)) (node (lf 1368103) (lf 1522279352254496851) (lf 1666395641519816786) (lf 1245208)) (node (lf 7852171315) (lf 8265118743802991411352) (lf 136905641107641) (lf 7852171315)) (node (lf 1126003273486450858) (lf 63229100089443) (lf 3326221) (lf 1126003273486450858))) (node (node (lf 14429905047) (lf 58829979623499) (lf 68727060930605) (lf 3506539)) (node (lf 11342766217) (lf 16443416787) (lf 9224480055968940048562) (lf 1982578)) (node (lf 31339772796967) (lf 1126020867820175514) (lf 16846119099) (lf 31339772796967)) (node (lf 106115557187741) (lf 13208364209916567142438) (lf 3473719) (lf 106115557187741)))) (node (node (node (lf 4899151881) (lf 96718788228421268288241712) (lf 13282196226605859799080) (lf 3342661)) (node (lf 1794203) (lf 14832771277) (lf 1648379043718709350) (lf 3539315)) (node (lf 12684992683) (lf 1108004270018969750) (lf 1117027414004367540) (lf 12684992683)) (node (lf 66524279021593) (lf 139103053766813) (lf 1056863) (lf 66524279021593))) (node (node (lf 1466517) (lf 1630279) (lf 59930565173323) (lf 3391835)) (node (lf 53328528777241) (lf 16174948557) (lf 111225898279994892218925104) (lf 3416479)) (node (lf 63225610018867) (lf 123709622509721) (lf 66528306077753) (lf 63225610018867)) (node (lf 1531963) (lf 53332555800657) (lf 8657838145) (lf 1531963))) (node (node (lf 117108525703317) (lf 7047159881) (lf 1126029664987136170) (lf 3309923)) (node (lf 127005875314855) (lf 133605361361107) (lf 135806129692899) (lf 102265050841116)) (node (lf 7852236853) (lf 1794139) (lf 1121531563521802424) (lf 7852236853)) (node (lf 1548349) (lf 15705358563) (lf 3522841) (lf 1548349))) (node (node (lf 119309428007061) (lf 14698520779) (lf 139104396091627) (lf 3342701)) (node (lf 15637815465) (lf 16443482325) (lf 66528306159669) (lf 136351656640566)) (node (lf 31339772698647) (lf 53332555817037) (lf 68727329366077) (lf 31339772698647)) (node (lf 139100906021037) (lf 135805190037703) (lf 3391803) (lf 139100906021037)))) (node (node (node (lf 5033385995) (lf 106115557171377) (lf 136904835915977) (lf 3162443)) (node (lf 33537051025421) (lf 14027415751) (lf 62129856946225) (lf 3252619)) (node (lf 15906250925) (lf 53332287348809) (lf 16712130791) (lf 15906250925)) (node (lf 106115288719513) (lf 123709890863261) (lf 1720445433782452286) (lf 106115288719513))) (node (node (lf 1728663) (lf 1468229558448218118) (lf 61030076604459) (lf 3539291)) (node (lf 6509830169) (lf 132506252353741) (lf 132506789224625) (lf 3539325)) (node (lf 12282405043) (lf 136904298930389) (lf 13872528070710125068344) (lf 12282405043)) (node (lf 33539064422427) (lf 106390194929471084095537184) (lf 3326211) (lf 33539064422427))) (node (node (lf 47832446984199) (lf 13490512009) (lf 1941613) (lf 3506535)) (node (lf 3288670247) (lf 14698602707) (lf 134706483716307) (lf 1523770)) (node (lf 12685090997) (lf 12765570287955624935450) (lf 16980599019) (lf 12685090997)) (node (lf 68723570860085) (lf 61029942616163) (lf 3195173) (lf 68723570860085))) (node (node (lf 972878684850667656) (lf 128657491853515) (lf 139104127639725) (lf 3342703)) (node (lf 58827831877675) (lf 48934106587207) (lf 68727597867061) (lf 138555109113976)) (node (lf 828762948696850582) (lf 68725718605853) (lf 14020102025498287898684) (lf 828762948696850582)) (node (lf 106115557073053) (lf 1044962122311188646) (lf 3350935) (lf 106115557073053)))) (node (node (node (lf 9887797121271134789642) (lf 12953518256) (lf 132506789159081) (lf 3277139)) (node (lf 990878240020267148) (lf 13960298694) (lf 62129722695761) (lf 3449251)) (node (lf 4362477609) (lf 66526963769429) (lf 16577880279) (lf 4362477609)) (node (lf 106115288703129) (lf 8265136760400524181660) (lf 8658067569) (lf 106115288703129))) (node (node (lf 945853788618670228) (lf 15503909063) (lf 13355938164155175485482) (lf 3440993)) (node (lf 1417385) (lf 50033618231379) (lf 132506722107568) (lf 3441023)) (node (lf 16308953267) (lf 123709622395033) (lf 136905775456473) (lf 16308953267)) (node (lf 11584825526706189451290) (lf 15101296856) (lf 3514795) (lf 11584825526706189451290))) (node (node (lf 14429659287) (lf 15638143177) (lf 68726792478797) (lf 3359083)) (node (lf 7046832169) (lf 7852433491) (lf 9224480056519836844242) (lf 1835104)) (node (lf 16443220149) (lf 121510733373595) (lf 16846315739) (lf 16443220149)) (node (lf 68723839311917) (lf 61029808365639) (lf 3162419) (lf 68723839311917))) (node (node (lf 50031738724379) (lf 5167996941) (lf 132507057627309) (lf 3457393)) (node (lf 15704883371) (lf 12617996332616565440534) (lf 139104933028083) (lf 15704883371)) (node (lf 1107986125593821334) (lf 123709890978005) (lf 139104664395965) (lf 1107986125593821334)) (node (lf 139100905906333) (lf 66528037642343) (lf 3506497) (lf 139100905906333))))) (node (node (node (node (lf 4764917767) (lf 4228341815) (lf 66528037642281) (lf 3227973)) (node (lf 14698127515) (lf 14832738507) (lf 7584211051) (lf 3391859)) (node (lf 7315267629) (lf 1108004270019068102) (lf 139104933028053) (lf 7315267629)) (node (lf 66524279136281) (lf 121510733455517) (lf 1139548160517701820) (lf 66524279136281))) (node (node (lf 1225023082331373580) (lf 1745097) (lf 61030211084387) (lf 3490135)) (node (lf 1261718) (lf 6510223433) (lf 111225898279995991999184944) (lf 3219847)) (node (lf 105564995944616) (lf 119311441764505) (lf 9150697582724241866934) (lf 105564995944616)) (node (lf 136902151184537) (lf 6510338135) (lf 8658034753) (lf 136902151184537))) (node (node (lf 14295441557) (lf 7047028807) (lf 138004481728715) (lf 3162467)) (node (lf 56628540153895) (lf 120410953392339) (lf 1666395641519816754) (lf 100065759117336)) (node (lf 4094107701) (lf 9150562459341049888920) (lf 136904835801273) (lf 4094107701)) (node (lf 1126003273486450842) (lf 194620672491619) (lf 3375377) (lf 1126003273486450842))) (node (node (lf 14429905047) (lf 58829979607051) (lf 13429734148749316948012) (lf 3178861)) (node (lf 15637749927) (lf 14832836821) (lf 2007157) (lf 2031736)) (node (lf 31339772796951) (lf 1126020317460381850) (lf 9298289549712696230074) (lf 31339772796951)) (node (lf 139101174472891) (lf 13208364209366475784230) (lf 3506487) (lf 139101174472891)))) (node (node (node (lf 9740205152083657170950) (lf 96718788228421268288241696) (lf 136905372803303) (lf 3162439)) (node (lf 14698373275) (lf 15906513101) (lf 1974385) (lf 3277173)) (node (lf 15906218155) (lf 1108003719927611542) (lf 1135041812513849524) (lf 15906218155)) (node (lf 106115288719541) (lf 139103322218709) (lf 1056831) (lf 106115288719541))) (node (node (lf 1728661) (lf 56630687899719) (lf 59930564976683) (lf 3440987)) (node (lf 6509830173) (lf 15101206729) (lf 132507057856721) (lf 3441021)) (node (lf 63225878454323) (lf 136903762043081) (lf 66527500640313) (lf 63225878454323)) (node (lf 34638710399027) (lf 53332287299617) (lf 3162371) (lf 34638710399027))) (node (node (lf 1237015) (lf 14027399367) (lf 1062978719843958954) (lf 3359079)) (node (lf 12215189671) (lf 14698586323) (lf 135806129692883) (lf 136349911810076)) (node (lf 12416622771) (lf 51133398278219) (lf 1121531562716496056) (lf 12416622771)) (node (lf 35738222026781) (lf 16242229475) (lf 3440925) (lf 35738222026781))) (node (node (lf 828746454143238280) (lf 15772262603) (lf 132507057873101) (lf 3162479)) (node (lf 12416524425) (lf 16443416725) (lf 68727329415253) (lf 138550948364346)) (node (lf 11437260579666835947558) (lf 68725987057755) (lf 14020102025498824900700) (lf 11437260579666835947558)) (node (lf 139100906021021) (lf 127008828350631) (lf 3473723) (lf 139100906021021)))) (node (node (node (lf 5033517067) (lf 106115490054320) (lf 136904835915945) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 1712331) (lf 62129856913489) (lf 3375481)) (node (lf 15906349229) (lf 66526963769431) (lf 16712130775) (lf 15906349229)) (node (lf 136902151184567) (lf 139103322218653) (lf 2056439) (lf 136902151184567))) (node (node (lf 1466523) (lf 14430052551) (lf 13355938164705535475786) (lf 3318163)) (node (lf 53330676293657) (lf 132506252353737) (lf 132506990739664) (lf 3359103)) (node (lf 12550840499) (lf 123709622493337) (lf 13872528070709319761976) (lf 12550840499)) (node (lf 11584834534455804051498) (lf 106390194929471084095471648) (lf 3350935) (lf 11584834534455804051498))) (node (node (lf 1253527) (lf 14564335817) (lf 68727060930667) (lf 3178857)) (node (lf 3825541159) (lf 16309215443) (lf 135805995344083) (lf 1572928)) (node (lf 12416622741) (lf 12765570287405265141786) (lf 16980599003) (lf 12416622741)) (node (lf 33539064438813) (lf 57731273482311) (lf 3309861) (lf 33539064438813))) (node (node (lf 972878684850651272) (lf 1679437) (lf 130307900154029) (lf 3375473)) (node (lf 58827831861259) (lf 12617996333166656897094) (lf 13724918087124272185396) (lf 58827831861259)) (node (lf 1107986675685277862) (lf 68725987057749) (lf 139105067245805) (lf 1107986675685277862)) (node (lf 139101174472877) (lf 1108013067185733798) (lf 3375425) (lf 139101174472877)))) (node (node (node (lf 13691617421) (lf 630857) (lf 1080992019110232232) (lf 3359063)) (node (lf 990895282651873428) (lf 1712209) (lf 62129722695729) (lf 3473785)) (node (lf 62126769446953) (lf 66526963769417) (lf 16577880247) (lf 62126769446953)) (node (lf 136902151184565) (lf 9298167940976811278492) (lf 8658067553) (lf 136902151184565))) (node (node (lf 1220629) (lf 126458200129735) (lf 130307900334283) (lf 3473761)) (node (lf 1482921) (lf 63227757764691) (lf 1990771) (lf 3473791)) (node (lf 16308986035) (lf 136904298930329) (lf 136905775325369) (lf 16308986035)) (node (lf 103916399648939) (lf 15101296848) (lf 3547567) (lf 103916399648939))) (node (node (lf 118209782161559) (lf 15638012041) (lf 68726792478765) (lf 3391851)) (node (lf 7046897705) (lf 7852466261) (lf 9224480056519836713138) (lf 1884262)) (node (lf 16443154581) (lf 1126020867820241098) (lf 16846315707) (lf 16443154581)) (node (lf 68723839311901) (lf 61029808365607) (lf 3309875) (lf 68723839311901))) (node (node (lf 50031738707979) (lf 6241787981) (lf 1135039063399416012) (lf 3482023)) (node (lf 1417261) (lf 119311441748167) (lf 136905641320661) (lf 1417261)) (node (lf 1515577) (lf 123709890977997) (lf 139104127525053) (lf 1515577)) (node (lf 7084401006900703232156) (lf 62129454243913) (lf 3522881) (lf 7084401006900703232156))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5a37bc2d3060d 0x95c11541218242 0xf8411683068df3 0x1bf609084aa8df7) (w 0x1bfe36f84890dc5 0x17da327c6b90c9d 0x16fc2ff47018d72 0x1c0e34e869a8bff)) (q (w 0x1a7433d47058bf6 0x1c2625587078d36 0x8aa385c3cb07e1 0x814369470d8662) (w 0x1c3e34e863c840b 0x1c4e1dc87118d36 0x165238ac3fd0a61 0x14d238bc5c10d6e))) (q (q (w 0x18e238cc5b90d36 0x1ae435b471b8d72 0x1c7e2ca86390e3b 0x17aa327c64f0d2d) (w 0x18dc2eb45eb8d72 0x1c8611180bb0c16 0x165438ec71d0d2d 0x1c96139835e8e47)) (q (w 0x108a393c17f02f1 0xa1437c472981ce 0x181c34a86688e57 0x1722334c22308d2) (w 0x1c2438a45c98c86 0x1cb636085948e13 0x1cbe2ca85bf0d85 0xee2398c04f02f1)))) (q (q (q (w 0x1bf2399c2a9016a 0x80c36a46fd87fa 0x177635285dc8e6b 0x15c239bc1590a21) (w 0x1ce62cd84f503aa 0x1cee25e828f0971 0x1cf612782570619 0xff429b8707094d)) (q (w 0x1cfe245859b08ae 0x1d0612782ad0455 0x1d0e086810f0b05 0xf023a2c46d096d) (w 0x1ab431d4747867a 0xacc1e047498d56 0x1d360d382168e97 0x29a3a7c5210b31))) (q (q (w 0x1aa23a8c6d900ba 0x80c10847538b82 0x1d5e32186408eab 0x17e635586ad0bf1) (w 0x17b23acc6b90c55 0x1d6435445ed8d5a 0x87408882008eb7 0xabc115475d8432)) (q (w 0xf041c9838f0ebf 0x8f414e4761877a 0x1d7e1bf875e8ec7 0xefa3b2c6bd0b29) (w 0x1cbc2f447678556 0xe4c1c7822a8e5f 0x1da608a821a8727 0x1c323b5c1f70b0e))))) (q (q (q (q (w 0xe9c36c4327864e 0xaac115470d8dba 0x178635c85e08edb 0x17da3b7c7050a69) (w 0x14940bc47718bc2 0x16f62de85e68ee7 0x187a2f3c69d0c45 0x1dde34b87758d72)) (q (w 0x1ba3bcc67f0d7d 0x8aa3bdc19500b6 0x1dd431c43898712 0x1dfe35686aa8efb) (w 0x88a380c7010c3d 0x16dc2ec47818c06 0x147c2cc45b78176 0x1e0e02b80a68bb3))) (q (q (w 0x11e425b47858116 0x1e2610286d68f0f 0x178a3c5c5570b31 0x11323c6c1b90bda) (w 0x234053478f8796 0x1e4e356862c8f23 0x1e5e1a987958c42 0x8aa3ccc0ed0185)) (q (w 0x1e6e1df829d050e 0xa403a479d8556 0xac053479f80ee 0x1b423bdc05b0ef6) (w 0x1ba20e7c1d1039e 0x12f2368c6cb03be 0xb2c18547418e82 0x95c12e84bc8f43)))) (q (q (q (w 0x1e962dd867c8f47 0x1e9e37184870dc1 0x1ea636c83170dcd 0xae23d5c28f0909) (w 0x19723d6c2270452 0x3040d5465d8d72 0x1a7434441ab817a 0x1ebe35c86848d13)) (q (w 0x83a3d8c063014d 0x178a3d9c5730bf2 0x1d4c34245e38d5a 0x1d4e04080a68d0b) (w 0x1aba3dac6970a6d 0x16e634d85730b72 0x1ede0a78155038d 0x1e423dcc77f0d31))) (q (q (w 0x1a942d7479180c6 0x2ec00085d30f77 0x1efe19085348f7b 0x1a5a343c6ad0d0d) (w 0x1e4436d47c18f5e 0x1c3636e83a50e1a 0x16be2d885af0001 0x19e22d8c7190d5d)) (q (w 0x1f0e2ba87198efe 0x1b223e2c1cd0431 0x85a364c1810306 0x60c36b47c78402) (w 0xac411541838da6 0x16fe2df85f28f93 0xd9a2f9c4e90ae5 0x13c05347cb84e6)))))) (q (q (q (q (q (w 0x1efe0c387be8f9b 0x1aa23e7c035014d 0x16ec2f247d18bd6 0x17961fe87b48b77) (w 0xe723dac4e70b01 0x1f4e2c1858705da 0x132a3eac46d0b01 0x144c1e747d78262)) (q (w 0x148c1e747d98a2a 0x22c07d47db8a3e 0xe141c447dd814e 0x1f7e04683668713) (w 0x1f8604882d506cd 0xc223f1c2e90a19 0x1ed23f2c32700b2 0x16123dac4c508aa))) (q (q (w 0x2441b147e789ce 0x198e33f86628fd3 0x16ec32945ef8bde 0x16040ae850c8b77) (w 0x1ab432f47eb8b0e 0x1fb622a84b68cbf 0x18523f7c1190979 0x9a430186158d4a)) (q (w 0xdf43af42698446 0xeea3afc3bd0782 0x23436d47f18566 0xfec29b47f3814e) (w 0x1fde08c84a88feb 0x5ca3fcc1210dc5 0x115c2ba47fb818a 0x1ffe01c83648ffb)))) (q (q (q (w 0xc8c115480186be 0x200e187830b046e 0x1942402c4570951 0xabc3b648078d3a) (w 0x1db61bf822a855f 0x8aa404c3230779 0x1cf4185880b85ce 0xdf41de480d851a)) (q (w 0x12ec0768420901f 0xba41de4811896e 0xc8c194822a9027 0x205e19d822a902b) (w 0x13222f1c5e30c59 0x2341b0462d8f82 0x206640a830c8f83 0x143a40dc2e30455))) (q (q (w 0x5662a4854f02b2 0x10da40ec37d0ed9 0x139c2a447b58f6a 0x107a410c3fb103f) (w 0x107e2a4854d01e2 0x1da2411c297077d 0xa723b4c7ab022e 0x158c22547ab8566)) (q (w 0x209e07180d0904b 0x86a414c17d02f2 0x15d2415c21d02aa 0x180a2e0c5c10d52) (w 0x180e11180010f76 0x1ac021800d0016 0x1442005c0a900d2 0x8aa006c57d02ba))))) (q (q (q (q (w 0xa341de457d856e 0x8a41a387bb8782 0x44410c4347844a 0xefc12b83bc905b) (w 0x20c61748580905f 0x20ce36c83a90db5 0x60636981810d89 0x163422b83750ae9)) (q (w 0x20de15483b8906b 0x1a022ecc5d90da5 0x9cc14e48398c86 0x20f61c085849077) (w 0x20fe2a480f10a99 0x60c0b887710425 0x1dc636986d70dce 0x6ea420c5850dd1))) (q (q (w 0x4d40bc484383b6 0x165438e8534826b 0xed2422c4e90e3b 0x1e4c35d48478e3e) (w 0xdbc2ca83511093 0xf3a425c3a50b3e 0x5c2426c51d0a42 0xb0c09883530bc6)) (q (w 0x77c10745e3840e 0x1dbc107484f8b42 0xa4c24145a78b4e 0x8142d585948edf) (w 0xd442e0862a8b57 0xc1418182f08b83 0xd9c22481ca860b 0x49425c462b811e)))) (q (q (q (w 0x121c22b843690a3 0x215615e860290a7 0x8aa42bc5150a95 0x205a42cc33d066e) (w 0xad42be4817866a 0x12dc08a876e8afb 0x1c4c29b476f897a 0x1662389c3fd0642)) (q (w 0x154c2c0485b8abe 0x217e096872090bb 0xd52430c23d061d 0x190c345486386de) (w 0x14ca345c633098a 0x3bc00848658932 0x16d42fa861a81df 0x112a30dc00104d6))) (q (q (w 0x20e4320486788e6 0xedc10585749073 0xffc15284a490d3 0x1cbe397817090d7) (w 0x16f60b885bd0c4d 0x1b2a35fc6bf0b29 0x134365486d86e2 0x21c623686e890df)) (q (w 0x107c0a784710185 0x1b12439c54d107e 0x1b8a43ac33900a6 0x21c62d1859b10e2) (w 0x1c3e311870f0769 0x86243bc0e101a1 0x28c365487983f2 0x21f635d859490f7))))))) (q (q (q (q (q (q (w 0x21fe09f810f01f5 0xdc437481ef0d95 0xdbc420888186de 0x220e1b788469083) (w 0x1aea420c3691081 0x88a35dc6ab0d5a 0x76c43d460d8c1a 0x22162ad859890f7)) (q (w 0x1de432948878a3a 0x1bfc1fe83e10b2a 0x17c36247798dc6 0x14cc1ed81729113) (w 0xf84327853687b7 0x1b7c37186ff07fa 0x17e62fc85748c9f 0x2212445c29f076d))) (q (q (w 0x12bc2a4488d8a26 0xec43a4856e911f 0x139c28186e906de 0x1b5c0e886d49123) (w 0x136443f84529127 0x12c04d487f8ab6 0x1b540ed86cb0102 0x1acc2ba81cd038a)) (q (w 0xdbc1d886410c86 0x11b423886e9003e 0x21fc27184410572 0xeac3d48891110a) (w 0xa7c11484550ab6 0x21fe446823f053a 0x1b14023833700e5 0x2256369817f030e)))) (q (q (q (w 0x11c03980ef00e1 0x14dc188831b0d8a 0x61c29b40ef912a 0x3bc02b86c50636) (w 0x1a7c442851f0da6 0xff4252867d0cfe 0x1b743d586e30dfe 0xa7c44686e710fe)) (q (w 0x1b64419823f053a 0x1b6c36f8455110e 0x1adc38d83b08cfb 0x1b7419a88728e37) (w 0x189e32186268f57 0x1aee2ca86bb0ae9 0xda41ba886f05e1 0xba417683bc90df))) (q (q (w 0x156c3ef867c90e7 0x21fe07580c28cfb 0x1b1423884bd00ee 0x1efc371817f07f6) (w 0x1a6438a85350a62 0xa7c2b786ab0d5a 0x139c22a889106de 0x1ba417782e90a0a)) (q (w 0x1c1c25246ab8a06 0x1b8c37f83fd0e2a 0xa7c15986ad8dbe 0x115435586dd0776) (w 0x1b9c28f86d30dbe 0x147441986db0a26 0x1aae17682e909ce 0x1aac3d483bd0db9))))) (q (q (q (q (w 0x144c28e82e905da 0xdc01980a68d57 0x5fc10e81828e0f 0x1a5c25385370232) (w 0x79c36a488d8cee 0x1654448c6d7040e 0x138a2d5c6d30b56 0x2214355855b0e0e)) (q (w 0x17a2355c67d087e 0x61c39745e98c02 0x76c365470780a6 0x19f413986aa912b) (w 0x1aae0e886d68cfb 0x189244bc1db0371 0xec233fc2fb0cfe 0x226e25288999072))) (q (q (w 0x87244ec17f0439 0x49425e889f81e2 0x228e0e286d49143 0x190432186b30ae9) (w 0x229e28d8598914b 0x1b7233ec55b0cfa 0x1b8c20f85a9102e 0x1ba42cf87aa9153)) (q (w 0x137c1e588a908da 0x1b9c28984ff09ba 0x156c114867d10e2 0x8fe11f829c8cfb) (w 0x1c523d5c32b083d 0x147411f48718e46 0x8ac1478289110a 0x4fc07d48a98cfa)))) (q (q (q (w 0xf2c28d84e508a6 0x8ac14484771152 0x228a23bc55b0cfa 0x1b2a33ec1cd03a2) (w 0x73403c8093013e 0x22a604786d49147 0x153a455c3fd07c1 0x22b620b83f301c6)) (q (w 0x15ba303c6070445 0xfe238cc4a50e32 0x71a394c3f10e52 0x103c2a448af82ba) (w 0xa24147823e9163 0x22d6168822a9167 0x147428d84771166 0x98c11f4477910a))) (q (q (w 0x18bc1d88351053e 0x188c35c869d0c72 0x13f442e48b38c3e 0x22a610388a8916f) (w 0x22da45cc7350dad 0x16a437486dd0726 0x9bc11f48bb8b3a 0xd5245ec22b055e)) (q (w 0x139c2b948bf80f2 0x230e14f83be9183 0x1df617d877d0761 0xc1c187805f0695) (w 0x182e3058222918b 0x137427281530a21 0x62c055820e918f 0x19a608386689193)))))) (q (q (q (q (q (w 0x83a388c7110a61 0x36420648cb8306 0x1b12206c3e107ce 0x233e18588cd80b2) (w 0x204238dc71b0b29 0x84436b48d1856a 0x18ce321863291a7 0x21c637186ff10e1)) (q (w 0x1b7a3bcc7790dbd 0x232c36b487190e2 0x235615483b09197 0x165435b86b90c72) (w 0x236637186ff11af 0xacc40848db86de 0x237e10386d491bb 0x8121c2c38510b9))) (q (q (w 0x8fa470c7350276 0x228c2b948e38572 0x18bc35783b510c6 0x22aa451c36f0c7a) (w 0x22ae36f86e30dfe 0x1b5c0c1818b1111 0x14dc382820e9113 0x239604787348e0b)) (q (w 0xe9c392837d0db9 0x2172473c6d91066 0x1b7428188e9871e 0x23ae2cd85a50dd2) (w 0xdbc476c5810dd1 0x48c06148ef86d2 0x23ce42884b911e3 0x12aa47ac2630895)))) (q (q (q (w 0x3ba47bc119053e 0x1ae427186970066 0x16543bc86b70786 0x1b143c286d5040e) (w 0x1bfc36c86d30636 0x1b9c36f86e307fa 0x221428f851d0a26 0x5ac33f40ef8ab6)) (q (w 0x5ae455864f0ca6 0xf0c327c13f09c5 0x156c10386d502d6 0x147436c851f0da6) (w 0xf920b5c5130dce 0x194429b82fb02da 0x1ae434e86970c46 0x5ac2ca86b70d7a))) (q (q (w 0x1bfc36c86d301de 0x1b9c36f86e307fa 0x221428f851d0a26 0x1654424835281df) (w 0x1b54365820700fa 0x21bc1de87850722 0xc4418d82f50d8a 0x1ee03d809882d7)) (q (w 0x1ac23180210016 0x173c2e684ab094a 0x1a8c34e86010cf6 0x61c05485370d36) (w 0x13c0e680570d8a 0x1b2c04580a7038e 0x8614f83690722 0xdd4054801900f5))))) (q (q (q (q (w 0x21540e681e50d96 0xbe408c84630436 0x173c30f84ab094a 0x1a5c34e86b90cf6) (w 0x61c02985370d36 0x841de83370d8a 0xb9c1e04019853e 0xa5c2254021877e)) (q (w 0x8400c84d900d7 0x81410386d70daa 0x1b6428f86d30ab6 0x6628986e70a3a) (w 0x60c10e88f70041 0x19dc34b853702fe 0x642ca86b70d72 0x3bc117823102d6))) (q (q (w 0x147436c851f0da6 0x1bfc23b88e90dd2 0x144c37386e307fa 0x1c9200cc6df110a) (w 0x237400c407b86fa 0x11dc2ad807b0db6 0x193a00cc8850a26 0x22c0e5407b8ab6)) (q (w 0x1ec26c88e30892 0x147c36982070daa 0x156c442851d0452 0x1b743d488db0032) (w 0x221428e85130032 0x1b4c102889080f7 0x60c058870481df 0x21241aa40b18dae)))) (q (q (q (w 0x79c36a807d0b56 0x3bc47182630162 0xe640e683690d96 0x1ec374858310ba) (w 0x156c37186ff07fa 0x1b9c28f86df08ee 0x6436e87a90452 0x1ee442851d0a26)) (q (w 0x2c604181e5038d 0x1a8429b816907c5 0x71a0b4c5910caa 0x48c06181e10116) (w 0x5a41fd84b910a2 0x1b9c2ad83c309b2 0x1b5c28e85130f52 0x1b4c10386d5040a))) (q (q (w 0x3c410b416b8a3e 0x4e40618851024a 0x113427180f9037e 0x81c36b86d502d6) (w 0x147c369855b040a 0x1a401f82f08273 0x1b141a4818700a6 0x1b2c1cf80af0f0a)) (q (w 0x8a437386d90162 0x12e201fc6dd0f52 0x14dc08c806987f6 0x1b5c0c180b90426) (w 0x1b2c079884282d7 0x1e414b808108a2 0x190c2f8804f014e 0x6fe14f83b10c82)))))))) (q (q (q (q (q (q (q (w 0x440ad805700dd 0x86409181250186 0x5fc0c386c5043a 0x6fc17d83d90a6e) (w 0x1b4c26c803f0daa 0x18042e68569069a 0x18e435c861f0c8a 0x4e40b586c10b2a)) (q (w 0x190432185fd0d42 0x1b6414f836f0762 0x1ec408855b0dbe 0x6436e851d0f52) (w 0x221428f85130dce 0x20442ad806b08ee 0x1ec23b88850a26 0x2144092889e807f))) (q (q (w 0x5ac0fb81f30186 0x190432185fd0d42 0x217407783690762 0xa7c01f86e90b06) (w 0x11dc2ad807b1022 0x1b743d486e70a3e 0x221428e85130032 0x8fc14f871a807f)) (q (w 0x22a4392827306d2 0x1b4c2ad86ff0f96 0x6436e87a90a3e 0x1b6c442851d0a26) (w 0x22a43e5407b807e 0x18ac42186d48273 0x1e432086430be2 0xec436580f309b2)))) (q (q (q (w 0xe1c228844b06ce 0x1ba4392827306d2 0x204414f8139070a 0x1ea401f86db00f6) (w 0x11dc2ad80190dba 0x147428f86d30a26 0xe4c42e4019910a 0x1ee2be8810807f)) (q (w 0x4e6442851d1179 0x5a446d41bf8032 0x160432086e90c86 0xa7c14683c30762) (w 0x23bc137823f0896 0x5a636f86e307fa 0xd7c1c2c28d047d 0x5a60b486db04e2))) (q (q (w 0x1ea40b482ad1021 0x6411581bf0dba 0x147c36984770ab6 0x221428986e70a3a) (w 0x1c3447388bc8033 0x6443988bc82d3 0x22142ad851d02d2 0xbb445186e8837f)) (q (w 0x8ac36d850305de 0x1a6c34e826f04e6 0xe7e13184e70e2a 0x14d41fd88f30305) (w 0x228c34e869b0a62 0xbb437482730db6 0x8ac282850305de 0xe7c3718811050a))))) (q (q (q (q (w 0x98c0df86dd0f52 0x6427384cd0896 0x1b9c28f86df08ee 0x221428e81690a26) (w 0x1ec36e40198ab6 0x168c2d288eb0dc6 0x221428986e70032 0xfec298401988ee)) (q (w 0x5a611e830680f7 0x662ad88a70031 0x1b5a0dfc40f096d 0x22a4369819711ca) (w 0x22ec2d186e6873f 0x112614f86fc87b3 0x1e3a104c2090ff1 0xbb400644cd8ab6))) (q (q (w 0x136628a88b0801b 0x1c52282c52110c1 0x16943df45ab8b46 0x17c62ab883c8b9f) (w 0x1cca2fec3a510c5 0x16a441b461f8b52 0x190628a88ac8c47 0x18aa321c4890df9)) (q (w 0xe94441462b8ac6 0xe9e1d3877c8c9f 0x1e72328c5a91135 0x16943894653844a) (w 0xe961d288a28cab 0x22d9c5b30001 0x174c05d40018b6a 0x174e2ea80ba8b6b)))) (q (q (q (w 0x88a05dc5d70175 0x182411145d58c0a 0x175e338848c8447 0x1232302c6750919) (w 0x1b0c2ca448d8cde 0x172e30085ca8b2b 0x17422e6c6010b99 0x1a9432345d18c02)) (q (w 0x1826352860e8c03 0x1922246c6a50919 0x1a9c30b460f8d4e 0x174e35385d28c2f) (w 0x192a2eac6a70ba9 0x1a5430346478d2a 0x88e33982228c0f 0x182a2d9c6370b65))) (q (q (w 0x17d42e1460b8c6e 0x17162fa85c48b87 0x22edc5f50bb5 0x158439240018bea) (w 0x18de2d186428beb 0x178a321c59f0c9d 0x167c1d245e38752 0xb8c17083bc874b)) (q (w 0x192e00c822b0c93 0x4e2327c22d0539 0x229a09cc64b0452 0x4e609c864b8ab6) (w 0x115422b803f0dd1 0x1b8424583fd094a 0x115c3e1403f8272 0x19be09c86e1007e)))))) (q (q (q (q (q (w 0xa7c33782b30dc5 0xe4436581db0782 0x1b4a337c36905ce 0x19c636a8207027a) (w 0x12f2339c8c3007d 0x120c08a80bd0842 0xacc33fc8110ceb 0x1afc3d286730dc6)) (q (w 0x122c373866f0ce2 0x1ba409c86e10456 0x19ce36f88330daa 0x1a5636b81970da5) (w 0x1a76470869b840e 0x1b2c352c07d112d 0x17b415983bb0722 0x107c2a6869d10fa))) (q (q (w 0x122c4198673066a 0x1b8436d822b0dbe 0x1b54374812b0272 0x81c03386d28ce7) (w 0xc8c019830a8d3b 0x154c270822b0ce6 0x4e41e684dd0abe 0x76c3c681708ce7)) (q (w 0x1b64365805300fa 0xcc178830b0722 0x5fc36986c5005a 0xcd42a68197034e) (w 0x166c2d086e70dae 0x1ba436a86730b1e 0x13842a9855f0256 0x1b6c11583cd09ba)))) (q (q (q (w 0xbc611588730272 0x1ba4339c5530b31 0x192417846a78b36 0x15742cc42f18456) (w 0x19c2178c2f10c93 0xf3426e84e10abe 0xe405346718272 0x19c633886b7806a)) (q (w 0xad435cc03f0dc5 0xe541df86bd853e 0x1e942f686a50d96 0x122c41986bf10fa) (w 0x1b0609c86e10db6 0xc0c361c037014d 0x1eec11482ab0f36 0x4ac37486d50d82))) (q (q (w 0x137427085530abe 0x19c409c82f1079a 0xda41df46c18dbe 0xd4c03e86ca8dfb) (w 0x1af41df8369072a 0x1afc39687a50c66 0x1b9c09c86e10916 0xb5c41946bd8576)) (q (w 0x16642af86d50d7a 0xbc436f86e70d82 0x1d9a35ec6710db6 0x17b435286cb072a) (w 0xcac419848b10fa 0x4ac37486d50f76 0x137427085530abe 0x1b6c17883cd0dbe))))) (q (q (q (q (w 0x1af433881390dc2 0x1c163dd82f08d83 0xbe402988290da5 0xd401d872d0c4e) (w 0xcfc36c88330d8a 0xaec38283110656 0x1b7c24586bd0d82 0xcfe33881390dc2)) (q (w 0x48c10c81510401 0xe543b784bb0a8e 0x1eec1df82b50526 0x1b8c37386d7056a) (w 0x1ba42ce859b0b42 0x137427085530abe 0xbc41e6833f0d6e 0x86436b433f8272))) (q (q (w 0x1ee42d546718e6a 0x21c40ed88350d6f 0xe543b786cb0dc6 0x1b8415586e90dbe) (w 0x108433882ab077e 0x1cdc36a80bf02ba 0x16642a9855f0a22 0x8a437387050622)) (q (w 0x139c09c86db05e2 0x21dc0bb4421867e 0x81c36b86d3043a 0x15ca338c6d50e6a) (w 0x1d9c1b48395112a 0x20cc33887170d52 0x1b54382832b0a8a 0x1ba42cc855f09a6)))) (q (q (q (w 0x1b7c245842109fa 0x139c09c86e105e2 0x209c0be4421867e 0x6d60da843a89a7) (w 0x1ba4371847911a1 0xbc4373859b0b46 0x1eec2a2875c8ce3 0x1ba42d086d7072a)) (q (w 0x1b8c15a885b077e 0x140427e86e90b3a 0xcfc21082f10ce2 0x16f417c42f18c92) (w 0x14d43bb82f8867f 0x1516136823e8843 0xa3c15a83d90dc5 0xa7c15986b8856b))) (q (q (w 0x1b522dec5130dce 0x138c3378671827e 0xe3c17182ed0dd2 0x1b9c2cb86df079a) (w 0x4e4178822b0a26 0x1b4c10386708cdf 0xb8417484e30a3e 0x165c09c83cd077a)) (q (w 0x19c6337822b05e2 0x138c362812b0e0d 0x16f41dd82e1066e 0x19c438b86771026) (w 0x1b7c24583cd0cde 0x1b6428f86d30b2e 0x20cc11585130dce 0x4e437082f10a3a))))))) (q (q (q (q (q (q (w 0x19be15980208b7b 0x1b9c2de85a30dc6 0x16f611582f10a26 0x4ac34185e902e1) (w 0x138c01f8053030e 0x1d7c19b82e90d8a 0x1b7c14f82b30dc6 0x1b4c2cb8139079a)) (q (w 0x1b9c28e86d90a3e 0x22a401082cd0a26 0xdf42cb82cd06c6 0x147c36985bd0456) (w 0xdc271403f85e2 0x166c37485030ce3 0xb341be8363007e 0x4e41e6822b0b7a))) (q (q (w 0xbc428986e70b2e 0xfc1438384807f 0xfc3b382f10a3a 0x1ba42cd86e6807f) (w 0xa72178c50309fe 0x229c01f438584ea 0x12f408a84828b7b 0x198c35f46b9896e)) (q (w 0x1b8437187a710a6 0x161408b84808d7b 0xb2441946c191d2 0x4842544705859a) (w 0x1d6c1aa4707853e 0x76c1ba807d0aea 0x1c5627f84d88e27 0x2a38dc0610ea5)))) (q (q (q (w 0x1b1442a831b00a2 0x1b9c0bf8195080a 0xfec08c8549043a 0x1b4c14f84a50952) (w 0x80c10383c10dae 0x1d643d2835310fa 0x1aa4358877f0b9a 0x1e9c22b85750d6a)) (q (w 0x1b6403e81db0dc6 0x99c132851b02d2 0xbb41b4874b0dc2 0xe4436586e905c6) (w 0x115c3a586e28017 0xe44365800b0e26 0x2e1de86e90dc2 0x10420384050e41))) (q (q (w 0x26404b84a50036 0x1ad435885d10f4a 0xdd403e80a90aea 0x1c6c369401b83b6) (w 0x1062af86d5040e 0x1b2c38982650035 0x1b541df829f0082 0x1b9c2ae86db0abe)) (q (w 0x1b8437184570f4e 0x6e2a986e90272 0x18340e683730ae9 0x46408d85b70436) (w 0x12942548407080a 0x1061df829f0e0e 0x1c5c3bf86770e72 0x1e9c22b801b10fa))))) (q (q (q (q (w 0x1ba409c86e10dc6 0x1b6c2af86d50aa6 0xefa00dc6e70aba 0x1b1400d80998566) (w 0x2c1738337102e 0x8ac16d803f0272 0x1b6c2af86d50aa6 0x5a2005c5bd0aba)) (q (w 0x2c38288330646 0xfc28d85bd0aba 0xf0c394400b8456 0x1b4435d401b845a) (w 0x2a62b48369072a 0x214a08dc5f90421 0xa404e43738786 0x7342ba409d814e))) (q (q (w 0x5fc3bf82190b9b 0x1b4c029872f10fa 0x3f209dc12b0276 0x17e60e381cb03c6) (w 0x213a1b9c66306e5 0x98c3b140ab8156 0x68c0ce88f08cc7 0xfda382c2190436)) (q (w 0x1c72062c3fb018a 0x1e41ab471b830e 0x5ec07280108e4b 0xd1c02d877b032a) (w 0xa3401f851b0cc6 0x19c02d83468e5f 0x5fc3fa876e8e67 0x18bc0bc86e30e06)))) (q (q (q (w 0x1c4c1aa813d08ae 0xe54146872f0d96 0x1ba409c86e106d2 0x1cd436b86e70aa6) (w 0x29c03c87bb0622 0x1b5410386d30e66 0x157c01f851b0016 0x1cbe00587670b7a)) (q (w 0x1b8c3d384570d75 0xd403746bb8dc2 0x8040a8815b09c2 0x48c00682150022) (w 0x12ec382841307d2 0xd1c14e86bb0ede 0x4e401f851b0cc6 0xa1c14983690e5e))) (q (q (w 0xe5436581db051a 0x1ba42af86d50016 0x21f210ac5bd0aa6 0x1e4c2df81bb0856) (w 0x1c4e38983550c6a 0x1cbc09c86e1042a 0x1b2c0ed807d06d2 0x1ba42af86d5072a)) (q (w 0x8562de800b0aa6 0x2a42f6842f0375 0xe5436581db10fa 0x15d43e881ba8153) (w 0xda40548429086a 0xe5436581db00fa 0x76c03e83690e26 0x1b5a054c3950d96)))))) (q (q (q (q (q (w 0x1b8400580a9042a 0x1b542a986e90272 0x2a639785bd0abe 0xefc10ac2ab0015) (w 0x1840bc40a98152 0x65c09ec13d086b 0x1cd410386d70da6 0x1dba389c6d50a36)) (q (w 0x76c35d872f881e 0xefc1b483950d96 0x46408d47338dd2 0x103c25b84bd08aa) (w 0x1d7e22b86e28237 0x2a438982150e65 0x16f42a9855f0daa 0x2a6005803f0272))) (q (q (w 0x2a436d855d0b79 0x74404486d48153 0x226427820f0d96 0x229a10ac0850d95) (w 0xb5c18745bd8aba 0x20cc11e80630e27 0xb641af47338a36 0x1ccc1bf855d04da)) (q (w 0x2e01f800b0152 0x166c37187150dcd 0xb9c1c786e90b3a 0x1b0423f83d88153) (w 0x2a417881390dc6 0x2a601f800b0456 0x1b9a178c3350e29 0x146c05482f10d4e)))) (q (q (q (w 0x2a601f800b0456 0x166c37182f10dcd 0x154c05442f18b3a 0x2c11582f10dd2) (w 0x1cbc37340a9807e 0xf6437486e30b36 0xfc09c82930726 0xefc00580a9056a)) (q (w 0x2e00580a9056a 0xfe26286850add 0x1b841e7876900d5 0xa7c37f871908ae) (w 0x1ba437183690016 0x15ca054c22b071e 0x112436886790efe 0x1b8c1fe80a90dae))) (q (q (w 0x13a41c883690dfe 0x8ac1c786e90dca 0x1b9c159800b0dbe 0x4e622a856e8153) (w 0x8aa15ac5ff041d 0x1d6c1a942f18042 0xd4c3ca82f887b3 0x2a605482f088ff)) (q (w 0x3a409487850355 0x76c10c821b0daa 0x1b2c1b48573039a 0x13a405485990a46) (w 0xe3c1c886e70dd2 0xbc600586e50456 0x4ac36a806b0bf1 0x132403c807d0786))))) (q (q (q (q (w 0x1d643d78353098a 0xda43b482f10d52 0x148436c82c30d96 0x1b9c37484e90b32) (w 0x1b6c054838f0722 0x2c372822b06fa 0x1c0c432820c85e3 0x1aa435785ff0e2e)) (q (w 0x1b4410285730d6a 0x148c17886d70306 0x13a41c883690b32 0x1ba400586e50dce) (w 0x1b8c054822b071e 0x8b402782fc85e3 0xf0c3948685814e 0xb0c1a984c500f2))) (q (q (w 0x8ac17880208d4f 0x20cc290816885e3 0x108602984208d83 0x2a4360866f05e1) (w 0x8ac1be82e305ce 0x42c04581c88153 0x86410d81a50252 0x1b8422b8575039a)) (q (w 0x1b8c10386d500d6 0xcc2fc42f18da6 0x1f436a80a70e67 0x1e4c1a9806b00f2) (w 0x1ba43b482f110fa 0x145c36c82c30a32 0x1aa178c6e50db6 0x8142ba86bb08aa)))) (q (q (q (w 0x1ba417886d70da2 0x1cca178c5190d96 0x1b543b480a700d6 0x81410380790dae) (w 0x1aa43ac871706a6 0x1464369836905e2 0x1b6c28b86d90586 0x107c37f80210dca)) (q (w 0xe3c17682e7079e 0x2c115837d0722 0x14542cc42f18152 0xbc605482f10e67) (w 0x20cc36085170f55 0xb8c1be82e705e2 0x2a6054822b05da 0x67e0cf81a50185))) (q (q (w 0x2a6115866f0151 0x14cc36b81191139 0x1e9438187350956 0x1aa435886af0e2e) (w 0x158c36a81db0ae6 0xff438c84570dc2 0x1b8c27486df0dfe 0x1f41ec857285e3)) (q (w 0x1ebc35343d983b6 0x1a9e35487750eb2 0x158c37084570ade 0x165c16183d90daa) (w 0xf6637186e709d2 0xbc41ec81690db1 0x1b9c2cb8369053e 0x1b52178c00b0dca))))))))) (q (q (q (q (q (q (q (q (w 0x76c22b86e10ac6 0xf021ecc5730ade 0x61c29942f185e2 0x19c1fe86c50da6) (w 0x1b0440186df00ba 0x1abc38182f11066 0xb9c1b486e307b2 0x1b6c1c886cb05c6)) (q (w 0x13a4054859706fa 0x1ba400586e50dce 0x1d2a178c22b071e 0xbc6178822b05ce) (w 0x9a34ec69d0da9 0x1cd434d40278232 0x83434a469b8daa 0x21f435284950262))) (q (q (w 0x16fc35485750d36 0x18d43c987590bfe 0x1b540ed807d06a6 0x86a24ac2c302fe) (w 0x7340ef86d7004e 0xd4c2ba8093012a 0x19e42e587590efe 0xa7c25286830cee)) (q (w 0x1e9c1e0845706d2 0x1b8c24a85630dc2 0xb0c36586e906d2 0xe441c786d90e96) (w 0x2c372837d0db6 0xbc42a483fb0a9a 0xb9c054859705da 0x130c1a940278456)))) (q (q (q (w 0x1e4c049c5730d4a 0x1c5c43e86a90bda 0x107a04ac07d03b6 0x12ea1c7c59702d2) (w 0x1d2c1c7449588e2 0xbb417882e3004e 0x9e11582e70152 0x9c360874b083d)) (q (w 0xbb4054859705e2 0x8ac173837d05c6 0x2a622a87f6804f 0xdd40ef86a70ae5) (w 0x18da178c6e709d2 0x15cc36f86b10f4a 0x1b8c1ba81df05e2 0xbc637384e90dae))) (q (q (w 0x20c1c7c061014d 0x172e36b8735040a 0x114c31bc10f0909 0x9c1de46838896) (w 0x1a9e02982f88d2b 0x1b0627484570d59 0x132417c812b0e61 0x1a1c313817f0da6)) (q (w 0x21f439688450e36 0x2cc109471989d2 0x14d435185ff0242 0x1a8e36b818b09d2) (w 0x1c1e38b86770e0d 0x1b82210c1870841 0x1f6c356845700d6 0x1da421086d30a46))))) (q (q (q (q (w 0xa7c371856909d2 0x98c3ee845280d7 0x1d6417c8357009e 0xff425286770eea) (w 0x1b2c36a86df00fa 0x79c22a85230fb6 0x160424080ef03f2 0x1ac374876b0b0a)) (q (w 0x164414f82c30dc6 0x1a7c3d2844880d7 0x148c36f83fd0a6e 0x1ac36b818b040a) (w 0x1b4a035c6e30b22 0x3be21088710a46 0x5c08080510f79 0x6ec1ab82f9080e))) (q (q (w 0x1e4c31384a9094a 0x21f439686770bda 0x4c419f41bb8e2e 0x148c369818700a6) (w 0x1b5403e81bb0dfe 0x1b8c0fc81e70d96 0x3bc27486e909da 0x8320ddc1cd0586)) (q (w 0x14c09082f90e02 0x1bfc0c585230da6 0x11540dd87070dae 0x1ba42c28581039a) (w 0xa7c03580ef09d2 0x1b9c01385990042 0x1b1417483110dc6 0xc8c36c82c3066e)))) (q (q (q (w 0x2c372822b0d2a 0x3be2dc853480d7 0x196a0ddc4e70989 0x19bc11542058c16) (w 0x148c2cc406b80d6 0xbdc1ee84c4841b 0x112636086e2867f 0xd8a2dcc0310615)) (q (w 0xb1c2f6c30b0062 0x1ab610686d28cdf 0x1b0627488710e36 0x1a54170882306bd) (w 0x9c115806b0db6 0x108c076889e80d7 0x1c0604683628847 0xef419182e11066))) (q (q (w 0x1ae013822b00d6 0x17dc2aa87a70e2d 0x30a383c2130dd2 0x48c092871b83e2) (w 0x1c82398c21d0432 0x1043adc46508c6 0x14c40c4818d080a 0x19dc34b86a90a6a)) (q (w 0x1061df82b30dc6 0x5e40be819301a1 0x13c1e1812b0e52 0xbe426284c9045a) (w 0x1043ba87af05ee 0xb6c27484210da6 0x1b1418885970dce 0xc8c36c82c3066e)))))) (q (q (q (q (q (w 0x2c372822b0d2a 0x9c03583bf0566 0x46425540418b22 0x6260bf852d043a) (w 0x87410c81110251 0x1b7c14c8728831b 0x1da637186e707fa 0x19dc34b81890a6d)) (q (w 0x1b7c117860c8313 0x99c13287290002 0xbe41ab822d00a2 0x1463ba875905ee) (w 0x62634b81890a61 0xbe41abc0790f99 0x1da40c4877500a2 0x1ba42aa86e107a2))) (q (q (w 0x165c37382db0082 0xa7c19b86c50622 0x1a5419186d90586 0x1b8c00586e50456) (w 0x9c03583bf0566 0xbc437440418b22 0x172c39a86cb0ab2 0x2c37280410dae)) (q (w 0x1a5419186d90b2e 0xefc159829f0456 0x1ca2020c02700d6 0x155436f822d07a2) (w 0x179c37483fd05ee 0x1c5c3b287190312 0x1b8c2cb86e50dce 0x5fc3e2857080a3)))) (q (q (q (w 0x1aa429885350922 0x6c26242f18d2e 0xbc43ba87af05ee 0x1bfc2aa86e909d2) (w 0x1b9437380510f4e 0x1c1a00dc6e30b2e 0x1a8c090818b0166 0x1b8c020801b0dae)) (q (w 0x1b9437382c30566 0xc8c36c83110016 0x8ac34a83370d8a 0x9c03583bf053e) (w 0x10614a87c08037 0x1ba415984490e52 0x15842ab86e107a2 0xa7c00d86db00a3))) (q (q (w 0x1b943738027077e 0xc4403585970016 0x6e115869505c2 0xb8414f80511065) (w 0xef41df83110646 0x9c115800b0dca 0x6c03585970dce 0x48c0f1821a8037)) (q (w 0x14625a821c804f 0x1a52035c4570949 0x6e115801b066a 0x161423a81550185) (w 0x141c41f854d0b02 0xcd6283858085e3 0x24a19bc2730d05 0x23b2049c37500fa))))) (q (q (q (q (w 0xd42224c4e709d2 0x46410d45718d16 0x29401580a08b97 0x1a2e3e286d68d07) (w 0xc1a34ac6c10d89 0x40c23546a38576 0x161a360c43d086e 0x1022383c3691102)) (q (w 0x174185440981be 0x1da626282bb0e33 0x8743b5c1a30185 0x1b5c10d81f703e6) (w 0x1dde25580b90232 0xd423bdc2bb06a1 0xf2c15d844b04c6 0x1f5c36a477d8032))) (q (q (w 0x1e3e17388308f1b 0x2dc36247958fd6 0x1eae22b856e8f3b 0x1efe1868035060d) (w 0x2e43e1c7050dad 0x15cc08484668f97 0x10441f844678ade 0x20423e6c23b0a42)) (q (w 0xfec3f647d18a42 0xd4a3ebc5310ade 0x1d4438c80790576 0x1f6e2b185988ea3) (w 0xfc202fc05f019d 0xfc23eec55507a2 0x17418647f58476 0x1fe61e587cc8fef)))) (q (q (q (w 0x200e129824f096d 0x204e25d82590971 0x1b5a413c7f908ed 0x2e436b48298426) (w 0x146c1e588c69063 0xf2c22548358ab6 0x14dc0a584f8906f 0x140c16484dc907b)) (q (w 0x14c2421c51d0aa6 0x10ec370483d907a 0x32a21dc45508da 0xb1417b40cb82da) (w 0x64120822282db 0xbdc0b682bb0c3a 0xb3400c416d8dca 0x2141b142c58456))) (q (q (w 0x14c420485348c3b 0x86435581328813 0x50c0e6817f02ce 0x1aae38d82188287) (w 0x19662ea86590811 0x5e2424c1fb0185 0x4ac0b386d30a46 0x213e0bf804f0992)) (q (w 0x214e23782710895 0x19ba42dc5610b31 0x11b43ea87eb05d2 0x1c6c382466f8ac2) (w 0x60c10e81250246 0x1f0a42ec17f0a4a 0x19a23e1c1cd03a2 0xa0e25284ab0506))))))) (q (q (q (q (q (q (w 0x87c204466987fa 0x213c17c440988ce 0x15cc3a483b4909f 0x20d411380188e93) (w 0x182c3358466906b 0x218e3e583b690c3 0xc341fb80e100bd 0xe2411d84111026)) (q (w 0x8ee23685210cde 0x161c0e0810d01f5 0x1f920e0c55706c6 0x7060e083891006) (w 0x70416383590fd5 0xf3c225844d04e2 0x7062ab846d0476 0xbe211dc4e90f55))) (q (q (w 0x2bc2d34271809e 0x79c36586d70306 0x161c22481cd03de 0x43c11284848cdf) (w 0xf2c41b845308ee 0x11a4110883c890b 0x52c2db866d0d26 0x16ac29b810701b6)) (q (w 0x18f43d287030956 0xff41d886510c7e 0x95c12e8744820f 0x1b4c0c381708297) (w 0x1a44381883c8443 0xdac334860b0cf6 0x41e1fe810706da 0xefa234c03702f1)))) (q (q (q (w 0x1dd413845ab8afa 0x6cc2b94271814e 0x1e4c3bf84c906a6 0x19463b2887d0d12) (w 0x1dea349c3f10dbd 0x156c242883504c6 0x6d60da8354890b 0x1a523bdc3690b55)) (q (w 0x1ba41e08311067a 0x1b2c36888c88d2b 0x86c08580fc8f57 0x115c0e6813b038a) (w 0x157c37186e10d76 0x1c2e28d870a8277 0x7223f2c6010791 0x16aa41ac1e301f2))) (q (q (w 0x93c3df48099012 0x89420886b8849f 0x1dfc38187d6906f 0x21961e384c48faf) (w 0x19ca0f6c1ed0185 0xe1c115486f8a3a 0xa4c31b43878716 0x215a1c5c44b08a6)) (q (w 0x83c2b9817f09ce 0x191431d85ff0efe 0x103c08d829f076e 0x18de3d886d88237) (w 0x1e7a439c8790d95 0x8142054881834e 0x9341bb8379040b 0x12a41db83b901ba))))) (q (q (q (q (w 0x1cb43d28757094a 0x15ac21b440b8d7e 0xd9415d8263098a 0xdec365808506c6) (w 0x76c45283b68ad7 0x98c3da488386f6 0x155c1b183650576 0x224606783f28f6b)) (q (w 0x1e2a44ac78b0db5 0x69c36248978a2a 0x18c185489b8dae 0x228e23688f4913f) (w 0x112a452c1a70dad 0x158442948a988de 0xcbc192822a90a7 0x22b617a84c49157))) (q (q (w 0x1fd628a84150fe9 0x22c61bb83130761 0x22ee1a083390455 0x56245ec1a70439) (w 0x103c28a84d905da 0x5fc0cf88289187 0xb9c14686f89193 0x89c20c81588df3)) (q (w 0x236e07480c291a3 0x153a46ec1a90185 0xb5418348e1834e 0x93406e820491c7) (w 0x1d5206ec4a50952 0x6442a5420583a2 0x9640ac48e58a12 0x48410248e7844e)))) (q (q (q (w 0x208425248e98dae 0x1dfc31f87a50ade 0x57428748218c76 0xd4c15d85b891d7) (w 0x11d40fe85868b73 0xf1c0dd48ed8aaa 0x161441f884891e3 0x23ce28480c29093)) (q (w 0x6a3cec79d0dad 0x1c1a47ac2270452 0x7f406147078ab2 0x3dc00041fb83f6) (w 0xdac383860d0daa 0x10dc22a843d06da 0x6460c880c283fb 0x1b2a47bc5550b31))) (q (q (w 0x23b61b4837111da 0xec247cc1fb0b11 0x190444848fb8c76 0x46e0e8811a9123) (w 0x1b2a41bc257106d 0xda41b8858503f6 0x23fe23e80c291fb 0x144c26e88a70799)) (q (w 0x240e0fa871a9203 0x1b5c18c80b70771 0x24160cd81970d8a 0xec42b7829f0fd9) (w 0x1fb61b786390d52 0x30c0cf81a10f39 0x207e40f856e8f3b 0x12dc25e847111b5)))))) (q (q (q (q (q (w 0x7be0f7839c91b7 0x1b520f6c15503d9 0x236c35c490783b6 0x193e131864e9213) (w 0x242e161884b05ee 0xccc486c0b50d89 0xec414f890b0db2 0x1c5c39686390c4e)) (q (w 0x1b94487c3110c86 0x244e08580fa9223 0x11bc25d8825089e 0x9bc3b183cf0dfe) (w 0x24e0ed8092922b 0x158c36a818d11d1 0x2d42ff85990dc6 0xec437f8645082e))) (q (q (w 0x1b1448a829f055a 0x151c18888ab0666 0x13bc2ea48e99222 0xa8411a856f0c22) (w 0x245e12184890926 0x1d6417b864f06a1 0x1cc4371464f8eea 0x2bc15486d70d96)) (q (w 0xed41d885470172 0x1b64161864f0c72 0x6cc09949198622 0xf7436284cb00a6) (w 0x15d411a833909e2 0x184c2ef822b0ade 0x16cc13b821f04f6 0x1c00a861b0002)))) (q (q (q (w 0xbdc17c835106a6 0x1dd43ac87af0efe 0x4ce1d886390c76 0x1b641618919053e) (w 0x1b94188891111d2 0x1b6a2d9c42504ba 0x1ba42d985df90b6 0x18dc04186ca8b67)) (q (w 0x1ba42b38643015a 0x1b142cc82f30db6 0x190e2d983110666 0x18cc17c835706a5) (w 0xb0c1abc72d0c4e 0xc4432186d911d3 0x1b7a321c6db0dca 0x1b8424587a7081e))) (q (q (w 0x2b410a86369223 0xccc3628847042b 0x1b7248cc31105e6 0x1a2c35d491b921a) (w 0x8ac2a2840f0172 0x9742a3891b0672 0x18e41d8829f108e 0xc4436e89110e2e)) (q (w 0x16cc48886431232 0x242a2d9c6e90dba 0x18e431383b1053e 0x272321c7170e5a) (w 0x1b5404986cb0102 0x1d643bf87330ac6 0x191431c863b0b7e 0xab414883b10dfe))))) (q (q (q (q (w 0x22ac48a829f0df2 0xa46372890f0622 0xce425b846f0455 0xaa436286e30682) (w 0x18e41da83b1016a 0xb0c345c3110c9e 0xa7c12b81329217 0xa4436c82c31216)) (q (w 0x10943728311121e 0x8f41f841338bbe 0x152c47582188523 0xce405c86d7034e) (w 0x211c485c0b50d8a 0x5c134490f8622 0x38c23e879c84d3 0xa7c2a584b70d72))) (q (q (w 0x1fb41da83b109ce 0xbdc2f387750c7a 0x1f0248cc6e90586 0x12dc3b786b90512) (w 0x1f0437c80408f83 0x18e43ba82f70576 0x242c1168311076a 0xfcc11689190db6)) (q (w 0xa4436c86e50622 0x122c36f83d107e2 0x4cc48787a70dc2 0x10636e85b30dd2) (w 0x22cc115887505f1 0x1b843458257055a 0xb0c321848b0dfe 0x4ce36c86df0622)))) (q (q (q (w 0xd0419c85450455 0x2d41d886c5053e 0xc4438b88470c72 0xa74128823e8b67) (w 0x1a2e17085f48c87 0x190c12b86f90456 0x1bfc370885304e6 0x4cc36d85b30916)) (q (w 0x1f6429e86df0da6 0x10428a85190a2e 0x10637286dd0dd2 0x2dc05688730dad) (w 0x11cc37c85808267 0x211c48889150aaa 0x1b742a385410266 0x1b1445580410622))) (q (q (w 0x1e1c3d341338666 0x1e1e05a884711ee 0x1e1c15688f70f4d 0x1b1409980b5108e) (w 0xc4436e88ab0666 0x23dc48841338082 0x1b1423c88ba8f0f 0x23dc3d380b5096e)) (q (w 0xc443278639076a 0x1f5437f48538f0e 0x8ac11a82e907a6 0x155430d8277043e) (w 0x122c3494873884a 0x184c43986e107a2 0x8b400380150002 0xbdc17c835106a6)))))))) (q (q (q (q (q (q (q (w 0xec431c87750eb2 0x214c14f82570df2 0x1b6416183570f0e 0xc4437286dd0266) (w 0x9b440041338082 0x1e1e24586de8d27 0x4ce02081331129 0x1b843a286f90fa9)) (q (w 0x214e36f848b0dfe 0x214c47485b30db5 0x145c29d853d0db2 0x10409985970a2a) (w 0x10618886e50dba 0x186c309821f0469 0x1c00a81338002 0xbe417b835106a6))) (q (q (w 0x18e43ba8759043f 0xaec3ef453b8762 0xa7411682f70a7b 0x186e0e688c08b67) (w 0x8dc11580630f41 0xaec44f47a1853a 0xf141f047df86a2 0x1d8c429c22d0dbe)) (q (w 0x214c1834873853a 0x212c429c2bb02d2 0x1d4a425c87304c6 0x25443ac6cb00c6) (w 0x22562b186d5012b 0xfec42586e10b32 0x212e3728765100e 0xfe444fc065019d)))) (q (q (q (w 0x22ce11e8417061a 0x67c061850b0a99 0x2e410248c18246 0x18d42ff88c10dae) (w 0x12ec11581190fbe 0x22cc37f88d10836 0x1e8413184470886 0x245437485630daa)) (q (w 0x1ba442585991222 0x115c44a86e09097 0x115425b86e30b32 0x1b9438b86a90ade) (w 0x1ba4425854909ce 0x225448486fe912b 0x142c172822902d2 0x212c2a4854f02b2))) (q (q (w 0x8ac283841e8a17 0xf3c225847308da 0x155414e8763046e 0xbc61cc82f0883f) (w 0x21cc131885306a1 0x30c07f85b69097 0x1b4c1ff81990c1a 0x12dc09781310dc6)) (q (w 0xfec2ac85770daa 0xb0413b85990a12 0x1314263822b01b2 0xf14116823707ce) (w 0x139c28386df0f7e 0xfec2a4854f0522 0x23dc37083d11096 0x201c39686330a16))))) (q (q (q (q (w 0x4be37287650d12 0x1b7a064c0c90da5 0xf44488848b0522 0x4bc47b81998dc2) (w 0x2384418412f8a16 0x18cc17987508583 0xedc05a86c50e5a 0x4bc14f87170c72)) (q (w 0x219a285c6dd0082 0x93c3df822b052a 0x17c1fc45778aaa 0x8f41488417061a) (w 0xb061fd82c080bf 0xc1a429c23d0f7d 0xab411582990596 0x93c42986ff10cf))) (q (q (w 0x142c02086dd025e 0x93e47b86e8825f 0x142e3c0861504d5 0x185603c86850539) (w 0x139c2a681a71061 0x2256374856f0d0b 0x2252459c3cf0895 0x9ec13c83b711ee)) (q (w 0x242600a84250a16 0xfec207806b0dc5 0x153c482889080d7 0x8c41f0406b80d6) (w 0x139c2a485af07f6 0x13ea485c3c5098a 0x243e26284cb028a 0xac448cc5070455)))) (q (q (q (w 0x37437182ad09b2 0x1ac374890f085a 0x185414f890b0dbe 0x9943c082230d1e) (w 0x14a448486e107a2 0x19dc31c8313062a 0x201c31387170d52 0xc6436287650d12)) (q (w 0xd4c00a826311d2 0xb0c396863306a2 0x1543de40dd8dca 0x1b4c25680ff023e) (w 0x66c37180c30dae 0x13641fd81a1034e 0x13c42a4854d107e 0x9e417e856f09ce))) (q (q (w 0xa74285822d04f6 0xc6413180150d8a 0xd441a983150626 0x1d6432787a50efe) (w 0x18e431f863b0eea 0x1a1426247bd8586 0x2426452854c8d0b 0x15bc25684e710d2)) (q (w 0xfec20786e308c6 0x175c231881e895b 0x1934307860b095a 0x1a243548685078e) (w 0x18c431787590f4a 0xc541db88b107a6 0x118e1d883190d8a 0x1e943bf84ad11c1)))))) (q (q (q (q (q (w 0x2e431286210dae 0x98c00a86150a16 0x1b14231835106a6 0xedc1d883150632) (w 0x12b63de82c31162 0xc64312c0b50769 0x181c277803e903f 0x175c1e38493054a)) (q (w 0x9ac30c86170c8e 0xd441a98279002a 0x5fc0d38828807f 0x126c2b784e70a9a) (w 0x183c478426b8926 0xf4c37185d709b2 0xbe400389168c0f 0x181c13583af05ee))) (q (q (w 0x17fc2f386890d52 0xfc31a862f0eb2 0x1ef4256881f0d8a 0xfe1e984250586) (w 0x243a135c4750b05 0x182c347864d078e 0xfc12744758446 0xbe40038132807f)) (q (w 0xae2099c01505ee 0xc54189850b04ee 0x181c00a848f0266 0x1d643d7835106a6) (w 0xb0c36e86390eea 0x123c15c413387a6 0x225435487af0c0e 0x54285827704f6)))) (q (q (q (w 0xc641a883530d8a 0xedc1d88463062a 0x1ba447381331162 0xa7c37282c30dba) (w 0xbc62aa82f08267 0x1b9401f88f70265 0x10409786d901ba 0x1e7201fc4250dba)) (q (w 0x153441f88c1092a 0x15c405c84e70dae 0x179c1da82f707ba 0xd443c9863b0c5e) (w 0x4742db41338586 0x1b5c107821303ba 0x13c42a6817f034e 0xa8c430860d09ce))) (q (q (w 0x1b4a08ec425076e 0x15340bf890502de 0x20c20b7c4e70982 0x12dc25d841b1182) (w 0xf7c0b7856f08aa 0x1b1408e83af0d0a 0x1aa409983150632 0x17fc2f486890c76)) (q (w 0x18bc3c9875905b6 0x9bc1a8822b0c6a 0x1ba4468823f04c6 0x122437f86e50586) (w 0x23dc36c80dd0dbe 0x20940d986d4823b 0x139c13d888f0aea 0x8bc26284cb0a16))))) (q (q (q (q (w 0x8ac16d842507ba 0x5413182b1055a 0x69c41288928267 0x15d4273854d111e) (w 0x142c362827b0ade 0x4cc17b83150632 0xd441a98263002a 0x1dd43ac87af0efe)) (q (w 0x109416186390c76 0xac4156822b05b6 0x23840d380508267 0x2d405c86c50dae) (w 0xd442aa88a280a3 0x18e409987590dd2 0x47414f8051076e 0xfc36f83cf0dfe))) (q (q (w 0x1b6406e86e50586 0xfe36e8041025e 0xc6405b870f05ed 0x66c0cb86c50dae) (w 0x1b7c1f88891045a 0xf44488848b0a9e 0xb0c06e803f0dc2 0x1b9436e812f0db2)) (q (w 0x222c439403f8082 0x18e4403821504da 0x1d94362822b07f6 0x17c3fa82910e2e) (w 0x216c37083d10332 0x1b9436c8169058e 0xbb417285f480bf 0x37618c86a6816f)))) (q (q (q (w 0x64208ec03f0bbd 0x12f42a78891022a 0x19043d38911096e 0x4643a686d6825f) (w 0x115c25381cd03a2 0xfec20786e30d76 0x4ce38b86770dc2 0x5be2a7819b1121)) (q (w 0x16dc2a6811f1149 0x183408284e709e2 0x115c15084a70ade 0xfec20786e30d76) (w 0xc4c18c86c502de 0x19dc03586a9062a 0x1ae37087170c72 0x15bc10584e71211))) (q (q (w 0x1b8c35d8457094e 0x1b140b783fb081e 0x19dc0358847016a 0x1ae37087170d52) (w 0x159436b811b0da9 0x22442cc819700a2 0x1e9c488812f0a9e 0xf443c586e900d6)) (q (w 0x1b9436e805f023a 0x17e01f86db0082 0x8a42b786b90ebd 0x1b842a4815909ce) (w 0x8b4471406b8dd2 0x17b208ec3c507c2 0xaec18382370712 0x1ac2738557098a))))))) (q (q (w 0x66408e83fb0a92 0x47637286e1078a 0x1b641f0822d0f7d 0x85436282c1023f) (w 0xa7c08e412f876e 0x1aa44038689025e 0xf1438b87650c72 0x1b6442d86e10332)) (w 0x8ec6e50db6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27447607302),(5,16309297352),(6,136355885326525),(12,133606435078344),(13,123708749971584),(16,15101239504),(19,132504104689837),(31,5050929130956871147200638412873790),(32,616567287841324758480905273406),(40,75264709154581202703491105),(47,5050929130957129833981926406062142),(52,132506990280809),(53,517271073452622820271566423742238356930652),(61,13873000952519625441368),(68,6490913337756339971758968103436320),(73,517286693199637728055689100903967705489437),(74,35725598844668651995470154471469203515),(76,16175079644),(78,120956816408716),(84,111229919958444332773392464),(85,96718677547956825762275353),(88,1126006022265520285),(91,134705946779861),(93,222104838832168),(98,1108012515214565415),(100,100062470660103),(101,10846942242512826458118),(110,103366736668787293322403865),(119,316950433453554841513812787256),(131,95792299291157640193008183749358265446130888305410120),(141,2776770847802829202033018602850955589480570912),(142,2776777655279640974481122277714336370798542910),(143,886439425035727469505072087126),(144,12885827633),(153,2776761320230951572225459237504087910594887739),(154,1107986675685302422),(156,14020592919508079771740),(157,22199232524923278601519706896133699736705826275353),(158,135256239177911),(161,11289970356602597171223),(165,1139543212648243401),(172,76171514222288910174322900),(180,1108012516423426258),(181,511837853857567925897581366393140480245822),(182,56829263468340753743825323762964332614),(183,75264709114057053536190617),(192,100065759207481),(193,105565331071033),(196,8356830640249743220153587906314320),(198,131954348851368),(207,136902151184556),(213,1116994424628682904),(218,492786358643669076498872986948519630184507),(221,1666466560019808338),(223,1121528814205984976),(224,5132063721132262641669921067163801),(231,1134992872366907451),(246,1139514622124433576),(247,626465367878743620193053286587),(253,139100905865373),(254,492770906368215598251799500266020314611718),(258,96718788498638895130738720),(260,16106659889),(262,16779108535),(271,57496047664256179779677703696433209426),(272,93698466179946234444455958),(273,220457719136328),(285,940873120095347694268727517276),(287,1035945575999684808),(295,16510705788),(308,3320792277422894022699),(309,9335178535360066453677),(312,15237704210909657489490),(321,500916914270852575423110729135536558702664),(328,1108013067185963223),(343,15101231313),(346,130870942632534542473691168),(352,75264709041956570423631905),(354,1094503916765806792),(376,76473745677188718103535773),(386,73752592532275843088703636),(403,119311441690777),(410,9335178538108912894165),(411,76171551088751611135877324),(415,61483731676373657820249317671367794770),(419,1117016417008984216),(427,2596420804489207969655024576512062),(441,15680754848495592890442),(450,1053962173532438726),(451,121510733349021),(452,139103053766856),(453,76171551088751611135893706),(455,1499290),(457,139103322218696),(463,1121516716154904639),(466,8519156771885854679609397203370058),(467,316941969902780279295553617942),(492,940910294674999323506372214813),(493,511836190030376160358855718306198831161366),(516,34714856922217212157642798360522431110203977728088),(517,1427417853830132471728421792554170312632549408),(518,7302553858654636839461814853500998),(527,5132066198221303925531598124613834),(528,2596448045819238029366478682644505),(529,1117024664621220033),(538,135252279746738),(541,109417121813123047050788906),(548,9224435007321235431539),(563,7708216908426472954105779570049100),(564,1107986675685089430),(570,61479310120983581885907989535096668232),(571,133606569500872),(575,232760536037206414168659542038),(578,57494222599009442308622323429696831579),(582,1751961835148230758),(614,1094504467595583658),(617,9076834013896502558870),(620,1121530463808970968),(642,127008023134358),(645,3911088087781599674378),(669,174242186203510611781806893193862704676944),(670,137453651968083),(674,8486488679886492377288),(693,4126130632138304340726147624714856418203410525),(696,287236849347507371761057022026),(699,626472017487296365714162221265),(702,132506252378321),(714,1945625415150977086),(723,299616551602750575809202159648),(725,132506252443860),(727,26105430022),(728,14056995511447220584504),(729,846826552815536786418680135767),(730,213308745809960),(731,224853617901608),(732,7018322854652733431032295319101466),(733,2941239),(734,16309346523),(735,3547451),(736,2596457946921700691196017059119164),(737,3350793),(738,3350797),(740,3514641),(741,12953550897),(742,14020376746725965922396),(743,13872496542762679066649),(744,3547421),(745,216057524879400),(746,216059672625224),(747,1765472634030342246),(748,16779206710),(749,3350823),(750,3186995),(752,3383607),(753,2332704912893443004169322554933270),(754,124524082331787358871683128),(755,3449175),(756,3547447),(757,3383611),(759,2974011),(760,1139544861244612796),(761,114852675792889122835365948),(762,129207382008018),(764,9224425985283003400346),(766,12765709902292852490266),(767,3547457),(768,3187043),(769,378344154972897286),(770,1837530228068270182),(772,3187015),(773,222656742391880),(774,224306009833544),(775,3219811),(778,103370832332364265225338907),(781,14020628981840404783196),(782,1126020867820241053),(783,12987016787982040104985),(785,12987016787982040104992),(786,106390194929471084095537177),(787,3514711),(789,8670992152169519997106),(790,1697920838911279154),(793,3514715),(795,1261654),(801,1035947225669828810),(804,16510771419),(805,16309379303),(807,1022601340060746334840560476242),(808,174245343403998906085319769300848853106747),(809,123709286883526),(810,2454451367624149564049094705676313),(812,62476312249936865928654135910076088392),(814,3383659),(815,3416427),(817,127008023117899),(820,4103511361706986564571801541805620584654700616),(823,344407298486051420249040360889617643929662),(824,9224471048769685307547),(825,16980558067),(826,5111781311226231937892173995409608),(830,9224173771055325257789),(831,623996742093032377856596476104),(833,120958896808076),(834,61481845734175455355624579024189800481),(835,3416435),(836,3449203),(837,1058466873409741013),(841,137453719216333),(842,2810234217263183385049071277986036385837727806),(845,136901681422399),(846,118209983471679),(849,1108004270018969683),(850,94905288935628472513347613),(853,869295894696362141),(854,16779108406),(859,14056963983500848717912),(860,9298244509318241714380),(861,594281945740359472264587493436),(862,594281945740359474463745065022),(863,1909596618132013118),(864,7383693401798483623816631249633354),(865,1466518),(868,1116976274834137143),(872,138548934615101),(891,9076892579385570943174),(892,14832836817),(893,7261711769896553723826438738337890),(894,15101198429),(895,16108011631),(896,137453719216338),(897,3449209),(898,132504104698009),(899,9335115453619940073563),(900,21270102391356941145946674840776343600),(901,1094503917638443206),(902,1835103),(904,13023977843319485825112),(905,1108019113425944726),(906,9187573055923462799573),(907,1860057022230937662),(908,1108004270019068057),(909,869298643475431581),(910,316949224343240765649289986104),(911,1589841044588707902),(912,3099395317540793450536),(913,1697927435645599806),(914,12765845008632406229066),(915,1107986125593690169),(916,74962477695182193261347014),(917,119311240405195),(918,1927611016641495102),(919,76171514199766513923891408),(920,132504104665245),(921,16779256039),(922,12482781247),(923,1135043461982617785),(924,14020088512500382261301),(925,132506722082992),(926,1108003719860527254),(927,309521583996834513706558095408),(928,1085495067773821104),(929,1139548161054187691),(930,1139543212648366288),(931,123709018415257),(932,2596457949339663019897467078934560),(933,16175079640),(935,16779108567),(936,7018322854652733422025096064360534),(937,1286294),(938,96718788228420168709439520),(939,3514721),(940,3383643),(941,37783101318056363772248104),(942,9298028310144627409052),(944,16980386008),(945,127008023118026),(946,1891582219622531134),(947,15101296845),(948,916149985979049501002432405602),(949,869296444989079705),(950,1013431426891808968),(951,9298244509318241820880),(952,5030513005691547289363644586131478),(953,968375087236792470),(954,3383639),(955,61149619634584195843206029478678102049),(956,594280736814521845436060844094),(957,132506252378205),(958,57494182021808718807757875007112052827),(959,3416445),(960,213310893555784),(961,1261721),(962,1532057),(963,15435948139),(964,12886392895),(965,16980558043),(966,13651428347304255045687),(967,1139548160517677269),(968,1794263),(969,3416411),(970,76473782579687914410311897),(971,12654889823513367691290),(972,128105185681580),(973,1013426478351188166),(975,118759605084296),(976,9076770979996071723210),(977,132505715417264),(978,3481969),(979,16108044399),(980,136353803935833),(981,792357793225239775847945584665),(982,131956429463761),(983,3383667),(984,1761434),(985,2596457949339478421835846236176416),(986,61484137663793039905343291003197284450),(987,1126002723596443802),(988,3121529),(989,15101264077),(991,135254427492550),(992,76171219020335036862447824),(993,1085451631224922171),(994,12953518141),(995,623980117333645621126086623388),(996,132505379938508),(997,1085470874557751329),(998,1085494518957662409),(999,1728666),(1000,74962514593176688348758216),(1001,626473226450000462390274523292),(1002,9335178535360469491932),(1003,69959081639735888359232385120807387224),(1004,16712130787),(1005,16510705851),(1006,76473819464168862306328774),(1007,856728864093351215370070614090),(1008,1126020317795926203),(1009,1117027414004408500),(1010,213862662848611),(1011,1139548159443697781),(1012,1126020867820241083),(1013,76473782579687914410311892),(1014,68460130418080515973970839895567720536),(1015,132506722107441),(1016,132506252443864),(1017,1228890),(1019,1108004270018969753),(1020,8966203116541158547657),(1021,11437733460926311882774),(1022,114852675792884724251983932),(1023,1126020867820249290),(1024,137453719216330),(1025,132506990485703),(1026,911162559152462536124947628080),(1027,3449191),(1028,132506252443863),(1029,121510599164104),(1030,9076793497994342834326),(1031,123709756735701),(1032,9150670557827942711496),(1033,132506990485680),(1034,123709622509772),(1035,136904298930380),(1036,9076811512392449573014),(1037,121510196510920),(1038,123709890977992),(1040,480520079303741507202349707911987437731920),(1041,15101296843),(1043,8966203117640938741975),(1045,12953493680),(1046,106115221561517),(1047,15101296841),(1048,12885696545),(1049,14631485535),(1050,9224430488882630729882),(1051,9298244509318174679241),(1052,3023201),(1053,129207314809030),(1054,7627107077052457967525339046019156),(1055,1121531563521802409),(1056,9224471017974701727835),(1057,1139544311555875029),(1058,2596457950851484449261100640747576),(1059,316945899096188491924547026976),(1060,5132068675008224475490305216708765),(1061,32704957499072041159933657189944956136992493240411),(1062,16577749207),(1063,61483731961100169234875101449888088121),(1064,1085497268139204777),(1065,135255434133719),(1066,27506272503542194532073478),(1067,1121530463204991160),(1068,123709622419609),(1069,16510705883),(1070,74660061660207121358069817),(1071,284751599282078759056482598952),(1072,63140926257732844179407098236941992008),(1073,7140004924409482344610145090895952),(1074,111838699131638170830815314),(1075,9076883570536981602504),(1077,911162558709727166457256353865),(1078,85768417288283),(1079,16980533463),(1080,594280736814521855331665641534),(1082,1761308),(1083,15436488871),(1084,139101174431901),(1085,544750442481352992948421632059),(1086,1873567821113049150),(1087,98967926177929),(1088,1121515067424317576),(1089,2596457946921811380661609713369117),(1090,16510771435),(1091,16309379287),(1092,968379483135352889),(1094,8356803405568878941787540394147928),(1095,75264709168105747360973009),(1099,139104932913371),(1100,111528129662833258088038480),(1101,136901613322264),(1102,12953452601),(1103,118208775643287),(1104,132505111371945),(1107,16779206887),(1108,9224457533572756644042),(1109,136903762043084),(1110,111829918476946138467065927),(1111,9224475521579966939290),(1113,9224462037722744013002),(1114,133604824416456),(1115,1139547611231781084),(1116,12886425663),(1117,136903761952921),(1118,136902151110809),(1119,12765845008632473411658),(1120,616568497394329214752466018472),(1121,76171514204273961841959128),(1122,5030646715912721625483680725647543),(1123,623997346814250652546679603410),(1124,792356887600984383382912106528),(1125,792339660297176248243020333088),(1126,14429642776),(1127,1108004270019067928),(1128,76171514222288910778302665),(1129,96721149695389479635124256),(1130,106390195001530327535157336),(1131,316946806270182060711538786366),(1132,594280736814413756845846626366),(1133,8892389116997744926900),(1134,1121498024121827481),(1135,12482764855),(1136,9187586561773535764633),(1138,9335174032859749343413),(1140,2596433188725377893397834066747454),(1141,1135041812513849533),(1142,9335110942323731308635),(1143,9224471044912736608347),(1145,1139547611365474472),(1146,15101239424),(1147,16980558059),(1148,9335151509363248922781),(1149,125733008043305150890836048),(1150,76473782561632824641429595),(1151,1085497816082972840),(1152,9224493567318719021266),(1153,106115557032093),(1155,102262970490909),(1158,10201341985),(1159,921139219441970303187357958226),(1161,12483698859),(1162,8929282595799315357807),(1164,1139547611365736648),(1165,15033630753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1243021,get4 s1243021 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1243021 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x844423856d1159 0x46446086d70172 0x106c22a822b0976 0x9b435e843711a2) (w 0xf84116829d04c6 0xf14374806b07f6 0x201c38b86a90bee 0x21f432f87650d12)) (q (w 0x1ae37286e10916 0x155c1c483350455 0x1ae3c5806a825f 0x128c18c82131135) (w 0x18e42fb83b7108e 0x1aa0c8c17f0e2e 0x1b6c36f811d10b6 0xbd416083e080d7))) (q (q (w 0xec405a86c50d0a 0x1a24035829f076e 0x1c5c3b28639100e 0x216c370848b078a) (w 0x1b6c02f86df023a 0x10437286dd007e 0x98c30a8352807f 0xc4c00a850a80bf)) (q (w 0x193c1a88353062a 0x2e41db40158eb2 0xd42035c7170c72 0x21f42f3879300be) (w 0x17e16186ff0eca 0x30c0458153115d 0x4760cf81250aa2 0x15bc0bf84e70aa1)))) (q (q (q (w 0x17fc3bf81538426 0xd420ccc6450c76 0x563ac801504f2 0x542fb86a902a5) (w 0x47436b8199076e 0x11c43a080fb0232 0xa74113841908aa 0x1b6411f844b08a6)) (q (w 0x1e6425b4015884a 0x12ec08680fb03c2 0x7342ba8455089a 0x15b4108410d8e0a) (w 0xa0425d88610232 0x30a0a9c48f08aa 0x1114238867d026e 0x4de0e886d50b2e))) (q (q (w 0x113425d80f9024d 0x1f642cb841b026e 0x3e636b81d10daa 0x139c2a881a111b5) (w 0x54c2e0856f01f2 0xc54189810d0dae 0x3741da83b70d8a 0x17fc2f3863b0d52)) (q (w 0x18d431787930eb2 0x165c00a826306a2 0xb0c28c86d30fb2 0x145c36c842500be) (w 0x3ea00ac6e90a2a 0x10642388741023a 0x112c229829d044e 0x240c38240f9847e))))) (q (q (q (q (w 0x18bc2f380dd0d8a 0x228407c826306a2 0x1b4c3ec85150b2e 0x1b2c28b86d90a32) (w 0x30a086c831015e 0x1d0c2c180fb03d6 0x1d1422685390836 0x17c086801508da)) (q (w 0xb0c3ec85150b2e 0x87200ac5170db2 0x98c0d3844b0152 0xc6436b83510d8a) (w 0x23a403587930f4a 0x1b8c37f887d0d7e 0x15d4374405f8586 0x1c1422a846d039a))) (q (q (w 0xd4436282630896 0x1dd43ac877f01ba 0x1ae1db86390c76 0x1dc10e80eb0021) (w 0x1b2c362804d034e 0x165c03580af016a 0x1b6428c86d30fb2 0x68446e404d8a2e)) (q (w 0x1ba42b784e70aa2 0x1154238846d095e 0xd4436282630896 0x1dd43ac877f01ba) (w 0x2e41db86390c76 0xac4115804d0dae 0x5414f805f055a 0x1b4c3ec85150b2e)))) (q (q (q (w 0x145c36c82c30a32 0x8c402a82fc802b 0x99413387810b5e 0x1e4c18a831306a2) (w 0x1d9443e88e90bce 0xb0c00a86e10916 0x146436985150dbe 0x154200ac5170db2)) (q (w 0xe8c0f488db0a1e 0xec0e3857f066e 0x200407d809106ce 0xa74112822704a6) (w 0x114c225810f047e 0x22f4090404d84e6 0xec408c83190d8a 0x1c5c3d286390952))) (q (q (w 0xa7c28b86d90d7e 0x17e28a86ff0dc6 0x17a035c8390951 0x1f64139844b08aa) (w 0xe1c1b2405f8b2e 0x17fc10780890da2 0x1b5c05c83b70c8a 0x2dc2a8817f033e)) (q (w 0x11b4257822b0dd2 0xa7c147805f0562 0x112c229810f009a 0x145c28a859704e6) (w 0xfc00a86db0fb2 0x13636e86e50082 0x64429e81bb0aa1 0x1b1202fc7650d12)))))) (q (q (q (q (q (w 0xf8402f80b51102 0xa741298255045a 0x1b6436f86e5047e 0x243a044c765100e) (w 0xf8411182f50d1e 0xedc1da849d0626 0x30c075879e8123 0x69c10c81f303ee)) (q (w 0x24405a86c5117a 0x115422c812f0482 0x9b435e84370dd2 0x1b64294808904c6) (w 0x1d943448807078a 0x1c5c31c887d0cbe 0x1b9437086df0916 0x17c1f040898dc6))) (q (q (w 0xa7411682530172 0x201c36c86df047e 0x2e4048405f8eca 0x115422c812f0482) (w 0x9b435e84370dd2 0x22436b805f04c6 0xf1436c85290dc6 0x197c3b28689100e)) (q (w 0x122c38b863910fa 0x17e37286e10dbe 0x1b2c2a880af1191 0xe342bd8119022a) (w 0x200c40087410d72 0xa7411282270832 0x4b42634089847e 0x117430580bb09e2)))) (q (q (q (w 0x31c11782db0dd2 0xf8c1f0822b025e 0x40c25b83fb0832 0x9b421b843d08aa) (w 0x1b6402f808904c6 0x1d943448807078a 0x16542ff887d0cbe 0x1b9437086df0916)) (q (w 0x22605786ca80bf 0x1b14048c0570fe5 0x17c14f83b10632 0x1b8424587170c72) (w 0x1b6400a86db009a 0x146428b86df0da6 0x10401f85970a2a 0xc3a00ac6e50dba))) (q (q (w 0xfe1a882bb00c6 0x2d41da86390eb2 0x98c13783270d8a 0x106188823d0ec6) (w 0xbe417b80070469 0x14c4274824e809b 0x18e434b83b1092e 0x17e16188e90c9e)) (q (w 0x1b7418880410db2 0x2a637280150dce 0x214c36c87a900bd 0x5437386dd0152) (w 0x12442b7405f8dca 0x1faa054c4e90a62 0x4362aa822b08e6 0x93a08ec2c3043d))))) (q (q (q (q (w 0x1c5c3bf87030152 0xec431c863b0c7a 0x1b8c37286e70622 0xb0c29d412d853e) (w 0x4b442986d90f52 0x1b741e9805f053e 0x1b9436d8425002a 0x254374405f8dc6)) (q (w 0x16642b185550daa 0x1ea447440958dca 0x17c37f80950db2 0x1b6c37280150dba) (w 0x256274840880bf 0x25437485550fa9 0x1c0c24686570cce 0x18f417487170efe))) (q (q (w 0xec411586390c76 0xa7c12b86f9055a 0x123c21283110082 0x9ec233404187a6) (w 0x15c434486af0ade 0x199c30783c7098a 0x13a4328848d0bae 0x158c2aa86d50dd2)) (q (w 0x1043df4095884a 0x10637286db047a 0x1c0c03dc07b0fd9 0x18f2096c7650e2e) (w 0xed409bc63b0fae 0x245419386c5016a 0x54e37284e90622 0x48c09581610185)))) (q (q (q (w 0x1b5c25c84c710a2 0x7441fd83d502fe 0x14c429a8455039a 0x1dfc381856f0ae6) (w 0x18f417482eb0f5e 0xec411586390c76 0x54c14f8257055a 0x1b5437484e9025a)) (q (w 0xc4437285630aaa 0x54e36f86e70b32 0x194419082bb119d 0x13a42b186d5025a) (w 0x1efa0b0c5550dd2 0x110c3d04191846e 0x54c0b089151022 0x54c43386e50dce))) (q (q (w 0x1040a981910b32 0x1ea020c6db0dce 0x1ebc19f407b8d2e 0xb0c274807b0eea) (w 0x155404a86e902a7 0x219204ac2c3091e 0x1ec2eb87af0c1e 0xb0c24784e902a6)) (q (w 0x98c1e988b282a7 0x23a404a859882c3 0x17c02086d90f52 0x5437386dd0db6) (w 0xb9c34540418dca 0x1be411c829c80bf 0x9cc02f88010686 0x1c0c054405f8ac2))))))) (q (q (q (q (q (q (w 0x18ec31e87170efe 0x17d204ac3b10c72 0x9cc1c480a98ffe 0x216c02041998ac2) (w 0xc84466830c8083 0x4ac3b9419b8622 0x5fc4448183098e 0x1c0c298853507aa)) (q (w 0xed431c863d0f5e 0x9bc45441b3908e 0x77616a85f48377 0x114c08787e101f5) (w 0x2a2087c2730896 0x1c9c29b40a984e6 0xd44317870303d3 0x19446282bb0076))) (q (q (w 0x97413a80cf0452 0x214c3b186630622 0x39c1fd80150dce 0xf44148823d07f2) (w 0x14120f5c6db0082 0x33c165820b80ce 0xab411583f901ce 0x96400a823d0e52)) (q (w 0x1041e8829103d6 0x33c163820a83d7 0x1d8c12e826d0456 0x1e3a105c0e710a6) (w 0x13a40b486e90aae 0x1c0c1158531058e 0x1ca431e84af055a 0x82c14f82590762)))) (q (q (q (w 0xfe41fd819b03d6 0x1b9c36e823d0522 0x1041e886e5002a 0x1f40fc86ca8337) (w 0x156436286d50e0a 0x131427486e9016a 0x1a1c1a883530862 0xbdc36b86210f26)) (q (w 0xb0c14e822d0172 0x13ac13b85d483d7 0xfec308853104ea 0x90c00383f1046a) (w 0x179c17b82f9045a 0xf4c13183510c5e 0x82e161864f0d2e 0xec410581eb0b31))) (q (q (w 0x1b843278639076a 0x1b6c47487a70586 0x4ac0f480ce83d7 0xfc426580e707f6) (w 0x8b4027843107f2 0x1c0c17b82f906a2 0x18f43ba87590f5e 0x7ac14f83b10c72)) (q (w 0x1b8436d82c311d2 0x8ec3c586e883d3 0x1b8c3d387170d52 0x9dc32c41eb8dc2) (w 0xafc1fd824b0d72 0x1dd438182f70a62 0x7342b986a90d5e 0x2e436286d70e0a))))) (q (q (q (q (w 0x4dc1da83b1016a 0xf4c2ab86e909d2 0x8b40f58599091e 0xf4436c81e9053a) (w 0x7ac0f4420b8dca 0x1b143e1857283d7 0xed434c80b50efe 0x13a41fd81370a62)) (q (w 0x155c36a86e90d72 0x7ac108c5990aca 0x1b640f4820b04da 0xe9a0f5c6e507a2) (w 0x131c11685dd0286 0x109c0ea83f10b6a 0x14d41fd80df08be 0x13a4298856f0ae6))) (q (q (w 0x15942ab86d50dd2 0x11241c486e88287 0xfec257853109d2 0x1c0c0a185988417) (w 0x18f43d787170efe 0xa7c1d886390c76 0x1b643d481e903d6 0x5437386dd0336)) (q (w 0x1b9402086e107a2 0x2430882328287 0xa8427583e30baa 0x1de443883fd054a) (w 0x1d9440386df0dc6 0xa74131803e8337 0x49438d86ca807f 0x2e436b80af0e0a)))) (q (q (q (w 0x20441fd84bd022a 0xfc116823707c2 0x2d436286df0916 0xf1442383b10336) (w 0x1cb431987170c72 0x1b7c2458765100e 0x1da20cdc2f30dce 0x1b1442581e98a56)) (q (w 0x1b6c0cd83110642 0x201c3968633078a 0x1b7c24587650d12 0x17520cdc6e50dce) (w 0x66a0f5c6110542 0x7a408f419b8f22 0xec418883210d8a 0xf14179819b053e))) (q (q (w 0x1a2440387170c72 0x1b9c36f848b0eca 0x40421c411f8dca 0x35c05d845b094e) (w 0x13b429b83e30c16 0xff415282a109d6 0x19dc1e286e310e2 0x1d9440387170d2e)) (q (w 0x1b7c245887d0cbe 0xa74136821081af 0x180a0cdc3b1053e 0x10dc21c8279002e) (w 0xfec20084b708aa 0xbec1f082bf000a 0x66c11683e705ee 0xec436d829f01ae)))))) (q (q (q (q (q (w 0x47c36c87a911d2 0x189c38b8639078a 0x197c3b288070e5a 0x1b9c36f848b10fa) (w 0x8ca00bc6e50dc2 0x5a06bc3b703d6 0x5436e80410286 0x1060f980c2802f)) (q (w 0x10208fc4e90259 0x47c374804183ee 0x1f2c450810f0db6 0xec436286d7053e) (w 0x211c31c80b50172 0x213429088d90e2e 0x89c1ce411f8b2e 0x11b43ea885d0fa2))) (q (q (w 0x13a40c386e90d8a 0x1b9c298853709ce 0x50e29286d30b2e 0x1d1437484e9026d) (w 0x18f4381814307f6 0x217404441438dce 0x15cc35787030a6a 0x73402086e909d2)) (q (w 0x1b1436b87cb1142 0x50c1da80b50172 0x6ec37386dd021e 0x71a087c597109a) (w 0x21840e6827b117e 0x160a0a1c5730ade 0x11b40f3866f05da 0x4c436a81430dd2)))) (q (q (q (w 0xf5420084c70256 0x109436981b30a62 0x3ea0a1c2db091e 0x5ac2c1874303ce) (w 0x13a4374846d089a 0x4e4374419b89ce 0x9cc0e0844b0273 0x1b2c05781430db6)) (q (w 0x14d4362885d064e 0x1dfc381819b0b9e 0x18f42ff87590f5e 0x8ac32286390c76) (w 0x43c14f82b10762 0x1b7c29286d3023e 0x1b9c29088d90376 0x213436e86e5002a))) (q (q (w 0x1d6a087c0170b2e 0x15bc2998147030a 0x30a08fc4e90ae6 0x68c0ce804104d6) (w 0x66e15483b68287 0x66c0cec3af0eed 0x1a5c354811f0dd2 0x1b4c38b86390cee)) (q (w 0x1b1418e831f0a4a 0x1b8c1fe86ff0642 0x218a08fc5210dbe 0x15bc43081cd0502) (w 0x123c31c86a90ae6 0x8dc14a88108337 0x1641a882bb0612 0x9ec22582730db6))))) (q (q (q (q (w 0x10942b7886108aa 0x68e37384e9091e 0x174053802b00e5 0x22c01e402b82fe) (w 0x7940444047808e 0x8dc023822a8367 0x4ac09883090daa 0x13c26284c70576)) (q (w 0xac29983db07aa 0x148436f85250da6 0x17842cb884d0376 0x13a40cd87170f5e) (w 0x68c3578703084a 0x1ba4274819b0eb2 0x148442685970dce 0xa543e8402b884a))) (q (q (w 0x79c3e94047846e 0x14cc36a818310ba 0x15c426483d50262 0x1b7c29286d30b2e) (w 0x18bc38186890a42 0x3ea0cdc6db06a2 0x160c3a182e303de 0x21f40cd84e70892)) (q (w 0xc2415d83510f26 0x1b6c1318059008e 0x11b40e0844d0896 0xc7418f83110056) (w 0x47c0dd83210d8a 0x1b9400a86e7021e 0x5c2cb884d0dba 0x7342f986e88057)))) (q (q (q (w 0x1b5c45087cb0082 0x2d405c829f0d8a 0x148446c88470762 0x11e38b86a90c72) (w 0x1ba4004819d01ad 0x1de41fe823b07c6 0x18e41e282f30dc6 0x201c38b86a90cee)) (q (w 0x1b1418e831f0eca 0x1b7c24580470642 0x31c1f140d78a42 0x117442f40c78806) (w 0x13a42b784c708be 0xf8c0b28532821f 0x1b5c0f381c4823f 0x46421c821301e6))) (q (q (w 0xa7c25b84bd08aa 0x1b5a079c597076e 0x3cc05c87cb03ce 0x1b5408f83fb0a5e) (w 0x17dc263812b0262 0x21f432f86970c72 0x1ba406b83210d8a 0xc7440380c7021e)) (q (w 0x1d943448047063e 0xf1424587170d52 0x149436985210dbe 0x9f4080802481af) (w 0x3c21b843904f2 0x17542e985c308c2 0x2411986110c26 0x13b429583e107c6)))))))) (q (q (q (q (q (q (q (w 0xc7419080c701ae 0x201c32f8047063e 0x1c5c3b2887d0b8e 0xac370848b078a) (w 0x149429086d30dbe 0x5437386dd05e6 0x14c2012c0170dca 0x124c24b856f0f72)) (q (w 0x1892015c4e9012a 0x11e2e786a10eae 0x16cc0cc825b0f3d 0x31e139817f012b) (w 0x47429a86db00be 0x18f43ba87590e06 0x1ba424484250c72 0x1b4c02386c50056))) (q (q (w 0x1b8c46b86ff0a46 0x9436c87a90b2e 0x1b9400a86e7002e 0x8e41c440478dba) (w 0x1b6c13980a9053a 0x1a5c3ba8759023a 0xec414f84970a62 0x122437f8425008e)) (q (w 0x1b6446b802b0dd2 0x1ea437180170b2e 0x1b9400a86e7004a 0x130c0b840478dba) (w 0x17a4029818701ba 0x35e31c87750c8a 0x31a04ac2730129 0x50c04a40c78b2e)))) (q (q (q (w 0x161204ac2130dae 0x2bc365838d03f2 0x126404a88310b2e 0x35c36280c70a6e) (w 0x1c0c08e86db00be 0x18f42ff87750eb2 0x1b9437386450c72 0x943d486d90b2e)) (q (w 0x122421286dd002a 0x1bfc29186d30dc6 0x193a02fc4e7002e 0x17c46a40958586) (w 0x235c01586e9008e 0x1ea437286e70dc6 0xae36e8015004a 0xfec3a28139096d))) (q (q (w 0x1aa41d88531053e 0x1812023c6390d2e 0x112c2db83cf07a6 0x1154084814704e6) (w 0x54c2b785730db6 0x18ec3bf848f084a 0x1c0c29a853101be 0x1f5202fc6e50c7a)) (q (w 0x2de2cb8389016e 0xb0c08e83d50989 0xac411580b70db6 0x17c3748745055a) (w 0x18f4381853107f6 0x1d643ba84250b2e 0x17e37280470f5e 0x8b417d804f0fe5))))) (q (q (q (q (w 0x25436d8273053a 0x1c5c02f83b1053e 0x11e37280470eea 0xb0c08e816106a1) (w 0x17e3ac8775084a 0x9cc1c482b10b65 0x18e43ba805f0db6 0x17e23685970dca)) (q (w 0x12ec07681fb0111 0xed41d8829f0e8a 0x11b43ea858300be 0x11c27384e90dd2) (w 0x165c37286e70056 0x943d486d9002e 0x235a015c6dd002a 0xe9a023c6e30f4e))) (q (q (w 0x19643698167048e 0x117416d8523098e 0x14d411586df084e 0xac4245856f0a62) (w 0x1dfc381829f055a 0x18f409b87af0e2e 0x13a424786390c76 0x15cc0e687ca80bf)) (q (w 0x1ae43b786928113 0x1abc381853107f6 0x165c05a86c50112 0x22637286e909d2) (w 0x1b6c161864f00f5 0xed41d8829f0112 0x1b8437484e900be 0x17e37286d9008e)))) (q (q (q (w 0x12f409280410e09 0xac41c4870080f7 0xb0c36d859700f6 0x60c362884f0576) (w 0x14c429a85cf07f6 0x18f438187af0eea 0x122c36f85230da6 0x1ee37086390e2e)) (q (w 0x59c3c082470a6d 0x99413384cb0b5e 0xbe41a880070862 0x1612044c2c305ee) (w 0x10cc26540b78082 0x37e4508040818f 0x3ce0bf81830432 0x35c36280890121))) (q (q (w 0x148c369807b09d6 0x1c5c381848b0dbe 0x18f43ba87590f5e 0x22602386e10c72) (w 0x1b1441880df0e09 0xed41d880b5053e 0xac023805f0112 0x1b6400b86e70dca)) (q (w 0x1b7400a80250f52 0x6200bc885002b 0x4642534025846e 0x182c34884f68057) (w 0x1aa415e856f008f 0x1aec38b835703aa 0x1b8422b87a7097e 0x1b6c2af86d50dc6)))))) (q (q (q (q (q (w 0x1404061405f8aba 0x153410c811101da 0xccc0d3821d11c2 0x2d405c86c50dae) (w 0x1664373805f0db2 0xed41d882a1054a 0x1ba400b87a70e3e 0x19cc37180150dba)) (q (w 0xa1c4054017802a 0x18c41b9872880bf 0x214c331803f0662 0xec405a829f0d8a) (w 0x1b8c11e871f076a 0x101c2db40898a52 0xa940bf860d0a6e 0x1b5c1d882190542))) (q (q (w 0x7540ec86390d2e 0x1c5c15e81cd03a2 0x1b8c36c83570d76 0x172c25340918f4e) (w 0x7340e886770dae 0x1b7c1fe86bb0e2e 0x1e9c22b80910112 0x156c36a86db0dc2)) (q (w 0x1664371855f0aba 0x1b7400a80170dd2 0x89c04383a2802f 0x642fa8367044a) (w 0x5b2043c2d304e6 0xa7c150829d045a 0x13cc31c86270762 0x1b8c43887170e5a)))) (q (q (q (w 0x12fc36d82730dfe 0x5433980168113 0x2460628536802f 0x5ba062c1830425) (w 0x1b14099854909a2 0x1e9c42986d90632 0xc442af855b0daa 0x35e37386e90b32)) (q (w 0x6d416f8265008d 0x18cc32f886b0ade 0x21f40ea86770d52 0x115c35d87170e5a) (w 0x156c36a86db0dc2 0x1b8c25f855f0aba 0x35c37f86df0dd2 0x53416f804681af))) (q (q (w 0xc1a023c5750ade 0x1b64012c2d7004a 0x37e00b8311002a 0x5400b80d70b31) (w 0x35e00a86730dba 0x1b14188823d0fed 0x40629487a90642 0x5c06b831701bd)) (q (w 0x1d4436d40df8dba 0x3541f2822d0dee 0x41427a860b0176 0x1294253856f0542) (w 0x19dc3548633100e 0x1c5c39687650d76 0x1ba406f86e108ae 0x1b1418e8317063e))))) (q (q (q (q (w 0xc4429487a90642 0x40436f83fd0dfe 0x1b8c36e8015002e 0x5e00a867301ae) (w 0x1d8c05dc289096d 0x1c1206ac2ad081e 0x13fc2b98345039a 0x1b5c0cb854b09ce)) (q (w 0xed431d877f0236 0x1b8206bc40f0dba 0x156c06fc7170916 0x6417f829c8203) (w 0x18e406f810584de 0x35405a86df076a 0x22ac19786c5055a 0x1fec1fb40d58666))) (q (q (w 0xbec42b822d02fe 0x1b141a2805309fe 0x186c38240df8db2 0x1dfc06f81a70a96) (w 0x1b5c36985e90eea 0x35c32286390c76 0x103c36e83b50236 0x1cc206bc55f0daa)) (q (w 0x2e436b80df833e 0xab439d84b7022a 0x1b2c48d83390456 0x156c41b80d7015e) (w 0x1b7400a86e901aa 0x5206bc017081e 0x1b1206bc0d7114e 0x29c084c0b500ae)))) (q (q (q (w 0x190c131835500f2 0xec4396829f0c66 0x1b8431c848b076a 0x15742ad81010db6) (w 0x9bc14e410f8dbe 0x35408785988237 0x47615687c881ab 0x5436e80d701a9)) (q (w 0x135414840d5802e 0x35e20784d902d2 0x8ac15884190d71 0x22f409280c2823f) (w 0x1b2c36b81f103ea 0x1b1405780b90f96 0x122c4238133816a 0x35c36f88850dc2))) (q (q (w 0x35400b80150dba 0x153c28088da8273 0x3a447f41438a92 0x12dc25e86b90a02) (w 0x53620784d90a9e 0x276057809d0d95 0xa2c36d835500f2 0x8fc2a28263050e)) (q (w 0xb3426e4153844a 0x13fc11f82750aba 0x54c0b0c11f044e 0x122c423872d0c66) (w 0x1b840a686df079a 0x1e1c38b4153910a 0xec408f86390e2a 0x1b840a9829f055a))))))) (q (q (q (q (q (q (w 0x1b7406a8139110a 0x1bea06ac017002a 0x1b6c3ef82d7085a 0xfec2cc848b0aba) (w 0x9240238455096e 0x1aa431c84bf076e 0x201c39686330e2e 0x35c36f848b0eca)) (q (w 0x1b9c18880250dc2 0x4ce373813304ee 0x13fc185803309c1 0x4cc09cc11f0592) (w 0x35c01283cd0dd2 0x4e2099c6e70622 0x941e68133055a 0x9618886e701ae))) (q (q (w 0x7404e80030045 0x1b5403f807d0002 0x166403c85c50abe 0xbd41fd811907ca) (w 0xd441aa84b70976 0xa1c144828b08be 0x183402386db04c6 0x89413b8545047e)) (q (w 0x1b641898315097e 0x201c0b086df0916 0x1d942e386a90c66 0xf3424587170e5a) (w 0x2214370814d0dbe 0x1b9c18880250dd2 0x18e408085988007 0x14438a83b70dbe)))) (q (q (q (w 0xa7c15682b10456 0x1b7406a83110006 0xe00b86e7002a 0x11b40a5878f0455) (w 0x543398002803b 0x16416b85048007 0x1f2c35485cc804b 0x122c22a88470202)) (q (w 0xd2c01286df1022 0x5c36e82250452 0x1b8418880030a52 0x1d8a023c0150ab6) (w 0x40436f405184ea 0xed431c805100b3 0x11c19386c5016a 0x5436e855d0ab6))) (q (q (w 0xfc36d40478622 0x21f417f82d30f26 0x1b7c1e6848b118e 0x4141a586e1004a) (w 0x14a400a82250452 0x9637480470006 0x209c3fc877d0db5 0x18c282407f810e)) (q (w 0x1fe03f805105a6 0x27611582c90031 0x1b6c04e8251007d 0x122c423403f810e) (w 0x1fc36f803f0dc2 0x2d41da86390eb2 0x11c01283270d8a 0x1ba400b80150dba))))) (q (q (q (q (w 0x2440b940258622 0x13c03386d3030e 0xfe02c823d0a0a 0x141402780670441) (w 0x137426f83cd0256 0xba42f48703007e 0x18e431e86c50592 0xc9c115809d0c8a)) (q (w 0xa7c15682b10762 0x5c00a86dd004a 0xd0a012c3110006 0x1d4a01fc2250452) (w 0x1a9417d86cb009e 0x11e09585eb0eea 0x5fc019801100dd 0x138402386970a6e))) (q (q (w 0x104c1c2822d07d2 0x156c37486b907f6 0x157436d855f0daa 0x14dc44e816a8023) (w 0x11e1fd84af096a 0xd5436584291105 0x15c05380790102 0x1b6c2af86d50dd2)) (q (w 0x1d642ad86e10aba 0xa7c1d886390e2e 0x7d43b540598622 0x1b5c382873102aa) (w 0x16405780b90d96 0xba417082eb0022 0x43c41b83430692 0x5c00a86dd0ab6)))) (q (q (q (w 0x9401f86d90622 0x462cc80030a52 0x962ba842b036d 0x76c43a403f83a2) (w 0xa7c40884550aea 0x1c6202cc529076e 0x2d436286370072 0x8dc1c2406f85e6)) (q (w 0x16414f807f844a 0x18e4354806f076e 0x15742ad86d50202 0x166442986df0abe) (w 0x1be144867480b3 0x22d202cc0590dd1 0x642ad83cb0376 0x22d2043c4771022))) (q (q (w 0x14a400c8087055a 0x5fc39886d6810f 0x4643658537040a 0x12dc25d807d07f6) (w 0xa74131828906aa 0x73438286c48123 0x1154369857500a6 0xfa41f784b702fa)) (q (w 0x1b0a04ec04f09c2 0x46410240d5809e 0x2741f486d70e76 0x8b417d80d509c2) (w 0x1b6c2af86d50122 0x7c410c40918aba 0x138406a82fa813b 0x1ae41c283e9045a)))))) (q (q (q (q (q (w 0x1dfc38184e70122 0x4dc2ff87750eb2 0x191431c863b0c7a 0x2462ae86e9076a) (w 0x30c0f880490135 0x1f420981230d96 0xd5425b84bb00f2 0x98c144828b0dae)) (q (w 0x1b2a024c29d0172 0x14dc0bf80af0e62 0x1b5c25b870307f6 0x12405c82890c5e) (w 0x12629487a9053a 0x2bc05380810d95 0x10a42b740d58212 0x1a64381877f074a))) (q (q (w 0xbb4177812d0a62 0x45c10d40d789ce 0x1b6406a80908203 0x24604385290f52) (w 0x12636d80490709 0x1e4c1a980790f9d 0x12411682f70c42 0xaec3278639076a)) (q (w 0x157436a86db0122 0x14a43d486d90abe 0x2ec35c4049810e 0x12602485988123) (w 0x8fc037c06f1021 0x21c29480490177 0x4ac0e680248093 0x35c0bf84e1042e)))) (q (q (q (w 0xfc41fd84b50a6e 0x18ec3bf86450b7e 0x122c36f863d0e06 0xa7c1d886390e2e) (w 0x157436d855f0daa 0x5fc0bb8046804b 0x1ea41fd83eb0a6e 0x63c09e40478a52)) (q (w 0x214409180cf0186 0x40424140d78972 0x11c1fb80d70966 0xab4115802509b6) (w 0x1b7c31e87030bfe 0x191431c87170916 0x1b84024829f0762 0x1ba429487a9010e))) (q (q (w 0x1b1402d8178804b 0x4ac0bf818b0306 0x1b5c0e8803f041e 0x8ac1688024807f) (w 0x157c36a803f055a 0x18e438b863b0efe 0xec432285ff0b7e 0x14a43d48049053e)) (q (w 0xa6437480870dc2 0x104c42840258092 0x7d40f884830186 0x1b1436b86cb0e0a) (w 0x9405a80b9015e 0x1c5c24586df055a 0x12414f83b10c72 0x21c37085290f52))))) (q (q (q (q (w 0x4fc0e540258b32 0xe1412986b8807f 0xac4112855d0ab6 0x4402c80250b32) (w 0xc00b80150dba 0x2232001c0150ce6 0xaa008c4570e2e 0x60c0c2821d0eb6)) (q (w 0x1a5c120853702fe 0xaf400c84f50cee 0xd5c15d88710e2e 0xff400886e10112) (w 0x1b7c36986e30dfe 0x98c1a886da8023 0x135c0dd844b058a 0x165c00c84770576))) (q (q (w 0x1e4c14f88fa802f 0x146c23b80171022 0x5e289851d0f52 0x18e41d8829f0175) (w 0x5c370848b0e2e 0x1b9c37480110dbe 0x147436c85130f52 0x1da00bc51f0a36)) (q (w 0x61c362870502b6 0x97c061853702fe 0x49409183fb04ba 0x21ea012c813096e) (w 0x72436a801f005a 0x11142ba84e3039a 0xae22a8471087e 0x9408c80c50dad)))) (q (q (q (w 0x1e4273802b1026 0xd442fe81370576 0x98c13986db0736 0x89c11286d3053a) (w 0x1ba400880170562 0x147c28d86d90dce 0x1d6432285ff0b2e 0x1c0c31d877f0c72)) (q (w 0x14743d483b50c7a 0x1b7400a80030a26 0x1c40ab88da8057 0x13c02986c500ea) (w 0x94c12a825105f6 0x18e43ba802b045a 0x5c15886d3076a 0x1ea437386e90022))) (q (q (w 0x146c28e86d90a26 0x1b7400a80030a3e 0x211a008c6dd01aa 0x44370848b01aa) (w 0x14743d4851b0dbe 0x5400185130dba 0x112c143881a8023 0x11dc26784d70b02)) (q (w 0x14da00bc5970032 0x146c46c402b8e46 0xb6289851d0f52 0x1c0c29b80250305) (w 0x3541fd83b50c7a 0x11b400b82b1096e 0x14743d4851f0da6 0x232a012c5130dce))))))))) (q (q (q (q (q (q (q (w 0x211a023c1cd03ce 0x122c289851d0f52 0x1b7c01680250dc2 0x7e438240258a36) (w 0x2e405786d70d96 0x94024c0b50d8a 0x540018011005a 0x121437f40038dba)) (q (w 0x1a42008c7590e2e 0x21ac13440158c16 0x1af432f87a50872 0x1e9c1e2887d0d7e) (w 0x9637086e308ae 0xd82016c40f0521 0x1c618780598536 0x2a203bc52110a5))) (q (q (w 0x1962043c00306d2 0x1a5c1dc85310496 0xb5403840898c72 0x18e2cb808500c6) (w 0xaa431183170815 0x9422b87170c72 0x9637086e30f4e 0xbdc15d82990f81)) (q (w 0x49a038c22d081e 0x12f423e80e101be 0xee414f86b9096e 0xfcc03885e70c7a) (w 0xf442cb840f07e2 0x1b2c03186d9004a 0x1b6c2b0836906f6 0xdbc1bb83790dca)))) (q (q (q (w 0x1c636e86e90006 0x33a02cc2bb00b1 0xfc41fc8413071e 0x15841e88597010a) (w 0x8b402c82f68177 0x13a404487750176 0x123c1e980710dce 0x18c36c8085004a)) (q (w 0x15841b4837b0d96 0xddc1bc86e50db6 0x1b74374800306de 0x98c07b843c80b3) (w 0x8b4118829d0002 0x32c42240718916 0xbec206800501b2 0x196c03883e707c2))) (q (q (w 0xa9c306860b0bb6 0x197c40383b9053e 0x21f43b286390c4e 0xf1424587170e5a) (w 0x159436a80590dbe 0x1b64012848f0dc2 0xda41bd86cb00c6 0xde437286db0ac2)) (q (w 0x1ba4001836f06ee 0x1e0c36240058dba 0x18c36c80050632 0xdbc36d808506d2) (w 0xc374837b0d96 0xb541b140058dba 0xdec3658085000a 0x1ba41b786db06d2))))) (q (q (q (q (w 0x22202cc6dd0006 0x1ccc37384e904e2 0x1b64012848f07a6 0x9cc1b182bb00b2) (w 0xda4042800506ca 0xdec36586e50db6 0xc1b7837706f2 0x15aa012c6dd0dd2)) (q (w 0x122c43e865f0d0e 0xd9413986e1078a 0xda41bd86cb010a 0x1b74001836f0db6) (w 0x9439987a880c7 0x1402c80630dbe 0x1636e86e90dca 0x142ae82d90c39))) (q (q (w 0xdbc1bd86db0d96 0xc1b486dd0dd2 0x1c5c31c8622800b 0x155402cc7a7004b) (w 0x1436e874f0dc6 0x3841fb40638db2 0x161c0fd84130972 0x2312038c46d0aaa)) (q (w 0x8a405180cf005e 0x39c3b180510516 0x14841e883f107f2 0xba40b4402f847a) (w 0x12bc115858905ca 0x39c0fd802f055a 0xfe41f8802d0f9a 0xda4031807107a2)))) (q (q (q (w 0x1b6c1b886cb000a 0x8f429086dd0006 0xc4282402d8db2 0x1b64016802f8072) (w 0x145c19282f0805b 0x1b8c37f802480c7 0x1132038c6dd004b 0x11b4476870701f6)) (q (w 0x2400040bb8aaa 0x3dc1f183e10cda 0x40c36a83fb08d6 0x10dc21e8707096e) (w 0xa741c2826308f2 0x123c36d836d0ad2 0x31637083c50916 0x4ac18280810079))) (q (q (w 0x132c165804b09ce 0x10dc115834f098a 0xfec25b845508f2 0x314116823707c2) (w 0x1a1c40383b9053e 0x21f43b286390cbe 0x1b8424583c50e2e 0x1b7c1e780710176)) (q (w 0x1b2c36c86e5005a 0x1436e86db06e2 0x1da016c00306d2 0xc7c334403d8622) (w 0x9bc20f4071875a 0x18c0c8822b0aee 0x19dc03886e70a2e 0x2ec37186ff0e2e)))))) (q (q (q (q (q (w 0x109401e86df079e 0xdc4365836b0ad2 0xc4400186dd0db6 0x7f403380c880c7) (w 0x131415d834f0616 0x93428b854909ce 0xf841f386e707f6 0x1400186dd0ef2)) (q (w 0x1a1c32f83c50622 0x122c3b2880710fa 0x145c35140718dbe 0xf8c1fe86e7121e) (w 0x182434882330012 0x8b412287810c16 0x142b486e300e2 0x1b74001836b06da))) (q (q (w 0x1a1c1e283110db2 0x122c3b2880710fa 0x223c47c40098dbe 0x1c628b8507107e) (w 0xb94420878d0da5 0xc242cb85250576 0xc84362805d061a 0xac411580710dce)) (q (w 0x1b2c1b480c5055a 0xf1418886db06e2 0xd3c36040718dc2 0x19ac206852b098a) (w 0xf84126860b0cb6 0x242478071045a 0x1d9432f8687100e 0x1b7c24583c510fa)))) (q (q (q (w 0xb403186e1007a 0xdb400285690db2 0xc36d86e506d6 0x150447e40098dba) (w 0xad4346402d882e 0x33436b84c50302 0x7340fd81f909ce 0xf0c21f858711de)) (q (w 0x22ec01683f107ee 0x15541b886cb06d2 0x3941fb402d8a2a 0x142420a82610186) (w 0xb417888490456 0x1b2c1b4851511da 0x1ca201ec55506e2 0x1d52031c3f104ba))) (q (q (w 0x1b5c32285ff0242 0x179c31e862280e3 0xb0c3c08609009a 0x31415283b8818b) (w 0x7340fc86d500e2 0xdb41b485851082 0xc1b886cb06d6 0x1c600285550dba)) (q (w 0xa9420287110771 0x1b9c03884e7018a 0x1414e826f007a 0x1b74001836b06da) (w 0x1b6c37280090586 0x114201ec6e307a6 0x23b42aa870701f6 0x1c423982b880e3))))) (q (q (q (q (w 0xbc411540718dba 0x9040388285005a 0x15a4294851508ea 0x1b2c1b5836d000a) (w 0x109436e800306e2 0x1824026402d87a6 0x1eb4086404d8f02 0x134120800506d2)) (q (w 0xdb41b583d30eea 0x18e43d7802d0006 0x1b9436d80090586 0x1b7401e829f0772) (w 0x7340fc88d2805b 0x14c42738585007b 0xa9424b849b08ea 0x18f43b286970772))) (q (q (w 0x179c3ba85ff0d0e 0x8b417b86290c42 0xdb42b48369005a 0xc1b886cb06d6) (w 0x1b9400482c30dba 0x142aa84250db6 0xf2016c6e307a6 0x1a3425c85ff0232)) (q (w 0x139c0fd84c50826 0x11b43ea83c30b0e 0x1b2c1b4802d0176 0xb0c36e800306e2) (w 0x155436d86e50012 0x2ec012402d800a 0xc002802d079e 0x132012c6db0dba)))) (q (q (q (w 0x18e431383b9054a 0x1b8c3d387170e5a 0x30c47280ce805b 0x12f425b80e1022a) (w 0x179c31e83b9053e 0xfc41f9822d05ee 0x28a038c515081e 0x2240af87590e4a)) (q (w 0x7ec2c484e70a1a 0x8a423c82630516 0xfc41c2829d0826 0x123c1e983d10db6) (w 0x104c0fd40c58dce 0x28a064c4b70b12 0x8ac040801f0096 0x32423d84790af2))) (q (q (w 0xbdc3ba808909ce 0x165c062822d0472 0x123c1b886cb06d2 0xf4c01680710dce) (w 0xf44001836d06d6 0x1b9436d82c3004a 0x12e36e80050012 0x28e11484790fd5)) (q (w 0x23f401e84130fdd 0x17fc04484e70b0a 0x8b417b86290eea 0xda402580a3070a) (w 0x1b9c24783710d96 0xdac1e9802d00e2 0x941e8800306da 0x2437286db0586))))))) (q (q (q (q (q (q (w 0x23e201ec6dd000a 0xfe41f880cd095e 0x139c43c81830a46 0x91c29b853102fe) (w 0x1c0c17b804d045a 0xee431c863d0eea 0x1c437383d3053e 0xda41e9802d007a)) (q (w 0x1b2c1b5836d000a 0xb0c36e800306e2 0xf4436d86e50012 0x99c000402d804a) (w 0x1c117860d03fa 0x189c32f82f905ee 0x122c1e2872d10fa 0x94370802d0dbe))) (q (q (w 0xc1b5836d000a 0x1b9400482c30dba 0x6a42a740018db6 0x23f2003c515082e) (w 0x962aa88ed11e6 0x16242a182190241 0x19dc25284ab08aa 0xda437187a70e2e)) (q (w 0x5bc20783fb0006 0x1c0fd802507a2 0xc1b886cb0a2a 0x11403940078dba) (w 0x243c1eb82fd009e 0x19dc31386870506 0x1bfc38b872d10fa 0x9405d81a90dc6)))) (q (q (q (w 0xdc43658569084a 0x182c34880050586 0xc36e836d06d6 0x1a1c48740258dbe) (w 0x1b8424583c510fa 0x1c36f83cf004a 0xc6430586c50d22 0xeb418b87a9062a)) (q (w 0xbcc16180010622 0x1b6c1b6836b0012 0x142b480030dba 0xda40ee40018dca) (w 0x227c28240078006 0xa441fc80e705aa 0x148411e800707a2 0x155c04340078002))) (q (q (w 0x12004c0050002 0x1c02012c0010f16 0x155c00183690576 0x1b8a016c0050002) (w 0x384067403d80b2 0x10441fa84bd0097 0x2341b182cf0456 0x6da026c29d04da)) (q (w 0x11c36a8131018e 0xf2023c6d3039a 0x1b740128523009a 0x42ab800306d2) (w 0x9600483d1000a 0x139c2c2820d008d 0x28c11582db0112 0x121c13f80710dce))))) (q (q (q (q (w 0x18f43b283b90f4e 0x1dd42ff85bf0d0e 0xbdc31486210bce 0x1b74012822d0472) (w 0x42ab800306d2 0x1c36c83d3000a 0x1b9400486e107a2 0x11c3f34025805a)) (q (w 0x82c1f8852300f6 0x8b403882b10dce 0x1c5c38182f70f4e 0x17fc2df87750f5e) (w 0xee432286390c7a 0xda436e8025053e 0x1400085570006 0x1b841e880070db2))) (q (q (w 0x9601686e50012 0x1c01288970f51 0x1e00080050dba 0x155c00183690e01) (w 0x1ed2012c0050002 0x21f432f86870072 0x24370848b078a 0x140018369004a)) (q (w 0x1b9400386df0002 0x1e28c86d28003 0x2600286730001 0x6420e82b10e89) (w 0x1f542c384d503f6 0x154c1b480bb08da 0x41a012c3710d96 0x1bfc37382410552)))) (q (q (q (w 0x146c28980170dbe 0x109401286e30012 0x1400084bf0ad2 0x5e36e80030db6) (w 0x8ac23c88b71021 0xf34421807f004b 0x941148274805b 0x1b9a012c02d047e)) (q (w 0xb627384fd10e2 0x215400780130045 0x15408c84030876 0x12f441e834f00a6) (w 0x170c34882f705f6 0x182c116880304a6 0x89412083850c1a 0xa7c31186e3004a))) (q (q (w 0x1d5c381865f0772 0x1d9443e85c90c4e 0x1b64373848b0e5a 0x147428986d30dbe) (w 0x1b84004851f0a36 0x142b48369002e 0xdac1b68001097e 0x3e36e80030db6)) (q (w 0x2428e85130f51 0x3e00086dd001e 0xbc1e6803709c9 0x147416983630bea) (w 0x42a9800306d2 0x12009c00f000a 0x5e000851b0ce6 0x154c16c867106c5)))))) (q (q (q (q (q (w 0x21c1e6800306d2 0x3c00280010aa6 0x5c0164023802e 0x9600280010046) (w 0x2428f80f30e39 0x154c04386e10916 0x139c00b86df001e 0x401184fd0dce)) (q (w 0x9408e8025000a 0x400280230a06 0x7b408b81fe8013 0x16140fd81a1034e) (w 0x22dc41f854d0d8a 0x1ea418c851309fa 0x2436c85530622 0x1b7400280010026))) (q (q (w 0x1e0a000c00306d2 0x1605a86c5010a 0x1b2c1b786db0002 0x1b7400186e906f6) (w 0x7e4040809e8013 0x2e436286d7008a 0x1b2c0048369016a 0x436d800306e2)) (q (w 0xb0c17b40038dba 0x2bc00286ca8013 0x600086dd0006 0x169a001c4e910e1) (w 0xabc1df400589d2 0x1082007c00111ea 0x1792009c4e90586 0x4637386e30022)))) (q (q (q (w 0x228406181f10135 0x5e04080a70052 0x17dc27182bb0c9d 0x2fc09582130a22) (w 0x5c09387710dae 0x11c421f8119003e 0x1b7c00884b7097a 0x4c372855b0e16)) (q (w 0xe3c3698053030e 0x1ba436d83690102 0x1b14373825d0622 0x205c40a86d910b2) (w 0x94414e8383070a 0x3c1ca801b0782 0x8e00088f5055e 0x12dc238801f002d))) (q (q (w 0x1b9438586df0022 0xe3c36981870026 0x8c05986d70102 0x1b9c36286d9070a) (w 0x216440a825d04a2 0xabc1e08311102e 0x6c1b486e911ea 0x3c1c186db072a)) (q (w 0x204400140118002 0xabc195823d0dce 0xe188800111ea 0x16642b1872f0f4d) (w 0x1b543c283470a2a 0x16fc3c987650126 0x1aa431486210bce 0x8fc161864f0012))))) (q (q (q (w 0xa4c11680030db2 0xe841128653050e 0xabc1e083bf0622 0x1b6c1ba800111ea) (w 0xe00886cb0dd2 0x9cc1ad87a70d29 0x205c12886e7053a 0x23d4157837f0036)) (q (w 0xabc1df80030002 0x1ae200bc00111ea 0x6c12e82511076 0xefa00fc8f5055e) (w 0x5c00f802386fe 0xc00088f5055e 0x447a82af0782 0xabc1d083be8007))) (w 0x2c112801111ea 0x5e00080030dca 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123153893015614),(1,1134977482559832126),(2,2535600816705830098665558319235104),(3,16712130614),(4,103367400751576146292432966),(5,16309297352),(6,136355885326525),(7,120954869760062),(8,1134993426350850110),(9,21270183533375360018037615293094092825),(10,205064556347464),(11,1135026961455497278),(12,133606435078344),(13,123708749971584),(14,9335178533710799249612),(15,76171218979795493256265856),(16,15101239504),(17,123709756670157),(19,132504104689837),(21,316949224121852815167011143736),(31,1126033510056149146),(32,139101174472872),(36,139104394944545),(37,12215263399),(40,8634116677871190278348),(47,121510599155912),(49,74962477695182193261486278),(52,132506990280809),(53,106692426456441132593840176),(55,623996742093032377856596467912),(59,15503917271),(72,9298244509318241714379),(74,1022601340835518593685573533783),(76,16175079644),(78,106115221594269),(84,137454725857499),(85,96718677547956825762275353),(88,1126006022265520285),(91,9335178535359059861672),(110,103366736668787293322403865),(119,316950433453554841513812787256),(124,340323744030949884790008968384685064929473),(134,76473708765686172443377864),(141,129206576586950),(143,9298280541963685626060),(151,9335174027361318961352),(154,1107986675685302422),(157,22199232524923278601519706896133699736705826275353),(158,135256239177911),(161,616568497468228793135233958096),(165,1139543212648243401),(172,76171514222288910174322900),(196,8356830640249743220153587906314320),(198,131954348851368),(207,136902151184556),(213,1116994424628682904),(217,869298644481482785),(223,1121528814205984976),(231,1134992872366907451),(260,16106659889),(285,940873120095347694268727517276),(343,15101231313),(419,1117016417008984216),(450,1053962173532438726),(452,139103053766856),(453,76171551088751611135893706),(455,1499290),(457,139103322218696),(463,1121516716154904639),(492,940910294674999323506372214813),(529,1117024664621220033),(538,135252279746738),(564,1107986675685089430),(575,232760536037206414168659542038),(614,1094504467595583658),(617,9076834013896502558870),(620,1121530463808970968),(642,127008023134358),(702,132506252378321),(714,1945625415150977086),(725,132506252443860),(728,14056995511447220584504),(730,213308745809960),(731,224853617901608),(732,7018322854652733431032295319101466),(733,2941239),(734,16309346523),(735,3547451),(744,3547421),(748,16779206710),(753,2332704912893443004169322554933270),(755,3449175),(759,2974011),(760,1139544861244612796),(761,114852675792889122835365948),(764,9224425985283003400346),(767,3547457),(768,3187043),(773,222656742391880),(774,224306009833544),(783,12987016787982040104985),(785,12987016787982040104992),(789,8670992152169519997106),(790,1697920838911279154),(801,1035947225669828810),(804,16510771419),(805,16309379303),(810,2454451367624149564049094705676313),(814,3383659),(825,16980558067),(831,623996742093032377856596476104),(833,120958896808076),(836,3449203),(841,137453719216333),(845,136901681422399),(846,118209983471679),(853,869295894696362141),(854,16779108406),(859,14056963983500848717912),(861,594281945740359472264587493436),(868,1116976274834137143),(872,138548934615101),(892,14832836817),(894,15101198429),(895,16108011631),(897,3449209),(900,21270102391356941145946674840776343600),(901,1094503917638443206),(902,1835103),(905,1108019113425944726),(909,869298643475431581),(912,3099395317540793450536),(916,74962477695182193261347014),(917,119311240405195),(921,16779256039),(922,12482781247),(923,1135043461982617785),(924,14020088512500382261301),(926,1108003719860527254),(927,309521583996834513706558095408),(930,1139543212648366288),(931,123709018415257),(932,2596457949339663019897467078934560),(933,16175079640),(939,3514721),(940,3383643),(941,37783101318056363772248104),(942,9298028310144627409052),(944,16980386008),(945,127008023118026),(947,15101296845),(950,1013431426891808968),(951,9298244509318241820880),(953,968375087236792470),(954,3383639),(957,132506252378205),(959,3416445),(960,213310893555784),(961,1261721),(962,1532057),(964,12886392895),(965,16980558043),(967,1139548160517677269),(969,3416411),(970,76473782579687914410311897),(971,12654889823513367691290),(973,1013426478351188166),(977,132505715417264),(978,3481969),(979,16108044399),(980,136353803935833),(981,792357793225239775847945584665),(983,3383667),(984,1761434),(985,2596457949339478421835846236176416),(987,1126002723596443802),(989,15101264077),(994,12953518141),(995,623980117333645621126086623388),(1005,16510705851),(1006,76473819464168862306328774),(1009,1117027414004408500),(1010,213862662848611),(1012,1126020867820241083),(1016,132506252443864),(1022,114852675792884724251983932),(1024,137453719216330),(1026,911162559152462536124947628080),(1028,132506252443863),(1030,9076793497994342834326),(1031,123709756735701),(1032,9150670557827942711496),(1034,123709622509772),(1035,136904298930380),(1036,9076811512392449573014),(1038,123709890977992),(1040,480520079303741507202349707911987437731920),(1041,15101296843),(1045,12953493680),(1046,106115221561517),(1047,15101296841),(1049,14631485535),(1050,9224430488882630729882),(1051,9298244509318174679241),(1053,129207314809030),(1055,1121531563521802409),(1064,1085497268139204777),(1067,1121530463204991160),(1078,85768417288283),(1079,16980533463),(1083,15436488871),(1084,139101174431901),(1086,1873567821113049150),(1087,98967926177929),(1090,16510771435),(1091,16309379287),(1100,111528129662833258088038480),(1102,12953452601),(1107,16779206887),(1109,136903762043084),(1116,12886425663),(1117,136903761952921),(1121,76171514204273961841959128),(1123,623997346814250652546679603410),(1130,106390195001530327535157336),(1135,12482764855),(1141,1135041812513849533),(1145,1139547611365474472),(1146,15101239424),(1147,16980558059),(1152,9224493567318719021266),(1155,102262970490909),(1158,10201341985),(1161,12483698859),(1164,1139547611365736648)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1243021 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xda435d813b120d 0x17fc3d586d7077e 0xa7413987a70b2a 0x7c37386d90d8a) (w 0xcec194833d04a2 0x1b2c37488f5055e 0x1b9400582250022 0xe00b80010006)) (q (w 0x144c20c8143023d 0xc1e04011844a 0xe00088f5055e 0xc00bc393077d) (w 0x7e00088f5055e 0x432012c0010676 0x14c35640298726 0x179c43e82f90dfe))) (q (q (w 0xda41a8862f0f26 0xa741618263001e 0xcf412886d90d8a 0xabc2aa80290652) (w 0xc44000800311ea 0xe12007c6e5004a 0x7c112802584a2 0x447a82af001e)) (q (w 0x52c1c2400f8db6 0x7c016c22504a2 0x447a82af001e 0x23d415783c10006) (w 0x61c2ec400f8002 0xcf4362833b0dce 0x1bfc1fe802b0016 0xabc1c2870b0dbe)))) (q (q (q (w 0x894001855311ea 0x94412e83110dc6 0x3c005833b0dce 0x23d415783c10002) (w 0x74012401f8002 0x7c1e08025844a 0xabc00785530016 0x3e000800311ea)) (q (w 0xc0078381077d 0x600088f5055e 0x151c001c0410431 0x3e25d84b701da) (w 0x11ec2bc819f0431 0x1532007c00f003f 0x1042c1402b8a12 0x1d14236841b0a82))) (q (q (w 0x106c2a080b6805f 0x1042848584807b 0x12f423d81250186 0x160a01ec03d096e) (w 0x150411580410526 0x116173825d0836 0x161c2c284791231 0x11e20c841b0082)) (q (w 0x67c06185090aa1 0x12dc25e847b024a 0x160c09188f2809b 0x85a02ac0410976) (w 0x15423d84b1033e 0x156026841b0082 0x151c20d8041042d 0x14242c44059896a))))) (q (q (q (q (w 0x214409180410186 0x7c37c80590972 0x160c176822a80b3 0x106c0238041051a) (w 0x160a038c259095e 0x48c02080c30a12 0x152a03dc4b910a2 0x4940cf80c30a12)) (q (w 0x78436a407f8246 0xf6007803c8103 0x1141158293096d 0x3c01e82e7004a) (w 0x169437385ad0dae 0x16a4371859f0dd2 0xb0c3ba80dc801f 0xecc37286d30c72))) (q (q (w 0x152c1b885130a32 0x11ec0fc819f0d96 0x1b14283878f0b0a 0x8ac03880490db2) (w 0x1be402c88ab1176 0x3c14f82ad0562 0x16b436b86db0622 0x167c37485a50dce)) (q (w 0x30a007c5a90dc6 0x12ec091819f0056 0x1342cb801f0836 0x1042c4402580aa) (w 0x7e2cb801f107e 0x16142a881a50081 0xf8200fc01f00e2 0x13c11681710b76)))) (q (q (q (w 0x178a015c80d060e 0x4c401586d900a6 0xf1403e86d30d8a 0xfec0bf8197034e) (w 0x153437286e10daa 0x154c2aa85590a92 0x67a015c3690b2e 0x1c403d855108f6)) (q (w 0xe6417186cb0056 0x141c26c86df003e 0x9415682b10456 0x1b9c37186e9001e) (w 0x16942d4859f0dae 0x1b6c000858b0b5a 0xa4c0df8642801f 0x205c19583bf050e))) (q (q (w 0x1b8c159859b0dce 0x3c36e80010b3a 0x167437182b30782 0x3c36e80010dd2) (w 0x205c1c987668057 0xac00786dd0676 0x168c04c86e28093 0x1b7400080490dce)) (q (w 0xacc0168393001e 0x12437385a30dc6 0xac00786dd0002 0x3c36e802b0ec2) (w 0x1b740118816801f 0xa8c00a40238b3e 0x131c1d982bf09f6 0x179c344875705f2)))))) (q (q (q (q (q (w 0x4c421b86610cca 0x50436a83c500a6 0x72437286df0da6 0x145428c80fd0186) (w 0x15fc131835d0a26 0x45409280af08aa 0xa7436286d900fe 0xcbc3d186cb096e)) (q (w 0x11412082510682 0x1b841b48389071a 0x1b5c371802f007a 0xc442c585ad0b52) (w 0x5637485570a52 0x1b7440b83810d25 0x8c3748557002a 0x205a00ac00f0002))) (q (q (w 0x17bc0dc40238556 0x1b4c1e28131086e 0x146436f86d50dca 0x79c13180791202) (w 0xd8c2a58857039a 0xb840cf858506be 0x115423d86e105d2 0x11c097801d0456)) (q (w 0x1b8c37482ad0aae 0x16b42d4859f0dae 0x95c37c80230dba 0x3c000858b002a) (w 0x1b8c1c08098802b 0x166c2d186dd0dd2 0x400a86e70b4a 0x943744015801e)))) (q (q (q (w 0x167c36b86e70dc6 0x762d685a50b52 0x8e2cb855d02b1 0xe241158507003d) (w 0x1b8c37482ad0562 0x16a42cf801d0dae 0x145c07c401d8b5a 0x5640118273079e)) (q (w 0x4420c811f1186 0x16742d086e30dae 0xdf41bf86e90456 0x7436e83bb0702) (w 0x4440782ae8023 0x1fc2008c01d0dba 0x1b7437486e30702 0x1b9c2d2859b0b46))) (q (q (w 0x400780150022 0x874076818c8003 0x2264255400f8a8e 0x3c12e84228023) (w 0x1ccc27383d8801f 0x188a00ac58f10ae 0x1a00ec2a900d6 0x57436a854b040e)) (q (w 0x1840bd400783c2 0x81c3698519003f 0xffc3ad40238daa 0x5427884ef0dbe) (w 0x1e943bf84ab0ae6 0xed400e863f0c76 0xaa4365837b015e 0x34c070802303ca))))) (q (q (q (q (w 0x87408c81110186 0x1b8c2c8858f0dca 0x1c0e683110dd2 0x2bc3a440078002) (w 0x4f4369401586f6 0x1b2c0f286d5040e 0x144c2a584e7002a 0x163c10c81cd000e)) (q (w 0xc4436e86e90002 0x14fc3ed4007801e 0x7422b86e10d36 0x1b1410d8119016a) (w 0x1a6c0cf81a703c6 0x42c8858f000e 0xc4436e86e90dc6 0x38400f86d2800f))) (q (q (w 0x7c436a80c3040e 0x1b2a007c11103ca 0x13a40078025802a 0x734000858f0dca) (w 0x3e10e8311110a 0xaa436f83fd0e11 0x1b5410386d30a46 0x4642c8858f03ca)) (q (w 0x42c784e9004a 0xaa40084025839a 0x1b540f286cb06f6 0x1b7c36983fd040e) (w 0x94372851b0a3e 0x46400085910b1e 0x16c486801c8023 0x81c07086d302f6)))) (q (q (q (w 0x7940f886d50186 0x46400085910b1e 0xaa425440258222 0x15d435887a50057) (w 0x115c01286cb06f6 0x464008800f0dc2 0x42c8858f043a 0x1b7410c81cd0622)) (q (w 0x2c2007c6e30dce 0x1b4c10386d50ac6 0x292008c18f029e 0xec4362836900da) (w 0x30c08982a90c3e 0xc442c78011004b 0x46000821b01d2 0x4642c884570055))) (q (q (w 0x13a429a869f0f4a 0xae0bf80010b1e 0xdec016c0af0769 0xac37080110d96) (w 0x13a429a86a10eae 0x86c0bf83110b1e 0x229c36f402b8002 0x18f4381853707fa)) (q (w 0x42c7855b0022 0x1b52008c17f0622 0xf242af843901ea 0x183430085b70b32) (w 0xa8427a84f30f02 0x12a429a8407080a 0x19743d28703094e 0x163c31c863f0c7a))))))) (q (q (q (q (q (q (w 0x1b7c28d84570b22 0x2c2017c6e50e7e 0x1b4c10386d50abe 0xbc012818f029e) (w 0xc442c780110dc2 0x86c074811902fe 0x4601586e50002 0x1e94012c2a90955)) (q (w 0x16442c785370d3e 0xf60bf83110002 0x192c370802f0059 0xdec01e83fd0dbe) (w 0xac37280110d96 0x42c7821b0232 0x1b4a008c17f0622 0x1b5406182070326))) (q (q (w 0xae0aa81e503ea 0x1162c784e901dd 0x1d5c2ba84a10761 0xf434c86a10efe) (w 0xc44000858f0a6e 0x235201ec37b02fe 0x115c2ba86b30eae 0xff436f864b0dc2)) (q (w 0xdec02286e5007a 0x440e6802b0d96 0x5fc18880010b1e 0x15d424f85368023) (w 0x1b9c008800e807b 0x1b7437486e3000e 0x13d4279875a800f 0x16442c78024801f)))) (q (q (q (w 0x101c29b80db0023 0x81c04040258b1e 0x146407686d30186 0x874088854d0aa2) (w 0x101425540478432 0x1262c8858f054a 0x1b9c0248025001d 0x15cc2ba84e7008e)) (q (w 0x18f43d2877f0e06 0x4642c7863f0c76 0x410c81cd043a 0x96000858f11aa) (w 0x214026c38f0da5 0x1b2c0f286d5040e 0x14e1b7837b0db6 0x30c02e815b00e5))) (q (q (w 0x3c19080d30d8a 0x11c37387a90092 0x1dfc2b9857509ce 0x163c31f863b0f4a) (w 0x73410e81110232 0xeda024c21900a6 0x38415480230366 0x163c023815d0186)) (q (w 0x410c821d0222 0x1d4075818c8047 0x1ea419086c500ba 0x9402480230dce) (w 0x410e821900a6 0x1f41a940238dc6 0x11e28f8884804b 0x1ba2024c5190a9d))))) (q (q (q (q (w 0x8e00386dd0046 0x1b842b1808b1069 0x1b1405a801d08ae 0x163c34d819f034e) (w 0x7608c80010b22 0x1b94325802f0dc1 0x14d41fe84e90dbe 0x163c31e87030a6e)) (q (w 0x1b9c46a802f8002 0x163c10d8119003a 0x67a00ec17f0002 0xf202ac69b03c6) (w 0x18f4017877f0e06 0xb4000858f0c76 0xac36580550dce 0x42c7801d039a))) (q (q (w 0x44c050401d82fe 0x4a2015c19f073e 0x3a404280a10226 0x14c36d86cb0436) (w 0x741b4836f06f6 0x1b6a00ec6e30002 0x20d403c839f0b72 0x1d6422b86e10ac6)) (q (w 0xedc28b86391042 0xc6415480b50db2 0x1a6c0cf81a70d8a 0xb600085910b1e) (w 0x1b4c10387850da9 0xc84362802f832a 0xac365403d8dce 0xda41b7837b0db6)))) (q (q (q (w 0xf402a821b005a 0x8c3718001003a 0x1e00386dd0dd2 0x201200ec18b0dd9) (w 0xe441154023890e 0xb0c3cb402b872a 0xb9c3b640098012 0xf62b287e8805b)) (q (w 0x165c1e684e30a4d 0x166269877280a7 0x2fc05e80e10f8d 0x9d202ec17701a2) (w 0x16c411d406b888e 0x1c60f180c280db 0x1b5a03dc2070da5 0x22c39a402f805e))) (q (q (w 0x342017c02f0f06 0x2b4362407f8a0a 0x38c03f40818d96 0x19c01b803902fa) (w 0xaa432a40398a4a 0x19c01c80a680ff 0x1b8c05a807e8073 0x1b9c36286df0dba)) (q (w 0x81c01c86d280ff 0x21c46f86ea810f 0x22c3d840398072 0x1b941ba8044810f) (w 0x22636586e90dce 0x24e1de87bb0741 0x3f201cc0870071 0x3043db81c30ac6)))))) (q (q (q (q (q (w 0x163c0094099829e 0x11fa009c31b0b26 0x138c372409b8b26 0x2660188098813f) (w 0x24c1ba83110135 0xd3403c80830d96 0x20e2c788f50dd2 0x1c04180330385)) (q (w 0xb0c06180270216 0x157c10d86e501d2 0x9e02785930ab2 0xc4027c033038d) (w 0xe436c8789004e 0x159402740278132 0x9e01386db011e 0x21441d0882f000d))) (q (q (w 0x642208225044e 0xfc27385f909c6 0x3c404480ef0abe 0x30c01a831b06ea) (w 0xcc37386cb0dd2 0x7940f381e303c2 0x29c01381cd00aa 0x5fc3c485930b1e)) (q (w 0xbc36280390db2 0x27a00cc34d0116 0x18ac1b4800d008a 0xd42fc831b007a) (w 0x79c01986e70dd2 0x29c01381cd00aa 0x22c00c86db0aca 0xbc01c86d90d8a)))) (q (q (q (w 0x17e200cc78902fe 0xd4019836704e6 0x9e3c480a70aca 0xefc32183ed0715) (w 0x23d41578093053a 0x1f6c0618125000e 0x79c04385930b1e 0x6410e81e103c6)) (q (w 0x78403840318f12 0x2c401840358f12 0x13c2fc80330f12 0xc601980270f12) (w 0x23d437388eb0a95 0x1b1437280070026 0x1ba409280ed0da6 0x156410e8219006a))) (q (q (w 0x15c01885970abe 0x643c485930b1e 0x21c36c80270db6 0xb9c1d04013814e) (w 0x1c41183c1050e 0x9c2c98125052e 0x1e240f381e50026 0x643c4821d006a)) (q (w 0x22c00c87890432 0x89411383a08027 0xda40364019905e 0x163c1e083bf0622) (w 0xbc039402789d2 0x1b9c18d86d88063 0x1b4c36285190a4a 0x65c0244035840e))))) (q (q (q (q (w 0xc2c01d8772807b 0x1b64033873c8077 0x96401e86e70636 0x23d43dd83c10456) (w 0x19c01d403d8622 0xc6437386d90d36 0x1b1401e86dd0642 0xc4401a807b1172)) (q (w 0x21fa01ac58f035a 0x86410e811102b6 0x1b4c02d803100ea 0x6b401783111172) (w 0x7a018c035040e 0x15f409440358b2e 0x8e2ce80228077 0x1ff201ec59b0be5))) (q (q (w 0x1c34003403f8b3a 0x1262928058800f 0x52027c5a10f65 0x1c3403f40158b3e) (w 0x15e2d1818880ab 0x2202cc5a30475 0xea404a40098752 0x1bbc0ef804e80db)) (q (w 0x1ce22c872080e3 0x1d625d81170185 0x87410d882b0326 0x6b445c829f00f6) (w 0x20e030813480ff 0x22e2044c08d071d 0x14dc373408d835a 0x30a047c17f032e)))) (q (q (q (w 0x14da049c193031e 0xee431e870300d2 0x24c08b80810dce 0x86c0bf802f032e) (w 0xc42c9858f043a 0x24a034c07f00f6 0x1fe10e821b03ea 0x872040c42f0379)) (q (w 0x1fc0344099832e 0x6a034c07b011a 0x65c03a8347056e 0x20ac01780390326) (w 0x1ec2c7821d0436 0x1a436e4075811a 0x264046406980ea 0x11a41c7407580f6))) (q (q (w 0x13a400a409980c2 0x56018859303b6 0x11e37280470dc1 0x20bc1b4803d007e) (w 0xe40e683470036 0x1ec10e821b005e 0x14dc34c877f011a 0x1b9c03486e307fa)) (q (w 0x1c018858f00ea 0x26e2b48069011a 0x15a403480070119 0x11432486e480d3) (w 0x6c00c882f06d2 0xbc01c81cd068e 0x1a410e821b00fe 0x15a404d86df0a46)))))))) (q (q (q (q (q (q (q (w 0x23403d80310b1e 0x24a034c0750dce 0x1ba410e821b03ee 0x2274046807b00d2) (w 0x244c2664069811a 0x18041e384c70dca 0x1b840d781470b6a 0x6b401184650ae6)) (q (w 0x1644254845507a6 0x1d62c780690232 0x1f1203fc8f70dc1 0x23610186d702fe) (w 0x1b140a480430e41 0x5ec057805b012e 0x7e402086cb01c2 0x1ea021c17f0432))) (q (q (w 0x116c0218079071e 0x148c10186d708b2 0x1ba432285d100f6 0x1ebc3bf8075011a) (w 0x12a420384050a5a 0x4642c8863f0f4a 0xec431d863900d2 0x1fc018858f0b26)) (q (w 0x148c29680750dd2 0x1dfc31c87af00f6 0xec431f87a50c76 0x101c2c780310b26) (w 0x51404086e08087 0x1b9427c864b03a6 0x75c08181bc80b7 0x16c27684c30b6e)))) (q (q (q (w 0x9ec306860b0d22 0x164c012835505ba 0x1d6291878a80b7 0x1b6a02dc07d00b5) (w 0x1ec365805b00ea 0x18e43ac86450b7e 0x1c0c29a800f0dd2 0x18fc3d284a90c7a)) (q (w 0x164401885930762 0x16e2c780690232 0x1b8427584ed00e5 0x154c2aa80ff0dca) (w 0x7e443c85830126 0x139c00786e900b6 0x101c20280430a6a 0x1c0c10186d700f6))) (q (q (w 0x1e9425484550c7a 0xc42c983b10c7e 0x163c03481190b22 0x7c0668002801f) (w 0x3c373869b000e 0x148c10186d7035a 0x3e1d5848f00f6 0x4a4021c0e1003d)) (q (w 0x1b5c24785230126 0x16e03d80690406 0x1b6c1b886830d95 0x1c1b485870aae) (w 0x16c0888113022a 0x1a41d582a9001e 0x3e24782030dae 0x6c42da87e50871))))) (q (q (q (q (w 0x1dfc2ba873900b2 0x8c33b86790cba 0x4642c8858f08ae 0xb0c316402380d2) (w 0x11436d8535035e 0x1664372856109d2 0x5fc29180310c96 0x20bc1b486d90dce)) (q (w 0xbc01c83470036 0x1b5c2c7807b032e 0x19241c240598406 0xf0401382510dca) (w 0x1643708023053e 0x1b9c0bf852307a6 0xd1c00d882f06d2 0x1ec0cb802f0072))) (q (q (w 0x8e10186d70b1e 0x9e03d85230ce5 0x242c1822d0fb9 0x1f401386e50a1a) (w 0xe5c1c086cb0db6 0x20bc1b480230dd2 0x1b641a384070036 0xbc0cb80390dce)) (q (w 0x3fc08881150432 0x148c03480310182 0x80c36b83fb00f6 0x163c00786dd11ea) (w 0x1a402180408013 0x1b5c10c807b0a46 0x33438d40238406 0x94432483f70032)))) (q (q (q (w 0x24c10c85230016 0xb2005c29f0782 0x16641f8856704a2 0xf041df800b07a2) (w 0x1ac43d284a9053e 0x16443708457007e 0x148c2c780690232 0x1ba40d68219039a)) (q (w 0x80c36b80930046 0x1a7436c400b80f6 0x940a882c302f2 0x6b42c986cb0402) (w 0x1ec10186d70126 0x30c07080348033 0x1aa43ac801903e2 0x215c36d86e7007a))) (q (q (w 0x166437288eb0ac2 0x148c034800b0c96 0x8640e6858f11ea 0x1b5c04980230dd2) (w 0xea005c07b0406 0x2c1b483bf0086 0x1b7447a80090126 0x1b5c034858f001e)) (q (w 0xfec03d85230406 0x8640a884348013 0x30c03d80930a46 0x243718123024a) (w 0x2603482030dae 0x86408880230401 0x80c36b81ad00d2 0x1a408c80108017)))))) (q (q (q (q (q (w 0x163c047400f8012 0x80c36b807b0062 0x1d5c05783b88023 0x1b8c154800f0d02) (w 0x6601885930b1e 0x1ec29180830015 0x18c1ad806a8017 0xefc2cc8251053a)) (q (w 0xd1c14f801b0782 0x643d286dd0956 0x44091869f0dc6 0xbc0cb80930072) (w 0x4642c8858f0016 0x148c10186d700d2 0x2e365800900f6 0x21e433d87030021))) (q (q (w 0x1b5c36e8007001e 0x1b8c00580090406 0x1ec2918098801f 0x1ba402c83848033) (w 0xe5c1c1829f0472 0x6c3d2882f0956 0xe400883470d3e 0x3c00c802f032e)) (q (w 0x1ec2c8858f0dc6 0x2c00480690232 0x1aaa004c2030dae 0x2409181250126) (w 0x1b5c034807b0016 0x23d42d540098406 0xe84128883a8017 0x12dc3b7846f0036)))) (q (q (q (w 0xfec005803b0782 0x15cc35787030a62 0x1b9437384e90ef6 0x54402e851f0a32) (w 0xc10c86e9039a 0x24018858f11ea 0x24c09280c3013a 0x1b5c03d80690246)) (q (w 0x1b9a005c1ad0406 0x147c28c86e5002a 0x864374815100ba 0x27436580090006) (w 0x48c04981250186 0x80c36b807b00d2 0x2e00586dd035a 0xc10c815100b9))) (q (q (w 0xe05f818f013a 0x3e03d804300d1 0xc007882d0185 0x1a410186d70012) (w 0x1b92007c1ad00f6 0xe14018888500da 0xda414f83c104a2 0x6c3d2882f0956)) (q (w 0x441a386970d3e 0x1b9c36c83fd00aa 0x5fc01781970072 0x1ec2c8858f001e) (w 0x80c36b80690232 0x2c37180090dbe 0x3840ba400f8db6 0x1841c7818d006e))))) (q (q (q (q (w 0x164c04a86970022 0x80c36b80690062 0x1b6428f86e50db6 0x146437383fd0a4a) (w 0x2436f807b001e 0xefc1b4800b0dc6 0x1bf40364015853e 0x23d400a8057055e)) (q (w 0x1b5c01885910b1e 0x147c37286db0406 0x1b9c1fe85250db2 0x1b7c03d800f0a32) (w 0x5600586e30012 0xec4008887910d9 0x1a0433d87570e06 0x164c2c8858f0956))) (q (q (w 0x1b5c03481190062 0x1b7400382a90406 0x146437383fd002a 0x1b5c03d86db001e) (w 0x1b8c00486df0406 0x65c02a400f8016 0x1b5c03d817f005e 0x7a008c0090406)) (q (w 0xff4373851910ee 0x188c31f87a50956 0x4443c86cb015e 0x163c36e80070552) (w 0x1ec01885930b22 0x80c36b80690232 0x2c37180090dbe 0xef43958800800f)))) (q (q (q (w 0x461c08557077e 0xe3a00ac5190131 0x660888201010a 0xda427486b70079) (w 0xec28f83bf0dca 0x1b9c00c80bf0006 0x44400886e9002a 0x1b8c36f8219039a)) (q (w 0x11439f80468007 0xe0436586e903b6 0x6c41783690706 0x65c01c83470dce) (w 0x23d4001817f005e 0x2c371800f000e 0x46403d80310b1e 0x80c36b81ad00d2))) (q (q (w 0x1c32001c0090dbe 0xba439b40078782 0x2e1bf86928013 0x1b1a007c3bf0e19) (w 0xeea008c6c9003a 0x154c00440158702 0x2042004c4e509c2 0xe1414e82250512)) (q (w 0x7601b80488033 0x1b9437486d10009 0x1b3200fc593000b 0x13a011c59300e2) (w 0xa72011c023039e 0x1c341918303055e 0x164c0c58022804b 0x45c3f185f08047))))))) (q (q (q (q (q (w 0xe042ab87950182 0x9c0548480804f 0x1c3400583810f2a 0x224419400b8aae) (w 0x19c00e838e804f 0xa4c33f401d804e 0x6600c82371022 0x9cc037825d0121)) (q (w 0x8e400d402f8c86 0x16342cc835b053a 0x1c341bf801d0a46 0x1c4a018c833001e) (w 0x1ca201ac3d100ca 0x17c08d80351012 0x1dc1958329102a 0x148c3868763047a))) (q (q (w 0x2062018c031003a 0x1c3403382ab047a 0x9c018801d0a46 0x9e1378814803b) (w 0x94441d8837005d 0x1d8c1438050805f 0x5438640198032 0xc640e83be802b)) (q (w 0x138427380b30045 0xbfc1e680a7006e 0x1e6c0158763004a 0x841b4851d00be) (w 0x1c341e0832d0d8a 0xb5c46340238abe 0xd628e8763079a 0x8c01a82871029)))) (q (q (q (w 0x1ba438683c10042 0x2400682188047 0xf34053803709c2 0x1e6c3b1802505fe) (w 0x1c34010800700be 0x8c36b80098a3a 0x1b1400880aa8047 0x1ad42ff83c1065a)) (q (w 0x1b3c36b81df007e 0x6401580090de6 0x164c01186f50de2 0x21bc1b4801d0e1a) (w 0x159a004c70d077e 0x1e6c1808599010e 0x2438683c10042 0x2400b870c8013))) (q (q (w 0xac059801e8013 0x221c38680290d8a 0xc441df801d0022 0x1b9c386832d0646) (w 0x3040d5875c802f 0xac149844f01f6 0x5c36b87db077e 0x1d8c14e83cf0602)) (q (w 0x7401388150052 0x1c34191832d110e 0xefa004c009000e 0x1c004870d005a) (w 0xc438640099066 0xca41e040098012 0x20cc00bc0090e1a 0x5200fc5bd0033))))) (q (q (q (q (w 0xe04017400b8016 0x89c38685ab0e96 0x5600b80190012 0xcc29a84e700a5) (w 0x84c2fd80a70e06 0xf3410480b3118e 0x190c41d835906ba 0x164c2c6831104a2)) (q (w 0x5c0048227003a 0x6400f855d002a 0x4438686c50782 0x1c340078381003a) (w 0x2438687470032 0x1cdc10c400f8dce 0x29c0198053001a 0xe0441d835906ba))) (q (q (w 0x192441782510c86 0x7c00786d7000e 0x24113801d0e1a 0x12006c0170032) (w 0x342c983110166 0x6438683830782 0x1b1400e80110dce 0x33c071821c800b)) (q (w 0x166429383f50096 0x20ec14e83d106b6 0x1b5c003825d04a2 0x64004801d000a) (w 0x1c341df800d002e 0x540058018800b 0x1d1c0024007801a 0x163868009000e)))) (q (q (w 0x1c341e0832b1065 0xdfc00d4007800a 0xcec1df858d000e 0x1638680050782) (w 0x142c688f5055d 0x1b52000c0010e1a 0x1600181630026 0x134001808b0da9)) (w 0x1000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h59 h61 h71 h79 h80 h95 h97 h103 h111 h114 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u103 (R u79 (R u71 Z335 71) 79) 103)
  have u69 := (R u103 (R u79 (R u71 Z341 71) 79) 103)
  have u67 := (R u103 (R u79 (R u71 Z344 71) 79) 103)
  have u87 := (R u103 (R u79 (R u71 Z346 71) 79) 103)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u8 := (R (R (R Z3900 u23 23) u72 72) u87 87)
  have u17 := (R (R Z3981 u23 23) u87 87)
  have u81 := (R (R Z3982 u23 23) u87 87)
  have u33 := (R (R Z4020 u23 23) u87 87)
  have u50 := (R (R Z4026 u23 23) u87 87)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z406 73)
  have good : Claims4 f s1243021 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1551,Z2655,Z3620⟩,⟨(R u79 (R u73 Z645 73) 79),(R u34 Z1917 34),(R Z2802 u114 114),Z3831⟩,⟨(R u18 Z1077 18),Z2204,Z2995,(R u18 Z1077 18)⟩,⟨Z1400,Z2358,(R Z3224 u128 128),Z1400⟩⟩,⟨⟨(R u8 Z365 8),(R u34 Z1723 34),(R Z2697 u114 114),Z3718⟩,⟨(R Z721 u80 80),Z2025,Z2875,Z3863⟩,⟨(R u8 Z1202 8),Z2242,(R u127 Z3061 127),(R u8 Z1202 8)⟩,⟨Z1436,Z2380,(R u63 Z3268 63),Z1436⟩⟩,⟨⟨Z471,Z1799,Z2733,Z3762⟩,⟨(R u82 Z910 82),Z2070,Z2921,Z3885⟩,⟨Z1288,Z2269,Z3111,Z1288⟩,⟨Z1481,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3341,Z1481⟩⟩,⟨⟨(R u79 (R u73 Z550 73) 79),Z1850,Z2763,Z3805⟩,⟨(R u82 Z997 82),(R u98 Z2145 98),Z2962,(R (R Z4029 u23 23) u87 87)⟩,⟨Z1337,(R Z2324 u111 111),(R u127 Z3164 127),Z1337⟩,⟨Z1527,(R Z2615 u59 59),Z3572,Z1527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1606,(R Z2670 u50 50),Z3637⟩,⟨Z654,(R u98 Z1937 98),(R u63 Z2811 63),Z3837⟩,⟨(R u18 Z1094 18),(R Z2218 u111 111),Z3004,(R u18 Z1094 18)⟩,⟨Z1410,Z2363,(R Z3229 u128 128),Z1410⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R u98 Z1739 98),Z2703,Z3724⟩,⟨(R u8 Z788 8),(R u8 Z2031 8),Z2883,Z3873⟩,⟨(R (R Z1231 u72 72) u87 87),Z2254,Z3071,(R (R Z1231 u72 72) u87 87)⟩,⟨Z1440,(R u63 Z2394 63),(R u63 Z3272 63),Z1440⟩⟩,⟨⟨(R u73 Z491 73),(R u34 Z1810 34),Z2745,Z3767⟩,⟨Z937,Z2093,(R (R Z2935 u59 59) u61 61),Z3938⟩,⟨(R u18 Z1302 18),Z2274,(R Z3118 u128 128),(R u18 Z1302 18)⟩,⟨(R Z1497 u95 95),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3397,(R Z1497 u95 95)⟩⟩,⟨⟨Z588,(R (R Z1874 u33 33) u39 39),(R Z2778 u50 50),Z3813⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z2966,(R (R Z4033 u23 23) u87 87)⟩,⟨Z1346,Z2329,Z3177,Z1346⟩,⟨Z1532,Z2623,Z3579,Z1532⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1630,Z2679,Z3644⟩,⟨(R u73 Z663 73),(R u98 Z1944 98),Z2860,Z3848⟩,⟨(R u82 Z1113 82),Z2223,(R Z3017 u114 114),(R u82 Z1113 82)⟩,⟨Z1424,Z2368,(R u63 Z3245 63),Z1424⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1766,Z2712,Z3738⟩,⟨Z793,(R u103 Z2043 103),Z2898,Z3877⟩,⟨Z1248,Z2258,(R Z3092 u59 59),Z1248⟩,⟨Z1449,Z2456,Z3318,Z1449⟩⟩,⟨⟨Z521,(R u98 Z1827 98),(R Z2750 u119 119),Z3787⟩,⟨(R (R (R Z966 u67 67) u81 81) u87 87),(R u73 Z2100 73),Z2943,Z3960⟩,⟨(R u82 Z1319 82),(R Z2297 u61 61),(R Z3123 u128 128),(R u82 Z1319 82)⟩,⟨Z1504,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3458,Z1504⟩⟩,⟨⟨(R Z613 u80 80),Z1886,Z2783,Z3820⟩,⟨(R u82 Z1011 82),Z2166,Z2972,Z4160⟩,⟨(R Z1364 u59 59),Z2333,(R Z3199 u61 61),(R Z1364 u59 59)⟩,⟨Z1538,(R Z2641 u119 119),Z3595,Z1538⟩⟩⟩,⟨⟨⟨(R u8 Z249 8),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2690,Z3665⟩,⟨Z695,(R u103 (R u71 Z1991 71) 103),Z2866,Z3859⟩,⟨Z1182,Z2230,(R u127 Z3051 127),Z1182⟩,⟨Z1429,Z2374,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128),Z1429⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),(R u103 Z1778 103),(R Z2722 u61 61),Z3758⟩,⟨(R u8 Z797 8),(R Z2063 u72 72),(R (R Z2907 u119 119) u128 128),Z3881⟩,⟨Z1268,Z2265,Z3099,Z1268⟩,⟨(R Z1470 u61 61),Z2460,Z3333,(R Z1470 u61 61)⟩⟩,⟨⟨(R u73 Z542 73),(R u98 Z1837 98),Z2756,Z3794⟩,⟨(R u18 Z974 18),(R u73 Z2109 73),Z2953,(R (R Z4023 u23 23) u87 87)⟩,⟨(R u82 Z1329 82),Z2307,(R u127 Z3154 127),(R u82 Z1329 82)⟩,⟨Z1509,Z2600,Z3496,Z1509⟩⟩,⟨⟨Z618,(R u34 Z1906 34),Z2793,Z3827⟩,⟨Z1058,(R Z2193 u59 59),(R Z2990 u50 50),Z1058⟩,⟨(R Z1390 u95 95),Z2343,Z3212,(R Z1390 u95 95)⟩,⟨Z1542,(R Z2646 u119 119),Z3615,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u63 Z1557 63),Z2656,Z3632⟩,⟨(R u79 Z647 79),(R u34 Z1922 34),(R Z2804 u114 114),Z3832⟩,⟨(R u18 Z1083 18),Z2205,Z2997,(R u18 Z1083 18)⟩,⟨Z1401,Z2359,(R Z3225 u128 128),Z1401⟩⟩,⟨⟨(R u8 (R Z374 u7 7) 8),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2699 u114 114),Z3719⟩,⟨Z722,(R u8 Z2026 8),Z2878,Z3864⟩,⟨Z1223,Z2250,(R u127 Z3062 127),Z1223⟩,⟨Z1437,Z2381,(R u63 Z3269 63),Z1437⟩⟩,⟨⟨Z472,(R u34 Z1800 34),Z2734,Z3763⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2076,Z2922,Z3886⟩,⟨(R u18 Z1293 18),Z2270,Z3112,(R u18 Z1293 18)⟩,⟨(R Z1494 u95 95),Z2488,Z3359,(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 (R u73 Z551 73) 79),Z1852,Z2767,Z3806⟩,⟨(R u82 Z998 82),(R u98 Z2148 98),Z2963,(R (R Z4030 u23 23) u87 87)⟩,⟨Z1341,(R Z2325 u111 111),(R u127 Z3165 127),Z1341⟩,⟨Z1528,(R Z2616 u59 59),Z3574,Z1528⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z1620,(R Z2671 u50 50),Z3639⟩,⟨(R u79 (R u73 Z656 73) 79),(R u98 Z1938 98),(R u63 Z2817 63),Z3840⟩,⟨(R u82 Z1103 82),(R Z2219 u111 111),Z3007,(R u82 Z1103 82)⟩,⟨Z1413,Z2364,(R u63 Z3234 63),Z1413⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2704,Z3733⟩,⟨Z789,(R u103 Z2039 103),Z2884,Z3874⟩,⟨Z1235,Z2255,Z3085,Z1235⟩,⟨Z1444,Z2435,(R u63 Z3273 63),Z1444⟩⟩,⟨⟨(R u73 Z492 73),(R u34 Z1811 34),(R Z2747 u119 119),Z3769⟩,⟨(R (R Z938 u17 17) u23 23),(R u73 Z2094 73),(R (R Z2938 u59 59) u61 61),(R (R Z3943 u23 23) u87 87)⟩,⟨(R u18 Z1303 18),Z2275,(R Z3119 u128 128),(R u18 Z1303 18)⟩,⟨(R Z1499 u95 95),Z2525,Z3399,(R Z1499 u95 95)⟩⟩,⟨⟨Z590,(R (R Z1875 u33 33) u39 39),(R Z2779 u50 50),Z3816⟩,⟨(R u82 Z1008 82),(R u98 Z2158 98),Z2968,Z4034⟩,⟨Z1347,Z2330,Z3194,Z1347⟩,⟨Z1533,Z2624,Z3589,Z1533⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1631,Z2680,Z3651⟩,⟨Z674,(R u98 Z1948 98),Z2862,Z3849⟩,⟨(R u82 Z1114 82),Z2224,(R u127 Z3045 127),(R u82 Z1114 82)⟩,⟨Z1425,Z2369,(R u63 Z3246 63),Z1425⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R (R Z1768 u33 33) u39 39),Z2713,Z3739⟩,⟨(R u8 Z794 8),(R u103 Z2045 103),Z2901,Z3878⟩,⟨(R (R Z1256 u9 9) u17 17),Z2259,(R Z3093 u59 59),(R (R Z1256 u9 9) u17 17)⟩,⟨Z1453,Z2457,Z3325,Z1453⟩⟩,⟨⟨Z522,(R u98 Z1828 98),(R Z2752 u119 119),Z3789⟩,⟨Z970,Z2102,Z2945,(R (R Z4017 u23 23) u87 87)⟩,⟨(R u82 Z1323 82),(R Z2299 u61 61),(R u127 Z3151 127),(R u82 Z1323 82)⟩,⟨Z1506,Z2594,Z3488,Z1506⟩⟩,⟨⟨(R Z614 u80 80),(R u103 Z1892 103),Z2787,Z3823⟩,⟨Z1023,Z2170,Z2977,Z4163⟩,⟨(R Z1366 u59 59),Z2337,(R Z3200 u61 61),(R Z1366 u59 59)⟩,⟨Z1539,(R Z2642 u119 119),Z3596,Z1539⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2691,Z3670⟩,⟨(R Z718 u80 80),(R u103 (R u71 Z1997 71) 103),Z2869,Z3860⟩,⟨(R u8 Z1198 8),Z2233,(R u127 Z3055 127),(R u8 Z1198 8)⟩,⟨Z1430,Z2376,(R u63 Z3265 63),Z1430⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1780,(R Z2724 u61 61),Z3759⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2064,(R (R Z2909 u119 119) u128 128),Z3882⟩,⟨Z1274,Z2266,Z3100,Z1274⟩,⟨(R Z1471 u61 61),(R (R Z2482 u111 111) u128 128),Z3335,(R Z1471 u61 61)⟩⟩,⟨⟨(R u79 Z544 79),(R u98 Z1838 98),Z2757,Z3799⟩,⟨(R u18 Z981 18),Z2117,Z2956,(R (R Z4024 u23 23) u87 87)⟩,⟨(R u82 Z1331 82),Z2310,(R u127 Z3161 127),(R u82 Z1331 82)⟩,⟨Z1510,Z2601,Z3506,Z1510⟩⟩,⟨⟨Z627,(R u34 Z1911 34),Z2794,Z3828⟩,⟨(R (R (R Z1070 u69 69) u81 81) u87 87),(R Z2195 u59 59),(R Z2991 u50 50),(R (R (R Z1070 u69 69) u81 81) u87 87)⟩,⟨(R Z1392 u95 95),Z2345,Z3220,(R Z1392 u95 95)⟩,⟨Z1545,Z2647,Z3616,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u63 Z1560 63),Z2664,Z3633⟩,⟨(R u79 Z648 79),(R u98 Z1932 98),(R Z2805 u114 114),Z3833⟩,⟨(R u18 Z1087 18),Z2211,Z3001,(R u18 Z1087 18)⟩,⟨Z1403,Z2361,(R Z3226 u128 128),Z1403⟩⟩,⟨⟨(R u8 (R Z376 u7 7) 8),(R u98 Z1735 98),Z2700,Z3721⟩,⟨(R Z723 u80 80),Z2028,Z2880,Z3866⟩,⟨Z1226,Z2252,(R u127 Z3063 127),Z1226⟩,⟨Z1438,(R u63 Z2385 63),(R u63 Z3270 63),Z1438⟩⟩,⟨⟨(R u73 Z486 73),(R u34 Z1801 34),Z2736,Z3764⟩,⟨Z917,(R (R Z2089 u9 9) u33 33),(R (R Z2933 u59 59) u61 61),(R (R Z3922 u23 23) u87 87)⟩,⟨(R u18 Z1297 18),Z2271,Z3113,(R u18 Z1297 18)⟩,⟨(R Z1495 u95 95),Z2499,Z3380,(R Z1495 u95 95)⟩⟩,⟨⟨(R u73 Z554 73),Z1860,Z2768,Z3808⟩,⟨(R u82 Z999 82),(R u98 Z2151 98),Z2964,(R (R Z4031 u23 23) u87 87)⟩,⟨Z1343,(R Z2326 u111 111),(R u127 Z3166 127),Z1343⟩,⟨Z1529,(R Z2619 u59 59),Z3577,Z1529⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z1628,(R Z2673 u50 50),Z3641⟩,⟨(R u79 (R u73 Z657 73) 79),(R u98 Z1942 98),(R (R Z2829 u23 23) u39 39),Z3841⟩,⟨(R u82 Z1107 82),(R Z2221 u111 111),(R Z3015 u114 114),(R u82 Z1107 82)⟩,⟨Z1414,Z2365,(R u63 Z3235 63),Z1414⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1746,Z2706,Z3735⟩,⟨Z790,(R u103 Z2040 103),Z2885,Z3875⟩,⟨Z1239,Z2256,Z3086,Z1239⟩,⟨Z1447,Z2446,(R u63 Z3274 63),Z1447⟩⟩,⟨⟨Z498,(R u34 Z1813 34),(R Z2748 u119 119),Z3773⟩,⟨Z952,Z2096,Z2940,Z3945⟩,⟨(R u18 Z1306 18),Z2276,(R Z3120 u128 128),(R u18 Z1306 18)⟩,⟨Z1500,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3439,Z1500⟩⟩,⟨⟨Z607,(R u103 Z1880 103),Z2781,Z3817⟩,⟨(R u82 Z1009 82),(R u98 Z2160 98),Z2969,Z4048⟩,⟨Z1349,Z2331,Z3195,Z1349⟩,⟨Z1535,Z2634,Z3591,Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1643,Z2681,Z3661⟩,⟨Z679,(R u103 Z1985 103),Z2863,Z3854⟩,⟨(R u82 Z1115 82),Z2228,(R u127 Z3049 127),(R u82 Z1115 82)⟩,⟨Z1426,Z2370,(R u63 (R (R Z3247 u59 59) u61 61) 63),Z1426⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R (R Z1769 u33 33) u39 39),Z2716,Z3741⟩,⟨(R u8 Z795 8),Z2051,Z2904,Z3879⟩,⟨(R u73 Z1264 73),Z2261,(R Z3094 u59 59),(R u73 Z1264 73)⟩,⟨Z1455,Z2458,Z3327,Z1455⟩⟩,⟨⟨Z532,(R u98 Z1829 98),Z2753,Z3791⟩,⟨(R u18 Z971 18),(R u73 Z2103 73),Z2946,(R (R Z4018 u23 23) u87 87)⟩,⟨(R u82 Z1325 82),(R Z2300 u61 61),(R u127 Z3152 127),(R u82 Z1325 82)⟩,⟨Z1507,Z2595,Z3489,Z1507⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z1903 u69 69) u97 97),Z2788,Z3825⟩,⟨Z1032,Z2172,Z2978,Z4167⟩,⟨(R Z1388 u95 95),Z2339,(R Z3201 u61 61),(R Z1388 u95 95)⟩,⟨Z1540,(R Z2643 u119 119),Z3613,Z1540⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2692,Z3703⟩,⟨(R Z719 u80 80),(R (R (R u103 Z2005 103) u111 111) u119 119),Z2871,Z3861⟩,⟨(R u8 Z1199 8),Z2235,(R u127 Z3056 127),(R u8 Z1199 8)⟩,⟨Z1432,Z2377,(R u63 Z3266 63),Z1432⟩⟩,⟨⟨(R u73 Z455 73),(R u103 Z1789 103),(R Z2726 u61 61),Z3760⟩,⟨(R u82 Z906 82),Z2065,(R (R Z2910 u119 119) u128 128),Z3883⟩,⟨(R u73 Z1277 73),Z2267,Z3105,(R u73 Z1277 73)⟩,⟨(R Z1472 u61 61),(R (R (R Z2484 u80 80) u111 111) u128 128),Z3337,(R Z1472 u61 61)⟩⟩,⟨⟨(R u79 Z545 79),(R u98 Z1839 98),Z2761,Z3801⟩,⟨(R u18 Z983 18),(R u34 Z2125 34),Z2959,(R (R Z4025 u23 23) u87 87)⟩,⟨(R u82 Z1332 82),Z2311,(R u127 Z3162 127),(R u82 Z1332 82)⟩,⟨Z1515,Z2606,Z3553,Z1515⟩⟩,⟨⟨Z628,(R u34 Z1912 34),Z2795,Z3829⟩,⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R Z2196 u59 59),Z2992,(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R Z1393 u95 95),Z2356,Z3222,(R Z1393 u95 95)⟩,⟨Z1546,Z2652,Z3618,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u63 Z1566 63),Z2665,Z3635⟩,⟨(R u73 Z651 73),(R u98 Z1936 98),(R u63 Z2808 63),Z3835⟩,⟨(R u18 Z1089 18),(R Z2217 u111 111),Z3003,(R u18 Z1089 18)⟩,⟨Z1404,Z2362,(R Z3227 u128 128),Z1404⟩⟩,⟨⟨(R u8 (R Z377 u7 7) 8),(R u98 Z1736 98),Z2701,Z3722⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u8 Z2029 8),Z2881,Z3868⟩,⟨(R (R Z1229 u72 72) u87 87),Z2253,Z3068,(R (R Z1229 u72 72) u87 87)⟩,⟨Z1439,(R u63 Z2388 63),(R u63 Z3271 63),Z1439⟩⟩,⟨⟨(R u73 Z489 73),(R u34 Z1802 34),Z2743,Z3765⟩,⟨Z926,Z2091,(R (R Z2934 u59 59) u61 61),Z3923⟩,⟨(R u18 Z1299 18),Z2273,Z3117,(R u18 Z1299 18)⟩,⟨(R Z1496 u95 95),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3392,(R Z1496 u95 95)⟩⟩,⟨⟨(R u79 Z557 79),Z1872,(R Z2776 u50 50),Z3810⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z2965,(R (R Z4032 u23 23) u87 87)⟩,⟨Z1344,(R Z2328 u111 111),Z3175,Z1344⟩,⟨Z1530,(R Z2620 u59 59),Z3578,Z1530⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),Z1629,Z2678,Z3642⟩,⟨(R u79 Z660 79),(R u98 Z1943 98),Z2859,Z3847⟩,⟨(R u82 Z1109 82),(R Z2222 u111 111),(R Z3016 u114 114),(R u82 Z1109 82)⟩,⟨Z1421,Z2367,(R u63 Z3236 63),Z1421⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1754,Z2710,Z3737⟩,⟨(R u8 Z792 8),(R u103 Z2042 103),Z2897,Z3876⟩,⟨Z1242,Z2257,Z3091,Z1242⟩,⟨Z1448,Z2453,Z3317,Z1448⟩⟩,⟨⟨Z512,(R u98 Z1826 98),(R Z2749 u119 119),Z3784⟩,⟨(R (R (R Z964 u67 67) u81 81) u87 87),(R u73 Z2097 73),Z2941,Z3959⟩,⟨(R u82 Z1316 82),Z2281,(R Z3122 u128 128),(R u82 Z1316 82)⟩,⟨Z1503,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3454,Z1503⟩⟩,⟨⟨(R Z612 u80 80),(R u103 Z1881 103),Z2782,Z3818⟩,⟨(R u82 Z1010 82),(R u98 Z2163 98),Z2971,Z4064⟩,⟨(R Z1363 u59 59),Z2332,(R Z3198 u61 61),(R Z1363 u59 59)⟩,⟨Z1536,Z2636,Z3594,Z1536⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1654 u95 95) u128 128),Z2682,Z3663⟩,⟨Z694,(R u103 (R u71 Z1988 71) 103),Z2865,Z3858⟩,⟨(R u82 Z1120 82),Z2229,(R u127 Z3050 127),(R u82 Z1120 82)⟩,⟨Z1427,Z2371,(R u127 Z3253 127),Z1427⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u103 Z1777 103),(R Z2721 u61 61),Z3756⟩,⟨Z796,Z2054,(R (R Z2906 u119 119) u128 128),Z3880⟩,⟨(R u73 Z1267 73),Z2262,(R Z3096 u59 59),(R u73 Z1267 73)⟩,⟨(R Z1469 u61 61),Z2459,Z3328,(R Z1469 u61 61)⟩⟩,⟨⟨(R u79 (R u73 Z539 73) 79),(R u98 Z1836 98),Z2755,Z3793⟩,⟨(R u18 Z972 18),(R u73 Z2106 73),Z2952,(R (R Z4019 u23 23) u87 87)⟩,⟨(R u82 Z1328 82),(R Z2302 u61 61),(R u127 Z3153 127),(R u82 Z1328 82)⟩,⟨Z1508,Z2597,Z3495,Z1508⟩⟩,⟨⟨(R Z617 u80 80),Z1905,Z2789,Z3826⟩,⟨Z1043,(R Z2191 u59 59),(R Z2989 u50 50),Z1043⟩,⟨(R Z1389 u95 95),Z2341,Z3208,(R Z1389 u95 95)⟩,⟨Z1541,(R Z2645 u119 119),Z3614,Z1541⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R u34 Z1719 34),(R Z2696 u114 114),Z3716⟩,⟨(R Z720 u80 80),Z2011,Z2872,Z3862⟩,⟨Z1200,Z2240,(R u127 Z3057 127),Z1200⟩,⟨Z1433,Z2379,(R u63 Z3267 63),Z1433⟩⟩,⟨⟨Z459,(R (R Z1796 u67 67) u97 97),Z2732,Z3761⟩,⟨(R u82 Z907 82),Z2067,Z2912,Z3884⟩,⟨(R u73 Z1280 73),Z2268,Z3107,(R u73 Z1280 73)⟩,⟨Z1478,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3339,Z1478⟩⟩,⟨⟨Z548,(R u98 Z1841 98),Z2762,Z3803⟩,⟨(R u18 Z985 18),(R u34 Z2131 34),Z2961,(R (R Z4028 u23 23) u87 87)⟩,⟨(R u82 Z1334 82),(R Z2323 u111 111),(R u127 Z3163 127),(R u82 Z1334 82)⟩,⟨Z1516,Z2607,Z3560,Z1516⟩⟩,⟨⟨Z638,(R u34 Z1916 34),(R Z2800 u114 114),Z3830⟩,⟨Z1076,Z2198,Z2994,Z1076⟩,⟨Z1394,Z2357,Z3223,Z1394⟩,⟨Z1547,Z2653,Z3619,Z1547⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
