import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s1908709 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12550856885) (lf 120410953375891) (lf 1007723)) (node (node (lf 1269907) (lf 14630518874) (lf 1269907) (lf 1269907)) (lf 136902151184553) (lf 1117012018828214424) (lf 3522871)) (node (lf 106113677893785) (lf 1153027620096835744) (lf 958565) (lf 3391851)) (node (lf 1417261) (lf 129207314800843) (lf 1974385) (lf 105563317338136))) (node (node (node (lf 11208417415) (lf 128655343566906) (lf 11208417415) (lf 11208417415)) (lf 7852236853) (lf 14832836821) (lf 1711434936395595868)) (node (node (lf 5838659603) (lf 15704342629) (lf 5838659603) (lf 5838659603)) (lf 4362575931) (lf 999919527894007962) (lf 3506497)) (node (lf 30239724216359) (lf 1876169) (lf 127558852591782) (lf 3424627)) (node (lf 8707709976289488486540) (lf 15906513101) (lf 1153054011597586640) (lf 13087506460))) (node (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (lf 12416639143) (lf 122610110881991) (lf 3326211)) (node (lf 101715094462613) (lf 106115557073053) (lf 6510338139) (lf 3342675)) (node (lf 1035927981128999046) (lf 127007486173319) (lf 136904835915945) (lf 3441021)) (node (lf 62125695688749) (lf 999913480378728590) (lf 7852679253) (lf 13825064995))) (node (node (node (lf 783705509597364358) (lf 13825212494) (lf 783705509597364358) (lf 783705509597364358)) (lf 66524816023577) (lf 66526426882073) (lf 3326245)) (node (lf 837755303000948874) (lf 11806208975238779568176) (lf 1585320401457348696) (lf 3473761)) (node (lf 1400875) (lf 15638077641) (lf 130307900137643) (lf 105562780467216)) (node (lf 132503030849709) (lf 132505178595473) (lf 1693419988130267192) (lf 11677769774)))) (node (node (node (node (lf 1204363) (lf 133053121708086) (lf 1204363) (lf 1204363)) (lf 16308986037) (lf 8929188018558074372242) (lf 8255332443)) (node (node (lf 10182981059645553156114) (lf 128657491050586) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 9150418326558640242840) (lf 12765696389844770185290) (lf 3440955)) (node (lf 105563922071696) (lf 680003) (lf 2007269) (lf 3244397)) (node (lf 7315267629) (lf 8043708269824413548682) (lf 1657386792527921232) (lf 119856968712216))) (node (node (node (lf 22541666230281) (lf 12885450816) (lf 22541666230281) (lf 22541666230281)) (lf 1482901) (lf 14832803989) (lf 1711431637323710524)) (node (node (lf 100615582834835) (lf 16242221170) (lf 100615582834835) (lf 100615582834835)) (lf 4362575925) (lf 6510321755) (lf 3260741)) (node (lf 88858040197222780681601030) (lf 1630279) (lf 62129454243913) (lf 3309941)) (node (lf 1360121175547961386) (lf 1695823) (lf 1153054011328954544) (lf 10469769244))) (node (node (node (lf 86321394720907) (lf 14631329882) (lf 86321394720907) (lf 86321394720907)) (lf 1515577) (lf 122609976533143) (lf 3482023)) (node (lf 6789122479188201341064) (lf 4362592311) (lf 6376087639) (lf 3473751)) (node (lf 3825606697) (lf 8486466154191170060422) (lf 9150634525732254580904) (lf 3359103)) (node (lf 62126769446959) (lf 53331750412365) (lf 112434528969722038816768052) (lf 1876003))) (node (node (node (lf 114909770817679) (lf 131955220676686) (lf 114909770817679) (lf 114909770817679)) (lf 101717107974297) (lf 66526963769417) (lf 3359023)) (node (lf 1279072875734867980) (lf 106115557171361) (lf 63229100089443) (lf 3162467)) (node (lf 90067113590792198824411146) (lf 15638012041) (lf 129758144315562) (lf 119856431841296)) (node (lf 106114751783057) (lf 50033618231379) (lf 141303956283609) (lf 131953073193006)))) (node (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (lf 16308953235) (lf 5704933397) (lf 8255135803)) (node (node (lf 954862087250813074) (lf 827488) (lf 954862087250813074) (lf 954862087250813074)) (lf 1414197357364871227) (lf 122610245066907) (lf 3244349)) (node (lf 10773348927599370633250) (lf 1728707) (lf 1612345848116297798) (lf 3408241)) (node (lf 12684992683) (lf 5167996941) (lf 13577312604388730732592) (lf 128653061865496))) (node (node (node (lf 900812294652502150) (lf 119859653066816) (lf 900812294652502150) (lf 900812294652502150)) (lf 16443187381) (lf 48934106587159) (lf 210014908956734)) (node (node (lf 118209782161559) (lf 133056342933606) (lf 118209782161559) (lf 118209782161559)) (lf 4094009373) (lf 6510321741) (lf 3342667)) (node (lf 100616656707719) (lf 56630687883271) (lf 66528037642313) (lf 3449251)) (node (lf 97318524510351) (lf 122609573945547) (lf 1666398940121948242) (lf 131951865233436))) (node (node (node (lf 918828892453707914) (lf 15436636262) (lf 918828892453707914) (lf 918828892453707914)) (lf 66524816023607) (lf 999917878962077846) (lf 3293461)) (node (lf 7969822190145161576584) (lf 4228341807) (lf 778327) (lf 3440987)) (node (lf 12416524455) (lf 5973352521) (lf 59930565173291) (lf 3473791)) (node (lf 62125695672337) (lf 62127843434513) (lf 136905641074869) (lf 102266258800686))) (node (node (node (lf 7674638256168252850312) (lf 14362083414) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 136902151184567) (lf 136903762043093) (lf 3522863)) (node (lf 8117414155484147122316) (lf 141300197728417) (lf 133606435250403) (lf 3408231)) (node (lf 102815948431499) (lf 58829979623499) (lf 7584194637) (lf 128652524994576)) (node (lf 132504104607917) (lf 50033618214931) (lf 136904835801273) (lf 105565330604086)))) (node (node (node (node (lf 13355786375) (lf 12483035194) (lf 13355786375) (lf 13355786375)) (lf 133053390684306) (lf 14564368595) (lf 7852630109)) (node (node (lf 1677910023) (lf 16107044960) (lf 1677910023) (lf 1677910023)) (lf 12685107371) (lf 8191345281055680184474) (lf 3375425)) (node (lf 1876141) (lf 1679555) (lf 128108608413863) (lf 3506545)) (node (lf 15906250925) (lf 14832738507) (lf 141303419347121) (lf 95667980976156))) (node (node (node (lf 9597722763) (lf 126456722931776) (lf 9597722763) (lf 9597722763)) (lf 1396149973103861798) (lf 12617996332616565440534) (lf 17249018049)) (node (node (lf 963853893275631750) (lf 136355146301546) (lf 963853893275631750) (lf 963853893275631750)) (lf 106115557187741) (lf 121510733389981) (lf 3457359)) (node (lf 127005875364007) (lf 113812943986823) (lf 136905372803303) (lf 3219847)) (node (lf 96768768655502) (lf 113813078204559) (lf 16309313747) (lf 12214255651))) (node (node (node (lf 113809185431687) (lf 16241942642) (lf 113809185431687) (lf 113809185431687)) (lf 66524816023605) (lf 66526426882133) (lf 3195173)) (node (lf 120407060603019) (lf 516143) (lf 14967038159) (lf 3318163)) (node (lf 15637815465) (lf 14564270279) (lf 13355992207901063725098) (lf 85771570872336)) (node (lf 91880723694654925561987088) (lf 62128917192721) (lf 66528306077785) (lf 113261375242286))) (node (node (node (lf 1220755) (lf 128657222615126) (lf 1220755) (lf 1220755)) (lf 106115288703129) (lf 136903762043033) (lf 3408183)) (node (lf 770110) (lf 141300197630113) (lf 1876069) (lf 3539303)) (node (lf 129204361715851) (lf 120410416455883) (lf 132507057873069) (lf 85772107743256)) (node (lf 132503030800529) (lf 133605092925651) (lf 1121530463204868280) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 12282405011) (lf 133605092909203) (lf 1007707)) (node (node (lf 14161240211) (lf 14630559834) (lf 14161240211) (lf 14161240211)) (lf 136902151184537) (lf 1794139) (lf 3211577)) (node (lf 106113677893777) (lf 1153027619828400288) (lf 1876195) (lf 3441003)) (node (lf 3288703019) (lf 120410416439435) (lf 62129722695761) (lf 13087473688))) (node (node (node (lf 13355901063) (lf 131953878499386) (lf 13355901063) (lf 13355901063)) (lf 7852171285) (lf 16443449557) (lf 1711434936395595836)) (node (node (lf 47832446984211) (lf 15705350250) (lf 47832446984211) (lf 47832446984211)) (lf 4094124085) (lf 1810525) (lf 3522881)) (node (lf 56628003282983) (lf 1745101) (lf 127008761233574) (lf 3473779)) (node (lf 1433647) (lf 15906611405) (lf 1153054011597586608) (lf 113260167282716))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 12416639127) (lf 122610110881943) (lf 3350935)) (node (lf 101715631349911) (lf 851282596235411612) (lf 6510338135) (lf 3359063)) (node (lf 1384489) (lf 127008023044231) (lf 136905372803241) (lf 3473789)) (node (lf 35737416622121) (lf 999913480378695822) (lf 7852679221) (lf 14362001443))) (node (node (node (lf 927820697673220230) (lf 15369617486) (lf 927820697673220230) (lf 927820697673220230)) (lf 66524279021593) (lf 66526963769429) (lf 3309863)) (node (lf 981870491076804746) (lf 1441187619047702584) (lf 1585320401457348688) (lf 3490145)) (node (lf 32438747504683) (lf 14027399305) (lf 129207851638955) (lf 13087408144)) (node (lf 106114751783081) (lf 941365585509941392) (lf 1693419988130136120) (lf 15369355310)))) (node (node (node (node (lf 1597579) (lf 136351656640566) (lf 1597579) (lf 1597579)) (lf 16308936851) (lf 8929206032956583854226) (lf 8255332411)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 9150449853405299277976) (lf 12765696389844703002698) (lf 3473723)) (node (lf 105563922038928) (lf 811075) (lf 1892455) (lf 3309933)) (node (lf 4094009357) (lf 1679437) (lf 1657386792527921200) (lf 10201333784))) (node (node (node (lf 92919001325703) (lf 13087801408) (lf 92919001325703) (lf 92919001325703)) (lf 2007221) (lf 9003002018649834406036) (lf 1007711)) (node (node (lf 118207768879251) (lf 16644874360) (lf 118207768879251) (lf 118207768879251)) (lf 4362575917) (lf 53332555816989) (lf 3293509)) (node (lf 100617059377319) (lf 56630151028807) (lf 62129454243881) (lf 3252619)) (node (lf 1360121175547961382) (lf 12322848423588720623686) (lf 1990771) (lf 15369207836))) (node (node (node (lf 95118293049483) (lf 786499) (lf 95118293049483) (lf 95118293049483)) (lf 35737953558581) (lf 999917878962176198) (lf 3547567)) (node (lf 7969714099905612644488) (lf 4362592303) (lf 6376087631) (lf 3490135)) (node (lf 7046832169) (lf 1646665) (lf 9150666052578913616040) (lf 3383707)) (node (lf 62125695688721) (lf 53331750412361) (lf 136905641320661) (lf 15435874339))) (node (node (node (lf 6493974569610265067656) (lf 133054732320846) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 136901614297269) (lf 53332287234073) (lf 3440943)) (node (lf 6936696433977169445004) (lf 141300197728441) (lf 106993846205060452603936802) (lf 3309923)) (node (lf 102816082665643) (lf 1663051) (lf 129207784521898) (lf 9664462864)) (node (lf 132504104607919) (lf 63227757764691) (lf 136905641238713) (lf 133052584837166)))) (node (node (node (node (lf 4764917767) (lf 113262180548666) (lf 4764917767) (lf 4764917767)) (lf 16308986003) (lf 7852466261) (lf 8255348845)) (node (node (lf 954862087519248530) (lf 1876064) (lf 954862087519248530) (lf 954862087519248530)) (lf 11585104751533025091626) (lf 122610245001371) (lf 3277117)) (node (lf 1417385) (lf 1859779) (lf 1612345848116297766) (lf 3441009)) (node (lf 11611234445) (lf 6241787981) (lf 141303419347177) (lf 131951596797976))) (node (node (node (lf 1138699) (lf 12885688384) (lf 1138699) (lf 1138699)) (lf 16443220149) (lf 12617996333166656897094) (lf 2105567)) (node (node (lf 118209782145171) (lf 136354877866086) (lf 118209782145171) (lf 118209782145171)) (lf 95507501207548606221221916) (lf 6510321693) (lf 3359055)) (node (lf 127005875314855) (lf 98530627489893313900199942) (lf 66528037642281) (lf 3506553)) (node (lf 96218744414351) (lf 114912858267791) (lf 1666398940054700114) (lf 133051376877596))) (node (node (node (lf 96216999387275) (lf 15704342595) (lf 96216999387275) (lf 96216999387275)) (lf 66524279136297) (lf 999917328870719638) (lf 3522841)) (node (lf 102814874558611) (lf 516155) (lf 778319) (lf 3473755)) (node (lf 11342766217) (lf 7047094345) (lf 58830516477995) (lf 3506559)) (node (lf 62126769446953) (lf 62128917192781) (lf 1103514964915290292) (lf 105564793733166))) (node (node (node (lf 7674638256168252833928) (lf 14362124374) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107875993) (lf 119311441764505) (lf 3211569)) (node (lf 507926) (lf 106115288670369) (lf 1053968771944571074) (lf 3424615)) (node (lf 129205167038635) (lf 58829979639883) (lf 7584194605) (lf 131951059927056)) (node (lf 132503030833297) (lf 102158438002440724053245970) (lf 1153058410180968664) (lf 12214362166)))) (node (node (node (node (lf 10134610055) (lf 12483076154) (lf 10134610055) (lf 10134610055)) (lf 1482805) (lf 14832804051) (lf 7852630077)) (node (node (lf 3691192343) (lf 16241279072) (lf 3691192343) (lf 3691192343)) (lf 12550758555) (lf 999920078253867162) (lf 3408193)) (node (lf 1876149) (lf 1745091) (lf 127008828350631) (lf 3539313)) (node (lf 12684992653) (lf 15906480331) (lf 141303419314353) (lf 100066027552796))) (node (node (node (lf 11476770955) (lf 128655746220096) (lf 11476770955) (lf 11476770955)) (lf 1396149973103861782) (lf 122610110882003) (lf 17248952513)) (node (node (lf 1253401) (lf 133057014022256) (lf 1253401) (lf 1253401)) (lf 103916399665309) (lf 121510666338508) (lf 3490127)) (node (lf 127005338427527) (lf 127008023060679) (lf 132506789404873) (lf 3375485)) (node (lf 96218677297294) (lf 122609439662223) (lf 134156727894226) (lf 12482723875))) (node (node (node (lf 113811198713999) (lf 16644595832) (lf 113811198713999) (lf 113811198713999)) (lf 66524279119897) (lf 53332287348809) (lf 3227941)) (node (lf 120409073885339) (lf 1581121) (lf 122610177982670) (lf 3375457)) (node (lf 12416524425) (lf 15638012103) (lf 13355992207350703931434) (lf 95667175669776)) (node (lf 91882494582086001678942224) (lf 132505178595533) (lf 66528306077753) (lf 117659421818926))) (node (node (node (lf 10403111059) (lf 131955757547606) (lf 10403111059) (lf 10403111059)) (lf 136902151184565) (lf 136903762026649) (lf 3424567)) (node (lf 6308741142) (lf 869298094524989600) (lf 827491) (lf 3178857)) (node (lf 129205167022219) (lf 129206509478091) (lf 130307900154029) (lf 95667712540696)) (node (lf 132504104607889) (lf 133605361361107) (lf 1153058409375531192) (lf 119858981978166))))) (node (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 16308953269) (lf 133605361344659) (lf 1007675)) (node (node (lf 1728659) (lf 15369715802) (lf 1728659) (lf 1728659)) (lf 136901614182553) (lf 104576584825608357357961290) (lf 3359035)) (node (lf 106113677861009) (lf 581699) (lf 1908965) (lf 3457387)) (node (lf 3020251149) (lf 129206509461643) (lf 62129722695729) (lf 113259898847256))) (node (node (node (lf 13356032135) (lf 133053390143546) (lf 13356032135) (lf 13356032135)) (lf 1515701) (lf 14564368533) (lf 1711434936395464764)) (node (node (lf 5838659591) (lf 16107044965) (lf 5838659591) (lf 5838659591)) (lf 4094124077) (lf 53332555817045) (lf 3547567)) (node (lf 56628540203047) (lf 1876181) (lf 1908841) (lf 3506547)) (node (lf 26941189349415) (lf 14832738445) (lf 1085497268139327664) (lf 117658213859356))) (node (node (node (lf 13624369291) (lf 14362894422) (lf 13624369291) (lf 13624369291)) (lf 12282290327) (lf 122609976631495) (lf 3416479)) (node (lf 119307817394327) (lf 864795044384964764) (lf 6510338127) (lf 3408215)) (node (lf 3288670247) (lf 7896134315035445444742) (lf 9150666052579048063176) (lf 3506557)) (node (lf 62125695688745) (lf 999912930287337614) (lf 8121131093) (lf 14630469667))) (node (node (node (lf 1187857) (lf 126457662455886) (lf 1187857) (lf 1187857)) (lf 94298575369917379513745432) (lf 53332287332377) (lf 3326247)) (node (lf 1286173) (lf 1441187619047702576) (lf 1585320401457315920) (lf 3514795)) (node (lf 58827831877675) (lf 15638143177) (lf 129758144512202) (lf 113259361976336)) (node (lf 97318524493969) (lf 1080978823225868432) (lf 1693419987324829752) (lf 126455514972206)))) (node (node (node (node (lf 1597587) (lf 105565599039546) (lf 1597587) (lf 1597587)) (lf 12550856851) (lf 8929206034056095482002) (lf 8255266907)) (node (node (lf 117110136316053) (lf 133055537627226) (lf 117110136316053) (lf 117110136316053)) (lf 1531963) (lf 122610379350227) (lf 3506491)) (node (lf 352291) (lf 1630403) (lf 57731273482311) (lf 3285391)) (node (lf 7315365933) (lf 5436448843) (lf 1657386792527724592) (lf 15369175064))) (node (node (node (lf 92919001391241) (lf 113262583201856) (lf 92919001391241) (lf 92919001391241)) (lf 12685090997) (lf 1761367) (lf 1007679)) (node (node (lf 100615582834823) (lf 128658296356966) (lf 100615582834823) (lf 100615582834823)) (lf 4362575901) (lf 6241869853) (lf 3342661)) (node (lf 96218610196615) (lf 56630687899719) (lf 66527500755017) (lf 3375481)) (node (lf 1360121175480811558) (lf 1504253957957607498) (lf 13651140117479000129618) (lf 126454307012636))) (node (node (node (lf 95118293082253) (lf 1597536) (lf 95118293082253) (lf 95118293082253)) (lf 66524279136309) (lf 999917878962176150) (lf 3383707)) (node (lf 7969822190145161576596) (lf 532543) (lf 778331) (lf 3359067)) (node (lf 7046897705) (lf 5436416071) (lf 1925227) (lf 3408255)) (node (lf 35737416605713) (lf 62128917192783) (lf 136905641320629) (lf 16107044899))) (node (node (node (lf 7674638247921714299016) (lf 136353267253326) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106115288719529) (lf 66526963769369) (lf 3457327)) (node (lf 8117414157133615939732) (lf 106115557105825) (lf 106994141352965631956762658) (lf 3342691)) (node (lf 96218878664843) (lf 50033081294923) (lf 1941613) (lf 15369109520)) (node (lf 132503030849681) (lf 63228026200147) (lf 141303956185273) (lf 136351119769646)))) (node (node (node (node (lf 9597689991) (lf 117660227125306) (lf 9597689991) (lf 9597689991)) (lf 102266796671122) (lf 7852499029) (lf 8255348829)) (node (node (lf 1237015) (lf 15435874400) (lf 1237015) (lf 1237015)) (lf 1414197357230645290) (lf 120410684874907) (lf 3309885)) (node (lf 1482921) (lf 11953940565911115726914) (lf 1612345848116068390) (lf 3457393)) (node (lf 15906218155) (lf 7315529805) (lf 132507057856721) (lf 133051108442136))) (node (node (node (lf 5033271307) (lf 12885729344) (lf 5033271307) (lf 5033271307)) (lf 1499191) (lf 12617996333166656897046) (lf 2097374)) (node (node (lf 118209782145159) (lf 131957099724906) (lf 118209782145159) (lf 118209782145159)) (lf 106115557187765) (lf 6241820701) (lf 3408207)) (node (lf 127004935774343) (lf 98531217785703672605851654) (lf 108807456308923179341512744) (lf 3539321)) (node (lf 96768768688294) (lf 122609573945487) (lf 134706483716307) (lf 136349911810076))) (node (node (node (lf 113809185431691) (lf 16107044931) (lf 113809185431691) (lf 113809185431691)) (lf 66524279136281) (lf 1777753) (lf 3522845)) (node (lf 120407060603027) (lf 4228309039) (lf 14967070935) (lf 3490139)) (node (lf 15637749927) (lf 7047159881) (lf 13355992207901063921738) (lf 3539327)) (node (lf 62125695639569) (lf 62128917192777) (lf 1117027413064843444) (lf 11677491246))) (node (node (node (lf 1543675923) (lf 15369683030) (lf 1543675923) (lf 1543675923)) (lf 136901614297257) (lf 136903762043081) (lf 3244337)) (node (lf 770070) (lf 141300197695665) (lf 1089997568963535042) (lf 3457383)) (node (lf 102816082649227) (lf 50033081278475) (lf 110016382146554406048989228) (lf 133050571571216)) (node (lf 106114751733905) (lf 102158438020455122562727954) (lf 1153058410180968632) (lf 13087719478)))) (node (node (node (node (lf 11208351879) (lf 15369453626) (lf 11208351879) (lf 11208351879)) (lf 4094107701) (lf 16443416787) (lf 7852499005)) (node (node (lf 5838675991) (lf 16643981408) (lf 5838675991) (lf 5838675991)) (lf 103366643761306) (lf 999920078253801626) (lf 3440961)) (node (lf 125356406571176) (lf 1679561) (lf 127558852821190) (lf 3359091)) (node (lf 15906349229) (lf 13758980237) (lf 132506789224625) (lf 102265050841116))) (node (node (node (lf 10403045515) (lf 131954281152576) (lf 10403045515) (lf 10403045515)) (lf 11437260579666835849238) (lf 119311441748167) (lf 141303889133760)) (node (node (lf 10330573028832560988180) (lf 136355548954736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 103916399599773) (lf 121510263619740) (lf 3162451)) (node (lf 127005875298439) (lf 127008023109831) (lf 132506789404841) (lf 3391869)) (node (lf 1450033) (lf 999913480378728646) (lf 2007157) (lf 12885426211))) (node (node (node (lf 113811198697611) (lf 117661569302606) (lf 113811198697611) (lf 113811198697611)) (lf 35737953443865) (lf 66526963769431) (lf 3260709)) (node (lf 120409073868947) (lf 35738356260921) (lf 53332555800657) (lf 3408225)) (node (lf 15637881001) (lf 13490512009) (lf 130307900334283) (lf 100065222246416)) (node (lf 106114751783085) (lf 114912858316945) (lf 66528305946681) (lf 119858445107246))) (node (node (node (lf 1237139) (lf 133055269191766) (lf 1237139) (lf 1237139)) (lf 136901614280857) (lf 1117012018962530504) (lf 3473719)) (node (lf 6308741142) (lf 1153027620096901296) (lf 860261) (lf 3342697)) (node (lf 837765199746654346) (lf 129207314784459) (lf 1067481769849749676) (lf 100065759117336)) (node (lf 7084346957107568115856) (lf 133604958691475) (lf 9445854496202495295672) (lf 12214599734))))) (node (node (node (node (node (lf 1597575) (lf 131953610063926) (lf 1597575) (lf 1597575)) (lf 12550840467) (lf 8043744303020015894674) (lf 8255332459)) (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (lf 7084382990303170461848) (lf 12765696389844770185298) (lf 3391803)) (node (lf 88521156264080) (lf 614467) (lf 1941733) (lf 3506539)) (node (lf 4094042157) (lf 129207314768011) (lf 62129454063665) (lf 117657945423896))) (node (node (node (lf 7305658333200028598407) (lf 136351925076026) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1548469) (lf 16443482325) (lf 1711434935858593852)) (node (node (lf 5838921751) (lf 16108003440) (lf 5838921751) (lf 5838921751)) (lf 4094124061) (lf 53332555817037) (lf 3178821)) (node (lf 56628540137479) (lf 1026937276964864194) (lf 66528037642343) (lf 3277173)) (node (lf 11142112670088899674150) (lf 15906480269) (lf 1153054011597390000) (lf 119857237147676))) (node (node (node (lf 13624500363) (lf 14630469699) (lf 13624500363) (lf 13624500363)) (lf 101167352037526) (lf 118211661586583) (lf 3449251)) (node (lf 101715094462601) (lf 4362592315) (lf 794719) (lf 3424599)) (node (lf 3825541159) (lf 8486430125394151096454) (lf 8855486620552901755048) (lf 3539325)) (node (lf 35737416622097) (lf 1712209) (lf 8121131061) (lf 786467))) (node (node (node (lf 1225023082331250700) (lf 128656685744206) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 106115288719541) (lf 66526426865689) (lf 3326251)) (node (lf 1279072875734867988) (lf 1441187619047669808) (lf 1859683) (lf 3539297)) (node (lf 58827831894059) (lf 14564270217) (lf 129758144512170) (lf 117657408552976)) (node (lf 132503030849705) (lf 1728595) (lf 141303956283625) (lf 128654538260526)))) (node (node (node (node (lf 106662426919046) (lf 12482797626) (lf 106662426919046) (lf 106662426919046)) (lf 16308986039) (lf 1744981) (lf 8255266875)) (node (node (lf 810733705035423890) (lf 136354072559706) (lf 810733705035423890) (lf 810733705035423890)) (lf 11585104751533025091626) (lf 121510733439179) (lf 3522875)) (node (lf 811043) (lf 1663171) (lf 57731273482279) (lf 3375473)) (node (lf 11879686315) (lf 7315497035) (lf 1657386792259289136) (lf 126454038577176))) (node (node (node (lf 900812294115631238) (lf 117660629778496) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416622741) (lf 48934106587207) (lf 778303)) (node (node (lf 118207768879239) (lf 131956831289446) (lf 118207768879239) (lf 118207768879239)) (lf 4094074909) (lf 6510321749) (lf 3293511)) (node (lf 127005338443943) (lf 56630687948871) (lf 66527500754985) (lf 3424633)) (node (lf 97318524510375) (lf 1504253957957607494) (lf 1666398940121948258) (lf 128653330300956))) (node (node (node (lf 918828891648401546) (lf 1597541) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737953558569) (lf 972895731106496662) (lf 3522833)) (node (lf 7969822186296669536392) (lf 4228341815) (lf 6376054863) (lf 3391835)) (node (lf 11879653543) (lf 7047028807) (lf 59930565173323) (lf 3441023)) (node (lf 62126769446957) (lf 53331750412305) (lf 134706483601589) (lf 100067235512366))) (node (node (node (lf 7674638256168252850316) (lf 119861129461846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106115288719513) (lf 66526426767385) (lf 3506479)) (node (lf 8117414157133615939724) (lf 141300197728433) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 129204361732267) (lf 58829174317131) (lf 7584194667) (lf 126453501706256)) (node (lf 106114751766673) (lf 63228026216531) (lf 141303956054201) (lf 102266795671606)))) (node (node (node (node (lf 11208302727) (lf 119859250413626) (lf 11208302727) (lf 11208302727)) (lf 133053122248850) (lf 7852433429) (lf 8255348797)) (node (node (lf 1677910035) (lf 15704342624) (lf 1677910035) (lf 1677910035)) (lf 1414197357364863018) (lf 999920078253867210) (lf 3350935)) (node (lf 1482925) (lf 1646787) (lf 1612345298024710182) (lf 3482023)) (node (lf 12685025453) (lf 14027432139) (lf 141303419347153) (lf 136349643374616))) (node (node (node (lf 5033517067) (lf 15369502784) (lf 5033517067) (lf 5033517067)) (lf 34638441930791) (lf 12617996333166656798742) (lf 17249018097)) (node (node (lf 819738705199775878) (lf 133056611369066) (lf 819738705199775878) (lf 819738705199775878)) (lf 106115557187757) (lf 121510733455517) (lf 3440975)) (node (lf 100617059360903) (lf 118211393167559) (lf 108807751456828358694338600) (lf 3187075)) (node (lf 96768768688270) (lf 122609439695047) (lf 16443662563) (lf 11677319203))) (node (node (node (lf 96216999387271) (lf 16107724912) (lf 96216999387271) (lf 96216999387271)) (lf 35737953542169) (lf 53332287348821) (lf 3178789)) (node (lf 102814874558603) (lf 516151) (lf 14967070927) (lf 3539291)) (node (lf 12416589993) (lf 14027399367) (lf 13355992207901063921706) (lf 83572547584016)) (node (lf 62126769446929) (lf 53331750363153) (lf 2039929) (lf 13087653934))) (node (node (node (lf 5570224147) (lf 126458199326806) (lf 5570224147) (lf 5570224147)) (lf 136901614297241) (lf 119311441666201) (lf 3359031)) (node (lf 6308741142) (lf 141300197695649) (lf 1089999767986790594) (lf 3506535)) (node (lf 129205167055019) (lf 99740291179273090748661770) (lf 132507057873101) (lf 136349106503696)) (node (lf 132504104607913) (lf 120410953392339) (lf 1153058410180837560) (lf 113261912113206)))) (node (node (node (node (lf 13355835527) (lf 126456320278586) (lf 13355835527) (lf 13355835527)) (lf 7852204085) (lf 14295916693) (lf 7315628093)) (node (node (lf 47832447000599) (lf 15436914790) (lf 47832447000599) (lf 47832447000599)) (lf 1548349) (lf 990912328639266970) (lf 3473729)) (node (lf 1368103) (lf 1745097) (lf 127558852821158) (lf 3391859)) (node (lf 15906218125) (lf 14832771277) (lf 141303419117745) (lf 105563585773596))) (node (node (node (lf 11476787339) (lf 133053792796736) (lf 11476787339) (lf 11476787339)) (lf 1396149973036613654) (lf 119311441748119) (lf 3162371)) (node (node (lf 10330573028832560988168) (lf 136355683172466) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115557138589) (lf 1826911) (lf 3293523)) (node (lf 819750800968704134) (lf 118211393151111) (lf 136904835915977) (lf 3416479)) (node (lf 35737416622125) (lf 936862535504150670) (lf 8121131123) (lf 1597475))) (node (node (node (lf 113811198697607) (lf 119860592590926) (lf 113811198697607) (lf 113811198697607)) (lf 66524816023593) (lf 53332287348761) (lf 3309861)) (node (lf 120409073868939) (lf 35738222010417) (lf 12986944728738600517712) (lf 3440993)) (node (lf 15637749897) (lf 14564335817) (lf 130307900334251) (lf 102264245534736)) (node (lf 97318524526737) (lf 132505178595529) (lf 1693419988130267224) (lf 11677728814))) (node (node (node (lf 14161207443) (lf 136353804124246) (lf 14161207443) (lf 14161207443)) (lf 106115288604825) (lf 977398781112287384) (lf 3506487)) (node (lf 88521223381137) (lf 1153027620096901280) (lf 893029) (lf 3359083)) (node (lf 1053944578930204810) (lf 129206375243915) (lf 1080994217999302828) (lf 102264782405656)) (node (lf 8855234388183685070992) (lf 133605361377491) (lf 1007731) (lf 12214640694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23063b581cb0fbd 0x230e0e581d70fa5 0x230c3ad81c90ec1 0xf3426283aa9187) (w 0x231e1af8326918b 0x18cc1e283570781 0x232e3a586ee9193 0x233644a85271139)) (q (w 0x1a62467c46d0f1d 0xb3407b48d18e96 0x2264236879291a7 0xfc03048d5917a) (w 0x1a8e32586a280c3 0x233e45988cf1129 0x1cba46bc5b70ac9 0x236e34e88d98e62))) (q (q (w 0x1c4e39787310e25 0x147246ec35f0901 0x11dc19348df89e2 0x238e3a5866891c3) (w 0x239616582c90f9d 0x239e39787310dbd 0x23ae2f188e989ca 0x177a476c4c709c9)) (q (w 0x6c00748ef8a4e 0x1d2431848f180fa 0x1d2c39648f38c9a 0x191c39785e291eb) (w 0x23e63a586da91ef 0x18c436d874b0e91 0x1cb247ec4e511f7 0x149c47785111196)))) (q (q (q (w 0x24063a5868491ff 0x240e45783d90edd 0x44435586d90cbd 0x23cc3964905862a) (w 0x1bd2484c5e3120f 0x243628b890b8c92 0x23ba487c211001d 0x23443344911920e)) (q (w 0x178447a86768cd3 0x1a1c14b49138472 0x1916318874d0c8a 0x1592343c381092d) (w 0x152a48ac30f0626 0x6c1e1491782aa 0xe5e1cb88c69233 0x1d2c387491b8786))) (q (q (w 0x3a48fc749123b 0x1b6c27249218102 0x1b0c1e389238c9a 0xb3407c49258782) (w 0x2b409b8246924f 0x24ae3a986309253 0x3da496c0a701ed 0xf64272492f812a)) (q (w 0x24ce16887d29263 0x205a3f8c2d70fe1 0xf1249ac60d0c1e 0xf424e491b9236) (w 0x18cc1c183c5126f 0x131c26688809273 0xb2c16387d09277 0x24fe09d8520927b))))) (q (q (q (q (w 0x8e24a0c213001d 0x14642a4494384a2 0xa84170451986b6 0x171c1518622928b) (w 0x714299858a8547 0xd5c1af8450928f 0x252e48e86ee9293 0x149c28a894d8b12)) (q (w 0xf6c193494f8ade 0x6dc020856892a3 0x2556112821492a7 0x255e14789010d31) (w 0x1b724acc1390a3d 0x138c4adc73d0e7e 0x257e422800e92bb 0xb924b0c64d0e75))) (q (q (w 0x1b943714963858e 0x1ae24b3c6a112cb 0xebc3a889698e2e 0xc0a4b6c63112d7) (w 0x1b9435d496f83ee 0x191e323867a92e3 0x19ee39e873f0d35 0x364007497385ca)) (q (w 0x1d2c366497581aa 0x205a4bcc6db12ef 0x25d440b497b8c06 0x2124007497d9022) (w 0x36c06980d71093 0x25dc39d497d92fa 0x2606415800e92ff 0x3a4c1c84d001d)))) (q (q (q (w 0x190c35649859022 0x26263308315130f 0x18c24c5c33d0779 0x11cc470498d8e9e) (w 0x263e09c81b491c3 0x125a336c6490cd9 0x19da4c8c30f0622 0x236c2f149938e96)) (q (w 0x265e39886c6932b 0x1c6a4ccc74b0d85 0x3a4cdc58f0c96 0x192c338499d8fea) (w 0x26860b681b6933f 0x21fa4d1c1dd0601 0x269641787f904a2 0x1cf24d3c9990db5))) (q (q (w 0x78c08e49a98e7e 0x1fbc40087cf056a 0x77408e49ab832e 0x26be2ff8624935b) (w 0xc524d8c8750239 0xb5c3e749b38d4e 0x19824dbc2d9136b 0x6ea321c1110c86)) (q (w 0x26e60ba866180ba 0x3c4ddc03d0375 0x5ac14e80810482 0x26b60f189ac937b) (w 0x11324b3c96705c9 0x5dc0da49bf8802 0xc3418884529383 0x27160bb85689387)))))) (q (q (q (q (q (w 0xbf24cbc997086d 0x10c00749c783d6 0x272e27885669393 0x1aca4e6c4c309c5) (w 0x274636d89cf8e96 0x1cfc36749d3875e 0x275e02e83c293ab 0x22224ecc30d0691)) (q (w 0x24d649a88210c22 0x276e16c82d30fa1 0x26b24eec7310d6d 0xe0c24b49df844e) (w 0x278e09c852093c3 0x18c417288d10e91 0x27962ff82ad11a3 0x1f4a4f3c2ad0f31))) (q (q (w 0x148a4f4c2cd05b2 0x14524f5c30d0626 0x26ec14e49ed8a4e 0x1f5c00749bb82ea) (w 0x27c64e1800e93df 0x134626884c710e1 0x225a4f9c4c71129 0x27d6263889b09d2)) (q (w 0x224a4fbc2290125 0x14242dd49f9898e 0x5d40db49fb8a06 0x3ea4ffc05d13fb) (w 0xd842a44a0185b2 0x6e2501c5a70b46 0x1d4a502c12b03c6 0x14242fa4a078dca)))) (q (q (q (w 0x192438a4a098a0a 0x13da505c58f0c93 0x283600580450ad2 0x283e3ed845d0fd9) (w 0x28463d484ad1101 0x284e0c8819d0ad1 0x285628383a10afd 0x285e18f832307c9)) (q (w 0x1cb450cc74b0dfd 0xa9c0b382929437 0x44c08b8288943b 0x28860e382e6943f) (w 0x288e1b583e70941 0x1c72512c7310e41 0x55c0fe4a278e96 0x28a6513870e83fb))) (q (q (w 0x179238ec9610e39 0x141c2be49618e5a 0x18fe39b863e8afb 0x1c7a515c4c7112d) (w 0x289c396471f8e7e 0x47c28b4a2d8b5e 0x10962128092945f 0xa840d4866905c9)) (q (w 0x2762334c62f038e 0x23dc3a04a3186ae 0x193437f855691ef 0x28ce4d487108dff) (w 0x28c61e28a310781 0x1f4a51ac18f02fd 0x3ca128c7cf04a2 0xf7c1934a37812a))))) (q (q (q (q (w 0x6c03d800e9473 0x6b609281ac9477 0x13d2325c64b0d1d 0x240439d44f58a06) (w 0x28fe2598620947b 0x290602180450ad5 0x15aa521c4d310c1 0x1aca522c03f0082)) (q (w 0x131c521491d923a 0x291e49d83811487 0x1e2a524c3d90b1d 0x131c3fe4a4b898e) (w 0x293e2638982949b 0x1c12528c4c70fbd 0x1a2e34587058e2e 0x294e0c88197036d))) (q (q (w 0x1c0252ac14f036d 0x1a2c2ab47018e7e 0x9b417e468b8526 0x1c84398870294af) (w 0x2966325828e8e43 0x296e18783110941 0x1af635387370d79 0x20f252ec5250bc9)) (q (w 0x71c3b94a5f8b52 0x189a461c8c30fd2 0x26643874a618ade 0x2996263883294c7) (w 0x1632533c3ff0941 0x1cc43794a698ade 0x29b601e83c094d7 0x29be010802508a5)))) (q (q (q (w 0xef2538c421064d 0x23d43594a73866e 0x169c0ac854891eb 0xcfc22945498b42) (w 0x29de089828a94eb 0x17cc2fd82310ba5 0x29e623085e28463 0x1a2e317862b0d15)) (q (w 0x151a53dc4e91075 0x29f62f985f702ba 0x19c253fc13f0a3d 0x1e0c00746719336) (w 0xc0c11683008f07 0x193439d86269337 0x431f86a68c9b 0x59c345463f862a))) (q (q (w 0x2a0615b829c8d17 0x2a0e3ec84cf0fb5 0x1f72542c64b0521 0x13ca543c7db0992) (w 0x13143ef44f38a06 0xd641a24a898fb2 0x259e4b384e09517 0x1132546c6e50e31)) (q (w 0x109c2dd4a8f87fe 0x2a4e1fd849b1523 0x17da54ac3810779 0x6da54bc5f302ba) (w 0x2d40074a9983d2 0xe6424d4a9b8166 0x27407b4a9d8942 0x2a8628d84f4953f))))))) (q (q (q (q (q (q (w 0x2422551c2d301f1 0x23ec2704aa58b7e 0x27564ea874c91f7 0x13042548631090a) (w 0xa413180be954f 0xdb41ba863e8053 0xd841ab8520817f 0x2aae27885ba9553)) (q (w 0xb8a556c19d0239 0x26541714aaf855a 0x2ac64728630932b 0x1936242864d0d99) (w 0x16ec29285bd0bbd 0x15bc2aa4ab38a3a 0xd740184ab58c02 0x13920adc15b0032))) (q (q (w 0x2ae621b8ab7934e 0xbfa55dc2d301ed 0xfa431f4abd8202 0x14ac09443e987e2) (w 0x121a31fc5170a22 0x122255fc7170da6 0x1b4a306c60d06e6 0x23a42f24ac18e2e)) (q (w 0x149c561c46d11d3 0x10c1cf849c958b 0xe0c02e81b70782 0x136419e8452958f) (w 0x180c25484889593 0x295652a81ba9597 0x1382536c04514d9 0x2b3e2438acd92f2)))) (q (q (q (w 0xddc32086970d61 0x83c3e843778002 0x2b464f486308d63 0x162a546ca8d0dc5) (w 0x197c088852b03a6 0xaac18a86ab0db2 0x188431384130442 0x1622569c70f0e76)) (q (w 0xb9a56ac52907aa 0x74c2c5814d13d2 0x2b5e38786990fa6 0x138408884131311) (w 0x1f843db87d515ae 0x26261ea83d30db6 0xc5453384570fb5 0x1f74355838101b6))) (q (q (w 0x1b643f387eb0fa2 0x17fc302860313ce 0x1884314865f0c02 0x1f5456b89890222) (w 0x1f4c31987e10f6e 0x13841ea83d30e76 0xf343ec8a510db6 0x18a410f82e29313)) (q (w 0x2b5e39d86990552 0x2b5c56cc62d0c4d 0x294427189890552 0x262639d86db0fa6) (w 0x180c3f583ff0fb9 0x16a42bf4ad78bfe 0x18cc09f8113029e 0x9042fd85d4829f))))) (q (q (q (q (w 0x147c2dd822b029e 0xc7c1ad8357080e 0x159c31983451516 0x15e42a5414f89e2) (w 0x173c2e5811d1517 0x4742fb8a8a95b7 0x16ec20c82050482 0x554319832715b6)) (q (w 0x1c54560848a9517 0xf343e885890c22 0x12fc1f387df041e 0x8ac2ea4ac18fba) (w 0x1fa45608add8b76 0x2a2c18f853b0a7e 0x148c2928155027e 0x13c43eb87e30a3a))) (q (q (w 0x1b345654a8b8ada 0x2b06310873b0e96 0x1f7c2de84a90c06 0x2a2c0a784450b76) (w 0xdfc2b687d90fba 0x159c1b58385070e 0x12fc3eb87e30ad6 0x8520a7c00909e2)) (q (w 0x53c2dd817b0b9e 0x1dea0a7c00909e2 0x25404d844f08e6 0x2a2e25f80fa86ff) (w 0x27441d54adf85ae 0xb5c4964ae189ca 0x1e62572c7db15c7 0xdfc07d4ae78956)))) (q (q (q (w 0x1f3c16b84bf06ff 0x1f6c0538a8a95d3 0xd1c3e782d715d2 0xdfa0a7c7d7029e) (w 0x29c56f437f85ae 0x2b7e2bc811c9517 0x17dc54b8a7d044a 0x472575c63315d3)) (q (w 0x2bbe3e98aed8502 0x1f6a578c2d701ed 0x1f3c0a784d91516 0x172c2388aea829f) (w 0x2bce1e685889517 0x2bd63a986030c61 0x2a2e2e58aab1515 0x83c555c9db01f1))) (q (q (w 0x53e0a78af7897e 0x4cc57cc53d0a3d 0x2bf623684e095f7 0x139257fc20f13b5) (w 0x1d2c18a86db07ae 0x18c447d8749094e 0x432086970d5a 0x1edc3ea80a50142)) (q (w 0x23ea580c6110fc2 0x120c26d4b038952 0x2c1e16b8630960b 0x2c2639e873f0e9a) (w 0x12fc22789db125d 0x2c3607887989617 0x10dc3188a070d95 0x13641a3837e940f)))))) (q (q (q (q (q (w 0x13821bfc7d7097e 0x2c3e39e873f0dba 0x18c2588c4a90c42 0xdfc5724b138e9a) (w 0x6540be4b15897e 0x23ea58bc56b1282 0x8443e74b198966 0x3c58b84f1162a)) (q (w 0x2b0258ac7d7029e 0x135c3ee87df0952 0x265a560c605097e 0x18c43a78a0f014e) (w 0x1f941bf87db065e 0x8443e782cf097e 0x1f7c3ec8605001e 0x25043e885cb1582))) (q (q (w 0xdac2ae85bb0b7a 0x53c58a87d70ada 0x148c0aa8ada86ff 0xdfc26a83450a3a) (w 0x25043e88ac10712 0xdac2ae85bb0b7a 0x1f5c3f1814f162a 0x1f420a7c3230ada)) (q (w 0x2b8c3e7437f9576 0xdfc560c20f132f 0x11ec3bd84bf013a 0x172c54587db15d6) (w 0x16f45884a8b8fc6 0x4c4139824695d7 0x18444ed8b02962b 0x12fc10787d1162f)))) (q (q (q (w 0x180c5754b1b8fba 0x283c58d8996963b 0x2c6e26b87db0fbe 0x162258fc4bf09b2) (w 0xf34590c4e1151a 0x2c963018b029647 0x1cfc3a64b27897e 0x1884594c6310e7a)) (q (w 0x180c596c4a91657 0x3fc0284b2f8b7a 0x4740fc806d00e2 0xf3c3f4875b0af2) (w 0x82427183c7079a 0x33a598c7e30952 0x2cc410a8955011a 0x7c57a86e50dc6))) (q (q (w 0x1dec057844f0032 0xb5c593845508da 0x1f743ef8af70f9e 0xc25f832309aa) (w 0x663ec814f000a 0xf24046c6ad0629 0x2fc33283ab0d2e 0xfc4297852d0252)) (q (w 0x1ae421985110a2e 0x1cc438b86c70de6 0x16ec3a7875109ce 0x1edc3ea8b2f0c62) (w 0x2be197840f0fc2 0x472227c4a909c1 0x25412385790262 0x23bc21b82490fd2))))) (q (q (q (q (w 0x1cc439686c70bc6 0x18c43a4874f0e96 0x1f8c2de85cf0c0a 0x2c9e25f80f88d5b) (w 0x12fc5718af70f9d 0x1fb458f80190fb6 0x283c58e40199516 0x4d457c4a8b8fbe)) (q (w 0x147a57bc11d0afe 0x44c56d851d004a 0x13c42dd85cf15ee 0x53c00c8adb8646) (w 0x44c2a340198fc6 0x18dc57bc57f029f 0x113412186350bf2 0x2be619185cb08e2))) (q (q (w 0x83c58ec4cd06fd 0x1b543728af4963f 0x2b3c25383770916 0x190434b86c107e6) (w 0x2c7404c80970002 0x1f5422684730ef6 0x10b4207854d0f6e 0x1f444ed84c10c22)) (q (w 0x25c04a8b1c812f 0x1dea04bc0330752 0x1154236844d0162 0x83c00787df012e) (w 0x1f8c57c87ed0422 0x25e00c85ab0fae 0x26654b8adf14f9 0x17dc2fc86370a8d)))) (q (q (q (w 0xdde10a8955022a 0xf9406180c700d5 0x17e4536803d050e 0x6740cf8547053a) (w 0x18e42bf81130332 0xddc10480990c6e 0x11342af807d001e 0xc8c2e584710b76)) (q (w 0x31e31d86348187 0x8ec27088f90ced 0xa1e16b809b033f 0x1dec12a84c10952) (w 0xfce3e7845508e6 0x1f3c16b8251033d 0x157e26080fa833f 0x157a360caf10f9d))) (q (q (w 0xfcc226809505ae 0x1f5c06187ed0f9e 0x643ee80970fc6 0x30e4a68510812f) (w 0x17ca04bc0970fbd 0x1f3a1f9c6370b2a 0x18dc31a459595ca 0x3c02a83e5129b)) (q (w 0xf1419185950422 0x643eb8349077a 0x2b9615087d095bf 0x276c3ad8b0106fd) (w 0x3c3e8803300aa 0x1f5c2ca8211041e 0xf1450787db081e 0x2b7c00c87d70692)))))))) (q (q (q (q (q (q (q (w 0x2b7e4ed86308b2b 0x25c54385950fbd 0x239458140978fba 0x2c7c05b45958996) (w 0x112c04a847300fa 0x27c55c40b788a6 0x2be636d84e295e3 0x2c063e784cb15c5)) (q (w 0x2c0e3e884cb162d 0x23e63a488f909bd 0x9dc2bf814f0bf1 0x2c0c22a845f0ef6) (w 0x83c4a683230fc6 0x643ef85cb1602 0x149c1e680c2829f 0x2c0e37286ca9603))) (q (q (w 0x29c16b843715ea 0xcbc26587cf15eb 0x2bc05280fc962f 0x15b4265860313b6) (w 0x2be58b8235041e 0x3f605382d7140d 0x2ba11ac17b1281 0x2be3f687db141e)) (q (w 0x1f7a503c2d30c61 0x2dc3ed814f015e 0x25c3ec87d7068e 0x25e00c87e50fba) (w 0x2be10a800902f9 0x144205bc32f01f9 0x1cec37986210bb2 0x1d243a7874b0e62)))) (q (q (q (w 0xa4451e862681fb 0x276c302814f854e 0x20400780df0fa2 0x128c3eb89750f32) (w 0x15b404b84a1092e 0xe1400740978032 0x11341a3807d12eb 0x15b45754b178896)) (q (w 0x1f7c2ae85bb0c06 0x283c3ef4b1d8fba 0x172c5438b1d163f 0x126a58ec55d0b76) (w 0x2c5c58e83871242 0x1f5c2dd8423084e 0x25e04b855d0032 0x149c47787130b11))) (q (q (w 0xc0a389c7e50fd2 0x924128875b020a 0x162c2f283d9037a 0x2c76387872d0b12) (w 0x1a0205bc0b70fb1 0x8ec3aa86818d4a 0x27e04f82550c62 0x24f431a863b0fa5)) (q (w 0x83c58087e911f6 0x16ec3f684a909ce 0x108c23887d90fbe 0x114c2268a750652) (w 0x2cbe301856d016a 0x2cc622580230899 0x2cbc3e78255050d 0x1fb4239877b0fca))))) (q (q (q (q (w 0x2cc43ef84a908e2 0x2cc43ef84550982 0x2cbe13b85f8850f 0x83c599caa30fa1) (w 0x25c3ee8287150e 0x7c1de4b358032 0x1d4c5834b378782 0xf1c26f86e30dca)) (q (w 0x180c25480b7166e 0x2a1c59a87df0f9e 0x25c3ee82870fb6 0x2bda05bc7e50032) (w 0x9dc2fc85f70b26 0x117c2e5877b132e 0x1f6c19187e3141e 0x115400c8097050e))) (q (q (w 0x3f607e86308b27 0x2a1c05b85930fbd 0x1f7404b8019050e 0xcfc00d83c4816f) (w 0xa843e9428794ea 0x29d6578877a8b27 0x1641e283290185 0x149c59b83c707ca)) (q (w 0x18c4542875487cb 0x2cc45438a8a95e3 0x15742dd84230b96 0x642b687dd016e) (w 0x2b6455740b7812e 0x1b8c37286a10e8a 0x17e44f3824909c2 0x44c31c85470fa6)))) (q (q (q (w 0x15b43f1857f14fa 0x18dc5744a8b8f32 0x2a2e3f18a8b15b3 0xf943ec832f1601) (w 0xb8a1f2c7df0fd2 0x18a431385db0c5a 0x1a8437b87450a22 0x138419786e30dca)) (q (w 0x1f4c59b89e70fb2 0xf9431a863b0b2e 0x1fb43ef84c30ada 0x1f7c26187e51516) (w 0x165e053823a87cb 0x19dc3e78a8b91ca 0x17e43a5824904ee 0x44c0c085471312))) (q (q (w 0x18e43f4857f0fa6 0x15b43f186350c6e 0xf94507845f0ef6 0x2cc42dd87db09ce) (w 0x12dc21084270fbe 0x6419184970946 0x1c4a1f2c0b7012e 0x265233bc7e9079a)) (q (w 0x239410a80db13ce 0x1ab2389c7d304a2 0x1c4c10787d1127a 0x283c33b863b0fa6) (w 0x172c3ed832f0fda 0x142de85cf0fca 0x2a0c31a87df0ada 0x2a4c3ec84231662)))))) (q (q (q (q (q (w 0xf942ae83810b76 0x25e04b8019016e 0x1641e1832915e9 0x1f3c1e383d90eb6) (w 0xa6c0be40b78fd2 0x47457d821487cb 0x13c40ca82350afe 0x1f3c16b823e8abb)) (q (w 0x14f428f811f0266 0x23143f48579023a 0x1cf439f86790d6a 0x15b43f184a90c42) (w 0xdac3ef80950c06 0x1f43ec855d0ad6 0x112c2268329067a 0x2b6c00c83230fae))) (q (q (w 0x108c2e785bd0fc6 0x8fe04b84f10b76 0x2a1c3ef8a0f15d5 0x15b43ee8603047e) (w 0x25c27885bb0b96 0x125c0228920847f 0x16ec213823f1526 0x1f8c04b84f115b6)) (q (w 0x17ea00cc0190fae 0x162426f852508aa 0x1f3a04bc7d9079a 0xd1c225423f960e) (w 0x281c3e8455d9662 0x1cfc3a6823f041e 0x16ec2de86210e7a 0x2b5456987d28cef)))) (q (q (q (w 0x1d2c53e870f0c72 0x18c447d874908aa 0x1f843db87d5136a 0x19e63f287e90fc6) (w 0x1ab638b8751160d 0x1fb429385110dea 0x1fa41de83290cf2 0x1f4a33cc7e50f9e)) (q (w 0x11545698a7d0c72 0x1b6c38784df15aa 0x26d431887490e96 0x1f8c3f087b70faa) (w 0x112a4c4c7e50fd2 0x2c04590832908aa 0xf344c487ed0a4e 0x1f943f486790fb2))) (q (q (w 0xef459b83488cf3 0x2c044c487ec93cf 0x279c3ec832f079a 0x1fa43eb86790fb6) (w 0x130455546798fca 0x19e4569c20f140f 0x12a426086030b6e 0x1154270467989ce)) (q (w 0x2ba61e684e295b7 0xe2c2b686790ced 0x180c2bb83a10736 0x6419384a90982) (w 0x188233bc7e30fae 0x1f3c2dd85bd1612 0x1f8c56d8a7c8cf3 0x18c43a4874b0db6))))) (q (q (q (q (w 0x1dea575c4c105ae 0x283c293809f163a 0x1d243a58aeb0fda 0x13643ed82d70c62) (w 0x1f3c31984c10fd2 0x2ac4577409f8fca 0x1b942fa8753044a 0x137c59086e30a4a)) (q (w 0x1fa43f18a7d08aa 0x1624356871495df 0xf3457787ed0a4e 0x19e42db809f0fb2) (w 0x180c3f287e90f9e 0x27e31984a90982 0x25c26c8349077d 0x1cf439f86dd0e22))) (q (q (w 0x188413a8003007e 0x15ac2de85d502fa 0x47431987d70b76 0x29455d40978fc6) (w 0x1224243803707d2 0x1a3c3678ad5052e 0x1d2c352873f0e1e 0x18c43a487550e9a)) (q (w 0x1f5426c87db13b6 0x130430187e10f6e 0x2c821a4c7d10952 0x9d42fa84550a4a) (w 0x2c2c507467994fa 0x2c04590832908aa 0xf3433c87ed0a4e 0x139c2db83490fb2)))) (q (q (q (w 0x814107811d012e 0xe6c1c5856d013e 0x1f943f4857b0742 0x12a426086030aee) (w 0x1f8c3eb8019064e 0x5f204bc6770c66 0x18c204fc03f046a 0x27455d4349899a)) (q (w 0x19e610787ce8cef 0x1f7a356c9db05ae 0x10c1f24097812e 0x1e62388c56b07cb) (w 0x29ac2884aef81b6 0x181431885250e9e 0x9dc3e889db0bea 0x11fc57187cf041e))) (q (q (w 0x1f6c3f185b714fa 0x30a57ac4e70fca 0x2bd43f64af78a4a 0xcbc38884e71602) (w 0x135c3ed87df0fb2 0x127c25f863309aa 0x15b404b87dd092e 0x1fa42bd83a30736)) (q (w 0x6419385770fca 0x2ba04bc7e30fae 0x147c0128133046a 0x4742ea85410a3a) (w 0x13c42dd856b0456 0xc9c1cd857b012e 0x663eb87e30032 0x1b6c04bc3d909c5))))))) (q (q (q (q (q (q (w 0x1d2402a874b0eb6 0x26d42018631001e 0x1f5c1e08b3713ce 0x1d3411f40af8fd2) (w 0x16f4310873d0e7e 0x2bc3ec83cd1312 0x2be3f480190ada 0x138a11fc45509bd)) (q (w 0x130424385d592f2 0x1cf63ec83cd0e23 0x180c2548ad3015d 0x25e6260838b0742) (w 0x15fc0ca85b90ad5 0x25e600c87e312f2 0xf342c48abf0e29 0x3f459049898fb2))) (q (q (w 0x1d6c27383d905ae 0x3c0bd80550ad6 0x279c1948403140e 0x1f5c1de83c1166e) (w 0x180c1d084c10ada 0x643f285270952 0x641f3856d1312 0x1f943f685270982)) (q (w 0x1f3a07ec4a90c06 0x1f7c4bc80fd15a6 0x298c21940fd8fd2 0x26261e6832f0b12) (w 0x1c5438b86e109c9 0x279c1e38a078b12 0x1f6c50789890fb2 0x149c07e832707f2)))) (q (q (q (w 0x1f8c3f489790fda 0x641f3856d0fae 0x3f63ef84c10fca 0x1dec3e9845f0b29) (w 0x9f413d826b0fb2 0xfcc2fb809913ce 0x180c3eb87e30c6e 0xf1c38840998fb6)) (q (w 0x113a1f9c4a90c06 0x10cc361874b0db6 0xfcc4f387d9065e 0x10743ed8099141e) (w 0x15dc19383f90832 0xf9c3eb87e301fa 0x1f7c26087e50032 0x3f6107893c8133))) (q (q (w 0x1f4c3018997154e 0xf9c3f18a7d0c72 0x1f6c20e84190982 0x2da1f9c01907f2) (w 0x12a45538b2115fe 0x149c4c487d90c06 0x15b43f284c10fd2 0x26243ec8385001e)) (q (w 0xfcc3f68a0f0a4e 0x13041f3856d0fd2 0xfe43ed83fd06d6 0x1f8c3eb839b064e) (w 0x138205bc7e50032 0x1d2c36d8ad9141e 0x180c25484850d9a 0xfe420c841d016e))))) (q (q (q (q (w 0x2641b5839b064e 0xf9c3eb87e30982 0x10ca04cc7df0032 0x2de1e684c3156e) (w 0x1bac2fd84ef15ed 0x1aac08e86d9050a 0x29f43bd83150b9a 0xfce22d845f08ae)) (q (w 0x12cc06780ad015d 0xac06d87990126 0x10c142800f02fa 0x16d42e6856b023a) (w 0xe8c24e84c3080a 0x2dc22f877b08aa 0x15ec4f387d9065e 0x15dc3f4839b0716))) (q (q (w 0x1f5c1fd83270742 0x1f6c1f387e50fc6 0x6404c87dd07fe 0x130c4cb40938fbe) (w 0x1f7c1ff80af8fb6 0x2cbc00c80990fba 0x117c3bd84550126 0x1bac27780c30a4a)) (q (w 0x115c18a86ab0db2 0x1f541f380b708b6 0x1f843db85ab0a9a 0x279c3ec83cd065e) (w 0x1f7c1cd83a10716 0xfec19385770fd2 0xffc3ed87e30fae 0x1f9400c80990fba)))) (q (q (q (w 0x24b431f40938ada 0x138c37186e50dee 0x3c3cc80110966 0x18143e880df01b6) (w 0x198c27780930c5a 0xc5435586d90dd6 0xcbc05b845b08ae 0x1f544f387d9079a)) (q (w 0x15342d587e10f6e 0x130c3f2840507ce 0xe841c583ff0fb6 0xe6c24e85770fd2) (w 0x1f741fd83270746 0x1f8c3eb80190132 0x279c3ec40118fbe 0x1fb450785271312))) (q (q (w 0x15dc1d087e90022 0x1f6c19384c30736 0x2643ee83ff07f6 0x15b43eb87e30fbe) (w 0x463f2801907ce 0x1a9a049c91f0c61 0x26618a86e90e6e 0x1c5438b86e109c5)) (q (w 0x29f43f685270b12 0x2b5c4ae86210b7a 0x1f643ee83cd0952 0x1f8c26c84d50876) (w 0x12fc3f280190ada 0x113e3f480110c66 0x115450785bd14f9 0x1d2c39d88fb0c42)))))) (q (q (q (q (q (w 0x180c35686310e92 0x1f8c26b87dd0952 0x4431984bf0ada 0xfcc5074595889e) (w 0xf3419780b708aa 0xe2c2bd85950fb2 0x1f8c3f087b70faa 0xf9c2b6854d0b56)) (q (w 0x4431987e50032 0xfce22787db0fd2 0x12fc2548603159d 0x16d636c87288b2b) (w 0x1f7453e8a0f0b29 0xc9c1fd8419083a 0x1f5c3f1844f07e6 0x44319801907ce))) (q (q (w 0x113e293851087e7 0x1f7a2cac157048d 0x106456c43f387e6 0xfcc2bb8327083a) (w 0x18fe00c87e30fae 0x18fc331ca0f159d 0x4425f83e70952 0xfe41fd87dd0c06)) (q (w 0x1f5c1f98577064e 0x463ef80190fc6 0xfce2fc824112a9 0x150428f81510bf5) (w 0x1a9e4c5873c8c7f 0x472388c39b0742 0x10742e683270af6 0x13c431f85f70e7b)))) (q (q (q (w 0x24b6112811c923f 0x14743ec85251645 0x147a4aac44509b2 0x81408e495d8266) (w 0x13043018b1092f3 0x10144e4849c9313 0x15ac09a89890fba 0x15041cd83a30a3e)) (q (w 0x16f420e873d064e 0x642b687d70fc6 0xfca39ec01109e2 0x147c1a1843d046a) (w 0xf3459085250a3a 0xe844c5856b0fb2 0x1f8c19384070736 0x1cf4042856d0fae))) (q (q (w 0xfce00c801109e2 0xcd42e485b50d5d 0xf341ea82210026 0x137c3108433086a) (w 0x1cfc36d873b0d8a 0x193436686cf0e96 0x6542b5836b090a 0x103c1fc857f0fb6)) (q (w 0x180c25483f30646 0x1f843ea84830982 0xf9c2b685ab0fc6 0x44278850b0032) (w 0x127219ac5d70fd2 0xe8c2bd856b07ca 0x13c41fd83270736 0xcd41f9c7dd07cb))))) (q (q (q (q (w 0x1f8c3eb80190022 0x1b3424343358fbe 0x1c4420345b58e96 0x120c00883e7064e) (w 0x1f8c3eb84a90c06 0x138a362c019010a 0x1c34354831507a6 0x188411085c90e4e)) (q (w 0x1b343a586db0e76 0x15ac1b584850c9a 0x15fc3ed819508b6 0x1b14191840f07f2) (w 0x1f843ea84c10952 0x13c41f3856d0b56 0xcd42eb87e90022 0x1f7c3f180190c06))) (q (q (w 0x643eb87e307e6 0x12fc4aa43358022 0xdac566848487e7 0xc8c2bf81950ad6) (w 0x15b404283f3080e 0x1fa400884f107ce 0x180c2418335097e 0x1f8c3eb80190952)) (q (w 0x1f3c54587d287e7 0x1dec33f82770506 0x1f6c36a845f0dca 0xc9c1b583f9090a) (w 0x4740ca857b0ad6 0x18fc48f8249044a 0xf9c25483f308aa 0x18cc25f801109e2)))) (q (q (q (w 0x1f5c00c8603066a 0x2c32141c7df0fc6 0x4742598229044e 0x147429285411642) (w 0xf9c2b680b70652 0x1f8c00c801109e2 0x9f408e43f3879a 0x117c31f891f0ef6)) (q (w 0x15ec1d383f308aa 0x1f6c19387df0fb2 0xffc1fd848d09ae 0x18cc14187dd0922) (w 0x1f5c3f18335097e 0x1fa400884f10032 0xa0e2da86da84fb 0x262c3ec83cd09be))) (q (q (w 0xf9c3eb8085080e 0x12a430184c10906 0x16245198620866b 0x4cc11a821487e7) (w 0xcd43538a0e842b 0xe6c1d086030952 0xf9c3eb87e3064e 0x9f43f480110032)) (q (w 0x3c1c28344866b 0x15ac28e851f004a 0x123608981950a96 0x147c1028341027d) (w 0x12462a5811d0a3a 0x147428f83410429 0xd1210ac11509e2 0x15ee28e851f004a))))))))) (q (q (q (q (q (q (q (q (w 0x3c09a83410a45 0x27c4924135870a 0x148c19483410866 0x13c42b5821502aa) (w 0x27e2788491026a 0xca438b86c90865 0x5542c485230e2a 0xf342bd85250a96)) (q (w 0x283c246809f0fb2 0xcd41fe83f90fb6 0xf9c2b687d70fc6 0x1fa400884f10032) (w 0x148a04fc4c104fa 0x101a09ac51d122e 0x120c00c87d7010a 0xcd62928588842b))) (q (q (w 0xc8c1fe848d0afd 0x1f5c04f8445042a 0x13c413e81350032 0x1f6204fc7e30022) (w 0x283c1f284d7016e 0x27c3ee83ff0fb6 0x1fa400c83e70fae 0x13c413e81350652)) (q (w 0x27e3ef87e30022 0x2de29c86370be5 0x2dc3ef84a90cc5 0x10743ee8a870c06) (w 0xc9c1fd83f90832 0x1f5c3f1809f0aee 0x46008801907ce 0xa5a00cc271048d)))) (q (q (q (w 0x1d4c56f409f8c22 0x12a426f86e30dca 0x1f441e08611078e 0x15a4260817b007e) (w 0x130459240b786f6 0x3c10889b5042b 0xdec14387d7016e 0x2a6c0bd837e816f)) (q (w 0xdec2b484c10fae 0x2542af427d812a 0x1154226827d136a 0x27a205bc011016e) (w 0x1d4c31886350c72 0x180c26f86e30dca 0x1f641e684c10952 0x1f5c2ae84550fd2))) (q (q (w 0x1f8c3eb8327016e 0x3dc04d877a816f 0x84423c87cf136a 0x28ec0078a51089a) (w 0x1f5c14383c114da 0x3dc04d867884fb 0x2a2431886050fa2 0x276c06f8a9a86ff)) (q (w 0x1f4a1f2c34708a6 0x91c1078271127a 0x1f3c1f28a6f016a 0x11e43bd837f05ae) (w 0x1b943a987d70aba 0xf3422a84df0dc6 0x9f43ec8a890aba 0xdf424b84a3073e))))) (q (q (q (q (w 0xc9c05b87dd153a 0x1f7c3f487e30fae 0x9f63a58af8816f 0x180c1bfc6310e92) (w 0xff616b83e58952 0xff43e78aff07c9 0x1f7c3ec87dd079a 0x12fc1fec4d909aa)) (q (w 0x273205bc7e9016e 0x10e2203c74b0db6 0x49c1f480bf0146 0x1b6437584ef0a2e) (w 0x115c1ba83150d56 0x1ae426f88c508b6 0x1c5c36d86c70de6 0x1d3c3a8874b0e62))) (q (q (w 0xf3419784c30e92 0x2fe1bd89e68147 0x1f7a093c32f075d 0x2b42057c0b7015e) (w 0x273437186e50ea6 0x279c31a83c70c72 0x1f6c26187d706f6 0xcbc261896a86eb)) (q (w 0x274c26f43e9879a 0x10e61e6832f0986 0x18c2222c1550a8d 0x1f641f4845795fe) (w 0x130c3f287e906ea 0xdd630184a90fb6 0x2bfc31886050d61 0x1f641f487db0986)))) (q (q (q (w 0xdf424b839f13ce 0x1f5c19383750fba 0x1fa405b87db0fc6 0x2be3ef80af0fca) (w 0x29f42fa827708fd 0x14942c186210b7a 0x16402a890e86eb 0xdd42888329077e)) (q (w 0x1cc43ad873b0de6 0x1d3c1e383d90e96 0x1fa431883e50e92 0x1f3c25486030fca) (w 0x1f5c3ed87df15c6 0x2b8c3e78aff0fc6 0xc9c1bd856509ce 0x1f6c00887e30fae))) (q (q (w 0x2ac21bac633097e 0x1edc3ea87cf0146 0xdd458240a38fc2 0x25b21bac0af016e) (w 0x137a22dc2d7079a 0x1bba246c437134e 0x17ec2928511080e 0x1dec2e6811d050a)) (q (w 0x123422a845f14fa 0x127a142c7e50fc6 0xa1425184b315de 0x116c30287d102e6) (w 0x1fa41e687dd014e 0x18c2142c7e5065e 0x83c3e8860507d2 0x139c14287cf15fe)))))) (q (q (q (q (q (w 0x1f7c2b285690fb2 0xdd43ee837d09ae 0x1f6c3f187d7064e 0x1f9400887e9016e) (w 0x2be0578633097e 0x246c1de83dd00c1 0x1bcc28883290896 0xb5c318874f0e62)) (q (w 0x15a414387d70fc6 0xc9c1bd856509ce 0x18600887e30fae 0x112c22980b10901) (w 0x1c5c3a88456816f 0x2dc19485110dea 0x130430180610f9e 0x139c3ef87ed0a4e))) (q (q (w 0x1f5c193837b0aca 0x2482030c0110fc6 0x1843ee8a9d0086 0x441bd82870ad2) (w 0x1863f187d7064e 0xcac142c6ab0629 0x139c32f85110db2 0x171c0a485bb0222)) (q (w 0x17942c785bd0b8a 0x1ccc37b871911de 0x137c2b986e30dca 0xdd61e685271642) (w 0x12a43ee837d092d 0x157422a83750946 0x1f7c03087d91512 0x1f943f087b70faa)))) (q (q (q (w 0x1f8c3eb83270716 0x18605787ed0fd2 0x19921a4c6030691 0x51c0948315130e) (w 0x17141968331046e 0x179431885110a26 0x1ccc3a986f711de 0xf1c26f86e30dca)) (q (w 0xdd43ec837b13ce 0x1edc3ea8a0f0952 0x149c1c587d70fc2 0x1f6c26487e50fda) (w 0x1f5c19387df0c06 0x2bc56e84e70fd2 0xdd2094c0610fc6 0x1f7c3ec8a83141e))) (q (q (w 0x125c251839f13ce 0x18409487dd06fa 0x1f943f087b70faa 0x1f8c3eb83270716) (w 0x18605787ed0fd2 0x4a628889230ddd 0x177a0a3c25105c5 0x83c0a3423791ce)) (q (w 0x1fa20a3c6e50d42 0x2c92198c4bf07fa 0x283c25f83e98d5a 0x2bc03087df0662) (w 0x1b6c30c84de87fb 0x2c0447f86ef0e96 0x139c19783cd0a22 0x1f7c2b287d9141e))))) (q (q (q (q (w 0xff43ee837d09ae 0x18425f83310fb6 0x1fa405787ed0a4e 0x1f5c19387e50022) (w 0x2be4a680618fc6 0x11b422680ab0ef5 0x130407c40ab88aa 0xf6c2a4863b13d2)) (q (w 0x1f8c3eb83270022 0xcc63ef80af00c2 0x23ea1fec8f90c61 0x115431a863b13d2) (w 0x1f7c03087d70aba 0x115e26088fa880f 0x115c22dc0fd11c9 0x18d422bc63b0fa6))) (q (q (w 0x12a41988407141e 0x180c03087df0982 0x29643aa40af815e 0x11541bb43318c62) (w 0x2be59380ae86ef 0xeb4246c9d109c5 0xdac2afc3cf0923 0x63c0f985690eb6)) (q (w 0x16842d38543023a 0x16d631984bf0fc6 0x3e2057c6ad015d 0x18d425f864d8d5a) (w 0x51c3e846638c6e 0x138431686050dc6 0x2cc41438455080e 0xab425186630fda)))) (q (q (q (w 0x125c3ef84b90f32 0xdf431a863b0fa6 0x1f5c19380af0fba 0xa1c54480610fc6) (w 0x2a740218081001e 0xc9c1be80110ad2 0x2bc3ee87e30fae 0xfd435e8314828f)) (q (w 0x14b403a8411062b 0x14440738433086e 0x1d2c37b86550d86 0x1b9c36d86e50d4a) (w 0x1f64270832f0dc6 0x1f6c4f38a83141e 0x1f7c3e982ad028e 0x12e41cf863b0f32))) (q (q (w 0x1f5424b86350946 0x139c1c585ab0fc2 0x198c3f6837d0aca 0xc9c03080af0fba) (w 0x1f9400887e30fae 0x51e4e984e480eb 0x1f641e3845d065e 0x135c2a487db0fbe)) (q (w 0x1d425f863309aa 0x2bc3ee86630fda 0x1f9400887e300c2 0x1a14254827c80c3) (w 0x276c26682970fbe 0x1f441e08611078e 0x15a40bd803f02c2 0x157403e8b17001e))))))) (q (q (q (q (q (q (w 0x1f5c238844d1662 0x2be254843880eb 0x1b5213ec36b1595 0x3f44da44078dca) (w 0x198e1e383e481fb 0x120c54387d713ce 0xdb405146658fbe 0x19943ec832f118a)) (q (w 0x58404f87d1041e 0x442a685ab0ad2 0x1a3c3ef84a90fd2 0x1c5c35c87550d4a) (w 0x1f4c07e86310ea2 0x180c3f287db0c72 0x9f42418a870c6e 0x18c43a6873f0d9e))) (q (q (w 0x18e43e9860301fa 0x120c54387df0c6a 0x1d6030801100ea 0x128204fc0df0941) (w 0x2c5c00785690086 0x11c42268b3100fa 0x1f4430286448147 0x12841b6c1610536)) (q (w 0x11ec53a46458ad2 0x9242cb466588aa 0x83c3e786650bf2 0x144430285250fa2) (w 0x1d4433e86f70c62 0x1ae435d87170dca 0x1f6419783cd118a 0x139c322836b0702)))) (q (q (q (w 0x130c2e580fd0b76 0x1fa43e980a30fb6 0x18d431b86390fbe 0x443eb80750fba) (w 0x16d203ac0610fca 0x12fc00884a90cc6 0x1f7c3f18a7d0d5a 0x18cc23885f7044a)) (q (w 0x13643ec80610b96 0x2bfc47d40a380ea 0x29f422a8aeb0f9e 0x18cc25f85cb0fc6) (w 0xdda07ec4a90c06 0x23ec10282090416 0x169c2a1818f023a 0x1f8c1f283c70b42))) (q (q (w 0x82e35684a90c06 0x16842f983c7047d 0x1b6c37985110a4a 0x1d243a7874b0e62) (w 0x18cc25f820a847f 0x23ec217823e8417 0x12a43018349154e 0xdac31984bf0d5a)) (q (w 0x4407e820b0ad2 0x1842e585bb09ce 0x1f9405187db00ea 0x27455c40a38fbe) (w 0xf3422a847b0ef6 0xcbc3f187e914fa 0x149428840fd8fca 0xf1c37285a10dee))))) (q (q (q (q (w 0x27421b8ab90d96 0x82e22a847b0ef6 0x1f4410785970f9d 0x19f435686310c0a) (w 0x144437a87170ea2 0x17cc2fb85250492 0x1f6419780fd0416 0x135426b87db0fbe)) (q (w 0x12fc31980a30fba 0x172c2dd84e700ea 0x1d603087e50022 0x28e5988b170ac9) (w 0x3f646288f511dd 0x279a105c5711641 0x1b3c26f83c704fa 0x1d343a5873f0db6))) (q (q (w 0x180c3eb86310e92 0x283c057423f8952 0x115c3f440af8fb6 0x1f7c2548a0f015e) (w 0x8fa057c6030fca 0x1f643ef8a0f0d5a 0x2be03a8635015e 0x159c2b280470711)) (q (w 0x12a436f84e0847f 0x28e2db80a284fb 0xd2604a80b10d81 0xdde3f2844f0fd1) (w 0x1f4c22d82a1051d 0x1a3437b83770c76 0x11b426f86e30dca 0xf041e383490ef6)))) (q (q (q (w 0x5840bd803f0fa2 0xca458b800f0ad2 0x11342258b3100fa 0x1fb400887d70aba) (w 0x139c3ef863500ea 0xf3410543498b76 0x1f7a105c52706ea 0x12a41a4845507d2)) (q (w 0xd2605786030fbe 0xdd6397873104f9 0x1f5c1a484230145 0x28e05780610022) (w 0x2be2f288db05c5 0x82c580861911fd 0x1ab4322420b865e 0x1f5410587d90702))) (q (q (w 0x1f9400887e10f6e 0x1f7c50785bb09ce 0x1fb405187dd0fb6 0xc521a4c7e900ea) (w 0xeac03b852d0792 0x1ae421b84330a22 0x1cc438b86c70de6 0xc56197874f0ea2)) (q (w 0x18c43028ac10fa1 0x1f54322836b062a 0x1f7420785ab0fc2 0xf261c08644862b) (w 0x1f4c22d83150fb2 0x1f7c50783490c76 0x18400885bb09ce 0x18d43f280750fda)))))) (q (q (q (q (q (w 0xd263ed80a30fba 0x1fb403080110629 0x18ec4f487e500ea 0x159a18ac0a30c6a) (w 0x27a418a84e706da 0x283c07e87e90c76 0xdac3ec832f0fbe 0x109c24b849b0d0e)) (q (w 0x18400883490b7a 0x18d43f280750fda 0xc563ed80a30fba 0xddc46289dd0de5) (w 0x1a1c2ae43498fd2 0x25435680f686db 0xdac1a4832908a6 0x1f642ae8421092e))) (q (q (w 0xc543ef80750fda 0x1f5c03080a30fba 0x19121a4c5bb09ce 0x15a4250829b13b6) (w 0x1f7400883490702 0x2b9417143498146 0x1d2c3cc869901b6 0x18c447d87490966)) (q (w 0x26c30a819e86ef 0x82410787cf0e26 0x9841bb86050fa2 0x238424d877b0102) (w 0x1f8c2ae84550842 0x1f4c22d83230fae 0x18ec3e9845b0792 0x1d43f680110692)))) (q (q (q (w 0x1f7418a87df0c6a 0xdb20cfc0610146 0xc540cf8423084e 0x1843eb80a30fba) (w 0x82c3f440a394a2 0x139c3f087b70faa 0x4a20cfc7e50b76 0x4a63f285a30a4a)) (q (w 0x2ae410280a70f9d 0x4a40fc81f3023a 0x67c2a483c707c6 0x1f6419787df141e) (w 0x1fb43f283230fc6 0x139c3ed8633097e 0x28c25f8b1b0b76 0x29e008806100ea))) (q (q (w 0x15920cfc1f10239 0x82c07e84e706d6 0xdac57040fd865e 0x472105c4bf0aca) (w 0x139c09481f903e6 0x15241e383e30416 0x1f6419780fd0fd2 0x1f8c3f087b70faa)) (q (w 0x283c31984bf0fca 0x29c2de85cf0fbe 0xc8c3f680a30fb6 0x18603a801100c2) (w 0x1f943f4837511dd 0x15241d888d681fb 0x18426b87dd01fa 0x29c2de87df141e))))) (q (q (q (q (w 0x28c31984bf0fc6 0x18600880750fda 0x29e3f483cd07c9 0x1ab405386630a91) (w 0x1f7c3ec87dd0fc6 0x18cc03084d909aa 0x4403a80a3097e 0x18c44ea848680c3)) (q (w 0x28e19788c480eb 0x844089854b14fd 0xd044a0800f02fa 0xa640c8817c814f) (w 0x283c29285de81fb 0x4a63f687d70af6 0x2cc40bec07d001d 0x1cb409484d5089a))) (q (q (w 0xe2446286b30e96 0x1fa41b587d70fb2 0x29c3f181350652 0x11c3eb87e3026a) (w 0xa5431d8592814f 0x1cbc39886890c6a 0x1f4459886050252 0x2a4c040829b001e)) (q (w 0x108c2de81610fae 0x13920f9c5bb0b96 0x63c36f85a7078e 0x14f4397811d0e62) (w 0x13542bd8a0f0252 0x2a241c481f30c66 0x11c11587d70fc6 0xc8c21185cb014e)))) (q (q (q (w 0x7ce2dd85bd0fbe 0x178c1a0890f04a1 0x9f4398872f1566 0x16ec2de87d7141e) (w 0x112a0fcc4c10fda 0x18ec0fc820b867a 0x14f40cf42518c6a 0x136428e85a703f2)) (q (w 0x94431983b70762 0x29c0f983810fba 0x1f8c19184230b96 0x8ac2de89cb008e) (w 0x4427885650b76 0x2b9a053c7df00c2 0x20403c84df01e2 0x4a41a1800f0156))) (q (q (w 0x1acc3a586db0e5a 0x1fb409a8329118a 0x1fa41e687d70fc6 0x5f422640ab8fb2) (w 0x179c28f857b14de 0x1f5c05586350bd2 0x2ae07e85bb0b7a 0x116c1478a3d0c49)) (q (w 0xbf43e887d30542 0x17ac08e818f02e6 0x16f40b087e30a82 0x84409f41298456) (w 0x94220800f0c7e 0x4a428e851f0af6 0x18cc56e84a90c06 0x272c02380fd0b76)))))))) (q (q (q (q (q (q (q (w 0xdf43ee837b0fbe 0x1f8c3eb80a7064e 0x18400884f10aca 0x2ac4a68adc81fb) (w 0xe743ee8a8901fa 0xc9c1be839906f6 0x1f5c3f187df014e 0x13c42b2804706d6)) (q (w 0x18600880611396 0x27a2053c0951575 0x2ae16b87cf04e2 0x13d207ec2710bed) (w 0x1e44fb41298626 0x7ce1868aa0833f 0xd120fcc5090ba5 0xc442054251861a))) (q (q (w 0xa56188840884fb 0x146218ac3110819 0xc341a343458a0a 0xd261878396868f) (w 0x151a1b6c5050a89 0x14142a543778a0a 0xe26283857e86f7 0x262a1cbc4d514cd)) (q (w 0xb6c461439989b2 0xede27e85348763 0x14da151c6050545 0x14042e443c989fa) (w 0xfa627f857487c7 0x5a2184c30907e9 0xc14199410d821a 0xcce08784ec82d3)))) (q (q (q (w 0x13ba1fac10f09d5 0x135c4f0410f821e 0x102e2668aba8813 0x2b2a206c0ad1629) (w 0x135c343440f8982 0x11061638944885f 0x3e2164c2c91285 0x181450e444f898e)) (q (w 0x116e3018aa688af 0x2ae2275c633158d 0x134c07c44ed8986 0x13d62608ace89df) (w 0x21f2c4c707c9 0x195c08840018c82 0x14d632c81108a33 0x44229bc65b0221))) (q (q (w 0x197c08845458cba 0x151e3aa86308223 0x193a2a4c7510c61 0x1a94329454b8d4a) (w 0x15d635286548abb 0x14d22bdc7370dd1 0x1cac29b45358e72 0x151638685448a6f)) (q (w 0x1aba2bfc6d90ca1 0x1b6435f45938db2 0xa1636c82848b2f 0x22dac6970ccd) (w 0xc2c19940018d2e 0xfd618583f48667 0xcca087c30b021d 0x13ec1fa430b89f6))))) (q (q (q (q (w 0x43e27d810e8667 0x13da1fac31309e5 0x5541a244f78a06 0x13ee3df800e868b) (w 0x3a2dbc84f001d 0x216400745c990a2 0x173e42b800e8b97 0x3a2e9c7a1001d)) (q (w 0x1d8c00745e790b6 0x113e169844e8bd3 0x2832168c2d108ad 0x9c43e744578086) (w 0x18fe16787d30c63 0x2412320c4cd01f1 0x14bc482435186a2 0x23cc34c46458a5a))) (q (q (w 0x1946049858c8c9f 0x2a42329c37913cd 0x25a41d646558836 0x196615586428caf) (w 0xc0232dc97f0911 0x25407a465d8582 0x198e256860c8cbf 0x188a332c09d01e9)) (q (w 0x19e62c686679466 0x3da33ec1bd05c9 0x15bc32844318862 0x19fe1f384348ca3) (w 0x1a1605980b513dd 0x114a343c34313dd 0x289435b46898686 0x121a346c5af075a)))) (q (q (q (w 0x19ec557468f87de 0x1a3e304868e8d2f 0x2bb2318c2d70c61 0x1a963f186a184f6) (w 0x18fa353c64f05c5 0x189231fc7d1127a 0x16fc25682ad12e6 0x6541c446a98c12)) (q (w 0x1594357c56b0d57 0x19ee33d86288d63 0x1c2a359c01d001d 0x6360c683e9050a) (w 0x2ad235bc4e90fcd 0x16fc27488ef1436 0x29b459b89ee8d73 0x27a407c46bb892a))) (q (q (w 0x15cc2b889048d7b 0x7c415b83008d7f 0x24e04985888d83 0x1ac2361c56f0b11) (w 0xf9c22646b18702 0x1b1e25684868d8b 0x276a364ca250da1 0xca422946cb8572)) (q (w 0x1b3e00f84528d9b 0x4d2368c7e30239 0x272c278817b0d0e 0x18420180110fc6) (w 0x100e1e683ac8023 0x1a1e292811f0a3d 0x12121fec3cd07f9 0x13c41f3856506d6)))))) (q (q (q (q (q (w 0x273c1d6448580c2 0x1b662df8b2a8dab 0x14cc2c781490bc1 0x1b962b786208dc7) (w 0x1144225807f04f9 0xfa638483e88dd3 0x14ee19d853b0a39 0x8fa377c3330b5d)) (q (w 0x1f5c2788485063a 0x1b5436d423f8906 0x1bce27885648dab 0x139237ac3cd11f9) (w 0x1dc18446d58daa 0x159203bc433086e 0x1a22184c57706fa 0xca4228437d816a))) (q (q (w 0x1a2632186fc8aef 0x1b9237bcb0f0c49 0x67c06746e58b7e 0x148c1ad851e8e13) (w 0x1c2e25984e086b7 0xeba386c0db0f32 0xd0c2284711879a 0xa7411382168687)) (q (w 0x5ec06b829c8e27 0x127404182948e2b 0xa8432789628e2f 0x15940b983888e4f) (w 0x5cc14e472b8ad6 0x15c42c4472f856e 0xc7c19d86e88e63 0x1ba61f385b08677)))) (q (q (q (w 0x23ca32bc6570da5 0x12c404647378c16 0x12e425b83268e73 0x7ee0fd83028973) (w 0x15942b583a30d55 0x1cf648e858c8d57 0x1cfe138863905f9 0x4fa3a4c95b0c4d)) (q (w 0x4fe28f851d004a 0x1d2e12382250431 0xc9a3a6c45509c9 0xd0a23ac47508e2) (w 0x109c1184343816a 0x10841cf88c68e9f 0x1c5e38b84968ea3 0x126a3a9c2a105c5))) (q (q (w 0x258a06ac40101aa 0x27427647558542 0x263451285ac8ec7 0x1f4e13585f68f43) (w 0x17ea119c23303f1 0x230e2a0885184ea 0xc2a2eac5d50911 0xf3436148c78132)) (q (w 0x236e15482e291af 0xbf2472c099021d 0x15ec28c48f5856e 0xc8c38b48f9821e) (w 0x147238bc6b10d56 0x106421748ff867a 0x24760a28904922f 0x1142339c5350ce5))))) (q (q (q (q (w 0x27ba48cc33f1232 0xa0a48fc05900aa 0x1c5a141c3ef0c12 0x2a342c647178702) (w 0xf02492c4e31247 0xe142b58943807e 0x245e2108916928b 0x25564a2891913dd)) (q (w 0x10bc24e80830d75 0x16fc4d746bb8702 0x239e47384e092c7 0x190a4b4c3e708a5) (w 0xf8a0e7c1cf03a6 0xf020e9c2850e52 0x106403043e3870a 0x25ae1ed8a388e53))) (q (q (w 0x1b424b6c3df14e5 0xc7405f497383ee 0x11f6394847c817f 0x121a141c28309c1) (w 0x10c649584070862 0x9f2394c45d09c9 0x1fc105497f8832 0x261e19e84d908a2)) (q (w 0x262628e83650269 0x14c411bc23709c9 0xe84193498b87aa 0x2726546858e932f) (w 0x10d24e5c3d91262 0xfbc21949cd87de 0x1c1e4b8870693a3 0x1e624b9c1f112e5)))) (q (q (q (w 0xcac1d749d38206 0x1f842e085c30d7e 0x19242c487b70faa 0x12cc3a484e08657) (w 0x23d415a86d08e93 0x150419587e493ab 0x273c4ed89d50286 0x1e6425986250db6)) (q (w 0x18b436e89a90d96 0x163c0de82fd053e 0xf3427286e10c92 0x1f6a195c0f90a4a) (w 0x8fc21d87e50872 0x18b419587eb00c2 0x1f9c36d897706ca 0x12cc2c4856d11ae))) (q (q (w 0x6f417e86cb0f32 0x139437086490b1e 0x17c429287d9079a 0x1f9211fc0f908aa) (w 0x276c4ea8541024e 0x8fc3ee84d50fb6 0x19242c781bd05fa 0x139436d86e1139e)) (q (w 0x149407c87d9079a 0x1faa11fc4550be2 0x15bc3f3868f090a 0x5642c583770ada) (w 0x1fa407c862d037a 0x1ab43f5432b8a4a 0x1e6436383ef06ef 0x192419582fd0d96))))))) (q (w 0x138436d86e112ee 0x135c3ed87dd0952 0x17c431a823f09b2 0x1f7c3f480f90c5a) (w 0x11fc36508aa 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(8,41210997089148331188180075403757862958),(12,1121502422369616022),(20,84629271881429188815798289),(48,8966176081197418266670),(58,4501428942933745877054),(59,6937420966373282454330931436748870),(70,15052993570294320398402),(73,36876406948852788856750142),(75,12987016787982040137745),(76,13097638698481107927106),(79,8191340772507713495179),(81,100949475365906288218857546),(83,10134208571),(85,1121498023718281262),(87,36573843362462369619345464),(91,614085362801592058547415859383),(95,581901339890074823790534697154),(97,34156139369264188121284678),(99,16175055041),(106,8191345281056015360147),(126,9445854496201421365431),(134,10994520702001000833034),(135,194621209395299),(136,14905419600110310195234),(147,12322888963682485272655),(148,16242229475),(154,74962256293719262832951494),(159,8560329705972183711912),(163,3579091737048506818630),(167,4501491993326582718493),(173,109413823348873),(180,12027664488512367419398),(190,106662762463366),(198,2271899778577775247328590166507581),(207,14228357269),(214,11142297325370740170794),(231,123616834470152191827386402),(233,2434178864865468816033824912195636),(249,133056142303399),(252,134706416484532),(253,9445818439364708139153),(254,7084382987553988771984),(261,8523395679932775022799),(266,53332421574718),(280,77380440023883643012972756),(281,134706416484541),(282,8966176072400452804742),(283,36574286156395327020269648),(287,5192913425218538084910728915697710),(296,963883583378350214),(318,1089990970819895442),(321,34760196405659837041147991),(322,14942313105852063088706),(323,8191322758109539680391),(330,1089988771796639890),(337,1711434386102509621),(356,1396182409300860966),(360,1414189110826229789),(388,1085496717980950733),(389,194621209362531),(394,1089990970954113170),(408,4501428926438990897194),(409,194620672491619),(410,1657452763561164880),(413,73148535482366097423524041),(417,8523395679932774801543),(418,136355079839911),(419,1035941177416278150),(420,1026940026280878283),(424,16617155289764583561958767352223170594),(429,127008761258150),(438,1117024664621465800),(442,1697910392141602904),(443,95665162543150),(445,1117024664621220008),(446,8523395679382683443335),(447,4501442454832206708798),(452,131957301805228),(459,1094495120404332698),(460,1040449725382910154),(472,1080959577744744497),(475,13282160193960348811304),(484,13282196222757367775272),(497,8670969628123867496587),(498,53332421509182),(500,14610325769466728251436),(505,36876517651837428945354832),(506,15705358563),(510,302091525319128639597638705214),(513,12322934001328496173130),(515,3514715),(516,990912328639307915),(517,6107389974),(518,100616656593031),(519,190222021910602),(530,977380085656101010),(535,1058466873409683663),(536,36875705900513246694793278),(544,1441187618846343216),(546,8855486620552901755047),(551,794683),(555,8929287106547042967691),(557,436899197137535038),(570,9187505488733838868674),(574,614091710400037318496125042734),(582,1508759207792050256),(584,3579091739247530074186),(604,8412710713539151020189),(616,1753183),(629,77681564516502043878613131),(630,3579064714900986707990),(631,647230),(633,128658297348290),(634,4501442453732628037714),(635,133056612294850),(637,80273610948643),(652,14315123789751604543522),(666,14499591230488700059682),(667,14647165183078376472610),(669,1085494518957662409),(674,14794739135668052885538),(675,237502699651134),(676,233104653140030),(677,3547409),(686,3547417),(687,3579091739247462924305),(698,3547421),(699,999917878961684551),(701,3187043),(702,130307833036972),(703,3318037),(713,3318087),(714,824256049930616982),(715,3318099),(730,3350827),(731,80273610948709),(740,1035908187906162790),(741,1089951383434608754),(743,1080944184179867760),(745,702641815480746012),(746,36875816589985438096818250),(755,1116972981198831736),(756,657604719695413264),(774,12765628835850359627855),(792,9187347845151942238254),(799,9187316319954550644782),(800,745534),(801,15089887040847405711394),(802,20106703344301110340738612848971055138),(803,3449143),(804,3481969),(805,3547451),(806,133602340487214),(807,176479804309566),(808,36876406944343690731569200),(809,4665503920413911673576953715687618),(810,133605831188693),(811,1562800753113423946),(812,123616354697178089397747746),(813,14056968475004438798410),(814,9445602257236007321757),(815,1237086),(816,932341341542989963),(817,12765628835850292420637),(818,6308945945),(819,1661895340494520380),(820,3505174140419341369361),(822,3481903),(824,1364652816480206896),(825,11252964273515818975266),(827,51682885459993),(828,36876517651837427334479920),(829,1445719259308851260),(830,1441249191900201020),(831,12618523257621661278230),(832,3547447),(834,7932924206094562181166),(835,127008760471591),(836,13318999609771288756258),(837,32644945174231755872755759),(838,302092432677594152720547831882),(843,1715907196317270045),(848,1121521664494346412),(849,3547457),(850,9187347845151943131182),(851,4501428928088392564792),(852,36574249204342790111494173),(853,1080993118353596618),(854,133602340233262),(855,8855504637700056121546),(856,8855495625552529318092),(857,873790146729861258),(859,8633859916060064243758),(860,36574249303445074409619530),(861,581898921964671136235483676718),(862,12886327390),(863,2292182186367447838471540521107490),(864,9445818439364909572256),(865,1657386792460812368),(866,999917878961684563),(867,12765696389844703002653),(868,3039579),(869,869298643609559103),(870,999917328870326343),(871,8191322758105713991815),(872,810743601982406702),(874,3579091737048506818634),(876,36876702128285364624523326),(881,113652604392412726822567977),(882,114852454413942541142286428),(884,1666447868792045683),(887,111838699158660318954864742),(889,1094504467595583690),(890,36876406899307694994874430),(891,36876517579772137520693308),(895,15237560103419438186538),(896,3416427),(898,3481963),(899,2974031),(900,65289816507425331896041608),(901,1585320401457315869),(902,7139950454746297217822677975892014),(904,12322934001328496173126),(905,8929066404872709161106),(906,1058449279075721355),(907,599235523234288581021422764239),(910,3121523),(911,3416435),(912,3039595),(915,4501428928088392556592),(916,12987052816779059060816),(917,8855495625551522644155),(919,1058452027854921882),(920,1657386792259289165),(923,1860049874331353147),(924,123314123386407214513717314),(926,1508768004824498224),(927,1121502422705299632),(932,36876222431866957899202589),(933,8929061901822569136274),(934,1585386372356358224),(935,633900564786380306200632467672),(936,1026942225639678146),(937,1441187619047694392),(938,175926223003696),(945,3579064714900986707993),(961,684627416971264024),(976,36876517660839129970786366),(1001,9445854496201421283509),(1016,105565330604095),(1060,981864992377716826),(1064,9445854489604351516841),(1120,783705507583754289),(1121,9445854489054595702953),(1122,12322934001327489499206),(1123,282281160255261593010564563010),(1124,1157538917245329550),(1125,3383655),(1126,1117019159009239136),(1127,1117019161626460249),(1128,4501428928088392564784),(1129,6308765718),(1130,1117024659184681049),(1131,13577312603838975057999),(1132,3449209),(1133,1441187619047669813),(1134,1117012018828288152),(1135,1094503917638443206),(1136,8412692696941886718105),(1137,3383599),(1138,282282369181081207639739269186),(1139,1697910392141611096),(1140,36573843403010710929276984),(1141,36574286124868479958515768),(1142,193520556769360),(1143,13872496542763753201752),(1144,106662762504330),(1145,227057339187262),(1146,9445602263284059603117),(1147,1715937986266988600),(1148,282282369181081190045405478946),(1149,4501442454832206774334),(1150,4501442454831938273342),(1151,1044962122311327951),(1152,3383611),(1153,8855473062466563088465),(1154,2028448957264014187371642338213922),(1155,207266129887294),(1156,36876702132781267267600440),(1157,3481959),(1158,1914086473058533414),(1159,1094481374360977542),(1160,302093943871829718097587798078),(1161,36574286156376083016376358),(1162,15839617219),(1163,1058466323519676623),(1164,8191327264458013270151),(1165,564567761303963822196887404686),(1166,16617053857906804222948496783695994914),(1167,7637735753124997619758),(1168,106663030898822),(1169,1589832798117167152),(1170,34156139337734042524713008),(1171,770113),(1172,828762948495417479),(1173,235303676395582),(1174,125356742115496),(1175,10134208574),(1176,12987016787982040104977),(1177,864786790262235195),(1178,128657491705979),(1179,8191345281055142830219),(1180,9482617366215147438219),(1181,1785951),(1182,102266258858047),(1183,1044962120431952007),(1184,1094481374629412998),(1185,8191291231262544846987),(1186,8670987650219026014347),(1187,13577348635934796931113),(1188,999917328803635350),(1189,3023207),(1190,16712081630),(1191,36574175489444981240283174),(1192,72846193301957053192405186),(1193,8707921645472109117579),(1194,39050656750462996414069990733902921774),(1195,11843359168564958814250),(1196,1044962122311065775),(1197,3121505),(1198,1044962122311065769),(1199,963850593868234838),(1200,1855549573910167608),(1201,1711434386572542012),(1202,3514721),(1203,240188780772721979184090939440),(1204,999917328065019987),(1205,8892357580805304344770),(1206,8892330560856673304777),(1207,9445818439364708212896),(1208,3514703),(1209,8892199937224012578862),(1210,8670902071379805487238),(1211,3383643),(1212,1094500066058928296),(1213,119859250683962),(1214,707150362641645626),(1215,1089990971155439762),(1216,864771402066083904),(1217,80273610948704),(1218,837749804301860922),(1219,1040450275608486035),(1220,74962256293719262833090758),(1221,36574286196927723666604105),(1222,230905629884478),(1223,1040432131049119914),(1224,122060556427459),(1225,3383607),(1226,36574286084320138648584248),(1227,8744783628215627874498),(1228,3383639),(1229,1153027619627073696),(1230,819735405792378934),(1231,3547439),(1232,792729753295634571),(1233,9445602263833211412640),(1234,9150548936445525671993),(1235,2892119),(1236,3416445),(1237,58337644485418162743328814),(1238,1026926829993599151),(1239,1711431637793472572),(1240,963869287847886934),(1241,14315123807345938333762),(1242,100067235586094),(1243,12215238719),(1244,932347938948300939),(1245,846779546028261515),(1246,480377561656164984347566645382),(1247,8191340775807120490643),(1248,1058448728581857446),(1249,122060220686486),(1250,1062978718233223343),(1251,9445818439364976771247),(1252,1589832797848731696),(1253,34155991763781452579602449),(1254,103367400751576146292432918),(1255,3383631),(1256,103367400751576146292432966),(1257,7121226927307466588188),(1258,5192774760518636673150503406075950),(1259,8191291231262276444299),(1260,1035945575462789254),(1261,12483674175),(1263,1026926830597578927),(1265,1044962120432017583),(1266,4243174511056458743837),(1267,569519521350406864455985594562),(1268,12886327359),(1269,15503745190),(1270,13208413754460270542886),(1271,783706608773414958),(1272,8191322725120096682118),(1273,15435874399),(1274,1089999759597133919),(1276,1876063),(1277,16309330130),(1278,842269899086741643),(1279,932347939015483531),(1280,6308618262),(1281,633900262407324427256386158760),(1282,869295345141883022),(1283,34156139369260889318031440),(1284,140754200338616),(1285,1914091971019407408),(1288,119857237196893),(1289,129206173802669),(1290,131957301846188),(1291,131955691233424),(1292,3383659),(1295,1116994424628682904),(1296,11806208975238511058961),(1297,999919524134936651),(1298,3449203),(1299,3383667),(1300,3039601),(1301,15704342623),(1302,1697924137513541730),(1303,1612380482732572742),(1304,69521425946094037854437510),(1306,1053944579265749130),(1307,1237054),(1311,14020074998952721391645),(1312,129207784136843),(1313,1687647),(1314,129207784038539),(1315,15772246111),(1316,13577312602189237452817),(1317,10201325592),(1318,12214591542),(1319,80273610948703),(1320,11677720622),(1321,103915594293390),(1322,96218677321870),(1323,9445602263833748308137),(1325,122060489121946),(1326,1693481561116835896),(1327,77379812681440755834552384),(1328,14020074997303386800188),(1330,12885680192),(1332,1657386792460615728),(1333,3449191),(1334,999913480378343563),(1335,999917328870465671),(1336,8412710712439907877058),(1339,9150449853405299318936),(1340,13872496542762007986201),(1341,8633940980853356912704),(1342,633900564749477809754446954696),(1344,869297544030929050),(1346,1950125713021960251),(1350,3023201),(1351,8966117539351138853014),(1354,8670969634171249090758),(1355,1153058410180837545),(1356,869290946759630990),(1357,968380584794710154),(1358,999919527894032538),(1359,51682885484569),(1361,770107),(1362,36876702128277667640229944),(1364,127007620407462),(1365,12483674206),(1366,1067478468697424040),(1370,1630365194696540234),(1373,6308716566),(1374,9445602263833815261337),(1377,36573843403010710392209433),(1378,299615645461932319830211756057),(1380,1040449725517127830),(1386,13577312604388663763017),(1389,1585386372356358236),(1390,9150679560628882538706),(1396,12987016787982040137807),(1400,549490835746947131),(1401,13577312604388730871887),(1406,12987052816779059101721),(1409,3514711),(1415,1715924790651093080),(1417,228706606628926),(1420,4501442454831938125853),(1423,1117010367009726510),(1424,279807093712985205293582057552),(1428,209465153142846),(1429,4501528030921842458686),(1430,36876517629313382823452734),(1433,102266259095598),(1435,999913480378728583)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1908709,get4 s1908709 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1908709 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f9c3f5801108f9 0x189c312856f0b7e 0x12cc27086dd1352 0xa7c36587990586) (w 0x44c0ac815d05fa 0x1fb41b6837b022a 0x1f7c3f480f90c5a 0x4611f836508aa)) (q (w 0x8fe2fa842303f1 0xcae1ec89231261 0x1e641b6c4b30ded 0xa7c07c862d0d96) (w 0x10ee31686788873 0x7e223ec63101f1 0x108c07c822b0d5a 0x4407c86310bea))) (q (q (w 0x171415889048023 0x189c1e983d50a66 0x26a42c6858b0c42 0x138437086dd0c92) (w 0x1e6436884b30436 0x1d6c0fa810303de 0x1edc3ea87e10656 0x12160de80f90c5a)) (q (w 0x17c625986cb0f31 0x26ba33cc6cb01f1 0x1afc34984af0566 0x178c371825b0a8a) (w 0x1b7c32489a911b2 0x24c416986e10dba 0x4043ad877b07b2 0x1f543f080e50206)))) (q (q (q (w 0x262c2b982db0f6e 0x1bba347c0f90b7e 0x14cc371c6430dda 0x177c4778923855e) (w 0x289c4d488d9135e 0x138436d86dd0dbe 0x16fc34787990966 0x3e431687b70fc2)) (q (w 0xddc347c5730ade 0x3e417e82ff090a 0xdb24c5c4550fd2 0x16fc1bb49dd8c5a) (w 0x3e44c5843913c3 0x262e3f684550fbe 0x24c436881ef0eb5 0x3e416b87cf04ce))) (q (q (w 0x1ccc4b289f782ae 0x1f3a506c5bf0bc6 0x1f4436882cf04da 0xb3e11682b90582) (w 0x1f462df88f7135d 0x92422a8a0d0fd5 0x23de32683010fd2 0x1f44326c64d0fd5)) (q (w 0xa7c16787990966 0x189a167c24901f2 0x1a4c04682b30962 0x6042a286430d7e) (w 0x14cc29885c70b8a 0x9b42f285e30da2 0x1f3c4d488d904ce 0xb4c16b86dd0dbe))))) (q (q (q (q (w 0x394081875b1262 0x18b43db87d50fc2 0x151612482db01f2 0x23642f185bf0c99) (w 0x1a4e270864d8dbe 0x23dc2a287990966 0x1fb44c58249059e 0x11543ef87e90022)) (q (w 0xb3e2bd86ee8023 0x26bc2b9821d0dc5 0x289c31686e50c42 0x16fc36e89a90db6) (w 0x36c374849a8dc7 0x276c374c6330c5a 0x1b8c25184a90fba 0x178c2ef88ef029a))) (q (q (w 0x289c3db87e10b7e 0x1b8e36f88d90db6 0x1bbe2e385c50d7d 0x11543ef86e306ed) (w 0x11dc14a46e38fda 0x80410683270122 0x3bc0768419073a 0x1c343e7849d0936)) (q (w 0x1f8c3eb89db05ae 0x1f74356845501f2 0x1b8c27084a30952 0x18e431984550fbe) (w 0xac4491439d81f2 0x26bc37285df11de 0x1b6c513862d0b7e 0x1b7c46c86dd1352)))) (q (q (q (w 0x1edc3f0837708ef 0x1fb422a87e901f2 0x1e6425984e10966 0x11543ef87e9073a) (w 0x26ca1cec0110c72 0x12c4298856f059e 0x177c4778623095e 0x289c31685bf0c4a)) (q (w 0x236436e89a90db6 0x2ec24042cf8dbe 0x1a0c2f2841904ca 0x14d41a5853100c2) (w 0x15bc2b986ef0fce 0x18b431286270b8e 0x1b7c46c86dd1352 0x11543f682cf0fd6))) (q (q (w 0x1f843ea87b70fbe 0x1840a186d080c3 0x276c16b82b5056e 0x1e64259829f05b6) (w 0x1f7c3f480f90cf2 0x17c456d40618c72 0x1f7c07c839d00c2 0x1a3c31040618022)) (q (w 0x99607c862d0b7e 0xb3e29982630bc9 0x3e4132c26506ed 0x1fb422a87df0fd2) (w 0x26a400880610c72 0x16fc374439d8dba 0x1e6435689db0fd6 0x128c25484b30fba)))))) (q (q (q (q (q (w 0x3e436d8a27073a 0x4431c87ed0fbe 0x12cc4e9875a8023 0x18400884e11262) (w 0x4622a87df0fd2 0x5642fe89e10fd9 0x65c4ed82b50da2 0x16f407c82ff0606)) (q (w 0xf54298858e80c3 0x26a40308624873b 0xbfc14f862d0dba 0x1fb2030c4e101f2) (w 0x18942ec85bd0bee 0x1b7432489a90b1e 0x1d6c1ec84e30dc2 0x276c15a86d103ea))) (q (q (w 0xc0c0cb81bd0c5a 0xbfc2f88061053e 0x1faa030c7e901f2 0x17343ed87dd0506) (w 0x18d436884d909ae 0xf643ec875b03de 0x14940ac858f079a 0x1b8432485fb0bee)) (q (w 0x1fb2141c1bd09c2 0x26a4141826584ca 0x3e417e84e10dba 0x1f7c00880610fd2) (w 0x16f42fb82648507 0x1b744d482830872 0x1843f480f909c2 0x1f6a132c7df0022)))) (q (q (q (w 0x18d43bd84d908be 0xf643ec875b020a 0x1b84324858f079a 0x7bc10086d08507) (w 0xa0c27183d90eb6 0x1f3c2fd852502b2 0x6f407c89db05ae 0x1924292858e8507)) (q (w 0x1afc15786248873 0x163c2c685330bb2 0x1b8436e86491352 0x1e643ad83d909c6) (w 0x11b43bd8abd020a 0xa0c3f6846308d2 0x1f543f082fd037a 0xa0e07c862d0f6e))) (q (q (w 0x18b431285bd0bed 0x14d635b85ae8903 0x1fac09480b312aa 0x1f940aa86ad048e) (w 0x230c26c85fb0b7a 0x27543ed87cf152e 0x1dec4ed845f05ae 0xf643ec875b020a)) (q (w 0x259427183c7079a 0x120439d8745144e 0xbb414f80f90c5a 0x1bbc31344818506) (w 0x50c36e89a90c4a 0x276c1ec89d509c6 0x11b43bd81050eb6 0xbb424087ed08d2))))) (q (q (q (q (w 0x1f841328283053e 0x3e431687b70faa 0x1f7c00880610fd2 0x11b4347848484cb) (w 0x7fc0ac85fb0fda 0xa74356818f0fd6 0x1dec4ed82fd01b6 0x1e6408181010d96)) (q (w 0x99425484b30fba 0x1f7c3f480f900c2 0x1bbc19540118022 0xb3c1ce85e30eb6) (w 0x1dec32488d903de 0x9bc37086df0da2 0xb5c3e784e104ce 0x3e43db87d50fc2))) (q (q (w 0x1fb40ab81bd0492 0x1a92030c30108fa 0x1fb20c7c63f056e 0x3e4030818f0d26) (w 0x19344fb40618492 0x17c418080ab0fda 0x9243f480f900c2 0x2ae13789b480c3)) (q (w 0x11f43f6846d0ef6 0x1a4a030c0f900c2 0x4423e87ed0492 0x18c43f6418f8fbe) (w 0x63c25987990a8a 0x4403087e901f2 0x11f43f640618fbe 0x2ac3bd806108da)))) (q (q (q (w 0x463ef80f90022 0x186010807f001d 0x1fe2b48599036d 0x20120c7c1750539) (w 0x7fe2b6856f0ad2 0x259a132c1610351 0x442141c2ad0966 0x193c22042cf843a)) (q (w 0x1106236880a873b 0x11f629885330d7d 0x1fe21f1c63307c5 0x1804530448188be) (w 0x18cc02e83c0890b 0x173612c88da8a8b 0x17c60df81c30a31 0xa8430289570ea9))) (q (q (w 0x18c60bb8a988bfb 0x4ec29185630375 0x6fc0e181108c7f 0x19e6400811c8c9b) (w 0x13d2341c5bf0b59 0x10642dd468f8956 0x15c0dc46938846 0x1ade2df85de8d4b)) (q (w 0x6ea371c1e1036d 0x147a377c1b9146a 0x1814393470d825e 0x19760f7865c8e4f) (w 0x24aa3e8c2bf05fd 0x5540a048c3859a 0x184c46c88ee91b7 0x18ac26f8b210dbe))))))) (q (q (q (q (q (q (w 0x13c435748f78a4e 0x7c22846af8de6 0x4be09781b48de7 0x248e15b82b50cf1) (w 0x18c24aac0810539 0x16fc2d7463180b6 0x18b427384f11012 0x1fda278c6db144e)) (q (w 0x103c3fd8381075a 0x25dc4e7836b0c5e 0x1fec06d879a92af 0x1b6c27184a90966) (w 0x6d24abc62f12ae 0x72c3e781b7003a 0xf443ae47cf837a 0x6f45344967900e))) (q (q (w 0x1d4451b84509317 0x134442688931272 0x290c31983bd1276 0x1ec01e8a4e9273) (w 0x24ec31984470942 0x290c1dc84d1067e 0x16cc263889a888f 0xec41708699144e)) (q (w 0xbc065828b0c6e 0x299408482c50226 0x86414e829f05d6 0x91c1248225033e) (w 0x4942b58a4d13ea 0x106c25c83e7087a 0x12742508a510252 0x15401e805d072e)))) (q (q (q (w 0x18bc3198a4f007e 0x47c49d89f90c56 0xee419b833f061a 0x1344521833d13e6) (w 0x47c0dd40cb888e 0x25244cb410994a2 0x16ca1d8ca950aca 0x265e38783b9944e)) (q (w 0x1ec52749b58c56 0x1a2a4f0c49913ab 0x1641e1468b854e 0x47c0d549f7867e) (w 0x2cc05a8a4e941b 0x29ac2894a0f89a2 0xa1c4f04a1b8e06 0x24ec52184d1097e))) (q (q (w 0x1d4401e8498850f 0x27861c183bd078a 0x17ca143c751050d 0x1704482474f8e9e) (w 0x155c2d681650b86 0x5963158a19144e 0x170602e805f149d 0x251250ec99f1419)) (q (w 0xcdc52783270742 0x13444fc84bf067e 0x28ce5238a430aca 0xe8450a896d064d) (w 0x15ac0ca8a33152a 0xffc1fb81290aca 0x13444fc84bf0802 0x28d6523893b1486))))) (q (q (q (q (w 0x10bc54a87510895 0x28de2b6858c8ea3 0x28e6225806108a1 0x264c290872d14b9) (w 0x1f4007823b14de 0x11c4525889d04aa 0x115404a862f08e6 0x82c4f08a0f149a)) (q (w 0x24ec263884d067a 0x134456484bf13f2 0x1f452744739486 0x2784239891b0036) (w 0x131c426833d0416 0x2b2425f89f91276 0xef2239ca4309a2 0x112c4f08453050e))) (q (q (w 0x24ec263884d09a2 0xa1e25f89f91486 0x95404a862f0475 0x283c5268475113a) (w 0x2384525845313c2 0x24ec521828706f2 0x112c263884d13f2 0x178a11dc4d1097e)) (q (w 0x264c3968a3b8b7e 0x95411d8455147b 0x283c5268475113a 0x2384525845313c2) (w 0x226c225828706f2 0x290c49d84c7109a 0x8ee25f89f909a2 0x8ec34988f11235)))) (q (q (q (w 0x112c22984f313c2 0x13444fc84bf0ea2 0x131c426893b1486 0x204527423b88e6) (w 0x2a7424b839f14da 0xa1e19f84bf06f2 0x24ec2688a430476 0x20642b6814e8897)) (q (w 0x293c02180df0ad2 0x12dc22687a900f6 0x10bc48b83970946 0x18ac31784bf148e) (w 0x112c193893b067e 0x1344521823b066e 0x53e263884d13f2 0x113403e8409149d))) (q (q (w 0x53c27986930caa 0x27e425f844b064e 0x11cc263884d1276 0x290c11d8337067e) (w 0x108424d414f89a2 0x12fc03e8081089a 0x8ec19f8a4f1276 0x280a210ca4309a2)) (q (w 0x1022217c11303c2 0x1ea2225c5f9084e 0x128c25b89af054e 0x226c31585ae89e7) (w 0x1444378871f098e 0xca40a789f50a4a 0x17e623989f30476 0xf0444c83c70d85)))))) (q (q (q (q (q (w 0x16f42fb84470c6e 0x1444465870f0bf2 0x28ac194844b0a4a 0x11cc4f9814f13ea) (w 0x290c11d84210706 0x11c422684c71276 0x2942223c4bf09a2 0x112e0b08167036e)) (q (w 0x18bc2ab861b0525 0x1c0437c864b0c56 0x167422545f98de2 0x59c528805d0782) (w 0x17b42888a7d0bf2 0x27cc4fc84bf0a4a 0x16f4521893b0706 0x1ea434b84848897))) (q (q (w 0x226425184b70542 0x18e431b840914ca 0x131c49d8a430c5e 0x19244c581b68b3b) (w 0x188c345874314a2 0x17e6153862b0ade 0x232c16881090a2d 0x4263a3873b0c96)) (q (w 0x294453281670cd1 0x55c08e81e103e2 0x424311856d0b46 0x17e444c83e10ed6) (w 0x29b43d483c7054e 0x126401e804301b2 0x17cc3a785bd0ba2 0x53c4fa83290c56)))) (q (q (q (w 0x1674238847313e6 0x8ec1c184470492 0x24ec26384d11486 0x28ac21084bf13f2) (w 0x8bc060808e8213 0x13cc24c842b01b2 0x112c28886f11352 0x111c08485250bd6)) (q (w 0x27d4515889b0652 0x2423989f3029e 0x8ec19b84210706 0x1134263893b1486) (w 0x23e25f84d108e2 0x1ea43a382a71509 0x18ac31784b709e6 0x10242df84c71276))) (q (q (w 0x27c40c808f113a 0x24ec25f84210706 0x131c0a7889b1486 0x113402189d4811f) (w 0x291c48b856b0942 0xcfc49d84bf011e 0x4a452184d10476 0xc9a047c473029e)) (q (w 0x8ec19b808f050e 0x131c42689f909a2 0x293a047ca431276 0x265c53440c180aa) (w 0x4a41d88a2b13ea 0x226c1f3862b0a16 0xef41e3843f07fe 0x17c02c88c1092a))))) (q (q (q (q (w 0x246c200803d149e 0x27e425f893b07ee 0x23c268843d109a 0x6a2084c4c71486) (w 0x15a438d8161133e 0x148c29284f70b1e 0x230408488950a42 0x7402c83a114a2)) (q (w 0xd7c527832700be 0x246c1de803d078e 0x27e431784bf092a 0x1004263884d1486) (w 0x10f449d83f707fe 0x1272084c08f09a2 0x53e49d84bf148e 0x230431786710355))) (q (q (w 0x174528422f8346 0xef41ee83c7045e 0x7423a8a4f06f2 0x148c4c48525023e) (w 0x27e425f891b0a3a 0x1004263884d1486 0x134421e893b07ee 0x246a117c581011e)) (q (w 0x290c4fc84bf0b82 0xfdc20084c7109a 0x23c268843d1276 0x12fc1c1849c8477) (w 0xa1e084893b1486 0x226c1f389b514d1 0x8bc4f989f51456 0x23c1ff884d09ee)))) (q (q (q (w 0x4240a784d11276 0xb46263823b1182 0xde423a86b91139 0xb441e383bd06d6) (w 0x12fc1438a4f00b2 0x226c2008a4313f2 0x27cc515843d08aa 0x131c42684f7045e)) (q (w 0x134449d808f07fe 0x286a143c109029e 0x15bc0138555023e 0x11d45278367119a) (w 0xdac1bc8383064e 0x27cc4fa8287093a 0x53c51584f7045e 0x27e431584bf0212))) (q (q (w 0x1004263884d1486 0x10f449d83f707fe 0x9e04784d1087e 0xa74123819703f9) (w 0x16842d288190c76 0x156c2b6816102ce 0x1a0a084c62b0aaa 0xf9c3158703144a)) (q (w 0x27d423a889d1136 0xde4193853b13e6 0x22644fc83f71486 0x131c42684f7004e) (w 0x134449d808f07fe 0x28f411e414f948e 0x293409282550136 0x27cc4fa814f0212)))))))) (q (q (q (q (q (q (q (w 0x14ec1b2889d003a 0x11d452789f71496 0x28ac27b88e1064e 0xde41c184950692) (w 0x1004317836b148e 0x10fc22a83ff1136 0x226448d823b14a2 0x12fc49d83f7004e)) (q (w 0x131c4268a4313f2 0x26e04784d1087a 0x26c1de896d12a1 0x12fc21e80271132) (w 0x131c4268a4313f2 0x24ec268808f07ee 0x26e49b8a4e804f 0x42622883c50036))) (q (q (w 0x24ec0478401097e 0x53e521802709a2 0x13ac53286990cf9 0x2944118863902ca) (w 0x1494466852b0a52 0x15bc15380c30d16 0x212c52189f90c5e 0xfdc1f387c71122)) (q (w 0x24ec04783ff1136 0x27cc1c584c709a2 0x59625f86348187 0x36440c80c30f51) (w 0x28ac4fa849d01be 0x27cc0948a4f1466 0x53c194833d067e 0x12fc1e383db1132)))) (q (q (q (w 0x9c1ff84011486 0x134404783f7064e 0x131c42689f91276 0x246404d83c08187) (w 0x100452184bf0186 0x9c268893b011e 0x26c19b81088137 0x23c2008a43097e)) (q (w 0x26e013893b09a2 0x16cc39187051569 0xdac44d83e70c56 0x27d41ef88991456) (w 0xcdc51c8aa913e6 0x27e41fb8379064e 0x21340138a430706 0x23c1ff84bf098e))) (q (q (w 0x26c52384d11276 0x26c1c18a4f1232 0x100452184bf004e 0x9e268893b011e) (w 0x144c378871f0b65 0x226c1f3862b0137 0x131c4268a3513ea 0x134449d808f07fe)) (q (w 0x16406040c393e6 0x24ec04784011486 0x169444c40c189a2 0x14940d581bd1182) (w 0xe8c37c80c3133e 0x174193851714a2 0xca419b80c10196 0x2cdc1de83c1149e))))) (q (q (q (q (w 0x27cc51a89f502ca 0x27e431784bf0732 0x1004263884d1486 0x123c26883f707fe) (w 0x30649d808f004e 0x293c19b862f1271 0x290c24788c90036 0x9c1cf83271292)) (q (w 0x12fc06089f907ee 0x23c268893b0802 0x12fc31a84c7109a 0x65c11382c4804f) (w 0x3064bf8450811f 0x1134061c359068d 0x5d438940cb88a6 0x53e09c82468213))) (q (q (w 0x148a0b2ca0b0e45 0x1c142ad41fd867a 0x16f4333858a845f 0x8c62fd85f70a4a) (w 0x227a11dca091155 0x956281850511fe 0xa1e34c89930471 0xb462ad8a230b65)) (q (w 0x114c226801f0185 0xcde0ce83888187 0xcfe00e801f0a45 0x12721a4c5bf0bc1) (w 0xde604f82950836 0x4721cfc4a30939 0x15bc31141a18342 0xef627485ae8763)))) (q (q (q (w 0xe6e2b3839b0ad5 0x281a1edc3d10b1d 0xf3436a43dd879a 0x1e4c54f887a87bf) (w 0x102616c80f887ef 0x1ab220dc5790acd 0xcdc14e442185b2 0xcc219bc39b0ace)) (q (w 0x2312215c6050542 0x159c1b5856d0e7a 0x6ea21ec3cd0ad6 0x12ac2ea443f82f2) (w 0xdda223c62f0c5a 0x22a408e437785b2 0x11c640e811c8897 0x1222239c2d70cf1))) (q (q (w 0x11d6317862d0cae 0x1aca247c45d09e9 0x12560db81b5007a 0x255416b87f502d6) (w 0xadc0b5829d02d6 0x9fc13c826f08e6 0x126416c80aa8933 0xb5c16987ee8157)) (q (w 0x2ae13780ab0933 0x9e413781dd08e5 0x9bc4db80ab04fe 0xa744aa84948157) (w 0x12de16687f084ff 0x18b41b9865b0909 0x28b42f044d18c5e 0x13ce0b5811c89d7)))))) (q (q (q (q (q (w 0x159c53d452b906e 0x125409481990b5e 0x149c2f0872d144e 0x47414e862d0a16) (w 0x20fc415883712aa 0x59229dc52b041e 0x14841e885af0a4a 0x7c3b0882d09ce)) (q (w 0x6f40ef805f067e 0x155641b811c82cb 0x26f22cec1e10929 0x20e424a81bb02ca) (w 0x16fc2ce883d0a76 0xa741078241107e 0x210441582490c5a 0xb4c406852b04ee))) (q (q (w 0x9a4139855513d2 0x255416680ab096e 0x27a4169880d0a56 0x2ac25b826904e6) (w 0x9040da4165859a 0x15540b281970a77 0x9cc166880d0a56 0xb4c4f484b704d2)) (q (w 0xe842be40ab8156 0x13420b2c5a30b52 0x239c2f142698952 0xf3c1b9849084e7) (w 0x24cc40643a18c5e 0x13461ad82508923 0x15a4273836b0d19 0x1686317862d0ace)))) (q (q (q (w 0x170641c832f105d 0x17460ab81510369 0x123e31683ef091d 0xa721d0c4ab0741) (w 0x12822eac16b14a6 0x18bc1d6836b010a 0xf3c1ec88688bd7 0x18ae29688e48bf3)) (q (w 0x1a3a061c37d0185 0x11b43bc46578c5a 0x11b43c4465b8f6a 0x24f42484667911e) (w 0x18bc1e781468923 0x19a61ec8ac4828f 0x19c632186ed0615 0x18b450c8a2705a1))) (q (q (w 0x156c39085b285a3 0x127424d836b07ce 0xb4436d84e30946 0xb46317862d09d2) (w 0x19f625484b30f4d 0x2232345c5bf0ee9 0x18bc139468d8b7e 0x1fe416a87da8d1f)) (q (w 0x1a4e020839685ab 0x109606884250191 0x1a5e17f89ab0605 0x5e00b82290191) (w 0x4b40dc801b0849 0xbec15a89230056 0x200a015c9b7000a 0x15b40bb856709e2))))) (q (q (q (q (w 0x163c2c688050a4e 0x138c370864914d2 0x6f40f4875d07b2 0x1ff4259802b084b) (w 0x18ec31c88071016 0x1e6c3be80ab0d2e 0x26dc0d1862f051a 0x147a015c2d7096e)) (q (w 0x18bc21244f18a4a 0x1044a08128884b 0x1fd42b681ff0ace 0x1fdc318875c83ff) (w 0x19242c48af307b2 0x149c0ff86270e86 0x5dc0db812f1006 0x202c31d88070c5a))) (q (q (w 0x68c34b87fd0c72 0x248c14f828d136e 0xb403841ff85f6 0xf643fb875d00b6) (w 0x259427183c7079a 0x7fc40284850e8a 0x109417d829f1246 0x201c40587fd0966)) (q (w 0x2ac34b863b0c72 0x12dc16b879b0efa 0x26dc0d1862f051a 0xb5c3be402b8056) (w 0x7fe16b899c805b 0x54064822908e5 0x255406b81ff0036 0x6c40ee81e3053a)))) (q (q (q (w 0x26dc25b82b905f6 0x5601680ab0056 0x201200bc021002d 0x1b840bb864914d2) (w 0x12a400b84e30376 0x1fec403867907b2 0x7fc16b875d0ffa 0x5431780d701b6)) (q (w 0x7a40de8abd0c76 0xae417d81e303ba 0x26dc01680ab0056 0xe940274015896e) (w 0x5408480eb01da 0x22c0f482070412 0xbec0ee81e308e6 0x12dc4db80ab0572))) (q (q (w 0x284200ac02b005a 0xb5c3fe40178cfa 0x100c38385588057 0x17aa016c62f0c5a) (w 0x1b6c3fd89cf01ba 0x11b401684e506e6 0xb5c402880b0ade 0x18cc00a862f079a)) (q (w 0x25540bb81610c72 0x12dc180802b136e 0x22e16b8806805b 0x155c2c484e709e1) (w 0x1b844018a190c92 0x24c41ec86690db6 0x15bc02d846d0eba 0xb5c40287f71016))))))) (q (q (q (q (q (q (w 0xb4064c62f0c5a 0x92431c80150366 0x25540bb816105f6 0x18ec045802b136e) (w 0x11ca016c4b70602 0x6e40a880ed844a 0xbec31c8a1f005a 0x5405d89b70602)) (q (w 0x2504404402d896e 0x138436e89a912c6 0x34002862f08da 0x12cc00a829f0012) (w 0xb415c82d70f36 0xa041814109896e 0x4243fe41b38c72 0x11cc0d982d71016))) (q (q (w 0x12dc01682b7056a 0x78c1038472805b 0x12dc4db802d03ba 0x27144ab829c805b) (w 0x15b42b7880502ee 0x1d7423683d90656 0x7a4045880b0056 0xbec31d8639037a)) (q (w 0x68c317828d0d2e 0xb5c25b8015136e 0x42625b82b5044a 0xf342908ac51005) (w 0x5d400780c9003e 0x17440dc816102ee 0x202c015815102ba 0x18ec31c808b0512)))) (q (q (q (w 0x1fd425b80bb0c5e 0x201a064c24905ae 0x17942b6847d0b46 0x1b7c4d488d90c4e) (w 0x13842e285c70dba 0x18b423684b30d1e 0x1ffc3dc87f30c5e 0x6d40bb816482a3)) (q (w 0x202c0a887fc874b 0x248c3cd81b302ba 0x324180829f0572 0x12dc00a89b70492) (w 0x32608482d7005a 0x6dc0da80410d65 0x15b44028177138a 0x1b744d48627090a))) (q (q (w 0x1e6c23684b309c2 0xae4045880b0056 0xbec31d8639053e 0x18b414680c90d2e) (w 0x544db81a30c5e 0xb5c3fa802d096e 0x7740f18472802b 0x12dc4db8109002a)) (q (w 0xcfc09d81b8802b 0x32614382e0805b 0x8600d80210371 0x546123810982fa) (w 0x1112143c16f0835 0xb862fa85f706ca 0x108c18f84450bf5 0xd421b2c2e103f2))))) (q (q (q (q (w 0x61c0a4821d0726 0x162c31186210b12 0x159c023856486a3 0x6540cc81b4884b) (w 0x17ae293858a89e3 0x382318c36b1425 0xe3448e40e1808a 0x19e61e3837e871b)) (q (w 0x26da34bc3e1020d 0x1ace1008225138e 0x24a35cc0db0935 0x150428f40938ade) (w 0x1b0e30285488a83 0x5f22f6c5ed048d 0x1b560dc824700ae 0x1b4081803b00a1))) (q (q (w 0x14618e835d00e2 0x23d2038c05b14a5 0x24342a446f184e2 0xdea37cc60709d2) (w 0x9c42fd470386c2 0x1174230878a8e0f 0x1e5c22f889c8e27 0x11b43c347218e26)) (q (w 0x9b4181473d90e2 0x21410c474f83c6 0x1c8439e887e8ea3 0x1fbe4f8895e8e43) (w 0x188a3f8c70f0b11 0xfc0da471d8e3a 0x91c03e82188feb 0x23060bc8952900f)))) (q (q (q (w 0x13a3fac7f50371 0x5540dc404f874e 0x167c0db43a782b2 0x13b22cfca6d0086) (w 0x17ec39048c9865e 0x11fc2f948e188aa 0xc8428483250a0a 0xa740ba817c8643)) (q (w 0xbe1ae802e8be7 0x239e22880d1004a 0x18227bc31309ed 0x109c11940618622) (w 0x245e00a8498884f 0x247a222c5050889 0x18e4383491980b6 0x1c4e389873c8e0f))) (q (q (w 0x1b02105c4d90415 0x13644fb46c18c76 0x246e26489cc8e7b 0x115a48ec63b138d) (w 0x132c30644578a06 0x133626686c68c1b 0x42265c4cb0cc5 0x131c4614011804e)) (q (w 0xf7626283dc8cc7 0x1b92363c9fb15b9 0x14040e946e58c0e 0x1aee26b86ba83a7) (w 0x17f23b1c45f0ec5 0x282417045fd858e 0x1ace31d86b285c3 0x194a061c01b0185)))))) (q (q (q (q (q (w 0x13142014653863a 0x1afe27f86be8807 0x1c9a23ec4fd08f9 0xb1c2154727858e) (w 0x10ae27e8644858f 0x3f22cfc6330b3d 0x180c26640fd8c72 0x19161698640899b)) (q (w 0x2ba2264c4c913a1 0x13141ef48c3898a 0x10be08c842e87bf 0x2a92359c2270d65) (w 0x135c329491f8bfe 0xff626283fc8ca7 0x24a262c4d70e2d 0x19943be40938c02))) (q (q (w 0x287c47a46658c5e 0x1b3e00d86ce8e2f 0x259a32bc3ef0cad 0x2ab2499c1e903d6) (w 0x24de2d485a70a0a 0x1d26317862d0e91 0x24e63ac83cf0f45 0x47249dc26705f9)) (q (w 0x123a49ec26d04ce 0x14940b249498952 0x254e11382fc92a3 0xbf24b3c93d023a) (w 0x6545298a0304e2 0x28140db863b0232 0x1b424b6c1b90272 0x168a4c5c26d04ce)))) (q (q (q (w 0x169a4cbc5050a0e 0xecc291499d80d2 0x65410885a709ee 0xece09c81b502de) (w 0x10ba4d5c34708a1 0x6460ce8191131e 0x263e09c812b1405 0x27724dac01b048d)) (q (w 0x26a424249bd8c5e 0x4e417049c78dba 0x27460238a30939b 0x12f618c84bd1321) (w 0xdea4c8c9cd048d 0x278a4eac51f06b6 0x278629289dd8652 0xdb2464c3cd1191))) (q (q (w 0x16e4094436d8b7e 0x1a2634483c893e3 0x21824f9c98b05fd 0x5f23b5c76b07a2) (w 0xe6c1c449f58046 0x149c45f439b8ace 0x22ac08e49f79162 0x1346268852293f3)) (q (w 0x1a3a4fdc5bf10f9 0x167414e4a0788da 0x282e003800502d6 0x283e04a862f01e9) (w 0x248c2a184410e91 0x642220c91d053e 0xc0448b893d04e2 0x18ec0f589970606))))) (q (q (q (q (w 0x55414c81b48603 0x18b4313856d0b46 0x248c080879b0966 0x1ff4055891d053e) (w 0x7ac16b83010932 0x21c07349178c76 0xf1c2d4815f019e 0x259427084e308aa)) (q (w 0x245c3a387450aea 0x1e6c2598a0f0c5e 0x247414f89230202 0xc0424c87fd0156) (w 0x21e31d81eb05ae 0x21c18082b9020d 0x5741d240cf8932 0x6e402b80cf123a))) (q (q (w 0x18ec0f58113025a 0xf3c56140cf8932 0x894144415f8c5e 0x7ac4cb8a0b0d42) (w 0x248c48e80870c76 0x33e16b8499019e 0xf0a036c05b00d9 0x472144c1b9068a)) (q (w 0x18ec0f589970d66 0x5921a2c49902d6 0x18ec15c891d02ba 0xe9624c816b03d6) (w 0x5742b684410055 0x1e6c34b85a90b4e 0x7ac31d8345074a 0xb5c043877d0602)))) (q (q (q (w 0x57449643458932 0x15b44ce83a68d2f 0x1a5c48e84411246 0x7ac4cb87fd020e) (w 0x1df424c83010c76 0x110616b879b010e 0x5ac0f5863b02ca 0x25440af46978932)) (q (w 0x474124827b1016 0xe9448e875d0ffa 0x1fdc34b82b90206 0x7ac4cb816b068a) (w 0x1df424c83010c76 0xa7213dc2d7010e 0x7fa1a2c499007a 0x126415c834512aa))) (q (q (w 0xe960f581b7019e 0x59234bc05b020d 0xd1449182b702aa 0x6d424c82d70c76) (w 0x5960f5827b036e 0x110446d85390e2d 0x59403180690b52 0x6d40db83a50d2e)) (q (w 0xc040f5863b04f6 0x59606780870932 0x16a44aa81551245 0x18ec029806903fe) (w 0x6d4067830105ae 0x12640b28177036e 0x5dc1d2810703d6 0x21c180849902ca))))))))) (q (q (q (q (q (q (q (q (w 0x33e4a485ca810f 0x21c0da82411239 0xad408e416583d6 0x4ac0b2827b856e) (w 0x18ec0f58997036a 0xa6448e4165810e 0x265c0b2816b127a 0x596043863b03d6)) (q (w 0x18ec0f5899712cd 0x26121a2c0870256 0x204c02e896b001a 0x11ec23c8815065e) (w 0x145431285bd01fa 0x1b6c36e88cb1352 0x18b440c84b309c6 0x18ec0f589970c5e))) (q (q (w 0x4e440f8137023e 0x149408383c705a6 0x24dc2d1879d00d2 0x25b40c8819d0582) (w 0x247414f8345022e 0xc040f5863b05a6 0x904043812b02ca 0x6542174191810e)) (q (w 0x7ac4cb893d0766 0x17c4c282470c76 0x1fd40dc81b505a6 0x644123434583d6) (w 0x20621d2ca0f010e 0x1494034875f02be 0x1dfc0ca85a30b4e 0xe9412480ab127a)))) (q (q (q (w 0xb4c41383451026 0x283c180863b132e 0x6e40da8165010e 0x64400c81eb0322) (w 0x1bc200cca0f010e 0x8ca034c63b03e2 0x1cfc38385f50846 0x83c08e81f70a86)) (q (w 0x9c431d8a090d66 0x644ed89b700d2 0x21e16c86d080d3 0x1f6a0afc2d913dd) (w 0x1fb43ee87df091e 0x276a0b2c2d90fd6 0xbf20c8c0190d66 0x16fc347824912e6))) (q (q (w 0x1f743ef84a908da 0x18ec3f5877b0fda 0x644034801905b2 0xc060fb8a568467) (w 0xae4080820f0465 0xd1600c89db136e 0x21a1d2c0190841 0x64400c81f103ee)) (q (w 0x7de342824683e3 0xb640fb86ad02c9 0x26dc0af8131136e 0x11b44de415f802e) (w 0x1f7c05885bf0ef6 0x5941bb87ed0f32 0x5c4db824705b2 0x1e6422387de82cb))))) (q (q (q (q (w 0x15ac1b582d90fba 0x4cc2d48129078e 0x83c4db816502aa 0xd1403489b702f6) (w 0x23d408e82fd053e 0x18ec0f8899713b6 0x57a0b2c0190322 0x23d408e8165041a)) (q (w 0x1a400c89b713b6 0x18ec0f889970322 0xe94119415f868a 0x57e0af80ab05d2) (w 0xc0c360826d0239 0x276c31d899702be 0x7c40c88019136e 0x26dc16c898a82bf))) (q (q (w 0xdd42f241658032 0x7de31785a90a4a 0xf1c47585bf06ed 0x18bc3ef846d03ee) (w 0x1f743f682490c76 0x6405582d90ef6 0x21a0fbc1f100d2 0x276c31d81f711ea)) (q (w 0x21e0f881910032 0xfbc3ed84d9018d 0x25dc26584cd0fb2 0xb642df89af0e76) (w 0x1f743cc8377095a 0x1b2c16c87ed0fce 0x21c13682fd053e 0x644db863b02be)))) (q (q (q (w 0x18d2043c1f100d2 0x2c7c4de40c789aa 0x1e643f585bf0fbe 0x1a406382d90fda) (w 0xbf4365829f010e 0x83c00c81f10c76 0x57e00c89db136e 0x16fc47583c70b4d)) (q (w 0x18ec317820f0fd6 0x26dc12481f113b6 0x1a43f687df08da 0x2ac00c82d90ef6) (w 0x12cc347419182be 0x16fc3ef81f188da 0x2a0406d83770f32 0x1fb43bd8191032a))) (q (q (w 0x924055816505b2 0x276c034808702be 0x197c12340198032 0x140c49e40698c5e) (w 0x22ac2df88a8810f 0x159a0b2c11d02bf 0x140c08e419182ee 0x7de09c89d4832b)) (q (w 0x23d2119c2010239 0x10740fc42e983ba 0x1dd41e8886a83f3 0xdd62df88ba868b) (w 0x162a1bbc2d71009 0x13a429385af1452 0x1a4415943a58c5a 0xb5c3cd43b38a6e)))))) (q (q (q (q (q (w 0x1c6c2a58066883b 0xb5c3ae83d90b1a 0x62c20e81030056 0x540c385730562) (w 0x12dc00c808b0932 0xacc10d821680cf 0x1ae434a808507fe 0x1fe43fd828509aa)) (q (w 0x119425184a90962 0x24c4271845f08d6 0x1ffc3f982d30c5e 0x170c344418b87b2) (w 0xb442d886e50696 0x20241f384a30972 0x7541cb84a1093a 0x1564534858906d6))) (q (q (w 0x5840bb88050ade 0x135406d829d14b6 0x20043ff87b90c5a 0x8841d9421787b2) (w 0x15bc534862103aa 0x27120eac2d30c5a 0x7fc4ab87cf146e 0x5dc38a8955053a)) (q (w 0x12a40eac1d5100a 0xa7c4db82170ff6 0x28641ec87ff0f72 0x1b8432486db144e) (w 0x1df40c586dd1352 0xac081875d0202 0x22c033841d002a 0x126425b82db0032)))) (q (q (q (w 0xdac2ac88048443 0xa7424f816102ee 0x12a430f87fb01b6 0x75414f862d0946) (w 0x117c04e843507ce 0x19244d482210ff2 0x1b8436e89991432 0x1df41ec818b0db6)) (q (w 0x18bc3dc87ff0eba 0x6404582db136e 0x4040818067053e 0x5425b841d0056) (w 0x1fea0c5c2d70932 0x12cc01541d585ae 0x1682159c18b0443 0x1d7440487f707a2))) (q (q (w 0x12dc00c808b05ae 0x20242df880a85a3 0x24cc3fb434b85ae 0xece25b89b705ae) (w 0xa041e8c1e305f9 0xa7402280e28503 0xb5c3fb40e392aa 0x108e16b88028843)) (q (w 0x15b42b789c51009 0xa141b788048883 0x1714401811111be 0x202c29385330696) (w 0x1fcc0c582af00ce 0x188419487ff0f72 0x149431686dd1352 0xdac2208af3069e))))) (q (q (q (q (w 0x1b8432489b70806 0x1b6c4e7862f075e 0xf3415984991186 0xac25b80190116) (w 0x16340de82fd0c72 0x2ac201836b0882 0x39414f89b7020e 0x1b6c4e783cd0316)) (q (w 0x5446186e10c92 0x6404582b30932 0xdbe16b802b096e 0x52e0a5867303b1) (w 0x7661e68af30b1a 0xc3c223c17704fd 0x7642b78441100a 0x1ffc1b7806503d2))) (q (q (w 0xb644db82d70f72 0xabc033829f05b6 0x230c37086490316 0x6404582b30932) (w 0x24920ecc02b096e 0x6f40f4875d07b2 0xd0449f436f8c5e 0x149c109880303fe)) (q (w 0x18e4292880b0696 0x2ac1ec82fd0b12 0x39414f81070eba 0xb5c1b789ff0316) (w 0x5400c808b0056 0x108424c89b7096e 0x1884370864903b2 0xacc31686dd1352)))) (q (q (q (w 0x16340a585888883 0x136433287f88297 0xdac0a583c70782 0x5840bb88050ab2) (w 0x19402d8105036e 0x1b8450c86490882 0xb6c16c862d0db6 0x1ee40c582af00ce)) (q (w 0xac16b836f0ffe 0x5400c808b0566 0x108424c89b7096e 0x261c0a0406583b2) (w 0x1cf431c828103fe 0x117c23687f91016 0x16c08281b90efa 0x11541e383d90eba))) (q (q (w 0x27fc03284e109c6 0x5431782d706de 0x12dc00c808b0932 0x108401582b3053e) (w 0x38a032c9b703b2 0xddc0bb89c50702 0x1084032856d0ade 0xa7c0c580e503b2)) (q (w 0x6404589b70932 0x4ec0944065896e 0x26b402f82090376 0x12644aa827f03fe) (w 0x19e28189b7096e 0xc141a7852703a5 0x144c3128223082e 0x242c39d80e70a2e))))))) (q (q (q (q (q (q (w 0x1b5c36989770aea 0x108c09485ab0912 0x6d409784ad023e 0xae41768473083a) (w 0x75403382b7056a 0x18bc31683850702 0xdac2b88065002a 0x159c27389c5061e)) (q (w 0xddc24c856d02ee 0x12dc00c808b0ade 0x84c0ff4141936e 0x4bc09681290297) (w 0xbb423981b51182 0x12dc00a82b7056a 0x26dc24c81770ace 0x18d424981d4825b))) (q (q (w 0x824168861908ea 0x7a417c83b3135a 0x1084096829d04fe 0xdac18785030282) (w 0xddc0bb89c50ace 0x544db856d0ade 0x12dc00c808b0932 0xac3a68230825b)) (q (w 0x2594032862f0c5a 0x22c096858d0e32 0x8241a584b70032 0xbe41d984730876) (w 0x6f417981dd03c6 0x12dc00c808b002a 0x12644db812d00ca 0xc3c18c872a8283)))) (q (q (q (w 0x256c461418b8626 0x107401584b30c4e 0x22c316827f0572 0x26dc0c5812d00ca) (w 0x108424c84b70032 0x146c1df41418282 0x115c09481bb142a 0x19c104838500ba)) (q (w 0xbb41cd8473053a 0x62c00a81dd03c6 0x126425b8019136e 0x4bc109812880cf) (w 0x17c1cd847303fe 0x9fc0db82b7056a 0x62c0a0806713fe 0x12dc00c8499136e))) (q (q (w 0x6dc02f814a80cf 0x5064db849913fe 0xddc27482d71011 0x7662da808c8297) (w 0x144c08684fd0a52 0xc1c2088557030a 0x12242438391006a 0x232c50c80e901ce)) (q (w 0x1d1c39d857512ee 0x3740ea84ad090a 0xb64169862f0c5a 0x12dc00c808b0932) (w 0x43201ac12d00ca 0x121c0c2841103b2 0x18bc31680e901ce 0xdc401b830705a6))))) (q (q (q (q (w 0x39e26b84a0806f 0x144c27e8529006d 0x1cec2ba89771196 0x75425684850e8e) (w 0x22c16c836b01ce 0x2ad403284b70032 0x121439d8a190aae 0x52c01a80850442)) (q (w 0x64045862d0282 0x19c1bb812d00ca 0x17c0ff81b5023e 0xae420e89ff036e) (w 0xad4239812f0846 0x26dc24c84b7056e 0x6dc02f81ff12aa 0xd64db849913fe))) (q (q (w 0x11b422a82311015 0xb5c3ae877d0656 0x18bc31681010056 0x4b403280190116) (w 0x26dc17981e9037a 0x12dc24c801505f2 0xac259836e806f 0x4b400c808b05ae)) (q (w 0xdc20e89b7096e 0x9a40ea4035806a 0xae414e802b01b6 0x12dc00c808b0932) (w 0x1084033837700ca 0x271c4614037806a 0xdc20e802b0966 0x19c1bb80350842)))) (q (q (q (w 0x19425b80190116 0x1df426c8480806b 0x1d7402d81050782 0xdac21083c707b2) (w 0x156446184e309c2 0x1cec3a28a1912ca 0x54317862d090a 0x19425b80190116)) (q (w 0x5dc1bb8161025a 0xde4db8499006a 0x117c24e84d50ff1 0x25942ac84e506d6) (w 0x18b439d87451432 0x3b42fb40678c5e 0x11b44058639152e 0x19fa073c4b708aa))) (q (q (w 0xdac3fc849f013a 0x289c3248559042e 0x1b840e889991432 0x39c272832b0db6) (w 0xf6403386230b7a 0x40406d875d0efa 0x10740ea82b90206 0xdc25184b30952)) (q (w 0x22c00a862f0c5a 0x4b403284b70032 0x5dc1bb816b02c2 0xac4db8499006a) (w 0xd606d849c8057 0x25a015c2d70055 0x7b40db40378c5e 0xa7415e823280cb)))))) (q (q (q (q (q (w 0x7bc0fa823280cf 0x25e23b84e08117 0x29a2073c1310465 0x18b427540e9951a) (w 0x436321873881db 0x29c2096c62f15f9 0x113422989c306b2 0x506230891a8263)) (q (w 0x17ea0a5c01d1369 0xefa0c2c36106be 0x4dc0dd41d18672 0x7660cb87f483ab) (w 0x159a0f6c56f0749 0x27520f7c39b0332 0x4cc11941ff82b2 0x2ca44b14217848e))) (q (q (w 0x78c09742218bfe 0x1c742d7412f82ee 0x27d410b42238bfe 0x147c29189eb02ba) (w 0x11c1cb42318266 0x1e3408e42698086 0xabe451811c8503 0x217a159c16b12a9)) (q (w 0x472168c4d509b2 0x6407c42d790c6 0xdcc44042ed804e 0x183c14942f390c2) (w 0xc1e4cb811c8527 0x208218cc6c90b65 0x205219cc60b0c0e 0x4721a5c77f013a)))) (q (q (q (w 0x227c08e434f9126 0xd7e1b5855886b3 0xffc54e81310935 0xb4c361413189aa) (w 0xdbe1698af086c3 0x27c0bd89f10ad5 0x5840d343778c66 0xf842d24391853a)) (q (w 0x159c2cc81ee872f 0x39e0738246874b 0x682148c2d30521 0x1b1a01fc03f0072) (w 0x68618983110636 0x18cc042807d0899 0xece3198a8e8627 0x13c2208c11714ed))) (q (q (w 0x83c40a44178272 0x68c16982d5083b 0x108e01388f28843 0xc7c4af80850d8d) (w 0x279c1e08b3700aa 0x72c1e3885d0ece 0x149c2c5858915e6 0x142c2eb8633108a)) (q (w 0x6b43fc443b90e2 0x83c1638814835b 0x18ec41781ad0883 0x151c4cf843b10f6) (w 0x1084211870f004e 0x154c273836b0c02 0x21e20d6c4e910fa 0x139c2b6854f0aca))))) (q (q (q (q (w 0x9c220442186d6 0x21e221dc639105e 0x139c0b085530ad6 0x2fc358444186d6) (w 0xf3443c886f10ba 0x16343008603078e 0x238c336870f0a92 0x10ec3fc8125034e)) (q (w 0x18cc42284210882 0x21c4013850b09ce 0xb2c31b887b0392 0x1ac205fc639105e) (w 0xf1c1e6885d0ca6 0x217221dc87b108a 0x15b446285650702 0x10ec2c7858d0a1a))) (q (q (w 0x1804301887910de 0x19b44b8870f0a92 0x7240d3866f11c6 0x9c438887b105e) (w 0x142c27386370c72 0x1fe409281a305aa 0x94c2b9851888af 0x5a4009823d049a)) (q (w 0x4e3e188730752 0x4c42e83cd10e1 0x14542c5858f069a 0x238c3238a6b0e1e) (w 0x68c16a81a70cd6 0x21fc29387f9024a 0x9342e389128027 0x4c0e281c10c86)))) (q (q (q (w 0xb543e188730a4e 0x21fc3fc81250346 0x5a634082c88027 0x8f62f081c58e6a) (w 0x43c37686430b8e 0x241c2f042c98b56 0x21f44fd82d58bfe 0x21fc3e188730592)) (q (w 0xb2631d882f004e 0x190c154867b0b99 0x2cac2ff810f0dda 0xf1c24683aa88cb) (w 0x10841cb85a510ba 0x1f0c43984650ada 0x18ec4178871004e 0x11962ff88f28757))) (q (q (w 0x15ec2e6810f0d32 0x14b425889b30856 0x210c2ec83ab08c6 0x9c43f87c310e6) (w 0x149431d882f10e2 0x7142f143ab8a1a 0x43c37686430b8e 0x49416483ab123e)) (q (w 0x1f0c43987f9134a 0x20bc165802710fe 0x177435341c58c76 0x21f2164c6130c36) (w 0xeae2ff8605083a 0xa1408783950db1 0x138c28c81110af6 0x25942a386a30b9a)))))))) (q (q (q (q (q (w 0x43423484631256 0x118c23485cd021b 0x21fc3e188731086 0x1a8c31d882f10e2) (w 0x11ae01383ab0a8e 0x21c4239c02711f5 0x177c2df810e88eb 0x11e628c842b0af6)) (q (w 0x11e412c85c71211 0x11ac23a84b1095e 0x7141d5898d11b2 0x70c0df81c70ece) (w 0x1f0c43988430596 0x20bc438802710fe 0xe5a0e2c1bd0c76 0x6dc1e082890ac2))) (q (q (w 0xa2631983e100b6 0x1784150841d13f5 0x263435188d905c6 0x18ec41780270a8e) (w 0x151a235c3ab072f 0x18ec417802702d2 0x21f4104881482d3 0x1fe223ac5ff0c0a)) (q (w 0x47423a816908d6 0x50c297814504be 0x18ec417887f10ea 0x171c47c4287850e) (w 0x111c40a446b8b7e 0x20bc422829f0542 0x62423544478c76 0x188a23ac6250c4e)))) (q (q (q (w 0xb8c08885dd0312 0x11d425882850b9a 0x151c58986a31352 0x257a23dc46908c6) (w 0x6d40db8387003a 0x20540bb82130ad6 0x180c302887d10de 0xa1c23d401d8bfe)) (q (w 0x21fc3e188731086 0x18ec4178871004e 0x7143ed801d088e 0x21ec2738879037a) (w 0x21ec31d882f059a 0x14bc12f80ae850f 0x111c31d882f10fe 0x12bc14240af837a))) (q (q (w 0x98613082e288f7 0x12062f2891f0c55 0x217408783cb0131 0x1d9c31182890b7e) (w 0x11e447e81cd0312 0x12c4257848104b2 0x26344d488d908ea 0x21cc42180af1626)) (q (w 0x21c4013887f0f86 0x74223863b105e 0x21e40de81c50fb6 0x20bc14382cd09ce) (w 0x21ba04cc87b0c76 0x7446840af8702 0x18ec4178027088e 0x21e4273887b0132))))) (q (q (q (q (w 0x5dc2fe8814838b 0x139c0e283a502c2 0x21ec31d882f10f2 0x83c4fd41c58132) (w 0x1fe440a85e1050f 0x26340b4839d11b2 0xa2631d882f004e 0x1fe406486170479)) (q (w 0x14bc12f82890756 0x18ec417887f0246 0x7143ed809910f6 0xaa4155810c8247) (w 0x210c2a386a305ca 0x20bc01387c310e6 0x118c09180990c76 0x21fc43d887108d2))) (q (q (w 0x8f61548658821b 0x269437681250192 0x17fc1d5810f0ff2 0x18ec41787c310e6) (w 0x7143ed809910f6 0x43608682898246 0xe7631d82e5105d 0x21bc28780db0721)) (q (w 0x205423582150bbe 0xe7414f82a10556 0x236408682830f4a 0x151c4c6866d0d46) (w 0x1f6c09182890a92 0x21fc3e18873038a 0x18ec4178871004e 0x20bc166809910f6)))) (w 0x4cc87b0c76 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(8,1153053458955616302),(9,556766426453130508380093272412829912522794),(10,102816552321087),(11,14631010397),(12,16174817343),(14,71032730794547869756907606),(16,96768768532615),(19,95),(20,84629271881429188815798289),(21,1491007),(22,1040455770549117063),(23,896308694488260742),(26,8191345281055143190685),(27,12987016787981905682449),(31,584376614251204040031361687691),(39,1067447679351627914),(40,4219238909606520932819894937985166),(48,116009685147786),(50,1085463728873414798),(51,68915671624569631903293594),(52,101167352037439),(54,62871780364736984255660168),(56,932349038459986065),(58,4501428942933745877054),(59,6937420966373282454330931436748870),(63,77682376299340427330666638),(67,1022423230701822124),(69,8412584595156257611921),(70,15052993570294320398402),(71,105565801291932),(73,4169446102999400841278),(75,164715775534333527022361664104649904635933),(76,636376141489212493293964517462),(77,36876480717814135698112550),(79,8191340772507713495179),(81,100949475365906288218857546),(83,10134208571),(85,12416393279),(87,8670933598776823857238),(91,614085362801592058547415859383),(95,5213195835728182630308806612574255),(96,599230082440861471039386992786),(97,67103316034432798030946439),(99,17181663447),(100,19647332235249631732564006),(101,69521425950599287017750662),(103,4908704644288060622740853376081983),(106,8191345281056015360147),(112,914332989407846546),(113,8043694750228364476572),(115,68915671629080378624622727),(116,1589832798050058288),(118,36574286205938771480272952),(126,1121530462130938039),(132,873795096478408842),(135,194621209395299),(136,14905419600110310195234),(147,12322888963682485272655),(148,16242229475),(150,12987052816778924646425),(151,8671010152272834715817),(152,8966144560948835467414),(154,74962256293719262832951494),(159,8560329705972183711912),(160,103367622207080622914215958),(163,3579064710502269050897),(165,101167351849095),(167,1040432681274695830),(168,58639691477384140665700490),(173,109413823348873),(175,136355684065397),(178,9150675030637351862389),(180,5213176019919447752166429008781350),(190,106662762463366),(194,1153058407831904440),(197,131957167513787),(198,2271899778577775247328590166507581),(199,846779546028163211),(200,1062978719843836079),(202,124806650757288),(207,14228357269),(208,16644989123),(214,42705790099859738326764305003647164463),(217,1121502421899878560),(231,123616834470152191827386402),(232,7674777890850203615367),(233,297140974714950986839901093940),(234,824254950485901447),(236,851276548451647627),(246,299616552599090953313529094192),(247,1080993118353236138),(248,36574286124851435380383769),(249,133056142303399),(251,74962256293718160435437736),(252,134706416476340),(253,9445818439364708139153),(254,1040455773166624934),(255,74962256302728111354945702),(261,1040450275608510671),(266,53332421574718),(267,69823878640316744065187990),(272,4464630031478080127036),(273,522480785942134844),(279,15680281960638107435050),(280,571997215260334315930247307402),(281,1026923531660001448),(282,8966176072400452804742),(283,36574286156395327020269648),(285,140752857792632),(286,15089887047995372142626),(287,77380440023883642274513076),(296,963883583378350214),(298,125908511481958),(304,11806461178467314008089),(306,1360181099871207471),(308,1094495120404078731),(313,36574286124868480227016760),(317,1026926830597660840),(318,1089990970819895442),(319,7158183480145401471146),(320,810742502202212376),(322,14942313105852063088706),(323,7896048737291441446998),(328,172631513333819),(329,11585037197538614534186),(330,1089988771796639890),(337,1711434386102509621),(343,1053941280395296874),(345,846779546028318867),(355,51681409065002),(356,36574323072399822973050942),(359,122105197404643204859756578),(360,122609975640142),(362,36574286205938771211829304),(363,927840490828922958),(368,77380440032895240448180391),(372,9445602263284059594925),(374,1974465),(377,981897975645864011),(384,9445818439364976763049),(387,9445818432217345786024),(388,1085496717980950733),(389,194621209362531),(393,141301741445267),(394,1089990970954113170),(396,1562816148625178706),(400,1153058409174188184),(405,34156139337734042256015377),(408,4501428926438990897194),(409,194620672491619),(410,1657452763561164880),(411,8855495625550381531290),(412,128655343706227),(413,73148535482366097423524041),(415,127008760782983),(417,8523395679932774801543),(418,8929151952371149840465),(419,1035941177416278150),(420,1693419988063158328),(421,963872585039691799),(423,98967590600800),(424,34714767389802545097532120496343262351491263307810),(428,1035926881885814886),(429,127008761258150),(431,13356357007167529508906),(432,28454928443),(434,5192913425823259307701112717869223),(438,302093943834864167407925559325),(439,67076518019131),(442,1090003059340124272),(443,77682154915902892340109451),(444,4908892835657731691631724427624587),(445,1117024664621220008),(446,8523395679382683443335),(447,4501442454832206708798),(452,131957301805228),(454,136126905305392017666793401822978867781666),(459,42706337955198552141547646761052913720),(460,1040449725382910154),(461,1080993118353195178),(463,999919527356743773),(464,32342344752912631104512017),(466,1157554312018534570),(467,128104850071694),(469,117660026101846),(472,14020074998953057017916),(473,9482720949007181078678),(475,13282160193960348811304),(476,1860053724031631442),(478,13651140117479000203367),(484,13282196222757367775272),(488,9445602263833815408809),(493,13577312602188029493265),(494,4169450606599229603919),(495,508960090113040458),(497,9482684914162243584139),(498,53332421509182),(500,14610325769466728251436),(505,36876517651837428945354832),(506,15705358563),(507,8855401009271242735678),(510,36876406899306595483246654),(513,1504264404458922058),(515,3514715),(516,770095),(517,6107389974),(518,100616656593031),(519,190222021910602),(520,1116998273120706712),(523,1067480117562171565),(525,1085496717980573866),(526,1094492369476829242),(528,963830250285482059),(529,27716960318),(530,129758144512139),(531,134706416558269),(533,2454431560583041301546289728946210),(535,77380403125894095123636397),(536,36875705900513246694793278),(540,1914157942321053744),(541,4868360206216438573045009808539729),(542,581900129045338900901715820592),(543,1058442130840731787),(544,963824751854837803),(546,1080992019110232231),(547,636374026644250824438440443965),(549,1089970077414260850),(551,794683),(555,42706500214475078422380770792594333738),(557,436899197137535038),(562,227056869425214),(565,299616854498445912446888902690),(568,837768498281513018),(569,549492487027884094),(570,517249470901196219988370168326331191066658),(571,58654639770331819623806554943628001309),(573,122407429021696242095816770),(574,299615645683329272013247643682),(578,1711429987989159996),(584,105565599940671),(586,7158129430352400441490),(603,12886392895),(606,999919528028168348),(610,73148867582310617599099087),(612,12618090910408166268998),(613,1558304301049831453),(614,190221619183645),(616,8523413693231168536710),(630,3579064714900986707990),(631,647230),(633,8412557569709665771688),(634,4501442453732628037714),(635,16242262243),(637,80273610948643),(661,58035339234529919429312576),(666,916146357651645299816928174126),(667,14647165183078376472610),(669,833266548190077098),(672,1121523315976249510),(674,9482563316422213492875),(675,237502699651134),(676,233104653140030),(682,864790096045736000),(686,3547417),(687,3579091739247462924305),(699,999917878961684551),(701,3187043),(702,130307833036972),(703,3318037),(713,3318087),(714,824256049930616982),(715,3318099),(718,72844938756707061037490322),(719,77682376173224793014911115),(731,80273610948709),(736,8486466149785069477952),(740,1035908187906162790),(741,1089951383434608754),(742,1441218405574623285),(743,1080944184179867760),(744,101716571013289),(745,702641815480746012),(746,842269349196808334),(755,1116972981198831736),(756,657604719695413264),(757,13577348635934797389872),(758,9482747978299311702166),(760,117269494144196338226946082),(761,58639839069350577686372486),(764,1080977166776803345),(774,1558304301117038671),(792,129205301256267),(799,71032915212461105579409543),(800,745534),(801,15089887040847405711394),(802,745531),(803,3449143),(804,3481969),(805,3547451),(806,122105197422654854925770786),(807,176479804309566),(808,36876406944343690731569200),(810,133605831188693),(811,34760196392146838867140637),(813,9150287705671201398812),(814,9445602255585867440273),(816,932341341542989963),(817,235303676420161),(819,9150566928848098377817),(820,299615645461932319828600889361),(822,3481903),(824,282281160255261575416230772770),(827,51682885459993),(828,7711288515297754710078),(830,119857237205085),(832,3547447),(833,13651140120227779199058),(834,7932924206094562181166),(835,127008760471591),(836,2434149150677748454006948261855266),(837,1089950282781990928),(838,1089990964712218714),(839,36574286124867380446748728),(841,8966104026349072146571),(849,3547457),(850,792729752825897095),(852,36574249204342790111494173),(853,1080993118353596618),(855,8966198612941531087050),(859,1693419988063158360),(860,8191345281055680061597),(861,71032509456154577713086510),(862,12886327390),(863,279807395206457740615961870370),(866,999917878961684563),(867,1117026313418997970),(868,3039579),(870,999917328870326343),(871,999917328870269063),(872,810743601982406702),(874,480376352582730880333418471562),(881,1085463729074946190),(884,7505127921030311337290120284758079),(887,8633913992245169733770),(889,8191327264454120431751),(890,36876406899307694994874430),(891,36876517579772137520693308),(892,34760565381074805980643366),(895,15237560103419438186538),(896,3416427),(897,1117024664621293736),(898,3481963),(899,1121523865061171383),(900,65289816507425331896041608),(901,1585320401457315869),(902,1044962122311000233),(904,12322934001328496173126),(905,117657945710681),(906,1058449279075721355),(911,3416435),(912,136353804386393),(915,51681409065008),(916,12987052816779059060816),(919,1058452027854921882),(920,1657386792259289165),(923,1860049874331353147),(926,968388282986668167),(927,1121502422705299632),(932,3984933617467858059293),(933,8929061901822569136274),(935,9445602261084432310432),(936,133055068455092),(937,1441187619047694392),(938,175926223003696),(945,436896997980028953),(949,927820695659610193),(961,684627416971264024),(976,36876517660839129970786366),(1000,9445602261634590703773),(1001,9445854496201421283509),(1015,8191029988944757440598),(1016,1855545176132223056),(1018,96768768655499),(1027,8929061902373466046630),(1060,981864992377716826),(1064,9445854489604351516841),(1120,1062978716488294539),(1121,1585329197751697487),(1123,282281160255261593010564563010),(1124,34155954870290006558760982),(1126,1117019159009239136),(1127,1117019161626460249),(1128,4501428928088392564784),(1129,6308765718),(1130,1117024659184681049),(1131,13577312603838975057999),(1132,3449209),(1134,1117012018828288152),(1136,9445777918512933830745),(1137,3383599),(1138,282282369181081207639739269186),(1139,36890458415875637913166207553096564880),(1140,36573843403010710929276984),(1141,36574286124868479958515768),(1142,193520556769360),(1143,13872496542763753201752),(1144,106662762504330),(1145,227057339187262),(1147,304569823839674974910185930832),(1149,4501442454832206774334),(1150,4501442454831938273342),(1151,1044962122311327951),(1152,3383611),(1153,8855473062466563088465),(1154,2028448957264014187371642338213922),(1156,36876702132781267267600440),(1157,3481959),(1158,1914086473058533414),(1159,1094481374360977542),(1160,302093943871829718097587798078),(1162,15839617219),(1164,932325396946477102),(1165,12618090910408166268950),(1166,1085473625686343855),(1167,4464630031477811691576),(1168,106663030898822),(1171,770113),(1172,828762948495417479),(1173,235303676395582),(1175,10134208574),(1176,12987016787982040104977),(1178,128657491705979),(1180,7600761199081552486428),(1181,9445602263833748349104),(1184,1094481374629412998),(1185,8191291231262544846987),(1186,8670987650219026014347),(1187,13577348635934796931113),(1189,3023207),(1190,16712081630),(1191,36574175489444981240283174),(1193,1153027619828441264),(1196,1044962122311065775),(1198,1044962122311065769),(1199,963850593868234838),(1200,1855549573910167608),(1201,1711434386572542012),(1202,3514721),(1204,999917328065019987),(1207,9445818439364708212896),(1208,3514703),(1210,8670902071379805487238),(1211,3383643),(1212,1094500066058928296),(1213,119859250683962),(1214,707150362641645626),(1215,1089990971155439762),(1216,864771402066083904),(1217,80273610948704),(1218,837749804301860922),(1220,74962256293719262833090758),(1221,7121276478999942758446),(1222,230905629884478),(1223,5192910949640801699052377146253479),(1224,633900564749477784462659281046),(1225,3383607),(1226,36574286084320138648584248),(1227,140753663467696),(1228,3383639),(1229,1153027619627073696),(1231,3547439),(1232,792729753295634571),(1233,9445602263833211412640),(1234,9150548936445525671993),(1235,2892119),(1236,3416445),(1237,569519521424225365398324953222),(1238,1026926829993599151),(1240,963869287847886934),(1244,932347938948300939),(1245,846779546028261515),(1246,4280081522647210885149),(1247,8191340775807120490643),(1248,1058448728581857446),(1249,122060220686486),(1250,1062978718233223343),(1252,1589832797848731696),(1253,34155991763781452579602449),(1254,633900564749477784462659281063),(1255,3383631),(1256,569519521350402341061121892486),(1257,7121226927307466588188),(1258,9150666051479267508390),(1259,8191291231262276444299),(1260,1035945575462789254),(1262,1044962119425318983),(1263,1026926830597578927),(1264,1040432130981437511),(1265,1044962120432017583),(1266,4243174511056458743837),(1267,569519521350406864455985594562),(1268,12886327359),(1269,15503745190),(1270,13208413754460270542886),(1271,783706608773414958),(1273,633883637721711132721687035950),(1275,9150675058121249792105),(1276,1116991675178483832),(1277,1089988765688963158),(1278,842269899086741643),(1279,932347939015483531),(1280,6308618262),(1281,633900262407324427256386158760),(1282,869295345141883022),(1283,36574286124867378768969753),(1284,140754200338616),(1286,1360178900847951919),(1291,131955691233424),(1292,3383659),(1294,1950150452033486895),(1296,11806208975238511058961),(1298,3449203),(1299,3383667),(1303,1612380482732572742),(1304,69521425946094037854437510),(1309,1693419988063027256),(1311,14020074998952721391645),(1312,129207784136843),(1314,129207784038539),(1316,13577312602189237452817),(1321,103915594293390),(1322,96218677321870),(1325,122060489121946),(1327,77379812681440755834552384),(1332,1657386792460615728),(1333,3449191),(1334,999913480378343563),(1340,13872496542762007986201),(1357,968380584794710154),(1359,51682885484569),(1361,770107),(1365,12483674206),(1370,1630365194696540234),(1373,6308716566),(1374,9445602263833815261337),(1378,299615645461932319830211756057),(1386,13577312604388663763017),(1400,549490835746947131),(1409,3514711),(1415,1715924790651093080),(1417,228706606628926),(1420,4501442454831938125853),(1423,1117010367009726510),(1428,209465153142846),(1429,4501528030921842458686),(1430,36876517629313382823452734),(1433,102266259095598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1908709 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20540bb83a504fd 0x436422829f0542 0x7440a81770749 0x10344af41238c0a) (w 0x108c34c41c58466 0x2642c0863c8507 0x5cc0e2428985b6 0x83443a8567084a)) (q (w 0xe4616d863c838b 0x10ec210840f10dd 0x21e4273858f0b16 0x21c443f85270b02) (w 0x24ac20385490c92 0xe7604c80270a16 0x23921e5c3d30e61 0x178423184690b7e))) (q (q (w 0xa3c40a44798bca 0x1c8408082fb0572 0x18642b3891102c2 0x1e9421d85890ada) (w 0x11d425484b310de 0x160443c84e70f86 0x2c4c4d485470c96 0x11e40a48249037a)) (q (w 0x23642a486490796 0x20bc4388027131a 0x21fc04c85270512 0xe7442188730a16) (w 0x118c23482848513 0x61c088846b1222 0x11e40a48289043a 0x192446c839d0796)))) (q (q (q (w 0x21cc4218549131a 0x21fc04c85270f86 0x100a144c871004e 0x21742c4870f139e) (w 0x15ac2b383810ada 0xeac00981610882 0x10ec2c981230fb6 0x21bc37586ed0af6)) (q (w 0xa242ff8603021e 0x21e428584e710e2 0x21fc04c85270b02 0xe940ce827e8027) (w 0xa260bb85670736 0xa24147c2d90fb5 0xb4c40a8581108a 0xe06166882e85b3))) (q (q (w 0x21e404c82d90025 0x8e43fc401389ce 0x44413781450133 0x121414f818705f6) (w 0x13742e38105050a 0x17942f0872108c6 0x21fc3e188731086 0xf643b383d307aa)) (q (w 0x6f443880270126 0xf040b0835e828b 0xb66319805b036e 0xf0c02a80591281) (w 0x59c28a88150652 0x1f6c0d68559034a 0x1d9c2c581bd05b2 0x1924485870510ba))))) (q (q (q (q (w 0x15241e383cd07b2 0x15bc01388710126 0x21f431988450c02 0x21fc293801309d2) (w 0x18ec3aa882e80b3 0x20bc17389a5083a 0xe340b441ad8c76 0x18743fc855906fe)) (q (w 0xe5c23184690592 0x21cc42185e50bc2 0x152438288710f86 0x61c2e6898d11b2) (w 0x1a8c31d882f05c6 0xb2601386010a8e 0x15b430f86790b49 0x12c4215435f804e))) (q (q (w 0xe3647e837f08c6 0x21742be831d13cd 0xe341e383cf0b4a 0x76c1af855906d6) (w 0x149429785370cea 0x9fc0b0816b0592 0x1734171829f030e 0x1f0c43988430346)) (q (w 0x15342858633108a 0x20540de85490e0a 0x18042a386a30ea6 0x21c431d882f004e) (w 0x4940b442c990f6 0x23642f082870ff2 0x262092c027131a 0x1f6c092850f041e)))) (q (q (q (w 0x21fc3a988150592 0x6b4340863b105e 0x9c30085470d46 0x13a443e805910f6) (w 0x154414941258026 0x59c1eb81da82d3 0x14dc0888675050a 0x12c427282c70306)) (q (w 0x188c31385c50bba 0x25942a3864b02d2 0x180458989a91256 0x107412c82df04be) (w 0x1a8c0d68125134a 0x21c441786010a8e 0x16443d863b004e 0x21fc3e188731086))) (q (q (w 0x16600984e910fa 0xb4c40a820f0055 0x13a443e8059024b 0x18142a340138026) (w 0x21f202cc6a3004e 0x143c0d5416988ca 0x83c3fc41838b1e 0x21bc3018546835b)) (q (w 0xa243ed81830876 0x238c3248059102a 0x211434c869f0d46 0x21c4013850b09ce) (w 0x21e4009863710f6 0x95c1f686be8307 0x21bc3c3845b04ba 0x108421d83d5038a)))))) (q (q (q (q (q (w 0x210c2c5858f0ada 0x20bc438850b0f86 0x1c3c43e84e70c72 0x9c31b887b02d2) (w 0x103c05741db8026 0x11042b5843d10ba 0x143428781a702c2 0xa243ed887b10e2)) (q (w 0x211427380130c6e 0x159c0b08456815f 0x162c0ed856d0842 0x24ac4cf8407015e) (w 0x5a42ff870f0a8e 0x1f6c43d802710fa 0x139c00986370512 0x6041cd40af908a))) (q (q (w 0x92c12781610c86 0x1bb410787f908ae 0x2bc2d580bf021e 0x1f6c17387c310e6) (w 0x60c3aa88150512 0x4c31b8639105e 0x2be42284e710f2 0x2fe302802715e1)) (q (w 0x4344228289102a 0x21ec05781c90fb6 0x4c31c882f0c6e 0x1d52057c4e710f2) (w 0x7944d8410f8d32 0x1f6a0b4c2d903be 0x8240b481838356 0x21743b3810f102a)))) (q (q (q (w 0xf1c1e683d90a1e 0x267c3828a690b16 0x23cc2a385490e1e 0x18e44178871004e) (w 0x18dc43d856f0c02 0x2bc274887d0026 0x12bc10f81d2821f 0x121431182e30962)) (q (w 0x2320b4c56f0c02 0x74a0edc4b1095e 0x2cac47d83d30826 0xaa40e781db06fe) (w 0x1c3c39d8ad502d2 0x15bc30088f30d32 0x21741e382d882d3 0x13a40b4810e83a7))) (q (q (w 0x1f0c4398843015e 0x20bc43880270bae 0x4c31b887b0c72 0x4c31c882f059a) (w 0x6040b0839a8027 0x43e254886e815f 0x10920b4c4b108f5 0x1814148424b8ada)) (q (w 0x205434c890104af 0xb1e40a82a10eaa 0x4e43fc89a50191 0x25341d281b5023e) (w 0x18cc422828902ee 0x21e416d887709ce 0xf22164c2c70026 0x14941ea813f0286))))) (q (q (q (q (w 0x184c107858b0b1a 0x47c2a089b08287 0x15b42b381ab02e6 0x4c43c887709ce) (w 0x16341ea816886bf 0x21ec0a1835f0c52 0x210c2eb86370412 0x1bac43b84e710e6)) (q (w 0x4c199857b0df6 0x1a6c4d4869911c6 0x21f43ed869f0c92 0x47c1ad41438bfe) (w 0x26941fd80c9064e 0x16f414385bb0ff2 0x21dc273884510ea 0x21fc43e82db0026))) (q (q (w 0x11a409083b68413 0x26942f185e10192 0xc24104820f0ff2 0x50c43f863d0b02) (w 0x17fc301887d10de 0x139c16487db0506 0x15ec37d887905b6 0xb1c43880130666)) (q (w 0x6b2064c69d11b2 0x17fc0d5887d0242 0xaac3ed86430506 0x238c064810d0552) (w 0x139c3e188730d32 0x4c19986ed10f2 0x2b412340c9858e 0x8344af810d827a)))) (q (q (q (w 0x93c12e87f90f0e 0xaac3d286430e2a 0xb9414f82a9055a 0x1f0c43982e70492) (w 0x21e443b82c70192 0x32600983330dda 0x21ec14481c90fb5 0x742a34121908a)) (q (w 0x7643c84e70fb6 0x50e2f08469076d 0x17c42358259132a 0x21cc00e81c3037e) (w 0xccc2bd86fb0f86 0x236435181bd0026 0x21fc01385810d3a 0x3240908871129a))) (q (q (w 0x16440a84e710f2 0x17c43ed401d8c66 0x48400e84470552 0x1f0c4398059102a) (w 0xccc2bd887909ce 0x7606481bd0026 0x269202cc2a1017d 0x111c0da82e30272)) (q (w 0x17342f887db02ee 0x2054090894d10fe 0x1f0c439801d00b2 0xb6c43b84e70c66) (w 0x4c199857b10f2 0x257a00ec0c9037a 0x1fd40dc801f0422 0x21dc27381390a46))))))) (q (q (q (q (q (q (w 0x16fc46340598026 0x162c1a98393082a 0x15bc53484850c46 0x180414140bf8c02) (w 0x171c33840c9803a 0x3243aa41218b7e 0x24c1aa88fc835b 0x87c0e781db07aa)) (q (w 0x1cec242862305c6 0x210c211802710e2 0x15bc30087c310e6 0x7443d81ad037f) (w 0x6b640a82a10192 0x1f6c02c89a505c5 0x171c185857b0be2 0x1f0c43989fb0b7e))) (q (q (w 0x6f443f82db0026 0x8261a985de839f 0x15442a3864b0525 0x9c00e86010c46) (w 0x6b431b8755039e 0x2ca406488150542 0x6b600e8601004e 0x18dc43d81bf05c9)) (q (w 0x1fd40898230837f 0x257a10fc13913aa 0x53c09c80210fea 0x11a410484e48463) (w 0x1cb439d862502d2 0x1f6c32688f30db6 0x9244d2820d0462 0x173417181bd039e)))) (q (q (q (w 0x21fc013887105ca 0x1f0c4398843037e 0x180416d801310ee 0x6fe0d680c9003a) (w 0x162c1ea814d0d11 0x1f0c43982e714d2 0x74c27141cf8ade 0xd443741d39186)) (q (w 0xdac0e984a30952 0x1d9c13f81610ab2 0x6f40e481d70fb6 0x15bc2a48705039e) (w 0x21c443d86db0e1e 0x175c31b8423004e 0xd63008633108a 0x87c4ac813903fd))) (q (q (w 0x1e9401a83908393 0x32414f82a9055a 0x6fc1558013003a 0x166c11841cf835a) (w 0x4c43b84e712b2 0x2cac06d810e83a7 0x6a40b08551053a 0x74c3ed8547133e)) (q (w 0x9244d28287041a 0x73c013887105ce 0xd443f860105b6 0xaa415582ad0f4a) (w 0x3240d681bf053e 0x1c32087c013003a 0xb44af41d38a7a 0x5ac0e989b1040e))))) (q (q (q (q (w 0x139c422827f02ea 0x50a016c01310ee 0x190c39689090dfa 0x1f6c0e188f30242) (w 0x16040138871005a 0x43c0de82df039e 0xaac3d2803510fe 0x6fc14f82a9055a)) (q (w 0x1f0c43980c9035a 0x7600e86010026 0x27ea016c687034d 0x27542f081e300b2) (w 0x139c4ac81390a4a 0x21fc31d801310ee 0xf4c2c840358c72 0xe9c4ea405988f2))) (q (q (w 0x32631c863b0a3e 0x11e2087c6050845 0x8e202cc0590ae2 0x164292851f023e) (w 0x151c340887709ce 0x21fc087870f0e5a 0x21c431d887b0c72 0x181442188730026)) (q (w 0x50e00e882f004e 0x1d9c0d6c1e905b1 0xf340dfc3d910ba 0x50c2b78a69078e) (w 0xd8438280350ff2 0x1814087870f0e5a 0x9c31d887b10e2 0x2caa0a1c01d105e)))) (q (q (q (w 0x58c2b381210ada 0x14cc0b481a902c2 0xccc02c86eb0a62 0x19b427387c310f2) (w 0x43c387872d06c2 0x21c431c887f0c0a 0x21ec42188730026 0x7441780270c76)) (q (w 0x162a0b1c1430fb6 0x58c2b78167005a 0xd8433681430fb6 0x9c009887709ce) (w 0x74417863b10f6 0x1642016c10f0e1e 0x188c0b485db07aa 0x181415285730c4e))) (q (q (w 0x94c12686428287 0x8c522817c82c7 0x4e40a785230192 0x5f4125858a8193) (w 0x147c12380230a4a 0x251c32141a98a46 0x5842b3856d0546 0x1f6c0d4811f034e)) (q (w 0x1fe41b0866d0192 0x1bac376814302c6 0x21cc42188790666 0x21dc27388450f86) (w 0x21ec43880270026 0x20bc31c887f0c76 0x43c39d870f003a 0x2caa0a1c02d0492)))))) (q (q (q (q (q (w 0x14cc2ed811102d2 0xa8c2c583d5054a 0x50c2b78a69017e 0x43c387873b005a) (w 0x1f0c43988430c0a 0x21ec43880270026 0x20bc31c887f0c76 0x9941cd402d803a)) (q (w 0x4c43b89d50226 0x139c14487db0c72 0x74417863b108a 0x1f6c4718a0d017f) (w 0xb440a88790512 0x20bc31d884509ce 0x15c41424143803a 0x178c2ff84631656))) (q (q (w 0x21fc107828710fa 0x73e421887302d2 0x69c33586470471 0x4fc089839b02c2) (w 0x147c08f81cf0ff2 0x1cb402c85250a62 0x1bac3ed81430e1e 0x210c43c83330512)) (q (w 0x21dc273884510e6 0x21ec43880270026 0x20bc31c887f0c76 0x1660168815003a) (w 0x147c08f81ad0305 0xf64292885d0ece 0x29a42c583c7079a 0x1524387899f0e0a)))) (q (q (q (w 0x18042b788f30a8e 0x9c009887709ce 0x20bc31d887b10e2 0x2bc0d3413f803a) (w 0x2fc3fc811f02c6 0x23cc2ff887d041e 0x9c3e1887311c6 0x1bb402c863910fe)) (q (w 0xa243ed80130666 0xb440a813f10f2 0x20bc31d884509ce 0x15cc0b140af803a) (w 0x6a429287f90b16 0x21143e188730a3e 0x21ec009887709ce 0x92431c887f0c76))) (q (q (w 0x257c012851c817f 0xe6c2c5817b0a4a 0x1fe40b181810ae6 0x17fc43e820f0426) (w 0x47c0d5866d0a92 0x1f6c057870f017e 0xccc02c82890dda 0xb440a813f10f2)) (q (w 0x139c42287c310e6 0x21ec013801310ee 0x20bc31c887f0c76 0x1c4442e402d803a) (w 0x44c1cd82350682 0x47c29189d50652 0x21f410787f90472 0x18042ff881510f2))))) (q (q (q (q (w 0x139c42288f3021e 0x21c4013801310ee 0x20bc31c863b10f6 0x1664e78993003a) (w 0x1f6c3fc81c102c5 0x21f4144820f0dda 0x17fc40a88790666 0x23cc08780590c02)) (q (w 0x139c42287c310e6 0x18ec43d80270026 0x74417863910fe 0xf2c23c4059805a) (w 0x84c1c3895e815f 0x21f443788150d5e 0xe2c2ff86030c0a 0x118c2ec82851656))) (q (q (w 0x14740b484df004a 0x14c42c285870a3e 0xccc37580af0a4a 0x139c439884310f2) (w 0x21c4013801310ee 0x18e443f863b10f6 0x1b6c016801d105e 0x2be02c872d0e1e)) (q (w 0x18e431d814510f5 0x47c01a8098817f 0x1a0405f85250a3e 0x2bc01386010a8e) (w 0xb402c872d0e76 0x21dc273801d105e 0x9bc04c40358026 0x1c8414f810505f6)))) (q (q (q (w 0x4843b389090c46 0xd43ed81c10396 0x1494299851f023e 0x15bc2a38681017e) (w 0x1f0c43980af0c02 0x9c009887709ce 0x18e443f863b10f6 0xb40de801d105e)) (q (w 0xd602c873b0e5a 0x192c0b181870521 0x32440a85470ff2 0x1f0c43982890246) (w 0x9c43b84e7108a 0x20bc31c887f0c76 0xb401a8249003a 0x4c19986ed10f2))) (q (q (w 0x5a423485de8133 0x181415184750b0a 0x15b42ff8622815f 0x205410781c510fa) (w 0x87412d8787015e 0x58c09086430ff2 0x1bb404c87db0382 0x210c43c83330dd6)) (q (w 0x4c27387c310e6 0x21fc31d887b10e2 0x1cb400e882f0c72 0xd40a480590e76) (w 0xf1c0df4099805a 0x15bc438809311ae 0x1524382863b10f6 0xb3a057c0270c02)))))))) (q (q (q (q (q (q (q (w 0x2cac3118169030e 0x2fe0a485310bb6 0x48459584dd0bbd 0x24c05787db0382) (w 0x264300856f017e 0x4c3e188731086 0x18ec43d8871004e 0x74417863910fe)) (q (w 0x16439d872d0e1e 0x7601680350292 0xb600e86390701 0x21d401581c9051d) (w 0x2054009887709ce 0x1604016801d05a6 0x21ec31d83808027 0x5f2009c01d0026))) (q (q (w 0xe9c3fa814f003e 0x148c4ea815902ba 0x198200ec9590272 0x5e40db402d82f2) (w 0x1cb202cca45006b 0x14c4fe40998dfe 0x2fe3fa86d4815f 0x2c4a064c0531341)) (q (w 0x1c142ab410f8e3e 0x48e25484e28243 0x5dc097827b04fd 0x50e3008650827f) (w 0xeba0a2c33f09a1 0xe1c1bb414993c2 0x60e01380f882c7 0x61e0a581370371)))) (q (q (q (w 0x60a030c38300c1 0xbe413f41a7859a 0x7740ca41a985e2 0x83c094813f025e) (w 0xa240d480150402 0xa3c00ac63b02ee 0xb4c40a884510ea 0x4be0d3882f0306)) (q (w 0x88a092c1250305 0x4c092887d13f6 0x21fc09788790ade 0x20bc31d887b0c72) (w 0xac0c14125834e 0x1c8c0b08120825f 0x27ec4d685af04fe 0x15bc107820110fa))) (q (q (w 0x5443d887f10f2 0x69c417863b0c72 0x18b4009884510ea 0xa7c0c182d3102a) (w 0x60c147812f024a 0x5629b83e88027 0x18142b7812106c1 0x79c0f089b08243)) (q (w 0x12cc1e7837e824b 0x2a8c40a412f8f4a 0xafc13c8abc827f 0x3ce16980f2834f) (w 0x48a09fc027027d 0x12cc1bf412387b2 0x6ae013887107b2 0x24720d6c4c71575))))) (q (q (q (q (w 0x148a0dfc227044a 0x16320e0c1b90776 0x5a432641c587b2 0x53c3fa81088393) (w 0x8ac1b241098272 0x1fd40a841cb85c2 0x73e27485b282a3 0x25720e9c0a912bd)) (q (w 0xb4c27741d782ba 0x81e095880683ff 0x21b2104c5bf0f65 0x1384271845d079e) (w 0x87614f88d08427 0x87e19786f91171 0x2952118c295093d 0x180c312423580ba))) (q (q (w 0x17fc45b42398952 0x804162424b8c02 0x93e02f81ba849b 0x84c270845d0eed) (w 0x1ed449c87288427 0x1dca109c2130966 0x94e2fc8765079a 0x22f212cc22b0239)) (q (w 0x138c27083d908ba 0x12cc23b803684bb 0x12a41e7885e84cb 0x6da13cc4e109ca) (w 0x6e2141c16b03be 0x15a2142c12b0b2a 0x23ea143c17b070a 0x87c45942898862)))) (q (q (q (w 0x2724461421f917e 0x12a43b4428f879a 0xa4e50e82468523 0xa2214ac2ad0441) (w 0x25414942898c22 0xa4e07b85470492 0x8da03bc34d00ed 0x13f42ef42a3878e)) (q (w 0xe540c642a58a02 0xa720c6c6210c4a 0x208a0b8c2bd02e2 0x54c12342a98c0a) (w 0xaae322888e82a7 0x22d203cc0790199 0x117435b42c58c02 0x21a2163c86b10da))) (q (q (w 0x2412164c8670ade 0xb3e44187c5108e 0x1f3445288551209 0x129c252808c85b3) (w 0xb6e2548888811b 0x34216fc3c700dd 0x12ac306415382a6 0x87e10f886c85c3)) (q (w 0xce4412860f116d 0x4be097876685cb 0x1c22173c6051041 0x4140fd43098162) (w 0xf6c41141fb8c66 0xc9e00c80108617 0x11c2199c60512f5 0x17fc41243398c0a)))))) (q (q (q (q (q (w 0x113c411433f8c0a 0x102419380f88683 0x472193c6330d7a 0x11b44364353914e) (w 0x221408e43558f0a 0xd7e236882686b7 0xf3c3bb846d0ead 0xd9627084e306aa)) (q (w 0x20e21bbc76d0239 0x136440943818a4e 0xb5c26c89b0870b 0xe161c288148717) (w 0x21721afc35f0efd 0x135433342d185a2 0x12cc3da438d8e42 0xe5625987a28723))) (q (q (w 0x1ec21cbca9f0ead 0x12a41b2439d8966 0x7d408181b2874f 0x7d6136896e8367) (w 0x2421d5c227100d 0x24607580ef0852 0x4744fc86390475 0xb9e30082e681df)) (q (w 0x236459585830bbd 0x102c42f43b7931a 0x16e435543bb9026 0x32a1e4c49d0942) (w 0x961238453004a 0xe9c148866704f1 0x146c229436586ca 0x2aec1af43a7848e)))) (q (q (q (w 0x235409187768797 0xf4e05d846d0cce 0x19721eac98908a1 0xd9c22843d78206) (w 0x209a0adc03102b6 0x2a8c4134367889e 0xfee48f88ba87d3 0x138427283cd0729)) (q (w 0x100e48f886a872b 0xf5619e825507a9 0x103e10488ef0f59 0x82c19d80610731) (w 0x23fc4c481350e06 0x2754285833d04aa 0x4d628583d480c3 0x22f443686050de9))) (q (q (w 0x16fc311420b904e 0xcee201886c84ab 0xcde3978195066d 0x15ac0f980c1074d) (w 0x5ec19b80df008a 0x4f44e1800f0402 0x22f2060c20d048e 0x1a2c477413d87f6)) (q (w 0x7ce3bb89030ee6 0x59444f85ff1221 0xd4c4fc82330896 0x23cc4b043378402) (w 0x1d7a1ccc527067b 0x209c40f88230cd2 0xf562058666874f 0xd4c238860b0de9))))) (q (q (q (q (w 0x1fc21fdc2d70896 0x24441fe88f30c32 0x137a1fec3cd0a4e 0xede4958965076e) (w 0x67a201c0b111cd 0x2c422680cd083e 0x67e0de82fa819b 0x1dc43b9856f0bd5)) (q (w 0x1056227881e8827 0xef220ec44f08e1 0xef645d88b506ea 0x22c445685bf0761) (w 0x190444443b1915e 0xe541ce88fa883f 0x2caa1cac8f30db6 0x22c17d44218ade))) (q (q (w 0x1c5400744238572 0x12cc3d544298316 0xd4c1578421023a 0x1dba210c24b02ca) (w 0x4bc42e44318826 0x4be47986db0426 0x472109c5ff0895 0xf641ce443b8f56)) (q (w 0x1cb447d88fd03e6 0x6ac3d2439d91e6 0xe7422e876710f6 0x40417d41ab8bae) (w 0x5ec007439d8572 0x11064818a68887b 0x7163bb81c51179 0x24e2223c30f12e9)))) (q (q (q (w 0x113e47d88fd0966 0x115e3c9845f10f5 0x116e3ac83d90f61 0x11961e383c304a5) (w 0x11ae3bf845f1029 0x23ec47e84b308b5 0x11d62b7874888b7 0x1dfa23cc5bf1221)) (q (w 0x68400743a7874e 0xc2240c27108f7 0xc6035806f06c6 0x209c3ce85bf03e1) (w 0x1ae169877f104a 0x3220f8c4bf064d 0x35c0b840c983be 0xa5e169829682e3))) (q (q (w 0x49a193c89f1359 0x142412c4127899e 0xd8e169873684b3 0x48a246c4d31401) (w 0xb2c51041238982 0x124e4cb8a02891f 0x52028c35700a1 0xb4c198401589fe)) (q (w 0x976261825c8663 0x72a09ac4d90269 0x92c1d841cb9412 0x18626c806086af) (w 0xef21d8c05d0b3d 0x17fc1b642c5858a 0xdb62e585d30bce 0xde21d6c3cf0759))))))) (q (q (q (q (q (q (w 0x15bc51f43bd8082 0xabc1a981650876 0x62c21e44998496 0x22f416288ae887b) (w 0x7ce1ec81f28943 0x11c2252c5271395 0x204a1fdc3fb05a6 0x921d6c75f075a)) (q (w 0x15bc44b44a78ea2 0x177c23e86228973 0x96c46c89a9096a 0x247c4c68b130442) (w 0x16fc2ff82d3054e 0x177c28685ac896b 0x266451388d90992 0x12fe1f7873b0e82))) (q (q (w 0x126c24b821101c1 0xadc15a89f881c3 0x13061f386b8892f 0xcf2261c10d001d) (w 0x88a263c713119a 0x16fc2b7822389d2 0x26640a087dc899f 0x179c22e836c8283)) (q (w 0x134e09589c086db 0xd6c24c845d097d 0xc9c4d881650896 0x80444981dd0496) (w 0x3a224cc1dd0466 0x22e43bb825d07b2 0x3a644e887f117a 0x22a445381ed113d)))) (q (q (q (w 0x8cc451823302be 0x1d7c2528818897f 0x12961698823103e 0x1cb425481f31115) (w 0x137647988fb11fa 0x226c44c84791129 0x205422e881889bf 0x23f4080871289c7)) (q (w 0x9fa097c253025e 0x22720c5c1770316 0x13a404c44eb86ce 0x247c4fb40998ade) (w 0xa9c1ab433d867a 0xcbc2628812854f 0x266448d8437102e 0x11842df88ef0e5a))) (q (q (w 0x2094411881f0696 0x4a4413877f102a 0x1d7c132879c89df 0x208c40d87bb1032) (w 0xeda278c2d3104a 0xd4c259845d137a 0xd3c21d89b102ca 0xa7c15c82b5056e)) (q (w 0x1e7422e8474876f 0x208440a88231032 0x16fc4de447585a6 0x209440c879d08ba) (w 0xb4c31683b7102a 0x5dc1cd43b7853e 0x12d43c544fd856e 0x2c6442587c71136))))) (q (q (q (q (w 0x103e479872d081e 0x1b4225ac6770f25 0x13fe59982b5056e 0x1ae169806b1031) (w 0x82210fc21f10fd 0x1a343138623095a 0xcf409e42098c46 0xcf627f89f2827b)) (q (w 0xcf40f5899b060d 0x102c44541f583ea 0x240c08187ac860f 0x208a19ec8fd1632) (w 0x1e72205c87b096a 0x1d7a25ac8191632 0x1d9a27fc8191262 0x23cc36d8931072e))) (q (q (w 0xcf619e8894872f 0x11d61698475104d 0x268a280c2bf06a5 0x17fc45d45098582) (w 0x16fc46682d48a17 0xb5644d8899113a 0x2de186831b016d 0xca4534894b0a2d)) (q (w 0xc361e083c5078e 0x15bc242839f0411 0xd142df82228413 0x88e2b785270b12) (w 0x16c444383e7013d 0x21943d685bf0996 0x289c32482231162 0x82439d874312ee)))) (q (q (q (w 0x17842938358813f 0x7b2104c35302ca 0x208c410881f0b7e 0xcf20f6c2d3104a) (w 0xa9c3d64223919e 0x133c40f42a7903e 0xb4c41288231042 0x2143668514868b)) (q (w 0x201c10c811f048a 0x26345358527044e 0x128410cc29f068a 0x2c4c39d871f06ae) (w 0xa7c173834511e6 0x149c27480ec868b 0x208c410881f0b7e 0xa42076c2d3104a))) (q (q (w 0x11b458c435787b2 0xf1632d87a8873f 0x143e23683d90ead 0x11b428bc3d9046d) (w 0x20643af85bf0a4e 0x1466412881f0efe 0xbf2103c115040d 0xd4228dc2c103ba)) (q (w 0x96c23784670d7e 0x554030426384c6 0x18647f81fd026a 0x4d613681e30211) (w 0x1b6c14789cf0291 0x5261b282530776 0x52440c81ff10c1 0x208c0d688988293)))))) (q (q (q (q (q (w 0x115436241498292 0x6b613387d082ab 0xffc07086550d8d 0x7f6136820681c3) (w 0x208a0ffc52707b9 0x11741a7436589fe 0x22621ddc9b113f2 0xf7645e887b08ba)) (q (w 0x1292233c4e3104d 0x26a237c1bd03d2 0x113412383e7023e 0x13a429380b104de) (w 0x209440f88210efe 0x15dc288409b85ca 0x1e4455d84e9012a 0x27b2172c4550f2a))) (q (q (w 0x11441238329023e 0xb94252c0b104de 0x29ac23684550a4e 0x16ca172c2d3131a) (w 0x24bc271c44d07ce 0x1d6c38589d289ff 0x8dc39983d912ca 0x1f7c29385bf0bbe)) (q (w 0x1fb43f287e90fd6 0x18d431d8409163e 0x1e64080877a8a23 0xfcc11b84b308da) (w 0x11b423b812c87e7 0x4143cc877b0966 0xfcc1ec875b0206 0x1f9c29385bf0ade)))) (q (q (q (w 0x1f943f487eb0fbe 0x1fb407c87e10f6e 0x1e2a096c24b0812 0x5cc073426384c6) (w 0x159c058820d087a 0xfcc236856d0ef6 0x1fa43f182f7046e 0x3e431687df0c76)) (q (w 0x1cf410689ee81cf 0xf643ec875b128a 0x16fc07383c7079a 0x1fa43f587df0a4e) (w 0x4b420487ed0fca 0x18d431d81290a22 0x1dec194876281cf 0x1e6429281010a3a))) (q (q (w 0x3e41ec8265046e 0x4b62df87b70fc2 0x16ba04bc4b3012d 0x1b6c2738173944e) (w 0x40c3ad8931025a 0x18b42df80970f32 0x1edc3f487eb0fbe 0x2c7c3f680f90fc2)) (q (w 0x18d431d80130812 0x4043cc412d81ce 0x11b44d4877b147e 0xca41d781470d6a) (w 0x1f641f985250a3a 0x13dc3f380610ade 0x1fac2df80f90c5a 0x1863f483d90fda))))) (q (q (q (q (w 0x18ec12381330181 0x2cc21481068183 0x18406080b1016a 0xbdc178863b0eb6) (w 0x11b404b40618fbe 0x40c08287990ef6 0x1fa43f587df00c2 0x1fb407c87e10f6e)) (q (w 0x18ec073812d0812 0x14d2030c20f0c6a 0x1f94477872d144e 0x1fa43f687eb0b7e) (w 0x1f6435d87dc81cf 0xf1c1e684a30952 0x2594073823709c2 0x149c47780e78e66))) (q (q (w 0x18ec3f48b1f0fca 0x16fc07c862d0fbe 0x18d420487ed0fd6 0xcac124819e825b) (w 0x2752099c3d911d6 0x1d6c211826d0482 0x13dc3f3856f0266 0x1e6415c85bf0fc6)) (q (w 0x1edc3f487eb012e 0x67e3f680f90fc2 0x96c21a83eb08f9 0x8342614265813a) (w 0x9244cc82650ef6 0x4cc47582370db6 0x1edc3eb83d91262 0x1f7c31d87e90faa)))) (q (q (q (w 0x36c0a042658b7e 0x1dec397872d013a 0x924137898b0bc6 0x1c54132875b0846) (w 0x25c3cc82b9033e 0x1fac3ef85bf025a 0x1f843f187b70fd2 0x102458f87ed01f2)) (q (w 0x18431a863b0026 0x5062528262825b 0x3e431680e70bbd 0x1f9429387eb0b7e) (w 0x239a073c7ed0fd2 0xe740a982470116 0x1dec058826f019a 0x1f7c073845508da))) (q (q (w 0x18ec20487ed0fc6 0x22e09680610c6a 0x1f9c06087150d09 0x108c3ad81330ade) (w 0x1f7c31d87e90fc6 0x30615c87eb0b7e 0x128c25486e90fb9 0x1dec3968a07144e)) (q (w 0x304124826f0bc6 0x1edc3f080970f32 0x16fc3ef863b0fd2 0xba060c0f90fd6) (w 0x54c06884510846 0x1dec058826f019a 0x30422a846d0686 0x10243f687e30fbe))))))))) (q (q (q (q (q (q (q (q (w 0x18431a812d0116 0x3a017caab041e 0xbdc0c381a902ea 0x25c2e7406185f2) (w 0x21642e9845d0356 0x2c3df884f10b6 0x92c009820d00c2 0xbe40c382f10316)) (q (w 0xe7a045c63b05ee 0x179c2e785d3012e 0x1e0c2e584fb0b6e 0x4140578721041a) (w 0x92c17b81870116 0x18ec17882f90316 0x16fc29385168117 0x21642e785c90bd2))) (q (q (w 0x834030800b10b6 0x22c08181010e42 0x18ec17b82f9030e 0x30610680608117) (w 0x33611984bf1155 0x840de81dd03c6 0x34410680b881a3 0xbea068c24b08b6)) (q (w 0x39e27e817703de 0x17ca068c72101a1 0x2b4106800f01be 0x4b418d84bc825b) (w 0x5c24c80e8825b 0xbec0de81e3025a 0xdb412287f481d3 0x2b4074829f05de)))) (q (q (q (w 0x39c00980d1041a 0x18ec01781290116 0x25c11040d18c6a 0x16dc2e784b308ba) (w 0x174c2f385cb09f6 0xbec0c3829f041a 0x22c06881e9015e 0x18d431d8013005e)) (q (w 0x27e425f842081a3 0x3a610081bd03ba 0x108427c87c9012d 0x112c1a9843b0776) (w 0xbec15b827b092e 0x91c095820101d2 0x4a404580e701a2 0x34631a863b005e))) (q (q (w 0x80406683bb066d 0xbec0de81dd03c6 0x18ec07380d10572 0x18d4017808b0252) (w 0xd6404c82088117 0x112c4fc8353055e 0x92c29d816102d6 0xbd413682eb0316)) (q (w 0x22c04cc24904ce 0x22e01786350c76 0x229c45183d90285 0x39c119876d019a) (w 0xbe40ee81e903c6 0x83c094863b037a 0xc5c18880b6819b 0x33606682fa816f))))) (q (q (q (q (w 0x125c1a9809f055d 0x6dc24a812b0082 0x2bc0ba89ff0fea 0xad415b8187001e) (w 0x33414f82ef0572 0x83403080e70496 0x22c05b81290c76 0x18631a802f041e)) (q (w 0x22e107863b0131 0x2660ee81e30465 0x27e04c80c105f5 0x4ac3fa817d048d) (w 0x27c177827b030e 0x22c0308893109a 0x422030c02f0c6a 0x5ac29d408b8132))) (q (q (w 0x22c17a80870133 0x4e44f5801d0a06 0xbc31a863b00c2 0xb4c0f6882680c3) (w 0x117449884308117 0x22e42b781c4815f 0x192425080af0183 0x2c4c2a489650e3e)) (q (w 0x18ec057c08b1256 0xcfc01781e9037a 0x33631a801300c2 0x1c8423282d311f9) (w 0x3c056802309de 0x3341d281790362 0xbc0f4863b00fa 0x18d40948061067e)))) (q (q (q (w 0x6bc1cd80ae815b 0x7740de863b048e 0x18d419f802f03d2 0x11e2057c12900c2) (w 0x17242e782d308ba 0x2c408885b10b2 0x2bc03e80ad000e 0x4c030833f0c76)) (q (w 0x30445e40078c6a 0x149c5248412815b 0x2bc22088ac815f 0x192425080ad015f) (w 0x22c58985490e3e 0x2a6c123408b867e 0x22c1d28179035e 0x1c05b8129037a))) (q (q (w 0x7a431a80610c76 0x19245244007805e 0x47429383610eda 0x11c419389f906a6) (w 0x7a40ee81bd040a 0x18d431d800703c6 0x13c2003c061005e 0x208c23385190202)) (q (w 0xb12045c2d3104e 0x137419e81f3098a 0x4a422e812f11fa 0x263446c8b130e3e) (w 0x1c840808390815b 0x1ddc498825d0183 0x24ac4b280ad117a 0xcfc31d80130116)))))) (q (q (q (q (q (w 0x26c02c800e8117 0x2ec11b84550626 0x146429383d90b7e 0x208c40f875f104a) (w 0x4a40c3863b104e 0x7cc47e409b816e 0x1e3a056c98d11b2 0x11b417282a70202)) (q (w 0x22c31d84a1015a 0xb4c58989a90e3e 0x2ee0308635067e 0x12bc12d818105b1) (w 0x1e4c1a9852f0a5a 0x2b428a83930202 0x23f447d845b067a 0x115408f8329027a))) (q (q (w 0x80c189824708a6 0x164007817d010a 0x7f40c3863b0176 0x263453580b70252) (w 0xbec045809b05a6 0x18d419f802f000e 0x13a427140bb80c2 0x1fd402c82451172)) (q (w 0x2b422a8313001e 0x2ec45e88b3117e 0x26c1698b130e3e 0xcfc01781870c76) (w 0xbec04580b70252 0x22e31a8061000e 0x1eec41280970f39 0x12d204bc2d31036)))) (q (q (q (w 0xcfc3908097081e 0xb4c1af80968177 0x237448c83c2812f 0x115420c8085072a) (w 0x1454194845108a6 0x91404b898d14d6 0x2ec05b80bf023e 0xd9c20a83410a4e)) (q (w 0x18ec0458103020a 0x1c17d802f0346 0x2160308635067e 0xfa045c0c106fd) (w 0x19240db85890ada 0x149c1ec86e102da 0x207c3af836508e2 0xf2201fc81d1046))) (q (q (w 0xccc0bc8387092a 0xe5c1fb409785ce 0xfc169845b0202 0x22c47e40bb88ba) (w 0x209c3bb82d307b2 0x18ec00980bb117a 0xfe41ae83088117 0x1134080805d068e)) (q (w 0x11541af81b708a2 0x914238803f02da 0x4ac31d80970116 0x61c108800f0fea) (w 0xbec04282050342 0x18d40178061000e 0x2ee02381b6807f 0xf1c129805d0782))))) (q (q (q (q (w 0xb6c4a788d48183 0x5c02c81010446 0x11341d983290b72 0x23f41bf845508a2) (w 0x47c01f82d30c76 0x4ac04b808b048a 0x18417d82050fea 0x61c108800f0182)) (q (w 0xbc00380850342 0xaaa01fc6350c76 0x27e40b684950262 0x22c01f88ab104e) (w 0x1fd40958245012e 0x18ec1088205001e 0xbec017818700c2 0x18d404281a1000e))) (q (q (w 0x3c064841c807f 0x2fc0958211040a 0x61c04281a1007e 0x1e030802f000e) (w 0xfe16082bf0239 0x21616983b7103a 0x6ac05682c10a01 0x4c31d845d010a)) (q (w 0x1841f481fd067e 0x22e31a802f000e 0x3c04bc8c11041 0x1624108856d0ade) (w 0x149c1ec86e10c92 0x208c40f875f06ca 0x243a066c18705a6 0x3340c388fd0182)))) (q (q (q (w 0x684009845d00c2 0xbc00382ef0116 0x8da068c6350c76 0x149c1ec88f70c2a) (w 0xaa4302881f0ebe 0x18431d845d01a2 0x1fd2068c6350026 0x3c08e80e78256)) (q (w 0xe4410882c1057e 0xb4c30283d906fe 0x22ac45e88270eee 0x61c030863b01a2) (w 0x1c177808b0342 0x2b2045c02f0c6a 0x26c169833f0c76 0x18400382ef0116))) (q (q (w 0x1de2056c635005e 0x12cc333800f01aa 0xdfc1f280590946 0x100c3c7850f0432) (w 0x18ec056845508da 0xcfc17880b7030e 0xb4c1d5812903fa 0x1c177808b0136)) (q (w 0xd0431a802f00c2 0x2b631a80610c76 0xf641bf803f0721 0x2b445588bd0eee) (w 0xcfc0fe809b05a6 0xbbc030802f0c76 0xfe0458635000e 0x2c4123815311cd))))))) (q (q (q (q (q (q (w 0xb4c066845506be 0xbbc030802f0c76 0x22c05b800705e2 0x1a4a04dc03f0c6a) (w 0x2b613481b7092a 0x23f2066c64b04ad 0xf943c440d18666 0x34422a846d0806)) (q (w 0x30417880610136 0x2b43fa812b0c76 0xfc1088187001e 0x1c177808b016e) (w 0x1b9a04dc635005e 0x209c3bb8123019a 0x2b404d888f117a 0x18ec01f8211001e))) (q (q (w 0xbbc0c3829f00c2 0x1c04580b7005e 0xec16f403f8c6a 0x22e02981b711fa) (w 0x294c1e1805113b1 0xfea028c05b036e 0x1441ca82c1057e 0x21419f88fd078e)) (q (w 0xf1c028408588ba 0xb4c19f820b11fa 0x274410f4051904e 0x4a40298059036e) (w 0x3c05480788137 0x1e5c02884550136 0x216c41382d3153e 0x7f41d5811f010a)))) (q (q (q (w 0x61c17880610c76 0xfc017800705de 0x11d2028c6350026 0x4740db82bf02f2) (w 0xa7c31d80c900a6 0x243c169881d05de 0x68405f812b030e 0x22c487407985de)) (q (w 0x1174177818705e2 0x14c01a40858026 0x61c173890f006b 0x1e4042408b8342) (w 0xfc028808b0342 0xbc030800705de 0x3244bc40798c6a 0x1e44558211001e))) (q (q (w 0x1440d080bf0256 0x18d400382ef030e 0x129a028c03f005e 0x2cc113811d00e2) (w 0x207c10c8035001e 0x1c619f881d1046 0x18431a863b0689 0xd64488835280f3)) (q (w 0x115402d8a5302ca 0x2cc1138313094e 0xb4c03c8035001e 0x4ac0c3863b00e2) (w 0xfc02880b7017e 0xcfc017800705de 0x1841b380610c6a 0xd6c16983e480e3))))) (q (q (q (q (w 0x1bc10283c708e2 0x14c05681b70076 0x1c4108800f0192 0x14405b80bf0256) (w 0xbbc0c382f100c2 0xfc0178635000e 0x80c4948982800f 0x10942b3816f023a)) (q (w 0xd442b6856f112e 0xb542df872108b2 0x7f4094889b09be 0x1f1c42588911126) (w 0x23cc39d870f119a 0x226440c860505a6 0xee009889d0c76 0x1745188447112d))) (q (q (w 0x163c2f5876b0ade 0x28c201fc983112a 0xcbc430805d0176 0x6f43fa811f13da) (w 0xfe44a8983007e 0x27b4518832f10c1 0x2fc0db811f008e 0x260c01f805303d2)) (q (w 0x18ec44c8895109a 0x8144d6403f8026 0x84401f8051830e 0x2334449802f0076) (w 0x263453588f30e1e 0x227431d889905a6 0x1c03088190c0a 0x11540a0403b8c6a)))) (q (q (q (w 0x226c26f82d50b7e 0x23343e3884b1122 0x29ac479873b0e1e 0x18ec44c82d3131a) (w 0x2064302889d112a 0x225a01fc63500c2 0x1dac2b7805d07c6 0x1c62c785eb078e)) (q (w 0x24c1e389d70ed5 0xca42738059112e 0x1fd408f89ed0a26 0xbca038c071037a) (w 0x11c1e385590a8a 0x6dc2b7809302c2 0xd402980ad112e 0x21344c1807103d2))) (q (q (w 0x2c4c38088f30e1e 0x18ec44c898d14d6 0xfc1088051006b 0x233416986050076) (w 0x224c40c889d112a 0x18d431d80071132 0x522003c061005e 0x278c33e82510162)) (q (w 0xc741d1837b093a 0x10407585690712 0x5e40168039007a 0x254030800f087e) (w 0x77417c81bd026a 0x13dc11482ef03d2 0x1f428189ad040a 0x27ac00e8109029e)))))) (q (q (q (q (q (w 0x1c31d802f0272 0xf6c1ba402d8c6a 0x1b8432482370d16 0x272c3bb403b89ca) (w 0x2364163803b117a 0x149438183c10dbe 0x278c31f846509ca 0x2d401187210026)) (q (w 0x4d4016810d0296 0x81427b81e9037a 0x4240a78503135a 0xbc09c89eb003a) (w 0xb631a80070c76 0xee2df810f0b5d 0x206444e889b05a6 0x26b4102833f005a))) (q (q (w 0x7408484e70a06 0x18ec003813913d6 0x1e030802f0c6a 0x18ec16984ef01d9) (w 0x9bc31a824900c2 0x18ec19f813d000e 0x18d4390824900c2 0x1fd200ec00704de)) (q (w 0xbd4016c4810482 0x1c017801d0422 0x1644c2401d8c6a 0xfe09482d301da) (w 0x1cb43ca85270691 0x23cc23688cf11aa 0xcfc01f8051827a 0x16fc1518072807f)))) (q (q (q (w 0xd7c1d3804d0a4e 0x208c40f882508e2 0x56c02882d300d6 0x18ec19f803f0166) (w 0x99c1248061005e 0x9b413782f705ea 0x7631a801d000e 0x1c17a802d005d)) (q (w 0x74108801d0c6a 0x47c02d821e803b 0x4840b081b5036e 0xb4c45988b909d2) (w 0x28c19d402d917e 0x6dc2b5805b06d6 0x24c43bb802d02de 0x1b6c09480130e42))) (q (q (w 0x1814495897111e6 0x242016c8b305a6 0xfe007804b01b2 0xe4401f80b3137d) (w 0x24c422a83d306fe 0xbac17b877707b2 0x27e431d88bd10b6 0x9bc3cb826d04ce)) (q (w 0xb4c47986db000e 0x18d403088270c0a 0xb4c02d820a807f 0x64c018404b904e) (w 0xf944474031836e 0x32c1aa8401079a 0x2cc018805b0096 0xb401f80c90bce))))) (q (q (q (q (w 0xbdc17a8249005e 0x9bc136826713f2 0xb4c31d88bd000e 0x18d400e8061104e) (w 0x21b41e68126805b 0x24c43bb803100b6 0x23cc49586db12e2 0xc645980130e42)) (q (w 0xbd424080ad0555 0xb4c302803110b6 0x18ec45e826713f2 0xbd417b826f04da) (w 0x74413802d0422 0x1c31a8061005e 0x1c8430288fc803b 0x1154068402d85a6))) (q (q (w 0xb4061845107fe 0x7c00280210e96 0xe9c169805f04a6 0xbd409b81b900ae) (w 0x924030801d005e 0x1c13786350c76 0x5bc10884f6800b 0xbd409c81b5010e)) (q (w 0x9b4017800503ee 0x7631a863b000e 0x14941be872111d1 0x7c12989e30b72) (w 0x74240805700be 0x6e43fa826f0492 0x6d4043816f09ee 0x140fb82f50272)))) (q (q (q (w 0x18ec003826d005e 0xcd44f1401d8c6a 0x15c02f801f04a6 0x286438782110902) (w 0x22f445c856f0aae 0x5bc17384f7003a 0x6d4273808702c2 0x4e40fb87f50372)) (q (w 0x184017863b000a 0x1c136863505ea 0x8437981b8800b 0x11541088035026e) (w 0x23341cc82d5098e 0xbd4124802f112a 0x18ec44c800704de 0x20641698605113a))) (q (q (w 0x7631a8061000a 0x5840b78121112d 0x4e40fb81b509ce 0x226440c834f003a) (w 0x99c17a826d000a 0x18ec0178061000e 0x3e44f480058c6a 0x1431e8634800f)) (q (w 0xb4c166880c803b 0x2342016c0050043 0x76c0b4823d0c9a 0x2c43f7402f91f6) (w 0x12a458782388063 0x14c024806e806b 0x8344c0403f81fe 0x12e106800e8093)))))))) (q (q (q (q (q (w 0x4fa026c0b103a5 0x14622a845d089a 0x13603d804d0f05 0x16604a80b10795) (w 0x25405883d506bd 0xc6018878280b7 0x121a030c0b7001d 0x24ac20388fb02aa)) (q (w 0x1be0b1863480d7 0x123a038c62d01f1 0x26aa039c2cb0c9e 0x1e613e831f0832) (w 0x5ec14e841b0499 0x1e7c22e865680f7 0x1f6166883f105e 0x1384000832d0119))) (q (q (w 0x246c05280a10992 0x20e441f882f08ba 0x2c0c41488350f7a 0x27ec2d7400192ca) (w 0x21643e898d144a 0xfbc27487250d05 0x20fc417883b0002 0xb3410a40019072)) (q (w 0x27ec2b68b2c810f 0x21d409287f5131e 0xb34043845d0026 0x1435e82010002) (w 0x61078033003a 0x47435e81e7036d 0x291420d82010a0e 0x14000817b0ace)))) (q (q (q (w 0x61078129003a 0x400289271061 0xce02389428003 0x156c0d2821d0539) (w 0xf04194836b0df2 0x13a458987010786 0x71c1498072810f 0x289427484fe80e7)) (q (w 0x632045c455131a 0x214c16d837f0b7e 0x1cec2c0808b1142 0x22e234846311e6) (w 0x12a427081730db5 0xca408f890c811b 0x16bc22882470e46 0x11b43c080ab0162))) (q (q (w 0x13a42df808d08aa 0xb3441c883f1076 0x24e0298064811b 0x27fc11a81e10239) (w 0x9f418f8325068e 0x1154497844d08a2 0x74002808d042a 0x5d410080010012)) (q (w 0x6dc35e408d800e 0x29140bd8635074a 0x83c002808d0252 0x138c4bf80ca811b) (w 0x223442f848d012a 0xce01980868137 0x13a404d805507c2 0x2400e807b083e))))) (q (q (w 0x2634512888d0252 0xb3444380730ed2 0xca03dc0051062 0x23f404d83c700aa) (w 0x74444808b09d2 0x2634512888d0012 0x20c416680730ed2 0x40468887000a)) (q (w 0x15b414f82548067 0xcc0bd85670e2a 0x4479873b00f6 0x4a40028831059a) (w 0xc08d111a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1520416683449395311792722080167397087569766436904465317935),(2,1117014766332076126),(3,1117014765660913758),(8,1153053458955616302),(9,17248731222),(10,277331515939561726010775109666),(11,14631010397),(12,16174817343),(14,1117024663882883166),(16,12886425663),(18,569519521387309359251695526038),(19,95),(20,84629271881429188815798289),(21,1491007),(22,9150584961944076927039),(23,11145065153953239861765098657349729549110709911586),(24,549710363957679060771939205144),(26,4280081525947625046076),(27,12987016787981905682449),(29,4501550552768538460222),(31,62870636662090919568351371),(36,7084391998049362165824),(37,873801144329126022),(38,55314075418151553732362264),(39,1067447679351627914),(40,67103131458874879391834201),(44,614083246111365939839506301017),(45,614084153875655335481233383513),(48,74961592138850270870323334),(50,1085463728873414798),(51,68915671624569631903293594),(52,101167352037439),(53,4503227291566783225637922667192382),(54,62871780364736984255660168),(55,8671005664618273529995),(56,1007710),(58,4501428942933745877054),(59,56831352556529929865878990329846833225),(60,40213812376413816872465835262756405382),(62,599227663629725788085324308543),(63,77682376299340427330666638),(66,599227661047023979134444027966),(70,22655840266533793335760609980074348492591507161179),(71,105565801291932),(72,465519862336850895076083253388),(73,1085463728873414795),(75,71333486338788292274503738),(76,6899915550115562381485),(79,5213143827436416973661311073706159),(83,10134208571),(85,12416393279),(87,7464521016093318296859127545864240),(99,17181663447),(101,69521425950599287017750662),(103,4908704644288060622740853376081983),(112,5030639288877207108954323082993820),(113,8043694750228364476572),(115,824255500577480843),(119,7121271973750913695864),(121,483350),(126,1121530462130938039),(132,8523269561548874842287),(136,14905419600110310195234),(144,4169446099700865785898),(145,1585329197751689233),(148,16242229475),(159,14362820694),(162,8523413693231168536719),(163,3579064710502269050897),(165,101167351849095),(167,1040432681274695830),(168,7158165463547868733606),(175,136355684065397),(177,9482684926257677164683),(178,9150675030637351862389),(184,102815948316811),(190,106662762463366),(193,62),(194,1153058407831904440),(195,828762948562706567),(199,846779546028163211),(200,1062978719843836079),(202,124806650757288),(208,16644989123),(211,1153027619626918041),(214,9445602261084834889885),(217,1121502421430018193),(223,132504104640687),(224,69823805015482679726301350),(228,16617317571321613030425485889291804706),(229,77380440023888041193439399),(231,13651140116928707485778),(232,7674777890850203615367),(234,824254950485901447),(235,1040455771153162409),(236,851276548451647627),(248,1826990),(250,633898145016013947908561551406),(251,74962256293718160435437736),(252,134706416476340),(253,8892335052360128864401),(255,36574175493948582008651855),(259,8929061902373466005673),(265,1089970077414260859),(266,53332421574718),(267,69823878640316744065187990),(272,4464630031478080127036),(279,15680281960638107435050),(280,599229478014840648822615654546),(281,1026923531660001448),(283,36574286156395327020269648),(285,140752857792632),(287,77380440023883642274513076),(293,16242262139),(295,932341341542989959),(297,1080977169931051089),(300,16443080872),(304,11806461178467314008089),(313,36574286124868480227016760),(316,106393515834298360599871505),(317,1026926830597660840),(318,1089990970819895442),(319,7158183480145401471146),(320,810742502202212376),(321,842269349196734606),(322,824254950418858126),(323,1062978718568767627),(324,29319919527921814218457147),(327,4169432588352093806640),(328,981863890114289680),(330,36574249217868432602021917),(331,172631513325610),(338,206716307021912),(343,1053941280395296874),(345,846779546028318867),(356,1080992567254687822),(359,539769061058762446553242501160),(360,1004415972641783886),(363,927840490828922958),(365,1053962166686457949),(368,12765628837499559862301),(371,15704998011),(372,9445602263284059594925),(374,1974465),(384,9445818439364976763049),(387,1080983764853022742),(389,911196411325873973292039536657),(390,36890275841990068276194455848657223718),(394,1089990970954113170),(396,1562816148625178706),(400,1153058409174188184),(408,549490835612721194),(409,14631256187),(412,837768498281513083),(415,16241868923),(421,963872585039691799),(423,98967590600800),(425,1080962878159519856),(427,8043428996612623147089),(428,1035926881885814886),(429,981883686357368922),(431,9150422813660022513722),(432,28454928443),(433,227056869425211),(439,67076518019131),(442,1090003059340124272),(443,810742502202146832),(444,4908892835657731691631724427624587),(445,1117024664621220008),(447,4501442454832206708798),(448,8486367031562886520896),(450,1004404977257005114),(452,131957301805228),(453,8228058599376661692494),(454,9150589446846235230297),(461,1080993118353195178),(464,32342344752912631104512017),(466,1157554312018534570),(470,827006212785181544134029688890),(472,9482711935208104616075),(476,1860053724031631442),(477,9150548929847785488473),(478,4908892835657731624059587538313355),(482,1116978479696125980),(488,9445602263833815408809),(491,1153027619090047121),(493,13577312602188029493265),(494,1117024663345430617),(495,508960090113040458),(506,15705358563),(510,2474753587290965724041395405709374),(516,770095),(517,8855401027965624909918),(518,100616656593031),(520,1116998273120706712),(523,1067480117562171565),(531,134706416558269),(533,2454431560583041301546289728946210),(535,77380403125894095123636397),(540,1914157942321053744),(543,1058442130840731787),(546,1080992019110232231),(549,1089970077414260850),(551,510078449605753429511765688382),(555,8855401009271242760281),(563,1117010367815032890),(565,7896044216647773003834),(567,39881505305657392817016184598625452095),(568,837768498281513018),(569,549492487027884094),(573,1117026308049682566),(574,299615645683329272013247643682),(578,1711429987989159996),(584,105565599940671),(585,77380403125894095123644584),(586,7158129430352400441490),(592,111834788989416825522274416),(602,56220806545722091495735354),(603,12886392895),(604,128650444644448),(608,8191345281054136311891),(613,1558304301049831453),(614,190221619183645),(615,4464630041924447559740),(616,8523413693231168536710),(617,8670811988390934077609),(629,16644522104),(630,3579064714900986707990),(633,8412557569709665771688),(634,4501442453732628037714),(635,16242262243),(637,80273610948643),(644,9445602256686251507869),(645,133057014095984),(653,9445602261634188157085),(661,58035339234529919429312576),(676,233104653140030),(682,864790096045736000),(686,3547417),(687,3579091739247462924305),(703,3318037),(715,3318099),(718,72844938756707061037490322),(736,8486466149785069477952),(741,1089951383434608754),(742,1441218405574623285),(743,1080944184179867760),(744,101716571013289),(745,702641815480746012),(746,842269349196808334),(757,13577348635934797389872),(758,9482747978299311702166),(774,1558304301117038671),(792,129205301256267),(802,745531),(804,3481969),(805,3547451),(806,122105197422654854925770786),(817,235303676420161),(830,119857237205085),(837,1089950282781990928),(839,36574286124867380446748728),(850,792729752825897095),(852,36574249204342790111494173),(860,8191345281055680061597),(868,3039579),(871,999917328870269063),(872,810743601982406702),(881,1085463729074946190),(887,8633913992245169733770),(890,36876406899307694994874430),(891,36876517579772137520693308),(892,34760565381074805980643366),(897,1117024664621293736),(898,3481963),(899,1121523865061171383),(912,136353804386393),(915,51681409065008),(927,1121502422705299632),(935,9445602261084432310432),(938,175926223003696),(976,36876517660839129970786366),(1001,9445854496201421283509),(1018,96768768655499),(1060,981864992377716826),(1064,9445854489604351516841),(1120,1062978716488294539),(1121,1585329197751697487),(1124,34155954870290006558760982),(1129,6308765718),(1132,3449209),(1136,9445777918512933830745),(1142,193520556769360),(1144,106662762504330),(1145,227057339187262),(1149,4501442454832206774334),(1150,4501442454831938273342),(1157,3481959),(1159,1094481374360977542),(1162,15839617219),(1165,12618090910408166268950),(1166,1085473625686343855),(1168,106663030898822),(1172,828762948495417479),(1173,235303676395582),(1176,12987016787982040104977),(1178,128657491705979),(1181,9445602263833748349104),(1190,16712081630),(1193,1153027619828441264),(1199,963850593868234838),(1201,1711434386572542012),(1202,3514721),(1204,999917328065019987),(1208,3514703),(1211,3383643),(1214,707150362641645626),(1216,864771402066083904),(1218,837749804301860922),(1221,7121276478999942758446),(1222,230905629884478),(1224,633900564749477784462659281046),(1227,140753663467696),(1228,3383639),(1235,2892119),(1236,3416445),(1238,1026926829993599151),(1244,932347938948300939),(1245,846779546028261515),(1246,4280081522647210885149),(1250,1062978718233223343),(1253,34155991763781452579602449),(1254,633900564749477784462659281063),(1255,3383631),(1262,1044962119425318983),(1263,1026926830597578927),(1265,1044962120432017583),(1266,4243174511056458743837),(1268,12886327359),(1269,15503745190),(1276,1116991675178483832),(1279,932347939015483531),(1282,869295345141883022),(1284,140754200338616),(1291,131955691233424),(1292,3383659),(1298,3449203),(1299,3383667),(1303,1612380482732572742),(1309,1693419988063027256),(1312,129207784136843),(1314,129207784038539),(1321,103915594293390),(1325,122060489121946),(1327,77379812681440755834552384),(1333,3449191),(1334,999913480378343563),(1340,13872496542762007986201),(1361,770107),(1365,12483674206),(1370,1630365194696540234),(1378,299615645461932319830211756057),(1409,3514711),(1420,4501442454831938125853),(1433,102266259095598)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1908709 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xce3d380170529 0x291431a83a5036d 0xb3401d84e91112 0x223400087dd02ea) (w 0x221c00288310252 0x182000c20f011a 0x13a4042403b841a 0x14166804880ab)) (q (w 0xc3c00740498002 0x1ce10681770ad6 0x21dc43e805510f1 0x12402ac21508ba) (w 0x1c000812900e6 0x12610780010076 0x124000820d1091 0x401680f88003))) (q (q (w 0x12603c80ca8003 0x39a035c4a900d5 0xb74347407983ce 0x20942df84a9006a) (w 0x85401ac2d3101a 0x188c0c4842a80f7 0xa8439385cd0bbe 0x1cb434c84af0b7e)) (q (w 0x23ec1c988f30e76 0x20c4042c2d311fa 0x221c3e28847000a 0x4fc22e888d102e) (w 0x22e09581b4810f 0x15e4217408d83ce 0xbc2cb80768137 0x12bc2e681c30c9a)))) (q (q (q (w 0x117447e88fb0e4e 0x24ac58188f30d32 0x220c423802f85a6 0x1de2d588170f8a) (w 0x10ac167834d0a29 0x1da2050c7c5108e 0x47c05081cd007e 0xfe0de83c70fea)) (q (w 0x1e2401f82111091 0x1734171826104be 0x29ac00b84b1095e 0x23ec47e87270d32) (w 0xa8416988f3131a 0x4fc22e80771666 0x5e40b88871062 0x12a000c0710001))) (q (q (w 0x584117403f831e 0xdac2d6808d0e46 0xaec24e83e70aaa 0x1e7c25186b9057a) (w 0xfc14f89bd0dee 0x20ec2748a5b13d2 0x128c2604077907e 0x2c6447d87a10f3e)) (q (w 0x20ec27480770143 0x1441f8839003a 0x1cc1c3837880ef 0x14342194073841a) (w 0x2c0c35c85df07ce 0x2843cf84a30e5a 0x2c6447d88f31256 0x16fc417807313d2))))) (q (q (q (q (w 0x58c01d4073907e 0x403b8073018e 0x20fc2df88390252 0x28bc1234073800a) (w 0x1e8439180ab1216 0x20e441d84e90b5a 0xf9c200898100de 0x2c4228844d0652)) (q (w 0x1174236882f0f02 0x20fc2df807308aa 0x3e41668001000a 0x1ce2df86f680df) (w 0x207c3aa85cd0391 0x1c9c1d640778f96 0xe0c03281b7037a 0x11e1b58041008e))) (q (q (w 0xb607c806f0059 0x4fc19780770b81 0xbc4094065860a 0x1be182882d0f82) (w 0x26044c284fb005d 0xd34032806f0706 0x2c0c1528433060a 0x23ec47e86990e5a)) (q (w 0x117424188f31256 0xbe2488b33027e 0x11c032c5c11059 0x2c0c219800f0706) (w 0x8452d892b12e2 0x1400e820f027e 0x83c09f845d005e 0x12741f3840507fe)))) (q (q (q (w 0xb42d580050936 0x164226402f8002 0x115422e813f07fe 0x4016820f11f6) (w 0x82000c02f0946 0xb40008005041e 0x1f4418400180e2 0xdc4215402d859a)) (q (w 0x86c2ef82b107da 0x16fc4b184f50912 0x20c441d85550f3e 0x20a43de8839107e) (w 0x26a436d89770496 0x138436f88d90dba 0x13844b286630cfa 0x35c03c859d0cfa))) (q (q (w 0x1400580090086 0x74003824b0002 0x2124067895e805f 0x11c069802c808f) (w 0x22344be8032808f 0x92c02380551062 0x2040304033851a 0x4002802f0066)) (q (w 0x1e9401689e4805f 0xb622e882f10fa 0xf143c082cd0d51 0x113405887890f2a) (w 0x35c24a81bd005a 0x1400580090086 0x11b422a80070002 0x134226400b805e)))))) (q (q (q (q (q (w 0x4002800b0066 0xbc236845d08aa 0x1e42ce82328017 0x9f401883250086) (w 0x2c1888083062a 0x4017845d08da 0x21a005c01d000e 0x2c125800500f6)) (q (w 0xb4c01a8816805b 0xec4024809501ee 0x2c002802d0c6a 0x7400080070012) (w 0xec402d8048805b 0xb422e813f0c6a 0x7400380010012 0x2c03d40078016))) (q (q (w 0x21440b402d800a 0x211c3e28887111a 0x14016824b1062 0x20c028402d8016) (w 0x11b409f8031009a 0x2c003802d08ba 0xb3411040078002 0x172c4c082ad0966)) (q (w 0x36c06e80df0ba6 0xb6259879e8017 0xcc40b38b190f5d 0x12d447d802d0542) (w 0x113c1e38a6c805b 0xb4599809311fa 0xb602180d90042 0x2c017c02101f1)))) (q (q (q (w 0x1e0008005000e 0x3e2005ca410075 0x2904002800b008e 0x2e0008129000e) (w 0x12cc2ff845d00e5 0x172c4c0895f055a 0x36c06e85d300c2 0x40028a410016)) (q (w 0x1401780070252 0x852005c20f000f 0x5c09f845d0042 0x2c49a8007000a) (w 0xbe0058aaa802f 0xf1c1488a6d04f1 0x23cc47e88fb0db6 0x1c9c40b4031926a))) (q (q (w 0x1402d806b1062 0x6dc0de80210062 0x18401e80430126 0xbc00b89350002) (w 0x204002800b003a 0x37c23d400b8002 0x2604150836e802f 0x4c22e802d130a)) (q (w 0x5c1738635000a 0x2c00380010102 0x3640704013803a 0x20400b801300c2) (w 0x1c00083f50016 0xf4021807e8017 0x18d40d08921008a 0x4003800b005e))))) (q (q (q (q (w 0x55c2794001803a 0x29a003c1b90376 0x9c551400b804e 0x7c00d84508027) (w 0x7601380fa802f 0x8618e831f0975 0x1022016c0270abd 0x12e444c402f804e)) (q (w 0xce01384e08063 0x1a9201ac3730059 0x9c555403b8276 0x219c16485568087) (w 0x1260178010808f 0x234a026c02700e9 0x149c1474051804e 0x16601383ae80ab))) (q (q (w 0x9ca002c0270009 0x9c07a405b804e 0x1ae013893080c3 0x10da037c0270911) (w 0x9c21a4071804e 0x1de013848a80eb 0x2b1203dc02713c9 0x9c4c6407d804e)) (q (w 0x20e013854880ff 0x23f2042c02706c5 0x9c37c4087804e 0x28601382368127) (w 0x2cca051c02706fd 0x9c4e540a5804e 0x2b60138360814f 0xa22059c0270241)))) (q (q (q (w 0x9c1fe40b7804e 0x2fe013840a8177 0x1ca060c02703e9 0x9c0004073804e) (w 0x30e01386f48003 0x91a013c02708dd 0x31e119812b0ba2 0x18cc12c87d30239)) (q (w 0x21440ac87f48193 0x32631980c90256 0x914007801b0375 0x6c0ea40cb841a) (w 0x33e0ec89ba819b 0x15aa068c09d00c1 0x16206ac17701c6 0x17da02cc6db139e))) (q (q (w 0x13da06cc26b0456 0xec0da84d102de 0x134c27b403b83be 0x1044119815703ae) (w 0x158c27b40db829e 0x2e206ec3bf0a46 0x23b2070c0030012 0x37202cc3cd00b2)) (q (w 0x1e0206ec1b1035e 0x12a068c0ab01a2 0x39e41580e3826e 0x12dc4f482d3101a) (w 0x105c107812881d3 0x5dc4e280c70ad6 0x20dc1b583731076 0x24402785a281d7))))))) (q (q (q (q (q (q (w 0x15c1ef810b107a 0x474003815d02ae 0x3c14d82010532 0x5d4074820d048e) (w 0x20344158837018e 0x18cc25b89e905a6 0x16741ef883c809f 0x5ac15e80670566)) (q (w 0x20dc075804f0226 0x27a4169880d1056 0x4dc127404f896e 0x5c415e82b3001e) (w 0x17c003409182d6 0x834123800f0402 0x8042aa405f82ea 0x31c02f80ed8256))) (q (q (w 0x203441588370122 0x24625b89e905a6 0x27a416980ed1019 0xe0405340ed896e) (w 0x1e40ac883d13c6 0x21043b0855508da 0x26ec0648053044e 0x2c40de89810f02)) (q (w 0x6d400d84430892 0x27a441b80c70376 0x203425b80ed041a 0x13c3cf407985a6) (w 0x21043b0846d0742 0x103413a80570f02 0x80408e8247000e 0x5d4007883b016a)))) (q (q (q (w 0x3b4106807902ee 0xb4c406882b106e 0x136441684b713d2 0x3ac254802c809f) (w 0x260402b80b50ec2 0x12dc10680cf0376 0x13c0b584d9105a 0x1e6169880d13d2)) (q (w 0x1d84076c0530505 0x5c43cf84ab005a 0xb4c40680eb01d2 0x136441684b713d2) (w 0x1e41228079009e 0x91425b402d896e 0x1b6c27483b8809f 0x20fc01b883b07de))) (q (q (w 0x20f41078761050e 0x31c37182830332 0x20dc0ba805d13fe 0x27a4169880d0c5a) (w 0x12ac016882f096e 0x13c02580910f3e 0x20ac09b81391072 0x12dc4f482d3101a)) (q (w 0x20cc418802d09b6 0x93c02e800e8097 0x83402f8201000e 0x269c035404f848e) (w 0x117c41e876100ea 0x1e040f381e507de 0x24a40a8883f0a56 0x5f410782010196))))) (q (q (q (q (w 0xb4c406882b0486 0xb441784b713d2 0x12dc0278831012a 0x20ac169880d13d2) (w 0x136c02589b9106e 0xb4c4068831005a 0x182016c83313d2 0xa14119404b812a)) (q (w 0x20dc0dd816b0096 0x12dc4f482d3101a 0x12dc0688246809f 0x17e01684d5105e) (w 0x20ac0b580cf0195 0x12dc4f482d3101a 0xca44f185c080d7 0x1174064884080f3))) (q (q (w 0x56403c84ed08aa 0x89c3b0811d079e 0x8344c089bb00a6 0xb4c4068837036a) (w 0x20bc41984b713d2 0x25426b882d09aa 0x17c027801b00d6 0xf1c52f4053805a)) (q (w 0x57403c84ed00b2 0x1e04112845f023a 0x6c400781510152 0x6c035805302ea) (w 0x20dc027805f012a 0x27a4169880d1056 0x20bc4198633096e 0xb426b882d09aa)))) (q (q (q (w 0x1d8407689808037 0x20dc0a3820d0466 0x20b441982d3101a 0x4e4032812b026e) (w 0x135425b89e90036 0x127a027c02d09ae 0x83c213804103f2 0x37c12c803f0baa)) (q (w 0x8342fb89810456 0x11743c088410156 0x2034415845508be 0x20bc419863305a6) (w 0x4ac09b802d09aa 0x13c25b89e90036 0xb606680b88037 0x12dc4f4812b00d1))) (q (q (w 0xfbc012882e809f 0x1b2403b405387ce 0x13a41b980530b66 0x114418856b1076) (w 0xea400d862d01be 0x12c0a781291072 0xb4c4068175107e 0x132a02fc4b713d2)) (q (w 0x6c31680530632 0x53c41c84e90752 0x2102029c4b713d2 0x12144b1883d129a) (w 0xa7c00d849d0946 0x8cc0ce88c11076 0xc415803f011e 0x12dc0ba8067107e)))))) (q (q (q (q (q (w 0xb4c406804f106e 0x1b8c41e406593d2 0x1941b58041156a 0x1c8c51387050e76) (w 0x674460883b09d2 0x20ac01f808f0466 0x20dc0ba80670006 0x20e4169880d009e)) (q (w 0x20fc25b89e9029e 0x941de8a5280cb 0x20c403285b307ce 0x230441d84e900a6) (w 0xfc3cf808f033a 0x18b4415805f00ce 0x2400183a90036 0x12c119814f1072))) (q (q (w 0x12dc4f48175107e 0xb4c406804f106e 0x12dc169880d041e 0x39c12384b68013) (w 0x27a4169880d0012 0x8ca004c04b096e 0x20dc09b824f02d6 0x12dc004882d009e)) (q (w 0x96169880d13d2 0x5f2000c0011065 0x6ea012c82b004a 0x940ba805d048a) (w 0x12dc4f482d3101a 0xc32012c009105a 0x159c022883b09d2 0x1b8c0cc85d5107a)))) (q (q (q (w 0x83c41f81290466 0x1740de81bb023e 0x203441b817513fe 0x20b4027801b05a6) (w 0x940a788390012 0x91a004c4b713d2 0x94004804581c6 0x27a4169880d1056)) (q (w 0x960688009896e 0x1c2f6801f13c5 0x28ea027c0db0c6a 0x1a029c0090492) (w 0x12dc00482010482 0x20dc169880d13d2 0x6c2f78634800f 0x73c41d405f8012))) (q (q (w 0x55c39684d3144e 0x17c420828b00a6 0x5c367845507ce 0x20e4012882f000e) (w 0x904007883f009e 0x20dc1078201041a 0xb4c406862d1056 0x2ac00d84b713d2)) (q (w 0x36c00040078012 0x12dc169880d106e 0x1c4f480030036 0x600480ab1082) (w 0x19c120808f0fe9 0x9d4001882b007e 0x27a40ba820f0002 0xf441b84b70012))))) (q (q (q (q (w 0x6169880d000e 0x2425b82410375 0xb4c406800702ea 0x6025800113d2) (w 0x132003c9a700e1 0x2004c60907de 0x5e0c18001859a 0x6e230809d00e9)) (q (w 0x5a012c9ad0371 0xd2c0304017856e 0x18cc13683d0809f 0x18cc174823300a7) (w 0x4ac3fa806280bf 0x77413f4061940a 0x246a032c16b056e 0x19e22f88ed134e))) (q (q (w 0x8ca034c20d0b9d 0x5e00b812b114e 0x5c09b8857007d 0xca44b4887a80d7) (w 0x12b40498009009a 0x222c06a87b1116a 0x2042e780df01ae 0x4dc03588af023e)) (q (w 0x142c09c81291176 0x173a004c017041e 0x1ea026c0d301ae 0x17c13f883d037a) (w 0x1ec445388570012 0x9040b5820f1176 0x5c09b806b009a 0x2609588a70466)))) (q (q (q (w 0x17c04f81cb0009 0x24000820f0482 0x229c42b8139002e 0xd4a00bc2470013) (w 0x8b40da85d1032e 0x5e00b81750012 0x215c0dd803d007d 0x240ba80170006)) (q (w 0x9b415b83528007 0x215c0228001045a 0x19408e40038006 0x26b439f800500a6) (w 0x215c00180010402 0x72001c183114e 0x14441e40098002 0x80412281b5135a))) (q (q (w 0x5e0018095114e 0x23c2004c9ad0011 0xfe001885702ea 0x229c0dc82010011) (w 0x5c01f8003012a 0xc09b80688007 0x17ea001c01702ea 0x18e40024009847e)) (q (w 0xc42f540058c66 0xc60098818802f 0x18cc17481dd0131 0x1161978058807f) (w 0x22026c4571131 0x72a004c2750a86 0x9d40048247042e 0x12c100820f023a)))))))) (q (q (q (q (q (q (q (w 0x282413b83208013 0xbc17680108097 0x221201fc03f0c66 0x1c6426a89650246) (w 0x149c050858f0776 0xddc0fb83d9113e 0x140c455815f1126 0x17c0f481e30006)) (q (w 0x804107802f0022 0x18cc17e81bd007e 0x7ac01786d08023 0x18cc17e80110602) (w 0x9ea008c03f0402 0x7c40f5808d132e 0xaba028c2990c66 0x7dc1cd889f099e))) (q (q (w 0x474225819501de 0x17c0f1808a80bf 0x124100820f0006 0x4414f829900a2) (w 0x228a001c03f0c66 0x289c2d784e90322 0x227c4c585e30e5a 0x141c28f802f08da)) (q (w 0x27e40b282810a0a 0x112c0ca8213069e 0x904137826d023a 0x80410780030492) (w 0x8ec0044003807e 0xfc00185d704e2 0x7ac4cb40038c66 0x9b40a840098c66)))) (q (q (q (w 0x5fa008c1e30256 0x1fd40da8151122a 0xbe0f1812b04da 0xfe2f580850e1d) (w 0x204a024c2530145 0x207c411835f03fe 0x17e00184ea80a3 0x11cc1e6845d0715)) (q (w 0x12a41a980658146 0x142423880c105a6 0x294319874f035a 0x542034c4830666) (w 0x4ac13682070342 0x194453406b83c6 0xb4c254811d0012 0x120c199806b08e2))) (q (q (w 0xbf40f4804880cb 0x18cc26c81bf044e 0x277440f404984ce 0xf6c292852700b2) (w 0xfbc102882480e3 0x208c03883850036 0x24743bf875f037a 0xafc0d3810305fa)) (q (w 0x194133863300d2 0x1b8432486db1332 0x17c00984a90066 0x52038c003014a) (w 0x5341c7847d0c1a 0x177c31082b1070a 0x1cc1f783ed00b6 0x1bc10288250b7e))))) (q (q (q (q (w 0xccc038879d099a 0x203c032821b0906 0x26a436d89770f76 0xcc36f88d90dba) (w 0x29402f80130952 0x6f402a40158006 0x53c41182fd103e 0x1240588019044e)) (q (w 0x11741af8467070a 0x99c00984a9002a 0x120c199863300ca 0x5600180a500be) (w 0x1d7c0318035012d 0xbf4082819d14a6 0x9bc49484d90606 0x11741af8467070a))) (q (q (w 0x12a40ee805f0c66 0x25c03140498006 0x4140ce8a5305c2 0x146c18182fd0f3a) (w 0x774319826f1252 0x15640a84d9070a 0xb8403786311041 0x18cc28d82fd0f3a)) (q (w 0x14202dc38503ba 0x15a42b684170af2 0x1bc410836b02de 0x1f4411405185c2) (w 0x6d409c881f0136 0xf3c01a882102de 0x1443ce83d70ebe 0x1543bf805b0492)))) (q (q (q (w 0x18cc40a838509b2 0x15fc044403583ba 0x17142e383f10222 0x29e400d8029017a) (w 0x9243af877f0696 0x1a428d83d70202 0x206c0c0863301ca 0x2664373855d0f76)) (q (w 0xd421686df11b2 0x12a401986db12ee 0x6e05284830666 0x243a014c42d009d) (w 0x24a417e8a5300ba 0xfbc412802904de 0x136c00d879d099a 0x10b440881dd0c66))) (q (q (w 0xcc36d8977006a 0xccc00a84a90092 0xc052805f0906 0x4c40b401b8c8a) (w 0x119c02288228053 0x4c40f88151026 0x18cc17e819d0926 0x135c0ee800300d6)) (q (w 0x1c019401389aa 0x2054409834b065e 0xb9c2394007903e 0x4a01ac1b502de) (w 0x77422e80350482 0xb4c001805f0052 0x1d9c13781fa806b 0xf341e7838d07ba)))))) (q (q (q (q (q (w 0xb4430280a308e6 0x135426b82d3006a 0x4a01ac0030052 0xd4233800704de) (w 0xc01484d509ae 0x11c02c80be800f 0x149429085a30652 0x1b7c50c88d90bca)) (q (w 0xb9c1c680330db6 0x5bc124826f09ce 0x6d40a8814502c2 0x105c09c89eb004a) (w 0xa426b84d5000e 0x46408b805f0c66 0x94a003c00303ba 0x1b7c47683c70b4e))) (q (q (w 0x278c29285e511b2 0x9243198057003e 0x4e09c89eb02a2 0x19f426a82110075) (w 0x4c007806307ae 0x7744f587f5082e 0x46409c80250c66 0x2cc4454013822e)) (q (w 0x205c16d85a709ce 0x4c26b83b50382 0x46401284170c66 0x6d40b78161022e) (w 0x7740a8826f071a 0x1dfa009c13913d6 0x924137825300fa 0x6428d83d71046)))) (q (q (q (w 0x4c26b879d103e 0x6c00388170966 0x68c001863300be 0x204a003c18305a6) (w 0x6141b4875f00da 0x259422280371186 0x189422a87450e0e 0x273441185bd137a)) (q (w 0x66c3ce80190966 0x146c0848151053e 0x204400382710e7e 0x18cc0c182d30c5a) (w 0xc01881dd0006 0x4e0798818800f 0xc0178227069d 0x5c44e4019800e))) (q (q (w 0x91c0d781cb0736 0x4a405686490016 0x81444c8633112a 0x2c0a74017837a) (w 0x6448e893b002e 0x18cc017834f04ce 0x2e0018819000e 0x10fc10284f703ed)) (q (w 0x5e319813901b2 0x4e04a80030025 0x226c44e81bd007d 0x225444c89911276) (w 0x6fc1158227040a 0xd3c1338013029e 0x2064005856d0022 0x1c0018633109a))))) (q (q (q (q (w 0x289405784a08017 0x4e041807f0c92 0x9c40b84d508cd 0xe6c009801985a6) (w 0x6f40f481af067e 0x24ec094805f0036 0x8ac11382051322 0x18cc123814f037e)) (q (w 0x2c00381a30006 0x7ac00c401384ce 0xc02f801b003a 0xcfa00cc00b0346) (w 0x205200fc003040a 0xb4c41188131192 0x10e40564025810e 0x18cc026846b11c2))) (q (q (w 0x1e74259828e804f 0x7416988231026 0x9c38381a70a4a 0x1354129802508aa) (w 0x2c001863309ae 0x7ac0f481bd04ce 0x4c04a8019003e 0x69c266879c803b)) (q (w 0x19c36d877f12ee 0x20541f783d90246 0x208c41288170ebe 0x69c01340258c66) (w 0x18cc05180870cfa 0x1da405b8766804f 0xb4c01383d906ae 0x8140de8025060e)))) (q (q (q (w 0x254133800b0006 0x4c00f81e903d6 0x7c22180d8803f 0x25400c8633003a) (w 0x3cc40f40198026 0x4c04a80030032 0x66319826712a6 0xe2419183a30461)) (q (w 0x10427b84db0ad2 0xf40fb81b100ba 0x31400780d9002e 0x1c31989290162) (w 0x7ac1018013022a 0x81409c89eb0212 0xdd200ec2670032 0x94c050868b014e))) (q (q (w 0x1c841bd870303a2 0x7e292800b00be 0xa5c409830b0ebd 0x1b9c370864b0c92) (w 0x285c06e825311da 0x3f429f845508fe 0x14942b1833f003e 0x1bbc0b089e30a46)) (q (w 0x384016814b0046 0x45400580030172 0x8ac0f581bd0406 0x7a4009801d040a) (w 0x6409c89eb0212 0xe4078401f84ce 0xdec00b803d0042 0x2d44f180d9001e))))))) (q (q (q (q (w 0x7c26a84490886 0x7a4114801d020e 0x4244ef820303d6 0x4c00c813913d6) (w 0x99c08d81150c66 0x3c11382fe801f 0x472007c63304ce 0x3c00386330096)) (q (w 0x135c05d82d68027 0xeec19c835b06b2 0x4c02f801b03ee 0xc23882d3032a) (w 0x1d3c0d180c106a6 0x2c003800f0c66 0x9c411d811c802f 0x13541ad80150bae))) (q (q (w 0x68c319874f002e 0x56007800b000e 0xb0c0c381b300c1 0x8ec08e805303c6) (w 0x136431985d704e2 0x6c035835a802f 0x68c00184d5002e 0x5e007800b000e)) (q (w 0x47400480c3114d 0xce416984d705ae 0x1ac238835b0776 0x1c0d180030036) (w 0x2600b800f0016 0x91c00681010171 0x4ac00882c3030e 0x9c4009805303c6)))) (q (w 0x3c00a80170012 0xc0218003000e 0xc00286348007 0xc180010056) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h7 h13 h15 h16 h55 h59 h62 h64 h89 h95 h112 h119 h123 h125 h143
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := negOk (f:=f) (i:=143) (fun eq => h143 ((endpointIff z 14 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u18 := Z883
  have u82 := Z884
  have u25 := (R u89 Z1235 89)
  have u34 := Z1712
  have u98 := Z1713
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R u89 (R u82 (R u65 Z864 65) 82) 89)
  have good : Claims4 f s1908709 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u89 Z1262 89),Z2103,(R u63 (R u62 Z3126 62) 63)⟩,⟨⟨(R u89 (R u65 Z449 65) 89),(R Z4124 u112 112),(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,Z1438,(R Z2275 u112 112),Z3579⟩,⟨Z815,(R Z1656 u95 95),(R u34 (R u18 Z2561 18) 34),Z3803⟩,⟨Z1076,Z1892,Z2859,Z3925⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1306 18),(R u98 Z2154 98),(R (R u62 Z3198 62) u64 64)⟩,⟨⟨(R u15 Z525 15),Z4143,(R u15 Z525 15),(R u15 Z525 15)⟩,(R u62 Z1504 62),(R Z2328 u125 125),Z3618⟩,⟨Z922,(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3837⟩,⟨Z1126,(R u98 Z1943 98),(R Z2906 u119 119),Z3948⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4077,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u89 Z1369 89),Z2201,Z3327⟩,⟨Z594,Z1540,(R u63 Z2385 63),Z3706⟩,⟨(R Z967 u81 81),Z1791,Z2682,Z3876⟩,⟨Z1186,(R Z2008 u119 119),(R u62 Z2971 62),Z3993⟩⟩,⟨⟨⟨(R Z347 u79 79),(R Z4105 u112 112),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1413,Z2233,Z3496⟩,⟨(R Z665 u79 79),(R Z1628 u64 64),(R (R Z2458 u16 16) u64 64),Z3761⟩,⟨Z1023,(R u98 Z1837 98),Z2736,Z3903⟩,⟨Z1212,Z2047,(R (R Z3093 u59 59) u64 64),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4047,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u89 Z1268 89),Z2114,(R u63 Z3136 63)⟩,⟨⟨(R Z484 u2 2),Z4128,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1444,(R Z2300 u13 13),Z3593⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3813⟩,⟨(R u18 Z1089 18),Z1900,(R (R Z2880 u55 55) u64 64),Z3930⟩⟩,⟨⟨⟨Z158,Z4065,Z158,Z158⟩,(R u89 (R u82 Z1322 82) 89),(R u98 Z2161 98),(R (R u62 Z3203 62) u64 64)⟩,⟨⟨Z541,Z4148,Z541,Z541⟩,(R u62 Z1513 62),(R u62 Z2332 62),Z3637⟩,⟨Z938,Z1746,Z2653,Z3848⟩,⟨(R (R Z1153 u7 7) u55 55),Z1958,(R Z2910 u119 119),(R Z3952 u112 112)⟩⟩,⟨⟨⟨Z275,Z4084,Z275,Z275⟩,Z1394,Z2214,Z3335⟩,⟨Z612,(R u63 Z1560 63),(R u63 Z2394 63),Z3721⟩,⟨(R u18 Z981 18),Z1796,Z2697,Z3880⟩,⟨Z1191,Z2013,Z2989,Z4002⟩⟩,⟨⟨⟨Z388,Z4110,Z388,Z388⟩,Z1423,Z2240,Z3536⟩,⟨(R (R Z695 u13 13) u16 16),Z1644,Z2499,Z3765⟩,⟨Z1044,(R u98 Z1841 98),(R (R Z2750 u119 119) u125 125),Z3908⟩,⟨Z1216,Z2065,Z3109,Z4030⟩⟩⟩,⟨⟨⟨⟨Z88,Z4052,Z88,Z88⟩,(R u89 Z1277 89),(R u34 Z2126 34),(R u63 Z3140 63)⟩,⟨⟨(R Z509 u66 66),(R Z4133 u112 112),(R Z509 u66 66),(R Z509 u66 66)⟩,(R (R Z1470 u13 13) u25 25),Z2315,Z3601⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1694 65) 98),(R (R Z2615 u55 55) u59 59),Z3827⟩,⟨(R u82 Z1107 82),(R u34 Z1912 34),(R Z2885 u64 64),Z3935⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4069,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1329 82),Z2174,(R (R u63 (R (R Z3247 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z548,Z4155,Z548,Z548⟩,(R u62 Z1520 62),(R u62 Z2343 62),Z3670⟩,⟨Z951,Z1766,Z2664,Z3861⟩,⟨Z1158,Z1986,(R (R Z2935 u25 25) u59 59),Z3957⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4092,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1401,(R Z2221 u123 123),Z3418⟩,⟨Z616,(R u63 Z1568 63),(R u63 (R u15 Z2401 15) 63),Z3737⟩,⟨(R u82 Z998 82),(R u34 Z1810 34),Z2707,Z3884⟩,⟨Z1198,Z2021,Z3007,Z4018⟩⟩,⟨⟨⟨Z404,(R Z4115 u112 112),Z404,Z404⟩,Z1427,Z2252,Z3543⟩,⟨Z722,Z1648,Z2525,Z3786⟩,⟨Z1057,Z1860,(R u62 Z2767 62),Z3913⟩,⟨Z1223,Z2077,Z3117,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R Z4056 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u89 (R Z1286 u81 81) 89),(R u98 Z2145 98),(R u62 Z3194 62)⟩,⟨⟨(R u15 Z517 15),(R Z4137 u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,(R u89 Z1478 89),Z2324,Z3614⟩,⟨(R u82 Z912 82),(R u98 Z1731 98),Z2630,Z3831⟩,⟨(R u82 Z1115 82),(R u98 Z1936 98),Z2900,Z3943⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4073,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1363 u25 25) u59 59),(R Z2196 u59 59),(R u127 Z3297 127)⟩,⟨⟨(R Z560 u79 79),Z4160,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1529,Z2364,Z3684⟩,⟨Z961,Z1779,Z2678,Z3868⟩,⟨(R (R Z1180 u95 95) u119 119),Z1997,(R u89 Z2958 89),Z3983⟩⟩,⟨⟨⟨Z333,Z4098,Z333,Z333⟩,Z1407,Z2226,Z3489⟩,⟨Z653,(R u63 (R u15 Z1573 15) 63),(R u127 Z2425 127),Z3756⟩,⟨(R u82 Z1009 82),(R u98 Z1827 98),(R Z2724 u55 55),Z3896⟩,⟨Z1203,Z2031,Z3085,Z4022⟩⟩,⟨⟨⟨(R u89 (R u65 Z440 65) 89),Z4119,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,Z1432,Z2259,Z3574⟩,⟨(R (R (R u15 (R (R Z748 u7 7) u13 13) 15) u16 16) u143 143),Z1652,Z2541,Z3792⟩,⟨Z1065,Z1880,Z2783,Z3918⟩,⟨Z1227,Z2093,(R Z3121 u123 123),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u89 Z1264 89),Z2106,(R u63 (R u62 Z3127 62) 63)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1439,Z2276,Z3582⟩,⟨Z817,(R Z1657 u95 95),(R u98 (R u82 Z2577 82) 98),Z3805⟩,⟨(R u18 Z1077 18),Z1893,Z2871,Z3927⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4061,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1308 18),(R u98 Z2157 98),(R (R u62 Z3199 62) u64 64)⟩,⟨⟨Z528,Z4144,Z528,Z528⟩,(R u62 Z1507 62),Z2329,Z3619⟩,⟨Z924,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3839⟩,⟨Z1129,(R u98 Z1948 98),(R Z2907 u119 119),Z3949⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u89 Z1370 89),Z2203,Z3328⟩,⟨Z597,(R Z1551 u126 126),(R u63 Z2388 63),Z3716⟩,⟨Z970,Z1792,Z2691,Z3877⟩,⟨Z1187,(R Z2009 u119 119),(R u62 Z2972 62),Z3995⟩⟩,⟨⟨⟨(R Z348 u79 79),Z4107,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1414,Z2235,Z3505⟩,⟨(R Z666 u79 79),(R (R Z1629 u16 16) u64 64),(R (R Z2459 u16 16) u64 64),Z3762⟩,⟨Z1025,(R u98 Z1838 98),Z2745,Z3905⟩,⟨Z1213,(R Z2059 u112 112),(R (R Z3094 u59 59) u64 64),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4048,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u89 Z1271 89),Z2115,(R u63 Z3137 63)⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,Z1446,(R Z2302 u13 13),Z3594⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 (R u1 Z1669 1) 34),Z2594,Z3816⟩,⟨(R u18 Z1093 18),Z1905,(R (R Z2881 u55 55) u64 64),(R Z3931 u112 112)⟩⟩,⟨⟨⟨Z175,Z4066,Z175,Z175⟩,(R u89 (R u82 Z1323 82) 89),Z2166,(R u63 Z3239 63)⟩,⟨⟨Z542,Z4150,Z542,Z542⟩,(R u62 Z1515 62),Z2333,Z3639⟩,⟨Z948,Z1752,Z2654,Z3854⟩,⟨(R (R Z1154 u7 7) u55 55),(R Z1979 u55 55),Z2912,Z3954⟩⟩,⟨⟨⟨Z281,(R Z4085 u112 112),Z281,Z281⟩,Z1395,(R Z2217 u123 123),Z3339⟩,⟨Z613,(R u63 Z1562 63),(R u63 Z2396 63),Z3722⟩,⟨(R u18 Z983 18),Z1799,Z2699,Z3881⟩,⟨Z1192,Z2016,Z2994,Z4005⟩⟩,⟨⟨⟨Z400,Z4111,Z400,Z400⟩,Z1424,Z2241,Z3539⟩,⟨Z718,Z1645,Z2511,Z3773⟩,⟨Z1051,Z1852,(R (R Z2752 u119 119) u125 125),(R Z3909 u112 112)⟩,⟨Z1217,Z2067,Z3112,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4053,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u89 Z1280 89),(R u34 Z2131 34),(R u62 Z3182 62)⟩,⟨⟨(R Z510 u66 66),(R Z4134 u112 112),(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1471 u13 13),Z2317,Z3602⟩,⟨(R u82 Z906 82),(R u98 (R u65 Z1695 65) 98),(R (R Z2616 u55 55) u59 59),Z3828⟩,⟨(R u82 Z1108 82),(R u34 Z1916 34),Z2896,Z3936⟩⟩,⟨⟨⟨Z194,(R Z4070 u112 112),Z194,Z194⟩,(R u82 Z1332 82),(R Z2191 u59 59),(R u127 Z3251 127)⟩,⟨⟨Z554,Z4156,Z554,Z554⟩,Z1521,(R u62 Z2345 62),Z3680⟩,⟨Z952,Z1768,Z2665,Z3863⟩,⟨Z1167,Z1991,(R (R Z2938 u25 25) u59 59),Z3958⟩⟩,⟨⟨⟨Z329,Z4093,Z329,Z329⟩,Z1403,(R Z2222 u123 123),Z3439⟩,⟨Z650,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z2402 15) 63),Z3738⟩,⟨(R u82 Z999 82),(R u34 Z1811 34),Z2719,Z3885⟩,⟨Z1200,Z2025,(R Z3016 u126 126),Z4019⟩⟩,⟨⟨⟨Z405,Z4116,Z405,Z405⟩,Z1428,Z2253,Z3546⟩,⟨(R (R (R u15 (R (R Z745 u7 7) u13 13) 15) u16 16) u143 143),Z1649,(R Z2537 u81 81),Z3787⟩,⟨Z1058,Z1866,(R u62 Z2768 62),Z3914⟩,⟨Z1224,Z2088,(R Z3118 u123 123),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4057,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1288,(R u98 Z2148 98),(R u62 Z3195 62)⟩,⟨⟨(R u15 Z518 15),(R Z4138 u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,(R u89 Z1490 89),(R Z2325 u125 125),Z3615⟩,⟨(R u82 Z914 82),(R u98 Z1732 98),Z2636,Z3832⟩,⟨(R u82 Z1119 82),(R u98 Z1937 98),Z2903,Z3944⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4074,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1364 u25 25) u59 59),Z2197,(R u127 Z3299 127)⟩,⟨⟨Z565,Z4162,Z565,Z565⟩,Z1532,(R (R Z2376 u112 112) u126 126),Z3686⟩,⟨Z962,Z1780,Z2679,Z3873⟩,⟨(R (R Z1181 u95 95) u119 119),Z2002,(R (R Z2959 u123 123) u125 125),Z3985⟩⟩,⟨⟨⟨Z336,Z4100,Z336,Z336⟩,Z1410,Z2228,Z3491⟩,⟨Z654,Z1606,(R (R Z2430 u79 79) u112 112),Z3758⟩,⟨(R u82 Z1010 82),(R u98 Z1828 98),(R Z2726 u55 55),Z3900⟩,⟨Z1205,Z2040,Z3086,Z4023⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4120,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1433,Z2265,Z3575⟩,⟨(R (R (R u15 (R Z749 u7 7) 15) u16 16) u143 143),(R Z1653 u95 95),(R u34 (R u18 Z2551 18) 34),Z3793⟩,⟨Z1069,Z1881,Z2789,Z3922⟩,⟨Z1228,Z2096,(R Z3122 u123 123),Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u89 Z1265 89),Z2109,(R u63 (R u62 Z3128 62) 63)⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4126,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,Z1440,Z2297,Z3589⟩,⟨Z820,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3806⟩,⟨(R u18 Z1082 18),Z1894,Z2872,Z3928⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u89 (R u82 Z1316 82) 89),(R u98 Z2158 98),(R (R u62 Z3200 62) u64 64)⟩,⟨⟨(R u15 Z530 15),Z4145,(R u15 Z530 15),(R u15 Z530 15)⟩,(R u62 Z1509 62),Z2330,Z3620⟩,⟨Z935,(R u98 Z1742 98),Z2647,Z3840⟩,⟨Z1130,(R u98 Z1949 98),(R Z2908 u119 119),Z3950⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4082,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u89 Z1381 89),Z2207,Z3331⟩,⟨Z598,(R Z1552 u126 126),(R u63 Z2390 63),Z3718⟩,⟨(R u18 Z971 18),Z1794,Z2694,Z3878⟩,⟨Z1189,(R Z2010 u119 119),(R u62 Z2977 62),Z3997⟩⟩,⟨⟨⟨Z353,Z4108,Z353,Z353⟩,Z1415,Z2236,Z3506⟩,⟨Z671,(R (R Z1630 u16 16) u64 64),(R (R Z2460 u16 16) u64 64),Z3763⟩,⟨Z1032,(R u98 Z1839 98),(R (R Z2747 u119 119) u125 125),Z3906⟩,⟨Z1214,(R Z2063 u112 112),(R (R Z3096 u59 59) u64 64),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4050,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u89 Z1273 89),Z2116,(R u63 Z3138 63)⟩,⟨⟨Z501,Z4130,Z501,Z501⟩,Z1447,Z2303,Z3595⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R u65 Z1689 65) 98),Z2597,Z3823⟩,⟨(R u18 Z1094 18),(R u34 Z1906 34),(R (R Z2883 u55 55) u64 64),Z3933⟩⟩,⟨⟨⟨Z184,Z4067,Z184,Z184⟩,(R u82 Z1325 82),Z2170,(R u63 Z3240 63)⟩,⟨⟨Z546,Z4153,Z546,Z546⟩,(R u62 Z1516 62),(R u62 Z2339 62),Z3641⟩,⟨Z949,Z1754,Z2655,Z3858⟩,⟨(R (R Z1155 u7 7) u55 55),(R (R Z1982 u7 7) u55 55),(R Z2933 u59 59),Z3955⟩⟩,⟨⟨⟨Z287,(R Z4086 u112 112),Z287,Z287⟩,Z1398,(R Z2219 u123 123),Z3341⟩,⟨Z614,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z2398 15) 63),Z3733⟩,⟨(R u18 Z985 18),(R u34 Z1800 34),Z2700,Z3882⟩,⟨Z1196,Z2019,Z2995,Z4009⟩⟩,⟨⟨⟨Z402,Z4112,Z402,Z402⟩,Z1425,Z2242,Z3540⟩,⟨Z720,Z1646,Z2512,Z3774⟩,⟨Z1052,Z1854,Z2753,Z3911⟩,⟨Z1218,Z2070,Z3115,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4054,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u89 (R Z1282 u81 81) 89),(R u34 Z2134 34),(R u62 Z3183 62)⟩,⟨⟨Z512,(R Z4135 u112 112),Z512,Z512⟩,(R (R Z1472 u13 13) u25 25),Z2320,Z3603⟩,⟨(R u82 Z907 82),(R u34 (R Z1729 u2 2) 34),(R (R Z2619 u55 55) u59 59),Z3829⟩,⟨(R u82 Z1109 82),(R u34 Z1917 34),Z2897,Z3937⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4071,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1341,(R Z2193 u59 59),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127)⟩,⟨⟨Z558,Z4158,Z558,Z558⟩,Z1527,(R u62 Z2348 62),Z3682⟩,⟨Z953,Z1769,Z2670,Z3864⟩,⟨(R (R Z1177 u95 95) u119 119),Z1993,Z2946,Z3959⟩⟩,⟨⟨⟨Z330,Z4095,Z330,Z330⟩,Z1404,Z2223,Z3458⟩,⟨Z651,(R u63 Z1571 63),(R u127 Z2420 127),Z3739⟩,⟨(R u82 Z1000 82),(R u34 Z1813 34),(R Z2721 u55 55),Z3886⟩,⟨Z1201,Z2028,(R Z3017 u126 126),Z4020⟩⟩,⟨⟨⟨(R u1 Z408 1),Z4117,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1429,Z2257,Z3547⟩,⟨(R (R (R u15 (R (R Z746 u7 7) u13 13) 15) u16 16) u143 143),Z1650,(R Z2538 u81 81),Z3789⟩,⟨Z1063,Z1867,Z2776,Z3915⟩,⟨Z1225,Z2089,(R Z3119 u123 123),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1299 18),(R u98 Z2151 98),(R u62 Z3196 62)⟩,⟨⟨(R u15 Z519 15),(R Z4139 u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1497 u95 95) u125 125),(R Z2326 u125 125),Z3616⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3833⟩,⟨(R u82 Z1120 82),(R u98 Z1938 98),Z2904,Z3945⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4075,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1366 u59 59),Z2198,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨(R Z588 u16 16),Z4163,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1534,(R (R Z2381 u112 112) u126 126),Z3697⟩,⟨Z963,Z1789,Z2680,Z3874⟩,⟨Z1182,(R Z2005 u119 119),Z2965,Z3987⟩⟩,⟨⟨⟨Z342,Z4103,Z342,Z342⟩,Z1411,Z2229,Z3493⟩,⟨Z663,Z1607,Z2446,Z3759⟩,⟨(R u82 Z1011 82),(R u98 Z1829 98),Z2732,Z3901⟩,⟨Z1210,Z2041,Z3087,Z4024⟩⟩,⟨⟨⟨(R u89 (R u65 Z446 65) 89),Z4121,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,Z1436,(R Z2270 u112 112),Z3577⟩,⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u143 143),(R Z1654 u95 95),(R u34 (R u18 Z2557 18) 34),Z3800⟩,⟨(R Z1070 u81 81),Z1886,(R Z2804 u126 126),Z3923⟩,⟨Z1229,Z2100,Z3123,(R Z4041 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4046,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u89 Z1267 89),Z2112,(R u63 Z3135 63)⟩,⟨⟨Z459,Z4127,Z459,Z459⟩,Z1441,(R Z2299 u13 13),Z3591⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3808⟩,⟨(R u18 Z1087 18),Z1898,Z2878,Z3929⟩⟩,⟨⟨⟨Z139,Z4063,Z139,Z139⟩,(R u89 (R u82 Z1319 82) 89),(R u98 Z2160 98),(R (R u62 Z3201 62) u64 64)⟩,⟨⟨(R u15 Z531 15),Z4146,(R u15 Z531 15),(R u15 Z531 15)⟩,(R u62 Z1510 62),Z2331,Z3632⟩,⟨Z937,(R u98 (R Z1745 u66 66) 98),Z2652,Z3847⟩,⟨(R Z1151 u55 55),(R u98 Z1950 98),(R Z2909 u119 119),Z3951⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1392 u95 95) u123 123),Z2211,Z3333⟩,⟨Z599,(R u63 Z1557 63),(R u63 (R u15 Z2392 15) 63),Z3719⟩,⟨(R u18 Z972 18),Z1795,Z2696,Z3879⟩,⟨Z1190,Z2011,(R u62 Z2978 62),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R (R Z377 u7 7) u16 16),Z4109,(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,Z1421,Z2239,Z3525⟩,⟨(R (R Z694 u13 13) u16 16),(R (R Z1631 u16 16) u64 64),Z2488,Z3764⟩,⟨Z1038,(R u98 Z1840 98),(R (R Z2748 u119 119) u125 125),Z3907⟩,⟨Z1215,Z2064,Z3108,Z4029⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4051,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,(R u89 Z1274 89),Z2117,(R u63 Z3139 63)⟩,⟨⟨(R Z506 u66 66),Z4131,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1469 u25 25),Z2307,Z3596⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u65 Z1692 65) 98),Z2598,Z3826⟩,⟨(R u82 Z1103 82),(R u34 Z1911 34),(R (R Z2884 u55 55) u64 64),Z3934⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4068,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1328 82),Z2172,(R u63 Z3246 63)⟩,⟨⟨Z547,Z4154,Z547,Z547⟩,(R u62 Z1519 62),(R u62 Z2341 62),Z3649⟩,⟨Z950,Z1763,Z2656,Z3860⟩,⟨Z1156,(R (R Z1983 u7 7) u55 55),(R (R Z2934 u25 25) u59 59),Z3956⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4089,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1399,(R Z2220 u123 123),Z3399⟩,⟨Z615,(R u63 Z1566 63),(R u63 Z2399 63),Z3735⟩,⟨(R u82 Z997 82),(R u34 Z1802 34),Z2706,Z3883⟩,⟨Z1197,Z2020,Z3001,Z4017⟩⟩,⟨⟨⟨Z403,Z4114,Z403,Z403⟩,Z1426,Z2243,Z3542⟩,⟨Z721,Z1647,Z2513,Z3784⟩,⟨Z1053,Z1855,(R u62 Z2755 62),Z3912⟩,⟨Z1222,Z2076,Z3116,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u89 (R Z1285 u81 81) 89),(R u34 Z2137 34),(R u62 Z3184 62)⟩,⟨⟨(R u15 Z513 15),(R Z4136 u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1473 u13 13) u25 25),(R Z2323 u125 125),Z3613⟩,⟨(R u82 Z910 82),(R u98 Z1730 98),(R (R Z2620 u55 55) u59 59),Z3830⟩,⟨(R u82 Z1113 82),(R u98 Z1932 98),Z2899,Z3938⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4072,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1346,(R Z2195 u59 59),(R u127 Z3295 127)⟩,⟨⟨(R Z559 u79 79),Z4159,(R Z559 u79 79),(R Z559 u79 79)⟩,Z1528,Z2362,Z3683⟩,⟨Z960,Z1777,Z2671,Z3866⟩,⟨(R (R Z1179 u95 95) u119 119),Z1995,(R u89 Z2947 89),Z3981⟩⟩,⟨⟨⟨Z332,Z4096,Z332,Z332⟩,Z1406,Z2224,Z3488⟩,⟨Z652,(R u63 (R u15 Z1572 15) 63),(R u127 Z2422 127),Z3741⟩,⟨(R u82 Z1007 82),(R u98 Z1826 98),(R Z2722 u55 55),Z3895⟩,⟨Z1202,Z2029,Z3071,Z4021⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4118,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1430,Z2258,Z3572⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u143 143),Z1651,(R Z2539 u81 81),Z3791⟩,⟨Z1064,Z1875,Z2782,Z3916⟩,⟨Z1226,Z2091,(R Z3120 u123 123),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1303 18),(R u98 Z2152 98),(R u62 Z3197 62)⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,Z1500,(R Z2327 u125 125),Z3617⟩,⟨Z917,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3835⟩,⟨(R u82 Z1121 82),(R u98 Z1942 98),Z2905,Z3946⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1367 u25 25) u59 59),Z2200,Z3317⟩,⟨⟨(R Z590 u16 16),Z4165,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1538,Z2382,Z3704⟩,⟨(R Z964 u81 81),Z1790,Z2681,Z3875⟩,⟨Z1184,(R Z2007 u119 119),(R u62 Z2966 62),Z3990⟩⟩,⟨⟨⟨Z345,Z4104,Z345,Z345⟩,Z1412,Z2230,Z3495⟩,⟨Z664,Z1617,(R Z2456 u64 64),Z3760⟩,⟨(R u82 Z1012 82),(R u98 Z1836 98),Z2733,Z3902⟩,⟨Z1211,Z2043,(R (R Z3092 u59 59) u64 64),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4122,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1437,(R Z2271 u112 112),Z3578⟩,⟨Z814,(R Z1655 u95 95),(R u34 (R u18 Z2560 18) 34),Z3801⟩,⟨(R Z1074 u81 81),Z1888,(R Z2805 u126 126),Z3924⟩,⟨Z1231,Z2102,(R u63 (R u62 Z3125 62) 63),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
