import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2576393 : Store4 := (node (node (node (node (node (lf 2113554) (lf 7315628109) (lf 16846250203) (lf 136355548954736)) (node (lf 15100813465) (lf 103972048106303450790821912) (lf 3227941) (lf 15100813465)) (node (lf 12953460905) (lf 1013431976714698912) (lf 3457387) (lf 12953460905)) (node (lf 103366643826842) (lf 1958123) (lf 126456051843126) (lf 103366643826842))) (node (node (lf 1237015) (lf 63228026200147) (lf 1139548160517701820) (lf 1237015)) (node (lf 15503646887) (lf 122060556427418) (lf 3211577) (lf 15503646887)) (node (lf 102266796671155) (lf 66528037642343) (lf 3375481) (lf 102266796671155)) (node (lf 68723839311901) (lf 1085498367650955440) (lf 1572928) (lf 68723839311901))) (node (node (lf 119307817394327) (lf 48934106587207) (lf 8657838145) (lf 119307817394327)) (node (lf 1417261) (lf 68725987057693) (lf 3293509) (lf 1417261)) (node (lf 31339772796967) (lf 136355549880488) (lf 100065759117336) (lf 31339772796967)) (node (lf 139100905971869) (lf 68727329415253) (lf 1982578) (lf 139100905971869))) (node (node (lf 1286173) (lf 53332287348821) (lf 3293449) (lf 1286173)) (node (lf 1949862) (lf 1843297) (lf 3318163) (lf 1949862)) (node (lf 66524279136281) (lf 68727060930637) (lf 1277980) (lf 66524279136281)) (node (lf 6912811079) (lf 13872528070710125199448) (lf 138553095848026) (lf 6912811079)))) (node (node (node (lf 11611119757) (lf 183623811153990) (lf 14020102025498824900700) (lf 138555109113976)) (node (lf 160532187676712) (lf 136904298930329) (lf 3162407) (lf 160532187676712)) (node (lf 32439284441139) (lf 194620672491619) (lf 3375473) (lf 32439284441139)) (node (lf 137451504287898) (lf 62129722499121) (lf 136351656640566) (lf 137451504287898))) (node (node (lf 47832447000599) (lf 63228026183699) (lf 2056415) (lf 47832447000599)) (node (lf 7046766631) (lf 1810525) (lf 3506491) (lf 7046766631)) (node (lf 4094074931) (lf 66527500754985) (lf 3219847) (lf 4094074931)) (node (lf 106115557187757) (lf 1666395641519816786) (lf 126456722931776) (lf 106115557187757))) (node (node (lf 1946378259) (lf 1540279456911474758) (lf 3227907) (lf 1946378259)) (node (lf 4094042157) (lf 139103322218715) (lf 3162451) (lf 4094042157)) (node (lf 1396146674501730326) (lf 1630362445917274154) (lf 117657945423896) (lf 1396146674501730326)) (node (lf 1581121) (lf 13724936101522781667380) (lf 123159664394326) (lf 1581121))) (node (node (lf 121508719730837) (lf 66526963769431) (lf 3211543) (lf 121508719730837)) (node (lf 1369129474381414440) (lf 1585337444088873040) (lf 3473761) (lf 1369129474381414440)) (node (lf 35737953443865) (lf 13429788193594314162220) (lf 126454307012636) (lf 35737953443865)) (node (lf 5973286983) (lf 136905641238745) (lf 133055940280416) (lf 5973286983)))) (node (node (node (lf 3422773267) (lf 6510223433) (lf 139105067245757) (lf 3422773267)) (node (lf 12081004712) (lf 51133398278219) (lf 3309867) (lf 12081004712)) (node (lf 63225610002451) (lf 1612345848116297766) (lf 3391859) (lf 63225610002451)) (node (lf 35738222026781) (lf 13577380161132188794928) (lf 117660227125306) (lf 35738222026781))) (node (node (lf 10256777044238889312274) (lf 5973385299) (lf 8658067569) (lf 10256777044238889312274)) (node (lf 7046897705) (lf 53332555816989) (lf 3350935) (lf 7046897705)) (node (lf 4094074901) (lf 13282196222757367775272) (lf 3359103) (lf 4094074901)) (node (lf 103916399599773) (lf 16779215091) (lf 136352327729216) (lf 103916399599773))) (node (node (lf 3959644179) (lf 122610110881943) (lf 3326211) (lf 3959644179)) (node (lf 15906250925) (lf 138553499295962) (lf 3490135) (lf 15906250925)) (node (lf 12282380438) (lf 15973843179) (lf 128653061865496) (lf 12282380438)) (node (lf 1441222253865271344) (lf 139104664576181) (lf 136353804124246) (lf 1441222253865271344))) (node (node (lf 19193348118) (lf 66526426882073) (lf 3375389) (lf 19193348118)) (node (lf 16174686381) (lf 123710025179345) (lf 3309923) (lf 16174686381)) (node (lf 94300641405253634983526424) (lf 138554573168874) (lf 136349911810076) (lf 94300641405253634983526424)) (node (lf 5436416009) (lf 136905574121688) (lf 131956831289446) (lf 5436416009)))) (node (node (node (lf 10182981059645553156114) (lf 62128917192777) (lf 139104664395965) (lf 10182981059645553156114)) (node (lf 161635054714919) (lf 1558296054712647706) (lf 3309875) (lf 161635054714919)) (node (lf 102816619602099) (lf 130857454854310) (lf 3277173) (lf 102816619602099)) (node (lf 68723570860061) (lf 132506789224625) (lf 128655343566906) (lf 68723570860061))) (node (node (lf 1253401) (lf 7852466261) (lf 8658034785) (lf 1253401)) (node (lf 15637815465) (lf 68725987057749) (lf 3547567) (lf 15637815465)) (node (lf 16443154611) (lf 136904835915945) (lf 3473791) (lf 16443154611)) (node (lf 139101174472885) (lf 16779206834) (lf 1835104) (lf 139101174472885))) (node (node (lf 120409073885339) (lf 14497276054) (lf 3514795) (lf 120409073885339)) (node (lf 1441958) (lf 15101321435) (lf 3391835) (lf 1441958)) (node (lf 35737953558569) (lf 62129722712141) (lf 138548666662936) (lf 35737953558569)) (node (lf 106115489988768) (lf 138555110105268) (lf 128657491050586) (lf 106115489988768))) (node (node (lf 12953329821) (lf 66526963769417) (lf 3490079) (lf 12953329821)) (node (lf 1581233) (lf 123709890961569) (lf 3211625) (lf 1581233)) (node (lf 1414163272303001642) (lf 16175194347) (lf 1490998) (lf 1414163272303001642)) (node (lf 5436448843) (lf 16980598971) (lf 131957099724906) (lf 5436448843))))) (node (node (node (node (lf 145140367032329) (lf 663627) (lf 16846250171) (lf 138554572243056)) (node (lf 123708011454617) (lf 136904298930391) (lf 3260709) (lf 123708011454617)) (node (lf 132504104607913) (lf 1013431976446263456) (lf 3178861) (lf 132504104607913)) (node (lf 137451571470514) (lf 1958119) (lf 128655075131446) (lf 137451571470514))) (node (node (lf 1677910035) (lf 63228026216531) (lf 1139544861982818492) (lf 1677910035)) (node (lf 126456052383911) (lf 1126021967399051418) (lf 3359035) (lf 126456052383911)) (node (lf 133053122248883) (lf 62129454243913) (lf 3424633) (lf 133053122248883)) (node (lf 95509714816837451367415836) (lf 1085497268139327664) (lf 117660629778496) (lf 95509714816837451367415836))) (node (node (lf 972865490711134344) (lf 48934106587159) (lf 3162371) (lf 972865490711134344)) (node (lf 3288703019) (lf 68725718556701) (lf 3342661) (lf 3288703019)) (node (lf 31339772796951) (lf 1925227) (lf 102264782405656) (lf 31339772796951)) (node (lf 139100905906333) (lf 68727329415221) (lf 2031736) (lf 139100905906333))) (node (node (lf 10478164998020038606868) (lf 66526426882133) (lf 3244301) (lf 10478164998020038606868)) (node (lf 1450033) (lf 53332555800657) (lf 3375457) (lf 1450033)) (node (lf 35737953542169) (lf 68727060930605) (lf 117658213859356) (lf 35737953542169)) (node (lf 56630687899719) (lf 13872528070710125199416) (lf 126458870415456) (lf 56630687899719)))) (node (node (node (lf 1812111379) (lf 1712209) (lf 14020102025498824900668) (lf 1812111379)) (node (lf 1417385) (lf 123159866687640) (lf 3211559) (lf 1417385)) (node (lf 63225878454323) (lf 194621209362531) (lf 3408241) (lf 63225878454323)) (node (lf 1548349) (lf 62129454063665) (lf 138550679928886) (lf 1548349))) (node (node (lf 3691175955) (lf 12470404365078758055954) (lf 1958111) (lf 3691175955)) (node (lf 3825606697) (lf 53332555817045) (lf 3522875) (lf 3825606697)) (node (lf 7852171315) (lf 66528037642313) (lf 3375485) (lf 7852171315)) (node (lf 106115557187741) (lf 1666395641519816754) (lf 128655746220096) (lf 106115557187741))) (node (node (lf 3959660571) (lf 1540279456911474710) (lf 3260675) (lf 3959660571)) (node (lf 7315267629) (lf 123709890977949) (lf 3277139) (lf 7315267629)) (node (lf 1396146124410372118) (lf 1630361895557480490) (lf 119856968712216) (lf 1396146124410372118)) (node (lf 35738222010417) (lf 13724936103172250435636) (lf 126458199326806) (lf 35738222010417))) (node (node (lf 8117414157133615939732) (lf 53332287348761) (lf 3490073) (lf 8117414157133615939732)) (node (lf 1369155862660481064) (lf 123710025212121) (lf 3490145) (lf 1369155862660481064)) (node (lf 66524816023593) (lf 139104396091627) (lf 128653330300956) (lf 66524816023593)) (node (lf 7047028807) (lf 16712106216) (lf 136354475212896) (lf 7047028807)))) (node (node (node (lf 5570256915) (lf 7583965257) (lf 139105067180221) (lf 5570256915)) (node (lf 1368103) (lf 51133398278171) (lf 3211569) (lf 1368103)) (node (lf 63225878437907) (lf 1612345848116068390) (lf 3424627) (lf 63225878437907)) (node (lf 68723839311931) (lf 13577380161131920359472) (lf 119859250413626) (lf 68723839311931))) (node (node (lf 118209782161559) (lf 6241820755) (lf 8658067553) (lf 118209782161559)) (node (lf 11879653543) (lf 68725718605909) (lf 3375425) (lf 11879653543)) (node (lf 7852236853) (lf 13282196226605859799080) (lf 3383707) (lf 7852236853)) (node (lf 139100906021037) (lf 137455330025650) (lf 138551351017536) (lf 139100906021037))) (node (node (lf 6107127827) (lf 14899937495) (lf 3350935) (lf 6107127827)) (node (lf 15906349229) (lf 123160135155868) (lf 3539287) (lf 15906349229)) (node (lf 12282282134) (lf 16779165931) (lf 131951596797976) (lf 12282282134)) (node (lf 106115489988768) (lf 139104933028021) (lf 138552827412566) (lf 106115489988768))) (node (node (lf 10805813401) (lf 66526963769429) (lf 3359007) (lf 10805813401)) (node (lf 12953460905) (lf 123710025179297) (lf 3342691) (lf 12953460905)) (node (lf 1531963) (lf 131957302050988) (lf 138548935098396) (lf 1531963)) (node (lf 7047159881) (lf 16980599027) (lf 133056342933606) (lf 7047159881)))) (node (node (node (lf 99516339658901) (lf 16175079633) (lf 1139548161054703836) (lf 99516339658901)) (node (lf 12282306727) (lf 1558296054712582170) (lf 3326259) (lf 12282306727)) (node (lf 133602945179827) (lf 15571148966) (lf 3309941) (lf 133602945179827)) (node (lf 35738221977629) (lf 1085498367919587536) (lf 131953878499386) (lf 35738221977629))) (node (node (lf 10330573011789929414664) (lf 7852499029) (lf 8658034753) (lf 10330573011789929414664)) (node (lf 58827831877675) (lf 53332555767837) (lf 3178821) (lf 58827831877675)) (node (lf 12685058197) (lf 136905372803241) (lf 3506559) (lf 12685058197)) (node (lf 106115557073053) (lf 2007157) (lf 1884262) (lf 106115557073053))) (node (node (lf 12483526811) (lf 122060287959190) (lf 3547567) (lf 12483526811)) (node (lf 15973351590) (lf 15101321431) (lf 3490139) (lf 15973351590)) (node (lf 35737953558553) (lf 62129722712109) (lf 100066027552796) (lf 35737953558553)) (node (lf 12953452704) (lf 2039929) (lf 131956025983066) (lf 12953452704))) (node (node (lf 15100813469) (lf 53332287234073) (lf 3522847) (lf 15100813469)) (node (lf 16174817457) (lf 123709622460577) (lf 3309929) (lf 16174817457)) (node (lf 1414163272303001626) (lf 16175194343) (lf 117659958689846) (lf 1414163272303001626)) (node (lf 6241755211) (lf 16846315755) (lf 136355146301546) (lf 6241755211))))) (node (node (node (node (lf 11342651529) (lf 663623) (lf 16846119099) (lf 136355683172466)) (node (lf 15101075617) (lf 123709622509721) (lf 3309861) (lf 15101075617)) (node (lf 16174817457) (lf 1013430876934635680) (lf 3244397) (lf 16174817457)) (node (lf 1126003273486450842) (lf 1974385) (lf 131953610063926) (lf 1126003273486450842))) (node (node (lf 3691192343) (lf 50033618214931) (lf 3129472) (lf 3691192343)) (node (lf 3288670247) (lf 1126021967399051418) (lf 3391803) (lf 3288670247)) (node (lf 133053390684339) (lf 62129454243881) (lf 3449251) (lf 133053390684339)) (node (lf 95509714830349899516968988) (lf 1990771) (lf 119859653066816) (lf 95509714830349899516968988))) (node (node (lf 972865490711117960) (lf 48934106488855) (lf 3187075) (lf 972865490711117960)) (node (lf 4094009387) (lf 68725718491165) (lf 3457359) (lf 4094009387)) (node (lf 1396146674501828646) (lf 1630362445917470794) (lf 105563317338136) (lf 1396146674501828646)) (node (lf 9298023808194401697964) (lf 68727597867061) (lf 2064508) (lf 9298023808194401697964))) (node (node (lf 10478164998020038606860) (lf 48934106603545) (lf 3227925) (lf 10478164998020038606860)) (node (lf 62126769446957) (lf 1585337444088905816) (lf 3408225) (lf 62126769446957)) (node (lf 66524816023605) (lf 13429734148749316948012) (lf 119857237147676) (lf 66524816023605)) (node (lf 6912925767) (lf 13872528070710125068344) (lf 128657893703776) (lf 6912925767)))) (node (node (node (lf 3422740499) (lf 6510223437) (lf 14020102025498824769596) (lf 3422740499)) (node (lf 1482921) (lf 136354476007576) (lf 3309863) (lf 1482921)) (node (lf 32439284424723) (lf 1892455) (lf 3457393) (lf 32439284424723)) (node (lf 35738222026805) (lf 13577380161132188991568) (lf 105565599039546) (lf 35738222026805))) (node (node (lf 5838659603) (lf 12470512451469814947858) (lf 16779165918) (lf 5838659603)) (node (lf 3288670217) (lf 53332555817037) (lf 3178813) (lf 3288670217)) (node (lf 4094107701) (lf 66528037642281) (lf 3391869) (lf 4094107701)) (node (lf 139101174472891) (lf 1666395641519685682) (lf 131954281152576) (lf 139101174472891))) (node (node (lf 6107144219) (lf 1540279456911376406) (lf 3285391) (lf 6107144219)) (node (lf 7315365933) (lf 139103053766813) (lf 3342675) (lf 7315365933)) (node (lf 100617327796375) (lf 137454927315179) (lf 123155503644696) (lf 100617327796375)) (node (lf 1441222253865304120) (lf 139104933028083) (lf 128657222615126) (lf 1441222253865304120))) (node (node (lf 8117414157133615939724) (lf 66526426882121) (lf 3522841) (lf 8117414157133615939724)) (node (lf 12953460909) (lf 123710025212113) (lf 3514795) (lf 12953460909)) (node (lf 66524816023577) (lf 139104127639725) (lf 131951865233436) (lf 66524816023577)) (node (lf 5973352521) (lf 16712106200) (lf 138553498501216) (lf 5973352521)))) (node (node (node (lf 5570453523) (lf 7584096337) (lf 139104664527069) (lf 5570453523)) (node (lf 56628540153895) (lf 51133398212635) (lf 3244337) (lf 56628540153895)) (node (lf 11289668611578937106450) (lf 1612345298024710182) (lf 3506547) (lf 11289668611578937106450)) (node (lf 68723570860085) (lf 132507057856689) (lf 123157785346106) (lf 68723570860085))) (node (node (lf 12215058583) (lf 7852433491) (lf 8658067521) (lf 12215058583)) (node (lf 15637749927) (lf 68725718605901) (lf 3440961) (lf 15637749927)) (node (lf 12685058227) (lf 136905372803303) (lf 3408255) (lf 12685058227)) (node (lf 139100906021021) (lf 137455330025650) (lf 1753174) (lf 139100906021021))) (node (node (lf 6107389979) (lf 122060287959190) (lf 3449251) (lf 6107389979)) (node (lf 15906218125) (lf 138553297944732) (lf 3211609) (lf 15906218125)) (node (lf 35737953558581) (lf 1941613) (lf 133051108442136) (lf 35737953558581)) (node (lf 12953551024) (lf 136355885498548) (lf 123159932829786) (lf 12953551024))) (node (node (lf 106113677893785) (lf 53332287332377) (lf 3408159) (lf 106113677893785)) (node (lf 1450153) (lf 123710025113761) (lf 3424615) (lf 1450153)) (node (lf 33539064487979) (lf 138554371817644) (lf 102266795671606) (lf 33539064487979)) (node (lf 6107537483) (lf 16980599019) (lf 136354877866086) (lf 6107537483)))) (node (node (node (lf 12080840853) (lf 50033618231379) (lf 1139548161054703804) (lf 12080840853)) (node (lf 15503532199) (lf 1558295504352788506) (lf 3424567) (lf 15503532199)) (node (lf 133603213615283) (lf 15973802150) (lf 3342709) (lf 133603213615283)) (node (lf 68723839311925) (lf 1085498367919587504) (lf 136351925076026) (lf 68723839311925))) (node (node (lf 10330573028832560988180) (lf 6241820693) (lf 8657969249) (lf 10330573028832560988180)) (node (lf 163831125213227) (lf 68725987057741) (lf 3195205) (lf 163831125213227)) (node (lf 16443220149) (lf 131957033582760) (lf 3539327) (lf 16443220149)) (node (lf 139101174472877) (lf 68727597867123) (lf 1917034) (lf 139101174472877))) (node (node (lf 14631010459) (lf 14899929238) (lf 3383707) (lf 14631010459)) (node (lf 1949872) (lf 14967070935) (lf 3539291) (lf 1949872)) (node (lf 66524816023607) (lf 68726792478797) (lf 102265050841116) (lf 66524816023607)) (node (lf 178126521466952) (lf 66528305946681) (lf 133055537627226) (lf 178126521466952))) (node (node (lf 123708011454621) (lf 66526963769369) (lf 3178789) (lf 123708011454621)) (node (lf 1974449) (lf 1013431976714764496) (lf 3342697) (lf 1974449)) (node (lf 1414163272302936090) (lf 1974511) (lf 119858981978166) (lf 1414163272302936090)) (node (lf 6241787981) (lf 16846315739) (lf 138554169589866) (lf 6241787981))))) (node (node (node (node (lf 147339658756109) (lf 614471) (lf 2072701) (lf 138554706460786)) (node (lf 368681) (lf 136903762043033) (lf 3326245) (lf 368681)) (node (lf 1466419) (lf 63229100089443) (lf 3285391) (lf 1466419)) (node (lf 137451571470490) (lf 62129722695729) (lf 133053121708086) (lf 137451571470490))) (node (node (lf 5838675991) (lf 63227757748243) (lf 2056431) (lf 5838675991)) (node (lf 3825541159) (lf 137453853434010) (lf 3440955) (lf 3825541159)) (node (lf 1482805) (lf 66527500755017) (lf 3187075) (lf 1482805)) (node (lf 106115557187765) (lf 64329148424243) (lf 123158187999296) (lf 106115557187765))) (node (node (lf 1269787) (lf 47834326425623) (lf 3195139) (lf 1269787)) (node (lf 7315234859) (lf 105181121517887267174711324) (lf 3490127) (lf 7315234859)) (node (lf 1396146674501828630) (lf 1630362445917470762) (lf 1245208) (lf 1396146674501828630)) (node (lf 9298010295745849426076) (lf 13724918087124272185396) (lf 119861129461846) (lf 9298010295745849426076))) (node (node (lf 121508719730843) (lf 53332287348809) (lf 3277077) (lf 121508719730843)) (node (lf 62126769446953) (lf 1585337444088905808) (lf 3440993) (lf 62126769446953)) (node (lf 66524279119897) (lf 13429788191944845393964) (lf 123155772080156) (lf 66524279119897)) (node (lf 5436416071) (lf 13872528070709319761976) (lf 131956428636256) (lf 5436416071)))) (node (node (node (lf 5570224147) (lf 7583965261) (lf 14020102025498287898684) (lf 5570224147)) (node (lf 1482925) (lf 1794139) (lf 3244331) (lf 1482925)) (node (lf 63225878470707) (lf 1612345848116297798) (lf 3482023) (lf 63225878470707)) (node (lf 35738222026797) (lf 13577380161132188991536) (lf 1523770) (lf 35738222026797))) (node (node (lf 5838921751) (lf 12470512453668838203410) (lf 8658067577) (lf 5838921751)) (node (lf 7046832169) (lf 68725987057755) (lf 3277117) (lf 7046832169)) (node (lf 7852204085) (lf 13282160193960348811304) (lf 3416479) (lf 7852204085)) (node (lf 139100906021045) (lf 1666395090623021106) (lf 133053792796736) (lf 139100906021045))) (node (node (lf 50031738724379) (lf 1540278906820018198) (lf 3293443) (lf 50031738724379)) (node (lf 12685025453) (lf 139103322218653) (lf 3424599) (lf 12685025453)) (node (lf 12282380454) (lf 137454927315179) (lf 126454038577176) (lf 12282380454)) (node (lf 1441222253865304112) (lf 136905641320629) (lf 131955757547606) (lf 1441222253865304112))) (node (node (lf 221207) (lf 48934106505241) (lf 3244315) (lf 221207)) (node (lf 1450157) (lf 123710025212065) (lf 3539297) (lf 1450157)) (node (lf 66524279021593) (lf 139104396091565) (lf 133051376877596) (lf 66524279021593)) (node (lf 7047094345) (lf 16712007896) (lf 128658296356966) (lf 7047094345)))) (node (node (node (lf 10182981059645284720658) (lf 62128917192781) (lf 139104664527037) (lf 10182981059645284720658)) (node (lf 161631833489447) (lf 1558296054712647754) (lf 3277107) (lf 161631833489447)) (node (lf 11289920815357093109778) (lf 15973810407) (lf 3178869) (lf 11289920815357093109778)) (node (lf 68723570860077) (lf 132507057660081) (lf 126456320278586) (lf 68723570860077))) (node (node (lf 14362542231) (lf 6241853525) (lf 8658034801) (lf 14362542231)) (node (lf 11879653513) (lf 68725718605853) (lf 3522881) (lf 11879653513)) (node (lf 12148170901) (lf 132506789404841) (lf 3441023) (lf 12148170901)) (node (lf 106115557138589) (lf 16376553650) (lf 1785946) (lf 106115557138589))) (node (node (lf 10404369013426366930962) (lf 122060287959190) (lf 3482023) (lf 10404369013426366930962)) (node (lf 16040468647) (lf 138553499295900) (lf 3359067) (lf 16040468647)) (node (lf 31339772813337) (lf 68727060930667) (lf 136349643374616) (lf 31339772813337)) (node (lf 12953551008) (lf 138554908754100) (lf 126458467762266) (lf 12953551008))) (node (node (lf 123705863938201) (lf 66526426865689) (lf 3440927) (lf 123705863938201)) (node (lf 16174686377) (lf 123709890961617) (lf 3457383) (lf 16174686377)) (node (lf 33539064487963) (lf 138554573168812) (lf 105565330604086) (lf 33539064487963)) (node (lf 7181393995) (lf 16980599003) (lf 138553901154406) (lf 7181393995)))) (node (node (node (lf 12080873621) (lf 63227757764691) (lf 1139548161054572732) (lf 12080873621)) (node (lf 127005875314855) (lf 137453853442267) (lf 3522871) (lf 127005875314855)) (node (lf 133603213631667) (lf 1908841) (lf 3252619) (lf 133603213631667)) (node (lf 68723839311917) (lf 1085498367919390896) (lf 138550948364346) (lf 68723839311917))) (node (node (lf 10330573028832560988168) (lf 1761367) (lf 8657969217) (lf 10330573028832560988168)) (node (lf 163834346438699) (lf 53332555702301) (lf 3227973) (lf 163834346438699)) (node (lf 1499191) (lf 136355080093864) (lf 85772107743256) (lf 1499191)) (node (lf 139101174472861) (lf 66528306159669) (lf 1966192) (lf 139101174472861))) (node (node (lf 14631256219) (lf 1777753) (lf 3211529) (lf 14631256219)) (node (lf 15973351590) (lf 123160269373654) (lf 3244381) (lf 15973351590)) (node (lf 66524279136297) (lf 68726792478765) (lf 105563585773596) (lf 66524279136297)) (node (lf 5839069255) (lf 66527500640313) (lf 136354072559706) (lf 5839069255))) (node (node (lf 12953329817) (lf 66526426767385) (lf 3195173) (lf 12953329817)) (node (lf 132504104607917) (lf 1013431976714764448) (lf 3391851) (lf 132504104607917)) (node (lf 1414162721943142426) (lf 16040943847) (lf 123157516910646) (lf 1414162721943142426)) (node (lf 7315529805) (lf 16846315707) (lf 133057014022256) (lf 7315529805))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x17aa239c53308e5 0x153a305c5e30642 0x14cc259460d84fa 0x179c13e85528c1f) (w 0x116c25b46118c02 0x17d430685e2896f 0x184e29285228c1b 0x1542ca44b5896a)) (q (w 0x148c29284e68c2b 0x148e19083e089cf 0x185e2eb80550b2d 0x109230cc47309c5) (w 0x14c222ec45d0a62 0x1876271861b8a66 0x1886174861f884a 0x13da251c5330945))) (q (q (w 0x188e18a84f788ae 0x109430dc61b0a41 0x189e05a83408c4b 0x18a629885330a11) (w 0x141223dc45b08f5 0x7741b384bf0a3e 0x176c158856c86cf 0x18b629d84248c57)) (q (w 0x15b2317c47908b2 0x840a846318322 0x18d61ef83928c67 0x12ca31bc15d0289) (w 0x147c23244a38946 0xa1c1f7446388c6 0x18e61b5834c88cb 0x18ee2d981ab0b3d)))) (q (q (q (w 0x18ec0df81b50b19 0x14b429784e48c77 0x13ae27684ea8c7b 0x14e4262c50f0989) (w 0x190608181da8c7f 0x1272263c4ed098d 0x1864173445588aa 0x135e29984d6893b)) (q (w 0x1642db453389c6 0x129629784a48c87 0x14aa321c6430b1d 0x33c0e3464589ae) (w 0x130a323c1d703b6 0x192624381dd08a6 0x76229bc5370849 0x192e0de842101a2))) (q (q (w 0x5ea326c0a101b5 0x1494267464f820e 0x19461268477099f 0x6f4329c0ed03b1) (w 0x15ec13485888cab 0x14bc29646578afe 0x116622c84788cb3 0x17aa23cc0b50121)) (q (w 0x196e2bf85a702ba 0x224250852908fd 0x197607980908943 0x125a32fc0ed0121) (w 0x11362418117089a 0x77232fc0f30cbd 0x114c24346618976 0xf341f644538112))))) (q (q (q (q (w 0x198e0d48182890f 0xfb41f783cf08f1 0x199607d81d488f3 0x1362333c3f70859) (w 0x10bc2f546698a5e 0x10f42f5466b8866 0x10e42d8466d886e 0x10ec2f5466f8b4e)) (q (w 0x762337c66f0882 0x1a400f467181fe 0x4d40a740698276 0x19d605080e08ce7) (w 0x19de2f982230bad 0x19e60c981910ae5 0x10940e7860f0a61 0x165c0c885688a63))) (q (q (w 0x169411185ae8c1f 0x19ee19083128b5f 0x17920b8c4a102e1 0x4dc00f44a1860e) (w 0x19fe19f839c8cfb 0x1a0604d80f301bd 0x180229dc4ed0a75 0x19b633685e70872)) (q (w 0x1a0e0d381190305 0x175222bc4570a19 0x14362b385ed056e 0x129c289c5250a25) (w 0x1a161ba839c894f 0x732343c52107cd 0x149c22146898966 0x224000847d0d17)))) (q (q (q (w 0x144629785108d1b 0x110e22284430001 0x155a222c6590a15 0x752285c15b02ba) (w 0x22c0468103038e 0x116e22d84aa8d1f 0x107a255c09301c1 0x170a348c3bb0316)) (q (w 0x1402349c5a102ba 0x33c06e45018a1e 0x106c09e83d48a1f 0x43c0bd46958842) (w 0x13fe29784fe8d2f 0x10821cbc39706e5 0x116c0bc469986aa 0x12ec29384c88d37))) (q (q (w 0x1a7604981488993 0x54234fc357081d 0x5842d846a1820e 0x13d629284f48d47) (w 0xf92292c1990abd 0xc7c1f746a584e2 0x1aa605c83ee8d4f 0x12ea1a4c5010691)) (q (w 0x12ee0ee80010d16 0x426084810d0d19 0x4360d681ab05a9 0x94a345c28304b5) (w 0x192404446ab8506 0x76c06781d68c93 0x113622680888d5b 0x1abe038861905c9)))))) (q (q (q (q (q (w 0xee2358c02700e1 0x11d2359c3ff023e 0x186c1f246b58a5e 0x186e1de83e5884a) (w 0x14d230fc61f05c9 0x109414b86b78cd2 0x1aee21982af0d73 0xe7235ec1f50975)) (q (w 0xd5c1a246bf8206 0x1b0e19a83a08d83 0x75a362c05500e1 0x1ad426c46c780ea) (w 0x15414d86c509b3 0x89410e84ba8d6b 0x7dc026829a8d93 0xe6c06883748d97))) (q (q (w 0x4f40c1439b8742 0x186417446cd8272 0x1b3e02580708c33 0xb92368c3f30835) (w 0x1b4e14c85338a66 0x1b5619182190719 0xe3230cc61900e1 0x194403846d7842a)) (q (w 0x8441744651805e 0x1b6e13e82e48db3 0x134236ec10103b5 0x93429dc4250a76) (w 0x1b8629a84248dbf 0x187a371c2c10c3d 0x6ac36346e5855e 0x14b429785348dcf)))) (q (q (q (w 0x14be204852d884a 0x1b1a261c4c303b9 0x14ac2054535837e 0x134627684d08dd3) (w 0x14f2375c02f0dbd 0x10940bf86ed88b6 0x127e25c849e82ff 0x1bbe21281470a7a)) (q (w 0x75a378c19902f5 0x97c12946f38106 0x1bde01780708deb 0xc3a314c6290849) (w 0xce41f746f98642 0xf3c08d83b28df7 0x12fe25f81dc8dfb 0x11161c684450811))) (q (q (w 0x189e18b86270639 0x1b4237fc31f0719 0x2d419e46d1879a 0x1c0e1dd840c8e03) (w 0xa32382c0550535 0x1c1e129825d0066 0xf62260c4c103b9 0x1c261d883b90272)) (q (w 0xf821b3c0cb06cd 0x2a419944e789ce 0x75a054c30f062a 0x13240ee470b85e6) (w 0x136e27684da8993 0x51a376c6ed0849 0x1bb40bd470d805e 0x1c3e01082588ddb))))) (q (q (q (q (w 0x1876212861d05cd 0x62c0ea4711855e 0x109435b82988e27 0x1c560f282088d6f) (w 0x109238bc0930621 0x11c0c4463f8c7e 0x148e21b85228e33 0x238dc44105d1)) (q (w 0x1144000444f889e 0x111e223800088a3 0x2224c4490001 0x11f404440018896) (w 0x11f623f80888897 0x22223fc4810111 0x121404444818906 0x77625e81dc8113))) (q (q (w 0x1092241c53d0849 0x13b423544258a72 0x11b625c846c88d7 0x111a242c5270911) (w 0x14a423e44478a52 0x77629481dc88fb 0x11fa224c51f0891 0x147c25f447f8a3e)) (q (w 0x628380008913 0x1182240c5070901 0x1384227446189c2 0x12e627084c0889f) (w 0x114224dc4b10935 0x10cc37244518962 0x12f621987108963 0x12fe13682630971)))) (q (q (q (w 0x133c14e806f049d 0x130637085370cd2 0x1bc2270c1f70e29 0x72c1f144ed809e) (w 0x1964290838f0816 0x1094370845d08ae 0x147e0c881cc8a0f 0x1922293c1ed0c91)) (q (w 0x612294c3270652 0x1174259453980ba 0x1b9631483908a7b 0xdca24cc44f0931) (w 0x114a378c41f01a6 0x77c25d4711833e 0x1c7633486e08e2b 0xed238fc2b70d95))) (q (q (w 0x14f40e843b587b2 0x1c8e22884cc8e43 0x934392c1df0d91 0x13435847278496) (w 0x1cae19a839a8e53 0x1c2372c3570dc9 0x1af2396c62d08b2 0x14ac206472f8452)) (q (w 0x14f629e81cc8e63 0x103427683a70531 0x1cd61d3840c8e67 0x18ca39bc02104b5) (w 0x12e427d4739820e 0x1cf622884fc8e77 0xcbe23e84f9065d 0x13e61b183610c91))))))) (q (q (q (q (q (q (w 0xe321ccc39903b5 0xd5c1c646298c52 0x1bc6378841a8e7f 0x1cce15b804f0e65) (w 0x1d0602682b70531 0x1d0e1a280c706d1 0x1ae23a2c4c90459 0x14141b246b983ee)) (q (w 0xf9c09783c886cb 0x142437f43c987c2 0x1bfe1e883b28a0b 0x1d1e0fe81fb0411) (w 0x924126800f045d 0x137c16344c98992 0x13c418442c78912 0xd9e10083668913))) (q (q (w 0x7ee10081fb0689 0x26226fc45309f9 0xdfc1a944f1891a 0x1d2e1dd83b28e93) (w 0x1c2278c44f09e1 0x4741d9449d893a 0x1d3e0c985308e9b 0x9223a8c3fb0e91)) (q (w 0xf74206475383ca 0x75c03480448eab 0x83c1b0838c80d3 0x1d6608f814e8eaf) (w 0x73200fc01f0089 0x2fa3adc3e50d22 0x1d7623f848f891e 0x103a39dc73b0661)))) (q (q (q (w 0xb040cc82e70c7a 0x1cae1bd872a8ebf 0x10b23b0c25f07d9 0xb4127476386fe) (w 0x64c0e64765844e 0x1da60c981ce8ecf 0xfaa3b5c02d08a1 0x6cc210476d87a6)) (q (w 0x6bc20f476f86da 0x48c0c1477187a6 0x14dc28983a88ee7 0x1dde09e83d68eeb) (w 0x1cba3bcc33b07dd 0x100c216472f8442 0x1df611187528ef7 0xf3c1f6453b8a76))) (q (q (w 0x1e06069841e8eff 0x1cfa3c1c02500e1 0xf3c3a6473f842a 0x1e160d481d48e9b) (w 0xcf2399c1990e65 0x1ddc0eb47878172 0x3ac23e84928f13 0xebc09583ca81d7)) (q (w 0xdb420e412b8752 0x4e409e81848927 0x1e2e1de840c830b 0x1e3607280e708a5) (w 0x1e3e19480950621 0xf1a3c8c07903ad 0x8e611c84b90a36 0x4523c9c02f0d89))))) (q (q (q (q (w 0xcd418b4497892e 0x123a3cac42b066b 0x12e428d448f8892 0x139e27382e88a37) (w 0xba41f3838b03a1 0x117427586130966 0x92a1c5c62d0a6e 0x88c12446138446)) (q (w 0x1e661e983ec8f2f 0xfb23cdc45b02f9 0xf5c1f547898f12 0x1e7e092814e8f3b) (w 0x1e8609a813d0765 0xa623d1c3ff0305 0x85417347a5809e 0x162c0da855a8f4f))) (q (q (w 0x16223d4c2af0562 0xcb427c47ab82da 0x144228432b8656 0x5940ce81cc8f5b) (w 0x734097840c8f5f 0x14c22747b1833a 0x6340b181cc8f67 0x61c09a81888f6b)) (q (w 0x1ee607880dc8f6f 0x60a3ddc135083d 0x146c1e4411d823a 0x146e0db81d68793) (w 0xa6a3dec0b50145 0x4e409047bf83ee 0x102a090c3b90762 0x4e41dc47c186be)))) (q (q (q (w 0x54a3e2c3b10f87 0xcf41f547c78142 0x1f2e1fe81208f93 0x10b23e6c3f30859) (w 0x43c1d647cf87ea 0x1f4e28883ac8fa3 0x1e123eac10f0289 0xde41a947d781fe)) (q (w 0x107406883728fb3 0x1f761ab840a8fb7 0x60a3efc3070755 0xf341d847e187f2) (w 0x166c025856c8fc7 0x1f9e16082e48fcb 0x120a36bc43d0dad 0x124234dc1930d36))) (q (q (w 0xd4a3f4c0bd089e 0xffc09147eb8806 0x36a0c0c1870302 0x6cc3b947ed86fa) (w 0xdb61b6834e8ee7 0x2443f7c50f030d 0xabc15885728fe3 0x1fae1c087ea8fe7)) (q (w 0x152a3fac21505d1 0x8223fbc5df04fa 0xabc36947f983ee 0x159416085e08ff7) (w 0xef42ee47f38fe6 0x1ffe18385808ffb 0x382400c1f50d91 0x1fcc28648038702)))))) (q (q (q (q (q (w 0x1fce1b9841c8a1b 0xf5c402c70107d5 0x4b40fe852687af 0x10241c680c90156) (w 0x149e218838f0816 0x752403c321071d 0x10141514809835a 0xd5c31442a380b2)) (q (w 0xce418c46298862 0x17b421c86089017 0x188c212466b8cd6 0x9c42a14623860e) (w 0x9c42e1480d8b3a 0x16241388540901f 0x9a4138854c9023 0x155c13585ea9027))) (q (q (w 0x9f42a448139026 0x204e40985d10b92 0x53a40ac1f70bf9 0x9742da48178272) (w 0x206e0f283129033 0x75240ec2a90541 0xbf240fc0ed037a 0xe043e748218416)) (q (w 0x208e05a80de8f9f 0xcec34248258172 0x20a608c8090904f 0x148a415c3830859) (w 0x8542c2482d8c4a 0xe5e0688396905f 0x146a3b8c3f90ee1 0x1fc36e451b80ea)))) (q (q (q (w 0x1da621a87689063 0x1d323b7c3f50edd 0xfcc3f1474d87fe 0x1e2e217878a9067) (w 0x1eba34fc4310d3d 0x10f43d347af885e 0x1cfe21e873e8f4f 0x209a41ac37b0669)) (q (w 0x10dc41648278116 0x186e217861a905b 0x1ec2222c4310889 0x10e427347b1886a) (w 0x141e217850689cf 0x1b523e2c3fd0f89 0x10c43ab46d5887a 0x1d7e219875e8eaf))) (q (q (w 0x1a6a3a7c4350e9d 0x69c1ec469b886a 0xe0c33a4837835a 0x20ee18383109073) (w 0x75241ec09b01b5 0x26c048483f8372 0x37a421c0db1083 0x4d409248458126)) (q (w 0x211e0f285f6824b 0xdf4050809b0cfd 0xeda424c37d01b6 0x196434f484b826a) (w 0x284402484d89ca 0x21460de8090909f 0xc7218cc3410631 0xc8430443418706))))) (q (q (q (q (w 0x8542df48538bee 0x215e245809690ab 0xeda26fc4df0661 0x4e40a848598236) (w 0x6643c5485b87d6 0xdde1bb834e90bb 0x17a42ea86130b91 0x21860fb829c90bf)) (q (w 0x1712431c3bd0ba5 0xd2a432c5c1077a 0xfcc37f434b83ee 0x219e01981508dff) (w 0xa7a434c36f0841 0xaa414f486b85b2 0xed634183b490db 0x2cc05c87590f39))) (q (q (w 0x21942e14759811a 0x1e16076878490cb 0x21be30183bd0bfd 0x1a32257c481095d) (w 0x3cc0ea48718222 0x21d6013861290e7 0xd4a408c8110af5 0xc841f148778702)) (q (w 0x21ee02e818690f3 0x97243ec04908a1 0x21343d3487f8042 0x1c0e38183ec909b) (w 0x22061be80fd01b9 0x6240c381b11051 0x1e8e08f87a28313 0xc7220ec3f90839)))) (q (q (q (w 0xf5420e4883884e 0x1072443c373110b 0xdca444c87706e6 0x344442488b86a6) (w 0x3441a74885910e 0x223e050814e911b 0x1e2a448c09f0639 0x1032296c42f0a5a)) (q (w 0x1174295874b8e96 0xb9431e878a9127 0x1e2e19d879c8c7b 0x1cc23cec2dd0859) (w 0x2dc034473188ba 0x1a604181db05fe 0x13e4195826d07c1 0x20c0ed40b7885e))) (q (q (w 0x51e08781468657 0x54a44ac3fb0859 0x12c2b248978136 0x18e61fa86389133) (w 0x1994428c1b910a1 0x22761e683ea9137 0x226244fc1f70ba9 0xcec1f5489980aa)) (q (w 0xdf435f48a19136 0xcec33288a1082e 0x7dc35a433b9136 0x1ad60d687e0882f) (w 0x15221bcc3790c71 0x187231cc02f004a 0x10e431046bf8872 0x226e026855c8fc3)))))))) (q (q (q (q (q (q (q (w 0x22862a180270b21 0x18e42a080270af5 0x754209839c8af7 0x6e40eb4413884e) (w 0x41608284128c73 0x522209c4310849 0x12c3c148a3805e 0x229e0ad81cc914b)) (q (w 0x22a6053812f0111 0x172242fc4d110bd 0x1f42455c2dd005e 0xeec3b047d18446) (w 0x1c823b0c40d05ca 0x18941f148ad82ba 0x1c460ce87108c4b 0x130a457c78d0a39))) (q (q (w 0xf1a458c2bd0572 0x1b621e3c12f115e 0xe943cf46d984f2 0x137e05884de915f) (w 0x1c2448c8910121 0x14041a348b38042 0x9cc13c84f8916b 0x22e61608562916f)) (q (w 0x117429587550c3d 0xfb2344c45d0d12 0x27440547558512 0xd9623f83649017) (w 0x120a45dc04b0ac5 0x14a4188479b8f36 0x1d2e32c874a917b 0x1a3245fc2c10c39)))) (q (q (q (w 0xabc24e48c180a2 0x1e92461c43300aa 0x8d41e547a58562 0x1216242844a8797) (w 0x23161f983cd083d 0xcca43cc43710f1 0x7ae188831503d6 0x110a18ac0510885)) (q (w 0xabc20643338056 0xeac1e583ae918f 0xe3c0f783308797 0x7be06480cd0722) (w 0x1d2a198c3f7053d 0xe3e02a864f055e 0xa02327c1f70e09 0x22720eec1dd09aa))) (q (q (w 0xcf43b642818f0e 0x1bfe08d86fe89ab 0x1e7a3a5c0930625 0xef42b9476d8136) (w 0x5742ad47878ade 0x45e24c81169193 0x126630482af0bbd 0x15a465c2690b85)) (q (w 0x1d8202bc44908de 0x11cc27184750cb2 0x11be07188448893 0xee208bc011022d) (w 0x10a40c147618852 0x68e25781a2908b 0x55422544af8252 0x233e2148352919b))))) (q (q (q (q (w 0x242468c0e301b9 0x13435748d38d06 0x235621885e68d5f 0x372398c2af0e61) (w 0x1eac2a048d781de 0x1a8c2a247ab8a16 0x3d441e450b8a16 0x236611982c68d47)) (q (w 0x90e26d82430531 0xc6018844708d1 0x11a621481b30305 0x187c31682430e59) (w 0x1abe15886ae8487 0x1cb426882930495 0x1f8a46dc62d0c3e 0x6cc43447e38852))) (q (q (w 0x10a41d848698852 0x237e0d9809091bb 0x140a467c42b119d 0xaec26145038886) (w 0x97c12c42bb857e 0x9cc33042bf8042 0x238e0ae853c91c3 0xa1c472c03304b1)) (q (w 0x23a6414815091cf 0x1cb2121c0550485 0x24c40d48eb80aa 0x18ce31986ce9037) (w 0x1e7a476c1070dd9 0x24c0a948ef813e 0x171c017857c91e3 0x23d602984ba91e7)))) (q (q (q (w 0x187433481f90535 0x1b247bc2ad0dc2 0x1c4445840098012 0x23ee017857891f3) (w 0x237a422c1231089 0x4e404848df835e 0x23fe02a857491fb 0x1e7a004c1c30011)) (q (w 0x24061f78487016a 0x6e00d81c100d5 0x1bb20e0c2dd0b6d 0x10ac18e4903821e) (w 0xa6c3978298920b 0x232646485708e5f 0x241e0878223075d 0x17623f1c7e30b81))) (q (q (w 0x157a484c5fd055e 0xf3c1f5455f8c76 0x242e10f84ba8c77 0xe72486c2b10d95) (w 0x1914204439d81a6 0x1664486855c8813 0x40e08180908c8b 0x482486c4330b89)) (q (w 0x10e42e1490f8852 0x1e8621487a09223 0x244e21e84330c05 0x170248ac6390121) (w 0x22ec2c8491791ba 0x246621583169177 0x236e135802711b5 0x27c19c889d0f3d)))))) (q (q (q (q (q (w 0x246e03c8652913b 0x24762ef80550b39 0x182235ac8290d69 0x151a48fc55904fa) (w 0xb743fb492184fa 0x174a3fbc2e11026 0xb8428682dd1172 0xe001803a9027)) (q (w 0xb9417382150c21 0x19cc3cf403b85c2 0xde01b81509173 0xf223c8c1bf0f21) (w 0xff438443c98476 0x249610a86209247 0x246a493c1b70121 0xe740ea491b8376))) (q (q (w 0x17821cec42701fe 0xee2494c59f00aa 0x97c12d492b87fe 0x23be04688ee84b7) (w 0x1a1a3c5c08d0f15 0x6f4249468788ba 0x24b61e688048927 0x1d8a343c3210d0d)) (q (w 0xf54249476387ea 0x8641e4449387ea 0x187c4168521042e 0xf26190845d0fc2) (w 0xc6a497c3cf0121 0x164a04fc09f0672 0x1e7a18dc55d009a 0xfec384493187ae)))) (q (q (q (w 0x17e443787de9267 0xef43ee49358bfe 0x17c42fb85f30bde 0x1b3c36285648be7) (w 0x24e61ab852e926f 0xed249dc25f0e6d 0x20b21dac3ff023e 0x6ec338493d877a)) (q (w 0x24fe1fe83b08ce3 0x163a455c2d91155 0xff43ce41b5836a 0x250619c89188f3b) (w 0x201a249c08f0925 0xcec3c54807886e 0x21e04381ee8f17 0x11220f7c4330e61))) (q (q (w 0x10e436c44498866 0x1cc621988c68db3 0x2272463c08d1201 0x10ec456489d811a) (w 0x1b9621886e4915b 0x17c21c7c433071d 0x1a92480c601126a 0x154c30085cf10de)) (q (w 0x250e13485b4926b 0x1d660d387590121 0x21b61fb886d0c3d 0x1752410c2a91041) (w 0x20342c847338e66 0xa8e16582a2901b 0x175a3acc0cf0eb1 0x2516126861303ca))))) (q (q (q (q (w 0x201a4a3c2cf0ac1 0x26c06c494986ae 0xe0406d494b81e6 0x20a401b494d8136) (w 0x254607c81d4929f 0xc6605083830631 0x178a469c40311a5 0x17b42f485e7127a)) (q (w 0x16441348594927b 0x125e00084968b23 0x14fc2aa885d0ab1 0x102c15b878690bb) (w 0x1e1e20587fd081e 0x76a3fec1b70cbd 0x1e42b4495381f2 0x208434f46e38dc6))) (q (q (w 0xe0444a48218c52 0x255e1e485ec92ab 0x1b8e2fb86e30bc5 0x25662f682690ba5) (w 0x53a0ddc1bb0ca5 0x182c31246538e2e 0x179c2f585ed077a 0x20a40c1460b8bd2)) (q (w 0x16f44a485be8c4b 0x117428480e30b76 0x16fc43287dc8e2f 0x1c5c0ea818b0b7a) (w 0x17142e1845d0a56 0x1dee1c0877a8e2f 0xed63bd83b50e2d 0x18a2306c60d0dc5)))) (q (q (q (w 0x24c18985bd040a 0x13d41908125029e 0x24c45e46e38a6e 0x42c3ba814f0466) (w 0xd741af8307020e 0x24042cd852d0816 0x1b8c2ff886f0bf2 0x14ac28884f50be6)) (q (w 0x62c22e86e10a6e 0x13d409286528be7 0x17dc42983070a6e 0x17fe30386030bfa) (w 0xc4419283230c91 0x7ec05d88b90126 0x103c1a383c30782 0x14ac27b85010816))) (q (q (w 0x11742098357060e 0x18042fa859d0bf6 0x62c2ff85f30c0a 0xc4607c83b503aa) (w 0x2ac23f849501d1 0x304410825f0d0e 0x1a7c19081c70a1a 0xd5c0c5840b078a)) (q (w 0x24fc42c81c900f2 0x7540c5840b0776 0xd5c40380e303b6 0x71e01086c481d3) (w 0x46c3e281510bc2 0x255a192c59f0cbe 0x5ea1e0c5ed123e 0x12c01083c58d42))))))) (q (q (q (q (q (q (w 0x120c22d847b0d9e 0x1d403e83c088ff 0x7540c5847f0ae6 0xe942cf832503b6) (w 0x1762192c48308f6 0x46c3e28151038e 0x15aa0e3c5990cbe 0x7540c5847f00f2)) (q (w 0x3a42cc81c703b6 0x11ec284852b064a 0xc441da848308ba 0x163a074c5bf0b76) (w 0x1f430641c7876a 0x3a607485c28623 0xc962f487330acd 0xb9413e807f10b9))) (q (q (w 0x10b4200850d064a 0x120c22d80e90702 0x19a422e852b09c6 0x71e04281c70dc2) (w 0x14ac3c3835506a1 0xe04216840108ba 0x71c07481d70316 0x1b6a0e3c0e912aa)) (q (w 0x2142ac85ed0a1a 0xe04216840100fe 0x18ca192c45d09c6 0x11ec19281d7024a) (w 0x25542cf85730906 0x49607483b5038e 0x20b20e3c08d0ed9 0x9f6432854704fa)))) (q (q (q (w 0x9dc192c4f90a4d 0xef40b7816704fe 0x182c2f4854d127a 0x115c190852b04fa) (w 0x1d4209831108ba 0x1ff40ed416780fa 0x4940b3816f83ae 0x9f42f641678b7e)) (q (w 0x17dc301807d00ea 0x24cc092816702de 0x3a641c85c301d2 0x1efa092c04b02f5) (w 0x3720b3c62d09b6 0x3a413ec37d01f6 0x6b4341888481d3 0x3a440480e907f2))) (q (q (w 0x234c079894c8623 0x1e8c07483110926 0xc4607481ad0cca 0xd4618381e50df1) (w 0x2441dac1b912a1 0xc44074881f038e 0xf0634080908623 0x18042e782690bcd)) (q (w 0x11fe2c8859c8827 0x1bfc40f894b0121 0x2452074c0e90622 0x207c04843118caa) (w 0x125636785688927 0xc040ec83970841 0x16d21cbc2cf037e 0x1c1c2da44f98066))))) (q (q (q (q (w 0x201a293c2690a03 0x1e342298531019a 0x5ac0b2823b0986 0x11742848687105a) (w 0x2603980088b23 0x187c10b82190b21 0x3a42d085270fc2 0x21da10bc5bb05c2)) (q (w 0x21842d2421987ea 0x85c2df45918b56 0x12c42e242178b86 0x16ec29d85c08bd3) (w 0xb8438385b504d2 0x17fe0b686a48be7 0x85c1be87cd0bd1 0x1c1c2da82690be6))) (q (q (w 0x32c29445e985c2 0x1d3c3d783e10816 0x12cc15c83bd0326 0x7f422e852b0a42) (w 0x20f22f9c6210c3e 0x16da305c37d01ee 0x12cc3ad45e98bd2 0x207430f460d88ba)) (q (w 0x18ce17085270bd2 0x199a329c1390f75 0x88c3fd466586fa 0x16dc2e085c50b6a) (w 0xb843838943008e 0x9a431e46678c66 0x16842da81a10582 0x158438385c10b8a)))) (q (q (q (w 0xb84074866700b2 0x17cc2dd46338c66 0x163c2e085c50b42 0xb8407486330a4e) (w 0x9a417085008be7 0x16ec29d85008c67 0x18cc17085b70b82 0xb8429385f310da)) (q (w 0xb84332892285c3 0x170c170c2170bd2 0x149e113890a8a03 0xe5a1e2c4a90789) (w 0x129c34b439780fa 0x12a614185c2894f 0x1f522f4c1a10d3d 0x142c2bb45f38126))) (q (q (w 0x10dc21786028a17 0x17f43df85e08c67 0x16f420b85b68ccf 0x10c430046818042) (w 0x15414c4683885e 0x176a26cc6c509b2 0x1a042c7464f8c9e 0x10a41fd83ff04ba)) (q (w 0x23b444946a18552 0x1b6e1be842c8d4b 0x13e0cc804f0d49 0x1a960af80950291) (w 0x10261ab84090f7d 0x76a1c7c4a5071d 0x18cc30446a98d52 0x1b8e10a85da8c67)))))) (q (q (q (q (q (w 0x1b02327c64f0bf1 0x14cc38246c183ee 0x1bfe07e80de8a67 0xea38bc9110b71) (w 0x18c42d6403b8cda 0x12940c8817a8c63 0x1b3c0eb84750b42 0x94c12e82f90042)) (q (w 0xb4c2b0841905b6 0x16dc02a810705aa 0x1aae16d86aa8d9f 0x14ca168c70905a2) (w 0x19bc340825904be 0x16dc2de81f70b72 0xec07d88488a67 0x135c29984e30d8e))) (q (q (w 0x10ac1a685bd0f7e 0xf3416787070b72 0x1b3c16884150832 0x4841dc83b100aa) (w 0x1a8415481730b6e 0xd3634186328077 0x15c42c4804d0f05 0xe0c40544d78aae)) (q (w 0x18ce05c80da8a67 0x19be48988d50bd9 0xf92340c02b08a1 0x10ec341c6ef057e) (w 0x1acc2bc85a10d26 0xec41dd83b9020e 0xbe40eb46c78b86 0xb4c373828c8d9f)))) (q (q (q (w 0xb4a146c2530d9e 0x1b1c14682db0f22 0xb441d88419079a 0xee350803b0b1e) (w 0xa3621a871d0e3d 0x75417d80d3073d 0xb4621380ff03b6 0x21421483990601)) (q (w 0x1682169c3b107d6 0xb4c1ccc5c5086a 0x40c1cc42d39066 0xe741cc41038d0a) (w 0x20cc21383fb0206 0x40e16983e9079e 0xdf41cd82f10859 0x40c16983e91066))) (q (q (w 0xec2081c1030fb2 0x34c0ea42d3925e 0x76a1cec0ff073e 0xe7421680ff05ea) (w 0x1de41d883cf0122 0x10a404282fe873b 0x40e1be8103073a 0x170408188330731)) (q (w 0xe760f2824e8207 0x6662b481990b2d 0x1a86419807d05a9 0x244350867105a9) (w 0x20cc1cc877f0ef2 0x10b2350c5c10206 0x170435083fd05b2 0x2443eb805a8d43))))) (q (q (q (q (w 0x1dfc3bc82cb054e 0xb5403e86708d8f 0x10ac21386c705a6 0x20cc1cc87790d42) (w 0x242169c5c10206 0x19041d883cf0d5a 0xbe42e088330732 0x191a16ac10305a6)) (q (w 0x3fc49381d71096 0xe6c1f481db03ae 0x109c1fd83ff0c82 0x1704419839905aa) (w 0x40c16982f705f2 0x40e02d82a681ff 0xfb2169c2d90db5 0xe9419d81d50eee))) (q (q (w 0xe7a16ac0fb01fe 0xb440ed82fb06ea 0x3ec19d8401084e 0x28a168c2d305aa) (w 0x36c19d8827066a 0x28c3f5868e85a7 0xcec0ed807d0fda 0x1fb2169c2d3066a)) (q (w 0xb6c12942d58f7a 0xb4616885b685ef 0xbee03886c51135 0x211c0f287410ad1) (w 0x19a4267824f0446 0x20d417d847508ee 0x1f407f833b0446 0x137422d84ec866b)))) (q (q (q (w 0x15640a88741020e 0x15ec45080270a7e 0xb4411183350042 0x3fc041807d047e) (w 0xbdc2da42d18676 0xa0c2da42f785a2 0x253a168c2d105ee 0x14e217bc7d70f16)) (q (w 0xdf416943358852 0xb4435582f701f6 0x3fe04180ff074a 0x1dca168c4310b7d) (w 0x9ec26142d387f2 0x205c1f6427584ea 0x83415682e684f7 0x1184005800285ef))) (q (q (w 0x3341918089089e 0xe441c9812d02d2 0x11b422b81cf03a2 0x1c6c27784e9096e) (w 0x11421bac2150c32 0xdf43dc43998046 0x16602c8188879f 0x62611980130975)) (q (w 0x8f611e800b0975 0x1c21ffc37b0d85 0x2e011803d0016 0x157a011c2230d6d) (w 0xa72230c055009a 0x129c3e8446d8446 0x14e616c85b6894f 0x16d22afc7990121))))))))) (q (q (q (q (q (q (q (q (w 0x22042df461985b6 0xda221fc5a1087e 0x43c2cd43698a06 0xda605d83688c83) (w 0x52a285c7ab0a15 0x94c2da4647821e 0x1a3e164886a8ce3 0x88c12746a187ee)) (q (w 0x165428f85668d87 0x164a2b3c43f0b4e 0x2232363c93705f6 0x18d2367c42b0852) (w 0x18d6212872108ae 0xfba027c2b7009d 0x134412746e78e16 0xb3c03e864a8e0f))) (q (q (w 0x3440ea470b8852 0x10a40eb82ef0842 0x1b2c2b0471f8366 0x1f4c37047338b7a) (w 0x16d42e082230eb7 0x107c21f83bb0edb 0x10a40d9871f0a72 0x23d414e471f85b6)) (q (w 0x77c33482b50566 0x7dc26086e10d72 0x10a443986248ee7 0x1dca312c1a70f0a) (w 0x81c12747738446 0xd242124777853a 0x1e0e15782e48693 0xcde19b837b0741)))) (q (q (q (w 0xd5c218845d0dd1 0x36e05180da8dd3 0x6743c3c00d0899 0x127c0e681450292) (w 0x120c07380e5096e 0x4a43c3478b8e42 0x127c0e681450292 0x120c07380e5096e)) (q (w 0x4a422647878e42 0x18a61908628889b 0x1eae04783d30fe5 0xfe40d786cd0839) (w 0xcbe057832e883b 0xd220a0c14103d5 0x16bc2c841eb83ee 0x164611188608693))) (q (q (w 0x161c2d7c57d0b06 0x5f405d868c8f73 0x130a0bec6e1094a 0x13823ddc26104ce) (w 0x184c2be44e18c7e 0x1f1621988be8f7b 0x1a323e6c1e50dbd 0xf405680c90262)) (q (w 0x2e01f81d10016 0xd4a056c6ad087d 0x2c0e641318802 0x97c353830e8017) (w 0xc1c29b87cd09ea 0x10fc37046a783ca 0x16740ae858c8d5b 0x176c02a859a8fa3))))) (q (q (q (q (w 0x1f5e10083648fa7 0x76a0bfc10f02fd 0x8ba3acc1d70eb2 0x1f66126824f0462) (w 0xccc0bd818d0895 0xc5446647dd80de 0x4243ee872d0dde 0x72421f848308b6)) (q (w 0x1f5e06587d68213 0x7440c781590211 0x10fc22e84b3039e 0x5d40e647dd8392) (w 0x10fc05280ab028a 0x2140ec41758392 0xb3c03b830083b3 0x37405988028603))) (q (q (w 0x1b3442247e18702 0x10ac07047f3883e 0x16e23fec14d0ff7 0x151c12f84a906ea) (w 0x1a9c2da84f90ce2 0x841ed843f0b42 0xdd43c2865c86eb 0x16ec2df80d901c6)) (q (w 0x16f4070838306fa 0x17040a681191006 0x1b9a070c7fd023e 0xdd60d688090172) (w 0x1eea250c4a10bc5 0x79436144a988a2 0x118623085a489f3 0x19762ee87df0bb1)))) (q (q (q (w 0x1a9e3e686770495 0xeb61d682230cb9 0xf0232ec8730121 0x1e1408c83c18856) (w 0x198c31288408d87 0x1896361814f0852 0xee215879d0075 0xed643983b50925)) (q (w 0xed40de81b90781 0x10ac214888a876b 0x10a438481c68cc7 0x4d44a846c38122) (w 0x15ba3cec8670dcf 0x13b6083811b09da 0x116c27688b302a1 0x1b4c277822308f6))) (q (q (w 0x1542da826905ca 0x15be08d815089db 0x1abc11180210c0e 0x25642b985d30da6) (w 0x146c3ce805509da 0x13b61da85c30cd6 0x170c33589210c3d 0xed436184ed076a)) (q (w 0x1e40b744ed8c4a 0xed414784ed0a1a 0x37203cc6250b1e 0xed6076816f8856) (w 0x1e2276c7090b81 0x10ac33a4079876a 0x143e215850e8c0f 0x1f9a357c6e702a1)))))) (q (q (q (q (q (w 0x112427185c304d2 0x172c21982c108e6 0x165c2fb8569092a 0x1f32160c5b90c4a) (w 0x22ec396444984d2 0x18942e1866b0892 0x62c0db82c10b72 0x8407c883f03aa)) (q (w 0x10414542c18d5e 0x4f435782c107da 0x18f2020c0f903aa 0x19ac2f085dd0fee) (w 0x1e841f685c300f2 0xb7412880331026 0x6dc09e8041047e 0x3e441f81d50316))) (q (q (w 0x10ac33a86af0b72 0xed41e0404192a6 0xa043cf40418082 0xabc12140798166) (w 0xa061f483b6836f 0x254a145c28907dd 0x6b43ac42c1810a 0xf343ed43b583ae)) (q (w 0x6fc0eb43b787e6 0x1b7418843c180fa 0x16fc21b85c28623 0x18ec380814e8893) (w 0x19cc0eb411b8236 0x177633580e8892b 0x1bb231dc33b0e2d 0x54a31ec72d0e72)))) (q (q (q (w 0xb4a335c14f01c2 0x19ce1b982d3811e 0x10fa357c041087d 0x10d43b340ff81fe) (w 0x10ce2198782886b 0x1fd231dc63b087d 0x10e417046c3887a 0x166202805885c3)) (q (w 0x24d21b8c67306e1 0x10c449c434d869a 0xe2e220838a8ce7 0x1832220c4410d11) (w 0x10fc0e7443b8876 0xf6c170460d8392 0x1a1e21b868685c3 0x1022344c43d1249))) (q (q (w 0xfe43f944098862 0xe76017839c8da7 0x1f02373c0e301bd 0x1f417f4197832e) (w 0x177431d80e880fb 0x10407445dd8082 0x3a42ee866c81d3 0x170c21785c481d3)) (q (w 0xd3e215834e885f 0x3a64a9808501d1 0x10de2b884370ad9 0x3a22eec0930cd5) (w 0x16e203cc08d00f2 0x2274074463b887a 0x18e4048807980f2 0x20cc3cf466d83b6))))) (q (q (q (q (w 0x17b2380c0e9107e 0x2142dc4739810a 0x2b433685c48eb3 0x2b6218843d0eb2) (w 0x202440f80b30d69 0x2b433583b50e72 0x16fc074843d0862 0x2341a084d4815b)) (q (w 0x4f442743b581d2 0x75c0678091092a 0x16ea218c0e903b6 0x27c2da825f0f9a) (w 0x76c05981530042 0x3a421886a90506 0x1c0204fc085015a 0x20fc40481bd1082))) (q (q (w 0x135424940ad83aa 0x2420dec0e900f2 0x1e440f80a1076a 0x10b203cc0ad037a) (w 0x3a4335862501ae 0x1e603c83f9015a 0x24c40e381390f91 0x19ac0a7883900f2)) (q (w 0x197c06c40ad81d2 0x20e407480ad0236 0x8541ab875e815b 0x16fc2de858f0ac2) (w 0x246c3c285b90b8a 0x1e4074811b0122 0x27c41c80ad0136 0x46e09e895081af)))) (q (q (q (w 0x201403c80d707ae 0x35e05680e91072 0x1e43bd811b1261 0x201406b8381112a) (w 0x27c0208839015a 0x16a020c27d01d2 0x16e14f82a700ce 0x1d6c28883ad0ced)) (q (w 0x1e613584b080cf 0x27e2a580250af9 0x199a056c15d0ddd 0x5b42ce40d79252) (w 0x1d40dd40e98a86 0x27604e831c8237 0x96209ec16107c9 0x6ee18b83b107d2))) (q (q (w 0xd5c10a82af0889 0x16f42db85c50b7e 0x20cc1dd8919063e 0x20d43f582dd0762) (w 0x21a431341bd8852 0x10ac21480910e12 0x10ac04e81bd0076 0x218204ec2db0b72)) (q (w 0x1e0420d41bd80aa 0x10ac1b7862684b3 0x1084067864c863b 0x10ac21483cd063a) (w 0x5340dd40cf8076 0x6ee214842b120a 0x6ec1ec80cf1121 0x10a41d887610856))))))) (q (q (q (q (q (q (w 0x276214809d0242 0x210a067c0b302a5 0x2e404581bb8856 0x10a4128870907de) (w 0x176a128c09b02a6 0xc7615785d70c52 0xeb621588d70121 0x274051425184a2)) (q (w 0x17821dac08b04a2 0xed43fd43d9902a 0x24407a80de876b 0x16e21f4c42b076a) (w 0x11e4308441b85b6 0x13ac12f87a71062 0x1a14337862d0c3e 0x1434059842b016a))) (q (q (w 0x6ae05981d50356 0xc740eec15b03b9 0x85439f83230f16 0x175c2be85a50d12) (w 0x142415782b9057a 0x5740ee431d88ba 0x1fe4155878703c2 0x16cc344821505ee)) (q (w 0xc742fb85e10b16 0x18b427584c71212 0x77631684eb0f4e 0x7b400982310e89) (w 0x10cc25e86bb0536 0x176c0fb82f7055e 0x13ac0ee85f90c06 0x6ac370862d0cd2)))) (q (q (q (w 0x2d405986850cde 0x24c0b9842b074a 0x8fc1f4841b0122 0x233c04e82db05ba) (w 0x94409083b504a2 0x1b4433f40b38852 0x10ac045836f01e2 0x276059809d0076)) (q (w 0x2420d5c90f0376 0x27604e81ab01ee 0x11642c686c50b49 0x33c010862d0a62) (w 0x1abc215884301c6 0x225a067c08b0082 0xdcc21041ab8066 0x2cc01d80cf0316))) (q (q (w 0x22c16d809d05ba 0x3440b7409d8852 0x10a42878421019f 0x2cc04e803b0122) (w 0x2763e885748077 0x16142d6815d0c01 0x233c01d890e81a3 0x2ce41980b28077)) (q (w 0x1a4c32f883703a9 0x16e42bc84390d06 0x1acc05982db0b86 0xeec1dc81070076) (w 0x180201dc4290762 0x34c36840b38d12 0x5543c640d3918a 0x7760ae84348377))))) (q (q (q (q (w 0x1f0c46e42518bbe 0x167a01dc03b0852 0xc7633c855d0342 0x1aa191c1930881) (w 0xd3c181406b80be 0xdbe0178580869f 0x166a1dac2150b59 0xc7c3a543e9842a)) (q (w 0x9240f2836e8837 0x84445842498496 0x112a218c2e505d2 0x2ac20787b10196) (w 0x1d72219c1cf039a 0xcd20bcc1790186 0x61a19ac0450cfa 0x4ec19a443991be))) (q (q (w 0xbea00fc045003e 0xbbc02180210c5e 0xb3c29c843f05d6 0xbac17782d9003e) (w 0x1542ae401f859e 0xd4c3994043809a 0x170431e8120808b 0x16d415484290046)) (q (w 0x251c0c8805505b6 0x16842c78539087e 0x1402e84388047 0x8c16782d90852) (w 0x226418d4005803e 0x11d43348044803f 0x15842bc804d0dee 0xb6421584290b6e)))) (q (q (q (w 0x1042da82cf0552 0x1c2002c2db000a 0x8e14c84dd08f6 0x14020857b0552) (w 0x77c400404585b6 0x11d432886690536 0x161c2aa86f704e2 0x16d415480450446)) (q (w 0x11616d80050082 0x18e202ec4d90b39 0x10641d8413b85de 0xa6621482ef03ae) (w 0x114302822300b9 0x1aa40eb810d0086 0x1042bd85b50552 0xbbc17580050b6e))) (q (q (w 0xa6416d82d9059e 0xbbc32a813b0122 0x8c02685608087 0xb6c2da85c10446) (w 0x151a011c2cf0552 0x140118619004e 0x1bba011c2d90b6e 0x15e4013850b020e)) (q (w 0x151c359892b1066 0x1b2c2a84045887e 0x9c26d854b0a7e 0xb6c2da872d0c5a) (w 0x10fc15482d9003e 0x17616780050086 0x16d2086c8dd0045 0x1416d805d008a)))))) (q (q (q (q (q (w 0xd3a002c0230086 0xbbc214810d082a 0x16176800505d6 0x12dc0c888d1039d) (w 0x163c21585610906 0x1c741a44023887e 0x8c2d04043887e 0x3dc42181208047)) (q (w 0x482022c08b011a 0x1c4c34b405d8082 0x76a086c475094a 0x8c0808023010a) (w 0x21432589148277 0x8c09d8429000a 0x21602a85b68047 0x1042bc413b85b2))) (q (q (w 0x16d409d86b0839f 0x18b422c854705b6 0x4ee01183c1087e 0xa662a5815b0b49) (w 0x166209dc13b0b1d 0x14d409d42ed919e 0x17c03642ef8046 0x1dc16c806d81aa)) (q (w 0x1421080230276 0xdac33140d58852 0xbec022837285f7 0x107c1ea80d50122) (w 0x10a4002842b0842 0xee402a88ec808b 0x10a416c85b70b1e 0x1140c582ef087e)))) (q (q (q (w 0x1542c885bc81ab 0x16dc46781b50b82 0x11417786ad0cd2 0x16d406a82d90046) (w 0xdcc34a404585b6 0xbc0a887b881ab 0x23fc2be41b58042 0xb6402f801a85f7)) (q (w 0x8c09d8077000a 0xfbc28285be8037 0x10fc048877908ba 0x10841aa820b05de) (w 0x4ec03b8289060a 0x11421480050046 0x10a4210806d0036 0x4ec03b800505b2))) (q (q (w 0x129c2bc405f8046 0xfb446380550776 0x121c04885c10b1e 0x16dc02f818b0386) (w 0x4ec00d80450512 0xb6416d85b50046 0x8e111839c8037 0x16d42e085bb0af2)) (q (w 0x2d4316866b09a2 0x1bec1ba83ef087e 0xb642db801b05b6 0x82c1c685be808b) (w 0x10ac412405f86aa 0x121c022809080db 0x116002801b0ee2 0x16d42bd84d10d4d))))) (q (q (q (q (w 0xce405a866b0c5a 0xbbe35385b48277 0x152c2aa853b0a9d 0x134417785b5004e) (w 0x97c14488330c5a 0xb6400d8375087e 0x4ec215831705b6 0x10fc12f82891066)) (q (w 0xb6c16c801b06ea 0x143b88091008a 0x6d439640458036 0x11446780d48277) (w 0x6a06ac429000a 0xf520dac4290306 0x1420f81b50ca6 0x152a0dac0450852))) (q (q (w 0x171c2d285df0bfe 0x182c09142ef887e 0x48c38c813a8247 0x1ab4334843f0852) (w 0x24416d85b505b2 0x6c0da81af035a 0x35606a837901aa 0x15e4083802f0159)) (q (w 0x16842e186b30772 0xb6c056c43f0b6a 0x6b406a80450852 0xf4432e41238036) (w 0x3542148123083e 0x11406a80ad000a 0x11600d842905b6 0x11a4083811f0e3d)))) (q (q (q (w 0x356002801b008a 0x3541b888c50159 0xb6416d887b0e16 0x6cc210876f10d2) (w 0x11421480050036 0x41c3b685b6800b 0xeec3458041087e 0x6cc0c180e104b2)) (q (w 0x1414f83f9000a 0x96404783d507f2 0xfe443d401b87f2 0x6c16482cf0366) (w 0x171c1a885d68037 0x6a022c5df0bb2 0x17aa00dc1b30f46 0x99c15d40ad8166))) (q (q (w 0x23a2059c2e70e36 0x7a426140d5912e 0x7e40ff834481c3 0x16641838596823f) (w 0x4ee3ff85828247 0x4720c1c1f10479 0xeec339411d834e 0x88c02a829c834f)) (q (w 0x19e03386e0835f 0x6ce316862110bd 0x18142ef88750aad 0x134412541b58ba2) (w 0x156449486b083e3 0x187c1ee81ee83ff 0xf7c19241ef8a7a 0x48211ec16502d6)))))))) (q (q (q (q (q (q (q (w 0x179212cc5c107f6 0x22dc273416782ce 0x5ba18dc3870712 0xcd6372832581c6) (w 0xce6159821d0d71 0x130a034c28900d1 0x187c31082ab0422 0x18b427582f704ea)) (q (w 0x1cb4007829c8693 0x3e31684db00a6 0xa760f282690499 0x1f121a7c37d0dfd) (w 0xb43bb436b842a 0x3c2284225844a 0x13143fc80e103ee 0xe6413a40e1884a))) (q (q (w 0x1ba4097853c86e3 0x238a097c78d0e22 0x5dc37743758e22 0x72421f872d0a7a) (w 0xe561ca82d48713 0x1c21cec0410b41 0xef437443c180ae 0xf5641183a087a3)) (q (w 0x1fe21eec107111d 0x64c38143df8c7e 0x14ac2218432882b 0x1086241845d096e) (w 0x198221cc3070d81 0x170221ec2ab055a 0xe3c2e044459066 0x3b408e8090871f)))) (q (q (q (w 0x4761fc880901e6 0x3ec0d683f91111 0xfe407980910d9a 0x47416981ad03aa) (w 0x9c42ef411d8082 0x93412782230a96 0xb4616885c4849f 0x151a169c2830ce1)) (q (w 0x73c21f4469804a 0x124e0ea843e890f 0x170224ac1db087d 0x43403843b98772) (w 0x136631d85be89ab 0x16d226ec1b90f55 0x10441f542d385a6 0xbe420c83ec8823))) (q (q (w 0x139e48685b88833 0x10fc24980fb0891 0xa0c30985b48893 0x133c2af828384be) (w 0x21cc026807108ee 0xcec1db85c101da 0x10fc22486f308d2 0x1584167807c88ef)) (q (w 0x163a03ec005087e 0x474269847b0d8a 0x11a423b807d0506 0x1bcc19d83b70b82) (w 0x1364243843f0892 0x1f621f84490676 0x112208ec33b09b1 0x1f40ea42839066))))) (q (q (q (q (w 0x434452407d887e 0x15942c9854b003e 0x43621f80410afa 0xa0c40485c10d1e) (w 0xe5c379807d01da 0x21cc0488005087e 0x10fc224833b09ba 0xfdc03e85b681db)) (q (w 0xfdc2db407d81da 0xcec03e84d881db 0x10fa03ec43f0892 0xcf41f841d58cba) (w 0x21cc00282f90ec6 0x10fc224833b03ae 0x136403e83f5083e 0x112419d81d507a6))) (q (q (w 0xe041fa836d087e 0x6e432f407d80fa 0x1f20dcc43f00fa 0x1bc20eac43f10a2) (w 0x129c08641d78432 0x6b40df818b1132 0x4360dc843f00fa 0x1f441184110859)) (q (w 0xa0e0dc81d5000a 0xa0c21381ad00b5 0x16e21f807d000a 0x170402d810d05a5) (w 0x1403483bb079a 0x75a02dc43f03aa 0x109c03e84190676 0x6e40ed828300b6)))) (q (q (q (w 0x6b402e405b887e 0x1761f9843f00fa 0xdf441181050db5 0x10fc0dc81d5000a) (w 0x11a402584d480d3 0x1f40df8069086e 0x6e421f805b0656 0x1c5c02dc05d0b82)) (q (w 0x15e421f805b023a 0x6b42c7843f0082 0x10bc02dc43f00fa 0x10fc07d82d080bb) (w 0x16c168406980b6 0x1a6034849480fb 0x1f403480ff09cd 0x14c202dc05d00b6))) (q (q (w 0x16c2cd85ad0c62 0x1adc295873480bb 0x1a602d845d0dda 0xc1415481a711b9) (w 0x23a203ec3350416 0xfba07dc42b11ae 0x118c00340ff904a 0x1ec410e80cb002e)) (q (w 0x14c40328063081e 0x12cc0d082b70e82 0x19a422e852b08e2 0x18b422c87290dc2) (w 0x16c026872d005a 0x1a8c07d8592800f 0x1cb401088f30c7a 0x1f6200bc05b0856)))))) (q (q (q (q (q (w 0xb0c26684c303be 0x133c037842110fa 0x16c02481a10a6e 0x18f42ae4049874a) (w 0x156c35180fb063a 0x10ac39686f70042 0x18e02d862d08b2 0x19607081ed0985)) (q (w 0x13400381f50535 0x17342ec85fd056e 0x16c37086690ad6 0x38614685c4800f) (w 0x124162835d081d 0x171c2f081a1002e 0x1416c803b01c2 0x5e02d845d0a56))) (q (q (w 0x14dc26780650e4d 0x67c05e404980b6 0xad41ae843303d6 0x114422184910092) (w 0x154029806f0f66 0x15942b980630672 0x12cc00380170ac6 0xec2d0845d0a56)) (q (w 0x233c02d800505b2 0x3d40778090800f 0xd4c3b985bc802f 0x10ac21485b70b8a) (w 0x16d402d800505b2 0x16f2024c5c105b6 0x16fc2e288cf00fa 0x12410d82f5000a)))) (q (q (q (w 0x6a4003404985e2 0x16c31640638362 0x180c3b985da80cb 0x1aa05ec05b0bf2) (w 0xd9200ec1c5003a 0x1f42e040e18196 0x3d63a885c080fb 0x16c11183bd0ee9)) (q (w 0x1540c9817a81f7 0xad41b0852e820b 0x14c112410d80b6 0x43c0aa8178823b) (w 0xfcc090417b8156 0xff42e041a18b82 0x6a61d985c0834f 0x17020d6c3b10b81))) (q (q (w 0x16c0e841b187f6 0x6fe02d82e88373 0x17020e2c05b05c9 0x16c1f341d187e6) (w 0x75e02d83e083ab 0xe420f5c05b07c5 0x16c1c641ed80b6 0x87602d840a83eb)) (q (w 0x1032112c05b05cd 0x16c0e6428380b6 0xa3602d8392839b 0x187a15bc4790b81) (w 0x1acc2e042c380b6 0xb4602d86ee858b 0x1baa169c6fd0b81 0xe9434a42e580b6))))) (q (q (q (q (w 0xba602d84c085cf 0xf92178c05b08b9 0x16c24142f580b6 0xcd602d853685f3) (w 0x109219cc05b0dc1 0x16c35c433b80b6 0xd7602d872c86a7 0x14ea1b6c77f0b81)) (q (w 0x16c3da438d80b6 0xe4e1d287888723 0x18821cbc7cb0b81 0x1d342e043b180b6) (w 0xede02d86228767 0x1dd21e6c3a507ad 0x16c30e43d780b6 0xf8e02d849c87c3))) (q (q (w 0x14ba1f2c3a5110d 0x4842e043e780b6 0xfc602d86ec8243 0x14c21f9c05b114d) (w 0x16c04343fb80b6 0x90e02d8242810f 0x1e6a1fec05b11ed 0x16c46d440b80b6)) (q (w 0x103e02d8902881b 0xd321e4c05b0791 0xe94498434d874a 0x10664aa85c08823) (w 0x71a20fc92d0b81 0x16c10b41c7874a 0x108602d88ea842f 0x23ba212c05b0a01)))) (q (q (q (w 0x16c027442f874a 0x16c17b404f8b82 0x10de02d872085ef 0x1b4a21fc05b0a3d) (w 0x16c0bf4449874a 0x5f602d817c82ff 0x18d2005c05b0015 0x16c3e6445d80b6)) (q (w 0x11c602d877288c7 0x1b7a23bc05b09c1 0x16c0db447980b6 0x120e02d863c836f) (w 0x65a243c05b0eb5 0xa042e0419780b6 0x34e06985c08503 0x14f2021c3a50085))) (q (q (w 0x16c09e449380b6 0xee01d85c0827b 0x2ca218c05b0861 0x16c21940b380b6) (w 0x17e02d805e8867 0x7ba0b3c05b02cd 0x16c03341ef80b6 0x16c1a44067874a)) (q (w 0x6d61d281b48693 0x6ce02d83a50365 0x4ba007c05b001d 0x16c1ba412f80b6) (w 0xe9602d83de86eb 0x170202dc05b0829 0x1c2e043df8ade 0x18e03185c0800f))))))) (q (q (q (q (q (q (w 0xd2a20ac6310b35 0xc1c45a4495860e 0x9a42ef449d8676 0xc8441d44a78baa) (w 0x109c412833c8983 0x1454268877c884f 0x88c2cb81230752 0x19c087813a8753)) (q (w 0xf4c1d488af07ae 0xfdc1fa83f90776 0xfaa033c1d10446 0x3b44418067084e) (w 0x1082033c5b504be 0x3b421483a990fe 0x19e1fc858f00ce 0xf4e2cd86890b29))) (q (q (w 0x109e30984cf0669 0x6a226ac28906d9 0x5041e541a9820e 0x1204229851909fa) (w 0x159a0a0c15502b2 0x12d40e644818cb6 0x51225ac15d03d6 0xeec0d444d98132)) (q (w 0x46e08d80908353 0x156226ec2670d79 0x12642f544e18962 0x7360ae81cc8933) (w 0x242273c223090d 0x14942d944fd8f6e 0x196419c4501863a 0xca40f545058d3e)))) (q (q (q (w 0x7d610581f48653 0xa8a287c2a90609 0x97c0eb42a385b2 0x146638380648a2b) (w 0x163228fc9590c11 0x147a18ec501063a 0x7560f581d5077a 0x8c40098723045d)) (q (w 0xd740f284630a32 0xfec11d83c6845f 0x8ee37485050926 0x7f401e8183007d) (w 0x1ac40bb870c807b 0x46a01fc15b07e6 0x644092411b8a36 0x12dc37381b8824b))) (q (q (w 0x163c02a840882ef 0x16fc2e285b70b7a 0x24403181808307 0x16fc20485c48303) (w 0x60402385b70b7a 0x4e41dd82a90242 0xbac37d89170772 0x3d402484ed0e56)) (q (w 0xb140c1418185b2 0xeec276872b0302 0xb64024891701ea 0x1041cb41818552) (w 0xee602984508307 0x10a40b787b7002d 0x1534012835c802f 0xfce01d82de878f))))) (q (q (q (q (w 0x13f2204c20d0449 0x13f61c087e10fde 0xb0c2ca84210ba9 0x6260c4824a8a03) (w 0x17141bb807d0b79 0xcac00380770b7e 0xa243bc83ef0172 0x10ac21483f3000a)) (q (w 0x1b41f7407d8116 0x17dc086872480db 0x118c125824d0be2 0x72195c335099e) (w 0x23401d857b058a 0xcac00380050116 0xbcc17581ad0776 0x10a42da806d04be))) (q (q (w 0xec002807d0b6e 0x10ac4138941003b 0xbcc03642eb800a 0x720edc2eb03b6) (w 0x10ac18b81db0202 0x2e41cd81db0172 0x124002842b03b6 0x1e42e2401d8fc2)) (q (w 0xec2da85470b72 0x1f8c00e807d0b6e 0xadc31983ee80f3 0x97203ec08b0856) (w 0x7a40eb403b8076 0x16d205cc327061e 0x31c3f4410184d6 0x76e16a83a0818f)))) (q (q (q (w 0x1af414b87470975 0x98e111826d04c6 0x28e04580a30ff5 0xdb4051807d0121) (w 0x1fc4a9407d84be 0x64402584828147 0x64419283fa84d7 0xade199843c84db)) (q (w 0xb561d882c30422 0xb8c21e81e90749 0x844118866085c7 0xccc171822506a6) (w 0xbc416a84e305ee 0x175c2f187eb0bde 0xdbc2da82dd05b6 0x11c42fb42318b02))) (q (q (w 0x172c16f82eb800a 0x19aa179c5ef0bae 0x1af205ac3ef016a 0x124a18bc26704c2) (w 0x1a32192c5ad082a 0x17408580c30156 0x166c1f8840b064a 0x8141d8405d882a)) (q (w 0x113c454432588f2 0xc9e017870d0296 0xf8202ec7e500b9 0x26410681e50e8e) (w 0x113c228848d0f76 0x26603284c7064a 0xc1438a825f05c9 0xace15482b3056a)))))) (q (q (q (q (q (w 0xcae0fb87430695 0x6a617a81a905a1 0x13f217ac0050601 0x12c20543018806) (w 0x16640ee85fa86a7 0xdde2fe85830b56 0x1d1c1338261058d 0xcec26283e10e36)) (q (w 0x118a1cdc2f109c6 0x31c1a243a5805e 0x1eea063c1f70696 0x102e22884038e8e) (w 0x7b405883590e75 0xe9c0f840b1851a 0xa409e82d100ca 0x10842ef413d82c2))) (q (q (w 0x1c5415a829683e3 0x7943b28056856b 0x50c1ae435989f2 0x144c0a0414387e2) (w 0x10dc183818f09ee 0x1d3c1fd833b066a 0x1d720a0c5f9115a 0x43c1f8817f031e)) (q (w 0x4221d3c15502b2 0x5fc259849f02ea 0x17c40a082f105f2 0x5d6221843c8283) (w 0xba227bc2850069 0xe34111811d062e 0x19426d84d103ca 0xa7c1668102862f)))) (q (q (q (w 0x13f63208584871b 0x1b0c09681f309bd 0x12cc271860d0372 0x1a5c25181cc825b) (w 0x13ac36c82b68947 0x88413c84ba89bf 0x1e940e2822503f2 0xac426d84eb0e0a)) (q (w 0x7e619781ea838b 0xd72197c2a90875 0x16dc1a483990772 0x134397439985ba) (w 0x7b4066812c809b 0x239c2a340cd851a 0x1542c6412d8732 0xe842df41ed8b4a))) (q (q (w 0x3be048842b01de 0x194c286807300d5 0x54408c8135026e 0xb0c10582a901de) (w 0x20e419f83b10d12 0xcc0d588e504be 0x4b416d82dd0852 0x1cba019c3990a8e)) (q (w 0x5d2035c35d056e 0x14c14a820903d2 0x19426381c100e7 0x52a077c3e10762) (w 0x127c08787dd08de 0x12ac189411985f2 0x824148812b0612 0xb8c36c81e903e6))))) (q (q (q (q (w 0x14740e084bd087a 0xac228844309e6 0xfcc21580ef06ba 0xbc427182db05ba) (w 0x144c27a8065098e 0xec41f08237066a 0xaa43d4844881df 0xfc434884868257)) (q (w 0x15d4018800d0452 0x1cc2c5835d0256 0x10a4077857d097a 0xb741f983990066) (w 0x131c1d882db047e 0x3be1f082a900ca 0x15e2095c0310d89 0xcdc048412d8066))) (q (q (w 0x4d610585bf01fa 0x82c21580f703b5 0x33c09a85bf0122 0x3f40b74135842a) (w 0x54613982c2826f 0x33e09b80cf06e5 0x33e06784290e91 0x1362b6862b0099)) (q (w 0x5be19988e105a9 0x22b406480eb0d4a 0x33c2d685f1039a 0x4dc300804d0a36) (w 0xcc2a38135024e 0x83410882150732 0x136c17884b301de 0x4b403282f9093e)))) (q (q (q (w 0x13616d82dd07e6 0x11440ba81510985 0x5bc067c35d00a6 0x83410882150c02) (w 0x4d407e839e826b 0x3bc105842b009a 0xffc1ca404d825a 0x10ac07e839f0742)) (q (w 0xcc02680ef0416 0x136c108806a8067 0xcc2df404d80ca 0x3aa019c0ef042a) (w 0x18dc0c6818f014a 0x3be0e688ad00d7 0x16e416e80330b6d 0x4b6129803385b6))) (q (q (w 0xa8209ac03304b9 0xa1412a41378596 0x38c04980d882a3 0x1ec4108823882eb) (w 0x12c4398806903de 0xff40c982af097a 0xbc425983390cb2 0xcc39b835c8357)) (q (w 0x76e0af81ea8383 0x5ba0e0c25f0381 0xbc4271842105ee 0x7be12f868883d3) (w 0x1eec12681e7037d 0x74a0dfc2bd1162 0x14c1ae40f381e6 0x7ce01982de83a7)))))))))) (q (q (q (q (q (w 0x82626d80210789 0x52c02880a70131 0x19aa114c6f7028e 0xcc2da4239879a) (w 0x151c0198100849b 0x11c3f741018b72 0x10ac21483c704ab 0x10a412a835c850b)) (q (w 0x203c2da42558856 0x64c24142918066 0x139a15bc055052b 0xa442a342db892e) (w 0x9c401381f08523 0x10414a854483e3 0x152c21080550af6 0x20342da81ff03e2))) (q (q (w 0x40400282d90066 0xd320f8c06508b2 0x114c1d084c3021a 0x38c06480af063e) (w 0x1ebc21b849303d6 0x9fc13b886302da 0x15242e385d30b46 0x14024842b0ba2)) (q (w 0xb6417885210966 0x5a057c0330202 0x1164358810d808e 0x1ebc16d427780ca) (w 0x15642a283bd023a 0x2bc13b85570a96 0x1344002813f0082 0xbc4259806509b6)))) (q (q (q (w 0x40416c81f102e6 0x1ec1598296815f 0x182426b811d040e 0x136c26884590bbe) (w 0x11c424441f180ca 0x15643d980fb09f2 0x9040f882710a96 0x16d42bd835d049e)) (q (w 0x19426880af1022 0x40416c80050092 0x23f401b40af8066 0xcc046808f07da) (w 0xbb201bc0af04be 0x143a046c42108e2 0x2342c9805b00f6 0x1ac401386c703da))) (q (q (w 0x19422c80410092 0x7fc16c82f10a56 0x1164057800504be 0x93408082d900ca) (w 0x23612a809080b7 0xdc02d80b5004e 0x151c12680af04be 0x146435e82b4806f)) (q (w 0x136c2688223023a 0xe4c0f6405b80ca 0x16c2c9803f00f6 0x1435886c70af2) (w 0xbc4259806508b2 0x16d416c82f9093e 0x1412f81ff0066 0x19422c857b015e))))) (q (q (q (q (w 0x994137810105b2 0x16e01980370b6a 0x1ee214818507d9 0x16d403284590d61) (w 0x1b404640b58066 0x16c05a804700f6 0xdc2bd80af04be 0xc042a8405b8066)) (q (w 0xd742388543008e 0x152c2ac85410f26 0x15ec032845900b6 0x1401980370b6a) (w 0xeb201bc10105b2 0xdc00e825f06da 0x76148810105b2 0xd74048804700f5))) (q (q (w 0x4f43de403784aa 0x19426881b50af6 0x23619782c280b7 0x2a057c3250bd5) (w 0x19422c846b02da 0x2bc1ce82f10966 0x2d600e824d004e 0x2bc09e83250afd)) (q (w 0x7405a85b50af6 0x10342be40af8066 0x58421481a881f7 0x2be057801d0b86) (w 0x2ba080c42909d9 0x2d42da85790052 0xef417740298066 0xbc402085e10a42)))) (q (q (q (w 0x170c002805b084e 0x7401482d9049a 0x13b412680270066 0xa601480050852) (w 0x177c2fd84710c11 0xa6014854680b7 0x622057c46f1145 0xb0c26881e703fa)) (q (w 0x1754032847906ba 0xa05ac4270366 0x119c22f81690032 0x2c0ef826d0722) (w 0x169c2ca8001088e 0x92c113821f064a 0x11ac22c84d10966 0x9c03282f108f2))) (q (q (w 0x2512001c01d049a 0x9c03284d11072 0xd7200cc01d049a 0x6416c8003021a) (w 0x2a001c24d004e 0xa6423584590966 0x16942be806505e2 0x15fc0ad800a8033)) (w 0x11ac22c84b30b4e 0xb6403282f1064a 0x9c21380030032 0x1c01d049a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3285010),(1,1004408280221376537),(2,16980386015),(3,1013432524591038578),(4,9335043388333347782809),(5,792368073669318855703874707478),(7,6107512851),(11,14966808730),(13,1139534413333717165),(14,14966521945),(15,119859250954267),(17,12618090917005437362231),(20,16644825240),(24,387339256378613778),(25,1827031),(27,9187482970184066859030),(29,14429634674),(30,693274532772110773402657300502),(31,792375327445592968764011765785),(32,1581239),(33,70730204092626300297543706),(34,7261716727097430492021553269448794),(36,15101321425),(38,4243188036150267142170),(39,9223935049486467293213),(43,405355854179819538),(44,986391135013634205),(45,76171477274744365570220119),(46,72542633564357355266506770),(47,1657456620174188648),(49,8302039239802601447538),(50,428),(51,9335183041708808675494),(52,37783175028475312430604314),(53,6287846592473846194141389174226993),(54,136904164704425),(57,100948885025056634838843419),(60,1121518917392867442),(61,9187482970184066965658),(62,9187514499229413163097),(66,14630215707),(67,111234457600773039487164461),(68,222104838832168),(70,76473782007651037207863352),(76,3579060185460084228114),(78,9150449853955188408377),(79,981884784526180375),(81,1581209),(84,891425031574052344718489616454),(86,1117024664016584792),(87,11438053230243750535217),(88,61146921975065359761710769291420704816),(89,123323420545417065324355613),(90,67707889642668919230226454),(91,62476251402708055010567876863376916520),(92,113652235457531251960594505),(94,76171182126839185881825367),(99,13355924648408021155858),(102,68462706006797076615730139628317417520),(103,4464548965034446356502),(104,9150666030035837517881),(105,1139547609687761010),(106,102816619528342),(107,104581381609640745281486940),(109,1071983167366627496),(112,33853944816841031007215656),(116,9150422813657874776121),(117,504431748856512552),(118,16980598874),(119,792375321358280014430543994930),(121,106115489931424),(122,15772475506),(125,8043600124601698795545),(127,136905171337385),(128,138555109924978),(129,1126021967331672220),(130,11585118278275161350194),(132,292766415063449640),(139,513442246847520795),(140,8781168128780981952534),(141,106114147655833),(142,1558433493666160659),(143,1630361895557537869),(144,137451437211762),(145,8634112156672665083962),(146,1414166021082071069),(149,86441553797209408300843026),(150,1769687),(151,123617277250579846629040168),(152,15973834971),(154,1761430),(155,1013431976647172250),(157,8634112154473641828406),(160,39881586526881909498945701433584222234),(161,270248417060904986),(163,11437499272096421175318),(168,1013431976378704022),(179,8634085085595334041626),(183,36573585121562184552734743),(184,36269877760486248263516184),(186,401447),(187,1950189491675734072),(188,777458383419313630123598946344),(189,6368961373794592717348336134709297),(190,32340979549721143571333138),(191,517946396431958042),(192,76171551048213716730093682),(193,120409476776050),(203,14020088509751536082989),(204,8486340029207381065789),(208,139100704653426),(209,37478951172067865624117276),(211,16846119026),(213,4612122917623384465434),(214,16779214962),(215,12765664862997775466555),(216,16846250098),(219,563003285842878523),(220,175926222979120),(221,15089945594790259646513),(222,1558304301049856059),(223,1010265470147132341388369911830),(224,14429134874),(226,1062189127956087654544773980178),(227,102266863689843),(230,1441218405574606903),(231,1581110),(232,16980598898),(233,6107086867),(234,7626810007714493832351594782195768),(235,1693419988130267224),(236,123708011675824),(237,13872496542763148828713),(238,11806479223652350386231),(244,4464548965034177814583),(245,1693419988130267192),(246,981890284365807643),(247,14563549281),(249,15034212570),(250,1657439569421631592),(252,62476170260689030679217743843805241388),(253,1630361895557636173),(260,12802864578875546091543),(267,9150666050929243381857),(268,2072811),(270,1711436585663037500),(274,193520556802128),(276,6288255113594685443057385489186838),(279,513466988409577494),(280,8486506679439849209879),(284,623997044287575755326783651955),(285,37783359595007339110342716),(286,517290344743233387603466977292448157933625),(289,436899747497435195),(292,12618608874393092939858),(294,1826902),(296,792356586586802898517442912311),(298,122608097271830),(300,129205100003442),(301,122060220317785),(305,7018540703383969805065367488872466),(309,100609676501021),(310,122599909056541),(314,1837521980254421017),(317,1121515066753458342),(318,1974465),(320,1121524414883971186),(321,1711436585662906428),(322,67708073988544356518985783),(325,136904768757913),(326,1657386792259289136),(332,8043645190834743615543),(334,12618117938603604238358),(337,123709756498077),(347,824227457392975931),(349,1837521980522823709),(351,14429134871),(352,1843393),(353,6510313560),(354,12550856818),(355,37480131907821365445066780),(360,30790016974870),(361,1126036808322687090),(362,436899197540032535),(368,1035949972367810657),(369,14315155339691296514137),(370,48384350666807),(371,9335178537559157080179),(372,409875400350056518),(373,569520428376394079006999928919),(376,413),(377,70730646954152291147341926),(378,1139534414742790297),(379,193520556793933),(380,432),(381,981886985562406939),(392,16980123808),(394,26105831451),(395,517970588506742871),(396,1117024664486863016),(397,2535600817008984088950525611352104),(398,1135012671697158205),(401,4612231007314788229179),(402,53332220239894),(403,93696067950090416581607442),(404,13872496542763081728041),(405,901329760961728956335557140556),(408,139103120883931),(409,26105798679),(410,420),(412,416),(413,424),(416,1892518),(420,224306882371609),(421,1630361895557619754),(423,1974438),(424,108203325485551235583762519),(425,32989308600349),(428,846785747288935152859239112726),(430,213014),(434,33853944816841031007174696),(435,37480722275694266527842353),(436,307042983687595652806087106578),(437,68727060832285),(439,1035927976699158551),(440,436898097222852631),(442,15089999668772650541096),(443,792357796619918106011788296298),(444,16980517099),(452,292766415130648598),(453,4464621025927824416824),(454,1139548159578169530),(455,1032517555239932545706618224699),(459,120409006981234),(461,307038449514705753352933220380),(462,1499200),(466,56630755123255),(467,34760528316430630395502618),(468,122060219834427),(470,14966751400),(472,6510280784),(473,136901748498546),(474,1080969470195408960),(475,517972787932479526),(480,10551942966016043302930),(482,15791237168294584082458),(483,1008889885857603610),(484,37481165033591828967596120),(485,921139219441970303187357696050),(487,1974445),(488,4612231017211802509372),(489,1080987068354199610),(490,1085498366040080553),(491,63779392733266),(492,1135035763588563019),(494,15503646771),(495,100617461874802),(496,6510313552),(497,436899746758737942),(498,5132063720527541265758797457358963),(499,68727262249052),(500,1080966171660525626),(504,32989308665882),(509,4362567728),(510,53332421484570),(513,123322756462633710919540806),(516,193520556802125),(517,100948885025055535192915986),(518,53332421566489),(519,517946946456313882),(520,623997044287575754777027838067),(521,9150666047630171045977),(522,8855301948774091194429),(523,481935743770910742),(524,15772401778),(525,1612416770911297606),(526,139104060137653),(527,9335174029561080111218),(528,6107389974),(530,1117019166324744289),(535,1040433780786274419),(536,1837662170403053656),(537,117279825469335655615569980),(538,1441220604597854264),(539,4362534960),(540,109412398879118454434881627),(543,1441187618846343197),(544,4612231007314788229180),(545,3186706),(546,16980582514),(547,3219474),(549,213308745809960),(550,34456636623030742931537938),(551,3317778),(552,3350546),(553,224853617901608),(554,3449143),(555,3481969),(556,3514655),(557,3547451),(558,4464621021529241034800),(560,8043645211177990488091),(561,56630755123222),(562,136904768675993),(564,10200997911),(565,3514649),(566,12765664862997775466522),(567,15972311079),(568,563013182521303127),(569,3383583),(571,481941791085092944),(573,3547423),(574,216057524879400),(575,9150593984536695742522),(576,792356586808465621361402019936),(577,100609340956698),(578,162181455118376),(583,58277069414418),(585,4362567736),(586,13355960682153648021546),(588,9298276029017134923869),(589,3350835),(590,517973337956999210),(591,3547447),(592,8634112177563386011744),(593,36574249087246450819522586),(594,3416379),(595,9150593986729276547159),(596,436898097961467922),(599,37478951172067315868303388),(600,68725987041368),(602,4464634540573453680695),(603,3547457),(604,222656742391880),(605,46184589230098),(606,68725987041360),(607,1824024375511933004),(608,108203325485551235583762470),(609,224306009833544),(610,3481935),(611,3514703),(612,6936866361981906311838118422577222),(615,3449175),(616,3514711),(618,1121520014421336178),(620,93702598165047054264844328),(621,3514715),(622,29319808833944373854560274),(623,129661758702635113951715351),(624,9297843613625395904536),(629,3514721),(630,138555244347506),(632,56077777690642),(634,3449191),(635,1013429227599872151),(636,12618090917005437362198),(638,8855274924974552252467),(639,3416427),(640,8265123232001402011670),(641,2990098),(642,563012083009683516),(643,37783396497502685851615297),(645,1116998272919207993),(648,3416435),(649,3449203),(650,1693472765024043112),(652,47834259308566),(657,13872496542763753201752),(659,517961791474073672),(660,36573880323514957748928556),(662,563016481593065532),(665,16711999657),(701,117659959230487),(727,856725237389530740534217719834),(750,136901748514855),(756,114852565058373786924490781),(761,11437733490063571353655),(771,15503974583),(775,8486340029205837258813),(778,1008908577555570715),(779,1035947773545725979),(781,563016481593032760),(787,136355549921511),(795,11437526296992653131814),(801,86322065391674),(802,104580717310647218790424634),(803,11437499272096353927190),(804,3099395317540793450536),(807,104580938887782971285930043),(811,9150593984536427307062),(812,3416445),(813,9150593972441799458873),(815,12953485489),(816,213310893555784),(818,139104395968731),(820,3416411),(821,136901748514982),(824,14899937366),(826,15973802167),(829,13208413754460270542886),(832,27447975959),(835,544997684231733304),(836,7584096344),(841,136352327213111),(843,11585073225236054728730),(844,1139548159443697773),(845,562985691509047338),(846,1396207697464320022),(847,14020088508102268911676),(848,16980386011),(853,16711950551),(854,3408064),(856,157236001456153),(862,409873750612836370),(863,66526963794000),(865,193521630584920),(866,157236270161942),(867,1288149352678916118),(868,409875400417181768),(870,137455396675765),(871,129207582990509),(874,13577312604388663763017),(875,1657386792527921249),(876,193522167455817),(877,16779190494),(878,12953395360),(881,1080983763846643793),(890,14899929177),(891,157236001693722),(892,13208413754460270772294),(893,136904701575337),(898,1558296054712582203),(902,1396163716999209010),(903,14497275927),(906,391859352170455058),(913,2777106),(923,122060287959063),(926,2957330),(931,183624683593798),(935,68723839295536),(937,1540287703315832914),(938,136905574064281),(939,1657393389933232205),(946,1540294300318351379),(948,1441220604597854256),(949,27448238103),(956,136905372663977),(966,1842034374364004401),(967,13208413748962376736809),(968,16980123805),(969,1288079527045980215),(970,136905372786911),(971,12618090910408166268998),(972,139104932790453),(979,193521630584924),(982,27448008731),(983,1441220608355999797),(984,14020966716625669070901),(985,27179835419),(989,1837521980254511180),(991,1558304301117038618),(995,15503646870),(999,16980467934),(1001,1080983769819512859),(1002,11437499272096421175334),(1003,33853944816850376856051752),(1006,35738087776304),(1013,1925307),(1014,16174678182),(1016,9224443996382508155034),(1021,1826982),(1036,14899396694),(1037,1612380482799722583),(1045,16779108574),(1046,544999334170386520),(1047,1080963972637270070),(1050,16712081639),(1052,1892535),(1056,100617394946215),(1057,1071957328709157036),(1062,4612194984015663169596),(1065,9298276032309361516649),(1066,16106922065),(1067,215507903250471),(1069,1121523862846480534),(1075,118209782366361),(1080,4242998863523427483688),(1083,2048235),(1084,13872496542763753201720),(1087,14899929111),(1088,241),(1099,12282306710),(1103,1008926170479853643),(1105,1396163716999208998),(1108,1819518574713471015),(1109,1004423119869763607),(1110,66524816007216),(1111,837770148085809267),(1112,1837537373954220104),(1120,265740968270299163),(1121,4612122917624391098390),(1124,9150404801458388541468),(1125,136345952133207),(1127,1925343),(1132,37480131907820815689252892),(1138,118761685704857),(1144,12282150951),(1145,981902378725490711),(1148,37782510950181813489213480),(1149,12214525975),(1155,111829881506892948957519927),(1166,1117012566838542363),(1172,1135026965348057115),(1181,122060219818007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576393,get4 s2576393 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576393 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fa00cc42905a5 0x24a414985d508a2 0x92c00984eb0a02 0x4e03284d106ba) (w 0xa403c80190759 0x118c19285e28033 0xb6400e8839021b 0xc12680270032)) (q (w 0x4f6023835c8033 0xfc0ad811705a1 0x1164259849f03da 0x19417882f906ba) (w 0xecc01fc579004e 0x9340018029024e 0xaa4069415b8032 0x15fa009c5010026))) (q (q (w 0xa6401e40d3850a 0x103416183b101f6 0x1941ae846b01a6 0x56c04880130032) (w 0xc126802700f2 0x7b2009c01d0052 0x11ac22c84b30016 0x194178835d02ae)) (q (w 0x934013801d007e 0x2e00180190af2 0x2c031813d030d 0x1e40ad80910026) (w 0x9c00180290852 0xc942dc4003849a 0xc16c801d0017 0x5da001c24d004e)))) (q (q (q (w 0x210433540138d3a 0x9e20d885a8033 0x1d1c15c82110991 0xb0c1d884cf098a) (w 0xc92014c3350676 0x1042da857b003a 0xb0400185b90066 0x1d4a001c5470006)) (q (w 0x13143a382110a4e 0xcec16183b1099e 0x1f1a00ec1e5066a 0x232c126403d8042) (w 0x169c0578436807f 0xbe424f842b0cb6 0x20e432b803f00c7 0xc9201fc033049a))) (q (q (w 0x15fa057c83911f6 0x20e4057806380c6 0x37201fc24d007e 0x10ac3cc80910d9e) (w 0xc543ab8660815f 0x163a069c5750b0a 0xf0207dc0e30e9e 0x43c08884fd06d6)) (q (w 0x3ec06f80930296 0x10ac1f7831f01a6 0x19422c82f10a12 0xd7414782f9093e) (w 0x20d405780d38b8a 0x113c24640fb8df6 0x1eb40df85c48223 0x16b42c687a7015e))))) (q (q (q (q (w 0xbc4271883501f6 0xd7437d806509a2 0x22057c0330b6a 0x9b43d3855b0552) (w 0x138c00185750b0a 0x261ae804705e2 0x52c0aa815910e1 0x1fec04980091146)) (q (w 0x127c3cc80910182 0x34c01985b505f2 0x262004c7950df6 0x51c0a580b1014a) (w 0x16342d6810f00a2 0x241da85ab0aee 0xbc428483db061a 0x16d41ae82f9093e))) (q (q (w 0x2605787950066 0x11c004807b0fe1 0x1bec215842906ba 0x161420587a68013) (w 0x914017802d0f2a 0x138c13082670012 0x16d403284c705e2 0xb7c2dc825f0066)) (q (w 0x2601f80331072 0x16d203dc6150ba9 0x23ec00480330016 0x2601988390b6a) (w 0x51c04cc1cb02f5 0x52c0af84f0815f 0xbe424f810f028e 0x3061bc85c48163)))) (q (q (q (w 0x1da2069c42f0631 0x12dc24f845b015e 0x4f632b801c81f7 0x16020abc02f0c8d) (w 0xd3c0498157027a 0x2401982f9093e 0x16041b78118827b 0x1f720abc42b0b52)) (q (w 0x16542bf802f015e 0x127c19c84a50b4e 0x11fc00e40af85f2 0x9a400e415b8b6a) (w 0x16ec01985b50b86 0x106c13d415f8012 0x9c0a9416187de 0x58412f810d0042))) (q (q (w 0x16ec0f2833509ea 0x71c2da815f0122 0xf3c013c0090066 0x1b3400c415f8b72) (w 0x97c13485c307da 0x10a406a8021021a 0x16e412683cf0033 0x165a0afc00902be)) (q (w 0x55e01985b502ae 0xcc2da813d02b5 0x4f6004815f02ae 0x1de406dc0fd01b5) (w 0x24215825f027a 0x10ac06d413d82be 0x10ac07b83d481b7 0x4f41d8820b01b6)))))) (q (q (q (q (q (w 0x46206dc00902be 0x3de48385d51156 0x15fc25083390a22 0x10ac06d85a70b2a) (w 0x57c2da88cf0012 0x24c1a740db8066 0x23ec01b413d876e 0x1de412f80330b6a)) (q (w 0x97c13485c302b7 0x8c20b4c0330b6a 0x240b4810d003a 0xcc06d815f0b6a) (w 0xe9412f815a82d3 0x16d42bf80db00c6 0x5a42f1803302be 0x1d1c29340db8012))) (q (q (w 0x104c3d381e50a32 0x19426382f109c6 0x1a242f8415b84ce 0x1b5a0b4c01d02bf) (w 0x104418f81c30d32 0x9b41f782a90ad2 0x17c42cb85f50f4e 0x142427184290b52)) (q (w 0x1e9a0bbc08f05e2 0x56c122876b0806 0x131c17884e30826 0xc7c40d415b80ca) (w 0x5dc0ad83ef115e 0xcd427a825f04d2 0x23c019800901b6 0x2406d824d02d2)))) (q (q (q (w 0x1dac0594027804e 0x16a42b4821504aa 0x106a0bbc2f109c6 0xdc33583ef048a) (w 0x13d4019825f02b6 0x1640bb8689066a 0x9c2df80190116 0x36c01982df049a)) (q (w 0x4e445740198012 0x24c18f814f07d6 0xd441db830f0bd6 0x13d401985c903ca) (w 0x17742f54027866a 0x9c0f28351076e 0x17942f185e70942 0xcd427a80190b92))) (q (q (w 0x233c019800901b6 0x161401781188033 0x16d421585ad0b36 0x1d9425d40278066) (w 0x1663d381e50e8e 0x741308267004e 0x131c17884e302ae 0x2406d806509a2)) (q (w 0x9e01980190b6a 0x15fc25080f70b29 0x144421580270b4e 0x16d446780090672) (w 0xda013c0330032 0x1b611885f500da 0x17e4183873d0151 0x1b40f280590eca))))) (q (q (q (q (w 0x97c134826104ce 0x134426382f109c6 0xcd427a802700ca 0x642da88cf01b6) (w 0x36c0b480090066 0x1b601985b50012 0x10ac01780ff006d 0x17ac172825f0117)) (q (w 0xcd427a835103ca 0x179401380330b6a 0x179c00485e3119e 0x64036857f01b6) (w 0x13e409e85d88013 0x88c174401983ca 0x1662013c5e107b2 0xeda036c471056e))) (q (q (w 0x79403685d911e2 0x1b40f6804280db 0xcc17981e5004e 0x2416c8005119e) (w 0x10c1e780d48087 0xbcc12680190042 0x181c03284d1119e 0x6600482d90066)) (q (w 0x171c2e984390b9d 0x584208406d8b9a 0x13e4231804504be 0x19426880430042) (w 0x2f40f2833509ea 0xbcc19c84ff00da 0xb6400280330c0e 0x10e00c88cf0012)))) (q (q (q (w 0x19426884f90b6d 0x36e21c85bc8153 0x23c06d82390089 0x14019806d017a) (w 0x84054404585b2 0xcd427a804501aa 0x13fc03681e5004e 0x181c00c82f30672)) (q (w 0xb6400288cf0066 0x163a00cc0430012 0xbec0f6892901f6 0xb6417c800506ba) (w 0x16d447d80190012 0xd0c3f580330032 0x1d3c04c8434804f 0xce425282f10966))) (q (q (w 0x162c3c9859e8087 0x11bc0a440458bc2 0x16cc01788ad02ba 0xcc2da842b0b16) (w 0x15f2036c2f9093e 0x162a047c58308e2 0xda011c5e10046 0xbc02d82890a66)) (q (w 0xc2c5804500da 0x16d40328459000a 0x2400c82d90066 0x1e4c2cc4037804e) (w 0x4642c9405b88e2 0xbc21581ed00b6 0x1164013808f0dee 0x16d400482d900ca))))))) (q (q (q (q (q (q (w 0x11c00b80330032 0x19422c808f0dee 0x16d400482d9004e 0xbaa00bc0330032) (w 0x17842fe8023006e 0x13440028027002e 0xcc00c85b500ca 0xa004c00905b2)) (q (w 0x2600480178146 0xe7a00cc6f70b5d 0x127c009402381e2 0x64c11d40138856) (w 0xde08d8002804f 0x2421486070241 0x1b600482c480b7 0x434134822f0be9))) (q (q (w 0x16d41478009011f 0x16ea04cc03303e6 0xf3c42140a980b6 0xe6a05ec42b01fa) (w 0x17ec10a802704d6 0x11fc13484130b62 0x2f42da81e5051e 0x241ef80330152)) (q (w 0x233c0f980990042 0x9ac16340d580b6 0xed42cd82330052 0x1a243a986d9041a) (w 0x35405683b10586 0x16d414781e5017a 0x7cc03284eb09a2 0x241ef80a90066)))) (q (q (q (w 0x16e402d80990042 0x1b6410688d88133 0xec416182490052 0x195c2c481e504da) (w 0xbc1b785770aea 0x19404784d109d6 0x7cc2da828f0012 0x23e04c805b0066)) (q (w 0x4e00984d30539 0xcc2da808f00c5 0x97c01440638132 0x107c18f85c507de) (w 0x24404983cf0626 0x8bc010889702a6 0x16d414780a903ca 0x2421482d30066))) (q (q (w 0x16c0f9833509ea 0xa2047c5b900c6 0x11142e2810d048e 0xa3c004807d0492) (w 0x23c03284d10b6a 0x18c02d81f30066 0x15fc455822e8053 0x2404780290bc6)) (q (w 0x7cc01985b5051e 0x121426c402980b6 0xcc04585b480b7 0x18c12f832480c7) (w 0x2660368578811f 0xa401985b5011e 0x1dac3dd408f807e 0x16d447d808e8153))))) (q (q (q (q (w 0x23e014803300da 0x22ac031825f0015 0x7cc01f808f0afe 0xcc014806d0b6a) (w 0xfe04c80288017 0x16842dd86930025 0x16d401f802f0b86 0x4e2dc80330016)) (q (w 0xfc017807d0219 0xcc00585b50012 0x5c009802900da 0x1400481008017) (w 0x60418240138016 0x12421480130512 0x240038077000a 0xcf200bc00b0006))) (q (q (w 0x35c1f383550046 0x10ac3568669119e 0x13540488005002e 0xc1415482d900f2) (w 0x1c03b80490512 0x1d541dd828b0012 0x1e00580130006 0x23cc2ba804f0ab5)) (q (w 0x10a400f86c70dee 0x19422c80450012 0x1c02080330b6a 0x1600582d9000a) (w 0x20c00286dd006d 0x16003800b0006 0xc00982890115 0x2c03685790b6a)))) (q (q (q (w 0xa6a001c033000a 0x5ba002c3e10406 0xbdc2ce85750db2 0xb8a003c06509d6) (w 0x17ec004c2d50666 0x43c077400b8b12 0x5e0cf81f88027 0x126415784df0b15)) (q (w 0x8e032835d000a 0x110a003c0070b29 0x19840fb8029801e 0xaac36c81e90b06) (w 0x13ac17b80050016 0x2062005c06506ba 0x19d402a83790032 0x1164001837b0042))) (q (q (w 0x108435680650cd2 0x64c34b40198b1e 0xce2d885890c12 0x12cc2bc81dd0b89) (w 0x19d401985a105e2 0x15400c86ad094a 0x8b200cc37b0b1e 0x8cc00084cb11f6)) (q (w 0x7dc0de87bf001e 0x19d40d08377006f 0x12dc2c780550842 0xdec35682f90cd2) (w 0x662db801901ea 0x11d425283dd0209 0x64c251403f8d8a 0xf601e803e8093)))))) (q (q (q (q (q (w 0x84017803b0b69 0x27430d859e8077 0xccc225403f8b3a 0x63c0c680e7009f) (w 0x43c1f887dd0842 0x18e02a85890c02 0x1b60f4827905a9 0xd0200cc0190b7d)) (q (w 0x127c2bc86930be6 0x1e641c858f05f2 0x1362036c06d0841 0x39c007844d0222) (w 0x22b40e681f701ca 0x16742ba809d0b32 0x1f617c849f096e 0x15421080370b79))) (q (q (w 0x16dc03284db00fa 0xc3400c80f51072 0xec210401980f2 0x1e41ce8577006f) (w 0x6600c858d0b4a 0x1e610682bd0449 0x58c22982750861 0x42c0b8807d80f2)) (q (w 0x22e001838c8107 0x22b42c5408f8802 0x67400b40998e9e 0xfc249852104f2) (w 0x167c1de809d05e2 0x39c02d40178b3a 0x1eea056c18f031a 0xd7427187ad00f2)))) (q (q (q (w 0x6205ec32505e2 0x42206ac37f0262 0x36e3ee80e501ce 0xc08183f705ad) (w 0x166c10a86be81cb 0x162a078c59d0b2a 0x12c34b80330a5a 0xbe4249845b1192)) (q (w 0x39607280188067 0x170c2dc83230b89 0x6407282cd0b1e 0xfdc1c640e58552) (w 0x49207bc00301eb 0x16742c48571021e 0x55405d80ea81f7 0x1f7421a869b0156))) (q (q (w 0x16742c48609021e 0xbc42598377070a 0x22b207fc83901aa 0x5e2ca8575002e) (w 0x3aa009c0130b15 0x10d43d7819702d6 0x14ac2598013077a 0x26419a845505e2)) (q (w 0x3dc1bb80ff002e 0x12cc1c28019061a 0x4e06a883905e2 0x66c3c6401781a6) (w 0x190c15240d38576 0x167c1fb80d30aba 0x22b40e680e711f2 0x166c2ba80f10db2))))) (q (q (q (q (w 0x138c259828f0b2a 0x16a069c00305e2 0x1f540c7818d014a 0x34427e88ad039a) (w 0x115417884b30b0a 0x1bd4344405b866a 0x1a2413485b50006 0x732052c30d00b6)) (q (w 0x22b408780ad815a 0x16c052857f0cb6 0x12cc22a85c301a6 0x4c00b82f1066a) (w 0x4e0728019061a 0x10c200bc0030661 0x1e436c84c304e6 0x4e00985a080b7))) (q (q (w 0x12c0c88143087d 0x13b2052c2f10966 0x34e00181a7071a 0xd72009c0190026) (w 0x39634080d58f5a 0xb2418e80330b1d 0x4c00c82a90596 0x11c02440339072)) (q (w 0x170c2bc85c50542 0x64019858f0d42 0x4e00188390026 0xce010802f1031) (w 0x168400c801301a5 0x164c32285948027 0x1260b385d48033 0x3de2ea889f08d9)))) (q (q (q (w 0x16742ca82e10ae9 0xb842fd40ff8006 0x1752080c0030bca 0xc36285df05c2) (w 0x3c1b483448207 0x8409a41058696 0x19422c81030213 0x42e00184248207)) (q (w 0x1ec07b410d8026 0x19426d8101021a 0x40c1bc85b50026 0xbec00541018026) (w 0x3fc080857d0afe 0x4c1bc806509b6 0x4060c8835281ff 0x3fe00180f501fd))) (q (q (w 0x3ec052806d0ac9 0x12cc09f80190902 0x116c03284db05e2 0x30c257401985f2) (w 0x73424a878f05a2 0x165c0918007115a 0x164c2ce8599013a 0x13d417884b3027e)) (q (w 0x4c35684ff066a 0x2a00cc01900c2 0x2e03284db00aa 0x4fc00580ef0bbd) (w 0xcd422a82f10966 0x3bc2f5400b821e 0x12cc00c810f0016 0x2e19a845505e2)))))))) (q (q (q (q (q (q (q (w 0x114c25c82bb0811 0xeaa036c19b0112 0x1b40d183bf0252 0x2343c780c904e6) (w 0x48c45681cd0db2 0x16742ca809d0b2e 0x138c259813f080e 0xcd428984f505e2)) (q (w 0x63c04a804e80db 0x73431b8389031a 0x4fc07d85691192 0xcd422a82f10966) (w 0x29408782f908b6 0xfdc0368017059a 0x4c07f83790016 0x412005c385080e))) (q (q (w 0x5e1a287050402 0x854155836708b9 0x3c436186d70db2 0x138c2cd85950b3a) (w 0x164c19082f10a12 0x4c2ce859b0b2e 0x13e1a1800b080e 0x1b600182170b11)) (q (w 0x15e4046c00305c1 0x1b6009800b00da 0x18da031c0630bbd 0x43c03188ad02ea) (w 0x1154005806d027e 0x7941314063866a 0x1b601682230ea6 0x8403681350b69)))) (q (q (q (w 0x17542f585e30842 0x136c26884c700c6 0x13c031c01300ca 0x1b60018216809f) (w 0x167403680db0b11 0x23c02740958c02 0x2c009806c809f 0x101c00c857480db)) (q (w 0x660368063009e 0x3c22182210cc1 0x227c0de81e103f6 0x175403284db0092) (w 0x178c2f386f90bca 0x128403d85950bd6 0x13fc19a84f50032 0x4c005804f0d5a))) (q (q (w 0x22b40ae80ac8017 0x12cc2f88581021e 0x6619a845505e2 0x2e00180f50015) (w 0x19426d80550045 0x27419483748047 0xef402d808d0aea 0x138c2ce859f0b2e)) (q (w 0x4c00582f10a42 0x182402185888093 0x43c03581cc809f 0x5ac07040638b16) (w 0x10d43d7806b843a 0x18c1de80790326 0x124085804f0132 0x14ac27184b3070a))))) (q (q (q (q (w 0x2c19a845505e2 0x1f5a024c0130686 0x1ebc141821d02d6 0xef40c984350e9e) (w 0x1242ca85eb0bda 0x2c17884b30a56 0x7aa024c3850686 0x14ac1398279047a)) (q (w 0xbc441685090a42 0x167c2cb8321077a 0x252027c59d0b36 0xc024801305c2) (w 0x20b413c823c80c7 0x142429582b901a2 0xbc422084930032 0x25403183bd0326))) (q (q (w 0x2c009804f0b8a 0x219c2da40198092 0x2dc2a68107009f 0x8dc0b2816d02f2) (w 0x15fc290845b01ce 0xbe43a7852d0926 0x64c28384b505e2 0x17b41de882d0642)) (q (w 0x16542f585e30bce 0x4c1a180490032 0x126c02d40198016 0x14a408f83e08093) (w 0x7ac0cf88f904e6 0x5740e6878f007e 0x540248115027e 0x13fc3d780b90756)))) (q (q (q (w 0x13ac29084f50a26 0xbc419a86ad096e 0xbe41de806507ae 0x16642cf85970246) (w 0x5d43ea40158b3a 0x2342c5809902ba 0x5430482f9093e 0xfe009800b0032)) (q (w 0x1260cb80830755 0x18e05d835f068d 0x12403e83c302e1 0x2ac19a8513027e) (w 0x1263a781930926 0x1242c4815501d5 0x14ac27f80ab00c6 0x1ab43a7849309d6))) (q (q (w 0x17ec03282f1060e 0xfc0c983850bea 0x4c0058019002a 0xaf40b2806a8093) (w 0x1d3c22084930a56 0x1922035c19305e2 0x65c09d85810172 0xae40ae816502d6)) (q (w 0x148429584f5057a 0xcd4220849300d6 0x2341de819305e2 0x541c2803f0092) (w 0xfe009800b0032 0x12600182e10c11 0xb441c582bf03a9 0x1242c5810f02ba)))))) (q (q (q (q (q (w 0x1484304860310a6 0x1b54458404985e2 0x180434f812f06ae 0x14ac28485f50bf6) (w 0xc6c2fc406b85e2 0x192418380b880db 0x32c03683d10be2 0x110410e82bd0572)) (q (w 0x2ac03583bd0f5e 0x1240c9874f086a 0x12cc290852b09ea 0x5401f82f1066a) (w 0x5600c800b0026 0x7ec01fc2330c91 0x1ebc05c81970156 0x13d427f84930a5a))) (q (q (w 0xf5c25985210a56 0xcd435681930e9e 0x178c2f683bd05e2 0x12842f285950bd6) (w 0x4c0058019002a 0x2ec06583468017 0x662348146802b 0x16dc18381f7002d)) (q (w 0xe142dd86a10b7a 0x304005806509b6 0x163c00986ad09fe 0x126089817c802f) (w 0x7d200bc0170b89 0x44c247406b86aa 0x116c08081250186 0xc84146406d85f2)))) (q (q (q (w 0xbd410585bb0b7e 0x5b40e585470ac2 0x1f60c882f10a12 0x1304041c47d10ad) (w 0x1054307856b01ce 0xbf40358422811b 0x1a1c43c825f0776 0xb3c2df85bb0642)) (q (w 0x14842848019011a 0xcd427a845505e2 0x63c0c681910316 0x66001807d086e) (w 0x16ec12f86870b7d 0x1584167807705fe 0xc0c8807d0032 0x130400a80828033))) (q (q (w 0x15442a9854f060e 0x494024806c802b 0xbe422d85610096 0xfec249816b02ca) (w 0x3b402a84828093 0x16fc190805f05ce 0xb3c17a85790b76 0x5b40b580150092)) (q (w 0x124c1fd81cd02ca 0x2c2c782190032 0x142425980170b86 0x13fc19a84f505e2) (w 0x562e280130d5a 0xe8c17e831f0a29 0x8741aa821b0006 0x148429580e30552))))) (q (q (q (q (w 0xef4178874f0a5a 0x2c2e1858f0326 0x23942da400b802a 0xd841b18089097e) (w 0x1ebc04e80e902d6 0x12cc29081eb0a0e 0x20b4178832104be 0x5e1de85970b36)) (q (w 0x75c08384bf009d 0x17c41c3808902f2 0x13a00cc0cb0326 0x5e411b8107016e) (w 0x15e400c83650a46 0x2ac17c845b0a42 0x804249816502ba 0x14ac10e80cb0a5a))) (q (q (w 0x170c1de819305e2 0x2e401f40198e9e 0xd5c2f8830707ae 0x80406585470032) (w 0x2ac0b2816d043a 0x14b4290852b09ea 0xbc419a874f0926 0x170c00b8193077a)) (q (w 0x168400a80130016 0x5603987a68017 0x2142c74017842a 0x640d382a68033) (w 0x6600180470016 0x19426d82b10009 0xc0e886da807f 0xc43f835c8093)))) (q (q (q (w 0x17e37b8578809f 0x19422c804f0b6a 0x126005804880d7 0x19ea027c019009d) (w 0x21e40f2816b012e 0x111c24585bf0b76 0xbc4290813f0026 0xd74016833509ea)) (q (w 0x13c2da81ad0776 0x170c024800b03a2 0x171400c806b0032 0x1bdc08b870c8027) (w 0x660058575013a 0x163c0c980850905 0x70425840498026 0xbec02a8250809f))) (q (q (w 0x34095857c80d7 0x1ac1ae83f10286 0x64c21a850b0072 0x19422c823f0b1e) (w 0x12400982f10966 0x16743d78018801b 0x64035805e8033 0x116422a800d0b6a)) (q (w 0xbc403283350966 0x34a006c0130092 0x15a005c00d0016 0x1682006c2d10022) (w 0x4641a800b8016 0xec4009c07b078d 0x1f4c02640198af2 0x36c2bf40398dc6))))))) (q (q (q (q (q (q (w 0xe610a80388093 0x15e41c804d905e 0x1ec07b8839015d 0x16d403284db00ae) (w 0x19a02bc011025a 0x44001882b0142 0x4a02fc0570016 0xa1c02f85790072)) (q (w 0x4e02b80110016 0x8401787c70af1 0x97c00985b5016a 0x1242f3401380ae) (w 0x36c17d40398b2a 0x97c14380188093 0x2c0098839025a 0x15d400b86f68033))) (q (q (w 0x6ba02bc5930b36 0x13442be811d0d7a 0x1f4a02fc06509b6 0x15c02f86f70092) (w 0x131c22c82f109c6 0xec4133826100ca 0x20e400c85b50072 0x6e2009c0110026)) (q (w 0x64c207401981ce 0x1f4c301859b0b0a 0x15e25e859e8093 0x36c2c5405f8b26) (w 0x154207857880cf 0x1ac06d857c80d7 0x12402f80670326 0x4c41c8039009a)))) (q (q (q (w 0xf42e240138022 0x4c22285b70b1e 0x6ac30140398016 0x1b8c1f48055042a) (w 0x660ac8018807b 0x13ec04480870865 0x14c3d887b30886 0x12401d83e28093)) (q (w 0x12dc22b86590032 0x89427784e909ca 0x167c2cd8575055e 0x36c3014019861a) (w 0xf6c00c8579097a 0x4c2db8445007a 0x6601c800b0022 0x16542ea80370afd))) (q (q (w 0x4e00980390032 0x13fc17b85030655 0x7dc356800f09c6 0x66091859905e2) (w 0x8410181af1031 0xc032842109b6 0x1de41e78090806f 0xdc1d8825f0f32)) (q (w 0xe1420383790032 0xc5c2da40378016 0x167c258825f025a 0xabc03440398b2e) (w 0xe402a85c50326 0x11142e24037806e 0x9740a682808077 0x3f41d087ed0ce2))))) (q (q (q (q (w 0xf600185b506fa 0x12601084eb0789 0xf410588c3044a 0xec0c981b7055e) (w 0x4c01b858f00aa 0x167a01bc5b70016 0xc1f484bd0f9e 0xec449d84208077)) (q (w 0xc10c8603042a 0x1e9c02488c2807b 0x6ac01e4049842a 0xb8a01ec03b00aa) (w 0xec41f081f70052 0x1b12014c3e90b32 0x136001847310fe 0xf401480030751))) (q (q (w 0x1eec3cb403d806e 0xaac016871508a2 0x154121842107fa 0xee03284d10076) (w 0x1eec0af81e30f2d 0xaac01684510986 0x154121842107fa 0x194268803b0052)) (q (w 0xdc009803d0b6a 0x16d413380588053 0x8dc26384d1025a 0xf8403284e304be) (w 0x1b8c2ed82f10762 0xdc00980290bae 0xee10c85c48053 0xabc1c784e50449)))) (q (q (q (w 0x6c442a803b0326 0x108405486888077 0x90c15681b70c06 0xdc01d858e807b) (w 0x111402b403b8052 0x97c096405387d2 0x13427186c300af 0x82420b404d8c06)) (q (w 0x12402a85f90c9e 0x11140268193055e 0xf2024c05300aa 0x14c02485b5088a) (w 0xa401b800b0076 0x1b22014c5b90b6e 0x164a01bc213041e 0x5d40a240398072))) (q (q (w 0x162c08783a70fba 0xcd422a8055009e 0x15f402185e08077 0x11401d85b4807b) (w 0xe401e80550356 0x19422c834306f2 0xd7439b85b48077 0xf4c00b86f704be)) (q (w 0x138c2c9859b0aea 0x194263845905e2 0x96c34440178006 0x1084010803b0b7e) (w 0x36c2ed403d8006 0xb426e40438afa 0x16d4236816904c2 0x10c2108055007a)))))) (q (q (q (q (q (w 0x19426d803b002e 0x962016c0290026 0xe2016c02d0052 0xe142c98019080e) (w 0x2fc17182d48033 0xccc227818f0922 0x140bf86970056 0x136c02a84210af2)) (q (w 0x6417c845b00ca 0x36c0a040058b6e 0x116c2bc8697031e 0x5c021805505f2) (w 0xb40148013000a 0x162c00480d6800b 0x108402784db0bfa 0x163c02a844500ca))) (q (q (w 0x116422280448013 0x242da81b700ca 0xb400285b70b1e 0x162dc80290016) (w 0xb0a004c00301ea 0x1d9422840138f76 0x8341028013002f 0x4e03284d107c2)) (q (w 0x64c05e806f0905 0x1eec00e40198bee 0x1d1c3b284510053 0x131c009801903ca) (w 0xe6a009c06509a2 0x1740148061041a 0x19426881e50eca 0x854059839a8033)))) (q (q (q (w 0x79417884e30032 0x6403c80288033 0x138c0f2876508a2 0x6603284d105e2) (w 0x97c01080d50861 0x4c2e286711032 0x163c17884e30cca 0x7bc33840138006)) (q (w 0x4c00180190b7e 0x20e4002828f0b76 0x6600186da8027 0xaa40c9884d0b79) (w 0xe342df85c510ee 0x69c00c858f053e 0x16e400180050026 0x36006835c8027))) (q (q (w 0x1144293820d0165 0x99c3b2851906b2 0x740f2802f0dee 0xbc427185970aea) (w 0x6603284d108b2 0x1164087802f0451 0xa619a845500ca 0x97412982870069)) (q (w 0x5c3dd402d8006 0x162c00e81e500f2 0xbc427180290b02 0x16d400c806509a2) (w 0x44004802d002f 0xfea008c0130016 0x661788509019a 0x7600580130059))))) (q (q (q (q (w 0x5640aa80c31181 0x64c21a869b081e 0xbc425986030fba 0x340dd87ba806b) (w 0xfa41b580790032 0xbc4271859f0b36 0xbc1928029005e 0xc3400e85b50af2)) (q (w 0x14147800b07b6 0x3600480110026 0xd200cc05707a5 0x15e400c80db021e) (w 0x44004800d002e 0xe5c00240098026 0x13c2002c0090026 0xb42da4009814e))) (q (q (w 0x116436285b6801b 0x13842a6401180ca 0x4e12f8287013e 0x84012801784ae) (w 0x104222858f0022 0x12a200cc0030582 0x164c19281d305ee 0xbc4008807b09c6)) (q (w 0x642da802f06ba 0x442c740198582 0x1784072805a803b 0xbc427180230bbe) (w 0x76084801c8047 0x10842ea84a70649 0x11fc19285948053 0x742da802f0052)))) (q (q (q (w 0x660e782c10032 0xc0108041002d 0x197c09381a4802f 0xccc06e803f095a) (w 0x103c06283830b72 0x101c0e4805502fe 0x44017800c803b 0x28c2a1400d8082)) (q (w 0x460e984510692 0xbc16a825b0b69 0x16542c980110042 0x3600182c1001a) (w 0xd7448e80510161 0x7401185b88023 0x1fc188401d8082 0x742ea809f0046))) (q (q (w 0xb0418680410022 0x33a008c00d0032 0x164c36c82f7000e 0x34008859d0b2a) (w 0xb0402082f109c6 0xca003c0410af2 0x3e406f400d8006 0x11540a583830126)) (q (w 0x342c7810f066a 0x144004814a801b 0x1a004c10f028e 0x1e0e7800d0306) (w 0x36301804f0bb5 0x8aa008c0070b75 0x661d783ab046a 0x1eb42668011060e))))))))) (q (q (q (q (q (q (w 0x15419a8513005e 0x1272008c10f00a2 0xeac454835b0176 0x52c2278009060e) (w 0x144c22a8011028e 0x260878051066a 0xc9c11a87230455 0xc1c03183af0756)) (q (w 0x43c00485f10c06 0x13fc19a851308aa 0x14402a80070672 0x73c2de8041072e) (w 0x4645887a68013 0x1b543d682f109c6 0x185c3e9892906ae 0x14242dc85bd0012))) (q (q (w 0x1192004c00705e2 0x76a00ec5f5067a 0x3cc00e83bd065a 0x153c0ca80750896) (w 0x62c2da85f70332 0x132c00c83070be2 0x5fc06284430002 0xa3c1cb840f021e)) (q (w 0x144c17885210082 0x13c2fb401d866a 0x126416140238bae 0x112c12f80130f1e) (w 0xeac19981330e1e 0x43c0bf8307018a 0xcd428984f5081e 0x42009c35d004a)))) (q (q (q (w 0x138c1ab86d508a2 0x1982008c2f10a12 0xf2413c82730666 0x17841fe80170c12) (w 0x16f402080130022 0xd74012802b0b72 0x9400e8023001a 0x1bdc1ae85b50056)) (q (w 0x11642dc85bd0012 0x2600381cf00ca 0x3602a80ed0115 0x360068791003d) (w 0xf2c0d281c50031 0x4cc25685170996 0x3141d583330002 0x103c087817f060e))) (q (q (w 0x116437b83350a26 0x6841ae802b00ca 0x24203800d0b76 0x1c02081c9039e) (w 0x4c2000c5b90b7a 0x16dc004c0010702 0x314247400d80aa 0x46207817f0056)) (q (w 0x10b41fa804f0b15 0x15fc2be83810b6a 0x1041a1835d0022 0x15fc2be83170006) (w 0x1041ae80110b02 0x340008343000e 0xc00084190012 0x1e00184188003))))) (q (q (q (q (w 0xc2000c27d0001 0x42c7400986e2 0x11a40a885b48003 0x16dc09b8560801b) (w 0xc02380550096 0x1bdc010800c8023 0x44032845906ba 0x15e4006c0030b1e)) (q (w 0xa7a000c0410002 0x4b42da40138006 0x660018302802f 0x20aa00ec003054d) (w 0x400540038006 0x8e00085a0803f 0x1200cc2890031 0x9c2de40058002))) (q (q (w 0x16e40028022804b 0x15e4006c00d000b 0x7c3558004804f 0x1ac414585468053) (w 0x11ec0028011067a 0x16d401381c705f2 0x9e2c7801f0052 0xf6c2c780250b89)) (q (w 0x7c00384450046 0x15e2003c5bf004e 0x1e00680071072 0x151c10d80810031) (w 0xbe42da847b0d62 0x400580110d56 0x600280070b1e 0xfe4000400582e6)))) (q (q (q (w 0x2e2028000800f 0x2006c2c50001 0x1074000401187ca 0x7e33580008033) (w 0x200dc01b0001 0xa8c00040238fd6 0x1600280c68003 0x1a2200fc09b003d)) (q (w 0xbc42718215002a 0x118200ac065098e 0xd7406c80e307f6 0x4d402080210316) (w 0x1c00140218136 0xe0c01686268007 0xbc1ae40079072 0x20e42bc80070b6a))) (q (q (w 0x76005801d008e 0xc2c23880030b89 0x474002845109e6 0xce426884db09fe) (w 0x1c2de85b500ca 0xc3400e85b70046 0x4c15483e08007 0x22002c5b90016)) (q (w 0x1c400782e30666 0x1a241f082f7002a 0x142db81f708ee 0x854032845909d6) (w 0xc2dd85bf0b72 0x762002c0230b7a 0x17a40c585a101f2 0x15842e282a90a0a)))))) (q (q (q (w 0x2c00086a10026 0x5a000c0230b7a 0x1e2da813509ee 0x79423b80370a31) (w 0x16f409f8007005e 0x196400085b70046 0x842da40078672 0x7c2e1801106a2)) (q (w 0x6c1aa80190122 0x10e418385c5068a 0x7dc0038579001a 0x13fc32c80010b6e) (w 0x1419a833909ea 0x16ec2df80230b7a 0x8810006 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h16 h31 h55 h59 h61 h67 h79 h85 h92 h95 h97 h101 h103 h105 h123 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u8 := (R u39 (R u15 (R u7 Z309 7) 15) 39)
  have u5 := (R u39 (R u15 (R u7 Z315 7) 15) 39)
  have u3 := (R u39 (R u15 (R u7 Z318 7) 15) 39)
  have u23 := (R u39 (R u15 (R u7 Z320 7) 15) 39)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have u72 := (R u97 (R Z3905 u8 8) 97)
  have u87 := (R u97 (R Z4021 u23 23) 97)
  have good : Claims4 f s2576393 := ⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u17 17) u33 33),(R u34 Z1922 34),(R u127 Z3164 127),Z4163⟩,⟨(R u72 Z821 72),Z2247,Z3491,(R u72 Z821 72)⟩,⟨(R u72 Z1225 72),(R Z2485 u128 128),Z3806,(R u72 Z1225 72)⟩,⟨(R (R Z1494 u85 85) u95 95),(R u127 (R u87 Z2847 87) 127),Z4044,(R (R Z1494 u85 85) u95 95)⟩⟩,⟨⟨Z512,Z2070,(R Z3227 u128 128),Z512⟩,⟨(R u87 Z961 87),(R (R Z2324 u101 101) u105 105),Z3582,(R u87 Z961 87)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2652,Z3858,(R (R Z1282 u73 73) u81 81)⟩,⟨Z1516,(R Z2910 u128 128),(R u97 Z4066 97),Z1516⟩⟩,⟨⟨Z598,Z2172,(R u63 Z3274 63),Z598⟩,⟨Z1076,Z2345,Z3639,Z1076⟩,⟨Z1343,(R (R Z2699 u100 100) u114 114),Z3923,Z1343⟩,⟨Z1545,Z2971,(R u97 Z4098 97),Z1545⟩⟩,⟨⟨Z671,Z2224,Z3357,Z671⟩,⟨(R (R u87 (R (R Z1181 u71 71) u85 85) 87) u95 95),Z2435,Z3756,(R (R u87 (R (R Z1181 u71 71) u85 85) 87) u95 95)⟩,⟨Z1404,Z2767,(R u97 Z3948 97),Z1404⟩,⟨(R u39 Z1752 39),(R Z3092 u59 59),Z4132,(R u39 Z1752 39)⟩⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3198 u61 61),Z4167⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2268,Z3498,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1236,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3826,Z1236⟩,⟨(R (R Z1499 u85 85) u95 95),Z2875,Z4048,(R (R Z1499 u85 85) u95 95)⟩⟩,⟨⟨Z522,Z2083,(R u127 Z3255 127),Z522⟩,⟨(R u18 Z974 18),Z2329,Z3595,(R u18 Z974 18)⟩,⟨(R u18 Z1293 18),Z2656,Z3868,(R u18 Z1293 18)⟩,⟨Z1528,(R (R Z2933 u59 59) u61 61),Z4073,Z1528⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z2191 u47 47) u59 59),Z3321,(R u15 Z619 15)⟩,⟨(R u18 Z1087 18),Z2358,Z3697,(R u18 Z1087 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2724 u55 55) u61 61),Z3929,(R (R Z1366 u31 31) u59 59)⟩,⟨Z1606,(R Z2990 u50 50),Z4115,Z1606⟩⟩,⟨⟨Z716,Z2229,Z3424,Z716⟩,⟨(R (R Z1203 u8 8) u23 23),(R (R Z2460 u16 16) u47 47),Z3761,(R (R Z1203 u8 8) u23 23)⟩,⟨Z1411,(R Z2779 u50 50),Z3955,Z1411⟩,⟨(R u34 Z1801 34),Z3111,Z4138,(R u34 Z1801 34)⟩⟩⟩,⟨⟨⟨(R u1 Z423 1),(R u39 Z2016 39),Z3210,(R u1 Z423 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2281,Z3524,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1251,(R (R Z2616 u55 55) u59 59),Z3835,Z1251⟩,⟨Z1503,(R Z2883 u55 55),Z4054,Z1503⟩⟩,⟨⟨(R Z536 u3 3),(R u34 Z2119 34),(R u63 Z3266 63),(R Z536 u3 3)⟩,⟨(R u18 Z985 18),Z2333,Z3613,(R u18 Z985 18)⟩,⟨(R u18 Z1305 18),(R Z2671 u50 50),Z3880,(R u18 Z1305 18)⟩,⟨Z1534,(R (R (R Z2959 u105 105) u113 113) u123 123),Z4077,Z1534⟩⟩,⟨⟨(R u15 Z630 15),Z2203,Z3327,(R u15 Z630 15)⟩,⟨(R u82 Z1115 82),(R (R Z2376 u102 102) u106 106),Z3722,(R u82 Z1115 82)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z2749 u85 85) u101 101) u113 113),Z3935,(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R (R Z1631 u16 16) u31 31),Z2998,Z4122,(R (R Z1631 u16 16) u31 31)⟩⟩,⟨⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2233,Z3451,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u87 Z1212 87),Z2466,Z3773,(R u87 Z1212 87)⟩,⟨Z1418,(R (R Z2800 u102 102) u114 114),Z3959,Z1418⟩,⟨(R u34 Z1812 34),(R (R Z3123 u92 92) u128 128),Z4154,(R u34 Z1812 34)⟩⟩⟩,⟨⟨⟨(R Z484 u2 2),Z2028,Z3222,(R Z484 u2 2)⟩,⟨(R (R (R Z940 u3 3) u17 17) u23 23),(R (R Z2299 u47 47) u61 61),Z3560,(R (R (R Z940 u3 3) u17 17) u23 23)⟩,⟨Z1262,(R (R Z2642 u113 113) u123 123),Z3847,Z1262⟩,⟨Z1510,Z2904,Z4060,Z1510⟩⟩,⟨⟨Z565,(R u34 Z2131 34),(R u63 Z3270 63),Z565⟩,⟨(R u82 Z1009 82),Z2341,Z3620,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2682,Z3884,(R u82 Z1323 82)⟩,⟨Z1539,(R (R (R Z2964 u105 105) u113 113) u123 123),(R u97 Z4086 97),Z1539⟩⟩,⟨⟨Z654,(R (R (R Z2220 u99 99) u105 105) u123 123),Z3337,Z654⟩,⟨(R (R u87 (R (R Z1176 u71 71) u85 85) 87) u95 95),(R u127 Z2411 127),Z3735,(R (R u87 (R (R Z1176 u71 71) u85 85) 87) u95 95)⟩,⟨Z1399,Z2756,Z3939,Z1399⟩,⟨(R (R Z1656 u95 95) u128 128),(R (R Z3017 u106 106) u114 114),Z4128,(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u72 Z817 72),Z2240,Z3465,(R u72 Z817 72)⟩,⟨(R u87 (R u72 Z1216 72) 87),Z2474,Z3794,(R u87 (R u72 Z1216 72) 87)⟩,⟨(R (R Z1469 u31 31) u61 61),(R u127 Z2834 127),(R u97 Z4037 97),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u34 Z1906 34),(R u127 Z3154 127),Z4158,(R u34 Z1906 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u39 (R u7 Z1962 7) 39),(R u127 Z3165 127),Z4164⟩,⟨Z822,Z2255,Z3493,Z822⟩,⟨Z1226,(R Z2486 u128 128),Z3810,Z1226⟩,⟨(R (R Z1495 u85 85) u95 95),(R u127 (R u87 Z2850 87) 127),Z4045,(R (R Z1495 u85 85) u95 95)⟩⟩,⟨⟨(R u15 Z513 15),Z2076,(R Z3229 u128 128),(R u15 Z513 15)⟩,⟨(R (R Z967 u67 67) u81 81),(R Z2325 u105 105),Z3589,(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2653,Z3860,(R (R Z1285 u73 73) u81 81)⟩,⟨Z1525,(R Z2911 u128 128),Z4068,Z1525⟩⟩,⟨⟨(R Z616 u92 92),Z2174,Z3317,(R Z616 u92 92)⟩,⟨(R u18 Z1077 18),Z2348,Z3641,(R u18 Z1077 18)⟩,⟨Z1344,Z2700,Z3924,Z1344⟩,⟨Z1546,Z2972,(R u97 Z4100 97),Z1546⟩⟩,⟨⟨(R Z694 u16 16),Z2226,Z3375,(R Z694 u16 16)⟩,⟨Z1182,Z2446,Z3758,Z1182⟩,⟨Z1406,Z2768,Z3950,Z1406⟩,⟨Z1754,(R Z3093 u59 59),Z4135,Z1754⟩⟩⟩,⟨⟨⟨(R u1 Z411 1),Z2011,(R Z3199 u61 61),(R u1 Z411 1)⟩,⟨(R u82 Z906 82),(R (R Z2271 u100 100) u106 106),Z3500,(R u82 Z906 82)⟩,⟨Z1242,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3827,Z1242⟩,⟨Z1500,Z2878,Z4049,Z1500⟩⟩,⟨⟨(R u15 Z524 15),(R Z2086 u33 33),(R u127 Z3260 127),(R u15 Z524 15)⟩,⟨(R u18 Z981 18),Z2330,Z3596,(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),Z2664,Z3873,(R u18 Z1297 18)⟩,⟨Z1529,(R (R Z2934 u59 59) u61 61),Z4074,Z1529⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z2193 u47 47) u59 59),Z3323,(R u15 Z621 15)⟩,⟨(R u18 Z1089 18),Z2359,Z3703,(R u18 Z1089 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2726 u55 55) u61 61),Z3930,(R (R Z1367 u31 31) u59 59)⟩,⟨Z1617,(R Z2991 u50 50),Z4118,Z1617⟩⟩,⟨⟨Z720,Z2230,Z3437,Z720⟩,⟨(R (R Z1205 u8 8) u23 23),Z2462,Z3762,(R (R Z1205 u8 8) u23 23)⟩,⟨Z1412,Z2781,Z3956,Z1412⟩,⟨(R u34 Z1802 34),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4139,(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u1 Z424 1),(R u39 Z2017 39),Z3212,(R u1 Z424 1)⟩,⟨Z917,Z2283,Z3546,Z917⟩,⟨Z1254,(R (R Z2619 u55 55) u59 59),Z3837,Z1254⟩,⟨Z1504,(R Z2884 u55 55),Z4055,Z1504⟩⟩,⟨⟨Z548,(R u34 Z2122 34),(R u63 Z3267 63),Z548⟩,⟨(R u82 Z997 82),Z2335,Z3614,(R u82 Z997 82)⟩,⟨(R u18 Z1306 18),(R Z2673 u50 50),Z3881,(R u18 Z1306 18)⟩,⟨Z1535,(R (R Z2960 u113 113) u123 123),Z4078,Z1535⟩⟩,⟨⟨(R u15 Z631 15),(R (R (R Z2217 u99 99) u105 105) u123 123),Z3328,(R u15 Z631 15)⟩,⟨(R u82 Z1120 82),(R (R Z2377 u102 102) u106 106),Z3724,(R u82 Z1120 82)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z2752 u85 85) u101 101) u113 113),Z3936,(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R (R Z1653 u92 92) u95 95),Z3004,Z4123,(R (R Z1653 u92 92) u95 95)⟩⟩,⟨⟨(R u72 Z814 72),Z2235,Z3460,(R u72 Z814 72)⟩,⟨(R u87 Z1213 87),Z2468,Z3774,(R u87 Z1213 87)⟩,⟨Z1447,(R (R Z2802 u102 102) u114 114),Z3960,Z1447⟩,⟨(R u34 Z1813 34),(R u127 Z3151 127),Z4155,(R u34 Z1813 34)⟩⟩⟩,⟨⟨⟨Z497,(R u72 Z2057 72),(R Z3224 u128 128),Z497⟩,⟨(R u87 Z948 87),(R (R Z2300 u47 47) u61 61),Z3561,(R u87 Z948 87)⟩,⟨Z1265,(R (R (R Z2644 u99 99) u113 113) u123 123),Z3848,Z1265⟩,⟨Z1512,(R Z2906 u128 128),Z4061,Z1512⟩⟩,⟨⟨(R Z587 u16 16),(R u34 Z2134 34),(R u63 Z3271 63),(R Z587 u16 16)⟩,⟨Z1032,Z2342,Z3632,Z1032⟩,⟨(R u82 Z1331 82),Z2691,Z3885,(R u82 Z1331 82)⟩,⟨Z1540,Z2965,(R u97 Z4092 97),Z1540⟩⟩,⟨⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R (R Z2221 u99 99) u123 123),Z3339,(R (R (R Z665 u69 69) u73 73) u79 79)⟩,⟨(R (R u87 (R Z1177 u85 85) 87) u95 95),(R u127 Z2414 127),Z3739,(R (R u87 (R Z1177 u85 85) 87) u95 95)⟩,⟨Z1400,Z2757,Z3944,Z1400⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),Z3071,Z4129,(R (R (R Z1657 u92 92) u95 95) u128 128)⟩⟩,⟨⟨(R u72 Z818 72),Z2241,Z3467,(R u72 Z818 72)⟩,⟨(R u87 Z1217 87),Z2479,Z3799,(R u87 Z1217 87)⟩,⟨(R (R Z1470 u31 31) u61 61),(R u127 Z2837 127),Z4039,(R (R Z1470 u31 31) u61 61)⟩,⟨(R u34 Z1910 34),(R u127 Z3161 127),Z4160,(R u34 Z1910 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u72 Z184 72),(R u39 (R u7 Z1965 7) 39),(R u127 Z3166 127),Z4165⟩,⟨(R u72 Z823 72),Z2256,Z3495,(R u72 Z823 72)⟩,⟨(R u72 Z1228 72),(R Z2487 u128 128),Z3813,(R u72 Z1228 72)⟩,⟨(R Z1496 u95 95),Z2859,Z4046,(R Z1496 u95 95)⟩⟩,⟨⟨(R u15 Z518 15),Z2077,(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u15 Z518 15)⟩,⟨(R u18 Z971 18),(R Z2326 u101 101),Z3591,(R u18 Z971 18)⟩,⟨(R (R Z1286 u73 73) u81 81),Z2654,Z3861,(R (R Z1286 u73 73) u81 81)⟩,⟨Z1526,Z2912,Z4069,Z1526⟩⟩,⟨⟨(R Z617 u92 92),Z2179,Z3318,(R Z617 u92 92)⟩,⟨(R u18 Z1081 18),Z2349,Z3684,(R u18 Z1081 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2721 u55 55) u61 61),Z3925,(R (R Z1363 u31 31) u59 59)⟩,⟨Z1548,Z2978,(R u97 Z4102 97),Z1548⟩⟩,⟨⟨(R Z695 u16 16),Z2227,Z3415,(R Z695 u16 16)⟩,⟨Z1197,(R (R Z2458 u16 16) u47 47),Z3759,Z1197⟩,⟨Z1407,(R Z2776 u50 50),Z3951,Z1407⟩,⟨(R u39 Z1763 39),(R Z3094 u59 59),Z4136,(R u39 Z1763 39)⟩⟩⟩,⟨⟨⟨(R u1 Z420 1),(R u39 Z2013 39),(R Z3200 u61 61),(R u1 Z420 1)⟩,⟨(R u82 Z907 82),(R (R Z2275 u100 100) u106 106),Z3505,(R u82 Z907 82)⟩,⟨Z1247,Z2594,Z3829,Z1247⟩,⟨Z1501,(R Z2880 u55 55),Z4050,Z1501⟩⟩,⟨⟨(R u15 Z525 15),(R Z2088 u33 33),(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),(R u15 Z525 15)⟩,⟨(R u18 Z982 18),Z2331,Z3598,(R u18 Z982 18)⟩,⟨(R u18 Z1299 18),Z2665,Z3874,(R u18 Z1299 18)⟩,⟨Z1530,(R (R Z2935 u59 59) u61 61),Z4075,Z1530⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z2195 u47 47) u59 59),Z3324,(R u15 Z622 15)⟩,⟨(R u18 Z1094 18),Z2365,Z3706,(R u18 Z1094 18)⟩,⟨Z1381,(R (R Z2747 u101 101) u113 113),Z3931,Z1381⟩,⟨(R (R Z1629 u16 16) u31 31),Z2992,Z4119,(R (R Z1629 u16 16) u31 31)⟩⟩,⟨⟨Z721,Z2231,Z3439,Z721⟩,⟨(R u87 Z1210 87),Z2463,Z3763,(R u87 Z1210 87)⟩,⟨Z1413,Z2788,Z3957,Z1413⟩,⟨(R u34 Z1810 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4140,(R u34 Z1810 34)⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R u39 Z2019 39),Z3220,(R u1 Z426 1)⟩,⟨Z926,Z2285,Z3547,Z926⟩,⟨(R Z1256 u17 17),(R (R Z2620 u55 55) u59 59),Z3840,(R Z1256 u17 17)⟩,⟨Z1507,Z2898,Z4056,Z1507⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u79 79),(R u34 Z2125 34),(R u63 Z3268 63),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z1000 82),Z2337,Z3616,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z2678,Z3882,(R u82 Z1319 82)⟩,⟨Z1536,(R (R Z2961 u105 105) u123 123),(R u97 Z4082 97),Z1536⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z2218 u99 99) u105 105),Z3333,(R u15 Z634 15)⟩,⟨(R u82 Z1121 82),(R (R Z2380 u102 102) u106 106),Z3726,(R u82 Z1121 82)⟩,⟨Z1395,Z2753,Z3937,Z1395⟩,⟨(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3015 u106 106) u114 114),Z4124,(R (R (R Z1654 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z815,Z2236,Z3462,Z815⟩,⟨(R u87 (R u72 Z1214 72) 87),Z2470,Z3787,(R u87 (R u72 Z1214 72) 87)⟩,⟨Z1452,(R (R Z2804 u102 102) u114 114),Z4034,Z1452⟩,⟨(R u39 Z1854 39),(R u127 Z3152 127),Z4156,(R u39 Z1854 39)⟩⟩⟩,⟨⟨⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z2065,(R Z3225 u128 128),(R (R (R Z509 u66 66) u73 73) u106 106)⟩,⟨(R u87 Z950 87),(R (R Z2302 u47 47) u61 61),Z3575,(R u87 Z950 87)⟩,⟨Z1268,(R (R (R Z2646 u99 99) u113 113) u123 123),Z3849,Z1268⟩,⟨Z1513,(R Z2907 u128 128),Z4063,Z1513⟩⟩,⟨⟨(R Z588 u16 16),(R u34 Z2135 34),(R u63 Z3272 63),(R Z588 u16 16)⟩,⟨(R (R (R Z1044 u5 5) u17 17) u23 23),Z2343,Z3633,(R (R (R Z1044 u5 5) u17 17) u23 23)⟩,⟨(R u82 Z1332 82),(R (R Z2696 u100 100) u114 114),Z3886,(R u82 Z1332 82)⟩,⟨Z1541,Z2966,(R u97 Z4094 97),Z1541⟩⟩,⟨⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R (R (R Z2222 u99 99) u105 105) u123 123),Z3341,(R (R (R Z666 u69 69) u73 73) u79 79)⟩,⟨(R (R u87 (R (R Z1179 u71 71) u85 85) 87) u95 95),(R u127 Z2420 127),Z3741,(R (R u87 (R (R Z1179 u71 71) u85 85) 87) u95 95)⟩,⟨Z1401,Z2761,Z3945,Z1401⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3087,Z4130,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z819,Z2242,Z3488,Z819⟩,⟨(R u87 (R u72 Z1218 72) 87),(R Z2482 u128 128),Z3800,(R u87 (R u72 Z1218 72) 87)⟩,⟨(R (R Z1471 u31 31) u61 61),(R u127 (R u87 Z2841 87) 127),Z4040,(R (R Z1471 u31 31) u61 61)⟩,⟨(R u34 Z1916 34),(R u127 Z3162 127),Z4161,(R u34 Z1916 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),(R u39 (R u7 Z1971 7) 39),Z3177,Z4166⟩,⟨(R u18 Z890 18),Z2259,Z3496,(R u18 Z890 18)⟩,⟨Z1235,Z2499,Z3823,Z1235⟩,⟨(R (R Z1497 u85 85) u95 95),Z2872,Z4047,(R (R Z1497 u85 85) u95 95)⟩⟩,⟨⟨(R u15 Z519 15),Z2080,(R u127 Z3254 127),(R u15 Z519 15)⟩,⟨(R u18 Z972 18),(R (R Z2328 u101 101) u105 105),Z3593,(R u18 Z972 18)⟩,⟨Z1288,Z2655,Z3866,Z1288⟩,⟨Z1527,Z2922,Z4070,Z1527⟩⟩,⟨⟨Z618,Z2185,Z3319,Z618⟩,⟨(R u18 Z1083 18),Z2354,Z3686,(R u18 Z1083 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2722 u55 55) u61 61),(R u97 Z3927 97),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1551,(R Z2989 u50 50),Z4114,Z1551⟩⟩,⟨⟨Z707,Z2228,Z3417,Z707⟩,⟨Z1200,(R (R Z2459 u16 16) u47 47),Z3760,Z1200⟩,⟨Z1410,(R Z2778 u50 50),Z3952,Z1410⟩,⟨(R u34 Z1800 34),(R Z3096 u59 59),Z4137,(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u1 Z421 1),(R u39 Z2014 39),(R Z3201 u61 61),(R u1 Z421 1)⟩,⟨(R u82 Z910 82),Z2276,Z3521,(R u82 Z910 82)⟩,⟨Z1248,(R (R Z2615 u55 55) u59 59),Z3830,Z1248⟩,⟨Z1502,(R Z2881 u55 55),(R u97 Z4052 97),Z1502⟩⟩,⟨⟨(R u15 Z531 15),(R Z2089 u33 33),(R u63 Z3265 63),(R u15 Z531 15)⟩,⟨(R u18 Z983 18),Z2332,Z3602,(R u18 Z983 18)⟩,⟨(R u18 Z1303 18),(R Z2670 u50 50),Z3875,(R u18 Z1303 18)⟩,⟨Z1533,(R (R Z2938 u59 59) u61 61),Z4076,Z1533⟩⟩,⟨⟨Z628,(R (R Z2196 u47 47) u59 59),Z3325,Z628⟩,⟨(R u82 Z1113 82),Z2371,Z3719,(R u82 Z1113 82)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2748 u85 85) u113 113),Z3934,(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R (R Z1630 u16 16) u31 31),Z2995,Z4120,(R (R Z1630 u16 16) u31 31)⟩⟩,⟨⟨(R u15 (R u7 Z735 7) 15),Z2232,Z3445,(R u15 (R u7 Z735 7) 15)⟩,⟨(R u87 (R u72 Z1211 72) 87),Z2465,Z3764,(R u87 (R u72 Z1211 72) 87)⟩,⟨Z1414,Z2794,Z3958,Z1414⟩,⟨(R u34 Z1811 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4153,(R u34 Z1811 34)⟩⟩⟩,⟨⟨⟨(R Z483 u2 2),Z2025,Z3221,(R Z483 u2 2)⟩,⟨(R (R (R Z938 u3 3) u17 17) u23 23),(R (R Z2297 u47 47) u61 61),Z3559,(R (R (R Z938 u3 3) u17 17) u23 23)⟩,⟨(R Z1260 u17 17),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3842,(R Z1260 u17 17)⟩,⟨Z1509,Z2901,Z4059,Z1509⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u79 79),(R u34 Z2128 34),(R u63 Z3269 63),(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z1008 82),Z2339,Z3619,(R u82 Z1008 82)⟩,⟨(R u82 Z1322 82),Z2680,Z3883,(R u82 Z1322 82)⟩,⟨Z1538,(R (R (R Z2962 u105 105) u113 113) u123 123),(R u97 Z4084 97),Z1538⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z2219 u105 105) u123 123),Z3335,(R Z643 u5 5)⟩,⟨(R u87 Z1162 87),(R (R Z2381 u102 102) u106 106),Z3733,(R u87 Z1162 87)⟩,⟨Z1397,Z2755,Z3938,Z1397⟩,⟨(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z3016 u106 106) u114 114),Z4127,(R (R (R Z1655 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z816,Z2239,Z3463,Z816⟩,⟨(R u87 Z1215 87),Z2472,Z3789,(R u87 Z1215 87)⟩,⟨Z1453,(R (R Z2805 u102 102) u114 114),Z4035,Z1453⟩,⟨(R u39 Z1866 39),(R u127 Z3153 127),Z4157,(R u39 Z1866 39)⟩⟩⟩,⟨⟨⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z2067,(R Z3226 u128 128),(R (R (R Z510 u66 66) u73 73) u106 106)⟩,⟨Z952,(R (R Z2323 u101 101) u105 105),Z3579,Z952⟩,⟨Z1274,Z2647,Z3854,Z1274⟩,⟨Z1515,(R Z2909 u128 128),Z4064,Z1515⟩⟩,⟨⟨(R Z590 u16 16),Z2170,(R u63 Z3273 63),(R Z590 u16 16)⟩,⟨(R (R (R Z1046 u5 5) u17 17) u23 23),Z2344,Z3635,(R (R (R Z1046 u5 5) u17 17) u23 23)⟩,⟨Z1341,(R (R Z2697 u100 100) u114 114),Z3918,Z1341⟩,⟨Z1542,Z2969,(R u97 Z4096 97),Z1542⟩⟩,⟨⟨(R (R (R Z670 u69 69) u73 73) u79 79),Z2223,Z3352,(R (R (R Z670 u69 69) u73 73) u79 79)⟩,⟨(R (R u87 (R Z1180 u71 71) 87) u95 95),(R (R Z2430 u79 79) u103 103),Z3745,(R (R u87 (R Z1180 u71 71) 87) u95 95)⟩,⟨Z1403,Z2762,Z3946,Z1403⟩,⟨(R u39 Z1751 39),Z3091,Z4131,(R u39 Z1751 39)⟩⟩,⟨⟨(R u72 Z820 72),Z2243,Z3489,(R u72 Z820 72)⟩,⟨Z1223,(R Z2484 u128 128),Z3803,Z1223⟩,⟨(R (R Z1473 u31 31) u61 61),(R u127 Z2843 127),Z4041,(R (R Z1473 u31 31) u61 61)⟩,⟨(R u34 Z1917 34),(R u127 Z3163 127),Z4162,(R u34 Z1917 34)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
