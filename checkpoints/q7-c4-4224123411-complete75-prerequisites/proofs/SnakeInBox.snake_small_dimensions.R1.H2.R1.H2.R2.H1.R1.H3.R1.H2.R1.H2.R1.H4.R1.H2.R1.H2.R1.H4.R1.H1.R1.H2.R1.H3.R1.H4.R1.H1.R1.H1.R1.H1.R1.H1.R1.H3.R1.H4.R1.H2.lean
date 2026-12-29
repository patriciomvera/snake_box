import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391869) (lf 90119) (lf 90119)) (lf 127005338443943) (lf 7047159881) (lf 59930564976683)) (node (node (lf 43432789794823) (lf 12215148598) (lf 43432789794823) (lf 43432789794823)) (lf 15906250925) (lf 131955422757064) (lf 112434528969722038816768052)) (node (node (lf 100615582834835) (lf 16107044931) (lf 100615582834835) (lf 100615582834835)) (lf 4094107701) (lf 66526426882133) (lf 3391773)) (node (lf 121508719730837) (lf 1414163272302936090) (lf 6241787937) (lf 3342667))) (node (node (node (lf 4764917767) (lf 95667712540696) (lf 4764917767) (lf 4764917767)) (lf 3288670217) (lf 50033081278475) (lf 7584194637)) (node (node (lf 936836692953890952) (lf 16107462768) (lf 936836692953890952) (lf 936836692953890952)) (lf 96218744414351) (lf 133604958691475) (lf 136905641238745)) (node (node (lf 101715094462613) (lf 128657222615126) (lf 101715094462613) (lf 101715094462613)) (lf 1499191) (lf 119311441666201) (lf 3309863)) (node (lf 2214846493) (lf 499765) (lf 860261) (lf 3359067))) (node (node (node (lf 13490266249) (lf 95667980976156) (lf 13490266249) (lf 13490266249)) (lf 58827831877675) (lf 7315529805) (lf 1657386792527724592)) (node (node (lf 14161191059) (lf 133052584837166) (lf 14161191059) (lf 14161191059)) (lf 132503030849709) (lf 5973385237) (lf 7852630077)) (node (node (lf 17044376608787) (lf 16108003440) (lf 17044376608787) (lf 17044376608787)) (lf 101167352037526) (lf 990912328639266970) (lf 3359031)) (node (lf 1368227) (lf 614467) (lf 128108608413863) (lf 3424615))) (node (node (node (lf 13624369291) (lf 12214255646) (lf 13624369291) (lf 13624369291)) (lf 8633913991695816810658) (lf 43435743043599) (lf 1666395641519685682)) (node (node (lf 954862087519248530) (lf 117660227125306) (lf 954862087519248530) (lf 954862087519248530)) (lf 92487031301390908245950482) (lf 48934106488855) (lf 3449251)) (node (lf 102814874558603) (lf 136901614297269) (lf 121510666338508) (lf 3522881)) (node (lf 1876141) (lf 56630687948871) (lf 108807751488355205353373736) (lf 3482023)))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 15638012103) (lf 1630362445917274154)) (node (node (lf 9961593105863866925062) (lf 639011) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 8707709976289488486540) (lf 63228026200147) (lf 1117027414004498644)) (node (node (lf 118209782161559) (lf 14630469710) (lf 118209782161559) (lf 118209782161559)) (lf 7852236853) (lf 66526426882121) (lf 3473695)) (node (lf 8117414157133615939724) (lf 12550824107) (lf 1585318752055590944) (lf 3490127))) (node (node (node (lf 10134610055) (lf 10201186328) (lf 10134610055) (lf 10134610055)) (lf 12416524455) (lf 99740291179273090748661770) (lf 132507057873069)) (node (node (lf 936845490254872712) (lf 16644333688) (lf 936845490254872712) (lf 936845490254872712)) (lf 96768768688270) (lf 133605361344659) (lf 136905574121656)) (node (node (lf 119307280507017) (lf 14630559834) (lf 119307280507017) (lf 119307280507017)) (lf 30239992635415) (lf 1117012018962530504) (lf 3326251)) (node (lf 270367) (lf 103916399599773) (lf 1908965) (lf 3539291))) (node (node (node (lf 2885804043) (lf 10469621788) (lf 2885804043) (lf 2885804043)) (lf 58827831861259) (lf 14832738507) (lf 132506990739632)) (node (node (lf 12013756563) (lf 12214452278) (lf 12013756563) (lf 12013756563)) (lf 16174686381) (lf 16443416787) (lf 208914994790460)) (node (node (lf 50031738724379) (lf 16644874360) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136309) (lf 761947) (lf 3326265)) (node (lf 368681) (lf 696397) (lf 127558852591782) (lf 3309929))) (node (node (node (lf 95118293049483) (lf 14362001438) (lf 95118293049483) (lf 95118293049483)) (lf 3288703019) (lf 12322848423038629232654) (lf 134706483585203)) (node (node (lf 30238650343447) (lf 126456320278586) (lf 30238650343447) (lf 30238650343447)) (lf 133602945179827) (lf 12617996332616565440534) (lf 3383707)) (node (lf 120409073868939) (lf 136901614280857) (lf 778331) (lf 3227973)) (node (lf 30239724216359) (lf 98531217821732469624815622) (lf 136904835915977) (lf 3424627)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 8486285992611741450374) (lf 15638143177) (lf 130307900137643)) (node (node (lf 95667109314694) (lf 14630469667) (lf 95667109314694) (lf 95667109314694)) (lf 26941189316623) (lf 63228026183699) (lf 66528306077785)) (node (node (lf 963853893275631750) (lf 15704342606) (lf 963853893275631750) (lf 963853893275631750)) (lf 16443154611) (lf 8120901705) (lf 3195173)) (node (lf 18144022454287) (lf 1548349) (lf 106993846205060452603936802) (lf 3162451))) (node (node (node (lf 13355901063) (lf 126454038577176) (lf 13355901063) (lf 13355901063)) (lf 11879653513) (lf 129206375243915) (lf 1067481769849749676)) (node (node (lf 3422740499) (lf 11677581358) (lf 3422740499) (lf 3422740499)) (lf 3288719405) (lf 1089990970819895442) (lf 1990891)) (node (node (lf 119309428007061) (lf 131956025983066) (lf 119309428007061) (lf 119309428007061)) (lf 1396146124410372118) (lf 51133398278171) (lf 3522863)) (node (lf 270361) (lf 4094107681) (lf 57731273482311) (lf 3440993))) (node (node (node (lf 5033517067) (lf 126454307012636) (lf 5033517067) (lf 5033517067)) (lf 102816082665643) (lf 14027432077) (lf 1085497268139327664)) (node (node (lf 86321931657363) (lf 15369420854) (lf 86321931657363) (lf 86321931657363)) (lf 32439284441139) (lf 14564368533) (lf 3162371)) (node (node (lf 50029859659787) (lf 136354877866086) (lf 50029859659787) (lf 50029859659787)) (lf 66524279136297) (lf 6241869853) (lf 3506491)) (node (lf 10773348927599370633250) (lf 1745097) (lf 62129454243913) (lf 3457387))) (node (node (node (lf 13758603405) (lf 15435874334) (lf 13758603405) (lf 13758603405)) (lf 3288702989) (lf 5436465225) (lf 2007157)) (node (node (lf 47830836371475) (lf 136351925076026) (lf 47830836371475) (lf 47830836371475)) (lf 133602945163411) (lf 118211661586583) (lf 3326223)) (node (lf 981886983751221386) (lf 1116994424494424216) (lf 6376087639) (lf 3162439)) (node (lf 56628540203047) (lf 117661167575174) (lf 132506789159081) (lf 3252619)))) (node (node (node (node (lf 1543626759) (lf 85772107743256) (lf 1543626759) (lf 1543626759)) (lf 3825541159) (lf 1663051) (lf 62129722712141)) (node (node (lf 14027071631) (lf 15436374118) (lf 14027071631) (lf 14027071631)) (lf 1360113478899384334) (lf 120410953392339) (lf 1693419988130267224)) (node (node (lf 1253401) (lf 119861129461846) (lf 1253401) (lf 1253401)) (lf 12685058197) (lf 103972048106303450790821912) (lf 3326245)) (node (lf 10551960966121102983182) (lf 499771) (lf 1089997568963535010) (lf 3359063))) (node (node (node (lf 10268778631) (lf 136349643374616) (lf 10268778631) (lf 10268778631)) (lf 8560118009301034123400) (lf 1679437) (lf 62129722499121)) (node (node (lf 5570453523) (lf 15369355310) (lf 5570453523) (lf 5570453523)) (lf 7583703085) (lf 6241820755) (lf 1925307)) (node (node (lf 7969822186296669536392) (lf 15436914790) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 100617327796375) (lf 12765570287955624935450) (lf 3162419)) (node (lf 319523) (lf 175925887434784) (lf 1612345848116068390) (lf 3539297))) (node (node (node (lf 10403045515) (lf 136349911810076) (lf 10403045515) (lf 10403045515)) (lf 102816082649227) (lf 8707854109071898132620) (lf 64329148424243)) (node (node (lf 117110136283283) (lf 133053121708086) (lf 117110136283283) (lf 117110136283283)) (lf 63225878470707) (lf 9003002018649834406036) (lf 3260675)) (node (node (lf 85232590831888008332066826) (lf 133057014022256) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 8120639529) (lf 6241755165) (lf 3408193)) (node (lf 1417385) (lf 1630279) (lf 66528037642313) (lf 3285391))) (node (node (node (lf 25840603750411) (lf 16643981342) (lf 25840603750411) (lf 25840603750411)) (lf 12684992683) (lf 7583965257) (lf 7852679253)) (node (node (lf 47832447049751) (lf 827459) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 118761685827734) (lf 3244315)) (node (lf 86322065875085) (lf 33539064422427) (lf 6376054815) (lf 3162443)) (node (lf 88859811084653856798556166) (lf 5973286983) (lf 9150666052578913616040) (lf 3539321))))) (node (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (lf 100616656707719) (lf 99135754527527676485877768) (lf 58830516477995)) (node (node (lf 43433863536647) (lf 12482723875) (lf 43433863536647) (lf 43433863536647)) (lf 12684992653) (lf 1728595) (lf 136905641320661)) (node (node (lf 118207768879251) (lf 16241279043) (lf 118207768879251) (lf 118207768879251)) (lf 3825639445) (lf 5973401673) (lf 3359007)) (node (lf 6936696433977169445004) (lf 1414162721943142426) (lf 5973352481) (lf 3359055))) (node (node (node (lf 4765048839) (lf 100065759117336) (lf 4765048839) (lf 4765048839)) (lf 7046832169) (lf 58829174300683) (lf 7584194605)) (node (node (lf 936845489046913160) (lf 16241279011) (lf 936845489046913160) (lf 936845489046913160)) (lf 792729753094504590) (lf 133605361377491) (lf 136905641107641)) (node (node (lf 119307280507029) (lf 131955757547606) (lf 119307280507029) (lf 119307280507029)) (lf 31339772796967) (lf 136903762043033) (lf 3162411)) (node (lf 2214846493) (lf 499757) (lf 893029) (lf 3391835))) (node (node (node (lf 900812294652502150) (lf 100066027552796) (lf 900812294652502150) (lf 900812294652502150)) (lf 32438747488267) (lf 5436448781) (lf 1657386792259289136)) (node (node (lf 10403111059) (lf 136351119769646) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 7852499029) (lf 7852499005)) (node (node (lf 17044376608779) (lf 16241279077) (lf 17044376608779) (lf 17044376608779)) (lf 100617260679318) (lf 1810525) (lf 3424567)) (node (lf 1400995) (lf 680003) (lf 127558852821190) (lf 3457383))) (node (node (node (lf 13624500363) (lf 12482723870) (lf 13624500363) (lf 13624500363)) (lf 8633859947400709554314) (lf 12322848423588720623686) (lf 1666395090623021106)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 92487031319405306755432466) (lf 12617996333166656897094) (lf 3482023)) (node (lf 120407060603019) (lf 101717107875993) (lf 121510666338460) (lf 3547567)) (node (lf 1876149) (lf 47834057990151) (lf 136905372803303) (lf 3506545)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 13490512009) (lf 1630361895557480490)) (node (node (lf 81605370723245044522893318) (lf 1335374) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1433647) (lf 63228026216531) (lf 1103514964915290292)) (node (node (lf 118209782145171) (lf 827470) (lf 118209782145171) (lf 118209782145171)) (lf 12416622771) (lf 66526426882073) (lf 3490079)) (node (lf 8117414155484147122316) (lf 12550824091) (lf 1585318751787155488) (lf 3539279))) (node (node (node (lf 11208351879) (lf 117657945423896) (lf 11208351879) (lf 11208351879)) (lf 11342766217) (lf 99740291233316286277107722) (lf 132507057627309)) (node (node (lf 1204243) (lf 100067235512366) (lf 1204243) (lf 1204243)) (lf 96768768655502) (lf 1089990970954121427) (lf 136905573990584)) (node (node (lf 119307817394325) (lf 15369715802) (lf 119307817394325) (lf 119307817394325)) (lf 1396146674501828646) (lf 977398781112287384) (lf 3359023)) (node (lf 2214830105) (lf 103916332548268) (lf 1941733) (lf 3318163))) (node (node (node (lf 5033287691) (lf 117658213859356) (lf 5033287691) (lf 5033287691)) (lf 90067113590792198824411146) (lf 15906480331) (lf 1085497268139327664)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (lf 16174686377) (lf 14295916693) (lf 208914994659388)) (node (node (lf 32437673615379) (lf 128658296356966) (lf 32437673615379) (lf 32437673615379)) (lf 3825655849) (lf 6241869853) (lf 3359035)) (node (lf 434217) (lf 827477) (lf 127008761233574) (lf 3342697))) (node (node (node (lf 112710479093899) (lf 14630469662) (lf 112710479093899) (lf 112710479093899)) (lf 4094009387) (lf 1712209) (lf 16309313715)) (node (node (lf 47830836387863) (lf 128655343566906) (lf 47830836387863) (lf 47830836387863)) (lf 102816485367955) (lf 119311441748167) (lf 3178761)) (node (lf 981870491076804746) (lf 136901614182553) (lf 778327) (lf 3260741)) (node (lf 56628003282983) (lf 127008023060679) (lf 136904835915945) (lf 3539315)))) (node (node (node (node (lf 89070240874630) (lf 3473791) (lf 89070240874630) (lf 89070240874630)) (lf 8486322021408760414342) (lf 14564270217) (lf 1062978719843958954)) (node (node (lf 9597722761) (lf 14631067738) (lf 9597722761) (lf 9597722761)) (lf 25841409253391) (lf 102157552558725185994768402) (lf 66528306077753)) (node (node (lf 963870386017198226) (lf 16107044942) (lf 963870386017198226) (lf 963870386017198226)) (lf 12685090997) (lf 5973286937) (lf 3227941)) (node (lf 18144022421519) (lf 4094124085) (lf 106994141352965631956762658) (lf 3277139))) (node (node (node (lf 13356032135) (lf 128653061865496) (lf 13356032135) (lf 13356032135)) (lf 15637815465) (lf 129207314768011) (lf 1974385)) (node (node (lf 5570224147) (lf 117659421818926) (lf 5570224147) (lf 5570224147)) (lf 3288719401) (lf 1089990970954113170) (lf 1990875)) (node (node (lf 6789122479188201341064) (lf 133055537627226) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957927) (lf 51133398212635) (lf 3178801)) (node (lf 10805813401) (lf 4094042145) (lf 57731273482279) (lf 3473761))) (node (node (node (lf 10403029131) (lf 128653330300956) (lf 10403029131) (lf 10403029131)) (lf 96218878664843) (lf 15906611405) (lf 1990771)) (node (node (lf 99516071190675) (lf 126456051843126) (lf 99516071190675) (lf 99516071190675)) (lf 63225610018867) (lf 16443482325) (lf 3187075)) (node (node (lf 50031738740763) (lf 131957099724906) (lf 50031738740763) (lf 50031738740763)) (lf 3825639449) (lf 761941) (lf 3522875)) (node (lf 1384611) (lf 1876169) (lf 62129454243881) (lf 3506539))) (node (node (node (lf 13758734477) (lf 15704342558) (lf 13758734477) (lf 13758734477)) (lf 7315267629) (lf 62127843434569) (lf 8121131123)) (node (node (lf 47832446984211) (lf 639043) (lf 47832446984211) (lf 47832446984211)) (lf 8929061901273753084066) (lf 118761685926086) (lf 3211543)) (node (lf 1286173) (lf 1531963) (lf 6376087631) (lf 3211591)) (node (lf 56628003266567) (lf 126457260597382) (lf 136904835670185) (lf 3375481)))) (node (node (node (node (lf 2617368583) (lf 10200793112) (lf 2617368583) (lf 2617368583)) (lf 2751782921) (lf 50033081294923) (lf 62129722712109)) (node (node (lf 14027071629) (lf 15704342563) (lf 14027071629) (lf 14027071629)) (lf 1360112928808026126) (lf 133605092925651) (lf 1693419988130267192)) (node (node (lf 84628054252200188107210772) (lf 14362124374) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 16443220149) (lf 136903762043093) (lf 3162407)) (node (lf 10551960966121102950414) (lf 4094124085) (lf 1089999767986790562) (lf 3424599))) (node (node (node (lf 92919001325703) (lf 10469228572) (lf 92919001325703) (lf 92919001325703)) (lf 1400875) (lf 5436448843) (lf 62129454063665)) (node (node (lf 10134659219) (lf 126455514972206) (lf 10134659219) (lf 10134659219)) (lf 7583703081) (lf 7852433491) (lf 1794235)) (node (node (lf 7969822190145161576584) (lf 15704342629) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167352135846) (lf 12765570287405265141786) (lf 3277107)) (node (lf 352291) (lf 175925887369248) (lf 1612345298024710182) (lf 3228003))) (node (node (node (lf 11476787339) (lf 286750) (lf 11476787339) (lf 11476787339)) (lf 129205167055019) (lf 44535523139655) (lf 63228563054643)) (node (node (lf 99516339658901) (lf 136351656640566) (lf 99516339658901) (lf 99516339658901)) (lf 63225610002451) (lf 1761367) (lf 3293443)) (node (node (lf 85232590957988797898440714) (lf 136355548954736) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 8120639513) (lf 761885) (lf 3440961)) (node (lf 1482921) (lf 47834058006599) (lf 66528037642281) (lf 3375473))) (node (node (node (lf 43432789794827) (lf 11677319203) (lf 43432789794827) (lf 43432789794827)) (lf 11611234445) (lf 12396716465226540220488) (lf 7852679221)) (node (node (lf 47832446984199) (lf 1876035) (lf 47832446984199) (lf 47832446984199)) (lf 3825639475) (lf 118211594469526) (lf 3277083)) (node (lf 103914386186389) (lf 32439015923739) (lf 6375989279) (lf 3195211)) (node (lf 88859811120682653817520134) (lf 7047028807) (lf 1925227) (lf 3187075))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 3473789) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 14027399367) (lf 1630362445917470794)) (node (node (lf 43433863667727) (lf 12483584058) (lf 43433863667727) (lf 43433863667727)) (lf 15906349229) (lf 50033618231379) (lf 136905641320629)) (node (node (lf 100615582834823) (lf 16643981379) (lf 100615582834823) (lf 100615582834823)) (lf 7852204085) (lf 8120901719) (lf 3408159)) (node (lf 8117288054694580748428) (lf 12685107379) (lf 1585318752055656528) (lf 3408207))) (node (node (node (lf 11208302727) (lf 102264782405656) (lf 11208302727) (lf 11208302727)) (lf 7046897705) (lf 58829979607051) (lf 110016382146554406048989228)) (node (node (lf 936845490254889100) (lf 16241680498) (lf 936845490254889100) (lf 936845490254889100)) (lf 96768768688294) (lf 120410953375891) (lf 136904835801273)) (node (node (lf 101715631349911) (lf 133055269191766) (lf 101715631349911) (lf 101715631349911)) (lf 31339772796951) (lf 136903762026649) (lf 3244331)) (node (lf 2214846489) (lf 499741) (lf 958565) (lf 3473755))) (node (node (node (lf 1138699) (lf 102265050841116) (lf 1138699) (lf 1138699)) (lf 58827831894059) (lf 7315628109) (lf 132507057856689)) (node (node (lf 12013723795) (lf 102266795671606) (lf 12013723795) (lf 12013723795)) (lf 132503030849705) (lf 14564368595) (lf 7315628093)) (node (node (lf 32437673631771) (lf 16242221170) (lf 32437673631771) (lf 32437673631771)) (lf 1515577) (lf 6241869909) (lf 3522871)) (node (lf 1466531) (lf 811075) (lf 127558852821158) (lf 3178857))) (node (node (node (lf 7453250302387237781643) (lf 548894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 8633913990596238000266) (lf 12322848423588720623630) (lf 16443662563)) (node (node (lf 17044108140563) (lf 12483076154) (lf 17044108140563) (lf 17044108140563)) (lf 102816619602099) (lf 12617996333166656897046) (lf 3514795)) (node (lf 120409073885339) (lf 136901614297257) (lf 121510666272924) (lf 3178821)) (node (lf 1026919682631073954) (lf 56630151012359) (lf 132506789404873) (lf 3539313)))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (lf 127005875298439) (lf 14564335817) (lf 15906726115)) (node (node (lf 11745222795) (lf 14362001443) (lf 11745222795) (lf 11745222795)) (lf 26941189349415) (lf 50033618214931) (lf 1117027413064843444)) (node (node (lf 118209782145159) (lf 1876046) (lf 118209782145159) (lf 118209782145159)) (lf 12685058227) (lf 8120901717) (lf 3522847)) (node (lf 8117414157133615890572) (lf 12550758555) (lf 1859683) (lf 3244369))) (node (node (node (lf 13355835527) (lf 119856968712216) (lf 13355835527) (lf 13355835527)) (lf 15637749927) (lf 129207314784459) (lf 1080994218402152652)) (node (node (lf 1812111379) (lf 102266258800686) (lf 1812111379) (lf 1812111379)) (lf 96218677297294) (lf 981902380739747986) (lf 1121530463204868280)) (node (node (lf 101715094446217) (lf 126458467762266) (lf 101715094446217) (lf 101715094446217)) (lf 1396146674501828630) (lf 1794139) (lf 3408175)) (node (lf 2214830105) (lf 103915929829532) (lf 2007269) (lf 3375457))) (node (node (node (lf 2885902347) (lf 119857237147676) (lf 2885902347) (lf 2885902347)) (lf 90068884478223274941366282) (lf 14832771277) (lf 132506990543024)) (node (node (lf 14161436819) (lf 119858981978166) (lf 14161436819) (lf 14161436819)) (lf 1080961229026328744) (lf 14832836821) (lf 208914457788476)) (node (node (lf 50029859659795) (lf 131956831289446) (lf 50029859659795) (lf 50029859659795)) (lf 3825655833) (lf 6241869909) (lf 3391803)) (node (lf 434221) (lf 11953940565911115726914) (lf 1908841) (lf 3359083))) (node (node (node (lf 112711552835723) (lf 827422) (lf 112711552835723) (lf 112711552835723)) (lf 7315234859) (lf 5436465229) (lf 16309182643)) (node (node (lf 47832447000599) (lf 131953878499386) (lf 47832447000599) (lf 47832447000599)) (lf 102816619585683) (lf 119311441748119) (lf 3211535)) (node (lf 981886983818403986) (lf 833265998702641304) (lf 778319) (lf 3293509)) (node (lf 56628540153895) (lf 118210990497927) (lf 136905372803273) (lf 3309941)))) (node (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (lf 1384489) (lf 15638012041) (lf 1941613)) (node (node (lf 14026924173) (lf 1876003) (lf 14026924173) (lf 14026924173)) (lf 1360113478899417126) (lf 102158438002440724053245970) (lf 66528305946681)) (node (node (lf 963870386017198214) (lf 16241279054) (lf 963870386017198214) (lf 963870386017198214)) (lf 12416622741) (lf 8120901657) (lf 3260709)) (node (lf 17044242358287) (lf 4094124077) (lf 133606435250403) (lf 3293523))) (node (node (node (lf 7305658333200028598407) (lf 131951596797976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15637881001) (lf 128656552321162) (lf 62129722695761)) (node (node (lf 3422773267) (lf 119858445107246) (lf 3422773267) (lf 3422773267)) (lf 62125695688745) (lf 1744981) (lf 1990843)) (node (node (lf 7969714099905612644488) (lf 136354072559706) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107957911) (lf 12765570287955625001034) (lf 3211569)) (node (lf 10805805208) (lf 3825606689) (lf 1612345848116297798) (lf 3490145))) (node (node (node (lf 11476770955) (lf 131951865233436) (lf 11476770955) (lf 11476770955)) (lf 129204361732267) (lf 14832738445) (lf 64329148555347)) (node (node (lf 117108257235091) (lf 128655075131446) (lf 117108257235091) (lf 117108257235091)) (lf 63225878454323) (lf 14832803989) (lf 3195139)) (node (node (lf 50031738707987) (lf 133056611369066) (lf 50031738707987) (lf 50031738707987)) (lf 8120639541) (lf 6241820701) (lf 3350935)) (node (lf 1417379) (lf 1745101) (lf 66527500755017) (lf 3244397))) (node (node (node (lf 112711552966797) (lf 16107044894) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 7583965263) (lf 66528306159701)) (node (node (lf 30238650327047) (lf 14362001475) (lf 30238650327047) (lf 30238650327047)) (lf 8929043885775664726162) (lf 972895731106496662) (lf 3277079)) (node (lf 85837127663781805736280084) (lf 33539064487979) (lf 6376087583) (lf 3342663)) (node (lf 56628540137479) (lf 1646665) (lf 8855486620552901755048) (lf 3424633)))) (node (node (node (node (lf 4764852231) (lf 10200834072) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 58829174317131) (lf 7315742797)) (node (node (lf 14027202697) (lf 15704809578) (lf 14027202697) (lf 14027202697)) (lf 97318524510375) (lf 118211795902611) (lf 1693419988130136120)) (node (node (lf 84628054252200188107210760) (lf 15369683030) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443154581) (lf 119311441764505) (lf 3211559)) (node (lf 10551960965571011592206) (lf 4094124077) (lf 1876069) (lf 3490135))) (node (node (node (lf 11342651529) (lf 10469269532) (lf 11342651529) (lf 11342651529)) (lf 32438747504683) (lf 6241755211) (lf 1657386792527921232)) (node (node (lf 10403094675) (lf 128654538260526) (lf 10403094675) (lf 10403094675)) (lf 11216124826914795126824) (lf 6241853525) (lf 133056612221114)) (node (node (lf 7969822190145161560200) (lf 15705350250) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167352135830) (lf 14832853203) (lf 3309875)) (node (lf 417827) (lf 175925618933792) (lf 128108608643271) (lf 3309923))) (node (node (node (lf 13624270987) (lf 1335326) (lf 13624270987) (lf 13624270987)) (lf 129204361715851) (lf 44535523139599) (lf 1666395641519816786)) (node (node (lf 117108525703317) (lf 12482797626) (lf 117108525703317) (lf 117108525703317)) (lf 63225878437907) (lf 48934106587207) (lf 3326211)) (node (node (lf 102814874558611) (lf 136355683172466) (lf 102814874558611) (lf 102814874558611)) (lf 94300641405253634983526424) (lf 121510733455517) (lf 3473729)) (node (lf 1876137) (lf 56630151028807) (lf 108807456308923179341512744) (lf 3408241))) (node (node (node (lf 43433863536651) (lf 11678277678) (lf 43433863536651) (lf 43433863536651)) (lf 15906218155) (lf 16174948557) (lf 8121131093)) (node (node (lf 84022336846697872777953286) (lf 15435874371) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4094074931) (lf 1777753) (lf 3293467)) (node (lf 103914386186381) (lf 1414163272303001642) (lf 6241853521) (lf 3244363)) (node (lf 100617059377319) (lf 5973352521) (lf 59930565173323) (lf 3219847))))) (node (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 14564270279) (lf 1630362445917470762)) (node (node (lf 9961593097067773902854) (lf 1335363) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 15906218125) (lf 63227757764691) (lf 136905641074869)) (node (node (lf 118207768879239) (lf 14362001486) (lf 118207768879239) (lf 118207768879239)) (lf 4094074901) (lf 5973401625) (lf 3440927)) (node (lf 8117414157133615939732) (lf 12685107371) (lf 1585318752055656480) (lf 3457359))) (node (node (node (lf 13355786375) (lf 10201096216) (lf 13355786375) (lf 13355786375)) (lf 11879653543) (lf 99739700883462732043010058) (lf 132507057873101)) (node (node (lf 936845490254889096) (lf 16643981347) (lf 936845490254889096) (lf 936845490254889096)) (lf 792729753094504590) (lf 133605092909203) (lf 136905574121688)) (node (node (lf 101715094462601) (lf 136353804124246) (lf 101715094462601) (lf 101715094462601)) (lf 31339772698647) (lf 136903761928345) (lf 3309867)) (node (lf 2214846489) (lf 103916399665309) (lf 1876195) (lf 3490139))) (node (node (node (lf 1812062219) (lf 10469531676) (lf 1812062219) (lf 1812062219)) (lf 58827026554891) (lf 14027432139) (lf 132506990739664)) (node (node (lf 14161207443) (lf 12214362166) (lf 14161207443) (lf 14161207443)) (lf 16174686383) (lf 14832804051) (lf 208914994790492)) (node (node (lf 50029859676187) (lf 16643981413) (lf 50029859676187) (lf 50029859676187)) (lf 3825655861) (lf 6241869901) (lf 3211577)) (node (lf 1859747) (lf 630857) (lf 1044962122311188646) (lf 3211625))) (node (node (node (lf 10537246859) (lf 639006) (lf 10537246859) (lf 10537246859)) (lf 1417261) (lf 12322848423588720590862) (lf 16443662547)) (node (node (lf 17044108140551) (lf 15369453626) (lf 17044108140551) (lf 17044108140551)) (lf 100617462112403) (lf 12617996333166656798742) (lf 3547567)) (node (lf 120409073868947) (lf 136901614297241) (lf 6376087631) (lf 3195205)) (node (lf 1368103) (lf 98530627489893313900199942) (lf 132506789404841) (lf 3391859)))) (node (node (node (node (lf 1335435) (lf 3408255) (lf 1335435) (lf 1335435)) (lf 6715398561535624495238) (lf 15638077641) (lf 15906726059)) (node (node (lf 11745222791) (lf 14362632278) (lf 11745222791) (lf 11745222791)) (lf 26941189349391) (lf 63227757748243) (lf 2039929)) (node (node (lf 819738705199775878) (lf 15435874382) (lf 819738705199775878) (lf 819738705199775878)) (lf 12148170901) (lf 5973385241) (lf 3178789)) (node (lf 18144022454295) (lf 846779546229620890) (lf 63229100089443) (lf 3260753))) (node (node (node (lf 11208417415) (lf 10201374744) (lf 11208417415) (lf 11208417415)) (lf 12416589993) (lf 120410282221707) (lf 1080994218402152620)) (node (node (lf 1812127763) (lf 11677491246) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 1089988771796639890) (lf 136904768684216)) (node (node (lf 119307280490633) (lf 128657491050586) (lf 119307280490633) (lf 119307280490633)) (lf 1396146674501730326) (lf 51133398278219) (lf 3457327)) (node (lf 270365) (lf 4094107697) (lf 1892455) (lf 3408225))) (node (node (node (lf 5033385995) (lf 10469810204) (lf 5033385995) (lf 5033385995)) (lf 90068884532266470469812234) (lf 15906513101) (lf 132506722107568)) (node (node (lf 7748434236364146507923) (lf 12214640694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466419) (lf 16443449557) (lf 3129438)) (node (node (lf 32437673615371) (lf 133056342933606) (lf 32437673615371) (lf 32437673615371)) (lf 8120639543) (lf 6241869901) (lf 3473723)) (node (lf 827445) (lf 1679561) (lf 66528037642343) (lf 3391851))) (node (node (node (lf 11611119757) (lf 1875998) (lf 11611119757) (lf 11611119757)) (lf 4094042157) (lf 62127843434573) (lf 1099011914909499570)) (node (node (lf 30238650327059) (lf 133053390143546) (lf 30238650327059) (lf 30238650327059)) (lf 133603213631667) (lf 119311441649815) (lf 3244303)) (node (lf 981886983818403978) (lf 1116994424628740264) (lf 778271) (lf 3342661)) (node (lf 30239724199943) (lf 127008023044231) (lf 136905372803241) (lf 3342709)))) (node (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (lf 3288670247) (lf 8560262142083443769480) (lf 7584194667)) (node (node (lf 10805698697) (lf 15435874339) (lf 10805698697) (lf 10805698697)) (lf 1360113478899417102) (lf 102158438020455122562727954) (lf 66527500640313)) (node (node (lf 963870385950048390) (lf 16643981390) (lf 963870385950048390) (lf 963870385950048390)) (lf 16443187381) (lf 66526426767385) (lf 3309861)) (node (lf 10551960966121102983190) (lf 4094124061) (lf 1053968771944571042) (lf 3342675))) (node (node (node (lf 1188972293469052934) (lf 133051108442136) (lf 1188972293469052934) (lf 1188972293469052934)) (lf 15637749897) (lf 128657491845258) (lf 62129722695729)) (node (node (lf 5570256915) (lf 11677769774) (lf 5570256915) (lf 5570256915)) (lf 7583703087) (lf 5973385299) (lf 1925339)) (node (node (lf 7969822190145161576596) (lf 15435874405) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107859607) (lf 12765570287955625000986) (lf 3244337)) (node (lf 1335331) (lf 175925887434800) (lf 1612345848116297766) (lf 3514795))) (node (node (node (lf 13624254603) (lf 133051376877596) (lf 13624254603) (lf 13624254603)) (lf 102815948431499) (lf 15906480269) (lf 64329148555315)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (lf 32439284424723) (lf 16443416725) (lf 3227907)) (node (node (lf 85231410240267290920763402) (lf 136355146301546) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 3825541145) (lf 761933) (lf 3375425)) (node (lf 1482915) (lf 125358554317000) (lf 66527500754985) (lf 3309933))) (node (node (node (lf 1171471) (lf 16241279006) (lf 1171471) (lf 1171471)) (lf 11879686315) (lf 7583965261) (lf 66528306159669)) (node (node (lf 47830836371463) (lf 14630469699) (lf 47830836371463) (lf 47830836371463)) (lf 8929061900174174208146) (lf 118761685926038) (lf 3490073)) (node (lf 85837127663781805736280076) (lf 33539064487963) (lf 6376054863) (lf 3424585)) (node (lf 88858040197222780681601030) (lf 5436416071) (lf 9150634525732254580904) (lf 3449251)))) (node (node (node (node (lf 2617434119) (lf 10939990040) (lf 2617434119) (lf 2617434119)) (lf 3825606697) (lf 58829979639883) (lf 7315742765)) (node (node (lf 792721504878035080) (lf 16107044899) (lf 792721504878035080) (lf 792721504878035080)) (lf 97318524477583) (lf 120410819158163) (lf 1693419987324829752)) (node (node (lf 84122774184073) (lf 126458199326806) (lf 84122774184073) (lf 84122774184073)) (lf 9002857885867424759956) (lf 136903762043081) (lf 3260711)) (node (lf 1318945) (lf 4094124061) (lf 827491) (lf 3211609))) (node (node (node (lf 13490135177) (lf 10940022812) (lf 13490135177) (lf 13490135177)) (lf 58827026571307) (lf 6241787981) (lf 1657386792527921200)) (node (node (lf 12013707411) (lf 131953073193006) (lf 12013707411) (lf 12013707411)) (lf 11879702701) (lf 7852466261) (lf 7852630109)) (node (node (lf 1269787) (lf 16107044965) (lf 1269787) (lf 1269787)) (lf 828762948696850582) (lf 14698569883) (lf 3326259)) (node (lf 811043) (lf 581699) (lf 128108608643239) (lf 3342691))) (node (node (node (lf 11476885643) (lf 11677319198) (lf 11476885643) (lf 11476885643)) (lf 129205167022219) (lf 44535523106831) (lf 1666395641519816754)) (node (node (lf 954862087250813074) (lf 12482887738) (lf 954862087250813074) (lf 954862087250813074)) (lf 92484965266054652776169490) (lf 48934106587159) (lf 3350935)) (node (lf 120407060603027) (lf 101717107974297) (lf 121510733389981) (lf 3506497)) (node (lf 1482925) (lf 56630687899719) (lf 108807751456828358694338600) (lf 3457393))) (node (node (node (lf 25840603750407) (lf 12214255651) (lf 25840603750407) (lf 25840603750407)) (lf 12685025453) (lf 16174948553) (lf 8121131061)) (node (node (lf 84023517546404981246148614) (lf 15704342595) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852171315) (lf 5973401685) (lf 3326235)) (node (lf 121508719730843) (lf 1414163272303001626) (lf 6241853473) (lf 3293515)) (node (lf 96218610196615) (lf 7047094345) (lf 59930565173291) (lf 3375485))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x245c2b3847508c5 0x118a2b3c95b126a 0x258623a895f8ada 0x258e1df83c50b69) (w 0x25960dc81bf0b6d 0x1c0a4b3c40d07ad 0x25ae3ab8969901a 0x173c4b6c5151061)) (q (w 0x25c6406875692df 0x25ce4ad85151069 0x6a44bac153032d 0x24d443c88f10ad2) (w 0x1d86373876092ef 0x1d7a4b6c96d12a1 0x25e638583bd0dca 0x1d6c4bdc7f70fe9))) (q (q (w 0x25f62ca85c28eb7 0x1caa4bfc52107ad 0x1fdc3d84981901a 0x15bc2c547f58fea) (w 0x173c34c49838352 0x261e4b487ac930b 0x202c36749898336 0x2034405498b8dd2)) (q (w 0x1b3c4c7c7ad131b 0x1d2a4c9c58b1323 0x1b8c3e1474b901a 0x1fca4cac5bb0f87) (w 0x265e367898d931a 0x1caa4ccc7f30d35 0xd1419e472b92e2 0x267611685f89337)))) (q (q (q (w 0xcf24cfc80d0fb5 0x1c324d0c10105e2 0x96c15649a38dce 0x269e0f88294934b) (w 0x1b3a4d4c2b70779 0x1b9c40b49ab902a 0x1c22386c70d0d9e 0x21524d6c72f0fc2)) (q (w 0xe5c42649af872e 0x96c43149b18772 0x79c1a149b390be 0x41c27c49b58b76) (w 0x15a42b58918936f 0x26ee0a981989373 0x218c4dec245052d 0x270634b8642937f))) (q (q (w 0x1c3c39cc7fb0e71 0xcaa4e1c1d105c2 0x17042fb49c5869e 0xe641db49c78812) (w 0x1a3618b868c9393 0x272e33f839b0d91 0xad615a85db0c7d 0x13e24e6c0250085)) (q (w 0xfca4e7c405081a 0x3a40cd49d1880a 0x1d2c3ab49d3834e 0xe641dc837d13ab) (w 0x8242e249d78352 0x276e29186ae93b3 0x27761dd896b0335 0x277e40088030f5d))))) (q (q (q (q (w 0x1ffa4f0c88f0025 0xd8c09949e38dd2 0x279e3db87b493cb 0x27ae2c489e98ebe) (w 0xcc24f6c7e10f0d 0x1edc3c449ef86f6 0x1b8637087428f13 0x1622381c9e30e05)) (q (w 0x200c3ac4987930e 0x27c61dd89e39002 0x27ce0af81630025 0x1eb44fac80d0f41) (w 0x27e6372875093ef 0x1c143a6c8030e99 0x27e64fc87a693f7 0x27ce44289f311c5))) (q (q (w 0x584449c8930025 0x27ce4f9816502ba 0x1dba442c8850025 0x27f638c83cd0dbe) (w 0x25fa408c8110d9d 0x1b8c397497f8a3a 0x28063ae829913ff 0x5b60b7800d02d9)) (q (w 0x1d5c0b7c80d0e81 0x1e6e3fb879a8e83 0x1c1a3ccc80d0f31 0x22040094a038dc2) (w 0x1cbc3f088129103 0x281614c872f8d9e 0x249a398c6e70e61 0xd0a503c8cb069e)))) (q (q (q (w 0x1e643d64a098412 0x282e40188008f33 0x1aaa385c6e50e15 0x1ff43884a0d8a46) (w 0x16223a3c1d10e8e 0x792372c6e50f6a 0xf32447c91d111e 0x1b7c38c4a0f8eca)) (q (w 0xc0c3b786df83a2 0x27a41dd4303879a 0x284625284f68e33 0x284e0e081c50685) (w 0x1e0a500ca010775 0x285e3d68a15901a 0x1c2250cc8030f45 0x178c48f470993da))) (q (q (w 0x122c4354a1b9246 0x6040704a1d90ee 0x217a070c31909aa 0x172218cc8b10af6) (w 0x82415644d58412 0xeec4b8880a943f 0x28861d289718d9e 0x287635d86b51439)) (q (w 0x66a511c5cf0b71 0x1d1c1ae4a2592f2 0x21f40094747928e 0x284e5098012944f) (w 0x21ca445c88b0025 0x28ae43b8a298b1e 0x193a516c55f0309 0x127427b4a2f93a2)))))) (q (q (q (q (q (w 0x842519c51d1463 0x103c2fb42118382 0x205251ac64d0c92 0x1c340cd48158f6e) (w 0x16a42d686a8946f 0x404176833c9473 0x1034208864e9477 0x28fe37187de947b)) (q (w 0x290645985051185 0xe023e6c80d0f99 0x1fa2521c39f048a 0x16c04f47e98fee) (w 0x15b44334a4580aa 0x278c1dc4a478ade 0x292e11a84169493 0x18c2526c7f30d3d))) (q (q (w 0x27541bf4a4f8b56 0x1fec3684a518772 0x744002870f14a7 0x295e11f824714ab) (w 0x1f9a52cc67310f1 0x91414d47e79006 0x29761a7895694b7 0x1cae14b872b0775)) (q (w 0x1b4636986d10009 0x1982369ca0b0fb9 0x9dc1324a5f8ce6 0x298e401872c94c3) (w 0x20e2532c3910771 0x230a533c34d069e 0x13d2534c8f1048a 0x1b9c3a944f587b2)))) (q (q (q (w 0x1d4e0f885ba8dcf 0x16660e385a70b31 0x1e0a535c74b0ffd 0x1b8c3ae4783933e) (w 0x173420b46e38fbe 0x1f463f087d0933f 0x9fc154474f8e9e 0xb641bf4a6d84f2)) (q (w 0x29c6122860894df 0x1d3e304874f0701 0xdf2539c8030f9d 0x298c3e74a758dce) (w 0x298e30a86468f9f 0x1d943c8c7fb0f21 0x1de63fd877894ef 0x190253cc6170d99))) (q (q (w 0x1fdc3e04a7b8c2e 0xbc01984fa8f83 0x29fe26683d694fb 0x191c32682330bed) (w 0x2a0e16783429503 0x1a2a542c1d906e1 0x2a1e35386af062e 0x1a9c35582350be9)) (q (w 0x2a2e3e886089513 0x842546c9ff052d 0xd0c19e8a8f8452 0x207e40f80129523) (w 0x1ba637487ff0d99 0xf340028a530ec9 0xb4416b8a548ecb 0x74e0e9801294a7))))) (q (q (q (q (w 0x2a4e35385ad150d 0x74254ac40f07ad 0x169c2cb49fd93fa 0x77402083d68b2f) (w 0x2a5e20383f08083 0x159238cc7190b0d 0x1f8a2b1c56307aa 0x128c27b45658f6e)) (q (w 0x26de4bf89b68fc7 0x2a6635382350d55 0x1c1254dc2e70679 0x263434e4a9d9006) (w 0x2a7e339898d8d9e 0x203a550c9910b0d 0x1b3c29a8aa39432 0x2a9e2b48549154b))) (q (q (w 0x2aa620d84210ec9 0x66a555c9fb0701 0xee2501c32d1406 0x114c3184aad874a) (w 0x182c1bd86628c63 0x14d437487a0955f 0x13c427784d88dd3 0x1e8630b860489b3)) (q (w 0x9e013840b0085 0x162a558c5e30c9d 0x1e8a3ccc4e70f32 0x14e44ba87a3953a) (w 0x12143b24a9d82a6 0x51c29c4ab3891a 0xa043184ab5883e 0xf5a55bc64f0c8e)))) (q (q (q (w 0x2ae651e86490c56 0x14e255dc145032d 0x27dc2c34abd8a92 0x1d543c049f78a6e) (w 0x2afe00284290dba 0xee22b2c5650f69 0x2b0636483a1060a 0x2b0e2e884790c79)) (q (w 0xcb43a187f71021 0x2b1638681968e87 0x217a563c4750c79 0x19c0324ac9834e) (w 0x8142f385c49597 0x2b3e238858a959b 0x1b3a568c5491541 0x2004401880f901e))) (q (q (w 0x2b4e0d388209003 0x205636788150f39 0x156c5504ad589ce 0x80c1b1834095af) (w 0x2b6e40086c695b3 0x4ca3b7c76f0799 0x3e456a4add8072 0x2b7e3ff86c895ab)) (q (w 0x1e72570c9e30d99 0x11ac231479d8f6e 0x2b96373881695c7 0x13ca1c1c6cf0706) (w 0x1d845564ae787e6 0x1d8c3a24ae98f72 0x13cc01884f68e8b 0x2bae0d88aa08ec7))))))) (q (q (q (q (q (q (w 0x1ed43db88070d99 0x2b9e3b18ae68f6b 0x2bb601980310681 0x1612577c4750c81) (w 0x204c36749919322 0x1f7c3f0c7e11027 0x842578c63d0fbf 0x2bce19d833d005e)) (q (w 0x65a57ac483154d 0x173c2da4af781f2 0x2bee117834095f3 0x17ac2e282290d5d) (w 0x2bfe10285c495fb 0x26423b4c7690799 0x1b4c3634b0188ea 0xcc1f846d38c7a))) (q (q (w 0x2c162e18b038b8a 0x26762e1899d0b95 0x1622583c5e30d4d 0x2b4c42f4b098f5a) (w 0x21f4009810315a7 0x1eb40d4858890fb 0x1524367880b101a 0x203611685f49017)) (q (w 0x14e2585c6710d95 0x1db41e64b0d82a6 0x2c3e2ba86ce8edb 0x1932588c7f50d31) (w 0x8742f04b1388fa 0xf3258ac5b50b76 0x146c5734a7794ee 0x2c6629286aa962f)))) (q (q (q (w 0x1b3a3d3c7b70f4d 0x1f843c34ae595ca 0x1f862e685b48f0f 0x161a58dc0f90659) (w 0x2b941bf4ae995d2 0x2c3c4c78588963b 0x2a8c29b498f8a92 0xf842314aa38d9e)) (q (w 0x2c7e1f08960961f 0x1b2a590c5cd0d31 0x178c3234a6b94d6 0x2c961ec84669647) (w 0x165a4e6c22b1399 0x71417b4597838e 0x83e0e0820e85ef 0x1a2a344c5ad0d11))) (q (q (w 0x71c2cd468b8b5a 0xbd60e282f48b37 0x992130c1c304c1 0x70c13142658386) (w 0x84e0e0821284c7 0xbca4e3c5a9138d 0x16b434642f3838a 0x17d62d485f48d1b)) (q (w 0x18b22fcc5a90bf1 0x16ac317462d8b56 0x17de2d485f68c5f 0x932530c1c314c1) (w 0x16842ee424d8376 0xfa61df83e88bbb 0x10a2215c3c10855 0xf0421344298782))))) (q (q (q (q (w 0x93e0dd824e884f 0x17822efc5a10bbd 0x169434045e18b42 0xb8e0de82e28d03) (w 0xb7a170c1bd05c1 0x6e40fb42df837a 0x18962d1862483ef 0x124a24bc3c3092d)) (q (w 0xf0c24a44938786 0x92e0dd824a892b 0x7e20fdc1b903f5 0xefc1f341f98372) (w 0x164e0df859287cf 0x274a2c8c1bf0b21 0x40c51949d38ade 0x25d62ba89749467))) (q (q (w 0x2af256cc10515b1 0x6f44e14abd8ad2 0x1d1e45387469387 0x295a55fc3c1157d) (w 0x15ac3cc4a578376 0x2aa61e08aa88f33 0x2aca568c56915a1 0x15a44fb4ab38786)) (q (w 0x263e2b7898e93ef 0x1236dc6db0009 0x1b5400246dd8dba 0x1b5e36b80048dab) (w 0x742002c6d90009 0x1c440e846d98e1e 0x1c4638981d08e1f 0x742389c71503a1)))) (q (q (q (w 0x1d9c1e641d18e2e 0xf363b583cc8e2b 0x1b3a201c7770805 0x200c38046cf902e) (w 0x100e3fb84028e03 0x1dc237bc7b70ded 0x1fec38d47178ff6 0x1c8e3fd87228e37)) (q (w 0x1b523b3c7fd0ef5 0x1ff438746d58ffa 0x1c563fe87148e1f 0x1b5a3b5c7f10f75) (w 0x1fc438846d78fe2 0x1da63f887688e23 0x1e3a38fc7d90e3d 0x1f6400247718fb2))) (q (q (w 0x1c4e3ec8712800b 0x1bf21e6c7d90799 0x1eac3bf46fd8f56 0x1dee3d587948eef) (w 0x1db236dc7ab0db5 0x1d54378476d8f56 0x1bfe3aa86fe8de3 0x1cfa394c7550e51)) (q (w 0x1d543a4473f8eaa 0x1b763aa86dc8e93 0x4a0e0c1c10025 0x71c00941d783ae) (w 0x6de0db8012838f 0x4a0e1c1c30025 0x75400941c5838a 0x1d56443801283ab)))))) (q (q (q (q (q (w 0x4a3bfc85d0025 0x2294009478f9132 0x1eae45080128f2b 0x4a3dbc83f0025) (w 0x227400947bb9152 0x2e00581e48027 0x792007c00f03c9 0xf142c940118022)) (q (w 0x16461e2859083cb 0x16420f2c59f03c9 0x169c2cd45918b3e 0x166e11689c68b27) (w 0x2a723ecc57915ed 0x15e456a47f18aea 0x1fee35f863c8fef 0x140628485010ed9))) (q (q (w 0x14ec274819508d1 0x204c50c879b13da 0x2c3a3fec80f1022 0x28643c24803883e) (w 0x7642fb864e902f 0x1a6a41fca4f0502 0x1fcc31f86c9075e 0x203c4c58a3f1416)) (q (w 0x94108485d9026 0x3c00581c4804b 0x2266229864c910f 0x27f244ec3fd13f9) (w 0xd0a450c5d50bae 0x31c54848a5951e 0x262c3ab48a98012 0x2a763ef8640938f)))) (q (q (q (w 0x1cf256ac6e30c81 0x1c240cc4af78db6 0xa04527470988d2 0x204a587c6470c9e) (w 0x22f445f87a10fa2 0x3dc07886dc964f 0xe8c36f4b298336 0x2cb63418b069657)) (q (w 0x2cbe1f183db0ec9 0x2cc61cc86e30775 0xeea55ac5511569 0x31c2564b3395c2) (w 0x2b5656a83ba966b 0x1e5a59bc9c70779 0x2c5134b398dba 0x27f259dc00f0022))) (q (q (w 0x178c55b4b3d8482 0x266e167899a967f 0x193c30a82af1665 0x2a72599c5e30c8e) (w 0xfbc27d4a9d8c2e 0x2d0e2488aa89683 0x1b2a5a2c7610771 0x107c3744b478ffe)) (q (w 0x271c1dc4b498c2e 0x1b3430a864c9697 0x17f43634b4d855e 0x2d3e50585350cba) (w 0x1b2a5a8c9ed08d1 0x27c43654b538cb2 0x27c63398551074a 0x7025aac0e309f1))))) (q (q (q (q (w 0x1db43e44b578056 0x2d6e0788aa896b3 0x2d76312876d0fad 0x1f1c2ee4b5f84ea) (w 0x18844fe4b618e1e 0xb3c32f4b638c46 0x2d9e30b863c96cb 0x13da5b4c5e31609)) (q (w 0x19c43554b6b8906 0x13da5b7c34516db 0x154429b4b71866e 0x3344544b73828e) (w 0x2dd601684fa9153 0x125259dc8b91675 0x107c5524a7794ee 0x14d422d8584954b))) (q (q (w 0x1e6c50c89e709c6 0x2dde408880f1356 0x1d925bcc01d07d1 0x279c2c24b7b8102) (w 0x2dfe11285dc96fb 0x217a5c0c98d0d32 0x122c5bb4b838352 0x16240c8885e970b)) (q (w 0x1e244f3853908ca 0x107c40789ab1432 0x2e261648b3a970f 0x1194231877316f1) (w 0x2e2e288857d0e2a 0x1a6a5c6c1b10771 0x2e3e2ed8643043e 0x197c34d85cf0b21)))) (q (q (q (w 0x2e3c0e882fd0602 0x188c310876d0f7a 0x144428686c70d96 0x1fa44bd8a0b147e) (w 0x204440788131602 0x1b1a5c8c4750ce6 0x19cc5c88b938c2e 0x2e464078a0b0a92)) (q (w 0x14d41ec848309e5 0x22bc45b8b90972b 0x12c25c8c8c310f6 0x2e5e27c84f3018e) (w 0x1b1c36582750c49 0x11b43b487d50ce6 0x22bc45b8b830b12 0x1434288880f1416))) (q (q (w 0x1f543124b999186 0x2e762f285c29737 0x20436e4b9f87d6 0x217c1ec815108d2) (w 0x1e2443d88af09e6 0x26ac3d3841f0a72 0x1dbc55284910906 0x14345cc8b8708da)) (q (w 0x22dc27e8a410a22 0x26ac4f38b91115e 0x17345314b999186 0x25ec33986990d8e) (w 0x11ac4078a0b1022 0x2e644d589e70b0a 0x2e465c888bf1186 0x1db25ccc4830a6d)))))))) (q (q (q (q (q (q (q (w 0x15245c84ba18872 0x2e8e1f585c29723 0x12525d2c6b11179 0xf3442f814d0f26) (w 0x2e1c50c846d0a72 0x22dc20f8aa5101e 0x14142868ba5115e 0x191a5c3c8c10a22)) (q (w 0xf5a5d3c409080a 0x1ac44604ba988fa 0x230c5c88b869757 0x12543bd87bc970f) (w 0x2de42314b9183ca 0xabc1de4b7988ca 0x2e1c5c18aa0975b 0x139c00c8468970f))) (q (q (w 0xf840f24baf87c6 0x11c02684690c16 0x283c3de8baf0da2 0x1614238846d0eda) (w 0x29cc3c489e70a72 0x203c4d5879b1432 0x2eac45e841f1022 0x22cc5bb848d090a)) (q (w 0x2ec608484f896ef 0x7da5c3c549170d 0x1a7c10d8017064e 0x175420184670b72) (w 0x22dc38f83cd08e2 0x86e4bd87c1115e 0xc043b683a303a1 0x1a6436482250baa)))) (q (q (q (w 0x1e4c24b8673153e 0x22dc30a85570436 0x282c4bd887b115e 0x12e44d58789101e) (w 0x1e6c27184e70166 0x118a38fc3e11022 0x191a5d9c43f087a 0x11ac5404bb588fe)) (q (w 0x1b725dbc5af1172 0x119c231804b0032 0x2ee45da8bb69773 0x290427384e30166) (w 0x22bc43d88b307c2 0x1a642e685d50ede 0x86c3c984970ce6 0x12e4059871f1766))) (q (q (w 0x25ec3c484e309ce 0xf8440889ab0f36 0x2e1c46188af116e 0x125a10dca411166) (w 0x1c7e27184e70166 0x1e5a0c9c19310bd 0x139c05984971772 0x1acc45a4bb589c6)) (q (w 0x10d25ddc8c1176f 0x25ec5c04bbd8896 0x1acc4604b819022 0x1c543e38b80977f) (w 0x139c0c984669703 0x2e0423883db0b16 0x22dc5dd85570ce6 0x22cc5c388c3115e))))) (q (q (q (q (w 0x1e6c10d86331482 0x26ac4f387891022 0x2dfc34e41938aa6 0xc9416f421b8d32) (w 0x190413786c896ff 0x197c17d81d10c46 0x17643b687bd0b22 0x19cc54f8b8f0d32)) (q (w 0x282c408897b0fd2 0x2eee4098a3f101e 0x2f0631e86bf0d31 0x22dc2fd8bbb1755) (w 0x2a7a5d5c87b115e 0x272c1254bc3876a 0x181c211826903a2 0x19045e181e5164e))) (q (q (w 0x22dc5d588bd0c2e 0x203c5058a7310f6 0x1ef445f8813147e 0x1da43b687250b9e) (w 0x154c5e085db0bb2 0x25ec45788b70aae 0x162c4098a3f1022 0x22fc23a89ab13ce)) (q (w 0x64e4618a410326 0x197c32e80b90925 0x289e0b18a269483 0x2e042388b830b15) (w 0x279c45788b70ce6 0x2e0e2d786331356 0x2efa5d5c10709f5 0x2e1c45a88c31706)))) (q (q (q (w 0xeea5c1c5530aae 0x7441d186c904e6 0x21ec45b858106aa 0x118c025842a977f) (w 0x16c42c78bc188ce 0x1df43c88bbf1482 0x17543b4876d141e 0x2a7c33986990bae)) (q (w 0x1b3c3b088af116e 0x282c408897b0fd2 0x155c4d58789101e 0x11d45c085b18aa6) (w 0x155c45788b708e2 0x22ea5c0c6730aa6 0x136c4618b830b62 0x22d40c986b31182))) (q (q (w 0x2f0c32045b1970e 0x22fc4c28bbb0c2e 0x19cc5c0858b0b62 0x155c2a986b31182) (w 0x230c43d88af116e 0x64c26d8b87116a 0x26ac4f3881112f6 0x2b4a2d8c813147e)) (q (w 0x1b2243ec87d020e 0x2e062fe8ad38732 0x22f4456858f1716 0x22bc45b86b70d76) (w 0x19cc2ab850d09b6 0x282c3c48a41116a 0x204440789ab0fd2 0x155c3398a0f0f22)))))) (q (q (q (q (q (w 0x144426d88af116e 0xf6427c4b838a1a 0x111421e86049717 0x2e1c5c181929777) (w 0x1acc46088c30b62 0x1f2a0c9cb87116a 0x277c2c345b18dbe 0xee44f4858693bf)) (q (w 0x2efe35b88b49707 0x1b2c35d83991159 0x19cc45a880f1416 0x22d40c986b31182) (w 0x1b420c9c8c3170e 0x19cc5c94b87808a 0x2f0e01e82389727 0x2f162e584090b89))) (q (q (w 0x1d925e3c2af014d 0xfbc27c4bc980f6 0x261e4c381969797 0x27225e6c7570779) (w 0x25c25e7c2bb06b2 0x3dc5544bd18732 0x2f561f084e297a7 0x2f4a5ebc6950d95)) (q (w 0x14dc2748535029a 0xd6415d83b697a7 0x1b2c33f867d16c6 0x188431e4bd98d9a) (w 0xf441f58b9697b7 0xf3c2f28b0e97bb 0x2f860718b6a97bf 0x2f8e2af855d07ad)))) (q (q (q (w 0x1b2c1a286710d51 0x1ebc3b08a0b0772 0x2ccc23585890f72 0x1c44392824c9667) (w 0x2cce2f18b3297cb 0x2f9e5e08779141d 0x26aa5f4c2dd0cc1 0x2fae23a86e58dca)) (q (w 0x155c5f6cb590bbd 0x162c11184010aa6 0x279c31e86410b12 0x2fbe40989ab147e) (w 0x15025f8c6bf0c09 0xf542258a8709d6 0x2f7c3238b0f160a 0x2fce2c985e30b86))) (q (q (w 0x156c1cf87b50b11 0x170c019820e8f6b 0xc2c17b4bf58b8a 0x22fa5fbc3430682) (w 0x22e42358475167e 0x2fee27e86aa97f3 0x2ff61dc8aa1068a 0x2e225ffc3450779)) (q (w 0x30063248b89845e 0x13a2601c3450d51 0xf5a602c48f01e2 0x11b45e44c078bda) (w 0x118c234848708e2 0xf845d78c0509c6 0x147c28d83d6975f 0x2e8e2f48ba29793))))) (q (q (q (q (w 0x16125e5c10d1795 0x2c12604c55309fe 0xf5a605c5c3080e 0x2dea606c5270a4a) (w 0x2ebc23484ff00f6 0x11b423883e1180a 0x2ebe2698a8696f7 0x259a607c5e3160e)) (q (w 0x2a1a4b3c4cd089a 0x2dc2608c3d10bda 0x1abc2e28bf50932 0x304457e8a87160a) (w 0x6a45f74b718bc6 0x1a3c45788b717df 0xe641dc4c138b5e 0x304e30b8c12982b))) (q (q (w 0x22e45b888bf08ea 0x57c5134c178326 0x162c420846b17e6 0x262c55087ad0ab6) (w 0x178c2e183ef1172 0xeea513c1930b26 0x69c5134bf38732 0x178c60585231042)) (q (w 0x164c60b84fd0326 0x185c5f74a27917a 0x16bc51388bf08ea 0x64c34788af116e) (w 0x1ec3684a27917a 0x2fbe51b8ac5016a 0x185430383750d91 0x1a1c3388c010cbe)))) (q (q (q (w 0x230454386a70d5e 0x11845574c179172 0x1fa42c78a37158a 0x2abe4078a731022) (w 0x2abc43e8b87141d 0xf5c33c82dd0872 0x1264071865d0cc6 0x22cc27984f90906)) (q (w 0xf641f083e507ba 0x22b460b85cd0b6a 0x22dc45c86bb1822 0x163c0c9887b115e) (w 0x1fa43e0898b0ffe 0x22ec4078a731022 0x21f645e88c1144e 0x92c33d82d50cbd))) (q (q (w 0x21ec45b87290dbe 0x154c33c86c6955f 0x9a42e98aaf0ede 0x2b0c303863d0c82) (w 0x11d430b8423083a 0x22bc45b88bf164e 0x262c3ff87db0b1e 0x203c53988110fd2)) (q (w 0x2fc45204aaf917a 0x2e1e58a83e108b6 0x1db450787c90f22 0x2a84238846d0aa6) (w 0x262c3d6858f0b16 0x29cc40887e90f82 0x21f427e81a9101e 0x289c45d8aaf0c66))))))) (q (q (q (q (q (q (w 0x64c34788af116e 0x22f442f88b51182 0x2dec231487d977e 0x289e1f0879d0f12) (w 0x7c0fb86db0e41 0x1fdc2738423043a 0x289c2da85bb180a 0x21ec45788b707c2)) (q (w 0x22fa0fbc79d0b1e 0x22e45fc8b711826 0x2dc645e85930326 0x13fc3b687c91629) (w 0x289c0fb841d0a06 0x21ec45788b707c2 0x38c5f741f78b1e 0x283c1ec83e509f2))) (q (q (w 0x173421c84710b6a 0x2a1c1eb85890cf2 0x131c0d1865d0cc6 0x2f8c57388410906) (w 0x1fa40fb88b31822 0x204431987ad0f82 0x163c557898b1356 0x22dc45c8b711176)) (q (w 0x64c347887b115e 0x10762a188bd1182 0x150c0c98bf91321 0x148c459484189fa) (w 0x1f040d381f71042 0x26ac4088aa11602 0x107427e88411176 0x22f446081930d1e)))) (q (q (q (w 0x22d45df887d0a86 0x103c54341f790be 0x18e4366441d87a2 0x20436e87809083) (w 0x30142338bc100f6 0x1c8c125487d87c2 0x1fa432e49918db2 0x2abe2c78a279022)) (q (w 0xd0a5b8c5cd0b85 0xd843554b7b85da 0x2fbe18d868a977f 0x18343148afd1675) (w 0x2a1c35786871802 0x183645c85e3160e 0x2bf623a880b10bd 0x64c3068b3b917e))) (q (q (w 0x2f4c42f460d83ee 0x2e141f0850309fe 0x1e7443d88b70916 0x23040fb89ab0f4e) (w 0x22fc6088ae697a7 0x202c29b84750906 0x2f4c459885f02a6 0x183445d89ab0f4e)) (q (w 0x22e42a486b9115a 0x1aba306c1f70326 0xf409d480b86ca 0x22b6598864290bf) (w 0x2cc62fa81db0d15 0x11d430b86550da5 0x2a9420f88bf164e 0x22f446081f70a92))))) (q (q (q (q (w 0x13430e8764964f 0x182c30283e507ba 0x178c45d858f0b6a 0x1f045398abd164e) (w 0x203c24484910f4e 0x22dc55289ab1022 0x23040c9887b115e 0x7dc2a488bd083e)) (q (w 0x300445f4b278b9a 0x1a1c36386150c2e 0x2a1c35386af0ce2 0x64c45c898b0ffe) (w 0x2c9c0fb8549117a 0x12245a1460d8c1a 0x20845648ad09173 0x2e1445988218a46))) (q (q (w 0x183427e88c10326 0x1c620fbc1f70a92 0x122c5ea460d8732 0x11ac3264815902a) (w 0x2c9e3428bbe9593 0x2cca524ca490d95 0x10345ef4b438732 0x2efe1b386aa970b)) (q (w 0x208627e88210325 0x2dda5e9c6b103ed 0x22bc45b85491042 0x13f40fb865310f6) (w 0x2dde23a8b669043 0x20860fb8821176d 0x1614363846b14c5 0x298e2a487ad0ffe)))) (q (q (q (w 0x178c58386711316 0x20840c98b01117e 0x2ddc5d24bd58a92 0x178c4c588bf0fb6) (w 0x2fc60fb81930b9a 0x29dc23883f908c5 0x187455e84b7016e 0x1ac445e841f154a)) (q (w 0x1e9c35386710d8e 0x262c4d587ff0f12 0x7dc32988af116e 0x2f542a488210326) (w 0x120c5734bd597e2 0x1ac445e8aa517f3 0x64c0fb8b3b0bda 0x2f5445985491042))) (q (q (w 0x12dc1fc8a769677 0x19425eac58508c6 0x2dc5ea846b1712 0x107c552861d157a) (w 0x2bf445f8bd3117a 0x19c434286c70c2a 0x1e9c59d86a70d5e 0x26ac3d687ff0f12)) (q (w 0x194c45788b71316 0x1524410819303ee 0x11c00d876495fb 0x1214246847108da) (w 0x2a944018abd08d2 0x1e9c3c48549083e 0x16e45d283e11356 0x204445d87c107c2)))))) (q (q (q (q (q (w 0x22bc45b85cd17e2 0x64a43dc1f710f6 0x2b8a0c9c8210d4e 0x1854531864709ba) (w 0x22fc2a487ff0d8e 0x22f420f8aa50c2e 0x64c33886c717a6 0x262c4d587ff0f12)) (q (w 0x2edc57e887b0a92 0x1bc04f419383ee 0x137631383d683ef 0x1cd615e870f0e69) (w 0x208633883450d59 0x21ee33d82d30cbd 0x1b2a06ac0d5019d 0x1fd42c348b78ce6))) (q (q (w 0x22ee24184fa8feb 0x1b7a45ec7150ee5 0x16da45fc2b90576 0x66a2ebc5d703da) (w 0xbec4e14a6381f2 0x1db43f6868095c7 0x2bf62248a7e8fdb 0x2cee18484bf0fd9)) (q (w 0x2e26253810b09ed 0x2cee3668b3b0d8d 0x1b425d2c44b0c8d 0x193a5dbc6d9016a) (w 0xf542944bd3845e 0x18543254bd5879e 0x3006208852897e3 0x2c3a225c44b107d)))) (q (q (q (w 0x112c540483f974a 0x2c3e39d82de8897 0x182a5d2c3ff0b69 0x13142584c138492) (w 0x170c208899c982f 0x306e3f986989833 0x1aba588cb110b15 0x83a60ec5eb06d6)) (q (w 0x18ec1de4c1f844e 0x25ec3ab858b0d3e 0x26ac408898b13ce 0x308e24584e49843) (w 0xe02612c48b09c5 0x1cfc3b749f993f2 0x64c4584c2785be 0x1f4e3c487d28327))) (q (q (w 0x191a458c6e70701 0x170a614c3d708a6 0x134c5f74c2b8bc6 0x30be267868a985b) (w 0x2d8a618c31b0d51 0x14da619c67f0cfa 0x2db43654c358292 0xbc06381c096db)) (q (w 0x1b64391824e986f 0x30ee2a4860c9873 0x9c422184c10605 0x5d60bb8175043e) (w 0x2ba20bbc1a910c1 0xd6c46d42718ab6 0x285459284f88607 0x15244f58bf28887))))) (q (q (q (q (w 0x27ae11d82a88983 0x2ba62ec85db16c5 0x2322570cae117e5 0x14545504b25810a) (w 0x14541ad8b82987b 0x52c0a786dc9707 0xd541d083b8987f 0xee418286ca9883)) (q (w 0xacc36c4c438742 0x54436d4c458562 0xd4c1dc4c47829a 0xacc0e84c498726) (w 0x3c4404c4b8562 0x307a626c8d10022 0x313260fc02b053e 0x16345b84c4d8016))) (q (q (w 0x313e04782aa96e3 0x2afa628c2c70551 0x29841564c538096 0x8042e24a618556) (w 0x315e307864c98ab 0x119259ac4c51669 0x23446264c59942e 0x62405e818c989b)) (q (w 0x3176116821298b7 0xa9262fc4751191 0x15d40cc4c618402 0x2ebc3534c63828e) (w 0x319616c865e975f 0x2a1e5438b311511 0x13e2598c6710d59 0x28d261bc4f3186e)))) (q (q (q (w 0x13e2633c1d90582 0x3140e24c69982e 0x31b630f86c898d7 0x13ec27b840707e5) (w 0x2952638c4a518df 0x10d42a04c7384d6 0x31de104834098eb 0x31e60e181c10559)) (q (w 0x170c2e5822d041d 0x31f6068813698f7 0xcf23e7c7cf0c11 0x8440ed822905ee) (w 0x31a427d4c7f97ee 0x7cc0f58a549903 0x32162c7865c9907 0x22f61df88bd07cd))) (q (q (w 0xa52643c7e70cc1 0xb641954c898e62 0xf142cf8a549917 0x104420484f8991b) (w 0x3246146837c991f 0x172a649c4fd1715 0x1a6a64ac02b005a 0x1f9c3314c978ce6)) (q (w 0x326e2f185c49933 0x3276168839b06f9 0x2a0a26eca3d09b9 0x163c32f4a8383ce) (w 0xc6618c8192993f 0xa6a650c3e108cd 0x28da397c1f10e5e 0x11d42324ca3810a))))))))) (q (q (q (q (q (q (q (q (w 0x11d462c858a994b 0x219c0a2884898b3 0x51442a4ca791be 0x28a654c8ed10ea) (w 0x29d43674cab80b2 0x1c9a656c39914eb 0x1e52657c24b0db6 0x32c64a2800f0016)) (q (w 0x239c007800b1109 0x70c0e082a49967 0x3a65ac00f0016 0x21bc0054cb790de) (w 0x32e465b877e9973 0xa9402c8b56996f 0x110c3d64b578552 0x32ce0088cb28887))) (q (q (w 0x32e61c786b505e9 0x32da65ac0111969 0x293a65bc86f0022 0x19243278cbb889e) (w 0x1fd63fa869c997b 0xa9265fcbc507e1 0x172a660c22f0452 0x131c2564cc387b2)) (q (w 0x331e27c84ac998b 0x332642c85151031 0x332e49a85151059 0x118a647cc8f0bed) (w 0x129c6374ccd883e 0xf645a887a4999f 0x81c1a147a58a6a 0x15242ad884c96a3)))) (q (q (q (w 0x334e339891499a3 0x320266ac67312a9 0x31465c4c818d6a 0x163c4694cd7871e) (w 0x336e04682a899b3 0x185c4394cdd84b2 0xa9412d8cbc99bf 0x325410582aa99c3)) (q (w 0x32dc0ff8c4e99c7 0x339612882590386 0xa94047808d0381 0x1dfa672cce50552) (w 0x1712673c08f011a 0x33a635c86b50b26 0x33ae014802f0555 0x1aa435584111019))) (q (q (w 0xf4440686ae99db 0x33be676868b099e 0x87c180843f1139 0x1b24363863d04de) (w 0xa7419d489d8c7e 0x33ce23a858899e3 0x3304155805b04c9 0x33d6117822903b2)) (q (w 0x32da67bc5cf0c7d 0x4d267cc2c90596 0x2c45bf4cfb807e 0x178c3244b7f85f6) (w 0x26ac3c4846499fb 0x2baa67fc573083e 0x11ac3724aeb948e 0x203c53986069a03))))) (q (q (q (q (w 0x341620f886a9a07 0xf5a683c41f0a71 0x241f94d0988fe 0x2bc2685c4b1172e) (w 0x291c61d4af18c2e 0x8d420885f89877 0x72c1704d0d8d4a 0x1b6c390873d03f6)) (q (w 0xdf41c0801b016a 0x26043a58295052e 0x72e12283b70eae 0x1d2c14b80470701) (w 0xedc0e587571302 0x91430341cb848a 0x34462a4886a9a1f 0x12b2689c5eb0b89))) (q (q (w 0x28a256c3f10012 0x102c0514d15855e 0x346603081709a2f 0x346e0d8834d166d) (w 0x26562c789951025 0x206a68ec033186d 0x33417b4d1f8a2a 0x19a618886691a43)) (q (w 0x18f2691c3110675 0x10245734d258fb6 0x141c4194d2789e6 0x34ae28388369a53) (w 0xbda696c05b0549 0x34be1a0833b018a 0xaaa698c10910d1 0x1ac443b4d2d9a5a)))) (q (q (q (w 0x1aa426784dc9a67 0xcea26ec6af197a 0xaaa69acd2f070a 0x32f269bc233045a) (w 0xf6c5f64d398bde 0x7ea5f6c5a1077e 0x1f1c38d87150006 0x168410e85df0f8a)) (q (w 0x265e4cb89848007 0x4f262fcc5f11ad 0x1e436e4d3b81b6 0x1c41eb4d3d8ede) (w 0x30341b48d3a9a7f 0xf3c1ea852a9a83 0x13b62768b349a87 0x2032318c5ab0c61))) (q (q (w 0x15d4586480d8b52 0x221e0088886961b 0x2d4259ac5711845 0x15cc4014b51821a) (w 0x2dce2ba8b729007 0x302255ac5731569 0x15d44dd456b8ad6 0x302628f8bdc9377)) (q (w 0x3012608c3d31821 0x15e45314c058af2 0x308e2b789aa94c7 0x29da646c1bf1919) (w 0x16943f64a778786 0x20562b988148fdb 0x33b2657c1bb195d 0x76469c4ced9472)))))) (q (q (q (q (q (w 0x2fb61f08bec9a73 0x2ae26a0c1e31a81 0x168c5b14ab983c2 0x13062b484c096c7) (w 0x30ca574c5a115d1 0x6e46414c338b46 0x22862d088a09907 0x1ff22bcc5791651)) (q (w 0x15ec43e47fd8af6 0x44c004811490fb 0x4562b88c248227 0x32022b8c56d1949) (w 0x15b46794b298d76 0x31662b68c58984b 0x2c02633c1e118cd 0x15cc5524b018ada))) (q (q (w 0x2e0e0d88b82954b 0x222640c39712e1 0x32ca044c6d70dde 0xa45ba46ef91ce) (w 0x32961038bf696eb 0x2c0a659c3a51491 0x16da4bec97d0b2a 0x170462e4b038b1e)) (q (w 0x9f41324cf38066 0x293a6a2c2a51a5a 0x79c1554d47879e 0x173465e4d4980ee) (w 0x3536186833c9a97 0x353e17b80090421 0x35462d485ab0c91 0xd026a9c3f309f1)))) (q (q (q (w 0x2641554d558052 0x351e6a385f68133 0x355e3d78a0b14f1 0xd046acc20919d9) (w 0x357602f8b569ab7 0x357e2e28bc50bf1 0xcf26b0c5b10bbd 0x164a6b1c6a90622)) (q (w 0x173c4ae4d6585d2 0x173c4ab4d67929e 0x4463c4d699296 0x3c00887ba9ad7) (w 0x172a4a4c9490016 0x19cc4924cbf997e 0x35be20f860a9adb 0x10a6b8c0c302d5))) (q (q (w 0x42419e4415882a 0x34c6698881a9ae7 0x71a6bac48b0cb9 0x169c005800f0022) (w 0x35e617288869aef 0x1a2a6bdc0110381 0x19cc4ac4d7d8992 0x360613589909aff)) (q (w 0x236a028c1bb00a2 0x173c34d4d838ce6 0x50c0a086dc9b0b 0x355e6ab8c248283) (w 0x3f26c3c0e70db9 0x219a6c4c6d50de6 0xb941c74d8b87c2 0x35e419e4d8d874e))))) (q (q (q (q (w 0x1dba6c7c02f0406 0x1643bf4d91917e 0x29fa6c9c0290186 0x101e27b84fb080e) (w 0x35526cac2bf0551 0x2341564d558056 0xbbc172868a9b2f 0x366e10382ac9b33)) (q (w 0xcf266dc2c719b5 0x3676176838f0186 0xaaa6cfc1091035 0xa7465e4da1858e) (w 0x351e6a38cbc9b47 0xcea6d2c10b0679 0x200445b4da78412 0x2ed26d4ca471003))) (q (q (w 0x262c5a34bb587c2 0x36ae3588872968f 0x30bc3574dad90ee 0x1a626d8c6a91b5f) (w 0x36ce5b18ae90a12 0x11a26dac2d90659 0x4a6dbc9ab0f12 0x24f4008800f0016)) (q (w 0x4400581c29b73 0x3c005888a9b77 0x23226dec90d0022 0xcea6dfc90f03e2) (w 0x5144264dc185ce 0x9143e789bc9b87 0x2fd62f18bf48f9f 0x17823a7c2450e9d)))) (q (q (q (w 0x163c4964b5996b2 0x370e0a98dc29b8b 0x20aa3f8c41f0fe1 0x20926e3c0f901d2) (w 0x20da6e4ca47187a 0x347261eca47187a 0x9941544d1d800e 0x20ea6e5c0070056)) (q (w 0x21126e6c14902a6 0x3ac4654dcf828e 0x1b926e3cdc71046 0x2c3c74dd1948e) (w 0x374e49c800f0022 0x2bca658c0111961 0x32243674dd5859e 0x309404289889913))) (q (q (w 0x1c262bd87089313 0x31ca6ebc0f9065d 0x376614c82950092 0xeea346c4cf0d19) (w 0xb5c1984ddb856e 0xdfc026824c9bbb 0xc140e8424d86fa 0x70a6efc5a50432)) (q (w 0x43a6f0c103020e 0x34003836906c2 0x379652389aa9bc7 0x61c0c180710ac1) (w 0x1a0439f87ee9bcf 0x2fea6f4c2ff05c2 0x16a43534bfb8ce2 0x7c44a54deb8b5a))))))) (q (q (q (q (q (q (w 0x37b614c89bd11aa 0x29405082310599 0xb361a78b368463 0x292542c1df1509) (w 0x62259bc2870502 0x291c4c54def8a86 0x37ce23a89069be3 0x1db26fac1a910d1)) (q (w 0xd6c5c64df78aa6 0x37ee2bf86ca9bf3 0x2782595c3a11655 0x11dc5ed4dfd9aaa) (w 0x37fe45f87ee97b7 0x1b3a700c5571141 0x38163b08e03948e 0x1ffc420c8410dc9))) (q (q (w 0x160453c4e079316 0x1d5c1cc8bf31c13 0x382e3ed8a7b0ffe 0x38362ab85530edd) (w 0x154c1828dff0d01 0x383e59586c89bff 0x37da567c511159d 0x4141a04df78aae)) (q (w 0xadc4594e11841a 0x1a6c28885dc9c27 0x385e3298d2e9c2b 0x382a70cc5d90edd) (w 0xffc34c4e0b9be2 0xa5c00d81fa9c37 0x1f2c70a4e1d852a 0x387e00f81f89c2b)))) (q (q (q (w 0x34de2e28d371abd 0x38862e58031197d 0x241a711c15d13c1 0x1a4c3644e25810a) (w 0x19c0c14e278c7e 0x1b6438d8e1c9c53 0x38b61ee89069c57 0x181a717c25d0551)) (q (w 0x1dd41f44e318fa2 0x14445b143e98dba 0x291c5e84e338a1a 0x1ffc5eb8aa09c6b) (w 0x1b7c7068e379316 0x1eb462083b9159e 0x38e64c587571316 0x1b4271dc4b70929))) (q (q (w 0x178c3544e3d829e 0x39065238cac9c7f 0x15bc721c3991695 0x8046894e458352) (w 0x2e6e3888b9a9a27 0x391e67e827d1979 0x1b3a681c6171a05 0x6a45a548b19162)) (q (w 0x10ec3b74e498ade 0x393611d8e409c97 0x21a2727c2af1391 0x1e4c2494e519c8a) (w 0x197c33187130cf2 0x1f9c120814b02a6 0xe644078cad163a 0xcc400d8a368e27))))) (q (q (q (q (w 0x9040a58c8d01ea 0x1c4c0d487450492 0x291c3678cad163a 0xb641cc888d1236) (w 0x2c741928ac49ca7 0x26e40a98e450352 0xe6446586b31232 0x54c58e4e5590d2)) (q (w 0x26e643489191372 0x26e435b8e531241 0xb64728834b068e 0x232c4348e55124a) (w 0x14e24dcc8e10732 0x27aa728c6cd0c02 0x27ae0cc838100ee 0x27aa572c70d15ca))) (q (q (w 0x1d0a4f5c9a30dce 0x3d43684743948e 0x54c2a489869ca7 0x34408b4e558ade) (w 0x396623b8d909caf 0x30d262ec02b18b9 0x1c6c36c4c358a96 0x397603b82a89cb7)) (q (w 0x1b9272fc4d10319 0x133c55c4e618a96 0x33f471f84dd0d5e 0x247c48e89231436) (w 0x398e15b8bd09573 0x2ff6367876117f9 0x16dc2dd83fb0bc1 0x189c23e8b229ccb)))) (q (q (q (w 0x28f422983d69ccf 0x6541984a3d8c9a 0x52c71e4e698536 0x39ae30b863e9c7b) (w 0x1b62736c6b11241 0x7bc0f48e6f9c7a 0xdf464e8e69073a 0x1b9c3a287310706)) (q (w 0x3bc7294e698d9e 0x39c628885849ca7 0x29d2739c5490d95 0x19dc32f4a75848a) (w 0x19de3de81d10b22 0x39d603f80790db5 0x177a73bc23d0529 0x9d4320863f07fe))) (q (q (w 0x371c4344e7984de 0x28f62668a3c9cf7 0x30fa73ece4511c1 0x39fe0cb819b0102) (w 0x246273ece7d10d1 0x38dc2a48e818d66 0x249c4708399148e 0x312a71bc8690352)) (q (w 0x38dc73e4e839bee 0x144470d89929c6f 0x1b2413986df1c1a 0x262c5e887f30ffe) (w 0x23d40d483991002 0x2384523888d1236 0x35b44348925124e 0x39f41ac83551c6e)))))) (q (q (q (q (q (w 0x39441c04e1b924e 0x1d643a589f51416 0x54c2a48e6d0eae 0x2c3620f8b0c9c6f) (w 0x1ac44f589210f52 0x2fcc15788e102a6 0xe6452385491c6e 0x3a0448381a911c2)) (q (w 0x1c543cf851893d7 0x27ae4f588689c6f 0x270c64182b30529 0x12ec05c8de89ca3) (w 0x282c1bf85370d96 0x26ec382874d1432 0x3922736c54902a6 0x18ac6034e7d868a))) (q (q (w 0x3422603c64d0c9e 0x3a166038d0988fa 0x241c0428e6d1d01 0x21a40d489eb1166) (w 0x23841cc8a470642 0x194c4dc8e1b0d1e 0x39b6122837c93d7 0x1fb40e682ff16ba)) (q (w 0x1b343658441097e 0x1d641fe874b1416 0xeec2608c3b0eae 0x223a260c5490732) (w 0x2b8a740c2cb0592 0x2b8e1c0837d016a 0x118a585cb0b17f9 0x1dbc21583dd08e2)))) (q (q (q (w 0x73412644638f02 0x39c19e835d059e 0x1d2473f8c3f01c6 0x155c2a984630e52) (w 0x1e240a781531616 0x2b943ff89a30dce 0x241c4c586cf1356 0x2fcc1a2821f1572)) (q (w 0x17ec1638e050772 0xc84446891b11ea 0x1a3c4708399148e 0x18cc4dc88b31c36) (w 0x291c1578970839b 0x23843a4c39906bb 0xfec6fb87c897fb 0x163c4ca85b71cca))) (q (q (w 0x34b46e08dfc9cff 0x39fc0f382ab1a5e 0x20443ff87c11616 0xd1410f8ab91316) (w 0x2ff470283b917e6 0x246c47a81cd1242 0x1a3c4708399148e 0x22cc4f589251c36)) (q (w 0x73643486331372 0x2ff652383451695 0x23826fec8e10732 0xb541264e7f9c6a) (w 0x3a1e39488bf049b 0x155c2a9890708c6 0x27b4373814f02a6 0x204c3678ae51c0e))))) (q (q (q (q (w 0x291c446891b11ea 0x17ec45989250732 0x2782703c2b9055e 0x34bc6968dc119d6) (w 0x381c48f820918ee 0x23846fe8e7f055e 0x248c4dc88b313d6 0x39f2703c869039a)) (q (w 0x39fe4708e7d8732 0x381c4908e0b11c1 0x31aa705c1cd1246 0x31dc19d8d2d19d6) (w 0x19ec3894e898412 0x2b943ff837b0d92 0x247c2c7898b1a06 0x223448d8e7f1d12))) (q (q (w 0x24944708399148e 0x185c4f589b91166 0xaec1578e071242 0x21a40e689231c16) (w 0x152435b8918839b 0x291c4c587ff1616 0x1c4e70d88e10732 0x2ae42d78dd514e9)) (q (w 0x37f471a82af1a72 0x386c1cc8a471246 0x2384490828b1372 0x23843898e63039a) (w 0x33ba0e6c1cd148e 0x732389cced0622 0x163c33141cd9bea 0x34b413282a493d7)))) (q (q (q (w 0x2b9608089e09573 0x4e2585c23515fd 0x11fc3274dd5807e 0x6cc0c44dfd8bca) (w 0x31f627e8c7c9c0f 0xd9c2f485270d5d 0x386e3e58e649c17 0xc4c19d4e7f8dbe)) (q (w 0x2144dd4e8b861a 0x3a3e73a8c4a9d1b 0x34ba538c41f14e1 0x13743244e9183fa) (w 0x3a4e1a7884289bb 0x24d274acaf705c5 0x309448b4e978a92 0x1b5c37c815a9d33))) (q (q (w 0x3a7604289169d37 0x26b60cd89ad0535 0x3a7e62685ef11ad 0x3a861df83c309d1) (w 0x79c14882ab0325 0x3a52751c2af00ee 0x1b1a74ac1bd016a 0x1540c54ea58882)) (q (w 0x3aa61a386d89d4f 0x3aae03d80811d35 0x3ab6142827f19f9 0xf6c28184710f31) (w 0x3abe2f585c88f33 0x2d1a758c4d31b31 0x9446ca4b478a92 0x2c9659288609d67)))))))) (q (q (q (q (q (q (q (w 0xc0e53383031045 0x136c6e380ed1035 0x3ad6042819a94cf 0x7f41554eb781d6) (w 0xadc4b84eb98586 0x36ee0078dba9d77 0x3af63d384df0a6d 0x3afe008800f02d5)) (q (w 0x28123efc7df0c85 0x1fc69e4a0583e2 0x318c24884b70876 0xff44d185370a72) (w 0x1b943678aa11432 0x318e0a3854b101e 0x214c49d88ff1136 0x3af45624d3d92aa))) (q (q (w 0x139275ecaa11356 0x2a84562879d0a62 0x11dc3b24ec19356 0x7c41f089949d87) (w 0x32c64a28cb09d8b 0x184603186111779 0xcea577c2b715dd 0x15945634bbd8382)) (q (w 0x51c4984565984a 0x27a44d44ec790aa 0x15543b74ec9984a 0xd6459545558ab2) (w 0x3b2e1d288008ab3 0x2b12766c1531d79 0x8146974ecf82a6 0x3b4e1fb871e9da3)))) (q (q (q (w 0x22c4385828f1375 0x54c1cc89ab17a2 0x16942d086989dab 0x79c1a283409daf) (w 0x35ca76cc299077a 0x2d2a76dc345059e 0x2d2e43c8861069e 0x233276ec5e30d5d)) (q (w 0x1d9276fc91901f2 0x11045af4ee1829a 0x3b0a5afc6c70d96 0x140c75e86e5029a) (w 0x10ec29c4ec389fe 0x151c40786e51432 0x388e0b08e229dc7 0x2492772c46b0141))) (q (q (w 0x223448c884b18c6 0x2a2773c8f51236 0x2cac7064ee988d6 0x1c00481709dd7) (w 0x3bbe0a988c49ddb 0x3462778c0710309 0x61268cc45918b6 0x4ca779c55d01ba)) (q (w 0x7145de4ef581b6 0x29a65348956977b 0x217a77bcc3f1c19 0x1bcc07f485f86c6) (w 0xd7c1748d7281ff 0x3be606d81368de7 0x1fb277dc2fb0e8d 0xadc1664efd87fe))))) (q (q (q (q (w 0x3c066cc86aa9dff 0x2c7268ccd190311 0x11d454e4f0385b2 0x1b5c37c81569e0b) (w 0x414080877e82af 0x39c62388e708df3 0x22e629c88b90a6d 0x3c1e1b486850d55)) (q (w 0x3c261a785050d3d 0x1aba785c3e10b75 0x12436d47e18fc2 0xea41d38cb69e1b) (w 0x244430b89129e1f 0x3c4e4b381849e23 0x216278ac3a7111d 0xd3c48b4e939d26))) (q (q (w 0xd3c4a44f179192 0x37409b4949989a 0x11c44c94c4d8a4a 0x443d54f198a06) (w 0x198a78dc00f0016 0x320278ec2d90916 0x23dc4fe4c81835e 0x27f278fc9291122)) (q (w 0x3c8644f893f1202 0x32f2012c22b0049 0x24ba791c649050a 0xa0c0c24f258a92) (w 0x324464542838756 0xa0404f4c9185b2 0x3b0e7618aa09e4f 0x3622794c4870ec9)))) (q (q (q (w 0x362627384e30166 0x10960a884250a75 0x36ea795c6730cbd 0x7c4581427784ee) (w 0x3cbe282898c9e5b 0x252c4a98d8512ad 0x23b46c288f09e63 0x5145214f3391d2)) (q (w 0x290e478885910f2 0x3cd6476824512a5 0x3cde46f808510c5 0x2b1279cc55b1001) (w 0x1ffc53c4ca7994e 0x6a40d8881a9e77 0x2094746881a9e7b 0x3b0279fc829105a))) (q (q (w 0x224a760c50701d6 0x3d06008800f0016 0x245a78dc9411e35 0x3d027a1c8290a2a) (w 0x14544784f419256 0x3d1e6688aa09e8b 0x21627a2cf451049 0x156c4244f498ab6)) (q (w 0x3d362ad88549e97 0x16247a1847512e5 0x6b44244f4f8b0e 0x6b442a4f519052) (w 0x3a2c69741ad906a 0x3d5678886cc9ea7 0x3d5e4938d6d0d95 0x1e8e0cc87a31a0d)))))) (q (q (q (q (q (w 0x31ba653cca3194d 0x3d661a084fb0066 0x1927adc4751325 0x17bc11c4f5d8892) (w 0x290e52189569ebf 0x31627b0ca9f12b1 0x143c3b74c59810a 0x3b427b1c47708f2)) (q (w 0xe440c34ed183b6 0x3d9e2d485c29ecb 0x35ea7b0cf6112b5 0x29326bdc00f0016) (w 0x54c4844a4d9316 0x66c0cb80851e6e 0x3dae2e78a4c9ed3 0x34927b6c31105ed))) (q (q (w 0x265c580898b0d7e 0x21ca692c4750b9e 0x179c65e4f6f8d6e 0xc42778a969ee3) (w 0x2a6e0808a9a952f 0x4246b9866d09ed 0x3dd601982109ee7 0x1f7a7bbc4f90682)) (q (w 0x353c69747df8b9e 0x35fc64f4af395e6 0x3352697c95912a6 0x25d44264cd58c2e) (w 0x185c56d4d4f9576 0x81411985c49ef3 0x20d428389229ef7 0x3dfe53c89309efb)))) (q (q (q (w 0x2382694cd291241 0x2cda283c8250a0e 0x18b6317862d089e 0x3d427c0c673132d) (w 0x3d4655081ad1602 0x377a11bc2370829 0xc8453344158372 0x32862bb8ca094cf)) (q (w 0x30d2666c5731999 0x15d42124c358ad2 0x15d61b08d62884b 0x28d2567c56d159d) (w 0xf4c20e4a359aa2 0x35361898d4c883b 0x26426b0c5a11ac1 0x6ec6c049918376))) (q (q (w 0x2d762d18b5c9ac7 0x3ada5cdc5a31735 0x15bc4c34d818aee 0x261e2b689888adf) (w 0x294a0e4c1c91cf1 0x7846034989837a 0x301e0f08e8494a7 0x3b122bdc57b1945)) (q (w 0x28e46774ca38aee 0x36de2b98db699df 0x1372389ca390e25 0x15a463144dd9aa2) (w 0x377e2b68e7098c7 0x1072683c5731a0d 0x354451e441d881a 0x301e1648c06947b))))) (q (q (q (q (w 0x9c22b4c569168d 0x15cc45c4271835e 0x118e2b684628ae7 0x318a2b6c5771769) (w 0x334c4c245778346 0x253245cc913121e 0x31a24c2c95b1a5e 0x36ea5a3cb75005a)) (q (w 0x34847ac4bb584fa 0x1f9c5a74c63867a 0xb544504b4f9432 0x197c30e861f090e) (w 0x19cc2c78d0f144e 0x20443f488130fa2 0x34866c5887098d3 0x23d2697c0eb1575))) (q (q (w 0xbb40e24e719d42 0x3a161048d5e9cf3 0x2c3a470c50511c1 0x2a7c6b34b0f800a) (w 0x351c51a4ea1949a 0x3a867508f609a8f 0x23c442c8d2f10f1 0x2112697c9271072)) (q (w 0x1acc4984eb795ae 0x8b455c4ec595a2 0x22f2116ccbd1a8e 0x2d52011c5b70046) (w 0x17444fe48bd87b2 0x76c74849fd8ba6 0x3a465b1889c96ab 0x3d661cf814506fd)))) (q (q (q (w 0xcf27c1c4fd16d5 0x1b422c4f85870a 0x256c282892280db 0x1c363868d2e9f0f) (w 0x16ea470c8e111e1 0x120c1ec86631506 0x21aa541c4f709f2 0x3692697cdcd1b86)) (q (w 0x9446dd4dc385da 0x3e262c78a829b9b 0x23b44748f8111dd 0x3e360fe8d2c9f17) (w 0x38ba7c7c2f11b49 0x173c64b4e2f811a 0x25b44b987f3106e 0x3e46750898b0a2a))) (q (q (w 0x6d2508c10b1421 0x3e4e05380a300ce 0xa52108c22b0421 0x3e0441b422b856e) (w 0x3e561ad88351062 0x37e27cbc1b11049 0x237c4148f998732 0x3e6441a4f9b9eb6)) (q (w 0x3e547c84f9991da 0xbb40858a909f2b 0x20cc30b889c9f3b 0x25cc4b18965105e) (w 0x1a5428a850d12da 0x1f6c3ff87c10d2e 0x262c4088f911f2a 0x15a244ec6b50d72))))))) (q (q (q (q (q (q (w 0x3e6c7cc4f918ce6 0x227479e898b0eae 0x2f4462088be9f2b 0x2f6c5ec876f0afe) (w 0x262c51f87570ffe 0x207441388130732 0x3d144b9896f105e 0x3e5428a850d0a22)) (q (w 0x2a3c5bd489d913a 0x19c703496f9476 0x3d6c3f988b892e7 0x4044b748b99316) (w 0x21c47c0887692df 0x24c245cc8b90352 0x21d251dcad10d76 0x22e451d8a8f8352))) (q (q (w 0x2cac62589709477 0x2f665508e0d1bee 0x33da703c1091425 0x228c481894f1b22) (w 0x1a443398cd517b6 0x3356288850d0b4a 0x173c7c0c61710b9 0x25527cac91f1242)) (q (w 0x2e4a6b3cd671f02 0xef479888bf1c1a 0x167c1678d73068a 0x197433081bf078a) (w 0x42427b84831ace 0x13f46208cd51f2a 0x1f6c3ab85110a0a 0x1f9c4c587ff0fe6)))) (q (q (q (w 0x4247c44d67901e 0x3e2635c8d669f03 0x2d8a66ac67f19a9 0x3cc444d88ff0602) (w 0x3de43638b8f0d96 0x1f6c288850d19aa 0x15fc4c587ff0fe6 0x2e3e7c486b90b06)) (q (w 0x13dc4a98483155d 0x25647c386b90212 0x13f45c7894d1afe 0x28ee35a889d1476) (w 0x22841398a8f12e1 0x155c2a986990d92 0x20043f987ff06aa 0x240444f898b1d42))) (q (q (w 0xe644ac8d7f129a 0x15244ef8e72955f 0x3e2c45c8aae93bf 0xe6447748b99476) (w 0x1a543398aaf8772 0x3ccc76d8660971f 0x155c78f4cd591de 0xe6415c85690d96)) (q (w 0x2e3c66a8bd1179e 0x14346b38c410d6e 0x13f427b84830a22 0x1d5c28281cd0212) (w 0x1f9c4c587ff0fe6 0x3345fb4bcf901e 0x19cc6fd4cd58686 0x23a44a78bcf0732))))) (q (q (q (q (w 0x20443ff87c11446 0x79c27c83d91316 0x42427e84f719aa 0x22e444e8505039a) (w 0x15a44984bcf9476 0xe644ca89530d6e 0x25344768d7f12b2 0xf6466a81e7179e)) (q (w 0x73408484f709f2 0x227445c84fd0a0a 0x11e461948b99476 0x25944cb8cf70c86) (w 0x262c3ed85cf12c6 0x3dac1ac88110f82 0x23a469288de979f 0x1b7c4798e0c99ef))) (q (q (w 0xee476b8ae30376 0x11e415d82b91882 0x2f443ab87f30dce 0x1b3c7ad8aa11326) (w 0xe6432983211316 0xed45e74cf799ee 0x33dc0d488711ed6 0x3b125e7ca3b1172)) (q (w 0x19c0524cf7951e 0x33da6b3c1b3011a 0x2ffa5e7c8b9179e 0x79c3b78341117e) (w 0x16d45118bdb0b3e 0x31042e7896312ca 0xe642a48a7892c7 0x2596474892d1296)))) (q (q (q (w 0x160c0d48af110e5 0x1f044b285cf12c6 0x20443ab87db0ffe 0xf64288850d1316) (w 0x73408484fd09f2 0x13dc25186b10a0a 0x13f428281cd0212 0x227451d88b9179e)) (q (w 0x1b342fe85b492c7 0x15a43ff87c10d22 0x254c553898b1022 0x24c41cc85490d62) (w 0xf644b1894d11da 0x13dc27c84830946 0x13f428281cd0212 0x227451d88b9179e))) (q (q (w 0x20b42bb88368947 0x2074413881b1032 0x15dc4a745fd905e 0x24dc4388851125a) (w 0x2b922bbc89711fa 0x3b9c43446918212 0x21c4767892c913b 0x6cc09948b991d2)) (q (w 0x13dc0e6496381a2 0x207a4b2c4fd0a0a 0x332a511c0c30d22 0x42440d8f4512ea) (w 0x2b146984a3b81c6 0x381c40f4ae581c6 0x2f3e0d98182903f 0x74c0eb811906e1)))))) (q (q (q (q (q (w 0x20ea5ffc81f177a 0x38a467bc1af0352 0xbdc186830f033e 0x37ee0d488669a63) (w 0x1dfa703c1a910e1 0x33dc0ae8e298352 0x29341ca88a09d43 0x1d5c1ad8df91892)) (q (w 0x647864ec59316 0x3c1448b4edb83a2 0x256c15b86b912ae 0x398c4614ee79186) (w 0x128c77388f112b6 0x1eb42a48e989187 0x3a66251895b1316 0x128c74c86bb1269))) (q (q (w 0x12dc17d8d909d33 0x2a847718b1d08f2 0x5247308c350772 0x1d5c1cb854b1902) (w 0x5264d587a71316 0x2f441cc85491081 0x27f2420c98b0ffe 0x309432185470a8a)) (q (w 0xe541c9891708ea 0x251c48288a712e2 0x25444c587db0f5a 0x24d474c88f112b6) (w 0x2d6c58f49fd8946 0x15144d587891e32 0x2d6e4c587ad184a 0x13e41f989cf1a2d)))) (q (q (q (w 0x3d6c27e8b5b039a 0x26ec0718019122e 0x234033887912ee 0x52442c89fd055e) (w 0x251c48288a7126a 0x23c44d5870b1186 0x128c4ad89511d32 0x185c56088be8293)) (q (w 0x1dbc5f38bd10732 0x1d5c78c83e11766 0x11d44d587890ffe 0x262c3d68c25097a) (w 0x144c77b49fd9eb6 0x28dc56288390102 0x241445380e30212 0xc3c0c54b5b928e))) (q (q (w 0x1acc19e8c63061a 0xe641dc834516b6 0x245c478898b0eae 0x73403388790a86) (w 0x3d6c6128f4913fa 0x1eb40a4852d122e 0x251c48288a71316 0x3a64478895b12a2)) (q (w 0x2e646374b5b8946 0x1eb407189f51733 0x2f9e23a8c250ade 0x14bc554801909d1) (w 0x328458f8c2509fe 0x11d47ad8f1907c2 0x251c4538935122e 0x249c5ad87bb0156))))) (q (q (q (q (w 0x1e743c4898b0f5a 0x128c4ad89511356 0x14b44fe8916986b 0x24144538927186a) (w 0x23c44ad8951128e 0x14da4fec4a31d32 0x26ac3d38aa11f06 0xc540988370986b)) (q (w 0x2e241a180cf03fa 0x42c17884a71f1e 0xfd40408aa886e3 0xfcc43c84670ace) (w 0x12f449a8b9707b2 0x3094252849d09fa 0x245c63784751eb6 0x262c4d587ad0f12))) (q (q (w 0x2ac4fe810b06e2 0x229c4618b5b0f76 0x159e251895b128e 0x249c56280f71d85) (w 0x230e4a38905114e 0x27f656280e31869 0x152c4618be7122d 0x5a443c8859126a)) (q (w 0x4fc251895b02c2 0x264a461c567008a 0x3bea5adc4790a06 0x33325f3c2b90576) (w 0x38c4cd4817902e 0x21e45628e49163a 0x58c4788859072e 0x4fc25188c30292)))) (q (q (q (w 0x3af449341498ace 0x13f41a282709187 0x152c46184f71b86 0x59c43c8859126a) (w 0x32c061813f02ba 0x159c25181490f76 0x122c1c982e084e3 0x12429d88b10706)) (q (w 0x1dbc39e86dd0096 0x26ec07b85450eda 0x1e9c43c89771186 0x26ac7718b5b0e16) (w 0x251c48288a7124e 0x24d447880ab027e 0x152e346866e85c3 0x256c1908c6f05c1))) (q (q (w 0x5243dd80cb0186 0xb8625182710ace 0x392458e811917cd 0xe5c43c870d1902) (w 0x57c63788f110b2 0x30c065827105c2 0x256c19081490f76 0x5262b3813f0946)) (q (w 0x524138c1a910f1 0x135c0c541498946 0x128e40a886685c3 0x21ac43488770a0a) (w 0x354a2b3c6b510e2 0x131625883d1098a 0x13f428a8d9f1505 0x204455087c10fd2)))))))))) (q (q (q (q (q (w 0x21c435c88771456 0x1ad42b38d110d1b 0x1c362a3876e8acf 0x230e0de81bf0cc5) (w 0x197c2488441184d 0x35b41d08b4f15b6 0x20443f4880f1eae 0x246c47a898b0ffe)) (q (w 0x15244c78977924a 0x247c49289210b1e 0x2b44282850d0a22 0x1ae435a83730642) (w 0x2e46134b4f8ace 0x1a6432f865d0baa 0x2eec62085530ce6 0x1d5c3f987e914e6))) (q (q (w 0x163c408880f1542 0xdcc190892f1316 0x1414496892911ee 0x2d3c49986b91232) (w 0x3e0442b4b4f8d6a 0x13f428a81470bfa 0x1fa46688aa113fa 0x20442bb8d3d0f82)) (q (w 0x3e0442945778326 0x51c40c885110ae 0x2a844fe84fd0a2a 0x20443e087e919a2) (w 0x17f65a785670d72 0x38c084857b1e85 0x1fa43e0858f1506 0x2d7a5adc4fd1022)))) (q (q (q (w 0x23fc79286e50ce6 0x1ffc3198b5b1276 0x2d6e288850d1316 0x132c1d484c70315) (w 0x13dc42f8d790962 0x19c08481b31522 0x344a2883717cf 0x24e45f3896c98c7)) (q (w 0x13f428a8c6316b6 0x340a4819315a2 0x17f62fe8b4f0ace 0x17f40a4825919b5) (w 0x24e634a85688bfb 0x17f635a86b90bf9 0x38c5418c1718dd 0x24b449989090af6))) (q (q (w 0x24cc006892f0b1e 0x24b440887e90f82 0x1ae42b38b4f0bfa 0x21346688eca8acf) (w 0x1dec2a9849296b7 0xb7c1c8873d1002 0x289c16780b9071e 0x20443f483730cbe)) (q (w 0x1ae44974be78ce6 0x1d5c6208be70b1e 0x22d412c83211316 0x2d3c26d89330ace) (w 0x159e35a85fd125a 0x247c490858f12ed 0x1b94282850d0a22 0x2ffa2feccd11542))))) (q (q (q (q (w 0x25dc37248b59f3a 0x249449085490b1e 0x14142868511123e 0x2d3e190897795a2) (w 0x2d3a4f5c48b13d5 0x159c45a8b4f86e6 0x15245af86e497cf 0x144447a891b1ada)) (q (w 0x1ffc56885050a1a 0x18cc5f385fb1316 0x2f9e2b388b50292 0x28ba5a7c6b9169d) (w 0x13e44e383bd055e 0xd140858ad109fa 0x2dec0fe8c8f1b86 0x2f9c5a78bff0216))) (q (q (w 0x271e35a85670292 0x1a641ac85d517b1 0x25ec3398a9f1882 0x28be4c587571022) (w 0x1a6432f85d5184d 0x2eec3398c410aa6 0x23dc1b983211542 0x25ec2c780ab1252)) (q (w 0x262c3ab88110fd2 0x2d3e496880f14e6 0x332c48c86911505 0x1fa45a784fd0a0a) (w 0x24bc2c788110f82 0x224c49689330d72 0x159e35a89c70ace 0x216c4328ec510c5)))) (q (q (w 0x1c2c0c98f691e7e 0x151407181091356 0x22e2348caa10a8e 0x141456848b981c6) (w 0x13162628c6e938f 0x3426286911171 0x22e651d84c48d23 0x26ac38586910a2a)) (w 0x691801a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(17,487301631484064890391735115939970007236679),(18,126455515504777),(19,109412682498185),(32,116561924137097),(40,247610677466957843638193053736),(54,71334740861516989502693515),(68,193138595101796551330866741254),(76,941349090889089185),(106,64383048328715367900954771),(112,121508719665298),(127,118477903405421912725274630),(137,117659959230615),(138,12618090910408166268998),(160,123615100178952994481725446),(164,9150666050926625734750),(171,1338782645162543749576811622776838),(182,119859250954395),(183,3383607),(186,212523165492200682788326650029407069528578917757329434),(187,12214255649),(201,11677712430),(214,1080949682677350433),(219,80273610948643),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(228,111234457600773039487164461),(229,155186539809360768382819225098628385595426),(230,14362820694),(232,14905419600110310195234),(233,92918531571846),(234,95117554827398),(235,99515601338502),(242,194621209362531),(251,6494033124652764741768),(252,10847144907794660253702),(253,10847144912192706764806),(263,819750800968704134),(264,1035923583015133318),(265,1035927981128999046),(269,931039717331005828323848421448),(277,1360149213027319846),(278,614091105900292554434501009580),(280,72543223806133317556879500),(283,128103306305670),(293,10994520702001000833034),(294,6369414462570566893675908771987500),(295,10994736881380184383498),(304,1053944579064430763),(305,1053937981860438154),(306,1053944578930204810),(312,16643981345),(315,1026919682966642856),(321,544750745893543643508466991252),(346,13577348635934796931113),(358,544987235649716256),(367,11289668611578937106450),(368,74054823978158554413744268),(369,11289920815357093109778),(377,1089973376620331187),(378,1089971177462849682),(379,1089973376486105234),(385,136351656902713),(396,1425454),(430,11878760480),(440,74962366902101368617779347),(449,423370803921633306),(486,14794739153262386675778),(499,12027664488512367419398),(500,2069018727022511956627962493747206),(513,127243279833567804797796360),(515,8412710711340798935190),(522,1819518574713471015),(526,136905439715529),(530,12765628834200420605963),(531,12175256455500821782538),(532,12175328513094859710474),(533,12175328519691929477130),(545,874050957662513207375844466702),(549,614091105900292577526392905928),(561,555396320233986056471557229193251877568522),(585,12470404365078758055954),(586,12470512451469814947858),(587,12470512453668838203410),(593,4243215057748501389342),(598,8043744303020015943879),(608,19940732408797349687005674626982731808),(610,73148498570861897797746822),(618,1044962120432017583),(620,73752592532275843088703636),(622,9187564043773251289260),(630,119861331779735),(634,972895731106103367),(640,122408203798455938494070850),(643,963872585039945786),(677,74962366951659658565591218),(682,15052993575241854238749),(684,15089981642829000548386),(689,14832844956),(690,4169450606598893985824),(691,41210733363339613106910269502133092384),(692,7785373756),(693,193519885656144),(694,3813882065134531181969828853543102339344777250),(695,3394561215127013769238),(696,1504264403250921486),(697,57491443542417847953778846112267059206),(698,1121523862846480534),(699,22107821764914138112058021551229620814088224636959),(700,8296213655892576140887563882840074),(701,355810211233259542),(712,194620672491619),(713,16242262243),(715,15705358563),(716,16242229475),(717,136355079839911),(728,13318999609771288756258),(747,13208413748962376736809),(750,13282160193960348811304),(751,13282196222757367775272),(752,13282196226605859799080),(762,1080992019110232232),(763,1117020816129196200),(764,1117024664621220008),(766,185597739723493643079922794066148429379180264828616736),(774,3468402265405585227808),(776,15906463915),(786,13429734148749316948012),(790,1080994218401595534),(791,131957302050988),(792,130307833176236),(820,134704335896755),(827,549957784193497929607120731413282958934050),(832,13724918087124272185396),(836,136355885498580),(837,134706416484532),(838,40213812359073285966371491777645641758),(840,185597739678875818630221003713366325886233345662869536),(871,3539038),(872,14351864145614343323654),(873,4280153591239116816464),(874,14499438098204019736582),(875,14647012050793696149510),(876,14315123789751604543522),(877,14942159955973048975366),(878,15089733908562725388294),(879,15089887040847405711394),(880,3449143),(881,3023169),(882,51683221176352),(883,3547451),(884,32644465531862044113453116),(887,837768498281513018),(888,3350799),(889,1094492919233421465),(891,3514649),(892,824242854582894622),(894,3318043),(895,3350811),(896,3416349),(897,3121439),(900,23879015370781403396653070),(901,3514655),(902,123314123368391716492607554),(903,14499591230488700059682),(904,14647165183078376472610),(905,75264561576132708304052391),(906,14499591248083033849922),(907,3187015),(908,3468402265405652336672),(909,3186983),(911,6937420966373282454330931436748870),(913,3186987),(916,3350827),(917,2213825487468602064910),(919,3800452647788864684046),(920,3547439),(922,277328793864097632646026559522),(924,3186995),(927,3350835),(928,2629943),(929,30790016974870),(930,3547447),(931,614054529363309102598229131288),(932,11878752288),(933,3383611),(934,3416379),(935,32644945066126123295170586),(937,13208332681418425950255),(938,80273610948675),(941,3088705),(944,3547457),(945,118761685926023),(946,2028448957264014187361744988487686),(947,3219787),(948,14647165200672710262850),(949,3252579),(950,14942313105852063088706),(951,15052993570294320398402),(952,3285329),(955,3318091),(956,3187019),(957,3318099),(959,80273610948638),(961,3023183),(963,2744414),(964,3514703),(967,1035908187906162790),(968,3187027),(970,1089951383434608754),(972,391856603189739542),(973,3449175),(974,3514711),(976,1630365194696540234),(977,2170450588126765901213887908495374),(978,492728548786953075409384194062),(979,3514715),(981,1080944184179867760),(986,3984920102270660771869),(987,702641815480746012),(989,1116972981198831736),(992,3449191),(993,3481959),(998,3383659),(999,32644945066125572801159182),(1000,3481963),(1001,2974031),(1004,10551929453568162258970),(1007,4464621029226762076208),(1008,108208048306936699987705926),(1009,1094495120471548054),(1011,3416435),(1012,3449203),(1014,297140974714950986839901093940),(1016,264946977058585753522872246294),(1018,36574286111356581564579872),(1019,396364600662482975),(1021,13577330621536019390544),(1022,27506272499040244306853919),(1024,544998783139414076),(1025,100949254004974105169363023),(1029,1121523865061089449),(1030,1080992019110232231),(1031,3407966),(1032,3440734),(1033,3473502),(1034,4243215057748501389391),(1035,12802522322347705884742),(1039,7932924190700526944280),(1040,1121523865060548665),(1055,1085496168627699915),(1056,508958441046761504),(1070,4464634545524142047326),(1071,7969817691493806317718),(1085,1666395090622799925),(1086,31243321878943707634555287773012210295862385197087),(1088,819735405792378934),(1090,837749804301860922),(1091,1026919683100868776),(1093,80273610948686),(1095,963869287847886934),(1097,981864992377716826),(1100,1085489020191482032),(1102,599228873367202127113573752864),(1104,2454431560583041301546289728946210),(1106,69520060747405050101547142),(1108,1035943925054292115),(1110,4169432579004030124064),(1112,423371354281426970),(1114,614087780653118682969928712326),(1115,1711434386572542012),(1116,26127107389126058366605329812521615769271795974168),(1117,118210788769875),(1118,118761684787223),(1119,15089945614031377539106),(1121,203417369329699),(1136,1117010367815032890),(1180,544985588664074297),(1188,9150404814659709632569),(1199,1504246261309063238),(1200,1504264403250921542),(1201,6789108968389319221384),(1202,945858186396508249),(1203,125359158403281),(1204,3383583),(1205,2629919),(1206,1117019161626460249),(1207,69520134534379144507187334),(1208,51681073430560),(1209,8117414155484147163275),(1210,10551947470165694996502),(1211,337600321879096813815380989702893147176992),(1212,157783677075488),(1213,3449209),(1214,8966176093294126874824),(1215,1026940026482163865),(1216,3383599),(1217,193519952723999),(1218,916150591401302634678472015922),(1219,34155548960833047976206358),(1220,2028404386284037923462673126735878),(1221,3383390),(1222,544999332895195192),(1223,50033148035103),(1224,247605539200129040543652315146),(1225,51682952740896),(1226,4243233078744483151910),(1227,4464634545523806421080),(1228,1855549574715605048),(1229,100615380738099),(1230,74962256293719262832951494),(1231,7969930299079226622057),(1232,1094475876802961555),(1233,3547423),(1234,1058448728514674830),(1235,11142297321521979711530),(1236,1441214006924009504),(1237,3506270),(1238,232746933813729620145547165710),(1239,1080949679992578107),(1240,96722109052197495193927712),(1241,1058439924568932382),(1242,108205613165563492789141574),(1243,8412683683694915035271),(1244,117660227911766),(1245,10551947470165694996494),(1246,11142315338119512449038),(1247,91280762051611474205589518),(1248,111225640025567413313937456),(1249,282280554095039643588122443794),(1250,1396182408629731366),(1251,66526561099808),(1252,175925820325936),(1253,1711434386102509621),(1254,109962371203209),(1255,118211527385238),(1256,126457864577158),(1257,1288059732078305294),(1258,2629947),(1259,265743167696224287),(1260,1044962122311065775),(1261,1121523864993988761),(1262,28411970586423007132172302),(1263,4280068013499273936928),(1264,963850593868234838),(1265,3121473),(1266,55314591967526261657600136),(1267,3514721),(1268,2892097),(1269,111829881547431942942285874),(1270,3481935),(1271,93693927983656080322551830),(1272,4464630029825859649565),(1273,707150362641645626),(1274,3383643),(1275,3394610785512663023642),(1276,1562782060006162458),(1277,2580767),(1278,64983231206553371181047834),(1279,3481903),(1280,2213825487468333629454),(1281,232749654376493142173167042574),(1282,3800452647788931833870),(1283,1117010367546572857),(1284,1040432131183337622),(1285,3416445),(1286,1121530462063755417),(1287,14315123807345938333762),(1288,986407080079843475),(1289,824241204979908742),(1290,3383631),(1291,2892111),(1292,3416411),(1293,9187528005075795230806),(1294,102810176348190),(1295,1040432130981970062),(1296,51680267993117),(1297,55314075418151553732362264),(1298,28411823012470417455759374),(1299,522480785271013458),(1300,1053905541636317214),(1301,1089999759597133854),(1302,66196252509633430609363084),(1303,20106906168397147226431776990867767328),(1304,972895731307430035),(1305,118211795427475),(1306,9150670557827942449320),(1307,423355959239426062),(1308,16711983288),(1309,47524931426699291824819364668362719256),(1310,1085489020795486384),(1311,3481969),(1312,916177787583101432530488442964),(1313,94909827478753528008081455),(1314,792727553399939208),(1315,95),(1316,522468138336845856),(1317,65289669010057027776749704),(1318,544992735825428536),(1319,130307833036972),(1320,2213875032012842336282),(1321,9187564032779745624237),(1322,2028404384168011861222355525255174),(1323,2170465435547780508135207559380998),(1324,136347294523422),(1325,11142315338119445266446),(1326,1117021357562339383),(1327,1666398390298755122),(1328,8633913992245169733770),(1329,10551929453568162258958),(1330,175934544478240),(1331,83568722632727),(1332,9150639005139001606187),(1333,173180866756668),(1334,103915594293390),(1335,11585073225236054728730),(1336,109411771653779054783848495),(1337,3416427),(1338,3948026603128125538351),(1339,282280555275775397087943393298),(1340,1711429987989159996),(1341,1657386792460615728),(1342,118211594215559),(1343,1026942225639637192),(1344,74962293209726508034818248),(1345,7505377983709173572520184189345890),(1346,136351858401432),(1347,616567288431679170618536394952),(1348,75264635363109006095352008),(1349,1914089222441615402),(1350,1914056233065988110),(1351,16107044897),(1352,8486326530506415587462),(1353,1121529363693240532),(1354,1049464071731683532),(1355,14564253847),(1356,136905573990569),(1357,828762948898070675),(1358,508965588073840688),(1359,544998783139381304),(1360,51683221241888),(1361,423388948615282714),(1362,481935743771099215),(1363,6107578442),(1364,2028466290842674116885172300431366),(1365,1292566082363932698),(1366,175925618802717),(1367,11807006180546168946720),(1368,1121528813870252208),(1369,2028466291749516060052333485178886),(1370,12765628834200219279389),(1371,8892384613399460028624),(1372,8633913992795529773222),(1373,86441664356061815668711446),(1374,190221619118106),(1375,262466865186225991416331452422),(1376,14020966707277672652832),(1377,1657386792527913033),(1378,423355959239458838),(1379,1657386792527921231),(1380,132506990280785),(1381,7453250304037310546059),(1382,1085494518957400233),(1383,1585333594590093344),(1384,6107627552),(1385,208914994790459),(1386,4169450593402606714912),(1387,51682952347677),(1388,100616656593031),(1389,63778922938460),(1390,6789122479188201341063),(1391,226507180834876),(1392,3984911084076289884192),(1393,52174511276858908223245567086349860904),(1394,55313927587465191147913240),(1395,1035946675981140168),(1396,299615645683329272013247643682),(1397,6174736409),(1398,109413756493959),(1399,1657386792527716399),(1400,508965588745044048),(1401,599232499111769452597506064552),(1402,14160715850),(1403,11326598117525976858630),(1404,13208413754460270772294),(1405,824256049930616982),(1406,1026942225639629000),(1407,1044962122311065769),(1408,62128581705807),(1409,13208386729564038815782),(1410,1044962122311319752),(1411,1121530463808970968),(1412,1855534729697820704),(1413,1040455771153162409),(1414,104576031414278396255363103),(1415,1338782651207984607975840436797446),(1416,36574286156393677350109216),(1417,132506990518448),(1418,7302553858654636807934968194465862),(1419,9187514494833447813320),(1420,1121530461929537689),(1421,11437373169657520209951),(1422,423371354281492506),(1423,12322934004626561294410),(1424,1693481561117065304),(1425,1121528814205984976),(1426,100059182391311),(1427,1121529912375042229),(1428,968382784086392978),(1429,1842027227269890082),(1430,9187573055923462799573),(1431,16617114724944771795730637837180223498),(1432,1121523865061097589),(1433,75264524642037391272935456),(1434,12618090910408166268950),(1435,1067467472507240590),(1436,12507189738243388162054),(1437,63140763971218915807341201539184787522),(1438,145657470096019569166547312004427082432546),(1439,75264524655623515829674192),(1440,1040449725516660871),(1441,75264524642037391272927264),(1442,238048294404128),(1443,73148055835457595490033799),(1444,279806791112572900514021892156),(1445,9150404767373192331294),(1446,14020610977884839313457),(1448,968374537145409671),(1449,14020043460559512240179),(1450,8929061902373466005673),(1451,792729753094414482),(1452,2434166482744992868098160277864488),(1453,8043483044207406071898),(1454,277331515939597768003812868140),(1455,63140682836628136580608174587552268354),(1456,2271889873848535090615370251567138),(1457,279807395206457740615961870370),(1458,1666430276203339874),(1459,1657386792460812368),(1460,9187564043226314358984),(1461,118761685434451),(1462,14020647011086079066172),(1463,136903694131257),(1464,127006881423459),(1465,1558295504352436253),(1466,118211594018951),(1467,1657386792460812367),(1468,6775131975356348764950071230414920),(1469,842273746773524627),(1470,1932095923363184720),(1471,1378133375638200343),(1472,14020047972406550683707),(1473,544987238132842521),(1474,1085496168560664777),(1475,1247046469598402444110914919839952431605977935049799202810015844524104),(1476,1094493471136735379),(1477,118761685434439),(1478,175925887434777),(1479,96722994631038068396335136),(1480,34458149440711615975153682),(1481,14020070494803673833564),(1482,856719797112265680849350508615),(1483,8929206035155875692742),(1484,7018283240266846672654666836959258),(1485,277331515939561726010775109666),(1486,1085494518957547718),(1487,1085494518957662409),(1488,14942785992609566883906),(1489,1121523315976626377),(1490,13208332681419164295238),(1491,132506990485703),(1492,1085492868750647496),(1493,968389381894381703),(1494,175933739171872),(1495,9187568547375831818456),(1496,972895730301067417),(1497,12322848430735546228806),(1498,1067478468093370536),(1499,16616688715106468934918845048620662790),(1500,67963555842068352477073370509482319890),(1501,1630361895557636173),(1502,828762946549137542),(1503,1121530462130856089),(1504,6775141880085588885621298107613254),(1505,8560118009301034123417),(1506,127008761258150),(1507,936836692953858097),(1508,1121521666105204940),(1509,1040450275608289415),(1510,226503153811488),(1511,6936682921528952782988),(1512,51681006321696),(1513,1085495067505270953),(1514,136354006221005),(1515,14020070482157679116345),(1516,16617256711713401682501861754007732256),(1517,202317723664461),(1518,8929264583050610270409),(1519,1085496168560591049),(1520,118761684885527),(1521,1026942225773822109),(1522,2150183021712667094620374800023562),(1524,13651113095329265180691),(1525,508958441114034208),(1526,297137346941367964621597106216),(1527,134706416484541),(1528,1085495067505197165),(1529,175925820260384),(1530,75264524642109965081100456),(1531,8929061901822569136274),(1532,1035946675981058131),(1533,136901546647641),(1534,12415631392),(1535,9150553435094935224454),(1536,1117020815256895700),(1537,136905574121529),(1538,12618090908207934595091),(1539,136905372631213),(1540,9187568546825404866761),(1541,1044962122311344342),(1542,1121521666105114777),(1543,75264561580636860640370904),(1544,1121529364297220297),(1545,13355924648406880313355),(1546,175925820325920),(1547,1089990971155439762),(1548,74962256293719262833090758),(1549,1855549574715605080),(1550,1121523315305160857),(1551,100067437764751),(1552,4464621024278556901408),(1553,3506207),(1554,1585329197416046624),(1556,72846340947973834312122568),(1557,1121528813870399686),(1558,134706416558269),(1559,134706416525492),(1560,1121523863249158325),(1561,299616854756740847033538379810),(1562,64985297250897379620814874),(1563,972895730300936330),(1564,2150183023526277184971203076702218),(1565,409875948562153504),(1566,8928908745346887942176),(1567,123615100291544634567647238),(1568,175929981050912),(1569,1711543786435682336),(1570,14315123789751940145186),(1571,122407096840658888262115334),(1572,1441184319908610073),(1573,14905419600110645796898),(1574,75263491412736369298186390),(1575,96768768655495),(1576,132502896590990),(1577,262466865186225991416331493382),(1578,1044962122311000233),(1579,1085496716772638891),(1580,34155401386895302713409567),(1581,8117414157133615882380),(1582,1049465169229701263),(1583,131953609809974),(1584,1040428282691272873),(1586,13651113095330338922551),(1587,9150670557827942441133),(1588,164715775412651450614233202255566117134370),(1589,98416425255046),(1590,1711431637256339501),(1591,1035946125889290374),(1592,8486488680432355401862),(1593,16616688737389691836617105506075492358),(1594,70730278001252019729547402),(1595,1040432681274695830),(1596,788210208669253766),(1597,8523413684433464967302),(1598,55616491367525793297227865),(1599,599232499111764944048062873734),(1601,2089335797133173826439968242941962),(1602,13651113095330943262802),(1603,1878064824006098994),(1604,423364756406353958),(1605,11437499272096421175334),(1606,29922832695026112912244742),(1607,9150634525731381903510),(1608,6369444173129812637842476311650351),(1609,118207567044679),(1610,127008760782983),(1611,1693419988063158328),(1612,1878064273109434418),(1613,1121528813870399654),(1614,1414162722278776874),(1615,13651113095330943262770),(1616,12322888959833724805134),(1617,34760565381070958293868591),(1618,73146875099735434166681735),(1619,56220806419595459647758358),(1620,1080966175620202523),(1621,7674638253419138211976),(1622,51681006338090),(1623,163425616307353245215308726278),(1624,1089970077414260850),(1625,522468138068213789),(1626,8412526042313250930856),(1627,98967590600734),(1628,56826413423925238221193362),(1629,130307833077932),(1630,1085496168627437740),(1631,1040455773099180166),(1632,101716571013289),(1633,127008760971335),(1634,995415378779332754),(1635,65894427117316265315844242),(1636,1116978479696125980),(1637,1117012564556595289),(1638,12322906976431257542726),(1639,8966153565944704819334),(1640,14631010397),(1641,133049028091982),(1642,8929174493463661822102),(1643,56826413423925238221193367),(1644,8486321992267675230262),(1645,132502896590987),(1646,102816149790859),(1647,128650444644382),(1648,72846340763301508094984358),(1649,1040455770549117063),(1650,6899893028269067485214),(1651,96217066496030),(1652,127558852501670),(1653,96768768532615),(1654,9187577558973266985127),(1655,75264561576132708304060583),(1656,6789226075725338370219),(1657,128106460790951),(1658,1053944579802652841),(1659,1277985),(1660,132503232192542),(1661,7969898751338826875028),(1662,1121528814205984944),(1663,481935193277063182),(1664,114905274089504),(1665,508965588342390826),(1666,981843547941068830),(1667,12765628834750780792858),(1668,132506453704913),(1669,599232500292505206097327055048),(1670,131957033476281),(1671,13355929156955920621615),(1672,14630494238),(1673,1121523315976298665),(1674,936826797214990385),(1676,39216688545572550453213186462837874828),(1677,51680737886233),(1678,118761685573767),(1679,83571004612638),(1680,126449676247070),(1681,1103483076057931942),(1682,4464621029226762141775),(1683,1049465171511795922),(1684,1053959970750283865),(1685,1089954680358510679),(1686,96768768655499),(1687,119857236893723),(1688,73146875081709490516615201),(1689,15771516958),(1690,8929075413172348158118),(1691,74962256293718159898493070),(1692,1121528814071316649),(1693,65288783476248604570755208),(1695,1026937276696076429),(1696,75263159357832243644145800),(1697,119311374590104),(1698,8744810635517526139046),(1699,74962293200719305290121384),(1700,96768767614991),(1701,1085496164869308521),(1702,103916131229846),(1703,708167594684214036332414230550),(1704,16175112368),(1706,101167351849095),(1707,4169446096401324277792),(1708,75264635363083714307678375),(1709,75264635363083714307678358),(1710,792729752087707787),(1711,9150666051479267508390),(1712,297137347494716228791800496162),(1713,247606446115881703097323814922),(1714,1053967119656853683),(1715,7674638264415395455115),(1716,9150639029324163661929),(1717,564555066033151200969620537478),(1718,1089988765688963158),(1719,13355924648408021327914),(1720,981870491076845706),(1721,968375087236792473),(1722,13651113095330339184727),(1723,124806650757288),(1724,8412557571359201657000),(1725,1026919682631073959),(1726,134706416476340),(1727,1090003059340124272),(1728,86441406191725022686732313),(1729,1116992770998689846),(1730,13872496542763753201720),(1731,1012654900665982928595003260938),(1732,3813555389741971526666017119122403945823158278),(1733,56630687883294),(1734,6899906541816393212058),(1735,68915671629080378624761991),(1737,85222285762590),(1738,96218878656654),(1739,96218677297291),(1740,1103498469489172659),(1741,824254950485901447),(1742,6936818046012461760659),(1743,968374535332282392),(1744,132502896558222),(1745,72846414752939236207714471),(1746,968375087236792467),(1747,1040432681274720431),(1748,66528171753532),(1749,16308322334),(1750,7651278878),(1751,9187582063672540201140),(1752,1121529363692978356),(1753,511804786775567017320404041085301027045410),(1754,11437499272096421175318),(1755,409871001766641678),(1756,1053941280395296874),(1757,1026919682631098536),(1758,98967590600782),(1759,1035927975088218151),(1760,828762948898177171),(1761,968376736571383955),(1762,8486484121854260568154),(1763,963870386016215063),(1764,6862873409089941487648),(1765,70729023428980979902242951),(1766,8412557569709665771688),(1767,6862891406993494630427),(1768,6174670880),(1769,1035926881885814886),(1770,7969898764532966408340),(1771,11437373169657520111647),(1772,3367548648892260790728930442054176270729756678),(1773,1441214007192444960),(1774,11437247068317056942099),(1775,1585333595462557769),(1776,968367938397724810),(1777,1121498024188764299),(1778,428),(1779,65894279435249244284600468),(1780,36272091640008663909163026),(1781,16711983320),(1782,747786514375139103323181146126),(1783,6936696433977169379421),(1784,413),(1785,117655328178257),(1786,14362001441),(1787,1824012830908153922),(1788,175929981108249),(1789,639009),(1790,132506654941360),(1791,2434178864865948503446680240529442),(1792,2454431560583373378968413519839266),(1793,432),(1794,321),(1795,15435874337),(1796,14020034461606460489761),(1797,1121523314298642585),(1798,1837523629790265410),(1799,123626685103568789487026210),(1800,1040432681274515591),(1801,963865985352908849),(1802,8276154085773710331364075148607528),(1803,6863017558368784269427),(1804,1010195646232350740450671951938),(1805,1010267275345448851108805279782),(1806,747804643539490373091471999016),(1807,10847144907794660253719),(1808,1040455773099180183),(1809,7896048723000072126550),(1810,963817602411651087),(1811,940945655496914586780666634288),(1812,80273610948641),(1813,411078048925814595148352666896638757109794),(1814,963826950878076999),(1815,129204428857483),(1816,1914089222441812010),(1817,299615645683257204522665443362),(1818,3959816224),(1819,2434136767347830231678982132613144),(1820,20106601909963823850541815018348101664),(1821,12470512453119216607250),(1822,117570471193471488694116358),(1823,1121530463808970936),(1824,3959832618),(1825,51681006387232),(1826,3959881759),(1827,75264524655624065786445995),(1828,4026990623),(1829,123314123327853821684154434),(1830,11476099122),(1831,175933739196472),(1832,27587114687310060686760324231953522432033471741962),(1833,117570471175457090184601610),(1834,3357667741823068790806),(1835,64684246671374755394920582),(1836,2292159898610926742703633380810786),(1837,10884029392041627942946),(1838,96768768688143),(1839,66498926925102680015872140),(1841,508958438899179552),(1842,891425031574052344718489354278),(1843,1121528814138876109),(1844,16617256657240110539194005292897812511),(1845,1657386792460812336),(1846,11585037196439035723823),(1847,16616688732437931716369072554770653190),(1848,1540348726613663766),(1849,208914994651196),(1850,122406174417886809864421391),(1851,11142099159290017587238),(1852,842273747645841542),(1853,963870386016665623),(1854,12415623199),(1855,487304290122605574901487157182466651111458),(1856,1085485170021507158),(1857,247616118039010507888309690402),(1858,74962256293718160435437736),(1859,4560929806862309745321056384879668932037148706),(1860,1040432681274704047),(1861,103916131229862),(1862,86441553765684210439553055),(1863,2028404384168196360188290884845583),(1864,284383374390356128959444418741978210379772631227629602),(1865,1116992773615460380),(1866,282270278373146871828672757766),(1867,136354072559709),(1869,1825580289944514897476308764278790),(1870,1116958681439920143),(1871,75264229273503114548084790),(1872,842258351731556385),(1873,51680335159311),(1874,1711431636249878605),(1875,66497856824778177679360139),(1876,117269494108169190139822114),(1877,14955417426364607916704153666395979791),(1878,1121528813870096557),(1879,1121523314097201318),(1880,1103503417291497651),(1881,102816082665614),(1882,86441664446142054620454934),(1883,6862891408644775559200),(1884,100617059377294),(1885,508958438966288416),(1887,68916815309192502525001883),(1888,3468397761254389964825),(1891,8855419025868774957083),(1892,4169378535258544529440),(1894,28413151371728746969301023),(1895,3468397745861227175958),(1896,8929264565456276480169),(1897,56831352556529929865878990329846833225),(1898,3468397745862233817119),(1899,206716307021912),(1900,792372905794208177751364730894),(1901,16616688715104353277841031299877453839),(1902,1121528813870317752),(1903,8043744286519219970071),(1904,136128068440738034159215693611858126782470),(1905,423388397919535130),(1906,720654015101206609),(1908,792721504743784529),(1909,30226576909058900492615714),(1910,119859250946183),(1911,6863008500583537827867),(1912,8117490718327281238164),(1913,66196547657538609962229900),(1914,55617266144289887205113992),(1916,65288783476248604570755222),(1918,2434178864865653283477311055216692),(1919,4464621024276342235168),(1920,75263602219316446341030067),(1921,4243174508307478405146),(1923,1121529912375025817),(1924,1693419987324821559),(1925,13208332681419566997542),(1927,851283145185796126),(1928,131957099700302),(1929,564566249851307184059699069068),(1930,64684505060910222651138134),(1931,136351656296505),(1933,1080962878159519856),(1934,111829881506892948957519927),(1935,539769061058762446553242501160),(1936,594245071879327059109264850984),(1937,1085496168627544240),(1938,128657491050589),(1939,8744535901644323389576),(1940,156546505898354161178027518096747805097990),(1941,1666398390298886194),(1942,108203104088588605979025455),(1943,544999332895187000),(1946,8855491099955487432747),(1947,102258474082319),(1948,544998783139151901),(1949,1855545176065015868),(1950,1245217),(1952,981883686357368922),(1954,1116994972370542650),(1955,981870486982688800),(1957,10469744718),(1958,131951865233501),(1959,106394622792095407073361952),(1960,8855139800491647271000),(1961,8929075414271926919334),(1962,14020606488578863251516),(1964,1414162721943052317),(1965,508958440845598752),(1966,66800715464475091397607563),(1967,75264524430413293931511944),(1968,74962330121164173783793720),(1969,123314603015261730619539481),(1970,8117288054694580748349),(1971,127008962789574),(1972,708167595791018674157917560854),(1973,4464621029226762141752),(1974,1103514962096447634),(1975,14697709598),(1976,8892384612846214152361),(1977,8966090515552203628697),(1978,1035937327380496551),(1979,569517707998462831072566902934),(1980,522479686363365468),(1981,1040455771018895529),(1982,1080981568514555993),(1983,114856808282388700995469372),(1986,851283146259751062),(1987,1117024663345430617),(1990,824255500577480843),(1992,66528171745340),(1993,7674638251770004988040),(1995,102264782405665),(1998,69521167570066619963170950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220a5a7c25d19b5 0xe0e0dd81bd0706 0x2f9e4338aa510e5 0x237a613cc3502a6) (w 0x42427b8483154a 0x2b446e484fd11c2 0x309a631c8eb0a92 0x1c2c51d89650906)) (q (w 0x2b442a485151356 0x159c63189c7039a 0x1a5462583bc984f 0x1b9421d8b5f0eda) (w 0x1d5c2a48c41154e 0x1444286898b0ffe 0x28ec4b284830dcb 0x1c2c568851511c2))) (q (q (w 0x239446e88831356 0x64c0a485fb0c66 0x21b442d86e498c7 0x120c0a98aa70782) (w 0x1c2c51d8965186a 0x5242fd86331356 0x14140e685150a92 0x64c6138c6315a2)) (q (w 0xb147c646e58ace 0x309c5a786e498c7 0xe644ef4b4f8292 0x309e44287950ce6) (w 0x159c640c9c70399 0xb04314864a9a2f 0x26541af88eb0dde 0x23a44778f4513a2)))) (q (q (q (w 0xd147214d3d87b2 0x79c0fe859b1a7a 0x13e40668cd51b4a 0x42c56884fd12ca) (w 0x2d3c2b38d1717fe 0x2ffa68bc1490dca 0x345c640837186e2 0x1b962b38b4f0dca)) (q (w 0x1a6436482731141 0x19cc1cc8bd11882 0x1ffc3f987570aa6 0x264c550843f1316) (w 0x24b444888f7169f 0x141468bc93311c6 0x7f41524d3d839a 0x14447414d53858a))) (q (q (w 0x28bc5e88c411002 0x36464c587570732 0x224449488f70326 0x390e49988e3125a) (w 0x14442ab83591e3d 0xee436482730a1a 0x2f445a78c411002 0x224447b86730732)) (q (w 0x24b44c587ff0eae 0x159c37288e31266 0x2f643bd8ed29cc3 0x154c62082b31896) (w 0x14144c98aa117a2 0x26ac3ce898b0eae 0x238c448892911ee 0xfdc2dc4e998ca6))))) (q (q (q (q (w 0x224447b88a11e3e 0xabc2358d669d7b 0x359c4d088929acf 0xee46fc8345105a) (w 0x264c5e8875719a2 0x359e1cc898b1542 0x7342828e990326 0xa3475e4e9991c6)) (q (w 0xee415882b315c6 0xe645e88c410aa6 0x1f044c587571252 0x10fc36786e71022) (w 0x194c1908aa11326 0x37dc3654ebd925a 0x31041dc8c4b0d2a 0x1ffc3ab839917a2))) (q (q (w 0x3af4761c5111316 0x224449488f70326 0x27443254ebd91c6 0x1b2427c8c8f0c2a) (w 0x145415786951476 0x39243ff870b09fa 0x262c4d58d6717a2 0xdc4631886b0732)) (q (w 0x238c7308e991d7a 0xdc60a485670dca 0x247c4468a2f1249 0x38e22b3c4e51ce2) (w 0x19cc66989031146 0x240c4518bd88dcb 0x1b242e68bf093a3 0x1aec1b84bd98d32)))) (q (q (q (w 0x37e4361898c97e3 0x262c3ab8aa106b6 0x209c40e8d90991f 0x2094418881d906e) (w 0x1fcc76b8109191e 0x310474148279316 0x323e44b88e917e6 0x23a44778c8511d5)) (q (w 0x32165c786cb0732 0x167c2c78d9111d5 0x297c32e81bd078a 0x240c4518ec29acf) (w 0x323a6c8c8ef1286 0x19746b383c50b3e 0x14445c78c851b22 0x1fa44c587ff0eae))) (q (q (w 0x209c2b34c8f9022 0x120c4548c7f01c6 0x26ac3ce81930a82 0x150c4c587f31dae) (w 0xfd44e845679542 0x1a6422583590ce6 0x20fc2e685a9149a 0x3b5c23585671882)) (q (w 0x1fcc3ab81491326 0x64c1b886b71316 0x20bc40e456797e2 0x31fc0848f4512da) (w 0x141428a81cd1422 0xdc40c9856709fa 0x1854707456797e2 0xffc1e286471c1a)))))) (q (q (q (q (q (w 0x289c1ac81bd0b9a 0x19cc54f8a5f0d32 0x11ac40887e90ffe 0x20764c587f31dae) (w 0x8b45ec82670dc9 0x2f441dc82af06b2 0x120c40e88ef0732 0x150c3ff87570a82)) (q (w 0x3b5c4c9846b1542 0x1b7a372c98b0fe6 0x255470686090482 0xfd447789031146) (w 0x112c1ac86bf0ce6 0x17342d48a4d0d32 0x3b5c3728419107e 0x1fcc539846b1882))) (q (q (w 0x203c55089930eae 0x2fc42b386b71316 0x3142225c14906e2 0x3d12372c05d00c6) (w 0x120c1cc89650212 0x14140e68c850d96 0x4245c5481d971e 0x209e41989111782)) (q (w 0x23a44878b8116f1 0x1c5c3bc88270b1e 0x289c1e2859f141e 0x26ac3c4898b0ffe) (w 0xabc30a8a348ef3 0x23bc1cc8bd10d92 0x155c2a084830ef2 0x1adc40e85430afa)))) (q (q (q (w 0x14542968b8f0dca 0x1d5c63185110a1a 0x20443f4898b0ffe 0x73427e8a1117fe) (w 0x2fc42b3844b0a0a 0xdc4359814906e2 0x17c4020841686e3 0x227457284f68083)) (q (w 0x2a8427e85050a2a 0x4fc0b08cd10326 0x159e56888928897 0x159c2f8c15d1e8d) (w 0x24642fe89248acf 0x22d42b385051c46 0x159e1b983710642 0x15dc2fecb5b1265))) (q (q (w 0x112c66884b30d1a 0xdc42b3800d02c2 0x259451d81cc8897 0x24ca2b3c5050a2a) (w 0x3b5c47b892d145e 0x15de4c587f315a2 0x159c0e680cb1171 0x1c2c2bb85050a2a)) (q (w 0x112c0c983831356 0x336a1c1c371027e 0xe0c1b8844b80be 0x27cc5ad45678292) (w 0x15de1b989771266 0x159c2bb85f117fd 0x212a2f8c3710642 0x3322372c5051442))))) (q (q (q (q (w 0x424416883713e2 0x2d5c15786e509ee 0xdc4006805f02c2 0x17c428a84fd0706) (w 0x15dc51184f68707 0x13f41b883210706 0xe0e2f885150a0a 0x1a3466889fd0bf9)) (q (w 0x12cc40f816119a2 0x17c428a83830196 0x224a1c1c371027e 0x2b4468b44b3984e) (w 0x32c4b245778706 0x14540e6881f1446 0xe0c2b385770a0a 0xe9479c438386e2))) (q (q (w 0x59c0b487b70f2a 0x2b5c429456782ca 0x3adc1cc88b1048a 0x17c666d81928aef) (w 0x4fc02f81630aee 0x1e3c0db8b4e8aef 0x6de44287950eaa 0x9a44e1867317b1)) (q (w 0xee417d82af043e 0xe6458e89711162 0x1fcc3ff846b1dae 0x262c75b89930eae) (w 0x15dc0db80ab02be 0x6de2b3813f0642 0x25942418c8f0be1 0x141428a813f15ca)))) (q (q (q (w 0x39f419f457780be 0x7140e088850efe 0x73450885771446 0x6dc27e85050a2a) (w 0xdc40a483830ace 0x34f21c1c6b9036f 0x159e1c181cd138e 0x159c1c186911c85)) (q (w 0xdc40a4805f19b6 0x30c63785668aef 0xe0c2bb84b30196 0x32c0b844b386e2) (w 0x141428a8a2312ca 0xe0c1b885770966 0x1ad40dbc1b70d6e 0x6dc6408e988707))) (q (q (w 0x2b4475e44b38706 0x30d22b3c383036e 0x1b3c4d18a3b0a92 0x3af42598371027e) (w 0x159c28a8383036e 0xdc42258bfe8707 0xe0e0a483830966 0x32c5c4854b1b49)) (q (w 0xdc425983830192 0x6dc3598597036e 0xe0e2668ae686e3 0x6de0db86b106e1) (w 0xdc64398d0710cd 0x21da225c5051be9 0x6a443588710946 0x12ce52c8a268947))))))) (q (q (q (q (q (q (w 0x218c52c83990ad1 0x128a2a5c86b10ee 0x128e0db8df50a0a 0x13122b3c1a919f1) (w 0x152a2bbcf3d0212 0x15dc7ce854b8352 0x3a82251c1b70946 0x29322bbccf702c2)) (q (w 0x2d445089c306b2 0x91453a861f1162 0xe644c587f31dae 0x7cc1588e768be3) (w 0xf846ef8d8916ba 0x19f422085f110ce 0xe642b486cd0cfe 0x1ffc3d68d110b0a))) (q (q (w 0x1cc4408879b1316 0x21ac28280450d9e 0x6a4431885b10ca 0x194c3198321039a) (w 0x17c67038f3d0232 0x39422fec5491731 0xe641228a750c3e 0x1b340aa867f1b56)) (q (w 0x34441cc85fd0ad2 0x1cc44c587ff0ca6 0x1144078a190d9e 0x218c432886d10d6) (w 0x38a42f881090352 0x381c79e81490642 0x37ea2f8c1b702ab 0x73428284e307c2)))) (q (q (q (w 0x3440678483094e 0x1e6c2f882f10202 0x33dc70386b51022 0x128c0db81931e7a) (w 0x6dc2bb81548be3 0xcfc108813282ab 0x32406180bd114a 0x17c479e819302aa)) (q (w 0x2f60db819f0946 0x1a720aac1091521 0xa642dd83b50caa 0x138c6c4801903e6) (w 0x1142828d8b09ce 0x8460d4885b10ca 0x1cc410881550399 0x1b3c3f9879b0f82))) (q (q (w 0x6a443b898b1022 0xc8471486bb1a62 0x64c7038f3d0232 0x3cf20aac1b7017a) (w 0x31a47b7421192de 0x216c4328a590d32 0x218c0c9898b0fe6 0x31c40e644a38a0a)) (q (w 0x8440d488770946 0x381c79e81550202 0x2f435981b7017a 0x58c0af8e2882ab) (w 0x2f467b81550423 0x163c6b740bd836e 0xfc2fb8cbc82ab 0x336c7178a4504a6))))) (q (q (q (q (w 0xb1c79e819f18c6 0x21dc51584b28947 0xbb406784830352 0x3440808e070d72) (w 0x12ce67b8f3d1c52 0x6dc05e84a30a96 0x17dc325454b8292 0x6142b083cf089a)) (q (w 0x379c1d5806f050a 0xcf425081fd06be 0x1ad417880cf0686 0x38a408080d10a96) (w 0x3cf467b82c70946 0x52405e81b7033e 0x128e6ae8e288943 0x161455e843b1141))) (q (q (w 0x1eb450c867f0cfa 0x262c407898d149a 0x216c65b82670a92 0xd7c0d4886b10ca) (w 0xd0c19e81fd068a 0x32406180cb12ca 0x381c2bb82c70946 0x6dc250813f1e7a)) (q (w 0x21ba250c149017a 0xfc5d444a38352 0x2345228ef3014a 0x152e1638cdb00ce) (w 0x128c2a586b50965 0x2f42508f3d19ee 0x12ce0a481b7033e 0x2004364826d1c01)))) (q (q (q (w 0xe646568355090e 0x296479786990cc2 0x1ffc3f9885b10ca 0x17c640887e91316) (w 0xb3c2f88c6f0399 0x21dc0688101019e 0x152c71481a910c6 0x3cf467b84a3033e)) (q (w 0x381c2598149017a 0x138a2f8c1b70942 0x120c25281cd1b16 0x6a4408879b0be2) (w 0x128c0cf854b1c52 0x2f479e8cf71c0e 0x6dc25084b30292 0x13f4508844a8967))) (q (q (w 0x128c2a58e290966 0x5240cf8f3d19ee 0x112e0db80bd0942 0x112c25482f1019d) (w 0x152c714810101a2 0x3cf405e819f0292 0x6dc25084a319ee 0x6dc2508cf70422)) (q (w 0x6de2478f28817b 0x1d441dc899b06fd 0x8bc6e6444b8ebe 0x2112250c2ab055a) (w 0x2d1a254c399074a 0xabc69644b38012 0x16a42d586468be3 0x17f60858c708bef)))))) (q (q (q (q (q (w 0x306232ac40907e5 0x17c2a046619ece 0x2c2c768468d94c2 0x340618c748d23) (w 0x496092810e8d9f 0x357a372ca671cf5 0x29e23aac1c103a6 0x19c45244779874a)) (q (w 0x1ede35786a7068a 0x248a400c5e31815 0x1de642589210ef2 0x171440ec2271a71) (w 0xf5a40fcbf50bc6 0x205c68348279282 0x20fe7bf892e902f 0x291c5058a190a6e))) (q (q (w 0x22966a2864c913b 0x13e2454ca471695 0x1aaa45ac02d0052 0xfcc33384f9024a) (w 0x17dc3588b3f15ce 0x19b42cd8342824b 0x224a2cdc4f709f2 0x1dfc009888b0fe2)) (q (w 0xd0a45cc0e3021a 0x13dc509866d1a3a 0x19b65c486b11172 0x219c43987871999) (w 0x1e1e52386b110d6 0x14da45ccbe710d5 0x36f24b6ca4702a6 0x143c16087ed05f2)))) (q (q (q (w 0x130461d81930a26 0xd143268a49055e 0x1aac21c844d08a6 0x349c26386670ac2) (w 0x245c3db8b430bde 0x242441483991706 0x194c2a1890b11e6 0x2e0a0c9ca470c66)) (q (w 0x255c41984c18732 0x393c32647b7948e 0x1ba43d486150ec2 0x1ba652383990a6a) (w 0x1d5c3ff8b4d1391 0x107c37447a98732 0x27d45ca8ccc8dd3 0x25be523841f142a))) (q (q (w 0x24240a9854313f9 0xd9c2cd4977948e 0x219a4cdc1091ee6 0x130440d497792ee) (w 0x39224d5ca4710f2 0x271e4d583990606 0x252c4e8c0851409 0x27c6523887311aa)) (q (w 0x21ac46689d11259 0xc6415789f1154a 0x114c1328c510c9a 0x15846038007116a) (w 0x120c25384c7024a 0x271c59f85ed1a4e 0x158c35a85430366 0x1ac42fb8ab712ee))))) (q (q (q (q (w 0x8dc0504125948e 0x379c776817100b2 0x11541b683150626 0x131c33385610d56) (w 0x2cfc2f78d27094e 0x158c35a8543138e 0x49435885f7156e 0x8de1cc88a8824b)) (q (w 0x291c2b1c15313f9 0x24d41a78e44938f 0x271e11b89c7119a 0xda46dc86e91e81) (w 0x199c60386ab068a 0x17bc6938483098e 0x25dc09289c7167e 0x1ac42a185f7156e))) (q (q (w 0x49652385431a02 0x21e44c5834f0f51 0x1ba60d48a4710c2 0x2146f689810f51) (w 0xabc16383191172 0x1aac22983450c9a 0x120c26386670ac2 0x2adc3748b3f1a4e)) (q (w 0x37ec35885430bee 0x54c40b4667824a 0xf640d487868f53 0x11342b084c709e6) (w 0x496092866708d6 0x32dc333c4c7180d 0x2cfc2f78b271a4e 0x2adc4cd85431356)))) (q (q (q (w 0x20b23c3c6b10bee 0x1fc4260c9350982 0x1ac42cd87b701c6 0x3a2cdca471336) (w 0x17bc5938d270cce 0x19b40c9859b167e 0x17dc55b899b0a86 0x3cf409287870d62)) (q (w 0x1ac42fb8ab71336 0x291c260459b824a 0x1ea46fd81928983 0x2c1c3db89ab0982) (w 0x13dc57383d90212 0x158426384d309e6 0x166c235844d08fe 0x4963588543024a))) (q (q (w 0x3cea0c9c96f1611 0x2c44e144c192de 0x244c42089088b37 0x291c0c94667948e) (w 0x11d42b188748327 0x24c22b1ca470326 0x158e523856317d6 0x1ebc0718b6b1139)) (q (w 0xe6423a8c250ade 0x21cc497895302a6 0x158e35886670ac6 0x6a443a84750981) (w 0x6a443544c18732 0x1e1e0d488728cdb 0x158c6fd866d0982 0x49609286b10a86)))))))) (q (q (q (q (q (q (q (w 0x27f425b814d14ed 0x194c26d8aa51542 0x64c2368471148e 0x238c2a188630352) (w 0x239435888eb11be 0x2132092c6b5024a 0x20620c9c86b0342 0x6c441944c1834a)) (q (w 0x1ea65be88068ac7 0x1ba2306ca470c19 0x3cf429185670de6 0x28f427e82af0c1a) (w 0x13342b0844d0a86 0x37ec3334567824a 0x1ba65238aa08c1b 0x21d423a87a914f1))) (q (q (w 0x1e1c52383990352 0x150c2b3860d0dd2 0x159e09284fd0d62 0x18364988b0d10e9) (w 0x13f42a181a91541 0x1ad42b38863024a 0x282c5eb4125948e 0x291c4078aa11c92)) (q (w 0x1bce523872e8acf 0x2262397c34516d9 0x21418c47a9889a 0x54c4fc896c8f6f) (w 0x202e2f7880a900f 0xcba40bca471691 0x2dc240cc35103da 0x33343028b7707b2)))) (q (q (q (w 0x201450a87cd147e 0x29e430b84750ffe 0xd9c6b947cd883e 0x21066f58a88900b) (w 0x130244cccdf10e9 0xd345c644c18342 0x25be1a68ae2913b 0x24c24bbc61714e1)) (q (w 0x254a4c5c90908ea 0x107c3d0460d8c1a 0x26ae1f689b69337 0x4d24dbc2c71bf9) (w 0x21d24e3c0d10206 0x1b624e8c86708ea 0xadc1db49f186aa 0x27f60468e2893f3))) (q (q (w 0xef2511c1af10a9 0xe9442c4a2f8606 0x206c0d5883a946b 0x2dcc43341ab8982) (w 0x3c4436344c19092 0x299e0ec8f709477 0x313a538c1a910c5 0x291c3d14a898416)) (q (w 0xb2416586ee8f47 0x13d624184f49523 0x98a550c50d14ed 0x1e9255bc06700de) (w 0x291c27b84f90906 0x2b9623a89528f4b 0x172a584c2011d5d 0x2b92585c3ef0416))))) (q (q (q (q (w 0x291c2348467083e 0x5840ae888a95cb 0x2cfe12c81c2961b 0x235a1c1c4c70705) (w 0x110a5a3c94d03e2 0x11d44c38c2501c6 0x1dac3ea4443948e 0x1f565238aa28ed7)) (q (w 0xcf2551cd0510e5 0xe0c68544ed89da 0x245a5a4c12515ce 0x291c3fa4b4b99a6) (w 0x2d4408581c28feb 0xb3c5284b4d8686 0x82463b8343068a 0x65e523819694a3))) (q (q (w 0x138a0cdca470335 0x291c2c544e3948e 0x161e52385868b17 0x6720ccca470331) (w 0x291c29c419d948e 0x14de52385368a73 0x162229aca470a69 0x291c2c24589948e)) (q (w 0x139e52384e68b0b 0x1392274ca4709d1 0x291c29d44e5948e 0x119652384648a77) (w 0x11a2233ca4708cd 0x291c4ee4469948e 0x28de5238a3693bb 0x2882512ca471449)))) (q (q (q (w 0x291c5014a21948e 0x1c6652387189407 0x2aea54fca47153d 0x291c4c64abb948e) (w 0x2176523885c931b 0x203a408ca471021 0x291c409480f948e 0x2d3e5238bc09027)) (q (w 0x2ee25adca4716f1 0x291c38f4b5d948e 0x2b165238ac48e3f 0x2d0a5b5ca471765) (w 0x291c3da4b43948e 0x2cce5238b328f6b 0x2bc24c9ca471325 0x291c4ca4af1948e))) (q (q (w 0x289e5238a26932b 0x346a588ca471621 0x291c4cb4b6d948e 0x2b6e5238ada932f) (w 0xb3258eca471639 0x291c68142cd948e 0x29d65238a7496e3 0x398a54eca471539)) (q (w 0x291c4b84b73948e 0x2de65238e6892e3 0x3b325beca471911 0x291c5024b81948e) (w 0x2e0e5238ea2940b 0x22c25c7ca471dc5 0x291c7a748b1948e 0x2e665238ed4972b)))))) (q (q (q (q (q (w 0x3bfa5d4ca471d81 0x291c75d4bb3948e 0x2f065238f029773 0x3d825e8ca471ed5) (w 0x291c7bc4bd7948e 0x2f9e5238d2497b3 0x353a4d6ca471359 0x291c5264beb948e)) (q (w 0x2fc65238ca6949b 0x2b5a5faca471ed1 0x291c7a84ad7948e 0x2f652380bc97ff) (w 0x5224efca4713bd 0x291c7ad4149948e 0x30865238c209833 0x3b3a3efca470fbd))) (q (q (w 0x291c75a4c27948e 0x38fc2f18dae948f 0x30ee0148d9a986b 0x313e55a87a71bc9) (w 0x139a634c2a90631 0x1b944304c718f3a 0x13b433746e59b8e 0x1f3e20f87ce89db)) (q (w 0x84a63ac2ab0631 0x31741544c818056 0x122c2604c5d854a 0x373a260c9071212) (w 0x3992642c19712ea 0xa42594c8983ce 0x323e12882888967 0x35f245ec8bd08cd)))) (q (q (q (w 0x329e5838edd062e 0x1dba656c0670309 0xdb2664c50f0a26 0x20746744cdf862e) (w 0x305240ec5e30d72 0xc62680c9bb12d6 0xd141578d039d12 0x34161dd8ddb0772)) (q (w 0x345e1b08d230d55 0xa9465f82550b25 0x245268dc2bf1512 0xb9c6d24d1d810a) (w 0x28c60858a309a47 0x1f6c2c484450c81 0x24ca692c4770f5a 0x11d448a4d318d76))) (q (q (w 0x353e04284669a7b 0x1622036c62b00d9 0x323a6aec46d0a8e 0x35f26b3c3a900de) (w 0x362619e84f70622 0x1aba223c4470901 0xb1c4ac4d8b89de 0x366e143818a9b23)) (q (w 0x1b726d5c1450331 0x6a443b4daf81ca 0x1c00681109b73 0x25a43d6858a9b8f) (w 0x373e52384751b9b 0x37b625c80b70ec9 0x13400f821918e5 0x66414c8297015e))))) (q (q (q (q (w 0xc044d187310336 0x148c2f78f7698e7 0x2cac5604df993b6 0x1b72560ce0d0dbe) (w 0xa5c057801f009a 0x260452381990532 0x2f0a6fec08512d2 0x2f0e10285e706c6)) (q (w 0x380659182811561 0x38e6164862919f9 0xeea721c2251ac1 0x31ce3b083bd18e6) (w 0x39408d80ad032d 0x1d843988ed8815b 0x36266c486ac9c8b 0x3624204880d0681))) (q (q (w 0x393e291836709f2 0x14142c28df10f59 0x39864b3813c9ca3 0x2a2731c70b1bc9) (w 0x203a734c13512ce 0x1d146eb4e719416 0x61409780a89cf7 0x66a741c0711cfb)) (q (w 0x2b444994e999346 0x162c50b84669d43 0x9bc36f4a1788ea 0xee410b8b2a9d47) (w 0x23c2504eaf877a 0x1e0e3c184669d6b 0xcf410382ed0381 0x8242e54eb78682)))) (q (q (q (w 0x3af624587d49d77 0x14ea760c79d0229 0x163c4ab4ec38916 0x3c0058d6a9d8b) (w 0xdac1b48dba9ad7 0x3b3616c88ec9d97 0xe02767c7a71a0d 0x2762769c27504da)) (q (w 0x253446b8c770d4a 0x36060d28d808d4b 0x3b565838d270d4d 0x395a685cd0b0955) (w 0x8e409e813b005e 0xb2c1b5803d13b6 0x2f32405c5ef1016 0x122c29b4bcd9be2))) (q (q (w 0x3b6603b8a609caf 0x238a771c48b09d1 0x20425f5cbeb190a 0x10142e14c858fd2) (w 0x28fc4094ee7960a 0x2f3451f89c09ddb 0x9546ca49c19026 0x321e643880e9b2b)) (q (w 0x153429d84251dc1 0xf8c1ed8a190a9e 0x107c3fe880f154a 0x16942cf8a2687b7) (w 0x6ec0df860a87c7 0xf8c1df83da8a9f 0x29cc2a7848b0ffa 0x13a21edc41f101e))))))) (q (q (q (q (q (q (w 0xf8e29d819d08c2 0x35b45958e15153d 0x153e492888d1236 0x29a5a2cb451c05) (w 0x2ada70ac08f0072 0xc2c0c1838f0d72 0x2a2c4094ab7862a 0xec08289e49517)) (q (w 0x37d45fe813293cb 0xeec157809e9dc3 0xa40cb89690eae 0x223c01d8ee101c6) (w 0xea41d3817b02fa 0x4fc4348df50722 0x15242c3417b9c46 0x2b12770c4fd02fb))) (q (q (w 0x4fc4348df501c6 0x1eb46fa8ee09def 0x16245958e4a9df7 0xee4493850d0a22) (w 0xdac0be8549157a 0x1eb477d813b068a 0x1c144b48a190eae 0x37d447a888d1236)) (q (w 0x8540b28919027e 0x3bdc0e68e230076 0x394c03d89069c97 0xee462083a30db2) (w 0x37d447a888d1236 0xd141b589271c0a 0x6640cb82151196 0x3bfe6fa813f10d2)))) (q (q (q (w 0xeec781c2730d99 0x1b6c62181d10746 0x1ebc02587611416 0x5f42a48abd0f72) (w 0x4ec27e8efb13ea 0x6640cb80ef1dfe 0x23d4446891b1c96 0x5409f88691bea)) (q (w 0x388c01d82151196 0x7340b289191dee 0x248c74080a88077 0x5e4793888e9c97) (w 0x19641954ef781b6 0x1b641de8495042e 0x12ec1d183450f26 0x3bdc09980051ca6))) (q (q (w 0x12c3638c430d9a 0x282c03b80e301de 0x6640cb85390ec2 0x5bc4fa87b90f5e) (w 0x3bec0be89f712d2 0x223448d84fd0a92 0x4fc4348df511ea 0x232c00a81651232)) (q (w 0x73471180390076 0x3bdc09a49f78c2a 0x6640cb807701c6 0xc6277bc13f1bea) (w 0xef415782b31c2a 0x10ec3b78b2b0696 0x162425b846b07fa 0x14e429b86cd02fa))))) (q (q (q (q (w 0xa409a4eff8a92 0xe405480a702f2 0x384e70989229e0b 0x282c3ab87ad1dfd) (w 0x3bdc38289691432 0x223448d861513ee 0x4fc4348df511ea 0xec46581651232)) (q (w 0x27de0e68e230072 0x38c0148ee50add 0x162403b8ee49def 0x1d7c4b489e70332) (w 0x4ec1a283bd0eae 0x37d40bc85491dee 0xe40b28919027e 0x25ac0cb4ee59c46))) (q (q (w 0x4d41a280e3077a 0x4fc6fa8ee5027a 0x5f2772ce230072 0xd141de875f13ce) (w 0x3bea77bc4fd1bea 0x37d4071819712d2 0x59448c813f10d2 0xd2c36c4eff839a)) (q (w 0x1d8402583bd1ca6 0xe840cc8197157a 0x1c644b489f50f72 0x99c2a48efb02fa) (w 0x3bfc09980db111e 0x246c77284fd1dee 0x21a46fa88f5111a 0x232c0b28919027e)))) (q (q (q (w 0x73471180390076 0x323c6848e128e33 0x36c0bc888f0152 0x388c01c891d01ba) (w 0x1a7c4934179855e 0x1c436c8c0d0446 0x310c04f8e530746 0x25ec03b804b0772)) (q (w 0x65c55e87611416 0x1ee43d787b10332 0x3bec0be896913ea 0x3bfc09983450a92) (w 0x23d4446891b09fa 0x246409f88691bea 0x388c01c88cb02ca 0x1c640bc82af123a))) (q (q (w 0x7340bd803b13ee 0x11ac2a4856e8f5f 0x1ebc09a8f0501c6 0x27dc38c82af02f2) (w 0x246409f88691bea 0xe401d817b02ca 0x3c5201dc1cd1c46 0x6cc01d41798752)) (q (w 0x1c6627e899282f7 0x1dba3d7c0951e25 0x144428686731d4a 0x1ce42c3858905c6) (w 0x61c36c86df0a86 0xee41c882fd04de 0x2ac50587570f5a 0x289408b870512d2)))))) (q (q (q (q (q (w 0xa4493819b1406 0x4d41a2836b01c6 0x23d4446891b027a 0x8541b988cb1bea) (w 0x1ec603b88691372 0x27de6848bb31245 0x8bc05488b3124e 0x4ec033808d06d6)) (q (w 0x37d448e811703a6 0x1ec406880dd1196 0x323e0d9803d02f6 0x27dc05484171a7d) (w 0xdac1178235124e 0xa401688b30276 0x1ec406e8c8f011e 0x6cc4658df5123a))) (q (q (w 0x1dba3d8c17b007a 0x1a743ab84c31bfa 0x30344938a07077a 0x150c4918e811d06) (w 0x11ac238847508da 0x1ee43fc858b0b0e 0x23d4446891b18e6 0x76c0d98df5123a)) (q (w 0x193a4fbc4fd02f6 0x3742944c8f8bce 0x34fe11a84110266 0x8e409887af0c9d) (w 0x4c601e81b31a7e 0x248c098836b1ebd 0x241c4fb82af056e 0x23c014802b1166)))) (q (q (q (w 0x1dc0bd803d123a 0x1c423e80a88263 0x1ebc06e8d089c27 0x3a643fc4ea58366) (w 0x173469f869f01c6 0x249c5038ea50c9e 0x37d448e8e13181a 0x1dc0bd803d0366)) (q (w 0x34fe43487b109fa 0x61a74ccdf51841 0x3a62752c3910a86 0x1c46068927140e) (w 0x248c3d884fd123a 0x376c4594e999a7e 0xe440e98761011a 0x260c0c480d10f72))) (q (q (w 0x2a423589670f5e 0x247469f89231d32 0x5ec01e81b31bea 0x21a43d8813109fa) (w 0x34fe06881848263 0xb0c45989f7120d 0x1dc3d88131055e 0x37cc2c5413190d2)) (q (w 0x389463947b19bea 0x223448d87b10f72 0xabc4348df511ea 0x281a3d8c2c31166) (w 0x27de6fa89a90d5e 0x26a432183450b9a 0x8e26f9cdf5056e 0x10140ff80350242))))) (q (q (q (q (w 0x3441eb81d3081e 0x308449341ff81ba 0x7fc09e834506d6 0x37d448e8df30632) (w 0x1ecc51f87b90ec2 0xee20ffc46b1306 0xf5c50380dd1eca 0x7fc4b3840d181a)) (q (w 0x1c44c187b90ec2 0x29c04f846b00ce 0x6cc6fa891d0f62 0x4c4434817b007a) (w 0x61c5038a6483ff 0x37d448e8967181a 0x291c25083188f63 0x4f409a822901c6))) (q (q (w 0x1ee43b089a30f62 0x34244c180dd120e 0x3a0470980a708d6 0x37d448e81ff1246) (w 0x26e401e81db0366 0x7fe098886902f6 0x6c02382fd176d 0x1d140cd832d065e)) (q (w 0x16242b787b91346 0xe4413781870a86 0x1c322b7c3bd0772 0x11c05a8e9b0dba) (w 0xcb419785890036 0x5bc4f3819b032e 0x15bc3ab875f12d2 0x29c288850d08d6)))) (q (q (q (w 0xdac11780e3124e 0x246c09e8135068a 0x232c6fa88f5111a 0x8540d9817306e6) (w 0x21a40bd89b9007a 0x8560ff84fd0262 0x74c1eb84050069 0x8a404f806700e2)) (q (w 0xf40d98121045e 0x2a5201ac0d101ba 0x48604f823900e2 0x241c3ab8969148d) (w 0xb0c11988b313ee 0x38c08b802f0242 0x342449180350276 0xf40d98df5123a))) (q (q (w 0x7fc27e813110d2 0xd610a80d101ba 0x74c1eb8031082d 0x8cc03380710276) (w 0xd405380a1045e 0x13f410a80dd01a2 0x6cc48e813103fe 0x13f43744035807a)) (q (w 0x4c615782cc8243 0x350409a892719d6 0x60c6f38455099a 0x3acc44780db030e) (w 0x232c6fa80390d76 0xec4dc803502f2 0x11ac5e341d38366 0xd14093898f179a))))))))) (q (q (q (q (q (q (q (q (w 0x278417580cf063e 0x379c03384d3098e 0x223c06d81870306 0x37d435d8eb31232) (w 0x26e401a817910d2 0x49e0e981b30076 0x248c48383451d91 0x150c4b38d090276)) (q (w 0x223c03781890142 0x37d448e80dd01b6 0x2adc44741d38366 0x6cc0c1813700de) (w 0x95c4f041ff82f2 0x74c65c888f0072 0x5e40ff80d101b6 0x1ba427e803b006a))) (q (q (w 0x15240d981271166 0x37d44dc86bb1232 0x38c2bd89068077 0x37d409388b30076) (w 0x7c42a7403b90d2 0x11dc17182bd0ca6 0x1c443b687390e6e 0x9bc10b81d10db2)) (q (w 0xef41dc832d065e 0x161c2c485110a1a 0xbe46a08927140e 0x11540378093111e) (w 0x1eb40c381830a86 0x3444bd86e10eae 0x45c38389690156 0x38c014819b1c46)))) (q (q (q (w 0x37d447a888d1236 0x21a40d983731196 0x1dc4dc803502f2 0x48409a40298076) (w 0x61c0c185430126 0xd40bc81b31bea 0xa6014803b1372 0x24e23584751c95)) (q (w 0xadc0548d091245 0x16243dc8c73055e 0x23c45989070126 0x23d4446891b0072) (w 0x24e03b8df5123a 0x24c4f0805b1971 0x223c03781890a86 0xa406e80d101b6))) (q (q (w 0x5e4434803b02f6 0xa64dc81b3006a 0x20aa01ac3131861 0x337c357403b8052) (w 0x1f4440940938d4e 0x49e6f88ade822f 0xec42541798c2e 0x25c45e683a5069a)) (q (w 0xa9201dc8cb1bea 0x204a0bdc2a91902 0x3d8c2c441d38f86 0x8562a48c2483ff) (w 0x105e45982b70075 0x2f3222ac0cd05e9 0x11d42c544d3856e 0x15be6fa84fd0a9f))))) (q (q (q (q (w 0x37da383c6b91371 0x190431f81d107fe 0x2f6436483af0746 0x248430b86ab0ce2) (w 0x23d4446891b0e0e 0xd1c1a58a07068a 0x37c43ff87db1196 0x1c342b789068e1b)) (q (w 0x1b922b7cdf10f5a 0x1d14425832f0052 0x37c43ab8e03155a 0x15be4658df50ade) (w 0x1c36425855b0ef1 0x162a0ffc1ff15d5 0x7fc56084790a26 0x2db475782bb0572))) (q (q (w 0x185c014882b069a 0x23d4446891b0e1a 0x15bc31988cb1bea 0x1ffc3d687570bf6) (w 0xc9c51b41ff9be2 0xabc6fa8869179a 0x269403b825b054a 0x15bc0ff892103ce)) (q (w 0x7fe46589b9082e 0x2c1a20bc22316c1 0x15be49385e31816 0x249c3518c1116d1) (w 0x1a8c6058edc8d47 0x248c49385e30ade 0x37d4098456f83fe 0x388c1c746a39196)))) (q (q (q (w 0xcac4258391059e 0x1d843a28aad0772 0x26e4503869b0ff2 0xac34788cb1bea) (w 0x1c3615281e70552 0x1c342e68ee70c9d 0x248c16381ff1246 0x37c44cc470d83fe)) (q (w 0x1cde3478a070e23 0x1a8c3bcccbd0b9a 0x35b4383870d04a2 0x7fc49189b90ade) (w 0x1a8e2ad8da88adf 0x26e412d82510ef1 0x32f2386c1ff1246 0x5ec62e81d90d72))) (q (q (w 0x7fc49189b90e1a 0x15bc4658df50262 0x1f2c1918e648263 0x1fa41a58b2b0cbe) (w 0x20445e689710f86 0x246c490858f1026 0x1c3648f8df5111a 0x37923bcc2af0d72)) (q (w 0x1ae469c47b18f12 0x7fc49189b902f6 0xca40cd88688f67 0x1fa42db865f1706) (w 0x20442e689a30f86 0x1c342c78e031026 0x96c1288921197a 0x232c6fa87790f66)))))) (q (q (q (q (q (w 0x7fc49189b9124a 0x4c4493856f123e 0x1b7c716876e8263 0x181c0f6861f0c3a) (w 0x1f0c3e885b50b6e 0x32f42c788130b9a 0x8ec12d82511242 0x223448d89b90f66)) (q (w 0x7fc49188cb11ea 0x249c33c867b123e 0x144303470d8ce6 0x1f441a586c10c0a) (w 0x163c4098bcd12e2 0x1c3415786b91242 0x15bc48f81310cf6 0xdcc4658df51236))) (q (q (w 0x14614589251372 0x26e402886b90b25 0x4c61a78b4480a3 0xea2b7c46b1325) (w 0x2e32386c64f055e 0xd3466487799656 0x156c42580291056 0x23d4446891b0aae)) (q (w 0xec45982b31196 0x264c6e88df10eae 0xa6028846b1bea 0x249a01dcd6d0e6d) (w 0x173401d8f2d1436 0x22cc49281ff1196 0x1c3402888130f86 0x7fc49187071242)))) (q (q (q (w 0x107c54540298052 0x14627e8ad68077 0xa64dc86b50051 0x6620ffc0b502b5) (w 0xe9c65a47079cc6 0x107c29d470d8752 0x23543d9c48b0e6f 0x21da3fcc8cd1192)) (q (w 0x219c43588730f66 0x212e73886cc9057 0x223627f85030edd 0x3742401c7b11005) (w 0x31c46f2488f8ab6 0x2952465c3e11167 0x88400b826f060e 0x4741de80ad0236))) (q (q (w 0xe6442540178336 0x46e3398ada815b 0x35e478d83130679 0x3e1208ec1fd1282) (w 0x380c3b083b9068a 0x4741d48a230722 0x1fa45418922823b 0x204427e850b0f82)) (q (w 0xd7c4ad8bd7106a 0x3c6c19e8361068a 0x8864ac89411af2 0xccc3898c851309) (w 0x884128838f059e 0x1ae44ac89530b1e 0x8244a681fd0d6a 0x22ec491411d823a))))) (q (q (q (q (w 0x265475e87d507b2 0xc1e4a985510443 0x212e0ae81610f55 0x59c35c83071261) (w 0x215409f894d03ce 0x2564103811d1096 0x3aca183c6b50412 0x47418387ab00b2)) (q (w 0x8844a94307840e 0x1ad42a889590d72 0x4fc4a681691262 0x256c6bf8cb282d3) (w 0xd7c1b081ad0d6a 0x154475b8855068a 0x5a43d581671262 0x8240f383071e36))) (q (q (w 0x474425885503fa 0x5a61a0811d840e 0xa94660827f1e35 0x9646cb41ad8626) (w 0x3ad2183c11d0443 0x25040b482e5023a 0x5a618382ed0f56 0xc1e1af83631e35)) (q (w 0x47608e81690685 0x1d5c00bc0170771 0x2b1402386f70e16 0x69451b8de51be2) (w 0x24fc44f890110ea 0x21d40d28a3682d3 0x47403b883501c6 0x248c28581689177)))) (q (q (q (w 0x22ec11082ad169a 0xcdc1a280e312b6 0xc1c41a811d066a 0xd841b28f1a9177) (w 0x1646b848bb9176 0x6b461d838f1096 0xcdc4a086bb0942 0x9440ef811d066a)) (q (w 0x68456241ad9176 0x4fc425885510ea 0x38c1568339071e 0x1eac046811d1876) (w 0x47461d81ad1b3a 0xcec10480bc8943 0x47461d84a1070a 0x5a2425c95b035a))) (q (q (w 0x20d4491850b06b6 0x31ac082810d02d3 0x9644ad80e30676 0x142e425811d035a) (w 0x1eac0808dc302d1 0x256c071850b040e 0x212c08e81ad04b2 0x142e1ed893082d3)) (q (w 0x232c3e084fd0fc1 0x1f861f0858f1022 0x1f844a682091c41 0x6b408e80e31226) (w 0x25642c984db02d2 0x1eaa425c9530d6a 0x248a45dc10b021a 0x1ae408e88bb1096))))))) (q (q (q (q (q (q (w 0x472110c221023b 0x964154484b811a 0x3562425c84b023a 0x212c13f8f1b0636) (w 0x8840fe8169035a 0x47608e82590942 0x214a0b4c1a11441 0x45c30541a18aa2)) (q (w 0x139c76f886a822f 0xd3c47841ad822a 0x238c0c989b08443 0x21dc6dc8a628327) (w 0x54c47644a191b2 0x11145cd484b9262 0x266667b83b8923b 0x3d624d2c04b0da1))) (q (q (w 0xb1463049b193f6 0x36d43a08c149373 0x1b2426186808e83 0x37c43ff8399015a) (w 0x1b8e3718aee93c3 0xd2c1ca8e6f0331 0x25c44d180f5068e 0x27de7018a37179a)) (q (w 0x394c1bf83930db1 0x38f475449fb832a 0x26244fd8ac50e86 0x2044fdce030dce) (w 0x27dc1ca834b00f6 0x37c43ab83bb077a 0x1b8e3718dda93ef 0x29fa503c1b319f5)))) (q (q (q (w 0x104e09981370826 0x25e09c8097026d 0x11a209cc15d0305 0x259c51e4a1b810a) (w 0xf442088f009443 0xb941778db10bea 0x17d616088868823 0x28f61728d53054a)) (q (w 0xab252ac4751539 0x1f844394a658712 0x1f8643b886910e2 0x27ac4834a7f8af6) (w 0x242448a8911121e 0xeec4f18e729507 0x219c5bb887493c7 0x1f844334a8b90e6))) (q (q (w 0x2a5615b8a7a8fc3 0x29fc40887e91505 0x3cf435c85930b96 0x43401886bb020a) (w 0x38c19a83391cf2 0xc6255bc2cf05de 0x355419c8ab714ca 0x1b4a532ce79066a)) (q (w 0x21d441d85511132 0x226431f46d390d6 0xf847714ab790ea 0xf745d081d09583) (w 0x120c0f584f31792 0x219c1f984bb0cf6 0x198c2da85b70fc2 0x1f0c35c8a2b0cbe))))) (q (q (q (q (w 0xc6440788130fce 0x221c1338257147a 0x17342f685ef10e2 0xb941678db1186a) (w 0x2994003833901c6 0x219442d83351472 0x7ae177887710da 0x4465e48c0d0221)) (q (w 0x24cc3f0cc9f125d 0x215c64f88529457 0x24b2429ca2b028e 0x1f9c4298851028e) (w 0x33dc429c80f158a 0x38c16786ab0ce2 0xb9461a86b903d6 0x7ae35d833505de))) (q (q (w 0x44608883d5180d 0x221c00382ed03d6 0x299451c8db10bde 0x7ae172833505de) (w 0x28e400381110d55 0x3ac41708d988223 0x7ac034811105c3 0x17bc443838b1a6a)) (q (w 0xb9417682ef1b62 0xce453283351472 0x7ae42988668223 0x287c15182c30821) (w 0x299412c83350672 0xe2e532808d0222 0xc62264c4c90961 0x48c780438b8716)))) (q (q (q (w 0x584033818301ba 0x29940cf8f3d19ee 0x1e8c4984853866a 0x1aaa515c87512a6) (w 0x150c75881218242 0x37a51ec33510a6 0x624355812b09a2 0xb9417682e10316)) (q (w 0x28f40b080670257 0x29fa170c33514ca 0x35f461781eb09e6 0x1aec66881210ce2) (w 0x17ac2f983f305c2 0x299400380e3059e 0xcd46d888530716 0x3b1a090c2ef05ca))) (q (q (w 0x274436941eb8886 0x7ac4c38a2a85c3 0x1c0c0cb41eb810a 0x242442481471476) (w 0x19c466882e103d6 0x38c54b86ab0d76 0x36c465f85cb0b9a 0x4aa0f5c0070b26)) (q (w 0x10440f5816100d2 0xbbc51e8121110e 0x444532833905ca 0x214c1c583351472) (w 0xadc48940698d72 0x305c26486aa8223 0x1a61c280688243 0x67c67b81611959)))))) (q (q (q (q (q (w 0x7ae2a489088257 0x2ffa170c08510e1 0x103c22342ed99a2 0xcd60cf809e85df) (w 0x26ea19cc6730e21 0xb3c58e438b9cc6 0x2e02208c0e3067a 0xafc18c44438a92)) (q (w 0x38fc292836c888f 0x77c6038683165a 0xffc721436d83b2 0x1496042890e8993) (w 0x1b4e1b086851c7d 0xba434284ed164d 0x1ad466944ed86c2 0x214e4d88aba8e07))) (q (q (w 0x39ca4c3c13f0309 0xdfc32cc96d0cb2 0x1c143a68a191416 0x25b62a489bb02a6) (w 0x2032208c4111589 0x1a41a0480d8b82 0x28ae28285869363 0x193a4d8c9b10675)) (q (w 0xd944d84a398bde 0x16ac5da42038406 0x28f61af8a9a9477 0x2f0a2fec0090bf9) (w 0xf3c4d54a658596 0x28866a88a209357 0x2eba2fbc5f71501 0x31c3674a7f9bd6)))) (q (q (q (w 0xe0e1e88382818f 0x105a367c1bb17c9 0x69c5d444178b42 0x1061e88040834f) (w 0x37b2405c1b31015 0x6cc7414a818786 0x6b626d81ac9537 0x12020dbc3c3036d)) (q (w 0x37ac5434ad787a2 0x152e0d9854a950f 0x2f256fc5eb15fd 0xf4c4d540bd8d1e) (w 0x26ae0ef8c3487a7 0x2b5a020c47f0081 0x58c2a54ad787aa 0x2bae0848e4e8a97))) (q (q (w 0x32ea3e6c5490f99 0xdb667e8ab106da 0x21823fac5050fe9 0xac420b4aff869e) (w 0x2e8607782e296c3 0x255a5d4c39d18d9 0x2ad642c8935156a 0x37ba5d7c0e30335)) (q (w 0x2ed629d8535027e 0x20325dbc1e71361 0x185c3da44098812 0x203666886e88f6b) (w 0x14da5e1c34d1689 0x3a446645378906 0x1bc0c54bc7905a 0x5b4029818c97cb))))) (q (q (q (q (w 0xa0c0c3405382e2 0x20941ad88f082db 0x83c1138a668507 0x31541198c60841f) (w 0x299e75983188467 0x219c484815311bd 0x1cde0a9873697ff 0x2bea617ccab0315)) (q (w 0x2dcc4894227844e 0x30c602c817095f7 0x29da61acd111ba1 0x62467b4c3b896e) (w 0x2bfc43c4c55833e 0x88611088c498bb 0x31b646b834f12b5 0x3052638c347117d))) (q (q (w 0x321649a8c81869e 0x1f4e30287d308c9 0x662655c0e70335 0x40c4b14cb39b9a) (w 0x33064bf89c69977 0x244a669c9d11869 0x33a66fc875010a 0x14c0c34cfb8206)) (q (w 0x34d6450841680a7 0x138a2fac2c50be9 0x1c40c44d4187c2 0x35561ab83bc9aa7) (w 0x1db43b781d1117e 0x11d47884d599c6e 0x2b826b6c6430c7e 0x1c5c3e24ae18732)))) (q (q (q (w 0x28c0d980269ae3 0x259c6144027814a 0x11d44764c29899a 0x28e61628a389aff) (w 0x38326cbc25d1b2d 0x36662c3858b08e2 0x11d47068f030579 0x9cc36c4d9d88e2)) (q (w 0xee410f86cd1886 0x9a43674dcd8776 0x37ae1bf837d009a 0x37b640d835b10f1) (w 0x32da0bac3fd02e9 0x29326f7c2bf0586 0x155c2bf88bf1c32 0x282c3ab8a79076e))) (q (q (w 0x203c6f8867f0cfa 0x216c432887302f2 0xa926f9c87510da 0x21e46708df31366) (w 0xd141b58229046a 0x26ce1b981d90516 0x323c43c8c5d1be5 0x1ebc46588711612)) (q (w 0x1be454b886909fa 0x258c65d813d01c6 0x3401e886f1366 0x67c67b80d102ba) (w 0xe1c15447af90ce 0xe4435c8ce50f5e 0x274454e49b39bde 0x1ebc1d9864d10ea)))))))) (q (q (q (q (q (q (w 0x23c046877f10e6 0x61c0c18631012a 0x2342bb877f01a2 0x67c67b81d9011e) (w 0x39840c340958d72 0xaac0ae80d10452 0xf4053886f19ca 0x33dc4d980951bde)) (q (w 0x60a04ac19f1bde 0x964033838f061e 0x76c04a422982c2 0x382454e40959e7a) (w 0x38c19683b50762 0xe450586e10266 0x21843bf880f1022 0xb3c17282eb0616))) (q (q (w 0x4e20edc0db033e 0x3394037813981a2 0x15de7878def196e 0x28cc4348a1d1171) (w 0x1aec688815d1bce 0x259c0c347af81b6 0x33ac1548135071a 0x1dfc04780391c2a)) (q (w 0x36c35c886f0f5e 0x19c45ec47af8452 0x46c43c8369063e 0xb1c43a889903b6) (w 0x15dc06d82290f5e 0x1ad435d88771a22 0x67c79e86b910e6 0x25604a8cf71e1e)))) (q (q (q (w 0x76e047803903ed 0x8a62f18c29181d 0xd9c27c85c10681 0x27b423445778212) (w 0x107c23247af9026 0xf842c78af890df 0x4ec18a81349367 0x10461a28410943b)) (q (w 0x20b2584c2451161 0x17422c4c0f869a 0x338677788cc9853 0x24bc48c89b31259) (w 0x8c2da4ce5926a 0x37ce1b38e108047 0xee42c481750b0d 0x1c043ab87ad0776))) (q (q (w 0x5d61cb870512d2 0x1552208c4111c91 0x1c062c489830a06 0x333a704c6b30249) (w 0x194c6084ccf8012 0x311473b86d89c23 0x377270cc3470696 0x11043024ddd81e6)) (q (w 0x8642db4e218876 0x113c5584e23844a 0x147427b4e2599fa 0xc8c4e44e2d8936) (w 0x37c453a8b7d0eae 0x23a2191c399048a 0x2352725c8eb0b1e 0x9144d34cd999b2))))) (q (q (q (q (w 0x29ae53583809c9f 0x93a730c7cb0bc1 0x15243ea47278e4e 0x39de3ce8de49cc7) (w 0x35bc02683e50ec9 0x38841fb84910912 0x2a942c78d0708d2 0x1f444f6841f10de)) (q (w 0x1d966f287a71026 0x64423383f90b09 0x37946e889ed13ce 0x3942740c4711026) (w 0x14144c94e838a92 0x122c0a9853a9d33 0x3abe77686429d53 0x246a1d2c3a510a1))) (q (q (w 0x167c49489431aea 0x8d46bc491b8b4a 0x35d62d483410686 0x9c415b87df1c0d) (w 0x25ac4ba4eb1951e 0x24652496b982a 0x3ace1af8ef4994b 0x1d414484530311)) (q (w 0x3ad67ba84f88513 0x81c12882c10549 0x374431c80ac9d6f 0x163c5b84ec99c6a) (w 0x3b9673b84e89dc7 0x264a777c4751ba1 0x1ba24e0c2b71382 0x34da49ccb451272)))) (q (q (q (w 0x357a64acc950416 0x2f9a11ac5c5046a 0x12f43634ef589fa 0x2cac3b7867d131a) (w 0x37c43ff8757076e 0x37c43ed863f0bb2 0xd6434b8e908d8f 0x4146524e9186aa)) (q (w 0x161431a811a9def 0x383a77dcdf10f5a 0x89441e884f0c6a 0x19041808ea28c6b) (w 0xbec33b4e0f8d92 0x383c30b862315d2 0x17647068df70c6a 0x213c4cb8699044a))) (q (q (w 0x154c3398847107a 0x37c43ff87f30fb6 0x3a4231ac8110fd2 0x1f6c3ff86350a22) (w 0x211c41e884f1be2 0x216231ac5530ce6 0x2cac0bc4e0f953e 0x20443f48a410b22)) (q (w 0x1fcc34d8d850bb6 0x283c3de87911be2 0x14142888e0d1bee 0x154c2ab86351c1e) (w 0x211c41e884f0a92 0x19da31ac8590ce6 0x36142ed8ae905fa 0x3a4431186730d36)))))) (q (q (q (q (q (w 0x1ffc3f486210eda 0x20446d4811b0fb6 0x211c41e884f1be2 0x37c43f9867317b2) (w 0x18d442c850d0a22 0x37c477d8c1a8c47 0x216433986350c46 0x18d657888748c47)) (q (w 0x20f66bd8d771935 0x211e2f78bd30d5d 0xf4428d849b15cd 0x24e54b809295d3) (w 0x6ec0df8d6f1135 0x306e2a48dd097a7 0x195c4f0c7ef13c1 0x32743038e41117e))) (q (q (w 0x1b9c40987d10c2e 0x36161cc81791c06 0xcb24f0c8bf13c1 0xb4460a8b1d031e) (w 0x380c3a28761068e 0x11e43b7418f8732 0x63c056843f117e 0x195c77e863e9c1f)) (q (w 0x32743038e411b0a 0x1b9c40987d1147e 0xe640bc84c31c06 0x3a8e30b80ad087e) (w 0x10fc75183ff1679 0x272454e863f0696 0x380c3b08813147e 0x2b41cc81790986)))) (q (q (q (w 0x257c48b4b3d8c2e 0x139a751c7890c06 0x124c36d84670032 0x1e8429780b7084e) (w 0xfec2008ea30cc6 0x251c48288a70ede 0x1f446f2879d0f12 0x130c40787e71026)) (q (w 0x185c056839902f2 0x1e5c3c088f10492 0x2eec2c78d608a5f 0x1f4431d852f078e) (w 0x278445f80ad1026 0xae40e888f10c2e 0xf1e4a382bb114e 0xf1c5788e0f10f1))) (q (q (w 0x36144f082d914de 0x251c48288a7167a 0x5e42618e030dce 0x255c30b80ad0732) (w 0x63c43c43c791e2 0x1eea0c7c8f1078e 0x6fc30343c7811a 0x38cc588452f8376)) (q (w 0x21da31dc6370c72 0x12145524b11810a 0xd4c5a244858a9a 0x250c45186df1656) (w 0x383e6248e6e9b0b 0x1d7c4f3854f1229 0xd6c0d888c11352 0x11b469a4e338a2a))))) (q (q (q (q (w 0xc2413784c307fe 0x2f344c68a4d1326 0x240c4518b45187a 0x20dc28a835b0362) (w 0x20dc7198915187b 0x312c6aa86de9a6b 0x228c59d8c430c3e 0x355646089431206)) (q (w 0x1ae4664876d12aa 0x144c505875708da 0x203c6f88dd10a1e 0x250c48189150dd2) (w 0x38ce69a88370362 0x240c664876d1aa9 0x144c28781b11286 0x10ec22086089aab))) (q (q (w 0x1adc4aa82451aaa 0x37443e88a0b0eae 0x1ba4409880f1be2 0x6c44608e3311de) (w 0x21da220cd35106e 0xf6427c80e30af6 0x37943c488c108ce 0x249446089151622)) (q (w 0x6c427e8d2b0afa 0x2b8a220c441106e 0x250c60a8d55875e 0x1d840d88bf29c67) (w 0x25bc60a4e6f9c06 0x39bc15882b30732 0x25540d88943048a 0x230470186e70ec2)))) (q (q (w 0x240c6c28d9892df 0x279c48a81b11286 0x230415982b11bca 0x245458882989b0b) (w 0x23641a289b103ce 0x23bc6c28b6d077a 0x20dc0d8844112de 0x1cc43b08d3512ba)) (w 0x110635b88c11c06 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053922586415644778),(11,29233222134314316329596796922178171858345584148490),(17,59485062437019639940397353020015870024),(18,126455515504777),(19,62871485216827957417459852),(20,14362787926),(26,136904768463029),(29,486447589735653418),(32,8892303533211192443049),(40,14562885661),(41,544759510679549847462585991314),(52,1121499123834839191),(54,72845898136035275971076235),(68,193138595101796551330866741254),(73,75264192456577260037800087),(74,102816081518622),(75,7969822186296669536399),(76,941349090889089185),(86,7248511035),(94,126456119214201),(99,8634067138824306352275),(106,64383048328715367900954771),(112,121508719665298),(127,118477903405421912725274630),(136,131946630225967),(137,117659959230615),(138,12618090910408166268998),(139,58830449360938),(141,66528171884636),(142,1080966727188471920),(144,9187568539678109270162),(146,133605495619799),(147,7785513020),(149,990894732291956769),(152,66524480462880),(156,56826413324833400894414988),(160,123615100178952994481725446),(164,1117024664419754118),(170,109412029908202684592807978),(171,1338782645162543749576811622776838),(180,3221479453),(182,66497783078335928956305556),(183,3383607),(186,5821299172063615574813113483239450),(187,12214255649),(188,63779258589244),(189,8486322025807343861928),(190,193520154116128),(199,9150639005135377670199),(201,11806898094157930905656),(203,1288047087694594070),(204,1288047087694594062),(205,1288047087694561294),(206,1288046537603203086),(208,1053928081825964123),(211,50033617788953),(213,10470228001),(214,103371201177185291808202822),(219,2332724718724998253256490438705158),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(228,111234457600773039487164461),(229,155186539809360768382819225098628385595426),(230,14362820694),(232,14905419600110310195234),(233,359),(234,95117554827398),(235,99515601338502),(237,53199193202680189032800391),(242,194621209362531),(245,14630494286),(251,6494033124652764741768),(252,10847144907794660253702),(253,10847144912192706764806),(255,85232590958001442349342730),(257,1121499123834757255),(263,72846414748439485005226118),(264,986374640459890721),(265,1035927981128999046),(266,1585329197348937760),(269,931039717331005828323848421448),(272,1116994974383554617),(275,100617193595030),(276,75264561580636860640370888),(277,1360149213027319846),(278,614091105900292554434501009580),(280,72543223806133317556879500),(281,1040455770481967273),(282,9150666051479267647654),(283,1116992767105695774),(293,10994520702001000833034),(294,6369414462570566893675908771987500),(295,10994736881380184383498),(304,1053944579064430763),(305,1053937981860438154),(306,1053944578930204810),(312,16643981345),(315,1026919682966642856),(321,1116994972370288697),(324,507612242114560930430376452250),(346,13577348635934796931113),(358,66524144861216),(367,11289668611578937106450),(368,1035883994690215951),(369,11289920815357093109778),(374,1080983767806574680),(375,131957033410763),(377,1089973376620331187),(378,1089971177462849682),(379,1089973376486105234),(385,136351656902713),(387,8855270421928506237040),(396,1425454),(401,481917599413043247),(410,792711609139134497),(412,66528171851832),(430,11878760480),(438,75264598474126657527922864),(440,12766200791903456444442),(449,126458670014677),(453,409860003831472142),(466,126454307012669),(483,9150373270768673931384),(486,14794739153262386675778),(489,118210990121095),(493,4243233072146943696927),(497,57496048109911269118111202800784588822),(499,12027664488512367419398),(500,2069018727022511956627962493747206),(513,127243279833567804797796360),(515,8412710711340798935190),(516,131957033328807),(520,6751778579393078878234),(521,564567458592767445992035500180),(522,1819518574713471015),(523,277330306866150144393750085666),(526,136905439715529),(530,12765628834200420605963),(531,12175256455500821782538),(532,12175328513094859710474),(533,12175328519691929477130),(544,1089991518025089138),(545,409875398806208543),(547,11879686190),(549,129361814882669232803545114),(554,1089987120515678387),(561,555396320233986056471557229193251877568522),(562,1504246261309063182),(563,1504246261309030414),(564,1504245711217672206),(578,481935193746874447),(585,12470404365078758055954),(586,12470512451469814947858),(587,12470512453668838203410),(592,10552627581334896435214),(593,1876001),(596,12483526717),(598,8043744303020015943879),(601,1089990971020664967),(608,12766128801383990583374),(610,73148498570861897797746822),(612,297137347494756763937762803746),(617,62126165450784),(618,1044962120432017583),(620,73752592532275843088703636),(622,9187564043773251289260),(625,1540279456911474758),(626,1540279456911474710),(627,1540279456911376406),(628,1540278906820018198),(630,9187573047676252905653),(634,972895727079022663),(640,122408203798455938494070850),(643,963872585039945786),(645,594277109557407128182774685727),(658,1035883992542601231),(663,199018853261347),(666,1558296054712647754),(667,1558361475721682970),(668,1558296054712582170),(669,1558295504352788506),(677,72846193333463555530498187),(679,1585329197147611168),(682,15052993575241854238749),(684,15089981642829000548386),(689,128653061865505),(690,4169450606598893985824),(691,544986136473501727),(692,7785373756),(693,193519885656144),(694,3813882065134531181969828853543102339344777250),(695,14026473504),(696,1504264403250921486),(697,57491443542417847953778846112267059206),(698,1121523862846480534),(699,75264229494199290384801945),(700,8296213655892576140887563882840074),(701,355810211233259542),(706,193520221225040),(707,193520221224992),(708,193520221159456),(709,193519952724000),(712,194620672491619),(713,16242262243),(715,15705358563),(716,16242229475),(717,282280554095039643588122443799),(728,13318999609771288756258),(747,13208413748962376736809),(750,13282160193960348811304),(751,13282196222757367775272),(752,13282196226605859799080),(760,96218408640561),(762,8892357563211104788655),(763,9150670557827942711496),(764,1117024664621220008),(766,1035948325248360595),(774,856727051368718100774339076155),(776,15906463915),(785,1116978477213294620),(786,13429734148749316948012),(790,1080994218401595534),(791,131957302050988),(792,130307833176236),(794,1080922741420982302),(797,20106926475568270713724132291105800224),(810,128108541304966),(812,7708172338654832168940892412338207),(816,9150666051479267909830),(819,1080983762571321376),(820,134704335896755),(822,14630469665),(827,549957784193497929607120731413282958934050),(832,13724918087124272185396),(836,136355885498580),(837,134706416484532),(838,38884381549102805915778324874065657998),(840,8929264587446643253417),(849,66528171491357),(850,5050914270840438401461761145094198),(867,20106865615957339651762860502519447586),(871,262473513392659557448776220682),(872,14351864145614343323654),(873,9187573055923462529205),(874,14499438098204019736582),(875,14647012050793696149510),(876,14315123789751604543522),(877,14942159955973048975366),(878,15089733908562725388294),(879,15089887040847405711394),(880,3449143),(881,4169450592852850892832),(882,117659959230487),(883,3547451),(884,6174736416),(887,837768498281513018),(888,3350799),(889,463901001343385614),(891,3514649),(892,824242854582894622),(894,3318043),(895,3350811),(896,8276094658303894024842818558877725),(897,102812458328142),(899,17594266632206),(900,23879015370781403396653070),(901,3514655),(902,68915745429563624255717533),(903,14499591230488700059682),(904,66528238960696),(905,75264561576132708304052391),(906,14499591248083033849922),(907,3187015),(908,14563278880),(909,3186983),(911,846853145309220565352855535686),(913,3186987),(915,14905446625006609326090),(916,3350827),(917,2213825487468602064910),(919,14020647011079904788537),(920,3547439),(922,277328793864097632646026559522),(923,104576031409769848825667615),(924,3186995),(927,3350835),(928,4243016880121228558358),(929,30790016974870),(930,3547447),(931,614054529363309102598229131288),(932,11878752288),(933,3383611),(934,3416379),(935,32644945066126123295170586),(937,13208332681418425950255),(938,74962256293718157952106630),(941,3088705),(944,3547457),(945,118761685926023),(946,19109822912281631034617071769791774734),(947,3219787),(948,14647165200672710262850),(949,2990435),(950,14942313105852063088706),(951,15052993570294320398402),(952,3285329),(955,3318091),(956,123624471422193758974001177),(957,3318099),(959,80273610948638),(961,1661872248266997774),(963,15704342561),(964,3514703),(967,1035908187906162790),(968,3187027),(970,1089951383434608754),(972,391856603189739542),(973,3449175),(974,3514711),(976,1630365194696540234),(977,264946977058585738679398121486),(978,534855082268526168386226962446),(979,3514715),(980,132505983885488),(981,1080944184179867760),(983,43435675926542),(984,335),(985,104576326629737570555781146),(986,4169446089802912104477),(987,95662813470735),(989,1116972981198831736),(992,3449191),(993,3481959),(998,8522904727641685352508),(999,267427390608980068933149515790),(1000,3481963),(1001,32644945174223510810738702),(1002,50583642456090),(1004,10551929453568162258970),(1007,544997684231667760),(1008,916146359274931756155043266610),(1009,1094495120471548054),(1011,3416435),(1012,3449203),(1014,297140974714950986839901093940),(1016,264946977058585753522872246294),(1018,4464634533977860276256),(1019,396364600662482975),(1020,856725237389530740534217719834),(1021,13577330621536019390544),(1022,27506272499040244306853919),(1024,9187564043226314383574),(1025,3948067152569081397327),(1026,1121514516997619865),(1027,27808651527886044909617183),(1029,9187564034976151478425),(1030,119857237131296),(1031,416),(1032,420),(1033,424),(1034,4243215057748501389391),(1035,34156102421726247030218812),(1036,11437526317883373985814),(1038,1121528813870080169),(1039,75264524655623515695136942),(1040,1121523865060548665),(1043,1080980472493310064),(1045,104581012674759264445906970),(1054,75264524642111064458494120),(1055,114856808354507317928738876),(1056,9187577558973267247304),(1059,1121528812863619241),(1061,8855419042361449373723),(1065,2176940998273362272278),(1070,544999334170427496),(1071,7969817691493806317718),(1079,12322906976431257542670),(1085,1666395090622799925),(1086,31243321878943707634555287773012210295862385197087),(1088,819735405792378934),(1090,837749804301860922),(1091,1026919683100868776),(1093,80273610948686),(1094,15052993573043837698114),(1095,5368971293),(1097,981864992377716826),(1100,131957099700254),(1102,175925887426585),(1104,2454431560583041301546289728946210),(1106,72846414644858892733243558),(1108,1116992767172804638),(1110,4169432579004030124064),(1112,32989308600346),(1113,48384350666774),(1114,118761685377159),(1115,1711434386572542012),(1116,1053962165746810910),(1117,8855405529915917942896),(1118,100953275899579284265820174),(1119,15089945614031377539106),(1121,203417369329699),(1125,463919145969901590),(1136,1117010367815032890),(1165,1666464917665529957),(1166,277331515939638287204440408098),(1180,544986138554105888),(1188,9150404814659709632569),(1199,1504246261309063238),(1200,1504264403250921542),(1201,6789108968389319221384),(1202,945858186396508249),(1203,125359158403281),(1204,3383583),(1205,3357573164581626568726),(1206,34759974891590419294183438),(1208,4026925088),(1209,8117414155484147163275),(1210,10551947470165694996502),(1211,109411956121219791879364655),(1212,157783677075488),(1213,3449209),(1214,8966176093294126874824),(1215,1026940026482163865),(1216,3383599),(1217,193519952723999),(1218,916150591401302634678472015922),(1219,8117288054694178029595),(1220,2028404386284037923462673126735878),(1221,131956025802833),(1222,66528238829624),(1223,50033148035103),(1224,247605539200129040543652315146),(1225,5906235424),(1226,517972787932479526),(1227,544999334170386520),(1228,175932329918520),(1229,13355951674954057736271),(1230,74962256293719262832951494),(1231,7969930299079226622057),(1232,1094475876802961555),(1233,3547423),(1234,117570803266390011985125382),(1235,11142297321521979711530),(1236,1441214006924009504),(1237,9187568552323835166893),(1238,14206428078128464511811598),(1239,1080949679992578107),(1240,1121499123901980838),(1241,886401642377635721902182555727),(1242,108205613165563492789141574),(1243,132506654941359),(1244,1085494515534741673),(1245,10551947470165694996494),(1246,11142315338119512449038),(1247,91280762051611474205589518),(1248,544997682687893536),(1249,282280554095039643588122443794),(1250,1396182408629731366),(1251,65289927079803932852248712),(1252,175925820325936),(1253,1711434386102509621),(1254,109962371203209),(1255,118211527385238),(1256,16106790942),(1257,1288059732078305294),(1258,2629947),(1259,265743167696224287),(1260,1044962122311065775),(1261,1121523864993988761),(1262,2213825479221526577166),(1263,522467590460112928),(1264,2434171436923296868801944423374882),(1265,522467588580966432),(1266,6752269527285920596103),(1267,3514721),(1268,2892097),(1269,111829881547431942942285874),(1270,3481935),(1271,93693927983656080322551830),(1272,117270269065076169429549090),(1273,707150362641645626),(1274,3383643),(1275,2028436574840827119644608366379039),(1276,1441214007192518703),(1277,1115127104275570395223909618900013957127421958),(1278,788210208736329761),(1279,3481903),(1280,2213825487468333629454),(1281,16926990841650492131688462),(1282,463901001410535438),(1283,7969898749689559433364),(1284,1040432131183337622),(1285,3416445),(1286,1121530462063755417),(1287,14315123807345938333762),(1288,986407080079843475),(1289,824241204979908742),(1290,3383631),(1291,4169360520860974448654),(1292,3416411),(1293,12322780866295170981919),(1294,7969808679346279465096),(1295,1040432130981970062),(1296,132505983983792),(1297,131951865233441),(1298,2066251526631850164238),(1299,63779392733266),(1300,1053905541636317214),(1301,1585333595462623264),(1302,66196252509633430609363084),(1303,11807033199947459985440),(1304,972895731307700371),(1305,118211795427475),(1306,136349911810109),(1307,17594266599438),(1308,1121528812326477993),(1309,130304208887976),(1310,100617461899411),(1311,3481969),(1312,916177787583101432530488442964),(1313,94909827478753528008081455),(1314,792727553399939208),(1315,10551893420373096783894),(1316,522468138336845856),(1317,65289669010057027776749704),(1318,66527433523256),(1319,130307833036972),(1320,571983612963129055019895357466),(1321,9187564032779745624237),(1322,62129588265008),(1323,2170465435547780508135207559380998),(1324,136347294523422),(1325,11142315338119445266446),(1326,1117021357562339383),(1327,1666398390298755122),(1328,8633913992245169733770),(1329,10551929453568162258958),(1330,1085494516071604377),(1331,102815948193838),(1332,9150639005139001606187),(1333,4280058989255642660890),(1334,103915594293390),(1335,11585073225236054728730),(1336,12482723873),(1337,3416427),(1338,481918149437308975),(1339,282280555275775397087943393298),(1340,1711429987989159996),(1341,1657386792460615728),(1342,118211594215559),(1343,1121529363693281496),(1344,2028471242300489109506482273075206),(1345,916148777717380262761916383282),(1346,136351858401432),(1347,75264561576132710451806408),(1348,127005405601927),(1349,1657456619972001822),(1350,1914056233065988110),(1351,16107044897),(1352,1085469776858718266),(1353,1121529363693240532),(1354,1657386792460615727),(1355,14564253847),(1356,136905573990569),(1357,544759209186050283942687490201),(1358,62129588273200),(1359,66528171720760),(1360,2454453842597238586166346861051922),(1361,1053962164874338334),(1362,481935743771099215),(1363,6107578442),(1364,2028466290842674116885172300431366),(1365,1292566082363932698),(1366,175925618802717),(1367,11807006180546168946720),(1368,1121528813870252208),(1369,2028466291749516060052333485178886),(1370,856729469220357354223823347743),(1371,13577884630810639073310),(1372,8633913992795529773222),(1373,10551803340134145040406),(1374,190221619118106),(1375,262466865186225991416331452422),(1376,103367400792108542871592982),(1377,1657386792527913033),(1378,17594266632214),(1379,1657386792527921231),(1380,132506990280785),(1381,7453250304037310546059),(1382,1085494518957400233),(1383,1585333594590093344),(1384,6107627552),(1385,208914994790459),(1386,4169450593402606714912),(1387,16107872465),(1388,100616656593031),(1389,7785513052),(1390,6789122479188201341063),(1391,1121523315976364201),(1392,486439341250707488),(1393,52174511276858908223245567086349860904),(1394,100954161428869262558674958),(1395,1035946675981140168),(1396,1121529913314828501),(1397,75264561576132710384459929),(1398,109413756493959),(1399,1657386792527716399),(1400,62129588469840),(1401,599232499111769452597506064552),(1402,14160715850),(1403,11326598117525976858630),(1404,13208413754460270772294),(1405,1080906795482210336),(1406,1026942225639629000),(1407,100063678767134),(1408,62128581705807),(1409,13208386729564038815782),(1410,1044962122311319752),(1411,1121530463808970968),(1412,481918149437284378),(1413,1040455773166362759),(1414,842259452384034894),(1415,1338782651207984607975840436797446),(1417,132506990518448),(1418,7302553858654636807934968194465862),(1419,9187514494833447813320),(1420,1121530461929537689),(1421,11437373169657520209951),(1422,32989308665882),(1423,12322934004626561294410),(1424,1693481561117065304),(1425,1121528814205984976),(1426,100059182391311),(1427,1121529912375042229),(1428,968382784086392978),(1429,1842027227269890082),(1430,9187573055923462799573),(1431,16617114724944771795730637837180223498),(1432,1121523865061097589),(1433,9187564043217320509472),(1434,12618090910408166268950),(1435,1067467472507240590),(1436,12507189738243388162054),(1437,63140763971218915807341201539184787522),(1438,19940712114008344720112716849116217378),(1439,842269349062525062),(1440,1040449725516660871),(1441,9187564043217320501280),(1442,4026990624),(1443,8855473083357954695207),(1444,8486497689285307326664),(1445,136355683147854),(1446,64986515114354248252702858),(1447,827043686533867342118183862342),(1448,968374537145409671),(1449,14020043460559512240179),(1450,8929061902373466005673),(1451,792729753094414482),(1452,2434166482744992868098160277864488),(1453,827042477460455760500823244872),(1454,8296332496021207130562548075782162),(1455,63140682836628136580608174587552268354),(1456,277330306866150144393750110242),(1457,279807395206457740615961870370),(1458,1666430276203339874),(1459,1657386792460812368),(1460,9187564043226314358984),(1461,1504253408134668358),(1462,3691380761),(1463,136903694131257),(1464,62129588420650),(1465,62126366777376),(1466,118211594018951),(1467,1657386792460812367),(1468,2028404386284037918960722901221407),(1469,842273746773524627),(1470,26391433527334),(1471,1378133375638200343),(1472,3394610784961363705887),(1473,3288653839),(1474,1085496168560664777),(1475,1247046469598402444110914919839952431605977935049799202810015844524104),(1476,1094493471136735379),(1477,118761685434439),(1478,175925887434777),(1479,50032946708506),(1480,34458149440711615975153682),(1481,14020070494803673833564),(1482,12987624852550708854816),(1483,8929206035155875692742),(1484,409860004838113311),(1485,277331515939561726010775109666),(1486,1085494518957547718),(1487,1085494518957662409),(1488,757653760568581784290281644055),(1489,1121523315976626377),(1490,13208332681419164295238),(1491,132506990485703),(1492,1711431637256331309),(1493,968389381894381703),(1494,175933739171872),(1495,1288112508703596558),(1496,972895730301067417),(1497,544997681010171936),(1498,856711332602670283501880361034),(1499,1121499123901980711),(1500,62126433886240),(1501,1630361895557636173),(1502,828762946549137542),(1503,1121530462130856089),(1504,517946946456313882),(1505,32989040082969),(1506,127008761258150),(1507,8043600154838469697559),(1508,1121521666105204940),(1509,1040450275608289415),(1510,3758489632),(1511,6936682921528952782988),(1512,544997684231733304),(1513,1630431714076123171),(1514,136354006221005),(1515,9150675063618673508408),(1516,63779258589276),(1517,202317723664461),(1518,8929264583050610270409),(1519,1085496168560591049),(1520,118761684885527),(1521,1026942225773822109),(1522,8117414164280441520276),(1523,544997684231733327),(1524,13651113095329265180691),(1525,86446239720617418101612566),(1526,297137346941367964621597106216),(1527,134706416484541),(1528,6862891382802493988886),(1529,175925820260384),(1530,86446239720557494717898774),(1531,8929061901822569136274),(1532,1035946675981058131),(1533,136901546647641),(1534,12415631392),(1535,119859250315291),(1536,1117020815256895700),(1537,136905574121529),(1538,12618090908207934595091),(1539,136905372631213),(1540,9187568546825404866761),(1541,1044962122311344342),(1542,1121521666105114777),(1543,981868287690743863),(1544,1121529364297220297),(1545,13355924648406880313355),(1546,175925820325920),(1547,1089990971155439762),(1548,62128313196576),(1549,6107562016),(1550,1121523315305160857),(1551,100067437764751),(1552,544997683224838176),(1553,3506207),(1554,1585329197416046624),(1555,409860003831472150),(1556,71334740861516985543000203),(1557,1121528813870399686),(1558,134706416558269),(1559,4462645152685717694410785045962888),(1560,981886983751221391),(1561,299616854756740847033538379810),(1562,119852136398878),(1563,972895730300936330),(1564,2150183023526277184971203076702218),(1565,282280555386464868729455443986),(1566,8928908745346888106063),(1567,123615100291544634567647238),(1568,175929981050912),(1569,1711543786435682336),(1570,14315123789751940145186),(1571,122407096840658888262115334),(1572,1441184319908610073),(1573,14905419600110645796898),(1574,75263491412736369298186390),(1575,481935193209561117),(1576,132502896590990),(1577,262466865186225991416331493382),(1578,990895282450432033),(1579,1085496716772638891),(1580,34155401386895302713409567),(1581,8117414157133615882380),(1582,136351656124446),(1583,131953609809974),(1584,1040428282691272873),(1585,1085468127255666827),(1586,13651113095330338922551),(1587,9150670557827942441133),(1588,96768432914478),(1589,98416425255046),(1590,1117024661197946937),(1591,1035946125889290374),(1592,123616834470147793982201890),(1593,8782530966338077492384473463119886),(1594,96768164479022),(1595,1040432681274695830),(1596,788210208669253766),(1597,8523413684433464967302),(1598,55616491367525793297227865),(1599,599232499111764944048062873734),(1600,1441218405171912736),(1601,2089335797133173826439968242941962),(1602,96723216136065094663987232),(1603,63779392602162),(1604,891425033308082321392344514600),(1605,11437499272096421175334),(1606,29922832695026112912244742),(1607,1085494517749383337),(1608,6369444173129812637842476311650351),(1609,118207567044679),(1610,9150666051479267565703),(1611,1693419988063158328),(1612,1878064273109434418),(1613,1121528813870399654),(1614,1414162722278776874),(1615,13651113095330943262770),(1616,12322888959833724805134),(1617,34760565381070958293868591),(1618,8929061901823173116039),(1619,9187568552323835429075),(1620,1080966175620202523),(1621,10551681742394047447047),(1622,8117288054694580748427),(1623,163425616307353245215308726278),(1624,1089970077414260850),(1625,3246987262537337356302),(1626,8412526042313250930856),(1627,98967590600734),(1628,56826413423925238221193362),(1629,7932928700348475007112),(1630,1085496168627437740),(1631,1040455773099180166),(1632,564565645203929936007949082760),(1633,127008760971335),(1634,995415378779332754),(1635,65894427117316265315844242),(1636,15052993573043099418649),(1637,1117012564556595289),(1638,12322906976431257542726),(1639,1094501167717859475),(1640,14631010397),(1641,131956025327646),(1642,8929174493463661822102),(1643,56826413423925238221193367),(1644,8634112154473641828406),(1645,132502896590987),(1646,102816149790859),(1647,131948911910927),(1648,8043618185727237677083),(1649,1040455770549117063),(1650,59487983428382150590640564383324520527),(1651,96217066496030),(1652,127558852501670),(1653,96768768532615),(1654,9187577558973266985127),(1655,75264561576132708304060583),(1656,6789226075725338370219),(1657,128106460790951),(1658,1053944579802652841),(1659,1277985),(1660,132503232192542),(1661,64987511238522682488291475),(1662,1121528814205984944),(1663,481935193277063182),(1664,3357573164581626568718),(1665,1040432681274703918),(1666,11806956639300933353504),(1667,12765628834750780792858),(1668,132506453704913),(1669,73148498570862451714842824),(1670,131957033476281),(1671,13355929156955920621615),(1672,14630494238),(1673,1121523315976298665),(1674,936826797214990385),(1675,1121515066753458342),(1676,39216688545572550453213186462837874828),(1677,8929264580848835207334),(1678,1089933785140813839),(1679,83571004612638),(1680,126449676247070),(1681,968375087236817043),(1682,1855545174051389472),(1683,1049465171511795922),(1684,1053959970750283865),(1685,1089954680358510679),(1686,96768768655499),(1687,119857236893723),(1688,133053457252442),(1689,15771516958),(1691,74962256293718159898493070),(1692,1121528814071316649),(1693,65288783476248604570755208),(1694,133048558297169),(1695,66496823744058005826723980),(1696,12618036865563303231567),(1697,119311374590104),(1698,8744810635517526139046),(1699,74962293200719305290121384),(1700,96768767614991),(1701,1085496164869308521),(1702,103916131229846),(1703,12322785372643577421855),(1704,16175112368),(1705,8117490733720645378202),(1706,52174511276858605917990173586556796968),(1707,4169446096401324277792),(1708,239463390782703347343532781840636591166970466146730016),(1709,75264635363083714307678358),(1710,1585317101915709472),(1711,9150666051479267508390),(1712,297137347494716228791800496162),(1713,247606446115881703097323814922),(1714,1053967119656853683),(1715,8707705472689995358365),(1716,9150639029324163661929),(1717,8412526041763293757582),(1718,13577884630811243511856),(1719,13355924648408021327914),(1720,2957639),(1721,968375087236792473),(1722,8597025012095827361942),(1723,124806650757288),(1724,8412557571359201657000),(1725,1026919682631073959),(1726,134706416476340),(1727,1080966170586767418),(1728,10551929466763308425241),(1729,1116992770998689846),(1731,1012654900665982928595003260938),(1732,616567288136468207895427080342),(1733,9187523502031762817175),(1734,6899906541816393212058),(1735,68915671629080378624761991),(1736,1089968428347703408),(1737,85222285762590),(1738,129204361732238),(1739,129204361674891),(1740,123323420558928413895180320),(1741,71636972226331059042861204),(1742,555403967310871487877817905129404194209832),(1743,968374535332282392),(1744,132502896558222),(1745,72846414752939236207714471),(1746,968375087236792467),(1747,1040432681274720431),(1748,66528171753532),(1749,10551803340134145040398),(1750,7651278878),(1751,1012654900665982928595003195398),(1752,1121529363692978356),(1753,511804786775567017320404041085301027045410),(1754,11437499272096421175318),(1755,409871001766641678),(1756,16241279009),(1757,1026919682631098536),(1758,98967590600782),(1759,1035927975088218151),(1760,828762948898177171),(1761,968376736571383955),(1762,8486484121854260568154),(1763,117657945956491),(1764,6862873409089941487648),(1765,70729023428980979902242951),(1766,960756330244685100811729256480),(1767,34155401386880458299793430),(1768,6174670880),(1769,1035926881885814886),(1770,7969898764532966408340),(1771,11437373169657520111647),(1772,3367548648892260790728930442054176270729756678),(1773,1441214007192444960),(1774,11437373171306787553299),(1775,1585333595462557769),(1776,968367938397724810),(1777,1121498024188764299),(1778,428),(1779,65894279435249244284600468),(1780,36272091640008663909163026),(1781,52174349017582079009859655311515041832),(1782,136349642858526),(1783,98967926202398),(1784,413),(1785,1121523313090437255),(1786,14362001441),(1787,1824012830908153922),(1788,5050916747929369045411188029202582),(1789,639009),(1790,8377647825138995449960361045000223),(1791,2434178864865948503446680240529442),(1792,1121528813870252205),(1793,432),(1794,321),(1795,15435874337),(1796,16309264599),(1797,1121523314298642585),(1798,1837523629790265410),(1799,3568255355678995814374085643310471410817900550),(1800,1121528812863561843),(1801,8892253978219376779400),(1802,7674638264415596781703),(1803,6863017558368784269427),(1804,7870322672225898957079418149060642),(1805,1010267275345448851108805279782),(1806,747804643539490373091471999016),(1807,10847144907794660253719),(1808,1630361895557537869),(1809,1612345298024603689),(1810,1121528813870227632),(1811,940945655496914586780666634288),(1812,80273610948641),(1813,411078048925814595148352666896638757109794),(1814,1094492921246458006),(1815,129204428857483),(1816,1914089222441812010),(1817,435613606766261183427440589614005900083232),(1818,3959816224),(1819,2434136767347830231678982132613144),(1820,1121528814138876077),(1821,12470512453119216607250),(1822,117570471193471488694116358),(1823,1121530463808970936),(1824,3959832618),(1825,297137347494716231541116469282),(1826,130872972157180921396854798),(1827,75264524655624065786445995),(1828,4026990623),(1829,8634112156672665083962),(1830,11476099122),(1831,91277847448039477437923375),(1832,66526628208720),(1833,117570471175457090184601610),(1834,3357667741823068790806),(1835,12765664863547799822362),(1836,2292159898610926742703633380810786),(1837,10884029392041627942946),(1838,96768768688143),(1839,66498926925102680015872140),(1840,15053083657681976754216),(1841,6107578394),(1842,891425031574052344718489354278),(1843,1121528814138876109),(1844,4624936612328584705021965742735496),(1845,1657386792460812336),(1846,11585037196439035723823),(1848,381),(1849,208914994651196),(1850,122406174417886809864421391),(1851,343),(1852,842273747645841542),(1853,15975272211790069809183),(1854,4462667441651053942844626727805068),(1855,487304290122605574901487157182466651111458),(1856,414374601326583835),(1857,66526561099856),(1858,74962256293718160435437736),(1859,4560929806862309745321056384879668932037148706),(1860,1040432681274704047),(1861,103916131229862),(1862,86441553765684210439553055),(1863,2028404384168196360188290884845583),(1864,4237642503471852493875556038549682849250222114),(1865,1116992773615460380),(1866,282270278373146871828672757766),(1867,136354072559709),(1868,66526292607008),(1869,1825580289944514897476308764278790),(1870,1116958681439920143),(1871,75264229273503114548084790),(1872,1089990964242219040),(1874,5903665253400881897533),(1875,66497856824778177679360139),(1876,104576326557677776622018591),(1877,14955417426364607916704153666395979791),(1878,1121528813870096557),(1879,62129386946608),(1880,9150666050919712808993),(1881,55315034689386229911437448),(1882,69521204589650608743833750),(1883,8892172917275381571719),(1884,100617059377294),(1885,1040455772025577647),(1886,517964540790104090),(1887,68916815309192502525001883),(1888,15827824379233628250182),(1889,12765664862997775466522),(1890,9150638968851158327395),(1891,8855419025868774957083),(1892,62128581468192),(1893,9187505471138766872729),(1894,8855274888140710928435),(1895,15827788350986566361114),(1896,8929264565456276480169),(1897,1414190210337841178),(1898,9187577559522083528914),(1899,206716307021912),(1900,8633913992245169700879),(1901,16616688715104353277841031299877453839),(1902,1121528813870317752),(1903,8043744286519219970071),(1904,193528609857568),(1905,517976086736068650),(1906,47834259308566),(1907,1044962122311319761),(1908,792721504743784529),(1909,30226576909058900492615714),(1910,369),(1911,62128581632032),(1912,8117490718327281238164),(1913,66196547657538609962229900),(1914,977347647177023567),(1915,8929061901823173140615),(1916,65288783476248604570755222),(1923,1121529912375025817),(1924,1693419987324821559),(1925,13208332681419566997542),(1927,851283145185796126),(1928,131957099700302),(1931,136351656296505),(1934,111829881506892948957519927),(1936,594245071879327059109264850984),(1937,1085496168627544240),(1938,128657491050589),(1941,1666398390298886194),(1942,108203104088588605979025455),(1946,8855491099955487432747),(1947,102258474082319),(1950,1245217),(1952,981883686357368922),(1957,10469744718),(1958,131951865233501),(1961,8929075414271926919334),(1962,14020606488578863251516),(1964,1414162721943052317),(1966,66800715464475091397607563),(1974,1103514962096447634),(1981,1040455771018895529),(1982,1080981568514555993),(1987,1117024663345430617),(1992,66528171745340),(1993,7674638251770004988040),(1995,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b7c0f882fd0655 0xacc558876f129e 0x11ac23682af0562 0x257428785130dc2) (w 0x20446e88b6d168a 0x240c4518c3d0dd2 0xd3426989591286 0x245441b81b11182)) (q (w 0x25be22089330a92 0x9ac4778bb70455 0x1d5c6928d59072a 0x37c41a2835313fe) (w 0xadc2698bb91026 0x23044a189031146 0x2574289850f0362 0x2cac664450f8a2a))) (q (q (w 0x2e3415981b102fa 0x240c4518345077a 0x279c0d888c11286 0x2c466f887571bca) (w 0x9ac4778bb70529 0x1dba14ac8c1072a 0x1ba44c9854508e2 0x37944f38d5d1992)) (q (w 0xac414a897096db 0xa5640989ff1182 0x228c36f83530ef1 0x250c5b68df10eae) (w 0x357458882951206 0x25744998de513ce 0x236448a8633187a 0x20dc0d8844112de)))) (q (q (q (w 0xacc1ab8bcc852b 0x3064695850e8883 0x2454220829512b2 0x6c4460896f11b2) (w 0x2cc29d41b1906e 0x34746394295958a 0x240c45182b71c06 0x143e6dc88c11286)) (q (w 0x37943d3814d0529 0x1de61c88b44852b 0xd8c11c80dd1801 0x3acc0378cb113ca) (w 0x6cc01c802b0152 0x6cc73e42398362 0x1e5411c80a692df 0x6c40d980d1025e))) (q (q (w 0x1db425a83d68473 0xd540998c4b007e 0x61c1c88e49068a 0x12844b780670472) (w 0x25fc606892512ba 0x15ec07189451536 0x380c4818c73055e 0x66409f89431146)) (q (w 0x6cc38588c1010a 0x11c4236846b0362 0x161c2a189151326 0x8e66dc8de513ce) (w 0x4dc0c383450ef1 0x1bc0208cb08943 0x29c05483d7005a 0x6cc4a280391c26))))) (q (q (q (q (w 0x32c431584588ef3 0x17401f803d07ae 0x1e5403380a50152 0x34406e80db0ef2) (w 0x11ac2a182390942 0x25644a289930b0e 0x15ec07189e70a1e 0x380c4818c73055e)) (q (w 0x66409f89431146 0x36e44608915010a 0x6c40d98de50e16 0xa240c0806c8473) (w 0xfc01e83d71962 0x294054805b00ba 0x34243bc879500ce 0x251406880dd01b6))) (q (q (w 0x12d43b741818366 0xe442368b2b1bce 0x2f8c5a28dd11d02 0x4dc25083450a86) (w 0x8e427e8181140e 0x25640d889450366 0xabc2bd80e30a1e 0x380c4818c730566)) (q (w 0x66409f89431146 0x36e44608915010a 0x23ba0c0cde50e16 0x36ac0d8c9330d76) (w 0x6640c08857028e 0x37943858915010a 0x2d620c0cdb91182 0x8e611284010d2e)))) (q (q (q (w 0xeea0c0c18110ed 0x309423a86410d8a 0x314466e8959055e 0x1d5c3d687db00ee) (w 0x36e448a8df1146e 0x60412c887701c6 0xe3c1c883ba8513 0xab4157802f18d6)) (q (w 0x1d5c09f80770552 0x6046f88ac5146e 0x2acc61d402f81c6 0x24540408d5d154a) (w 0x263c568854907fa 0x25544a188a31266 0x28dc0238df10f5a 0x2ac35d8db9158a))) (q (q (w 0x21dc07182890f2a 0x24546128d908943 0x37c43d68db90302 0x11c41ee8ccc8a1f) (w 0x1ef408b8a0f03ca 0x151429989150da2 0x24cc0a68547188e 0x25544a189031146)) (q (w 0x11c35d8de50f12 0x33ac5628a370a1e 0x38c0c084a1002a 0x21dc144802f0476) (w 0x21da017c6b91b72 0x3a2446c4289946e 0x2d141578345069e 0x23bc1cc81811c6a)))))) (q (q (q (q (q (w 0x38c0cd88768943 0xb8c03d8af68a1f 0x2e0c195891505fa 0x2b140cc80f501de) (w 0x1d144d189031146 0x54469842e39c06 0x1a5e1b989031d2a 0x1e523bcc475111d)) (q (w 0x22c2460c15f02c6 0xd9c19e496f8732 0x123407883e2931f 0x1236270846687c7) (w 0x22ca4f2cd3d12b1 0x2ace4c98a3708be 0x123660c84750919 0x282257bc2c70301))) (q (q (w 0x36e460d4b118616 0x2e366d78cc896b3 0x2cac0bc83051689 0x10047068bb7917e) (w 0x240c6e889931803 0x1f6c53d8af10446 0x250c6dc89551be2 0x2d6449986b71146)) (q (w 0x36e435c8aae94f7 0x1adc4994aaf869e 0x2d666dc8dd10a92 0x22a61dc5e31c8d) (w 0x24943788c3f07c2 0xfe400e8c371c1a 0x19242e685b907b2 0x240c451827d04a6)))) (q (q (q (w 0x79c27e828b1286 0x8ec4b780470556 0x1aec47780770552 0x22e2a489330302) (w 0x38d45d4821f1aa9 0xc841fc87ed182a 0x173417c82130b72 0x22c65e8cb11b96)) (q (w 0x8ec0f38c3b129e 0x240c03b82a90556 0x1ffc3ab87c11286 0x2554407874d1be2) (w 0x34e435d88ef0d1e 0x264c25e855716b2 0x29ec4ac81811022 0x36e46e885491266))) (q (q (w 0x87c1398d548117 0x305471a86710d92 0xc841b086ab0732 0x9940038d2d0426) (w 0x36e40c089431962 0x1d346f887ff0eae 0x1bc611d88ef101e 0x30dc49284e10511)) (q (w 0x36e40f385b907b2 0x26427e88110f82 0x193432481890b9a 0x9f413c825304f6) (w 0x8ec4b7813f0de2 0x1aec477854309fa 0x223c42b8b591a72 0x29ec4ac81811326))))) (q (q (q (q (w 0x36e46e885491266 0x38ca045c94f0116 0x19c45d486c90bfe 0x8e410f86ab0b6e) (w 0xe6460a8e35068a 0xa940bd81e70642 0x250c481894f0116 0x37c43ff87570f82)) (q (w 0x255427e880f0e9a 0x2d6469c86bb11de 0x20444c984bd0aae 0x24cc53d89590302) (w 0x22e6dc8dd10a92 0x3c8c65e84d71b35 0x33f458383d71182 0x22c7128ce30bc6))) (q (q (w 0x150c27e89451822 0x60453d89591326 0x223c42b8b590b26 0x36e46e885491266) (w 0x36e435d84a08117 0x9ee59581308133 0x2f408486bb1949 0x30545d0832a8513)) (q (w 0x9ec1a7881903da 0x36e44a188a31882 0x37c43ab88110dc2 0x2644a7828911b2) (w 0x37dc706873d10ee 0x14542888925106e 0x24cc045895d0a0a 0x6044a189030a92)))) (q (q (q (w 0x22e6dc8dd11326 0x2664b885591799 0x31dc1a080330179 0x2fcc0d8428989f2) (w 0x374404582af0a92 0x22e6f887571b72 0x2cec30b86b912a9 0x250c48189591a4a)) (q (w 0x1d5c5f988ef0ffe 0x15f41fe8db91be2 0x185456d41b18116 0x2bdc355864d0ce2) (w 0x36e45e6834508d6 0x6c4045857d09fa 0xa2446c41b18d1e 0x257428282cd124a))) (q (q (w 0xd140c084fd0362 0x2fcc477802f179a 0xbe6dc8df10eae 0x23bc0178ad11a61) (w 0x36e46f8875717e6 0x6c622d8914805f 0x13ec27e84a51d41 0x21dc51b80e309f2)) (q (w 0x604046808f0f2a 0x18244aa42899b72 0xa24154823b18ae 0x6c41f0845f124a) (w 0x253c40987d107b2 0x60432686151562 0x2454235802f055e 0x1ccc6ce42898116))))))) (q (q (q (q (q (q (w 0x323436886dd04de 0x66451b804f003e 0xbe43ca88770156 0xaac2348a3b011e) (w 0x85c5c182a51a5a 0xa242dc85b503ce 0x193c4a785cd122a 0x228c51c8ab10c9a)) (q (w 0x36e414589431206 0x37c43ff88110f82 0x3794385881313da 0xbc157808b08d6) (w 0x107c74d42898302 0x3d44aa8aad182a 0x240c4518aaf069e 0x2dea154c04f1b72))) (q (q (w 0x2f425085598412 0x28dc28782a911b2 0x21dc23480ab0332 0x23404789150f2a) (w 0x37c43ab8db90302 0x3794385881313da 0xaa603b828912ba 0x143e10382090179)) (q (w 0x21dc07a869705c5 0x30541dc832f11de 0x143c46c834f138a 0x1b8415482ab03ce) (w 0x31040c082af1022 0xa244ae8df10eae 0x32ba154cdb9005e 0x1a5c30481990092)))) (q (q (q (w 0xcbc07a80ef0d82 0x85c43b869b138a 0x23bc13787350446 0xd3c4aa8c150772) (w 0x250c48188a3155e 0x1b844bd81810516 0x1c2c40987d11022 0x1d5c6dc8c411bca)) (q (w 0x2dec25042e39be2 0x1e5405e8c3d0202 0x34b4155808f122a 0x6c417188d90a1e) (w 0x18cc144895d0552 0xabc0458db90302 0xbe04589e5005e 0x2b145a283770e85))) (q (q (w 0x2a241f884d48117 0x7540808a848303 0xba42fa41b184ca 0x672144cda71d12) (w 0x3ab41d5419d82a6 0xb8e359802e8553 0x369a250c67302f1 0x1ec466644d5859e)) (q (w 0x1a5e1a28e888c13 0x1ace1cc872f1829 0x36a45e08531190d 0x14e2360c67305b2) (w 0x198a378c95f0b02 0x151c507472f816a 0x185405645478a8a 0x206616c8e408f2b))))) (q (q (q (q (w 0x235a41bc24516f1 0xba076c83501da 0x1f1473248578d6a 0x19a633484f690ef) (w 0xdf2451c5cd1605 0x2140ce48c19312 0x255c67f8934833b 0x2a9435f8a2691b3)) (q (w 0x107c40987d10c0a 0x1da45d286088d7f 0x92c657872507ca 0x20443e0841f022e) (w 0x23bc0268abc91df 0x187c35f84910912 0x1e9c3e886050c3a 0x107c6f28813022e))) (q (q (w 0x255c35d858f126a 0x254435a802f0d72 0xa2c1b98947120a 0x23c1e346b5922e) (w 0x2a9425b86e8878f 0x5443688547141e 0x1c2c23481990042 0x28dc238846d13da)) (q (w 0x1dc46c88131bca 0x21e44538947120a 0x255c35d8935083e 0xf1c05589170d72) (w 0x333c01743c784e2 0x26bc511897091b3 0x1ffc5a9490391da 0x24566f88b1d0faa)))) (q (q (q (w 0x11cc32183b51499 0x11ce6f887db0bb2 0xd541ac8b631c4d 0x24963b788bf076e) (w 0x237a383c0850e0d 0x24ce38389091732 0x254a4a1c9c910c5 0x2e6a285c8750a16)) (q (w 0x35a44a9494584e6 0x122c3398a26929f 0x54c1cc837e92ab 0x544210853a92b3) (w 0xf8e0a683e28843 0x87c16c83471bd5 0x25be0468aca92bb 0xba3dac1a30f69))) (q (q (w 0x347c43c46b18d62 0xbde32982f693cb 0xba174c2e9005d 0x19bc01746858d0a) (w 0x16562ca802e8cdf 0x1a2a344c6530d11 0x194c2c9468b8ca6 0x19ae335802e8b27)) (q (w 0xbd2332c665005d 0x194c25842f58ca6 0x126e24d802e8963 0x12ba255c6530955) (w 0x129c01744af8ca6 0x1af632986bc894f 0xba179c65305e5 0xbc401746838d06)))))) (q (q (q (q (q (w 0x1666329859885e3 0x2e5a53dc6531525 0x2cb40174a858ca6 0x2abe3298bdc9527) (w 0xba20ec6530839 0x2c9c0174acb9712 0x2c9e3298c0895ef 0x2fda596c65318fd)) (q (w 0x194c5434b538ca6 0x2d663298bee950f 0x30b253fc65314fd 0x194c6774b638ca6) (w 0x25f64be802e96f3 0xba389c6530e25 0x194c5eb49a19342 0x2bce3298af296f7))) (q (q (w 0x26125c4c6531ea5 0x194c76849858ca6 0x2d563298b54972f 0x3352259c6530965) (w 0x194c2624ba18ca6 0x1a463298690898b 0x2d2a092c125005d 0x194c6534b4b8ca6)) (q (w 0x26ae32989aa974b 0x2baa5ebc6531b11 0x194c6854aeb8ca6 0x2fbe3298d1a97bb) (w 0x20aa5fbc6531af9 0x1b4c017482b8ca6 0xdb61b6802e8da7 0x482604c6531b61)))) (q (q (q (w 0x194c54141218ca6 0x30463298c169507 0xba276c4ed005d 0x194c1144c179c12) (w 0x246e329891a8453 0x3bda616c6531949 0x1f8c0174c3d8ca6 0x3146716802e8fc7)) (q (w 0x115262bc6531ed9 0x2ba401744558ca6 0xa26144802e8ca7 0x23b2017cf07005d) (w 0x149c6ea49af935e 0x28b60d98a2c8a4f 0x201408485230cd1 0x3792334c367141a))) (q (q (w 0x1a6a574c5511d9e 0x127453d4c7f9a96 0x13f43564ca589ee 0xb0c15f800e994f) (w 0x333e23585889963 0x38c266ac05f1d4d 0x2444675c8130b1e 0x37143034cef921e)) (q (w 0x33fe40987d10076 0x33fa685c60f0d79 0x1b2267fc23b0c2a 0x392c72083990cae) (w 0x204c3ff87d10c0e 0x185467f86bb1be2 0x183c677860f0476 0x2b9a32bc6150476))))) (q (q (q (q (w 0x152408d4cff97ba 0x347635d892f1a37 0x13f456885230ac5 0x185468e895719fe) (w 0xf3c32b86bb125e 0x183c13e8a4f07aa 0x19c476586aa9a3b 0x3c942828adb12ae)) (q (w 0x248440a84fd1a52 0x16ac35d892f1a3a 0x185411d8cef04fa 0x347630786571296) (w 0x293c2a083d5095d 0x3413e860f0c62 0x99468584af80be 0x2b4a685c60f04fa))) (q (q (w 0x37c43ff86150ce6 0x183c32b8d1d11d6 0x21cc0408caa95a7 0x201436e88330ac6) (w 0xb742a988d508c6 0x390405682cf05b2 0x24ec2968a4f0872 0x994022889b11fe)) (q (w 0x37943c4870b04fa 0x252c68e8d0b11d6 0x184430a823b19de 0x183c32b8ad312ae) (w 0x158e3078d1d0d7a 0x28ec3228d171d09 0x1a441558b5309de 0x164c10489d91d76)))) (q (q (q (w 0x9f4130805b001a 0x35c0c544ef8c1e 0x326c14e8c3a81af 0x23c440c88da8caf) (w 0x8841cc8126900b 0x20666d185c4824f 0x201433981270e21 0x13bc32b88190b9a)) (q (w 0x185435e862f095e 0x158c2c986110476 0x49e307827d04c2 0x12be6a286450b89) (w 0x13be46f803b11c5 0x1b32308c03b1191 0x37c43ff811b146a 0x1aec013871199a2))) (q (q (w 0x31ec2e285e70c8a 0x164c30a881f041e 0x16c02a80070ac6 0x18bc527844f04b2) (w 0x83e13e860f024e 0xd7c6b98b690e21 0xf3c1c486bb0c2a 0x83c5668a3b149e)) (q (w 0x49c31785630b26 0x282388c27d0c1e 0x164c5668043036a 0x113c02d80550e22) (w 0x18bc52783cf041e 0x183c2b1800704fa 0x79c68a8b7c836b 0xc54021833b0632)))))))) (q (q (q (q (q (q (q (w 0x28ec0da818b01b6 0xf3c227820f159a 0x9643188a4f0c5e 0x16c09383870712) (w 0x8ec003805f00aa 0x158c307859304fa 0x2d2c55a8a5880ab 0x1e9c6688adb0236)) (q (w 0x195c35d86151bca 0x191467181c301ae 0x98c40c85e71476 0x115c31785630b26) (w 0xe341c38631149e 0x9f4307805504ca 0x35e01d893480ab 0x2122093c4ef11d5))) (q (q (w 0x6862a881a10076 0x1b3440487611331 0xc5466a84a90342 0x33d451d83130c62) (w 0x215c13e826504c2 0x185411d860f00aa 0xe7c69788b08343 0x33540d088e3109a)) (q (w 0x33d451d8313062a 0x99431882610476 0x215c171827d0c1e 0xba467841a180aa) (w 0x318c1448a3b1a8e 0x215c13082650b56 0x6d613e860f0c5e 0x2724107c2af0459)))) (q (q (q (w 0x13e40e6422d91c6 0xcbc28084fd01c6 0x79c67987bd0d3e 0x206425781e50b9a) (w 0x181c2c6822d0b5e 0x1d5c3f987450fa2 0x23346f88e031026 0x185447b8929125e)) (q (w 0x10e431782610476 0xb8c307827d149e 0x1540d081b510ae 0x98e30888d4845b) (w 0xb3c0718cc70cdd 0x13f4131832b065e 0x1a6c34f87450ce2 0x16fc00682e31c06))) (q (q (w 0x191469681e719e6 0x98411d86150b9a 0xf5442b82650c5e 0x6d4307827d149e) (w 0x1fcc11680550342 0x49e4e481268343 0x1d5c0d08cbd055e 0x215c171823b0c2a)) (q (w 0x15413e860f0c5e 0x83c09341a19be2 0x18540d08e030ec2 0x183c31782610476) (w 0x15442b82e304fa 0x18541a782628343 0xd140da860f0476 0x2332107c0550342))))) (q (q (q (q (w 0xd140da820f069e 0x68602a82e30342 0x68448b80d712ad 0xb8c307823b0c2a) (w 0x165c27640d780aa 0x49a0dac6d30343 0x38fc15783451c0a 0x28e451d86851876)) (q (w 0x35c527844f04c2 0x215c171827d0c5e 0x185411d860f00aa 0x19146018126841f) (w 0x380c6a28761055e 0x8ec30a820f0426 0x6d43428265000e 0x215c1308a391476))) (q (q (w 0x18bc06b8a4f089e 0x183c02a82e304fa 0x316c0b8818880ab 0x1904264863e81af) (w 0x83e5d084f6824f 0x237a116c4791cb1 0x1d0a130c8ed1832 0x235c1a6826385b2)) (q (w 0x3064464427d906a 0x14602888428713 0x210c02881a310c1 0xe7e73b8b3480a3) (w 0x5440cc804b1d85 0x1ba41fb85470da2 0xe7c07880f71326 0x115e6f287a70e16)))) (q (q (q (w 0x2b42264c12f0141 0x233443084fd0352 0x9cc36f44ed8d76 0xe6471a8e0d0d92) (w 0x233c1aa83590d26 0x236c46288c710fe 0x13f43748df10ffe 0x19cc34c44ef87fe)) (q (w 0x236c4628c1509de 0x13f46f887f30eae 0x37c43d681a91306 0x13be276886109fa) (w 0xdba280c27f0755 0xe645a245638626 0x16fe46281770b2f 0x2e722f3cba71509))) (q (q (w 0xacc73f460f974e 0x764128817a8c23 0x1a6c3ad83b88c63 0x387c1954645869e) (w 0x1bc054466f865a 0x14145e846938592 0x1c461a28c148d3f 0xffc3b687c90435)) (q (w 0x10fc2a9897b0d32 0x360c37488111326 0x233c2d7881f11b6 0x235c27e8177118e) (w 0x5dc2b7475b8b26 0x1b94465456f89fa 0x13f401486e591a6 0x20661a28bcc900b)))))) (q (q (q (q (q (w 0x2ac471f884d855e 0x15bc1eb84cf100a 0x235c4688c0d1792 0x5dc4c988c908ea) (w 0x110477544cf89fa 0x26dc15788ab0776 0x231c43f88cf1562 0x1b946f8875702ee)) (q (w 0x11d423888d7099e 0x264c374856f1192 0x2f2401484fd02ee 0x133e4688c0d1046) (w 0x121e24384c3144d 0x1f2410d8eeb0941 0x1a641ff82250eda 0x233c2a98d83153e))) (q (q (w 0x10fc27e88c710fe 0x2b4446644c391b6 0x133e26784ee8adf 0x1e4c520858f0985) (w 0x25ec34c83ff079a 0x10e4467899311b6 0x154c40887e9118e 0x13f45688d830dd2)) (q (w 0x133c5ea84db02ee 0x130e35b88d487ff 0x5dc1c443ff87fe 0x1d6c66c46e589fa) (w 0x13f456888cd0d6e 0x234a402c6e502ee 0x1a3c46a875b170e 0x20443f487c109de)))) (q (q (q (w 0x1f24402880f14e6 0x11c41e687931bee 0x264c56886e51192 0x13f43748553119e) (w 0x231c267843902ee 0x10b43138458879b 0x1b9446b8071079a 0x264c466854308d6)) (q (w 0x5dc27e8ad10dd2 0x38921e6c4cf00a2 0x11d446b842d858e 0x58c44044ef9192) (w 0x2a6c70a86e582be 0x306446b82c70366 0x264c23586e90a86 0x14446484fd02ee))) (q (q (w 0xf541e7852b079a 0x2694761452b899e 0xfdc01080f1141e 0xe7c1c5854502a6) (w 0x286429588cd035a 0x204440789930f36 0x233c27e80290dd2 0x10e40bb88c710fe)) (q (w 0x13b44628861099e 0xe2c03d88c8835b 0x2db4044439f82ee 0x39c072839f0dba) (w 0x21fc467838b184e 0x148c4118177118e 0x218427688c5035a 0x28a1cfc3cd0516))))) (q (q (q (q (w 0x301c13282a7139a 0x1c404786b7058e 0x1c4648c1911ae 0x264c23583d5079e) (w 0x84c45242a782ee 0x84e51c86b7058e 0x84c1c4c38911ad 0x11ac27782a702ee)) (q (w 0x148c1cf88cd1326 0x1440bb84fd035a 0xffc27683cd099e 0x1460bb84fd0ade) (w 0xe220d6c30d05e5 0xda4377421382ee 0xe262818aa8854f 0xe7e2948e2507ad))) (q (q (w 0xee21e6c0e31c89 0x122c64343ff869e 0x380c3b083b6899f 0x16443b5862489db) (w 0x2da44008e1089df 0x3af43618c868a53 0x14ae16c848b1782 0x306a2b7ce7114f1)) (q (w 0x16a4323846b0946 0x16ae35d892b0b56 0x354415784a31c69 0x30822d5c5ab11ce) (w 0x30b2323c34f0a0a 0x1d6e0a486c3821a 0x38323b5c22d1ba1 0x167430b8bb71586)))) (q (q (q (w 0x250415d88fb112a 0x1adc49e48018b56 0x2fcc2a4892b1002 0x16ac4a088e71d92) (w 0x37c43ab87db0946 0x78c0f081dd1ba6 0xc642518b729003 0x201647385ab1282)) (q (w 0xcac1a286a91291 0x7742d68e030e8a 0x17140f381e303c2 0xb6446885a70b52) (w 0x169c40289d911a2 0x169e40088e70b52 0x15bc2a482e31255 0x239c1cc85ab1282))) (q (q (w 0x1ac449e45a98b4e 0x2f5a2d3c5a70b52 0x16a608483670a46 0x30945bb82bb1801) (w 0x22542ce8a551832 0x25046f887db11f6 0x279c251890d0b56 0x78c0ee8cb71846)) (q (w 0x169c35c893d03c2 0x78626988ec83bb 0x15e02b80610309 0x33da030c1b31959) (w 0x134a02bc19f00ae 0x297a0f1c87518ba 0x12c409244a385b2 0x1ac7ae81888b3b))))))) (q (q (q (q (q (q (w 0x16ae2f789da8b4f 0x16b61ea855f0b39 0x25fa1ebc1dd07ad 0x7744ce480183ba) (w 0x460ee8010900b 0x2a007c1dd001d 0x7745e4400b83ba 0x22060ee89669047)) (q (w 0x303244ac1dd17c5 0x77444348a583ba 0x22ae0ee8afc910f 0x35e2468c1dd1969) (w 0x7746c748e783ba 0x101e0ee840691f7 0x36ea486c1dd1d7d 0x7742a5492b83ba))) (q (q (w 0x24f60ee8eca8a97 0x39a24a0c1dd1a11 0x7746b5494983ba 0x1c360ee870c92cf) (w 0x104a13bc1dd04ed 0x7746bd441383ba 0x17d60ee85f492f7 0x20f2114c1dd0451)) (q (w 0x774144483d83ba 0x25fe0ee8cb08513 0xe7a4c1c1dd1981 0x36c0c141dd83ba) (w 0x2dc59c8496873f 0xf844658ee5096e 0x28dc56280470102 0xafe15f8d66892f)))) (q (q (q (w 0x15bc5a28dff12e1 0x23ec4d8499982f2 0x2f3247dc1df06c2 0x286c479499d864e) (w 0x1e2443283c1077e 0x397423449a59bca 0x379408b87890476 0xb1c1e283c1077e)) (q (w 0x1e2450d8864939b 0xc641e083bf1bca 0x61a4e6c8f3139a 0x2fca51ac89502be) (w 0x28ee1cc8c1512ba 0x198c3f587610dce 0x23e41e286b105b2 0x1ae446e828b0786))) (q (q (w 0x1fae0d489cd11fe 0xefc47987b11435 0x21943f588af0782 0x23e61358c388fd7) (w 0xf041df878912c1 0x379447987eb1202 0x23fe2a485668fd7 0x23dc1e183c1154d)) (q (w 0x13f435948f785c6 0xf1464c880e939b 0x237247bc8f70786 0x2f341bb83451362) (w 0x23dc43281a912e2 0x20443e085bb03ce 0xefc1e287eb118e 0xaac45748dd91fa))))) (q (q (q (q (w 0x241446e82af0522 0x16ec08681e7017a 0x3b943e0807711ea 0xefc4088a37158a) (w 0x21940d483c3078a 0x38c47e87eb118e 0xb3c3e089b48787 0x23f41e188f71022)) (q (w 0x1fac46383c5077e 0x1dc6d089008787 0xf041df846912c2 0x1fac46382090f62) (w 0x23cc1e189a5115e 0x23ec101892a877f 0xf0627584ac8407 0xf0e03d81510331))) (q (q (w 0xf161df80e51b0d 0x12b642b86b90b25 0xfa23f5c9410c99 0x2bc01083fb009e) (w 0x31646e78a171966 0xfa61df8475010a 0x198a432c35f1255 0x66227ac5b509ea)) (q (w 0xacc36f48af92f2 0x31e43db48c78562 0x237603b888b0efe 0x352170c2e11b7d) (w 0x131c20340d5893a 0x2aac0cb44078ac2 0xecc3b5419782a6 0x3204476476b877e)))) (q (q (q (w 0x2d12479c8d712b6 0x37c43ab8ddb18da 0x244c78b84d291eb 0x26744678c7291ef) (w 0x15ec04282990372 0xefc40989ff1c06 0x134c15b8c5d11f7 0x1f436848fd91ee)) (q (w 0x394a480c3bf0106 0x24161df8707009a 0x3114480829b10ea 0xcac16680b105fa) (w 0x2d1c4ad8c6d065e 0x23f449f889f11ae 0x27fc40886e111ee 0x1b7a47ac8f51026))) (q (q (w 0x11061df8b6d0882 0x17542da83f90d31 0x16842cf85b48bab 0x25861608a5291fb) (w 0x6e40df8f0b112d 0x269674c891692f3 0x11c41e18e530a8d 0x37944c986e90e16)) (q (w 0xfe430449b5877e 0x2aae1df857d0a8e 0x385a55ac3bf165d 0x1ec46a74ad39b82) (w 0x2bf64d78b448f63 0x9a410f8edb1b55 0x2bf4481870b05aa 0x37945628b1d1162)))))) (q (q (q (q (q (w 0x23b443a893f113e 0xefc51189af10aa 0x4fc05582e31207 0x2b120b3c15f02ce) (w 0x87c57149af81f2 0x1d8437383bb0772 0x2bf63e585dc95c7 0x264a597c071179d)) (q (w 0x3df459ac8b308be 0x248c41a80eb146e 0xd9c4ad4b398352 0x150c2af84131b52) (w 0x21540d9816d0732 0x21d4407874d1eb2 0x31ac05f82cf02ce 0xb8c4768009001a))) (q (q (w 0x214c42a42e785ce 0x214a209c19f0366 0xfc51a88551446 0x2fc16784130266) (w 0x21d4004800d18d6 0xbcc185887501f2 0x23b417388d7035a 0x9f2099c92305c6)) (q (w 0x248c17188ed01da 0x3b6423440ed8266 0x18046ad8ab50666 0x1b3433c895b0c3a) (w 0x227c05586cb116e 0x240068c6b127e 0x254c47682490732 0x350c4208984835b)))) (q (q (q (w 0x10d41e783f11d76 0x39040d685430a82 0x1e243f386b70b26 0x37c46f2880f0ffe) (w 0x2400682cf02ce 0x244c17188ed019a 0x3b607681331246 0x37943858d8110e9)) (q (w 0x4cc41a80ed0632 0x3a12076c9131246 0x390479a83190d4a 0x16bc35b85930d22) (w 0xb8c19085fd1422 0x3463588ed059e 0x31b45bd41ad8012 0x148c44e88348493))) (q (q (w 0x13dc27e83990492 0x37c43ab82e311ae 0x3463580ed035a 0x3b647680cd0012) (w 0xcc420a81f50db5 0xb9e1df80f91636 0x2df2199cca91205 0x204c4ff8a5b1d1e)) (q (w 0x6943a04413877e 0xc4417941a581d2 0x692076c2e301da 0x4cc59c41a5869a) (w 0x1aec48980ed035a 0x163c4a940ed90ea 0x21d459c89128267 0xf845b58dd0835b))))) (q (q (q (q (w 0x1c8444681f908da 0x20459a86db0dba 0x15ec5628a37029e 0x6a41df8de50f12) (w 0x1d0c37083310432 0x24fc44f80ab1022 0x1aec47682d91226 0x21d449180f905c6)) (q (w 0xabc0fb830683f3 0x31cc0d9803f12c6 0x2418c809119be 0x21d449f889f001a) (w 0x5220fbc3bf0202 0x28b210cca09131e 0x127c0fb83d700e2 0xccc06880cf0432))) (q (q (w 0x235c08081a91c06 0x2ac00481ad03f2 0x21d417186bb02ce 0x3cf460a41ad81da) (w 0x33c6d280d1068a 0x2ac00688bb0666 0x6b425280ed02ce 0x23b41718df10eae)) (q (w 0x3a413e41f78d76 0x7e646b8875106a 0x33ec0688f5910a9 0x7dc46b82d903f2) (w 0x23b40b3880f0e9a 0x3b443a82e30d76 0x13da076c1ad094a 0x11ea0b3c9e71dc2)))) (q (q (q (w 0x1da4729878d0786 0x6b61df85450a8e 0x1b5a0fbc3bf14ad 0xefc00241f9877e) (w 0x8661df86da800b 0x15e213ec3bf0db9 0xefc3b642f3877e 0xcce1df8a0e860f)) (q (w 0x1c5224fc3bf0edd 0xefc3684579877e 0x1a961df86d48c03 0x2cea368c3bf16b9) (w 0xefc3f646d5877e 0x1b6e1df887c8daf 0x30ca36ec3bf188d 0xefc61f4715877e))) (q (q (w 0x1da61df8cae8e83 0x22823b6c3bf1905 0xefc0e5476f877e 0x5061df81408397) (w 0x37da3c6c3bf1b65 0xefc6ec47ed877e 0x15b61df856c9083 0x118a429c3bf1c19)) (q (w 0xefc73a4463877e 0x22761df8e5290fb 0x38f2450c3bf1311 0xefc2aa4903877e) (w 0x26161df8e9a8aab 0x3a524c4c3bf16bd 0xefc7554a0f877e 0x55e1df81569447))))))))) (q (q (q (q (q (q (q (q (w 0x332251ac3bf18e5 0xefc6fe4a57877e 0x27ee1df89fa966b 0x27da00bc3bf002d) (w 0xefc71b49f7877e 0x22361df888c9673 0x8b2044c3bf0111 0xefc6cc422d877e)) (q (w 0x1c061df87009677 0x1d920bac3bf02e9 0xefc59e4765877e 0x2d761df8e90967b) (w 0x1b1a11cc3bf0471 0xefc70746c7877e 0x18ee1df863a96bf 0x23ba587c3bf161d))) (q (q (w 0xefc77548ef877e 0x23061df88c096db 0x24922a3c3bf0a8d 0xefc5c64925877e) (w 0x20de1df883696f7 0x125a22bc3bf08ad 0x168411c43bf877e 0x125e2ce8cc48473)) (q (w 0xde61dd8379052d 0x1c2c3b087310332 0x362a2cecde51c06 0x210a5c3c57506c2) (w 0x1ed646a88c50f6a 0x23544758c8112ad 0x2e7616d8330971b 0x11c4184826f082d)))) (q (q (q (w 0x26345268e49179a 0x119a5d3c1a91d32 0x9b43b44bc99926 0x2f4620f8d6f0c0a) (w 0x22320e9c1d31605 0xc1c3e44bd596d6 0xfdc21f8a8097c7 0xe8c1ac86d89803)) (q (w 0x1d5c6208971179a 0x23c6d04c039be2 0xf846028a22981b 0x108c6094c2d9582) (w 0xdf4026837e9827 0x2c741928ac486ff 0x25fc06d8bce864b 0xe7476986cc9867))) (q (q (w 0x30e630086d8873b 0x4f24fec08f13f9 0x38a209ec36b114a 0x67c0528e1500ce) (w 0x27f64fe8cf71e7a 0x2c1c40586871079 0x317454f856c9017 0x1fdc3c4879d10b6)) (q (w 0xf842828e831bca 0x27f64a089fc8adb 0x2b022b2c6170ac9 0x15fc75e4c3b81c6) (w 0x140c27f8aa88aff 0x205424583e30ffa 0x1e9c3ce870b07c2 0xf843d74c3f9bca))))) (q (q (q (q (w 0x311e76688d68f5f 0x206a62ccc770631 0x100459c4c5b93b6 0x31ce2008e4298d7) (w 0xeec1de854f0602 0x2c1a63cc7570f5a 0x137263dce251046 0x3b7226ec5e31356)) (q (w 0x31ea4d5ce251046 0xc624d5c9ab062e 0x2c4463b4c83858e 0x29bc4ea83fe9623) (w 0x324e20b869a93ab 0x1f540258491157d 0x1e9c44481eb157a 0xe644714abd9bca))) (q (q (w 0x119421e8dd0957f 0x32666f2878908da 0x15ca647c2cb191d 0x31e22b9c1990102) (w 0x9d6321864104ea 0x19061578c4b1a05 0x11a2655c0e50431 0x119a656c08107ca)) (q (w 0xc62657cae51316 0x32c615782c711f6 0x6b656281ad0ae5 0x741fc86010a8d) (w 0x534299895f08ca 0x1a9407f44658786 0x14ce60d88cc81ff 0x26ec4ba808101fd)))) (q (q (q (w 0x143419945478786 0x1c2c1e1889d136a 0x11d40d6495f9bca 0x1e9c385846d08e2) (w 0x85c39a41ad9bca 0xb344e28393072a 0xe845a24cb387fe 0x330651a8e02996b)) (q (w 0x2872662c3991781 0x19b250ec1070072 0x36a41384cc78a92 0x27f616389fc9993) (w 0x1dca66ac87d03a1 0x188c42a47738d4a 0x33c61368b9a8c47 0x321a56ec10715b9))) (q (q (w 0xfac1eb4cf385b2 0x29c228809e99eb 0x33dc1e98894814f 0x14fc5ba4d099e7a) (w 0x33dc40080710142 0x342e79e8039033e 0x62406d86bb0a01 0x1c40548d0b145a)) (q (w 0x33dc684819f1002 0x292a516cf3d0072 0x1bc1eb800b07da 0x22d405043ed80e2) (w 0x4ec06e83ed1497 0xe45168a1d026a 0x67c79e8cf7020e 0x67c01c8a4a945b)))))) (q (q (q (q (q (w 0x3741f64a4b9e7a 0xe450e813b026a 0x67c5258f3d020e 0x158c0c643ed99ee) (w 0x2c06d8eb315ba 0x148c08386930596 0x1c40cf80390152 0x158e1f68cf71002)) (q (w 0x10dc22c82810c5d 0x12cc2d685630d62 0x28b4004800716ea 0x67c01c80a10152) (w 0xfb467b880100e2 0xe479e43ed9e7a 0xab411782768ac7 0x215c06b42778556))) (q (q (w 0x1c62a853f0962 0x9fc22887630012 0x287409d822f0016 0x22d41e983d7014e) (w 0x158c083813501ba 0x67c1f68cf71e7a 0xf4c3b183d70b5a 0x41c09a80dd0012)) (q (w 0x33dc79e8563033e 0x381c15787de826b 0x67c01683ef014e 0x148c138856308d6) (w 0x14744a08a8f1002 0xf4e1f68f3d026a 0x9c229fcbab1e79 0x2a3c6fd85231dea)))) (q (q (q (w 0x3cf409a851d1282 0x107c33645ad87da 0x17e42e3858d0fa6 0x29c0ec80770056) (w 0x36c30b85010756 0x5c435881850f0e 0x158c235819f0962 0x1144291840d19ee)) (q (w 0x14744a08a8f1bf6 0x22042d68e07000e 0xf4c29f800907da 0xae79e81351002) (w 0x19cc513858d0cc1 0x16b4703802b05c6 0x9c41e9853f0906 0x4d428e89410a46))) (q (q (w 0x215c015c3ed1e7a 0x381c6088b40814f 0xac35d8be7014e 0x9c427e81070012) (w 0x25045478dfb0a46 0xfb479e81350a3a 0x37943d38bb48057 0x12c43588787083e)) (q (w 0x381c1f784fb0906 0x2435d866d17ce 0x148c13884fd020e 0x14746fd8941151e) (w 0x2004228819f0056 0x3cf409a8cf707da 0x5dc6798220814f 0x172429f820d0906))))) (q (q (q (q (w 0x1a6470385cd07de 0x1fcc54f867317ce 0x29c06b82e31be2 0x11446fd8a8f0056) (w 0x147440082711282 0x4d427e88810a46 0x1c1f68f3d19ee 0xe44250402b833e)) (q (w 0x1adc0b187870312 0x29e67b819f00ce 0x35e252815f0a81 0x17340968ee915e1) (w 0x9c42918a7b141a 0xa143f58a8f014e 0x36c5ac85010756 0x1e1c0308ef30312))) (q (q (w 0x38a403386b702c6 0xac0cf82e301ae 0x172206bccf71e7a 0x281470385e507d6) (w 0xc6403b82af183e 0x25044fe80a10152 0xac7148067033e 0xc8479e803f19ee)) (q (w 0x190c1ec899e820f 0x2a403b82af08ce 0x79c2e4412d8142 0x1cc450282991c0e) (w 0x393403241359c06 0x19c15b813500ee 0xe44619406599ee 0x25bc11d8a4506fa)))) (q (q (q (w 0x103c20280650632 0x41c5478475025a 0x380c3ed87890dce 0x67c16c8df11bca) (w 0xac714806714e2 0x37ec79e803f19ee 0xd9c349814880cb 0x4ec4e7800f07d6)) (q (w 0x424759885f09f2 0x15740cf806502ee 0x225401f855f1002 0x58c06b8c171e7a) (w 0x19667b802b1c52 0x34444a8801140d 0x35c2af80650206 0x1402032ccf71e7a))) (q (q (w 0x19c030818901b6 0x41e54e8a8e81af 0x27c2358941055e 0x1e1c1eb803f0142) (w 0x10cc02e842f1de6 0x33dc79e819f00ce 0x225401f8982826b 0xc340b6415f8abe)) (q (w 0x129467d815f030e 0x67c09a8e2901a2 0x84467b8f3d0056 0x1960158cf700ca) (w 0x98a09ac3991b51 0x14d20afcbc10762 0x1e1450c87371a22 0x12c20b8cccd083e))))))) (q (q (q (q (q (q (w 0xf5422684511a7e 0x3740308e28830f 0x61c1eb84071462 0x42467b802b033e) (w 0x1ec468841d99e7a 0xc645d282711b52 0x17c1ea8a1f0902 0x32c71484b11862)) (q (w 0x5c43c386b103b2 0x19b4538846b0732 0xfcc1ec8dfb00ca 0x13ac24184050056) (w 0x19b4235860882e3 0x7661ec8dfb00ca 0x1e1c35883991f21 0x13dc291827103b2))) (q (q (w 0x29c479e810902e2 0x1ac20b8c0650cda 0x9c430487870d82 0x37ec79e846b0a46) (w 0xe6436041d987b2 0x1943368a710d62 0x18a4405421182ee 0xc3622783d70902)) (q (w 0x33f21d5c0dd00c1 0x2b5c18b80530a02 0x276c53f86a701ba 0x3cf4032819f14f6) (w 0xed413143d399ee 0x17342f18a8f1d5e 0x38c08186b107a6 0x844138830d08d6)))) (q (q (q (w 0x5c40bb839903b2 0xfcc53880650cda 0x3cf467b84050056 0x61c06584b0861b) (w 0x2e9424083d5030f 0x9c418684f70d62 0x33dc79e819f0422 0x764202802b07e6)) (q (w 0x19b40b881770732 0x1e1a0b8ca7100ca 0x19b423581710c12 0x5c61ec8dfb00ca) (w 0x1f443c3852f1249 0x18dc3ab87db0ffe 0x1ac42d2867f0cfa 0x13b46f8881308e6))) (q (q (w 0xd3c360898d149a 0x3cf4291827109fa 0x25fc69641d98732 0xc64108cb110412) (w 0x205c68881530e9e 0x1e1c714841f0c2e 0x19b401586b1094e 0x381c0ec81770906)) (q (w 0x19b41cc8a8f17ce 0x3cf4291827109fa 0x33dc0cf84fb030e 0x200421c851d1282) (w 0xabc19a41879e7a 0xd3c1c88c3109da 0x48c0bb8053030a 0x61c09481090206))))) (q (q (q (q (w 0x29c467b8065033e 0x148c13881711bf6 0x3cf440084511102 0x61e24d84f28247) (w 0x38c263898702bd 0x61c0cf84f909e6 0x5dc4a081d981ba 0x33dc0338f3d1762)) (q (w 0xcd61518318861b 0x17c27689f9055e 0x14c0c283911862 0x22821e9cdf10eae) (w 0x168410e839503de 0x25fc75783b70632 0x1e1a1dbc045055e 0x1dc43783ed8d62))) (q (q (w 0x36c08f83b7013e 0x3cf40cf8a8f07a6 0x33dc033866d14e2 0x37943c48df10eae) (w 0xd3c19781e70e86 0x1d140bb80e304e2 0xede6fd846b1c06 0x25fc04e8de31a75)) (q (w 0x14ec20f83ec813b 0x27c08f8185027e 0x3cf40cf808d013a 0x27667b80671bf6) (w 0x161431084bf18d5 0x2bbc2b482b71d5e 0x67443688751a22 0x1a3c1cc809d0632)))) (q (q (q (w 0x1f6c38587a7076e 0x136c6f88de50f5a 0x4646fd866d08d6 0x38a41868f3d1762) (w 0x13e40718a710056 0x13cc24b8a850906 0x76403281710246 0x33dc0158e2900ce)) (q (w 0x48c5d8817714e2 0x13e204ecf3d02e2 0x5c4091809d0206 0xf442f3409d9e7a) (w 0x160c096409f8bee 0xfc4c18e2900ce 0x274015819f079e 0x128c0bb412399ee))) (q (q (w 0xfcc5738bb10906 0x27c54789970246 0x1f6c79e809d0056 0x203c3f38de50f12) (w 0x37c468d86150ce6 0x19b41388dfb1c0e 0x2a3a04fca7100ca 0x13f429089970bee)) (q (w 0x19cc68d8615013e 0x9c43368f3d013a 0x127a04fc0651c0e 0x40c46c41238dbe) (w 0x189c5f38a8e825b 0x5c6138843108b2 0x2a6c62e82af09d9 0x14ec1c8813f017a)))))) (q (q (q (q (q (w 0x1e1c20f8737176a 0x67c27e880102e2 0x381c6f287a70056 0x35a0b8c06704e2) (w 0x76605480a11862 0xc3627c83f30816 0x67c637848302e2 0x19b45388125013a)) (q (w 0x38a40338dfb00ca 0x33dc0158f3d025a 0x281418c4171813e 0x284157897f00ee) (w 0x19c06d811f0152 0x19b42418e62876f 0xf440948ae687a3 0x4fc61880a1007e))) (q (q (w 0x4240bb83b7030a 0x381c714806702e2 0x33dc04e802b033e 0x27c0968065024a) (w 0x98c0bb409f9e7a 0x1abc0718109068a 0x2a144c18655098a 0x2d241c183cf007e)) (q (w 0x148c67b802b024a 0x276a094c19f1e7a 0x98c1a281211a4e 0x1314071810902ee) (w 0x2f720b8c5230056 0x3445198c6f140e 0x33dc01581710206 0x3bc20b8cf3d0a46)))) (q (q (q (w 0x28cc27b83d70196 0x29c2131c10301a2 0x5c6032809f02e2 0x1842808c310149) (w 0x5da1c1c06700a6 0xc340cf8109076e 0x4b471480670706 0xac0948171005e)) (q (w 0x381c5388cf700ca 0x67c04e8f3d0a46 0x19c0ec409f813e 0x184c2de8ca48253) (w 0x28241b78aa50f0e 0x140413c80a50122 0x3340c183130022 0x4dc01e84830196))) (q (q (w 0x67c4e384f709f2 0x3404f809d0056 0x19433680d10206 0x4d4138412d9bf6) (w 0x494096852302e3 0x29c403884530892 0x150c519806507ae 0x7662908a06825b)) (q (w 0x14ec30284b91721 0x203c3d38a730a72 0x107c22c86151bca 0x16bc3588787086e) (w 0x19b409f80ab001a 0x185468d430d9bf6 0x1e243d386f086df 0xdbc22c84191bca))))) (q (q (q (q (w 0x13ec6fd83d9061a 0x4fc065866d04e2 0x1c413181850a46 0x136c0ec83d7025a) (w 0x40c04e8065033e 0x33dc068809f1466 0x76666d8318825b 0xd9c5eb840916a5)) (q (w 0x5dc186c1091762 0x29c466482291782 0x4945578543025a 0x19b40a9809f00ca) (w 0xf3e0328a710732 0x19ec15b82bb0d9d 0x15bc7578e4104da 0x5dc16c80ad0ad2))) (q (q (w 0x150c53f85cd0aee 0x2a3c4e8886d0732 0xf3c6d482710452 0x1143368a710732) (w 0x150c015812d1c52 0x27c0328125155e 0x4a408f84f6879f 0xe0a1e8c0dd0962)) (q (w 0x37409b80530626 0x67c08484f70962 0x38a467b809d00ca 0xe0e1e7802b025a) (w 0x14c09f83911781 0x1940cf83d1030a 0x38a40338a71013a 0xf3c67b802b025a)))) (q (q (q (w 0x4a21c1c38302ee 0x13640c3411f823e 0x61e3a78c828253 0xf5c22c86150c5a) (w 0xc6c18981370252 0x9fc3c3800f083e 0x294358803d007e 0x4fc61883910142)) (q (w 0x67c0c2805700a6 0x1943368a71013a 0x4b471480671bf6 0xe0c1e78cf70056) (w 0x2740cf811e8253 0xac0968e2900ca 0x47e67b8129079e 0xf4054822f0275))) (q (q (w 0xa1461480a4826f 0xf5c09b800f0a02 0x67c08f84f907d6 0x38a4033809f013a) (w 0x36c1e7802b025a 0x27e67b812901ba 0x3c1eb82811a31 0x284052803d007e)) (q (w 0x37404f8c551862 0x19c1e7812901b6 0xac0cf8cf71c52 0xfe096809d00ca) (w 0x31540c68c310991 0x49204fccf7033e 0x27404f8543026a 0x148c138806514e2)))))))) (q (q (q (q (q (q (w 0xac0968e2900ce 0x22da04fc03f19ee 0x35c54d411f8a86 0x67c4078a0b023e) (w 0xabc3e7411f99ee 0x116454d87870c2a 0xc6408f81250d62 0x1740468c311bf6)) (q (w 0x19b4538809d00ee 0x147429083d700ca 0x38a4033852304e2 0xfc67b802b025a) (w 0x18ba094c09f0722 0x116420f8615030e 0x18402b8787027e 0x19c33681250d62))) (q (q (w 0x1162030cdfb19ee 0x15e67b806700ae 0xdbc02b817f023d 0x294097827f00c2) (w 0x27c1c881290142 0x38a41eb827100ce 0x148c67b8a710cda 0x4b401f851d0a42)) (q (w 0x274032802b033e 0x15e42b803f9e7a 0x18606d83a70305 0x37ec03b841f1b6d) (w 0x2ca43c385a707b2 0x42435c866d0ac2 0x60c06e8cb90d76 0x38a40b082570312)))) (q (q (q (w 0x77c03783a90272 0x3cf401f802b033e 0x2204054406599ee 0x32e4084885f044e) (w 0x67c01f80610312 0xb2c709409d807a 0x128435c8786813f 0x9c404f8a8f0153)) (q (w 0x15c0cf85231002 0x3cf4032800f007a 0x47e67b803f0722 0x15c0548a9904e1) (w 0x3cf401e809f151e 0x67c67b8065001e 0x42442f409f807e 0xf54345809e8153))) (q (q (w 0x374095409f80ae 0x33dc79e8b630d16 0x4f42a18cc8824b 0x3cf401e819f0256) (w 0x4dc1db8e068253 0xf5c0bb840507d6 0x27c054812901ba 0x3c04e8391023e)) (q (w 0x18402b800d00ca 0xfc79e8cf702c2 0x331c6d440a9833e 0x29e5478057014e) (w 0x9c41b585f30d59 0xf5c0548041014e 0x49409480dd01c2 0x2741c8811f013e))))) (q (q (q (q (w 0x184007800d00ae 0xfc79e8cf702c2 0x41a020c065033e 0x28415782cb08d6) (w 0x97c02d8a450f0e 0x184007803d0082 0x3cf401f819f02c2 0x2522020c06519ee)) (q (w 0x4401e8cbb045e 0x40c0688061030a 0x67c0208e2902ba 0x33dc79e803f0056) (w 0xbac06a404180ca 0x281c01e83d70022 0x260c0ae810301a2 0x19c0388e291002))) (q (q (w 0x3cf467b80650082 0xae01f802b033e 0x310c23884bf0dad 0x2b4473989151272) (w 0x2e3c1cc85491836 0x37c43ab880f1416 0x10c06f8c2e807b 0x330201fc007001a)) (q (w 0x9bc3664041856e 0x18f431f81d10b02 0x19f45ed8715060e 0x11e43fd8e5080af) (w 0xd441a4869900ae 0x293450587db0fe6 0x15e282880f1be2 0x16e5628be10fa9)))) (q (q (q (w 0x1860fc877d0855 0x1eb46138d5d12bd 0xfdc2c540659be2 0x155c429888d09ce) (w 0x27e0408740813b 0xc62050c4751835 0x744ca40a79a8a 0x13c08b40a98036)) (q (w 0x3e419840dd809a 0x38616c833081bf 0x40e76e8317160d 0x41e07884e10da1) (w 0x47e3d380e30895 0xc62092c2c10631 0x3adc18c412984a2 0x22441df892c8257))) (q (q (w 0x4be1cc8bc2825b 0xeea00bc047002d 0x325418c4135872a 0x4e64f48d04826f) (w 0x255c43c83db122d 0x1dc6d0413b926a 0x308c22b8ec0827b 0x242c4448c0082ff)) (q (w 0x7455986e91326 0x13945628a37008e 0x6164598de50f3a 0x1bdc3858757002d) (w 0x37c45628a37181e 0x224449488cd1bca 0x61e00e8088802f 0x21aa113cb6d1785)))))) (q (q (q (w 0x21a44388867102a 0x1c7c3c88332845f 0x27b45b5855308e2 0x204c37489930f36) (w 0x133472f42519022 0x1bc6038ead1526 0x61469088b284af 0x66402787ae84bf)) (q (w 0x11c46a081b700f6 0x268c3cd89ed16d6 0x204c374899301ee 0xf844658e031022) (w 0x9fe10c872084df 0x3be2140c3af12b9 0x1a4474242cb86d2 0x38607c80e0860f))) (q (q (w 0x11d41f08b6b0db5 0x3e1c4a8836f984a 0x3b43d543838a0a 0x25e41c18c18876f) (w 0x1f046f2879d0f12 0x24fc13743bf9022 0x25e41df8383129a 0x1f046f2879d0f12)) (w 0x3839022 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,297137347494770285183347638311),(2,1805962143481282566),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(11,4422015949712865986464101894922262),(17,59485062437019639940397353020015870024),(18,126455515504777),(19,62871485216827957417459852),(20,14362787926),(21,1761313),(23,1121515066619011186),(26,136904768463029),(29,486447589735653418),(30,409871000759697434),(31,2453370565849502339234351908438441602604695691),(32,34155843964615892427595790),(40,119309226369078),(41,544759510679549847462585991314),(42,1941675),(43,299615645498839314926544371745),(45,65289926773522866186215450),(48,262470491963684835303855570950),(50,20106601902536183836185964700751888415),(52,1121499123834839191),(54,72845898136035275971076235),(68,23575750736072334127480838),(69,2176968032515577339926),(73,75264192456577260037800087),(74,102816081518622),(75,7969822186296669536399),(76,15089981642828127944736),(78,1010265470147019749198259290134),(79,123615579906890551015989263),(80,62128514523168),(83,8744810635517526065198),(84,517972787932028935),(86,7248511035),(94,126456119214201),(99,8634067138824306352275),(106,64987621918987124745617555),(107,544749838867047465567797846155),(110,58830448975883),(111,11437373169107428753439),(112,93695994163116321102151711),(118,131956093378672),(127,212942008510136900825406062598),(129,1121528813870317749),(131,8296332498741585417643786171047959),(136,131946630225967),(137,117659959230615),(138,12618090910408166268998),(139,58830449360938),(141,66528171884636),(142,1080966727188471920),(143,104881066630148473984598039),(144,9187460449436949430387),(145,247613398103517349159771635746),(146,132503030833198),(147,61146921975065661993044060364001869858),(148,102815948431406),(149,8892172917275247042606),(150,4665493985154719288114523450630166),(151,32439284269081),(152,66524480462880),(153,8855491060922825105507),(154,1441184319573172256),(155,9150666051479267237934),(156,13024441748165763760160),(157,9150639022727563731031),(158,132502896558095),(160,15089589791726120427526),(164,1117024664419754118),(170,109412029908202684592807978),(171,143611321533501596293037899782),(175,4243016879569996300310),(179,15828274804621467934752),(180,3221479453),(182,66497783078335928956305556),(183,3383607),(184,1116955935680978977),(186,710607809089765284155882709018),(187,12214255649),(188,63779258589244),(189,8486322025807343861928),(190,193520154116128),(191,284756435538831614969550995487),(192,70126220897290829648232623),(194,396364598112149526),(195,23576673127328011427897354),(199,9150639005135377670199),(201,11806898094157930905656),(203,27505276271257128777539606),(204,1288047087694594062),(205,1288047087694561294),(206,86441553765684210439544854),(208,75264266383184935540662386),(210,517946396431867929),(211,50033617788953),(213,10470228001),(214,19109680905698101652654307808546906138),(216,5030616993865876554747850454548614),(218,75264524655616365983866994),(219,2332724718724998253256490438705158),(224,91819019944070),(225,94018043199622),(226,98416089710726),(227,124804368777350),(228,111234457600773039487164461),(229,18943669410320545996094440448819847202),(230,14362820694),(232,14905419600110310195234),(233,517972787999858726),(234,95117554827398),(235,99515601338502),(236,132502560792622),(237,53199193202680189032800391),(238,72846304004942242701181104),(240,8855274856800871374880),(241,9150666024529219026974),(242,194621209362531),(245,14630494286),(251,264949393471234821048244518918),(252,1787947744971800582),(253,10847144912192706764806),(255,85232590958001442349342730),(257,9187320822454533054599),(263,65289927196911817687482483),(264,1040432130981806219),(265,131953609867318),(266,1585329197348937760),(268,1823976541990764550),(269,931039717331005828323848421448),(272,1116994974383554617),(275,247616118038960961694332092441),(276,9187564043225978699891),(277,1360149213027319846),(278,34155844131274918505881634),(279,8486484176280622923806),(280,72543223806133317556879500),(281,1040455770481967273),(282,9150666051479267647654),(283,1116992767105695774),(284,4132543599405718667321),(292,9150666024533783085144),(293,10994520702001000833034),(294,6369414462570566893675908771987500),(295,10994736881380184383498),(296,282280555423367366275353853984),(299,75264524642080826546430066),(303,1035876298645569558),(304,1080966171056357408),(305,544758907212827270523097653395),(306,1053944578930204810),(311,2332732150294427396269865938714655),(312,16643981345),(314,560846487607681651635434110030870636412960),(315,833264898855452814),(317,123617129618051872816644128),(318,1841990940500246534),(319,1328580582980009990),(320,6368961373795883984928796530057262),(321,1116994972370288697),(324,8892371076209278574706),(330,409868250168680467),(339,75262495293066586417733690),(340,9187564043223831101620),(346,13577348635934796931113),(351,1062952328142102685),(357,75263602079690012673384598),(358,66524144861216),(367,11289668611578937106450),(368,8486321985116822626319),(369,1794162),(371,421969577030705656456758333513648002187274),(372,100617462112370),(374,1080983767806574680),(375,131957033410763),(376,100617327632498),(377,1012721393541430119660534218762),(378,819754100241612915),(379,837768498751094899),(385,136351656902713),(387,614090803558139171936910303347),(390,5050914267818050115006633964879987),(396,1425454),(401,481917599413043247),(402,18136064266755552825303066),(409,1747451636638908488),(410,792727004046802990),(412,66528171851832),(430,11878760480),(438,75264524655623512742297714),(439,32156849903345165088026223914452236448469449179167),(440,12766200791903456444442),(444,792372901218956279758641651726),(447,1414163272303001611),(449,3925268754930880601495455497480197287868366879),(452,16617195866965004942089304557700136966),(453,409860003831472142),(462,14020939676883748233242),(463,56826191963904516446953612),(466,126454307012669),(469,8117526745474831425675),(475,1080984316354281584),(480,8043757813818898055367),(481,10551947481160811274251),(482,15089589791725851959306),(483,1116995523670302840),(486,130872971697813208642543630),(491,14228750536),(493,4243233072146943696927),(497,856757880895007686586643243027),(499,12027664488512367419398),(500,18777475346036687685605677998520139807),(502,7651278881),(511,1441218405239021600),(513,127243279833567804797796360),(520,6751778579393078878234),(521,17780452830676257372643791779796344850),(522,1819518574713471015),(523,277330306866150144393750085666),(526,136903225057395),(528,12765556771658379026443),(530,12765628834200420605963),(531,12175256455500821782538),(532,12175328513094859710474),(533,12175328519691929477130),(534,1121528813870227631),(544,2028466289330520592070722787213337),(545,409875398806208543),(547,11879686190),(549,129361814882669232803545114),(554,950359589014364275),(561,67797402372312751034125638329254379530),(562,3724613747799608054975243769990684050920300571),(563,1504246261309030414),(564,1504245711217672206),(569,4464621020979418177569),(578,481935193746874447),(579,517967839459205205),(582,100949475293838794884833294),(585,12470404365078758055954),(586,12470512451469814947858),(591,1837523629186318408),(592,544998784414605372),(596,12483526717),(597,981902380739747955),(598,1859771),(599,596758736424482141547269578918),(600,981901281160478835),(601,981902925864427635),(608,12766128801383990583374),(609,120408737923126),(615,522480784801194034),(617,62126165450784),(618,1040432681274695731),(622,9187564043223495475315),(625,1540279456911474758),(627,1540279456911376406),(628,1540278906820018198),(630,4026990640),(631,33853944816855327812714540),(634,61484056442545548688442607980019204146),(640,103916332548273),(643,963872585039945786),(645,72544183234952194754797647),(647,100617059360889),(658,1035883992542601231),(659,9187383873397796814996),(660,9187564043226314358899),(661,4243161012352003268634),(663,199018853261347),(665,981884779694047264),(666,1558296054712647754),(667,1558361475721682970),(668,1558296054712582170),(669,1558295504352788506),(675,389298149470488493894053819065873750753298),(677,8892317028064202793099),(679,1585329197147611168),(682,1837523629790265373),(684,8523238035801190350995),(690,4169446102999266615328),(691,544986136473501727),(692,7785373756),(693,193519885656144),(694,5030488228453720608040050741600311),(695,62129588371516),(696,1504264403250921486),(697,3858418221483236265264885407569734608315736090),(698,1121523862846480534),(700,1769969634775760968),(701,355810211233259542),(703,4243161013453393764378),(707,193520221224992),(708,193520221159456),(709,193519952724000),(712,194620672491619),(713,15705333875),(714,129208120270962),(715,3959881760),(716,15436898419),(717,282280554095039643588122443799),(718,2176931999320511864846),(724,9187523502030688821363),(725,9187564034427402395801),(728,13318999609771288756258),(735,102266795655222),(746,113652235457531251960594505),(747,13208413748962376736809),(750,13282160193960348811304),(751,13282196222757367775272),(752,13282196226605859799080),(760,96218408640561),(762,1085466478256726191),(766,1035948325248360595),(768,1751918947952836614),(772,481935193277063238),(774,856727051368718100774339076155),(775,1085497268072366281),(776,3991996744684384869592982791661288652735299618),(785,1117024659453141020),(786,13429734148749316948012),(791,131957302050988),(792,8486344547104082747565),(794,1080922741420982302),(797,2454458798287142358056858212909088),(800,1000325373997896039789326901282),(802,4464634540573118095392),(803,544997683157721120),(809,1121522765482598514),(810,128108541304966),(811,75264524655623515695079595),(812,7708172338654832168940892412338207),(818,16443531378),(819,1080983762571321376),(820,1121514517198987417),(821,15235178610),(822,14630469665),(823,767611684168065468537604784168),(827,549957784193497929607120731413282958934050),(832,13724918087124272185396),(833,136905641074802),(834,136905640812658),(836,136355885252723),(838,38884381549102805915778324874065657998),(841,8892267487368991449224),(843,1040432131049119801),(847,544997684231725112),(849,66528171491357),(850,1769933346462318598),(856,1925234),(857,114859759901112006355673120),(858,1117019163975868536),(862,128657491705971),(863,4243233075995502854223),(864,4464630029826665177143),(865,7932937721842857205875),(867,2454451369135417437953835462361122),(871,262473513392659557448776220682),(872,1012735900393213761052850970642),(873,9187564043223428407410),(874,7707612789455434058513330266013768),(876,14315123789751604543522),(877,3813882065300745560858799776979029577131376671),(878,14942272545964605792262),(879,15089887040847405711394),(880,3449143),(881,4169450592852850892832),(882,8080493645739030790198),(883,3547451),(884,6174736416),(887,837768498281513018),(889,463901001343385614),(892,824242854582894622),(894,3318043),(895,3350811),(896,1010265461218737063577163915293),(897,102812458328142),(899,355810211233259546),(900,23879015370781403396653070),(901,3514655),(902,6973711529761297465501),(903,14499591230488700059682),(904,175934276067360),(905,75264487744095128089059443),(907,3187015),(908,14563278880),(909,3186983),(913,3186987),(915,14905446625006609326090),(916,3350827),(917,2213825487468602064910),(919,13651108582383788711955),(920,3547439),(922,277328793864097632646026559522),(923,104576031409769848825667615),(924,3186995),(927,3350835),(928,15089702383366206349318),(929,30790016974870),(930,3547447),(931,614054529363309102598229131288),(932,11878752288),(933,3383611),(934,3416379),(937,13208332681418425950255),(938,74962256293718157952106630),(941,614090803521196144193590124659),(944,3547457),(946,2332742054721878788405404268511246),(947,3219787),(948,17531121683048928624328710),(949,279804675418565553326421057570),(950,255045873156951779398740230154),(951,299613227610234533879222730786),(952,3285329),(953,1472695771055865862),(955,3318091),(956,62127708831773),(957,3318099),(959,80273610948638),(961,1661872248266997774),(963,15704342561),(964,3514703),(966,62476170260689333168994633920605913122),(967,1035908187906162790),(968,3187027),(970,15905554491),(972,391856603189739542),(974,3514711),(976,1630365194696540234),(977,264946977058585738679398121486),(978,534855082268526168386226962446),(979,3514715),(980,132505983885488),(981,1080944184179867760),(983,463918595677175822),(985,104576326629737570555781146),(986,579412160151487515409336680479),(987,95662813470735),(989,1116972981198831736),(992,3449191),(993,3481959),(998,8522904727641685352508),(1000,3481963),(1004,10551929453568162258970),(1008,916146359274931756155043266610),(1009,986407080079573106),(1011,3416435),(1012,3449203),(1013,132506990575792),(1014,222657816272968),(1016,264946977058585753522872246294),(1018,4464634533977860276256),(1019,396364600662482975),(1020,856725237389530740534217719834),(1022,27506272499040244306853919),(1024,119311441690777),(1025,3948067152569081397327),(1026,9150666051479267770566),(1027,27808651527886044909617183),(1029,616566985868119814990397153433),(1030,119857237131296),(1031,416),(1032,420),(1033,424),(1036,12415533088),(1038,1121528813870080169),(1039,75264524655623515695136942),(1040,1121523865060548665),(1041,136903762043084),(1043,1080980472493310064),(1045,104580717454739866206322714),(1051,264949393729525270725957795871),(1054,9187564043223227007144),(1055,114856808354507317928738876),(1056,411077715827796721407849408258558233034758),(1059,1121528812863619241),(1061,8855419042361449373723),(1062,12416589856),(1065,224307083714632),(1067,1532018),(1070,544999334170427496),(1074,6826119560573819879577),(1079,12322906976431257542670),(1083,960749673774033640112840310822),(1085,1666395090622799925),(1086,14942074387581001416719),(1088,14832836817),(1090,837749804301860922),(1091,98968060395688),(1093,80273610948686),(1094,1837523629521952844),(1095,5368971293),(1097,981864992377716826),(1098,121510733349021),(1100,131957099700254),(1102,14351814606019314769930),(1105,13208918158718316372006),(1106,136903761952921),(1108,1116992767172804638),(1109,121510599155912),(1110,4169432579004030124064),(1111,2066251526631850197006),(1112,32989308600346),(1113,48384350666774),(1115,1711434386572542012),(1116,1053962165746810910),(1117,8855405529915917942896),(1118,100953275899579284265820174),(1119,15089945614031377539106),(1120,52174227224088951577941800193437548550),(1121,203417369329699),(1123,15089887040847741313058),(1125,463919145969901590),(1128,810744701695393960),(1134,80273610948623),(1136,1117010367815032890),(1139,842273747646120104),(1143,9774940824157369249809953751065154881345405730826),(1145,96723216235197071279128608),(1146,9150666050926557913120),(1147,9150666024531299524640),(1148,2150183024433192946639856491315210),(1149,6714970653592272502815),(1150,196819494412358),(1151,544985586717687839),(1152,14351922699557398528015),(1153,14351832620417824284678),(1154,7890052946971171092316472484290583),(1158,8043591158639566749851),(1162,4243165518150721036314),(1165,1666451723256750181),(1166,277331515939638287204440408098),(1173,98967590625448),(1177,8043618111508726407194),(1180,544986138554105888),(1182,1121498023584948377),(1184,16174973137),(1185,1441254139098431518),(1186,277331515939561726011110653986),(1191,9150666053128802877545),(1194,544998783407841367),(1196,1414180314733232159),(1200,9187564032779745616045),(1201,6789108968389319221384),(1202,945858186396508249),(1203,810744151738220686),(1204,3383583),(1205,3357573164581626568726),(1206,34759974891590419294183438),(1207,7453272829182474403979),(1208,4026925088),(1209,8117414155484147163275),(1210,10551947470165694996502),(1211,109411956121219791879364655),(1212,1612415116274950179),(1213,98967590600871),(1214,8671014676764995158130),(1215,98967926202507),(1216,3383599),(1218,222846737750257574251306500102),(1220,7707602885330583078687521311957064),(1221,131956025802833),(1222,66528238829624),(1223,1121496924475826326),(1224,247605539200129040543652315146),(1225,5906235424),(1226,517972787932479526),(1227,544999334170386520),(1228,297140067983796383705364447264),(1229,13355951674954057736271),(1230,247724370401951767),(1232,828762947018973298),(1233,3547423),(1234,1116940541713039392),(1235,11142297321521979711530),(1236,1441214006924009504),(1237,9187564043225575891120),(1238,14206428078128464511811598),(1239,391843406298734618),(1240,1121499123901980838),(1241,886401642377635721902182555727),(1242,2028466292051599846406918072688663),(1243,132506654941359),(1244,1085494515534741673),(1245,10551947470165694996494),(1246,11142315338119512449038),(1247,91280762051611474205589518),(1248,544997682687893536),(1249,282280554095039643588122443794),(1250,1396182408629731366),(1252,175925820325936),(1253,1711434386102509621),(1254,114859759901043836433424416),(1256,16106790942),(1257,1288059732078305294),(1258,36574249064727902658232346),(1259,265743167696224287),(1260,1044962122311065775),(1261,1121523864993988761),(1262,2213825479221526577166),(1263,522467590460112928),(1264,2434171436923296868801944423374882),(1265,522467588580966432),(1266,136349643120670),(1267,3514721),(1269,111829881547431942942285874),(1270,3481935),(1271,93693927983656080322551830),(1272,117270269065076169429549090),(1273,707150362641645626),(1274,3383643),(1275,247611886318976968973818789919),(1277,136122750940485778154724214206602305159174),(1279,3481903),(1280,2213825487468333629454),(1281,16926990841650492131688462),(1282,463901001410535438),(1284,1040432131183337622),(1285,3416445),(1286,1121530462063755417),(1287,34456525915544701768908806),(1288,986407080079843475),(1289,824241204979908742),(1290,3383631),(1291,4169360520860974448654),(1292,3416411),(1293,12322780866295170981919),(1295,1040432130981970062),(1296,132505983983792),(1297,1825612476385536330874805383479311),(1298,2066251526631850164238),(1299,63779392733266),(1300,1053905541636317214),(1301,1585333595462623264),(1303,11807033199947459985440),(1304,972895731307700371),(1306,1072086298937728802744458010638),(1307,17594266599438),(1308,1121528812326477993),(1309,6491148534273734228532374280716320),(1310,100617461899411),(1311,3481969),(1312,916177787583101432530488442964),(1313,94909827478753528008081455),(1315,10551893420373096783894),(1316,522468138336845856),(1318,66527433523256),(1319,130307833036972),(1320,571983612963129055019895357466),(1321,9187564032779745624237),(1322,62129588265008),(1323,1837523629521862681),(1324,136347294523422),(1325,11142315338119445266446),(1326,1117021357562339383),(1327,1666398390298755122),(1328,8633913992245169733770),(1329,10551929453568162258958),(1330,1085494516071604377),(1331,102815948193838),(1332,9150639005139001606187),(1333,4280058989255642660890),(1334,103915594293390),(1335,11585073225236054728730),(1336,12482723873),(1337,3416427),(1338,481918149437308975),(1339,282280555275775397087943393298),(1340,1711429987989159996),(1341,1121523865061326963),(1342,118211594215559),(1344,2028471242300489109506482273075206),(1345,916146359718113035512695078962),(1346,8043753311868605218931),(1347,75264487744112722489966707),(1348,127005405601927),(1349,1657456619972001822),(1350,1914056233065988110),(1351,16107044897),(1352,1085469776858718266),(1353,9187564043225643262066),(1354,1657386792460615727),(1355,14564253847),(1358,62129588273200),(1359,66528171720760),(1360,2454453842597238586166346861051922),(1361,1053962164874338334),(1362,481935743771099215),(1363,6107578442),(1364,2028466290842674116885172300431366),(1365,117269752556261899925921871),(1366,175925618802717),(1367,8523377665534265466995),(1368,1121528813870252208),(1369,3247018813573319352342),(1370,2028456387322359838346022978994186),(1371,13577884630810639073310),(1372,8633913992795529773222),(1373,10551803340134145040406),(1374,4421850051844991668415369968738310),(1375,119859250413629),(1376,103367400792108542871592982),(1377,1657386792527913033),(1378,17594266632214),(1379,1657386792527921231),(1380,132506990280785),(1381,972895729294139506),(1382,1085494518957400233),(1383,1585333594590093344),(1384,6107627552),(1385,6863017558367844589683),(1386,4169450593402606714912),(1388,100616656593031),(1389,7785513052),(1391,1121523315976364201),(1392,486439341250707488),(1393,8782565638935489725668479102959648),(1394,100954161428869262558674958),(1395,1035946675981140168),(1396,481935193209544730),(1397,75264487744112170787610739),(1398,109413756493959),(1399,1657386792527716399),(1400,62129588469840),(1401,569508639911113083534869594227),(1402,14160715850),(1403,1121515066753458290),(1404,13208413754460270772294),(1405,1080906795482210336),(1406,15053047625036465766440),(1407,100063678767134),(1408,62128581705807),(1409,13208386729564038815782),(1410,1044962122311319752),(1411,1121530463808970968),(1412,481918149437284378),(1413,1040455773166362759),(1414,842259452384034894),(1415,143617366974359995321851920390),(1416,1040432131384664214),(1417,132506990518448),(1418,7302553858654636807934968194465862),(1419,9187514494833447813320),(1420,1121530461929537689),(1421,11437373169657520209951),(1422,32989308665882),(1423,12322934004626561294410),(1424,1693481561117065304),(1425,1121528814205984976),(1426,100059182391311),(1427,9187519000082476769395),(1429,1842027227269890082),(1430,569508639874179046496250413171),(1431,7564011833272860614804),(1432,1121523865061097589),(1433,9187564043217320509472),(1434,1022662088029581465168818470943),(1435,1067467472507240590),(1436,297135835857889432578000748568),(1437,15054128486197316149280),(1438,2434168959229534236064487764787234),(1439,842269349062525062),(1441,9187564043217320501280),(1442,4026990624),(1443,8855473083357954695207),(1445,136347294523470),(1446,64986515114354248252702858),(1447,827043686533867342118183862342),(1448,968374537145409671),(1449,6863013045421294633075),(1450,6863017558368448749683),(1451,792729753094414482),(1453,827042477460455760500823244872),(1454,517290344662091368881293461737021832110114),(1455,435578046205519662110949182453532078579718),(1456,277330306866150144393750110242),(1458,1666430276203339874),(1459,1657386792460812368),(1460,9187564043226314358984),(1461,1504253408134668358),(1462,3689767689093768347682),(1463,136903694131257),(1464,62129588420650),(1465,62126366777376),(1467,1657386792460812367),(1468,75264487744095128156168307),(1469,2028461336663004930983957629059078),(1470,26391433527334),(1471,1378133375638200343),(1472,3394610784961363705887),(1473,3288653839),(1474,1085496168560664777),(1475,9187523502031762809013),(1476,6973707030560253460595),(1477,118761685434439),(1478,96723216208175473514856480),(1479,50032946708506),(1481,14020070494803673833564),(1482,12987624852550708854816),(1483,8523233532751855820915),(1484,409860004838113311),(1485,277331515939561726010775109666),(1486,11437499269896189689875),(1487,1085494518957662409),(1488,7785363769252576936051),(1489,1121523315976626377),(1490,9187564043225643245683),(1491,2454448891441507465465813694431263),(1492,1711431637256331309),(1494,175933739171872),(1495,1288112508703596558),(1496,972895730301067417),(1497,544997681010171936),(1499,1012669108237898796818969673760),(1500,62126433886240),(1501,1630361895557636173),(1502,828762946549137542),(1503,1121530462130856089),(1504,517946946456313882),(1506,127008761258150),(1507,8043600154838469697559),(1508,100953238713362108937527310),(1509,1040450275608289415),(1510,3758489632),(1511,6936682921528952782988),(1512,60149737269758787654810196241998233606),(1513,1630431714076123171),(1514,1010260021052575824295135666246),(1516,63779258589276),(1518,69521278381151396816289907),(1519,1085496168560591049),(1521,1625854446699905096),(1522,8117414164280441520276),(1524,13651113095329265180691),(1525,86446239720617418101612566),(1526,297137346941367964621597106216),(1527,8523359628592948756595),(1528,6862891382802493988886),(1529,175925820260384),(1530,86446239720557494717898774),(1531,134704335847539),(1532,1035946675981058131),(1533,136901546647641),(1534,12415631392),(1535,119859250315291),(1537,14315218391732326776864),(1538,12618090908207934595091),(1539,136905372631213),(1540,1121523862913581171),(1541,1044962122311344342),(1542,132502896558215),(1543,981868287690743863),(1544,981904029939548275),(1545,13355924648407215857675),(1546,175925820325920),(1548,62128313196576),(1549,6107562016),(1550,1121523315305160857),(1552,544997683224838176),(1553,3506207),(1554,1585329197416046624),(1555,409860003831472150),(1557,1121528813870399686),(1558,3813583975953095399874167421898407295639011343),(1562,119852136398878),(1563,972895730300936330),(1564,247603725516224686323537100806),(1565,103368729011731642826022991),(1566,6863013050369298194547),(1567,2332732150294538076734308196016134),(1568,175929981050912),(1569,1711543786435682336),(1570,14315123789751940145186),(1571,8855274924974552252467),(1572,1441184319908610073),(1573,14905419600110645796898),(1574,75263491412736369298186390),(1575,481935193209561117),(1576,968391028141899890),(1577,262466865186225991416331493382),(1579,1103484175300837491),(1580,1040432681274490926),(1581,9187523502030754922520),(1582,136351656124446),(1583,131953609809974),(1584,1040428282691272873),(1585,1085468127255666827),(1586,13651113095330338922551),(1587,9150670557827942441133),(1588,96768432914478),(1590,1117024661197946937),(1591,1035946125889290374),(1592,123616834470147793982201890),(1593,297137347494792792734781767714),(1594,96768164479022),(1595,1040432681274695830),(1596,68457675951881792599749365216173113376),(1597,9187577559523090161840),(1598,55616491367525793297227865),(1599,931003755957106702728525938744),(1600,1441218405171912736),(1601,16174686254),(1602,96723216136065094663987232),(1603,63779392602162),(1604,891425033308082321392344514600),(1605,11437499272096421175334),(1606,29922832695026112912244742),(1607,132506654998697),(1608,6369444173129812637842476311650351),(1609,511804786775564539324151757568452537450530),(1611,1693419988063158328),(1612,43435876941838),(1613,1121528813870399654),(1614,1414162722278776874),(1615,13651113095330943262770),(1616,12322888959833724805134),(1617,34760565381070958293868591),(1619,1121530463204606041),(1620,1080966175620202523),(1621,122404993754203550075928582),(1622,12322888955435275247623),(1623,100954161428939081547038734),(1624,8892150395972266229791),(1625,435612939698086789559169020407341461553184),(1626,3758530592),(1627,98967590600734),(1628,56826413423925238221193362),(1630,1085496168627437740),(1631,1040455773099180166),(1632,30224916589484681816432654),(1633,127008760971335),(1634,63225878470682),(1637,1117012564556595289),(1638,12322906976431257542726),(1639,193528072994848),(1640,14631010397),(1641,131956025327646),(1642,2028369720335754596056372753874959),(1643,56826413423925238221193367),(1644,8634112154473641828406),(1645,132502896590987),(1646,102816149790859),(1647,131948911910927),(1648,8043618185727237677083),(1649,1040455770549117063),(1650,59487983428382150590640564383324520527),(1651,96217066496030),(1652,127558852501670),(1653,517973337956999210),(1654,9187577558973266985127),(1655,8634112117639532363818),(1656,277331515939561726010708000802),(1658,1040449725651321031),(1659,1277985),(1660,132503232192542),(1662,1121528814205984944),(1663,69521278381153046150840435),(1664,3357573164581626568718),(1665,1040432681274703918),(1666,11806956639300933353504),(1667,12765628834750780792858),(1670,131957033476281),(1671,13355929156955920621615),(1672,14630494238),(1673,1121523315976298665),(1677,66528171884635),(1680,126449676247070),(1681,968375087236817043),(1682,1855545174051389472),(1686,96768768655499),(1689,15771516958),(1691,74962256293718159898493070),(1692,1121528814071316649),(1696,12618036865563303231567),(1697,119311374590104),(1700,96768767614991),(1702,103916131229846),(1703,12322785372643577421855),(1705,8117490733720645378202),(1707,4169446096401324277792),(1710,1585317101915709472),(1711,9150666051479267508390),(1712,297137347494716228791800496162),(1713,247606446115881703097323814922),(1714,1053967119656853683),(1718,13577884630811243511856),(1720,2957639),(1722,8597025012095827361942),(1723,124806650757288),(1727,1080966170586767418),(1729,1116992770998689846),(1734,6899906541816393212058),(1737,85222285762590),(1738,129204361732238),(1739,129204361674891),(1743,968374535332282392),(1747,1040432681274720431),(1748,66528171753532),(1750,7651278878),(1754,11437499272096421175318),(1758,98967590600782),(1759,1035927975088218151),(1761,968376736571383955),(1763,117657945956491),(1764,6862873409089941487648),(1766,960756330244685100811729256480),(1768,6174670880),(1769,1035926881885814886),(1771,11437373169657520111647),(1774,11437373171306787553299),(1775,1585333595462557769),(1776,968367938397724810),(1778,428),(1780,36272091640008663909163026),(1782,136349642858526),(1783,98967926202398),(1784,413),(1785,1121523313090437255),(1786,14362001441),(1788,5050916747929369045411188029202582),(1789,639009),(1792,1121528813870252205),(1793,432),(1794,321),(1795,15435874337),(1797,1121523314298642585),(1800,1121528812863561843),(1803,6863017558368784269427),(1804,7870322672225898957079418149060642),(1805,1010267275345448851108805279782),(1806,747804643539490373091471999016),(1808,1630361895557537869),(1809,1612345298024603689),(1810,1121528813870227632),(1812,80273610948641),(1813,411078048925814595148352666896638757109794),(1815,129204428857483),(1818,3959816224),(1820,1121528814138876077),(1821,12470512453119216607250),(1823,1121530463808970936),(1824,3959832618),(1825,297137347494716231541116469282),(1828,4026990623),(1829,8634112156672665083962),(1831,91277847448039477437923375),(1832,66526628208720),(1834,3357667741823068790806),(1835,12765664863547799822362),(1837,10884029392041627942946),(1840,15053083657681976754216),(1842,891425031574052344718489354278),(1843,1121528814138876109),(1845,1657386792460812336),(1846,11585037196439035723823),(1849,208914994651196),(1852,842273747645841542),(1853,15975272211790069809183),(1855,487304290122605574901487157182466651111458),(1858,74962256293718160435437736),(1859,4560929806862309745321056384879668932037148706),(1860,1040432681274704047),(1861,103916131229862),(1862,86441553765684210439553055),(1865,1116992773615460380),(1867,136354072559709),(1868,66526292607008),(1870,1116958681439920143),(1871,75264229273503114548084790),(1874,5903665253400881897533),(1876,104576326557677776622018591),(1878,1121528813870096557),(1879,62129386946608),(1880,9150666050919712808993),(1881,55315034689386229911437448),(1882,69521204589650608743833750),(1884,100617059377294),(1885,1040455772025577647),(1886,517964540790104090),(1889,12765664862997775466522),(1890,9150638968851158327395),(1891,8855419025868774957083),(1892,62128581468192),(1897,1414190210337841178),(1898,9187577559522083528914),(1899,206716307021912),(1902,1121528813870317752),(1903,8043744286519219970071),(1905,517976086736068650),(1906,47834259308566),(1907,1044962122311319761),(1910,369),(1911,62128581632032),(1924,1693419987324821559),(1927,851283145185796126),(1928,131957099700302),(1931,136351656296505),(1934,111829881506892948957519927),(1936,594245071879327059109264850984),(1937,1085496168627544240),(1938,128657491050589),(1941,1666398390298886194),(1942,108203104088588605979025455),(1946,8855491099955487432747),(1947,102258474082319),(1950,1245217),(1952,981883686357368922),(1957,10469744718),(1958,131951865233501),(1962,14020606488578863251516),(1981,1040455771018895529),(1987,1117024663345430617),(1993,7674638251770004988040),(1995,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xefe47188e115a1 0x21e462e8c2110e9 0xf4607b827c879f 0x3e443f826f1191) (w 0x18c21e9c0f9119e 0x22fc42942c18582 0x3b945b581b687df 0x251c61283e10102)) (q (w 0x1eb47c38917114e 0x14146f287891be2 0x28dc56280470a06 0x243c60c894c87ef) (w 0x1f044bc826e880b 0x2f5461244079022 0x251c23a84e1020e 0x3e1c1fb8917114e))) (q (q (w 0x37943c48df10f5a 0xf4c12f43f78a0a 0x18042d083328813 0x32842c780810b6a) (w 0xdbc5b58c050846 0x30941f08b1f08ea 0x11e44c9440b92f2 0x97c1e98404881b)) (q (w 0xf4e10c8c4a84bf 0x21ac439848b0d7d 0x28ea207c8691452 0x203c3a68df10eae) (w 0x23541ed88cc8863 0x11265b984308867 0x113e0dd81b90535 0x1fe2005c00b197d)))) (q (q (q (w 0x9dc63b44518fb2 0x12061cc899888af 0x15ba24bc5cf00ad 0x282224dcd110732) (w 0x3a220d8c1b105e2 0x28ac48b42f186ce 0x396c33744a3984a 0x129e083888c894b)) (q (w 0x3112262c2b115c5 0x3b5c4a344c79882 0x82458884568993 0x374422e853888af) (w 0x38c03b845689b3 0x37943858ac50332 0x13f4084820e89c3 0xefc2a48ad11b92))) (q (q (w 0x1384104815311e2 0x30541578696841f 0x1d8410788e31c6a 0xb64659420f9c06) (w 0x13ce1d18c9289cb 0x19cc6208bcd159e 0x220c11088f107fe 0x37944f3815319c2)) (q (w 0x37c43f98e030ec2 0x6642a484d88a3b 0x147426ccde50e16 0x203c50c86330b5e) (w 0x1394466451d841e 0x224449488e3126a 0x1d84319820f0a3a 0x83e1458e030e8a))))) (q (q (q (q (w 0x346c4aa8ed309dd 0x54c39b853b0836 0x19b453882710916 0x16bc107802b1bea) (w 0x203c50c874d0c66 0x106e286849e841f 0x152456889391656 0x35745678a350566)) (q (w 0x1c2c4dd88e511e2 0x2142278de513ce 0x380c398820f0632 0x1efc2c8895489cb) (w 0x1cdc21080f704fa 0x9c424583e3033a 0x13940158df514e2 0x1c2c4078a190b5e))) (q (q (w 0x2142278de50f3a 0x380c398820f0632 0xe4c32281fa833b 0x311438e85dd0cea) (w 0x180435287cb093e 0x1086159801f04fa 0x86421580211435 0xa6c1bd86770eee)) (q (w 0xacc158842114b6 0x2fd41bc814f0296 0x24d45678c990e0e 0x674494866d11c6) (w 0x83c18c8085089e 0x1e244f387610e62 0x379470187e70e16 0x67631985af101e)))) (q (q (q (w 0x2a84552420f8d62 0x23c44758a2b1bbe 0x35742a4817d11ca 0x13641bdc153029a) (w 0x203c50c819d041e 0x6760d48de513ce 0xd1446687ed0c81 0xffc2b38acf1882)) (q (w 0xe644f387611c92 0x24d46f28e031c6a 0x2244494866d11c6 0x145c20b419d833a) (w 0x2f3454f869b0746 0x220c4128283168a 0x23c43398df10fe6 0x27742f887ba841f))) (q (q (w 0x4f4071810d0216 0x29ba085c20914a2 0x2942141c8db0732 0x2e844b2441781c6) (w 0x25641a284d48857 0x25d4382874d12d6 0x13961cc89d489ab 0x3a241528bef10c9)) (q (w 0x13be163820914ca 0x54c1cc841709a9 0x1ac40d881c2882f 0xa246968a89054a) (w 0x23220d8c2c70412 0x70e46f89171902 0xa264788221153d 0x2e6426ac4170631)))))) (q (q (q (q (q (w 0x145c78b8b448a2f 0x145e0ce88df0732 0x131670184c51c69 0x37ec0ce85171211) (w 0x1194270419d833a 0x374438587890632 0x11d460c8de51382 0x220c46f88f111da)) (q (w 0xa5228bc8e311ca 0xc62214c2450852 0x10aa28ec70709c2 0xc640e681090412) (w 0x30644e08e991996 0x242449a893108ea 0x13540a989328857 0x10ae0ce85170856))) (q (q (w 0x135646f80a111d9 0x26d228bc89d0db1 0x14a032c0650a22 0x2abc13184b10996) (w 0x1362029c1b309ee 0x98e0a98de50f4e 0x98c48b84e51191 0x67421584d502a6)) (q (w 0x38c1c880528963 0x2d140c981cd0a86 0x374427e8ccb0e86 0xb641a786470ec2) (w 0x233470184751832 0x242447189351262 0x6a40ce842b0962 0x235c0328c2680a7)))) (q (q (q (w 0x227c47689130a3a 0x212c4ad8931127e 0x31e43214065833a 0xe64682419388ea) (w 0x12c60a9851c8857 0x1192265c91711e2 0x30646e889a30f12 0x11d428e8e031bca)) (q (w 0x12c625888e51106 0x38ac3bb842910f9 0xd541ac839503a2 0x134c5dc82b700f2) (w 0x380c5c783190e62 0x237c5ff838b09c2 0x132c258890b1112 0x224a214c3210b5e))) (q (q (w 0x2f2c56581090422 0x13f466581cd0632 0x242460c8e991382 0x846214898b126a) (w 0x222214c0a100c9 0x29dc3d38911084a 0x379400c86b101de 0x242c1c58c27171e)) (q (w 0x144428688df1112 0x23dc78b86471842 0x10a45ff89171192 0x67402980650422) (w 0xd3c2cb88e2884b 0x8442128935119a 0x14e0328053033a 0x1962d085a30c7d))))) (q (q (q (q (w 0x19c6e38e8b073d 0x287c22b897f00be 0x67610482ab14c2 0x1622029c1a900a5) (w 0x2cea108c46d0aae 0xd4c36f839f94ae 0x312c50044258422 0x10a61ab835303f6)) (q (w 0x84422bcb7b1675 0x10a460a875f13ce 0xf1435282190e3a 0x1d1a214c39901ce) (w 0x1a8a258c2d5084a 0x3a22265c8450952 0x13663b082c70e22 0x222448184c71c69))) (q (q (w 0x131e042807f1216 0x31046d4891d0d91 0xacc15883990ce6 0x1d84263844f06f2) (w 0x37c43ff8e030e62 0x14fe35b80528a73 0x157627e8a1111c1 0x13ca29cc5390e0d)) (q (w 0x2d143f985110742 0x8844418df10512 0x214a279c8f10ce6 0x1f6c0c9455f84fa) (w 0x2cc33a8be88327 0x240c300849f158a 0xe543f386d90dbe 0x11dc23c807f00f2)))) (q (q (q (w 0x2ee4407835506b2 0x158626989c10082 0x2d722b1c4751381 0xd3c34a88cf10fe) (w 0x161618383188aef 0xe541c982bb0949 0x2e9c48189f08b4f 0x1fcc39884c9089e)) (q (w 0x380c07b82b30562 0x2acc383859d1be2 0x2232264c505010a 0x2043d687410422) (w 0x28dc5598df1158a 0x141460c84c88b5b 0x1ec04089fa8993 0x27dc51b82b90576))) (q (q (w 0x1d5c09a81928b7b 0x64e0428040826b 0x1e322e3c399116d 0x19cc32f848705aa) (w 0x20443f48df10fe6 0x132e26588f0890f 0x3a2418c8da91485 0x2d1437382af068a)) (q (w 0x12a42f3ce0312e2 0x23b22f8c5430a7e 0xa0a2f9c8df1dde 0x1b9c74981451b52) (w 0x132c2548e03168a 0x23c2141c5f10a86 0x21452d45f19456 0x17c4515891712ae))))))) (q (q (q (q (q (q (w 0x37c470187ad0e62 0x7344ec81e70632 0x164c5cf85e5178a 0x17de47082888be3) (w 0x229c46d80f90b59 0x1eb40e18a2b128e 0x7342fb8df10eae 0x14fc2c98b9f0be2)) (q (w 0x17e675d83188be3 0xfac5ca85211761 0x28ac251895a87d7 0x1eb41f581cd0947) (w 0x309447943eb9be2 0x37c43ab87ad0386 0xa0c44a85f107d6 0x29c2141c54300a6))) (q (q (w 0x5c62a1828302e2 0x3264227884f0841 0x5140a7814b14b6 0x14e428e8085159e) (w 0x37c43d685af1e96 0x290c5f88e030e62 0xabc1a28e890632 0x179c4b88b450dce)) (q (w 0x14fc26584a91c06 0x25cc44242838c66 0x13f42ae83911796 0x147409f86e91b52) (w 0x7fc52f43eb91e2 0x2f2c4428483008a 0x86c27e855d12ca 0x214c3f686ff0f92)))) (q (q (q (w 0x14b42d7810907d6 0x147433988e502e6 0x20443f48df10fe6 0x2c8458241ff91e2) (w 0x2b3c10781ff11c2 0x1d844f387f31882 0x380c61186731be2 0x18cc2d788df11e2)) (q (w 0x7c07f41ff8b26 0x86e2788ba0841f 0x106423484d90f15 0xf6409e821b0a82) (w 0x42c75d8209027e 0x1eb42128c148217 0x10a4107413d8eae 0xc64042857b14b6))) (q (q (w 0xe640a7814b0216 0x229c48b89570a3a 0xc842c985af128e 0x42e26d8e030e62) (w 0x18e50f806314c1 0x17421a82c71625 0x86c2a084af00c6 0x138475d850f027e)) (q (w 0x9fc0fd420f8b26 0x26f42278217003e 0x15ec52d814f0296 0x16bc29c851d010a) (w 0x9fe70187310642 0x240c209801f146d 0x22c462282dd098e 0xe6471a8c411c82))))) (q (q (q (q (w 0x242c4448911048a 0x9fe6f8875704fe 0x42c13f820f0631 0x14fc02981710c66) (w 0x83e4468b3a8217 0x8440a7819505e6 0x229c48b851d0b5a 0x1c2c6f887ad128e)) (q (w 0x2bb41f843eb9bca 0x325c18c83451d76 0x2c142e683eb04fe 0x37c43f9810b039a) (w 0xa0c0ff85930c66 0x42e029853f02e2 0x2e7c2f28ee717bd 0x42e29f85930216))) (q (q (w 0x87c1a382410e69 0xe6460a8a751c82 0x23c446d82d913ee 0x70c3198947114e) (w 0x14fc6f88757171a 0x13cc16641718216 0xd6439a41ff918a 0x31045d488cf10fe)) (q (w 0x9fe3398c81182a 0x16942cf83cb1481 0x52c00284210f26 0x113c64c801f029e) (w 0x2142bd8a5b0e0e 0x1eb43ab8acf04fe 0x20443f48df10ffe 0x38d426d8e030e62)))) (q (q (q (w 0x70c5c6817103fe 0x18cc029852d0b5e 0x14fc0858df10eae 0x1d5c264827e83ff) (w 0x17dc71a8df10ffe 0x7340e18b8d02e2 0x42c6f8875703fe 0x42e29f85af0c66)) (q (w 0xadc09a8981052d 0x23c44ad8a69010a 0x5c618c88a7122e 0x7fe46f856311d9) (w 0x24fc4a9842114b5 0x32640a7814b056e 0x15ec567859d089e 0x1cc42d780850a3a))) (q (q (w 0x9fe6f887ad1c06 0x242c44485611225 0x5c40ff827f0507 0x164c2d783070632) (w 0x256a0b8c10b0a7e 0x2db20ffc8db031e 0x2b3c16683ff0576 0x237c47688c50be6)) (q (w 0x1eb43ab88e51106 0x1c1c337427f9be2 0x85c36c871b1206 0x322c1ca839301ea) (w 0x311c16683ff0116 0x227c49f88d718da 0x1b846f887571226 0x168c563408b9022)))))) (q (q (q (q (q (w 0x15dc60a43078b42 0x2b3c6128c19097a 0x1ffc3ed87ad0eae 0xf2e2d7808b1be2) (w 0x39241de82d90b4d 0x222478b88c911ee 0x37c43ab83cb1216 0x16bc04588110dc2)) (q (w 0xf2e2d383fe8117 0x5c40ff808b04fd 0x2aea045c53f0216 0x156c528817501c6) (w 0x157a085c399028a 0x22a0b8c93b1136 0x143459d408b8352 0x7fe1088acf093e))) (q (q (w 0x9fe1048ad31779 0x14e04582e300a5 0x66a045c1b10631 0x8ac44f41b181ea) (w 0x27c56243eb8372 0x3bc13e409f946e 0x256a1f8c09f01ea 0x251c45389170326)) (q (w 0x23b479b80408843 0x3112257c8e51106 0xde422784c79206 0x2dcc66f43798332) (w 0x11bc15a86c68993 0x31b41a7818e856b 0xc6411d82a288df 0x2ffc2b1884a8547)))) (q (q (q (w 0x132c38382828997 0x132e36180bc8507 0x54c48189290db1 0x3c421e8c5289b3) (w 0x10f600c8ebd1d52 0x240c270c07b0331 0x2d141c986d9113a 0xa0415c82bb01ea)) (q (w 0x1d6c46d89f70b7a 0x10841b78319039a 0x25444538947122e 0x37c43d6895b11e2) (w 0x37943ce87890e16 0x732140ce030dce 0x312407f43838706 0x1c1c1bc814f0296))) (q (q (w 0x132c18c857b19be 0x1d5c19080bd002a 0x1cc46f2870b1be2 0x24fc44f89131c06) (w 0x311c659442189b6 0xe0c21088f511ae 0x1d5c489889f127e 0x20443708df10f5a)) (q (w 0xb743b6442180a6 0xd3c5d983ca85bb 0x225c46982d9059a 0x37c43ab894d126e) (w 0x26221e5c8110dc2 0x306c5688acf0a1a 0x238c46f86730a92 0x1ffc3d688e511e2))))) (q (q (q (q (w 0x98c48b44f19be2 0x143c15544f3926a 0x3a3403b8319058e 0xaae6f2870b0716) (w 0x1d04458835919e1 0xe6460a8c410d92 0x24a4339821103fe 0x1d5c31982ab1122)) (q (w 0xaae6f887ff0f5a 0x5415581eb0b8d 0x18cc27884f3017a 0x2332155cdf10ffe) (w 0x13cc0e182631902 0x1d5c31984f10556 0x1b220e1c0531be2 0x1adc0e142ab928a))) (q (q (w 0x240c36c41c38bf6 0x282c32c895889e3 0x1d5c3ac874b13ea 0xd6436744f38732) (w 0x233c02482691882 0x139453584f31492 0x54c2a4896d13c6 0x13965cc83990ce6)) (q (w 0x14342888b5d0d35 0x265c3ed87f30ffe 0x23a42e786731be2 0x239444188f111da) (w 0x3b242a482808a43 0x265c498428192b6 0xc6229cc9df125a 0xa0e029875b0506)))) (q (q (q (w 0x24a449884491199 0x73414184e50abb 0x19cc1cc85390a0a 0x2692141c0530502) (w 0x132c31c81cd0706 0x1eb43ff83190d92 0x10846f88e3516e6 0x14b414086730732)) (q (w 0x70c02985210506 0x14445ae42838bf6 0xd3c4cb88cf10fe 0x1f6c3ff855318da) (w 0x37c42b38b450796 0xa0414186730732 0x70c2fd80530a42 0x374430e847a8387))) (q (q (w 0x1dc43f681ff0236 0xa0639d873d0e7e 0x14343b78e211ba1 0xa2434d83a316da) (w 0xc841a783ff0bae 0x197c05c828105be 0x1fa45398c410baa 0x1d844f387f30f82)) (q (w 0x37c4408880f0c66 0x380c3398de5144e 0x23ac4748e4b0a42 0xa06472888311e2) (w 0x251c5d484b10cbd 0x187c3034283914e 0x19ec3a342898482 0x229c4a38283084a)))))))) (q (q (q (q (q (q (q (w 0xb543b684128507 0x2c2453a814f0296 0x229c4a3831914d2 0xa0c48b438392ae) (w 0x87c40887e90642 0xa0e71a8399168a 0x236c1e5c3470e69 0xa241c1828b0506)) (q (w 0x279c3ff8a73043e 0x163c4078e35168a 0x25444ab8de51be2 0xe643198947114e) (w 0xa0e02981c30502 0x155c1aa83590555 0x38d42b38b450ffe 0xaae44d83991be2))) (q (q (w 0xe0e2878c671571 0x53c0a581bd1871 0xe0c18c8b0914ea 0x18542d182730556) (w 0xabc1aa83590d92 0x37c471a8b450ffe 0xe6431980bd002a 0x21fc2ea81228707)) (q (w 0x2ea466c88d3119e 0x154c1a7835506b2 0x1fcc3ff87c10aae 0x20442b38b450556) (w 0xe0c33983991be2 0xa0431982830ce6 0x214a091c0530386 0xa0e5db86171586)))) (q (q (q (w 0x25444ab895b14f2 0x1ffc3ed8947114e 0x226c31d42ab9be2 0x163c2ea438392a6) (w 0xe0c250894d1e42 0x1b242ab855304e6 0xaac3398c410ace 0xe6471a8c15043e)) (q (w 0x1d5c3f987ff0f82 0xa040918df11022 0x181a091c1c300a6 0x1cd20e1c24104e6) (w 0xd4c39a424184d2 0x39c6554281843e 0xe0e15782a28557 0x2f2209c50f0681))) (q (q (w 0x9f43cb410d821a 0x48c3584421892a 0x7fc00a827c88f7 0x24a46f887ad017a) (w 0x54c0a7814b1122 0x23e0478318892b 0x2c6c0a881f5141d 0x231411087d91bae)) (q (w 0x48c02988e911c6 0x37c43d6837a83eb 0x1082110cbff11c6 0x341c14a853b0a9a) (w 0x643d3807b083e 0x2b146f2870b0332 0x238c475822111be 0x136c091847b1106))))) (q (q (q (q (w 0x541e983188443 0x20b408480bd0826 0x2d141a2835506b6 0x24d444889291c6a) (w 0xe640a9814f0296 0x14c11083990822 0x24d424a8bfe86b7 0xefc1cc841102a6)) (q (w 0x16a1adc05306b6 0x16e2a48ad109fa 0xdee67081531909 0x6404485471199) (w 0xc940de80b10092 0x2c7445881991612 0xc0c08c837b158a 0x136c1108399182a))) (q (q (w 0x1d5c5c68de50e16 0x8861ad847b1be2 0x7d64788c4103e9 0xdec3ec84431199) (w 0x1b8411081cd03ea 0x379440887570e16 0x48c171835b1be2 0x18046258c028247)) (q (w 0x1d5c620807910fa 0x13c03041f59be2 0x18665084690876 0x8862d285a30d91) (w 0x1d0c51b80b51445 0x5d60ba81988607 0xd6e30c843f0c79 0x11ca091c1a90245)))) (q (q (q (w 0xdee0158df50a12 0x40a1adc35b093d 0x323c313883d1046 0x2092081ce011646) (w 0x1abc07588a51c6a 0x2f3418c834517ea 0xabc1638627039a 0x178c5588b230206)) (q (w 0x62a081cde50e16 0xaa409f816d0136 0xc5c26b8ac517d6 0x13dc76e8b0701c6) (w 0x3794385851b174a 0x48c20e82291282 0x19742458abe8137 0x2c1c1a28671168a))) (q (q (w 0x1c6440887e91dba 0x26c0e68ee70b1a 0x48c2f1810308d6 0xda4354409b8d7a) (w 0x206435441038d0a 0x323c157883d0d0a 0x26c2f18e011562 0x12a459942a98246)) (q (w 0x4fc499431799a2 0xa1c18c83170316 0x33f465e8f230302 0x1344354884d06da) (w 0x1a0c549851b099a 0x1ac4154894108fe 0x26e09185e30136 0x606398844f1469)))))) (q (q (q (q (q (w 0x244c44f893f0359 0x24aa143c98b1096 0x3bb4183425584aa 0x105c3db896c8553) (w 0xc5e23a88ed0732 0x7ac1cc84f31a09 0xc5c1dfc91311be 0xaec1de43179316)) (q (w 0xa941b0825487a7 0x2d9c15788eb1d12 0x8242e685eb0c86 0xefe1df890884ab) (w 0x212c6828c1b157d 0xefc6f8851d0eae 0xb644ac4317862e 0x380c23a86e711be))) (q (q (w 0xa1e62f898b050e 0x212c4768cc511ad 0x104e60d88e2877f 0x1eb427b89f50a6d) (w 0x7342c480e300a2 0x110c2a48e551782 0xd1c26c441782a6 0x2d1415d82b901ea)) (q (w 0x23345e089f70b7a 0xaa41cc84171122 0xe6420b44218826 0xefc20984211212) (w 0xa1e04d8317050e 0x2d3a18bcd7f11bd 0x15e41fc840116ce 0x381468243bf8ece)))) (q (q (q (w 0x98c33344178732 0xf4a131c98b062e 0x2040d843d38696 0x98e1318c1a8363) (w 0x1ac4210c481125d 0x24a444881230d1e 0x98c21dc8e31262 0x2b9a04dc09b050e)) (q (w 0x28dc0e6845d15ea 0x37943ce8c1b1582 0x2aa2131cad109fa 0x2f741f984b5002a) (w 0xa1e57384f90f4a 0xa1c0e680f7187d 0x53413180e3032a 0x11c427e85731c22))) (q (q (w 0x306c568870b0f4e 0x23a446f85491bca 0x348a131c8e51106 0x152448a428786c2) (w 0x48c13181530732 0x28e460388d0887f 0x2504239c2c708d3 0x2a44326447b836a)) (q (w 0x13f436a8af70c2a 0x1ffc235846d08e2 0x15246f88c1b15a2 0x11fe34788e511be) (w 0x1092239c1b508e5 0x282c3d68357073a 0x226c49d88330e9a 0x1e8c38289690cd2))))) (q (q (q (q (w 0xc640428e8d1a02 0x1ac42a4815308e6 0x25846de439d839a 0x38c0b344739472) (w 0x201c0cb87510906 0x11cc18c82450702 0xe640a9839d1222 0x73435881b50a92)) (q (w 0x38c4f3844a82cf 0x11ac72a8589032f 0x15240e6865302ce 0x11fc0a983990886) (w 0x59e091809b087e 0xa2c14086691059 0x6d649488910c66 0x99c4498d2311a1))) (q (q (w 0x2d540da86c31c5e 0x13e20dac345055e 0x16a429180150caa 0x38c212882d01fe) (w 0x15ec158814f0296 0x136c0da83190e0e 0x242449488910642 0x305471a821f0f5a)) (q (w 0x6d66f8875711c6 0x1b6c27e857d0d65 0x17ec0da81cd080e 0x1d5c494889111c6) (w 0x37943ce87890ffe 0x24b46f887ad0422 0x26c09186bd1212 0x52c3b641b582ce)))) (q (q (q (w 0x11ec0914381829e 0x20b40848df8873b 0x24a44488345084a 0x3fc3a08456880f) (w 0x296c058814f03e6 0x25a44c08bf50332 0x101c60a89d70eae 0xac457187b90422)) (q (w 0x214122872b0566 0x136c329839d0632 0x24a4448892d0642 0x24bc47183991212) (w 0x48c04d81b50d62 0x15f4083439d82ce 0x13fc10886b3093e 0x1ffc3c484fd0a06))) (q (q (w 0x379412887570f5a 0x73409683e11be2 0x24a448481b5073a 0x59c471892d1122) (w 0x3952083c1230136 0x59e23a8c25032e 0x13540cbc15300b5 0xa541e18600836b)) (q (w 0x107c3858aab07ca 0x37944c986091ba2 0x23a446f831711d6 0x6d21cec8e51106) (w 0x223408a41b5820e 0x3c421e8ab504fa 0x2e3c2a2804b0032 0x2e047548c270716))))))) (q (q (q (q (q (q (w 0x1e742fd84d502a6 0x1fa44618de50f4e 0x452203c48b1022 0x127c446840507be) (w 0x12c00c80f104fa 0x309c1c58b8f0a8a 0xe740a98b811d52 0x1fa448d88c3080e)) (q (w 0x3794408879d0f4e 0x26c0da81cd0916 0x1b4404f4115820e 0x109428c846307f2) (w 0xae43cf814f0296 0x8441df84110576 0x1a3c1cc8e35182a 0x374425e89291122))) (q (q (w 0x17ec6f287891326 0x1eb43ab85fb06de 0x1e743c48df10fb6 0x208204fc8911bca) (w 0x2bc40bc8c150b9a 0x140c20541b58732 0x6d4497436f839a 0x264c3ab84fd013e)) (q (w 0x262c48489311be2 0x26c08a88e3125a 0x66a04fc1070246 0x28543dc89a3117a) (w 0x110c0e641158f5a 0x101e04f86b0873b 0x254c306811f0fe1 0xe642a4816702a6)))) (q (q (q (w 0x166a08fc4d502a6 0x30544ba895905f6 0xae43b089a30dce 0x29e457088090576) (w 0x242c0f583991e22 0xc8408f89111226 0x27c083840709aa 0x365475c8966823f)) (q (w 0x27c08f843a82cf 0x98c471409f820e 0x2141a38378820f 0x233421881b1182a) (w 0x37c43ab89291212 0x380c3988de50e16 0x2e3c01e8abc823f 0x309c1c581530032))) (q (q (w 0xf62fd8107023e 0x232208fc3170825 0x13fc07888c30712 0x122c07c8ec304be) (w 0x65c00c81cd1236 0x1574613838b02a6 0x1e9c3f4803d023e 0x26c0918de51022)) (q (w 0x4b201ec5fb013e 0xf4358412d9dbe 0x41e0838122807b 0x54c228805b0399) (w 0x97e6f287a70e16 0x5c4164263820e 0x124c27e852301de 0x120c46684db1daa))))) (q (q (q (q (w 0x73424782e6802f 0x19c425d8797002e 0x70c3f0866307e2 0x27dc16c858f1826) (w 0x24a448488cd125e 0x41c131892d1122 0x29cc40887e90dc2 0x13d200bc123101e)) (q (w 0x3b7c07c8b390ba2 0x13f425e8bbb01c6 0xb642de80e90b1e 0x24c42ae89931ba2) (w 0x24a44c58909119a 0x47c12f892d1122 0x1f043f48a73002e 0x48c3478811101e))) (q (q (w 0x5e01e809f0136 0x136c5688e3b154d 0x3e444684e6820f 0x1e4c08381cd07c2) (w 0xf0c0d8800504fa 0x1c2c3ce82951aba 0x37c46f2841f0f5a 0x23a446f88c511d6)) (q (w 0x65c083c8e51106 0x3d02083c107073a 0xbc2d584d904ce 0xc941a583470a46) (w 0x4bc60a882d068a 0x37c43ab88910732 0x24246f2870b0362 0xbc09681cc805f)))) (q (q (q (w 0x41c4718909119a 0xbc0cb811e805f 0x41e017811f073a 0x224449484211261) (w 0x5c017811f020e 0x26c091868f007a 0x2fdc27b4017813e 0xf67128c7b1046)) (q (w 0x1e2c01e82af0301 0xcdc700846b1a9e 0x326c5c38c0912f6 0xf644ec831915be) (w 0x14a42f185930b86 0x164c4ec83191e6e 0x48c2f188df11ca 0x5a04dc2e30d6e))) (q (q (w 0xf643c1409f8d6e 0x41e4ec8ebb04aa 0xadc54a8a350fc9 0x220c47281070632) (w 0x15942a18540820f 0x29842e6821b00be 0x276475d8a1f00c6 0x1dc79b83190412)) (q (w 0x27c4758593020e 0xc5c47688df0246 0x35a02fc0170136 0xbc4254827f0366) (w 0xc646828367187a 0x1d5c09f85430a0e 0x14746e88993095e 0x237c091805f1be2)))))) (q (q (q (q (q (w 0x5c04d831711da 0x137202fc01705c6 0x2fcc60a82af068a 0x48c04dcdf10eae) (w 0x5d442a40d780be 0x4e2096cca9020f 0x150c44a8c250952 0x4e615b88ac825f)) (q (w 0x27742a0807700c5 0x21541578163112a 0xe640858d2d01c6 0x227c49f87ab16a6) (w 0x42e10485e901da 0x1e2c27b89a3175d 0x11d450b846709fa 0x287c031868c82eb))) (q (q (w 0x42c097817500ee 0x1b0c75d83d90436 0x48c2f485930412 0x150c44a812c80c7) (w 0x41a085c93f113e 0x24fc44f8ca91e9a 0x22ec1068b52820f 0xfa076c0ed076e)) (q (w 0x1164317828503be 0x1742a08499104e 0x10c03381630146 0x86c2e5403f800e) (w 0x28e072842880bb 0x150402e81e7135a 0x19a441a803f05de 0x41c076804502c6)))) (q (q (q (w 0xe6439582af0216 0xc8444f893f1e6a 0x17a42c98adf0b5e 0x18c18c80850246) (w 0x5c02f80d7013e 0xfc23a8138807f 0x5c2e680630632 0xfe04f80d700be)) (q (w 0xac452389690279 0x11439580a30566 0x3cd407688350732 0x16bc190889f127e) (w 0xf642e1405d810a 0x16840c0878b1a9e 0x17423a82b70272 0x276418c85a9010a))) (q (q (w 0x48c04f803f0b26 0xfe06b805f002e 0x84407b8741041d 0x10ac44f893f0b5a) (w 0x14746f887ad0eae 0x35c02f803f039a 0xfc20b8912807f 0x5c171805f01ae)) (q (w 0x1762e681d2807f 0x34b412981e7197a 0x1adc44288eb19b6 0x386a02fc6c3058e) (w 0x2d4c41281e7078a 0x23ac72580dd0cd2 0x28d407182b30d6e 0xc6479b87070af6))))) (q (q (q (q (w 0x18cc34785fd00be 0x1f04701888311ca 0x262202fc8e91022 0x2c542c786db0afa) (w 0x15e45df87c70ce2 0x13f427f85070a06 0x17c0e6826f07c2 0x1e243ce87c10422)) (q (w 0x379440887ad0ffe 0x239444188e91be2 0x48c319852d0d1e 0xb1c02a87ea80bf) (w 0x2b9a031c78f19b6 0x14f437484fd1c22 0x126458b409f8a86 0x3842031c0630147))) (q (q (w 0x18c09140d78a3e 0x74c010817080c7 0x3c2ba85cd0b72 0x1ba4235847100da) (w 0x7f421784fd1326 0x2d4c50984f903ce 0x664071814f0296 0x379438586c3146e)) (q (w 0x3e40887c10d6e 0x10c4a082c71f25 0x3c03b88dd18c6 0x19a404f83f300c6) (w 0xf5c2fe805f0d86 0x5c01f80d70146 0x24ec5af400f8246 0x540f380ff14b6)))) (q (q (q (w 0xac42278b2d16a6 0x53c0a580e30566 0x15ec2ce87570e62 0x2146f88e030e0e) (w 0x17f400786b70632 0xfc02f832109b6 0x2734374400f802e 0x10e6f887ff0eae)) (q (w 0x1502031c937041d 0x265420c81e71742 0x18c1f087af00c2 0x4fc3a080430a86) (w 0x66407180f101ee 0x1eb42968c99146e 0x37943c4870b1be2 0x18e40887c112f2))) (q (q (w 0xe642d681950821 0x20443e08979126e 0x27e446826e80db 0x2dac602827d11fa) (w 0x1ec021806d07c2 0x1e743c480630102 0x20443e089791bca 0x5c02f800f039a)) (q (w 0x9f2007c03f0246 0x2b140408a810e5e 0x2eec52b83c50336 0x1adc28988eb1c96) (w 0xc344428825008a 0x220c47285fd0d86 0xc5c4c984fd1ba2 0x20443f48de50e16))))))))) (q (q (q (q (q (q (q (q (w 0x1e743e08a7306de 0xc6425e87ad0f12 0x37c46f28811101e 0xc5c2578dd11326) (w 0x14b409188e911da 0x22fc6b0835a8087 0x1adc62485131296 0xaec15c830d1062)) (q (w 0x4d461284fd097a 0x24dc44b894d080a 0x1eb43ab85fd0d1e 0x265202fcdf10fb6) (w 0x1ba44a984fd1716 0x18e6f887ad184a 0xf7411183051e41 0x30542a982890cba))) (q (q (w 0x163c4ca81d31c6a 0x1fa46f8875712a6 0x2f2460c40e59022 0x79c03180e508ea) (w 0x31bc5a986b70906 0x17f464c8a3701c6 0x18e3618de50f12 0xe646e689030821)) (q (w 0x1d5c612889f127e 0x3966f887ff0f5a 0x87c15e89030e65 0x38d460a82890822) (w 0x227c4a9858f0732 0x38d2076cdf10eae 0x20cc624851307de 0x13f418681b51136)))) (q (q (q (w 0x3b423a8c19060e 0x3946f887db0eae 0xa2c03180810d6e 0x17c4078a730bfa) (w 0x5c01f800f0086 0x39c5af405f8246 0xacc158893f106a 0x15ec227859d056e)) (q (w 0xc6457580850e0e 0x380c3ab873100be 0x3c02181231be2 0x28da02fc017007e) (w 0x18e6f28789091a 0x27a036c94d00da 0x18c07b8741127e 0x1c2c64c8a370332))) (q (q (w 0x88404f40639bca 0x1ec13e83990422 0xf8460280630102 0x1e746f887ff0f5a) (w 0x1f044bc806d1bca 0x10c02f81cd1022 0x3e01f8017001e 0x30542c782890501)) (q (w 0x19a448888291c6a 0x2224485828b0d6e 0x18cc46f8df10eae 0x296c16a83808087) (w 0x1adc1cc891114ea 0x237c2ce81990562 0x380c3988de50e16 0x203c53980430632))))) (q (q (q (q (w 0x17e091890b121e 0x390445882d5098d 0x1fc1cc8e35051e 0x243c021831900be) (w 0x29cc44488df1216 0xd02021c123101e 0xbcc07187cb1912 0x1f046f2870b146e)) (q (w 0x240c43b405f9022 0x53c02f80a91706 0x163c20883451c46 0x24441cc8e35182a) (w 0x37c43ab88890d6e 0x73431988110f82 0x48c00b868f0086 0xcf2021c8df121e))) (q (q (w 0x198c167837717fa 0x6640718c6f0906 0x1fa46f2870b146e 0x52c04440639022) (w 0x18c05483990822 0x11435b89110b1e 0x243c14586c31116 0x18e2fe888911be)) (q (w 0x2d7c0e88cab1589 0x1e41ab8393072a 0x134c5dc882900fe 0x18c18c8aeb0082) (w 0x222448580170246 0x244c46f8df10eae 0x11e420140638086 0xdc44683df0ba2)))) (q (q (q (w 0x3b2415d855710a6 0x240c3a086eb1c6a 0x28dc0cc80f701d6 0x222446f890b121e) (w 0x244c6f2870b1022 0x2740548e86806f 0x53c0a581950112 0x38d476484110572)) (q (w 0x242c14580370732 0x243c6f887ad1112 0x1b9c6f2879d11be 0x73402189131c06) (w 0xde01f800f00c6 0xdc18c84c90081 0x237c44480431226 0xb8c01f800f1216))) (q (q (w 0xc0c562400f802e 0xd14071888f006f 0x13744d5803d08d6 0x237c4418cb11562) (w 0x1adc2c9403f918a 0x14b401f85290087 0xfe091809b0246 0x9f40db846d0e01)) (q (w 0x3014772807b185a 0x298c3ec81b10a06 0x231420483e101f2 0x239444188e911be) (w 0x1e743858df10f5a 0x9a44b840639bca 0x108c0f68d631322 0xbe4675860503a6)))))) (q (q (q (q (q (w 0x193c37786150b9a 0xb1c51c87eb180e 0x1b64a088e50516 0x15ec159890510ed) (w 0x3cdc0f886f311f6 0x23ac725806d0632 0x23a446f88c50d6e 0x1f04319868f1106)) (q (w 0x1cd2036c0a31022 0x388c6038e9f05f2 0x336453d8e350512 0x21fc02888d50b7e) (w 0x1f0431988d3119e 0x10c204ec28b1022 0x9a41e540e59276 0x30547208221043e))) (q (q (w 0x39429783991c6a 0xb6416387eb0c2a 0x1d5c31986b7013a 0x2761458df10ffe) (w 0x17bc32a802d004d 0x210c53d84f900e2 0x154c6e6402780a2 0x252c49d84630732)) (q (w 0x3b61228e40805b 0xb641f8889d005a 0x38c2278941004e 0x2141578145029e) (w 0xc6447d87070af6 0x1ffc3ab852d013a 0x1cc46f287891be2 0x1adc21c806d1c06)))) (q (q (q (w 0x9e06b80a307ae 0x20a41a286711419 0xb640d28c150cbe 0x244448788c90b1e) (w 0x35c03686b7004e 0x20443f48df10eae 0xe6411085ac804f 0xb66f887ff01f2)) (q (w 0x3dc3a084e104f9 0x8442d6888d180a 0x234c467840907c2 0x37c43d68979005a) (w 0x1f046f2879d0e16 0x36fc1c1406d9022 0x38d4720807703ce 0x27616c8a6301c2))) (q (q (w 0x734031806d1192 0x1c2c3708a73004e 0xfc6f28811101e 0x9e00780170246) (w 0x37c43ed827512e1 0x27dc09a893e807f 0x154c00140f19be2 0x28043108c250802)) (q (w 0xadc371811507d2 0xe6426d80850272 0x43c1d584348007 0x126427b8541018e) (w 0x1b22063c89507ae 0x1d845058c1516de 0x17345bb87e50fba 0xf5430b839914f6))))) (q (q (q (q (w 0x23543da86e5018e 0x10c5d18b0b0d6e 0x235c62f80030632 0x2324462887f00a2) (w 0x16bc01380170d1e 0x177a001c123001e 0x1adc4758af10802 0x30942a983bf0f8e)) (q (w 0x23b418b821107a6 0x14b434788e504c2 0x1f6c3d687570b5e 0x9c6f287891be2) (w 0x10e0018123002e 0xd1c134814b1871 0x39045e0837f0696 0x24fc0788399182a))) (q (q (w 0x1b9c6f88757113e 0x379438581b11c06 0x6d407240c785b2 0x11d46f887570326) (w 0x2dc444d40e58552 0x392078c1bb037e 0x31c60c80f109fa 0x16bc34780430d6e)) (q (w 0x48c00b80270006 0x148c11681b48087 0x30542a98829068e 0x6942248ec91c6a) (w 0x242c46f88891226 0xc6f887570086 0x129a001c123004e 0x84c62f85ad0422)))) (q (q (q (w 0x232446788c510fe 0x37943c48df10f5a 0xdc638888c8087 0xc5c3bc8211007e) (w 0x1eb4472888311da 0xb201bc0f91be2 0x1b8401b80e10372 0xb607c81851022)) (q (w 0x13240a5801b0111 0xb446f888901c2 0x10c53187d9008e 0x3794408870b0dc2) (w 0x1a3c2d78003039a 0x3c00b852d0246 0x6d42614003804e 0x231402888d718be))) (q (q (w 0x2ce200dcdf10eae 0x2a1a016c4bd044e 0x309401683f50146 0x23b410884fd07a6) (w 0x1a3c472888304c2 0x136c6f887ad0eae 0x9a4278402d8036 0x39045e0834b068e)) (q (w 0x24fc4fb8399182a 0x6c46f88757113e 0xde16c8de50e16 0x37c43ab81b50891) (w 0xaa401fcc1909fa 0x6c016803708ea 0x38d41e98282805b 0x222448984491d92))))))) (q (q (q (q (q (q (w 0xb4487890b11be 0x37c43ed87570036 0x10c036809c8037 0x1b8400d81cd00c6) (w 0xc6f288110e16 0x3c00b8123004e 0x26dc4be836c8007 0x5a00dc5e3058e)) (q (w 0xde001802d85c6 0x10e2c5817d1315 0x13dc27c849919e9 0x1b613e81fe80c7) (w 0x18a044c6831631 0xf642e440639002 0x31e02d892c813b 0x2322072c5110819))) (q (q (w 0x125c6fa40ff8e0e 0x7c44f786f2820f 0xac6fa80f90322 0x41e01581068217) (w 0x43e16a839b14e9 0x1b8451b8d490661 0x1dcc1f3412d9022 0x4be07c80f501de)) (q (w 0x1fc16d82d303ed 0x20443708a370662 0x9a410c8726826b 0x6543798a05009a) (w 0x15c209cc0ef01ea 0x1ee03d8199009e 0x6404386a50dd9 0x3a5c28280428033)))) (q (q (q (w 0x19cc64f40878946 0x2d6a09ec90f122e 0x9420a2caab0e2e 0x1644331414b95a2) (w 0x36d407184f482e3 0x380c3a28a2905b2 0x5d640887e90f82 0x21c45148a5918c9)) (q (w 0x71c3aa417d90c6 0x6460fe8318830b 0xc620cbc25d0631 0x81c18c41a584b6) (w 0x6fe1058318836b 0xc620e1c2a50631 0xab418c41ed858a 0x81e12c831883fb))) (q (q (w 0xc62104c2090631 0xa7c18c420b8542 0x2461458090841f 0xc62046c08d0631) (w 0xb0c18c42018402 0x86e14e83188427 0x2cb210fca6d0631 0x318418c42278516)) (q (w 0x9465ab8318845b 0xc62129cb510631 0x276418c42559a5a 0x8c6145823084b3) (w 0x2bca12dce850631 0x152c18c425d8516 0x986717831884bf 0x207a012c28b0049))))) (q (q (q (q (w 0x344c18c42638516 0xa06585831884eb 0xc62141cb4d0631 0x1c3418c428597de) (w 0xa7e5048318853b 0xc6208ec11d0631 0x26e418c417b82f6 0xa966d383188543)) (q (w 0xc62154ccdd0631 0x339c18c4095812a 0xaf66cb8318855b 0xc62161c5f50631) (w 0x37bc18c41db83b6 0x8ce1198318858b 0xc62163cce30631 0xa2c75a42d5987a))) (q (q (w 0xbbe2ac83188517 0xc62179c6b50631 0xf1c18c430392de 0xc362878318860b) (w 0xc6218bcb3f0631 0x25fc18c43259a6e 0xb06160831886b7 0xc621b7c42d0631)) (q (w 0xafc18c43778cae 0x9de13b8318857f 0xc621bccc0d0631 0xbc418c43819622) (w 0x4b6096831885e3 0xc620b3c1670631 0x9fc18c438388d2 0xe26277831884ff)))) (q (q (q (w 0xc6200dc01b0631 0xac6fa419d833a 0x21b442d81068633 0xe2e2f683d6820f) (w 0x2a1cdc505153d 0xb64795400b9aee 0xe762d78dad0b22 0xa245d48a5903c9)) (q (w 0xe7430b89cb03a2 0x1ffc3f487ed0f7a 0x20443e885d90bb6 0x2c0440980571be2) (w 0x21b442d85af10ce 0xc6443c850510ea 0x163478e859480af 0xe640838b44873b))) (q (q (w 0x1b04435410790c6 0x1e5432543ab8732 0x12ec2b6846b0b02 0x14146a085cd131a) (w 0x1e7418c82af1e12 0x37945a284ed0fe6 0x41c43a88671be2 0x21e44388c5d0732)) (q (w 0x41e091832110c6 0x37740dd80fb1081 0xdd40f889a70662 0x269c02488f886eb) (w 0xede44188e9140a 0xefe2d2859f0cbd 0x2ee41e98347076d 0x239447681e1056e)))))) (q (q (q (q (q (w 0x380c3988df10eae 0x321c2e68b3083c3 0x13dc1ec84830b72 0x1d1419880e309f2) (w 0xede40887c11c06 0x10c21e3c00310c5 0x17ec40887e9077e 0xf561e383cb85b2)) (q (w 0xc1eecb7310e9 0x17ec1ea81e107bf 0xede29183b683c3 0x8ec20c86150c25) (w 0x34447208aa7015a 0x19b4245852b02a6 0x1adc0a9c2d90632 0x7841f4c59914e2))) (q (q (w 0x1efc247817083c3 0x5c636f86d90c02 0x2b20f0c1e10d61 0x273456840ad9736) (w 0x37c43ff87570a92 0xc041a5837487df 0x1cc44b88bcd134e 0x1aba1bace030e8a)) (q (w 0xe2e45280890716 0xf5a013c02710c5 0x28e4118e110146 0x1bea1f8c3ef10d5) (w 0x3cc07d8159000a 0x1b9c3a18b1d06fe 0x5c1f840f39c06 0x78408380270d6e)))) (q (q (q (w 0xf3a00bc6b107d2 0x1292083c8790a0a 0xe541c982170372 0x1d145a28bcd1916) (w 0x20443f483bf1c06 0xeac43c41e185b2 0x5c29f88630d6e 0x1b9c64889c8842f)) (q (w 0xeae1cc87610e8a 0xfa607d81ef0661 0x380a1fac23d02e1 0x85c69944038756) (w 0x18fa10bc0170a7e 0xdc1ee4407856e 0x102e53883c68813 0x103635b83cb023d))) (q (q (w 0xc640a9839d0cd9 0x54e00b88110fd2 0xe76206840b0d6e 0x24c20a9c1530815) (w 0x20443f483bf0892 0x6ec1fa440d85b2 0xd1c1a5837d06fe 0xfa41df84030762)) (q (w 0x20443a286e70fd2 0xfd616c83191c06 0x8f415983470159 0x38d41d58549113e) (w 0x10345b98d5d1c82 0x17ec08f82d915f6 0x54c6f887ad1c06 0x29ea056c6b7073a))))) (q (q (q (q (w 0x229208fc5e31016 0x2d0a08fc11f06de 0x47c67b423d8a92 0x5c05683d51e7a) (w 0xda441e411f842e 0xda64528edd183a 0x211c76e82a71049 0xe8c23584fd0882)) (q (w 0x2ccc6e886e90742 0x239447188df0a92 0x85c00b809b1106 0xa9e08f80ad0d6e) (w 0xda67cb8e6706d1 0xda42d785fb07e9 0x5c056811f054e 0xfe45a740ad842e))) (q (q (w 0xf2a08fc781093e 0x85c71c83c70812 0x1b3a10bc0ad002e 0x3cc02683470696) (w 0x21b41cc8e41163a 0x14b418c85fb10b6 0x5c2153c1a9035e 0xdfc1df837d0376)) (q (w 0xec41a3834b07d2 0x100c3a286e70fd2 0x17ec1538e031022 0x16bc53882d90632) (w 0x5c10b80ad04ce 0x5c0a98216802f 0x2760f3809c802f 0x5d200bc0170d61)))) (q (q (q (w 0x21d401484fd0b9e 0x218c62e8107079e 0xc84091887910e2 0x274401f40ad802e) (w 0xefc001887510ce 0x20443f4840b05b2 0x53c0af403f815a 0x3e407081b905ce)) (q (w 0xb6418c8e030e8a 0x2cf41da80f2815b 0x2b443a885b0732 0x29cc33982890cf6) (w 0xefc32f8f1d101e 0x1fa42c78663091e 0x5cc18c82d91022 0x1e1c7038a7119ee))) (q (q (w 0x31ca01fc017007e 0x4cc4a640e18572 0x4ce0918a58820f 0x6ec44881551111) (w 0x393c1d78c8a829f 0x54e16c8a7503e2 0x214a0afc2d901d9 0x3842a741718802)) (q (w 0x21d44338e351516 0xfc2d7803710b6 0x5c6f887db0f5a 0x16bc0f08347069e) (w 0x63a070c03f0816 0x5c3c38a8f0942 0x5d60708a710732 0x2c6c079852d0935)))))))) (q (q (q (q (q (w 0x5e433d8b3d076a 0xefc70187450632 0x33dc0b988110fd2 0xb6472081bb0732) (w 0x1e1c0ba868f151e 0x3860708a71002e 0x390a029c05303c5 0x101c1a383a308f2)) (q (w 0x185c4d48bb9152a 0x16bc44188eb11da 0x1a3c6f887db0eae 0xc8400b803f00a6) (w 0x20dc4a9403f81c2 0xf741df8b73113e 0x20443f4803f05b2 0xfaa01fc01701c2))) (q (q (w 0xe8c09340538376 0x29c401f41758c2e 0xfc0768786831f 0x63c16c80e1002e) (w 0x3860918862807f 0x2f6437484bf0d01 0x264c2008af081db 0x1fbc0768b6d08f2)) (q (w 0x1a3c4cc83a11656 0xf4c472888301c2 0x23b401f8df10eae 0x49a070c01711d6) (w 0x37c41a383a30fb6 0x2ecc15b84d31772 0x38653880e081db 0x21c41388c5d0d3d)))) (q (q (q (w 0x2a8a093c8750632 0x63e03b857105c6 0x37c43ab846f1829 0x6e600b80e10642) (w 0x48c0dc8321024d 0x6e409180e100ae 0x264c08f8f1080af 0x154c2a485570c72)) (q (w 0x3b244f088bf0902 0x1e2471a868f01e2 0x37c43ff82211bca 0xdc43a41278732) (w 0xfc5a28347024e 0x3841cc8057002e 0x278416880f2824f 0x16042a48a9d076a))) (q (q (w 0x6a407886170ade 0x1ffc1cc8221035e 0x1e1c54783191be2 0xfc07080570d1e) (w 0xcba01fc127002e 0x21b4240405783de 0x38643a887310b6 0x2eb202bc0fb00ad)) (q (w 0x16c42f040f18eae 0x8fc15889a6824f 0x18041d7837e835f 0xa407d8ddd06ea) (w 0x226c4198e19076e 0xc840f881530662 0x380c37387450e62 0x20443f482d9077e))))) (q (q (q (w 0x5f20a9c34d068a 0x5c40887e90246 0x9e013803e82fb 0x18543628ccf0c99) (w 0x34e40bd823b19d6 0x1d5c1dc8bcd055e 0x9020bdcdf10f5a 0xd2c71a8e410376)) (q (w 0xefc3198597068e 0x9c40887e905b2 0xe843084027807e 0x37c43ab83b9179a) (w 0x39fa0dcc8110f82 0x6e41a381e18696 0x392c47481f1035e 0x18cc44188e511d6))) (w 0x1f047018731007e 0xf1c0171022 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,102262299164703),(2,1805962143481282566),(5,8523359631341660733606),(7,102266862567455),(8,98967590600851),(9,1053922586415644778),(11,15772106807),(12,23575307996202915569197066),(13,75264524642103368010842158),(17,59485062437019639940397353020015870024),(18,126455045496879),(19,837732756300873760),(20,14362787926),(21,1761313),(22,102262232055839),(23,41377110008945446260507161600385613855),(26,136904768463029),(27,12482510879),(29,486447589735653418),(30,616566985868115293249096302707),(31,16107651127),(32,34155843964615892427595790),(33,1585399024860200992),(40,119309226369078),(41,166042362306595),(42,1941675),(43,11437373169657520185351),(45,968323949811458074),(46,1049401942277414950),(47,16809309510845196514682129098534124401723709702154),(48,3724368744993824620565539639631362904876498950),(49,8523382168583398432918),(50,202317723639856),(52,1121499123834839191),(54,7139707792200955280325314242232326),(61,100955857984381888701390859),(67,12987624852555137998880),(68,1121513417552896114),(69,74962293187184317621485614),(70,9597706286),(71,9597673518),(72,78624343506991),(73,75264192456577260037800087),(74,102807424475166),(75,7969822186296669536399),(76,15089981642828127944736),(77,9187564043218864005152),(78,127558851551271),(79,67792960517181003908560911346530779167),(80,62128514523168),(81,75264524637602519377870963),(83,8744810635517526065198),(84,517972787932028935),(86,2373326680968297895664625150844946),(94,126456119214201),(99,69521278376587312035520538),(106,64987621918987124745617555),(107,1121528812796452979),(110,58830448975883),(111,11437373169107428753439),(112,72544182793598877959454750),(114,66528037380128),(118,34156139360230597164548128),(120,226511274049568),(121,14955579670786459701862723332285382684),(127,6714858063050825785370),(129,1121523862712033394),(131,8855491124144945102947),(133,767553956373754371656676270107),(134,1035946124077359225),(135,517972784979550255),(136,131946630225967),(137,117659959230615),(138,874050957662197947152369704974),(139,58830449360938),(141,66528171884636),(142,1080966727187955758),(143,67797402372311843970821542283622080588),(144,9187460449436949430387),(145,16644522015),(146,132503030833198),(147,2434166482744992814041768730624034),(148,102815948431406),(149,8892172917275247042606),(150,53194765430097064021450774),(151,193140409412957761349448032266),(152,66524480462880),(153,136351925051507),(154,156547669236452464418905822690118446866454),(155,9150666051479267237934),(156,2150190451166623591223145204506647),(157,9150639022727563731031),(158,111834788935304901993021490),(160,15089589791726120427526),(162,3724370105957341643801223475814954530979266632),(164,1117024664419754118),(165,34458075604196274656034848),(167,13356424557313582227491),(169,5050899382008069102475009088413728),(170,109412029908202684592807978),(171,143611321533501596293037899782),(175,517972784979566639),(179,1058446529826766894),(180,3221479453),(182,66497783078335928956305556),(183,3383607),(184,1837526379039268953),(186,61146921975065359761607173854265212962),(187,12214255649),(188,63779258589244),(189,338961285193281084883122515864211864010784),(190,1117019163908268087),(191,284756435538831614969550995487),(192,130869909538296972857040910),(194,9150666051473898553478),(195,23576673127328011427897354),(199,100953939658125458618834974),(200,100616656707630),(201,34155844108738227463258143),(203,129204093018158),(204,1288047087694594062),(205,1288047087694561294),(206,4746655840237035087315444272578606),(208,75264266383184935540662386),(210,129205167022126),(211,50033617788953),(213,10470228001),(214,19109680905698101652654307808546906138),(215,11142315362309238022189),(216,10551893424771143294983),(218,100616522227758),(219,2332724718724998253256490438705158),(220,163354147403327258089368422175683916349472),(223,127004801294382),(224,91819019944070),(225,96768433111086),(226,98416089710726),(227,124804368777350),(228,111234457600773039487164461),(229,18943669410320545996094440448819847202),(230,14362820694),(232,14905419600110310195234),(233,517972787999858726),(234,95117554827398),(235,99515601338502),(236,132502560792622),(237,53199119357155449502752814),(238,72846304004942242701181104),(240,3991996744684384869592982976155753736374108194),(241,569508637549623530247189553184),(242,194621209362531),(245,14630494286),(246,132503030800430),(250,2454419164255842100553733996929030),(251,264949393471234821048244518918),(252,1787947744971800582),(253,10847144912192706764806),(254,93469629595694),(255,15054128497742993547296),(256,127004935774254),(257,9187320822454533054599),(259,102815813951534),(260,127005875298350),(261,94019452526638),(263,97317987409966),(264,193519348719648),(265,11879653422),(266,1585329197348937760),(268,1823976541990764550),(269,97318256042030),(271,103915459821614),(272,25502195772),(275,569508639874070957905364803631),(276,9187564043225978699891),(277,1360149213027319846),(278,1040428282355720238),(279,8486484176280622923806),(280,72543223797119520024395823),(281,1040455770146414638),(282,9150666051479267647654),(283,1116992767105695774),(284,4132543599405718667321),(286,9187564043217253392416),(292,9150666024533783085144),(293,10994520702001000833034),(294,6369414462570566893675908771987500),(295,10994736881380184383498),(296,792727003308638254),(297,968374537145081902),(298,96768164454446),(299,75264524642080826546430066),(300,1044962122311065646),(301,74962256293718160435380270),(302,569508639911113083534466506799),(303,8892317018168329592878),(304,129204428562478),(305,75264524655623515695136815),(306,1053944578930204810),(311,2332732150294427396269865938714655),(312,16643981345),(314,1121523315976249390),(315,833264898251276334),(317,123617129618051872816644128),(318,1841990940500246534),(319,571984519989683820992238870574),(320,1040455773166034990),(321,64986515114352048893673518),(322,8523359627492966948910),(323,1121514516997644435),(324,1630361895557357613),(325,69521204589647310141702191),(330,409868250168680467),(334,6973711529760827613230),(335,1040432131183132718),(336,1085494515199189038),(337,792724803412148267),(338,1040432681274720302),(340,102816149495854),(341,14942015839136175546378),(342,80273945772062),(346,500915750973237375557923710987597578100770),(350,129203757473838),(351,1062952328007753774),(352,8892366574258851520558),(353,1085466478256726062),(354,98967925145630),(355,1040455770548789294),(357,75263602079690012673384598),(358,66524144861216),(362,6863013038273462165550),(366,19109741775203183226652356906829799434),(367,11289668611578937106450),(368,8486321985116822626319),(369,1794162),(372,100617462112370),(374,1080983767806574680),(375,8523238035799512604718),(376,9187518980838405644334),(377,1117019163975417902),(378,819754100241612915),(379,837768498751094899),(385,7453250304037310521390),(386,1116995521522630702),(387,202317723639887),(390,100616522113070),(395,842267148361449518),(396,704545),(401,481917599413043247),(402,74962256293718159294316590),(409,1747451636638908488),(410,792727004046802990),(412,66528171851832),(429,98967925907502),(430,11878760480),(438,75264524655623512742297714),(440,12766200791903456444442),(443,75264524655623515695046702),(444,132502292324398),(445,544997682620997665),(448,1040432131384459310),(449,75264524556531676422209582),(452,72846303991414397428719662),(453,9187564028380088311922),(461,66528171712568),(463,123323420558923465891250201),(466,126454307012669),(469,15975398314228970872879),(479,203417369485362),(480,8043757813818898055367),(481,10551947481160811274251),(482,15089589791725851959306),(483,102262299377696),(486,130872971697813208642543630),(488,123615874942204089880166410),(489,1441214006856851488),(491,14228750536),(493,4243233072146943696927),(494,1080896349316317214),(495,8855274888137154093088),(497,856757880895007686586643243027),(499,12027664488512367419398),(502,7651278881),(503,136895305048096),(504,1121516157942366238),(507,5030631857606245812110179667542047),(511,1441218405239021600),(513,517946396499173423),(514,1080990361251938336),(517,12483190842),(519,70730204191705493173559326),(522,1819518574713471015),(525,15053088154683460649032),(526,136903225057395),(530,7139655792371633129678117485674521),(531,12175256455500821782538),(537,579421831557859770564293869599),(547,11879686190),(551,166029410197518),(552,57494912166266087438690674832132268058),(554,950359589014364275),(562,3724613747799608054975243769990684050920300571),(563,1504246261309030414),(578,481935193746874447),(579,20106906193158668242829997537984053282),(585,12470404365078758055954),(591,1837523629186318408),(592,544998784414605372),(597,981902380739747955),(598,1859771),(601,981902925864427635),(608,12766128801383990583374),(610,282280554316432099319497441312),(615,522480784801194034),(617,62126165450784),(625,1540279456911474758),(628,1540278906820018198),(630,4026990640),(634,61484056442545548688442607980019204146),(640,103916332548273),(645,72544183234952194754797647),(651,2028377149487147582856308617043978),(658,1035883992542601231),(659,9187383873397796814996),(660,9187564043226314358899),(665,981884779694047264),(666,1558296054712647754),(682,1837523629790265373),(692,7785373756),(693,193519885656144),(701,355810211233259542),(703,4243161013453393764378),(706,614090803558139171936909811758),(707,193520221224992),(708,193520221159456),(713,15705333875),(715,3959881760),(724,9187523502030688821363),(725,9187564034427402395801),(746,113652235457531251960594505),(747,13208413748962376736809),(750,13282160193960348811304),(764,1040455772025577518),(768,1751918947952836614),(772,481935193277063238),(775,1085497268072366281),(785,1117024659453141020),(786,13429734148749316948012),(794,1080922741420982302),(818,16443531378),(820,1121514517198987417),(821,15235178610),(822,14630469665),(833,136905641074802),(834,136905640812658),(836,136355885252723),(841,8892267487368991449224),(856,1925234),(872,1012735900393213761052850970642),(873,9187564043223428407410),(876,14315123789751604543522),(878,14942272545964605792262),(879,15089887040847405711394),(880,3449143),(883,3547451),(884,6174736416),(887,837768498281513018),(889,463901001343385614),(892,824242854582894622),(894,3318043),(897,102812458328142),(899,355810211233259546),(900,23879015370781403396653070),(901,3514655),(903,14499591230488700059682),(905,75264487744095128089059443),(909,3186983),(913,3186987),(916,3350827),(920,3547439),(922,277328793864097632646026559522),(924,3186995),(930,3547447),(932,11878752288),(934,3416379),(937,13208332681418425950255),(944,3547457),(946,2332742054721878788405404268511246),(947,3219787),(948,17531121683048928624328710),(949,279804675418565553326421057570),(950,255045873156951779398740230154),(957,3318099),(959,80273610948638),(963,15704342561),(964,3514703),(968,3187027),(972,391856603189739542),(974,3514711),(976,1630365194696540234),(978,534855082268526168386226962446),(979,3514715),(980,132505983885488),(981,1080944184179867760),(983,463918595677175822),(985,104576326629737570555781146),(992,3449191),(993,3481959),(998,8522904727641685352508),(1000,3481963),(1004,10551929453568162258970),(1009,986407080079573106),(1012,3449203),(1014,222657816272968),(1018,4464634533977860276256),(1019,396364600662482975),(1022,27506272499040244306853919),(1025,3948067152569081397327),(1026,9150666051479267770566),(1030,119857237131296),(1031,416),(1032,420),(1033,424),(1038,1121528813870080169),(1041,136903762043084),(1045,104580717454739866206322714),(1054,9187564043223227007144),(1055,114856808354507317928738876),(1056,411077715827796721407849408258558233034758),(1067,1532018),(1070,544999334170427496),(1079,12322906976431257542670),(1085,1666395090622799925),(1086,14942074387581001416719),(1088,14832836817),(1091,98968060395688),(1094,1837523629521952844),(1097,981864992377716826),(1098,121510733349021),(1100,131957099700254),(1102,14351814606019314769930),(1105,13208918158718316372006),(1106,136903761952921),(1108,1116992767172804638),(1109,121510599155912),(1111,2066251526631850197006),(1112,32989308600346),(1113,48384350666774),(1115,1711434386572542012),(1116,1053962165746810910),(1120,52174227224088951577941800193437548550),(1123,15089887040847741313058),(1125,463919145969901590),(1134,80273610948623),(1139,842273747646120104),(1143,9774940824157369249809953751065154881345405730826),(1146,9150666050926557913120),(1147,9150666024531299524640),(1149,6714970653592272502815),(1151,544985586717687839),(1152,14351922699557398528015),(1158,8043591158639566749851),(1165,1666451723256750181),(1173,98967590625448),(1182,1121498023584948377),(1184,16174973137),(1185,1441254139098431518),(1191,9150666053128802877545),(1201,6789108968389319221384),(1208,4026925088),(1211,109411956121219791879364655),(1212,1612415116274950179),(1213,98967590600871),(1218,222846737750257574251306500102),(1221,131956025802833),(1222,66528238829624),(1223,1121496924475826326),(1224,247605539200129040543652315146),(1225,5906235424),(1226,517972787932479526),(1229,13355951674954057736271),(1230,247724370401951767),(1232,828762947018973298),(1233,3547423),(1235,11142297321521979711530),(1236,1441214006924009504),(1239,391843406298734618),(1240,1121499123901980838),(1241,886401642377635721902182555727),(1247,91280762051611474205589518),(1249,282280554095039643588122443794),(1250,1396182408629731366),(1252,175925820325936),(1256,16106790942),(1257,1288059732078305294),(1261,1121523864993988761),(1262,2213825479221526577166),(1266,136349643120670),(1267,3514721),(1269,111829881547431942942285874),(1270,3481935),(1273,707150362641645626),(1279,3481903),(1281,16926990841650492131688462),(1282,463901001410535438),(1285,3416445),(1286,1121530462063755417),(1290,3383631),(1293,12322780866295170981919),(1296,132505983983792),(1298,2066251526631850164238),(1299,63779392733266),(1300,1053905541636317214),(1303,11807033199947459985440),(1304,972895731307700371),(1306,1072086298937728802744458010638),(1307,17594266599438),(1310,100617461899411),(1311,3481969),(1318,66527433523256),(1319,130307833036972),(1321,9187564032779745624237),(1322,62129588265008),(1323,1837523629521862681),(1324,136347294523422),(1326,1117021357562339383),(1327,1666398390298755122),(1329,10551929453568162258958),(1330,1085494516071604377),(1331,102815948193838),(1336,12482723873),(1337,3416427),(1338,481918149437308975),(1341,1121523865061326963),(1342,118211594215559),(1344,2028471242300489109506482273075206),(1345,916146359718113035512695078962),(1346,8043753311868605218931),(1350,1914056233065988110),(1351,16107044897),(1352,1085469776858718266),(1354,1657386792460615727),(1355,14564253847),(1358,62129588273200),(1359,66528171720760),(1361,1053962164874338334),(1362,481935743771099215),(1363,6107578442),(1365,117269752556261899925921871),(1366,175925618802717),(1367,8523377665534265466995),(1371,13577884630810639073310),(1376,103367400792108542871592982),(1377,1657386792527913033),(1378,17594266632214),(1380,132506990280785),(1382,1085494518957400233),(1383,1585333594590093344),(1384,6107627552),(1385,6863017558367844589683),(1386,4169450593402606714912),(1388,100616656593031),(1389,7785513052),(1394,100954161428869262558674958),(1395,1035946675981140168),(1396,481935193209544730),(1397,75264487744112170787610739),(1399,1657386792527716399),(1404,13208413754460270772294),(1406,15053047625036465766440),(1407,100063678767134),(1409,13208386729564038815782),(1410,1044962122311319752),(1412,481918149437284378),(1414,842259452384034894),(1415,143617366974359995321851920390),(1418,7302553858654636807934968194465862),(1423,12322934004626561294410),(1426,100059182391311),(1427,9187519000082476769395),(1429,1842027227269890082),(1431,7564011833272860614804),(1434,1022662088029581465168818470943),(1435,1067467472507240590),(1436,297135835857889432578000748568),(1437,15054128486197316149280),(1442,4026990624),(1443,8855473083357954695207),(1445,136347294523470),(1456,277330306866150144393750110242),(1458,1666430276203339874),(1460,9187564043226314358984),(1462,3689767689093768347682),(1468,75264487744095128156168307),(1470,26391433527334),(1471,1378133375638200343),(1474,1085496168560664777),(1475,9187523502031762809013),(1476,6973707030560253460595),(1481,14020070494803673833564),(1483,8523233532751855820915),(1485,277331515939561726010775109666),(1486,11437499269896189689875),(1487,1085494518957662409),(1496,972895730301067417),(1499,1012669108237898796818969673760),(1500,62126433886240),(1503,1121530462130856089),(1504,517946946456313882),(1507,8043600154838469697559),(1510,3758489632),(1511,6936682921528952782988),(1512,60149737269758787654810196241998233606),(1513,1630431714076123171),(1516,63779258589276),(1521,1625854446699905096),(1522,8117414164280441520276),(1526,297137346941367964621597106216),(1531,134704335847539),(1532,1035946675981058131),(1533,136901546647641),(1534,12415631392),(1540,1121523862913581171),(1541,1044962122311344342),(1543,981868287690743863),(1544,981904029939548275),(1545,13355924648407215857675),(1546,175925820325920),(1548,62128313196576),(1549,6107562016),(1552,544997683224838176),(1554,1585329197416046624),(1557,1121528813870399686),(1558,3813583975953095399874167421898407295639011343),(1562,119852136398878),(1563,972895730300936330),(1564,247603725516224686323537100806),(1565,103368729011731642826022991),(1568,175929981050912),(1569,1711543786435682336),(1570,14315123789751940145186),(1573,14905419600110645796898),(1574,75263491412736369298186390),(1575,481935193209561117),(1576,968391028141899890),(1579,1103484175300837491),(1580,1040432681274490926),(1581,9187523502030754922520),(1582,136351656124446),(1583,131953609809974),(1588,96768432914478),(1590,1117024661197946937),(1594,96768164479022),(1598,55616491367525793297227865),(1599,931003755957106702728525938744),(1601,16174686254),(1603,63779392602162),(1604,891425033308082321392344514600),(1606,29922832695026112912244742),(1611,1693419988063158328),(1612,43435876941838),(1613,1121528813870399654),(1614,1414162722278776874),(1617,34760565381070958293868591),(1619,1121530463204606041),(1622,12322888955435275247623),(1623,100954161428939081547038734),(1626,3758530592),(1627,98967590600734),(1628,56826413423925238221193362),(1630,1085496168627437740),(1631,1040455773099180166),(1632,30224916589484681816432654),(1633,127008760971335),(1638,12322906976431257542726),(1640,14631010397),(1641,131956025327646),(1642,2028369720335754596056372753874959),(1643,56826413423925238221193367),(1644,8634112154473641828406),(1647,131948911910927),(1650,59487983428382150590640564383324520527),(1652,127558852501670),(1653,517973337956999210),(1654,9187577558973266985127),(1655,8634112117639532363818),(1659,1277985),(1660,132503232192542),(1662,1121528814205984944),(1663,69521278381153046150840435),(1665,1040432681274703918),(1670,131957033476281),(1671,13355929156955920621615),(1672,14630494238),(1680,126449676247070),(1682,1855545174051389472),(1689,15771516958),(1696,12618036865563303231567),(1697,119311374590104),(1702,103916131229846),(1705,8117490733720645378202),(1707,4169446096401324277792),(1710,1585317101915709472),(1711,9150666051479267508390),(1714,1053967119656853683),(1718,13577884630811243511856),(1720,2957639),(1722,8597025012095827361942),(1729,1116992770998689846),(1734,6899906541816393212058),(1737,85222285762590),(1743,968374535332282392),(1748,66528171753532),(1750,7651278878),(1761,968376736571383955),(1766,960756330244685100811729256480),(1768,6174670880),(1769,1035926881885814886),(1771,11437373169657520111647),(1776,968367938397724810),(1778,428),(1780,36272091640008663909163026),(1782,136349642858526),(1784,413),(1785,1121523313090437255),(1789,639009),(1792,1121528813870252205),(1793,432),(1795,15435874337),(1797,1121523314298642585),(1803,6863017558368784269427),(1805,1010267275345448851108805279782),(1806,747804643539490373091471999016),(1808,1630361895557537869),(1809,1612345298024603689),(1810,1121528813870227632),(1812,80273610948641),(1813,411078048925814595148352666896638757109794),(1818,3959816224),(1823,1121530463808970936),(1824,3959832618),(1832,66526628208720),(1835,12765664863547799822362),(1840,15053083657681976754216),(1842,891425031574052344718489354278),(1845,1657386792460812336),(1846,11585037196439035723823),(1849,208914994651196),(1852,842273747645841542),(1853,15975272211790069809183),(1855,487304290122605574901487157182466651111458),(1867,136354072559709),(1868,66526292607008),(1870,1116958681439920143),(1871,75264229273503114548084790),(1874,5903665253400881897533),(1878,1121528813870096557),(1879,62129386946608),(1880,9150666050919712808993),(1881,55315034689386229911437448),(1890,9150638968851158327395),(1891,8855419025868774957083),(1902,1121528813870317752),(1903,8043744286519219970071),(1905,517976086736068650),(1906,47834259308566),(1924,1693419987324821559),(1927,851283145185796126),(1928,131957099700302),(1931,136351656296505),(1937,1085496168627544240),(1938,128657491050589),(1942,108203104088588605979025455),(1950,1245217),(1952,981883686357368922),(1962,14020606488578863251516),(1981,1040455771018895529),(1995,102264782405665)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2522541 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57c4a581530755 0x5f4347802703c6 0x29c40a9c0171c06 0x105437e815882bf) (w 0x2b407989951782 0x25e460983e10732 0x197c3318dfb091e 0x163c4f581730512)) (q (w 0x1e1c18c8e0719ee 0x20443f487c102a6 0xb6400b880f14e6 0x49452940ad82be) (w 0x48c171802e81e7 0x2b400b803f0642 0x8da0a9c863005f 0x21aa0acc3210246))) (q (q (w 0xbc0afc3ef05c6 0xbe0a980ad02b2 0xba0a9c2e30cd9 0x1c4527417d94e2) (w 0x193403b8b37014a 0x200c20f846b0f5e 0x320c6fd82e30cda 0xc640cf8cf71c0e)) (q (w 0x5c056803f0f0e 0x240400c40ad805e 0x31140858047065e 0x2c241da81bd05ae) (w 0x390464e81f10de6 0x381c1cc82210646 0x1b9c3a28df10ffe 0x5f405682451c06)))) (q (q (q (w 0x6601780170f0e 0xbe091815910c5 0x19fc39a82671979 0x14142e682230d3a) (w 0x37c43f986331e12 0x21b44a182af0632 0xc8462e887910b6 0xfc6f887570246)) (q (w 0x2bf2056c02f002e 0x29c4017410b9656 0x37402b88c082b3 0x6f436f87bf03ca) (w 0xac41598b090442 0xc8c1cc8e41193a 0xd3c0ac82450806 0x37c43ff80190b5e))) (q (q (w 0xc6470186e70e8a 0xbc00b8787015a 0x14a2017c12310f2 0x5c2c980270056) (w 0x9e01f802f0032 0xc845e682af06d9 0x5c0178019007e 0x4940f686ee80af)) (q (w 0x1a0c34289db03ba 0x3b7471f8825170a 0x5c02b8345069a 0xfc00c802f0bc6) (w 0x5662cb80ad804e 0x1a0c1eb87491c49 0xd1476e8e3f170a 0xbc00b80ad02b2))))) (q (q (q (q (w 0x2b60138019007e 0x9c056802b0035 0xbc01f80190642 0xd143328e3e8037) (w 0x6c131859300ae 0xbc1908019007e 0x2a441b64027802e 0x164c2f18f970206)) (q (w 0x6401f801b04c6 0x9c00b802f0642 0x33f4157832280af 0x29cc02b8d0f0c2a) (w 0x16340138787101e 0xfc190801b04c6 0x5e0178019002e 0xf5a00cc5930b09))) (q (q (w 0x6e06b88231462 0x1312013c30102e9 0x79c5be402f8732 0x5c0018860807f) (w 0x1b7c394824c8007 0x155c15d82b9023e 0x306c4f6874d097a 0x203c4c98dd11c6a)) (q (w 0x21d41cc84751026 0x3c42d886d10ce 0x15e00185fb078e 0xa7c1c08285110d) (w 0xb443040ad8412 0x15c3584103802e 0xa6404e846680af 0x15c1ef840a813b)))) (q (q (q (w 0x3c1ee8862823f 0x15e02b811f0206 0x306431a8bb702e1 0xaec23a886d10b6) (w 0xe646ab8ad510ea 0x11d443983c71132 0x15c007887510ce 0x3e01680038006)) (q (w 0x1f8c1ec8ccd10d5 0x14544f28d9f1762 0x379460c878909fa 0x3a640e6887908ea) (w 0x21cc001810310f2 0x21d4433847500ae 0x1a3c070402d801e 0x15c0078863005a))) (q (q (w 0x3c4442e40038006 0x1f0c2e789b31696 0x99419a400f9026 0xb1418681db02ce) (w 0x3acc0048007055a 0x5c0bb81050072 0x27440a48eb1033e 0x5c0bb8f3d19ee)) (q (w 0xb609188790006 0x1be413f83630159 0x5c0bb82d50056 0x5c0bb8209057a) (w 0x15e69980031e7a 0xf642e1858d090d 0x1f404181b709c6 0x11142e685db013a)))))) (q (q (q (q (q (w 0x15c15b8aef1d5e 0x1f6c4ff89ed0f3a 0x204c6f2837b1ca2 0x216c4318d331be2) (w 0x14144e8886710da 0x63a02bc0030632 0x219c0cf819d0032 0x204c4f6801702ee)) (q (w 0x6600181230056 0x38ac1aa839309d9 0x914757861b0bb6 0x27fc00c82b715de) (w 0x15c3c38813147e 0x21e400b8cf713a2 0x21b442d88630006 0xb42d7812310ce))) (q (q (w 0x263a00cc12310ea 0x7f4389866d1876 0xd9c04681970d6e 0xb618c8e071e7a) (w 0x38a45698a3d16f1 0x1e741b38dfb005a 0x5dc00c82d51bca 0xb60018f3d002e)) (q (w 0x38c62b8ca71195 0xd0419d8ad30b9a 0x26542c781e70b6a 0x3cf41b3802d0f0e) (w 0x204c3e18dfb07c2 0x5dc00c83191c0e 0xd02016c0170006 0xa8a02bc105036a)))) (q (q (q (w 0xb3c1748e4106b6 0x19c4676808d0676 0x29c4714839902f2 0x1e1c79e836700ae) (w 0xc00b81770d62 0x3cf41b3802d1342 0x6400b800302ee 0x2b0435b866c805b)) (q (w 0x5c0bb822701c6 0x381c6f2879d1bf6 0x3acc12e409d8632 0x67c082803915b2) (w 0x3b8a056c01702ee 0x29c404e8787048a 0x944b1409d9c0e 0x2b404e8ad30202))) (q (q (w 0x5dc79e836719ee 0xb400c8003002e 0xe6473683ec804b 0x3cf41b3833b059e) (w 0x2bba04ec80f0e9a 0x16343c386130c2a 0x8ac2dd823b048a 0xc646fd83e114e2)) (q (w 0x2b40f3809c815b 0xb40128b1f0832 0x28fc4ff89ed0f86 0x37ec5388e071026) (w 0x5c00181770632 0xaf46b240258032 0x84c08081c50016 0xa9402b8cbf088e))))) (q (q (q (q (w 0xac10482f118b2 0x3cf41b38a8f004a 0x6400b800302ee 0x122c0b1866c8017) (w 0xb3c33180670306 0x2b4c2c681c701b6 0x32fc5c48e170676 0xd9c67b802b033e)) (q (w 0x5dc79e8df30632 0x164118402d802e 0xb2c0c1818d1102 0xbdc0ef8d4d01b6) (w 0x5dc1b3819f067a 0x19c00c80170006 0x22cc28181b680af 0x18841128bed1dca))) (q (q (w 0x2744577856b1d5e 0x272414c80850106 0x15c07182b700ca 0x1d5c67b868f1c52) (w 0x37cc6f887db0f5a 0x6ec00b81771e7a 0xb40f3822b0486 0x27fc01288110fd2)) (q (w 0x2a3c6fd83191026 0xc538800b0032 0x113428080a4805b 0xf5c0378bcf02da) (w 0xcf429388870192 0x34451e8091189a 0x67c016800d0202 0x2e5c6f9800b19ee)))) (q (q (q (w 0x3cf41b38a8f004a 0x6400b800302ee 0xcfc75982f6801b 0x2410681050072) (w 0xb600b8177033e 0x32fa02bc00d0d61 0xd9c015833b0cd6 0x2a3c012800d1be6)) (q (w 0x6400b81771e7a 0x25dc0a940198006 0x79c115872d14e6 0x15c3c382450032) (w 0x340058dfb14e2 0xde2001c003151e 0x1fb4625400b861a 0x31041cc88b7001b))) (q (q (w 0x216c43180199c6a 0x218405e800b10da 0x1d5c4078a0b002e 0x37944f38acf1be2) (w 0x48c43388790006 0x3a6462881cc804b 0x15e001846b1282 0x15c3498ad9196d)) (q (w 0xe40828eb3004a 0x218443c8003017a 0x60a012c0170246 0xab403780c9017e) (w 0xd7c49582790506 0x70c1c48c7504aa 0x21e41868c831a06 0x5c091886114ca))))))) (q (q (q (q (q (q (w 0x2b3c00c40398006 0x37c44f387570ffe 0x218c43c80391bca 0x94433886d10b6) (w 0x5c01740198246 0x914091886d10c6 0x218c00c8dad0116 0x5c0918861004a)) (q (w 0x37b42cb40198006 0x48c4318019004b 0x640d980248033 0x2f200cc12310c6) (w 0x5c430800b8016 0x96091800310f2 0xc6418bfd1a05 0x218c1cb801710c2))) (q (q (w 0x48c00c883b004a 0x1ba4236841a8073 0x1b7c56785551ba2 0x279c1aa83590562) (w 0x21e46f28b4512e2 0x218c1cb886d10b6 0x6441d812310ce 0x22a00cc1230072)) (q (w 0x3cf401280030712 0xac00b812310c2 0x13c45840258032 0x1f414b87af0766) (w 0x3f437a80050486 0x1e743988d410166 0x5c6f28e031196 0x2f428280150632)))) (q (q (q (w 0x218c00b886110f2 0x6418c886710b6 0x4640918871004a 0x2632002c0191e7a) (w 0x48c43c85050266 0x91401f8cbe8073 0xfe01587870b26 0xfc6d486b71a21)) (q (w 0xe41a283b5005a 0x33dc18c886310f2 0xec41cd402d8246 0x48c43c8319005a) (w 0xac415989c2805b 0x2c240e582ff016a 0x8745be403994ea 0xe541c983b31c56))) (q (q (w 0x1cc44c68a4d0072 0x86201cc2451c06 0x1f40418721016a 0x26fc70e8a751612) (w 0xe41da83b106b2 0x14140168dad048a 0x216c4318879002e 0x1cc42d7831910da)) (q (w 0x6409188671c06 0x6479e8005004a 0x16ac1458340800b 0x109200cc3670a46) (w 0x28a460a82891c46 0x21b442d86b710e6 0x1f0c6f887ad0eae 0x29cc0af83f11026))))) (q (q (q (q (w 0x21c44338863101e 0x5c43086691036 0x1922012c037000a 0x16d40f385cd014e) (w 0x1adc4398a29132a 0xfbc71a886b055e 0xc40987c310c6 0xb72016c86302be)) (q (w 0x29d44ca80399826 0x1adc4398a29021e 0xe6471a886b0562 0x29cc436886307de) (w 0x14690802d101e 0x940e6887110ce 0x8e42dc403f806e 0x3054108828d09fe))) (q (q (w 0xfc71a802f0296 0xc3198017005a 0x21c4433886d10c6 0x1eb43ab81cd1a42) (w 0x9440987c31be2 0xa012c037000a 0x218c00280250136 0x8f4435402d806e)) (q (w 0xdc431802d05c6 0x960028003004a 0x31f4117402d8352 0x98435b8e290df2) (w 0xb541b3802b033e 0xc641801702ee 0x79c37c8340805f 0x1e1c207899504be)))) (q (q (q (w 0x3cf41b38cf7005e 0x5c0bb802b0006 0x34844388867000a 0xbe0128319005a) (w 0x19b41178bfb1ce5 0xd9c6f887ff0056 0xe6400b81771e7a 0xe453a403790c6)) (q (w 0x28a44ca810f0512 0xe6401b86b70f0e 0x21c4433886d10c6 0xb44078a731a42) (w 0xbc00280250632 0x36c038818c805b 0x302411488a5006a 0x33dc1b38e0b1dba))) (q (q (w 0x940bb819f1e7a 0xc01685e3002e 0x6841c1402d800a 0xbe64186b105c6) (w 0x1b4c12b8a651079 0xde01686b0806b 0x19b473984851bd1 0x2c2453a80b505c6)) (q (w 0xe643ff80370f0e 0x11f401a802f1be2 0x29c41b3838b0112 0xb467b8dfb1e7a) (w 0x940cf831902ee 0xc00b80050d1e 0xa002c3730007 0x1aec00140178d72)))))) (q (q (q (q (q (w 0x253c52e8c96804b 0x37c43f988d512ae 0xc0d18094805b 0xd61728002805f) (w 0xa01bc2eb0005 0x6940014039874e 0x13e0b28002807f 0xa02bc1610005)) (q (w 0x5740014067871a 0x1f61c7800280e3 0xb7a041c005049d 0x141254089800a) (w 0x246002815a8117 0xa04dc8570005 0x4a4001409d870e 0x29e1038002814b))) (q (q (w 0xa056c3850005 0x144f940bd8752 0x36e00287688193 0xa070ccd70005) (w 0x145bf40fd9972 0x40e67480028203 0xa082c8e70005 0x144c8410f9b1a)) (q (w 0x47e00289848233 0x55a091ca670005 0x3c3c0014129800a 0x52e6e180028267) (w 0xa0a9cb0d0005 0xa740014157903a 0x47608e800282b3 0xa0adc9b10005)))) (q (q (q (w 0x1c0c001406980d2 0x57e154800282bb 0xa04ac0950005 0x1458741619aea) (w 0x4ae095800282c7 0xa0b2c2ef0005 0xc14001416785e6 0x5c600288ee82db)) (q (w 0xa0bac3170005 0xafc00141798582 0x60e73c800282fb 0xa0c6c2030005) (w 0x145e84003895a 0x65e0028c2c831f 0x25c2002c0050271 0x198a09cc26904d6))) (q (q (w 0x3bc05880b319b2 0x4e609c80da833b 0x6461b2819102b5 0x68666c8d830cb9) (w 0x29f20d1cec512a1 0x31d40198c371822 0x242a019c0090966 0x317c29941a5860e)) (q (w 0x23340aa88c8836f 0x55448941c791a6 0x21820e5c94d1262 0x2f4c23241cd859a) (w 0x268c23a8c19184a 0x1e246f887ad1c06 0x76e40987d11bca 0x7766f887db034a))))) (q (q (q (q (w 0x227409787c51629 0x79614a818e83c7 0x9a419987230115 0x185c52a85531586) (w 0x844612807b1dc6 0x24a4498892d125e 0x1eb470189a31212 0x37943c48df10fb6)) (q (w 0x80e7888cee83df 0x80c23a81cb12a5 0x4642e980228397 0x163c13583090cf2) (w 0x3c444888f5515b6 0x6940ee8477121e 0x37c43ff87db002e 0x152460d88130f86))) (q (q (w 0x6c40c7402382a2 0x8c083891312a6 0x136c02d814d02a2 0x1f4470189a3002e) (w 0x11740c342079026 0x5340a8853509d2 0x114424580f914c6 0x72c0dd82070052)) (q (w 0x7bc60d854907fa 0x1e743d387d10086 0x204c0db89a30f5a 0x5c7018df11bca) (w 0x10e012809b19a6 0x10e02180950352 0x61e65e85cd192d 0x2b6a0e5c61f0231)))) (q (q (q (w 0x2ce2103c5a50b46 0x2caa10bc48b0912 0xffc2c781ff0bae 0x2244494892d125e) (w 0x1d844668909126a 0x1f0c6f887ad1c06 0xabc0c3421d9026 0x1fcc0bc834f059a)) (q (w 0x12440c741879be2 0x68c55281b10786 0x61c74b891712ae 0x204c3e88e031346) (w 0x1ca40454187843a 0xf0c0ff856904d6 0x236c4648d83038e 0x8740c388cf11aa))) (q (q (w 0x37c43d68e031346 0x9ea045c8130fa2 0x219c51481ff0bae 0x216c436887110f2) (w 0x1eb4021808b10c2 0x9440987c31be2 0x1f2a045c09b002e 0x1e640cb8b150282)) (q (w 0x298c0d883e10b1e 0x2244496892f1dbe 0x1f0c3ce88cd1212 0x20443f4891b1026) (w 0x380c4d1802908a2 0x3d020a0cde50f4e 0x16ac5068cff0d0e 0xd1460780d70a46)))))))) (q (q (q (q (q (q (q (w 0x24b4497814102f6 0x26c3478633119a 0x12d467f414182f2 0x1a3c0148b3901ae) (w 0x5e627e890b0136 0x3740a680a904f9 0x5e42288a63111a 0x5ec1fe8e21069a)) (q (w 0x24442c78ad11836 0x268c48788891216 0x1f446f287a71c06 0x5e604d81411026) (w 0xe8c56d8aa50c49 0x127c6e686790912 0x1b7413e86010fae 0x81c23881ad029a))) (q (q (w 0x35740d885491836 0x18cc0bc8bd30786 0x1eb470189a30ec2 0x204c3e88df10ffe) (w 0x72a0a6c1410136 0x152471186051886 0x71c0bd841f0786 0x234c46a8cd91192)) (q (w 0x1d840a0814d119e 0x37c43ff8e031346 0x26c40987d10f86 0x11c41a682168283) (w 0x5ec45c86e90422 0x21ac6888867186a 0x2184436887110e6 0x37c43d6868f0282)))) (q (q (q (w 0x10c012808b0136 0x160c3fb4043802e 0x37ec401809507c2 0x5dc3c38e070cda) (w 0x9400b80430632 0x13f416784f48087 0x163c2e7810d04a6 0x24d44968ce51832)) (q (w 0x1fa440987c31212 0x22e0a4811d1022 0x43427c8c1109f5 0x241c1fb817e821b) (w 0x1ec14a81388283 0x4340a0841f02aa 0x163c0a78af907b2 0x37943c48e031346))) (q (q (w 0x69440987d10f86 0x246f887db023a 0x512004c149002a 0x107c61284750a0a) (w 0x394004890f080a 0x6946f287890f5a 0x266f887db023a 0x68c20f807b03c9)) (q (w 0x380c4d18009122e 0x204c3e88de50f12 0x22c0a48015023a 0x24447928c248013) (w 0x1eb46698009002b 0x9c2004c11d1be2 0x1e1c7038dfb1366 0x1f0c08e80090632))))) (q (q (q (q (w 0x7b408240099026 0x4ac00382530066 0x15c03881d6800f 0x2400581668067) (w 0x26c00b8043004a 0xe4409f807c8013 0x3cc008400b8476 0x1ee0c882871462)) (q (w 0x82c495836102b5 0x3c8a045c191014a 0x1f40f3820f00ba 0x664071813f0686) (w 0x1dc70189a3146e 0x2940c6817480bb 0x27c1f186d081e7 0x11d46ae83e11582))) (q (q (w 0x252c49789111242 0x1eb470189a31136 0x37943d3879d0f12 0x4366f887db034a) (w 0x80c02d8ac30045 0x37c43ed84db1e22 0x204c3e8858f1336 0x37c43d6801503de)) (q (w 0x243c0ee80c6802b 0x5666981ef002a 0xb3c7aa800b1cad 0x241c54181eb0406) (w 0x2f4c00e86008017 0x30944378aab052a 0x306420f86090786 0x1fa40d2800b08ea)))) (q (q (q (w 0x1ffc3c487a70fa2 0x7bc4d187ad0fb6 0x204c4088015021a 0x334c7018df11bca) (w 0x10c00b8025023a 0x1cc3d484588017 0x6c008847d0c56 0x57c21b8893050e)) (q (w 0x5600381911906 0x43c02e833704ed 0x2b9c07980690242 0x13f4424807b09f2) (w 0x2b44235813f028e 0x243c4888c1b00b6 0x5400380d707e6 0x1ec009401b802e))) (q (q (w 0x320c23584fd02be 0x767928dd10dd2 0x107c2c78cad031d 0x2a9c27e8bf88047) (w 0x6c00e841f15a2 0x1c06b8017002a 0x1342448170800f 0xdc4552826d016e)) (q (w 0x34440aa8d5d0c0a 0x21ac4338a291546 0x1eb4436887110e6 0x1f446f287a71be2) (w 0x2f8c58a40159026 0xf8413784ff0a06 0x24bc48c858f0422 0x1eb44848891125a)))))) (q (q (q (q (q (w 0x246c40987c31be2 0x2efa00dc8110fd2 0x20a451384fd0ce2 0x163c0d3848b15a2) (w 0x764878911120e 0x2b041f183d1013d 0x1761e1894b1242 0xa5401183db123d)) (q (w 0xf0c6ae805d083e 0x246c00d801d17a6 0x1f443f48015000e 0x1eb43c4879d0f4e) (w 0x379440988111346 0x5c3478e031be2 0x24012800b0c66 0x107c3fe40078086))) (q (q (w 0x37ec04a83e10916 0xc643c38e070cda 0x26c0128017000e 0xc7c06a8688800f) (w 0x34c1a28391006e 0xef44b8892b1bc2 0x29415781ed145e 0x266f88757014e)) (q (w 0x21cc433815510d5 0x73443c400b90e2 0x21ac44c803a802b 0x235a00dc87310ce) (w 0x8e46d88d50942 0x10e10984470209 0x57c0e181b50305 0xbc31140438086)))) (q (q (q (w 0x164c09b8174805f 0x24d2039c007002e 0x3c5c6368a5d0f9a 0x380c3b08b4507fe) (w 0x32bc0ae407b836e 0xc942e680770d36 0x27e01280070206 0xbe40de8b6d0ed5)) (q (w 0x79c100897b138a 0x2abc40283d9013e 0x39461084fd0a1a 0x164c00381a507a6) (w 0x1d143b08de50f12 0x37c43f987db1c06 0x27e166834f004a 0x244c1e181b100d9))) (q (q (w 0x27c44f893f1262 0x946f289e70e16 0x245c050893480db 0xa403d806d12b6) (w 0x9400d8087036e 0x279c052823b000e 0x1cc05580171bca 0x12847528b9280db)) (q (w 0x33dc13880d1151e 0x67c00b87871e7a 0x37c43ff807300da 0x5b4634406d8136) (w 0x2d144b8834f055e 0x2f401c897a80e7 0x357c039802f00f7 0x26c1c882330046))))) (q (q (q (q (w 0x5c036807d0006 0x84c1164023800e 0x162404f8e9680e7 0x3c5c6368475036e) (w 0x37944f38971077a 0x57a04fce030ec2 0xbd40ef809f055e 0x164c0038137030a)) (q (w 0xcac60c8f16813f 0x13dc27e80510492 0xb3c04f80cd018a 0x357c0f38e030e8a) (w 0x317204fc593000e 0x286195833101f2 0x8c04f80870051 0x5c6f289e7004a))) (q (q (w 0x21e036800700e6 0x1d146af81e70141 0x1c00b85931c06 0x5dc18c8023059e) (w 0x1b40038073010e 0x10cc46440238136 0x4c447f88cc80db 0x243f98c7e80e7)) (q (w 0xa040ba80a51be2 0x19cc01f8593000e 0x306a043c023069e 0x2334004c0091592) (w 0x164c003828102ea 0x2449a409f807e 0x154012809f010e 0x1c14081750046)))) (q (q (q (w 0x210a004c03f0b26 0x235446488cd189e 0x313c42c408790c2 0x21e44ab8917126a) (w 0x2861a78338813f 0xa4050806d10c1 0xa458285cd0276 0x9402a860f0012)) (q (w 0xfc2c98023000e 0x941ed866c8013 0xc643c380951bf6 0x2601f800900ab) (w 0x31a2039c39100e5 0x22a4039816d06ba 0x2403e80250722 0x13dc5108be480e7))) (q (q (w 0x221c16180e1017e 0x1c15082f508aa 0xdc0ec81d68143 0x2414080ad0142) (w 0x5c2c98073000e 0x79c0e140238046 0xb343a282af0656 0x21c04f834f1c06)) (q (w 0x1cc01282cf0046 0x31a2011c009002e 0xcb403b816f01e2 0x1b407c834f1406) (w 0x21ac52c84ce813f 0x8c014813b013e 0x2403982cf004a 0x26c00b8055002e))))))) (q (q (q (q (q (q (w 0x1b2011c0670013 0x34443fa4055935e 0x4ec339805518ba 0x6fc04781fc80ab) (w 0x1c402b818480e7 0x5a4311409f800e 0xa0463482af013e 0x11440cc802900ee)) (q (w 0x8c004813f000e 0x1e9c38580250b26 0x20ea050c0171bca 0xa45748281013e) (w 0x21cc43588671056 0x946f287a70142 0x4fc00380170b26 0x320c0e140a18012))) (q (q (w 0x13f41a78a9e815b 0x94406580c309ee 0x31402a8028818b 0x9440b68071010e) (w 0x8c004813f18d2 0x2846418025002e 0x1c09b809e80ab 0x5c02a8593005e)) (q (w 0x1ecc009402f8012 0x1c402b80c902a6 0x1c4128409f827e 0x1540178cf71906) (w 0x2604d80230012 0x96c11a8f7b1a05 0x1c00480030412 0xc41418cbe8047)))) (q (q (q (w 0x17142fc810502c2 0x2940538593159a 0x240118209007e 0x8c10480ad000e) (w 0x2604d80070012 0xc7c06786870955 0x30418f4023806e 0xdc27c84fb0d42)) (q (w 0xf5c6a186aa805f 0x8c06c80d3063a 0x24ac2e185e9005e 0x29401f859304ea) (w 0x1c004809d004a 0x302c27580ce8047 0x170435486af063a 0x9d449580370046))) (q (q (w 0x1c004803f0b26 0xae44b84023814a 0x8643e581d10392 0x3b1c260808104fa) (w 0xcbc48d834b165e 0x1f6c3f481bd008e 0x2b1451b87a70e8a 0x37c4408806d025a)) (q (w 0x44c00d8de51c06 0x1a841eb8a850052 0x1a3c2d785c30bd2 0x9405582f90476) (w 0x1a1c05d80e3013a 0xfc2c982751256 0xbe00480a5000e 0xbc2e08a970d5d))))) (q (q (q (q (w 0xdc01180bb063e 0x164c13a892b013a 0xfc00480a5000e 0x39ec036402383ce) (w 0x13e2017c01b1c06 0x29ea018c5c31a1a 0x127401885c10782 0x30da018cb27019e)) (q (w 0x24a023c5c31a1a 0xa401880470b82 0xd1449e8315005e 0x29c11d81e70046) (w 0x9d44958025006e 0x294003803f0b26 0x2b9441440238012 0x1e240db89d3178e))) (q (q (w 0x6c6f28a370e16 0x25c017c03f0476 0x9d449586ab063a 0x94052803f0b26) (w 0xc603b80070012 0xba023c523005d 0x9405380311bc2 0x24f4017403180ee)) (q (w 0xf6403b80470062 0x8c2e58c75197e 0xfc2c98175004a 0x8e05280070012) (w 0x7440ca834b0659 0x152436e8aa50cb6 0x187c0d88caf035a 0x107c08b803b199a)))) (q (q (q (w 0x24fc4a989131262 0x1f6c0db8d6d113e 0x6c38587890e8a 0x8ec6f28e031be2) (w 0xf64012803f055e 0x86c2e285cb0b9a 0x9d449582f90046 0x1c004803f0b26)) (q (w 0x39ac4984023814a 0x3e4772848b125e 0x37c400d87db00da 0xa415785cd07b2) (w 0xb1c2e285cb004a 0x8ec00381bf0502 0x252017c03f0b26 0x19c01780230352))) (q (q (w 0xe441ae81588047 0x114c0be402f81fa 0x13dc41180750316 0x1b2018c0bd0012) (w 0x3ec094403b81be 0x6c4158331009a 0x1d1401d885b10c2 0x79c6f28e030f4e)) (q (w 0x2fc0188029197e 0x1f407082cf08aa 0xbc0558011017a 0x5cc00b85930466) (w 0xbe0128023000e 0xeb40ea808d043d 0x8840ed8ec68063 0x87c03b8199107e)))))) (q (q (q (q (q (w 0xe447aa80310022 0x37c43ff8de50e16 0x161a008ccd319a2 0x38422a84f709fa) (w 0xbc668801100fa 0x8c00385930466 0x9400b8de513ce 0xfe03b81228063)) (q (w 0x94017801100f9 0x1c00b85930466 0x13406d40118046 0x2ac07d801b1056) (w 0xb3c17a83310076 0x79c4bd82670022 0x1e9c3a28029197e 0x21c6f28e030062))) (q (q (w 0xbc00b85930466 0x460128023000e 0x1ac0c588ab0605 0x17a403e81c51046) (w 0x1c00486ab0d52 0x79c01d8cd2805f 0x1d140178029197e 0xc3c188830b1c06)) (q (w 0xe403e82cf006e 0x5c0018025000e 0xbb2017c0230022 0x462018c4fd141a) (w 0x6c41582b9009a 0x130448d8a630a16 0x31a403b80310052 0x25c41dc834b055e)))) (q (q (q (w 0xe44189831b0d56 0x1e9c385808705f2 0x1fa470187611bca 0x13f4406401b9022) (w 0x1f4188830b0d56 0x4401780170036 0x460118009004a 0x237420f8cc30e11)) (q (w 0x54c0e0877f0026 0x1c03880570192 0xfc0cc4013827e 0xdc200dcde50e16) (w 0xbe435883b0aa2 0x24346f287a70036 0x5c2c982330026 0x44012813f000e))) (q (q (w 0x16c4c540138046 0xa409f8cd11ba2 0x1c2c3d3802f0fb2 0x5c09f80871bca) (w 0x4401280130066 0xb3c01d80948023 0x1d140f3807b00fa 0x32fc67b83191c06)) (q (w 0x5c2c98233004a 0x8c03980110056 0x27c67b4013800e 0x4c00b8de50f4e) (w 0x8c03980110632 0x942008c09b000e 0x2da401e80e10186 0x38047568125083a))))) (q (q (q (q (w 0x164c1bb8157107a 0x4e00380170136 0x4c0ef8c831979 0x2400885e3002e) (w 0x10c1a14011800e 0xd8413b808b0027 0x1c004820902b6 0x3cf44ee401b8022)) (q (w 0x1a403e83910266 0x1dc1b3801b01c6 0x22c0c881c3055e 0x8240ad836104ee) (w 0x6e00880070012 0x2adc51280e30025 0x6ac1de875d147e 0x164c12c85cd0036))) (q (q (w 0xd9c1a2809b002e 0x22c0e182af00ee 0x240ad836104ee 0x4e00880070412) (w 0x1dc457808f0efd 0xd9c1a280711e7a 0x4fc04581c3055e 0xd8413b801300b2)) (q (w 0x44104800902b6 0x940b5401b800e 0x6ac4578d9302ca 0x4c09f80590036) (w 0xabc03b8367068a 0xd8413b808b0386 0x44104800902b6 0x49441e4013800e)))) (q (q (q (w 0x9dc04581c30026 0x8240c8815b06c2 0x1e00380090022 0x21d45a38c6d1bad) (w 0xa5c4d382e08013 0x662008c2b70456 0x1a002ca37000a 0x3c48b401391ea)) (q (w 0xd3c15a400f9946 0x2a540078951121e 0x19400b802d0c2e 0x5dc00482b700a6) (w 0x27fc37080130632 0x37c440988110fb6 0x2ac4204009800e 0x3e11d829301fa))) (q (q (w 0x3c40989ff0021 0xe441a3804100fe 0x134c02983d300ca 0x1f6c3ab82b71772) (w 0x3e40989ff1be2 0x233c008cb250081 0x3e007801390fe 0x12400dc7230105)) (q (w 0xa641d183a10db2 0xadc5dc83d30456 0x21b4438886103e2 0x1d5c4ff800f10b6) (w 0x3e2fd8df11026 0x3f2011c0271295 0x269c420823b0156 0xd1c03f802303e2))))))))) (q (q (q (q (q (q (q (w 0xf4c0328a350722 0xadc5dc84d300a6 0x37c43ed87571c06 0x4e009881313fe) (w 0x2a543d0845b10cd 0x21cc0f88a29132a 0x1f6c009887110c2 0x3c4078df114e6)) (q (w 0xd1c195400f8d1e 0x337c002401385a6 0xb643a889f0bf6 0x254c0d781e10371) (w 0x4c016802f820e 0x1c2c4ff87c30dc2 0x2d1c6f288131022 0x227c49f88d7129a))) (q (q (w 0x243478007001e 0x7c469089948013 0x5c0d4887110e6 0x240bb8319000e) (w 0x74c2d081f68013 0x140ce80f50566 0x37943858a37140a 0x204437080130fd2)) (q (w 0xdac2d5400f8376 0x12016c8310052 0x27fc6f2870b089e 0x227419740059026) (w 0x222400982cd188a 0x20443708f171216 0x42a009c079010a 0xffc34d869d0802)))) (q (q (q (w 0xc61a787570fe6 0xce16983490655 0x8642eb85a103a1 0x91c11f858f1e5a) (w 0x1bcc002819d01ea 0x1f0c4ff8a37089e 0x7c401987e91026 0x335201bc8110dc2)) (q (w 0x33ac5be82731112 0x163c16d85d703ee 0x214488813d1216 0x1f0c019803700fe) (w 0x20443f486e11026 0x386a01bc00703e2 0x3d4111824704fa 0x28dc50286f3033a))) (q (q (w 0x7c42db88110fd2 0x3a7401cc8130f86 0xdc45381a312ae 0x124a01bc0070c66) (w 0x1f143e487910dba 0x321c25b84010bba 0xc9c1948a9f0d36 0x19cc6f887f303d2)) (q (w 0x88c34d403b81ea 0xa6414d81f706a2 0x67407a803b0066 0x1c2c51b8a630332) (w 0x27fc6f887f31bca 0x20443f486e11026 0x19cc4a58937112e 0x1c01b89510a4a))))) (q (q (q (q (w 0x168434d40378c66 0x187c0258c388077 0x1bcc67581170152 0x7dc1f28866807f) (w 0x197c01982db007e 0x28a40f885d70ea6 0x21c452c887910e6 0x1f0c01b885b10da)) (q (w 0x20443f486e11026 0x11145404033800e 0x58c17e8da90d92 0x844ca40378172) (w 0x66406e803703e6 0x1ffc6f2870b146e 0x175440887e90cbe 0x37c43f988130f86))) (q (q (w 0x360c46a8b25006f 0x21840d08cd911b6 0xcc43f88cf11a6 0x1c00b88110fd2) (w 0x8946eb40438012 0x16dc73283fb07ce 0xb2023c1f10ea6 0x1c2c51b8a6301d2)) (q (w 0x163c01c402d9bca 0x204c4ff844f000a 0x388c0fb803e800b 0xcbc19880b505f6) (w 0x26541fd81e3158a 0x242c444858f1e5a 0x1fc04280791222 0x1a3c31981f1000a)))) (q (q (q (w 0x204437088130f86 0x22544964039800e 0x6cc03786dd0312 0xe441d083a51896) (w 0x1aac1a28b45179a 0x35c29184f717ee 0x3d407480291062 0x298c0cc8dd301c6)) (q (w 0x3794385802d146e 0xe449b8897000e 0xb600380390a4a 0x1bcc111823f024d) (w 0x28c61a4039940a 0x181430a865108fa 0x33e4230845f0052 0x21ec01c88671a42))) (q (q (w 0x3cb43a985cd07f6 0x21b443888731452 0x1f443f4802d10b6 0x5c40988110f86) (w 0x10c3478633000e 0x94466402d8012 0x289c17e86cb0a62 0x99c3b6867b0cbe)) (q (w 0x1fa46f887ff119e 0x9f4730403f9022 0xa6401083fb0446 0x312a025c99503a6) (w 0x1abc1a28181196a 0x7cc01f82191d3e 0x6640ce80dd0096 0x21fc3478633146e)))))) (q (q (q (q (q (w 0x1c2c7018051119e 0x1fa440989ff1bca 0x235466c88d31022 0xb44308017164a) (w 0x2600480070086 0x37ea016c3b51409 0x7c4197802d010a 0x1b8418c817701f2)) (q (w 0x2470380071022 0x21cc6518866805b 0xb44388017007f 0x1c004831902ee) (w 0x6e00d86d88013 0x4d2016c3fb025d 0x6ec2e98193025e 0x3cb41fd85a1048e))) (q (q (w 0x7c44ca88130f86 0x10c03c801a8087 0x8ac007806504d6 0x2ee44d480530696) (w 0x37c43ed8757056e 0x3e0f8881313fe 0x3c44f893f005d 0xbe40f888f50d1e)) (q (w 0x3e40987c313fe 0x2ee44d4834f0045 0x3c44b894d056e 0x3e6f887db0eae) (w 0xb6c19880b30cc5 0x8ac50280a903ee 0x7c479685d3056e 0x21c443a88731452)))) (q (q (q (w 0x27fc17c800f10da 0x1fa437088130f86 0x4446b400f9022 0x3c43f88cf10c2) (w 0x3e0048007002e 0x204a008c1f116f9 0x3bc5ce401b951a 0x91c0f485168047)) (q (w 0x6c14c8a37047e 0x1c292881313fe 0xbe49b889705f2 0x148c42881b30595) (w 0x227401488310286 0x298c0cc80e301d2 0x225c6f2870b146e 0xa44011887c8087))) (q (q (w 0xbc6258c450086 0x3c00482f90066 0x225c00388110dc2 0x5c4a58871126e) (w 0x20c13583ba805f 0x1dd43e580470b1e 0x2140fc827d0e4a 0x7c4319802300fe)) (q (w 0x10e02481bb0d1e 0x2f341a2834d18b5 0x17346908029008f 0x10c4398f2d132a) (w 0x37c43ab8011140a 0x204437088130f86 0xcc003802f03e2 0x1802008c00f002e))))) (q (q (q (q (w 0x323473287c51112 0x21403c82b30562 0xbe4011800500fe 0x1b8440987c30c66) (w 0x39fa002c1f11022 0x21b451482b30562 0x1a3c008800510b6 0x18cc00482f90066)) (q (w 0x5c40987c3001e 0x16003802f03e2 0x91c11f819d0ed9 0x27fc00d8299146e) (w 0x4640887e91026 0x1a3c02582b10ed9 0x233c43f863305f2 0x6846c180368037))) (q (q (w 0x67406e801b11b6 0x2c9451b81990022 0x27fc6f2870b05f2 0x21fc40887e91026) (w 0x336443088d3119e 0x3c00b800511aa 0x381c002c009000e 0xfc0d480048013)) (q (w 0x1c00b80090632 0x243a002c00502ee 0x3fc43040098e0e 0x463398030801f) (w 0x2609f8009000d 0x2224796802d1329 0x1f0c00481f11222 0x1e456287071026)))) (q (q (q (w 0x5c6f2870b0332 0x260038005027e 0x175c32f82db03ed 0x21ec37980390ce6) (w 0x26541fd88110fd2 0x204c3e18f2d03e2 0x2bfc010832e8037 0x216c37080390036)) (q (w 0x20443f4887b10da 0x3cb40f8899507f6 0x5200dc8130f86 0xa4305828f008e) (w 0x6c4338d2108c2 0x173451487d10c66 0x265440987c31e5a 0x6e43881f110e6))) (q (q (w 0x1e84502846110cd 0x265400d8875056e 0x21c44398a2903e2 0x5c40987d10012) (w 0x1409f800f000e 0xa441664009800e 0x3e04289170026 0x256a009c99d0531)) (q (w 0xacc029893f0022 0x37c447d8731056e 0x4200dc8f71c06 0x8e1a786730076) (w 0x216c00a82b30021 0x4643c8df110da 0x47c62283471559 0x286c211841f113a))))))) (q (q (q (q (q (q (w 0x20d429184f907b2 0x4c15b893f12a6 0x3a407780e3089e 0x6643b0878901ea) (w 0x37943858a630052 0x5c7018731146e 0x1044894015800e 0x1cc422780151216)) (q (w 0x3b200ac0071c06 0x21466f88891e22 0x1c00485af002a 0x16bc00d4015802e) (w 0x560048015000e 0x21640d988951aa5 0x1d845a28aad0722 0x7dc14d401b9c06))) (q (q (w 0xbe1a38327005b 0x1b7449a801b00c5 0xbc5a283a11896 0x113c4ab89471072) (w 0x3d407480ef01c6 0x37943858199027e 0x1cc451b80130566 0xacc01180071c06)) (q (w 0x37c43f985af0026 0x1cc4003844f146e 0x13f43d240139c06 0x24d474b841f0dd2) (w 0x98c31980128037 0x298c0148b9f000e 0x3c2c98de50e16 0x164c004801504c6)))) (q (q (q (w 0x334a007c017000e 0x42009c00f004a 0x3c009863304c6 0x16bc00380170b26) (w 0x45410a400f8012 0x2334036802918be 0x232402888d7004a 0x31044634011802e)) (q (w 0x7fc701876111f6 0x218446d88cf10fe 0x164c1318de513ce 0x2c9400b80111192) (w 0x3c4308009000e 0xd94102815a8013 0x380c1e6857a801f 0x2cac1cf4011810a))) (q (q (w 0x5646381fe8027 0xadc00840239882 0x2ee43ed80268053 0x4444888df109a6) (w 0x242d780291112 0x9e3478017000e 0x2cac5ec8679093d 0x1f0423c8e2316da)) (q (w 0x2ee454e858f1a4a 0x24446f8881109a6 0xa4487890b1112 0x1c0048027056e) (w 0xd645b64027802e 0x134c5dc80e517b2 0x222448b8b4b1222 0x2401380291216))))) (q (q (q (q (w 0x56a013c017000e 0x13e41b385a90b82 0x2cec52b84fd106a 0x42441a4029927e) (w 0x24fc59d8a570052 0x39cc49840298422 0x2cac36f80250cf6 0x24fc3dc88090052)) (q (w 0x1c15982b1113e 0x32bc01086dc805f 0x1eb450a80251262 0xe845958c4b0052) (w 0x268c1dc819b0332 0x227c49f802f0ec2 0xbe00382b31226 0x16a408485c109f1))) (q (q (w 0xaac0cd40318a46 0x109462587b91346 0x114018883506a6 0x56c0a5820d0f56) (w 0xac4159802f068a 0x244c44f893f000e 0x56c0188834805f 0xef4595834506ae)) (q (w 0xa459a87570776 0x1c01781810f72 0xa6489889f127e 0x244c49180250a15) (w 0x3741e2839e805f 0x28dc383883513ce 0x41c5758de51932 0x227c49f80070052)))) (q (q (q (w 0x8a014c9531226 0x3794660876113ce 0xbc014895b1c06 0x24fc44f8cdf1226) (w 0x5c0038009004e 0x9e01b8a268047 0x21cc00382b714a9 0x5c011886710ea)) (q (w 0xcdc164803c8047 0x14a45c3883d1812 0x178c64d800f1856 0x8c00480170b26) (w 0x3dc02e8060801f 0x24844a58c9907c2 0x1e9c3ce87890e16 0x2d12014c0af1bca))) (q (q (w 0x279c10884250026 0x9449640139bca 0x20c400c891f07b6 0x38c49b894b0026) (w 0x4415982b10af6 0x5c7018731089e 0x4c419402f810a 0x6e406e876c8027)) (q (w 0x2bc009858f0742 0x1cc422782b30562 0x58a018cb451c06 0xefc41780dd01ce) (w 0x1fa42cf81cf1276 0x12a019c0af1022 0xd1406e815b03ce 0xcc00980310b1e)))))) (q (q (q (q (q (w 0x15ec057868f0642 0x4415982b10e0e 0x2147018731089e 0x302445180288027) (w 0xb3c01a81e7077e 0x641b3898f02b6 0x38c227802f0026 0x1c1c39887c10fd2)) (q (w 0x18cc70188110af6 0xb2009c085002e 0xacc622871b03f6 0xfec6b883e68033) (w 0xa444ca8b031cca 0x2d92014c58f00fe 0x79c3b683430cf6 0x38c05780dd0096))) (q (q (w 0xacc0148a370332 0x3794385858f0562 0x1fa43e08e030e62 0x1f1c64440299022) (w 0xd14711870f02b6 0x25c45e683a30742 0xb640887c10d1e 0x374414836700bd)) (q (w 0x1a3c51b819901d6 0xbe6f2870b1112 0x187421387670f8d 0xa4467581171cca) (w 0x740178079051e 0xb4159802909b6 0x2444408858f0f82 0x4c487890b1112)))) (q (q (q (w 0x3c00b868f0c66 0x4e0118009000e 0x6e4ab80250035 0xebc6d482210019) (w 0x279c5678b610d36 0x37c43ff87f31bca 0x19cc70187611882 0xa6c301865e801b)) (q (w 0x8400f80891436 0x7662280190e72 0x16bc319800d0035 0x1cc4227857b01c6) (w 0x5c00880851c06 0x9409d401b800e 0x4400d800d124e 0x5c7018731089e))) (q (q (w 0x8c2d780130c66 0x4600380850012 0x24200dc0830535 0x72010c5490ab6) (w 0x20443f48de50f12 0x2147018731089e 0x2dc05a8a5e803b 0x2b1451b807f03ea)) (q (w 0x46a014c8110fd2 0x197c010829b0bfe 0x640448001003e 0x20443f48195015e) (w 0x311439c8c4b0dfa 0x2c40598c868003 0x443e81988033 0x601480191896))))) (q (q (q (q (w 0x330400fc07f03e9 0x310401480190002 0x380c3b087311346 0xc8400380171222) (w 0x19cc444890b0b5e 0x240088013122e 0x12e45cd811a8003 0x22452f84930792)) (q (w 0x312c622877b0e72 0x113c51a82b10566 0x463b08c410e62 0x31143b687230035) (w 0x1cc42278a350562 0x137c2d986988037 0xa6c0448a5f0cbe 0x54402687390022))) (q (q (w 0x66451a801b188a 0x1fcc3988de50e16 0x310440887e91be2 0xa400c8e030ec2) (w 0x197c0808b448023 0x86433d83a10e7a 0xac402581f30eda 0x25440d18a3501ba)) (q (w 0x20443f4894712ae 0x380c3988085089e 0x6e2bd8707015e 0x24dc4a5801d1469) (w 0x380c3988085089e 0x762bd8707015e 0x113c008858f004d 0x463398e030e62)))) (q (q (q (w 0x2c0c06e81f302c5 0x16842cf893b077e 0x19cc620801d0022 0x1c1c22780af0036) (w 0x1cc43b080850af6 0x20443f487c11c06 0xa400c801e8037 0x222448b8b4b0022)) (q (w 0x5c00d890f1216 0xc8400380130002 0x601186330012 0x279c0ff800d0131) (w 0x16bc00788791bca 0x21b442d80230c66 0x36003800110ce 0x944358d110ec9))) (q (q (w 0x21c4436885b10e6 0x400b8867001a 0xa3c012800a801f 0x203c539802d001e) (w 0x8c31980171452 0x1c004886d10b6 0x26000800d10e2 0x52005c6df03fd)) (q (w 0x2a006c86d10b6 0x25c45e683a306b2 0x279c3b08c41001a 0x21b442d8de51c06) (w 0x2443c800710ce 0x260d480018002 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,942112),(1,227),(2,126456052269171),(3,46),(4,942111),(11,235),(18,219),(21,1761313),(39,14698127515),(77,114),(173,136901547188390),(279,8486484176280622923806),(396,704545),(660,9187564043226314358899),(692,7785373756),(703,4243161013453393764378),(1226,517972787932479526),(1322,62129588265008),(1324,136347294523422),(1359,66528171720760),(1659,1277985),(1680,126449676247070),(1950,1245217)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2522541 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (w 0x21ca005c36702b5 0x21d452a800d802e 0x219c0038875056e 0x15fc11740078012) (w 0xac09f804f10d6 0x2654006400f8632 0x14a2005c00b03ce 0x29642b440038006)) (q (w 0x2a7c1d8802510d6 0xac00188790a0a 0x1c00080090632 0x1414012822e8007) (w 0x3c002800b10f2 0x3cf467b802b1a42 0xc64004800310e2 0x9b0002))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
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
  intro h31 h32 h48 h55 h59 h61 h62 h72 h79 h95 h96 h97 h103 h112 h123 h125 h126
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R u1 Z8 1),(R u1 Z8 1)⟩,Z950,(R u34 Z1813 34),Z2710⟩,⟨⟨Z318,Z3984,Z318,Z318⟩,(R u82 Z1115 82),(R (R Z2058 u103 103) u112 112),Z2989⟩,⟨⟨Z541,Z4095,Z541,Z541⟩,(R u18 Z1299 18),Z2226,Z3452⟩,⟨Z716,(R (R Z1471 u31 31) u61 61),(R u48 Z2450 48),Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3922,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z982 18),Z1867,(R u62 Z2767 62)⟩,⟨⟨(R u72 Z401 72),Z4010,(R u72 Z401 72),(R u72 Z401 72)⟩,Z1167,Z2100,Z3111⟩,⟨⟨Z594,Z4119,Z594,Z594⟩,Z1341,Z2258,Z3505⟩,⟨(R u32 Z780 32),(R u62 (R u32 Z1513 32) 62),(R u34 (R u18 Z2557 18) 34),Z3733⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3943,(R u72 Z186 72),(R u72 Z186 72)⟩,Z1032,(R u34 Z1917 34),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4031,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1212,(R u34 Z2132 34),(R u62 Z3195 62)⟩,⟨⟨Z619,Z4146,Z619,Z619⟩,(R (R Z1392 u95 95) u123 123),(R Z2324 u111 111),Z3572⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),Z2630,Z3787⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3964 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1071,Z1971,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R Z510 u66 66),Z4054,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1259,Z2179,Z3333⟩,⟨Z652,Z1424,(R (R Z2376 u112 112) u126 126),Z3619⟩,⟨(R u82 Z912 82),Z1763,Z2673,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z323 u8 8),(R Z3993 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1126,Z2070,(R Z3012 u126 126)⟩,⟨⟨Z548,(R Z4104 u103 103),Z548,Z548⟩,(R u18 Z1306 18),Z2231,Z3464⟩,⟨Z721,(R u125 Z1491 125),(R (R u48 Z2459 48) u64 64),Z3686⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3928 u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z998 82),Z1875,Z2783⟩,⟨⟨(R u72 Z405 72),Z4014,(R u72 Z405 72),(R u72 Z405 72)⟩,(R (R Z1179 u95 95) u119 119),Z2109,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z600,Z4125,Z600,Z600⟩,Z1355,(R Z2270 u112 112),Z3525⟩,⟨(R u48 (R u32 Z787 32) 48),Z1534,(R u98 (R u82 Z2583 82) 98),Z3741⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z3949 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1043,(R u98 Z1936 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z449 65),(R Z4038 u103 103),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u72 Z1224 72),(R u98 Z2151 98),(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨⟨Z628,Z4150,Z628,Z628⟩,Z1398,(R u62 (R u48 Z2332 48) 62),Z3587⟩,⟨(R u18 Z890 18),(R u34 Z1723 34),(R (R Z2645 u119 119) u123 123),Z3799⟩⟩,⟨⟨⟨Z281,(R Z3970 u79 79),Z281,Z281⟩,(R u18 Z1077 18),(R Z1984 u55 55),Z2948⟩,⟨⟨Z518,Z4059,Z518,Z518⟩,Z1265,(R Z2196 u59 59),Z3341⟩,⟨Z664,Z1436,(R u63 (R u48 Z2385 48) 63),Z3635⟩,⟨Z922,Z1770,Z2681,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,Z966,(R u98 Z1839 98),Z2736⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3997,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1135,Z2083,Z3085⟩,⟨⟨(R Z560 u79 79),(R Z4109 u103 103),(R Z560 u79 79),(R Z560 u79 79)⟩,(R u82 Z1323 82),(R u48 Z2240 48),Z3489⟩,⟨Z726,Z1500,Z2511,Z3697⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3934,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1008 82),Z1888,(R Z2804 u126 126)⟩,⟨⟨(R u1 Z420 1),(R Z4022 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1184 32),(R Z2115 u97 97),(R u127 (R u125 Z3161 125) 127)⟩,⟨⟨Z607,Z4129,Z607,Z607⟩,(R (R Z1367 u31 31) u59 59),Z2283,Z3543⟩,⟨(R u48 (R u32 Z796 32) 48),(R u32 Z1618 32),Z2597,Z3760⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3955,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1051,(R u98 Z1944 98),(R Z2911 u128 128)⟩,⟨⟨Z486,Z4043,Z486,Z486⟩,Z1236,(R u98 Z2158 98),Z3317⟩,⟨⟨Z633,Z4156,Z633,Z633⟩,Z1403,(R u62 Z2339 62),Z3595⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1736 98),Z2653,Z3806⟩⟩,⟨⟨⟨(R u72 Z288 72),(R Z3975 u79 79),(R u72 Z288 72),(R u72 Z288 72)⟩,(R u18 Z1088 18),(R u48 Z2016 48),Z2965⟩,⟨⟨Z525,Z4063,Z525,Z525⟩,Z1277,Z2211,Z3390⟩,⟨(R Z670 u79 79),(R Z1446 u96 96),(R u63 Z2394 63),Z3642⟩,⟨Z935,(R (R Z1794 u97 97) u103 103),Z2692,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3918,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z972 18),Z1852,Z2756⟩,⟨⟨(R u72 Z388 72),Z4006,(R u72 Z388 72),(R u72 Z388 72)⟩,(R (R Z1154 u31 31) u55 55),Z2091,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z565,Z4114,Z565,Z565⟩,(R u82 Z1331 82),Z2247,Z3496⟩,⟨(R Z748 u31 31),(R u62 (R u32 Z1504 32) 62),(R Z2538 u97 97),Z3716⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3938,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1021,Z1905,Z2875⟩,⟨⟨(R u1 Z426 1),Z4027,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u32 Z1197 32),(R u34 Z2122 34),(R u127 (R u125 Z3165 125) 127)⟩,⟨⟨Z615,Z4142,Z615,Z615⟩,Z1381,(R Z2300 u61 61),Z3553⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2619 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3959,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1063,Z1955,Z2922⟩,⟨⟨Z495,Z4047,Z495,Z495⟩,Z1248,Z2166,Z3323⟩,⟨⟨Z640,Z4162,Z640,Z640⟩,(R u32 Z1412 32),(R u48 Z2344 48),Z3615⟩,⟨(R u82 Z906 82),Z1746,Z2664,Z3823⟩⟩,⟨⟨⟨Z314,(R Z3979 u79 79),Z314,Z314⟩,(R u82 Z1107 82),(R u48 Z2028 48),(R u62 Z2971 62)⟩,⟨⟨Z531,Z4087,Z531,Z531⟩,Z1288,(R (R Z2221 u111 111) u123 123),Z3445⟩,⟨Z702,Z1455,(R u63 Z2401 63),Z3661⟩,⟨Z940,(R u34 Z1801 34),Z2699,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,Z951,Z1824,Z2719⟩,⟨⟨Z319,Z3985,Z319,Z319⟩,(R u82 Z1119 82),Z2064,Z2994⟩,⟨⟨Z542,Z4097,Z542,Z542⟩,(R u18 Z1302 18),(R u48 Z2228 48),Z3460⟩,⟨Z718,(R (R Z1473 u31 31) u61 61),(R u48 Z2453 48),Z3680⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3923,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z983 18),Z1868,(R u62 Z2768 62)⟩,⟨⟨(R u72 Z402 72),Z4011,(R u72 Z402 72),(R u72 Z402 72)⟩,(R Z1176 u95 95),Z2102,Z3113⟩,⟨⟨Z595,Z4120,Z595,Z595⟩,Z1343,Z2259,Z3517⟩,⟨(R u48 Z781 48),(R u62 (R u32 Z1515 32) 62),(R u34 (R u18 Z2560 18) 34),Z3735⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3944,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1037,(R u34 Z1918 34),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4032,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u72 Z1214 72),(R u34 Z2134 34),(R u62 Z3196 62)⟩,⟨⟨Z620,Z4147,Z620,Z620⟩,(R (R Z1393 u95 95) u123 123),Z2329,Z3575⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3789⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3965 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1072,(R Z1979 u55 55),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z512,Z4055,Z512,Z512⟩,Z1260,(R Z2191 u59 59),Z3335⟩,⟨Z653,Z1428,(R (R Z2378 u112 112) u126 126),Z3620⟩,⟨(R u82 Z914 82),Z1764,Z2678,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R u98 Z1829 98),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z326,(R Z3994 u103 103),Z326,Z326⟩,Z1129,Z2076,(R Z3016 u126 126)⟩,⟨⟨Z554,(R Z4106 u103 103),Z554,Z554⟩,(R u82 Z1316 82),Z2233,Z3465⟩,⟨Z722,(R u125 Z1492 125),(R (R u48 Z2460 48) u64 64),Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3929,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z999 82),Z1877,Z2795⟩,⟨⟨Z406,Z4017,Z406,Z406⟩,(R (R Z1180 u95 95) u119 119),(R Z2111 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z604,Z4126,Z604,Z604⟩,(R (R Z1363 u31 31) u59 59),(R Z2271 u112 112),Z3536⟩,⟨(R u32 Z789 32),(R (R Z1548 u96 96) u126 126),(R u98 (R u82 Z2586 82) 98),Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3950,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1044,(R u98 Z1937 98),(R Z2908 u119 119)⟩,⟨⟨(R u65 Z450 65),Z4039,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u72 Z1227 72),(R u98 Z2152 98),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨⟨Z630,Z4153,Z630,Z630⟩,(R u32 Z1399 32),(R u48 Z2333 48),Z3589⟩,⟨(R u18 Z891 18),(R u34 Z1726 34),(R (R Z2646 u119 119) u123 123),Z3800⟩⟩,⟨⟨⟨Z282,(R Z3971 u79 79),Z282,Z282⟩,(R u18 Z1081 18),Z2011,(R u125 Z2956 125)⟩,⟨⟨Z519,Z4060,Z519,Z519⟩,Z1267,Z2198,Z3351⟩,⟨(R Z666 u79 79),Z1440,(R u63 (R u48 Z2388 48) 63),Z3637⟩,⟨Z924,Z1780,Z2682,Z3841⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3884,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z967,(R u98 Z1840 98),(R Z2749 u119 119)⟩,⟨⟨(R u72 Z380 72),Z3998,(R u72 Z380 72),(R u72 Z380 72)⟩,Z1141,Z2086,Z3086⟩,⟨⟨(R Z561 u79 79),(R Z4110 u103 103),(R Z561 u79 79),(R Z561 u79 79)⟩,(R u82 Z1325 82),(R u48 Z2241 48),Z3491⟩,⟨Z729,(R u32 Z1501 32),Z2512,Z3703⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3935,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1009 82),Z1898,Z2859⟩,⟨⟨(R u1 Z421 1),Z4023,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u32 Z1187 32),(R Z2116 u97 97),(R u127 (R u125 Z3162 125) 127)⟩,⟨⟨Z612,Z4130,Z612,Z612⟩,Z1369,Z2285,Z3545⟩,⟨(R u72 Z814 72),(R u32 Z1620 32),Z2598,Z3761⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3956,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1052,(R u98 Z1948 98),Z2912⟩,⟨⟨Z488,Z4044,Z488,Z488⟩,Z1239,(R u98 Z2160 98),Z3318⟩,⟨⟨Z634,Z4158,Z634,Z634⟩,(R u32 Z1406 32),(R u62 (R u48 Z2341 48) 62),Z3596⟩,⟨(R u82 Z901 82),(R u98 Z1737 98),Z2654,Z3808⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z3976 u79 79),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u18 Z1089 18),Z2017,(R u62 Z2966 62)⟩,⟨⟨Z528,(R Z4079 u103 103),Z528,Z528⟩,Z1283,(R (R Z2217 u111 111) u123 123),Z3424⟩,⟨Z671,Z1447,(R u63 Z2396 63),Z3644⟩,⟨Z936,(R (R Z1795 u97 97) u103 103),Z2693,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3919 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z973 18),Z1854,Z2757⟩,⟨⟨(R u72 Z394 72),Z4007,(R u72 Z394 72),(R u72 Z394 72)⟩,(R (R Z1155 u31 31) u55 55),Z2093,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z588,Z4116,Z588,Z588⟩,(R u82 Z1332 82),Z2252,Z3498⟩,⟨(R Z749 u31 31),(R u62 Z1507 62),(R Z2539 u97 97),Z3719⟩⟩,⟨⟨⟨Z175,(R Z3940 u79 79),Z175,Z175⟩,Z1023,(R u34 Z1906 34),Z2878⟩,⟨⟨(R u65 Z434 65),Z4028,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1200 32),(R u34 Z2125 34),(R u127 (R u125 Z3166 125) 127)⟩,⟨⟨Z616,Z4143,Z616,Z616⟩,(R (R Z1389 u95 95) u123 123),(R Z2302 u61 61),Z3559⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2620 u55 55) u59 59),Z3769⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3961 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1064,Z1959,Z2932⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,Z1251,Z2170,Z3325⟩,⟨⟨Z643,Z4163,Z643,Z643⟩,(R u32 Z1413 32),(R u62 (R u48 Z2345 48) 62),Z3616⟩,⟨(R u82 Z907 82),Z1751,Z2665,Z3826⟩⟩,⟨⟨⟨Z315,Z3981,Z315,Z315⟩,(R u82 Z1108 82),(R Z2034 u8 8),(R u62 Z2972 62)⟩,⟨⟨Z532,Z4088,Z532,Z532⟩,(R u18 Z1290 18),(R (R Z2222 u111 111) u123 123),Z3446⟩,⟨Z703,Z1464,(R u63 Z2402 63),Z3663⟩,⟨Z941,(R u34 Z1802 34),Z2700,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3877,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z320,Z3986,Z320,Z320⟩,(R u82 Z1120 82),Z2065,Z2995⟩,⟨⟨Z546,Z4099,Z546,Z546⟩,(R u18 Z1303 18),(R u48 Z2229 48),Z3462⟩,⟨Z719,(R u125 Z1480 125),(R (R u48 Z2456 48) u64 64),Z3682⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3924,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z985 18),Z1872,Z2776⟩,⟨⟨(R u72 Z403 72),Z4012,(R u72 Z403 72),(R u72 Z403 72)⟩,(R (R Z1177 u95 95) u119 119),Z2103,Z3117⟩,⟨⟨Z597,Z4121,Z597,Z597⟩,Z1344,Z2265,Z3521⟩,⟨(R u32 Z783 32),(R u62 (R u32 Z1516 32) 62),(R u34 (R u18 Z2561 18) 34),Z3738⟩⟩,⟨⟨⟨Z194,Z3945,Z194,Z194⟩,Z1038,(R u34 Z1922 34),Z2898⟩,⟨⟨(R u65 Z446 65),Z4034,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1215,(R u98 Z2145 98),(R u62 Z3197 62)⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,Z1394,(R u48 Z2330 48),Z3579⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3793⟩⟩,⟨⟨⟨Z244,(R Z3967 u79 79),Z244,Z244⟩,Z1074,(R Z1982 u55 55),(R u125 Z2943 125)⟩,⟨⟨Z513,Z4057,Z513,Z513⟩,Z1262,(R Z2193 u59 59),Z3337⟩,⟨Z654,Z1429,(R (R Z2379 u112 112) u126 126),Z3632⟩,⟨(R u82 (R Z916 u66 66) 82),Z1765,Z2679,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,Z963,(R u98 Z1836 98),(R u125 Z2731 125)⟩,⟨⟨(R u72 Z329 72),Z3995,(R u72 Z329 72),(R u72 Z329 72)⟩,Z1130,Z2077,(R Z3017 u126 126)⟩,⟨⟨Z558,(R Z4107 u103 103),Z558,Z558⟩,(R u82 Z1319 82),(R u48 Z2235 48),Z3467⟩,⟨Z723,(R u125 Z1493 125),Z2488,Z3691⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3930,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1000 82),Z1886,(R Z2800 u126 126)⟩,⟨⟨(R u1 Z411 1),Z4018,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2112 u97 97),(R Z3121 u123 123)⟩,⟨⟨Z605,Z4127,Z605,Z605⟩,(R (R Z1364 u31 31) u59 59),Z2276,Z3538⟩,⟨(R u48 Z790 48),(R (R Z1552 u96 96) u126 126),(R u98 (R u82 Z2587 82) 98),Z3758⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3951,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1046,(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4040,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1230 u96 96),(R u98 Z2154 98),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z631,Z4154,Z631,Z631⟩,(R u32 Z1400 32),(R u62 Z2335 62),Z3591⟩,⟨(R u18 Z894 18),(R u34 (R Z1729 u2 2) 34),Z2647,Z3801⟩⟩,⟨⟨⟨Z283,(R Z3973 u79 79),Z283,Z283⟩,(R u18 Z1083 18),(R u48 Z2013 48),(R u125 Z2957 125)⟩,⟨⟨Z522,Z4061,Z522,Z522⟩,Z1273,Z2200,Z3384⟩,⟨(R Z667 u79 79),(R Z1441 u96 96),(R u63 (R u48 Z2390 48) 63),Z3639⟩,⟨Z926,Z1781,Z2690,Z3848⟩⟩⟩,⟨⟨⟨⟨Z88,Z3885,Z88,Z88⟩,Z970,(R u98 Z1841 98),Z2753⟩,⟨⟨(R u72 Z383 72),Z4002,(R u72 Z383 72),(R u72 Z383 72)⟩,(R (R Z1151 u31 31) u55 55),Z2088,Z3087⟩,⟨⟨(R Z563 u79 79),(R Z4111 u103 103),(R Z563 u79 79),(R Z563 u79 79)⟩,(R u82 Z1328 82),(R u48 Z2242 48),Z3493⟩,⟨Z735,(R u32 Z1502 32),Z2525,Z3704⟩⟩,⟨⟨⟨Z139,Z3936,Z139,Z139⟩,(R u82 Z1011 82),(R (R Z1901 u97 97) u103 103),Z2871⟩,⟨⟨(R u1 Z423 1),Z4024,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1189,Z2117,(R u127 (R u125 Z3163 125) 127)⟩,⟨⟨Z613,Z4131,Z613,Z613⟩,Z1370,(R Z2297 u61 61),Z3546⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u32 Z1623 32),(R (R Z2615 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3957,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1053,(R u98 Z1949 98),Z2920⟩,⟨⟨Z489,Z4045,Z489,Z489⟩,Z1242,(R u98 Z2161 98),Z3319⟩,⟨⟨Z637,Z4159,Z637,Z637⟩,(R u32 Z1407 32),(R u48 Z2342 48),Z3613⟩,⟨(R u82 Z902 82),(R u98 Z1739 98),Z2655,Z3813⟩⟩,⟨⟨⟨Z293,(R Z3977 u79 79),Z293,Z293⟩,(R u18 Z1094 18),(R u48 Z2019 48),Z2968⟩,⟨⟨Z529,Z4081,Z529,Z529⟩,Z1285,(R Z2218 u111 111),Z3427⟩,⟨Z694,Z1452,(R u63 Z2398 63),Z3651⟩,⟨Z937,Z1799,Z2696,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3920,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),Z1855,(R u62 Z2761 62)⟩,⟨⟨(R u72 Z398 72),Z4008,(R u72 Z398 72),(R u72 Z398 72)⟩,Z1156,Z2094,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z590,Z4117,Z590,Z590⟩,(R u82 Z1334 82),Z2253,Z3500⟩,⟨(R Z750 u31 31),(R u62 Z1509 62),Z2541,Z3722⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3941,(R u72 Z184 72),(R u72 Z184 72)⟩,Z1025,(R u34 Z1910 34),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4029,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1205 u8 8),(R u34 Z2128 34),(R (R u125 Z3175 125) u126 126)⟩,⟨⟨Z617,Z4144,Z617,Z617⟩,(R (R Z1390 u95 95) u123 123),(R u125 Z2308 125),Z3560⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R u32 (R Z1631 u31 31) 32) u64 64),Z2623,Z3773⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3962 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1065,Z1962,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z498,Z4051,Z498,Z498⟩,Z1254,Z2172,Z3327⟩,⟨⟨Z650,Z4165,Z650,Z650⟩,Z1418,Z2362,Z3617⟩,⟨(R u82 Z909 82),Z1752,Z2670,Z3827⟩⟩,⟨⟨⟨Z316,Z3982,Z316,Z316⟩,(R u82 Z1109 82),(R u72 Z2053 72),(R u62 Z2977 62)⟩,⟨⟨Z533,Z4091,Z533,Z533⟩,(R u18 Z1293 18),Z2223,Z3447⟩,⟨Z705,(R (R Z1469 u31 31) u61 61),(R u48 Z2446 48),Z3665⟩,⟨Z948,(R u34 Z1810 34),Z2706,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z322 u8 8),Z3991,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u82 Z1121 82),Z2067,Z3007⟩,⟨⟨Z547,(R Z4103 u103 103),Z547,Z547⟩,(R u18 Z1305 18),(R u48 Z2230 48),Z3463⟩,⟨Z720,(R u125 Z1482 125),(R (R u48 Z2458 48) u64 64),Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3926,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z997 82),Z1874,Z2782⟩,⟨⟨(R u72 Z404 72),Z4013,(R u72 Z404 72),(R u72 Z404 72)⟩,(R Z1178 u119 119),Z2106,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z599,Z4122,Z599,Z599⟩,Z1349,Z2269,Z3524⟩,⟨(R u48 Z784 48),Z1532,(R u98 (R u82 Z2577 82) 98),Z3739⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3947,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1039,(R u98 Z1932 98),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4036,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u72 Z1218 72),(R u98 Z2148 98),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨⟨Z622,Z4149,Z622,Z622⟩,(R u32 Z1395 32),(R u48 Z2331 48),Z3582⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1719 34),(R Z2644 u123 123),Z3794⟩⟩,⟨⟨⟨(R u72 Z275 72),(R (R Z3969 u79 79) u103 103),(R u72 Z275 72),(R u72 Z275 72)⟩,Z1076,(R Z1983 u55 55),(R u125 Z2944 125)⟩,⟨⟨Z517,Z4058,Z517,Z517⟩,Z1264,(R Z2195 u59 59),Z3339⟩,⟨Z663,Z1430,(R u48 Z2384 48),Z3633⟩,⟨Z917,Z1768,Z2680,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3882,(R u65 Z29 65),(R u65 Z29 65)⟩,Z964,(R u98 Z1837 98),(R u125 Z2735 125)⟩,⟨⟨(R u72 Z332 72),Z3996,(R u72 Z332 72),(R u72 Z332 72)⟩,Z1132,Z2080,Z3071⟩,⟨⟨(R Z559 u79 79),(R Z4108 u103 103),(R Z559 u79 79),(R Z559 u79 79)⟩,(R u82 Z1322 82),(R u48 Z2236 48),Z3488⟩,⟨Z725,(R Z1494 u95 95),Z2499,Z3692⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3932,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1007 82),Z1887,(R Z2801 u126 126)⟩,⟨⟨(R u1 Z417 1),Z4020,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1182,(R Z2114 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z606,Z4128,Z606,Z606⟩,(R (R Z1366 u31 31) u59 59),Z2281,Z3540⟩,⟨(R u48 (R u32 Z793 32) 48),(R u32 Z1617 32),Z2594,Z3759⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3953,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1048,(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z455,Z4042,Z455,Z455⟩,Z1235,(R u98 Z2157 98),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z632,Z4155,Z632,Z632⟩,(R u32 Z1401 32),(R u62 Z2337 62),Z3594⟩,⟨(R u18 Z898 18),(R u98 Z1735 98),Z2652,Z3803⟩⟩,⟨⟨⟨(R u72 Z287 72),(R Z3974 u79 79),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u18 Z1087 18),Z2014,(R Z2962 u123 123)⟩,⟨⟨Z524,Z4062,Z524,Z524⟩,Z1274,Z2205,Z3385⟩,⟨(R Z668 u79 79),(R Z1442 u96 96),(R u63 (R u48 Z2392 48) 63),Z3641⟩,⟨Z934,Z1792,Z2691,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z971 18),Z1850,(R u62 Z2755 62)⟩,⟨⟨(R u72 Z384 72),Z4005,(R u72 Z384 72),(R u72 Z384 72)⟩,(R (R Z1153 u31 31) u55 55),Z2089,Z3091⟩,⟨⟨(R Z564 u79 79),(R Z4112 u103 103),(R Z564 u79 79),(R Z564 u79 79)⟩,(R u82 Z1329 82),Z2243,Z3495⟩,⟨(R Z747 u31 31),(R u32 Z1503 32),(R Z2537 u97 97),Z3706⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3937,(R (R Z162 u2 2) u8 8),(R (R Z162 u2 2) u8 8)⟩,(R u82 Z1012 82),(R (R Z1904 u97 97) u103 103),Z2872⟩,⟨⟨(R u1 Z424 1),Z4026,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u32 Z1191 32),(R u34 Z2119 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨⟨Z614,Z4141,Z614,Z614⟩,Z1375,(R Z2299 u61 61),Z3547⟩,⟨Z830,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2616 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3958,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1057,(R u98 Z1950 98),Z2921⟩,⟨⟨Z491,Z4046,Z491,Z491⟩,Z1247,(R u98 Z2163 98),Z3321⟩,⟨⟨Z639,Z4160,Z639,Z639⟩,(R u32 Z1411 32),(R u62 (R u48 Z2343 48) 62),Z3614⟩,⟨(R u82 Z903 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2656,Z3816⟩⟩,⟨⟨⟨Z300,(R Z3978 u79 79),Z300,Z300⟩,(R u82 Z1103 82),(R u48 Z2025 48),Z2969⟩,⟨⟨Z530,Z4083,Z530,Z530⟩,Z1286,(R (R Z2219 u111 111) u123 123),Z3437⟩,⟨Z695,Z1453,(R u63 Z2399 63),Z3654⟩,⟨Z938,(R u34 Z1800 34),Z2697,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3921,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z981 18),Z1866,(R u62 Z2762 62)⟩,⟨⟨(R u72 Z400 72),Z4009,(R u72 Z400 72),(R u72 Z400 72)⟩,Z1161,Z2097,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z593,Z4118,Z593,Z593⟩,Z1337,Z2257,Z3503⟩,⟨Z777,(R u62 Z1510 62),(R u34 (R u18 Z2551 18) 34),Z3726⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3942,(R u72 Z185 72),(R u72 Z185 72)⟩,Z1027,(R u34 Z1916 34),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u65 Z440 65),Z4030,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u72 Z1211 72),(R u34 Z2131 34),(R u62 Z3194 62)⟩,⟨⟨Z618,Z4145,Z618,Z618⟩,(R Z1391 u123 123),(R u125 Z2321 125),Z3561⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),Z2624,Z3774⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3963 u79 79),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1069,Z1965,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R Z509 u66 66),(R Z4053 u103 103),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1256,Z2174,Z3328⟩,⟨Z651,Z1423,Z2364,Z3618⟩,⟨(R u82 Z910 82),Z1754,Z2671,Z3829⟩⟩,⟨⟨⟨Z317,Z3983,Z317,Z317⟩,(R u82 Z1113 82),(R u72 Z2056 72),(R u62 Z2978 62)⟩,⟨⟨Z536,Z4093,Z536,Z536⟩,(R u18 Z1297 18),(R u48 Z2224 48),Z3449⟩,⟨Z707,(R (R Z1470 u31 31) u61 61),(R u48 Z2448 48),Z3668⟩,⟨Z949,(R u34 Z1811 34),Z2707,Z3873⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
