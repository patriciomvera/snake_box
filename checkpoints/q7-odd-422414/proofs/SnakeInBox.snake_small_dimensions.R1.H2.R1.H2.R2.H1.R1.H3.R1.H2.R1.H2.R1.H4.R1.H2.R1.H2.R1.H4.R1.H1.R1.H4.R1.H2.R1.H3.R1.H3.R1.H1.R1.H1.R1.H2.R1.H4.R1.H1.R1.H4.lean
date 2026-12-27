import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2521806 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 58827831861259) (lf 7852499029) (lf 3490127)) (node (lf 25840603750407) (lf 1466419) (lf 14832836817) (lf 102264245534736)) (node (lf 47832447049751) (lf 139100906021045) (lf 62129722695729) (lf 14630469667)) (node (lf 87421510402190) (lf 981897982156300426) (lf 3350935) (lf 15704342614))) (node (node (lf 10134560903) (lf 4094009387) (lf 48934106603545) (lf 3162467)) (node (lf 113811198697607) (lf 499765) (lf 2007269) (lf 113259898847256)) (node (lf 17044376608779) (lf 1679561) (lf 64329148424243) (lf 11677646894)) (node (lf 417827) (lf 43435743043599) (lf 3473695) (lf 16108003440))) (node (node (lf 900812294652502150) (lf 26941189349391) (lf 990912328639266970) (lf 3375473)) (node (lf 936845489248239752) (lf 434201) (lf 1630362445917470762) (lf 10469687324)) (node (lf 120407194837147) (lf 13826064583) (lf 2007273) (lf 835638)) (node (lf 1026919682631073954) (lf 132505178595533) (lf 3408175) (lf 1026919682631073954))) (node (node (lf 13624500363) (lf 3288719377) (lf 121510733389981) (lf 3375485)) (node (lf 86321931657363) (lf 846779546229620890) (lf 68727060930605) (lf 10604027934)) (node (lf 33537051025421) (lf 1663051) (lf 139104597409980) (lf 16107044931)) (node (lf 7046766631) (lf 63228026200147) (lf 3350935) (lf 7046766631)))) (node (node (node (lf 1204363) (lf 102816082665643) (lf 14832836821) (lf 3342675)) (node (lf 87420906365067) (lf 63225475784723) (lf 1769680) (lf 15369109520)) (node (lf 83573018345606) (lf 139100905906333) (lf 13577380161132188794928) (lf 1335398)) (node (lf 87421510402190) (lf 7315497035) (lf 3547567) (lf 14630559834))) (node (node (lf 13355835527) (lf 4094009357) (lf 1777865) (lf 3506535)) (node (lf 1187857) (lf 16443154611) (lf 1612345848116297766) (lf 15369175064)) (node (lf 50031738724379) (lf 1876173) (lf 1666395641519685682) (lf 11677777966)) (node (lf 1466531) (lf 12322848423038629232654) (lf 3195173) (lf 16913309820))) (node (node (lf 5033287691) (lf 1360113478899417102) (lf 1810525) (lf 3539313)) (node (lf 5570224147) (lf 33539064487979) (lf 129758144512202) (lf 128653330300956)) (node (lf 120407060603019) (lf 7047094345) (lf 16376463576) (lf 16912449590)) (node (lf 56628540153895) (lf 16174948559) (lf 3211569) (lf 56628540153895))) (node (node (lf 95118293082253) (lf 7583703085) (lf 16980353229) (lf 3383707)) (node (lf 954862087519248530) (lf 4094124077) (lf 139104396091627) (lf 131951999451166)) (node (lf 121506572230805) (lf 50033081278475) (lf 1056863) (lf 119860592590926)) (node (lf 860201) (lf 63227757748243) (lf 3522881) (lf 860201)))) (node (node (node (lf 1105927) (lf 129205167055019) (lf 14832803989) (lf 3490135)) (node (lf 96217938927759) (lf 63225878437907) (lf 15302680738) (lf 9664610320)) (node (lf 119307280507017) (lf 4094042145) (lf 132507057660081) (lf 16107462768)) (node (lf 18144022437905) (lf 15906480331) (lf 3375377) (lf 131956025983066))) (node (node (lf 7305658333200028598407) (lf 12684992683) (lf 51133398212635) (lf 3342697)) (node (lf 82209907429036952849072140) (lf 3691405351) (lf 62129454243913) (lf 10201481240)) (node (lf 50029859659787) (lf 47834058006599) (lf 68727329415221) (lf 138550143057966)) (node (lf 1417379) (lf 114363102478478) (lf 3326245) (lf 16912449638))) (node (node (lf 9597722763) (lf 792729753094504590) (lf 68725718605853) (lf 3178869)) (node (lf 10403094675) (lf 1414163272303001626) (lf 129207784521898) (lf 10603487262)) (node (lf 102815008776331) (lf 15638012103) (lf 68727329235005) (lf 12483076154)) (node (lf 56628540137479) (lf 14027432081) (lf 3424567) (lf 56628540137479))) (node (node (lf 25839664226311) (lf 91882494582086001678942224) (lf 139103053652125) (lf 3506559)) (node (lf 30238650343447) (lf 68723570860061) (lf 139104127639725) (lf 11678277678)) (node (lf 990895282651824268) (lf 120410416455883) (lf 1056881) (lf 128656685744206)) (node (lf 15637749897) (lf 120410819158163) (lf 3293509) (lf 15637749897)))) (node (node (node (lf 2617434119) (lf 8633859947400709554314) (lf 12617996333166656897046) (lf 3490139)) (node (lf 113810124955787) (lf 98968060313746) (lf 958565) (lf 10200834072)) (node (lf 118757524684936) (lf 614467) (lf 132506990543024) (lf 16912769148)) (node (lf 2214830097) (lf 15906611405) (lf 3375389) (lf 1876070))) (node (node (lf 92919001391241) (lf 12684992653) (lf 12765570287955624935450) (lf 3178861)) (node (lf 114908697059465) (lf 1396146124410372118) (lf 16175145161) (lf 95667980976156)) (node (lf 85232590957988797898440714) (lf 56630151012359) (lf 16980549813) (lf 704566)) (node (lf 1876137) (lf 62127843434573) (lf 3244331) (lf 16107061360))) (node (node (lf 11476787339) (lf 96218677297294) (lf 14832853149) (lf 3252619)) (node (lf 14161207443) (lf 846779546229620890) (lf 62129722712109) (lf 102265185058846)) (node (lf 120409073868939) (lf 14027399305) (lf 139104664527069) (lf 12483182650)) (node (lf 95668787273890) (lf 8855378520966094717072) (lf 3391803) (lf 95668787273890))) (node (node (lf 43433863553039) (lf 132503030833297) (lf 6376087583) (lf 86871082516496)) (node (lf 30238650327059) (lf 8389107741) (lf 8855504637150434525356) (lf 13825064995)) (node (lf 10551960966121102983182) (lf 129207314800843) (lf 3227907) (lf 14630469718)) (node (lf 58827831877675) (lf 5973385299) (lf 3359055) (lf 58827831877675))))) (node (node (node (node (lf 1138823) (lf 90067113590792198824411146) (lf 14564368595) (lf 3539279)) (node (lf 43432789794823) (lf 32439284441139) (lf 14765719760) (lf 113259361976336)) (node (lf 47832446984199) (lf 139100906021037) (lf 62129722499121) (lf 14631067738)) (node (lf 10671571094) (lf 1053955576194228362) (lf 3449251) (lf 16107044950))) (node (node (lf 13355786375) (lf 7315234859) (lf 1549287205720621080) (lf 3408231)) (node (lf 113811198828687) (lf 958517) (lf 57731273482279) (lf 10201251864)) (node (lf 32437673631771) (lf 1745097) (lf 63228563054643) (lf 119858445107246)) (node (lf 811043) (lf 12322848423588720623686) (lf 3490079) (lf 933989))) (node (node (lf 1006739467) (lf 26941189316623) (lf 120960977617050) (lf 3408241)) (node (lf 1204243) (lf 335897) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 102814874558611) (lf 13423403142) (lf 2007257) (lf 15704342582)) (node (lf 1368103) (lf 114912858316945) (lf 3457327) (lf 1368103))) (node (node (lf 15944059559947) (lf 7583703087) (lf 139103053766813) (lf 3391869)) (node (lf 99516339658901) (lf 102816283967642) (lf 110016382146554406048989228) (lf 15369224222)) (node (lf 51131384569869) (lf 50033081294923) (lf 139104597278908) (lf 933955)) (node (lf 401449) (lf 63227623530515) (lf 3375425) (lf 401449)))) (node (node (node (lf 1335435) (lf 129204361732267) (lf 16443449557) (lf 3408215)) (node (lf 96216999387275) (lf 32439284424723) (lf 14765719760) (lf 9664512016)) (node (lf 1677910037) (lf 1135011022027194524) (lf 13577380161131920359472) (lf 15704342563)) (node (lf 18144022470681) (lf 6241787981) (lf 3383707) (lf 15369715802))) (node (node (lf 11208417415) (lf 7315365933) (lf 14564270233) (lf 3178857)) (node (lf 44532435656719) (lf 12685058197) (lf 1612345848116068390) (lf 10201382936)) (node (lf 32437673615379) (lf 1876181) (lf 1666395090623021106) (lf 128654538260526)) (node (lf 1859747) (lf 114912858300559) (lf 3227941) (lf 15704342630))) (node (node (lf 2885902347) (lf 1360113478899384334) (lf 68725718605909) (lf 3391859)) (node (lf 3422773267) (lf 33539064422427) (lf 129758144512170) (lf 131951865233436)) (node (lf 120409073885339) (lf 7047159881) (lf 2072701) (lf 113262180548666)) (node (lf 30239724199943) (lf 14027448465) (lf 3309873) (lf 30239724199943))) (node (node (lf 918828891648401546) (lf 3288670225) (lf 14832738461) (lf 3408255)) (node (lf 1237015) (lf 4094124061) (lf 132507057873101) (lf 10604134430)) (node (lf 990878240020267148) (lf 58829174300683) (lf 25636634718) (lf 13825253454)) (node (lf 11879653543) (lf 63228026183699) (lf 3547567) (lf 11879653543)))) (node (node (node (lf 1543626759) (lf 129204361715851) (lf 9003002018649834406036) (lf 3178841)) (node (lf 113810124972175) (lf 92484965266054652776169490) (lf 827491) (lf 138548129792016)) (node (lf 84122707067016) (lf 401441) (lf 132506789224625) (lf 933923)) (node (lf 2214846489) (lf 14832771277) (lf 3490065) (lf 14630666330))) (node (node (lf 9740205152083657170950) (lf 15906218155) (lf 50033349713947) (lf 3391851)) (node (lf 82209907429036952849072136) (lf 3691405335) (lf 62129454243881) (lf 138548666662936)) (node (lf 50031738740763) (lf 56630151028807) (lf 13724904574675183108148) (lf 12482723894)) (node (lf 1482915) (lf 114363102445710) (lf 3162407) (lf 131957099724906))) (node (node (lf 10403029131) (lf 96768768688294) (lf 14832853205) (lf 3277173)) (node (lf 12013707411) (lf 1414163272302936090) (lf 1941613) (lf 10940039198)) (node (lf 120407194820747) (lf 13490512009) (lf 14020102025498824900668) (lf 12483084346)) (node (lf 88858040197222780681601030) (lf 16174948553) (lf 3522871) (lf 88858040197222780681601030))) (node (node (lf 43431850270727) (lf 132503030849709) (lf 9298154428528259072156) (lf 3539327)) (node (lf 47830836387863) (lf 8389107765) (lf 139104396091597) (lf 442403)) (node (lf 1302559) (lf 129206509478091) (lf 3162371) (lf 131955220676686)) (node (lf 1400875) (lf 14228807826) (lf 3342661) (lf 1400875)))) (node (node (node (lf 4764917767) (lf 8633913990596238000266) (lf 12617996333166656798742) (lf 3539291)) (node (lf 113811198697611) (lf 1482805) (lf 1876195) (lf 10939990040)) (node (lf 118757524668552) (lf 680003) (lf 132506722107568) (lf 11677384750)) (node (lf 2214797329) (lf 14832738445) (lf 3490077) (lf 15704342629))) (node (node (lf 110511187435657) (lf 15906349229) (lf 12765570287405265141786) (lf 3244397)) (node (lf 936828446616682632) (lf 450613) (lf 16175145129) (lf 10469425180)) (node (lf 87421711769747) (lf 56630687883271) (lf 16443416757) (lf 14630469686)) (node (lf 1482925) (lf 62127843434569) (lf 3309867) (lf 138554572243056))) (node (node (lf 13624270987) (lf 1450033) (lf 139103053766869) (lf 3449251)) (node (lf 12013756563) (lf 103366643826858) (lf 68726792478797) (lf 113260301500446)) (node (lf 8043492070650799079562) (lf 15638143177) (lf 139104664527037) (lf 138550948364346)) (node (lf 92370185240710) (lf 1728595) (lf 3473723) (lf 92370185240710))) (node (node (lf 25840603750411) (lf 132503030800529) (lf 6376054863) (lf 9663963152)) (node (lf 47830836371475) (lf 68723570810909) (lf 9298226494919463764140) (lf 13825761358)) (node (lf 10551960966121102950414) (lf 120410416439435) (lf 3260675) (lf 827478)) (node (lf 32438747488267) (lf 6241820755) (lf 3408207) (lf 32438747488267))))) (node (node (node (node (lf 1204359) (lf 90068884478223274941366282) (lf 14832804051) (lf 3277139)) (node (lf 43433863536647) (lf 63225610018867) (lf 1802456) (lf 9664380944)) (node (lf 87421443301523) (lf 139100906021021) (lf 13577380161132188991568) (lf 1876131)) (node (lf 10671571086) (lf 1053962173263995018) (lf 3482023) (lf 933974))) (node (node (lf 10134610055) (lf 3288702989) (lf 1777877) (lf 3424615)) (node (lf 7600770206283894702214) (lf 7852236853) (lf 57731273252903) (lf 119856968712216)) (node (lf 50029859676187) (lf 1876169) (lf 1666395641519816786) (lf 11677769774)) (node (lf 1368227) (lf 12322848423588720623630) (lf 3522847) (lf 1876082))) (node (node (lf 1812062219) (lf 25841409253391) (lf 120960977551514) (lf 3457393)) (node (lf 1812127763) (lf 1405152774043533336) (lf 1630361895557480490) (lf 15369207836)) (node (lf 120407060603027) (lf 1646665) (lf 1908953) (lf 16107044918)) (node (lf 30239724216359) (lf 14027448521) (lf 3506479) (lf 30239724216359))) (node (node (lf 24740957921293) (lf 62125695688721) (lf 16980353237) (lf 3416479)) (node (lf 117108525703317) (lf 1548349) (lf 110016824868412175078228012) (lf 10604036126)) (node (lf 85835946946058649289785356) (lf 58829174317131) (lf 139104060407996) (lf 16912449603)) (node (lf 7046832169) (lf 63228026216531) (lf 3408193) (lf 7046832169)))) (node (node (node (lf 1335443) (lf 129205167038635) (lf 14564368533) (lf 3424599)) (node (lf 87420906365063) (lf 63225878470707) (lf 63229100089443) (lf 128652524994576)) (node (lf 1677910025) (lf 499761) (lf 132507057856721) (lf 15704809578)) (node (lf 18144022470673) (lf 14027432139) (lf 3293449) (lf 14630568026))) (node (node (lf 13355901063) (lf 7315234829) (lf 1777817) (lf 3211625)) (node (lf 44533509529617) (lf 16443220149) (lf 1612345298024710182) (lf 128653061865496)) (node (lf 50029859659795) (lf 125358554317000) (lf 2007157) (lf 131953073193006)) (node (lf 10773348927599370633250) (lf 114363102478534) (lf 3260709) (lf 16107044966))) (node (node (lf 5033385995) (lf 1360112928808026126) (lf 51133398294557) (lf 3424627)) (node (lf 5570256915) (lf 32439015923739) (lf 1062978719843958954) (lf 10469916700)) (node (lf 102815008776339) (lf 14027399367) (lf 68727329366109) (lf 12482953274)) (node (lf 56628540203047) (lf 132505178595473) (lf 3277107) (lf 56628540203047))) (node (node (lf 1171471) (lf 7583703081) (lf 16980353181) (lf 3441023)) (node (lf 17044108140563) (lf 8389107771) (lf 132507057873069) (lf 138549069316126)) (node (lf 990895282651873428) (lf 58829979607051) (lf 8658067569) (lf 15369617486)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3178821) (lf 15637749927)))) (node (node (node (lf 2617368583) (lf 129205167022219) (lf 47834326425623) (lf 3359067)) (node (lf 113811198713999) (lf 102816485367955) (lf 860261) (lf 85772107743256)) (node (lf 972861642219094152) (lf 1441222253529661472) (lf 132506990739664) (lf 1335410)) (node (lf 2214846481) (lf 15906513101) (lf 3522833) (lf 138553095848026))) (node (node (lf 84122371432583) (lf 12685025453) (lf 12765570287955625001034) (lf 3457387)) (node (lf 82209907429036952849055752) (lf 3691307031) (lf 13282128667113555558440) (lf 86871887822876)) (node (lf 50031738707987) (lf 56630687948871) (lf 13724936101521842143284) (lf 548918)) (node (lf 1417385) (lf 113813011087502) (lf 3309863) (lf 15704408170))) (node (node (lf 13624254603) (lf 96768768688270) (lf 14832853197) (lf 3309941)) (node (lf 10403111059) (lf 1414162721943142426) (lf 68727060930667) (lf 95668115193886)) (node (lf 120409073901723) (lf 14564335817) (lf 14020102025498824769596) (lf 128655343566906)) (node (lf 88859811084653856798556166) (lf 14027399313) (lf 3309881) (lf 88859811084653856798556166))) (node (node (lf 25840603766799) (lf 132503030849705) (lf 6376087639) (lf 83572547584016)) (node (lf 47830433718279) (lf 4094009373) (lf 139104127393965) (lf 1335350)) (node (lf 17044242358287) (lf 113813212455051) (lf 3187075) (lf 13825359950)) (node (lf 32438747504683) (lf 14631461010) (lf 3211591) (lf 32438747504683)))) (node (node (node (lf 4765048839) (lf 1417261) (lf 12617996332616565440534) (lf 3318163)) (node (lf 96217938911367) (lf 434227) (lf 1908965) (lf 10200989720)) (node (lf 1269787) (lf 811075) (lf 1085497268139327664) (lf 11677491246)) (node (lf 319523) (lf 1695823) (lf 3359007) (lf 15705350250))) (node (node (lf 110512261243017) (lf 1433647) (lf 121510733373595) (lf 3342701)) (node (lf 936845489248256140) (lf 450601) (lf 1925227) (lf 102265050841116)) (node (lf 87421711769739) (lf 98530627489893313900199942) (lf 139104664330421) (lf 827446)) (node (lf 1876141) (lf 62127843434513) (lf 3326251) (lf 16912449650))) (node (node (lf 11476885643) (lf 3288719405) (lf 121510733455517) (lf 3187075)) (node (lf 14161240211) (lf 103366643826842) (lf 68726792478765) (lf 10603905054)) (node (lf 8043618171440365453450) (lf 14564270217) (lf 139104127525053) (lf 704579)) (node (lf 1384489) (lf 50033618231379) (lf 3506491) (lf 1384489))) (node (node (lf 43432789794827) (lf 797232803100295312) (lf 6376054815) (lf 10939924496)) (node (lf 47832446984211) (lf 68723570745373) (lf 9298240007367613317292) (lf 704547)) (node (lf 10551960965571011592206) (lf 129206509461643) (lf 3293443) (lf 1876054)) (node (lf 58827831894059) (lf 7852433491) (lf 3440975) (lf 58827831894059))))) (node (node (node (node (lf 1335431) (lf 90068884532266470469812234) (lf 16443416787) (lf 3293523)) (node (lf 43433863667727) (lf 63225878454323) (lf 1802448) (lf 119856431841296)) (node (lf 87421443301511) (lf 139100905971869) (lf 13577380161132188991536) (lf 835619)) (node (lf 10671538318) (lf 1679437) (lf 3514795) (lf 16912449622))) (node (node (lf 11208351879) (lf 7315267629) (lf 14564368537) (lf 3457383)) (node (lf 7600842263877932630150) (lf 12685058227) (lf 1612345848116297798) (lf 10201374744)) (node (lf 32437539397651) (lf 1745101) (lf 1666395641519816754) (lf 15369355310)) (node (lf 1400995) (lf 12322848423588720590862) (lf 3178789) (lf 16912449637))) (node (node (lf 2885804043) (lf 1360113478899417126) (lf 120410617757850) (lf 3482023)) (node (lf 3422740499) (lf 1531963) (lf 130307900137643) (lf 10469818396)) (node (lf 102814874558603) (lf 7047028807) (lf 16443580633) (lf 933942)) (node (lf 56628003282983) (lf 132505178595529) (lf 3522863) (lf 56628003282983))) (node (node (lf 9887797121271134789642) (lf 3288702993) (lf 14832803997) (lf 3359103)) (node (lf 954862087250813074) (lf 4094124085) (lf 110016824881924623227781164) (lf 128653464518686)) (node (lf 85837127663781805736280076) (lf 58829979639883) (lf 1139544861982818492) (lf 13825130574)) (node (lf 335881) (lf 50033618214931) (lf 3473729) (lf 335881)))) (node (node (node (lf 89070240874630) (lf 102816082649227) (lf 16443482325) (lf 3473751)) (node (lf 96216999387271) (lf 63225610002451) (lf 106993846205060452603936802) (lf 131951059927056)) (node (lf 119307280507029) (lf 499745) (lf 132507057856689) (lf 16107044899)) (node (lf 2214846493) (lf 14832738507) (lf 3293453) (lf 128657491050586))) (node (node (lf 13356032135) (lf 11879686315) (lf 1794139) (lf 3309929)) (node (lf 82208726765350394861289480) (lf 16443154581) (lf 1908841) (lf 131951596797976)) (node (lf 32437673615371) (lf 1630279) (lf 68727329415253) (lf 11677876270)) (node (lf 1384611) (lf 936862535504150670) (lf 3309861) (lf 933990))) (node (node (lf 5033517067) (lf 97318524510351) (lf 68725718605901) (lf 3506547)) (node (lf 10134659219) (lf 1414163272303001642) (lf 129758144315562) (lf 138548935098396)) (node (lf 120407194820755) (lf 14564270279) (lf 68727329366077) (lf 119859250413626)) (node (lf 56628003266567) (lf 16174948557) (lf 3309875) (lf 56628003266567))) (node (node (lf 17043571204107) (lf 7583703057) (lf 139103053717661) (lf 3473791)) (node (lf 47830433718291) (lf 68723570860085) (lf 139104127639757) (lf 11677319203)) (node (lf 990895282651873420) (lf 99739700883462732043010058) (lf 1056893) (lf 13825261646)) (node (lf 15637815465) (lf 102158438020455122562727954) (lf 3227973) (lf 15637815465)))) (node (node (node (lf 4764852231) (lf 6862972516324592599178) (lf 12617996333166656897094) (lf 3391835)) (node (lf 96217938911371) (lf 102266662445218) (lf 893029) (lf 86871619387416)) (node (lf 118757524684948) (lf 581699) (lf 132506990739632) (lf 16912449571)) (node (lf 2214830105) (lf 14027432077) (lf 3244315) (lf 835685))) (node (node (lf 110511187370119) (lf 15906250925) (lf 12765570287955625000986) (lf 3506539)) (node (lf 114908697059469) (lf 30239992635415) (lf 13282160193960214593576) (lf 10940022812)) (node (lf 50031738707979) (lf 47834057990151) (lf 16980549845) (lf 13825065014)) (node (lf 1482921) (lf 1712209) (lf 3162411) (lf 138554169589866))) (node (node (lf 10403045515) (lf 96768768655502) (lf 16980353243) (lf 3342709)) (node (lf 12013723795) (lf 103916399583387) (lf 62129722712141) (lf 10603642910)) (node (lf 120409073868947) (lf 15638077641) (lf 14020102025498287898684) (lf 131953878499386)) (node (lf 96218610196615) (lf 16174948497) (lf 3359035) (lf 96218610196615))) (node (node (lf 43432789811215) (lf 132503030849681) (lf 6376087631) (lf 85771570872336)) (node (lf 47832447000599) (lf 8389107757) (lf 9298240007368016167116) (lf 12482723875)) (node (lf 10551960966121102983190) (lf 129207314784459) (lf 3195139) (lf 138552290541646)) (node (lf 58827026571307) (lf 1744981) (lf 3244363) (lf 58827026571307)))) (node (node (node (lf 9597689991) (lf 3288703019) (lf 1777753) (lf 3514795)) (node (lf 113810124955783) (lf 7852171315) (lf 1941733) (lf 102264782405656)) (node (lf 17044376608787) (lf 11953940565911115726914) (lf 64329148555315) (lf 113261375242286)) (node (lf 352291) (lf 44535523139655) (lf 3408159) (lf 16107044965))) (node (node (lf 900812294115631238) (lf 26941189349415) (lf 120960977617098) (lf 3285391)) (node (lf 936845489248256136) (lf 450585) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 102815008792731) (lf 113812943986823) (lf 1135041811574325428) (lf 1876022)) (node (lf 1876149) (lf 14027448525) (lf 3359023) (lf 1876149))) (node (node (lf 13624369291) (lf 3288719401) (lf 139103053766861) (lf 3219847)) (node (lf 14161436819) (lf 103366643761306) (lf 68727060930637) (lf 119857371365406)) (node (lf 1286173) (lf 15638012041) (lf 139104597410012) (lf 835651)) (node (lf 335911) (lf 63227757764691) (lf 3522875) (lf 335911))) (node (node (lf 43433863536651) (lf 1080961228892078224) (lf 6375989279) (lf 9664118800)) (node (lf 30238650327047) (lf 103916399665309) (lf 1974385) (lf 1335382)) (node (lf 87421510402190) (lf 129207314768011) (lf 3326211) (lf 835670)) (node (lf 58827026554891) (lf 7852466261) (lf 3457359) (lf 58827026554891))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcb2272c49709c9 0xd341d847bf86aa 0xcbc25347c1876a 0x178c334859c8f87) (w 0x1f1633485e28b3b 0x5da2cec59d0629 0xf0c1d847c78266 0x17a62c485e88787)) (q (w 0x142a3e4c6690b7d 0x19c42b547cb84de 0x168c3e7c5870f9b 0x15aa3e9c17b0fa3) (w 0x175a2c5c58b0cce 0x18742d745d78cd2 0x1f5618f81ad0be2 0x12b4313c5850c4d))) (q (q (w 0x16fe3e285be8faf 0x1efa3ecc379087d 0x19a432047db871a 0x16962c485a48fbb) (w 0x9622c9c61f0b25 0x73412347df8422 0x170c32385a08fc3 0x1f9617586ca8fc7)) (q (w 0x61a3f3c32f0765 0x4cc0bc47e9820e 0x1fb60fe82488fd7 0x178a3f7c3cb0765) (w 0x13a428a47f18bae 0x1afc1bc86c88fe7 0x100c3ed47f58d86 0x11142218485090e)))) (q (q (q (w 0x1fe627484c88fef 0x12223fdc42b0911 0x28c3b347fd8792 0x612400c1850fff) (w 0x1bfc00748038146 0x17fa403c097100b 0x15bc37645ff8c8e 0x202e21685489013)) (q (w 0x1802406c3d30911 0x160c2e846018c3e 0x198c33285e48b07 0x11d436f45d1862a) (w 0x185633486148bcb 0x167c334c6650bb1 0x1c0e381800e901f 0x3a30ac6150cc1))) (q (q (w 0xf1419648118e32 0x122423484651027 0x11544094815890a 0x19b6336856a9027) (w 0xcb423483bf090d 0x205e40a842b084e 0x206623484650659 0x206e39180a30ed1)) (q (w 0x207623b847b0ef1 0x170a40fc8170ecd 0xefc19648218b0a 0x1b6c23e87669047) (w 0x11fc23d86dc904b 0x11d439d4825904a 0x11d43c548278e72 0x1c1400748298efa))))) (q (q (q (q (w 0x53c0a9800e8e0b 0x11dc23d86ff0ef2 0x127c250855e9057 0x183632d860c905b) (w 0x19ba37ac6f5001d 0x170e2b585c30c8e 0x16242e3482f8496 0x20c630685fc8b8f)) (q (w 0x198a22fc45f0659 0x161c2d148338cca 0x168e05181888b0f 0x54441ac0990309) (w 0x20e60a8800e906f 0x20ee3be86ff0381 0x20f624f84a10ac1 0x1c663d487190381))) (q (q (w 0x16060d685810b61 0x6122d8c37b0889 0x4140c1483f812e 0x20e2421c14d1083) (w 0x53438146ff8dfe 0x133a41cc15502a2 0xf4c40c48458422 0x185e3328616908f)) (q (w 0x211c37448498c16 0x1682423c6e30dda 0x189c307484b8bfe 0xec41c78486909b) (w 0x1df2427c0a3077e 0xcb2428c6e308fa 0xefc24383ad071e 0x215632d85fc90a7)))) (q (q (q (w 0x1de22f2c5e50db9 0x17962f2847d08f2 0x1ebc42bc3e50f19 0xbb417586ce90b3) (w 0xc543e2866690b7 0x1f1617c86678ad6 0x21763a982eb0d8d 0x217e36682eb0eb1)) (q (w 0x218635c82f90e61 0x3a378c6f1001d 0x123437346fb8df6 0x2196107825490c7) (w 0x1f8e12587e302f5 0x146a338c61f0ce1 0x1912433c35506b6 0x7f416948698b0a))) (q (q (w 0x196c326486b85e2 0xed41c683848c9b 0xe0a437c3b310db 0x21c62218447071e) (w 0x21ce39d81cd0f19 0xb4243ac49f09f5 0x8c410c48778fe2 0x15ca43cc2dd05c6)) (q (w 0x42d3887b8cba 0x7dc0ff887d835a 0x192e332864a90ff 0xc52440c35d007d) (w 0x22dfc2490b7e 0xd0a2b9c5750ae6 0x20cc3214575869a 0x220e01683b28c87)))))) (q (q (q (q (q (w 0x15d61da85750761 0x1702442c22f0435 0x221412b48878cca 0x69c12c488584b2) (w 0x22164428889834a 0x7623f8c7f105a5 0xf1c19641d9834a 0x16262c485de9117)) (q (w 0x12b22efc2bf0d45 0x126c248488d839a 0x27c0c344918356 0x17402f84d0911f) (w 0x16402d84d09123 0x225627484ca9127 0x179a2fcc7dd0bf1 0x14b42af45858b0a))) (q (q (w 0x1f7601782568bcf 0x191244bc21104a9 0x13a42af45858b0a 0x117e22d845e9133) (w 0x179a44dc0d90305 0x158a2f3c52509a6 0x110a44ec4490a5a 0x191c31a489f82ae)) (q (w 0x8c411a82548c6b 0x228e0f582549143 0x9640f5802b03b5 0x17412c48a584aa) (w 0xa3416848a7910a 0x3c44486f09153 0x22ae33286328de3 0x1e12456c3c70765)))) (q (q (q (w 0x1592457c77f091a 0x162416748b189a6 0x18ce44386329167 0x1224409c4531025) (w 0xf242414887890a 0x111a45bc457116b 0x27c3f448b986f2 0xb8c0d388788fd3)) (q (w 0x1cb4130868e90f3 0x155a45dc23d04c6 0x135428448bd89aa 0x196e32d8624917f) (w 0xcb2460c0570761 0x102419648c388aa 0x231e05183b0918b 0xcb2464c455087d))) (q (q (w 0xd3c19648cb8852 0x233e22988c2919b 0x111a2f3c5e7097d 0x18d426148d186fe) (w 0x208e1e2882291a7 0xed246ac8210491 0xf241d648d78146 0x1c0c23a880491b3)) (q (w 0x1a6e34d800e91b7 0xc7c000887b0bd9 0xa0c145887c8bdb 0x6be0d7800e90f7) (w 0x61246ec3d30659 0xe4c24248df8112 0x11d43b348e18912 0x1db2471c81d0ed2))))) (q (q (q (q (w 0x1212472c77d08f6 0x157a473c48706aa 0x11ec3c048e98816 0x11ec34148eb8ee2) (w 0x11ec3b948ed8d0a 0x4a436048ef8f06 0x11d43c648f18ef2 0x11d439148f38efe)) (q (w 0x11442ab48f58e42 0x1e4247bc56909aa 0xeb247cc78308ea 0x1d433f48fb86f2) (w 0x111c1c7844291fb 0x11f4079817691ff 0x240e30b866a9203 0x17b2482c56b086a))) (q (q (w 0xe0a483c36306d2 0x2426221843f00be 0x14aa27dc39909f5 0x12fa166c4c5059a) (w 0xd4c020490b89aa 0xf742f640238046 0x109c196435387ce 0x109446543dd8856)) (q (w 0x232e1e788dc87cf 0x23761b381250871 0x146c28a823709f5 0xcb41ca84cc921b) (w 0xb6a266c3550fb6 0x5da487c2a9055a 0x7c02049118246 0x962020c0c1017a)))) (q (q (q (w 0x17c46048a39146 0x244e335856a9183 0x13223e7c7cf0c31 0x5fa48ac37309de) (w 0x19bc2b5417f8112 0x5da323c6470cdf 0x1dc3e949178fa2 0x15ac33886109233)) (q (w 0x1f463e887c68ce3 0x198c48dc6651225 0x198c332866a923b 0x17ce2f9831e8cc7) (w 0x1842322c6470c89 0x198c2ab46118c3e 0xedc1d146478ad6 0x162433946638912))) (q (q (w 0x174a332c56b05aa 0x49436a45d38bd6 0x247e40c84848cd7 0xa61d880290759) (w 0xa2490c2f105a1 0x3ac0c149238792 0x249e0168186924b 0xa61d680290685)) (q (w 0x120a494c10102ed 0xc7a495c399072a 0x246c2ec45ef8bde 0xa248dc2d30bb3) (w 0xcb4411892d86e6 0x23261bb88c8925f 0x12da18fc5f1063d 0x17c625384ad03c2))))))) (q (q (q (q (q (q (w 0xb4230cc61f0c31 0x1841c045d98bb2 0x1892498c4cb0992 0x11942af462590aa) (w 0x24ce08e843690ab 0x240e2b58903086d 0x24d624384090911 0xe8a49bc8190abd)) (q (w 0x1dc0bc4939866a 0x14fe250853e9277 0x85a14cc1a90531 0x69c10d4217834e) (w 0x8660d382188437 0xa5a0edc1a503b5 0x127c27c42978352 0x13f624f84fc89f3))) (q (q (w 0x81227bc49f09ed 0xc641b74205833e 0x81e0cf820686df 0x12da25ac4950969) (w 0x126429a44b7892a 0x14ce24c85328a6b 0x74a149c1a10525 0x125c27341d3833a)) (q (w 0x138e24b84e289cf 0xfb21f7c31b07dd 0x67c10143ed8636 0x7560ce81d48407) (w 0x123a19ec3170679 0x11e43e3448f8346 0x222644488a48f8f 0x241a43fc19f10fd)))) (q (q (q (w 0xc6c1a943198632 0x214e190885286a7 0x23e2c56f0f89 0x15fc000457d8afa) (w 0x15de2bb80008aff 0x22bcc5790001 0x169c0d640018af6 0x169e2d481ac8af7)) (q (w 0x6b22d4c5ab0359 0x16bc0d645ab8b5a 0x15ae339856a835b 0x16522cdc61f0b35) (w 0x197431045958bd6 0x16be32e85b28b5b 0x15da2d9c65d0b6d 0x197c2d345778cbe))) (q (q (w 0x15e632c85788b4f 0x17ba2d4c6590b51 0x18fc00045b78cb2 0x16ae31f85aa8003) (w 0x163a2c6c61d0b19 0x1874303458f8c3a 0x15f630e857c8bd7 0x16f218fc61d063d)) (q (w 0x17842bf45bd8bc2 0x6960d2800e8aff 0x3a0d9c1b3001d 0x69c00741ab8356) (w 0x6a60d4800e834f 0x3a0d8c1b1001d 0x1c2400745e18da6 0x181e38a800e8bdf))))) (q (q (q (q (w 0x3a30ec711001d 0x1c34007461f8d6e 0x3e33e800e8c43 0x702003c0070381) (w 0x340e0400b8016 0x124c18e848e801b 0x123e23e89288383 0x129a31fc32910a5)) (q (w 0x15bc3984659909a 0x10740ba83a88cbb 0x185c30685ff0876 0x197e489866d0cde) (w 0x1c7c339c3671271 0x1ade30b85fa8cfb 0x19f2369c66905a1 0x248233ec3b70792))) (q (q (w 0x1c0d447098252 0x96c18a470d8016 0x1c56118830a8e23 0xa2322c6450a11) (w 0x1b4c2cf484d86e2 0x20c641883a88da7 0x5e2429c125091d 0x212421d484b9096)) (q (w 0x241e08e8184914b 0x16c1c2492180da 0x21d2494c3b3075a 0x24e628a851b046e) (w 0x1cb448586350cdd 0x8ec27c493d8e56 0x16024a0c563127f 0xcc42f6494385ee)))) (q (q (q (w 0x1440b54945866e 0x23724a3c13d030a 0xaac07348dd88a2 0x60c0b5816f019e) (w 0x11ac1e884869293 0x25362bf86089297 0x572425c84b0749 0x1b40c3494f800a)) (q (w 0x1dc1de884a92a3 0x1f560fc87d49097 0x191a4a9c1251201 0x191e395872d09aa) (w 0x10e2322c4d50c89 0x24c41b083ab120e 0x19ac21c49558992 0x13241b0872312aa))) (q (q (w 0x1cc19c83a68cd7 0x255e1f5831892ab 0xf9433e86b70869 0xf2438f836708ee) (w 0x134c30b866a8cfb 0x21842ab86471226 0x112448e86b90e62 0x119c2328491126a)) (q (w 0x23d4393832d08a6 0x19ae393832d08a6 0x24c435bc50d0a91 0x1c8c1e4867d0e56) (w 0x112439089350e52 0x1024335849108a6 0x1cbc393832d081e 0xc1a183b28cd7)))))) (q (q (q (q (q (w 0x10da33ec38500b6 0x14862aa87090a42 0x158a384c4d30991 0xc142b14407880e) (w 0x247611984fc90c3 0x12124acc4c909a2 0x9c0d2466b8cd6 0x2576198831892b7)) (q (w 0x13a4498495f866e 0x258e31a860e92c3 0xcd42468417097e 0x11124b2c3e506ce) (w 0x2340c3496786f2 0x25ae0aa844492d3 0x19aa480c1911201 0x19ae393832d084a))) (q (q (w 0x14dc4a0c9410abd 0x25be29b855e92db 0x25624b8c4250909 0xbb4333497386f2) (w 0x1144094852092eb 0x25de2c2850a8a43 0x174617c85d111ed 0x10da47bc9770629)) (q (w 0x15924bbc12508a2 0x43c0b542ad855a 0xd9c48249798306 0x25ee1c784c8920b) (w 0x1cac1b3848d097d 0xcb24bec4d309d2 0x602237c46f08e2 0x18f2238c11d00da)))) (q (q (q (w 0x1024474497f8b02 0x138e31d84e291d3 0x26061a8834d0a29 0x260e28c83570a2d) (w 0xcdc20d80130751 0x13a42798908930b 0x124009857e930f 0xfbc30483a70746)) (q (w 0x182620b841b0192 0xa4a4c4c3910705 0xddc264498b8566 0x1604318498d89d6) (w 0x26461538298931f 0x2656171899385be 0xd6e1aa835b0fe5 0x265e22280dd07e5))) (q (q (w 0xc9c22a83771192 0x2326465848686ef 0x19aa4ccc335082d 0x266e24183d3079e) (w 0x3744cec3830889 0x267e48483f30012 0x3a23e5c3bd0f95 0x3a608c811b019e)) (q (w 0xcb24d0c5810cad 0x247222ec46108ba 0x118626484d10732 0x24762d485b90409) (w 0x157a4d1c06d0309 0xd842f349a589e6 0x179e221844507b6 0x269e1f480fb0839))))) (q (q (q (q (w 0x1efa4d4c4eb0991 0x14523dfc4090726 0x265c21f49ab89d6 0x26b61768314932f) (w 0x80c29882870a4d 0x1bbc39285bd0b02 0x14e418085628b7b 0xb7c06d8298935f)) (q (w 0xd844cb49b185b6 0xcd433583a30646 0x1f34300872106ee 0x26ce24183b70e52) (w 0x14bc29249b58e46 0x87c2de83db0be6 0x130421f84b10966 0xdac1b285090a0a))) (q (q (w 0x190432688ab06c2 0x162c3368913127a 0x1c743928729091a 0x135424183b70e5e) (w 0x1cb439889b50e56 0x198a282c7231336 0xcd4406846106c2 0x1f3430084910e42)) (q (w 0x141422a866b0e52 0x16cc10145bd8e46 0xdac26086638af6 0x135417d82f105fa) (w 0x20343968647127a 0xcd425384ad03c2 0x112439886ef0e4a 0x19b432d84590d72)))) (q (q (q (w 0x1cac24689131156 0x115433587290e5e 0x16f439087230a0a 0x78422b89b283c3) (w 0xe344cb42fb8e46 0x115c241832705fb 0x1492282c72303c2 0x267a2dec66d0c9a)) (q (w 0xbec282866b0646 0x1c8c1ce81e108ae 0x265c3ed848683c3 0xf9c22a842505f7) (w 0x7860f087230e4e 0x12aa282c3610e11 0xc9c3354647895e 0x112449946b98646))) (q (q (w 0x40436a84850306 0x184430c841d01d6 0x1ca438d83350f9a 0x1c8439781e107ca) (w 0x1bbe46587f28dab 0x26621f0c3e112ad 0x232c4d5471d87ca 0x1f6e338871c8e4b)) (q (w 0x1b5420f87210e52 0x5da0f0c72f03c2 0xe4421f46d581e2 0xe4c19649338732) (w 0x148617885208727 0x265a49ec0930309 0x255e4b98461064e 0xa24ccc4eb0659)))))))) (q (q (q (q (q (q (q (w 0x1f624cdc3ad069e 0xdc44cb47d98806 0x26ce11982169357 0x172613885a70b91) (w 0x26aa4b6c96d0659 0x25bc19649ab864e 0xde44ab496f88be 0x14c4142852692af)) (q (w 0x1f6620487d8936b 0x16024d4c3731351 0x5ea4dbc26904da 0x195429949b98202) (w 0xe3c46249bb863e 0x26864d08532937b 0x14521e1c3730785 0xf0444549bf8722))) (q (q (w 0xf1c25c89389117 0xc8449649c1865a 0xd6c474832c925b 0x17c0c248e989d2) (w 0x24e24e2c3b51387 0x173414949c7937e 0x27261a484a68527 0x193a100c2010989)) (q (w 0xe5449f464f8c22 0xeca49fc5630abe 0xf9420c49cb867e 0x273e09d8180939b) (w 0x121a4e8c3e5082d 0x78438f86b91046 0xf9c24449d38e4e 0x274c4ebc46b13ab)))) (q (q (q (w 0x78438f86b91046 0x19c44e849d38e4e 0x11cc31f832f0e42 0x208c2448487083e) (w 0x1c9c0f0871f0d72 0xf9a338c9d30e46 0x121c338872708aa 0x78438f86b91046)) (q (w 0x1ae441184890e4e 0x1cbc39381e10e3e 0xf9c22a89968ce3 0x276640c848693a7) (w 0x1c9c35c88230ce2 0x19c621481e10e3e 0x24a24ecc42913b1 0xd6e190834f06b6))) (q (q (w 0x1ae441186710911 0x78639381e10e3e 0x1522338c457090d 0x19740f046b98a72) (w 0x27664ec84888cbb 0x276e0f085710e59 0x277632e872713b1 0x18da286c50d0abd)) (q (w 0x25f439586730c02 0x1ca42af88990e42 0x11941db871f0a6e 0x277439787271196) (w 0x18de391865d13b6 0x1c7e19683990a29 0x13cc28a85470abd 0xefc2b8872d0e47))))) (q (q (q (q (w 0x1c9c21483e71032 0x1ca632e863703c2 0x1ca439388150c6d 0x37c1f946378cba) (w 0xf9c21282fc8e53 0x15bc398845713ba 0x78631b81e10e4e 0x25ba17ec3bf07cd)) (q (w 0xf3c1e985370d6e 0x1c9c32e89db1196 0x7864ee81e10c6e 0x10da31bc093030d) (w 0x61436b465d8252 0x16cc1034727831e 0x4ec37a472b8af6 0x1cc610882e28e5b))) (q (q (w 0x155a4bec05d034d 0x4f439649db85e2 0x27760cc86ba8e5b 0x22fa4efc21505c5) (w 0xa8c2aa45858b0a 0x97c2bd49e185e6 0x4c42be49e384ba 0x119c19649e5825a)) (q (w 0x27a624189e788d6 0x27ae12e825f0359 0xb7c4f6c2a705c5 0x3400586f493df) (w 0xb7a4f8c0070e7e 0x76c12c49f38422 0xa9c2b149f59146 0x230e20488c293ef)))) (q (q (q (w 0x37622280dd087d 0x1c96212872507cd 0xeca4fcc13f0309 0x1c72436c86d0146) (w 0x1c72418c3351062 0x1bd2452c3e5114a 0xe024fdc151029a 0x27f626884cb0722)) (q (w 0x121a4f8c73f13e1 0xe3c46649ff8796 0x5c2466c3b10766 0x102500c16f01a2) (w 0x10606081f106be 0xb6a060c1ed03b5 0x1aa1afc2df01b6 0x280e0b5816d0472))) (q (q (w 0x1ad2502c45f0885 0xaa414c4a0785f2 0x17de2d485f69413 0x6a2505c4d30a11) (w 0x922506c0d7004a 0x1fc418a4a0f8b8e 0x2846153830a8fe3 0xe4a509c0d70351)) (q (w 0xe4e2238445080a 0x27d40ed81b50435 0x88443e4a15910a 0x28661078994942f) (w 0x161613785851359 0x286e0d381a504b1 0x1a1a4e2c0991389 0x98c1308791079a)))))) (q (q (q (q (q (w 0x13444d984c8943b 0x287e31984c29367 0xed41d8834d0725 0x28860a98184869b) (w 0x21f2511c37909a1 0x14a2512c1cf038e 0x134c2674a27851a 0x28ae2d9857a9453)) (q (w 0x14a2516c4af0951 0x171c1234a2f8c96 0xc74249887c9463 0x127c28a87a09467) (w 0x8ec27e4a35893a 0x53c06c8188946f 0x50423184449473 0xfcc20284449477))) (q (q (w 0xc0048108947b 0xcfe19f88ac947f 0xc8c22d84071409 0x22b61e38342880f) (w 0xa0e14182ef059d 0x121424484671045 0x1c0a502c42d05df 0x1222520c105020e)) (q (w 0x290408b80e51046 0x208c23584869487 0x290e521842707ba 0x178c3e489510495) (w 0x1b0c0cc82f9062a 0x205c3ca8a411486 0x17942b482bf0d4a 0x290e23a88e31052)))) (q (q (q (w 0x29160498a41030d 0x61406a88830e05 0xf2c31b88e30bca 0x179452186870126) (w 0x8a31bc47511c6 0x146c05f83b303e2 0x1a1c47c8093148a 0x96c1308263143a)) (q (w 0x11d447185e50c6e 0x2fe06881828047 0x1592068c9bd090d 0x24d446641f189ea) (w 0x23ca31bc48909eb 0x612011c023039a 0x2336381815d013e 0x23ce40a82fd13b1))) (q (q (w 0x2662011c023104d 0x121a413c51910ce 0x15d24ccc48505fa 0xeba50ec00306fa) (w 0xf9c21483750686 0x179404c80031052 0x27121bac48911c6 0xdd41e289c58686)) (q (w 0xdd647185e50006 0x41c4e240238046 0x207440d81871482 0xf1423a85e50046) (w 0x28fc0c349c591c6 0x233423389989487 0xb412c886d0422 0x271452187030056))))) (q (q (q (q (w 0x23d40c3818501aa 0x20742f280231036 0x238c41484751046 0x23040168702919b) (w 0x61406a88cd0766 0x207423a881b030e 0x8e47180230bca 0x18e031806510f9)) (q (w 0x1452032c48d0a4d 0xe4426847038972 0x21c33c481b8996 0x1d4341481d80f2) (w 0xe9a460c81d0db6 0xef428548cd866a 0x170e2e1824c91eb 0x10624e2c0870fa5))) (q (q (w 0x48c35f4a438202 0x1b2a522c74b0db6 0x291e3ab86e90246 0x1eea524c4ed0995) (w 0xcd41d44a4b8ae2 0xb7a526c7730f5a 0x28de40d84cb146e 0xbb4459c8b30ad5)) (q (w 0x80c2be85ba949f 0x2c003860694a3 0x2740c34a538f4a 0x53c4204a55820e) (w 0x69c0d2825294af 0x256a0d2c00b000e 0x256e12a825300ae 0x112422885650e91)))) (q (q (q (w 0x296e1af895a94b3 0xb7a0d2c00d0349 0x2c2f04a5b94b6 0x1b8c00686e3000e) (w 0x146c1ca88748bc3 0x5340c448758a2e 0x2740d94a5d820a 0xc0c4d84a5f812e)) (q (w 0x298e27884ca94c3 0x2740c4420b8416 0x82445082de94cb 0x299e465851a9143) (w 0x612534c3670745 0xe5c0b84a6b914e 0x3a0b8c46b090e 0x29b604e8091012e))) (q (q (w 0x5440c2805905bd 0x1214470847294df 0x61450682dc94e3 0x29ce19a8736941b) (w 0x283253ac48d0e81 0xd8c1a94a0d94de 0xe6427c435386d2 0x29e610889fc94ef)) (q (w 0x134253dc02b030d 0xe5c2434a7d8422 0x21c253fc16b1406 0x11ca44dc0091136) (w 0x2a0647383210646 0x29de2b08a770ac5 0xcb2541c42d0909 0x95a542c3d107aa))))))) (q (q (q (q (q (q (w 0x1782543c0250056 0x262a544c27904f6 0x22624c5c29d018e 0x1592156c4e9055a) (w 0xc042b04a8b9032 0x10a44064a8d8a72 0x15642a44a8f9032 0x211c21484bb0a2a)) (q (w 0x13fc2a586e31032 0x2a464658482908f 0xf9a549c8470909 0x2a5e2af8a9589e6) (w 0x120a54cc4e90ac1 0x1ae425c88190a1a 0x1b8c54985e10a72 0x1452549c5450a1b))) (q (q (w 0x2a542b04a9b8aba 0x1b8c3df8a9b0a72 0x2a5442385e0952b 0x2a5a423ca930a1a) (w 0x211c28685430dc6 0x211e1b384388a1b 0x129a549c14b0885 0x11242b246258c4a)) (q (w 0x2a5e1bc83b0952b 0x2a6e1e580950761 0x1f5e24687d70cdd 0x2a76191832707b1) (w 0xfa54fc05904a5 0x2a7c12b4aa186b2 0xc841ee880c953f 0xf241eb88c09547)))) (q (q (q (w 0x2734327852a954b 0x7b412b464f87ca 0xe143e041ed83de 0x12ec43a47c18642) (w 0x1b560c586d4954f 0x284a554c09710c9 0x2aae16e82df041e 0x46a556c4590fed)) (q (w 0x21c39b40e381c6 0x41408386f4955f 0x13ee24f84fa9563 0x26b2559c02f03b5) (w 0x15b445f49ad8ade 0x1c36006870c917f 0x22f21e3c3c70e05 0x11f452148bd8ada))) (q (q (w 0x273623a89cc9487 0x19ca4b4c10712d1 0x11e44bb467388ee 0x24ee23f893a92ef) (w 0x1faa46ec47711b9 0x11dc38e47eb88f2 0x269e23e89a68e3b 0xd6a4a9c18b12a5)) (q (w 0x11f44dc435586aa 0x11f60d18a3286b7 0x26ea31fc3270c7d 0x11dc3ed49b98932) (w 0x16162b885848fb7 0x101a4ddc19f14a1 0x53c44d44078656 0x28ce0da8aa69137))))) (q (q (q (q (w 0x21324c2c47b1309 0x11fc425484d8642 0x17462b685d09097 0x2782452c4771149) (w 0x67451249e18ade 0x274e21289d2944b 0x274232fc47f0cbd 0x2450c49d188ea)) (q (w 0x241623b89049433 0x21b2418c47b1061 0x15bc4ba486d8146 0x293e2b78a4e92eb) (w 0x13e24b2c47b12c9 0x10f41c24a518466 0x1234254438580be 0x253e001894e954f))) (q (q (w 0x30255ac3790699 0xcd42554ab7805e 0x1b40e182569573 0x2af61c683809577) (w 0x22b646388ad11ad 0x2afe24e849f0a2d 0x2b063bb83350f61 0x120a561c7c10685)) (q (w 0xc8c193840507b2 0x2b1602d825487b3 0x132c2648061042d 0x12d64c784b4842f) (w 0x221219fc09f067d 0x2440c34ac786f2 0x132c40d84fc9593 0x2b2e0068a1a89fb)))) (q (q (q (w 0x296a566c3670989 0x35416e4acf8422 0x14961f2852495a3 0x198a569c4570ac9) (w 0x67c0278ad58442 0x282e505884495af 0xed256cc4af0a91 0x22f23eec0a10fba)) (q (w 0x190c45f4adb85f2 0x9dc12a4643917a 0x2b7e44987de95bb 0x2b8627e82370995) (w 0x111a571c2650cf1 0x55c4ad4ae586c2 0x2ba619a86da95cf 0xa2304c3350c11))) (q (q (w 0xc0416e4aeb86f2 0xbe413788f695db 0x1a8a47bc5690332 0x1a6a577c6a108f6) (w 0x1c354800b001a 0x1c3104af18d52 0x2bce3ce800d0016 0x69a57ac20906bd)) (q (w 0x1bea57bc00d000e 0x1db4006800b000e 0x1dbc0e6873695f3 0x2bf609186c295f7) (w 0x287e0fe8a1f0fd9 0x73425f86330495 0x1d643998753091a 0x4cc57e4633943e)))))) (q (q (q (q (q (w 0x40407886a2943f 0x1ccc0fe874295fb 0x4a409986b495ff 0x2c0e09286bc9603) (w 0x2bf434e80f30e71 0x2c1e005800e960b 0x2c00680070bdd 0x345294b098f32)) (q (w 0x28c6518856a94a7 0x19ba585c3cd0a35 0x11c50b4b0d8ada 0x1b52587c24b048e) (w 0x63c24746d58246 0x298e1068a629623 0xae2589c2630629 0x2c5e0628b158516))) (q (q (w 0x12640ef82a30359 0x289e1f28a268547 0xfe1ac80b9007d 0xe9419a83670f55) (w 0x7343d540b9874e 0x1fb612587ed0e86 0x1df4360846b07b9 0x1aac0c986e49633)) (q (w 0x2b760488adc9637 0x122258ec56f0aad 0x232c46c832d069e 0x1d436e434f8efa) (w 0x250e179894291b3 0x295458fc13d1009 0x2c7e58f81849643 0x4fc506ca0d0305)))) (q (q (q (w 0x17944ab88249647 0x2c9e11d8a5a964b 0x91c1258047040d 0x2cae0dd84fc9653) (w 0x259a0a1c1431009 0x4ec42049678296 0x2cbe03683b2965b 0x2192598c0910309)) (q (w 0x18d4260408b8116 0x2cce04d825490cb 0x15ca59ac13d11bd 0x16a42714b37825e) (w 0x2ce61ee848889c7 0xde445a8453069d 0x20942f28b2506ee 0x152c248842d0ad6))) (q (q (w 0x1ce42b782bf0d46 0x1e1414682cf0b12 0x7cc17687390f02 0x13544328b0c869f) (w 0x11243fb8778964b 0x9d4139883a9677 0x2cfe4cc8824967b 0x1df445e8a4f0892)) (q (w 0xbb416785d70cc2 0xa22ebc74d03e6 0xd8426983c9078e 0x293c26284c1104a) (w 0x18d42eb8783115e 0x1e1414682cf0bb6 0xbb439c81f3069e 0xf5c28d434f8e9a))))) (q (q (q (q (w 0x20941bc85e48baf 0x2d061e584888bb7 0x4740998b3b0aad 0x176c2c585d90cc2) (w 0x124426584d109a6 0x1b74176856f0efa 0x1ce43c2828d0f02 0x12142338a848bb7)) (q (w 0x252c1ee8b3b8912 0x63c34286c11687 0x6542c24b45832a 0x16161db83cb0d0a) (w 0x16ac297860507d9 0x4ac09985270a56 0x293c2ec864b03f2 0x1816176856f1226))) (q (q (w 0x22d442684531381 0x12225a3c77d0792 0x10b45a387830b0a 0x1a8c30288250bca) (w 0x123415e82bb057e 0x152c37e877b0efe 0x1e1414684bd0dba 0x1d341a785db0e72)) (q (w 0x1a8c3be8b44869f 0x47440045858326 0x132428887dc8bb7 0x28c1bc8a97115a) (w 0x1a8c59686c08c0b 0x1a14402819b0332 0x1f76048809d012e 0x2224015805d1009)))) (q (q (q (w 0x614400c0d514d6 0x4144e74889830e 0x61c08288da915b 0x176c50e85d90fd2) (w 0x27f22edc39d0146 0x7cc12d84d1158a 0x176c4718a4f12ea 0x255a2edc2ed0ade)) (q (w 0x2012302c4910c0a 0x236e04e809714ae 0x25d40f9825b04a9 0x20ac0c249cf949e) (w 0x1d9c46d89cf14aa 0x12442a585db0c0a 0x1fa41ba8a148bb7 0x15ca1bac0a3139e))) (q (q (w 0x1b41d4857b0672 0x17fc09a813703f2 0x19bc2ec8a4f139e 0xdd43b388e306ce) (w 0x1bf43bd875d0ef2 0x1dfc3a682ed0ade 0x236c44443758f02 0x1e1414685db06ea)) (q (w 0xafc35182bb057a 0x177a1bac7390e9a 0x2004448880514aa 0x1f740c3818501aa) (w 0xd3c24883750e72 0x1a8c59086c0869f 0x61406a819b0332 0x21321bac7dd030e))))))))) (q (q (q (q (q (q (q (q (w 0x70c12845db877e 0x1f7647885d88c0b 0x15ca400c5df0e71 0xefc1ee484d81fe) (w 0x117e4c1845e9113 0x120a060c0270181 0xff429a48db9046 0x23c625d85488a6b)) (q (w 0x1d344e7c28d0f09 0x1b4c36a4a158e72 0x2a0c2ef46d38246 0x48c43b46d58e72) (w 0x12e435c883a90ef 0x2064216827304ea 0x96c18a85710f06 0x10c2b946b98efa))) (q (q (w 0x24440bc80f901fe 0x115c2f240438246 0x894021857a94d7 0x17742cd858702ce) (w 0xc5415e82bb05a2 0x1ce437e877b0eba 0x299a021c1230892 0x206423281678972)) (q (w 0x1ae402185710f06 0x1df423686c110ee 0x1b02021ca6b0dba 0x10e02182eb08da) (w 0x11b436082eb0da5 0x1b5453580430d46 0x1e1c39c874d142a 0x1b742c286dd069e)))) (q (q (q (w 0x61408288068087 0x4740c142258306 0x166e4b888c88b0b 0x17764568a55163d) (w 0x89404b813b1009 0x10c2eeca550bba 0x121a35cc7390bbe 0x109c54246d38a22)) (q (w 0x207a403c485090e 0x89408e85d91056 0xa342ef877d14aa 0xd3c3c387390f0a) (w 0x1ae436082eb0086 0xa342ec40438e9a 0x15c45478782844b 0xd3c3c3877d0086))) (q (q (w 0x98c4ba40438daa 0x1ae61eb8488869f 0x191a36ac1cd0efd 0xd1c25b4647865e) (w 0x176240fc4a9095a 0x15ac2e9828b162e 0x7d4042887c8517 0x92c15e82bb03f6)) (q (w 0xa2c2b585c7048e 0x20ae2b782ed039a 0x15ac2e382b1048d 0x122243bca4f0ade) (w 0x1a141eb8935104e 0x96c13182610f06 0xe6419648278efa 0x1a12433c51910ce))))) (q (q (q (q (w 0x6b45a0857d00e2 0x7ec0fa87670496 0xa2c43b882b0b8e 0x1bf43bd875d0ad6) (w 0x1c60e682ed0ade 0x170433489cf059d 0x114c471428b848e 0x12243be87fd1196)) (q (w 0x2b6447b45c1890a 0x208c34286c1081e 0x10b43be8b41140a 0x2cac074482b876e) (w 0x114c19683590922 0x1e0c41588e308b2 0x1c414581f30b82 0x10b44708489090a))) (q (q (w 0xaf415d82bf0d46 0x1e1c176877d039a 0x1c639c877f104e 0x1472145c2ed0515) (w 0x10b41cc839b0082 0xf5c244848707ce 0x98c13087830d0a 0xa2a020c77d04b6)) (q (w 0x1e040fe80410daa 0x10c390873900e2 0x2cda020c74d0f0e 0x1c62bd80438256) (w 0x22ca145c0f91099 0xf9c406451d83fa 0x11ac41189d48b83 0x11ac1f346d588ce)))) (q (q (q (w 0x20ae4eb8486904f 0x14d629385350a55 0x16042d686570382 0x1ec2be484d8af6) (w 0x7d412348778102 0x22ce2748518915b 0x1b7247bc3d7090d 0x10244334971960a)) (q (w 0x273e1e4851a90cf 0x39a4ebc46d1505 0xe5450085670a72 0x10b42128171072e) (w 0x11b4415848507ce 0x1df417282eb0d82 0x10b4551891e81cf 0x15c447187dc82e3))) (q (q (w 0x12143c1846d08ae 0x1a8c216881702e2 0x1e1414680e7057e 0x10439c874d0efa) (w 0x224c02e834c8083 0x12ec41d40e789a2 0x8bc11b84ce82e3 0x1d360fe82ce869b)) (q (w 0x1f7613d82791075 0x94a500c48d0a55 0x139a502ca9f0436 0xe24273497f92fe) (w 0x299e1b083ae942b 0x123448988ab0989 0x2b16318881e94d7 0xf9c2424ad98b02)))))) (q (q (q (q (q (w 0x2c7e1e883e6962f 0x20aa590c19b0d45 0x2ea595c4671196 0xf543fd4b378222) (w 0x2d1e0a08182968b 0xd6a5a4c1990d81 0x82443a4b4b80ee 0xb7438a82e2969b)) (q (w 0x15e42cb81388e2b 0x27c425d87448273 0xc5c18d841c8b2f 0x90c12b81e0969f) (w 0x2d4612d806d0386 0x22325a9c32f075d 0xaec2bd4b55866a 0x1f4041813896af))) (q (q (w 0x2d6e050825896b3 0x19d25aec08113c9 0x146a5afc67f057e 0x9ee1e684bb04f6) (w 0x1a5a557caaf0dad 0x5ea5b0cb0501ee 0x98c3334b63810e 0x2bde0058af696cb)) (q (w 0x1f5a417c1cd105d 0x294a5b3c1cd066a 0x1e42df4a538f4a 0x131c4c445bf84c2) (w 0x4943c8498980c2 0x15cc31c4b698d96 0x2db6025820696d7 0x2dbe3b481290d7d)))) (q (q (q (w 0x2dc63bc81010e75 0x50a5b9c12d0bd9 0x1a40b74143828e 0xc002815a80d3) (w 0x1c0068b06828f 0x2c1e099873282df 0x26e2034c30900d1 0x15c45b243098692)) (q (w 0x10e41f084369373 0x2ae60e68ab887c3 0x45620484110229 0x15f25b2c3350959) (w 0x13543b94b75808e 0x1efc0b54b778ee2 0x1c006861e96f3 0x4f40bf4b7b8016))) (q (q (w 0x2df6231856482ff 0x2c003800d0c39 0x145c11d887496ff 0x4d409b857c9703) (w 0x2e1603683ae9707 0x4c6098836d0875 0x7bc5c3c22f15ed 0x2e2e0e68aa69713)) (q (w 0x1eca571cae30dd1 0x1bb25c6c75703fa 0x1a123f5c75b0fd6 0x48c33b4b8f80f2) (w 0x1e845bf4b918d02 0x2e4e19a87ac96ff 0x1dda0b7c68902dd 0x2ddc2ab4b9596ee))))) (q (q (q (q (w 0xde44d94b778eee 0x85e2748216972f 0x2a4c16e84070e51 0x1e52203c14b08c6) (w 0x4cc3ca47298fd6 0x1b145bd47eb8eb6 0x2dee0448a209527 0xe124e1c0891385)) (q (w 0x7c01f4385871e 0xa8e0ce82a2807f 0x29a2466c47b1199 0x15c43e54a6988ee) (w 0x4c623c81308f97 0x12d223cc0d715a1 0x100c1ec44b5892a 0x198e0cf866287b3))) (q (q (w 0x138a568c19f15a9 0xc8c0b344e3892e 0x25fe24b897e82cf 0x21ea05cc4750171) (w 0x11fc4e2487b8342 0x271623d8b6688ff 0x2a8a203c305080d 0x11dc4234ad5864a)) (q (w 0x11d623a864e908f 0x219a322c56d0c89 0x11dc1f0464f957e 0x11de23d860887c3) (w 0xfcc20283271339 0x8cc57b440590e2 0x182657486e48467 0x1b3a433c0f31221)))) (q (q (q (w 0x114435e499d8252 0x11244034ae98e9e 0x1ba40c586ca95ef 0x11545428b3896cf) (w 0x232259cc80708a6 0x1e325ccc485084e 0x106c4e68b9b866a 0x2e7e1de88cc973b)) (q (w 0x13f25a7cb4f0eb9 0x4a43c64ba18476 0x41494ba38d8e 0x1224550811a8527) (w 0x2d9e5b386ae9543 0xec2218c4310985 0xb42261c4cf049e 0x2e9e1788ba58246))) (q (q (w 0x2ea65808a1f0dbd 0x91a5d5c1a709f9 0x284c1714bad84c6 0x53409f861e975f) (w 0x5b4183800c8c3f 0xe401d846f00d2 0x2204089406981c2 0x4c5ba40e1822e)) (q (w 0xcd43ba4307835a 0x6840d1852a88df 0x28061f28a009103 0x273420d846f0f5d) (w 0x2254118821688df 0x2afc2ae845e96eb 0xaa615489f688bf 0x15e02f80570ae9))))))) (q (q (q (q (q (q (w 0x2b3202fc3710881 0xf343f34441891a 0x27de1e683b28fcf 0x1a821b8c37107cd) (w 0x54c41a4bb18326 0x28c50d47058e0a 0x286e40c8482906b 0x16c251eca3d088d)) (q (w 0xe444cb4bb382a6 0x84413e4bb5864e 0x127424f8514976f 0x2eee27d85189773) (w 0x25c259fc851167d 0xf9c443497196c2 0x21444128b3f08aa 0x55450645e58bca))) (q (q (w 0x21460cc8674904b 0x283647288cf090d 0x19da59fc47b0eed 0xec25dec1970336) (w 0xe162f28185070a 0x1aba428c8510d29 0x2eaa5dfc68f0336 0x9bc3214bab8362)) (q (w 0x6ae0d58baa9783 0x1afa59fcb3f0f0d 0x17925d5c6c108f6 0x284c0c44825904a) (w 0x1ce423d87369787 0x1aec4358732978b 0xafc5e2486b8e86 0x7bc1178bb6978b)))) (q (q (q (w 0x2ede28c84cb0a2a 0x2aca4e0cbb91381 0x2ace442821b036a 0x1e043c18adb0f0d) (w 0x26f40144bc78d82 0x121c41488e30852 0x10a45064bc98912 0xc2c23c4a0d8912)) (q (w 0x99426a81830c66 0x1ea438286890cd6 0x10f40df81bd0f3a 0x24c05187a106c2) (w 0xa4467806d013e 0x116450683851382 0x15a45e4845708aa 0x10a424389350bca))) (q (q (w 0x2bac50643858912 0x122421483851792 0x5340a8861c870b 0x18ce10789f48ad3) (w 0xe141e289e71331 0x9bc0cc85d08cd7 0xf2447c87810ef2 0x1b041c283cb0d0a)) (q (w 0x8c47188290cd6 0x1e1c40c896c8ba3 0xf241e288290ba2 0xe1401188e3077e) (w 0xe0e1c683828ba3 0x23b4335c2f91781 0x2cfc4658a8511de 0xedc5d588eb11ca))))) (q (q (q (q (w 0x114c22b83850892 0x1e84196470588b2 0x1ea433586c49053 0x2bba475c79d0d12) (w 0x204c4cc48ed978a 0xe141e485d10f42 0x128424e854891df 0x1204229882311f3)) (q (w 0x23b41c285d11383 0x1cfc15f86a8941b 0x26664768a0d1332 0x266421687050909) (w 0x23ac44347058ba2 0x116438283cb11de 0x10b4242844908ae 0xe141db85d11332))) (q (q (w 0x1c161bb8b168ba3 0x69a443c15111bd 0x17444c882e3042a 0x23be04f818891d7) (w 0x25ca4ccc0230081 0xefc2e889990922 0x26661c288ed0792 0x2002506c8370bc9)) (q (w 0x126c1c948018046 0x20040aa837912e6 0xefc1e483c51332 0x17441c285e511da) (w 0x17940a988d08727 0x41c08c48018ba2 0xfcc1ac88010df6 0xf742428453119e)))) (q (q (q (w 0x17441c28a5706ee 0x11ec47285e50726 0x23aa23dc8e30082 0x20944218183020e) (w 0xe4c471847b02aa 0x28340d5447b8bca 0xe4c3f480411086 0x11ec1e485d10bca)) (q (w 0x1fa40d54801870a 0x126c4098bb301ba 0x2004011837912e6 0xe4c23d83bf0792) (w 0xe4e2e883850bca 0x238c22b882d0e09 0x247a23dc5d10726 0x11ec1c283c50efa))) (q (q (w 0x1df417e80230726 0x8e1c2847b0046 0x20b441187d90909 0xe4c23d802308ae) (w 0x2142011c3850ba2 0x65c35e4385977a 0x8c2c543938d3e 0x1ddc423879488f7)) (q (w 0x26743ca458b8f6e 0x6540c786768ba3 0x1b6c48286e68bcb 0x1dc34947058dbe) (w 0x200649088468fb3 0x1f3a412c02312e9 0x65c36147cf8046 0x63c36148518d4a)))))) (q (q (q (q (q (w 0x64c34a48d18dbe 0x239640689e691c7 0x170e01181cd0b85 0x146425d84ed0bc1) (w 0x185442348eb8a36 0x63c4714615917a 0x23b61b3890a91c7 0x12224bac023149d)) (q (w 0x9dc12b499987aa 0x260e2748982933b 0x199a506c1990d0d 0x65c35a46678046) (w 0x281c3764a4f8d2e 0x238e4718a4e940f 0x1e52527c18f0d9d 0x25dc36d4aeb8ade))) (q (q (w 0x73433f49778d7e 0x15bc5254aef8d16 0x2cfe10781a69497 0x2eae3d681cd0e89) (w 0x19e2336c0230cd9 0x240a5d9c6b50332 0x13a454549038046 0x17945d9483d907a)) (q (w 0x12241eb86908bcb 0x5de01181769767 0x105a0bdc02302f5 0x8c0bc44178046) (w 0x5f6011817c82f3 0x10da21cc0230871 0x8c21a44378046 0x106e011841a886b)))) (q (q (q (w 0x106220ec0230839 0x8c21d44198046 0xe9601183a48877 0xe8a1d3c023074d) (w 0x8c1d443a38046 0x1f4e01187d28753 0x1f123f1c0230fc5 0x8c48847c58046)) (q (w 0x15ae011856a9223 0x1f32489c0231225 0x8c33747cd8046 0x199601186648cdf) (w 0x148248bc023122d 0x8c4aa45218046 0x78601181e092ab 0x1972526c0231499))) (q (q (w 0x8c3eb465d8046 0x16f601185bc8faf 0x2c322ecc0230bb1 0x8c5924b0d8046) (w 0x1476011851c964b 0xd3a322c0230c89 0x8c535434f8046 0x28c60118a3094d7)) (q (w 0x2d42417c023105d 0x8c48d4b518046 0x246601189189237 0x8924dcc0231371) (w 0x8c5ce42258046 0x219e0118866973b 0x11ba5a7c023169d 0x8c3e8446f8046))))) (q (q (q (q (w 0x8e0118b628fa3 0x1f3e2b787cf11b9 0x19f25b1c7a5151d 0xf2428c80290722) (w 0x2f1639183e69783 0x1ef23f1c1cd0fc5 0x15144df4bc98ade 0x120a4dfc3c907ce)) (q (w 0x286a5b1c42916c6 0x2d8c40c8bc50f4a 0x157a50dcbc90f4a 0x9540f046b78d6e) (w 0x1ada5b1c06d00f2 0x10941e988190a6e 0x2f2450d87a51196 0x286e308841a8d6f))) (q (q (w 0x25c658289710dad 0x105a5e2c56f0f0d 0x196656087b10cb2 0xf244cd8bb906e1) (w 0x2f262b7874886e3 0x1ea25e5c56f0f61 0x1e434947a98ade 0xea25e6c56f0eee)) (q (w 0x1dda312c3350c4a 0x15bc3db4bcf8ade 0x2f4e19a841c97a3 0x9e12a802703b5) (w 0x95a5eac8cf0905 0x2960ed8a9f014a 0x2a7e2cf8617086d 0x952392c7250a91)))) (q (q (q (w 0x25da060c2530182 0x1d9c3bb876907ca 0xd9c05c878092ef 0x5dc3e38b028173) (w 0x1ce43f1877e8f8f 0x236434247e38dba 0x2c0e03b817a91b3 0x142c284822b0969)) (q (w 0x2f66327848897af 0x2f6e3ac89ad0f79 0x2f763de82f90d99 0x17b25efc12302f1) (w 0x285a2f6c3fb019a 0x314025801903be 0x5ec0bc824b0492 0x6615085a50b8e))) (q (q (w 0xc5225ac1e90969 0x181a00cc5e90032 0x5fc4b481830276 0x15f415d81ac82ff) (w 0x7140e581f503f6 0x285e2e3824b0492 0x4140838b350c0d 0x41c0828606966b)) (q (w 0x2f8e2d2856a97c3 0x7cc2674be582fa 0x277a5f4c36117cf 0x266434849df82a2) (w 0x2064366842b0332 0x11825f5c7a508da 0x1ed41d18bed86c2 0x1f3432283350c02)))))))) (q (q (q (q (q (q (q (w 0x1dd424887850f5e 0x15bc3fd83b7078a 0x1ee41378beb0f7a 0x66436689e715aa) (w 0x5fa5f7c6910f4a 0x28a44ed417f966a 0x1d643da847b0cc2 0x1740a887930c2a)) (q (w 0x237c5bd89c3023a 0x1b3417c856f0892 0x2fac3de8bef02fe 0x15ac50b874682ff) (w 0x1b4397875904c6 0x60c56480c3029a 0x5fc5f08607030e 0x15bc38987630f46))) (q (q (w 0x2fac3de8bef12d2 0x14c59b8b4082ff 0xf2c0c2818717c2 0x2fbc0bf87750126) (w 0x5fe5a186cc80a7 0x1e9402986eb031e 0x10b4244405397de 0x14c3dc83d70c2b)) (q (w 0x20cc489405397de 0x14e0298a829387 0x20aa4edc1f31235 0x1a443d28467150a) (w 0x1ac40cb86cd0336 0x252c3d28b1700a6 0x65c366819b0d22 0x1d1a029c0530d62)))) (q (q (q (w 0x7f43324a29857e 0x2cde1728666966b 0x21ba5bdc2f91625 0x3644384beb865e) (w 0x8444fa4bef82ae 0x228c450800a97e3 0x17e41d24bf3841e 0x13b451b45f9917e)) (q (w 0xf944814a378996 0x13a44c18a8a97eb 0x2fde1db83a29517 0x4625fcc3e50875) (w 0x3ac357868f0076 0x254e0bb89531276 0x206441483d10915 0x1e8449d89530d1e))) (q (q (w 0xf9c1e7882a87a3 0x26fa245ca4b0f52 0x10a40148a4b0f52 0x292c3d483e7079e) (w 0x123426487b692a7 0x1ec424884af0cb2 0xe64575851507ca 0x10a420f86b71186)) (q (w 0x1ea41f383cf178a 0x121a461c9531496 0x292c3d483e7079e 0x2dac27348c39186) (w 0x12fc2628223008e 0x180430888ab130a 0x18941f486290c46 0x14542578659094e))))) (q (q (q (q (w 0x13fc35b87b7091a 0x1d9438b8387083e 0x2b043d88361179e 0xf9c1e788c30722) (w 0x254c5e28a4b0f52 0x1d6c47b8bb68c47 0xddc57588a50ba2 0x26f43d884910c46)) (q (w 0x2f3c46183610722 0x107c35b848b12a6 0xf9c1e78bc50852 0x122e2b78a4b0f52) (w 0xe02311ca4b0ffa 0x15bc3ad4381871e 0x16244548bc88c4b 0x1b3c2e8865d0c36))) (q (q (w 0x2bac1f2856f10b6 0x186e3128a4b0d6e 0x2022312c48b0911 0x47407581010306) (w 0x185c3068437083a 0xf945e485fb0bfa 0x2f2c5758335119a 0x1adc3d48449119e)) (q (w 0xedc3118bcf178a 0x12142feca4b07a6 0x18a603686250916 0x78412a82110c35) (w 0x24c428885fd179a 0x11244f388cf0922 0xf3c1eb8623178a 0x1ea4525862507a6)))) (q (q (q (w 0x144624584850c52 0x1e00580071595 0xf4c24588cf0909 0x2e52586250f52) (w 0x185c21a84490909 0xf941b38a690bf6 0x292c35b800b15d6 0x188c5e78bc50916)) (q (w 0x14445e88625076e 0x2c19a8bca8017 0x2e3118bcf178a 0x1ee2245c5711051) (w 0xf943c845118ae2 0x2a2fec5710f06 0xefc245832b102a 0xcb2195c489078a))) (q (q (w 0xf1e1e3888b125a 0x2ee230dc8191131 0x9c12946238792 0x189624884ca804f) (w 0x1d5a314c06d14cd 0x1ff41954659851a 0x197622b84848657 0xcaa367c5430ac5)) (q (w 0x9640f047658852 0xefe1df848a8f53 0x15c451a89d90015 0x20241e483be9013) (w 0xcae3b2832b084a 0x1e421dfc5710d95 0x15c437447658ae2 0x20a62b886ae9013)))))) (q (q (q (q (q (w 0x2032461c5710f05 0x115c311881906aa 0x17f42884355890e 0x167e2cf8617086e) (w 0x211a466c3511251 0x18e427349298c32 0x254e2a1855e925b 0x232a4c2c82d0015)) (q (w 0x26162408985084a 0x115c4cf49bf926a 0x10d4424871c946b 0x11241b383e50f32) (w 0x20b43be879d0f16 0x2c51a83e70eda 0x1adc4df841f0656 0x1adc23487228d6f))) (q (q (w 0x186a35bc9850016 0x1adc3f9849d0a8e 0x151e21489850016 0x1eb22acc5590a29) (w 0x32c4dd461b8ae2 0x13141668223002a 0x2594256804508ea 0x1eb4526848d066a)) (q (w 0x18d431385ff0ec2 0x185c21d864b0c1e 0xd9c1f284190c16 0x8f420f832b0ae2) (w 0xb362a388c30a22 0x186c41884711149 0xb3407580f31012 0x20a4461841f0a22)))) (q (q (q (w 0xb361b38547085a 0x1442238ca85090d 0x11c434780791062 0xb340f0861b0ae2) (w 0xca4461841f06ce 0x10a4212848b08d2 0x254a166c00b0a8e 0x10a424584690722)) (q (w 0x265c2a3800b084a 0x10a4212848b08d2 0x2c2a382cd0eca 0xcac2b88772859b) (w 0x1ecc277895288eb 0x109424584690ae2 0x11d4166800b0852 0x11b424242cd8a8e))) (q (q (w 0x151e4cc891e8917 0x15c435bc2bf0e89 0x1c8e16684848e3b 0x185c1d38921086d) (w 0x182e307860b0bfe 0x3ac07b81190d5d 0x14442fe860b083a 0x1d9440c844906b2)) (q (w 0x1e84461872308ae 0x14462b8800b059a 0x14443fd871d1051 0x2c3d087231032) (w 0xcd430d45118ae2 0x15c446187450a22 0x1fec35b88288a23 0x1c8c40c8511076e))))) (q (q (q (q (w 0x14462b887a10016 0x2da40c7859f07a1 0xb3446185111012 0x1d942b884650892) (w 0x1c8c23683bf08ae 0x203448f43bf8016 0x232c2ac8a9087a3 0xf42288c5370a82)) (q (w 0x1142b94559859a 0xefc24f83d08b3f 0x21522fec00b059a 0x1284288460b8a6e) (w 0x152400582cd077e 0x127449b42cd859a 0x17f416685410972 0x146a166c00b077e))) (q (q (w 0x1db42ac43bf8972 0xcac166800b08ea 0xb3603a81788017 0x1fb43a9882f0e65) (w 0x11d61f284368657 0x1f4a24ec80f05a5 0x2ee440a44a18016 0x15661f2841c8a23)) (q (w 0x14422fec00b08f5 0xe34498460f8792 0x261c2af438d8992 0x186e1f2876908ae) (w 0x14ac29683db0ece 0x19b4326828d0a4e 0x1c76005860f0e6e 0x1d9c3ba83db0c35)))) (q (q (q (w 0x1b6a30dc52d0c1e 0x179c08e81551622 0x193420386bf08ae 0x161c48988ab0cda) (w 0x1d2c39b800b0f9a 0x183c3b387750e3a 0xc0c4788af8880f 0x158e2b189af0bcf)) (q (w 0x47416e8aed0bcd 0x1da42b1844917ea 0x186c2958281080e 0x2c336864d0a5a) (w 0x1d9c3ba871d0e96 0x101c3b445638c1e 0x1d9c2b185bd07ca 0x123430787750016))) (q (q (w 0x101e307876f0eea 0x22642b1c4570701 0x225427484c900c2 0x179e30784070ee2) (w 0x8c457c84bb0ddd 0x14e429b85630aca 0x225426480610bce 0x101c3b884e90eda)) (q (w 0x1422118c4910c1e 0x2c489440784de 0x1dda2b1c6170a6f 0x2c3e645e78ada) (w 0x1bbe308841c8c37 0x16f238ec9c30aa5 0x184430d47238016 0x1d960c786be8ec3))))))) (q (q (q (q (q (q (w 0x244a05cc0b90749 0x4c45b947ed945e 0x185c227844b0876 0x244c48283370662) (w 0x16f2098c3670cbe 0x1312198c4990926 0x4c2225c19f0346 0xf9432f8331062e)) (q (w 0xd9c48988ab0896 0xcc600586668263 0x1e02225c3670bf1 0xd841b388691416) (w 0x6540bc884b0b42 0x113e1de80410016 0xe942d0c5ff0cdd 0x9fc1a683610bf3))) (q (q (w 0x2c108895b1146 0x5340a88805013a 0x58c21c434d8082 0x165430b83150162) (w 0xe9430185fb0bd2 0x2c1a6878106ce 0x1e0c1de80a9023a 0x10409f86c106ea)) (q (w 0x2a422786dc8153 0x7844f9811d0f06 0x15ec2d982070492 0xb94150822903ce) (w 0x165418a80b10166 0x1bf43bd85e90b8e 0xef427f82c70016 0xd9c3c083690082)))) (q (q (q (w 0x19c5bd84e48153 0x6b42d4858f0c76 0x922033c22d0542 0x19c05840b397ce) (w 0x178c18a859303d2 0x1c8405985c50f92 0x23d428484d3108a 0x1bf43bd80a90c92)) (q (w 0xd8402083bd0016 0xd9c3c0836906c6 0x20144c889de80cf 0x210c5918183020e) (w 0x1b7436086a3027e 0x19c0ca81990336 0x19e02083670f02 0x1462054c3bd0bf1))) (q (q (w 0x20041d240b1879a 0x1f3436e86010c32 0x199a059c3670f9e 0xd8c1d2416384c2) (w 0x27842ab8b6309c6 0x198412d826b04ce 0x1f3423d86670c02 0x1e040b181e10422)) (q (w 0x1bf40cc82f90166 0x13fc3b38449076e 0x20643c3800b0ef2 0x1df446789e70d82) (w 0x5e2059c3d70d0a 0x20120b1c6dd11b2 0x1b744218969110e 0x65c3518041031e))))) (q (q (q (q (w 0x252c1f38b3a83cf 0x79c360877d0453 0x8b6469866e83cf 0x41c0c1813f0081) (w 0xd340ca86dc869b 0x1a145a481e70d0a 0x79c3428b2103ce 0x2b544f38b98869b)) (q (w 0x2c64087894686c7 0x19e03380a886d3 0xda424284590ef2 0x1d9c13083630f06) (w 0x201403680990e42 0x210c4fc83750306 0x1a8c36086dd0286 0x1040cd8199032a))) (q (q (w 0x79c342834d0016 0x99403340a98efa 0x1de43b380790ada 0x279c22c8787078a) (w 0x1c8424484850916 0x1e0c5a186850bba 0x25e2033c77d06c6 0x121c1cb8041027e)) (q (w 0x1df403383dd1632 0x161c30d406782be 0x1df45a1414382ee 0x79e05b8b7882bf) (w 0x19ba132c15f0d45 0x15b438e434d8c6a 0x8dc567436989aa 0x189c33743758476)))) (q (q (q (w 0x25a437f8184889f 0xbe44dc44e394ba 0x1b04054878709cb 0x163c40b85de8b1f) (w 0x236403c89f90ece 0x163e036877d0d0a 0x1852271c4e30bbd 0x1d9c35185938796)) (q (w 0x138c36e8087057e 0x1ce4020806d0b1e 0x98c41744e38e42 0x138c39087390016) (w 0x163e005882e89c7 0x992271c4e30efd 0x2a43e286c1057e 0x37c14c42658e72))) (q (q (w 0x201c5a288188b2b 0x171624884fc8b53 0x6d44d88235004d 0x13fc10885c50376) (w 0x28b211ac04109c6 0x17162a4877f115e 0x177636083b71055 0x154c18682f90a12)) (q (w 0x19b432d85c50a5a 0x1df411a878109aa 0x17f433086410016 0xafc351842d0f0e) (w 0x1df440a42358e72 0xcc0b080b48b8b 0x16344aa84b107c2 0x15940d6877f0892)))))) (q (q (q (q (q (w 0x199c269822b05ca 0xef43e5826f0a12 0x244c30b866f0bfe 0x142422b88b08067) (w 0x1dec01983bd0ef2 0xce13780a90dfa 0xb9401985c50ecd 0x16a4342826f062a)) (q (w 0xaf43be80a90d82 0x19042c885e30576 0x1e142fe8235085a 0x2c39c82bf0d46) (w 0x1a8c11a842d0916 0x2f1a019c739057e 0x57c3be85a915ee 0xafc13786a30d0a))) (q (q (w 0x1ce405482e5062a 0x19842f184bd09fe 0x8742d540b58016 0x14d4296865314ee) (w 0x29da0b0c54b0a4e 0x2bda11ac1bb0a72 0x13fc0af8bc70efa 0x198425e87390bbe)) (q (w 0x22fc17c85dc82bf 0x57c342826f062a 0x2c3be80a90f0e 0x5820afc6410bc6) (w 0xaec1588785115e 0x1ce437e877b057a 0x193425e803309fe 0x57c05a800b0cda)))) (q (q (q (w 0xcc205ac00b08f6 0x26bc4d8815f85ca 0x844129825b0152 0x1e0401981c30082) (w 0x2b820b0c4e3016a 0x84412984ff0922 0xcc05a87810386 0x29e2129c04109c6)) (q (w 0xd7c21e88050142 0x134456f855d13e6 0x12443ef82110996 0x104271825302c2) (w 0x2d43c080330386 0x28610888948067 0x134c54681710a2d 0x2d60f982090982))) (q (q (w 0x1a8c0b0c3dd0a91 0xafc279855b02e3 0x2d452d80c10a2e 0x18d4020877d0e72) (w 0xcc3c1800b0cde 0x13cc2878170816b 0x2cf429c8a8d057e 0x1043bf848d016a)) (q (w 0x1e0c3c0877d0e72 0x1043c280a10066 0x21d2050c0330f06 0x1c9205ac517164e) (w 0x1df4265890f0a1e 0xac440f4171967a 0x250c293863104a7 0x199c313864d057a))))) (q (q (q (q (w 0x1e04246866f0cda 0x1dfc05486fd0ef6 0xf84108817087c3 0x1d9a271c78304b6) (w 0xedc1d583610bf2 0x28cc28d806d09a2 0x1e0c01380c104aa 0xdac3ff455b8066)) (q (w 0x6b40bd857d0dba 0x137415b828f04ae 0x740e181c916a2 0xa6c25484c10a4e) (w 0x189c31a864d094e 0x19b4257883b0b4a 0x1234535856b0cde 0x1e0443a83e11466))) (q (q (w 0x156c0f982110412 0x1bf43bd800b09c6 0x1e1439c80a90eba 0x1e1c01987830082) (w 0x1d9a00ec77f0142 0x16042f983330792 0x134c26e84db0a32 0x129c25484c10392)) (q (w 0x19bc25786270c6a 0x8243c08875091a 0x1042ad81f30422 0x1ce43ae86fd0ef6) (w 0x14c43bf80330f06 0x7263c3800b0a5e 0x199c31a854f0981 0x8443c0848d0cde)))) (q (q (q (w 0xf863bf80a903e6 0x153c25f8ad70981 0x19bc3338635057a 0xf840b88781091a) (w 0x14c400581c904b6 0x2843c3877f003a 0xb1c39c80a90ef6 0x1e1401987830082)) (q (w 0x20ea00ec491047a 0x1e0c27485610a72 0x10441d83010066 0x58e08e81628143) (w 0x5c601983d70f05 0x2a4222896b02c5 0x7cc2e1877e82c7 0x1de41b3878109a2))) (q (q (w 0x1e41e980b302c6 0xe941b087670d0a 0x18040b8868500f2 0x1d9c2b587cd0b4a) (w 0xcc3c187390082 0xedc248801d0e42 0x2ce01987830792 0x2820b1c45d12cd)) (q (w 0x22cc3f9820d03de 0xcc3c18041112a 0x2e3c12440a18922 0x1a8c01a803082e3) (w 0x201415c82bf01d6 0x1a1423e80c3051e 0x21403c825f04ba 0x91c254806d00fe)))))))))) (q (q (q (q (q (w 0x170c1a081d90536 0x1dfc25c883b039a 0x1e0c39c84af0976 0x174c2e387850066) (w 0x1d9c33786270ad6 0x5c2018c01d0e42 0x146c12d817184ca 0x7cc10a820d0062)) (q (w 0x1e1c01987830082 0x1c842b585c70142 0x7260598767003a 0x5c600e81710e41) (w 0xc444980550179 0x96c130851b0d0a 0x171c050878702e2 0x1d9c00e87210ad6))) (q (q (w 0xcc3c18a490166 0xc624881c909a2 0xc7c1c5830d0aad 0x198412089eb074a) (w 0x1563e6860108f6 0x1541328b8f105d 0xa6c25583f70666 0x12e441d81cd065a)) (q (w 0x1dec25784bb0efe 0x1df439c875d0dfa 0x19bc31380330f06 0x1563c3801d0e42) (w 0x1a8c00c80670db9 0x1a1436082bf00f2 0x146c12d82650f8a 0x1dec0188055017b)))) (q (q (q (w 0x1ce4054875d0dfa 0x1c842b580a10f0e 0x29240598767003a 0xd8440d80330f06) (w 0x72426584d309a2 0x143c0b040318922 0x26bc29c8a8d0732 0x1e4417877e80ab)) (q (w 0x1a8c02a87dd0d0a 0x1e0c3be825b057e 0x12bc5c5877e8143 0x104050851b02e3) (w 0x1e1401987830e72 0x19bc31387810166 0x7439087670062 0x1e140b887388143))) (q (q (w 0x7433786270e42 0x15ac0508787017a 0x1dec3b380310f02 0x1ce4054875d0dfa) (w 0x7439080330f06 0x266c47840318166 0x99413e81b70a7e 0x145411b8031003a)) (q (w 0xcc3c1851b04b6 0x271c19387870166 0x2cc01987831272 0xf7435140a1897a) (w 0x28427982bf0a22 0x1454018877d0e72 0x28605980330f06 0x2ca446c82b50fc5))))) (q (q (q (w 0x15ec35185b300ce 0xbcc15f82bd0d82 0x199c13287c505ee 0x1ce405486fd0ef6) (w 0x146c12d8721058e 0x1e0c3f987870082 0x1e042b585c70066 0x19e00e80b30142)) (q (w 0x1e143c0844f1715 0x1ce4597882e8143 0x24c1d940bd8e42 0x170c5b6817882e3) (w 0x279407c81768393 0x1b740e4808110ee 0x27ac4f185b302e2 0x1a14276883b0536))) (q (q (w 0x96c130825d0a32 0x1bf43bd84bb017a 0x10416380a90eba 0x23ec3bc85a5097a) (w 0x19bc31384ab065e 0x12bc050856b0062 0x1dfc39c81cd00ce 0x1e0c00e87210166)) (w 0xec00b0066 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,8412526041763293757582),(5,129),(6,1026919682631073939),(7,657604719695413264),(12,71947061667895795938931637699494535182),(14,86),(17,10551893420373096783894),(19,96768768688296),(20,114363102478536),(31,114910240563337),(32,1523798),(33,117570471193471488694116358),(41,933921),(42,76473450448192354829869209),(43,113809856487558),(47,8117553796213210980506),(49,16616688715103144019930474951534026758),(50,13651113095330943262770),(52,626466574443091730571835089033),(56,16616688732437931716369072554770653190),(69,842269899086766219),(82,62266173752289652630487174),(84,704545),(88,1085497266461343889),(90,623994626214584604382704558250),(92,12323478933583933595662),(95,87421241958547),(96,128104917229738),(104,1026940026012393672),(110,120960977551507),(112,6198795141982702403718),(113,972877035851686024),(115,71032804635591001771688075),(116,7969948301930045579400),(138,995412625906122888),(152,316950433232153379682829066271),(156,1825580289944514897476308764278790),(161,17594266632214),(163,981871590655615111),(175,12683968544),(176,1099005867729715353),(177,71032804604059206840443037),(179,132506453614768),(183,810742502202146832),(187,1288047087694594070),(188,1288047087694594062),(189,1288047087694561294),(190,1288046537603203086),(191,1026904837411717148),(210,8412526042313250930856),(211,94018043199622),(212,98416089710726),(213,9298240006262598221958),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(224,194620672491619),(233,10846928735012546469894),(234,10847144907794660253702),(237,11275657350),(240,1425454),(243,564566249851293671611146838159),(246,128104850071694),(248,1139531665762648237),(256,13355924648406880313355),(257,10994520702001000833034),(258,10994736874783114616842),(259,10994736881380184383498),(261,1139539913509036205),(267,76473450479738993033724076),(268,1053937981860438154),(269,1053944578930204810),(274,4722884429816101527578),(276,15302107281),(278,576520133112578090),(280,139104395919438),(281,1067478468093370536),(282,1139542662825083061),(297,891425031278863904390825533480),(317,132505044066449),(321,11585118260682304167978),(325,117570471175457090184601610),(329,1338782651207984607975840436797446),(331,12483723443),(332,12081062034),(337,222109200908327),(340,139102986346675),(342,1139543212648267957),(358,10551749296938616569873),(375,125358822776989),(381,1026941676018147540),(382,125358889902287),(387,16616688715104353277841031299877453839),(388,289712427452832603640900894772),(396,2028466290842674116885172300431366),(405,91282533294870901417173006),(408,4026925088),(414,12027664488512367419398),(415,1085481323139948679),(422,2973824),(423,563012079788089376),(425,2028466291749516073564784185065478),(426,139104395854031),(429,10551929453568162258958),(431,103366643761299),(433,132506453254297),(436,563013732679901244),(439,12175256455500821782538),(440,132505849766095),(442,1067482316853862573),(443,15772377293),(448,995415378242396298),(449,1053957225595887754),(450,85772108693537),(454,8707921672962785812686),(457,837755302798901281),(465,1504246261309063238),(466,1504246261309063182),(467,1504246261309030414),(468,1504245711217672206),(479,132505111437488),(481,1058459725644046478),(483,8892393622247982137551),(488,139104396017880),(492,1080981022718935184),(494,125358889861273),(499,15302598860),(502,12470404365078758055954),(503,12470512453668838203410),(514,8634062628074497917066),(515,13577380161132188794897),(523,1540279456911474758),(524,1540279456911474710),(525,1540279456911376406),(526,1540278906820018198),(536,109411771653780155100643355),(538,1558296054712647754),(539,1558296054712647706),(540,1558296054712582170),(541,1558295504352788506),(544,109412029908202684592807978),(549,309519165923762285324668370958),(558,1026942225773822109),(559,9335137990317962666160),(560,9298240006267967611082),(567,12618500737974256984086),(568,125359091253393),(570,12765664863547799822362),(571,3813882065134531181969828853543102339344777250),(572,103366643605651),(573,3383424),(574,29922832695026112912244742),(575,4722722293080878473238),(581,16980312221),(583,10551929453568162258970),(584,227),(590,1292566082363932698),(592,17594266599438),(602,3874275662226906251298),(603,1621357445551554600),(609,71335294263840300300902575),(614,71032804635589902595661994),(626,563012078982660125),(627,13429788193594314162220),(634,8412710712440176369806),(635,1135039063399416012),(636,1080994218401956012),(637,1135037413930541228),(638,9298240006267967209642),(642,129207783759947),(646,1139543208419901470),(654,4722848401019082522671),(656,7708172398800220013494626989596701),(658,13651113095330339184727),(665,1675403390463148084),(666,112443752373284640605503538),(667,416),(675,139103523504273),(684,12618090910408099020822),(689,347),(692,8855279415932480438384),(693,3539072),(697,14351864145614343323654),(698,113813010628742),(699,14499438098204019736582),(700,14647012050793696149510),(701,14315123789751604543522),(702,14942159955973048975366),(703,15089733908562725388294),(704,15089887040847405711394),(705,3449143),(706,10671538203),(707,3514655),(708,3547451),(709,856730678146176996341057290266),(711,463901001410535438),(713,13892788369),(714,14161445043),(715,1049437680767467574),(717,16175104220),(718,1292603465826435104),(719,117570471080877648846643206),(720,2744448),(721,932341340804694166),(722,3547423),(723,14499591230488700059682),(724,139103522988177),(725,14794739135668052885538),(726,3187043),(727,3186983),(728,990912328437547147),(729,3186987),(731,14647165200672710262850),(734,576524531696156754),(735,38688541083473598684069905),(736,132506453639369),(737,4722830383870988599310),(739,3547439),(740,2271877479334687806636249575604240),(744,9298140883638609731611),(745,3547447),(747,132506721845393),(748,576493741612089370),(749,14698537165),(752,810742502202261534),(754,86871888756769),(755,1135020364452995150),(756,3547457),(757,3318099),(758,16617236416925606785221221818539524102),(759,80273610948710),(760,891425031278863905493223014470),(761,15052993570294320398402),(763,12212194965348715659298),(766,413),(767,3481935),(768,3514703),(770,792729753094307879),(771,80273610948722),(772,927828390495969310),(773,16980476117),(774,3449175),(775,139104395919567),(776,3514711),(779,3416411),(780,3514715),(781,428),(782,1080944184179867760),(783,6899798441129537486876),(784,1053922586415644778),(785,16175112399),(786,15839617194),(787,3481959),(788,936862535234707471),(793,842269347116310662),(794,3481963),(795,1026942225035681934),(799,13893214406),(801,37783101309053563100954672),(802,563012083009585200),(803,1612416773058781222),(805,3416435),(806,3449203),(807,1085489020795486384),(812,8855274888140710928435),(813,3449191),(814,16980336856),(817,247605539200129040543652315146),(818,576493191252230170),(819,70372771102752),(820,3416379),(821,37783101309053563100700689),(822,3440768),(823,3473536),(824,16980336848),(825,100949254004974105169363023),(830,70730204164734479723225288),(845,684627416971264024),(859,16107044889),(860,16175005841),(871,139102986641596),(873,132507057750193),(874,125359158321309),(887,1932092074401251350),(888,657603620183785518),(890,80273610948662),(893,927821796849270862),(897,132506990543049),(898,579421832443497163427190292510),(900,129207784521837),(902,1026919683100868776),(904,1441249196128043040),(906,9298001285247925452954),(908,1135006073687965820),(911,72846340947973834312122568),(913,63779392733266),(915,693632411564777501),(916,708177872841491411418101317646),(917,2150183023526277184971203076702218),(918,716158662817660982),(920,1058448728716075162),(934,11585037196439035723823),(944,343),(946,927827290380050463),(980,93469629595694),(991,125359158403281),(992,8634058125027780444298),(993,1612398074985767010),(994,68722698223645),(995,86445058993852977741291542),(998,3506304),(1000,4722776342873476685846),(1001,576478346570022926),(1002,145657470096019569166547312004427082432546),(1003,4722884455657577693222),(1004,9297807599670978142223),(1005,38689869442725882091987023),(1007,1058448728514674830),(1008,11142297321521979711530),(1010,1080949679992578107),(1011,1085481319381712967),(1012,113810125037703),(1013,9298140900131283918875),(1014,576524531696025650),(1015,113812742217870),(1016,38687840102695747849551898),(1017,1139543212648366288),(1018,7490080713748104462364),(1019,125359091310746),(1020,1139543212648317130),(1021,13960290457),(1022,16175005903),(1025,113811198828698),(1027,125359090770065),(1029,16376463513),(1030,16175005897),(1031,2580767),(1032,1134987379708313724),(1033,1026942225773895887),(1035,139103523430553),(1036,139103523545288),(1037,129207784546474),(1038,711647911263723535),(1039,108816532138533191453835302),(1040,3481903),(1041,125358554357967),(1042,68723436552224),(1043,125359158403229),(1045,15302525085),(1046,16980418780),(1049,3416445),(1050,7637740263871517638790),(1051,113812004135051),(1052,842260551895662682),(1054,1139543212648104124),(1055,96217939001483),(1056,87421510426771),(1057,102815008759955),(1059,12765628834750780792858),(1062,503638508409663170661393010583121042931746),(1063,113813212225695),(1064,981870490875019297),(1065,86441553801710807428620317),(1067,981847947531182163),(1068,119853613244499),(1069,138548934582331),(1070,102265051201597),(1071,102265051299901),(1072,1139544860908806301),(1073,8633787858466026315806),(1074,1914089222441812010),(1075,86441406101644783734988825),(1076,3481969),(1077,777497073694557694128294322202),(1078,70730204160225930347012234),(1079,8634058125027579117706),(1080,8634062630277010899082),(1081,119852807610407),(1082,9298244509318241452204),(1083,122406174417886809864421391),(1084,8633918497494601515146),(1085,2028404386284037923462673126735878),(1086,2028404384168011861222355525255174),(1087,2170465435547780508135207559380998),(1088,203417369329699),(1089,936862532081139847),(1090,8633913992245169733770),(1092,1026940026079535257),(1093,1085492868750647503),(1094,13208332681418425950255),(1095,113810125013127),(1096,129207784136843),(1098,1139543212648317098),(1099,1058448728581857422),(1101,1053962723153666195),(1102,139100838338653),(1103,990912328639144083),(1104,842269349196808334),(1105,96218677321870),(1107,8633913992245169840270),(1108,11585073225236054728730),(1109,3416427),(1110,11142099159290017587238),(1113,1139543212648169648),(1114,132505916866767),(1115,1139543211574493391),(1116,1058466323049865370),(1117,131951059410991),(1118,14020088508102268911676),(1119,13577366650333239574576),(1120,927828394320977935),(1122,1026942225639637192),(1123,936862535503962271),(1124,132506453770452),(1125,132506453704913),(1126,70730757612093237240627401),(1127,125359158419656),(1128,981871590655082529),(1130,1914056233065988110),(1131,932356186829086879),(1133,1026941675816779983),(1134,104576695564619044209549341),(1135,87421510361227),(1136,1769677),(1137,86871888822305),(1138,1085492869354684573),(1139,1802441),(1140,9335137998015148269772),(1141,72846451538343741617324062),(1142,109412398870107956041179215),(1143,932332544376094855),(1145,16980410575),(1147,16175038609),(1148,1876184),(1150,648548036309671951),(1151,120410617782426),(1152,10551929440373620023313),(1153,576511335945879578),(1154,4722848418613416312911),(1155,10671472667),(1156,8634067138824709456076),(1157,13356005721448725102666),(1158,76171219020335037466517712),(1160,10551803340134145040406),(1161,3408000),(1162,1139539913509298381),(1163,576478346570055702),(1164,4722722284834474082321),(1165,576493741612023834),(1166,2150183021712667094620374800023562),(1169,132505044336775),(1170,10671570967),(1171,109412078436487),(1172,15827788350986566361114),(1173,15906570445),(1174,14315231909132372639788),(1175,1058471270986408136),(1176,8707921672962785788108),(1177,130306826453197),(1178,1745104),(1180,9298244509318241714380),(1181,10551893412126692425745),(1182,113810125045905),(1183,9335151511563212128465),(1184,9335151511563212128460),(1186,16617114724944771795730637837180223498),(1188,66498742214450520209424524),(1189,13758603409),(1190,12507189738243388162054),(1191,981886983818403975),(1192,10671538191),(1193,139104060408025),(1195,9298240006267967594703),(1196,9298240006267967471818),(1197,792729753094414482),(1198,16617195862012337906097615151594356742),(1199,2028466291749552967052931537059858),(1200,76473450479738995181469900),(1201,2974039),(1206,76473413581748347780825288),(1207,9335115476168116633800),(1208,10604445719),(1209,76171182131347190535807180),(1210,68723436568618),(1211,856730677555827116400691798094),(1213,1062978719844114637),(1214,94018647244934),(1215,307042983687456028022492430370),(1216,132506990485703),(1217,1139543212648112304),(1220,130305953980587),(1221,168229171781655),(1222,1085496717980950733),(1223,13318999609771288756258),(1225,842271548018737298),(1226,102815746965650),(1227,120960977633482),(1228,14497161361),(1229,119310971953354),(1230,1085463728604979342),(1231,8634067138824843673804),(1232,289712427268365146958739079202),(1233,10671570959),(1234,1139544862318362829),(1235,12618090908207934595091),(1236,1085496717980852429),(1237,120960977592525),(1238,1441220604195110944),(1239,139102986395829),(1240,103366643843242),(1241,8670987639222433071242),(1242,13651153627726985224245),(1243,15089945614031377539106),(1244,62126433886240),(1245,163425616307353245215308726278),(1246,1026942225639629000),(1248,121510733422799),(1249,3121280),(1250,316947410622438421332469669935),(1251,9298244509318241714379),(1252,13208332681419164295238),(1253,936862535436583047),(1254,12618090910408166268950),(1255,132506722099376),(1256,12618090910408166268998),(1257,125359024185546),(1258,15302525132),(1259,16979828889),(1260,16980410576),(1261,770185909051547674),(1262,85765531115537),(1263,1058448728715944075),(1264,208915598639157),(1265,14315123789751940145186),(1266,122407096840658888262115334),(1267,125359158263965),(1268,1026939476256555165),(1269,14905419600110645796898),(1270,851283146058317978),(1271,102816485294234),(1272,98967590600758),(1273,1058449279075868826),(1274,96218677100678),(1275,1085481322938507406),(1276,102815008792718),(1277,842260551895662646),(1278,8670987648019868237962),(1279,14765645969),(1280,111829881547431942942285874),(1281,66498447057536491931697290),(1282,8633913992795529773222),(1283,1134993977985441822),(1284,16443138194),(1286,981863889644036125),(1287,1950085030084952078),(1288,1135011021960085660),(1289,98416425255046),(1290,13429788193594314154028),(1291,71946493676244855658828510660783128590),(1292,102816082509963),(1293,1932092624492609558),(1294,129206508961931),(1295,981870484633411611),(1296,120407194714251),(1297,1058470171944542378),(1298,2089335797133173826439968242941962),(1299,111829918476942290041921591),(1300,933913),(1301,11031603344631304355874),(1304,576487143736950822),(1305,1135039612953428137),(1307,76170997623352613229904026),(1308,986404327542382734),(1309,1139531115805270173),(1310,120410080493714),(1311,10201784459),(1312,8043496572600890507354),(1313,12617969311018801094687),(1314,7600896314770914394139),(1315,8855274911783164182555),(1316,1085496717980573866),(1319,1134992876326101023),(1320,1080994218401956011),(1321,98967590600818),(1322,96217938993287),(1323,120407194804371),(1324,8707709930654252056605),(1327,815247750492995727),(1328,1139513522142945450),(1329,1139539913509134509),(1330,788217356300238983),(1331,936862535235256395),(1332,12322906976431257542726),(1333,4722884455657577725994),(1334,788217355763310608),(1335,103366643671179),(1336,1135026967362044060),(1337,927798153926205494),(1338,63229100056630),(1339,9335151511563211866284),(1340,71032730812578761746538634),(1341,91819892392071),(1342,1058470170803527855),(1343,8117274542246028509322),(1344,138553096478876),(1345,1802393),(1346,125358554357905),(1347,96768768532615),(1348,8892141388778314014750),(1349,9335137998015148032176),(1350,139104060137653),(1351,139104396017885),(1352,1085492869287575764),(1353,810742502202245148),(1354,139104060145757),(1355,1058466322915647630),(1356,1139544862318485692),(1357,113813010899089),(1358,1080981022584717456),(1359,1292583676697788442),(1360,7969750128702497357958),(1361,132506453614745),(1362,1085482419764977679),(1363,13208386729564038815782),(1364,842269899086880907),(1365,6936818041062713122950),(1366,125359023693978),(1367,927828388281180175),(1368,716156463526002742),(1369,70729503089362892556976266),(1370,8670996655768945770638),(1371,15637995687),(1372,108202698242195238399959087),(1373,96768767614991),(1374,981899631557959818),(1375,16175112368),(1376,1135020364117237831),(1377,70730204160226477888061574),(1378,123323641973908741550309414),(1379,542280306608377477140784988298),(1380,96217938968721),(1382,13355924648408021327914),(1384,247606446115881703097323814922),(1385,139104060399804),(1386,16174882969),(1388,59485224696296469153607600217912557602),(1389,14020088508102268911645),(1390,1085463728873529489),(1393,8855148803289835233310),(1394,120410617364555),(1395,8080516174183870578843),(1396,8043618171438351753274),(1398,1139513522210095258),(1399,79167991635984),(1400,810742502202212376),(1401,1053941280395296874),(1402,846779546028318867),(1405,113254932537383),(1406,83566574952471),(1407,1053944571010342955),(1408,711654509138894875),(1409,10551893412126692392977),(1410,10200801303),(1411,837719562094108699),(1412,98967590600806),(1413,1085495067438088337),(1414,28455182449),(1415,3367548648892260790728930442054176270729756678),(1417,11806492730052850343968),(1418,11437247068317056942099),(1419,15302623436),(1421,86871619977249),(1422,1711436585126035516),(1423,125358889902225),(1425,103366643671197),(1426,563012083009732650),(1428,747805852612901954708832616486),(1429,132506453778589),(1430,87421711753363),(1432,96217939001489),(1433,932341891634380939),(1434,4722848400468722704410),(1435,103912439152672),(1436,125359023661201),(1437,125358822367377),(1439,842269349062525062),(1440,14497210513),(1441,125354862911633),(1442,13490135185),(1443,120407194837142),(1445,86441406191729420733243409),(1446,623994626214584604382704558251),(1447,22951780374),(1449,936862535503691847),(1450,108202661326189092844003375),(1451,14315123791400871985186),(1452,14955417426364607916704153666395979791),(1453,932341341542989959),(1454,1002758937318736161087940681743),(1455,10201726992),(1456,711652309847171095),(1458,13208332681419566997542),(1459,8855148809893817745441),(1460,8855419025868774957083),(1463,8043708243427744768027),(1464,119852807479319),(1466,76473450479738993235148974),(1467,7707939643711617773674649356976188),(1469,96718788498665282604367901),(1470,1139540462795194525),(1471,1080962878159519856),(1472,9298244509318241558704),(1473,122407096840672632358789126),(1474,936862535504150543),(1475,1026919682966642856),(1476,1049464069583937707),(1477,108203104088588605979025455),(1478,8855491099955487432747),(1480,6862891436128740794384),(1481,1080925489059192903),(1482,9298240005716868702286),(1483,71032730817082911062605962),(1484,132506453770393),(1485,981834202629136455),(1486,103371200875429273300230166),(1487,100949475365900790123339790),(1488,76171182140359338062487722),(1489,981870487519322139),(1490,11584825526706189361181),(1491,11585118260681968443421),(1492,981871590654828571),(1493,131948911910951),(1494,1360149213027319846),(1495,6899847980176555196550),(1496,927825091356794911),(1497,132505647595536),(1498,130306893635789),(1500,16175112400),(1501,76171219020328988810018988),(1502,85771570913305),(1503,1080947483117223969),(1504,8892384605701469175984),(1505,6604650535400697315462),(1513,12618036865013211848726),(1514,1026941126060933320),(1515,500916914047718826033879856722011572469794),(1516,132505983910064),(1517,11807051216542442586144),(1518,138548935016509),(1519,10551803340134145040398),(1520,716156463526002802),(1521,2351232),(1522,576477796478664718),(1523,129758144315435),(1524,129758143275051),(1525,8634058125023820988487),(1526,9298240006267967610955),(1527,70730241049204429214081162),(1528,1058448728514478214),(1529,68915671611061580860604555),(1530,4722884447410435317786),(1531,1504317179809054790),(1532,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521806,get4 s2521806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5e2018c3670459 0x2c2b5403397c6 0x2865a680b480cf 0x2ce1f283670875) (w 0x2d639d87370e86 0x1b7c37380b30dd5 0x270c2ab40b38db6 0x5c619088cc817b)) (q (w 0x726014838f0cf9 0x11c00981f910f9 0x161c48b817905a6 0x76648986690f9a) (w 0x7cc16b891b0e65 0x19ca116c11d05ca 0xee42f942378b42 0xac50942478776))) (q (q (w 0x612132c7df0e62 0x10e213ec0a313f6 0xbb430c8749152a 0x47448d822d0f9a) (w 0x131c399800b03e6 0xc39d886d0422 0xd840158b5b1006 0x8b6051802d076a)) (q (w 0x8b40518155158d 0x28c015802d076a 0x28c0c388030006 0xb4e05189f4845b) (w 0xb4c559805d107d 0xc7e116827d0146 0x86c44281b503b5 0x28c18f83b500c2)))) (q (q (q (w 0x28c4fa822d04fa 0x3540c341db845a 0xb4a13ec8030437 0x28c10d42d3845a) (w 0x76c16982130dea 0x76e0518185045a 0x86e09482eb1235 0x8b609489db13e9)) (q (w 0x1cec005873305d6 0x10744b18acc85a7 0xcd43a383e5091a 0x743a181f30e82) (w 0x3ac509826505c6 0x1cec16989fb0312 0x99600481db0e6e 0x996132814f0309))) (q (q (w 0x1bd4510822d0e75 0x1ccc175800b04ca 0x8b44fd8a18845b 0x1fc2116c2650dea) (w 0x47435d873305d6 0x1f3452c892884cb 0x1d0c39d803109a6 0x9943ef815505ae)) (q (w 0x76c39b800b032e 0x41c34e8185023a 0x9640f98a8704b6 0x8b635d822d0056) (w 0x996005826f0ccd 0xcc2116c22d030d 0xf443a442d385d6 0x1f6c2908745083e))))) (q (q (q (q (w 0x1cfc39c8747173e 0x180430c86610b12 0x1d043e6847b0ad6 0x1ccc005873b0e6e) (w 0x1aec0ed814d029e 0x27404b86f500da 0xc7e11680910cfe 0xcce19a8a1b0f99)) (q (w 0xe9c3a285ff1619 0x233c1db83d30e92 0x1214244873b08ae 0x106c20e841f07ca) (w 0x1d1c3a083350ec2 0x1cfc0c180eb003a 0x8b403681db0e6e 0x1cfc1f3422d863e))) (q (q (w 0xd061378824863f 0x66c18f88e50e8a 0x11b43a4846b0e7e 0x2ac434e8b310cfe) (w 0x29fc116883f0306 0x60c04e86f5019e 0x8b40c2883f1662 0xcd43a0431f8e66)) (q (w 0x19b21dcc3e5083a 0x1d841dc43bb8016 0x61c075801d0e8e 0x1cb40a0809d0e76) (w 0x8b40ed8737063e 0x1d1c30683b8863f 0x3ac39d801d0cda 0x4fc0c18aad0016)))) (q (q (q (w 0x1cdc39f822d063e 0xbb405e41db83b6 0x1edc22886c8817b 0xc7e1a684c4845b) (w 0x1b7a1a6c18f0d91 0xee64e8841b16e2 0x2d0421589bd13fd 0x277c10a899287c3)) (q (w 0x113e005831e8873 0x1992255c00b0a39 0x203c5d344e3851a 0x143e2b687cc89e7) (w 0x28c2288c8e90461 0x13ac1e3451d8016 0x154c2008532878f 0x11ec33082ed017a))) (q (q (w 0xba403881788a67 0x169407f82bb057a 0x2c2b587d30cce 0xb44173857a8a7f) (w 0x2d5a2a7c1750516 0x21ec2a789170086 0x153e005856b0b12 0xba415e807d0106)) (q (w 0x11ec2f183150a7e 0xde4073453f8016 0x22cc0f787f281cf 0x154e236848683df) (w 0x84412a81eb0fbd 0x45c1ae88c483d7 0x13bc0b042558226 0x24ea0b0ca8d0a72)))))) (q (q (q (q (q (w 0x193a1aec26f0b3a 0x9cc386455b8f7e 0x1dbc50087668b1b 0x17163b487750ee2) (w 0x11fa199c00b0665 0x98c45f447f8016 0x279c4a58b168bbb 0x17e619a85588bbf)) (q (w 0x7c6234830303e1 0x1963c980650f1d 0x1922fdca1b0c35 0x1da2032c52907ca) (w 0x21c3724529973a 0x180e10884ca8bff 0x185639b88231055 0x20aa25ac3490969))) (q (q (w 0x28c13e46498796 0x208c4e5892e84fb 0x15e00180568c9f 0x1dca279c4f31221) (w 0xf241aa45e78bce 0x197e5d886da86ab 0x13e4332c1bb14c1 0x12ec28d44f994a2)) (q (w 0x121420582fa8ce7 0x102e23c818885f7 0x2e32119c49f0465 0x54430f447984c6) (w 0x8361068a48893f 0x219a0b3c32502cd 0x15c4589418b8316 0x5c61ab81708c3f)))) (q (q (q (w 0x2dea33ec3991769 0x245f746858ae2 0xdd61ba86028d47 0x24322adcabf0ab5) (w 0x67c48e46c19772 0x5860df81608dfb 0x2dda27bc4f909ed 0xc6c2f644f98bce)) (q (w 0x179e0a88bf28637 0x185221cc0090871 0x24c1d845ed8e7e 0x2c18a40938796) (w 0x2f62b780bc8c2b 0x28da2f3c0970bcd 0x16740bc46ff8422 0xd6a2cec07504c2))) (q (q (w 0x299209cc139008a 0x75c128471d820e 0x4045e941d7813a 0x100c474890884a3) (w 0x19c441688c9079e 0xe9c5cd87788e43 0x2e7c3c640b98172 0x1c963bc86870f22)) (q (w 0x2e7a3aec7d90dd9 0x19442c47678b42 0x1452032c7ed0c96 0x13ac1c685191712) (w 0x4cc3a5438d9036 0x1aea28ac6db0ed2 0xe344b04769824a 0x1ba413786788ef3))))) (q (q (q (q (w 0x1ba404387728efb 0x1af417c875a8f03 0x9d42c6478790b6 0x24c0688b408b1b) (w 0x1322049ca810796 0x2c27140d18702 0x1f265c9877289c7 0x1f2e3a081010dc9)) (q (w 0x102620487bf0e3d 0x462339c2750ce5 0x29cc3e54037806e 0x182420c84171486) (w 0x89c2bd471f882e 0xc540f1855713c2 0x12c10f86fc862b 0x2ab23e7c2d1059e))) (q (q (w 0x104408d47d98296 0xf861f08a9a8fbb 0x2f523f1c7611399 0x1df433347f386e2) (w 0x11ec3308ada8fff 0x1f6c4cd86da9003 0x107c3df89bd0dba 0x1b9437188cf0dbe)) (q (w 0x2fa421a48058dd6 0x7841f282630fc2 0x1b9c26986030dba 0x124417c8adb0aae) (w 0x186429086d90b8e 0x11ec33086eb0a1e 0x1ba42b6856b0b12 0x233c36f84490dca)))) (q (q (q (w 0x279c35a88190dda 0x10d2290c6d70dc6 0x198430b85570a0a 0xf9423d89130e0a) (w 0x1b7c22487fd0dba 0x201424886eb119e 0x1ad417c85210016 0x1b8c40c86ed13ce)) (q (w 0x1b8c0c786c48a0b 0x15b6001886e8a43 0x2fd2371c00b1209 0x2c33747058016) (w 0x1b22404c627100b 0x2c0435e480f85d6 0x1b1440c4815824a 0x20a6282818f08da))) (q (q (w 0x205650f88150e9d 0x1afa417ca9f02ed 0x24ec33f483185d6 0x1f3408085870e6e) (w 0xafc352483b922e 0xd760ca835c908b 0x1cea424c1950cfd 0x18242ac484b960e)) (q (w 0x1ffa2acc6df0dd6 0x63c36547ff8016 0xef420348558dd2 0x1ecc50087ac880f) (w 0x216e3c187b90f22 0x15ea433c2630a11 0xaec15e89e3115a 0x7ec03f85c290f7))))))) (q (q (q (q (q (q (w 0x221e07e8b1490fb 0x224e2128429125d 0x22660f481df0951 0xefa1e3c327078d) (w 0xe321dfc32d1116 0x12343a9438d931a 0x29d43a148a58eaa 0x27d4017856c915b)) (q (w 0x1f822b6c0a304b2 0x4144be48af83fa 0x2b245988add14aa 0x22ce31884b69163) (w 0x81a45fc00b0b41 0x25ec4b048c38b76 0xf2445d48c589d2 0x2fb421a48c98796))) (q (q (w 0x186c42c87ab0c32 0x1e34248877f0c86 0x2d143d888cf05f2 0x664355868b0b52) (w 0x13fc2248799032e 0x1ec2321c3b704c6 0xaf45eb44e589ca 0x19bc4dc88690576)) (q (w 0x1c1c2728819068a 0x1e641db82630ae2 0x2752272c7410c86 0x116436384e50f32) (w 0x20343d644e588aa 0x115446783e709ca 0x65437444e58f32 0x212436b45718d1e)))) (q (q (q (w 0x19d434483628c87 0x1f0a344c193032a 0x1d400c4799895e 0x1d8c37586910f87) (w 0x1f0e13087c2901b 0x1e243d185250ef5 0x244a292c4990926 0x2804346406580ca)) (q (w 0x2804373477b8d16 0xeca3c4c6e50dbe 0x1f0c2b548498792 0x220e012888290b3) (w 0x26e001809b0c65 0x1224403839b07b9 0x18ce5d084ca8737 0x12121bac37509f9))) (q (q (w 0x76227ec4871112 0x31c159873d0e6a 0x245c135829d033e 0xbb4412891b0bb2) (w 0x83c4f6456f8ade 0x14ca2f3caab0bce 0x25d44db851f0cae 0x18d426a82830982)) (q (w 0xda42b58589161a 0xc24283453385da 0x13044ba85330a3e 0x2c3431a88690506) (w 0xda4200856b0b12 0x135405e838b05da 0xa0c1a487d48507 0x191428382bd0716))))) (q (q (q (q (w 0xda42008b0d10d2 0x2f626a80bd05da 0x1a441db826f0c89 0xa0e3d282291056) (w 0x2e62184c21106e9 0x233a1a4cad5119e 0xda62cd84550b82 0x121a073c0e7172d)) (q (w 0x28a4358437597b2 0x1ef417c817e8803 0x5fe20087a50b52 0x181c5f080371031) (w 0xbe44218a6f0f7a 0x10043d286cd10be 0x2c8c5ed403785ca 0xb94242803708da))) (q (q (w 0x1c4c333817f101a 0x178c2b5872f0f46 0x10b4029800b08f6 0x2ecc3dc40378802) (w 0x1cbc01b826304c2 0x10ea01bc401085a 0x186409689170192 0x4f441f417f8f9a)) (q (w 0xdc3d285e68a3f 0x170650c80368a67 0x179e01580250fbd 0x181c50980d50e61) (w 0x1704397c0370bce 0x170424888908b83 0x14c0a145c18e5e 0x544375811d01d6)))) (q (q (q (w 0x1dd458186ea8e5f 0x22c5998aa90d22 0x1d1a045c037041e 0x70c07582810572) (w 0x1f5459b82d88fab 0x1bac3e9806d04b2 0x174c045825b0a66 0x3ac3e6856b0b0e)) (q (w 0x1cbc0058037041e 0x2f84200408b80a6 0x181c06a8bae841f 0x77413842d98116) (w 0x294c26a84dd0cce 0x1b3418282ff0f7a 0x20c4f281250b96 0x1c4c3e9891902ee))) (q (q (w 0xb9401b823d0ec6 0x1baa138c7cd0b0e 0x1e4c0188271041e 0x3ac02987750d46) (w 0x8240f985c10f6a 0x2c01b8aab05b2 0xc6045860701aa 0x1ee426a84311179)) (q (w 0x199c0f6825b139e 0xc1417f87bd14a6 0xdc17281250d9a 0x19bc31a847b0cc2) (w 0x24e43dc41ed8016 0x1ef41d988bd06a2 0x112422b8813119e 0x7b43c9844311fe)))))) (q (q (q (q (q (w 0x1bac3e9817700da 0x11ec2c38661041e 0x3ac02987a50f9a 0x7cc06c85c10f6a) (w 0x2aac17282d90412 0x22c30380d50016 0x83a018c0370062 0x154358408b8006)) (q (w 0xa6450482bf14ee 0x199c17282dd0e8e 0x1e9454388a104b6 0x4740128005006e) (w 0x1bac075800b122e 0x14c2e080310116 0x1ac421680e280ab 0x1ee2045c747057e))) (q (q (w 0x22c52982750506 0x82433382f90d9a 0xdc543825904b6 0xac2e087b500a6) (w 0x2c01880250042 0x110a010c0550f7a 0x2c48d402b88ae 0x15610486648063)) (q (w 0x21ba045c53b0825 0x1f02071c3b500c2 0x1861a1857500c2 0x146c12b8ab70765) (w 0x20644f38bdc83db 0x10b4242820f8f4a 0x2c33382bf0d62 0xaf44d0425980a6)))) (q (q (q (w 0x15542ab83f709ba 0x1124107832d13c2 0x1e8c389848511c2 0x11ec33087b50f4a) (w 0x2c7c34842718016 0xedc3d2864504de 0x1ac407b846e85b3 0x109c3c2847705ff)) (q (w 0xf24465877507ee 0x9c420f82d90f72 0x1ebc3d287630e26 0x184430083b70f6a) (w 0x1e4a138c00b0f9a 0x1c84213878505fe 0x107c3d283c91196 0x9bc12c42d9890a))) (q (q (w 0x1ee42128a850d22 0x1ef440c848505b2 0x1f3430887a504e2 0x83c38842598016) (w 0x14c24484870ab6 0x10b435842718016 0x178c13842d9857e 0x9c612c800b08f6)) (q (w 0x1b343de800b1001 0x1e94224881913ce 0x121c13887b90f6a 0xafc358425984b2) (w 0xbfe12c8b4504e3 0xa0e17c82830d99 0x4621a1c46d11cd 0x15411a8a53007a))))) (q (q (q (q (w 0x1ef41a1885f0042 0xb9415f86b10506 0x1a44137866705b2 0x14c01b84ff05fe) (w 0x2a8a141c2590f6a 0xa0c3dc82710f4a 0x240a12cc00b04b2 0xe8c0c28353023a)) (q (w 0x1d9c300806d00e6 0x1e4c3c287cd066a 0xd143d787a30e26 0x10f44d1876680e7) (w 0x1cc22b84610f0a 0x1ee41db84910f5e 0x1a441e2877507a6 0x239c224800b07aa))) (q (q (w 0x1dc3b3878480e7 0x1ee43d780730dd6 0x1a441e2877507a6 0x275412c800b07aa) (w 0x45a039c7a50642 0xcb424281178822 0x1e9401082111036 0x1cc01b82590922)) (q (w 0x7cc0604021885a 0x103c10d825b0a92 0xcb43c986cd0cce 0x238446789e7041e) (w 0x14c01b87a5090a 0x1ac421680210eb2 0x1d1c0058073057e 0xde0c88b028043)))) (q (q (q (w 0x16dc14483e30a55 0x25fc31c863b0ae6 0x89c0f2850109ce 0x28c41a38049002e) (w 0x15ac2e38aa7049a 0x244c325866f0c4e 0x14e246831f0712 0x29a2039c13902ed)) (q (w 0x65441241398b42 0x9bc33a419184de 0x86e24688ec841f 0x69a113c563108d) (w 0x282212cc13d0276 0x1c841e840db81b6 0x299a138c45706aa 0x148c0104283865e))) (q (q (w 0xb66080801c8513 0xbfe20f89cd0039 0x20fa1a1c077173d 0x15342de435182a6) (w 0x19bc31a84bf120a 0x4e21a9c00b06ce 0x16e419c85b71392 0xd9c18f82031376)) (q (w 0x4e6005866d0cb6 0x1d5c3f288550ccd 0x148459c42038016 0x201a18fc8e30bca) (w 0xca1aacad50a0a 0x1a2a019c00b010e 0x64c33a43c5832a 0x65434b43d38cf2)))))))) (q (q (q (q (q (q (q (w 0x1d3a1e9c3d30336 0xbb416841918322 0x257c1d243d58266 0xa3415d87ce87c7) (w 0x1e457d440183c6 0x2c284442795de 0x110e00585068863 0x142a237c00b0aa9)) (q (w 0x2c3ed44778016 0x139e00587d688f7 0x29aa283c00b0bb1 0x2c2df45098016) (w 0x148600589c48a17 0x1f42112c00b0449 0x2c2e145338016 0x6600580188a9b))) (q (q (w 0x762195c00b0655 0x2c09841d98016 0x8de00582368263 0x1fb22aac00b17c9) (w 0x2c3b345578016 0xd76005835c8ac7 0x20ea2b5c00b0b39 0x2c20345758016)) (q (w 0x16760058b34880f 0x21f218ac00b0629 0x2c42c45a18016 0x2f600580bc8b6f) (w 0x1f0a032c00b00c9 0x2c43345bd8016 0x5fe005817e8b7f 0x14a2e0c00b0fe1)))) (q (q (q (w 0x1f943ab400b8016 0x89e228822680a7 0xc04b821313e9 0x201424688648427) (w 0x172e3b787710b87 0x17663aa84e70ea5 0xa1c3a682a50aad 0x110a152c0670b12)) (q (w 0x1cca25ac431096a 0x181e3aa87531716 0x1aba31cc6530a69 0xa342ce463b8d6e) (w 0x199e09487048ccb 0x66434e85a90cfd 0x1c8a336c73f032e 0x7bc4d288ad0a5a))) (q (q (w 0x1d0a0f7c469079e 0x7cc02484b50a12 0x26c42be84d309de 0x18c0d680af0aca) (w 0xb0408682e505ea 0x7bc3a2826f0662 0x7c44d789f103ba 0x1bcc39e83e708d2)) (q (w 0x16441f2873f0e6a 0x6c33685fd0c82 0x1a7407786bb13a2 0x186c30889cd085a) (w 0x2be00e841f0e76 0xb0c085806302c9 0x1ccc17581290582 0x1cd4379873d015e))))) (q (q (q (q (w 0x6c33685fd0b32 0x1a7407786bb13a2 0x186c30889cd085a 0x18e00e841f0e76) (w 0x11244dc88f70e89 0x27ea057c66705d6 0x1ccc0c38183011a 0x19fc56481e1015e)) (q (w 0x3ac216897100c6 0x186c30889cd0cda 0x1aec39d801d083e 0x10fc201899680c7) (w 0xf9c33e8952815f 0x18e03184570e7e 0x26ac39b83330e81 0x1cec39f83e708aa))) (q (q (w 0x107c30d8611139a 0x74c40f410b803a 0x16bc3168741115a 0x99c160857b0b4e) (w 0x1f14137826b04c2 0xddc23881970cfe 0x1cfc379873d08aa 0x4361dd865b0d76)) (q (w 0x1144094c5850e09 0x25c407a810d0e76 0xf9c212842d0d3a 0x1aec39f810b01d6) (w 0x18e00e80630e92 0xdc08e805f0e6d 0xf6c2ef867f1202 0x18444e684190e76)))) (q (q (q (w 0x11ac34e861b0b0e 0x10a4216801d160a 0x18c20f873f07ce 0xe5c4a440378dae) (w 0x79c501405f865a 0x17c193840d147e 0x239c24381850306 0x1aa02fc14108b2)) (q (w 0x60411c8051016e 0x1cda028c16b02da 0x1cb45fc895d111e 0x3ac0778051023a) (w 0x186420b84190036 0x7430d83e50c22 0x1cf419383f7081a 0x1cec34e841f0de6))) (q (q (w 0x121c39f842d00be 0x1d02028c03700c6 0x208c39b801d08f6 0x17c39d848700a2) (w 0xdc031873f085a 0x18c39f8827083e 0x1460cb86ba806f 0x1a7202fc73f0b51)) (q (w 0x8a2028c05f00a2 0x146028805f8e7e 0x19fc0cd89d70d39 0x14433f89dd00a2) (w 0x18e333802080a3 0x2f9c018406b803a 0x2de3a4873310d6 0x3be193841104a9)))))) (q (q (q (q (q (w 0x1c9c0a8806b0e65 0x24d4077803f1562 0x2ce439d88070892 0xe439f818f0dae) (w 0x65c34e81990cfe 0x27ec05b40398d76 0x60c2c4871b023a 0xe6408880671592)) (q (w 0xe42398a71071e 0x2ce440382f9006a 0x1a7439f81990cfe 0x1aec0c786d7032e) (w 0x44a01ac0510e92 0x23455886f5017e 0x19fc0cb869d0112 0x1aec0c786d70332))) (q (q (w 0x1f745424039806a 0xe6c05d403f8f7e 0x201c01a8039007e 0x65c0cc869d0cfe) (w 0x2d0c01ac73f0d76 0xd6408d40398e7e 0x1cfc4f3842b0ff6 0x2a0a01fca83006a)) (q (w 0xfc558818302d2 0x1904203406b806a 0x16c26785fd09a6 0x1cec225874300b2) (w 0x12243a28459076e 0x1cfc1308363090a 0x19fc03c80510e92 0x43c28f871b0072)))) (q (q (q (w 0x4f40c2803f0306 0x190c39b806b006a 0x1fec4f340398072 0x39439f88231506) (w 0xe601c8035007e 0x19fa01ac05f0069 0xe434e80350336 0xe60a08aac806b)) (q (w 0xd436b89710a65 0x1c6c0ed86d6807f 0x1c6c03c856280a3 0x76c2f687450e82) (w 0x12142338b2b0e72 0x17c33f8021006e 0xd0c00e405b8e7e 0x121433f84670bda))) (q (q (w 0xdc02d86d700be 0x1d1428786010e8a 0xdc24587490e82 0x16c472848480b7) (w 0x16e01080370e7e 0x166a02fc4690659 0x155a035c1bd151e 0x94c29a407987ca)) (q (w 0x16ac2c086530c62 0x9a044c2bb057a 0x1b1205bc1b50412 0x275405dc6a9032e) (w 0x39608e8704817f 0xe1405d8a85017d 0x2ee236846508d2 0x2fe0b781991525))))) (q (q (q (q (w 0x17c215803d01d1 0x119405d80bf0372 0x6dc1578aa0807b 0xd6408c81070a92) (w 0x17c21587fb06ae 0x2ec01e8465037e 0x3a61ac80e8807b 0x6f402f842b0ff6)) (q (w 0x119405d803d0376 0x2d14414403d8bca 0x227a01ec03d0176 0x4dc271405f8aba) (w 0x19a418788a881df 0xa9c14b40f58a6e 0x436377861a8217 0x89438285510aad))) (q (q (w 0x14da087c28d07ca 0x1e2a088c8bd1066 0x115c416411b8fc6 0x10fc2408028826f) (w 0x135424684bf06c2 0x25cc1ed87a10f3a 0x22ac3b684190c46 0xeec29b83330c1a)) (q (w 0x3dc08d81370e32 0x23e420f842d0d52 0x84584801d0e7e 0x6e4192849b037e) (w 0x170a08dc329037a 0x88c103413789aa 0x59608d85a8827b 0xe320b4c7610831)))) (q (q (q (w 0x283a0b5c9a90236 0x5be28e8067084e 0x205a0c0c11b0659 0x46c40c41b58236) (w 0x6f608d87f68373 0x13320dfc11b1045 0x46c46541d38236 0x7be08d83e683cf)) (q (w 0x320f8c11b07b9 0x46c4b7400d8236 0x8e608d896c8413 0x2762129c11b08b9) (w 0x46c4f4426b8236 0xabe08d89d2854f 0x1c32161c11b05f9 0x46c54242fd8236))) (q (q (w 0xca608d8a90864b 0x692196c11b1115 0x46c36a41a58236 0xe3608d88068687) (w 0x2d0a1cbc11b1055 0x46c46743998236 0xf3e08d89e68737 0x2a2a003c11b000d)) (q (w 0x46c2a343dd8236 0x100e08d8b3a87cf 0xf42206c11b08e1 0x46c1b143d18236) (w 0x58e08d816286c7 0x2ab220bc11b09e9 0x46c5c344198236 0x95608d8254884f))))))) (q (q (q (q (q (q (w 0x192221fc11b0a21 0x46c17d444b8236 0x115608d88f285f7 0x1fca22ec11b0c9d) (w 0x46c1df44678236 0x11c608d87d8877f 0x24a204c11b0811 0x46c44940938236)) (q (w 0x8a608d82288903 0xf8224dc11b0b19 0x46c1e343e18236 0x133608d8ab4878f) (w 0x18da267c11b0ef1 0x46c46d44f58236 0x13f608d84fc8a23 0x39a1a4c11b0691))) (q (q (w 0x46c1b440e78236 0x14ce08d859a86d3 0xd522a3c11b1671 0x46c13843558236) (w 0x154608d89d484e3 0x1a22abc11b1655 0x46c01c40698236 0x46e08d82ee8073)) (q (w 0xfe4066894d07dd 0x20c19a8333021a 0x3362508143008a 0x1852177c3e3074d) (w 0x5140b643338efa 0x10044d6416d84a6 0x22fc1d4425385da 0x12b415a8b4e874f)))) (q (q (q (w 0xc7418b83bb0cb6 0x1caa18bc7610ebe 0xc5c39a431d8442 0xf8e22d8238862f) (w 0x2bea1f7c2eb1749 0xaa414c43f98bfe 0x22844f780068553 0x5da0f5c21103d6)) (q (w 0x1cf400c445b893a 0x21c125819d056a 0x2014410806708fe 0x1fc2b94585862e) (w 0x5da03fc317010a 0x21618b817b16ba 0x2252156c8c50559 0x167c3094215842a))) (q (q (w 0xc6421183a90876 0x2d943834319862e 0x133a1d4c19d0346 0xc5c4a242ad855a) (w 0x133e13a851a8847 0x2d9c0c681650d1d 0x2f7a0c6c6cb0dd2 0xa1c10f81e3060e)) (q (w 0x141c01882030b0e 0x1e7c387861b0286 0x14c36587570dd2 0x1e0a029c31710aa) (w 0xbc43dd818d091e 0xa3430d85070b0e 0x1d5c0a786e9023a 0x1d140a286cb02ae))))) (q (q (q (q (w 0xacc28341458042 0x14070418d8286 0x1b2c42a84f28407 0xa04089803b02da) (w 0x140048a1301a6 0x5943dd403b8dd2 0x2b2437481010076 0x2450980d30406)) (q (w 0x42c3a28757000a 0x44a0b6c297036e 0xec42a87bb00d2 0x51437481010046) (w 0x140048a1301a6 0x2450981450306 0x161c0708773000a 0x6dc0b681e10c36))) (q (q (w 0x34c3a2810b052e 0x1d5c00280091426 0x1c2011c63b0f06 0xae40be889903a2) (w 0x27d4080829b00da 0x1e7c3878745052e 0x7cc24687830502 0x186c2c3875703f2)) (q (w 0xeec2c188050c4e 0x1eb42848b8d03c2 0x22e43d9844706c2 0x7442be403b862e) (w 0xc5c08082b90546 0x168c01d86e880d3 0x1eb42848b8d03c2 0x1ecc00280091426)))) (q (q (q (w 0x111c1b080211172 0x8e011814501be 0x1aba01dca4700a5 0x34c3a282bf04aa) (w 0x284c0a288ff113e 0x37c01180050012 0x13340c287808047 0x1eb43a2854d00da)) (q (w 0xb8c0f9873103c2 0x1072029c1450046 0xeb2038c4e7056e 0x1c419787c9037e) (w 0x1e0c1ed83f10a56 0x18443258361088e 0x123430d8537089e 0x14c3d987450f5a))) (q (q (w 0x8c17181f30042 0x15c42504023828a 0x1c615f86ae80a7 0xea069c48d0f65) (w 0x840a280c30832 0x18ec0a288410046 0xee21583ce8047 0x254430d860105dd)) (q (w 0x1dcc24383b70f06 0x114422687bb036a 0x1e7c38780c30892 0x1b2c01181050f22) (w 0x1e0a070c8410276 0x15a43ab879100c6 0x4ec3658023000a 0x1d1403880e11082)))))) (q (q (q (q (q (w 0x18443e4841a80c7 0x1dc02940718c36 0x1ba4080811b0ee6 0x14e03187830d1e) (w 0x7c423584fd00e1 0x1e0c0808053083e 0x18c37482bf0d5e 0x14e15f86af0732)) (q (w 0x1d1201dc03b09f9 0xec08d405380a6 0x1abc1cc85708077 0x2da40a140718326) (w 0x8c03186e900a6 0x8e031805310aa 0x1ba401181010f05 0x14e3a2802380c6))) (q (q (w 0x21fa03bc32f0c7d 0xc5c2bc40e1862e 0x618b80008217 0x15fa089c3170af9) (w 0xc5c2f9413b862e 0x5b618b8572828b 0x27920bec3170aed 0xc5c51241b7862e)) (q (w 0x7c618b8b0e837f 0xa2a101c31710ed 0xc5c0214255862e 0xa2e18b8b588087) (w 0x6214bc3171705 0xc5c50b4019862e 0x76618b81d88547 0x14fa178c3170a9d)))) (q (q (q (w 0xc5c1234307862e 0xeb618b85b6848f 0x16f205ec3170179 0xc5c14943cf862e) (w 0x2e18b800a8527 0x4e2039c31700e5 0xc5c0664139862e 0xc5e2fe85e2819b)) (q (w 0x205220dc2e50629 0x155c299442b82e6 0x82e10586fe889b 0x922235c2910b39) (w 0x1792279c6150596 0x48c01844fd8d12 0x142612d83308063 0xf862f283e111c5))) (q (q (w 0x242d8845307e5 0x15e02b837b088e 0x2a9a1bdc28f0571 0x64033451b9012) (w 0x17ec03e84228a7f 0x1c5c3d383870942 0x1ddc1f483df083e 0x1acc0c981ef02d2)) (q (w 0x121a0b4c42d083e 0x128c221438789ea 0xf7e2fe851d0c82 0x2672251c5590db9) (w 0xf641f9408f811e 0xcd44d3828a87b3 0xdac10043f38bf2 0xb3c02582d08403))))) (q (q (q (q (w 0x1ba4038885485a3 0x189c326808880e3 0x20141dd848d05d2 0x1e7c3d988250662) (w 0x11c37e436b8e1e 0x153e0b6857a89eb 0xb3a2abca7b1069 0xa340338589061e)) (q (w 0x2e00585c28ab3 0xe9a2b8c1c309cd 0x19643a243a7866a 0x5f60be85f48ae7) (w 0x7822bbc1c30571 0x1e1c1124579910a 0x96c28c88ba8afb 0x66e0cd86808aff))) (q (q (w 0x8922c6ca4f0dd9 0x63c36c45919752 0x8c30e45998d7a 0x167604a81e08b37) (w 0x7820a2c5810289 0x1140df427784ee 0x17f42f1851d09e6 0x14fa279c0670b8e)) (q (w 0xac4167453f84c6 0x1fc2bd887b03ea 0xaf415d830f0546 0x50a151c5c70626) (w 0x5c273412d825a 0x1342274017802a 0xa3415c42b18096 0x169e45081e08b3f)))) (q (q (q (w 0x7345aa82890571 0x7ae0f581e08513 0x16c39d87690285 0x16be15881788b53) (w 0x782294c7e30a51 0x29f40f045b18ce6 0x75408985b48b6f 0x1006186840083ab)) (q (w 0x1a2a2cfc1010b3d 0x2da2dac7411696 0xa0403240b784e6 0x15cc42d40658a5a) (w 0x18aa139c5370c96 0x644343457382da 0xd4a0c8c6df0f2a 0x1b7c37686e707ca))) (q (q (w 0x94a1a9c6dd10c6 0x14dc33485fd0bc6 0x67c0ce824c84a7 0x177e02d86ba8b7b) (w 0x11e612684790495 0x5cc32f83630ec9 0x17ce12a857a8bdb 0x1d222fac46d13fd)) (q (w 0x125c22145ff82ca 0x44c2dd4497892a 0x20c1784205840a 0x1284134826d00fa) (w 0x21c29f407d860e 0x18360b286768b77 0x632309c1f9059d 0x5ea0c6c12305d6))))))))) (q (q (q (q (q (q (q (q (w 0x2eb4387462381fe 0x24fc338462d833a 0xbee22b827105f6 0x106405781490705) (w 0x2be22c8487090a 0x52601d89ff07a5 0x1422018c2eb0061 0x18140f0441985ca)) (q (w 0x18de021857a8c0b 0x7e60fc84dd0981 0xb242608a15089d 0x160431e86570a6a) (w 0xeec32682e705d2 0x1b1c1b186aa8983 0xae1ed802a8c77 0x161c01884f517bd))) (q (q (w 0x9bc30644f58c36 0xa44102460d8d96 0x90410f80470026 0x24445ef83ef033e) (w 0x162430d85870062 0x100c349429180ce 0x31c14381d887df 0x7820ecc1430a0e)) (q (w 0xcb41d9425784ae 0x142e28586928807 0x18f635581650d15 0xe661e283991635) (w 0x1a0434f81650eb5 0xe661cc831e878b 0x18fe2e385bd0031 0xf72041c0830c45)))) (q (q (q (w 0x2dd444a8217045e 0x8be24e8178842f 0x12763cd82530f6d 0x157a311c9750f61) (w 0x14b41ed89411266 0x157e24685270a56 0x68c3858b250e2d 0x87c31b4643833e)) (q (w 0x25d411282bd0576 0x1e7c3dd830705da 0x186c2c380830e1e 0x6740ea4307851a) (w 0xa3409582b903be 0x77e231803c83ab 0x1d1457f8b250e91 0xfb2231c8ad0e86))) (q (q (w 0xfb6295852707fa 0x67c02382210409 0x4c11284e301f2 0x11fc57d82b8840b) (w 0xf3404a81ec8c93 0x128455d82b8812b 0x21ca0f6c3bb0b06 0x78432482b901ce)) (q (w 0x3e40be833c8c9f 0x2a0bec10101fe 0xa14070433d826e 0x128415c8081051e) (w 0x382329c3bb0b06 0xa3c142833d0676 0x181c15c85d90966 0x1d4c37b8751039a))))) (q (q (q (q (w 0x196c2c187550e66 0x44c461433b8776 0x15342c7804b043e 0xcf607c80ff02ea) (w 0x1d4c3a785f90e95 0x2e4232cc7610caf 0x5cc0a18a451606 0x1020b9c61b0b0e)) (q (w 0x155c453465f8202 0x155e40180a304fa 0x176401856d00ba 0x9f613e82131069) (w 0xa1c152843305a9 0x11aa152c0670b12 0xa940d681bf052e 0x170c26284d906da))) (q (q (w 0x22ac379873d115a 0x1d040e781c70a6e 0x54c1bf8a3c838f 0xe5446341538012) (w 0xde407384c912e6 0xf6c572844e854b 0xb561dd864d0a56 0xdfe13e894f1005)) (q (w 0xe5657188c10b1d 0x10ce34f80f70cad 0xd4452b8a550355 0xda454085048357) (w 0x1542235c44d0a66 0x1b02333c3c9078e 0xdc423384830972 0x8440f044678792)))) (q (q (q (w 0x27604e81e08423 0x782053c23d014d 0x8f410c427584ea 0x25e04b81e08433) (w 0x782048c09103c1 0x93c0f040a38146 0x12e646b81e0849f 0x782334c8a303c1)) (q (w 0x8f44d9466d93ea 0x19c643681e08cdf 0x782339ca1903c1 0x256c0f0467594aa) (w 0x1a2653c81e08cfb 0x7820d2c1a503c1 0x2a6c0f0469194da 0x168e2d181e08d47))) (q (q (w 0x782354ca5f03c1 0x2bd40f046b19592 0x1b1657381e08d6f 0x39a261c4c303c1) (w 0x20fc0f040e7847a 0x85e11e82168d97 0x782366c23d10f1 0x2cc40f040c18182)) (q (w 0x29605281e08dab 0x782003c00703c1 0x1cc40f046dd93e6 0x82e10581e08dd7) (w 0x782377c80303c1 0x180c0f041db83b6 0x9e01381e08c07 0x782050c0a103c1)))))) (q (q (q (q (q (w 0x225c0f041d783ae 0x1c3638e81e08dff 0x78224dc49b03c1 0x22c40f0456d8ada) (w 0x26e04d81e08e23 0x78228fc51f03c1 0x179c0f043098612 0x15602a81e08bcf)) (q (w 0x782389cb3f03c1 0x84c0f040b7816e 0x1c6641a81e08427 0x78238dca0503c1) (w 0x133c0f0471d97e2 0xf861f081e0899f 0x782047c08f03c1 0x2540f04721909e))) (q (q (w 0x7b60f681e0812b 0x78211ec23d0c9d 0x9f40f045578aae 0x17602e81e084fb) (w 0x7821a8c35103c1 0x6ac0f0437f86fe 0x2b4055824a8357 0x26604c8a1c8157)) (q (w 0x17602e80570aad 0x44a056c67504f9 0x221c15141e18206 0x122c01e84848aaf) (w 0x193e1f38680807b 0xe1a37ec2230df9 0x9644fe43cb8796 0x17ba12ccb470306)))) (q (q (q (w 0x1a4437d806d0ac6 0x19d412c81050de2 0x9662008330820b 0x19c2c4876b1062) (w 0x67c08181f08de3 0x7343f082b9110e 0xc72164c2c90e4f 0x1d4c2c787e1008e)) (q (w 0x1c1c426431d8dee 0xc7414682e90e4e 0x98c4dc82bd0542 0x193403385d30b8e) (w 0x124c29347278776 0x40c0b644998932 0x155c3b9472b910e 0x47401545579756))) (q (q (w 0x4042478659021a 0x1d2c19a80670b4a 0x134c068402b8ea6 0x101c21684850cba) (w 0x84c15f83c50d3e 0x1d5c3a5802b0db2 0x17f432084910a96 0x18da015c01d08aa)) (q (w 0x167c2478015033a 0x275c34b40d186b6 0xba417580d10d6a 0xafc15d84010662) (w 0x19c2c485d30b4a 0xeec326828d0932 0x24c426984068e5b 0x41423486f10cee))))) (q (q (q (q (w 0x10b424281650cba 0x84c2fe86410922 0x1264200833105d6 0x16241dd864d051a) (w 0x1b3a082c4bd00ce 0x41434a848b08da 0x100419882e505d6 0x12f415e872d057e)) (q (w 0xa3424c80670b12 0x1cb2082c3bb0c9a 0x19d43574469857a 0x11a4109859b057e) (w 0x115400e802b020a 0x7bc327402b897a 0x132426984ef080e 0x1d2c19a83a306c2))) (q (q (w 0x115405487530eae 0x238a082c26b076e 0x10b40f783d31296 0x1bf4218403d807a) (w 0xaec20082d1059e 0xedc25e830f057a 0x3d21d1c28d0b12 0x166c04e8431920e)) (q (w 0x126401e82130746 0x18043268105051a 0x19c30d83bb0c82 0x1244015826b0bfa) (w 0x1c9c00e402b8042 0xaf415d831c8917 0x1d443ab82631372 0x122a18ec0670b8e)))) (q (q (q (w 0x13261dd864d0932 0x4640dc835904d5 0x3ac357842d090a 0x13245d582b9057e) (w 0x152c25e831d051a 0x46601580670ba6 0x18042fe86410209 0x41608c84910c36)) (q (w 0x221c15c801302d9 0x21342bd81cd0b1e 0xb44167819f03ea 0x98c18782bd0576) (w 0xd6614684990152 0x11541ac870f0aad 0x2a4082828d0932 0x174c2a584bd0232))) (q (q (w 0xeec32680670b12 0x122a015c0210056 0xeec3268499069e 0x47407a4105851a) (w 0xd643dd41198dde 0x193403385890ba6 0xafc34f434f8776 0x1f1c277c03b0993)) (q (w 0x255c3a7801d0202 0x1d5c28785870922 0xc522abc02b0eb6 0x5b417c81bd0892) (w 0x1141f9811d023e 0x4041ad848f0cb2 0x155c3a58083003a 0x161c30885e30cc2))))))) (q (q (q (q (q (q (w 0x1d5c36c850f0bfa 0x1bdc3a887530eb6 0x8140a140838056 0x94c37687290fd6) (w 0xeec2d2864d0932 0x12f44ab828d00ce 0x47e04184910056 0x1eec3bb865f00f9)) (q (w 0x126412986ed0e2e 0xa3408f83bb0c9a 0x20e01584bd0106 0x20c15f80ad0d3d) (w 0x6ac1c08460815b 0x1a7c08fc42d090a 0x124401580ad057e 0x1e1a056c0830426))) (q (q (w 0x100435983310076 0x193415f849904a6 0xa3403383bb0b12 0x6f6056802b097a) (w 0x94c15f811f0d65 0x6f41dd864d0932 0x20c10980ad051a 0x20e248802b097a)) (q (w 0x16640ca82290d01 0x1fac07a40ad8db2 0xd0c0a4411f8dda 0x47c17685910293) (w 0x5241f041bd815a 0x179218ac083040b 0x11642298343864a 0xddc0f78551090a)))) (q (q (q (w 0x14b41ab854887c3 0x4cc03c84850a0a 0xe5c0c88a9d03a6 0x8942c881f30452) (w 0xf8408f82ed12ea 0x1c4056828d062a 0x20c05484910056 0xdfc0f7811a80f3)) (q (w 0xe4a0e9c2a50e42 0x392152c1ab0072 0x10b424281830892 0x1d3c32c843301d6) (w 0x143c30881d3054a 0x1244015875b0eae 0x39603c80830152 0xe8c2298325177d))) (q (q (w 0x7bc2a881ab090a 0x19d45df41ab86ee 0x8a41cb83a30b36 0x17e452042a58426) (w 0x1b544928183070a 0x89408e8b6f1746 0x186c30880a90f0e 0x12640d582a5062b)) (q (w 0x19c1dd86410c9a 0x39414681d30bfa 0xac04180790426 0xb0c1cb40798922) (w 0xb440b640838236 0x21ec15c88870206 0x2eac00e82ed01cb 0x171c08287bb0e1e))))) (q (q (q (q (w 0x126403385890ba6 0xeec326831d051a 0x46e03c802b097a 0xa8c07e812b0945) (w 0x25d4112819f0a2a 0xa341ac81bd05da 0x1c41f08525015a 0x16242e9802b097a)) (q (w 0x193430d861100ce 0x46c05480790776 0x14bc2588144815b 0x11bc23b84e109be) (w 0x122422483b7163a 0xaec34f842d090a 0x98c15f830f057a 0x1d443a9875b0eae))) (q (q (w 0x17f433086410dee 0x121427288728257 0x6b43558297085a 0xaf415d81cd0396) (w 0x47449282b9057e 0x25d4112819f03ea 0xa3424c834f05da 0x193408d80ad0256)) (q (w 0x1e403383bb0ba6 0xae010802b097a 0x10b40cc8b410d01 0x121203cc3930d7a) (w 0x176c0f785511382 0xe7448a843e815b 0x5b40fd80ee8237 0x21ec00e88870206)))) (q (q (q (w 0x1ec43ca81cd0572 0x19c2e985c70e2e 0xeec326828d0932 0xa8415e82c881df) (w 0x174c2e383310fc2 0x130c28c412b80ce 0x51627583c106e6 0x154204ac2770129)) (q (w 0x13220a2c3c9028a 0xf94417842b06c6 0x112436c874f0202 0x10b43fe41ab803a) (w 0x74e333802a837b 0x109c17285391531 0x7cc4c182cf04ea 0x263427488950412))) (q (q (w 0xd845fb870283eb 0x263427487f90412 0x19d459685ee8547 0xb0e15f86b2854b) (w 0xb2643d872b0571 0x1b9436d81cd0b42 0x19c2e985c70da2 0xc74080823c863b)) (q (w 0x19c2e9842f003a 0x1fc43d423d83a6 0x1ec40e683a7110e 0xae218ec7770e2e) (w 0x8fc4f5888703c2 0x209415d819f03f6 0xa3424c831d12ea 0x193403385d30b8e)))))) (q (q (q (q (q (w 0x7d415641e18776 0x7ee15182ac83eb 0xd8c36c8ae90251 0x195c21980eb0202) (w 0x7ec3ad83690e9e 0x1d4c3a5801d066a 0x180424881d30056 0x892094c61b0c22)) (q (w 0xda422687870ba2 0xa3424c81f504a6 0xeec2c4864d0252 0x12440e984bd00ce) (w 0x54c33741f58056 0xeec3268499047a 0xa3400e81e106c2 0x4a4248802b042e))) (q (q (w 0xb220f0c1d303ea 0x25d4168819f047e 0x78407782ed104a 0x4a41468499003a) (w 0x171c2e985890c9a 0x7d410b80670776 0x4a6010802b0922 0x3ac216811714e1)) (q (w 0x14cc15686570866 0x74c0158369089a 0x45e24881290152 0x1e1c2c882130629) (w 0xab430d8611022e 0x4a40e9849106d2 0x45e015844d0056 0xd2c53883f70631)))) (q (q (q (w 0x3dc08180fd085a 0xcd455c847b07ca 0x1d3c32b8433089a 0x180437b87530e96) (w 0x196c30d86190c22 0x73415c41e18776 0x174c2c88ba3124a 0x89408e828d00ce)) (q (w 0x78407782ed089a 0xeec08b864d0a4a 0x2a40e98491055a 0x84015812906d2) (w 0x3be08e86d48057 0x1b5451f80d502b9 0x1b0a06ac3850d62 0x72c15c4117941a))) (q (q (w 0x98c22141298206 0x53e0a785a282bb 0xf8a03cc08300f1 0x7e429a41d38646) (w 0xaec32882f1091a 0x123c021812f03aa 0x174c2d2810106b6 0x126429b88ab00ce)) (q (w 0x10e1dd864d051a 0x674034812f01e9 0x2a403385d30b3e 0xc4c05e40f5851a) (w 0x14c407a86e90da2 0x149c29b88ab03f2 0x123429583e90932 0x2a414683bb0c9a))))) (q (q (q (q (w 0x10f42af87f481eb 0x89425c885d05d6 0x1c6408e8141005e 0xae4075814f0b46) (w 0x10bc02b85790386 0xeec32680670ba6 0x28c1ce828d0056 0x168c0168060829f)) (q (w 0x7cc07184e3023a 0xac051814f0ada 0x38e500801c80c3 0x50608e81410af9) (w 0x168c2bc80eb0aed 0x53e01580a300ae 0x19c2d2848f0039 0x7d601582fa83c3))) (q (q (w 0x198a0fdc2f315a1 0x7ec19882bb04d2 0x1d6c09b890b009e 0x1d543ab82bd03ea) (w 0x22ac3a88753114a 0x72109c02b0a6e 0x1eb210bc06108d2 0xec36340d381a6)) (q (w 0x1b9415f818d0d56 0x94e068801c847b 0xafc0fc85310d2e 0x19c2e985a50586) (w 0x149c24c85371156 0xa8e14683bb0c9a 0x1ffc15d826904a5 0xec2a387870662)))) (q (q (q (w 0x126403385d30b4a 0xaf41dd864d051a 0xee24682bd0546 0x78c00886370449) (w 0x166c17681f90a62 0x1c3c3dd86e906d6 0x8f424685270076 0xa3424c85371156)) (q (w 0x127402b83bb0c9a 0xee109802b03ea 0x174c01d8141029d 0x7d4109828d00ce) (w 0x1dbc16c807c8077 0x68c069848d0dca 0xeec326828d0932 0xd6c00b804280af))) (q (q (w 0xcca0a7c0670b4a 0x10a0d1c6ed05da 0x68c1ad859f002a 0xaf41518547003a) (w 0x16942fe85e30c86 0x127402b80670ba6 0x1ba418387728087 0x7d4109802b0086)) (q (w 0xd0434540438076 0xd4443840578f62 0x123429583db0347 0x50436a849d00ae) (w 0x1934146803b0086 0x84c01581f50776 0x8c1ec81a284a7 0x10c0a086d504a6)))))))) (q (q (q (q (q (q (q (w 0xac10981f50076 0x784277842a8047 0xec02e86d88077 0x159a01dc0230056) (w 0xe94224850302be 0x4e41588047108e 0x149c1fe83eb0a5a 0x186c30c86010a56)) (q (w 0x134c22083bb0c9a 0xd9c25f84d709b2 0x91a021c5371156 0x211c21d83a507f6) (w 0x198c2c082b1008e 0x12fc26c8043050a 0xec3a5844106ce 0x22ac30d86190c02))) (q (q (w 0x1d4c3a886f70a6e 0x8c3a78755114a 0xee0158757057a 0x1a8c0fd82650d01) (w 0x86c1b0804f0e96 0xec3ad81371216 0x1d543ab874f057a 0x22ac3a88753114a)) (q (w 0xee011802b0a6e 0x53c00e4043842e 0x38c38086df057a 0x1934030823d0086) (w 0xec14680230776 0x63422586c28087 0x38c36f87910322 0x12741dd864d047a)))) (q (q (q (w 0xac0218023051a 0x10e015805d0076 0x1e2408083a900f9 0x126432d801d0b8a) (w 0x1861dd864d051a 0xc6424283450371 0x3f4081841f07fe 0xf94513847b01ee)) (q (w 0x1e3c00e83350bf2 0x180438587710f56 0x126430d86190c22 0xac1dd864d051a) (w 0x2114257880a80fb 0x17145008335094e 0x1234293852d003a 0xa341dd864d0cb6))) (q (q (w 0x215c22486e281c7 0x1aac00e842d090a 0x38c3b7878d057e 0x8c01d804300fa) (w 0x10c030407d8056 0x18601d802b0046 0x1e3402b80ef021d 0x184071801d0f62)) (q (w 0x1f40118043093a 0x8c139803b0056 0x46401e40238056 0xadc2ec403b80f2) (w 0x19643a583351402 0xac3a987550e9e 0x1c941de877a8087 0x1b404880578172))))) (q (q (q (q (w 0x171401e80618862 0x9cc01d8043051a 0x193430d860105f6 0x8c054802b0776) (w 0x151c114839280fb 0x10c3a584070d02 0x1d5c3ad84d500f2 0x19342fe86410eaa)) (q (w 0x8c054802b0776 0x174102407980fa 0x1a32048c02b00bb 0x1b9c1a681950452) (w 0x3d40b483ee81c7 0x2a40ca8101063e 0x744258831a81df 0x129c11288bd06ca))) (q (q (w 0x804176890b09ce 0x3bc36d86ed0c12 0x17f4330848d0a56 0x2a429b88ab0cb6) (w 0xeec326828d0932 0xe6437240ef80e2 0x1c432180e301de 0x1eac2b1868c81df)) (q (w 0x158c34940f78ee2 0x3dc05e87b10eee 0x166c32183130576 0x10c436a806d013a) (w 0x126407783510282 0xeec3268091051a 0x8c054807d00f2 0x3d43c640bd8056)))) (q (q (q (w 0x47c3c480e30262 0x24414685c50152 0x1e41dd864d00fa 0x1840158023017a) (w 0x24405e82730b8a 0x8c0548079051a 0xeec326861b0c02 0xa3c31c40238056)) (q (w 0x5c030c0e10b56 0xaec23c8bad0442 0x1d5c0e684b30c3e 0x1d4c45286070eaa) (w 0x17f42f186f70ea2 0x193432d80670b8e 0x1e6011802b0776 0xa3424c848b0f65))) (q (q (w 0xeec01180790c9a 0xc34457407d8056 0x21ca05ec28d0956 0x72c269829716fa) (w 0xaf45d684b5035a 0x2f43d6885d04c6 0x18b417282e705d2 0x1f40fe86650956)) (q (w 0x190403c828d0932 0x193403385c70bfa 0x1e62a580230776 0x384295829f0e45) (w 0x40c07e8bad082a 0xcec0e6888d0966 0x229430387550eae 0x19c2e387510ea6)))))) (q (q (q (q (q (w 0xac1dd864d0cb6 0xd643d9407d8046 0x193403385890ba6 0x152c011802b0776) (w 0x3be03c80a900fa 0x1f407781fd0ab1 0x1e601180790152 0xedc03683af0e95)) (q (w 0x11e419783610742 0x734446890b0bba 0x22943aa87570eb6 0x171c2fe86410ea6) (w 0x22ac1dd865b00ce 0x1e4011802b0a6e 0xac08287b280fb 0x188a077c07d0046))) (q (q (w 0x3d614681fd017a 0xbb40e680e50151 0x1c2c3db87ab01de 0x1f4146849901ea) (w 0x1624326802300f2 0x19c1dd85c70ba6 0x540ea40238056 0x4041ad848f025e)) (q (w 0x8a434940158b3e 0x1e6376858d032a 0x12d203ec19f0c59 0x82072c4d505ee) (w 0x66436440238046 0x8dc34140ef8d1a 0x8dc36340f78d16 0x2a407b81990d7e)))) (q (q (q (w 0xedc0dc848681ef 0x45c56a80ef01ee 0x9c401580d502ca 0x66c34f40d58046) (w 0x3be236836311ee 0x1af40cb81990789 0x12da077c54b01de 0x9743f040f7931e)) (q (w 0x184c044410583ee 0x19c2c4848d0982 0x126429b88ab0cb6 0xaf41dd864d051a) (w 0x45e28f82a4821f 0x5b43bf81030571 0x49c38d857b0386 0x22a4168825b04ce))) (q (q (w 0x45c363885d05a6 0x43c35587110d16 0x1ac2a584ff0056 0x126403385890ba6) (w 0x8c1dd864d051a 0x45e15e82bf0576 0x4ac0b6830d05a1 0x21ec00e8103110e)) (q (w 0x73405e82b90e16 0x19c2c485d30b8e 0xeec326828d0932 0xcc417a86bc817b) (w 0xf1434f826706c6 0x22943a982bf0112 0x13fc01586f70ea2 0x193432d854b0046))))) (q (q (q (q (w 0xba412c41038776 0x54068819d021e 0x16242e985a50b3e 0x1934146849900ce) (w 0x5615e82bb0776 0x1ab41988363101d 0x126403385890802 0xafc1dd864d051a)) (q (w 0x139c20a82b881a3 0x45c0ce88810e0e 0x7400a850d01a2 0x174c011806b09fe) (w 0xa341dd864d00ce 0x56015854b0206 0x1eac31d82eb0955 0xa3415f8015017a))) (q (q (w 0x84011802b0206 0x154c1db80b8802b 0x1ea406a85c500da 0x186c300802b0076) (w 0x249415c81c303e6 0x89408e8589059e 0x1934077828d061e 0x8c01e82710776)) (q (w 0xee00a80670ba6 0xae401d82450655 0x894167811d124a 0x3bc1468313061e) (w 0x19c2e385d30b12 0x54011803d0056 0x10244d240158042 0x1bc2d7403b8642)))) (q (q (q (w 0x1f12037c0670b4a 0x5c039806904ce 0x2804080835b07d2 0x1694293852b003a) (w 0xeec32680670ba6 0x43c3d8406980de 0x28cc01340738e2e 0x20944ba825b03e6)) (q (w 0xaf456c407380e6 0x73408282bb01a3 0x1d443aa88a50ea6 0x171c01184ff0dee) (w 0xac1dd865b00ce 0x2f605e87aa81ab 0x10b423381ab1169 0xac00a82bf0d3e))) (q (q (w 0xacc03440ef8046 0x1d3c2a3868102e6 0x1af4077874b11ba 0x1b6415f869f06c6) (w 0x1bdc30d86190046 0x1d4c01588a50eaa 0x2a82034c0150eb6 0x19d447084730822)) (q (w 0x10b424283490e22 0xafc12d869f1466 0x1a422687870662 0x1a6011802b002a) (w 0x127401184ff00e5 0xac00a8069051a 0x8c1b4804280d3 0x193403480910152))))))) (q (q (w 0xda446840438776 0x11ac27e83d50452 0x19c2c4802300f2 0x10c1468069002a) (w 0xda4226831480e7 0x10c404b80910046 0x1cc021801500d2 0x2f2021c0d50047)) (w 0x19c2e3804301ea 0x1a6011802b002a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,810742502202130478),(5,20605366676720917908702815054700265506),(6,98967590600851),(7,657604719695413264),(10,16980066359),(11,517972787932028935),(12,1072086298937728802744458010638),(14,86),(16,114),(17,102262299353134),(19,96768433127470),(20,114363102478536),(21,15772106807),(24,32438411845661),(25,355810211233259546),(26,442401),(27,14563565622),(28,14698143901),(29,9335151512112833700045),(30,16979836961),(31,711652310115639350),(32,1523798),(33,102262299377719),(40,3624255518),(41,16107331696),(42,139100771688494),(43,4126092518851958152151408328100909237603287054),(45,1286198),(46,1053956124740796449),(47,76473302833720013427794067),(48,276878198096094069708012885209620697684364234598924294),(49,131952066846832),(50,9039958558289265844311),(51,432),(52,102262299353120),(53,16980517037),(55,3948044602131592912907),(56,131951999451169),(59,13893214279),(60,138549069316129),(62,166042362306595),(63,14351922699557398528015),(65,1695901),(66,1002817873374779577945752330262),(68,503677388511103851826673063300294013976610),(69,8117540287063797440660),(71,1085458779393286190),(73,9298140911678505844881),(74,132505043869742),(75,87420772114478),(76,129206509101195),(77,113812003971118),(78,87420772081710),(80,76171219020335034714685486),(81,113810124955694),(82,62266173720758956741148718),(83,7600707155339020124207),(84,704545),(85,11142198237931459846161),(86,1794255),(87,128657558978717),(88,1085497266461343889),(89,856725237389638850564774412314),(90,856725237389638826925274611738),(91,132503701921838),(92,12323479003402921959438),(93,139103053217825),(95,6641602578040793202721),(96,128104917188654),(102,2312449737668424247267662166745110),(104,59485224696296469153621115415109615650),(105,1080992561147805795),(109,16443138203),(110,120960977551507),(112,264949393471234821048244518918),(113,128653464518689),(114,7464236253309738527827061870297122),(115,8670987648569691291695),(116,65289816620040063403917465),(122,91283197057890437283897391),(123,277330306792363168098576302114),(130,11142315362309238022189),(133,1787947744971800582),(134,47834259308566),(136,563012083009683516),(137,1823976541990764550),(138,995412625906122888),(141,1139543212648317135),(148,11437373169107428827143),(150,409845160357314579),(152,37783175096029308653264927),(155,4612203994514123972650),(157,1841990940500246534),(158,10994750418568285085706),(161,17594266632214),(162,132506923425838),(163,981871590655615111),(164,113810057961505),(169,129207314407563),(174,1657386792527921199),(175,12683968544),(176,9335110974765364846745),(177,8670956116774760177821),(178,16979796113),(179,16174882992),(181,1085496717980836020),(182,1751918947952836614),(183,927820691297132586),(184,1053970420540760265),(187,1288047087694594070),(188,1288047087694594062),(189,1288047087694561294),(190,193140409412957761349448032266),(191,409868250168680467),(192,14228750536),(197,10551929455767118389273),(210,810744701494034478),(211,94018043199622),(212,98416089710726),(214,14905419600110310195234),(215,92918531571846),(216,95117554827398),(217,99515601338502),(218,16980238489),(219,14942272545964605792262),(220,16980353224),(222,16174932121),(223,255045873156951779398740230154),(224,194620672491619),(227,38882251633620000226278907387845099559),(228,8634071641874446803144),(233,9335133493865161072844),(235,6494019618801819115566),(236,19109822904841900322993826641530314778),(237,10670751790),(239,1139532216457740321),(240,30238717501466),(243,16174973137),(245,1058448727105191982),(246,53194765430097064021450774),(247,1777868),(248,411077715827796721407849408258558233034758),(252,13356005718149585920045),(257,14942074387581001416719),(258,113810057052193),(259,10994736881380184383498),(260,1139540462795325640),(261,8670987630975223283758),(262,1085496717980688557),(263,684626315781218328),(264,129205167022126),(266,9335137998015013806219),(268,1053936882281431087),(275,4612167953620597448730),(276,1286289),(278,9298212941231439978587),(279,18136064199188913963876366),(280,139104395919438),(281,130304208887976),(282,1139542662825083061),(284,9335133493865228107976),(295,97318255845422),(296,103366957998188231465033759),(298,14351814606019314769930),(299,96768164479022),(306,62126433763345),(309,2072784),(314,132503030800430),(315,132503030603822),(317,132505044066449),(318,1058459722556948526),(321,936862531476611143),(324,7261870192064704909931283600498710),(325,1825612476385536330874805383479311),(328,34760528289403533395222557),(329,143617366974359995321851920390),(332,12081062034),(339,118761216082077),(340,139102986330258),(342,9335137998015014060238),(343,14698619082),(344,58830448975883),(358,10551749296938616569873),(360,1414163272303001611),(361,32438814507037),(362,66194370739048437453832234),(364,3691241495),(375,55497297290311987246705503494408912910),(382,98968060395688),(383,1540350377290588182),(388,9298240006267967332398),(395,321),(402,14228791441),(404,132505916866772),(406,132505379938511),(408,4026925088),(414,2150190451166623591223145204506647),(415,1085481323139948679),(417,954878030572126241),(420,16175030425),(424,120407194689582),(425,623992510003771162463199420446),(426,1085454381883727902),(429,10551929453568162258958),(430,4169319978016350355473),(431,103366643761299),(433,16174522521),(436,1974491),(439,12175256455500821782538),(440,132505849766095),(442,16174940336),(445,11437499269896189689875),(448,995415378242396298),(449,1053957225595887754),(450,85772108693537),(451,13960339598),(454,14765203601),(458,594273484366512387621176860702),(461,14832853192),(466,1504246261309063182),(467,463918595677175822),(468,196818420490275),(470,3689560502618242146321),(476,103371201069098900751310918),(477,420),(479,1085484072322039984),(481,1058459725644046478),(483,132506923425997),(485,13892722830),(487,130869909533786226404089873),(488,16980517080),(489,86871620321313),(494,1139543212648005808),(495,34156139364758386114945066),(499,16980312209),(502,916177787546131378791088799762),(505,3813583975953095399874167421898407295639011343),(508,7600770183187707256847),(513,1085484072321990798),(514,8634062628074497917066),(517,6936818032266620067982),(518,14765686929),(523,995414828620832910),(524,12685025312),(525,7870515857367744014935588197384224),(526,1540278906820018198),(529,2028456387322359838346022978994186),(538,1558296054712647754),(539,1558296054712647706),(540,1058448727440834699),(543,1139543212648136782),(544,109412029908202684592807978),(545,1657386792527921200),(550,1974429),(551,58830449360938),(554,2072783),(557,18136064199188913963876374),(558,1058462474557309063),(559,9335137990317962666160),(561,76171182126821593695305775),(563,1135039612953780431),(565,138554639630366),(568,14698373277),(570,12765664863547799822362),(574,29922832695026112912244742),(575,355810211233259542),(576,15772360911),(583,10551929453568162258970),(584,227),(587,202317723639856),(588,203417369485362),(589,1085466478256726062),(591,842260551895662620),(592,17594266599438),(614,1058466322848104590),(615,1085495067505139758),(627,517972787932479526),(633,140212951718164885283699897911573632737298),(634,17614299331203142851646336048474349597),(635,1080994218401956027),(636,940910601039015841510602686524),(637,1135037413930541228),(638,1085454381278830623),(642,121509457936414),(643,32989308665882),(644,11878760480),(645,623965305704486132838482395168),(646,1139543208419901470),(648,120960776306895),(653,517972787999858726),(654,26391433527334),(656,34760565381070958293868591),(658,24832065637),(660,103371201285271682865094678),(665,1974492),(666,112443752373284640605503538),(667,416),(671,34155843964615892427595790),(675,14698094737),(678,463901001343385614),(679,247603725516224686323537100806),(682,17044175241230),(685,132505983983792),(689,4169428079254035374094),(692,8855279415932480438384),(693,2213820975621899239441),(695,37782879731918907835105297),(696,752164366870962246),(697,1625818158386462726),(698,7600707124545580163098),(701,14315123789751604543522),(703,1062963870932803631),(705,3449143),(706,355810761995714591),(707,3514655),(708,3547451),(709,856730678146176996341057290266),(711,463901001410535438),(713,13892788369),(714,14161445043),(715,1049437680767467574),(718,113809185431598),(721,932332544376094766),(722,3547423),(723,842268248410013742),(724,981814407728455702),(726,3187043),(728,132505111175214),(729,3186987),(730,86443509224154210391818271),(731,1058470170803527726),(733,34155844108738227463258143),(734,166029410197518),(735,1657386792527724591),(736,2213875027614258954266),(737,517973337956999210),(738,13651644576718465384498),(739,3547439),(740,2271877479334687806636249575604240),(741,8634004031248475471914),(745,3547447),(747,132506721845393),(749,14698537165),(750,13577366650333239574575),(751,442396),(752,810742502202261534),(754,86871888756769),(755,1058448726903808046),(756,3547457),(757,3318099),(758,1085480765128712223),(759,80273610948710),(760,891425031278863905493223014470),(761,2028377149487147582856308617043978),(762,139102113734801),(763,12212194965348715659298),(764,103367400792108542871592982),(765,48384350666774),(766,413),(767,84122371326006),(768,3514703),(769,1062978719843835950),(770,792727002435403815),(772,927828390495969310),(773,16980476117),(774,9335133450979777060892),(775,139104395919567),(776,3514711),(778,175925887369248),(779,3416411),(780,3514715),(781,428),(782,1080944184179867760),(783,1441214007192444960),(784,1053922586415644778),(786,15839617194),(787,3481959),(788,936862535234707471),(793,9298240006267967348906),(794,3481963),(797,132497996480536),(798,139095066214416),(799,130869909538296972857040910),(802,563012083009585200),(803,1612416773058781222),(804,767585086066012977770044579862),(805,3416435),(806,3449203),(809,156547669236452464418905822690118446866454),(813,3449191),(817,247605539200129040543652315146),(820,93469830922286),(821,37783101309053563100700689),(822,93468018917422),(823,8670987639222432776239),(824,70730204160225929273098286),(825,102814673100846),(826,87421443170350),(830,792727003308638254),(834,11806479219253095694365),(836,71032730812578761746235438),(840,716152614697680912),(845,684627416971264024),(849,113813010653230),(852,815238953527533614),(856,87421241925678),(859,846779545893888046),(860,16175005841),(864,9298244509318241820880),(866,8080516174183534911534),(869,87421510311982),(870,8633918497493259206703),(873,132507057750193),(874,87421510361134),(878,1058449279075696686),(885,1058448728715903022),(887,113810125045806),(890,80273610948662),(893,927821796849270862),(895,1058448728581586990),(897,132506990543049),(898,517964540790104090),(900,129207784521837),(902,716157013416009774),(905,842267148361449518),(906,9298001285247925452954),(910,1058448726299820078),(911,12618500774807896514642),(913,63779392733266),(942,9297870661063897899023),(946,927827290380050463),(958,1080950781651591198),(960,8855364983772758269967),(964,916146359275120907338318757918),(972,1612416773058781282),(980,93469629595694),(992,8634058125027780444298),(994,68722698223645),(997,86868264411159),(1008,11142297321521979711530),(1011,1085481319381712967),(1012,113810125037703),(1015,113812742217870),(1020,1139543212648317130),(1022,16175005903),(1023,8855148803290573307934),(1026,424),(1032,1134987379708313724),(1037,129207784546474),(1038,711647911263723535),(1039,108816532138533191453835302),(1040,3481903),(1049,3416445),(1051,113812004135051),(1052,842260551895662682),(1054,1139543212648104124),(1057,102815008759955),(1058,119856968712247),(1060,132505044304014),(1061,981886976972283931),(1064,981870490875019297),(1065,86441553801710807428620317),(1072,1139544860908806301),(1073,8633787858466026315806),(1079,8634058125027579117706),(1080,8634062630277010899082),(1081,119852807610407),(1082,9298244509318241452204),(1085,960732748074450555184060088354),(1088,203417369329699),(1089,114363102060679),(1091,11437373171306787553299),(1094,13208332681418425950255),(1096,129207784136843),(1098,1139543212648317098),(1100,196819494387753),(1101,1053962723153666195),(1102,139100838338653),(1109,3416427),(1110,128650578780214),(1113,1837530227665338408),(1114,132505916866767),(1115,1139543211574493391),(1117,131951059410991),(1120,927828394320977935),(1124,114912857038895),(1130,1914056233065988110),(1134,104576695564619044209549341),(1135,87421510361227),(1136,1769677),(1137,86871888822305),(1141,72846451538343741617324062),(1143,932332544376094855),(1147,16175038609),(1150,648548036309671951),(1157,13356005721448725102666),(1169,132505044336775),(1171,109412078436487),(1173,15906570445),(1174,14315231909132372639788),(1181,10551893412126692425745),(1182,113810125045905),(1195,9298240006267967594703),(1196,9298240006267967471818),(1198,16617195862012337906097615151594356742),(1208,10604445719),(1211,856730677555827116400691798094),(1216,132506990485703),(1217,1139543212648112304),(1220,130305953980587),(1221,168229171781655),(1222,1085496717980950733),(1226,102815746965650),(1228,14497161361),(1231,8634067138824843673804),(1235,12618090908207934595091),(1238,1441220604195110944),(1239,139102986395829),(1240,103366643843242),(1242,13651153627726985224245),(1244,62126433886240),(1248,121510733422799),(1251,9298244509318241714379),(1255,132506722099376),(1265,14315123789751940145186),(1269,14905419600110645796898),(1271,102816485294234),(1272,98967590600758),(1275,1085481322938507406),(1276,102815008792718),(1277,842260551895662646),(1278,8670987648019868237962),(1283,1134993977985441822),(1284,16443138194),(1288,1135011021960085660),(1289,98416425255046),(1297,1058470171944542378),(1301,11031603344631304355874),(1305,1135039612953428137),(1308,986404327542382734),(1309,1139531115805270173),(1311,10201784459),(1329,1139539913509134509),(1336,1135026967362044060),(1339,9335151511563211866284),(1348,8892141388778314014750),(1350,139104060137653),(1355,1058466322915647630),(1356,1139544862318485692),(1362,1085482419764977679),(1367,927828388281180175),(1374,981899631557959818),(1376,1135020364117237831),(1377,70730204160226477888061574),(1378,123323641973908741550309414),(1384,247606446115881703097323814922),(1385,139104060399804),(1388,59485224696296469153607600217912557602),(1389,14020088508102268911645),(1398,1139513522210095258),(1399,79167991635984),(1400,810742502202212376),(1401,1053941280395296874),(1405,113254932537383),(1406,83566574952471),(1407,1053944571010342955),(1410,10200801303),(1412,98967590600806),(1413,1085495067438088337),(1422,1711436585126035516),(1428,747805852612901954708832616486),(1442,13490135185),(1449,936862535503691847),(1455,10201726992),(1456,711652309847171095),(1460,8855419025868774957083),(1464,119852807479319),(1471,1080962878159519856),(1472,9298244509318241558704),(1474,936862535504150543),(1477,108203104088588605979025455),(1482,9298240005716868702286),(1493,131948911910951),(1494,1360149213027319846),(1501,76171219020328988810018988),(1502,85771570913305),(1504,8892384605701469175984),(1505,6604650535400697315462),(1525,8634058125023820988487),(1532,12765664862997775466522)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ec168888702d9 0x1edc3d582ed039a 0x126409480f50e16 0x1a40548043051a) (w 0x174c2c4864d0046 0x5403383bb0b8e 0xdd200ac0210056 0x1792011c3d704ee)) (q (w 0x540ed402b86c6 0x1a644c81d88087 0xcc2039c32703a5 0x5439982eb0522) (w 0x9b414e84f48123 0xc41988507043e 0x12f405ec12305d6 0x1aec3a2873d0e66))) (q (q (w 0x54028801500b6 0x129a06ac015006a 0xd8419784bf0a02 0x19fc351859d0fde) (w 0xb4c32d88ab04de 0x1d0424683bb0a6e 0x1d0c010805b0d76 0x5406a87330e8a)) (q (w 0x3d6561886e81df 0x17606a805d01dd 0xa1c2fb40d5828a 0x131416784db06de) (w 0x9a077c1f90b86 0x4cc51980ef03e6 0xbb42b781e304b6 0x1d242c488ab135a)))) (q (q (q (w 0x19c29b806f0bc6 0xdc45685fd0462 0x1d0c39e86f30e66 0x19fc01080150e82) (w 0x5402e839d012a 0x9e00a805101aa 0x9a028c3c9070d 0xa0a013c015006a)) (q (w 0xbac4dc405d876e 0x82037c05b0d76 0x1aec01a84bd0122 0x153a048c01500b6) (w 0x20403d80ed0582 0x8bc22d825d04be 0x1a740488aff0b82 0x48c2b5867f0b26))) (q (q (w 0x1b5c02d86bb05d6 0x1ccc379873d006a 0x14d2048c027002a 0x1ec10182930caa) (w 0xa8407240958102 0xe741e3843e81ab 0x3b64e383b081cb 0x13ca077c0150e65)) (q (w 0xd845fc82cb026a 0xba402080990cde 0x186c198861905ce 0x1d143a0873b04c6) (w 0x24407780150e7a 0x266248802701ce 0x71c1b08a3b0e75 0xb4c28e844f0d76))))) (q (q (q (q (w 0x118c57f874304c6 0x24400a8745115a 0x840778099004e 0x1ccc0378744804f) (w 0xdc3fe406f802a 0x9e0108027002a 0x9e01380150069 0x1a2048c097030d)) (q (w 0x48c1758627091a 0x1d0435d8805017a 0x1bcc39e86d700b6 0x543a280150e66) (w 0x151c58240698086 0x10409180cd0aea 0x1b5c02d87370d76 0x9c00a87330de6))) (q (q (w 0x543a08069085e 0x2f411385fe80d3 0xbac1ae867f007e 0x1cdc39d884b0d76) (w 0x1cf436b874500b6 0x1a401380150e66 0x2d14282838c807f 0x1bc021803e80d3)) (q (w 0x26641cd8484807f 0x10a41cd840c80df 0xfa037c06f084a 0xc9201fc015006a) (w 0x25e1f3826b084a 0x78c14e893b0b91 0xcc428385a5043e 0x48c17580670062)))) (q (q (q (w 0x1bcc39e87370d76 0x13fc01380150e66 0xc601f8363007e 0x1cdc35d81230065) (w 0xd8c01380150e66 0x1a72013c031007e 0x1ccc02d86bb0316 0x9c03385a5002a)) (q (w 0xd400a86d70082 0x17e43554027802a 0x14a2018c6a10d4a 0x9a020c61b0c22) (w 0x113401f40278086 0x98435c867e8087 0xdc35d82eb0662 0xfc00a8733006a))) (q (q (w 0x139a00ac0270086 0x9e3d887b71582 0xb1c00ac0150041 0x10e21e82a8807f) (w 0x541bc84910b6d 0x5402189948133 0xd7c06f805e8087 0x21c2021c0150086)) (q (w 0x27bc17186730b2a 0x4dc376405f802a 0x33614a8014817b 0x52073c3010029) (w 0x56400a40ef8422 0x43e0ab80148207 0x5208bc14b0029 0x54400a411982aa)))))) (q (q (q (q (q (w 0x48e09f8014823f 0x52093c14d0029 0xb7c00a412985b6 0x4be17080148257) (w 0x52099c2dd0029 0xb8c00a4135860a 0x4fe01f82068273 0x520a0c3030029)) (q (w 0x210c00a414585ae 0x53641c80148297 0x520a7c9af0029 0x27e400a415193f6) (w 0x55e1af801482ab 0x520acc6730029 0xfc4c541698d12 0x62e2d3801482e7))) (q (q (w 0x198a0c6ca8d0029 0xfc5684191807e 0x66e01f8b288333 0x520cecaed0029) (w 0x1b1400a41a38d6e 0x71e01f828a8357 0x520e8c49f0029 0x15a400a41d38e2a)) (q (w 0x766366801483ab 0x520f1c9b10029 0x1bac00a41f58dba 0x7ee105801483f3) (w 0x520b1c1630029 0x28400a41fd8c06 0x80621c80148143 0x52103c4f70029)))) (q (q (q (w 0x1bfc00a420b94c6 0x84e20580148423 0x5210bc9950029 0x58400a420d841a) (w 0x86e238801482c3 0x5210fc8610029 0xc2400a409b8136 0x8be2f38014844b)) (q (w 0x5202ac0550029 0x1c4c00a423793de 0x4f601f813c847b 0x5205bc0b70029) (w 0x1c7400a4247906e 0x7ae0f5801484a7 0xfca00ac2150029 0xfc19e4215807e))) (q (q (w 0xfe01f809484b3 0x19fa04ac669000d 0x14aa132c74504ca 0x3e406380c9115a) (w 0x8dc0c58094818f 0xae403686048317 0x174c2d2810106b6 0x9b62f4861484cf)) (q (w 0x111c06083ab099d 0x37c24d800d012a 0x85c02f82370272 0x10640d54095816e) (w 0x3741c8899e8183 0x9d425d845f0a2e 0x376099819d001a 0x1bd419a8571011d))))) (q (q (q (q (w 0x123c3e587430e6e 0x19c2d285750286 0x9c65048a76811f 0x9ce3a081370e91) (w 0x1d0439d84410e6d 0xa1e44881688507 0x9c60ab82710251 0x2dc2145c2210c29)) (q (w 0x186c0a1861917f2 0x5640b4428d803a 0x18ac2f84169850e 0x172a148c25502fa) (w 0x12440b44293972a 0xa561ad801c82d3 0xeca14bc2810265 0x3b624680ed0f32))) (q (q (w 0x3600681410345 0x26c338892701e9 0x8bc13e41418146 0x89c37d41a38282) (w 0x47c08e81d1029a 0x68c0c34227824e 0xb407a41a38146 0x26c2d181eb0ce2)) (q (w 0x120a051c1690146 0xca2117c4450706 0x1b9a13ec1e71776 0x1e3a05ec6e5017a) (w 0x1e443c68795026e 0x1b6c22086de853f 0x1852151c6e50dce 0x16c35d874905f2)))) (q (q (q (w 0x2dc409285de854b 0x74250817906b6 0x1cda092c61b0b0e 0x1d0c35d874911ba) (w 0x1d12154c73b00b6 0x1ba2139c74304e6 0x4dc34540bd817a 0x151c3ae868f0d1a)) (q (w 0x5e40a1893b15fa 0xa4c05e861b0b0e 0xa0c3a1413784e6 0x51c2fa827e8507) (w 0x84612986690422 0x19b4437802f0f51 0x11b410f402f8136 0x55c094815b01b6))) (q (q (w 0x16c0a380f481b7 0x4740bc848f00da 0xa9202dc01d0136 0x10f436940f5862e) (w 0x3bc0d584d103fa 0x50c2a38970828f 0xa920abc01d0aea 0x19c0a185e90202)) (q (w 0x25c40b282a882b7 0x161c2ba8143091e 0x6ae00e861b0c32 0x122210fcbeb0839) (w 0x1ec2057c0af0686 0xac1e941318262 0xd4c36d402b8046 0x10c11242538dca))))))) (q (q (q (q (q (q (w 0x3bc0fc84d103fa 0x1cc22b851084ff 0x7412885b480e7 0x8bc22b82730526) (w 0x18442c3842d0a8e 0x56443883db0c36 0x124413f805f03e6 0x107c38f801c84a3)) (q (w 0x71c56d87aa8567 0x30c0298ac1066a 0x5ec00e8405083a 0x10bc1288afd0286) (w 0x192c44085871066 0xa4c13984490a6e 0x8bc02f81f308ae 0x184443883db0566))) (q (q (w 0x124413f81590c36 0x8bc22b80bd015a 0x17c1ed81f30566 0x186c30880ad10e2) (w 0xda40ac849104fe 0x2f40f0827280bf 0x1cc02f811d03e6 0x5ee04c85db03de)) (q (w 0x96c0ad8a0704d9 0x7bc039817b0cfa 0x26400e85db00ce 0x17c0878117023a) (w 0x10f40f7848480e7 0x26607784d11036 0x81c4c482af1255 0x56c569813682b7)))) (q (q (q (w 0x26408e81f3028a 0x4de248805f00e6 0x26402a80c104e1 0x30609b849100be) (w 0x64209bc11d02ad 0x242c15d8269009e 0x1ad443182bd0f8a 0x1b9c05e86e90dda)) (q (w 0x4dc37086e50dae 0x26429b88ab0182 0x17c08b849100e6 0x119c1b888b6809f) (w 0x96c25780a080e7 0x189c43187c5094e 0x143437686b50c12 0x1cc04788050dca))) (q (q (w 0x13c05b8147003a 0x47408b810f0206 0x120a027c49100be 0x7d402fc3ab0aba) (w 0x17c06d407383d6 0x7bc27880730422 0x7f40b4822506fa 0x124407784d11036)) (q (w 0x107c193851080bf 0xcbc0dc83b90472 0x1ce00e886f0f82 0x1ffc3c482e5052d) (w 0x1cc036859d024a 0x184429b864b003a 0x26c027805f0c36 0x404036821e811f))))) (q (q (q (q (w 0x2f413983e5024a 0x26c30d8611053e 0x4943c44099803a 0x4e40c5828100da) (w 0x23c00e809903e6 0x13c02f85370c96 0x4cc0328a76811f 0x594429868680cb)) (q (w 0x2da4018860d04de 0xb9409a82bf0662 0x740d5810100ca 0x22ac0f982830546) (w 0x186c30885870a6e 0x154047804f00be 0x5d413385a880cb 0xcc40d5812504b6))) (q (q (w 0xa04172801d0f12 0x19c03281390256 0x13c02f85370c96 0x4c43d54065811e) (w 0x2f614f82930bf2 0xa04172850904cd 0x7cc03381390256 0x185c1548101017a)) (q (w 0x19400e861b0c22 0x13c02f8537011e 0x17c047806504a6 0x22743914065809e) (w 0x218c1f2843702be 0x16c37286df0efa 0x26c039859d003a 0x18442c385370c2e)))) (q (q (q (w 0x474027805f0c36 0x6ac059407380ca 0x185c039808f803a 0x474027805f0a6e) (w 0x6643ff407380ca 0xaf4142859d06da 0x1b7c3c4802f17f2 0x16c0f986d70dce)) (q (w 0x185c00e85250132 0x186c2c385370c96 0x474039808f023a 0x17c29b861700ca) (w 0x150c01d402f809e 0xf4401dc1ef0a8a 0x1b0202fc02f00b7 0xf2429981c902e2))) (q (q (w 0x196017805f009e 0xf2403284810911 0xaac2094065805e 0x1414083f50266) (w 0x2940d281ed0a82 0x79c05b80a11466 0x14dc30b82a907ae 0x5a409281ab02ea)) (q (w 0x13c017805f00ca 0x1c29d854880e7 0x9a003c2750a26 0x1124099816d0836) (w 0x684140828f0386 0x7b412b80730022 0x1b40038a33014a 0x494154804502ea)))))) (q (q (q (q (q (w 0x20cc30b80b70356 0x149400e80670bd2 0x5a429b864b00be 0xf5c0f3804f00ca) (w 0x1f1410a4007805e 0x25dc3ae85b50752 0x1464153825b04ee 0x1c24184fb0e06)) (q (w 0x161c29b8617016e 0x2014313861b0c22 0x6ac0ba8041083e 0x740b48253024a) (w 0x194027802f00be 0x5a412981ab023a 0x1e027805f00ca 0x82008c1f30255))) (q (q (w 0x8940574007800e 0x12144e081df08a6 0x238a013c3690912 0x9e10d8027085a) (w 0x442017c205000d 0x38c03c86450622 0x12241db803d00e2 0x5a401584850892)) (q (w 0x1c2488027005e 0x10403b85fa8057 0x107c21681ef12e2 0x2a4248802b004e) (w 0x1872003c021000e 0x1a4437d85ef0ac6 0x61444d806d013a 0x158a013c11906a2)))) (q (q (q (w 0x1bec2f7861d00da 0x19d436581850d22 0xd8c05f402b8296 0xac35481b1035e) (w 0x1bbc36a801d0296 0x1c3658185013a 0xe40218a10805f 0x28c0fd81f903ea)) (q (w 0x1c24884d10c4a 0x68c143403981de 0x1c24880390232 0x10e37780068073) (w 0x1c00e8349004d 0xafc10740458072 0x4cc172804f8c2a 0x10140ed80df00a6))) (q (q (w 0x17a436a815910e2 0x28fc048405f80ce 0x10c022805e80cb 0x9f202fc0070072) (w 0x37412788750a8a 0x101406f8a3907e2 0x19443880b7012a 0x10c01c8007008a)) (q (w 0xc202fc05f008b 0x624032c0eb057e 0x8f4141809d00e7 0x184400e821703e6) (w 0x17c40286350c36 0x1de00380390086 0xb9401882bf04c9 0x18440c4821301d6))))) (q (q (q (q (w 0x13c14140798c36 0x4e409981f305ca 0x201431a80670bd2 0xa0402b85c4809f) (w 0x14c03c806d009e 0x186c30086d500ee 0x17c01583bb0c9a 0x1c00e80430072)) (q (w 0xc2c095402b8042 0xf4436581b3047a 0x1134216814b0e1a 0x186c3088072809f) (w 0x34066819c80a7 0x8c405c83b70b62 0xe430d86010076 0x1ab415a851a801b))) (q (q (w 0xafc25780310d56 0x4e4099824f1702 0x28ca01dc61b0c22 0xec06682fd0936) (w 0x76c029806d001a 0x17c021801d00ee 0x2dc01c804f0042 0x1a82006c0070056)) (q (w 0x4640a0402b857e 0xee0068039000e 0x19d422487050299 0x10e08e842d090a) (w 0x186c3088065030d 0x47430d8619016a 0xe401d80430232 0x13e003801d001a)))) (q (q (q (w 0x2bc434d825b03ad 0xb9407382bf0c2a 0x14e03385e904e2 0x14c11e809d009d) (w 0x2d4093811f00aa 0x46408e861b0c32 0x3401c803b0086 0x8b2027c007003a)) (q (w 0x14e3828bf906ce 0x186c30c802b108a 0xac02d804e8057 0x47400e80b50086) (w 0xec30d86190246 0x1c01c800d0232 0x2b40a0400d8042 0x9a01dc039000e))) (q (q (w 0x1c00e8119008a 0x42013c03b0072 0x13e4149804585ca 0xedc22480bb0172) (w 0x10420f8489090a 0x198430d8601003a 0x1b401080eb0bfa 0x1c0178183030a)) (q (w 0xe4013803b001a 0x3ac17f84848073 0xe1438286b10892 0x47400e804310a2) (w 0xe4010803b8246 0x9c30d8611001a 0xbc1c24039800e 0x8422680230076)))))))) (q (q (q (q (q (q (q (w 0x9c30d86110072 0x50a003c007001a 0x186c2c381790026 0x4e1728614801b) (w 0x2eb412487e107f1 0x9640bc402384c6 0x1f8431e40278942 0xafc008800704c6)) (q (w 0x1f41d689b905ca 0x98c24b88051042 0xbe00385fd0c82 0xf7c25289a7007d) (w 0x98c2fe864102ba 0xe64028821175a 0x6b40df80fb0109 0x20845d680390456))) (q (q (w 0x1ec4dc82a1100a 0x98c24b80670032 0x77400885fd0c82 0x82c39d89f1003a) (w 0xbc3a08737099a 0x12442c2801900da 0x18442c380670a96 0x1f429b864b0c36)) (q (w 0x26e417288051042 0x17f43208263092e 0x28ac0cd4039800e 0xaf4021c2210077) (w 0x1b9436b81cd0fc2 0x208403e84bd0072 0x125c4dc82a1100a 0x1c2fe864104c6)))) (q (q (q (w 0x7cc06582d48073 0x4b409581430e76 0x22b43a1803f018e 0x19c2a58019005e) (w 0x208403e85370c96 0x26e415082e5100a 0x17f43208263092e 0x1f82017c039000e)) (q (w 0x1b9436b80398022 0x26e413182e5005e 0xbe00388051042 0xfe1118a2b0279) (w 0x27ac027c1f10661 0x404042812d0576 0x1e445bf801d03ba 0x1e0404084cd0416))) (q (q (w 0x161c410802700da 0x1c3c248861b100a 0x1eb43a286e90f3e 0x12f401780071756) (w 0x189c082808880ab 0x14dc402864b1042 0x1eb402a80d30f66 0xbc387879f0e8a)) (q (w 0x6b2017c0070a96 0xbdc02ac78d036e 0xad43d889570286 0x26e428e87e10046) (w 0x14fc04082bb057a 0x17f43208263092e 0x8e402882100fa 0x12444dc82e50022))))) (q (q (q (q (w 0x15e13182a48023 0x462fe85e30022 0x11c02dc5b3027d 0x92c17b82f30af6) (w 0x98c4dc82bd175a 0x1b9436b86ed039a 0x208400886d10dc2 0x1ec2008c4bd100a)) (q (w 0xe402fc7ab01aa 0x98c4dc807d05ca 0x201441085fd0c82 0x1b402e8aae8073) (w 0x1774485824509ce 0x22b413987430a7e 0x1bcc39e87410e92 0x190429b88ab0072))) (q (q (w 0x2e1436d40398bfa 0xe7c125836100bb 0x98c485832f076e 0x73443184e70bba) (w 0x1b9436b86e70dda 0x22ac32088210072 0x4429b85fd100a 0xcc417b819a8023)) (q (w 0x42c10185b913d6 0x1e444ac836102fe 0x20403d89570786 0x12f4013806d0f02) (w 0x1c3c1d6868f0f76 0x2014410879f0dd2 0x1ecc08280d08073 0xaec01c806581a6)))) (q (q (q (w 0x20142c388210c4e 0x1d143d68bab0c36 0xbc008870f0f3e 0x4e2008c0070922) (w 0x8a4363402f83e6 0x1ce00381cd15de 0xae45d68281005d 0x4040c7819500e6)) (q (w 0x201441080350152 0xbe00383bb0b06 0x16fc05580690cf1 0xaf40238697007e) (w 0xaec5d6824b057e 0x1b8437281cd04c6 0xd425e802f0da2 0x20842fe864100e2))) (q (q (w 0x38a017c007100a 0xaf4147808101c2 0xaec5d682b90496 0x63c0ca849700e6) (w 0x2a4003810104c6 0x20842fe8641006a 0xfe1dd8583100a 0xcbc30483b70c51)) (q (w 0x1774131890b0496 0x1bb443181cd09ce 0xbc01f86e50dce 0x22ac3208821007a) (w 0x1c29b85fd100a 0x4403880350152 0x146c24a80e08023 0x9c06380ff04be)))))) (q (q (q (q (q (w 0x186c2c384a10b1e 0x67c1dd82bb0c9a 0x91411f863e807b 0x161412d898280e3) (w 0xab4286843f0412 0x46c106816b09d2 0x9ec3b84073800e 0x19ea03bc68d15e6)) (q (w 0x2c26986f90162 0x2e2c27385c3092a 0x21c03a825b00ee 0x1e60e6854d0fc2) (w 0x2e2c08284950111 0x21c03a8077091a 0x73403c819f007a 0x2014313882109fe))) (q (q (w 0x11fa03bc3bb0c9a 0x1a2c13d876f05b2 0x1c1c3cb8b09079e 0x19c2a5806b00ee) (w 0xe240b6892c80ef 0x9342e1844f039e 0x15ca03cc8051042 0x8fc273881f0672)) (q (w 0xac412f825d00f2 0x11fc0438585018a 0x22b43a182310066 0x1dc3798741006e) (w 0x2014313854b09fe 0x1dc035850c80ef 0x44248800700e6 0x161c2de802680d7)))) (q (q (q (w 0x9e40288210c36 0x12e126804b027d 0x7940ff813b1589 0x163c2a680c701fe) (w 0x12a41dd864d0942 0x1ce4028627039a 0x5c26e80490a9d 0x1262a685c3089e)) (q (w 0x160c0e682d90571 0x207a03cc0070776 0x2160e684a903d2 0xeca044c10d0039) (w 0x23e0368007154a 0x124c15e89e3009d 0x80c0b6862f010a 0x208403d808109fe))) (q (q (w 0xa1414784bd004e 0x734402862700f2 0x13e03c81a1000e 0x24630d85870529) (w 0x1d43b7827b0d15 0x2c240488095810e 0x441068007009e 0x273c36d404f8922)) (q (w 0x13441db8361074a 0x153412d81f311d6 0x178425d86e50b1e 0x11428e4099841a) (w 0x17f42f182610c2a 0x23aa022c27b0cf2 0x1144608a89154a 0x2640e6820d0bc2))))) (q (q (q (q (w 0x13c372861b0c02 0x11600384910022 0x16f4013848d00e5 0x222027c8051042) (w 0x1234291868d0fce 0xa3c101862f010a 0x13fc16c80790342 0x1d403688050c4e)) (q (w 0x3840244073800e 0xae4065829d1132 0x139c1a382910286 0x1dac37c848d1716) (w 0x1ec03987710eee 0x7340278081010e 0x160c402862709fe 0x1dfa024c0070776))) (q (q (w 0x12430d858706b6 0x8ec11981e280e7 0x2c241e682790a32 0x1d404a876f0d16) (w 0x1c0248073010e 0x7940fb80f680e7 0x3b204ac58f0a9a 0x1c4028627154a)) (q (w 0x26603686e50dce 0x26404dc6090039 0xd1c4da80950133 0x1bb44318b8b111a) (w 0x1b4437086e50dce 0xeec313864d00e6 0x13fc0038045100a 0x175a022c01100d6)))) (q (q (q (w 0x19fc033863f04b6 0x2abc379873d075a 0x165c1d6867f04f6 0x1bcc27f820d13e2) (w 0x149a039c6d70e7a 0x8740df853102e6 0x17341dd864d0e7a 0x637981cf0002)) (q (w 0x27c4519825b0031 0x22ca00cc73d0de6 0x6c1a381e50276 0x276273851b0496) (w 0xac404e80010031 0x13fc2508179018e 0x161c03387490de6 0x193440288210c36))) (q (q (w 0x1d0c45687410776 0x661e680ec8003 0x2860368aaf11fa 0x189c03987430002) (w 0x1143a086d7100a 0x44248800700d6 0x116189858e8003 0xcbc27e89f70bd9)) (q (w 0x18bc04285230112 0x11403680870406 0x160c15c81a1051e 0x73440283bb0c4e) (w 0xd408084ff000e 0x11600880010152 0x1ae0c781930c75 0x1160008011008a))))))) (q (q (q (q (q (q (w 0x1244106850d08d5 0x254036805080e7 0x139c1a386db0576 0x1cc3738b8b0a42) (w 0x1b940e688050c4e 0xd402286d10dc2 0x13fc00380010152 0x7cc11b40018022)) (q (w 0x1e4140819c8023 0x1aac2578160808b 0x1143d682bf02ba 0x1904000818d09a6) (w 0x8a022c0070bfa 0x73401c40238922 0x8c3d6861b0b0e 0x1244022823703e6))) (q (q (w 0x8e00380010536 0x2eb201cc05b0af5 0x98c4dc82bd0086 0x1b9437481cd0087) (w 0xa6c01186d10dc2 0x1c40288210002 0x12bc2214023897a 0x63429c84d30a92)) (q (w 0x2eb40bf81be808b 0x256417b81f306c2 0x1cec0228749046e 0x2abc47e84cd0786) (w 0x26e429f806d00f6 0x1b5c01b874504c6 0x8c379873d0e82 0x1904000829b0922)))) (q (q (q (w 0x1c40288210bfa 0x1461a3817c8047 0x194a02dc0e70469 0x67c25985bb02fa) (w 0x2e2c1a3849503fe 0x73427388050c4e 0x1cc03d803880e7 0x2eb401e84970442)) (q (w 0x98c4dc807d057a 0x201441085fd0c82 0x1e7c0324039839a 0xa6c0e680390e1e) (w 0xf640286271042 0x26e4172823500bd 0xf438387ad04c6 0x14aa01ec5fd0c82))) (q (q (w 0x38414782b90192 0x98c5d6858f002e 0x218c0e68b8b0966 0x1b8437286e90dce) (w 0x189c410829b007a 0xeec3268583100a 0xd845a984e6807b 0x17744858071076e)) (q (w 0x2abc11a874904e6 0x26e429f82e500da 0x1b5c3a288ad0e86 0xf4379873d0e82) (w 0x19c32086350046 0x400385fd100a 0xf60e6851c8047 0x15202fc8d51009))))) (q (q (q (q (w 0xbdc3b78177099a 0x72c0e282b500da 0x17c19885850b0e 0xa6c003861b0a3a) (w 0x1b943cb87070002 0x6dc1f640558f62 0xd6c0bc80f9056e 0x17ac0e582430942)) (q (w 0xeec326861b0b0e 0x80c12a837a80cb 0x160c032824d00f6 0x70440283bb1042) (w 0x1544f589e30b5a 0x12f4000829b000e 0x4437287970e0e 0x13a40c640558002))) (q (q (w 0x156011800100aa 0x1e41408013025d 0x17f42f1803d03e6 0x191c0474013800e) (w 0x11f444640659616 0x23c03c832f051e 0x1ec04080010536 0x12f4013825d04be)) (q (w 0x15400988050c4e 0x1922039c0070046 0x278c1018255051e 0x1cc37c876b13d6) (w 0x160c000829b0026 0x9c03d80870776 0x4e00384bd00aa 0xf2013c0f906f5)))) (q (q (q (w 0x1ce00380118022 0x2c41e684c70761 0xae407e801c80f3 0x1e436d807f051e) (w 0x8dc0f9854d00da 0x96c13089e30cf2 0x8c000829b00e6 0x1541dd8583039a)) (q (w 0x4c37086d1000e 0xefc19181628027 0x1ce1d3801c80ab 0x1aec4c680550e6e) (w 0x6dc090804d0e76 0x124400381cf037e 0x12c3a0873d0de6 0x12f42508179018a))) (q (q (w 0x2014410861b0b0e 0x90c032404b800e 0x19fc2d9804b155e 0xeb44f589e304ba) (w 0x414d80f504b6 0x1b5c39e86f30046 0x4c3a088050c4e 0x2604201404b800e)) (q (w 0x92441e806d155e 0x2a640f9825b0a7a 0x39c44a84e907ba 0x4c40288210096) (w 0x8c0008491000e 0x7fc0e285f28027 0x17c12584a103ee 0x1dfa025c8051042)))))) (q (q (q (q (q (w 0xbdc0d68203134e 0xecc1978331057a 0x1d43b7868b079a 0x1c025806d010e) (w 0x1c1c30d86110536 0x80a02ac7b10f2e 0x27ac0488243004e 0x414d805500cb)) (q (w 0x1c1dd85830046 0x1eac37287970e0e 0x105c11840558026 0x1a2c1e6807f829e) (w 0x1b404380750ede 0x1e5c383829b0096 0x1b943d5805500ca 0x414d87070f2e))) (q (q (w 0x4c1dd85830046 0xa2c09f404b800e 0x16e43188085091a 0x9c040810b0276) (w 0x11c0cf81cd09fe 0x1b9c04c84e6808f 0x178c01e858f008e 0x160c40286270bfa)) (q (w 0x1c02581cd0776 0x21d202ac0230026 0x97423e84a9095e 0x13c040807b04be) (w 0x13fc14d81bb004e 0xeec2c188050c4e 0x2b62013c25b039a 0x1b84431825f04ba)))) (q (q (q (w 0xa6c02a80270da2 0x189c01184ff0002 0x12c0e68013100a 0x11c2864027800e) (w 0x178c01e858f0376 0x160c40286270bfa 0x156c11840478776 0x14340a7804f010e)) (q (w 0x96c27f81bb000e 0x40258027008e 0x9e00380130046 0x7fc0fb80c7037d) (w 0x208402f824b0942 0x11e1dd864d100a 0x1b5c40286270141 0x9740df404b8e86))) (q (q (w 0x1bcc27f829b013a 0x11c06382b10e7a 0xa6c02584a102f2 0x2014410861b0b0e) (w 0x1d0439e83bb0c9a 0x12e3a188ad0dae 0xcbc262807109cd 0xf341d883b306c2)) (q (w 0x11c0368aaf11fa 0x201431a80670536 0x22b436b87410e7a 0x6c25640478e86) (w 0x31c1588113037e 0x186c2c384a102f2 0xeec32688050c4e 0x90400584ac8037))))) (q (q (q (q (w 0x9744f5801b0486 0x1d0c025854b008e 0x1cf43a086d7115a 0x201431380270de6) (w 0xa6c00380230026 0x4437240138002 0x1c008806a8037 0x4c01a80070036)) (q (w 0xc4c009401b8002 0xbc009401b8036 0xfc3d640238036 0x4c00d80230dca) (w 0x4c00880348037 0xc4c00d80070002 0x18cc0f140018026 0x408e81e08023))) (q (q (w 0x1b7c5fc801c8027 0x4742688a2306c2 0x19e200dc4910002 0x96c130806d00f2) (w 0x6c0f9803d0a9a 0x1ca00dc6e5000e 0x15340f984d106c2 0x186400d86db0922)) (q (w 0x4c00386e50c36 0x9e144841c8047 0x1824013835516c1 0x207400e86db0dca) (w 0x160c00d86db0046 0xeec30886190c4e 0x1c009861b100a 0xec41b0828c8037)))) (q (q (q (w 0xf340bc806d152e 0x186c39b867f0b0e 0x1cf436b8033075a 0x474003801b0de6) (w 0xbdc01d401b8002 0xaec30f8263057a 0x1b9437686e9039a 0x12f400986d10dc2)) (q (w 0x201441085fd0bc6 0x1d12011c0070036 0x17f42f1802300ae 0x17a00dc0070036) (w 0x26041d9802380da 0x103c12d8181065a 0xf7421e838f0702 0x7cc0a285650ac2))) (q (q (w 0x225427480150ff2 0x143200ac491000e 0xaec02186e9041a 0x1b4425e88051042) (w 0x4c37281cd0dc2 0x4e00d8491000e 0x3cc08985d50589 0x27c40ee801d01f6)) (q (w 0x98c4dc82a1008a 0x19040bc820b00f6 0x17f40a1800d0b0e 0x1bcc08e84910c36) (w 0x1d1400380370dae 0x4c000801b002a 0x139c258817c8027 0x14425440159716))))))))) (q (q (q (q (q (q (w 0x189c38780d3111a 0x139a00dc1cd100a 0x1dc437c8b8b00a2 0x161c247877e804f) (w 0x124017c11d0c36 0xe201dc0010026 0xbc01d801b0576 0xcc0a1817900f6)) (q (w 0x186c2c38001023a 0x252017c0070026 0x19344da86e10da2 0x73427383470776) (w 0xe640286271716 0xe403688490135 0xcbc376886309fe 0x1b940e686e709ce))) (q (q (w 0xe841db805c8073 0x242c2ee858f06c2 0xcbc01c86e904c6 0x218c37681cd09ce) (w 0x190401786e50dce 0x4c40286350bfa 0x2c273402f800e 0xf3403f80768017)) (q (w 0xf3433d40398d1a 0xcbc1a383b302fa 0x189c01c8b8b09ce 0x9a01cc1cd100a) (w 0x73400a4027839a 0x1e6c15d8042802b 0xe400d807d002a 0x1ec31e81cd004e)))) (q (q (q (w 0xcc0bc80f100da 0x171c08e8143059a 0xeec32d80670b4a 0x7a40304015800e) (w 0x196c5c5864d002e 0xaec00581f70776 0x98c04a400b839a 0x171c15d800b0496)) (q (w 0x196c5c5834700ce 0x2e0e684e70776 0x1b4437086e710c6 0xbc2a580150dca) (w 0x5600980070002 0x26e40b982a10a69 0x1d1200bc3bb0c9a 0xdc45680170c1e))) (q (q (w 0x19542e780330e6e 0x19340a180c70406 0x408e81790776 0x4c00380670b4a) (w 0x152c00a86d70de6 0x226415081f0802f 0x9cc4dc8263048a 0x196c03385c70e8a)) (q (w 0x1cf437988ad0776 0xeec32d80190e82 0x5c03687430e82 0x5e4063867f0e6e) (w 0x50c1668033001a 0x169432680150dae 0x4c08e80670776 0x10d2006c0070002))))) (q (q (q (q (w 0x108c4ae82ef0716 0x8a43b24013866e 0x4042aa88c1010e 0x1c00680a9006a) (w 0x1792000c001023a 0x560a488e30b26 0x1792000c00d0002 0xd200bc8e300d2)) (q (w 0x1c00b8229072a 0x5400086e5001a 0x113400b4015801a 0x6000800d002a) (w 0x29a006c1a7042d 0x560c28183004a 0x47c0a882bf0d35 0x29c5e14017824e))) (q (q (w 0x7cc0114019800e 0x86200dc12b0426 0x76410b82990376 0x1abc34286948047) (w 0x32013c2bf0d66 0x6a006c0010402 0x211439d401b82be 0xce50981d8805f)) (q (w 0x2a01cc0d703b1 0x1ab43558699091a 0x16410b400b8d4e 0xf604681848077) (w 0x1dda01dc03b0045 0x1bc00a403f8a16 0x10e0008153000e 0x112447b826300c5)))) (q (q (q (w 0x4340268012808b 0x10841f28705086a 0x104439803115f6 0x16f41268525008a) (w 0x184430c85c70c9a 0x186c03383bb0c02 0x3ac00e80c300be 0x284c036813903e6)) (q (w 0x10c0038183030a 0x4e0008201001a 0x12440b782ad1175 0xca2022c0070063) (w 0x1c2458e40478116 0x22ec02384490702 0x1244020816f083e 0x36407585fd0cc2))) (q (q (w 0x74c003803f019e 0x4e417281f3008a 0x29c00c81890426 0x34100801d0026) (w 0x4e0218001000e 0x1c1008229014d 0x4e009800102aa 0x284200cc8bb0035)) (q (w 0x78c265801109da 0x6201fc2370272 0x449e800701ca 0x59c26380288033) (w 0x232445d825b0afe 0x124401f801b000e 0x449e80070032 0x4c0418013001a)))))) (q (q (q (q (q (w 0x22ec01382a48027 0x42401d81888033 0x6e00380130002 0x400480390305) (w 0x4e009801b000e 0x6e0b7826116bd 0xf40018015000d 0x6200ac0010026)) (q (w 0x131c03385e90c16 0xb444183b50792 0x27c477808308ba 0x140038217002a) (w 0x8c0008013007a 0x4c0028003000e 0x41c006803a8007 0x40c2814b0306))) (q (q (w 0xe0018005800e 0x153435581970d8d 0x1403680070452 0x284c09c81f3006a) (w 0x60c0c2802511be 0x29a002c0010006 0x61401280070402 0x3600080050306)) (q (w 0x140418bbd0d55 0xd42a681a70296 0x91c509813903e6 0x1b40c1800d004a) (w 0x1c0008003030a 0x29c004803a8007 0x60c0c28025000e 0x1600180050002)))) (q (q (q (w 0xc00282470065 0x1c0c18185004a 0xc2c09440038002 0x6a40d881a70366) (w 0xc0938123023e 0x2af44ac40058002 0x107c24488e107ae 0x61c00e80eb0082)) (q (w 0x25c2488005011a 0x40018119023e 0x46424889fc8013 0x360008003023e) (w 0x1c00681f30061 0x3600080030232 0x12444fe81f30035 0xc08c811f000e))) (q (q (w 0x72009c0090002 0x18642f48027016a 0x464091861b00ce 0x11443bb4015823a) (w 0x214402984750d7e 0xac01b401b8152 0x541eb8489003a 0x47430d86190036)) (q (w 0x1c04b81230232 0x5600980010006 0x7405a82bf0015 0x4c30d86190a96) (w 0xc08e80010232 0xac00e400b800e 0x2c5af826101ea 0x1c0098119023a))))) (q (q (q (q (w 0xc0918015070a 0x24006400b8002 0x61c00f81148013 0x14538800d820e) (w 0x46421684850012 0x400580030246 0x6e402d80e88013 0x9ac24283d108ca)) (q (w 0x40018123085a 0x1882009c00b0012 0x34093811f044e 0x186c22486190b16) (w 0x474216848514e2 0x2c00181190246 0x2600980090002 0xe1400c400b88aa))) (q (q (w 0x27c03383cb0bd2 0xc0918007000a 0x1600580090002 0x22d42248705005d) (w 0x46408e8481003a 0x2400280010006 0x3d45fc8844800f 0x7430d825b0c32)) (q (w 0xcfc4918bc106c2 0x24c1c2811d002e 0xc09181190016 0x1c00480050002) (w 0x1e2488010800b 0x3c1db866b0c41 0x24c24481d5000e 0x48c08c842d037a)))) (q (w 0x204422881b3034e 0x74408f81b5024e 0x2400287e9029a 0x1080030002) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h28 h31 h32 h55 h59 h61 h80 h95 h96 h97 h112 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have u91 := (R u127 (R u124 (R u123 Z3051 123) 124) 127)
  have good : Claims4 f s2521806 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1043,(R u34 Z2134 34),Z3686⟩,⟨Z317,Z1235,(R u112 Z2472 112),Z3902⟩,⟨Z531,Z1533,Z2872,Z3997⟩,⟨(R (R Z772 u80 80) u111 111),(R Z1900 u97 97),Z3328,(R Z4119 u107 107)⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1081 18),Z2227,Z3765⟩,⟨Z345,(R u28 (R u18 Z1299 18) 28),(R u98 (R u82 Z2587 82) 98),Z3928⟩,⟨Z620,(R u98 Z1735 98),Z2922,(R Z4023 u107 107)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1971,Z3464,Z4146⟩⟩,⟨⟨(R Z191 u66 66),Z1132,(R Z2324 u111 111),Z3826⟩,⟨(R Z405 u80 80),(R u32 (R u28 Z1406 28) 32),(R (R Z2722 u55 55) u61 61),(R Z3950 u107 107)⟩,⟨Z648,(R (R (R Z1793 u97 97) u107 107) u115 115),(R u124 (R u123 Z3099 123) 124),(R (R Z4044 u91 91) u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2040,Z3538,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1190 32),Z2364,Z3873⟩,⟨Z486,(R Z1498 u125 125),Z2768,Z3973⟩,⟨Z679,Z1852,(R (R Z3225 u125 125) u128 128),Z4095⟩,⟨(R u18 Z974 18),Z2070,Z3613,(R u18 Z974 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1051,(R u98 Z2154 98),Z3706⟩,⟨Z328,Z1245,(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3911⟩,⟨(R (R Z562 u91 91) u107 107),Z1546,(R Z2883 u55 55),(R Z4006 u115 115)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1911 34),Z3339,Z4125⟩⟩,⟨⟨(R u65 Z127 65),(R u18 Z1093 18),(R u124 (R u112 Z2266 112) 124),Z3791⟩,⟨Z353,(R u82 Z1323 82),(R (R Z2616 u55 55) u59 59),Z3933⟩,⟨Z628,(R u98 Z1740 98),(R (R Z2935 u59 59) u61 61),(R Z4028 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1984 u55 55),Z3489,Z4152⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1153 u31 31) u55 55),Z2329,Z3832⟩,⟨(R u1 Z421 1),Z1452,(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨Z653,(R u34 Z1811 34),(R (R u124 (R Z3123 u92 92) 124) u128 128),(R Z4049 u91 91)⟩,⟨Z926,(R u112 Z2045 112),Z3546,Z926⟩⟩,⟨⟨Z287,(R u32 Z1197 32),(R u112 Z2369 112),Z3881⟩,⟨(R Z510 u66 66),(R u32 Z1502 32),Z2781,Z3977⟩,⟨Z704,Z1867,(R u63 Z3235 63),Z4104⟩,⟨(R u28 (R u18 Z985 18) 28),Z2080,Z3619,(R u28 (R u18 Z985 18) 28)⟩⟩⟩,⟨⟨⟨Z88,Z1064,(R u98 Z2161 98),Z3722⟩,⟨Z334,Z1254,(R (R (R Z2538 u97 97) u115 115) u121 121),(R Z3915 u121 121)⟩,⟨Z600,(R u32 Z1620 32),Z2901,Z4010⟩,⟨Z782,(R u98 Z1937 98),Z3392,Z4129⟩⟩,⟨⟨Z139,(R u82 Z1107 82),Z2285,Z3800⟩,⟨Z377,(R u28 Z1343 28),Z2653,(R Z3937 u121 121)⟩,⟨Z633,Z1751,Z2972,Z4033⟩,⟨(R u82 Z902 82),(R (R Z2008 u111 111) u119 119),Z3496,(R Z4157 u115 115)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1176 u95 95),Z2339,Z3842⟩,⟨(R u65 Z437 65),(R (R Z1470 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),Z3961⟩,⟨Z658,(R u98 Z1828 98),Z3196,Z4057⟩,⟨Z937,(R u112 Z2052 112),Z3575,Z937⟩⟩,⟨⟨Z306,Z1205,Z2375,Z3885⟩,⟨Z518,Z1510,Z2788,Z3982⟩,⟨(R Z723 u80 80),Z1880,(R u63 (R u32 Z3273 32) 63),Z4109⟩,⟨(R u82 Z1012 82),Z2097,Z3639,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1072,(R Z2193 u59 59),Z3739⟩,⟨Z341,(R (R Z1285 u91 91) u121 121),(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨(R (R Z616 u80 80) u92 92),(R u34 (R u1 Z1666 1) 34),(R (R Z2909 u119 119) u128 128),Z4016⟩,⟨(R u32 Z791 32),(R u98 Z1948 98),Z3451,(R Z4142 u115 115)⟩⟩,⟨⟨Z184,(R u82 Z1119 82),(R Z2300 u61 61),Z3810⟩,⟨Z386,(R (R Z1367 u31 31) u59 59),(R u124 Z2690 124),Z3943⟩,⟨Z643,Z1765,(R u124 Z3004 124),(R (R Z4039 u91 91) u107 107)⟩,⟨(R u82 Z909 82),Z2014,Z3521,(R Z4162 u121 121)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1181 u95 95) u119 119),(R u112 Z2359 112),Z3854⟩,⟨(R u65 Z447 65),(R Z1494 u95 95),Z2757,Z3965⟩,⟨Z664,(R u98 Z1838 98),Z3220,(R Z4062 u121 121)⟩,⟨(R (R Z965 u91 91) u115 115),Z2060,Z3591,(R (R Z965 u91 91) u115 115)⟩⟩,⟨⟨Z310,Z1224,(R u63 Z2398 63),Z3897⟩,⟨Z524,(R u32 Z1516 32),Z2802,Z3993⟩,⟨(R Z748 u31 31),Z1892,Z3321,(R Z4114 u107 107)⟩,⟨Z1032,(R u34 Z2119 34),Z3680,Z1032⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1044,(R u98 Z2145 98),Z3688⟩,⟨Z318,Z1236,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3906⟩,⟨Z532,Z1535,Z2875,Z3998⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1901 u97 97),Z3333,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),(R u18 Z1083 18),(R (R Z2249 u48 48) u60 60),Z3786⟩,⟨Z346,(R u28 (R u18 Z1303 18) 28),Z2598,(R Z3929 u107 107)⟩,⟨Z621,(R u98 Z1736 98),Z2932,Z4024⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1979 u55 55),Z3465,(R Z4147 u121 121)⟩⟩,⟨⟨(R u1 Z195 1),Z1135,(R (R Z2325 u111 111) u125 125),Z3827⟩,⟨Z406,(R u32 (R u28 Z1411 28) 32),(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨Z650,(R (R (R Z1796 u97 97) u107 107) u115 115),(R u124 (R u123 Z3100 123) 124),(R Z4045 u91 91)⟩,⟨Z917,Z2041,Z3540,Z917⟩⟩,⟨⟨Z249,(R u32 Z1191 32),Z2365,Z3874⟩,⟨Z497,(R (R Z1499 u95 95) u125 125),Z2776,Z3974⟩,⟨Z691,Z1854,(R (R Z3226 u125 125) u128 128),(R Z4097 u121 121)⟩,⟨(R u28 (R u18 Z981 18) 28),Z2074,Z3614,(R u28 (R u18 Z981 18) 28)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1053,(R u98 Z2157 98),Z3718⟩,⟨Z329,Z1247,(R (R u112 (R Z2487 u80 80) 112) u128 128),(R Z3912 u115 115)⟩,⟨(R u28 Z568 28),(R Z1552 u96 96),(R Z2884 u55 55),Z4007⟩,⟨Z778,(R u34 Z1916 34),Z3341,Z4126⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1094 18),(R u112 Z2267 112),Z3793⟩,⟨Z362,(R u82 Z1331 82),(R (R Z2619 u55 55) u59 59),(R Z3934 u115 115)⟩,⟨Z630,(R u98 Z1742 98),(R (R Z2938 u59 59) u61 61),Z4029⟩,⟨(R u82 (R u65 Z866 65) 82),Z1988,Z3491,(R Z4153 u115 115)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1154 u31 31) u55 55),Z2335,Z3835⟩,⟨(R u1 Z423 1),Z1455,(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨Z654,(R u34 Z1813 34),Z3177,Z4053⟩,⟨Z934,(R u112 Z2046 112),Z3550,Z934⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1199 32),(R u112 Z2370 112),Z3882⟩,⟨Z512,(R u32 Z1503 32),Z2782,(R Z3978 u121 121)⟩,⟨(R Z719 u80 80),Z1868,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4106⟩,⟨(R u82 Z997 82),Z2083,Z3620,(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1065,Z2166,Z3725⟩,⟨Z335,Z1256,(R u34 (R u18 Z2551 18) 34),Z3917⟩,⟨(R (R Z612 u80 80) u92 92),(R u32 (R u28 Z1623 28) 32),Z2904,(R Z4011 u121 121)⟩,⟨(R u32 Z783 32),(R u98 Z1942 98),Z3397,(R Z4130 u121 121)⟩⟩,⟨⟨(R Z165 u2 2),(R u82 Z1109 82),Z2294,Z3803⟩,⟨Z378,(R u28 Z1344 28),Z2654,Z3939⟩,⟨Z634,Z1752,(R Z2989 u60 60),(R Z4034 u91 91)⟩,⟨(R u82 Z903 82),(R (R Z2009 u111 111) u119 119),Z3498,Z4158⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1177 u95 95) u119 119),(R u112 Z2356 112),Z3847⟩,⟨(R u65 Z440 65),(R (R Z1471 u31 31) u61 61),Z2753,Z3962⟩,⟨Z659,(R u98 Z1829 98),(R Z3199 u61 61),(R Z4059 u115 115)⟩,⟨Z938,(R u112 Z2054 112),Z3579,Z938⟩⟩,⟨⟨Z307,Z1212,Z2380,Z3886⟩,⟨Z519,(R u32 Z1513 32),Z2793,(R Z3983 u91 91)⟩,⟨Z724,Z1881,Z3317,Z4110⟩,⟨Z1023,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3641,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1074,(R Z2195 u59 59),Z3741⟩,⟨Z342,Z1288,(R u98 (R u82 Z2577 82) 98),Z3921⟩,⟨(R (R Z617 u80 80) u92 92),(R u34 (R u1 Z1668 1) 34),(R (R Z2910 u119 119) u128 128),(R Z4017 u91 91)⟩,⟨(R u32 Z794 32),(R u98 Z1949 98),Z3456,Z4143⟩⟩,⟨⟨Z185,(R u82 Z1120 82),(R Z2302 u61 61),Z3813⟩,⟨(R Z401 u80 80),(R u32 (R u28 Z1395 28) 32),(R u124 Z2691 124),(R Z3944 u91 91)⟩,⟨Z645,Z1766,(R u124 Z3007 124),(R Z4040 u91 91)⟩,⟨(R u82 Z910 82),Z2017,Z3524,Z4164⟩⟩,⟨⟨(R u65 Z233 65),Z1182,Z2361,Z3861⟩,⟨(R u65 Z449 65),(R (R Z1495 u95 95) u125 125),Z2761,Z3969⟩,⟨Z666,(R u98 Z1839 98),Z3221,Z4064⟩,⟨(R (R Z967 u91 91) u115 115),Z2064,Z3594,(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨Z314,Z1227,(R u63 Z2399 63),Z3898⟩,⟨Z525,Z1519,Z2804,Z3994⟩,⟨(R Z749 u31 31),Z1893,Z3323,(R Z4116 u107 107)⟩,⟨Z1037,(R u34 Z2122 34),Z3682,Z1037⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1046,(R u98 Z2148 98),Z3703⟩,⟨Z319,Z1239,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),(R Z3907 u107 107)⟩,⟨Z539,Z1536,(R Z2880 u55 55),Z4004⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z1903 u97 97),Z3335,(R (R Z4121 u107 107) u121 121)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1088 18),(R u124 (R u112 Z2261 112) 124),Z3787⟩,⟨Z348,(R u18 Z1306 18),Z2604,Z3930⟩,⟨Z622,(R u98 Z1737 98),(R (R Z2933 u59 59) u61 61),Z4026⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1982 u55 55),Z3467,(R Z4148 u121 121)⟩⟩,⟨⟨(R u1 Z205 1),Z1141,(R (R Z2326 u111 111) u125 125),Z3829⟩,⟨(R u1 Z417 1),(R (R u28 Z1418 28) u60 60),(R (R Z2726 u55 55) u61 61),Z3954⟩,⟨Z651,Z1799,(R u124 (R u123 Z3105 123) 124),(R Z4046 u91 91)⟩,⟨Z922,(R u112 Z2042 112),Z3542,Z922⟩⟩,⟨⟨Z261,Z1192,(R u112 Z2367 112),Z3875⟩,⟨Z498,Z1500,Z2778,(R Z3975 u115 115)⟩,⟨Z692,Z1855,(R (R Z3227 u125 125) u128 128),Z4101⟩,⟨(R u18 Z983 18),Z2076,Z3615,(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1058,(R u98 Z2158 98),Z3719⟩,⟨Z331,Z1248,Z2499,Z3913⟩,⟨(R u28 Z573 28),(R u32 (R u28 Z1617 28) 32),Z2897,Z4008⟩,⟨Z779,(R u98 Z1932 98),Z3357,(R Z4127 u115 115)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1095 18),(R u124 (R u112 Z2268 112) 124),Z3794⟩,⟨Z373,(R u82 Z1332 82),(R (R Z2620 u55 55) u59 59),Z3935⟩,⟨Z631,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2965,Z4030⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2005 u111 111) u119 119),Z3493,(R Z4154 u115 115)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1155 u31 31) u55 55),Z2336,Z3837⟩,⟨(R u1 Z424 1),Z1464,(R Z2749 u119 119),(R Z3958 u121 121)⟩,⟨Z656,(R u98 Z1826 98),Z3194,(R Z4054 u107 107)⟩,⟨Z935,Z2047,Z3559,Z935⟩⟩,⟨⟨Z300,(R u32 Z1200 32),(R u112 Z2371 112),Z3883⟩,⟨Z513,(R u32 Z1504 32),Z2783,Z3980⟩,⟨(R Z720 u80 80),Z1872,(R u63 Z3266 63),Z4107⟩,⟨(R u82 Z1000 82),Z2086,Z3632,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1069,Z2185,Z3733⟩,⟨Z336,Z1267,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨(R Z613 u80 80),(R u32 (R Z1630 u31 31) 32),(R (R Z2906 u119 119) u128 128),(R Z4012 u121 121)⟩,⟨(R u32 Z785 32),(R u98 Z1943 98),Z3399,Z4132⟩⟩,⟨⟨Z172,(R u82 Z1113 82),(R Z2297 u61 61),Z3806⟩,⟨Z379,(R u28 Z1349 28),(R Z2671 u60 60),Z3940⟩,⟨Z637,Z1763,(R Z2991 u60 60),(R Z4036 u91 91)⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),Z3505,(R Z4159 u121 121)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1179 u95 95) u119 119),(R u112 Z2357 112),Z3848⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),Z2755,Z3963⟩,⟨Z660,(R u98 Z1836 98),(R Z3200 u61 61),Z4060⟩,⟨Z940,(R u112 Z2055 112),Z3586,Z940⟩⟩,⟨⟨Z308,Z1215,(R u63 Z2394 63),Z3895⟩,⟨Z521,(R u32 Z1514 32),Z2799,(R Z3984 u91 91)⟩,⟨Z735,Z1882,Z3318,(R Z4111 u121 121)⟩,⟨Z1025,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3644,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1076,(R Z2196 u59 59),Z3756⟩,⟨Z343,(R u28 (R u18 Z1290 18) 28),(R u98 (R u82 Z2583 82) 98),(R Z3923 u91 91)⟩,⟨Z618,(R u34 (R u1 Z1669 1) 34),(R Z2911 u128 128),Z4020⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,Z3460,Z4144⟩⟩,⟨⟨Z187,Z1129,Z2311,Z3817⟩,⟨(R Z403 u80 80),(R u32 (R u28 Z1399 28) 32),Z2700,Z3945⟩,⟨Z646,Z1768,Z3010,(R Z4042 u91 91)⟩,⟨(R u82 Z912 82),Z2021,Z3525,(R Z4166 u121 121)⟩⟩,⟨⟨(R u65 Z237 65),(R u32 Z1184 32),Z2362,Z3866⟩,⟨(R u65 Z450 65),(R (R Z1496 u95 95) u125 125),Z2762,(R Z3970 u107 107)⟩,⟨Z669,(R u98 Z1840 98),Z3223,(R Z4081 u107 107)⟩,⟨Z970,Z2065,Z3595,Z970⟩⟩,⟨⟨Z315,(R Z1229 u96 96),(R u63 Z2401 63),Z3899⟩,⟨Z528,Z1520,Z2805,(R Z3995 u107 107)⟩,⟨(R Z750 u31 31),Z1894,Z3325,(R Z4117 u107 107)⟩,⟨Z1038,(R u34 Z2125 34),Z3683,Z1038⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1048,(R u98 Z2151 98),Z3704⟩,⟨Z320,Z1242,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3908⟩,⟨Z543,Z1545,(R Z2881 u55 55),(R Z4005 u115 115)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1905,Z3337,(R Z4123 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1089 18),(R u112 Z2262 112),Z3789⟩,⟨Z349,(R u82 Z1319 82),(R (R Z2615 u55 55) u59 59),Z3932⟩,⟨Z624,(R u98 Z1739 98),(R (R Z2934 u59 59) u61 61),Z4027⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1983 u55 55),Z3488,Z4151⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z1151 u31 31) u55 55),(R (R Z2328 u111 111) u125 125),Z3830⟩,⟨(R u1 Z420 1),Z1447,Z2736,(R Z3955 u115 115)⟩,⟨Z652,(R u34 Z1802 34),(R u124 Z3111 124),(R (R Z4047 u91 91) u121 121)⟩,⟨Z924,Z2043,Z3543,Z924⟩⟩,⟨⟨(R Z272 u2 2),(R u32 Z1196 32),(R u112 Z2368 112),Z3880⟩,⟨(R Z509 u66 66),(R u32 Z1501 32),Z2779,Z3976⟩,⟨Z695,Z1866,(R Z3229 u128 128),(R Z4103 u107 107)⟩,⟨(R u28 (R u18 Z984 18) 28),Z2077,Z3617,(R u28 (R u18 Z984 18) 28)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1063,(R u98 Z2160 98),Z3721⟩,⟨Z332,Z1251,Z2511,Z3914⟩,⟨Z595,(R u32 (R u28 Z1618 28) 32),Z2898,Z4009⟩,⟨(R u32 Z780 32),(R u98 Z1936 98),Z3378,Z4128⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1103 82),Z2276,Z3799⟩,⟨Z374,(R u82 Z1334 82),Z2647,Z3936⟩,⟨Z632,Z1746,Z2971,(R Z4031 u121 121)⟩,⟨(R u82 Z901 82),(R Z2006 u111 111),Z3495,(R (R Z4155 u115 115) u121 121)⟩⟩,⟨⟨(R u1 Z213 1),Z1158,Z2337,Z3840⟩,⟨(R u65 Z434 65),(R (R Z1469 u31 31) u61 61),(R (R Z2750 u119 119) u125 125),Z3960⟩,⟨Z657,(R u98 Z1827 98),Z3195,Z4055⟩,⟨Z936,(R u112 Z2051 112),Z3560,Z936⟩⟩,⟨⟨Z302,(R u32 Z1202 32),Z2374,Z3884⟩,⟨Z516,Z1507,Z2787,Z3981⟩,⟨(R Z721 u80 80),Z1874,(R u63 (R u32 Z3268 32) 63),(R Z4108 u115 115)⟩,⟨(R u82 Z1009 82),Z2089,Z3635,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1070,(R Z2191 u59 59),Z3735⟩,⟨Z340,(R (R Z1283 u91 91) u121 121),(R u34 (R u18 Z2560 18) 34),Z3919⟩,⟨(R (R Z614 u80 80) u92 92),(R u34 (R u1 Z1663 1) 34),(R (R Z2907 u119 119) u128 128),Z4015⟩,⟨(R u32 Z789 32),(R u98 Z1944 98),Z3445,(R Z4141 u115 115)⟩⟩,⟨⟨Z176,(R u82 Z1115 82),(R Z2299 u61 61),Z3808⟩,⟨Z383,Z1355,(R Z2673 u60 60),Z3942⟩,⟨Z638,Z1764,(R u124 Z3003 124),(R Z4038 u91 91)⟩,⟨(R u82 Z907 82),Z2011,Z3517,Z4161⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1180 u95 95) u119 119),(R u112 Z2358 112),Z3849⟩,⟨(R u65 Z446 65),Z1481,Z2756,(R Z3964 u91 91)⟩,⟨Z663,(R u98 Z1837 98),(R Z3201 u61 61),Z4061⟩,⟨Z949,(R u112 Z2057 112),Z3589,Z949⟩⟩,⟨⟨Z309,Z1218,(R u63 Z2396 63),Z3896⟩,⟨Z522,(R u32 Z1515 32),Z2800,Z3985⟩,⟨(R Z747 u31 31),Z1886,Z3319,Z4113⟩,⟨Z1027,Z2117,Z3665,Z1027⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1077 18),Z2223,Z3763⟩,⟨Z344,(R u18 Z1297 18),(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨Z619,(R u34 (R Z1729 u2 2) 34),Z2921,Z4022⟩,⟨(R u18 (R u1 Z836 1) 18),Z1959,Z3462,Z4145⟩⟩,⟨⟨(R Z190 u66 66),Z1130,(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨(R Z404 u80 80),(R u32 (R u28 Z1400 28) 32),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨Z647,Z1779,(R Z3016 u121 121),(R Z4043 u91 91)⟩,⟨(R u82 Z914 82),(R u112 Z2039 112),Z3536,(R u82 Z914 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u32 Z1187 32),Z2363,Z3868⟩,⟨(R u65 Z452 65),(R (R Z1497 u95 95) u125 125),Z2767,Z3971⟩,⟨Z671,(R u98 Z1841 98),(R (R Z3224 u125 125) u128 128),(R Z4091 u115 115)⟩,⟨(R u28 (R u18 Z972 18) 28),Z2067,Z3596,(R u28 (R u18 Z972 18) 28)⟩⟩,⟨⟨Z316,(R Z1234 u96 96),(R u63 Z2402 63),(R Z3901 u91 91)⟩,⟨Z529,Z1532,Z2859,(R Z3996 u107 107)⟩,⟨(R (R Z771 u80 80) u95 95),Z1898,Z3327,(R (R Z4118 u107 107) u115 115)⟩,⟨Z1039,(R u34 Z2131 34),Z3684,Z1039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
