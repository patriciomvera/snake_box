import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2394391 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136901614297241) (lf 199018853187658) (lf 141838208024582)) (node (lf 47832447000599) (lf 1035941177416278150) (lf 1056831) (lf 47832447000599)) (node (lf 10847144912192706764806) (lf 5839167571) (lf 3375457) (lf 10847144912192706764806)) (node (lf 35737416622125) (lf 9150562459341049888920) (lf 100067235512366) (lf 35737416622125))) (node (node (lf 11208417415) (lf 1414164371210584090) (lf 13577380161132188991536) (lf 11208417415)) (node (lf 7896026202252887867526) (lf 15638012041) (lf 3547567) (lf 7896026202252887867526)) (node (lf 11879653543) (lf 16443416787) (lf 3482023) (lf 11879653543)) (node (lf 434227) (lf 14832738461) (lf 123159127523406) (lf 434227))) (node (node (lf 13624369291) (lf 4228309039) (lf 203417436438578) (lf 13624369291)) (node (lf 85837127663781805736280076) (lf 15906480331) (lf 3506487) (lf 85837127663781805736280076)) (node (lf 96218878664843) (lf 118761685926086) (lf 3441023) (lf 96218878664843)) (node (lf 12685058197) (lf 15101264080) (lf 12685058197) (lf 12685058197))) (node (node (lf 5570256915) (lf 1745097) (lf 136905641238713) (lf 5570256915)) (node (lf 53330676293661) (lf 1712209) (lf 3162439) (lf 53330676293661)) (node (lf 8707709976289488486540) (lf 136903762043093) (lf 100065759117336) (lf 8707709976289488486540)) (node (lf 35737953558581) (lf 66528037642281) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 9799024774) (lf 106115288604825) (lf 1941613) (lf 9799024774)) (node (lf 10268893319) (lf 5973286983) (lf 8658034753) (lf 10268893319)) (node (lf 100617059360903) (lf 118211795902611) (lf 3457383) (lf 100617059360903)) (node (lf 62126769446953) (lf 1558297154291318810) (lf 113261912113206) (lf 62126769446953))) (node (node (lf 110512261243017) (lf 4362575901) (lf 132507057856689) (lf 110512261243017)) (node (lf 972878684850667668) (lf 5302214667) (lf 3195173) (lf 972878684850667668)) (node (lf 12416589993) (lf 16443482325) (lf 3309941) (lf 12416589993)) (node (lf 100617462112403) (lf 778319) (lf 123159664394326) (lf 100617462112403))) (node (node (lf 112161729912970) (lf 35738221944865) (lf 8121131061) (lf 112161729912970)) (node (lf 990878240020267148) (lf 15906611405) (lf 3391803) (lf 990878240020267148)) (node (lf 11678343306) (lf 118211594469526) (lf 1245208) (lf 11678343306)) (node (lf 31339772796967) (lf 1612345848116297766) (lf 31339772796967) (lf 31339772796967))) (node (node (lf 14161191059) (lf 56630151028807) (lf 136905573990584) (lf 14161191059)) (node (lf 1482921) (lf 62128917192781) (lf 3490127) (lf 1482921)) (node (lf 25841409253391) (lf 136903762043081) (lf 123155503644696) (lf 25841409253391)) (node (lf 66524279136281) (lf 132506789404873) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 2617434119) (lf 9150449853405433594024) (lf 16175177933) (lf 2617434119)) (node (lf 118209782161559) (lf 14027399367) (lf 3162371) (lf 118209782161559)) (node (lf 819750800968704134) (lf 1744981) (lf 3441003) (lf 819750800968704134)) (node (lf 132503030849705) (lf 6510321741) (lf 136351656640566) (lf 132503030849705))) (node (node (lf 2885902347) (lf 12953559197) (lf 132506990739632) (lf 2885902347)) (node (lf 1269787) (lf 1679437) (lf 3162407) (lf 1269787)) (node (lf 15637881001) (lf 48934106488855) (lf 3424633) (lf 15637881001)) (node (lf 3825639445) (lf 106390194929471084095537232) (lf 126458870415456) (lf 3825639445))) (node (node (lf 113811198697611) (lf 96718788228421268019740704) (lf 136355885252788) (lf 113811198697611)) (node (lf 990895282651824268) (lf 12322848423588720623630) (lf 3440961) (lf 990895282651824268)) (node (lf 7315365933) (lf 66526963769431) (lf 1572928) (lf 7315365933)) (node (lf 101717107957927) (lf 15571148998) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 12013756563) (lf 118211393167559) (lf 2007229) (lf 12013756563)) (node (lf 30239724216359) (lf 123709085573321) (lf 3490135) (lf 30239724216359)) (node (lf 11142112669538808283150) (lf 123709622493337) (lf 100066027552796) (lf 11142112669538808283150)) (node (lf 94300641405253634983526424) (lf 136905372803273) (lf 94300641405253634983526424) (lf 94300641405253634983526424)))) (node (node (node (lf 13355786375) (lf 3422904347) (lf 1974385) (lf 13355786375)) (node (lf 12282159239) (lf 15638077641) (lf 3350935) (lf 12282159239)) (node (lf 3825541159) (lf 5973385237) (lf 3342701) (lf 3825541159)) (node (lf 864788446912544936) (lf 15101305037) (lf 126456722931776) (lf 864788446912544936))) (node (node (lf 10403045515) (lf 4362592311) (lf 7852548179) (lf 10403045515)) (node (lf 10537361555) (lf 5436448781) (lf 3522863) (lf 10537361555)) (node (lf 368683) (lf 12617996332616565440534) (lf 3416479) (lf 368683)) (node (lf 16443154611) (lf 123709890961617) (lf 136354877866086) (lf 16443154611))) (node (node (lf 13892968591) (lf 12953551024) (lf 13872528070710125199448) (lf 13892968591)) (node (lf 1228942) (lf 936862535504150670) (lf 3195205) (lf 1228942)) (node (lf 12685025453) (lf 66526963769417) (lf 1884262) (lf 12685025453)) (node (lf 101167352135830) (lf 66528037642343) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 954862087519248530) (lf 127008023109831) (lf 16443613373) (lf 954862087519248530)) (node (lf 56628540203047) (lf 132506252353737) (lf 3473755) (lf 56628540203047)) (node (lf 96768768688270) (lf 136904298930329) (lf 123155772080156) (lf 96768768688270)) (node (lf 106115288719529) (lf 1117020816129196200) (lf 106115288719529) (lf 106115288719529))))) (node (node (node (node (lf 1138823) (lf 106115288703129) (lf 199018853187626) (lf 1138823)) (node (lf 47832446984211) (lf 1035945575462789254) (lf 210015311609918) (lf 47832446984211)) (node (lf 100617059377319) (lf 5704933395) (lf 3490145) (lf 100617059377319)) (node (lf 35737416622121) (lf 5570650139) (lf 105564793733166) (lf 35737416622121))) (node (node (lf 13355901063) (lf 1548349) (lf 13577380161132188794928) (lf 13355901063)) (node (lf 48932092911641) (lf 1663051) (lf 3383707) (lf 48932092911641)) (node (lf 12416524455) (lf 14832836821) (lf 3391859) (lf 12416524455)) (node (lf 3557187603) (lf 794719) (lf 126457662455886) (lf 3557187603))) (node (node (lf 13624500363) (lf 1581121) (lf 203416228479026) (lf 13624500363)) (node (lf 121506572230805) (lf 14832771277) (lf 3522871) (lf 121506572230805)) (node (lf 95669055742090) (lf 972895731106496662) (lf 3473791) (lf 95669055742090)) (node (lf 16443220149) (lf 843875) (lf 16443220149) (lf 16443220149))) (node (node (lf 10134659219) (lf 1745101) (lf 136904835801273) (lf 10134659219)) (node (lf 53330676293657) (lf 53331750412365) (lf 3211591) (lf 53330676293657)) (node (lf 1433647) (lf 123709622509769) (lf 105563317338136) (lf 1433647)) (node (lf 35737953558569) (lf 13282196222757367775272) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 1543626759) (lf 136902151184553) (lf 7584194637) (lf 1543626759)) (node (lf 12282175639) (lf 7047028807) (lf 8657969249) (lf 12282175639)) (node (lf 127005875364007) (lf 14363033811) (lf 3309929) (lf 127005875364007)) (node (lf 106114751783085) (lf 1558297153620230170) (lf 123157516910646) (lf 106114751783085))) (node (node (lf 109962438189190) (lf 106115557138589) (lf 132507057660081) (lf 109962438189190)) (node (lf 7969822186296669536392) (lf 614411) (lf 3260709) (lf 7969822186296669536392)) (node (lf 11879653513) (lf 14832803989) (lf 3342709) (lf 11879653513)) (node (lf 12081062034) (lf 6376054863) (lf 126458199326806) (lf 12081062034))) (node (node (lf 1171471) (lf 96718788228421268288241712) (lf 1675405039931916340) (lf 1171471)) (node (lf 990895282651873428) (lf 15906480269) (lf 3522875) (lf 990895282651873428)) (node (lf 1417261) (lf 1777753) (lf 1277980) (lf 1417261)) (node (lf 11437260579666835947558) (lf 1612345848116068390) (lf 11437260579666835947558) (lf 11437260579666835947558))) (node (node (lf 10403111059) (lf 56630687948871) (lf 136904768684216) (lf 10403111059)) (node (lf 1482925) (lf 62128917192777) (lf 3408215) (lf 1482925)) (node (lf 11142112670088899674150) (lf 119311441666201) (lf 126454038577176) (lf 11142112670088899674150)) (node (lf 66524816023605) (lf 132506789404841) (lf 66524816023605) (lf 66524816023605)))) (node (node (node (lf 4764917767) (lf 9150418326558640242840) (lf 16175177901) (lf 4764917767)) (node (lf 12282159251) (lf 14564270279) (lf 3187075) (lf 12282159251)) (node (lf 1035923583082487942) (lf 6241820755) (lf 3457387) (lf 1035923583082487942)) (node (lf 132504104607919) (lf 6510321693) (lf 113262583201856) (lf 132504104607919))) (node (node (lf 5033385995) (lf 12685058205) (lf 132506990543024) (lf 5033385995)) (node (lf 237595) (lf 6241755211) (lf 3408175) (lf 237595)) (node (lf 15637749897) (lf 12617996333166656897094) (lf 3449251) (lf 15637749897)) (node (lf 7852236853) (lf 106390194929471084095537184) (lf 131956428636256) (lf 7852236853))) (node (node (lf 11745222791) (lf 106115557171377) (lf 2039929) (lf 11745222791)) (node (lf 10335993998) (lf 12322848423588720590862) (lf 3522881) (lf 10335993998)) (node (lf 11879686315) (lf 53332287348761) (lf 1687630) (lf 11879686315)) (node (lf 101717107859607) (lf 15571148966) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 14161240211) (lf 127007486189767) (lf 1941725) (lf 14161240211)) (node (lf 56628003282983) (lf 132505178595529) (lf 3539287) (lf 56628003282983)) (node (lf 97318524510351) (lf 136903762026649) (lf 105563585773596) (lf 97318524510351)) (node (lf 106115288719541) (lf 136905372803241) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 10134610055) (lf 1414164371881738282) (lf 70926084186217) (lf 10134610055)) (node (lf 14429642887) (lf 14027399305) (lf 3449251) (lf 14429642887)) (node (lf 3825606697) (lf 7852499029) (lf 3285391) (lf 3825606697)) (node (lf 1080961229026328744) (lf 123709890863261) (lf 131954281152576) (lf 1080961229026328744))) (node (node (lf 11476787339) (lf 4362592303) (lf 6644457523) (lf 11476787339)) (node (lf 10537361547) (lf 7315628109) (lf 3408183) (lf 10537361547)) (node (lf 3154468875) (lf 119311441748119) (lf 3359103) (lf 3154468875)) (node (lf 12685090997) (lf 123709823844560) (lf 136355548954736) (lf 12685090997))) (node (node (lf 927837190347636870) (lf 12953518256) (lf 13872528070710125068344) (lf 927837190347636870)) (node (lf 10335993998) (lf 114363102478478) (lf 3227973) (lf 10335993998)) (node (lf 11879686285) (lf 66526963769369) (lf 1966192) (lf 11879686285)) (node (lf 101167352037526) (lf 62129454243913) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 1237015) (lf 118211393151111) (lf 16443482301) (lf 1237015)) (node (lf 56628003266567) (lf 1008921229322191048) (lf 3490139) (lf 56628003266567)) (node (lf 96768768655502) (lf 136903761928345) (lf 126454307012636) (lf 96768768655502)) (node (lf 106115288719513) (lf 1117024664621220008) (lf 106115288719513) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 136902151184565) (lf 199018852991018) (lf 1204359)) (node (lf 10268893331) (lf 1646665) (lf 8658034801) (lf 10268893331)) (node (lf 127005338443943) (lf 712787) (lf 3514795) (lf 127005338443943)) (node (lf 62126769446959) (lf 1558297154291384394) (lf 123156980039726) (lf 62126769446959))) (node (node (lf 13356032135) (lf 4362575925) (lf 13577380161131920359472) (lf 13356032135)) (node (lf 828746454143238280) (lf 5302231115) (lf 3490077) (lf 828746454143238280)) (node (lf 11342766217) (lf 16443449557) (lf 3424627) (lf 11342766217)) (node (lf 450611) (lf 6510338127) (lf 131955220676686) (lf 450611))) (node (node (lf 112711552966797) (lf 35738222010417) (lf 2007157) (lf 112711552966797)) (node (lf 121508719730837) (lf 15906513101) (lf 3211577) (lf 121508719730837)) (node (lf 11678351531) (lf 118761685926038) (lf 3506559) (lf 11678351531)) (node (lf 16443154581) (lf 1892455) (lf 16443154581) (lf 16443154581))) (node (node (lf 10403094675) (lf 14228750536) (lf 136905574121688) (lf 10403094675)) (node (lf 160532187676712) (lf 53331750412361) (lf 3359055) (lf 160532187676712)) (node (lf 26941189349415) (lf 136904298930391) (lf 113259898847256) (lf 26941189349415)) (node (lf 35737953558553) (lf 13282196226605859799080) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 2617368583) (lf 136902151184537) (lf 7584194605) (lf 2617368583)) (node (lf 14429659287) (lf 5973352521) (lf 8657969217) (lf 14429659287)) (node (lf 127005338427527) (lf 117661972979858) (lf 3342697) (lf 127005338427527)) (node (lf 132503030849709) (lf 1810525) (lf 126456051843126) (lf 132503030849709))) (node (node (lf 1138699) (lf 12953559221) (lf 132506789224625) (lf 1138699)) (node (lf 972878684850667656) (lf 113813212455051) (lf 3309861) (lf 972878684850667656)) (node (lf 15637815465) (lf 16443416725) (lf 3252619) (lf 15637815465)) (node (lf 7852171315) (lf 1843297) (lf 131955757547606) (lf 7852171315))) (node (node (lf 11745222795) (lf 96718788228421268288241696) (lf 16712114389) (lf 11745222795)) (node (lf 990895282651873420) (lf 1695823) (lf 3350935) (lf 990895282651873420)) (node (lf 3288702989) (lf 53332287348821) (lf 1425454) (lf 3288702989)) (node (lf 11437260579666835947542) (lf 1612345298024710182) (lf 11437260579666835947542) (lf 11437260579666835947542))) (node (node (lf 12013723795) (lf 12027664488512367419398) (lf 1121530463204868280) (lf 12013723795)) (node (lf 12081004712) (lf 123709085573325) (lf 3424599) (lf 12081004712)) (node (lf 11142112670088899674126) (lf 136903762043033) (lf 131951596797976) (lf 11142112670088899674126)) (node (lf 66524816023593) (lf 136904835915977) (lf 66524816023593) (lf 66524816023593)))) (node (node (node (lf 4765048839) (lf 9150449853405299277976) (lf 132507057627309) (lf 4765048839)) (node (lf 14429642899) (lf 15638012103) (lf 3293443) (lf 14429642899)) (node (lf 1035927981128999046) (lf 7852433491) (lf 3178861) (lf 1035927981128999046)) (node (lf 132504104607917) (lf 15101305045) (lf 117660629778496) (lf 132504104607917))) (node (node (lf 9597722763) (lf 12684992669) (lf 132506722107568) (lf 9597722763)) (node (lf 221203) (lf 7315497035) (lf 3440943) (lf 221203)) (node (lf 1400875) (lf 12617996333166656897046) (lf 3187075) (lf 1400875)) (node (lf 12416622771) (lf 106390194929471084095471648) (lf 136354475212896) (lf 12416622771))) (node (node (lf 13892706439) (lf 106115490054320) (lf 66528305946681) (lf 13892706439)) (node (lf 1261718) (lf 114912858267791) (lf 3547567) (lf 1261718)) (node (lf 12684992683) (lf 66526426882073) (lf 1753174) (lf 12684992683)) (node (lf 828762948696850582) (lf 15503769766) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 14161436819) (lf 113812943986823) (lf 1941693) (lf 14161436819)) (node (lf 56628540153895) (lf 132506252353743) (lf 3211609) (lf 56628540153895)) (node (lf 97318524477583) (lf 136904298930377) (lf 113260167282716) (lf 97318524477583)) (node (lf 101717107974297) (lf 132506789159081) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 11208351879) (lf 1414164371881738266) (lf 62129722695729) (lf 11208351879)) (node (lf 14429905047) (lf 15638143177) (lf 3482023) (lf 14429905047)) (node (lf 7046832169) (lf 14564368595) (lf 3375473) (lf 7046832169)) (node (lf 1080969475564863656) (lf 15101304989) (lf 136352327729216) (lf 1080969475564863656))) (node (node (lf 13624270987) (lf 516151) (lf 203417436569682) (lf 13624270987)) (node (lf 85772310036618) (lf 14027432139) (lf 3424567) (lf 85772310036618)) (node (lf 385067) (lf 119311441649815) (lf 3383707) (lf 385067)) (node (lf 12416622741) (lf 15101296856) (lf 12416622741) (lf 12416622741))) (node (node (lf 1204243) (lf 178126521466952) (lf 13872528070709319761976) (lf 1204243)) (node (lf 35736342732825) (lf 114363102445710) (lf 3293509) (lf 35736342732825)) (node (lf 15906250925) (lf 103972048106303450790821912) (lf 2031736) (lf 15906250925)) (node (lf 100617260679318) (lf 62129454243881) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 30238247673875) (lf 127008023044231) (lf 15906611389) (lf 30238247673875)) (node (lf 56628540137479) (lf 1080978823360118984) (lf 3539291) (lf 56628540137479)) (node (lf 96218677297294) (lf 9150593986187843240136) (lf 131951865233436) (lf 96218677297294)) (node (lf 136902151184567) (lf 7315677227) (lf 136902151184567) (lf 136902151184567))))) (node (node (node (node (lf 1204363) (lf 136901614280857) (lf 199018181902378) (lf 1204363)) (node (lf 118207768879251) (lf 5436416071) (lf 8658034785) (lf 118207768879251)) (node (lf 127005875314855) (lf 5839151123) (lf 3424615) (lf 127005875314855)) (node (lf 62126769446957) (lf 1558297154291384346) (lf 105565330604086) (lf 62126769446957))) (node (node (lf 92919001325703) (lf 4362575917) (lf 132507057856721) (lf 92919001325703)) (node (lf 972861642219094152) (lf 647243) (lf 3178789) (lf 972861642219094152)) (node (lf 15637749927) (lf 14564368533) (lf 3277173) (lf 15637749927)) (node (lf 417811) (lf 778327) (lf 136353267253326) (lf 417811))) (node (node (lf 112160656171146) (lf 35738222010401) (lf 8121131093) (lf 112160656171146)) (node (lf 846763051944411276) (lf 14027432077) (lf 3326265) (lf 846763051944411276)) (node (lf 11544125578) (lf 118761685827734) (lf 3539327) (lf 11544125578)) (node (lf 1499191) (lf 1612345848116297798) (lf 1499191) (lf 1499191))) (node (node (lf 12013707411) (lf 1630279) (lf 136905574121656) (lf 12013707411)) (node (lf 1417385) (lf 62128917192783) (lf 3457359) (lf 1417385)) (node (lf 26941189316623) (lf 123709622509721) (lf 117657945423896) (lf 26941189316623)) (node (lf 66524816023607) (lf 136905372803303) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 4764852231) (lf 7084382990303170461848) (lf 1639371844329504812) (lf 4764852231)) (node (lf 100615582834823) (lf 7047159881) (lf 8657838145) (lf 100615582834823)) (node (lf 127005875298439) (lf 14228807826) (lf 3391851) (lf 127005875298439)) (node (lf 106114751783081) (lf 6510321749) (lf 131953610063926) (lf 106114751783081))) (node (node (lf 5033287691) (lf 12953559213) (lf 132506990739664) (lf 5033287691)) (node (lf 972878684850651272) (lf 13691871370) (lf 3326245) (lf 972878684850651272)) (node (lf 12416524425) (lf 1761367) (lf 3375481) (lf 12416524425)) (node (lf 4094107701) (lf 53332287299617) (lf 136353804124246) (lf 4094107701))) (node (node (lf 13892706443) (lf 96718788228421268288176160) (lf 16712114357) (lf 13892706443)) (node (lf 8117414155484147122316) (lf 12322848423588720623686) (lf 3375425) (lf 8117414155484147122316)) (node (lf 7315267629) (lf 53332287348809) (lf 1490998) (lf 7315267629)) (node (lf 11437260579116744491030) (lf 128108608413863) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 14161207443) (lf 12027736546106405347334) (lf 2007261) (lf 14161207443)) (node (lf 1368103) (lf 132505178595533) (lf 3473751) (lf 1368103)) (node (lf 11142112670088899641358) (lf 136904298930389) (lf 136349643374616) (lf 11142112670088899641358)) (node (lf 66524816023577) (lf 136904835915945) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 10134560903) (lf 4094058539) (lf 131957301805228) (lf 10134560903)) (node (lf 118209782145171) (lf 14564335817) (lf 3326211) (lf 118209782145171)) (node (lf 3288670247) (lf 6241853525) (lf 3244397) (lf 3288670247)) (node (lf 132504104607913) (lf 123709890928797) (lf 123158187999296) (lf 132504104607913))) (node (node (lf 10403029131) (lf 532543) (lf 1085497268139327664) (lf 10403029131)) (node (lf 221195) (lf 6241787981) (lf 3457327) (lf 221195)) (node (lf 3154485291) (lf 12617996333166656798742) (lf 3219847) (lf 3154485291)) (node (lf 12685058227) (lf 106390194929471083827036192) (lf 131956831289446) (lf 12685058227))) (node (node (lf 113811198697607) (lf 12953551032) (lf 66527500640313) (lf 113811198697607)) (node (lf 1261710) (lf 114363102478534) (lf 3178821) (lf 1261710)) (node (lf 15906218155) (lf 66526963769429) (lf 1835104) (lf 15906218155)) (node (lf 101167352135846) (lf 1908841) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 954862087250813074) (lf 127008023060679) (lf 16443613405) (lf 954862087250813074)) (node (lf 30239724199943) (lf 132506252353741) (lf 3391835) (lf 30239724199943)) (node (lf 96768768688294) (lf 123709622395033) (lf 117658213859356) (lf 96768768688294)) (node (lf 136901614297269) (lf 1080992019110232232) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 13355835527) (lf 1414164371881672730) (lf 62129454063665) (lf 13355835527)) (node (lf 118209782145159) (lf 14564270217) (lf 3514795) (lf 118209782145159)) (node (lf 7046897705) (lf 14832804051) (lf 3457393) (lf 7046897705)) (node (lf 1466419) (lf 14832803997) (lf 117661569302606) (lf 1466419))) (node (node (lf 11476885643) (lf 516143) (lf 203417436569650) (lf 11476885643)) (node (lf 85837127663781805736280084) (lf 14832738507) (lf 3473719) (lf 85837127663781805736280084)) (node (lf 352267) (lf 118211661586583) (lf 3408255) (lf 352267)) (node (lf 16443187381) (lf 15101296848) (lf 16443187381) (lf 16443187381))) (node (node (lf 5570224147) (lf 1679561) (lf 136905641238745) (lf 5570224147)) (node (lf 53328528777241) (lf 113813011087502) (lf 3342661) (lf 53328528777241)) (node (lf 15906349229) (lf 123709622509781) (lf 85772107743256) (lf 15906349229)) (node (lf 1515577) (lf 66527500754985) (lf 1515577) (lf 1515577))) (node (node (lf 47830433718291) (lf 963883583378350214) (lf 134156258083004) (lf 47830433718291)) (node (lf 10847144907794660253702) (lf 1728595) (lf 3318163) (lf 10847144907794660253702)) (node (lf 1450033) (lf 8265118743802991411352) (lf 136349911810076) (lf 1450033)) (node (lf 136901614297257) (lf 6644391979) (lf 136901614297257) (lf 136901614297257))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x15342dec1850aa1 0xb9c1d282ce8b7f 0x170e14b82648b83 0x171616f829105b5) (w 0x12d22e3c5bf0849 0x172628384b58a66 0x133a2e5c35b0ad5 0x128426945cd8a7a)) (q (w 0x173e1ad854889a7 0x172e2dc85cb0b61 0x1344298c5330a61 0x8ec11c858089a3) (w 0x11661ec84588b03 0x120a2e8c01b0011 0x14bc251c4a30a76 0x140429e853a8ba7))) (q (q (w 0x175e1db85d58906 0xf34284c49d0a11 0x11662e984588bb3 0xfea2edc1df03b1) (w 0x6c16e45dd824e 0x178615e85c28bbf 0x14f428e45e385ba 0x5aa2f3c53b0bcb)) (q (w 0x61412845e981f2 0x116e2e9845a8bd7 0x15f22e9c5450905 0x48408a45ed8452) (w 0xb7a2f7c17902fa 0xf642e345e38bc6 0x17c609e816c8b8f 0xedc22bc4570849)))) (q (q (q (w 0x133c280851d04a2 0x17d604e80da8be7 0xfe22fbc1e70395 0x10c22fcc295079e) (w 0xf4a2fdc435058a 0x16641f385fd8216 0x16742cd85830b0e 0x18061b6846a8bff)) (q (w 0xf02301c20301d9 0xbd41e0460586ee 0x182604680d88c0f 0x29a305c05901ad) (w 0x93a1b5c08d06d6 0x1414281460d846e 0x139e29084e68c1f 0xf02308c19704b5))) (q (q (w 0x1414274461385f2 0x185611680ec89d3 0x96c12b8159032e 0x126e24d84bc8c2f) (w 0x22264c5390991 0x186e05c86198176 0x12bc12e849909bd 0xe5417882648c3b)) (q (w 0xef41e0861f8732 0x15062a084828c43 0x9941cc82ed077d 0x188e310837706e2) (w 0x18961cc839504c9 0x12da313c2090c05 0x13c00444b7893a 0x18ae17682648c53))))) (q (q (q (q (w 0x12e2276c53309d9 0x62c12c44b98942 0x42c0ee462d845e 0x165c0f385b48c5f) (w 0x14dc25446318b16 0xed2254c0e5098a 0x3b224fc49f0a06 0x13c06b44c5831e)) (q (w 0x18ce0c580ec8a07 0x97231ac05902f1 0x8bc12c463789ae 0x39424c84ae8c73) (w 0x9740d884df0933 0x12be02680d68363 0x18ca31dc08501a9 0x13406d4633831e))) (q (q (w 0x18a631485928c7b 0x36a2c1c2410b05 0x14f4272463f80b2 0xbe4312453d8a02) (w 0x13de29c84f68c83 0xbdc1dd44eb89d6 0x11341f8862504ca 0x16ba321c46908d6)) (q (w 0x12342ce46458912 0x121c2ce4647890a 0x12242da46498b2e 0x1642324c649091e) (w 0x18e2325c58b090e 0x161431cc0ed0c66 0x12d625a84bc8c9b 0x12f6117819504b1)))) (q (q (q (w 0x70419580c500f1 0x42c0be40c580c6 0xb6c14180430c9f 0x14ea328c05105ba) (w 0x14ee241824f0b9a 0xf2a2e6c2290af5 0x12a40f843cb87b2 0xcac06180788953)) (q (w 0x121c2dc465380ca 0xc241a246558b62 0x10c414c83f88caf 0x14142a246598866) (w 0xa5c14e84348a8b 0x127624e851e8cb7 0x147e07380eb0425 0xaba32ec5330a49))) (q (q (w 0x23406a465f857a 0x198e09481988cc3 0x22332c52f08b9 0x3b2333c09b012a) (w 0x14d4248466982a6 0x39400084a70cd7 0x19be29c85228cdb 0x1e2338c13d02e1)) (q (w 0xa7c0154673864e 0x3bc0cf81d4853f 0x124c24880008ceb 0x124e14882828923) (w 0x26433bc0930011 0xb7c24982da8cf3 0x54e0a981468927 0x5ea33dc5390965)))))) (q (q (q (q (q (w 0x15ba0a9c17d02a6 0x99233ec1e503ce 0x1ac004467f85e6 0x128625084ca8d03) (w 0x362265c0f90799 0xa6417d468380aa 0x1392342c4310866 0x155a272c4250bca)) (q (w 0x48408945e58746 0x1a2602980088d0f 0x1a2e01f803b01ad 0x148a346c32508a1) (w 0x148428945238cf6 0x148609081788a27 0x12ec287c5390a1d 0x19ee17982dc8a73))) (q (q (w 0x2220bc42b082d 0x14cc288468f810a 0x1a4620385258a4a 0x1532349c4a10435) (w 0x8bc076469580b2 0x1a6617a83ba8d2f 0x156a34dc1850ab5 0x7a42ce469d8b7e)) (q (w 0x1a8614982808d3f 0x141a351c349068a 0x6ac0ec45078a66 0x1a9619182648a67) (w 0x18a2353c05905b5 0xfe2314c59300aa 0x1aa62178433025a 0x1aae1af836304c9)))) (q (q (q (w 0x992356c27b0691 0x67c0ee46af86ea 0x1ace1e185988d63 0x1194234813107ed) (w 0x1ade096846a8d6b 0x5f40a0819d0252 0xbc431546b982f6 0x1aee02c82de85e3)) (q (w 0x76435ec1230225 0x6ec12c46bf83ba 0xea42a946c184b6 0x433584d68d87) (w 0x4a410944d784ba 0x992109c25904ae 0xb0c1de42f985f2 0x98c1c0866b8782))) (q (q (w 0xf5c233438184be 0x1b1e03580d88d8b 0xef230ec61d01c9 0x15da364c3bf052e) (w 0x4c423445778166 0x17541d946cb88ca 0x1b3e27b853e8d9b 0x110a368c483070a)) (q (w 0x10c210cc4070432 0xf9c21a46d3832e 0xddc1b882648dab 0x5fc1eb84348daf) (w 0x1b660f7825108ba 0xbe2357c36f0d5d 0x105413242f985ee 0xd2236dc65b0862))))) (q (q (q (q (w 0x2e400446dd84f2 0x1486290817c8dbf 0x1b86020803905b5 0x3b2097c12f0055) (w 0xb941db46e38416 0x1b96118825685cb 0x1516241854509e1 0x97229fc53f0905)) (q (w 0x109c23244df89be 0x13c628284f08dcf 0x884374c4a10a8d 0x135426146eb8906) (w 0x120c0e685470987 0xd04011834489ab 0xb6c00f82d68ddb 0x1bc626181ce8ddf))) (q (q (w 0x1bb637682810681 0x1bce16b86ef0505 0x44a37ac3650775 0x1bde0eb81d90042) (w 0x3b22f3c5e70905 0xf641e346f983fe 0x1bf603781d88df7 0xfbc1e9812308d5)) (q (w 0x1c0608383d28dff 0x136c12e470387de 0xf4c012827e89b7 0x17741ea470587a2) (w 0xf9c23245dd87a2 0x1c2609383f68e0f 0x3b226ec4dd04b9 0x141427d470b87e6)))) (q (q (q (w 0x1ba6374848289f7 0x872386c26305f9 0x65407646e98dd2 0x120c36783868e1f) (w 0xefc19183c08d9f 0x1c4e13582ce8e23 0x222e0c26b0b81 0x9e41a0471580da)) (q (w 0x1c661f3842e8e2f 0x1c6e06a803901b1 0x17da34ec2430d39 0x12242f945f78472) (w 0x1ae602686b88be7 0x224ac4950001 0x129c0724001892e 0x129e25580e4892f))) (q (q (w 0x972072c4ad01c9 0x151c241425d89b2 0x120e2a184828957 0x1382252c5050949) (w 0x14d425844ad8a6a 0x97629b825c8963 0x129a26cc52d09b5 0x13fc24a44a78a36)) (q (w 0x136e27f84dc892b 0x2263c4cd098d 0x49c2fc4001899a 0x105e1628416899b) (w 0x194226ec4850b8d 0xb8426e44e18006 0x13fe153871289bb 0x1afa282c2290499))))))) (q (q (q (q (q (q (w 0x133a28dc00500de 0x1044354452d8946 0x14de20980ec8a6b 0xb7416b803d055d) (w 0x151e28984828a87 0x2ec06b80350191 0x17e627b853e8b8f 0x33403181c100ed)) (q (w 0x942064c0d50192 0x134422e41c18a5a 0x1405e44d184a2 0x496092802a8a5b) (w 0x6622edc19f0bb5 0x4840eb465182b2 0x1c760ef82568e27 0xb72371c2050dc5))) (q (q (w 0x1c7e01e80030506 0x1c8e3798721855e 0x13ba285c4db0a15 0xf0c19984010a26) (w 0x1c9618282a704d6 0xefa393c6ef0011 0x5640cd472985c2 0x3b2395c25b04ae)) (q (w 0x1d428d472d8376 0x33403280768a37 0x7c1a4472f81a2 0x1cce1eb842e8e63) (w 0xbea368c2a70da1 0x2341a247358586 0xe7c1d082648e6f 0x1cee24c85188e73)))) (q (q (q (w 0xd1c1a0806f061d 0xfa61f483d08e7b 0x1cfe14a8291085d 0x1d0621982990861) (w 0xade15b82b3059d 0xb3c017800b0001 0x99c1a3400185a6 0xaec15984008017)) (q (w 0x1d0e24c850c8567 0xf4a3a2c05b01b5 0xf1a3a3c3d5052a 0x133c12847338e66) (w 0x1d2e03881d88e93 0xcca3a6c2f9077d 0x314057474f84d6 0xef2062c257015a))) (q (q (w 0x1cf23a8c74d06be 0x1cf23a9c2610522 0x11023aac26104ee 0x18c03c475785fe) (w 0x174a031c0ad015e 0x142c1f1449f893e 0x1d6e02580d68eb3 0xf4c1e880250221)) (q (w 0x76c0da81aa8ebb 0x1d86087875f83ba 0xda41a347638132 0xd2c234427784ee) (w 0xfc4132476583be 0xda41b082648ecf 0x1da61f683d086d3 0x1dae1e882930e09))))) (q (q (q (q (w 0xdee1bd837304c9 0x170e19182c30b85 0x1db622781f708cd 0x11aa3b7c0390011) (w 0x113c076477183fe 0xaf415f86f48ee7 0x1d3e182874e8deb 0xa4c37945458a8a)) (q (w 0x177c1a3477585ae 0x113435a45df84f6 0xf9c08946b584c2 0x6b4225477787e6) (w 0x9920d6c43d0886 0x4c1374779889a 0x1cf2137c3350666 0x9b2138c26104e2))) (q (q (w 0xf2412e801509c6 0x138e1178614802b 0x1dee0c381890931 0x3d61ef80f50791) (w 0x1a921efc1fd04ad 0x25c1a2477d857e 0x19fe177867e8eff 0xdf23c0c1290869)) (q (w 0x35a1bec25f04c6 0x1e1616f87838082 0x14a23bcc77908d1 0x4fc20344db89b6) (w 0x1e1e18e830e827f 0x1e26039806b0db9 0x1e2e1e8829d0bb9 0x1da23c6c1bf01d9)))) (q (q (q (w 0x107c128476984e6 0x14c426783b708ba 0x174c2a084a30c1e 0x14c61828334883f) (w 0x3523c7c3050665 0xa4c2a147918126 0x1e560cf81d68f27 0x11a23c9c25f0f25)) (q (w 0xca41324797889e 0xefc1ba86248653 0x128410f43758782 0x994164842e8f33) (w 0x117c328847e8f37 0x1aba328c42f025a 0x1254294479d85da 0x1e7e22f842e8a53))) (q (q (w 0xe1a3d0c08b01b1 0xc640d843878166 0x2fc08d814d0572 0x7bc2c840bf8182) (w 0xd1c18e85e28183 0x6c6356827b029b 0x9ee1cd839704c9 0xc3215cc18d02f1)) (q (w 0x51c0bb4319863a 0x1e8e08283d28d5b 0xcca3d2c05905b9 0x96a275c38b09d6) (w 0x80c12b47a78412 0x8ae11582568f53 0x13460c283d909a1 0x1eae066806501a1)))))) (q (q (q (q (q (w 0x5da3d6c1270229 0x56421947af820a 0x18c41b685688f63 0x142439947b383ca) (w 0x39c0c686588e67 0x1ede3c383468f6b 0x197e35d865f05b9 0x76a35dc03f02a5)) (q (w 0x10c2f747b98216 0x1eee16e82db04f2 0x4423c2c04f0f09 0x4461e883d5024e) (w 0x3620a6c14d0691 0x1ecc2c547bd8136 0x1efe04a80d48f67 0x14ca3e0c27907a9))) (q (q (w 0x1d7c08980e90246 0x3ec079866c8a67 0x1f160d284408f87 0x5aa3e3c66f0881) (w 0x6940e547c98972 0xa7414a83468f97 0xd1400f86a08f9b 0x743af46a18692)) (q (w 0xd2c00547cf8a66 0xc00380a08017 0x1f4e33c80da8fa3 0x5ac10d80ef0f29) (w 0x1c523cac4b90942 0x1f560ed81d70132 0xf4a13ac2750cf5 0xc94233467b87ce)))) (q (q (q (w 0xf041cb82f08faf 0x9cc31247d9877a 0x1f6e15f82ae84e7 0xa0a3eec2950505) (w 0xfc421747df8526 0x1f8e13582d28fc3 0x16062c085830b0d 0x12aa2c1c2410a9d)) (q (w 0x14c06c46938d26 0x7ec2a747e58112 0x13434447e7847a 0x160e2c1854c8d13) (w 0xc3a3f4c7e50a99 0x1f9c2a847eb863e 0x9fe3a3827e8fcf 0x1fb6094812302ed))) (q (q (w 0x77235dc6bb02f9 0x104c3da47ef80e2 0xb2e16580488f6b 0x3b23f3c2370fcd) (w 0x27406c47f183e6 0x15fc1ad855e8fe7 0x1fde3e683f88feb 0x1fe611b823d0b0d)) (q (w 0xb3a11ec23d0a9d 0x2e43df42cf854e 0xefc16380d08f7f 0x8ec2a847fb8736) (w 0x1ffe0fc87f08ffb 0x1632400c1290cd1 0x19cc05248038786 0x9e0448027015a))))) (q (q (q (q (w 0x362339c12b0149 0x8e42a848058042 0x5ce0b98258900f 0x5ea404c20b04b5) (w 0x1c22010c01b0042 0x1c262338469053a 0xed217dc26305f5 0xec0a3480b85ce)) (q (w 0x48c07387ed02f6 0xf6421047ed8252 0x10c2407c185101b 0x13a4168481187ce) (w 0x204e1d482a70ba6 0x119a40ac2f90775 0x205e227847f0376 0xe2240cc4b909e5))) (q (q (w 0x141404389854e 0x100a40dc30f0e7a 0xfbc1e9481d827a 0x20861f68264903f) (w 0x1bcc14182bf0a85 0x1ce411a847e9047 0xf0c2ec8482904b 0x209e18283868bb3)) (q (w 0x20a60f9822d04ad 0x95c12d815901da 0x20ac0f986389057 0xd542b4482b847a) (w 0xd4c2da482d86a2 0x159a2b7c82d0ade 0x96a2b3c5a906b6 0x20ac416c18f03f2)))) (q (q (q (w 0x1fbc3c8423d847a 0xa6419447ef8126 0x11ac1e0866b077a 0x8f42a8432988d2) (w 0x10b40bc4237846e 0x1c3211ec29907ee 0x159c2d7466b84c2 0xd4c2cf45678ade)) (q (w 0x1cc1a2456f8aca 0xd0414a86ec8b5f 0x62c11782548683 0xee01d81768317) (w 0x76c0eb806d0355 0x8fc11b854c8e1b 0x20ae14d802a846f 0x5ea3ddc0510f75))) (q (q (w 0x1b5c309403b8076 0x8f416e482f84be 0xabc2e2423d8fba 0x11ac2b345c584be) (w 0x1aac1e048318696 0x2a400b802a9067 0xdc0244017815e 0xdfa01bc0cb01a2)) (q (w 0x105a024c25f04c6 0x1cc3f540af82ba 0x105e17987e08197 0x13fa298c3a70a61) (w 0xa5c3a944ff8752 0x1d3e1d4874e8ea7 0x1eca3c9c2970f25 0x122c40547b38486)))))))) (q (q (q (q (q (q (q (w 0x202e242880e8fd7 0x15123b1c0050ec5 0xc3dd45458752 0x9e07480268f77) (w 0x13aa22cc48508b1 0x8ec26844eb874e 0x8fe11f879489a3 0x1e3a36cc4890db1)) (q (w 0xe943f5478f874e 0x9e00280268f2b 0x197a368c3a90da1 0xeac39247eb80b2) (w 0x134624684d08e4b 0x14ea11ec5210479 0x10415745218452 0x1cc600d8730901f))) (q (q (w 0x187241ac1090ebd 0xf0c1e4483782a2 0x14b6001852c9073 0xf3c3d6483b81b6) (w 0x8b412a43cf804a 0x55c0a3483d83e6 0xf520abc1770076 0x74c06c427f84fe)) (q (w 0x6ac0028112907f 0x210e0fe825a9083 0x1962422c281068d 0x76a423c10b0206) (w 0x75c38a88498036 0x1c560bd803b03b6 0x1e4237cc1f70df1 0x42c384484b8172)))) (q (q (q (w 0x213e2e28282909b 0x10c24948518fd6 0x21563b680ec90a7 0xfee1e9874707f5) (w 0x215e049874b0f21 0x36242cc0bb01ad 0x1dbc06c485b8d12 0xefc35283c090bb)) (q (w 0x22c06a485f8702 0xf8e3a183e290c3 0x9d23a1c1210e19 0x424004427580aa) (w 0x6e40ec48638faa 0x24c3a5486588ce 0x219e04980da8e97 0x21a623381c304ad))) (q (q (w 0xe2a435c5310b51 0x10b4353486d854e 0x101a437c3d304fe 0xb8427f4871854e) (w 0x21d6190834490e7 0x58243bc39b0d55 0x840044047808e 0xa4c352402180da)) (q (w 0x14c2352c3450692 0x74424487986aa 0xa6414b846a9093 0x21f604b81d890f7) (w 0x1ee23d7c18f0f5d 0x10c437487f813a 0x164327817b02a6 0x21be3b1810b04fe))))) (q (q (q (q (w 0x1562440c1a50399 0x75a441c54f01f2 0x149421f48858352 0x14960d283c3103a) (w 0x5aa443c3e70eb9 0x95a291c43f0a46 0x11e4369488989c6 0x222412b83f308ce)) (q (w 0x222631283bc88f3 0x3e440e85390395 0x14e60d282410786 0xf9415a83150a15) (w 0x110c21f828b023a 0x5ac1e483cd080e 0x12dc1e1813d0a72 0x19bc25f85130a12))) (q (q (w 0x3e40d281cb0976 0x1b8c23c44bb8482 0x11e0a4804688f3 0x1e320a4c4bd08f1) (w 0x1b4c218847f032a 0x164425d85b888f3 0x106407681f30eba 0x192c2a344bf83be)) (q (w 0xf0c2f28539103a 0x172c32a86cc8a17 0x8dc28585e50b62 0x15340ef875d0c06) (w 0x142c2bd45478fe2 0x164611b83930a17 0x16442c585390b61 0x77c07681f30eba)))) (q (q (q (w 0x37c2a445398a9a 0x1d7411b850b0b23 0x155c076820303e6 0x15340ef85390a8e) (w 0xdc0de80ec8a17 0x64c05783bf0a16 0x175a01bc4090252 0x8dc3e5450b890e)) (q (w 0x104401b82588a73 0xde0a484790826 0x94c23ac4750861 0xd6c24383b084a7) (w 0x10c40ca87fe88f3 0x151e129803708e6 0x15842b580f90a71 0x174c261860f08f2))) (q (q (w 0x8dc25f84870956 0x77c1d685e50a9a 0x5ac25a853888f3 0x162c2d8813d01f2) (w 0x11e43208585046e 0x151c3ae80ed0406 0x5fc0c9819505c2 0x11cc3698431085e)) (q (w 0x77c1298037071a 0x11d412a40378292 0x185412b4253806e 0x94c0ca8197006e) (w 0x10241518404806f 0x10163e484aa84a7 0x93a23cc2370dd1 0x113c32444b5830a)))))) (q (q (q (q (q (w 0x151e18287c4897f 0x29a194c3790651 0x21406a80651056 0x1a6c2df859a8b0b) (w 0x123424485ba8b97 0x7060f381c08c07 0xb9230ac7e50c31 0x47c1f142e586b2)) (q (w 0x5b4006810087c7 0x4407f410182d6 0x125c25881008023 0x406289840281ff) (w 0x119a325c05102f1 0x41440f465587ce 0x1a6e3cc84aa820b 0x1b4e3548295085d))) (q (q (w 0x1eb2374c2a10055 0x8dc2514799803a 0x1f261c983868f8b 0x125a225c3150895) (w 0x11143ab44b18962 0x1d341b783bc8eaf 0x17942b3845a8f97 0x11de23b84648fe3)) (q (w 0x2be1df80af08fd 0x1ffe11b8393093d 0xf241e6828b07c9 0x196c164826487cb) (w 0x4f434942c98866 0x12c0b74693846e 0xe6c357481f81b2 0x16a1cdc3bf0782)))) (q (q (q (w 0x113433f482b8036 0x10fc22584429117 0xb2619182c88897 0xd72446c13d01fd) (w 0x1d9a12ec25d09ea 0xd762198435082a 0x8220ac13d0435 0x42c3dc81d70076)) (q (w 0x13d61e184428043 0x11a2356c03b0d59 0x1db422783f7053a 0x4c609887008ecf) (w 0x103a380c73b081d 0xcb4228473b856a 0x1ac4110488f81a2 0x12c07780d30162))) (q (q (w 0x4f411b85f102d6 0x101a069c4b90942 0x1ac61e1853f0a1e 0x75e0db81bb03ad) (w 0x15c2448c1030e19 0x5ec2a6489383ce 0x12c0778167112b 0x5dc2a6416782fe)) (q (w 0x57c0ac8810912f 0xecc1a8855c9133 0x154c173855a9137 0x227e0f28548913b) (w 0x30633e80c10ac1 0x158633e869f0ac5 0x153234fc3530a91 0x61429d464f8c9e))))) (q (q (q (q (w 0x179e2f384249143 0x228e2ab848f0aa1 0x152a452c1210eb9 0x226e44d88a78726) (w 0x79c2a745d58baa 0x123c2ca48a98aba 0x77c23545a98b52 0x22b624785569157)) (q (w 0x76a457c1070e19 0x5bc12880ef03be 0x22ce1f3846a9163 0x7020b0c22302c1) (w 0x228245ac489030a 0x69423c48a1891a 0x22e61538574916f 0x29a45dc0e10a95))) (q (q (w 0x15fa45ec3230656 0x4f443848939126 0x6941828442917f 0x123c07085209183) (w 0x2d405b84949187 0x2de2088718816b 0x20e20afc15f0861 0x1c3c12c48c581f2)) (q (w 0x8b43d446978d2e 0x169a3d4c0ed0e1f 0x1e5a1adc56506b6 0x16442a548c783ee) (w 0x18460fc86108b23 0x15d2464c3530ad5 0x1c32465c56501be 0xcac03b48cd83ae)))) (q (q (q (w 0x175a467c0c7019a 0x1d542ee48d185ce 0x22ba2eec2790f16 0x1e2e0fc875581d2) (w 0x9e438b83210e79 0x234e13c8346915f 0xf64332c4a30cc9 0x178e13c85e291ab)) (q (w 0x21d6346887508a1 0x179a0aec15d0335 0x210438645e787b2 0xd4c2d648418dee) (w 0x2ec28148d78ada 0x50e34581428a07 0x43e004810f0fa9 0x962345c84b0011))) (q (q (w 0x220afc19502be 0x65601c805b0f12 0x44e00281130fdd 0x27406a819501b1) (w 0x23663e780d88f13 0x36a46dc09d0226 0xafc40748dd809e 0x172e0b185ca901f)) (q (w 0x87a10ec2370439 0x8dc110421f846e 0x86e11b821a8443 0x1f8a2f8c2370be1) (w 0xea416743ab8756 0xe8e1d187c8859f 0x17aa3e4c1f710c9 0xe9417245eb891a))))))) (q (q (q (q (q (q (w 0xe96242880c85cb 0x22d22c2c0050b09 0x8dc37547e38482 0x70611c81c08dd7) (w 0x148234dc2370d35 0x8dc4404521846e 0x17ae11d85ea901b 0xe22172c48705c9)) (q (w 0x8dc20a43898752 0x70624481c08753 0x1eda17dc26105f5 0x1b3200fc731003e) (w 0x104c2194415914e 0x8b43a1825a8f6f 0x1d0e11780ed04ae 0x220612b8865845a))) (q (q (w 0x56c447c88f08fd 0x8c412c819b02ba 0x8dc366838d082a 0x22d61d6856702c6) (w 0xec417087271139 0x1404447838d101e 0x233c05d82370946 0x9640cd815d02b6)) (q (w 0x22d42c882311096 0x7e40f981fb0ace 0x1c9e1d681631102 0x1a5a3adc75b0be1) (w 0x7ce30b81f903e6 0x21941ef46178e4e 0x3b230bc61703fa 0x1a8a308c4bd0c22)))) (q (q (q (w 0x215a350c6a11076 0x36446d87cf03f2 0x1d8c0ca4727813a 0x27406a80d90e4e) (w 0x43a0cac1630c2e 0xbf442f461790ae 0x26434143818702 0x20ee01c805a901f)) (q (w 0x212604c884901b1 0xef442fc3710e99 0x167c413857490cb 0xf04439856a904f) (w 0x352439c34b06aa 0x157241dc0d91076 0x2232439c53110e6 0x112425b83e107b2))) (q (q (w 0x52c3f884830cca 0x16cc0768567046e 0x1a3405743e18b6a 0xa4c3c240af877a) (w 0x21cc41347f18c42 0x243f88624904f 0x236403d8099104e 0x13dc1ce838d0226)) (q (w 0x13b424184e70a7e 0x2bc0b182370a82 0x71c0ca817f07c2 0x7ec41481f904b2) (w 0x207a089c88103be 0x167a273c0ef03a6 0x15dc31283890fe2 0x1fbc3af81130cf2))))) (q (q (q (q (w 0xe741c684e707f6 0x120c25b853f09ee 0x5fc1f080af046e 0x7e412c81c7032a) (w 0x22040ef81fb1052 0x184444081f909c6 0x1d0c1ef40af9052 0x2be41480af03fa)) (q (w 0xfea089c0b30af5 0xd542b541958216 0x842a641fb8b56 0xe2609386ac8043) (w 0x15e21f0c6ab0779 0x3a444844e78fea 0x15de3b1878889ef 0x18462a68727015d))) (q (q (w 0x3b2389c7130ded 0x63c12d4727905a 0x18b441487268e87 0x99c07783ca8e4f) (w 0x184639386108fe3 0x18442a68577015d 0x2bc4168194815f 0x20f434b41958c22)) (q (w 0x6543c580af0326 0x40c01d40af8c22 0x15de0718550832b 0x184642b86bd0fdd) (w 0x1d7a34bc08b10b5 0x15620eec1dd00ea 0xebe0c283af0bce 0x152235ec0af0aa1)))) (q (q (q (w 0x1564268872783de 0x22c2e786bd0a9a 0x7b40f5883689a3 0x17cc2f5880b05d2) (w 0x128c45084cf0a3a 0x134429945cf830a 0x21842a444d1800e 0x13442f5c55101c6)) (q (w 0x111c22c44d1815e 0x179c17585cf06ae 0x1af42ac854d030a 0x1e440044357846e) (w 0x1552268c4d1088f 0x173e1a58351068a 0x15cc04580df0ac5 0x37e01c80bb01b2))) (q (q (w 0x36405d808b0abd 0xd5c2f3c0e301c2 0x134401c80af0aa2 0xebe1d7854c8be7) (w 0x12840b786750439 0x12ac0ef82470972 0x876025818511aa 0x87400480b90af5)) (q (w 0x1a0407080b101b2 0xd5c2a683af0be6 0x2bc11b84d10aa2 0x13c4298421d8ab6) (w 0x159c2aa85d306af 0x36c2fa807b0116 0x87411b83ad009a 0x14ec0a883a4875f)))))) (q (q (q (q (q (w 0xc6c26f877b0932 0x235422c81ed03d6 0x1d7a0f5c4a30a3a 0x150428383cb01de) (w 0x2741a382670ab2 0x10541a583510aaa 0x7aa0f6c0070176 0x142c36682e905d6)) (q (w 0xebc11b81ec83d7 0xd1c3f881dc83db 0x155400480970b9e 0x15440f5834b06a2) (w 0x2bc2ac85410a0e 0x220f5c1ed046e 0x7b610e8791095e 0x2ec07080e30abd))) (q (q (w 0xc6e003869701be 0x2921d2c86d0b25 0x164414fc0a9053e 0x19442581d50206) (w 0x77c004807100d6 0x7b418d835111aa 0x2bc11b821d03d6 0x212c02c86a083ab)) (q (w 0x19e400480d900e6 0x212c2bd43af8aaa 0x7542cc800901c2 0x7ac0f6831b075e) (w 0x15742ad80af043a 0x7ae02685f483ab 0xc3c130831d1089 0x87618284f483db)))) (q (q (q (w 0xc6e003809d0a65 0x14c403d80070a65 0x15541a885d309e2 0x7b60f686a2882b) (w 0xc6e11b831b0829 0x13c4298807b0c79 0x7ac2aa83510ba6 0x9920f5c31b046e)) (q (w 0x6440ca431b8a6a 0x7ae0f58446832b 0xb5c12f82c10d51 0xbbc18d42c18a86) (w 0x1d437e441584c6 0x111e44d855480eb 0x111c04e86e103d9 0x128c2eb850105c2))) (q (q (w 0x18640f580bd046e 0x27442e444783d6 0x7ac22383510aaa 0x155411b85d4888f) (w 0xcbc1d786be88b3 0x11640358071000e 0x7ae0f584470172 0x10602080390925)) (q (w 0x17aa1d7c0e30a91 0x37a223c1eb015e 0x154206fc0390bce 0x2405c84599176) (w 0x7ac057844701be 0x54a0f5c55d01bf 0x7a02bc10900ae 0x1dc067401f800a))))) (q (q (q (q (w 0x9c61b18270819f 0x1d52223c46f08c9 0x77c40641318262 0xd542b2446f80f6) (w 0x13d606e854a89a3 0x17942eac625077d 0x17ae00182ae8bcf 0xf022f9c0890d05)) (q (w 0x15542f385e506c6 0x17cc00445e7874e 0x18f61f3876a8c33 0x179233ac6e708fd) (w 0x187e36185e70c3e 0x1b0c2f382ed07c1 0xe9c2aa861f0bca 0xe9e15782de85db))) (q (q (w 0x2404d873101b1 0x2b40de807887c3 0x13d42a445e5814e 0x128e17684a289eb) (w 0x17e22f3c5610b0d 0x81411545f985da 0x187e0c6854c8457 0x20221d7c3af0aad)) (q (w 0xfcc3b84679832e 0x1a0e0aa81428d03 0x202234bc2ed0f89 0x2022105c20b0d6e) (w 0x8243a1418f831e 0x169a35bc0ed0d43 0x166a35ec5930912 0x1542301c6470c06)))) (q (q (q (w 0x123c2cd4647875e 0x12142ae46c38916 0xd8c31246fd8ab6 0x17b62f6859a8e63) (w 0x154229dc2ed0a75 0x8ec25a474389ea 0x9f408683d4896b 0x1506176854084fb)) (q (w 0x1d562a884890ab9 0xcca367c2ed0d9d 0xbb41db433385da 0xece17683b2876f) (w 0xed21c2c2ed0709 0xbb41d843b585da 0xcde17683368763 0xcd219cc2ed0671))) (q (q (w 0xbb41c5433585da 0xb4617682d08717 0x1b32169c2ed05a5 0xbb426a46cd85da) (w 0x116e176845a89ab 0x14fa255c2ed0955 0xbb42e9453f85da 0x120e17684828ba7)) (q (w 0x1baa000c2ed0001 0xbb415b46eb85da 0x9be176826e856f 0xe1a2ebc2ed0bad) (w 0xbb42ec438785da 0x148617685208bb3 0x11e224fc2ed093d 0xbb40e0447985da))))))))) (q (q (q (q (q (q (q (q (w 0x142e176850a8383 0x1ffa349c2ed0d25 0xbb4358477185da 0x101617684048d63) (w 0x230a34dc2ed0d35 0xbb43f1478b85da 0x1f1617688a08f23 0x23523f1c2ed116d)) (q (w 0xbb433247f185da 0x2be17680ae8ccb 0xe9206fc2ed01bd 0xbb40ea43a585da) (w 0x1fd617688d083ab 0x7aa20fc2ed083d 0x13c419b41eb85da 0x1bcc00187da85db))) (q (q (w 0x7408a43379046 0x5dc3cc81788fb7 0x6e00d801e8f33 0x36200fc20d0e55) (w 0x2da3ffc8590cce 0x104c38c40b785ee 0x77c0bf802085ef 0x8612784b5049a)) (q (w 0x21f2127c2c90781 0x25c32b41a98352 0xed415d84228593 0xaee17485010a3a) (w 0xb8e17183910769 0x13da174c7cd07ed 0x18426b43b58252 0x4640b540618626)))) (q (q (q (w 0x12d620987b08627 0x1a8a26bc44d0e0d 0x3fa32bc0050a36 0x12e445840ff8626) (w 0x1b7c06a431389a6 0x784112824a8dbf 0x4dc09d849501ca 0x5bc0b680f101ee)) (q (w 0x3c611c84d30972 0x4de1de8653014d 0x1baa09dc23b0f89 0x14f4169416d827a) (w 0x9920b7c2e7076e 0xf4c3b481230fae 0x37c2ce423987de 0x14f617a82f6892b))) (q (q (w 0x1e3a367c3050d9d 0xc141c5476989e2 0x1f160c8854c8f63 0x18923e6c8630a99) (w 0x3b2138c69904e2 0x12fe2098465097e 0x165a138c2711145 0x1b0e36185b3091a)) (q (w 0x12ec2c347d78c42 0x1f5a404c8ad0b32 0x12ec2c5427184e2 0xd9445147d78b62) (w 0x5d41ea480b84e2 0x12d4346847e903f 0xfac40f819901d6 0x178c2088433085e))))) (q (q (q (q (w 0xc6c312826504f2 0x180c17a835f06c6 0x9c6138880b0c92 0x51c001805110a5) (w 0x123c2cc4051828a 0x55423f41458b62 0x9cc2a145e38826 0x4f4077889684e7)) (q (w 0x1284284821f0792 0x2cc1d184fd09f2 0x165c2b983050786 0x154417a88ac843f) (w 0x13e61f987808747 0x10d420883f10e45 0x1cb227ec4330daa 0xcdc23f4723896a))) (q (q (w 0xfc41f3842908c2 0x12fc217433789fa 0x13e41388723066e 0x11da230c7550746) (w 0x1a64312841707e2 0x11aa230c75508c2 0x1c0429244298852 0x123c2c581e303c2)) (q (w 0xf0c34888c088ef 0x202409e84770b0e 0x52c0c6854d1082 0x11a4222844f01da) (w 0xafc1dd85a9028a 0xa8c38f82af0562 0x1c6421786f307e6 0x13f42308429082e)))) (q (q (q (w 0x114c13884190746 0x12342ad414b8eaa 0x52e2a8814b057f 0x5f42a643a38f26) (w 0xbd41d185d4882f 0x2dc13244298c92 0x2de17a836f0de6 0x1954331817507a5)) (q (w 0xbdc2088265064a 0xb6c27e83e70e32 0x52c1d184290de6 0xf9c1e8446184e2) (w 0x162c24785fe88ef 0x7dc443853902c6 0x77c1e284530832 0x104c44c847e897f))) (q (q (w 0x13cc26184bf01da 0x8e41e9878f01de 0xf9c32a847704ce 0x170c13885a90696) (w 0x52c33f832505de 0x11de0f2858a8473 0x18d42a688411012 0x118c10f848f0ad2)) (q (w 0x88c0ac843107ae 0x104c2f1847f104a 0x10641d180eb01ce 0xc9413885a908a6) (w 0x14a225fc1450296 0x11dc3eb40138026 0x15a431a854d0dee 0x8cc028821f091e)))))) (q (q (q (q (q (w 0x3b423f8223036e 0xf5c1f98427085a 0x16a4229841908ce 0x4a423a41b7828a) (w 0x45210fc1bb01da 0x5e4076801d03ee 0x202200ec7ed02ae 0x14400e854d0df2)) (q (w 0x118c10f847f0856 0x106425f81b703be 0xbbc1bd85c308a6 0x118411c867f064a) (w 0x9c40a583a3016e 0x18ac361401d8852 0x17c440c878e80a3 0x12c353854d0b7e))) (q (q (w 0x165416b82db04ce 0x1441a58271091a 0xe8c301814b06de 0x742ad801d0d86) (w 0x104432884fc803b 0x1460a5827105de 0x13ac01180b10c7d 0xd2c3d282670fbe)) (q (w 0xbd420a8720816f 0xe8c13886490c06 0xc1405b4157803a 0x742aa82a3016f) (w 0x1df402882710296 0x55c0a586af0746 0x1544246855b003a 0xe8c0a5836f0c56)))) (q (q (q (w 0x1fc009423382ae 0x1974298878f035a 0x87a009c30509da 0x102423f81b708c6) (w 0xf0c00985110802 0xabc2b4802d097e 0xbbc188832506e6 0x1224151834b0bc2)) (q (w 0x9c42d486c302ae 0x52c00e877d028a 0x8cc2a8848f0746 0xabc05b80508027) (w 0x16a43be80130e3e 0x9c40ab82330d86 0x7415183a30296 0xabc01e87828027))) (q (q (w 0x1b0c11c87190822 0x4e009801d0c92 0xdbc30182f50e21 0x4a016c0130296) (w 0xe8c315403d877e 0xf2009c02d0026 0xe8c00e80130efa 0x19142ca40138296)) (q (w 0x1f7c2f58774803b 0x13ba016c54306d2 0x1c943a784090e66 0x148a01ec3c304d6) (w 0x14624080f9034a 0x166424486af0b71 0xdbc3aa407f9146 0xee43a640b79146))))) (q (q (q (q (w 0x161a05bc0b71146 0x228a0a2c5630102 0x179a0a5c0b70e22 0x2dc1df40c18182) (w 0xa743b541579146 0x55a0d6c2650d56 0x228c00981ad0732 0xf400e41578296)) (q (w 0xc6c12f836300fe 0x52c05b834b02ae 0xdd400986bd1146 0x1542009c0b71146) (w 0x4e009801d857e 0x29a01ec5fd0a99 0xe741de407980f2 0x2de1a0846480ff))) (q (q (w 0xc2a0a5c6131111 0x52c45141579036 0x10d2009c013003a 0xbdc076401d87e2) (w 0x1bfc22785530cfe 0x1d220d6c70709ae 0x13e43b941b78946 0x10bc23584650826)) (q (w 0x87c1f98536843f 0x8e6385821e8467 0x11fc107831f0e6d 0x17d4132844d08d2) (w 0x1b8416d871f055a 0x8e425a8009009e 0x87c1f883f30466 0x146c3bf833684e3)))) (q (q (q (w 0xafe21986870e1a 0x21c1a28069014d 0x21e1f9820f066e 0x11041e181a50b19) (w 0x2541a282ff087a 0x11a422282dd0fba 0xfc41f9802b010e 0x17c402585410cba)) (q (w 0x16042a68483096e 0x87c0c68271057e 0x10cc0bf8239096a 0xf1a043c0130466) (w 0x99c138c5590786 0x12dc2f8804b05ba 0x15342a084830a0e 0x87c1eb80130b02))) (q (q (w 0x8e4219818d02fe 0xcdc38942bf8466 0x10cc2ef818d096a 0x21c00282bf0356) (w 0x21e10f82330472 0x99c2a0850704e1 0x1fe41eb80130a86 0x113c23481f70822)) (q (w 0x54a119c21f010e 0x10cc0cc87bb00b2 0xcdc2ef81150466 0x6ec0fb80eb07e6) (w 0x87c043844f08d2 0x87e1828338810f 0x15e2043c1ad010d 0x127c00985970a0a))))))) (q (q (q (q (q (q (w 0x1ce422686748467 0x133a11cc2f30cfe 0x35a138c24d0946 0xb5e00182bf8082) (w 0x24185c04f0c12 0x6ec10785850be6 0x11c185820e8377 0xebc2cb404781d6)) (q (w 0x11c07682070b22 0x19d411c838d0466 0x1b2c21681df0376 0x133c373846508d2) (w 0x4c0b184a31116 0x1fe417782f505c2 0x6ee001865e808f 0x10b40bd87ad079e))) (q (q (w 0x153402c888b08ca 0x20fc0bd4047808e 0xc1d3420780b2 0x1d7a107c777004a) (w 0x22119c0050132 0x8e615784930592 0x1c299809d057d 0x119410782330472)) (q (w 0x19dc30887ce841f 0x81c107804f00aa 0x119421682ef0cfe 0x21c445804708d2) (w 0x21e2a98047835a 0xf420d6c1ef0ac9 0x120a103c7050522 0x127422b420f893a)))) (q (q (q (w 0x6da11cc483036e 0xa9c16842bf830a 0xc2e3e3853e85a3 0xc46417827b10c9) (w 0x1e6130829700f1 0x5da18dc5130905 0xeda0bcc1790fb6 0x13340bd433785ce)) (q (w 0xf921b1c0590fd6 0x13a42e941c98392 0xdce18283a486df 0xe8e18282a70715) (w 0x137a1d3c6fb0b31 0x13fa1a6c34d069e 0x14bc36c43cf86de 0x200412b43e5899e))) (q (q (w 0xbb42e943f384b2 0x67401d42ed84d6 0xc6e18d8406884f 0x1962214c6f10955) (w 0x1baa215c0e70826 0x6140b54441834a 0x118644e855688af 0x11d62d1821d0b3d)) (q (w 0x87a23bc3c30b61 0x1e741ba448184d6 0x1e7435a44898c42 0xe6415744a385e2) (w 0x12fe2988594896b 0x1552107c20f0849 0x174a176c55905da 0x16ca266c0130ffa))))) (q (q (q (q (w 0xe4c24f44d791ae 0x11a4190830e89d7 0xbe41bf44ef8f0e 0x22cc36a83250cb6) (w 0x1b1c30543258caa 0x1abc235437f80b2 0x106001804089e7 0x1f7a27cc10b0a99)) (q (w 0x7f40c5433d867a 0x70c1ef44ff815e 0x7f4081884d01da 0xf7a0e1c4ff015e) (w 0x96c057863303ae 0x70e05781fd0386 0x40e07681030d59 0x75e16f82bd05b9))) (q (q (w 0x484076815907bd 0x210c05742bd815e 0x7f439542bd857a 0xaf407480af09ff) (w 0xaf446683de857b 0x2be0e180af03fa 0x41c12a84710e11 0x3a438641c38242)) (q (w 0x1bf40fc81c303f2 0x1bf405741c3815e 0x2bc0e184fe815f 0x42c414870c83f3) (w 0x1d9c076425583fa 0x70c0fc818b04aa 0x155a057c0af03fa 0x18920c5c55d090e)))) (q (q (q (w 0xbd431083bf0f26 0x166410e85948387 0x426084854c83f3 0x11e1668369008d) (w 0x4a043c149010d 0xe741df41fd8dc6 0xaf612085e884ab 0x37a19bc48b066d)) (q (w 0x122c15d40df890e 0xf7e11b85048577 0x1bca22bc23b08ad 0x8dc3c544718e3e) (w 0x13fe0028610890f 0x1e224ac0130929 0x16442840798536 0x8624680208a0b))) (q (q (w 0xc4a20fc48f083d 0x8c19e423b8476 0x37e22980de8627 0x5ba19ec4850fe1) (w 0x7dc3b3416f8916 0x123624587f4890b 0x153204bc0970cad 0x10ec438448f8c6a)) (q (w 0xd4467438b8716 0x122e24585568877 0x2ba288c4af0a99 0xc1418540af83e6) (w 0x116e0f4845a83e7 0xcca28dc15502ed 0xa4031433384d6 0xc8c2e1879a8a47)))))) (q (q (q (q (q (w 0x1634040856a8a4b 0x155a294c333066a 0xa84055445988b2 0x2fe14680be8543) (w 0xeaa146c473085d 0x1892272c3d909ca 0x3a410486d70a46 0x148e1cc8395073a)) (q (w 0x18941cc87531065 0xa6421683f68a6f 0xe641ca882087ef 0xfdc1e04543877a) (w 0xef422380e70a86 0x111e29b83bc87ef 0x150e13583c30df5 0x29e05681bd014d))) (q (q (w 0x16062ba82290b25 0xdce00985f906e5 0x153a2c2c13d0d35 0x8c4109458b815e) (w 0x8742db4213815e 0x541e3459f8b5a 0x15c40578572802b 0x1a6a2b8c1e903de)) (q (w 0x1b322d4c0b30452 0x15c42af45ad914e 0x16fe14484de8ae3 0xf2608f81190791) (w 0x76132867f0039 0x6ea2eac3510bad 0x1640be85ef004a 0x177e09e82bc8377)))) (q (q (q (w 0x221a2f0c6e111b9 0x48633d88110242 0x1542099c1330dd1 0x5fc0db45e3815e) (w 0x17a610e85588bcf 0x20d22f5c69d036d 0x5fc0b045ef800a 0x6c20b0c251049a)) (q (w 0xc02b41b1813e 0x1ff411c850a80af 0x17ba285c1850486 0x2cc3d8408f811e) (w 0x75c13245f9854e 0x17f61b283c083af 0x16c20ebc27903ad 0x1d8c13f45ff9192))) (q (q (w 0x22643cc46038216 0x6f4063415582aa 0x184e111871c8c23 0x12ba127c24f077d) (w 0x39c1c446218176 0x18ae10081d88713 0xcc400082b70699 0xbdc1f382068663)) (q (w 0x6d60da862e8c67 0x197a070c0e109d5 0x1712275c2df0086 0x171614184930086) (w 0x35a29ac25f0a69 0x2cc2b9443b8876 0x18d62e585f08c5f 0x13640d183030885))))) (q (q (q (q (w 0x1c0428a85170922 0x53c08e841d081e 0x1014145802f001e 0x12ac25c883902e2) (w 0x14fc33784830a12 0x3e1e1831b056a 0x1532017c1750a99 0xdbc167417182a6)) (q (w 0xb0c3a982fc82eb 0xe3c1c886368347 0xb0e245855a8517 0x21aa044c08900f1) (w 0xe6a167c5690102 0x1d42181c39705f2 0x217a1b7c14b0e62 0xe5e417814b0c4a))) (q (q (w 0x35406b87d11055 0x1ac050440f815e 0x2bc207852d1076 0x2862c5801280d7) (w 0x103e15e85c91189 0x5240c5448b8d8a 0x136612c80128317 0x21a228ac2f505b5)) (q (w 0x70c2a94517840a 0x62e0c580128b93 0xbcc16045c98b92 0x96214ac3f9052a) (w 0xbce0098037085a 0xdc1e0829d0c49 0xefc179818b0026 0x4c271818b05e6)))) (q (q (q (w 0xbe41fa8436806f 0x62c1ca847d0c4a 0xbce0098037032e 0x65c3d3875100d5) (w 0x172416681630026 0x4c11880370316 0xdc0cb84d905e6 0x62e37e80378026)) (q (w 0x1440ef84450915 0x143c201841b0976 0xaf41e1840f0966 0x22941e9405188a6) (w 0xb0e01b82c2857b 0x95a0aec15d08fd 0xfbc0cd83f708c6 0x66e00980af057a))) (q (q (w 0x5fc09e80510ab1 0x58c01b82c30336 0x1aa028c0a109b2 0x2861de837906ca) (w 0xa64035820d08d9 0x11ec31281a30772 0xdd400982310142 0x14401b81630912)) (q (w 0x1ec06c40378586 0xde01b818a80a3 0x153426c81930df9 0x1e5a035c013006e) (w 0x18b42a640a1840a 0x66e00980370317 0x1ac0cd81fd04ad 0x13142a6406b8026)))))))) (q (q (q (q (q (q (q (w 0x1ac116822f006e 0x138c035419b8026 0x1fb412d406b8026 0x4c01b854d00d6) (w 0xe6413940138336 0x1ae1d78144806f 0x83a0a2c3af0ac5 0xe9c2cd419b8026)) (q (w 0x4c03d84d483fb 0x6940b48428840b 0x1ec00982410882 0x12c06b80d90162) (w 0x83e11588ca841b 0x836057820d0a9d 0x92a120c01304a1 0x4c1db424b8026))) (q (q (w 0x9ce00983b284a3 0x108a14cc01308b9 0x4c21042c38026 0xe9e00983b085e7) (w 0x1092126c0130499 0x4c30643b18026 0xede00986cc8767 0x12aa1dcc01309a9)) (q (w 0x4c2a043ef8026 0xfe6009853e87eb 0x120a207c0130ba5 0x4c368441b8026) (w 0x108e00985448843 0x175a212c0130d2d 0x4c40944298026 0x11b600985d888bb)))) (q (q (q (w 0x127a23dc0130a41 0x4c23c447d8026 0x120e009869288f3 0x1dc2245c0130a75) (w 0x4c358449f8026 0x101600984048957 0x1992259c0130fc5 0x4c0ea44bb8026)) (q (w 0x7ae00981ea83ab 0x1b3a171c01305c5 0x4c0db44c58026 0x8ee009823a836f) (w 0x1102078c01301e1 0x4c1ef44418026 0x8e6009823887bf 0xf3a18dc0130635))) (q (q (w 0x4c17643cf8026 0xc2e009830a85db 0x16a226ac0130b59 0x4c13844d98026) (w 0x138e00984e484e3 0x116a0b6c01302d9 0x4c2f3445b8026 0x1486009858489cb)) (q (w 0x17aa15fc013057d 0x4c285453b8026 0x7ce00981f28a17 0x3820b0c01302c1) (w 0x4c2ea40e18026 0x3e009800e8a7f 0x1542009c01302e9 0x49405541759152))))) (q (q (q (q (w 0x7440368067000a 0x1b403382a080db 0x804463846b0356 0x35405c845880cf) (w 0x2ae02987bc80db 0x21c2092c49b07e9 0xa9c1c541d18786 0x49609285388543)) (q (w 0x12ba1c5c0ef100e 0x1341c5817d007e 0x1506046889e8717 0x9f42a0838b0011) (w 0x40213ec243012a 0x352080c41b0786 0x55c376438b80f6 0xe1c45c838482af))) (q (q (w 0xe1e236857a870b 0x6841d481b30615 0x20e20d9c3ef0942 0x4b41c4446d87b2) (w 0x3a60748484825b 0x161a1c4c5c308fd 0xee2242c599118a 0x6940b64541834a)) (q (w 0xdf61cc837c8a8b 0x15322c2c0b30989 0x13b41fa45a980a6 0x1e7c23f45ad8a62) (w 0xd0c03485e48b93 0xe54148829b06d6 0x2342e1807f0c4a 0xe6c3ce87d880d3)))) (q (q (q (w 0x15440ef81608523 0x10dc334815b08d6 0x39c075847d05c2 0x5861f784d307e2) (w 0x104c21b88ab09c9 0x2c4259434387e2 0x3ac108801686d7 0x130200bc0e7038e)) (q (w 0x159c035880d06ae 0x5e0e38555002e 0x31c1c680b10989 0x5640ad845908fe) (w 0x12f42aa84130e82 0x3ac00b826108a2 0x5e0a584bd100e 0x1ae06a807b0a81))) (q (q (w 0x56422c847f0186 0x3ac13084510e82 0x30e25e88070826 0x1144063c82508b1) (w 0x84625e841301d6 0x30c108832d018d 0x52c25e8413002e 0xa5c146847e802f)) (q (w 0x104c4128235053a 0xa32061c0eb0d1a 0xc8c1be8265053a 0xf5c25d40c78b86) (w 0x31c23f81590862 0x5c1a5868d0aba 0x12f4403841301d6 0x31e11a8458802f)))))) (q (q (q (q (q (w 0x31a0acc39904c9 0x5a063c36f045e 0x1cfc39e426186de 0x30c447839f0e72) (w 0x104c075815b08b2 0x1a3445782fa851b 0x116214bc0eb08fe 0x10ac1088297073e)) (q (w 0x104c14687b70e82 0x5c0638261097a 0x71c25e8174802f 0x52422c4017802e) (w 0x5d600b8235018f 0x8463e5864106e9 0x5a0bac01702ea 0x1fa400440c7818e))) (q (q (w 0x33405880bb02da 0x7434242618f56 0x1134130815b008a 0x155200ec41308fe) (w 0xc2c17f83050e6e 0xdec1f88465088a 0x69400e83a10e72 0x201c0ba80e3028a)) (q (w 0x154400b8149018e 0x8442ab80170292 0x172440a4017802e 0xe7423f844d05f2) (w 0x16c200ec2350826 0xfbc21484b90bbe 0x5fc0c6854d0eba 0x117c2e486db05c2)))) (q (q (q (w 0x5c07381c70696 0x11fc2268149100e 0x1d4c0ab40458826 0x38e0d281f2818f) (w 0x31e16680c70aaa 0x39c408818d110d 0x55c2a3855482b7 0x31c1fa87e10cba)) (q (w 0x11404382cd02b6 0x71c23f8445089a 0x8d42098149100e 0x5842cb4045803a) (w 0x1ce40a484130686 0x740a48807002e 0x155a063c045071a 0x31c170838d08fa))) (q (q (w 0x740a48807002e 0x13b416740c7808a 0xdec2aa83f5076e 0xe84063834b06d2) (w 0x201c00e8045071a 0x30c00ec0170292 0x1ce439f83e8808b 0x1cdc2b040c38826)) (q (w 0x1ec0d288070772 0x201c07140c7868a 0x30c23f8445097a 0x1552071c413046a) (w 0x11425e80e3018e 0x7407584510642 0x104c11a80c308fe 0x30e2ef85b8808b))))) (q (q (q (q (w 0x30c0e085df0b31 0x15340bf83ef0972 0x201c02287b50856 0x7600e8017097a) (w 0x164c2ba822904e1 0x201c10280d4808b 0x5dc07781248187 0x8842a68135031a)) (q (w 0x201c06180b10a8a 0xfe2061c1a5097a 0x30440380c30992 0x1172061c4bd038e) (w 0x114261853902ce 0x31e40383ef036e 0x15cc1cb849f0b2d 0xe5c07085b481c7))) (q (q (w 0x38c06381e71126 0x201c00e8017038e 0x1d6a00bc0c3097a 0x15141f780b10972) (w 0x201c0bf818d0a9a 0x17cc16a8110818f 0x38e05880d70c16 0xd8c088c1410c95)) (q (w 0x5c07185450a9a 0x10ac219843105c2 0x12f420981c7018e 0x74408940178186) (w 0x201c20d84410a26 0x21c22f83888187 0x5e40aa81350186 0x56c25e801d01ce)))) (q (q (q (w 0x10c421981c7002e 0x141c46240c38826 0x15342a283f50226 0x7421883d70186) (w 0x5c0ad84bd100e 0x1012061c1c70826 0x151409e811301f2 0x30c0bf818d0a9a)) (q (w 0x56c25e8807003a 0x5e0e38413002e 0x149c28681c90895 0x7840f184a70932) (w 0x30e059857e803b 0xcac054812f1179 0x73400881ca8153 0x20340ef86e48023))) (q (q (w 0x20411b83ef0986 0x15542a480af0a9e 0x165a063c39d0c8e 0x38e1ce81450aee) (w 0xe7c3df830f07c1 0x184421d4125818e 0x49405d8859006a 0x8c406387bf0dca)) (q (w 0x31c1d780e2818f 0x38e3a180c7873a 0x2041dc80a30b59 0x14dc2aa8237034a) (w 0x152407180af0a9e 0x2042c885568103 0x8dc2c24081818e 0x28e2bc838d0aaa))))))) (q (q (q (q (q (q (w 0x82410185450c99 0x3b43298672818f 0x95c12d822f045a 0x23406a80b1018e) (w 0x2bc2a780810146 0xe9c307840e8147 0x214004804f08c2 0xd2c1b580d501ae)) (q (w 0x4ac0cb8583018a 0x8b407680270d42 0x95c12d8223045e 0x2bc2a78081071a) (w 0x2032051c4590146 0x31626180d500f6 0x153403580b10a89 0x80c3f380ed0c5a))) (q (q (w 0x153c05181df0412 0x1ae0408459015e 0xfbc25c820d0be1 0x9642c1854d02fe) (w 0x28e057822f0c5a 0x28c07685230101 0x28e040806b0e1e 0x12e405885cb0eb5)) (q (w 0x1ab41f784c50a9a 0x21409b80d4818f 0x1f9c0638554824b 0x18c03481230252) (w 0xddc302882f0052 0x2041c680ed02b2 0xa6051806b072a 0xc1420784fb0709)))) (q (q (q (w 0x1a42aa8623071a 0x29c045854f100e 0x5641bb86050536 0x1ac01483950146) (w 0x49400440298102 0x14044406981d6 0x22c2a0854e8113 0x1a4003807900f6)) (q (w 0x18c0ef87e70112 0x5641bb86050536 0xe54040802901d6 0xc14137402980d6) (w 0x1a63df800880c7 0x157c2b483930b09 0x1c3c350863880d7 0x14c086817c80f3))) (q (q (w 0x22634f855680a7 0x634459878d0e0d 0x79c12640a38322 0x31e1b38736814f) (w 0x4360f38351083d 0x174204fc09f0bdd 0xce42aa4125809e 0xc7418f83bc8253)) (q (w 0xc641e0412b85e2 0xcec1e0412f80de 0xc32095c12b025e 0x22419a412f84c6) (w 0x8dc2aa840f09e2 0x4ae09582ff00f6 0x4ac19f87850ccd 0xabc02787828257))))) (q (q (q (q (w 0x1bc095808d025e 0x99c19f81288257 0xb7a094c2ff00f6 0x103c2788129024a) (w 0x1be095806f046e 0x49611180b10a41 0x1b0412d87ed01d9 0x1c5c03788d28253)) (q (w 0xeea095c36900df 0x22c3154037806e 0x16b42228764825f 0x165209bc30b0772) (w 0x1ab42a6414586e6 0x6140c1870082ab 0x143a24157829e 0x1604980b9000e))) (q (q (w 0xa6205cc0dd07bd 0x17fc2d540dd87b2 0x8dc29f85a682b3 0x58611b840e82b7) (w 0x9420b3c23707dd 0x8dc214417586a6 0x5e6442870c82ef 0x636037836d0bb9)) (q (w 0x6464198399077d 0x9020b5c23702d5 0x8dc1254197846e 0x72e11b824c8393) (w 0xeda0e6c237039d 0x8dc1dc41cf846e 0x81611b83f48407 0x106a106c23707f1)))) (q (q (q (w 0x8dc2104211846e 0x8d611b8422845b 0x122a120c23708f9 0x8dc255424b846e) (w 0x94611b8404849b 0x1232130c2370679 0x8dc20f4263846e 0x3fe11b80fe84df)) (q (w 0x6da010c2370041 0x8dc33841b7846e 0xa5e11b83e4851b 0xc6a11cc2370471) (w 0x8dc1e74299846e 0xa7611b82ec8537 0x1172167c2370615 0x8dc26a42d5846e))) (q (q (w 0x9c611b827085bf 0xafa176c23708b5 0x8dc29d42bf846e 0x7ce11b81f285e3) (w 0x3820cdc2370335 0x8dc00740e1846e 0x4e11b8012801f 0xe1a185c2370a7d)) (q (w 0x8dc022430d846e 0x43611b810c808b 0x1502053c237014d 0x8dc2d6430f846e) (w 0x1ae11b806a8633 0x6ca080c2370201 0x8dc00841b3846e 0x4de11b81368023)))))) (q (q (q (q (q (w 0x11a0a2c2370289 0xc0c3e540478292 0xc0e17a84a2846f 0x5b218dc0070875) (w 0x15c42bf41a7834e 0xc7e09d855a863b 0x67605783b50339 0x72a08ac0e70229)) (q (w 0x72e0b384d31152 0x2e130800b0795 0xc8641c85090421 0x1d62191c0830661) (w 0xec4161811f0816 0x4fe154813e8657 0x15542b686150cc1 0x124402e808300fa))) (q (q (w 0x90c2f68225092e 0x142432e801c80bb 0x8140db83c3044e 0x1f60e0824b0422) (w 0x90e2d381e90ac9 0x1b7a154c8050011 0x91c10d432d8fca 0x59c24d84a1101a)) (q (w 0x54a198c1a5040a 0x40208ac147022a 0x88c0b941538812 0x694058821b01ae) (w 0x163a0b9c1350882 0xa3c1f14335834a 0xecc0cb8337035e 0x1ee2147c4cf0a02)))) (q (q (q (w 0xa8411041b5836a 0xb0c0a8828e8543 0xb2c23f41518762 0x6f40df85c701a2) (w 0x1b9411882130a3e 0x3462c880af0102 0x69425986130405 0xe4118831a837b)) (q (w 0x1efc115801b0012 0x155c06885910ffe 0x36403d81bc81a3 0xd7c43b80c8837f) (w 0x34404083bc8427 0x8ae0c880d08103 0x111423f82230965 0x2c4062423185da))) (q (q (w 0x7a41a5823102ce 0x8ac2e182c5018b 0x2041b286ab0aba 0x3442a480af0a9e) (w 0xd1c00c81328103 0x8243394019815a 0x2b603280ed0f4e 0x198430480390c31)) (q (w 0x3b4372802681a3 0x2b4068805b0c4e 0x19843048039011a 0x96443a815c804f) (w 0x39c11784bd003e 0x1a9200fc08d004e 0x7c06580290742 0x204387808d0cc2))))) (q (q (q (q (w 0x1f940568008803f 0xe4046801f0c5a 0x20438786610c12 0x9e28d8258803f) (w 0xfca040c6890a99 0x1e1c1a440ad8d06 0x6c06c40cb868e 0x20040be401b8136)) (q (w 0x7c3a1409b82f6 0x39e00f845881a3 0x35200dc01b00d1 0x191c046801b0176) (w 0x172a00fc0e7003e 0x1fa034c17f0866 0x216433080350426 0x31a00dc01b0176))) (q (q (w 0x35401c80bd00e6 0x6c068808d0c12 0x91c187401b803e 0x98c2b6401f8966) (w 0x18041a587b30aca 0x31e0ef801b08d6 0xc601880330531 0xce08d811902d5)) (q (w 0xeca068c22701fd 0x30410140e7844e 0x18c256828a8233 0x5dc278878f050e) (w 0x1562031c161039e 0x11840bb411b846a 0x57615c854c8267 0x15720b5c22306d5)))) (q (q (q (w 0x98c2db417b8616 0xcd42cf41e98b46 0x5da104c20d0cde 0x8d42a9421385d6) (w 0xf6c26f422b8ab2 0xc1c18082a50002 0x14c42e082e7078e 0x13c4274826b0666)) (q (w 0xf0c102850702c2 0x26e04d87b88003 0x16ec2dc82e70535 0xb840bd422f8b4e) (w 0x4625880108463 0x26e08581b50135 0x173a123c1ef0171 0x42048c09103ba))) (q (q (w 0x12c0be4287822e 0x169c048835a8517 0x3bc025828c8123 0xae61ea82dd054b) (w 0x155207fc13d01fd 0xb0e1a5835100de 0x1474173828f0761 0x240478564851f)) (q (w 0x5e60ef81ef02f2 0x169c1a880910aa9 0x13dc07584268123 0x9bc0ef81790e1a) (w 0x169c2d2810b0122 0x8940c480108123 0x39c1474011844e 0xcfc0ee40e7899e)))))))))) (q (q (q (q (q (q (w 0x4600880a68217 0x15320bcc1390435 0x77c005426f8bde 0x7b40ee807501de) (w 0x752005c09f0d46 0x1e4400841d5813e 0x16340d281c103ce 0x126c21284cf0b6e)) (q (w 0x1cec14c4011840a 0x14ac22582170806 0x89411384990a32 0x100a147c2050cba) (w 0xc8209cc139029e 0x6dc147811d022e 0x153208bc3c304e2 0x28c331405780ae))) (q (q (w 0x18cc31e86d51166 0x65a051c3e7040e 0x6a208ec1e30312 0x42c1ea414f83ee) (w 0x6260ff84f68217 0xf0c08b81390039 0x14740a8824a832f 0x65c03e4151884a)) (q (w 0x6a61a58132832f 0x1be037836103ad 0xbf20ebc4d10b4d 0x84a0ffc3bf0d92) (w 0x75c06e420786b2 0x16942d185a70486 0xdfc15486ba81bb 0x95a109c60b00b2)))) (q (q (q (w 0x2c411180d508de 0x90e0d285450752 0xaa60b384a10986 0x6fa007c00f0995) (w 0x182c02c81bf8162 0xb2e2d780d480b3 0x1ec12b816b01a9 0x69429c81cd03be)) (q (w 0x164121854c82d7 0x1660b384a10986 0x182c0dd803f0425 0x35c0928258807f) (w 0xa34128804b02fe 0x49609e81670972 0x2212bc70f0d6d 0x1642c542598a06))) (q (q (w 0x6cc1c1822085db 0x6ce0b384a10342 0x3943e180b5034d 0x101c20682ab0366) (w 0x83428788030202 0x3ce2c680fb01e6 0x98a07dc4610481 0x1cc35141a786a2)) (q (w 0x3ac0a1422181aa 0x2c41c540ad815a 0x57c28b80ec81d7 0x520a1c67907ce) (w 0xf641c8838f040e 0x168c2d285a70786 0xb2a00ac2050a0e 0x98c1a58009012a))))) (q (q (q (q (w 0x6f204ac55b0156 0x1c6c257807b0162 0x153407d8015012a 0x1284261832f0486) (w 0x40f4409582ce 0x8bc0d2835108ea 0x2bc04a85550412 0x617682050cba)) (q (w 0x6f4175803100c1 0x1ec0bb81cf0562 0x2dc351834b06d2 0x110c055844505fe) (w 0xf0c2a680fd087e 0x16940d2824302d6 0x59c25084c30b46 0x18e2018c2050cba))) (q (q (w 0x98c1a5820b0142 0xc4121854d0ab6 0x40b384a10986 0x69423a403185da) (w 0xcaa030c2050cba 0x35c0bf804b0756 0x6f40ef80b104b6 0xc5c1a78323101a)) (q (w 0x13a413182e70f2a 0x59c26181610c1e 0x1842ad84250a3a 0x422980310aaa) (w 0x3c40e400185da 0x60008556801f 0x3bc1e9812d07f5 0x130c121816b0a9a)))) (q (q (q (w 0x56a018c1670942 0x18b4356409588c2 0x2862d283b102fe 0xb4c02586bb01ad) (w 0xf5c13384610142 0x153407783d307aa 0x584274824302d6 0x14740b384a10986)) (q (w 0x417680a1884a 0x2ae0c981288003 0x9c05541298a9a 0x5ac2a680ef0326) (w 0x130c25080278486 0x600080ab82ce 0x153a092c0f90249 0x1532000c0af0002))) (q (q (w 0x2bc01f812d8552 0x1e603c812c82b7 0x5f42d3804b05a1 0x5ac0b980c501de) (w 0x13a41de81ff058a 0x59c25084c302c2 0xb8403c854902b6 0x8b2062c5370322)) (q (w 0xd2c1de812d871a 0x155406e83050a52 0x1e4154854d018a 0x1094297816109e2) (w 0xef203cc15b015e 0x3162fe83650346 0x11d4077828b05a1 0x15340d2816b02e6)))))) (q (q (q (q (q (w 0xdd406282e10552 0x130c0b084e90912 0x81432e81670942 0x2b60b980ac81bb) (w 0x66202dc16300b5 0x1342a6415b82c6 0x5060a0854c809b 0x15320afc4e10a99)) (q (w 0x58c26e41738d72 0x6460b1853282fb 0x1f3a0c9c1630d7d 0x1ed42a6419982c6) (w 0xee01d854c8347 0x15320dec63f0a99 0x1e942a641cf908e 0x82e282854c840f))) (q (q (w 0x1532116c23d0a99 0x21fc2a6423d90de 0xa2e38a854c84b7 0x221a155c1630ded) (w 0x1fb42a642b182c6 0xb2e0b18840858b 0x1e22169c16309fd 0x6542a642eb82c6)) (q (w 0xbb60b18686832b 0x25a082c1050a99 0x197c2a6409782c6 0xc1e3d1854c8603) (w 0x482081c1030a99 0x58c178412182c6 0x6ee0dd854c85e3 0x1532187c6030a99)))) (q (q (q (w 0x23c2a6431b8c42 0xaf60b182bc811f 0x1532190c4eb0a99 0x4442a6427d84fa) (w 0x14e029854c8223 0x12191c6bb0a99 0x6742a6400582c6 0x676196854c82c7)) (q (w 0x1532195c7af0a99 0x4542a6405d80ba 0x6d60da854c822b 0x15320eac1d50a99) (w 0x6242a6425784ae 0x2e005854c8313 0x153204dc09b0a99 0xfc2a642138426))) (q (q (w 0x246048854c807f 0x153204fc09f0a99 0x6c2aa418f831e 0x3b412b820e865b) (w 0x1ea43e8420f831e 0x95e00d80af0e36 0x18209bc305026d 0x141c05782090a86)) (q (w 0x6c1178559040a 0x2bc01f8557065a 0x186000818b0252 0xb4402581bf01ad) (w 0x184107820905ce 0x155c00d818b0252 0x401f816109d2 0x4942ac4061815e))))) (q (q (w 0xc6c004406180c2 0x62c0948030824b 0x84c050403180c2 0x50c0c7818b04ae) (w 0x600080610062 0x2018c3ed0ef1 0x6057854f0552 0xfea030c0ab00f2)) (w 0x3bc12180610656 0x1284261816b015a 0x1284261802702ce 0x2782ce)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1835201),(2,927842139089559599),(5,59487618297960308521250482874301079598),(7,896376791103941490525476306982),(8,72544035498873316356661280),(9,5369356358),(10,5030631862445306370970712697061408),(11,16174653495),(12,8597155634078012350614),(13,1761313),(14,61484056204829929571723992932211417132),(15,292764214563651606),(16,96722588789153246367678496),(19,16644579383),(20,14832336929),(22,9187514495932623872204),(23,97317987409966),(24,9187528014428624224440),(25,1360118426701742121),(27,1040455223477928143),(29,96768164454446),(30,127558852468782),(31,126457730220078),(32,1035945575932190859),(34,7600923335263932317728),(35,1121528812796502220),(36,1008925627905581208),(38,9597706286),(40,1163287),(41,127005002620974),(43,113811735502894),(44,13893115959),(45,927820147581829167),(46,326689682754549583293638988719758245969926),(49,3763572688584954200096),(51,75263602088707657959678102),(52,1062963874154029103),(53,1008892088639217688),(54,1008911879714791457),(55,9187518998432672448654),(58,116010826260627),(62,4132534579010378006560),(63,15101264029),(64,9799065646),(67,136905372663886),(68,123155503587415),(71,100615582703662),(72,337599989511191211006767456114423215013920),(74,614090803299794633977718489120),(75,8486470661088258187311),(77,1040432129304018990),(79,118209782013998),(81,9187564043225508987072),(83,11806461178467179749408),(84,66801121486524786490392710),(86,172636278972471),(90,27179311110),(91,75264635318065312367788238),(92,1441187618644795417),(95,47189460052425859396275059923991371802),(96,1116998272919207993),(97,136349911810075),(98,1121528263711842510),(99,41377089721582268952375402156777742360),(100,8117522241875204046988),(101,118210788769938),(103,4462655056206179551408873255616652),(104,50180425807610790001522565350305423402),(105,1950159254032089135),(110,9187559539076863893559),(111,1035928528602734689),(112,53331683188765),(113,121508921016353),(114,222104838832168),(115,8356649896469834682729153180336160),(116,1121528264047124661),(117,221207),(120,130868618297737561342361614),(121,69519949751620455683670055),(122,13208413748962376736809),(125,8855446074953323741216),(127,747746613439941906456316862508),(128,7248601130),(129,824257699667869742),(130,136904701190190),(132,100616522227758),(133,1040449725584040102),(134,36574175444400187866800160),(135,1040432681274458250),(136,932341891499909166),(137,126454307012635),(138,69519950012877618690441262),(139,109412214398161418080157728),(140,74960485185570012056141846),(141,126449743487055),(142,11806425149669825126432),(144,9187564045975428710447),(146,86321461772334),(149,1121523315238363340),(150,14831730767),(151,136901480038553),(152,15503646889),(153,8855446074953323708448),(155,1121444139662458902),(156,199018181697581),(157,508942496047685664),(159,199018181943307),(160,95119232557102),(162,963883582840373274),(164,16712081601),(165,16175079640),(166,968387732626915470),(167,1121514516997644435),(168,2434168957718266375670546225823776),(169,15905644586),(170,96768567328814),(171,4021732517377980375087),(172,8486511197880870289497),(173,864788446778294319),(174,1085462629361762350),(175,64685206127272410330783790),(176,428),(177,1080964527762538542),(179,432),(181,170437254766630),(182,3355828250),(183,34155733468823776454246414),(184,91268995694638),(185,75264487681049130479738926),(186,12986944724889504055321),(187,53332220182560),(188,172627352502317),(189,1116946039740956704),(190,111228887008326351158304815),(196,136901479964718),(198,1080990918592028825),(200,8486326515111373619247),(201,8486326530504804843567),(202,1085468126852767790),(203,7505387930142849250726298847207456),(204,8486326515111373692975),(205,62129386946608),(206,707149264204152878),(209,1117025214175485998),(211,4464621025927757422624),(212,8855446081007952601120),(214,7600743172037384085561),(216,968387731620216967),(217,41235243196458),(218,1040432131384459310),(219,35737886392352),(221,1035941725963894830),(222,113809789468718),(224,544971292731113504),(225,16175079631),(228,1441187618913452080),(229,1116992767508578336),(230,1396146124410372118),(231,74962293209700666021568558),(232,199018517487658),(234,74962256289208513493475374),(235,9150512885652033036366),(238,116010759012502),(244,72544035606949261717733408),(245,1117019163707097185),(246,8486470661086043586694),(249,7785340978),(252,13651626560119993008178),(253,8486466127797655748697),(254,886437612163876186140134916160),(255,1080987620392681676),(257,30790016974870),(258,420),(259,114363102445614),(261,8486466158035366625326),(262,416),(264,424),(265,13892665390),(268,13652220971491749609499),(269,172627352502314),(270,203416564064306),(271,188022327394326),(272,8486470661086043594886),(277,126457662341207),(278,576949579437753851419110195246),(279,74962256289203561463291991),(280,1117007613063258144),(281,12282282119),(282,56630755123279),(283,136905372737693),(284,36574175408367542557081632),(285,1072111387911702669827462397966),(286,1085494518152093742),(287,130873009199294453656182826),(288,53332488618016),(289,1414300720249102383),(291,1441218405574352921),(293,35738154827808),(294,6912819242),(295,132506252345520),(296,26391433527334),(297,199027511091242),(298,15101198493),(300,113809990762630),(301,1040449723772100654),(302,36271058496239748084465688),(304,544997684231733304),(305,508960090113040416),(311,100615381377070),(312,35738154893344),(313,1585320401323098144),(314,132505044328583),(315,1121523315238314134),(317,123709890822301),(318,8523364118991187927086),(319,1040449175492542598),(323,51509653781110971594074648733632790567),(325,828762948562632750),(326,166029410222094),(327,109412214398158669301129256),(328,136904298848413),(330,9150670556178675261608),(331,1020135437826175646525613670425),(332,6577274922),(333,56630687957071),(334,1035945567945613334),(335,6789158507985220305030),(336,13357001127465413066778),(338,166037464145967),(341,8486331036855090610223),(344,9187564043223361191983),(345,199018182058061),(347,1504253408134668358),(348,11142873866397594206255),(349,15200626076826045120544),(350,1044962119358226479),(351,508942495779250208),(352,9150670554527931424966),(353,1040445321497026649),(354,12416524334),(356,972895731307700371),(357,8486331036855224827951),(359,7785300018),(360,183623811194894),(361,126456119320623),(362,5369356302),(363,1035945575932084363),(367,85768417247264),(369,1585320400450592800),(370,12987052816778052313120),(372,8855486620552029077654),(373,1040449723704590383),(374,1035925232282550319),(376,1080899648455303200),(377,1657386792527921200),(379,1121528813870252205),(380,132506252378321),(381,123159598211278),(384,932353984047431726),(385,1121522766153654479),(387,127558852354094),(389,544988887064903712),(390,1035913680900112412),(391,1040449175492681774),(392,132506251927705),(393,126458401448087),(396,5906292758),(397,10537230382),(398,1116978479695863836),(399,1080899648723738656),(400,932353985993621550),(401,91269868142638),(402,75264524642103368145567896),(404,136904298659993),(406,704545),(408,292764215167688726),(409,12618036865563303231567),(411,12987016787981637378080),(416,8597218685024632193230),(422,1837521980254511180),(427,235851150450710),(430,9187564032779745624237),(436,136903762043084),(445,136903761952921),(448,74962256266689967145156760),(453,1261591),(461,136904298856605),(465,190221350723610),(466,12766074746088867758106),(484,1612345298024603689),(495,1441187618644819997),(507,1121520016770343085),(509,1117024664486740134),(522,9150670554527864299720),(523,93469629595694),(530,413),(544,3691331610),(547,15101264087),(549,13726043988679308247090),(555,11142342363015744405542),(556,123158188490785),(560,131956429406289),(566,1612355194636263462),(568,8486466158589753491595),(570,13651626560120932646962),(571,126458870390880),(572,4026941466),(573,35737349390365),(576,1540287703248658454),(577,4026941487),(578,108207347222574408523055151),(579,53330676416541),(583,113811266027566),(585,8486466158039661658246),(586,74961887183172657987985472),(587,213308745809960),(590,3481969),(592,3547451),(594,3514653),(595,220455571390504),(596,36269877760486248263516184),(598,3187015),(602,123709890846858),(603,3481903),(604,3547439),(607,12618536822296612962326),(609,3547447),(611,3350841),(614,28724166703),(617,3547457),(619,8855446079355061403737),(620,4362420253),(621,205064556347464),(623,224306009833544),(625,299615645461887276137289482254),(627,9150593952648576835612),(628,3514703),(631,136903359135890),(632,3514711),(633,1121523865665241272),(634,85772108046369),(636,127005875298350),(637,3514715),(638,9187564033879257505968),(641,13892821131),(643,3449191),(644,3481959),(645,36574175444396339576037408),(647,3416427),(648,10335903790),(649,3481963),(650,1085491219147604110),(658,1085495068377948360),(662,10470252679),(664,188022394642454),(666,1117025214175772877),(668,170428060852262),(670,9187564043226247192749),(673,13208413754460270682191),(674,3691372570),(675,203417436479543),(691,1117015867252736089),(695,7896134288640320413774),(696,702645112874147868),(704,927847086824210493),(709,1581110),(724,9597673518),(734,105560699969583),(735,1837517581872365639),(738,69521130766659260983132294),(739,120956816359563),(741,131954280636463),(742,1035913683047817277),(749,100615380738099),(751,1360143716006101039),(752,114363102052491),(753,1499200),(756,203425086890034),(758,1080969474155085885),(760,166029477404686),(762,118209782169742),(763,11437526296992653131814),(764,190221350723613),(765,132506722082992),(771,132506252411087),(775,3514721),(779,127005942538378),(781,10537361542),(782,3099395317540793450536),(783,132503030833198),(785,15101190297),(788,864771402401169472),(789,1121496924475826326),(791,105563585773595),(792,9150593972441799458873),(794,1360219041746509838),(797,10336018579),(801,1121528813467664568),(803,123158188458017),(807,1040432130646196270),(810,1121530463808970936),(814,3449203),(821,131955691233486),(822,1918659564040838266886),(830,1116976274834137143),(832,1121528812863414441),(837,100615851163782),(839,84122774093958),(842,13892706350),(844,1085491220020134095),(849,8486470663288824971398),(852,9150670557827942711496),(855,136904298930380),(857,126456722907200),(868,15101296841),(873,9150670557827942711495),(874,1121528813870252208),(878,1040449725517127830),(887,114363102478471),(890,1121520016703463627),(893,13208413754460270772294),(895,136904701575337),(897,136904701305001),(899,1121530463808970968),(900,9187577558973266985127),(902,101167352152230),(915,83571004416057),(916,15101296721),(919,66498742345067553988214924),(922,1008927826593300680),(929,105563586494497),(931,15503794342),(933,101167351947411),(934,132506252443860),(939,203426094538802),(943,100616455241874),(944,1040432129304051847),(945,15503646855),(948,235851150450758),(950,136904768413877),(951,85221950218374),(957,1842034374364004401),(967,188022394642502),(969,14564319433),(970,12987016787981905813536),(976,12282175630),(984,190221350682650),(985,67707852753721205614714937),(992,127008023109798),(994,132503030800430),(996,1121523862846480534),(998,828762946549137454),(1001,100615649869962),(1002,101167352037514),(1007,1035947225669755014),(1012,10268762158),(1015,12282282131),(1017,14429905038),(1019,9150634525731381903510),(1021,1013422628717961364),(1030,170428060852246),(1031,13893034119),(1035,1121526065158389941),(1038,199018853187631),(1047,132506252288153),(1048,8560298174177856389209),(1052,196819561537574),(1060,12349530247),(1061,12282208403),(1063,69521130766659259036942470),(1066,1121523862846406824),(1067,12349530259),(1068,10537255051),(1072,12282183833),(1075,100615649910926),(1084,1540297598852866070),(1085,136903225057464),(1089,126456051392551),(1093,1121531013564604623),(1098,96768164479022),(1099,96768433111086),(1100,1121528813870096557),(1119,199018181943343),(1120,203416228519991),(1123,136903694672053)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2394391,get4 s2394391 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2394391 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3bc121805304fd 0x130c250816b015a 0x16406e80c502ce 0x9c0a480270002) (w 0x9e2a880018b16 0x72a029c08500d9 0x1a3c0ce4059838e 0x1d5c1a040618fd2)) (q (w 0x14203cc46b08d2 0xd9403c40518096 0x18618d806080f3 0x165c2cd81a70b25) (w 0x89414340858b3a 0x9c40db8539044e 0x2860d281670986 0x3c2055c63b0011))) (q (q (w 0x11e4220824902d2 0x20c29c80d50162 0x59c10184c300f6 0x11aa041c1a5065a) (w 0xbca018c37b0062 0xe2c09b40ad830a 0x2c400f40af8162 0x2340b980c0803f)) (q (w 0x7342e2811501de 0x1ec1898023101a 0xc8422080b1037a 0x434a81bb026a) (w 0x6940b384c3038e 0x4600885b88047 0x17c0c382250cd9 0x20340db827101fa)))) (q (q (q (w 0x4740b384c30a72 0x4a02fc425099e 0x11540f2825d04d2 0xcdc173813f00be) (w 0xc542128501002a 0x81432e843f0886 0x83428782b3034a 0x560e380110786)) (q (w 0x5600a810d045d 0x112417281390c39 0x16ec03e85a501ea 0x140407d82b3002a) (w 0x8342878507084a 0xf0c21f8443062a 0x81432e81c70022 0x4fc02f4015834a))) (q (q (w 0x5431885b30b42 0x71c00883c30886 0x83428782050cba 0x6a405b4015834a) (w 0x236102865d08ea 0x1554225834f09b5 0xacc02f80b703c2 0xcdc3ca813f0696)) (q (w 0xbfc18a8445011a 0x14041e18443087e 0x694106850f084a 0x23622982050cba) (w 0xb8c009838f0b7d 0x78417387950ef6 0x2840f485a301ce 0x114c2128501011a))))) (q (q (q (q (w 0x141c0cb85b6811b 0x81432e820d0a1e 0x17c3d980b68183 0x4fc2aa82ff088a) (w 0x11dc10e8443087e 0x30404685b10b42 0x8c2a8801508a6 0x81432e81c70002)) (q (w 0x560d2820d0a1e 0x36406b807b003d 0x12c23082d0803f 0x13a40fc8475003e) (w 0x6c102865d02c2 0x400a803f034a 0xf0c2db4015838e 0x2361b280b6807f))) (q (q (w 0x3f4144813f04d9 0x11b437d826100be 0x12b4293844b03ce 0x143c2838497094e) (w 0x1094267811d041a 0x81432e83c30886 0x8741138225034a 0x19740e3801100b2)) (q (w 0x1552008c1a5040a 0xbfc222808d043a 0x19741e18443087e 0x4b202fc1a5040a) (w 0x15541bc83bd060a 0x77c0f280790ad6 0x4402f80a10b46 0x15440d282050cba)))) (q (q (q (w 0x4600080150046 0x4fc40680fd00b9 0x3d40f380a70bee 0x1694060803f0272) (w 0x154400885b700fa 0x130c21284cf0002 0x143c102850702ce 0x4601181a5041a)) (q (w 0x197400ac1a50bd1 0xcb2011c32d040a 0x81432e8011002a 0x177c20e881c8023) (w 0x16642cd86b3090a 0x91429c4015838e 0x69424180f90bbe 0x39407b80b480bb))) (q (q (w 0x16dc02fc11d08ae 0x120c112822700ba 0x69400a813d0a8a 0x12e421284cf0002) (w 0x81428381670986 0x176008820d0a1e 0x59c25c80010029 0x83428782050a0e)) (q (w 0x3ac19840158022 0x17403cc13d0a8a 0x512008c0150022 0x99c00940158c5e) (w 0x8a4030857e8027 0x2840f380590cfa 0x6342a4405d878a 0x11041ff87b080fb)))))) (q (q (q (q (q (w 0x1ec0de80b1011b 0x1f42aa88c1026e 0x19740d2816109f6 0xf1405081e5040a) (w 0x15941b6801880fb 0xd2c00983468033 0x155c28082e7066e 0x7940ef84250032)) (q (w 0x9f4063855b0142 0xf1405081e5038e 0x18c2d0401380fa 0x29e19b85568033) (w 0x6405381330b65 0x151c22284690696 0x140403e80130aaa 0x77c102865d084a))) (q (q (w 0x9c02e83c50142 0xca42a440138022 0x77c0f2805d0026 0x9c00883c50142) (w 0x20402986468023 0x58427d808c8027 0x81432e832d1182 0xe2c05581188033)) (q (w 0x6940e380190162 0x14c057801880a7 0x69400f85a9009a 0x4419680270002) (w 0x1094267805e8023 0x151409e81670972 0x6942418227044a 0x6600880270ab6)))) (q (q (q (w 0x640088079004d 0x6630d80d68023 0x154a02fc31b0425 0x1e619685590536) (w 0x13d41c0839d0d91 0xc8c0de407d8036 0x5fc0aa408d8d2a 0x17dc0e080a181de)) (q (w 0xf0c00e8116814f 0x16411380a70b72 0x130c01380170832 0x834287850702ce) (w 0x440d282050cba 0x14a02cc02700ba 0x16400f85a9009a 0x14e200fc0270002))) (q (q (w 0x2d422040539106 0x14e407b816501ca 0x6040b384c3044a 0x9c400f81c10306) (w 0x1662ae802703ce 0x16401381e70105 0x14a00fc55d003e 0x14e0b384c3038e)) (q (w 0x48c01883690649 0xac415e84110dfe 0xc61f383d30242 0x6da00ec1790039) (w 0x130c00b85390142 0x7202cc01102ce 0x59c25083c3051e 0x694106850f0a0e))))) (q (q (q (q (w 0x15640f182050cba 0x4400f84530832 0x195200ec02700b2 0x3bc227853903be) (w 0x5c08283d301da 0x130c00e805987ce 0x7600f801102ce 0x1acc09e80f9001d)) (q (w 0x83428785070b32 0x14c00e400f840a 0x94400680b480a7 0x89c12280e50be2) (w 0x78c09e816d0906 0x694007805303c2 0x740b384b90002 0x440e3801d0062))) (q (q (w 0x1da4260400d803e 0x10441b4855500b2 0xd2c1498525102e 0x99c076844f0e0e) (w 0x71c01883d1060e 0x4400f83e7002e 0x3c011800c801f 0x3e30f835c801b)) (q (w 0x1ec2008c00d0a9d 0x19740b084fb0432 0xc14106850f040a 0x7634a87f2802f) (w 0x22c0e988310631 0x6f420b822d00f6 0x82c24980410086 0x1a54407801d0aaa)))) (q (q (q (w 0x444081401f8022 0xc602085108047 0x22540b8814102c5 0x1a5400884f90c9e) (w 0x1ba00fc01f00a7 0x84a02cc12b04be 0x8a018c01b0062 0x8e35782af07ee)) (q (w 0x8c12f86f50505 0xc0c07682dd05b6 0x62402b801f01d2 0xc34123855c8047) (w 0x2340a680ef04ce 0x17c04e80270a92 0x1a54011816709a6 0x7e00f86230022))) (q (q (w 0x92c06182390bd9 0x9c3d8831905c2 0x5fc10f8267040e 0x10c0de848f00f6) (w 0x124c10582a30082 0x17c000801f0aaa 0x58427d84f100ae 0x7e00886950046)) (q (w 0x7a011c84f0601 0x1b4a00fc0530062 0xb7415184010812 0x2152018c2f50a2a) (w 0x8c021815d045a 0x8e00f80570926 0x3b4156814f0011 0xd84177800f05b6))))))) (q (q (q (q (q (q (w 0x15c00f8023008e 0x7ac23b80168047 0x15c2aa84930546 0x1a6200bc695003a) (w 0xa54189842f08e6 0x14d415781950bc2 0x5c17a8515040e 0x5e34a8011003e)) (q (w 0x5c0c48023010d 0x4400f82cd0d2a 0xec216815e802f 0xf43e087470426) (w 0x4400b84f9003e 0x7604c80d8802f 0x7e0c980710321 0xb62011c09d0bea))) (q (q (w 0x7f4151826702fa 0x1674359813d049a 0x1474000859b0b32 0x5c1028507084a) (w 0x10639382be8077 0x22c02088790ad9 0x58427880d900f6 0x44011803b0aaa)) (q (w 0x642bf4041802e 0x1042dd818508f6 0x18d200cc0170076 0x400c803b8096) (w 0x6600b81670972 0x6600c880f0021 0x1d0a00fc01f01b5 0x26404980090a06)))) (q (q (q (w 0x12e401d80d90f42 0x400b801902ce 0x2fc13940198022 0xf7c1c980b301c2) (w 0x183c2528229090e 0x10621284cf02c2 0x10e37782530d51 0x83428786b30061)) (q (w 0x17c40a980688063 0x12e409e80310096 0x12542cb816705ea 0x6400b80010b32) (w 0xa8c12640318022 0x16c409e80230926 0x87c03d85e0808f 0x15543ef8699096a))) (q (q (w 0x145416e82670046 0x13c400c804705ea 0x5c00881eb02c2 0x133c123854a808f) (w 0xd9c3ef4053884a 0x14c2a486070582 0x155c17a855d0d16 0x640f58047009e)) (q (w 0x10a018c0310022 0x155413a8231027a 0xc400c80550362 0x4400b820d0a1e) (w 0x6417a85568087 0xabc37740438086 0x6413a84150086 0x1b2018c0310006))))) (q (q (q (q (w 0x10e40780090126 0x10a023c04f05ad 0x6c2a780470386 0x3400080190062) (w 0x12e411280d08033 0x6140b3813b057e 0x10e13c82b88063 0x11e3c782670571)) (q (w 0x155425c82e10085 0xb34031816702ee 0x6416183c5002e 0xc2027c5570aba) (w 0x165c2d98031827a 0x96202ac00d0002 0x172c12840579096 0x3bc00b8001027a))) (q (q (w 0x4400c813107f6 0xdc1a5804680bb 0x13c425c80430aaa 0xbd400b816102ce) (w 0x13c00cc05d0032 0x203c02b8458806f 0xdc2a780190087 0x11fa00cc00d0002)) (q (w 0x104c17b88991116 0x3cc128403781da 0x161c2c7813d030a 0x11e00b800d0002) (w 0x22c2b18353097d 0x8c00f855500f6 0x203c00085970076 0x59c25c816109e2)))) (q (q (q (w 0x8c2aa401f802e 0x111410b804b03e6 0x3bc3848457051a 0xafc09d81df0e1a) (w 0x12e402380e9101e 0x8e00c801702ce 0x77c1478157047d 0x45c1e482b50366)) (q (w 0x4f401f81010532 0x143c00f80230b6e 0x59c102820d0a0e 0x64023801708a6) (w 0x12c3a58866803f 0xfe15f823b03be 0x231c2b181ab025d 0x1554031834b06a6))) (q (q (w 0x42cb862900b2 0x7c00883c5059a 0x27436e40478032 0x10f41fe8032809f) (w 0xf5c22281f1015a 0xd342358469098e 0xc14031834b06a6 0x6bc277804f0aaa)) (q (w 0xafc09d82bb03be 0x5c166800d030a 0x109428e83c508a6 0x81432e81670972) (w 0x135c03140338032 0x16405d88610aaa 0x2426c803b0afa 0xb340008033027a)))))) (q (q (q (q (q (w 0x7c008880f078a 0x5c0b384b9008e 0xf1400b80550032 0xfc0b3401f803e) (w 0x5c01381850126 0x7e00f855b0022 0x5c04e82d30321 0x8043ea4033901e)) (q (w 0xb423882ed0092 0xcc0bb82e109fa 0x1e4c1a5880f002e 0x6400882cd010e) (w 0x149401b402d803e 0xb41f387030eda 0x7c16680870f26 0x7e2ab80190022))) (q (q (w 0x4f414884d90af9 0x7c01380170046 0x8e00f81c30032 0xa4418f80310bd9) (w 0x9c1e2800d0002 0x6400f8023002e 0x153c381815a805b 0x14f400b800d0002)) (q (w 0x8c00f82f50daa 0xca200bc02d0032 0xa4427a801f8402 0x342a780430bc6) (w 0x5e0008019002e 0xd2c133816f0121 0x12c1a283490ab6 0x27427c809b03ba)))) (q (q (q (w 0x6600b800103aa 0x8e2aa80170129 0xb601380110032 0x155401682e702f5) (w 0x156c01380110032 0x137c15b85528033 0x6dc14281a10ef6 0x77c1338281059e)) (q (w 0x11942358347088a 0x904274834b062e 0x1a8c17f816102ee 0xba4230809d002e) (w 0x5c00c8189004e 0xb6008809d013e 0xf408584630689 0x27401684f904b6))) (q (q (w 0x1c32016c0190022 0x804045862b00ce 0x15bc019c8c70063 0x118400b81770696) (w 0x6400b802d0022 0xc414d8158806f 0x5c2aa830f01d2 0xdc131834b05ce)) (q (w 0x660088019005a 0x2743af84f903d9 0x156a016c017013e 0x115a00cc5570032) (w 0x12e40ed80ef027a 0x27415f816703be 0xc600c80270022 0xd2c1a980330ac5))))) (q (q (q (q (w 0x42c98263010a 0xc42aa8011002e 0x8e01880228067 0x6bc1a982270951) (w 0x98c285819b023e 0x8c17382bf0276 0x6140188555001a 0xd5a011c0190066)) (q (w 0x49c03d808b1062 0x6ac165870d03b2 0x13342c080e9000a 0xafc0ef80170002) (w 0xde2aa80190276 0xd341ee84c703e1 0x98c0cd817502a2 0x4ec0d782bb05ce))) (q (q (w 0xee0c28425057e 0xdc11383c501fd 0x183c25c81af0076 0x13340b382bf0276) (w 0xcc0c2802308a6 0x3400080310aaa 0x155c2ad80110032 0x8e040809a8033)) (q (w 0x42cc800b0b39 0x2e42a5400b802e 0x77c43085490016 0x7b403a80731096) (w 0x4404f809d0d46 0x59c26982110a12 0x5c2a9400b802e 0x84428485430063)))) (q (q (q (w 0x14c2019c5590aba 0xcc2aa403783ae 0x111a005c55b0016 0x264137403386ca) (w 0xfe42581248077 0x2cc1ef85db08f1 0x133c021c54b0452 0x1ec2404047884a)) (q (w 0xec01f8031008e 0x440198555004e 0x64005816109e2 0x74004400b8ab2) (w 0x76425831b0102 0x4ec15f82290639 0x7b4012875e8067 0x5c04e80970196))) (q (q (w 0x9540be80fe804b 0x127415f81af001a 0x84425b80010b96 0x64005813b044e) (w 0x4ec114855d0a96 0x11e013855b0016 0xb1c39781c508cd 0x99413d83d70ff6)) (q (w 0xb84335887b0336 0x8a42a5839b0652 0x77c00085cb0032 0x9c18f822305e2) (w 0x5c00580470093 0x8cc01f400b8ab6 0x84114854b09f2 0x442f18425099e)))))))) (q (q (q (q (q (q (w 0x185a010c55b0016 0xfe43087a10072 0xe401a839d0199 0xcc002810f10b2) (w 0xafc11181df007e 0x2c00b80190276 0x156c01080270022 0x156c00b80210092)) (q (w 0x4c2de84e28017 0x156423087a10096 0x42a986470aba 0x2c2a7832d002e) (w 0xa43944013801a 0x9c03e806100f2 0x66009800b002e 0x59c03e808b01a5))) (q (q (w 0x2c00b800d0a9e 0x6401380010b96 0x1d8c00440138026 0x191c42588610176) (w 0x2c2a7800108b2 0x8a00cc013001a 0x743f784f50116 0x16a010c4f90bc6)) (q (w 0x21843d080390ec6 0x153c0098021002e 0x9a009c00b001a 0x2c00c801700fa) (w 0x1dba009c55b0026 0x80443087a110ae 0x1f3430b81988033 0x2ec100808b0f42)))) (q (q (q (w 0x1164323884b10c2 0x86006854f0002 0x32405d88490011 0x21ec17e827b058e) (w 0xe6c335884b003e 0x3400e854e8047 0x1fec07181fe8053 0x172c01381c90446)) (q (w 0x7dc03b81df0002 0x153c00f884b0046 0x841cd866b001a 0x4c0058425099e) (w 0x7c3a18029002e 0x153c00080130042 0x13ca005c00d0016 0xf42a740138bf6))) (q (q (w 0x8e00583e7001a 0x155c2ae808f01bd 0x51c20b40338022 0xe00181090b52) (w 0x5fc44b8409039d 0xa9c0db81350802 0x11dc2b481ef03a2 0x165c2d085b50b62)) (q (w 0x68c019800303d6 0x144c008800b0002 0x742019c0170422 0x16341088513027a) (w 0xfe00b800d0b12 0x8a41ef85db0435 0x1094267813d0a96 0x22fa023c1670942))))) (q (q (q (q (w 0x84428985a108ee 0xd441154049802e 0x942aa80490aba 0xce00b8033007e) (w 0x13e418787ef0059 0xfe01980170022 0x2742fa82a50ebd 0x10427340498972)) (q (w 0xb8414b85488083 0x1242aa85670616 0x2405d88610aba 0xfc0058017000a) (w 0x9c01980110ec6 0x10a019c167084a 0x109426780410116 0x9c008803305be))) (q (q (w 0xbfc35140338aae 0xc0a283a5013a 0x5c000862f0346 0x2a41de403f8016) (w 0x20bc12782f906e2 0x77c14f40418116 0x5fc3e28065036e 0x1fa40268041017a)) (q (w 0x2c04588610f42 0xbc3fb84348087 0x1cc3e982c505f2 0x1c03a830903ba) (w 0x5c04e802d0d46 0x6b402240078016 0x8d2017c0170002 0xf7c2e6855f06aa)))) (q (q (q (w 0xbc21284cf04e2 0x1242fc85708093 0x68c00180070aaa 0x13ec01f8043005e) (w 0x4400e800b02c2 0x6d410a40038066 0x8f41f5809d04b6 0x178c00e8043007a)) (q (w 0x4400580010006 0x14c2001c55d0066 0xb841a582d500a2 0x5c2a9825500fe) (w 0x942aa816109e2 0x1e00180330022 0x14c023808b0a91 0x440018007004e))) (q (q (w 0x1d3419385c6800f 0x241ce801d80fe 0xc0058017000a 0xcc00880070ec6) (w 0x18bc09e82a0800f 0xbe00b80010b26 0xbc09e84d90a95 0x128428984fb000e)) (q (w 0xc0b3821102c2 0x422c40038aba 0x7d405240078052 0x2f4076802b00ca) (w 0x104026861f0f8a 0x22c430882f0f42 0xa4013800709ea 0xc2a7800b0076)))))) (q (q (q (q (q (w 0xd4408d4007801a 0x5c19685530aae 0x153c3b08008804f 0x9c2ae402b801a) (w 0x22c43080bb0056 0x5c00280010c8e 0x34001854f000e 0x14c413581fa804f)) (q (w 0x16a015c037043e 0x66406c402f8072 0x13c4015807b0067 0x6c1968001099a) (w 0x2c1888017000a 0x34001854f004e 0x38c00e402b800e 0x2400583110002))) (q (q (w 0x5c002802b0ec6 0x34001854f004e 0x1e8200ec55d000e 0x153c00b8861005e) (w 0x43a18007001a 0x352001c01d0006 0x342a780990a5a 0x33a001c01d0006)) (q (w 0xbdc44c82fb0e6a 0x36c3e4803501da 0x2ec1f38277020e 0x27400481910ebe) (w 0x1e00b80050016 0x155401880890539 0x5c002819100f6 0x6400380a3000e)))) (q (q (q (w 0xc00582370002 0x1e01480170022 0x1c3b180990065 0x5c0148011000a) (w 0xb7c1a58066800b 0x84045862b03b6 0x1400882010652 0x80419485570006)) (q (w 0xb2003c0030022 0xec00b809d0442 0x1ac1a982de8013 0x840048555075a) (w 0xc0028011075a 0x3a004c557000e 0x53c16480ed05f2 0x624005802d06ca))) (q (q (w 0x20e2006c0030022 0xa2c00980ef07ae 0x11412581df02fe 0x42c985a30b02) (w 0x2c0028011002e 0x2400182110a12 0x5c0008014801f 0x84428981168027)) (q (w 0x7cc21c8332802b 0x3bc0cf834b079a 0x77c0ed81d90c86 0x114c20c826b002a) (w 0x844284816109e2 0x5408983a2802b 0x14008800b0026 0x3c0b084fb0aaa))))) (q (q (q (w 0x3e004800d0006 0x1ec298834b0295 0x2c0b084f1001e 0x1d0c004800d0aaa) (w 0x8c00380050002 0x6e416540078006 0x2c34084690556 0xf7c08b857a8013)) (q (w 0x8442898425099e 0x1ec023400d83be 0x4c2aa834b0632 0x140038011004a) (w 0x3c0068008801f 0x4c229800b0832 0x140038011004a 0x13d400940098006))) (q (q (w 0x2400d8021003e 0x1600280030022 0x14008876305d5 0x40514007800e) (w 0x14003800b002e 0x6 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h8 h55 h59 h61 h72 h79 h80 h95 h123 h125 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have u29 := (R (R (R Z3902 u8 8) u72 72) u93 93)
  have u45 := (R (R (R Z3908 u8 8) u72 72) u109 109)
  have u53 := (R (R (R Z3913 u8 8) u72 72) u117 117)
  have u57 := (R (R (R Z3915 u8 8) u72 72) u121 121)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2394391 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1430,(R (R (R u53 Z2721 53) u55 55) u61 61),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z522,(R Z1795 u97 97),(R u63 Z3236 63),Z522⟩,⟨(R Z941 u17 17),(R u57 Z2067 57),Z3758,(R Z941 u17 17)⟩,⟨Z1184,Z2273,Z4017,Z1184⟩⟩,⟨⟨(R u65 Z128 65),(R (R u29 Z1473 29) u61 61),(R Z2881 u55 55),(R u65 Z128 65)⟩,⟨Z562,(R u98 Z1841 98),Z3339,Z562⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),Z3830,(R u82 Z997 82)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R u126 Z2375 126),Z4105,(R u57 (R u29 Z1242 29) 57)⟩⟩,⟨⟨(R u65 Z238 65),(R u63 Z1571 63),(R (R (R u57 Z2935 57) u59 59) u61 61),(R u65 Z238 65)⟩,⟨Z695,(R u98 Z1937 98),Z3578,Z695⟩,⟨Z1052,(R (R Z2217 u111 111) u123 123),Z3883,Z1052⟩,⟨(R u82 Z1331 82),(R (R (R Z2486 u80 80) u111 111) u128 128),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u1 Z424 1),(R u98 Z1736 98),Z3112,(R u1 Z424 1)⟩,⟨Z793,Z2011,Z3642,Z793⟩,⟨Z1126,Z2252,Z3923,Z1126⟩,⟨Z1395,Z2665,Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1437,Z2753,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u79 Z543 79),(R u34 Z1801 34),(R u63 Z3271 63),(R u79 Z543 79)⟩,⟨Z960,Z2094,Z3789,Z960⟩,⟨Z1200,(R (R u45 Z2300 45) u61 61),Z4038,Z1200⟩⟩,⟨⟨Z187,(R u29 Z1503 29),Z2898,Z187⟩,⟨(R Z614 u80 80),(R u53 Z1868 53),Z3489,(R Z614 u80 80)⟩,⟨(R u82 Z1007 82),(R u98 Z2160 98),Z3848,(R u82 Z1007 82)⟩,⟨Z1264,(R u63 (R u45 Z2396 45) 63),Z4115,Z1264⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1620,(R u57 Z2969 57),(R (R Z296 u66 66) u72 72)⟩,⟨(R Z719 u80 80),(R u98 Z1948 98),Z3591,(R Z719 u80 80)⟩,⟨(R (R (R Z1075 u81 81) u93 93) u117 117),(R (R Z2222 u111 111) u123 123),(R (R Z3895 u8 8) u72 72),(R (R (R Z1075 u81 81) u93 93) u117 117)⟩,⟨Z1343,(R (R Z2616 u55 55) u59 59),Z1343,Z1343⟩⟩,⟨⟨(R u65 Z441 65),Z1752,(R (R Z3120 u123 123) u128 128),(R u65 Z441 65)⟩,⟨(R u82 Z907 82),Z2025,Z3686,(R u82 Z907 82)⟩,⟨Z1141,Z2257,Z3931,Z1141⟩,⟨Z1404,Z2679,Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1442,(R u126 Z2793 126),(R u1 Z102 1)⟩,⟨Z548,(R u98 Z1826 98),Z3317,Z548⟩,⟨(R Z964 u81 81),Z2117,Z3805,(R Z964 u81 81)⟩,⟨Z1215,(R u45 Z2331 45),Z4048,Z1215⟩⟩,⟨⟨(R u1 Z211 1),(R u126 Z1542 126),(R (R Z2907 u119 119) u128 128),(R u1 Z211 1)⟩,⟨Z618,Z1905,Z3498,Z618⟩,⟨(R u82 Z1011 82),Z2179,Z3860,(R u82 Z1011 82)⟩,⟨(R u18 Z1302 18),Z2456,Z4135,(R u18 Z1302 18)⟩⟩,⟨⟨Z342,Z1631,(R (R Z3015 u114 114) u121 121),Z342⟩,⟨(R Z723 u80 80),(R Z1982 u55 55),Z3616,(R Z723 u80 80)⟩,⟨(R u18 Z1094 18),Z2229,(R (R Z3903 u8 8) u72 72),(R u18 Z1094 18)⟩,⟨Z1369,(R (R (R Z2641 u113 113) u119 119) u123 123),Z1369,Z1369⟩⟩,⟨⟨(R u65 Z449 65),Z1777,(R u126 (R u125 Z3210 125) 126),(R u65 Z449 65)⟩,⟨Z922,Z2042,Z3722,Z922⟩,⟨(R Z1155 u55 55),Z2262,Z3944,(R Z1155 u55 55)⟩,⟨Z1418,Z2690,Z1418,Z1418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u29 Z1464 29),Z2859,(R u65 Z118 65)⟩,⟨(R u79 Z555 79),(R u98 Z1837 98),Z3328,(R u79 Z555 79)⟩,⟨(R u18 Z972 18),(R u34 Z2132 34),Z3817,(R u18 Z972 18)⟩,⟨(R Z1229 u72 72),(R u126 Z2369 126),Z4073,(R Z1229 u72 72)⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1560 63),(R u57 Z2920 57),(R u65 Z231 65)⟩,⟨(R u79 Z645 79),(R u34 Z1918 34),Z3543,(R u79 Z645 79)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R Z2196 u59 59),Z3875,(R u53 (R u29 Z1032 29) 53)⟩,⟨(R u82 Z1323 82),Z2472,Z4156,(R u82 Z1323 82)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z3092 u59 59),(R u79 Z346 79)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R Z2006 u111 111),Z3633,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2240,(R (R Z3912 u8 8) u72 72),(R u82 Z1113 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2652,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R Z510 u66 66),Z1789,(R u126 Z3221 126),(R Z510 u66 66)⟩,⟨Z935,Z2054,Z3738,Z935⟩,⟨(R (R Z1179 u95 95) u119 119),Z2268,Z3952,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1425,(R Z2697 u114 114),Z1425,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1432,(R (R (R u53 Z2722 53) u55 55) u61 61),(R u65 Z24 65)⟩,⟨Z528,(R Z1796 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z528⟩,⟨Z948,(R u57 Z2074 57),Z3762,Z948⟩,⟨Z1187,(R u45 Z2294 45),Z4019,Z1187⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R Z2883 u55 55),(R u65 Z129 65)⟩,⟨Z584,Z1852,Z3341,Z584⟩,⟨(R u82 Z998 82),(R u98 Z2154 98),Z3835,(R u82 Z998 82)⟩,⟨(R u57 Z1245 57),(R u63 (R u45 Z2385 45) 63),Z4108,(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z239 65),Z1606,(R (R (R u57 Z2938 57) u59 59) u61 61),(R u65 Z239 65)⟩,⟨Z704,(R u98 Z1942 98),Z3579,Z704⟩,⟨(R (R Z1070 u81 81) u93 93),(R Z2218 u111 111),Z3884,(R (R Z1070 u81 81) u93 93)⟩,⟨(R u82 Z1332 82),(R u57 (R u53 Z2499 53) 57),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z434 65),(R u98 Z1739 98),Z3117,(R u65 Z434 65)⟩,⟨Z796,Z2013,Z3644,Z796⟩,⟨Z1129,Z2254,Z3925,Z1129⟩,⟨Z1399,(R Z2671 u50 50),Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1438,(R u53 Z2756 53),(R u1 Z99 1)⟩,⟨(R u79 Z544 79),(R u34 Z1802 34),(R u63 Z3272 63),(R u79 Z544 79)⟩,⟨Z961,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3799,Z961⟩,⟨Z1210,(R (R u45 Z2302 45) u61 61),Z4041,Z1210⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1538,Z2901,(R (R Z190 u66 66) u72 72)⟩,⟨Z615,(R u53 (R u45 Z1872 45) 53),Z3493,Z615⟩,⟨(R u82 Z1008 82),(R u98 Z2161 98),Z3849,(R u82 Z1008 82)⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R u63 Z2399 63),Z4118,(R (R (R Z1286 u81 81) u93 93) u121 121)⟩⟩,⟨⟨Z300,Z1628,(R (R Z2991 u50 50) u62 62),Z300⟩,⟨(R Z720 u80 80),(R u98 Z1950 98),Z3596,(R Z720 u80 80)⟩,⟨Z1076,Z2223,(R (R Z3896 u8 8) u72 72),Z1076⟩,⟨(R Z1363 u59 59),(R (R Z2619 u55 55) u59 59),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩,⟨⟨(R u65 Z443 65),Z1763,(R (R Z3122 u123 123) u128 128),(R u65 Z443 65)⟩,⟨(R u82 Z910 82),Z2028,Z3718,(R u82 Z910 82)⟩,⟨(R Z1151 u55 55),Z2258,Z3934,(R Z1151 u55 55)⟩,⟨Z1407,Z2680,Z1407,Z1407⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1444,(R u126 Z2794 126),(R u1 Z103 1)⟩,⟨(R u79 Z550 79),(R u98 Z1827 98),Z3318,(R u79 Z550 79)⟩,⟨(R Z966 u81 81),(R u34 Z2122 34),Z3806,(R Z966 u81 81)⟩,⟨Z1217,(R u45 Z2333 45),Z4067,Z1217⟩⟩,⟨⟨(R u1 Z212 1),(R u126 Z1545 126),(R (R Z2909 u119 119) u128 128),(R u1 Z212 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R u34 Z1910 34),Z3538,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u82 Z1012 82),(R Z2191 u59 59),Z3861,(R u82 Z1012 82)⟩,⟨(R u18 Z1306 18),Z2458,Z4137,(R u18 Z1306 18)⟩⟩,⟨⟨(R u79 Z343 79),Z1643,Z3071,(R u79 Z343 79)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R Z1983 u55 55),Z3619,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1103 82),Z2230,(R (R Z3906 u8 8) u72 72),(R u82 Z1103 82)⟩,⟨Z1375,(R (R (R Z2642 u113 113) u119 119) u123 123),Z1375,Z1375⟩⟩,⟨⟨(R u65 Z450 65),Z1778,(R u126 (R u125 Z3211 125) 126),(R u65 Z450 65)⟩,⟨Z924,Z2043,Z3724,Z924⟩,⟨Z1158,Z2265,Z3946,Z1158⟩,⟨Z1421,Z2691,Z1421,Z1421⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u29 Z1469 29) u61 61),Z2870,(R u65 Z125 65)⟩,⟨(R u79 Z556 79),(R u98 Z1838 98),Z3333,(R u79 Z556 79)⟩,⟨(R u18 Z981 18),(R u34 Z2134 34),Z3823,(R u18 Z981 18)⟩,⟨(R Z1231 u72 72),Z2370,Z4075,(R Z1231 u72 72)⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1562 63),(R u57 Z2932 57),(R u65 Z232 65)⟩,⟨(R u79 Z646 79),(R u34 Z1922 34),Z3574,(R u79 Z646 79)⟩,⟨(R u29 Z1037 29),Z2200,Z3880,(R u29 Z1037 29)⟩,⟨(R u82 Z1325 82),(R (R Z2482 u111 111) u128 128),Z4163,(R u82 Z1325 82)⟩⟩,⟨⟨(R Z349 u72 72),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3094 u59 59),(R Z349 u72 72)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R (R Z2008 u111 111) u119 119),Z3635,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2242,(R (R Z3914 u8 8) u72 72),(R u82 Z1114 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2653,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z512,Z1790,(R u126 Z3222 126),Z512⟩,⟨Z936,(R Z2059 u72 72),Z3739,Z936⟩,⟨(R (R Z1180 u95 95) u119 119),Z2269,Z3955,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1426,(R Z2699 u114 114),Z1426,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1433,(R (R (R u53 Z2724 53) u55 55) u61 61),(R u65 Z25 65)⟩,⟨(R u79 Z539 79),Z1799,(R u63 Z3269 63),(R u79 Z539 79)⟩,⟨Z950,(R u57 (R u45 Z2076 45) 57),Z3763,Z950⟩,⟨Z1191,(R (R u45 Z2297 45) u61 61),Z4025,Z1191⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1501 29),(R Z2884 u55 55),(R u65 Z130 65)⟩,⟨(R Z612 u80 80),(R u53 Z1855 53),Z3456,(R Z612 u80 80)⟩,⟨(R u82 Z999 82),(R u98 Z2157 98),Z3837,(R u82 Z999 82)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R u63 Z2390 63),Z4110,(R u57 (R u29 Z1248 29) 57)⟩⟩,⟨⟨Z293,Z1617,Z2965,Z293⟩,⟨Z716,(R u98 Z1943 98),Z3582,Z716⟩,⟨(R (R (R Z1071 u81 81) u93 93) u117 117),(R (R Z2219 u111 111) u123 123),Z3885,(R (R (R Z1071 u81 81) u93 93) u117 117)⟩,⟨(R u82 Z1334 82),Z2594,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z437 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3118 u123 123) u128 128),(R u65 Z437 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2016,Z3680,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1130,Z2255,Z3928,Z1130⟩,⟨Z1400,(R Z2673 u50 50),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1439,(R u53 Z2757 53),(R u1 Z100 1)⟩,⟨(R u79 Z545 79),(R u34 Z1810 34),(R u63 Z3273 63),(R u79 Z545 79)⟩,⟨Z962,(R (R Z2112 u97 97) u109 109),Z3800,Z962⟩,⟨Z1212,Z2329,Z4044,Z1212⟩⟩,⟨⟨Z194,(R u126 Z1539 126),Z2904,Z194⟩,⟨(R Z616 u80 80),Z1882,Z3495,(R Z616 u80 80)⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),Z3854,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2435,Z4120,(R u18 Z1297 18)⟩⟩,⟨⟨(R u79 Z340 79),Z1629,(R u126 Z3003 126),(R u79 Z340 79)⟩,⟨(R Z721 u80 80),Z1958,Z3613,(R Z721 u80 80)⟩,⟨(R u18 Z1088 18),Z2224,(R (R Z3900 u8 8) u72 72),(R u18 Z1088 18)⟩,⟨(R Z1364 u59 59),(R (R Z2620 u55 55) u59 59),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩,⟨⟨(R u65 Z446 65),(R Z1768 u33 33),(R Z3123 u128 128),(R u65 Z446 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2039,Z3719,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1153 u55 55),Z2259,Z3936,(R Z1153 u55 55)⟩,⟨Z1412,Z2681,Z1412,Z1412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1446,Z2795,(R u1 Z104 1)⟩,⟨(R u79 Z551 79),(R u98 Z1828 98),Z3325,(R u79 Z551 79)⟩,⟨(R Z967 u81 81),(R u34 Z2125 34),Z3810,(R Z967 u81 81)⟩,⟨Z1223,(R u126 Z2367 126),Z4068,Z1223⟩⟩,⟨⟨(R u65 Z221 65),(R u126 Z1546 126),(R (R Z2910 u119 119) u128 128),(R u65 Z221 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R u34 Z1911 34),Z3539,(R u45 (R u29 Z637 29) 45)⟩,⟨Z1023,(R Z2193 u59 59),Z3866,Z1023⟩,⟨(R u82 Z1316 82),Z2459,Z4139,(R u82 Z1316 82)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z1654 u95 95) u128 128),Z3087,(R u79 Z344 79)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1991,Z3620,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2233,(R (R Z3907 u8 8) u72 72),(R u82 Z1107 82)⟩,⟨(R Z1388 u95 95),(R (R (R Z2646 u113 113) u119 119) u123 123),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z452 65),Z1779,(R u126 (R u125 Z3212 125) 126),(R u65 Z452 65)⟩,⟨Z926,Z2045,Z3726,Z926⟩,⟨Z1161,Z2266,Z3949,Z1161⟩,⟨Z1423,Z2692,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u29 Z1470 29) u61 61),Z2872,(R u65 Z126 65)⟩,⟨(R u79 Z557 79),(R u98 Z1839 98),Z3335,(R u79 Z557 79)⟩,⟨(R u18 Z983 18),(R u98 Z2145 98),Z3826,(R u18 Z983 18)⟩,⟨(R Z1234 u72 72),(R u126 Z2371 126),Z4077,(R Z1234 u72 72)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 (R u29 Z1566 29) 63),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z233 65)⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z1932 98),Z3575,(R (R Z669 u93 93) u109 109)⟩,⟨(R u53 (R u29 Z1038 29) 53),Z2205,Z3881,(R u53 (R u29 Z1038 29) 53)⟩,⟨(R u82 Z1328 82),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z406,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z3096 u59 59),Z406⟩,⟨Z789,(R (R Z2009 u111 111) u119 119),Z3639,Z789⟩,⟨(R u82 Z1115 82),Z2247,(R (R Z3916 u8 8) u72 72),(R u82 Z1115 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2654,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z515,Z1792,(R u126 Z3223 126),Z515⟩,⟨Z937,(R Z2060 u72 72),Z3741,Z937⟩,⟨(R (R Z1181 u95 95) u119 119),Z2270,Z3957,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1427,(R u53 Z2707 53),Z1427,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1436,(R (R (R u53 Z2726 53) u55 55) u61 61),(R u65 Z28 65)⟩,⟨Z542,(R u34 Z1800 34),(R u63 Z3270 63),Z542⟩,⟨Z952,(R u57 Z2080 57),Z3787,Z952⟩,⟨Z1197,(R (R u45 Z2299 45) u61 61),Z4035,Z1197⟩⟩,⟨⟨Z175,(R u29 Z1502 29),Z2897,Z175⟩,⟨(R Z613 u80 80),(R u53 (R u45 Z1866 45) 53),Z3488,(R Z613 u80 80)⟩,⟨(R u82 Z1000 82),(R u98 Z2158 98),Z3847,(R u82 Z1000 82)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R u63 (R u45 Z2394 45) 63),Z4112,(R u57 (R u29 Z1254 29) 57)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1618,(R u57 Z2968 57),(R (R Z295 u66 66) u72 72)⟩,⟨(R Z718 u80 80),(R u98 Z1944 98),Z3587,(R Z718 u80 80)⟩,⟨(R (R (R Z1074 u81 81) u93 93) u117 117),(R (R Z2221 u111 111) u123 123),Z3886,(R (R (R Z1074 u81 81) u93 93) u117 117)⟩,⟨Z1341,(R (R Z2615 u55 55) u59 59),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z440 65),Z1746,(R (R Z3119 u123 123) u128 128),(R u65 Z440 65)⟩,⟨(R u82 Z906 82),Z2019,Z3684,(R u82 Z906 82)⟩,⟨Z1135,Z2256,Z3929,Z1135⟩,⟨Z1401,Z2678,Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1441,(R (R Z2779 u50 50) u62 62),(R u1 Z101 1)⟩,⟨Z546,(R u34 Z1813 34),(R u63 Z3274 63),Z546⟩,⟨Z963,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3803,Z963⟩,⟨Z1213,(R u45 Z2330 45),Z4046,Z1213⟩⟩,⟨⟨(R u1 Z207 1),(R u126 Z1541 126),(R (R Z2906 u119 119) u128 128),(R u1 Z207 1)⟩,⟨(R Z617 u80 80),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3496,(R Z617 u80 80)⟩,⟨(R u82 Z1010 82),Z2170,Z3858,(R u82 Z1010 82)⟩,⟨(R u18 Z1299 18),Z2453,Z4122,(R u18 Z1299 18)⟩⟩,⟨⟨(R u79 Z341 79),Z1630,(R u126 Z3004 126),(R u79 Z341 79)⟩,⟨Z722,(R Z1979 u55 55),Z3614,Z722⟩,⟨(R u18 Z1089 18),Z2228,(R (R Z3901 u8 8) u72 72),(R u18 Z1089 18)⟩,⟨(R Z1367 u59 59),Z2630,(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R Z1769 u33 33),(R u126 (R u125 Z3209 125) 126),(R u65 Z447 65)⟩,⟨Z917,Z2040,Z3721,Z917⟩,⟨(R Z1154 u55 55),Z2261,Z3938,(R Z1154 u55 55)⟩,⟨Z1413,Z2682,Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u29 Z1452 29),(R (R Z2802 u114 114) u117 117),(R u65 Z116 65)⟩,⟨Z554,(R u98 Z1836 98),Z3327,Z554⟩,⟨(R u18 Z971 18),(R u34 Z2128 34),Z3813,(R u18 Z971 18)⟩,⟨Z1226,Z2368,Z4070,Z1226⟩⟩,⟨⟨(R u65 Z225 65),(R u63 (R u29 Z1557 29) 63),(R Z2911 u128 128),(R u65 Z225 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R u34 Z1916 34),Z3540,(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1025 29),(R Z2195 u59 59),Z3868,(R u29 Z1025 29)⟩,⟨(R u82 Z1319 82),Z2460,Z4154,(R u82 Z1319 82)⟩⟩,⟨⟨Z345,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3091,Z345⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R (R Z2005 u111 111) u119 119),Z3632,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1109 82),Z2235,(R (R Z3909 u8 8) u72 72),(R u82 Z1109 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2647,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z509 u66 66),Z1780,(R u126 Z3220 126),(R Z509 u66 66)⟩,⟨Z934,Z2051,Z3735,Z934⟩,⟨(R (R Z1177 u95 95) u119 119),Z2267,Z3950,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1424,(R Z2696 u114 114),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R u29 Z1471 29) u61 61),Z2878,(R u65 Z127 65)⟩,⟨Z558,(R u98 Z1840 98),Z3337,Z558⟩,⟨(R u18 Z985 18),(R u98 Z2148 98),Z3829,(R u18 Z985 18)⟩,⟨Z1235,(R u126 Z2374 126),Z4103,Z1235⟩⟩,⟨⟨(R u65 Z237 65),(R u63 (R u29 Z1568 29) 63),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z237 65)⟩,⟨Z694,(R u98 Z1936 98),Z3577,Z694⟩,⟨(R u53 (R u29 Z1043 29) 53),Z2211,Z3882,(R u53 (R u29 Z1043 29) 53)⟩,⟨(R u82 Z1329 82),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z421 1),(R u98 Z1735 98),Z3111,(R u1 Z421 1)⟩,⟨Z790,(R (R Z2010 u111 111) u119 119),Z3641,Z790⟩,⟨(R u82 Z1120 82),Z2250,Z3918,(R u82 Z1120 82)⟩,⟨Z1394,Z2656,Z1394,Z1394⟩⟩,⟨⟨Z516,(R Z1794 u97 97),(R (R u126 Z3229 126) u128 128),Z516⟩,⟨(R Z940 u17 17),Z2064,Z3756,(R Z940 u17 17)⟩,⟨Z1182,Z2271,Z3959,Z1182⟩,⟨Z1429,(R u53 Z2719 53),Z1429,Z1429⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
