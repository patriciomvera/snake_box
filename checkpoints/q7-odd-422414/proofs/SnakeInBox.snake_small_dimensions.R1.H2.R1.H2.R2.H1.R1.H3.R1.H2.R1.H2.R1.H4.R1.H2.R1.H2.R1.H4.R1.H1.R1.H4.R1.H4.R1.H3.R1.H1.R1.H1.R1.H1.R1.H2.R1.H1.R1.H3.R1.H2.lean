import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 68725718605853) (lf 10469531676)) (node (lf 10403094675) (lf 137451571396762) (lf 7449960551) (lf 113262583201856)) (node (lf 1581213) (lf 927851487757353094) (lf 7986798647) (lf 16107044960)) (node (lf 4058562945784431853582) (lf 50033618231379) (lf 8658034801) (lf 4058562945784431853582))) (node (node (lf 13355835527) (lf 828762948696850582) (lf 436900847076180048) (lf 12215148598)) (node (lf 10268893331) (lf 139101174472885) (lf 132507192107185) (lf 737347)) (node (lf 1417385) (lf 112163810721930) (lf 1121530463204868280) (lf 16107044970)) (node (lf 1071952929991475342) (lf 14832836821) (lf 3293509) (lf 1071952929991475342))) (node (node (lf 13624369291) (lf 136901614297269) (lf 4353927054535982596134) (lf 100067235512366)) (node (lf 1253401) (lf 12953559225) (lf 138005152948403) (lf 117661569302606)) (node (lf 819750800901554310) (lf 4058707078566841466894) (lf 4612235521360850026556) (lf 819750800901554310)) (node (lf 132503030849705) (lf 118211661586583) (lf 117657408552976) (lf 132503030849705))) (node (node (lf 11745239183) (lf 9150449853405433594008) (lf 68727060930667) (lf 105565330604086)) (node (lf 1269907) (lf 1745091) (lf 139104664576181) (lf 131955757547606)) (node (lf 11745468587) (lf 62127843434513) (lf 1056831) (lf 11745468587)) (node (lf 63225610002451) (lf 136903762043081) (lf 13087473688) (lf 63225610002451)))) (node (node (node (lf 1597575) (lf 12685058197) (lf 139103053652125) (lf 10469720092)) (node (lf 14161207443) (lf 68723839311901) (lf 7449927727) (lf 12885729344)) (node (lf 12953297049) (lf 14564270279) (lf 4722911483303528562744) (lf 1876070)) (node (lf 97318524510351) (lf 133605092925651) (lf 8657969217) (lf 97318524510351))) (node (node (lf 7305658333200028598407) (lf 100617260679318) (lf 576514084792107088) (lf 14362001443)) (node (lf 14429659287) (lf 139100905971869) (lf 132507057660081) (lf 1876163)) (node (lf 1876141) (lf 7315628109) (lf 8389615707) (lf 133057014022256)) (node (lf 35737416622097) (lf 14832803989) (lf 3342701) (lf 35737416622097))) (node (node (lf 95118293049483) (lf 101717107875993) (lf 136905372803273) (lf 113261375242286)) (node (lf 14563877015) (lf 1597507) (lf 1126034063570387122) (lf 13825261646)) (node (lf 12416524455) (lf 114912858267791) (lf 139104664527069) (lf 12416524455)) (node (lf 106114751766673) (lf 118211594469526) (lf 9664512016) (lf 106114751766673))) (node (node (lf 113811198697611) (lf 12685041835) (lf 139104396091565) (lf 117659958689846)) (node (lf 14832345243) (lf 1745101) (lf 9298276040563618513076) (lf 786522)) (node (lf 783720904639398026) (lf 114912858316945) (lf 974943) (lf 783720904639398026)) (node (lf 12148170899) (lf 136903761928345) (lf 10201333784) (lf 12148170899)))) (node (node (node (lf 1335443) (lf 4353710855362368127014) (lf 138553297830044) (lf 10469851164)) (node (lf 7748434236364146507923) (lf 12953559213) (lf 16040714415) (lf 131954281152576)) (node (lf 1368227) (lf 15638077641) (lf 136905641238713) (lf 16644874360)) (node (lf 96218744414351) (lf 963886882651390098) (lf 3326211) (lf 96218744414351))) (node (node (lf 900812294652502150) (lf 66524816023607) (lf 860261) (lf 786467)) (node (lf 12282159251) (lf 4362592303) (lf 1085498367919390896) (lf 1597546)) (node (lf 56628540203047) (lf 14832771277) (lf 16980599027) (lf 138554706460786)) (node (lf 35737416572945) (lf 65426915254355) (lf 83572547584016) (lf 35737416572945))) (node (node (lf 25839664226311) (lf 136902151184565) (lf 1080992018976014504) (lf 11677769774)) (node (lf 14564139161) (lf 811075) (lf 2007157) (lf 136353267253326)) (node (lf 15637815465) (lf 936862535504150670) (lf 1139548161054703804) (lf 15637815465)) (node (lf 132504104607913) (lf 53332287348761) (lf 136349106503696) (lf 132504104607913))) (node (node (lf 13892968591) (lf 16845873323) (lf 1135039063399366828) (lf 15369420854)) (node (lf 8117414155484147122316) (lf 1630279) (lf 8121147507) (lf 16107044954)) (node (lf 15906218155) (lf 132505178579089) (lf 778303) (lf 15906218155)) (node (lf 133602945163411) (lf 4501428942933745877018) (lf 131951596797976) (lf 133602945163411)))) (node (node (node (lf 1543626759) (lf 101717107957927) (lf 6376087639) (lf 138548935098396)) (node (lf 954862087519273109) (lf 16980091061) (lf 4722875450107926216752) (lf 13825065027)) (node (lf 10773348927599370633250) (lf 1663051) (lf 136905574121656) (lf 16107044966)) (node (lf 792729753094504590) (lf 14564368595) (lf 3326245) (lf 792729753094504590))) (node (node (lf 10403045515) (lf 66524816023577) (lf 1908965) (lf 16107462768)) (node (lf 14429642887) (lf 576496490592567352) (lf 4501537042520553046098) (lf 16643981379)) (node (lf 100617059360903) (lf 8707854109071898132620) (lf 4722929499901061333084) (lf 100617059360903)) (node (lf 97318524526737) (lf 4353854987594686316566) (lf 100065222246416) (lf 97318524526737))) (node (node (lf 96216999387275) (lf 136902151184537) (lf 4501501009324950700074) (lf 131953073193006)) (node (lf 50029725442059) (lf 1859779) (lf 139104933028083) (lf 14362124374)) (node (lf 8560118009301034123400) (lf 1712209) (lf 1056891) (lf 8560118009301034123400)) (node (lf 8855234388183685070992) (lf 53332287234073) (lf 95667712540696) (lf 8855234388183685070992))) (node (node (lf 7674638247921714299016) (lf 16845791387) (lf 7584211051) (lf 133053121708086)) (node (lf 10403111055) (lf 118211393167559) (lf 7986896999) (lf 827488)) (node (lf 15906349229) (lf 1080978823360118928) (lf 8658067577) (lf 15906349229)) (node (lf 7852236853) (lf 1810525) (lf 10940022812) (lf 7852236853))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 53332555767837) (lf 13087506460)) (node (lf 12013707411) (lf 137451571331226) (lf 7449960527) (lf 117660629778496)) (node (lf 1253521) (lf 963880284776317062) (lf 7986667575) (lf 16241279072)) (node (lf 4058562945784431820814) (lf 63228026216531) (lf 8658034785) (lf 4058562945784431820814))) (node (node (lf 11208417415) (lf 101167352135846) (lf 576514084926357592) (lf 12886237248)) (node (lf 100615582834835) (lf 106115557073053) (lf 132507192074417) (lf 1597530)) (node (lf 1482921) (lf 113263322349706) (lf 2056315) (lf 16241279082)) (node (lf 1450033) (lf 16443449557) (lf 3342675) (lf 1450033))) (node (node (lf 13624500363) (lf 106115288719529) (lf 4353927053985891008550) (lf 105564793733166)) (node (lf 252215324504653832) (lf 12953559217) (lf 134706483585203) (lf 13825163342)) (node (lf 1384489) (lf 4058707078016750108686) (lf 139105067245805) (lf 1384489)) (node (lf 106114751783057) (lf 118761685926086) (lf 9664413712) (lf 106114751783057))) (node (node (lf 13892722831) (lf 9150418326558640242840) (lf 110016824868412175078228012) (lf 12214362166)) (node (lf 1269899) (lf 1679561) (lf 139104933028053) (lf 133055269191766)) (node (lf 96218878664843) (lf 62128917192781) (lf 1007735) (lf 96218878664843)) (node (lf 12282405043) (lf 119311441666201) (lf 113259898847256) (lf 12282405043)))) (node (node (node (lf 1204363) (lf 16443220149) (lf 138553297895628) (lf 10469769244)) (node (lf 12013756563) (lf 68723570810909) (lf 7449731119) (lf 15369502784)) (node (lf 12953264273) (lf 15638012103) (lf 4722911483303528431672) (lf 1876074)) (node (lf 131403519221931) (lf 118211795902611) (lf 8657838145) (lf 131403519221931))) (node (node (lf 13745036271623) (lf 1515577) (lf 1859683) (lf 14362632278)) (node (lf 100615582834823) (lf 139100905906333) (lf 132506789224625) (lf 835651)) (node (lf 1876149) (lf 14027432139) (lf 8255332459) (lf 136355548954736)) (node (lf 62126769446959) (lf 16443416725) (lf 3309941) (lf 62126769446959))) (node (node (lf 774704907479523466) (lf 136901614297257) (lf 136905372803241) (lf 117659421818926)) (node (lf 14563877013) (lf 581699) (lf 1099011914909499570) (lf 13825294414)) (node (lf 11342766217) (lf 113813078204559) (lf 139104664527037) (lf 11342766217)) (node (lf 132504104607917) (lf 1777753) (lf 9664544784) (lf 132504104607917))) (node (node (lf 11745222791) (lf 12685041819) (lf 132507057627309) (lf 12214550582)) (node (lf 12684861589) (lf 1876173) (lf 9150688575524852891828) (lf 1876058)) (node (lf 7315267629) (lf 132505178595529) (lf 974911) (lf 7315267629)) (node (lf 16308936883) (lf 977398781112287384) (lf 15369175064) (lf 16308936883)))) (node (node (node (lf 1597587) (lf 4353710855362368126998) (lf 6510338139) (lf 131951865233436)) (node (lf 810733705035423890) (lf 12953559197) (lf 131957436039342) (lf 133053792796736)) (node (lf 1400995) (lf 15638143177) (lf 136905641107641) (lf 16912449637)) (node (lf 131403384971431) (lf 1089987672217763986) (lf 3350935) (lf 131403384971431))) (node (node (lf 900812294652559497) (lf 31339772715033) (lf 893029) (lf 1335392)) (node (lf 14429642899) (lf 4228309039) (lf 1085498367650955440) (lf 16107044931)) (node (lf 100617059377319) (lf 15906513101) (lf 2072827) (lf 138555109113976)) (node (lf 62125695639569) (lf 4353854988144777773126) (lf 85771570872336) (lf 62125695639569))) (node (node (lf 43433863553039) (lf 136901614280857) (lf 1117020815994978472) (lf 15369355310)) (node (lf 119309428007049) (lf 1630403) (lf 68727597867123) (lf 138552290541646)) (node (lf 12416524425) (lf 1071971074416656526) (lf 1139548161054572732) (lf 12416524425)) (node (lf 132503030800529) (lf 66526426882073) (lf 138548129792016) (lf 132503030800529))) (node (node (lf 7600842263877932630150) (lf 16845873307) (lf 1080994217999302828) (lf 12214648886)) (node (lf 1269911) (lf 47834058006599) (lf 8121147495) (lf 16241279066)) (node (lf 12685025453) (lf 132505178546321) (lf 4722915986902753198142) (lf 12685025453)) (node (lf 16308920467) (lf 4501428942933745811482) (lf 133051108442136) (lf 16308920467)))) (node (node (node (lf 13355786375) (lf 101717107957911) (lf 6376087631) (lf 11677319203)) (node (lf 1237015) (lf 12684992669) (lf 4722875450107926020144) (lf 13826023502)) (node (lf 1384611) (lf 58829979639883) (lf 136905573990584) (lf 16241279078)) (node (lf 1071953480082866342) (lf 14832804051) (lf 3162431) (lf 1071953480082866342))) (node (node (lf 11476787339) (lf 66524279021593) (lf 1941733) (lf 16241680498)) (node (lf 14429905047) (lf 576496490592567344) (lf 4501537042520553046066) (lf 16644595832)) (node (lf 819750800968704162) (lf 1695823) (lf 4722929499901061333052) (lf 819750800968704162)) (node (lf 132503030849709) (lf 119311441748167) (lf 105562780467216) (lf 132503030849709))) (node (node (lf 113809185431691) (lf 136901614182553) (lf 4501501009324950503466) (lf 133052584837166)) (node (lf 1286299) (lf 11953940565911115726914) (lf 136905641320661) (lf 15369683030)) (node (lf 1400875) (lf 53331750412365) (lf 1056887) (lf 1400875)) (node (lf 8855301943827363070096) (lf 66526963769369) (lf 100065759117336) (lf 8855301943827363070096))) (node (node (lf 5570224147) (lf 16845725851) (lf 7584211047) (lf 136351656640566)) (node (lf 10335993998) (lf 118210990497927) (lf 7986896983) (lf 1876064)) (node (lf 8707709976289488486540) (lf 1080978823360086160) (lf 8658067569) (lf 8707709976289488486540)) (node (lf 12416622771) (lf 53332555817045) (lf 95667980976156) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 12416622741) (lf 68725987057693) (lf 113260167282716)) (node (lf 10403111059) (lf 137450900242586) (lf 7449960495) (lf 12885639232)) (node (lf 1581209) (lf 5973352521) (lf 2039929) (lf 16643981408)) (node (lf 4058562945234340462606) (lf 63228026183699) (lf 8658034753) (lf 4058562945234340462606))) (node (node (lf 13355901063) (lf 101167352135830) (lf 576514084926357584) (lf 1597603)) (node (lf 10268893319) (lf 139101174472877) (lf 132507057856721) (lf 786499)) (node (lf 1876137) (lf 1679437) (lf 8389615731) (lf 16643981418)) (node (lf 35737416622125) (lf 14564368533) (lf 3318163) (lf 35737416622125))) (node (node (lf 7453250302387237781643) (lf 106115288719513) (lf 1908841) (lf 11677491246)) (node (lf 396330512580509704) (lf 12953526449) (lf 1126034063570518226) (lf 13825212494)) (node (lf 7046832169) (lf 114912858300615) (lf 139105067245789) (lf 7046832169)) (node (lf 132504104607919) (lf 118761685926038) (lf 9664462864) (lf 132504104607919))) (node (node (lf 11745222795) (lf 9150449853405433495704) (lf 110016824881924623227781164) (lf 13087719478)) (node (lf 33537051025429) (lf 1745097) (lf 139104933028021) (lf 136353804124246)) (node (lf 11611234443) (lf 62128917192721) (lf 1007711) (lf 11611234443)) (node (lf 100617462112403) (lf 136903762043033) (lf 117657945423896) (lf 100617462112403)))) (node (node (node (lf 1335435) (lf 9002857885867424759956) (lf 121510263619740) (lf 15369207836)) (node (lf 14161240211) (lf 68723570745373) (lf 16175194319) (lf 12885737536)) (node (lf 105563586494608) (lf 13490512009) (lf 4722911483302723125304) (lf 16108003440)) (node (lf 97318524477583) (lf 133605092909203) (lf 3162371) (lf 97318524477583))) (node (node (lf 92918464454791) (lf 31339772813337) (lf 63229100089443) (lf 737315)) (node (lf 118207768879239) (lf 9298023808193998979228) (lf 1085498367919587536) (lf 1597542)) (node (lf 1026919682631073954) (lf 14832738507) (lf 8255332443) (lf 138554572243056)) (node (lf 62125695688721) (lf 9003002018649834406036) (lf 3252619) (lf 62125695688721))) (node (node (lf 918820095555379338) (lf 136901614297241) (lf 136904835670185) (lf 11677679662)) (node (lf 119309428007061) (lf 614467) (lf 9224471048769685307570) (lf 131955220676686)) (node (lf 15637749927) (lf 131405532684431) (lf 139104664395965) (lf 15637749927)) (node (lf 132503030833297) (lf 53332287348809) (lf 131951059927056) (lf 132503030833297))) (node (node (lf 13892706439) (lf 16845873331) (lf 139104127393965) (lf 12214599734)) (node (lf 12684861581) (lf 1876181) (lf 9298262528114529304756) (lf 835674)) (node (lf 11879686315) (lf 114912858284177) (lf 909407) (lf 11879686315)) (node (lf 12282388627) (lf 1117012018828214424) (lf 10201382936) (lf 12282388627)))) (node (node (node (lf 873787397950750854) (lf 4353710855362368028694) (lf 6510338135) (lf 133051376877596)) (node (lf 954848893111279762) (lf 16980123837) (lf 1974385) (lf 136352327729216)) (node (lf 1466531) (lf 14564270217) (lf 136904835801273) (lf 16913309820)) (node (lf 131403384971407) (lf 1089988771729391762) (lf 3178789) (lf 131403384971407))) (node (node (lf 5033287691) (lf 66524279136281) (lf 958565) (lf 1335398)) (node (lf 118209782145171) (lf 1432179870104207406) (lf 1085497268139327664) (lf 16107724912)) (node (lf 96218610196615) (lf 15906611405) (lf 2056435) (lf 96218610196615)) (node (lf 62126769446929) (lf 4353854988144777773078) (lf 10939924496) (lf 62126769446929))) (node (node (lf 43433863536647) (lf 106115288604825) (lf 59930565173323) (lf 11677777966)) (node (lf 7969822186296669536392) (lf 1663171) (lf 68727329415221) (lf 14362034262)) (node (lf 15637881001) (lf 1071971074416623758) (lf 1139548160517701820) (lf 15637881001)) (node (lf 132504104607889) (lf 53332287332377) (lf 85772107743256) (lf 132504104607889))) (node (node (lf 1187857) (lf 12013887643) (lf 1135037413527748780) (lf 12214681654)) (node (lf 1269903) (lf 56630687948871) (lf 8121147479) (lf 16643981402)) (node (lf 11879686285) (lf 1080978823360118984) (lf 2056431) (lf 11879686285)) (node (lf 8929043885775664726162) (lf 4501419935184131276826) (lf 136349643374616) (lf 8929043885775664726162)))) (node (node (node (lf 10134610055) (lf 101717107859607) (lf 6376054863) (lf 11678277678)) (node (lf 30238247673863) (lf 16980091053) (lf 4722875450107657584688) (lf 14362001475)) (node (lf 1417379) (lf 113813212455051) (lf 1121530463204868280) (lf 16643981414)) (node (lf 1071953480082866318) (lf 16443416787) (lf 3350935) (lf 1071953480082866318))) (node (node (lf 13624270987) (lf 106115288719541) (lf 2007269) (lf 16644333688)) (node (lf 118209782145159) (lf 576496490592534576) (lf 4501537042520552914994) (lf 16912449603)) (node (lf 783718705347707014) (lf 4058707078566841499718) (lf 4722929499901061201980) (lf 783718705347707014)) (node (lf 106114751783081) (lf 119311441748119) (lf 13087408144) (lf 106114751783081))) (node (node (lf 9731956871) (lf 7084382990303170461848) (lf 4501501008774590709802) (lf 136351119769646)) (node (lf 10537361555) (lf 1646787) (lf 136905641320629) (lf 14362132566)) (node (lf 58827026571307) (lf 62128917192783) (lf 1056879) (lf 58827026571307)) (node (lf 1466419) (lf 136903762043093) (lf 105563317338136) (lf 1466419))) (node (node (lf 5570256915) (lf 103366039781530) (lf 7584211023) (lf 138550679928886)) (node (lf 1286297) (lf 118211393151111) (lf 7986896951) (lf 835680)) (node (lf 1433647) (lf 1080978823225868432) (lf 8658067553) (lf 1433647)) (node (lf 12685058227) (lf 68725987057755) (lf 100066027552796) (lf 12685058227))))) (node (node (node (node (lf 1335431) (lf 16443187381) (lf 139103053717661) (lf 117658213859356)) (node (lf 12013723795) (lf 1548349) (lf 7449927759) (lf 12885688384)) (node (lf 1581201) (lf 14027399367) (lf 4722911483303528562776) (lf 16912449632)) (node (lf 97318524510375) (lf 102158438020455122562727954) (lf 8657969249) (lf 97318524510375))) (node (node (lf 13356032135) (lf 101167352037526) (lf 576514084926324816) (lf 13825761358)) (node (lf 12282175639) (lf 139101174472861) (lf 132507057856689) (lf 1597536)) (node (lf 1482925) (lf 7315529805) (lf 8389615723) (lf 16912449642)) (node (lf 35737416622121) (lf 16443482325) (lf 3244397) (lf 35737416622121))) (node (node (lf 95117487743115) (lf 136902151184567) (lf 66528037642343) (lf 13087653934)) (node (lf 12416393367) (lf 106115490054320) (lf 1126034063570518194) (lf 15369617486)) (node (lf 11879653543) (lf 114912858300559) (lf 139105067180221) (lf 11879653543)) (node (lf 132503030849681) (lf 118761685827734) (lf 15369109520) (lf 132503030849681))) (node (node (lf 13892706443) (lf 9150449853405299277976) (lf 139104396091597) (lf 113261912113206)) (node (lf 12684861595) (lf 1876169) (lf 136905641074869) (lf 138552827412566)) (node (lf 11745452171) (lf 132505178595533) (lf 1007679) (lf 11745452171)) (node (lf 133602945179827) (lf 136903762026649) (lf 10201284632) (lf 133602945179827)))) (node (node (node (lf 1597579) (lf 1499191) (lf 138553297895580) (lf 10469818396)) (node (lf 14161436819) (lf 12953559221) (lf 16175194287) (lf 12885770304)) (node (lf 352291) (lf 14564335817) (lf 136905641238745) (lf 16242221170)) (node (lf 131403519221927) (lf 1089988771796639938) (lf 3187075) (lf 131403519221927))) (node (node (lf 900803498022609030) (lf 35737953558553) (lf 125359560868002) (lf 1335386)) (node (lf 118209782161559) (lf 4362592311) (lf 1085498367919587504) (lf 868419)) (node (lf 1368103) (lf 15906480331) (lf 8255266907) (lf 136355683172466)) (node (lf 35737416605713) (lf 1761367) (lf 3187075) (lf 35737416605713))) (node (node (lf 1171471) (lf 106115288703129) (lf 1117024664621449416) (lf 11677728814)) (node (lf 12416393353) (lf 680003) (lf 1126033512673722546) (lf 133054732320846)) (node (lf 12416589993) (lf 1071971074416656582) (lf 1139548161054703836) (lf 12416589993)) (node (lf 106114751733905) (lf 66526963769431) (lf 133050571571216) (lf 106114751733905))) (node (node (lf 113811198697607) (lf 12684976283) (lf 1135039063399366860) (lf 12214640694)) (node (lf 14832607389) (lf 1026937276964864194) (lf 9298276040562678857908) (lf 868442)) (node (lf 12684992683) (lf 132505178595473) (lf 909375) (lf 12684992683)) (node (lf 16308953267) (lf 4501428942933745877066) (lf 10201415704) (lf 16308953267)))) (node (node (node (lf 1105927) (lf 4353710854812276670486) (lf 6510338127) (lf 136349911810076)) (node (lf 954862087519248530) (lf 12685058205) (lf 4722875450107926216784) (lf 138551351017536)) (node (lf 1859747) (lf 15638012041) (lf 136905574121688) (lf 868454)) (node (lf 131403384938639) (lf 7852466261) (lf 3309861) (lf 131403384938639))) (node (node (lf 9597722763) (lf 35737953542169) (lf 1876195) (lf 1335402)) (node (lf 12282159239) (lf 1581121) (lf 1990771) (lf 16241942642)) (node (lf 100616656707719) (lf 14832738445) (lf 2072701) (lf 100616656707719)) (node (lf 106114751783085) (lf 4353854988144777674774) (lf 95667175669776) (lf 106114751783085))) (node (node (lf 9731956875) (lf 136902151184553) (lf 4501501009324950700106) (lf 11677810734)) (node (lf 1269787) (lf 1728707) (lf 112434528969722038816768052) (lf 14362083414)) (node (lf 15637749897) (lf 1071970524325265550) (lf 1139544861982818492) (lf 15637749897)) (node (lf 7084346957107568115856) (lf 66526963769417) (lf 10939990040) (lf 7084346957107568115856))) (node (node (lf 14027202705) (lf 16845791403) (lf 1957999) (lf 131953610063926)) (node (lf 1237135) (lf 56630151012359) (lf 8121147447) (lf 16912449626)) (node (lf 15906250925) (lf 941365585509941392) (lf 2048238) (lf 15906250925)) (node (lf 1482805) (lf 4501428942383386017818) (lf 138548666662936) (lf 1482805)))) (node (node (node (lf 11208351879) (lf 100617327796375) (lf 53332555800657) (lf 12214255651)) (node (lf 47832447000599) (lf 16980091037) (lf 132507192107241) (lf 14362894422)) (node (lf 1482915) (lf 113263389532354) (lf 136904768684216) (lf 16912449638)) (node (lf 1071953480082833550) (lf 14295916693) (lf 3227973) (lf 1071953480082833550))) (node (node (lf 11476885643) (lf 101717107974297) (lf 4353927054535982596166) (lf 16912769148)) (node (lf 7896026202252887867526) (lf 576496490458316848) (lf 4501537041969656250418) (lf 16913031292)) (node (lf 819747502366670982) (lf 4058707078566841499662) (lf 4722929499900524331068) (lf 819747502366670982)) (node (lf 97318524493969) (lf 119311441649815) (lf 113259361976336) (lf 97318524493969))) (node (node (lf 96216999387271) (lf 9150449853405433594024) (lf 1941613) (lf 138550143057966)) (node (lf 10537361547) (lf 1679555) (lf 139104664576213) (lf 14362165334)) (node (lf 58827026554891) (lf 53331750412305) (lf 1056863) (lf 58827026554891)) (node (lf 63225610018867) (lf 119311441764505) (lf 10201096216) (lf 63225610018867))) (node (node (lf 5570453523) (lf 137451571396778) (lf 7584210991) (lf 13087801408)) (node (lf 1286289) (lf 963883583378350274) (lf 7986798679) (lf 868448)) (node (lf 4058562945784431853606) (lf 1728595) (lf 8658067521) (lf 4058562945784431853606)) (node (lf 12148170901) (lf 53332555816989) (lf 105563585773596) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cd62e281ad0c9d 0x1cde0d681b50c85 0x1cdc2db81ab0b75 0x11f420b833c8e6f) (w 0x11f4364473986ba 0xc3c177473b88f6 0xd5c18383528e7b 0x1d06279843e8e7f)) (q (w 0x1d0e38c847f0ca9 0x1d0c23d84890cb1 0x1d160d482bc8e87 0x1c123a3c1310885) (w 0x17b23a4c6fd088e 0x1d36223874b87b6 0x1cac38083db0be1 0x1c743a586fc8e9f))) (q (q (w 0x1d4618783ec8e97 0x141a1f1c3e305dd 0x19023a9c44709e6 0x12723aac2b1055e) (w 0x5241124757836a 0x1d6e23d85728eb3 0x8c4108475d89e6 0x741aa475f855e)) (q (w 0x1d8e195873c8ec3 0xdb4177476586aa 0xc74177436986d2 0x167c2d685a686db) (w 0x5fa231c2db08c6 0x6ac15e459f8262 0x1bc41ff86128b4f 0x1d9e1e7850a8b5b)))) (q (q (q (w 0xf1a3b4c365084d 0x13d436e40ad815a 0x120438c476b89e6 0x105436a476d88f2) (w 0x13fc372476f8826 0x1ba23b5c76b0e3a 0x1dc63b786d70832 0x1dce27a85030cf5)) (q (w 0x1dcc37284f70cd1 0x1d963b283568ee7 0x1dd627984f70ce5 0x1dde33d85010e39) (w 0xf3c21347758eea 0xffc07e86068ef3 0xf3c1ed86d50bca 0x523bdc427084a))) (q (q (w 0x3ea3bec11503e6 0xc2c229477f8176 0xd9c18e834e8f03 0x81c27747838aea) (w 0x12cc19984ae8f0b 0xc3c1e347878aea 0x111c2864789860e 0x1e3627985790f17)) (q (w 0xc1c180836705dd 0x5bc0b885508f1f 0x1e4e1f2851e8f23 0x4b23cac2930d2d) (w 0xa7c3ca4797849e 0x1e6622485168f2b 0x523cdc5330501 0x199a3cec69f0c56))))) (q (q (q (q (w 0x523cfc64100e2 0x199431087a180ca 0x1e8432f47a38c82 0x1c1a3d0c63f0d7e) (w 0x162c34247a58afe 0x18bc00a47a78dd2 0x1afc00a462f8d46 0x188c00a46bf8c7e)) (q (w 0x1a9c00a46238cfe 0x9543cb46338c66 0xf7e1ef83e28f2f 0xf8e32680710d85) (w 0x1ea631780670d85 0x1eae31980670d89 0x1eb636280710c9d 0x15da3d7c22b0429))) (q (q (w 0x124432147b18922 0x104c37547b38d02 0x104c37b47b58df6 0x10f42a747b78e0e) (w 0x13dc33347b98876 0x188400a47bb8da2 0x58c0ce46218cca 0x19a411886e48f7b)) (q (w 0xf3c33d47bf8d06 0x4b23e0c66d0cd2 0x8c438247c3829a 0x1c123e2c66d0d0e) (w 0x8923e3c6d709ea 0x6f409647c9849a 0x1b6c315864b051e 0x18fc3cb47cb82e6)))) (q (q (q (w 0x1f3614882950e2a 0x14f23e7c0710339 0x18ac09647d18a4a 0x45413f462b8db6) (w 0x10f42a847d38226 0x1f4c3cb87d58876 0x18fc09647978a66 0x9543cb863f8e2a)) (q (w 0x164c2cc424f849e 0x136428d45938232 0x1e5e29985768b33 0xa44163816d04fd) (w 0x10f426e87c28fa7 0x1f0e088851b0a3e 0x10dc3ebc43d098d 0x1f6e14a82808fb3))) (q (q (w 0x18ba3eec03b0509 0x18ca3efc6330826 0x188a3f0c64f02ce 0x19432447e380ce) (w 0x45411447e580ce 0x38431747e78222 0x31c07d47e981c6 0x1fb603280fa8fd7)) (q (w 0x1f8c34047ef81c6 0xb4c16b83c88fc7 0x1fce15986428fe3 0x1fd6340866100e2) (w 0x1fd415882af0f3d 0x188c15786208feb 0x1a1c157866c8fef 0x1fee03880fa8ff3)))))) (q (q (q (q (q (w 0x1ff633084f70d29 0x1ffe33684f70e09 0x131a400c1c5058d 0x1054212480389b2) (w 0x15fc2bc8694900b 0x202626c8516900f 0x202e2be85790e09 0x20362c085870e09)) (q (w 0x203e34385830d29 0x203c2c585850e09 0x19b42c1867a901f 0xc0e16983029023) (w 0x204e38d83830dd9 0x1a4a40ac1670341 0x205e29a86850706 0x20662fd82890cbd))) (q (q (w 0x5240dc48b0d01 0x5230ec61d0c8e 0x20763f887e78fce 0x189e34d86270029) (w 0x25a40fc42d0dfd 0x160c38e41ff83fe 0x10f426248218dfa 0x59c0ce4823886e)) (q (w 0x12ca413c069104b 0xe2c1e248298f1e 0x4f6088813c9057 0x12c4257831108a5) (w 0x120423d8720905b 0x4cc0de819e905f 0x13fc27c86e29063 0x1c042c1872a9067)))) (q (q (q (w 0x78c13f480d901a 0x10f428c4835851e 0x7b411248378872 0x12ca41dc0a31073) (w 0x197241ec30f0626 0x1bfa41fc64b079e 0x1ba2420c64f090a 0x210e30587070802)) (q (w 0x211617282e906f9 0x142a423c09f0429 0xa2415c484989a6 0x99409182609097) (w 0x484093826284c3 0x21361e9850a84cb 0x12cc257833308e9 0x97a427c12502aa))) (q (q (w 0x75a428c121024e 0x52409d41d7829e 0x215617e802890a7 0x215e33581310dd9) (w 0x142a42cc37f0971 0x118429c485b87b6 0x217e0ee84ba90bb 0x11d23d4c4130f51)) (q (w 0x80c14044758876 0x106c374486183f6 0x16bc2c648638d8a 0x57c08c80010b2a) (w 0x1114284415f82ba 0x1fa402e85c290cb 0x41411a85e890cf 0x21a610787050f8a))))) (q (q (q (q (w 0x2435c1a30305 0xc0a2c6c58f0b1a 0x5b4163458f860e 0x14fa436c1690522) (w 0x216a437c2c7050e 0x134c29e4871846a 0x21d6230853e90e7 0x85243bc02506a9)) (q (w 0x8bc10a4879846a 0xd5c2c7835290f7 0x21f60d182ba8b1f 0xae243fc1dd0425) (w 0x68c15e4881850e 0x8bc11885f49107 0x4ee088813a910b 0x218c20984170d85))) (q (q (w 0x221e202853c90c7 0xaf2444c36b05dd 0x4c4108488b8462 0x223e1d184ea911b) (w 0x153a448c1310305 0x672449c5550416 0x67244ac16f02e6 0x10b43a34897828e)) (q (w 0x8d408285e49133 0x17a23dfc20f0f7e 0x90c163489b90f2 0x227e2548472913b) (w 0xaea214c3650851 0x18c08648a1850e 0x1bf420986ec9147 0x1b43d487aa914b)))) (q (q (q (w 0x1bba3d4c8630676 0x1552453c6ff0826 0x27c2f448a9874e 0x1b4038861c9157) (w 0x22be222850c915b 0x154a458c8810501 0x6a42e648b3852a 0xf4c28648b58cb2)) (q (w 0x5f40d588b4916f 0x22d639b88b49173 0x22ee2b4855f0f15 0x26245ec2350d29) (w 0x22fe0488205074a 0x230634384130d09 0x4f224dc4610935 0x111c28447598eb2))) (q (q (w 0x8c01383c89187 0x231e1d082ee918b 0x2326038849106a5 0x232e00f802706a1) (w 0x1f8a466c2f9069d 0x6723f1c68100da 0x54422948cf807e 0x116a468c4ad0962)) (q (w 0xbf41e448d388be 0x15c42b4887891ab 0x2366090826691af 0x13b246dc45f0a71) (w 0x237628b851f040e 0x110246fc4d30a11 0x77414248e18262 0x2396223849891c7))))))) (q (q (q (q (q (q (w 0x97246bc13111ad 0x55422848e783f6 0x125a474c5170a36 0x1c41ab48eb88c2) (w 0x52409e48ed8922 0x23c63ac822891df 0x175e2f085d70029 0x23ce26484d10a15)) (q (w 0x15362a6820b09dd 0x8a208dc11b0029 0x7bc14248f583de 0xa4414148f78aea) (w 0x14f247dc57511f3 0x235c37a48fd89a2 0x23fe32685e70dda 0x12342df81a90c91))) (q (q (w 0x10dc21748b5916a 0x15f42c58696885f 0x103c17484109203 0x2b61ef80ac881f) (w 0xae21efc3a70989 0x195a208c5670ab2 0xf8428b49038a5e 0x55428d4905889a)) (q (w 0x154c32f49078a2e 0x242e29786f09213 0xcde198833700f1 0x133a438c4f710e1) (w 0x892486c53503de 0x13c42b941e583ca 0x24462be8572921f 0xe0c1f849138826)))) (q (q (q (w 0x212e2bf884a922b 0x245e10084c309d5 0x15ca48cc5850571 0xefc1d6491b8b12) (w 0x74425743ad8782 0x6c1868030923b 0xc6c22e401b82a6 0x12bc23582ee861b)) (q (w 0x82c13f491f907a 0xf6c28649218402 0x14d42bb4923888e 0x249e298854e924b) (w 0x124444bc8970341 0x10401c83529253 0x24b624585729257 0x15ca497c2390a19))) (q (q (w 0x18c1aa493189e6 0x24d60f784c69267 0xeda49bc35d092d 0xd7c19f4939813e) (w 0x24f61ff84229277 0x108a49fc3db0845 0xd7c213494187fa 0x25161af85b69287)) (q (w 0xeda4a3c1470279 0x1014211494985ea 0x197c14f85fa9297 0x24244a6c3fd07fe) (w 0x1962484c3f907fa 0x111c3a0494f8ea6 0x254603380fa8e83 0x5624a9c5290ae5))))) (q (q (q (q (w 0x253c32a402f805e 0x255617a833c929f 0x255e1e180250789 0xf0a4acc1d1058d) (w 0x4f24adc9570602 0x88c112895d8046 0x894091895c92bf 0x9342ec495d8446)) (q (w 0x24de2c3893692c3 0xfba4b1c2f50765 0x90c11149658826 0x25a641f842292cf) (w 0x19024b5c0890449 0x258628183d112c2 0xfc24b2c3fd12c9 0x91c113496d81ae))) (q (q (w 0x25c626c892692df 0x15ca4b9c5130449 0x53422849758e86 0xfb24bcc51f12ef) (w 0x25ee1e183c9015e 0x193216dc5a105b5 0x80427745a187fa 0xae24bec4c5099e)) (q (w 0x1604283497f8472 0x118a283c44709e6 0xff4212416b82d6 0x26061e5842288c7) (w 0x10fa4c1c2f50e71 0x7bc3aa498585ea 0x262605d8754930f 0xfe41fe854f0cbd)))) (q (q (q (w 0x263614382c69317 0x3ea4c7c155058d 0x8e448c499180e6 0x253e4a7865c9327) (w 0xaf24cac2f10681 0x91c28d4997845e 0x20e04181fe9333 0x5020ffc117085d)) (q (w 0xb5c1c841418222 0x10be21e84ea8723 0xbfa275c43d09d9 0x4540fa42ff85a6) (w 0xe4e16b839283eb 0xe3a0b4c11302d1 0xb5c1ca438f85ae 0x4fe088813e872b))) (q (q (w 0xc02276c4390f01 0x10f4274430185a6 0x1e0621e878489d3 0xc82277c43d09dd) (w 0x10ec239432185aa 0xc7e16a831e88e7 0x1d8a191c2d50645 0x10e4227476385aa)) (q (w 0x114621c8450889f 0x11c2237c43b08dd 0x10e422944718876 0x1e1603388ac88a7) (w 0x223a429c11110a5 0x10f448b488f887a 0x15361d3854c915b 0x119226bc43509ad)))))) (q (q (q (q (q (w 0xb3c1c344658866 0x209e2488826870f 0x227a438c58310e1 0xadc45a489f8876) (w 0x245e2c38768916b 0x93a3c7c2d30f1d 0x1efc372424f8f9a 0x1f36089886c8f7f)) (q (w 0x244a3a9c5850ea5 0x1dbc3bd486d8a52 0x57e087815e8edf 0xfba3bdc415076d) (w 0x162c21149138a52 0x267620b84269337 0x125a4cfc4131281 0x104c1f849a188f6))) (q (q (w 0x20a616988289347 0x24e2491c5831245 0x140c2b9493987a2 0x10a62c38428934b) (w 0x462000c5910001 0x165c08c45918b2a 0x16bc2cd82b48233 0xb6e2d282da856b)) (q (w 0x52000c59d0001 0x47c00a41118222 0x45e08b8014823f 0x52089c1130029) (w 0x47400a4115822a 0x165631a8014823b 0x522cbc63b0029 0x17e400a459b8c72)))) (q (q (q (w 0x169631e80148b3b 0x522d7c6370029 0x1c09640158b6a 0x36006812c800f) (w 0x4b2008c0110259 0xb640ff412d8c4a 0x13b60a684ec8b6b 0x15322fcc39d1159)) (q (w 0xb6408b454d887a 0x4b6354812c822f 0x1652312c333113d 0x1adc2cb45958d5a) (w 0x166e35a859a8b2f 0x16922cec6030b39 0x1ac42d745a58d76 0x562de80148b5f))) (q (q (w 0x1dba2dec4f70ebd 0x15f44cf46358b06 0x18e627989228c6f 0x255231dc5031271) (w 0x15ca31ec4810636 0x14c42bb46a98902 0x1dbe00f82288ebf 0x227e00680070229)) (q (w 0xfba456c52f0ae5 0xcd425849238636 0x255628882c69273 0x89411180b7128d) (w 0x26a601f8168934f 0x26ae002808911e1 0x26b6140816f02d1 0x2c04689af850a))))) (q (q (q (q (w 0x26ce18d83f69363 0x13324dac09f0769 0x119c46844cd86fe 0xf7e1cd83de91a3) (w 0x26de263839d099d 0x15ca4dcc4831159 0xf419049bb8906 0x11d24dec355069e)) (q (w 0x26fe25684b302ee 0x27063a188ad0cad 0x270e2a9817908e5 0x195a4e2c0db0501) (w 0x2c408b49bb9376 0x2241c849c7816e 0x272e04783909393 0x12c24e6c03b02d1))) (q (q (w 0x13dc2b949cf9106 0x44003861c93a3 0xdfc26449d3801a 0x7c4058822493ab) (w 0x276614a855493af 0x26b60f789ad11ed 0x274a4edc48d0aed 0x2776329825104ae)) (q (w 0xfbc25c84550a71 0x2616240898488ab 0x15ca4efc30306a9 0x2c430e49e18a5a) (w 0xa7c2a949e3816e 0x279e00f811093cb 0x12e24f4c52d121d 0xe0c4b149eb89a2)))) (q (q (q (w 0xc03389de92c7 0x27b6216845693bf 0xcf24f7c52b0ae5 0x27ce24189f18636) (w 0x15ca4fac4f90ca9 0x153a4fbc65509f2 0x120c4fb49c39386 0x23c4d549f78cae)) (q (w 0xfba4fcc3931357 0x2ec1e249fb8a5a 0x274e32989d293fb 0xf124f6c31b13d9) (w 0x102417749ff8152 0xdfc1f74a01880e 0x164e2c985a89407 0xf1c1e180890725))) (q (q (w 0x12c418884ae8b53 0x137c1c484c4940b 0x2bc1e34a078a62 0x282e27986549413) (w 0x131a4ddc65d1376 0xd742134a0d89c2 0xd400c8000941f 0xe1c2d18341067a)) (q (w 0x61d983b700f6 0x5aa00cc83f084d 0x111c24b849d0652 0x1ee269885c806b) (w 0x3520b5c5230aed 0x134428340838106 0xa1414e81688653 0xe1e47b8924867b)))))))) (q (q (q (q (q (q (q (w 0xae224bc2950505 0x1e044ae45a38456 0x25144ce48f789de 0x26ec481864c928b) (w 0x25760fe81f49207 0xa0a4ddc2850506 0x22c1124a1181be 0x26c604789b09427)) (q (w 0x2856140816d1351 0xc1e17283070b51 0x88a50bc9530c99 0xa744e94a1983de) (w 0x2876297864c9437 0x109250fc31b067d 0xd742124a21880a 0x289612382c69447))) (q (q (w 0x2652513c4670a9d 0x265607d83c7009e 0xbba3b1c3990ec5 0xf741774a298892) (w 0xf9c1774a2b87c2 0xcc439e43e787d2 0x112446e43e98742 0x13ac28d473d85ca)) (q (w 0x13941208518945b 0x139414c8552945f 0xa0c04581f49463 0xc4446e4a3384fe) (w 0x278432d4a3585ca 0x28e60f68228946f 0x147a51dc20b09d5 0x53c28f4a3d8496)))) (q (q (q (w 0x290627289d2947f 0x290e228812309d5 0xaa615482ab13a5 0x196c326852d13ed) (w 0x29161e5863693ef 0x131a4b1c4f912c5 0x158c1f7497392e6 0x292650184c4948f)) (q (w 0x193c32f83cb1281 0x154c15485fa9497 0x291a154c3f907fe 0x124c2bb4a4786fe) (w 0x291c4c58467149b 0xcec32381ff098a 0x28ac29886570636 0x240c26c86530c8e))) (q (q (w 0x13fc32a498b93ee 0x292c4c5864b148f 0x280c486498b8c9e 0x195428081ff0c82) (w 0xc6c2b189f70c8e 0x292e32f83fd0cae 0x158c32381ff1491 0x136429886570636)) (q (w 0xaa448189f71496 0x292c26c8531120e 0x193c48189f71316 0x240e0f782808553) (w 0x120c45682a90c99 0x1032154c64d0cae 0x13644b88551053e 0x11a42a8498b8a62))))) (q (q (q (q (w 0x286e1018a1a93ef 0x272e26289cb098d 0x257a524c291058d 0x14042b94a4b83de) (w 0x195c2408654949f 0x294e1c183b294a3 0x196a52ac4230c9d 0x10b421f49f593ea)) (q (w 0x295e1a782f10caa 0xf1a52cc4e70a35 0x23a23b0c2fd0ec2 0x28da52dc2e509c6) (w 0xe741774a3794a2 0x27d64fa8a3694a3 0xbba51bc44b0279 0xf444da4a5d89c6))) (q (q (w 0x297e1b28424936b 0x1932530c52b0d51 0x21c14049f593ea 0x2996105828094c7) (w 0x299e17282f90b51 0x1f42534c03b06a5 0x1aa432a47d189a6 0xa9415089d294d7)) (q (w 0x29be172840c94db 0x3ea538ca6d0aa5 0x16ac26b4a738f0a 0x7e41cb84d785b6) (w 0xe3405a83c483f3 0xe2426d84c4872f 0x14fc0fc85388b57 0x1184212830506c6)))) (q (q (q (w 0x191432885630cae 0x1d0c50b8659096e 0x29544fa864f0cbe 0x190410d83c683f3) (w 0x7fc280830b098e 0x2584325865511d2 0x14c432786530c8e 0x7e426c85170a36)) (q (w 0x197452a83cb13ea 0x7e450e897483f3 0x270432641f98cae 0x22220fcc1f91416) (w 0x86c265430586ce 0xe2426d83c50a36 0xdac22489be86c7 0xd4a4b0c48d05de))) (q (q (w 0x23324bac31d00ce 0xe341e248cd86d6 0x195c29386a89383 0x195c2938a6a8d53) (w 0x18744ba89609417 0x7fc329839706c6 0x12343b0865d0c8e 0xd8e15486490796)) (q (w 0xd8c32085011415 0x16aa1b1c6550cbe 0xd8c1b389610a6a 0x1924329864703fe) (w 0x197a1b1c65d0552 0xd8c3258a471416 0xd8e0fc89f514aa 0x19244b0c48d0ebd)))))) (q (q (q (q (q (w 0x7e44fa83630552 0x25d64ed864886c7 0x1aa2505c2f91379 0x1aa632f865509e6) (w 0xd8a50bc1f30509 0x7e4246875f0d52 0x7e64fa82a90c92 0x197a1b1c1dd097d)) (q (w 0x1aa60fc864f0b42 0xd250ec3990725 0x31201ac41f07ae 0x1d7c4fa40c58056) (w 0xcbc1a743d78d52 0x134426c894e883f 0x1d0c4568034929f 0x195435485370cb2))) (q (q (w 0x193c1fd86510c8a 0x14c4484403583f2 0x193c0fc86a913ea 0x1974279803483f3) (w 0x27d435484d9129e 0xba423940358caa 0x123401a81f887f7 0x1934154864907ae)) (q (w 0x7e648b85b6806b 0x15ca154c3830769 0x1df414043d78ed6 0x242618489bc8d53) (w 0x24224a7c3d30cb9 0x155a484c48d05c6 0x12c425682c30a1e 0x146425382c6937b)))) (q (q (q (w 0x150c234854713ba 0x26f41fc84208a87 0x15f432f85430796 0x162c32185830cba) (w 0x146a2a3c5870cb2 0x151c4ee89f589ca 0x7544e985b706be 0x12c425681510396)) (q (w 0x19742c586430a86 0x197c2c386590b06 0x143c53845478afa 0x13942a94a478896) (w 0x11a40e889d314da 0x291e52384ad0966 0xbbc53683350aa1 0x191c189844b0a1e))) (q (q (w 0x146252ac3a10ca6 0x12b42a4846913ba 0x162c3218a4714aa 0x161c32c85830cba) (w 0x15262a3857d0cbe 0x15542a9846714b9 0x191c224844b14da 0x13942904a5d8ca6)) (q (w 0x11a40e889dd13a6 0x2902535c4ad0966 0x29b425885510396 0x129c4ee82c69483) (w 0x112c5368a4108d2 0x151c2a48a4194d6 0x160c32e858b0c86 0x15f432f85870cb2))))) (q (q (q (q (w 0x112c53682c68a8f 0x155a2a4c4ab0a2a 0x72c53689d309ca 0xfa42a484af123a) (w 0x15262a186530c8e 0x155c198810706ed 0x112c53682c70a22 0x29c62a183110956)) (q (w 0x12bc28f81cb13b9 0x29c62a1854914e2 0x29d62aa891d14d9 0xbbc4ee83a30a31) (w 0x297453a846708d2 0x194c323830f07d2 0x160c32e858b0c86 0x15f432f85870cb2))) (q (q (w 0xe9c1774a758a8e 0x297453683310aa2 0x191c18884a50896 0x13942a844a58ca6) (w 0x24740e58a6d13a6 0x152c1634a5d895e 0x11a44ee852114ef 0x29d42528a5d0952)) (q (w 0x190c324854714e2 0x19642c1865d0b16 0x193c2be865f0b0e 0x29b44aa85508953) (w 0x15d4225849f0946 0x274c27285188a8f 0x25560e581d113ba 0x11a44ee8a770a31)))) (q (q (q (w 0xfa428b4a7192aa 0xffc1f94a758a9e 0x191c1f489d894ef 0x197c2c586430ca6) (w 0xc1c3254a798afa 0xcc44fd82ef0706 0x95c536855507f2 0x138c32d8a790a3e)) (q (w 0x29c425a8a7509b2 0x195c18d854712aa 0x196432f84a90aea 0x161c2be86430cba) (w 0x191c327858b0b06 0x12a6324864d0ca6 0xd22a3c38313f5 0x150c4de44a98952))) (q (q (w 0xcd42564955948e 0x191c4848a5505de 0x12344aa83a10ca6 0xbbc1968a569213) (w 0x196c25684450892 0x195c48485310a86 0x194c32389550742 0x162c321855d0ab6)) (q (w 0x15f432f85830cba 0x24262c38659091a 0xa9c2fd83ff0841 0x152417784e30aa6) (w 0xd641b3836b07d2 0x194c32383cb1212 0x19742c586430c9a 0x12342be865f0b06))))))) (q (q (q (q (q (q (w 0x274a153c5870cb2 0x12c40e589dd13ea 0x290453585430896 0x148423489dc8843) (w 0x138c29984a514ba 0x10841b3836b05de 0x196432f848d054e 0x161c2be86430cba)) (q (w 0x194c323858b0b06 0xd632784a9006a 0x12b2153c2570a3d 0x5dc2a844218a1e) (w 0x12a601b804a894b 0x14642a1c3a309d5 0x242610585188a93 0x25562b385610a79))) (q (q (w 0x16da4dec5610fa1 0x15842114a4194be 0x29561e8864a948f 0xd42b081071481) (w 0x197c2d0864f0cb2 0x22408845a18c9e 0x2e407d4a418046 0x297617e83c694af)) (q (w 0xa0a535c52f0ce9 0x10144cd4a6d82ce 0x29d614485fc94e3 0x176a53cc2390cf5) (w 0x176a53dc67b07b6 0xffc2124a7d8152 0x1f041ed8a7c94ff 0xe643b247c18cf6)))) (q (q (q (w 0x29f646a82fd078e 0x21d224dc4790935 0x21f40ce48758a4e 0x6940d3811890fb) (w 0xa0c0fe82848233 0x440068620834b 0x250c33341a78ce2 0x2a0e1af85b89503)) (q (w 0x268a542c3910991 0x1c0d34a8787fe 0xe8c1cc84c4834f 0x2a2e14f82829513) (w 0x67a546c1c70339 0x6ec0ce4a8f8956 0x2e405986209523 0x2a561cc83909527))) (q (q (w 0x2a5e494813f0341 0x155254cc1fd0aa5 0x71c0cf4a9b8a66 0x2a760388354838f) (w 0xc824e4c3991391 0xd7c4ce432b8656 0x2a860f5827e953f 0x2a8e07180e10c41)) (q (w 0xa020d3c671034d 0x53409f4aa583e6 0x7ac26e84c6954f 0x16e448b866c9553) (w 0x2aae1588661020e 0x2aac33b848d1501 0x1984083866d0b72 0x26a413f4a818562))))) (q (q (q (q (w 0xa4414781a69557 0xa0c045827e955b 0x1e7c0308a82955f 0x13ec1544a838c82) (w 0x2ac618d83f28553 0x8bc3e283e50bd1 0x34c0a980328f8b 0xce40ba804a81a7)) (q (w 0x290c47441758962 0x8040fa48dd91ba 0x27ae4f585169487 0x2ace1e18a41078d) (w 0x20b243dc13110f5 0x1c1a55ac1210376 0x1c44314ab78936 0x2aee11782b89573))) (q (q (w 0x5cc55ec1fd0559 0x2b0650e83c6957f 0x18ca561c2fd11aa 0x1f8454b4ac58172) (w 0x5f405d80b90166 0x1f863b88ab910c6 0x15dc31985351585 0x1f8407d80e101c6)) (q (w 0x1f864318ab90ee2 0xd5255cc0870229 0x2b1e476832b8656 0x432564c42d0885) (w 0xf1a565c24d058a 0x235447683550ec6 0xc24180476385fa 0x2b3e1e483c5159b)))) (q (q (q (w 0x1f863f0849110c5 0x6724ddc1671375 0x134c4384ad1891e 0x2b56097821695a7) (w 0x2b5e08981110341 0x2b6616982d511d9 0x124403880b90ec5 0x1c43f480fa8ec7)) (q (w 0x1bac20a86d50ec6 0x2b6e43187e10826 0x12441a98043152d 0x81c255851695bb) (w 0x53c130825d03b6 0x265a56fc077058a 0x2a42f385710abe 0x1b5456d80bb0cd6))) (q (q (w 0x2b863f084150826 0x1bd411a83db1175 0x71437884510a3e 0x2b7c57088c1037a) (w 0x10c47682f9077e 0x12444528a9702c6 0x68c33580a90bce 0x2ec059862f15ba)) (q (w 0x1b54375876315b6 0x104c4318071082a 0x2cc31788270fc2 0x105436a876315b6) (w 0x218c3f084130dd6 0x2e4059862e8fc3 0x1f163e2866c9177 0xbf446a8399078d)))))) (q (q (q (q (q (w 0x15a42b8821495b7 0x179405985d695bf 0x2b8e178844295c3 0xf2256fc13115bd) (w 0x41c4604ae59582 0x2b9e0d681ab0b86 0x1cd40d581070d0d 0x1f7a574c7e10c9e)) (q (w 0x21d2575c0e101c6 0x170c08388c10512 0x157c202849b06ca 0x36c3044aed8826) (w 0x2bb62098ae715da 0x134426c87530de9 0x39c07488c10aa6 0x1032073c4130202))) (q (q (w 0x2bbe2a98551066a 0x1bd2578c4c704d6 0x2bc426884d90a0e 0x229457687b701ce) (w 0x123437781ff0de2 0xe4c3268a7d0aea 0x143f887e10f6a 0xf1c1e588d515b6)) (q (w 0x104c0798aeb05fa 0x1364283870481cf 0x36c37e8af109a2 0x159418c83f48a0f) (w 0xd441ac849a87eb 0x141c383884307ea 0x2ba406d83930dd2 0x123437f81ff0e02)))) (q (q (q (w 0x39c37d8a7d0aea 0x23541e3837f0796 0x2bac00282fd15b6 0x157c06b80f30fe2) (w 0x85c0ad88e281cf 0x15b42b8853502fe 0x193c0988ae90ad2 0x235c38243f58fc2)) (q (w 0x60c028815e8a0f 0x1bfc2b6857102fe 0x2ba437c86a503c2 0x19b43f0864f0262) (w 0xfd438140518176 0x1a1c08385c500a2 0x85c119822d045e 0x19b42f48131042a))) (q (q (w 0x15c404d80bb0152 0x1f8432780e70ad2 0x3ea028c0e701f6 0x111424c422d81ce) (w 0x1c422b2c51f07eb 0x126c37747b7906e 0x157c08385c306ca 0x179c4cb88c10826)) (q (w 0x157c2b88ae70152 0x1f8432686f70826 0x39c07d80510826 0x238e0d5899691af) (w 0x1e32573c33106f9 0x19aa3c6c3db0472 0x235c0288ae98826 0x19b2028c0e70efe))))) (q (q (q (q (w 0x39c3bf88d795d2 0x141c20988fe95d3 0x296c1c945078fc2 0x2b8c1e148ff877a) (w 0x10b409885690ada 0xfa419989d895d7 0x1d9418e857506a2 0x3c1df83dd1456)) (q (w 0x1bcc47f8aea877f 0x10342a94aed892a 0x23a428d82e30582 0x296c080853109b2) (w 0x2bac3814af38f6a 0x2cc47f8aed0826 0x14457487b5092a 0x171420985c291ff))) (q (q (w 0xefc57988fe95d7 0x1ed405484950a0e 0x26c47188c100a2 0x229c2af857115d2) (w 0x17a420985e680a3 0x193c209864c877f 0x1f841df80510a0f 0x2cc05c87df0152)) (q (w 0x141a028c0e701f6 0x14445245078fc2 0x1c0420986f080a3 0x1c0c20986f28abf) (w 0x21a420986f49183 0xd543c1888890d3 0xd4a3c1c00f091a 0xbe43c782ef063a)))) (q (q (q (w 0x1e0e007848d0f06 0x11023c7c1cb1491 0x23044528131085a 0x15b42228535114e) (w 0x39c3bf88d70ad2 0x157c24685770a0e 0x147c434488980a2 0x1c12434c22b046a)) (q (w 0x229247fc6f50826 0x21a410a85070262 0x235c2b485711112 0xefc04d80e70efe) (w 0x141a434c22d0152 0x23fc11a809b15be 0x1ed42bb878307ba 0x1dfc46b80a9077e))) (q (q (w 0x2e405987df01ce 0x157c246822d10d2 0xf1a028c8a500a2 0x972073c3130616) (w 0x146c48382030582 0x1460288862845b 0xf241e280211599 0x1e0e28a84b4877f)) (q (w 0x235a227c0e7089d 0x23c0d688f11122 0x157c3d48aeb114a 0x1f842b685710a0e) (w 0x12340368063009e 0x3dc431834d0792 0x1423efc57700a2 0xfb41e247a98f52))))))))) (q (q (q (q (q (q (q (q (w 0xb8c3c48a0a90d3 0x22460f888f09113 0x235c1e4813115c5 0x15a42b681ed011e) (w 0x23fe028850701ee 0x4c42b4856d15c5 0x107c25845698a0e 0x68c0d6855f06ce)) (q (w 0xbbc0c185070aea 0x15a41e483c70732 0x23fc47888d70262 0x222429a88c1085a) (w 0x141c57588a5114e 0x1f842b685710f6a 0x18c07b87f1009e 0x15d4028886300da))) (q (q (w 0x1e72028c7df0f52 0xa0220fc0b70162 0x2c05f433d867a 0x107c07d45078006) (w 0x88c05b8ab88abf 0x4c437e4569844e 0x26fc18583548adb 0x216a3d4c48d06d6)) (q (w 0x1443b847b589a6 0x1dc604f887880a3 0xc0a3efc32106ad 0xc2418147e18616) (w 0x218e0128ac690b7 0x21e60d082750451 0x24d2452c42d0975 0x12b2453c53309b2)))) (q (q (q (w 0x1d5a460c48d0892 0x11f623e858906c2 0x1d5e3aa87f30cc1 0x283a2b6c56d0cd9) (w 0x2a244e547f38b0e 0x23fe28189b491af 0x29da4dac14f0a31 0x1a4a4dfc5710ace)) (q (w 0x2762505c5cf0386 0x1c2cb49d98a66 0x1a507c70f001a 0x227a53bc1bd036e) (w 0x18ba56fc1bd036e 0x662571c00d000e 0x159c1f94ae9827e 0x66a575c31b0ae2))) (q (q (w 0x3400381130222 0x15842124aed825a 0xffc3354af38ae2 0x66c01c89e695eb) (w 0xe0c4d149e7833a 0x2be618d89be95ef 0xa0c13e853503e9 0x10042aa867c95f7)) (q (w 0x2abc4f34afd87f2 0x2bb60088aec95ff 0x58457fcaff0505 0x2c0e1c184bc9603) (w 0x126a582c39b0725 0x100443a4b0786c2 0x158443a4b098512 0x2c3600886229617))))) (q (q (q (q (w 0x1a2c0b08167000e 0x15ac2b088c2961f 0x1c0068b0c9623 0x6ec4f34b0d8d16) (w 0x15845834b13891e 0x20b45888690960f 0x2c5e2478ab4962b 0x2c6626389b70f01)) (q (w 0x23d258dc06b0c45 0x123c0cd4b1d814e 0x159c42f8228963f 0x10b426980a70ad6) (w 0x1a3458ecb1d0d26 0x10144de4b218d2a 0x1a2c2698b14937b 0x5e40b986950d1a))) (q (q (w 0x10145754b15961a 0x35c2ff86870d0a 0x4f400f80fb0536 0x1a44246848f0d02) (w 0x1a4c2698b151622 0x2c3459082191632 0x14dc1158249014e 0x1a5410185b50d1a)) (q (w 0xccc23a4aeb820a 0x123c58ac4af0966 0x214407e82ac9647 0x414101853715d6) (w 0x2bae138819a90a3 0x80c3ab825f029e 0x21440828b210aea 0x134c29a86929643)))) (q (q (q (w 0x5e441686911622 0x2c840a48b0d02e6 0x8ac34a88510aea 0x80c082868d0d16) (w 0x1a141fe8b0a90a3 0x225424786910d0e 0x1a1a590c28700d6 0x16ec34883611442)) (q (w 0x4fc03087f5163e 0xa6c2ff8b2115d2 0x1d5c586816f02e6 0x80c428824d04b6) (w 0x214608285710ac2 0x288618d89bf0d0d 0x35c06d86850bfe 0x15d43d982831643))) (q (q (w 0x1a42592c75702fa 0x6ec3fa85bb160e 0x66c0d081a30372 0x1d5c5868b0f164a) (w 0x11842238936964f 0x2c8c34849378ade 0x67c3fa8687126e 0x53c09087570a6e)) (q (w 0x41412d869502aa 0x2ca607080fa9647 0xc6c3424b2b8142 0xa417886870e72) (w 0x6545958113014a 0x1ecc592869102ce 0x19fc0a98b23091e 0x1d5c0be88510d1a)))))) (q (q (q (q (q (w 0x111c46f4739820a 0x123c58c86910d26 0x8ac2b585610aea 0x1a542da868d0a6e) (w 0x133434948df820a 0x1a0c1e78a531346 0xbc457c868110aa 0x100406786870052)) (q (w 0x36c13d86850bfe 0x15c42b5856701ae 0x2940d082070b6a 0x7ec12988df0d2a) (w 0x1d5c4288739164e 0x47c05280fb020a 0x237c33f81a102ce 0x1ce459381fb04a6))) (q (q (w 0x33e082875710a2 0x33c032806b023d 0x1ce459387570cfe 0xc32067c10510a2) (w 0x1a143fa84cd885a 0x56c29a80fb0d26 0x284070827d0502 0x1ce459381fb019e)) (q (w 0x414346856f0ace 0x19458d40cf90a2 0x2c6e06889fe8e73 0x33c1268b1d0d29) (w 0x2c62067c1050d1a 0x14dc10c8b1d8a6a 0x41426986930a0a 0x97c0fd8b1c9647)))) (q (q (q (w 0x14dc26986931646 0x33c0a485b5020a 0x2be43404b238a0a 0x17fc3438685158e) (w 0xc07d80fd01ae 0x237c593c0a500d6 0x4fc12f802703f6 0x33c0a481050eae)) (q (w 0xbd4221425f8a0a 0x12e246fc56f0ad6 0x27fa596c56b0ace 0xf244628acd959a) (w 0x237c3418b2d06fe 0xcec097868d085a 0x2b3656683c891bf 0x141446f8b1d0d25))) (q (q (w 0x33c12f8219014e 0x14dc08285b51646 0x27fc3b3868291bf 0x15ac2b080d10d0e) (w 0x4f23b3c1050456 0x3ea58ec01f00e2 0xdfc2008b1d12da 0x1a0407e87670bfe)) (q (w 0x29c2b8856711be 0x2c8c067825f0292 0x97e0828685020a 0x9c5878b25164d) (w 0x9341298757027e 0x33c0a4825f0d2a 0x188a067c10510a2 0xa0212fc0e101c6))))) (q (q (q (q (w 0x10923b3c28502de 0xd7c50f485186be 0x1a1446fc5710ade 0x1a3417a8682943f) (w 0x414067868e9647 0x2c96101827e819f 0x2c9e0a781490335 0x15bc596c31b0685)) (q (w 0xd7c3bc4b2f8ae2 0x15c42b783429663 0x2cd62b38af69667 0x1a5a597c2f5165d) (w 0x2cde08280cf0f2e 0x131a59cc29d1465 0xe6c1c84b3b83fe 0x2cac0ca8756967b))) (q (q (w 0x22a42174b3f83da 0x2c343c881711153 0x2cfc0fa824d0492 0x33c34b82830502) (w 0x2cfe59b8575020a 0x223c4ff8b030d05 0x15ac2b384d10bf2 0x1a0a581c1dd0d26)) (q (w 0xe844ff8687166a 0x2c14236840d07f2 0x2c3458185530aa2 0x1a5c0fa824d0492) (w 0x35c3498575019e 0x2c0e0828b370d0a 0x5a419a848f08e5 0x15d43c885530aa2)))) (q (q (q (w 0x11cc24781689683 0xba41d3855502e2 0x1d5a5a1cb410aea 0x10bc126825b161e) (w 0x2c0c13f8b411686 0x2cfc07180e101b6 0x15d408280cf0d2e 0x38c5a04b03966e)) (q (w 0x7ec103828104fe 0x41406786971606 0x662581cb370aea 0x2c3e12f826f00d6) (w 0xd84341863d0d09 0x28404785bb159a 0x6640fa806b00c2 0x15d43478571050a))) (q (q (w 0x1a340be87b30922 0x2c3c59b848f0d22 0x53c0a482490eae 0x33c34b829d161a) (w 0x2b360828b030406 0x2cac07d80a50c45 0x2b34595c19502ce 0x9240a48757161e)) (q (w 0x80c14e8b0d029e 0x41406786971606 0xec07d40cf966e 0x2cac3ab80a7135a) (w 0x1ce43f54acd8aea 0x2b3450b83870eae 0x33c59b8575020a 0x5f451087b28fd7))))))) (q (q (q (q (q (q (w 0x3441e383909443 0x9c2da890d136e 0x28843ab81ef11ea 0x36c05286850bfe) (w 0x1fac06b825f01c2 0x15d4082868f019e 0x134c44340cf966e 0x14d432f88190cb6)) (q (w 0x19742b385610a66 0x193c07e82b10bf6 0x274c3b380cf0562 0x93411f80cf0562) (w 0x1d9e51c82190492 0x10ec156840d0a9d 0x3f421e82eb05da 0xa1414081610022))) (q (q (w 0x10141fe86088fd7 0x1c9a4aac4d312aa 0x288637b86d311be 0x1c8c39489370d9d) (w 0x2c1a49bc9550e36 0x1b443958955836a 0x24de51089370e4a 0x17342e484d31621)) (q (w 0x2b362e985cf0ba2 0x1bfc3d689550e01 0x2ad456689370e0e 0xa1c156812902f2) (w 0x13c0c8807104fa 0x14d407d80fd0206 0xac43f585750a66 0x24de2348b168fd7)))) (q (q (q (w 0x28e410c87eb0ecd 0x8fc06781050456 0x3ea3b3c249049a 0x225414147eb80d6) (w 0x2cc4319495582c2 0x169400a881d0f3a 0x19403087850c4e 0x15c42b080fb00d6)) (q (w 0x1d9c12680cf0562 0x15c42b08018956b 0xd7c2b8856f132a 0x16dc3c286490c9e) (w 0xffc32640198206 0x93406880189607 0x2ad406782b10ece 0x1d9e1ff88508033))) (q (q (w 0x16e200cc01901f5 0x158453f4ab591be 0xabc1588a830ae2 0x3f42fe866b019e) (w 0x33c157801901f6 0x33c15780190cda 0x7ec5924019818e 0x2be43d8866694ff)) (q (w 0x1fe406b827b0cea 0x36c2fe81050eaa 0x33c15780190cd6 0x2acc59a86689507) (w 0x14d40d08679004e 0x199406b8a7f0aea 0xffc068806b01c6 0x41455187550ff2))))) (q (q (q (q (w 0x6433580db0bfa 0x2c1e54180cf055e 0x2c3e0a781490331 0x69c5898a5f0ced) (w 0xffc5418b07161e 0x17f408185b90ff2 0x38406d806b0cd6 0x15843aa86651546)) (q (w 0x33c15781050ae2 0x22a427447558032 0xd7c1b286cc9153 0x15c42b084251507) (w 0xffc30c4acd959a 0x2b365668b0787fa 0x182437982891379 0x2b3656686f70dea))) (q (q (w 0x1bfc3058b090dd1 0x154456687070e02 0x29c2b088f51152 0x5cc0bb81b901fa) (w 0x6840cc85750922 0x1400481391626 0x8fc00c80cf0456 0x1fa2566c755049a)) (q (w 0x16bc313859d15f2 0x2c4606b80e301c2 0x2c5e07180e10c65 0x2c9624880fd1622) (w 0x36c56b8ad91621 0x2c9458b80e101c6 0x6407a8019159a 0xdfc58d8968959b)))) (q (q (q (w 0xffc12685710ac2 0x17ec3aa864f0c9a 0x33c158801901b6 0x2c9632783ff1346) (w 0x2b3432680db0bf6 0x35c06782b10ace 0x123c0ed4acd8032 0x207409c81a10332)) (q (w 0x2c6c046810301c6 0x2072595c0a70492 0x38c0538b2b00d6 0xffc59a4b2b81c2) (w 0x1bec375870f1663 0x4e400388f50c1a 0x2cd615889d3014e 0x36c595862b0fce))) (q (q (w 0x4b44e980e101c6 0x33c1588105159a 0x92411f801901ae 0x2cd23f3c755014e) (w 0x384315811301b6 0x2b3601f80d7025a 0x193406b85671649 0x58415880db0bf6)) (q (w 0x8fc12487e7159a 0x33e06780190eaa 0x2aca11fc1910451 0x44c114802701a2) (w 0x1fc401f80e104ea 0x1f9c0678acd814e 0x43200cc0190eaa 0x2be432b40cf8372)))))) (q (q (q (q (q (w 0x1f9e2b889168eab 0x2cea592c0bb11e1 0x159c5434b2b8aea 0x17fc3428687166b) (w 0x193459a85fa966f 0x185c1ed85d49677 0x1bd41ed85e6967f 0x2d1e0738452968b)) (q (w 0x2d262b885611285 0x18e432c4b4b87b6 0x19742ec86550c9e 0xa41f080d2969b) (w 0x144c2624b4f878e 0x12445674b51878a 0x199c55a866c96a7 0xf2c5a44ab58cea))) (q (q (w 0xffc1f84b55878a 0x2d661c68ace96af 0x525adcb0f15d1 0x2d76035806100ca) (w 0x5415781070c45 0x80c13e4b5f8c42 0x2ba4162825d03f6 0x2d7c0b38b61961e)) (q (w 0x6405c80bb01e6 0x9c5604b6396ba 0x14d40d08b65918a 0x1fe25b3ca7f0aea) (w 0x1a04347831b137e 0x2c2a5b4c6850bfe 0x19f433a86770512 0xabc2fe866b15fa)))) (q (q (q (w 0x123c5a0847116d2 0x1d8c5b3827b0aee 0x49c09582070406 0x38c5af80db01ae) (w 0x2bf65ae8b6301f6 0x19d418d89bf0cd9 0x2c2e33385fd0cd6 0x4943b18b69055e)) (q (w 0x35c00c8afd04ba 0x3ec0718b5f01b6 0x16fa57ecb5d16c6 0x172c2e3876315f2) (w 0x41c2e185b30b8a 0x38c06b8b5f15fa 0x2d745b180fb01b6 0x172c0dc889e95fb))) (q (q (w 0x2be437d4b5f8e16 0x227c36386eb0c1a 0x12445af810d0372 0x2c3c0cc81a1058a) (w 0x4e411481fb04ea 0x36c57e881d0fe2 0x2d8c07d80d701c6 0x4257ec01916ba)) (q (w 0xb04101810d0536 0x8a40a4819104fa 0x10042114b6383da 0xf142e985c30796) (w 0x9f4141808f0a66 0xf125b4c5710ac2 0xc6c50188bf917e 0x9dc2e985c30802))))) (q (q (q (q (w 0x15c42b385770a66 0x280e2e585b30032 0x2dae2b885611279 0x17145b481951405) (w 0x16ec08082c10b66 0x16fc5b185b9055e 0x3ec03880610b8e 0x6457e80e10166)) (q (w 0x2bf605c87ea9407 0x1bcc38188df0d9d 0x2bce1af8af296d3 0x15da5b6cb4b0de9) (w 0x2cc07d8b6f832a 0x2dc60b38afd0226 0x645b88277117d 0x59c57e81130166))) (q (q (w 0x1bfc31c872096e3 0x2dce38b87250bde 0x15c42b08a83084d 0x1bf426686e896eb) (w 0x2da45ba84cd8d8a 0xf2c1f6883d16e6 0x64115856f0ace 0x15bc2b384cc907b)) (q (w 0x26843a686d0899b 0x1d3c202846115e6 0x2a0c5ba874b167e 0x2dcc5b484cd1442) (w 0x55441e83c71052 0x8ac2b08263024a 0x1baa266c5330032 0x95c00886c711be)))) (q (q (q (w 0x1d2e03a8019021a 0x1fe437d82570021 0x1d2c38580108e9b 0x1334086874d04ae) (w 0x133605980750032 0x1d2e34782af0ce9 0x1d400c82510219 0x20f655a866a8e9b)) (q (w 0x237c2f187b50da1 0x64115856b0ac2 0x2ad642189229343 0x15c42b389a10d8a) (w 0x1bd456986e8967f 0x13c00c8b3f0bce 0x2886510870695a7 0x2b4e0278ad316d1))) (q (q (w 0x1c8c26988710dfd 0x288456987250bde 0x14cc266874d107a 0x56c50180750032) (w 0x654038804f02c2 0x65411485770312 0xdfc05980fb0322 0x2dc41c6838b011e)) (q (w 0x13360b38afd0226 0x15c42b087670d4d 0x1a8c56c869b0c06 0x1d3605d881c8c07) (w 0x133650186030999 0x207431182af1545 0x4e4114476781c2 0x1d400c810c90e3)))))))) (q (q (q (q (q (q (q (w 0x95c0034a219406 0xc540694ad384a2 0x27c2069c3c70052 0x1bd24f8c5710ade) (w 0x1bb43788ad30c72 0x8ac37585e70dd2 0x2a0c1b08700967f 0x18e436849f193e2)) (q (w 0x1b1436486cd15a6 0x2da611586c70bc6 0x27c43858ad316e5 0x34c1788b3f16d2) (w 0x15dc24784910326 0x58403a80190456 0x180c08940d39406 0x38413d8a2101a6))) (q (q (w 0x280c26680f501e6 0x2cc3fb40d382ce 0x20f2266c77f01f6 0x1fe43fa8a1f055e) (w 0x1d2c02780751472 0x6443f881131472 0x2bf4266807101ee 0x280c06980db0202)) (q (w 0xabc3d140d382ce 0x13360be806b0e72 0x38c032877f16c1 0x2d9c3b346038006) (w 0x7ec101827d01e6 0x180c2668b0f04ba 0x4323d1c01901a6 0x2ec40e8afd01b6)))) (q (q (q (w 0x180c50180750f46 0x6623d1c01901a6 0x2ec40e806b0272 0x18641fe89a28fef) (w 0x1bfa30cc5670c16 0x159c30c8b35156a 0x250c37446198ae2 0x18662b885610c32)) (q (w 0x1b143618b350c09 0x7d42898af10c32 0xdfc1e5839904c6 0x9c5598a7f04fe) (w 0x15d424881ff118a 0x279c587819901ae 0x280c004806b15fa 0xb143fb82c10202))) (q (q (w 0x34c00c86030f46 0x9f40fd8afa83ff 0x7fc5ad80f50c33 0x1e8c16282c10fee) (w 0x7fe00c80d30c06 0x15843d6893d0c09 0x3ec038817d0ae2 0x23c1e283cb0202)) (q (w 0x384160827d0166 0x1bfa301c1ff01a6 0x15bc3018b55165a 0x280c07d804f0ae2) (w 0x9f404783c905e2 0x34c16080b301c2 0x2d54374460383fe 0x9f4047860307c6))))) (q (q (q (q (w 0x34c501817d0582 0x7fc05980e101f6 0x3ec03883be87c7 0x180e0ff80b301c2) (w 0x145c1e58b490df5 0x99c5b184390d8e 0x80c2758b2704ba 0xa1413e85750a66)) (q (w 0x180c047838b071a 0x2cc07d807107c6 0x1d406981ff01c2 0x4f2069c0191406) (w 0x274a0ffc149000a 0x4f21f1cb0d0562 0x52413980fb003e 0x38c5b2881c84e7))) (q (q (w 0x7fc139827d0c07 0x34c3ab82190176 0x25344d141ff8a6a 0x9ce2b3864d0c9e) (w 0x1a143438a870bfd 0x23141bf82730562 0x38c07080db103a 0x7fc142827f01ae)) (q (w 0x1d5c05d85670432 0x19c18041ff81a6 0xf1c139c021103a 0x23d41c982e50732) (w 0x8a413580fb1472 0x1e8e06987570176 0x2ec02b805d1039 0xf2418482728f5b)))) (q (q (q (w 0x3ec3d18273878a 0x2ec1148a3904d6 0xf1a3d1c0d30eae 0xe4c17283990602) (w 0xefa4a1c3bf0fef 0x253603680211582 0x1a14343893d0bfd 0x17ec49e864e93e3)) (q (w 0x24f62b885610c9a 0xf2c49e82b113e1 0x24f62b88561078a 0x19342fd8b570c9d) (w 0x24f41bf8b370562 0x159c3bf80d701b6 0x34c3ab80bb0ae2 0xdc078810c927b))) (q (q (w 0xf1c010881d01c6 0x2ec1cc839f0736 0x24f413983930f5a 0x7fc47a8a390f46) (w 0x34c3ab80bb0032 0xec010881c83ff 0x2074462822884e7 0x9cc3bf80e304ea)) (q (w 0xefa3d1c0bb0792 0x28e407d8149163a 0x1e8e05d87a301c2 0x34c3ab81ff1356) (w 0xe6447a8392927b 0x9cc40e83c7003e 0x1e8c05d80fb0076 0x24f4069875703fe)))))) (q (q (q (q (q (w 0x99c093816884e7 0x16d44b949f18032 0xf1c1cc839313e2 0x20741148149004e) (w 0x9cc071827b04ea 0x2ec0ff87a3127a 0x27720ffc0d30eae 0x94412381a70566)) (q (w 0x14c41e427384ae 0x4744298b4e8f47 0x41c12380e101ea 0x9cc16b83bd0776) (w 0x2bea429c0d303fe 0x214a49ec27d011e 0x237c32b485381c6 0x16dc32686490c9e))) (q (q (w 0x44c036883d0566 0x20f601d804f05ae 0x16e433687e70ced 0x1e1c3f3c5a10566) (w 0x24f441e89b10a66 0x1454515885301f6 0x91c2b883cb077a 0x34c139812904a2)) (q (w 0x7fc1608107058a 0x5d4177483d85ae 0x299c1a4834b11d2 0x14cc03984eb081e) (w 0x26c41e380fb0aea 0x14059838b071a 0x8407d407385ae 0x44c05c83c702eb)))) (q (q (q (w 0x24f40b8816500e6 0x199a039c2d70252 0xd2e15985b90f46 0x19242fd87550c9d) (w 0xacc58547558c9a 0x47417e87558eaa 0x3cc07180e1078e 0x91c41e807301ae)) (q (w 0x41c069827304a2 0x1ce16b81ff0582 0x3ea3d1c1f50501 0xb4c17e834d1572) (w 0x214e55c8990907b 0x214c0bac0b902e9 0x131241ec2d3107a 0x2e428981f5022e))) (q (q (w 0x20f41e483c30166 0x15dc141828102ca 0x16745b58632907b 0xf2c57d81651176) (w 0xf241e180b30172 0x94413982c100e6 0x24f606981ff048e 0x9dc08980b3117d)) (q (w 0x247c3f348bf82ca 0xf141e583dd0a2a 0x5d445f8afb0166 0x15d4299893d05a6) (w 0x91c00c8571107a 0x34c139812904a2 0x7fc1608107058a 0x23543aa47e780e6))))) (q (q (q (q (w 0x38c07087f1023a 0x1cc3f380d701e6 0x34c0ff8273048e 0x21a2039c1ff0202) (w 0x47617182e90726 0x1bfc3628b2d0dd1 0x1c92139c5710ade 0xc6c2e585ef1696)) (q (w 0x268436947559666 0x1d542df86cb0d9e 0x2db42e147558032 0x1d543f3c6c30bce) (w 0xe641e382f104e6 0x19c29983bf0726 0x1dfc1c38283009e 0x2ec40e80e302ca))) (q (q (w 0x41c039801904ca 0x1e8a3aac1ff0582 0xacc33547a390c2 0x8f4006483d8c9a) (w 0x18bc375883d0486 0xe4a434c1ff01a6 0xfb401d83c5070e 0x38c17382ed0efe)) (q (w 0x90c11e881d001a 0x237c4ba48bf8176 0x15c42db86570b42 0xacc3e08a80927b) (w 0x14d42bb893d12eb 0x24f608385710ac2 0x18e41d688290ced 0x176c33d867306ae)))) (q (q (q (w 0x6411582b30696 0x11d448e43ad881e 0x5541d685a10f0e 0x24c13184e9024a) (w 0x24e2ba80190ae2 0x197c32e87b50cb5 0x8ac2b585610bb2 0x114c1d644e98032)) (q (w 0x48c0958207040a 0x15d41a5873f0126 0x3ec49e87a309d2 0xb14069803b0086) (w 0x6403988bf020e 0x404160875510d2 0x38c30c80e303fe 0x1cc3aa82c1117e))) (q (q (w 0x1882049c01903fe 0x108a102c61d0566 0x15c42b082b30f82 0x176449f865c8697) (w 0x24c02780fb0696 0x4042b88561160e 0x21a445f820501c6 0x640ff80730eaa)) (q (w 0xacc336409381a6 0x15844ba434b8c9e 0x2c0c49f43ad8ae2 0xeb42ec85fb0cba) (w 0x1e8c01d875f01f6 0xd2c04985330506 0x1d5445f820501c6 0x34c00c85710ac2))))))) (q (q (q (q (q (q (w 0x7fc160810100e6 0x7b413281688127 0x6429982830502 0x101449f42058016) (w 0x17f433d867d075b 0x15c42b082b30bb6 0x14d455246198032 0x1e1e0f688f08eab)) (q (w 0x186427447a38166 0x8143aa87a30696 0x1cc069809301c2 0x24e0ff82c10202) (w 0x17ec32f83ad0cb9 0x642b885610bb2 0x7fc080807301a6 0x7bc2da8b18840b))) (q (q (w 0x1bda3dac53509d3 0x21a65838609080a 0x35c43489a30fcd 0xe4c1cc83c702ea) (w 0x1408380190ace 0x81430c80b90f6a 0x7fc04980730202 0x21a421147e786fe)) (q (w 0x1f9c4ab83cb117f 0x24c08085710ac2 0x134c2e747e783fe 0x1584285493d8ba6) (w 0x2b0c3f3493f8ad6 0x1cc10286190f6a 0x2e400281ff0202 0xf2c28542058126)))) (q (q (q (w 0xf1c4b681748c33 0x159c1bf83930732 0x1f9e05c80050ae2 0x210c3f3861912ad) (w 0x1ed438184d30dd2 0x81438287070696 0x34c115856b0ac2 0x24c0ff810100e6)) (q (w 0xfb41d08552840b 0xf2447a8309111e 0x186629988c512ae 0x1034003817113b1) (w 0x7bc17182e704fe 0x141cc839307da 0x17e42a947b58a66 0x9c47a8229160a))) (q (q (w 0x8f430c87b5078e 0x14cc05c80050486 0xacc53d8a808c33 0xa0a3dac5710ac2) (w 0xdfc59d80d702d2 0xe8420647e78a66 0x15442a98957066a 0xf6c49f84d10fce)) (q (w 0xd2c3da85d90cba 0x8ac2bb861904ca 0x40403980d30032 0x24c00181ff0582) (w 0x1542039c2050a66 0x5b40b440938942 0x7fe29a8ae481a7 0x81633b82b30cb1))))) (q (q (q (q (w 0x186633482b30c95 0xd023dac4d90aa1 0x21c57d47e780a6 0x15c4523496d84fa) (w 0xacc2ec83d112eb 0x1cc30c834b0032 0x26861ff883c9323 0x40415985fb1322)) (q (w 0x108a4c8c7570696 0x158408085fd1342 0xd2c4c885db07a2 0x1cc30c85710eae) (w 0xacc2dc49918032 0x124456349a18b6e 0x15dc13d81a093bb 0x15d40c58a7e93e3))) (q (q (w 0x154419a84729407 0x28861038a1f8aa6 0x118a523c1e904f9 0xfe44ba446386ca) (w 0x1a34157867292eb 0x2c3415781a694f7 0x17f415785fe9503 0x275626889d4950f)) (q (w 0x1a12552c09f0ef5 0x19f255ac66b055e 0x16ea560c697055e 0x210a569c5b9055e) (w 0x158429d484390d2 0x132229dc4610ace 0x21a63aa8535011a 0xeb62b885610759)))) (q (q (q (w 0x6fc09a805f0331 0x74011819e95cb 0x2804198840c95f7 0xc4c4bb4b0b874e) (w 0x25e258ec5190a36 0x2c7427583a305ca 0x127623f849c92f3 0xde61bc82e306f5)) (q (w 0xdda1bdc4d90725 0xa541634b2d85d2 0x154458585549667 0x2cd620d89e89617) (w 0x154259bc4530969 0x2cee29984e50532 0x2cca4cdc0511335 0x162c15c4b3f84ae))) (q (q (w 0x2d560e88b329697 0x265a5abc2030a31 0x2d5c2ab49978b16 0xdcc1774b5789ca) (w 0x10fe27c843e86e7 0xe4c2d480050601 0x23ae2bd88ea96b7 0x12ca5b0ca2b1529)) (q (w 0x91c5244b63891a 0x1c1c2c1873296cb 0x1e94343480b9016 0x14c440147a59202) (w 0x240612382229007 0x169241fc83f0c9d 0x147a5b3c5d707a6 0x4442b44b69848e)))))) (q (q (q (q (q (w 0xf3c1e985e896db 0x17d41e8870496e3 0xf6c2f24b7196e2 0x12ac5684b738dae) (w 0x18f2568c31108a2 0xf443434b758ae2 0x2dc45b986e496ef 0x2de618d872696e7)) (q (w 0x2dee2f183d10d81 0x256a5bec81d0f39 0x17ba5bfc3c30616 0x133a5c0c6ff07a2) (w 0xa941634b838b6a 0xec0cd4b85836e 0x2b760348adc970f 0x67a5c3cb87033d))) (q (q (w 0x2b5a5c4c151029a 0x3845be4b8b8166 0x2e3605d877f01c6 0x2e3e3f08ad106a9) (w 0x1cfa3d4c2e30f51 0x2c525c8c2e30642 0xc2c28f4b938896 0x14c43da4b958786)) (q (w 0x20e605888388f6b 0x3ea412c0651049 0x36c5884b9781c6 0x4443198ad901f6) (w 0x1dea588cb29172e 0xbd45644b2985ea 0x15bc2b58442972f 0x2e6e15786669733)))) (q (q (q (w 0x2e762b885671365 0x243435b83830d62 0xb5c56c869b1546 0x44408b879d055e) (w 0x1fa4070825f0ece 0x145a3b3c0d701c6 0x10f4176843907d6 0x2b643134b9f85ce)) (q (w 0x12445cd4ba18222 0x2ae25cdc17d0f66 0x2e8e140828302ce 0x2e9633482af0d05) (w 0x69e0e881cb034d 0x2e9e05080a50c41 0x2902312c1770c49 0xef44e44a4185ae))) (q (q (w 0x2c160468b049393 0x28c24bbc43912ed 0x2ec20f4a318a66 0x2e9e0538ba6883f) (w 0x285a24dc57b0935 0x4444f4a178a6a 0x2aa629a8aa8913f 0x1f421b5c36b1181)) (q (w 0x15ec43a47d18af2 0x2ea620c82a89183 0x1d5a49bc129126d 0x2f443844cd899a) (w 0x18f620d863c9757 0x258a183c30f060d 0xb9c39e49638836 0x294e27d8a528e7b))))) (q (q (q (w 0x1f122d0c0510b41 0x1dfc2af47c5856e 0x2d8616b8b608abf 0x2e52511c5871445) (w 0x240564b9587c2 0x25f6411897c815b 0x26b231dc4150c75 0x14ac03d49ad8a6a)) (q (w 0x296e1768a5a80f7 0x2a5a21ac43509ad 0xc56e44d78922 0x238e15788e2952f) (w 0x2e4a56ec8371639 0x15e44874b1d8242 0x247e094891e921f 0x25fa5c9c57f0a79))) (q (w 0x10641fb497f8b06 0x2ebe20c83ee975b 0x6025d8c57d110d 0x2453e4bb38562) (w 0x21d62c3887494fb 0x2c225dac48f0aed 0xb098b12 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,10779845867531586967069407935416130267112863711266),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,12416393279),(13,109413823348873),(23,4706014259679983407852216439144582),(26,95663820357678),(40,95),(57,14429921343),(61,38690238458685345393107036),(65,534854176828931903333271257224),(73,76473782561672966346080433),(86,8412683683694915035271),(98,3246739559059535568903),(103,7084346957657390940312),(105,97318457401482),(115,128107534688406),(136,873790146729820294),(137,873792345753075846),(138,873796743799586950),(139,124804368777350),(140,122105197422654854925770786),(141,873791246241448070),(142,74962330008625314283045010),(143,873797843311214726),(150,107214464712872),(157,100067236446375),(158,95668787273862),(159,100066833784966),(160,100067236438150),(175,2170465435547780508135207559380998),(180,95669055742090),(181,1949819),(186,118210855911559),(210,137451101569178),(211,8892199938323725557814),(227,8892402596457726746766),(235,7084382987553988771984),(242,828762948898046099),(250,1089971177462849682),(252,52593586324489687966351406),(255,1130521717258764434),(258,1080963977804906559),(278,9187577545776375971992),(287,6752310067930112114831),(295,869296444452053116),(303,105563519238208),(304,1116998273120780440),(306,1116994424628682904),(313,927794304494592014),(339,1121523865061171369),(340,4243174525351855054870),(346,1751935443647512622),(365,14942313105852063088706),(383,117661570236615),(384,113263121064070),(385,117661167575174),(386,8892357580805304344770),(387,133055337078985),(390,36876296263881448235851818),(399,13826097355),(400,13691871370),(401,13826089098),(404,1103448436743397464),(405,8781582535822331199626),(411,8154384215269987958920),(414,9335178499072088817802),(421,100067235856447),(433,6604483882421463040082),(436,8412670175645416308881),(437,1121528814205788361),(438,68916594069877852527411339),(441,72846193301957052991029393),(444,131955422773392),(445,9335174032308651581586),(451,133602945089690),(455,133055269994707),(456,117661972979858),(457,133055135768722),(458,133055269986450),(459,1094493471136735379),(470,4612231007312841777177),(479,968389382431228047),(491,74961296599098386415337534),(495,1126033512673812693),(497,7084360467906450227263),(499,9187505488733100589209),(500,1026942225639678146),(506,8596759261230744305712),(509,131957301878956),(519,16913244316),(520,67624327675960),(527,100615448510550),(528,75264672261105151725215952),(532,508960090381549585),(535,1117027414004367540),(538,297140974714950986839901093940),(543,4243246590093725286470),(551,1117024664621342870),(552,131957033337000),(553,136355079848104),(554,174245343525700793161629064354865668120658),(561,38690238422646651494293521),(562,13429788193594314162220),(567,138554573168844),(568,138554573168812),(569,131957301805228),(570,138554371571884),(574,508963937799643153),(587,1139548157631611034),(589,563012083009585200),(590,4722875446807511826479),(594,9335178535356912246957),(596,774704907479539853),(614,864791193812328511),(619,7637771797866612899974),(628,9298285049412207452343),(629,1135041812513849524),(630,136355079839911),(631,1135043461982617780),(643,963870386017198219),(669,4612208498113751015484),(673,1135041812513890484),(675,4243174525901812195402),(676,76171514204269013099806900),(678,136355885326525),(687,824243403734728790),(690,616559428347356908882406244400),(692,873799495061913738),(694,100062000963623),(710,14351864145614343323654),(711,8781614063219014484102),(712,14315123789751604543522),(713,13466573562360965169186),(714,80273610948710),(715,1089951383434608754),(716,1139547611231617208),(717,1080944184179867760),(718,702641815480746012),(719,33249260347934903160397866),(720,1135039060446134318),(721,833236304170303548),(722,1116972981198831736),(723,4722875425365827190831),(724,1089989871509602502),(725,9224493566767822201045),(726,1080949679992873053),(727,80273610948714),(730,227),(734,544971292731129894),(747,684627416971264024),(764,136355885244595),(769,73147945010887311609741458),(780,963870387493060671),(782,783706608773414958),(784,819735405792378934),(785,864771402066083904),(786,15906513073),(787,927821796849270862),(789,963869287847886934),(791,80273610948698),(793,80273610948704),(794,117655865139280),(795,68725987041368),(796,4464621029226963206169),(797,436896997308817433),(798,3948067152569081397327),(799,1135006073687965820),(852,75566829717335838400004230),(863,1134987379708313724),(922,783705507583754289),(923,864786795631353905),(924,864787345521631296),(925,13825351791),(926,9298280542513911234761),(927,1071970524325290126),(928,4464621033075656900678),(929,16107552879),(930,4722659250934043238417),(931,35667370426252419142180911),(932,136347026006112),(933,105565330948159),(934,968374534997622918),(935,1117024659184681049),(936,1117012018828288152),(937,4464634545523806371905),(938,133603280502931),(939,105565331505215),(940,6752310067380087865478),(941,38690127764709004070862910),(942,38690127778219802952974398),(943,16980533486),(944,8781623074816718921863),(945,1026938926433427591),(946,589328375478400849638631948430),(947,58034896454114358718414911),(948,4722875442960160981009),(949,16644751479),(950,16107036779),(951,824256598411174023),(952,36574359866791184122036249),(953,136353804632183),(954,16644489335),(955,136351656640631),(956,4722911471757179936848),(957,4353868498943659786262),(958,1094481374092542086),(959,118209782169742),(960,1135043461982617785),(961,75264524664623017160548528),(962,113809252540462),(963,824254399387951238),(964,118211527385238),(965,38690090871220856651710520),(966,37783396483986388672847897),(967,132504104665261),(968,1139548161054187691),(969,1121523864993988761),(970,103914385932352),(971,2072814),(972,1121530463808848073),(973,139100838838426),(974,963850593868234838),(975,819733752497750062),(976,9297816617319285096494),(977,968374536876744838),(978,16913006721),(979,12885958746),(980,1135039611141693582),(981,657604169670852686),(982,968374534997680271),(983,6825826766117115576342),(984,16778911919),(985,1076465869292830766),(986,1139547611231781052),(987,15369437304),(988,139105000005852),(989,1117005969500332110),(990,8781442908839042203787),(991,1117010361103884343),(992,9150404798711757217846),(993,9187573042176412975271),(994,8006855301971831169081),(995,136353804116064),(996,1121496924475826326),(997,7896075762191498395694),(998,869295894830604426),(999,1071970522580246698),(1000,563016481593065532),(1001,1126006022064193709),(1002,139105000005820),(1003,1126033512875180210),(1004,137455262802098),(1005,1139548157631676570),(1006,1125997773713432715),(1007,8781582536372087013514),(1008,128107467563142),(1009,864771402401169472),(1010,78624410157102),(1011,33248928387619565297066001),(1012,10402971738),(1013,96217603424391),(1014,96217603424395),(1015,11745280139),(1016,14430003350),(1017,508960090515767375),(1018,864791193610469439),(1019,73147945137009541317279878),(1020,105565330866239),(1021,113811198787734),(1022,1116998272918937664),(1023,136351656632416),(1024,1085473625686343855),(1025,1139547611231699122),(1026,576514084792098896),(1027,136352327803005),(1028,1139547611231748312),(1029,16913465473),(1030,16644964481),(1031,16644571265),(1032,136351656714294),(1033,133047752777811),(1034,1071952929722843275),(1035,1130509065425412160),(1036,9297942725251046023214),(1037,927847083804196911),(1038,7932924192900087103622),(1039,63228831621216),(1040,16644055142),(1041,137455262802130),(1042,130853696299147),(1043,113811266068619),(1044,596759038582136550415133966470),(1045,972895731307430035),(1046,74962293218737005824180392),(1047,16107036775),(1048,8781519474430888452238),(1049,133055269232743),(1050,1126006021997109418),(1051,16711983288),(1052,12349530259),(1053,101167351931027),(1054,100067235807295),(1055,1117010367009726510),(1056,11677851744),(1057,16912711773),(1058,131955691233424),(1059,35666521691354353029660697),(1060,38690238458686994794610744),(1061,562985691710423069),(1062,38690090871222504845148185),(1063,76171219038323593962684585),(1064,4722803383716721319953),(1065,510089935692546072168654520454),(1066,64987400504012844940984455),(1067,100061598310439),(1068,7785075503138941591650),(1069,119311374540934),(1070,38690238463189494776291420),(1071,6604483882421530288226),(1072,137451370094746),(1073,71938724007329909097709703),(1074,8596759265629327753272),(1075,85221748457488),(1076,1099011912359100563),(1077,6530642832140206915598),(1078,4612217503663067455550),(1079,477900472245689502478828929116),(1080,824256600088952967),(1081,38690238463192243689455676),(1082,4612194984015663169596),(1083,8781587041617827709063),(1084,71937838563622618248953998),(1085,292184981509560804576304766998),(1086,589312355476981717459817447484),(1087,6604465837232668205078),(1088,851250702679785528),(1089,797207507151339576),(1090,1116976274834137143),(1091,38690238463189493702164509),(1092,1071974922707345558),(1093,4722911454162846146608),(1094,35667111987164711735410735),(1095,1117027414004408500),(1096,8965941874222230036614),(1097,1139548160517701813),(1098,1071960626908471438),(1099,1071952929991499918),(1100,292188609947429303470743019567),(1101,376370346302662927150102134806),(1102,869298094457880745),(1103,8412589094907325808808),(1104,851250702679785520),(1105,932350686452187279),(1106,36876591452328371157786674),(1107,1139547611231699127),(1108,75567014414489848808702132),(1109,684599925757370391),(1110,38689980154724318236598334),(1111,8596759265629327523896),(1112,75564431460429279741329464),(1113,1139548161054572737),(1114,8818327372738400362545),(1115,38690090871215907775381529),(1116,1080943079768596527),(1117,118207634554970),(1118,9150449786876590481433),(1119,9297861645066738319448),(1120,563012083009683516),(1121,38690090871222506590363704),(1122,118211594215559),(1123,8412710712439907877058),(1124,114363102478511),(1125,936862535503896711),(1126,8892402618450711232713),(1127,8781442908837834244235),(1128,626472622171621151705392586952),(1129,8744306190573187448874),(1130,968389382498336903),(1131,9224471048769685364950),(1132,9150449853405299318936),(1133,8744333220418295857244),(1134,623997044361407790160098787528),(1135,32342344752912631104413710),(1136,35667370430758769427669039),(1137,4722875425365357355033),(1138,38690090848701209583083568),(1139,7084382990303103352984),(1140,9187577558973133029576),(1141,4612194985665601798224),(1142,113813011087535),(1143,101716503879814),(1144,824256600021844102),(1145,5071204103247183447985966744797240),(1146,133602945056918),(1147,76171477324280667164786862),(1148,1126006021325930650),(1149,1076466425424855194),(1150,9039481125597648486460),(1151,3579091736498885025817),(1152,1121502422369714342),(1153,1126033510123364506),(1154,1121530462063894697),(1155,136905573990569),(1156,1121523863249158325),(1157,131949650641003),(1158,133605831098551),(1159,37783433413509931053334590),(1160,37783433399996382519738430),(1161,4612109407376003186762),(1162,36876480672772091640733722),(1163,508960090515767313),(1164,544971293200973880),(1165,36876591438814822623879230),(1166,8892402629997260972201),(1167,596759038582087010818897346733),(1168,137455396626602),(1169,36876185524866912287866959),(1170,1990894),(1171,1139544862452711644),(1172,932341341543014542),(1173,1071971074416271499),(1174,38690127764698557099524143),(1175,38690090871215907842564121),(1176,38690127778218153685532734),(1177,1071971074416623761),(1178,1126034063570518199),(1179,1139547061341249709),(1180,8892402621749313249456),(1181,33249039131134402605752334),(1182,9298248963432396005392),(1183,544999332492337208),(1184,4722929486155689451608),(1185,73147945114460756586389638),(1186,52593586392043681974181934),(1187,97318457368710),(1188,35667112131297494145032214),(1189,4722929486155689426973),(1190,8929192488068478787719),(1191,9150368735829206351897),(1192,113809789468811),(1193,38690238445171796456726590),(1194,9224443989784968511630),(1195,118761685926023),(1196,1085473625686343849),(1197,7969961829224957935810),(1198,1089975025887764626),(1199,828762948696916136),(1200,139104530342095),(1201,4243215057748501389391),(1202,4612235510914348630090),(1203,869295345343209638),(1204,614082943436941450746662715438),(1205,950360688727310483),(1206,6936795525814429106327),(1207,1121502422369616022),(1208,1139547611231781084),(1209,619045284241096700763609383062),(1210,121502545150015),(1211,131957033336999),(1212,623997044361407790157951041703),(1213,74961333870937287085834423),(1214,76171551124784806201295058),(1215,4464548950739855573017),(1216,977351494393905244),(1217,4169428084752130891850),(1218,35667259750294327170621519),(1219,1094473127419191359),(1220,968369587530244159),(1221,9335174031210750574796),(1222,106115221553213),(1223,1049444828667314345),(1224,101717040807999),(1225,544971293200973849),(1226,534855082416361340200658010191),(1227,3578961118363983937561),(1228,1121530462130938039),(1229,53332488683585),(1230,576514084523606095),(1231,576529478290464856),(1232,819750799357239312),(1233,4501442453732627988506),(1234,38690127728669760617431095),(1235,828762948696940718),(1236,95669055742107),(1237,116010759078035),(1238,8966194080750775779466),(1239,1125997775055700106),(1240,137453114867859),(1241,36876185524866361928048666),(1242,1121530463204548777),(1243,1126033512673747122),(1244,38689980141206372327481406),(1245,75566792769797348626940043),(1246,37783396492990287110963229),(1247,3579078218551902052378),(1248,1094493471136465043),(1249,9335178535360402260172),(1250,137451571396765),(1251,124806851911818),(1252,14564352151),(1253,9224471048769685340372),(1254,95669055742095),(1255,596759038729620384823781081144),(1256,38690127778218153081290807),(1257,810743601982406702),(1258,1126033509451735123),(1259,133603012305043),(1260,139104060408001),(1261,16779190479),(1262,932353986262057098),(1263,8781614063769106317451),(1264,38689980177243965640892478),(1265,824254399454986286),(1266,1139548161054572701),(1267,71938244396500788295458962),(1268,38690090857708407898202174),(1269,616564265231199969267866681426),(1270,302092130261716851470801526863),(1271,38689980177243966513332286),(1272,1071952929722949774),(1273,3948026620171965292614),(1274,1139547609419415733),(1275,9335178535360469106861),(1276,1089987672217673902),(1277,4243174525901812154442),(1278,118761685926071),(1279,118761685926041),(1280,9335079443521531822237),(1281,1076462027915272367),(1282,1085498367919333552),(1283,1139544311555875029),(1284,972895730301067417),(1285,8929021365024385925136),(1286,9335178534809706602674),(1287,8929034874177625145458),(1288,1126003272345428107),(1289,828762947153215635),(1290,9224218811453136027819),(1291,133602072543379),(1292,133603012305062),(1293,9334903783343110029358),(1294,133055471313042),(1295,9335178535360401997996),(1296,76473782543629427154526380),(1297,508960090515800143),(1298,1121502422705299632),(1299,9335178535360469369037),(1300,75264524651118265860980930),(1301,9187505488733838868674),(1302,76171514204260216671240372),(1303,1139547610493149365),(1304,139104932823221),(1305,9224462011330907766954),(1306,76171514204266814009647305),(1307,9187564044322335940742),(1308,100616455241875),(1309,1135041812513849533),(1310,1121523865061089449),(1311,1121523865061040297),(1312,116009685147786),(1313,1103514961828012178),(1314,119305401016411),(1315,846776247157735571),(1316,106115221553325),(1317,1094475876803133608),(1318,137455061287086),(1319,38690127728674708889518135),(1320,9039931532844889342146),(1321,4243174525351855054918),(1322,7895990143215137570841),(1323,118207835914375),(1324,1121515068766748853),(1325,1139547611030290645),(1326,972895730904776839),(1327,4722875442960161013777),(1328,38689980177242316977455166),(1329,1126003271271637139),(1330,1126034609165189274),(1331,1089989871509561545),(1332,8781587041621250498699),(1333,100063813263414),(1334,1126003272680947851),(1335,121509726724252),(1336,4612122919274195460125),(1337,932329795328557102),(1338,6715317473095985897526),(1339,8412584591307564245127),(1340,9150404751430072582169),(1341,105565330915391),(1342,71939498950755776856178823),(1343,137451370094762),(1344,7084369478404239851583),(1345,1080977166776803345),(1346,75566866831514665104064658),(1347,864791194482761756),(1348,1126033512673779925),(1349,1139548156088000666),(1350,8892402596457995182222),(1351,72846562331414117410455694),(1352,8892402596458196713614),(1353,968373985577353270),(1354,119311374639250),(1355,936862534161784971),(1356,9335178535359059763379),(1357,139104060407996),(1358,1071971074416623791),(1359,576514084523597841),(1360,1126033510123348138),(1361,100065961099318),(1362,35666890743346460969328665),(1363,128105319817350),(1364,136905506963637),(1365,9224218811452934684827),(1366,869298644146520118),(1367,137451571331219),(1368,36876185524866912287842330),(1369,7969961822627082592394),(1370,105565330817087),(1371,76167049511170095859761200),(1372,873796744135131270),(1373,4722659250934311739417),(1374,9298023808193931870364),(1375,9298023808193931911324),(1376,1135012671428460607),(1377,8929192519404828639367),(1378,968356942811578464),(1379,8781582533072008626314),(1380,35667554925223303646330918),(1381,9187311815255613735056),(1382,7932933218242961563801),(1383,968389382431228038),(1384,8597124086889448800398),(1385,864791193677455376),(1386,6161743979463571816470),(1387,71938244391981243870298246),(1388,13893132463),(1389,968391031765778567),(1390,1121530463741477031),(1391,564559297937638673671957897362),(1392,5608490317826732245016),(1393,8412526040113757700186),(1394,788223404620783751),(1395,1080985420631179408),(1396,55012618834602977764950150),(1397,9261337485629170507942),(1398,71939498793112749145948328),(1399,9335178535358522949788),(1400,626473226745233940361130508443),(1401,436899746691932177),(1402,819708464736944157),(1403,36876480686282890522845210),(1404,32342344752912631104512026),(1405,1071953480082710663),(1406,118209245298823),(1407,75566645249895102781186218),(1408,75566645249895102781186221),(1409,783679667717914653),(1410,133055739748507),(1411,1134992874514653275),(1412,4612194984015260295197),(1413,626473226450018471840713294012),(1414,864790096045736000),(1415,833262149740863630),(1416,6457112609409016578111),(1417,72844938756707061037490322),(1418,9298244511517264707756),(1419,10402971744),(1420,76171551124784806201073842),(1421,118211594363033),(1422,9298280541963953766569),(1423,1085464278964977830),(1424,7084247841075884458047),(1425,963875878675734592),(1426,968374537145401478),(1427,1071958427885191337),(1428,35667112144808293027143702),(1429,1099011915781783730),(1430,959381633421082768),(1431,32342566113845914739662862),(1432,34760196392146287500435482),(1433,139101174431920),(1434,38690090857708407696777278),(1435,74962293209714411527602344),(1436,76473782552633327538774186),(1437,139104932954293),(1438,121510397894802),(1439,1139547607875846313),(1440,9335151511010368905354),(1441,9335128978718580891786),(1442,1116976276981891161),(1443,1117020815122301078),(1444,436897547668676625),(1445,436884902144081976),(1446,9150666020138219143214),(1447,5050852365374812762992500056113287),(1448,619045284241096699665909751958),(1449,8818512056613516525702),(1450,1139543209829400745),(1451,9335174027362191507637),(1452,8966086007002491936902),(1453,73147982048515389874880712),(1454,96217066496016),(1455,3935233175628528162523782748913680),(1456,9187505488733570433170),(1457,1085495067505451184),(1458,1121502422369697965),(1459,74959009283906837427200087),(1460,1121523865061171383),(1461,436899197540098077),(1462,7158165463545855164550),(1463,137450698924175),(1464,136349643120727),(1465,136353804386393),(1466,32342566113845914806902847),(1467,864740062561566745),(1468,1134975281925840971),(1469,7896134288640320413774),(1470,6752183951195412414550),(1471,8597155634079757615298),(1472,83569997979735),(1473,137455262646450),(1474,1139516820946280621),(1475,1071953480082833547),(1476,1071984816164249742),(1477,589324445620770210726877937798),(1478,968374534729154646),(1479,4827790430412573637760129952759942),(1480,1071970524257697930),(1481,4612235521359776063548),(1482,1121514518809747640),(1483,292188609947429303471884066854),(1484,463924642387058726),(1485,8818408458428923625535),(1486,3948013104425213616154),(1487,136904567341208),(1488,6457112607209724887118),(1489,75565021909387870274248838),(1490,963875885588070463),(1491,84122774093878),(1492,517963990832963606),(1493,968374537145409671),(1494,4501415429385480650778),(1495,4501419935184466886730),(1496,4612235521360111566877),(1497,4058576456583313965070),(1498,16779190447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeca59ac4831669 0x1ac45af4bb7883a 0x2ee62c1842696bf 0x169a4cbc2af132d) (w 0x12445c745a78562 0x273e2c289ce971f 0x2bc22b2c57b0ac9 0x104c2114af18a66)) (q (w 0x27ae27e89ea9777 0x227a466c48d1199 0x14cc24b489f825a 0x23fe20a88fe892f) (w 0x299a529c41914a5 0x105c5114a6787c2 0x21a60f988689447 0x1fca03dc58100f5))) (q (q (w 0x2c4dd4417882e 0x238e2c488e28fe7 0xc32487c525121d 0x106c4dc49bb8906) (w 0x2ef60388ac69373 0x151a530c4f914c1 0x16242d344198832 0x169e4948b8e8a8f)) (q (w 0x11ca4f7c4fb13dd 0xd7c3f34b8f82e2 0x29223f3c41505ea 0x1041904bbf84ca) (w 0x26dc27784c69783 0x1d0623d874089df 0x2a9a5e1c265058d 0xd943364bc5804e)))) (q (q (q (w 0x252a5e3c1070b72 0x174a5e4c5710ac2 0x18125e5c6d306be 0xb1a5e6c5b306be) (w 0x2f465768bcf847a 0x7925e9c2e308e9 0x111422041e58162 0x15c42b583b68883)) (q (w 0x2f5e0fe822497ab 0x2f6621c843b095d 0x1c7a5edc2f5176d 0x89a5eec6d305ea) (w 0x2f4c2294bdf803a 0x159c2b0888688a7 0x2f4e04684ce910f 0x2f8605881f10451))) (q (q (w 0x2ef45c8cb910605 0x260e4c1868697c7 0x1e2a5f2c0b10225 0x17423c5c56b0ac2) (w 0x15ac4a44be79692 0x15ac59449498ae2 0x2fae0f2801097d3 0x7625f6c9630dd1)) (q (w 0x2fbe0918127020e 0x2fc62b481390221 0x2fce05880b715ad 0x1b125eacbd50dad) (w 0x2eb21b0c5c506c2 0x1bc43b4bad8706 0x8041124bf58922 0x4456b4bf78a32))))) (q (q (q (q (w 0x6f40968a77001a 0x2dc1104bf9836e 0x442d24bfb8272 0x2ff63888007001a) (w 0x2fcc3fd80b11425 0x284e56c807117e2 0x1fc25ffc0f3044d 0x3006004879d083e)) (q (w 0x1c0c3748ba90dad 0x3016178877a9807 0x892506c5311419 0x9a41104c0780e6) (w 0x302e1ed893e9813 0x1e5a606c39d0789 0xc5c0184c0f891e 0xa441478aec862f))) (q (q (w 0x304e0e58b649823 0x49c41a89a90501 0x74444e49a9851e 0x30560578224913b) (w 0x17ec32789bd0cbd 0x305e20087d0937b 0x2c6260cc53504fd 0x11a42aa4c1b83de)) (q (w 0x307e2da84ee983b 0x308623488a913ed 0x2862611c3d31291 0x1262612ca4b028e) (w 0x134c38a449988c2 0x283a613c7110e1e 0x442d286bf09a6 0x309e6138007001a)))) (q (q (q (w 0x136237804d02f5 0x15d40cc821904fd 0x4408b4c29833a 0x30ae21b8007001a) (w 0x442616c1e3113d 0x4b40068c2f8022 0x30ce0db8a489863 0x1ca261ac42d097d)) (q (w 0x304261bc72d09a6 0x61c1634c398266 0xb1a61dc28f106a 0xee261ec257037a) (w 0x288a61fc5710ad6 0x158452f4c41880a 0xa2446045718ae2 0x310e2478a8c94bf))) (q (q (w 0x311614b81e304f9 0x9f260cc1ef1831 0xf445e44c4781ba 0x286401182249893) (w 0x30b41124c4b83de 0x108a011c023026e 0x14cc2a84c4d96e6 0x15ac2b088ae989f)) (q (w 0x22a64548c4e915f 0x31462fc8b050aa5 0xf243f88309118d 0x159c22c48c7878a) (w 0x1162629c4610ade 0xf4c5d44c55885a 0x31662998a1e98af 0x14cc45483fb085d)))))) (q (q (q (q (q (w 0x316e10383fb98b2 0x317627183a10a35 0x147a5efc01f17bd 0x13aa188c311061e) (w 0x68262fc1ef03c6 0x37c6224c618272 0x9f4042822481bf 0x134c29d4c6383da)) (q (w 0xfec0bb88a88a77 0x114e2298b1498cb 0xb1a633c0b50449 0x275429e4c6984d2) (w 0x15245b449d587e2 0x2636c44b18d7 0xf3c211400185ea 0x14642a1851e98df))) (q (q (w 0x13ac1ce895698e3 0xa6414044eb8a86 0x299449a4c738a66 0x2e45704a658a6a) (w 0x2dc2eb4ae1875e 0x442eb4c758162 0x17ac00385eb001a 0x14d44d884c88bd7)) (q (w 0x3400385ae98ef 0x2aba63cc70b0022 0x1c0894aaf82c2 0x5240968c7b8022) (w 0x31f611482250406 0x4400680070c4d 0x4c43334c7f8d8e 0x14044704c818d92)))) (q (q (q (w 0x1462470c485085a 0x121438b44a7894e 0x2ec1f54c838912 0xb1c2538c4e990b) (w 0x321e299827e894f 0x4400680070226 0x10f4272889f025a 0xb1c0e58959094e)) (q (w 0x136428c44a7852a 0x1b1418d86e892b3 0x321e14a8c869913 0x1c0968c8b8226) (w 0x227c646c00d0022 0x95c234843b191f 0x322a648c4a704a2 0x94412b812d022a))) (q (q (w 0xa546274c8b894e 0x1c64ac43d1927 0x129c12b82511916 0x32540064c8b9922) (w 0x94412b8c911916 0x32540084c8b894e 0x95c1288c911916 0x1c41bb4c8b894e)) (q (w 0x27c1e88ba8992b 0x138c080840c992f 0x313c28884b50662 0x322c0e584a7054a) (w 0x140438d4c999922 0x15d428884ae9937 0xa9464c85550aae 0x129c6488c8b0396))))) (q (q (q (q (w 0x32462c185729917 0x167431983ff0c5d 0x4400386329933 0x165264ec6fb001a) (w 0x1c240068011000e 0x283e0088a0e993f 0xf12650c0510ae5 0x7ac5064ca39572)) (q (w 0x329e0988770994b 0x145a654c0b117e1 0x1a42655c43d0872 0x1b2a39bc8b90e6e) (w 0x32b624588b9890a 0xb6416b82e112f9 0x94c12d8c7e92fb 0x209441c8bf084b7))) (q (q (w 0x2a360308a8c995f 0xd0617a84870681 0x67a46cc12711b1 0x14b436a4cb1826a) (w 0x32d60bc8afe9967 0x32de0dc81bf0c55 0x151a055c0ab044d 0x25ac2674cb98456)) (q (w 0x10143034cbb83e2 0x32f614382931182 0x21d211fc23f0abd 0x6ec3154cbf880a) (w 0xc6c22b4cc18382 0x26c06b87fa88af 0xc0138bbc9987 0xe42662c1a109ae)))) (q (q (q (w 0x2ee2663c4cf136e 0x1b5c02886e516e6 0x1374128851a9993 0x118e2bd84629997) (w 0x333636f84810db9 0x333e0fe81fb1001 0x1032668c58b0575 0x7c5534cd38736)) (q (w 0x335e2c586d699ab 0x336629884d90aa5 0xd4a66bccd70d05 0x33221a9c73f15ce) (w 0x1b7239fc4b306b2 0x4043034ae78912 0x12cc2358a289993 0xdc41b94a298962))) (q (q (w 0x2b74100897886e3 0x81c101855086e7 0x337627886e299b7 0x280266fc0a30f39) (w 0x16644ac8cd90626 0x1144189851a99c3 0x2832517ca2f09ca 0x164c2324ce383ce)) (q (w 0x164e223849c88cb 0x1c5a672cccd0ae5 0xae23b6c76d105e 0x14a4377482f8462) (w 0xd7c4024ce78a4e 0x108c1e786d1100b 0x33ae29286f299d3 0x33b627a84fb0e5d))))))) (q (q (q (q (q (q (w 0x2c52677c1dd0b79 0x5846164cf182c2 0x28460b38a1099e7 0xab267ac09b1751) (w 0x33de140828502de 0x27524f7c48513dd 0x1a449449d58a52 0xff4294853c99f3)) (q (w 0x33ae2948cea99f7 0x147a67eca230e41 0x1dea67fc2ef089a 0x1bda179c2f3079a) (w 0x6821e6c7310a5a 0xf3c2e84d0180de 0x1de2674cce90846 0x1de230bc617179a))) (q (q (w 0x185c20287331796 0xd742e6461799d2 0xf323bcca830b7e 0xf3c39543cd99d6) (w 0x2a0e212842306ca 0x317a5e6c4050ae1 0x15ec3804ce9874e 0x140c27f867299d7)) (q (w 0x15cc49688b89a07 0xff41af86c29173 0xfaa496c423084e 0x146c28c83a10626) (w 0x341e1f5851e9a0b 0x34260b081b90339 0x29e64428a790bb5 0x221644288bd0bb9)))) (q (q (q (w 0x22f62ee82b10bb1 0x342e0df8133033d 0x31ee096800d18f5 0x343621e843b189d) (w 0x1c8a687c4d91395 0x15ca688c52d0a5e 0x74c44f4d139906 0xffc5dd41d3839a)) (q (w 0x1c3a68bc6111a2b 0x14bc37f48239046 0x1b2c29586ce9a33 0x283e3878a0e9a37) (w 0x1de42134d1d8a56 0x1b0c29786ca9a3f 0x348e4dc86fe9a43 0x88a692c29d1839))) (q (q (w 0x349e003800d0222 0x34a634080530b75 0x34ae34382b10c9d 0x34b630e82b10c45) (w 0x192432d89630ca9 0xff43784d2f8c9a 0xff42e14d318e5a 0xa243964d338ba6)) (q (w 0x14943714d358c26 0x75e0eb851e9a6f 0x2eca60ec2ab1839 0xffc30a4bb382b6) (w 0x14ac3794d398de6 0x257a688cd110dde 0x27a43714d3b985a 0x345a69ec6d50dca))))) (q (q (q (q (w 0x345e39286ef079e 0x34fe0068c2d18e5 0x15ca6a0c201113d 0x227c6934d43879a) (w 0x351622587929a4f 0x1bfa6a3cc5f0a35 0xac42b94c899912 0x33b466e86e49a93)) (q (w 0x33b6688857299bb 0x352e39685270e41 0x339c37b852f0e4d 0x242e485872099cf) (w 0xa02535ca6b0cd5 0x14043344d4d83d6 0x16726a7cd030dba 0x354600680070022))) (q (q (w 0x20cc36e84fb0e35 0x354e07181109067 0x3400380110b35 0x355e1c184be9aab) (w 0x356625781791629 0x349a1b1c38306c5 0x13ec61a4beb97d6 0x1e563ca85fe9a4f)) (q (w 0x227a6adc52f0d09 0x1ff42b94d5d853a 0x358626e85189abf 0x355a6b1c52d0d09) (w 0xffc2ff4d65885a 0x35a602788de9acf 0x31ea6b5c40d0aa9 0x35be0a88d6d82da)))) (q (q (q (w 0x35c627e84f90ce5 0x326e6b88c9b0cf1 0x34341fd81d1113d 0xa946104d73852a) (w 0x1c8464587249aeb 0x446634d778e4e 0x1dd42b94d79913e 0xa941508c2a9af7)) (q (w 0x1c9429786f49afb 0x1c5c29786ec9aff 0x360e10584c69b03 0x36162c3857d0e59) (w 0x2faa6c3c3610935 0x20c60a4beb825a 0x49c0ec4083815e 0x13e438b4d898246))) (q (q (w 0x363629486ec9b17 0x1b7a041c2e50105 0x3241134d179a2e 0x36460a88b329b1f) (w 0x1caa6c9c1cb058d 0x17b26cac67709ee 0x2b8a6cbc5db0a02 0x1c346aa4ae38022)) (q (w 0x178c1ed86d09aab 0x2ac62978ab09b33 0x16c2571c6eb15c5 0x36641af85d107b6) (w 0x27d26cdc423084a 0x30b46464d9d8482 0xf6c3994c8d9a1a 0x10143694d9f8bee)))))) (q (q (q (q (q (w 0xff45e54da18c0a 0x34c25e5c4270846 0x108c698cd33122e 0x366c1fe8d9e9b47) (w 0x17dc1e886e69b4b 0x7240ea8d549b4f 0x2f2e6d28bca9b53 0x31aa68bc4851a2d)) (q (w 0x48c0a381511432 0x288c3784da58486 0x36641ae874e9b57 0x31323a7c423084a) (w 0xf442f64dad9086 0x243e4878a0e9b5f 0x1b226d8c0db0505 0x178c36886cd0c72))) (q (q (w 0x36d651186909b67 0x36de34684f90d25 0x200a6dcc7b7113d 0x11341f54dbb913e) (w 0x36f64ac85991512 0x33641f58d7d1511 0x25642cc8d050626 0x35d24acc53109b2)) (q (w 0x7447a4d75824e 0x1bb44cf871e9afb 0x1bc415487289b7f 0x36f62988dbc9b83) (w 0x89c1e48027159d 0x37161b2849a9b87 0x371e1b281ad0935 0x24b26e4c3fd1445)))) (q (q (q (w 0x2f2c69986f7168a 0xc541e3492d9b36 0x307a00dc0310036 0x91c27440318246) (w 0x13a60f78535044a 0x243e31f890f17f9 0x372e27884f30e35 0x173a6e6c4f90e5d)) (q (w 0x34ea6e7c6cf06be 0x34ee12388371826 0xc01383ed1565 0x18ac09e82e705da) (w 0x89c0f18c2d025a 0x374669d895f0f1e 0x37366e58dcd0e39 0x28b24d4c1e31351))) (q (q (w 0x31ac22882e50626 0x28b6123895f03c6 0x31b26e9cdcd0ae5 0x1caa636c2430246) (w 0x1c626eac72909e2 0x37663948dd789f2 0x376e36484f90d9d 0x2c2a6c9c2a51b25)) (q (w 0x11a40e584b50f12 0x227c00388f09bbb 0x377c1528ddc9bbf 0x1fc42da8ce30a62) (w 0x30ba671cc8b168e 0x4b6006812d000e 0x13125aac24316a9 0x129450f4c2f9392))))) (q (q (q (q (w 0x13646178598894b 0xc241f64c2f8a62 0x2b726eec3c50792 0xc844654de189b2) (w 0x2acc1f6875105c6 0xb1a3a8c00305fa 0x378e111895f028e 0x10be4478c0d085d)) (q (w 0x223e21788c70aa5 0x89411381471859 0x303614a8d0d1666 0x34ea6efc2431bbd) (w 0x5dc0ec4de598da 0x36241058a249bcf 0xd940d6849c9bd3 0x9c09e449d888e))) (q (q (w 0x16646f08d8e9bd7 0xffc3794d8f848a 0x9142538d8e9bdb 0x27864f086f0894f) (w 0x20c1804d8f8e52 0x18363068d508107 0x36b26a8c3111615 0xf443704dad8202)) (q (w 0xd943094def8be2 0x2e0436f4df18b66 0x109c4a58df09703 0x174c3b4872c9be3) (w 0xf4430347699be2 0x37a428c4df18baa 0x10143e84df398d6 0x1afc2ce85a50fa3)))) (q (q (q (w 0x91c6d64df58b2e 0x276c45c4dad848a 0x37e623a84b49bef 0x1f0c1f582e30622) (w 0x304c4808c250896 0x2ec05382471a76 0x16d427484ef136e 0x37ee29a81ef1352)) (q (w 0x165c20f82a90c5d 0x1b426fec0b10136 0x302a6ffc5d100a6 0x17ae2f58bfd184e) (w 0x37ec0828de51899 0x3136080884302fa 0xc5a5e0c32d1781 0x2ec603431782ae))) (q (q (w 0x2e6e5cd8756980f 0x2b8239bc17d0e6d 0x29c63a4ae18152 0x73e0e78da898eb) (w 0x30026d4c1050ead 0xebc5c64c01801e 0x24d629a8934971b 0xd02546c48f1519)) (q (w 0x106c4f94341883a 0x34062488d0093e7 0x26ea6bacc8b1ae9 0x12445de49bb8a5e) (w 0x2fde1208bf6977b 0x29923f3c48b0fcd 0x16044724a6583c6 0x118e209846291cb)))))))) (q (q (q (q (q (q (q (w 0x31b23a2c2b10e89 0x160424e4c6d9916 0x20b65ec882c893b 0xcf251ac2e71469) (w 0x14d460d433d8a66 0x284e2488a129837 0x30825ebc20317ad 0x13dc3b84c21824e)) (q (w 0x22a629988a88ee3 0x31da63ec16f18f9 0x10cc2324c7783e6 0x11965ec88288867) (w 0x142a414c4ff1309 0x122c0c0450b8b06 0x28a60948a28930b 0xaa2541c4151505))) (q (q (w 0x91c63542a98826 0x349e2958d2698d7 0x31924bcc83712f1 0x20dc1b94e018a66) (w 0x105620a861686e7 0x27a2000c41d0001 0x4c60044138826 0x185e2488a9c883b)) (q (w 0x33ea472c47b11c9 0x106c5584a9d8afa 0x28d61878a348837 0x2f8a558c23d1875) (w 0x13fc0004be38922 0x2cb61728b2c8003 0xb1c5ef81d10279 0x89413c826d01f6)))) (q (q (q (w 0x2cb425a4c01844e 0x53408e839308ea 0x89c6e88dc303a2 0x301c03981ed0f1e) (w 0x37946e689db1bee 0xebc05d8105020e 0x31340be8dfb079a 0x33ee03985729877)) (q (w 0xf346418c3b1802 0x37946e68c4d0176 0x124a61dc17d1bf6 0xc445b6804306a2) (w 0x136c1f582dd0612 0x286462587c315ba 0x14d41408291050a 0xa3c60f892503de))) (q (q (w 0x275c07b80f30502 0x7bc29a8105044a 0xa0407984e88613 0x14d40f783090582) (w 0x29240b688fa8613 0x157c1e88dfc89b7 0x1b822afc0b718ea 0x23f44744c1f9b82)) (q (w 0x210c6d183cb1b4e 0x11345128287079a 0x2e7c6f98a2d1b4a 0xc2408281070202) (w 0x1da247ec17d1876 0x4145b981070202 0x2f923b4cc3b11fa 0x36b43b448fd816e))))) (q (q (q (q (w 0x444033892c8ed3 0xebc20e877f17be 0x7b41138105020e 0x180a516c0bb044a) (w 0x7b451686038176 0x25e405d8227044a 0x2ec112822703c6 0x20740368492945b)) (q (w 0x15dc140803b03da 0x2e7e3bf80bb0506 0xdc01d817b121d 0x7fc237817516fa) (w 0x1dfc05d83af023a 0x11be0028786806f 0x2ec5cf803702fa 0x91c039823d0486))) (q (q (w 0x243a01bc17d0e86 0x4741148275009a 0xdc07180e10c06 0x40405d817d0e86) (w 0x8f41218105020e 0xb041238073058a 0x4766e68d42806f 0x1da461d80371459)) (q (w 0xde3b480bb09d2 0xa040b681e31ae5 0xdc2998295092e 0x5a46b9827e89d3) (w 0xa544d488a902ee 0xffc2d947698a66 0x16b448b8a2d8b86 0x38c3b44be58846)))) (q (q (q (w 0xdc599817d09d2 0xb8c5c78d6a89d3 0x146428f84e307d6 0x125c26d8c7b02a2) (w 0x41408082951a1a 0x14cc2bb8c8b1666 0x45446584928ed3 0x103416f832d0662)) (q (w 0x8940bb855518ba 0x38c0708c0d044e 0x15dc6c4876901e6 0x5f459984e91916) (w 0x40401b8533052a 0x5c463d432d820e 0x1e7457b859689d3 0x38c06b87e91932))) (q (q (w 0x30b42348be49197 0x22a45b984e904fe 0xcb4121823d048e 0x34340808107020a) (w 0xcb601b8533052a 0x2f3a57bcd8918c9 0x331a5c7c2a11b12 0x30ee0708be58b6a)) (q (w 0x14c414a81ef0502 0xcb601b832d189b 0x31762f786390e2d 0x25664ac85b51b79) (w 0xcd45cf8b05118d 0x2ec21788a90aa6 0x14cc14a8d0d171e 0x20743a88492918f)))))) (q (q (q (q (q (w 0xa0401f8b4301c2 0x231c0f788f51832 0x2ec14a85330f2e 0x41408383af083a) (w 0x5f401b832d0ea3 0x34346ef8c0c918f 0x338c6104b9f852a 0x14cc4d48b9f0242)) (q (w 0x231c5cfc2951a1a 0x5f401b832d0176 0x7b430184da918f 0x89c1128797181a) (w 0x89c6f082470176 0xdc46382471916 0x1bfa01bc32d0176 0x210c03d432d88c2))) (q (q (w 0x1c0c38287070dfe 0xdc38080370202 0x1b1203dc17d0612 0x149422a48c797da) (w 0x1bfc37488430706 0x1c1c38184d30dae 0x1f1c38280370202 0x5f403d8dfb006e)) (q (w 0x14cc57b8b3280f7 0x143222ac107052a 0x1c1422a822b0e92 0x5f4380810516e2) (w 0x90c5994455806e 0x26a45aa8c9c8a1b 0x1d2614a85331842 0x115257bc4450969)))) (q (q (q (w 0x1b5c3e3817d0e92 0x1ec626803700f6 0x5c46b9850c80f7 0x343424b828109d2) (w 0x115614a88a90a66 0x37cc230873507e9 0x1c1c1238de50e02 0xdc37f817d1082)) (q (w 0xd421fac07b020e 0x14365e0840d0662 0x5dc013849313b2 0x3d458b8c0d044e) (w 0x1e5c080876901e6 0x91c59984a509c6 0x2e3c64582950a66 0x5f403d83f51916))) (q (q (w 0xc221fac107006e 0xc261fa817d1bf6 0xfd418484a712b1 0x131203dc07b048e) (w 0x1184472430985ae 0xa441478bfc87eb 0x1d2611e890e894f 0x1da6091815118d5)) (q (w 0xedc5d482f50dd9 0x21060de85a08f8f 0x89c13480f70331 0xb1c2d081330446) (w 0x2106121807b1082 0x197432b853b0cbd 0x239632d8659006a 0x23f411082750ff5))))) (q (q (q (q (w 0x243e56c818702ce 0x38c4acc21f04f9 0x318c09c8ba11622 0x1244038890f0342) (w 0x157c353490f8676 0x3ea2afc0f317e6 0x6242af822104ea 0x6260c381670316)) (q (w 0x6842ba8bff0505 0x2c4407989588abf 0x18ca2afc55f0272 0x18bc31385af1ad2) (w 0x157c0328b5d00d6 0xb14487818918c6 0x1db41e68cdd0ae6 0x157e0f681148313))) (q (q (w 0x1ac026827d05be 0x584614806501ea 0x32742f58748809b 0x2f3c163804d0456) (w 0x1ec2d088410312 0x41408081070eda 0x24f42148c36809b 0x1b320c4cd31127e)) (q (w 0x10a639d8719090e 0x309c31f88870ae5 0xa3c1488c9d0c1a 0xf341438cdd0526) (w 0x13602688410eda 0x17ae147829113a5 0x134c2c8823b1815 0x196c328861b0c9e)))) (q (q (q (w 0x9f211dc28b051a 0x2c7c0ce821901ea 0x20b45ec8aed02e2 0x20040e2848f047a) (w 0xad411d460d913a 0x17ec2698bb1006a 0x196c32f864f0bb2 0x159c15b820f0c1a)) (q (w 0x40430680350cba 0x186e03d804d020a 0x194639184810e35 0x1cee39384810e3d) (w 0x1d262b986511092 0x210632d89bd0069 0x20c40cd80f71811 0x123c5ec8c110266))) (q (q (w 0x1972424c2c30582 0x13403d88491082 0x13630d8293050e 0x1b12229c4531059) (w 0x286230dc6fd090e 0x16d460d84ef1562 0x1ec0f785350b42 0xc44af4849809a)) (q (w 0x7bc29a8c1b091e 0x1842018c5b5124a 0x1bba487c60f0902 0x212249fc6ed0902) (w 0x1bfa026c04d0062 0x1bf4382870707ea 0x12621fac0370e02 0x197c32a8657088e))))))) (q (q (q (q (q (q (w 0x68c1fa86590cba 0x1cd438044998e86 0xfd601b83f5020e 0xd4039898d11c9) (w 0xfd6026849907ea 0x126639485250e59 0x7bc2da89a909dd 0x6b42e445258a6a)) (q (w 0x14941fa48498e32 0x4e40328b8c87eb 0x1cc0f6822717e2 0xebc20e80bb180e) (w 0xfd402685730a4b 0x23963b683cd1b9a 0x256616982e112f5 0x28640c9883509dd))) (q (q (w 0x306c49281ef0a6a 0xfd61fa85b511ca 0xa8e15181b7058d 0x1c1241acd870dfd) (w 0x20b2472c65d006e 0x90c162884311b6 0x2ec24689db1802 0x370a46dc3f5009a)) (q (w 0x1bfc21680bb10b2 0x134c46d8cfb0dfa 0xf3401b8c830e06 0x2ec242cc04d1b9a) (w 0x176415a84d30476 0xd42fd865b0c9e 0xadc107810510b2 0xdc383423b879a)))) (q (q (q (w 0xd211dc23b0cbe 0x40411d42b59a26 0xc41fa423b91ca 0x304430640318476) (w 0x2f6420e8caf0486 0x1b2211dc48f038a 0x8ec01843cd8906 0xc602683af07ea)) (q (w 0x8ac12288b70bb1 0x26a41fd8e011492 0x196422382950a66 0xc403d864b0cba) (w 0x1366e6807b0caa 0x321c10d8c51111d 0x484524846d09d2 0x11541fd88a91c02))) (q (q (w 0xa5468685331352 0x3132026c031009a 0x136018804d0ea2 0x14cc61089a91919) (w 0x313203dc295113a 0x26ac08980b7173e 0xa04267803f05ae 0x1ec0f78c190b6a)) (q (w 0xc42998295009a 0x13a407a8c28809b 0x2f3c12188a908aa 0x1ee14a8d0d1666) (w 0x31cc55880f30441 0x6dc0de8e01185a 0x3434299807b058a 0x1ee0268031052a))))) (q (q (q (q (w 0x714247893717a1 0x259c6464221913a 0x16d4506819302c2 0x1ec49281ef1832) (w 0xa54686804d0442 0xf3c64e40318062 0x1c02026c62b17fa 0x1ee39586e1079e)) (q (w 0x1762110c0531309 0x7b4633423b875a 0x88c0c3827e8487 0xfd60b08c7a848b) (w 0x115616e82d712b1 0x1cb42e98d9f122d 0x18360f88c6688db 0x2d426483a31bb9))) (q (q (w 0x1d461c6839703e2 0x151a42cc76b1a85 0x166c2eb888f8472 0x8e42eb48b78c46) (w 0x245c2dd48db8c46 0x2d32472c2b10d22 0x22f447286430472 0x1a5c4a585fe92b3)) (q (w 0xac440c884092cf 0x21064ac80ff12ce 0x21620a5c14b0279 0xc45b988410e86) (w 0x25ee0588a3892cf 0x1bb4342878d0bcd 0x12443a7846d07fa 0x9f2236c0310aee)))) (q (q (q (w 0x6840ed821f0536 0x1940b38825112e 0x11b460f478d81c6 0x26c086878d0aea) (w 0x236c03280e301f6 0x259c5b980310312 0x11b648b80148313 0x1e365b980ff117d)) (q (w 0x62245fc0db1195 0x245c61b41898f1a 0x3ec030850b127a 0x20e405880e10456) (w 0x259c5b9876b0312 0x1e363b688588313 0x1e3208ec76d0239 0x299415641898312))) (q (q (w 0xe1c14081650b6a 0x7bc29a80e301fe 0x2c447788f4855b 0x25641568d2d13ae) (w 0xab60c48b730062 0x13bc50c81931241 0x7bc2da8b2b1836 0x13ba3c6c53512fa)) (q (w 0x7bc29a85b514ca 0x7bc3ac88f490b3 0x22dc07188588eb3 0x2c04289ac927b) (w 0xab401a8759127a 0x62401889250f1a 0x22f41ed88408313 0xab60c485250062)))))) (q (q (q (q (q (w 0x472420c76d1a85 0x1e34592411d855a 0x62408e892503de 0x166c23d8594823b) (w 0x197c5e686588313 0x3f447285b70bf6 0x2c4411342ad8206 0x24f600c80a700ca)) (q (w 0x165435f84d30ea5 0x20e43f786230b2e 0x1d4e1568019014e 0x259e41c87ef0b35) (w 0x1d4c4bec019014e 0xab6018811d055a 0xe7c3bc89ff0c69 0x3ec07e809700ce))) (q (q (w 0x52c07180d50206 0x8941138d2d03c6 0x29c1e580191076 0x1a441588658812f) (w 0x149449e879c81ab 0x10fa1cfc0191076 0xe7c04b463585e2 0x47401882ad079e)) (q (w 0x20ec4778a38812f 0x228414042ad8146 0x1d4e0578b7c873f 0x25e6e680971081) (w 0x24943c680a70eb1 0x1a0a04bc11d012e 0x47604d80bb0552 0x3ec02b87871a59)))) (q (q (q (w 0x1e3408e86848f1b 0xc412f869312b2 0x47408188e4823b 0x20a08ec0310c86) (w 0x89c07e80670296 0x2e341e38073103a 0x1a0c2ee82ad015e 0x4741e583cf07b6)) (q (w 0x24bc45e40838062 0x195422380310ad6 0x7e208ec0830562 0x20c158811d0206) (w 0x288c58185fa823b 0x2e3440e87e501fa 0x20fc45e82ad015e 0x20c158811d07b6))) (q (q (w 0x2c45f240838062 0x20c0f78759180e 0x34fa041c0970a66 0x4762998283053a) (w 0x17fa0a5c2a90d09 0x2fa464f41f99662 0x124465b81bf18fe 0x87c08681a10332)) (q (w 0xa1414f8299053a 0x38c032809b1746 0x14cc00781670fde 0x2b6456b42ad8a4a) (w 0x236c31c85948c87 0x184086478d8bae 0xa0407d829f1083 0x7b405888db81c2))))) (q (q (q (q (w 0x1e3629982ad0f1a 0x20e43f7810308d9 0x1e363c68019014e 0x29c41c87ef0f39) (w 0x14941e78b730032 0xc4041878d11cb 0x6fc0cc4083812e 0x47414f821f021a)) (q (w 0x38c0328ba3050a 0x2c42cd800f02ce 0x236a3c6c5330e1a 0x1e343f7859b03da) (w 0xac4299865912fa 0x25c01880830d22 0x1a0c0a586928107 0x1e360f78be48297))) (q (q (w 0x14cc05880bb0296 0x356c347414b8136 0x17741ed814a91b7 0x358c3ae868c8297) (w 0x52e0a587590d26 0x1a34081849d0b75 0x59469f492f806a 0x24bc0a5411d823a)) (q (w 0x52e04180970062 0x151c48b82390b61 0x17cc15485e6925f 0x14cc3c6493d8bca) (w 0x8e449e49598016 0x26c05d89590a8e 0x3ec02b892e927b 0x20c01a8097127a)))) (q (q (q (w 0x7b41cf492f8296 0x14cc018892f116e 0xd40a581ab012e 0x104c2f9492f8106) (w 0x1d6444784138bce 0x24bc07188b7010a 0x20c01a87430062 0x2ec5b9488f8296)) (q (w 0xec545810c916f 0x24be29980fb00ae 0x22dc3ac83db0825 0x104e0418743111e) (w 0xa12447c0671a3d 0x7b423648b79766 0x40c027888f116e 0x6ac3a180a701f6))) (q (q (w 0x7b4089446d806a 0x2284447c2830502 0x25c299846c9143 0x11b620980830296) (w 0x7bc66348b781c6 0x165c29688ca927b 0x3843f480db103a 0x11b445b80a70eb2)) (q (w 0x256469e446d8826 0x33b240ec743015e 0x1d0c40e87591b9a 0xf3c2098083012e) (w 0x2bc66f481d88da 0x2df400988a0916f 0x25c299881d116e 0x20c01a814b0356))))))))) (q (q (q (q (q (q (q (q (w 0x52e23683cf0826 0x1d645be87a31a79 0xf3c0a580e3116e 0x104c041874308da) (w 0x38406d859c8297 0x315c378441381c6 0x2ec37089590e52 0x13cc4f0446d8136)) (q (w 0x17c423687590e52 0x1c6404b87430106 0x1d646c7446d8296 0x1d0c23680a7103b) (w 0x52c38c84f30106 0x17c4051881c88db 0x4c447828712fe 0x20c3a1846d0b36))) (q (q (w 0xc434880970a66 0x11b60a5871909e6 0x38c2cd80851039 0x13cc041874308da) (w 0x15ca0a5c14b0e32 0x11dc0df8b5f1a3a 0x4340d0819900ea 0xa7c14c829d043e)) (q (w 0x59c4ac8ba3050a 0x1dac005800f0a66 0x19407d877f014e 0x52c04180970062) (w 0x20761c484c888db 0x175a236c0e308d9 0x33404847538ea6 0xe341cb860d0ea2)))) (q (q (q (w 0x15cc6e5853103e2 0x24c42ca83d7016a 0x1db42368083012e 0x14b449e8596819b) (w 0xe5e08b85230c5e 0x46c08f80c104cd 0xebc22a875316da 0x31ea1cbc3970183)) (q (w 0x22421e8a390266 0xa74688890d126a 0x223c1428c730b6a 0xe5c009852303da) (w 0x52c04b8031019a 0x624498409788da 0x359c34240cd8b2a 0x62663786dc8297))) (q (q (w 0xffc0c489810789 0x3743ae86ed0c1e 0x11b4066808d010a 0x2432066c0970106) (w 0x23468881898b6a 0x25c066839707af 0x223a066c03108da 0x1a021cbc533053e)) (q (w 0x115634786851366 0xf5e07183d70b35 0x33438c876d1261 0x33404b83d70106) (w 0x11ec42c8dd28107 0x25e39582b10e3a 0xe7a066c2b10eb5 0x14cc0668dcd03de))))) (q (q (q (q (w 0x6ac158871d012e 0xc434a872b0cba 0x216439740978106 0x29c5b982a9055a) (w 0x14943f786e50136 0x1c7423d80310ae6 0x1bd404b80830e56 0xe1c6e640cd8106)) (q (w 0x25c0b380cd055b 0x1b440308be6819b 0x643fd80fb16e6 0xe7e29288390162) (w 0x21840b081330021 0x90c29a8a1711ea 0x15cc3b58dcd016a 0x1c4406685a5073e))) (q (q (w 0x20c395871d08f6 0x1943bf4097812e 0xf5e05887fa819b 0x35fa236c95910b1) (w 0x38c04bc0970106 0x183407085a48c1b 0x1692041c0970106 0x3ea04bc0e101c6)) (q (w 0x2eda306c06719ea 0xe0c30686811646 0x1a1434183cf0d06 0x345c648460d8d26) (w 0x1d4e3b589690562 0x2a343adc0a70219 0x27a23aec1670fde 0x17ec30a890f0562)))) (q (q (q (w 0xac44f748a187fe 0x193437786d50de6 0x1d7423687531142 0xaa432547538062) (w 0xac4689475d8cb6 0x3f404d8b730eba 0x1d763b5806701f6 0xac441f89450c91)) (q (w 0xeae1d580f0907f 0x37c31582a9141d 0x10c67c81bb0136 0x163c3ae882501f6) (w 0x3f45b9848d00ce 0x1dac236860d0ea6 0xad23aec0830062 0x12b215ac76b107e))) (q (q (w 0xbac21c843b06ee 0x225c0dd800d05ce 0x59c032882501be 0x3fc3ae82b5091e) (w 0x1dac236860d0ea6 0x2b8a15ac0830062 0x225c06f875d8376 0x123c0b38065104a)) (q (w 0x20fc3a2864c907f 0xad42f385c30472 0x18343a980ff01fa 0x11b43b580830062) (w 0x19c3ac8942856b 0x2c3bf80cd0176 0x15ca15ac2b50c1b 0x12043474753927e)))))) (q (q (q (q (q (w 0x10c534483f8d1a 0x22de02c8c429143 0xc469680b10f0d 0x243e3d180c09197) (w 0x373415a88cb0ae5 0xe5c1ff860e9263 0x4c1e78dbf1776 0x24c424485950dba)) (q (w 0xc44658035121e 0xa246fa48cb856a 0x20e435f86230b3a 0x3ec030810d0032) (w 0x1b4a487c0311bfa 0x3fc1eb8d331692 0x243c21183fd0d7e 0x64420490f91ca))) (q (q (w 0x3264058883901f6 0x258c2ca49318846 0x1a7c56c86b70d36 0xc449883970026) (w 0x239446582b5121e 0x243e46585251196 0x1cee2b989410e75 0x373439d83cf19c9)) (q (w 0x165424085ae8e77 0x243c3cb873a9263 0x1cee04188cb091e 0x1a343498a610d1d) (w 0xaf40d18464927f 0xf141e3838b127e 0x8ac05a87490796 0x4cc5a387970486)))) (q (q (q (w 0x1cec06080b51472 0x3734465848f121e 0xe2e15a80830062 0x5a4232c48f1249) (w 0x7bc140828502de 0xad4041838b0a6a 0x1845a485c28717 0xf5c05886c301f6)) (q (w 0x1cee158864d11ca 0x1bb439d84f30ea5 0xc434282b50c5e 0x12341ab42b58716) (w 0x1cee3fb8ace8717 0x1d2634087e70b75 0xbba3a9c7e30efd 0x19c3bf47e791a2))) (q (q (w 0x7c44d584ce8fef 0x234631b86be9197 0x123c0e081330335 0x2bc4bf85ee91cb) (w 0x1a3c42c833d12b2 0x11941408759050e 0x148c041803103de 0xad4688852f0ace)) (q (w 0x2bc4c985e690b3 0xa1c673833d12b2 0x7bc23282810eb2 0x1a1468885670a46) (w 0x20c01882b510b2 0x2166536888e856b 0x25aa487c1150679 0x80454c493f811e))))) (q (q (q (q (w 0x250e59186809283 0x1b9a1e6c3cd0e2d 0xc141a749459a6e 0x38c06088be869f) (w 0x38468882b50062 0x3043ce48bf856a 0x120424386ca92b3 0xe42c743cd879a)) (q (w 0x38c06049698082 0x24344db808d0722 0xad401881ef0a6a 0x2f4a15ac5b5117e) (w 0x6441d48bf8116 0xac46bf8dd292d7 0x197424480310d2a 0x11b24bec2b50e3a))) (q (q (w 0xad42d2897d0c1a 0x1d7c31b873288db 0x29c5b982a90e5e 0x3343f686e50136) (w 0x20c2d2846d091e 0x25f2236c2b50dea 0x183623680b11122 0x14b4243839f0ae5)) (q (w 0xad438e8dcd0e5e 0x18341eb86d108ca 0xad404186f508da 0x11b613582c6873f) (w 0x312a306c5351279 0x53c1fa48919836 0x11f249ec19f0342 0x14561497d888e)))) (q (q (q (w 0x2536002894c92ff 0x190e24880710c85 0x20724c0c1670509 0xf41aa44df89be) (w 0x2fe43de800c903b 0x7c41c684ce8f7b 0x2616587826683e3 0x263616b82d30785)) (q (w 0x2db411480a704cd 0x47c08d8111022a 0x7bc07187dc935b 0x72c63d47dd971a) (w 0x26f605989c09367 0x146c48388e7098d 0x49412e883691cf 0xa1c55d49c18256))) (q (q (w 0xe6c1d384ca93c3 0x384071859a93d3 0x29860b384d69493 0x1b407d4a658c42) (w 0x29b6047828494d3 0x19824e8c05113a1 0x741e34885910a 0xf346bd4a8b8042)) (q (w 0x2ac627b89b89533 0x2b0e36884f30d91 0x1dfc1e38a8b0601 0x1446af43018176) (w 0x2c0e28089b89517 0x2ae2591c0510845 0xb7c2054b2b8172 0xb942054b4785c2))))))) (q (q (q (q (q (q (w 0x1444284b4d85c6 0x1a04241868e90a3 0x1bbc24186c296ab 0x24e6198893896bb) (w 0x24425afc5010cd5 0x2db6280891180a2 0xc0251ec44b1479 0x14043334b7181d2)) (q (w 0x140433a4b8f8d92 0x32ac4744b9f8e2e 0x1c64280867691d3 0x2ece28085b89763) (w 0x1c2a212c0510849 0xcb43804bb79372 0x2f362798718865b 0x1bc25e8c10907d9))) (q (q (w 0x1bb25e9c6c306ba 0x140433e4b5f96be 0xfc602883f097cf 0x1d3a056c2fb0159) (w 0x36ac374474f80a2 0x2f365e6872a97db 0x1a42537c2e314dd 0x19b25ffc5870b16)) (q (w 0x16d42624c018a02 0x1b142c186d09813 0x2cdc4c784b49837 0x32742c18bfc931f) (w 0x273e11889ce97fb 0x17f25dbcbb70d8d 0x1d5c54c4c1f8a02 0x161434b4a9980a2)))) (q (q (q (w 0x23da403c8070e66 0x23de54c893503de 0x2e7a54ccce71941 0x15fc3424c379246) (w 0x112c69d457f8dee 0x1f745be4c4396d2 0x14e25bec3af0176 0x227a626c4610af6)) (q (w 0x1aa2632c1eb02c2 0x14449646a99422 0xa0c6328280925b 0x319e42885ba98cb) (w 0x1df44d74c6f8d02 0x201c2da88f6991b 0x16d41ef846519ce 0x3fc45a48078a6a))) (q (q (w 0x1a0433385e3132e 0x2c0c33648b58d8a 0x2a6247bc6ff0dfa 0x1e941e68ce7186e) (w 0x1d142e2499780a2 0x12d40e984230f8a 0x133c26283cb0a1e 0x2aa44cb837f12b6)) (q (w 0x108e02887a50b6a 0x108c34380ff18dd 0xfe43ab8035116a 0xbac3d28b4d08ca) (w 0xf7c20583350662 0x15dc20780fd0b6a 0x108e0288535100e 0x2dc40f780bb12e5))))) (q (q (q (q (w 0x16d44038b4d0846 0xfba211c535081e 0x27244b943ef80a2 0x2ed46a4864c8f8b) (w 0x1bb434286f509e6 0x1d72403c0510afe 0x123c25689390896 0x293a3aec3350662)) (q (w 0x22d602886850562 0x144413f816d0969 0x28f45718a4b0536 0x7bc48689350f8a) (w 0x1d7432688b50cd6 0x2aa42058331066a 0x108c376857f100e 0x14d41e685b507be))) (q (q (w 0x103c0808ce7081e 0x102e60086fc87bf 0x108e362857d0da5 0x1df406e811304fd) (w 0x1c1a06eca110d52 0x230434b432d865a 0x42608482628aff 0x2bf2354c0db14ad)) (q (w 0x3bc06e475d81b6 0x3be29a840f0eba 0x29323e2c1670225 0x3be1ef853501de) (w 0x256a1efc4931249 0x22e2403c39b0742 0x4c433b48b580a2 0x33ac38348b98e32)))) (q (q (q (w 0x16145db49399b0a 0x25ce37587110d16 0x15ca4cbc0511921 0x265a508c0511afe) (w 0x1b1469086d10f76 0x22b602888ac8f77 0x203c2b9cd210ae5 0x265e0288775079a)) (q (w 0x17402b8a170b5d 0x48419b89cd01ea 0x12d459b85cb02ae 0xcc444581a30352) (w 0x1c940288035066a 0x1dd440789b90d1e 0x15c50b890e949f 0xcdc43389cd00ba))) (q (q (w 0x2cdc2e181570242 0x222c0d181a9096a 0x265c52786f50d0a 0x29bc3f3848f006a) (w 0x1034198833512e6 0x203c07785b5140e 0x19d20abc0510eea 0x265c0ab866b1372)) (q (w 0x23da0abc775101e 0x26e467e41a9901e 0x2fb43ba880f0352 0xfe41e681570f76) (w 0x19dc157869082af 0x1d7c5da8b9b1446 0xfe40ab87f90eae 0x15ca0abc0ef0a6a)))))) (q (q (q (q (q (w 0x6a60288775079a 0x366a19bcd230dd1 0x203c1fc80fd01fe 0x6a4407833700a2) (w 0x6a63ba8157101e 0x3722b9c8f70dd1 0xa7c0d487570eba 0x376077853502ae)) (q (w 0x142a0abcdb30d89 0x1d3c2b941a9968a 0x62c599822b02ae 0xfb44ad84c3190e) (w 0x2bbc082875f101a 0xa541fc8bb5100e 0x15ce29a80ef01ba 0xa5450f84a5177d))) (q (q (w 0x17bc29785e68f77 0x7440e58c8e90cf 0x10341988335131e 0x16d44038493194a) (w 0x3bc14a87d50ebe 0x3742b9888b8a6a 0x15ce06e810114de 0x2cca47bc1d11365)) (q (w 0x130c0398c870316 0x281c53783ed12b6 0x14d45da85b50f76 0x3bc06e875f0ae6) (w 0x25ce15986568ae7 0x15cc445ca6f1115 0x40406e810501ba 0x210407d40dd81ba)))) (q (q (q (w 0x23a41f289c90ae7 0x16d450384c515e2 0x37453784d9176a 0x432420c53501de) (w 0x24bc44f811b00ba 0x2bbc4e4829d01f6 0x2aa42628af111ce 0x14d42da88071006)) (q (w 0x3744e08a6f09b2 0x13644208c7701de 0x2bba02ec0ef01ba 0x16d440388031aba) (w 0x3bc06e84d90a6a 0x30ac6dd484194de 0x241c1298840931f 0x1741f28cab0b32))) (q (q (w 0x17607780dd09b2 0xcd45158a6f11d1 0x322c14a8c930faa 0x37426c853500ba) (w 0x31c073405d81de 0x145c67085b511ce 0x136414f87d51456 0xa7c3ea8a010812)) (q (w 0x13a4074849684a7 0x3384482825304a2 0xa7c4c587d51402 0x136402e8409080e) (w 0x176077853501ba 0x376028852f1245 0x5a46258acd11b1 0x240c60c803f0182))))) (q (q (q (q (w 0x16d40f889350a9a 0xfc60c40c1976a 0x15344ac81f19206 0x16d424989351756) (w 0x30449281ef075e 0x2b3a060c53500ba 0x143a8838d0146 0x28e02e85350182)) (q (w 0xc44068bb51115 0x144051853500ba 0x1740f7828101d2 0x14d407780a3052a) (w 0x28c2da88a68147 0x1ac202ec0ef00ba 0x19fc15785851562 0x3c009890d0c42))) (q (q (w 0x1aec16c82d70012 0x26345e8840c8147 0x28c16f82e105ba 0x1a6c5a384c509b2) (w 0x17416c82d70d46 0x201c5ad405d8a6a 0x1cba051c05d12b6 0x19ea060c4f709fa)) (q (w 0x306060867909e2 0x3be36884830e49 0x94e36984830e4d 0x109a1d9c0510765) (w 0x14448b440780a2 0xfce02883f28813 0xee21dbc051076d 0x1441da43b980a2)))) (q (q (q (w 0xfde02883f6876b 0xd0a19fc051067d 0x144489434380a2 0x13c602889a4884f) (w 0x26522a6c05113f5 0x14401a458580a2 0x1d460288a70806b 0x254a403c0511771)) (q (w 0x1444ea484180a2 0x236602889ee9117 0x246a482c0511795 0x14401b491380a2) (w 0x24560288914806f 0x24ea3e3c0510f8d 0x1444a5491780a2 0xc602880309237))) (q (q (w 0x115215ac0510569 0x144041445580a2 0x146028839e8107 0x1cc21cfc01d18c1) (w 0x161c2be87291916 0xa9e22582a69247 0xa9a49dc25114b1 0x48c22582570a92)) (q (w 0xb6418445499916 0x136423382ef0613 0x252e29887b912e2 0xeda4a9c1e71b71) (w 0x13746bc4959813e 0x1e644a544dd9396 0x7c09f479989b2 0x265617a83b69317)))))))) (q (q (q (q (q (q (q (w 0x265e12b825115d9 0x269658f8cd50339 0x2eba06ec40101b9 0x6024d9c3830636) (w 0x28ca0c0c5610aba 0x2ccc299829504a2 0x9440b0862a939b 0x1b9c5998b3f139a)) (q (w 0x9443ea83f493ab 0x2ccc14a8b3f139a 0x27be00e894c87eb 0x1bca4fdc5331671) (w 0x156c15e4a4f87fa 0x293c2124a578ad6 0x29661fe8850949f 0xcfa538c20f1935))) (q (q (w 0xe741c94a998636 0x20ae05a882a9563 0x89c0cc824b19e5 0x2c0e05e81391756) (w 0x66403c821d0035 0x9345078163008e 0x29c433c8b030482 0x27f4371401b8e1e)) (q (w 0x29c433c837f0762 0x24ac3fb43b18796 0x29c433c87610b2e 0x158c1d883f08ec3) (w 0x1fde05e8a5c8763 0x147c28d844914a1 0x29465c28a0e93fb 0x89c11283730402)))) (q (q (q (w 0x1c0c2ad8037006a 0x29c433c82470ad6 0x28942048a0a94bb 0x1a4c01b80350416) (w 0x15ac53886790ab6 0x150a505c3cb0e06 0x114428c8a0b14a2 0xdc01a883307c2)) (q (w 0x12542b587030ab6 0x29c433c8693048e 0x89c0998a5c8a87 0x1c0c2ad8037006a) (w 0x29c433c82470ad6 0x1a4c4cc84950176 0x26664198a710cf2 0x4cc41980bb044d))) (q (q (w 0xd412389990a86 0x19e42ad8693006e 0x150e2b5870314e2 0x19e42ad80310d25) (w 0x150e2a1899994e2 0x282e66780bb0449 0x37b4528c3590849 0xa8c0bc86150962)) (q (w 0x28944198a0b141e 0x7144cc82470a92 0xd42a18729091e 0x15ac2ad8693006e) (w 0x150e3818a710cf2 0x19e44ccc0bb1065 0x233c3fd4a0b94e2 0x233e2488a1300e2))))) (q (q (q (q (w 0x233c567893f0e75 0x20cc50582270272 0x20ca467ca710cf2 0x89c09c818d171a) (w 0x19e44cc8a710cf2 0x1142467c8cf14e2 0xa1c5a540e781ce 0x30a402f85ce9333)) (q (w 0x1ca415e81a3036a 0xa0c5578b130b2e 0x1adc0b0829d0a66 0x283c115856b0ab6) (w 0x19e4467824b0482 0xdd252ec54314e2 0x5ec199821d0f12 0x164023801b0332))) (q (q (w 0xaf40d181b50b9e 0x15ac2ad848f0e52 0x29740b185430456 0x233c1258241141e) (w 0x220a0bdca710cf2 0x233c115856b0ab6 0x1940ce43758a86 0x92c1208a0f02c6)) (q (w 0x1e265388679119e 0xdd43c4817b1065 0x6720bdc7b114ba 0x8ac2b5855b1106) (w 0x1942ba8543119e 0x283c52e816302f6 0x19e4467824b0482 0x8ac2b5899914e2)))) (q (q (q (w 0x5ee2a18703119e 0x373c39484911521 0x6a03ac07506ca 0xd6403a85cf0372) (w 0x283c0b188330e06 0x19e4467824b0482 0x156c527401b94e2 0x6c0bd87310e06)) (q (w 0x6d4394401b80ca 0x58e0f68c4680eb 0x17c58f80750b9d 0x5840b18597003e) (w 0xae40d18615050e 0x15ac2ad82bd1096 0x92c1208a0f0456 0x150c5388679119e))) (q (q (w 0x6e00d817b0e62 0x150c381856b1331 0x30a202fc8cf0456 0x15ac2ad82bd0346) (w 0x29c433c88cf0456 0x58402f801b0a86 0x233c1258241141e 0x6e6e68a710cf2)) (q (w 0x2c8c2e780ff1a71 0x17e381855b0812 0xc041a683490ec1 0xec406b80758efe) (w 0xf1c41586f307fa 0x1c0c53886791066 0x5ee17283cb1416 0x5ec41989f90789)))))) (q (q (q (q (q (w 0x29c433c8a0b0036 0x474447417b8796 0xa742aa8b0502ea 0x8a42998c2d08d2) (w 0x28f41e383c51bd6 0x1adc38788331b9a 0x29c433c8a0b0036 0xf2c0bd873102eb)) (q (w 0x6d63a8861482f7 0x1d4430a80db00e9 0x1cf41e383c51356 0x5d439888331b9a) (w 0x282c00d85430e06 0x1d60bd8a710cf2 0x5d61dd89ab03fd 0x1e1c5c680670b2d))) (q (q (w 0x282c00d8a710cf2 0x5d446a83019066 0x282c00d848d0aee 0x1d44198a710cf2) (w 0x144d58ace82eb 0x173c11587448693 0x150c2ad87ad17be 0x29c433c801b0cb6)) (q (w 0xd3435481b4869b 0x1cec0bd85430e06 0x282c00d81750692 0x5d64198a710cf2) (w 0x165c0bdc0e3125d 0x6d65058543056e 0x8a41b881d30f05 0x1aa4301810d044e)))) (q (q (q (w 0xadc59d834d01f6 0x29c433c8a0b0a86 0x1c3c515846707ba 0x5d439881b50d6e) (w 0x20cc03a8dcd07ca 0x19e4505801b08de 0x1fdc180407594e2 0x20cc53886790796)) (q (w 0x1d402f872882eb 0x25dc113405f82ea 0x5d61e3851f0616 0x5d20dac3e5049a) (w 0x1ca432d85431972 0x282c03a88331b9a 0x6e53886790036 0xd7400d83cb080d))) (q (q (w 0x1d4394805f0d9e 0x328200dc7030ab6 0x2da4018405f88fe 0x5d66888ca080eb) (w 0xc0623f82b11225 0xd262c189230e5d 0x7e21a6c8a301f5 0x2fc20fcc0d701b6)) (q (w 0x64053883b0fde 0xec62b38bae86eb 0x11522a1c2f5187d 0x26c2b380fb01ae) (w 0x1cf6027834288ab 0xc6c19d856f08aa 0x23c222ac54305ea 0xf4459145438ede))))) (q (q (q (q (w 0x1d8662586028ea3 0x1a1434383d116d5 0x1dbc08185dc8edf 0x340403481148edf) (w 0x7b404282848f07 0x20ae1c183b88f13 0xee241dc3d3076d 0xa1c2bf48838136)) (q (w 0x222e200888a8aff 0x1a52451c38308a9 0x7b408848cf856a 0x235611382250272) (w 0x1a3a0b1c29b02c5 0x205c342891388aa 0x1a041c18912902f 0x248e55f81989227))) (q (q (w 0xebc3468be31225 0x24be34986850eae 0x1449785351705 0x3dc04480870016) (w 0xff4343492f8162 0x159c1c183ee9333 0xec24d5c68f0636 0x56c18643b18636)) (q (w 0x70442e869093f3 0x15844aa8afb1502 0x266407987570ace 0x123c4c1869090bb) (w 0x13140f584d110ba 0xdfc29a831b099e 0x24bc26689990762 0x1a4c2da87570d1a)))) (q (q (q (w 0x1a1434789991356 0x188c0128bbd0d02 0x21321d8c757125e 0x134426c8695110a) (w 0x17742b58561098a 0x14cc4978623014a 0x1a321d8c3b10d2e 0x213634786931146)) (q (w 0xec4346837f08a9 0x2ef4340884d0d1e 0x1a1431180250eae 0x20121d8c5b5125e) (w 0x3222ac3ff0ac2 0x1a043d9892912aa 0x14d414281eb08aa 0x4fa22ac1670d16))) (q (q (w 0x15d409fc1a1112e 0x1a1c22a87f30f67 0x40c07e85bb0bfe 0xec400181670a0e) (w 0x13343ab83af0d0a 0x3cc33082b3125e 0x255444b800c8763 0x14d43c6445582ce)) (q (w 0x163c40b8680900b 0x2dc1d785770d1a 0x1a1240bc0f70762 0x2136349868f1146) (w 0x14cc34b899907dd 0x205c18c85670aee 0x1a1449286930706 0x2136426868c902f))))))) (q (q (q (q (q (q (w 0x26c3428b771751 0xe1c34980a70bba 0x21761d880b704be 0x1a541e584d1120d) (w 0x159c62b8ba90972 0x29c2ee809b0ad6 0xe0c6298697023a 0x1a4c346842d0d0a)) (q (w 0x123434883af100a 0x1a3c40b885d02b6 0x97c345892f0c46 0x2132451c3b1016e) (w 0x21364518681096e 0x159c663842b0619 0x56c2ba868f0ade 0x1a4c0f788a30d02))) (q (q (w 0xec440b885d109a 0xc3634283af125e 0x1a3a1d8c24b0449 0x3ea215c6850636) (w 0x2f5c67b481793e2 0x1a5a426c1ed111e 0x4341e88397133e 0x7b411280190bba)) (q (w 0x1f8c036806700c6 0x1a14186867f01f6 0xcec3ab85610d0e 0xe5e0fc868480c7) (w 0x1a3434280631225 0x18e343868503f2 0x1a3a0fcc3970d0d 0x13c1cbc68511be)))) (q (q (q (w 0x1a1c34080610b76 0x18c18681f90ff6 0x18e18681f901f6 0x12444f88027158d) (w 0xebc61d80fa83f3 0x217618681ef0a6a 0x150e3ab81ef0a85 0x2176186875710ba)) (q (w 0x17fc1ff876f18cd 0x3ec342856101b6 0xffc3ca476f861a 0x1dbc34347959332) (w 0x1d543ca8af28edf 0x18439c85bb01c2 0x217434286870ede 0x331a39cc0630d26))) (q (q (w 0x16d40138d0104ea 0x38429a83af158e 0x18c34980f501c6 0x1ce434087571736) (w 0xebc070878d04be 0x1dbe03186930a6a 0x1dbc3fd854301f5 0x18c34987390d02)) (q (w 0x2dbc50b4063861a 0x2f041a8430d899a 0x3843b08226899b 0x2cc31145438172) (w 0x18c34187398172 0x2afc0908ae88ec3 0x221431c476f957a 0x1a3405485dd0d2a))))) (q (q (q (q (w 0x1a1c3ab848f0d22 0x1e3603186830176 0x1a1c43a89990d09 0x1d5c05c8ba3050e) (w 0x18c34180f30176 0x1e3461786970cfe 0x123c2da86910d1e 0x2e8c3f981fd08aa)) (q (w 0x3cc05c80730d16 0x1d5c33f8b2b01ee 0x1ecc03186830176 0x3dc595875702ce) (w 0x1a0c33f80bb0172 0x36d45cd478d80c6 0xff43ab8577176a 0xe5c34347b38d0e))) (q (q (w 0x13c3fa80610b76 0x1ecc34243978eae 0x1e341cb80fb04f2 0xff463747b38d2e) (w 0x1d4c3d6833b0d0a 0x7bc113860301f6 0x158434b87b30486 0x1a1c031868300e6)) (q (w 0x1e4c46747b38f1a 0x214c0bd811d029a 0x1d4c5ef87ad0676 0x7bc113860301f6) (w 0x19fc34585250486 0x18c34180730ac2 0x1d4e3d9878d0d0e 0x1e3407d842b0fe9)))) (q (q (q (w 0x16ec1af833f0ea6 0x3ec02787f500c2 0x1d4c3ab86870ade 0x1a3c590842b8f1a) (w 0x23b418c89be8f1b 0x1e3434082fd0f27 0x97c06d85ff0d0a 0x1d4c3ab842b01ae)) (q (w 0x10ae34380630d06 0xbf42ff87930d09 0x1a1c06b825f01b6 0x1a0c2158c070eae) (w 0xa5c086475380c6 0x9f40b980771502 0x59c67c8827152e 0x1d4c07d80a90ec2))) (q (q (w 0x301c3ab86810fea 0x1d4e03186830856 0x26643ca879b0d2d 0x1d4c343856110a2) (w 0x1e3607f85bb0856 0x1a0c2158c07072d 0x14cc2bf439780c6 0x22dc142827d0d22)) (q (w 0x2a43b0810d02ce 0x17fc1ff839701f6 0x1a1c34786850f1a 0x1a0c2158c070eae) (w 0x106c3a9406380c6 0x36c2ff83ff01ae 0x1a3c34380630d0a 0xe5e2968ca080c7)))))) (q (q (w 0x2eb2215c3f907dd 0xbd438e452d8636 0xfde18d83f68aff 0x17fe586858b1939) (w 0x2ffc38085890d0d 0x1d4e14e85fe8b13 0x4ac09281290bfd 0x1a9c2c5867e8ec3)) (q (w 0x2cec3a98c4e8f1b 0x1e4e22587538f4a 0x1a323cac4ad0a1e 0x1a3a3cdc6fd0b16) (w 0x28ca3d9c6ff0b16 0x162c33047f594fe 0x162c34948538cda 0x85d8e06)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,155187038290201026915322813789035655872546),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,12416393279),(13,16241320050),(17,8412544060559849742471),(23,4706014259679983407852216439144582),(24,136352395354240),(26,11677450286),(27,869295341987176495),(38,9150548929847785488473),(40,9150409303963135377505),(46,133605495595214),(47,4722915986902954262575),(49,12885426239),(57,14429921343),(58,1044953873759264896),(61,1117024663345430617),(65,9150666025084814098529),(73,76473782561672966346080433),(75,136349844815992),(81,8154433776310459891906),(85,828762947891437703),(86,8412683683695116361863),(96,136355683680375),(98,3246739559059535568903),(102,968374536943911051),(103,7084346957657390940312),(105,97318457401482),(106,1080969475363045439),(110,4612167953620799184925),(111,824258249020907659),(115,1080992018103337110),(119,136353267253359),(132,74960522092585459421347997),(136,873790146729820294),(137,873792345753075846),(138,873796743799586950),(139,124804368777350),(140,122105197422654854925770786),(141,873791246241448070),(142,9335079422628663083147),(143,873797843311214726),(150,1026919682631073959),(157,100067236446375),(158,95668787273862),(159,8781469930436605100166),(160,100067236438150),(165,864776896872423488),(171,9150666037730405367864),(175,2170465435547780508135207559380998),(177,824253850974396563),(180,95669055742090),(181,1949819),(186,1089941486487584830),(189,1139516269042778251),(192,580990743364321294),(196,16309174455),(210,137451101569178),(211,8892199938323725557814),(212,614064203131337526630530367544),(218,9187559530827707785366),(227,8892402596457726746766),(231,869293696008462448),(233,8892357563211104788625),(235,616564265231515253681335664784),(242,101167352160403),(248,1126033510123364491),(250,1089971177462849682),(252,7637740261672225947783),(255,1130521717258764434),(258,1080963977804906559),(272,2914864813214439653393),(278,9187577545776375971992),(285,430849077464688698886375981085),(287,453139858034552657618440110166),(289,118209849516179),(290,75564800530448986907484335),(295,869296444452053116),(297,138552290541679),(301,9187406391946964574286),(303,105563519238208),(304,1116998273120780440),(306,1116994424628682904),(313,927794304494592014),(337,869295894897729693),(339,1121528812863496361),(340,4243188036150737166358),(342,1116993324311593079),(346,9150409292967616389217),(365,14942313105852063088706),(377,4353868498393367126038),(383,117661570236615),(384,549504033309073455),(385,117661167575174),(386,8892357580805304344770),(387,133055337078985),(388,137455330025667),(390,619043468970601201826178129983),(392,136903225057464),(395,128103306305670),(399,13826097355),(400,13691871370),(401,13826089098),(404,1103448436743397464),(405,8781582535822331199626),(406,138554572120160),(411,576525629932560446),(414,1139508573937811594),(415,495439944778072078),(416,463918595744325646),(417,495439394686681102),(420,1089977221353717857),(421,100067235856447),(422,7637816823416452481174),(423,596759038434490537482842063042),(425,72544330822466166888464526),(432,927820695659610193),(433,54103931964796625224425559),(436,8412670175645416308881),(437,1121528814205788361),(438,68916594069877852527411339),(440,8892357580805304238225),(441,76171514204273408931684519),(442,873798944769122367),(444,131955422773392),(445,9335174032308651581586),(451,133602945089690),(453,1085481323207377038),(455,133055269994707),(456,117661972979858),(457,133055135768722),(458,133055269986450),(459,4722897970854976249918),(463,8781474434036232544391),(469,74054823978158554413744268),(470,4612231007312841777177),(472,1121496924475957398),(473,531473140380483654),(474,531473140380483606),(475,531473140380385302),(476,531472590289027094),(479,968389382431228047),(486,1687663),(491,932345739924947091),(495,133606770589870),(497,7084360467906450227263),(499,9187505488733100589209),(500,1026942225639678146),(503,549489738181656650),(504,549489738181656602),(505,549489738181591066),(506,626473226929696859354643693743),(507,4501487489178541875226),(509,76473708765688919074701484),(515,70375254458448),(516,62128917250065),(517,12214788192),(519,16913244316),(520,67624327675960),(521,10402971676),(522,623996740801408964641623384151),(523,62128917250127),(524,517964540790104138),(525,481935743771074586),(526,13087727702),(527,100615448510550),(528,75264672261105151725215952),(529,138552290582606),(530,70375254491216),(531,563000537063768138),(532,16107815023),(533,995362593965752394),(535,9150688575523980214422),(537,307042983687456028022492430370),(538,297140974714950986839901093940),(543,4243246590093725286470),(544,8596714223584733315110),(551,1117024664621342870),(552,131957033337000),(553,76171477306280561836654760),(554,619041959141483249647542714507),(555,36876296268389996135407695),(561,563012082338586641),(562,16309428399),(566,869295895166189723),(567,100616992112787),(568,138554573168812),(569,131957301805228),(570,138554371571884),(574,508963937799643153),(587,139101174317210),(588,1135040163111460976),(589,563012083009585200),(590,4464621029226963132433),(594,9335178535360401998001),(595,1116998823144915064),(596,774704907479539853),(614,8154397743114857177230),(619,7637771797866612899974),(621,1076466426163077274),(622,5071218968503138000181224262697128),(623,9335178534808968667314),(628,1067478468093370536),(629,9298262528113656627335),(630,136355079839911),(631,76171551124784806201032882),(632,4722915982503162921015),(643,963870386017198219),(645,4464643554371925901368),(646,66800973885549499739496590),(658,118209782341695),(662,36876480731318336772235290),(669,37783396492999086156800060),(673,968375087236604039),(675,62126769504303),(676,1121529364297031849),(678,517964540790063178),(687,873798945037435014),(690,616559428347343398083524132912),(692,873799495061913738),(694,100062000963623),(696,508960090381344785),(697,7084337940011500634262),(703,1116958684124667975),(706,65289927052778483911098447),(708,16107700353),(710,14351864145614343323654),(711,8781614063219014484102),(712,14315123789751604543522),(713,38690090848697359412887599),(714,80273610948710),(715,1089951383434608754),(716,1139547611231617208),(717,1080944184179867760),(718,702641815480746012),(719,33249260347934903160397866),(720,1135039060446134318),(721,833236304170303548),(722,1116972981198831736),(723,70427825131357038657519750),(724,1089989871509602502),(725,9224493566767822201045),(726,1080949679992873053),(727,80273610948714),(730,227),(734,544971292731129894),(747,684627416971264024),(757,869298643609649198),(764,136355885244595),(767,864790096045736065),(769,8929192506211830030482),(774,1094498968627765394),(779,114363102445743),(780,963870387493060671),(781,13825335392),(782,783706608773414958),(784,819735405792378934),(785,864771402066083904),(786,15906513073),(787,927821796849270862),(789,963869287847886934),(791,80273610948698),(793,80273610948704),(794,7342322115773668843618),(795,68725987041368),(796,4464621029226963206169),(797,436896997308817433),(798,3948067152569081397327),(799,1135006073687965820),(801,932341339932147846),(808,16241279087),(852,118208037240967),(863,1134987379708313724),(922,783705507583754289),(923,1080969473349263407),(924,968379483135492160),(925,8929192518855072825478),(926,644075225155715142),(927,614091106047875529616594763862),(928,544997684231815238),(929,16107552879),(930,576496490189807633),(931,35667370426252419142180911),(932,510089329938044392780948045871),(933,105565330948159),(934,968374534997622918),(935,74962256181087484129321052),(936,576514084792098841),(937,9187577556771693461633),(938,133603280502931),(939,105565331505215),(940,1094475326443143302),(941,864791744239296656),(942,118209245323399),(943,16980533486),(944,15369502849),(945,1026938926433427591),(946,589328375478400849638631948430),(947,58034896454114358718414911),(948,76171514204247570341306537),(949,16644751479),(950,1966191),(951,41874576557865098696580131602163679366),(952,4464503913093844484121),(953,136353804632183),(954,16644489335),(955,136351656640631),(956,1080977169931051089),(957,4353868498943659786262),(958,1094481374092542086),(959,118209782169742),(960,1135043461982617785),(961,512565815771121345115649622159),(962,113809252540462),(963,824254399387951238),(964,1126000523566309523),(965,4464621029226359283768),(966,13087801473),(967,132504104665261),(968,1139548161054187691),(969,75264635367615904592953473),(970,616566986126464306216317747329),(971,2072814),(972,76473745663681218024767700),(973,12885958758),(974,963850593868234838),(975,819733752497750062),(976,9297816617319285096494),(977,968374536876744838),(978,16913006721),(979,12885958746),(980,1135039611141693582),(981,657604169670852686),(982,968374534997680271),(983,6825826766117115576342),(984,16778911919),(985,12885958762),(986,1139547611231781052),(987,15369437304),(988,139105000005852),(989,626473226892812404245740830872),(990,589328374592813001318297878667),(991,1117010361103884343),(992,9150404798711757217846),(993,9187573042176412975271),(994,873794546454118534),(995,4353949563736952528918),(996,1121496924475826326),(997,7896075762191498395694),(998,869295894830604426),(999,1071970522580246698),(1000,4612231017210728382493),(1001,1126006022064193709),(1002,139105000005820),(1003,1126033512875180210),(1004,137455262802098),(1005,1139548157631676570),(1006,9224466529774008885382),(1007,8781582536372087013514),(1008,128107467563142),(1009,864771402401169472),(1010,78624410157102),(1011,5132063720829920474772775296893122),(1012,10402971738),(1013,96217603424391),(1014,96217603424395),(1015,11745280139),(1016,14430003350),(1017,9224462008031902908555),(1018,9224462011331109109930),(1019,972895730905047175),(1020,105565330866239),(1021,113811198787734),(1022,1116998272918937664),(1023,136351656632416),(1024,1085473625686343855),(1025,1139547611231699122),(1026,133605025570962),(1027,66526963761232),(1028,1139547611231748312),(1029,16913465473),(1030,16644964481),(1031,16644571265),(1032,136351656714294),(1033,133047752777811),(1034,1071952929722843275),(1035,1071952929722908814),(1036,9297942725251046023214),(1037,927847083804196911),(1038,8781587041621317828747),(1039,63228831621216),(1040,16644055142),(1041,137454323122290),(1042,130853696299147),(1043,113811266068619),(1044,3948071662766516789327),(1045,4353949565386219896854),(1046,9150670558927856730280),(1047,4722911454162846187575),(1048,8781519474430888452238),(1049,16242098295),(1050,7600707145441737441328),(1051,16711983288),(1052,12349530259),(1053,4464643538427194843158),(1054,100067235807295),(1055,12885811264),(1056,4722929497701635285054),(1057,16912711773),(1058,131955691233424),(1059,35666521691354353029660697),(1060,1080943082251624495),(1061,562985691710423069),(1062,343046168166437137189731821690282107289734),(1063,76171219038323593962684585),(1064,576514084792033297),(1065,105565331136566),(1066,64987400504012844940984455),(1067,100061598310439),(1068,75565021909392269730070662),(1069,119311374540934),(1070,133053792919666),(1071,6604483882421530288226),(1072,137451370094746),(1073,71938724007329909097709703),(1074,8596759265629327753272),(1075,10201554968),(1076,134156727582867),(1077,6530642832140206915598),(1078,4612217503663067455550),(1079,477900472245689502478828929116),(1080,824256600088952967),(1081,38690238463192243689455676),(1082,4612194984015663169596),(1083,8781587041617827709063),(1084,71937838563622618248953998),(1085,292184981509560804576304766998),(1086,589312355476981717459817447484),(1087,6604465837232668205078),(1088,851250702679785528),(1089,680108420758126662),(1090,9150449851754151936057),(1091,4612208489314705178653),(1092,1071974922707345558),(1093,5071204093573932203134266942660634),(1094,35667111987164711735410735),(1095,75565021909392268320653446),(1096,9298276039463032774791),(1097,1139548160517701813),(1098,1071960626908471438),(1099,1071952929991499918),(1100,292188609947429303470743019567),(1101,376370346302662927150102134806),(1102,1085473625686335657),(1103,1026919683100868776),(1104,1071971074416402571),(1106,36876591452328371157786674),(1107,1139547611231699127),(1108,9335169527061367193780),(1109,684599925757370391),(1110,4722897968105995853886),(1111,1049405239536902200),(1112,75564431460429279741329464),(1113,1139548161054572737),(1114,7600635086198767337519),(1116,1080963973643624487),(1117,118207634554970),(1118,864786796167815192),(1119,1126033512673271955),(1120,563012083009683516),(1121,38690090871222506590363704),(1122,118211594215559),(1123,7600576528956774875223),(1124,114363102478511),(1125,9224466535821323124883),(1126,1085485721589465289),(1128,76167713706561583562055768),(1129,8744306190573187448874),(1130,7158165463547801419914),(1131,9224471048769685364950),(1132,4722884455656503885871),(1133,12885909568),(1134,623997044361407790160098787528),(1135,32342344752912631104413710),(1136,4243233079294842822703),(1137,508942495712141337),(1138,1085468127255675049),(1139,5071218968805922857408191012454552),(1140,1121530463741739208),(1141,4612194985665601798224),(1142,113813011087535),(1143,101716503879814),(1144,824256600021844102),(1145,5071204103247183447985966744797240),(1146,133602945056918),(1147,8892357570357997478059),(1148,1126006021325930650),(1149,1076466425424855194),(1150,873798944500670602),(1151,436896998114123801),(1152,1121502422369714342),(1153,1126033510123364506),(1154,623996740801390950243113902171),(1155,136905573990569),(1156,1121523863249158325),(1157,16107135088),(1158,133605831098551),(1159,76471716211036901963022470),(1160,4612235522460495913022),(1162,4501523518525920698394),(1163,4058720588815631785998),(1164,544971293200973880),(1165,576529478290440221),(1166,8892402629997260972201),(1167,596759038582087010818897346733),(1168,137455396626602),(1169,5111642646223656232253289531670670),(1170,1990894),(1171,1139544862452711644),(1172,932341341543014542),(1173,1071971074416271499),(1174,76171477148607293730848865),(1176,80273610948719),(1177,1071971074416623761),(1178,134156727894199),(1179,1139547061341249709),(1180,16913399937),(1181,1121515068766822581),(1182,71939498815632946306007182),(1183,116010826260627),(1184,1139548159443640499),(1185,963883582840430656),(1186,1135040161366630486),(1187,97318457368710),(1188,3800425643785434161174),(1189,76473745663681218024734920),(1190,1089989317391147143),(1191,9150368735829206351897),(1192,113809789468811),(1193,73449032767664997121982584),(1195,118761685926023),(1196,4353827965996116664345),(1197,7969961829224957935810),(1198,1089975025887764626),(1199,828762948696916136),(1200,139104530342095),(1201,4243215057748501389391),(1202,4612235510914348630090),(1203,72542338402951824741023856),(1204,8781614063215860342918),(1205,100615582801983),(1206,6936795525814429106327),(1207,1121502422369616022),(1208,1139547611231781084),(1209,95664625672247),(1210,121502545150015),(1211,131957033336999),(1212,76171514204273408931692711),(1213,12282282131),(1214,4464621029225755320337),(1215,1089989321216409735),(1216,1125997775122808971),(1218,614076294750996169974489481358),(1219,1094473127419191359),(1220,968369587530244159),(1221,100066833784975),(1222,14497276099),(1223,76473745663674068514472104),(1224,101717040807999),(1225,544971293200973849),(1226,4353895520541424082966),(1227,616566079062971041391935086764),(1228,864759854173741120),(1229,53332488683585),(1230,576514084523606095),(1232,819750799357239312),(1233,4501442453732627988506),(1234,72846562331399274070663338),(1235,828762948696940718),(1236,1126006021997109422),(1238,74960559017599351705911430),(1239,1125997775055700106),(1240,137453114867859),(1241,36876480731318886796550223),(1242,1121530463204548777),(1243,1126033512673747122),(1244,4722897966455654572094),(1245,481939042305957930),(1246,133605160050835),(1248,1121522214183026840),(1249,9335178535360402260172),(1250,137451571396765),(1251,124806851911818),(1252,14564352151),(1253,9224471048769685340372),(1254,76473745659151227567866026),(1255,596759038729620380975490383927),(1256,4722915988552020377655),(1257,810743601982406702),(1258,5050919218972932671962930429788246),(1259,133603012305043),(1260,139104060408001),(1261,16779190479),(1262,932353986262057098),(1263,8781614063769106317451),(1264,6973445756352803037209),(1265,824254399454986286),(1266,1139548161054572701),(1267,71938244396500788295458962),(1268,1094498969097773234),(1269,616564265231199967617458257975),(1270,302092130261716851470801526863),(1271,133055336538247),(1272,1071952929722949774),(1273,481935193277063238),(1274,1139547609419415733),(1275,9335178535360469106861),(1276,51686080289534171809538127),(1277,9335142472474495918250),(1278,616566985757439349450776002744),(1279,118761685926041),(1280,9335079443521531822237),(1281,1076462027915272367),(1282,1085498367919333552),(1283,1139544311555875029),(1284,972895730301067417),(1286,1139544311555596466),(1287,1089970077414260850),(1288,9150161587290858438718),(1289,932346290217803914),(1290,9224218811453136027819),(1291,133602072543379),(1292,133603012305062),(1293,9334903783343110029358),(1294,133055471313042),(1295,9335178535360401997996),(1296,76473782543629427154526380),(1297,62128917282895),(1298,1121502422705299632),(1299,9335178535360469369037),(1300,616566986126356214876518875309),(1301,9187505488733838868674),(1302,702640713217318928),(1303,76473745650139080577949864),(1304,139104932823221),(1305,9224462011330907766954),(1306,1135044011537080521),(1307,9187564044322335940742),(1308,100616455241875),(1309,1135041812513849533),(1310,1121528812863414441),(1311,1121523865061040297),(1312,116009685147786),(1313,1103514961828012178),(1314,119305401016411),(1315,846776247157735571),(1316,131951798304880),(1317,1094475876803133608),(1318,137455061287086),(1320,114907555831900),(1321,517963990832963654),(1322,7895990143215137570841),(1323,65425304387632),(1324,4722929486155488026641),(1325,1139547611030290645),(1327,4612194984015327404061),(1328,7637771797864733827206),(1329,1126003271271637139),(1330,62568626568110098737053750),(1331,1121529362552316105),(1332,113809789468807),(1333,12214820918),(1334,1126015916729122963),(1335,14832705692),(1337,932329795328557102),(1338,6715317473095985897526),(1339,8412584591307564245127),(1340,1116992773347090489),(1341,105565330915391),(1342,71939498950755776856178823),(1343,137451370094762),(1344,7084369478404239851583),(1345,74962255829776474208657425),(1346,75566866831514665104064658),(1347,864791194482761756),(1348,1126033512673779925),(1349,614076294640081489210523516990),(1350,132502896590993),(1351,72846562331414117410455694),(1353,968373985577353270),(1354,119311374639250),(1355,936862534161784971),(1356,4058765631409378418702),(1357,139104060407996),(1358,563013731606028348),(1359,576514084523597841),(1360,1126033510123348138),(1361,100065961099318),(1362,35666890743346460969328665),(1363,128105319817350),(1364,136905506963637),(1365,9224218811452934684827),(1366,869298644146520118),(1368,134706416476306),(1369,7969961822627082592394),(1370,105565330817087),(1371,76167049511170095859761200),(1372,873796744135131270),(1373,4722659250934311739417),(1376,1135012671428460607),(1377,136353267245134),(1378,968356942811578464),(1380,35667554925223303646330918),(1381,9187311815255613735056),(1382,7932933218242961563801),(1383,968389382431228038),(1384,8597124086889448800398),(1385,864791193677455376),(1386,6161743979463571816470),(1387,71938244391981243870298246),(1388,13893132463),(1389,968391031765778567),(1390,1121530463741477031),(1391,564559297937638673671957897362),(1392,118207634554904),(1393,98967590600794),(1394,788223404620783751),(1395,117655193960495),(1397,9261337485629170507942),(1398,71939498793112749145948328),(1399,9335178535358522949788),(1400,76473561196232234054680731),(1402,819708464736944157),(1403,1085497266528452713),(1404,32342344752912631104512026),(1405,1071953480082710663),(1406,118209245298823),(1407,75566645249895102781186218),(1408,75566645249895102781186221),(1410,133055739748507),(1411,1134992874514653275),(1412,4612194984015260295197),(1413,626473226450018471840713294012),(1414,864790096045736000),(1415,833262149740863630),(1416,6457112609409016578111),(1418,9298244511517264707756),(1419,10402971744),(1420,76171551124784806201073842),(1421,118211594363033),(1422,9298280541963953766569),(1423,1085464278964977830),(1425,70375254491224),(1426,968374537145401478),(1427,1071958427885191337),(1428,35667112144808293027143702),(1430,117112015798416),(1431,32342566113845914739662862),(1432,34760196392146287500435482),(1433,139101174431920),(1434,38690090857706758429335614),(1438,121510397894802),(1439,1139547607875846313),(1440,9335151511010368905354),(1441,9335128978718580891786),(1444,436897547668676625),(1447,5050852365374812762992500056113287),(1448,619045284241096699665909751958),(1449,8818512056613516525702),(1450,113262583472192),(1451,9335174027362191507637),(1452,8966086007002491936902),(1453,73147982048515389874880712),(1454,13825335386),(1455,12214788186),(1456,9187505488733570433170),(1457,1085495067505451184),(1458,1121502422369697965),(1459,74959009283906837427200087),(1460,1121523865061171383),(1461,436899197540098077),(1462,37783433363963737209815095),(1465,136353804386393),(1466,32342566113845914806902847),(1468,1134975281925840971),(1469,7896134288640320413774),(1470,9224466529774008942726),(1471,8597155634079757615298),(1472,117657945587801),(1474,1139516820946280621),(1475,1071953480082833547),(1476,1071984816164249742),(1477,589324445620770210726877937798),(1479,113261912449102),(1480,71938982405888517386354822),(1481,4612235521359776063548),(1482,1121514518809747640),(1483,292188609947429303471884066854),(1484,463924642387058726),(1486,3948013104425213616154),(1487,12214788202),(1488,6457112607209724887118),(1489,75565021909387870274248838),(1490,963875885588070463),(1491,84122774093878),(1492,517963990832963606),(1493,968374537145409671),(1494,4501523517975896342554),(1495,4501419935184466886730),(1496,131953610121328),(1497,819734305005428752),(1498,16779190447),(1501,576514084792131672),(1502,113812742463626),(1505,74960522106096258035064984),(1506,128106460790951),(1507,869294791224598582),(1508,563003285641355293),(1510,136355548946544),(1511,869298094457921712),(1513,1080977166776877137),(1514,7895638857495125418006),(1515,103916131229846),(1516,132507124932784),(1517,4353895520541424107599),(1518,1135020364117237831),(1519,101167351849095),(1520,133602945056915),(1521,7896138804887351804038),(1522,1126033511868154002),(1523,1135007169977966695),(1524,31133418919791602168225814),(1525,8412544060560386654376),(1527,1080970025589153966),(1528,7158165463547801387146),(1529,71938244428025984411877514),(1530,936862533691826311),(1531,1121523862846480534),(1532,71939498851661743459262606),(1533,828762948696924295),(1534,1116991675178483841),(1537,1089988764011003926),(1538,7342335619424651501590),(1539,118209782366271),(1540,137455330025682),(1541,4464634536725028732953),(1542,9334921797192467710102),(1543,16980517039),(1544,71939498851666691194478760),(1545,1121528811319910573),(1546,968375087236792473),(1547,4612231017210325729309),(1548,133603280740522),(1549,136353267327054),(1550,9335178533709792256157),(1551,819740902075195420),(1552,76473782579687914745594029),(1553,36573806464478319221088278),(1554,1094475876803158190),(1555,76171477310752275358351477),(1557,124806650757288),(1558,1026921332368310440),(1559,9335174031210079256727),(1560,8412526040113757872262),(1561,106115221545133),(1562,36876591447820373215297586),(1564,589328374592853538113527865511),(1565,1126033511868154011),(1566,1121502422705234089),(1568,563012082338488349),(1569,9187564034977762304174),(1570,824258249020907674),(1572,4612122915424226746393),(1573,133603012305031),(1574,4612235521361185693788),(1575,139104597409980),(1576,626473226892803381103231918235),(1578,36876480744838482845556778),(1580,1139544862250991788),(1581,626472622319213125289305907372),(1582,5608355196092136824888),(1583,1135041810500346035),(1585,846777897297723539),(1586,75566829870458227140133018),(1588,869295895166189739),(1589,76171514204269011489185972),(1590,9187568552321285021865),(1592,9298280542513306992820),(1593,139100369076378),(1594,100615448510488),(1595,134156727468179),(1596,98967590600810),(1597,1026919682631098536),(1598,68915745411550324989280394),(1599,927840490828922958),(1600,927841584031326247),(1601,909359),(1602,8006841801074392891543),(1603,139101174382762),(1604,13825212491),(1605,139104932995265),(1606,75566829717328141818609798),(1607,9335079428127026675880),(1609,139104597409985),(1610,7711657867097484165263),(1611,4243188036150669795353),(1614,98967590600800),(1615,98967590600806),(1616,576527830432464958),(1617,65289927305004256930644102),(1618,139104530219189),(1619,299617156619161784526542594073),(1620,7158165463547801428106),(1621,16711983320),(1622,13825335343),(1623,8781523978580808564911),(1624,8781442908838773768327),(1625,117655999504470),(1626,619041959473587693920263184554),(1629,9224466535821390307475),(1630,529896674458371435459724976214),(1631,4612194984015662907421),(1632,8892294512816187367510),(1633,113811197747223),(1634,8781582524275915833486),(1635,9224466535823403532434),(1636,117660696887324),(1637,1121529912375124149),(1638,14362206294),(1639,1085473625216540847),(1640,436884902144081968),(1641,121510196510876),(1643,117660630130774),(1644,1139547611231649980),(1645,1139548160517415093),(1646,136355683942519),(1651,2064507),(1652,1135041811104325811),(1655,806210858115325990),(1656,76171219038349432485961899),(1659,76171550872548589230588058),(1663,616563056305785725889457619113),(1664,932341341542989959),(1665,12214788183),(1666,9187577548526832779416),(1667,75264192524147749270519960),(1668,1071952930192629902),(1669,8781474434036165386382),(1670,16980418748),(1671,76473782584192063122358484),(1672,1982587),(1674,576514084724998173),(1676,8255176795),(1677,133054732394574),(1680,13825433678),(1682,1139548160853246125),(1683,4243233078744013488178),(1684,7600923328665922953231),(1685,105564793995327),(1686,7084333430913241235519),(1687,8929151968862079213614),(1690,9298239962829606625341),(1693,9187564022332707422376),(1696,1103507265045233832),(1698,9187564034427402395801),(1699,76171514087164425457295539),(1701,138554572234864),(1702,1126033510123348122),(1703,14362787959),(1704,5132068675007855468545188197531832),(1705,873790147333865606),(1706,1080962878159519856),(1707,36876591447815424607707186),(1708,9298244511517264814256),(1712,1121529913448792245),(1714,302093037140544497380322107442),(1718,1026919682966642856),(1719,1049464069583937707),(1720,12214788211),(1722,9335178534260957520045),(1723,869262905857409130),(1726,1094475325906215047),(1727,16644006008),(1728,1007718),(1729,9224466535821725835442),(1732,1080963428250927248),(1733,7986897002),(1734,8389615718),(1736,1139538811782889641),(1737,1139543209829400749),(1738,1117024661198004336),(1739,100065759649816),(1740,9150512885652569923662),(1742,1139547609419407541),(1744,9298086840441269624910),(1747,9298122867041077305433),(1748,100067236323391),(1751,684603224963620951),(1752,137451571331229),(1755,133053792837696),(1758,626472924476808980763803721880),(1761,7933045820878902190230),(1762,4612194984015662809105),(1763,4612194984015662800913),(1764,563012082338586703),(1766,16644980855),(1767,8929151952371149709393),(1770,1117025764601946224),(1771,131949382230128),(1772,133057014063216),(1773,133054732361806),(1774,9150553451042148909206),(1777,7121289990349184712878),(1779,8855504605810728960144),(1780,616568195125877223662843969680),(1781,109413085282471),(1783,8855401009271242760281),(1784,7895909108658951888924),(1788,76171219011314642461261996),(1791,9150512881256066572303),(1792,76473708765688919074701489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1312451c1a10069 0x276c2c448b78a62 0x1b12467c7a50a66 0x244e46786810b16) (w 0x1a2637c858b0d11 0x1e562c48795101d 0x258c42e84d911ad 0x203c1e587a50f4e)) (q (w 0x119c5158cd71226 0x14cc2da879511af 0x162440787a50f36 0x1d4a3cac78d0ec2) (w 0x115a3a9c80f136a 0x115e216855d0ab2 0x1e6c3d989130f4e 0x203c3d284d910ba))) (q (q (w 0x128c2508752925f 0x1e4c25a44a38b12 0x235c3a9c589101e 0x203c3d2892f0946) (w 0x16d42ba878d0ec2 0x1e4e2c487950f36 0x203c25a850f0ea5 0x1d4e3c9845f0b12)) (q (w 0x14c694858b0b89 0x156c2ac885e91af 0x269c2cf8852925f 0x123c01a855d125e) (w 0x144c26881a30ac2 0x128c26c885d085a 0x1e6c40787a50ea6 0x24be2c487950f66)))) (q (q (q (w 0x154515834119ad 0x10cc0af8325064e 0x12ec167807f03be 0x14dc2ad85590972) (w 0x244c24a878d0ec2 0x1e6c42e842d0d12 0x158401a815d021e 0x27ec2ff814310a6)) (q (w 0x134426c892f02b6 0x13942c4848f0f66 0x1e543c987530946 0x235a02ac7a5101e) (w 0x269a03fc913119e 0x2174216805510be 0x128c26884d90a26 0x123c3cd87b30ea6))) (q (q (w 0x1e942ad85590f2a 0x1e9a02ac589101e 0xd64489855d1532 0x1e6a087c0550f66) (w 0x335c48983cb12c6 0x22dc42e87a707ba 0x1e341b883990746 0x203c3b0858900aa)) (q (w 0x1fc0a1c5b50f4a 0x2d5c2ff407f821e 0x1e9425581bb0382 0xcfa087c589101e) (w 0x123c2ae819d009e 0x10b43d3831b13f2 0x21743cd810f0f66 0x2cb41bb894b0666))))) (q (q (q (q (w 0xc3c03f80350286 0x244c02a835907d2 0x203c2c487610f1a 0x1e942b0855d0ab2) (w 0x29e44424055919e 0x50e1c183b480ff 0x1e6a0aec053067d 0x156c2f4885310f6)) (q (w 0x2ec0efc58b0ac2 0x1544ff83c50136 0x16242b08bb5006a 0xc9e1c1837f19ae) (w 0x156c34788990d19 0xbc42b080350aba 0x19841ccc0550786 0xc9c34183c50176))) (q (q (w 0xdfc2c48055176a 0xc9e3d285330706 0xe621f4c98d12b5 0x214c1e2809b03be) (w 0x2ed42b0803500aa 0x1541e280bb13fe 0x14c426c8c0883bf 0x10ce3d2885d0733)) (q (w 0x1e9c1bf8327101e 0x15145da89ae864f 0xe4c005808f0a2e 0x154404839b160a) (w 0xe4a251c7a5101e 0x123c2a784e31362 0x203c02a88090aea 0x75a25cc4a30f4a)))) (q (q (q (w 0x1554271817306e2 0x14cc3d280550a9e 0x12e425684af021e 0x203c2c487a50946) (w 0xe3a087c78d0ec2 0x14cc3d241d796b6 0x128e27181d6871f 0x25c4251838f0a9d)) (q (w 0x112402a88cf0f4a 0x12e64078589021e 0x343a2a2c53103ad 0x15140eb805d0b6a) (w 0x43c22484b90736 0x162402a88cf0f4a 0xe6c518410f901e 0x112422582ef0bfe))) (q (q (w 0x1e343b085890f4a 0x115c42e41d7901e 0x1e9440780551012 0x119c3d981d70f36) (w 0x1e94087845f08d2 0x10fa087c7a70b12 0x17fc17a817315ee 0x77c2aa889319ae)) (q (w 0x1ecc21687a50aba 0x203c08784330f36 0x20a466b41d78b12 0x15d4256844516fe) (w 0x1e3402a88cf03ae 0x10cc3cd87b3085a 0x75e2c4880f021e 0x77e0ef863d19ad)))))) (q (q (q (q (q (w 0x1e9c0eb8359071e 0x43c21987b30f36 0x1e9a0ebc589101e 0x10cc3d9879b03be) (w 0x77e2c4880f021e 0x77c1ac8a3f0969 0x1540eb844b071e 0xc6c2158589101e)) (q (w 0x1e9c19385590f66 0x117c4f687b280ab 0x43c219879b00aa 0x15742ac880f0f4e) (w 0x38c08e40559226 0x75e2468796821f 0x32820efcc831941 0x13fc65043278a56))) (q (q (w 0x10ce3ab8034871f 0x10fe32482b11941 0x14cc22bc29d13ed 0x12e651e8d9d18fe) (w 0x2c022a2c7450b7d 0x10fc2a7c48f0376 0x13646ed83cd053a 0x28f46ce8c7f0972)) (q (w 0x12e426c8d1b0d36 0x14cc0eb80550d02 0x148c1e68ca0887f 0x239c22b825a8973) (w 0xabc25c859909b2 0x10fc3338b8f0d02 0x328212dc05503ae 0x199c5c78681055e)))) (q (q (q (w 0xf3402a81d7087e 0x96c68d443f83ae 0x96e0eb843f0b6a 0x1b9a21fc57b1941) (w 0x14d448144b98936 0x162e1fc8b228b13 0x24220fcc06f03f1 0x238c2f245bf8406)) (q (w 0x1a261b284248bff 0x58414881b715fd 0x1d861288d608ea7 0x1e3614782910c55) (w 0x10fa3c9c1070b81 0x136462c47958a4e 0x1e966a78ca08f37 0x1b523d3c4d10a15))) (q (q (w 0xa1c20847b3915a 0x203e04683908823 0x20a66a78ba51941 0x214e0ce898b0335) (w 0x217636a88ad0dbd 0x161c42fc3ff0849 0x40c2e083650daa 0x19a42ff80fd0c0e)) (q (w 0xffc66445ff8c96 0x1e4c1b28587084a 0x17fe2ff86830daa 0x1b5a1f3c3e70b31) (w 0x23c0fa45ff8bfe 0x21ee30c87a48f27 0x353c36e847b10b9 0x22165d2805510bb))))) (q (q (q (q (w 0x1b7c29584790f49 0x224e2c386d68f4b 0x139437287bf1815 0x17942998a1f09a2) (w 0x18ac25c86d7020a 0x68c0de87cb036e 0xd9436f817d092a 0x12e636b81070b82)) (q (w 0x1efe44984050d11 0x1eec3e5c4d11815 0x1b9c4ea85330dca 0x1254163822b0f7e) (w 0x4142f281010c0e 0x12e436b81070b82 0x1efe33485ff096e 0x226614a8cbd0dcd))) (q (q (w 0x224c3d286d70f7e 0x1b523d2c6df110a 0x124406b86c115f2 0x1b9461e857718ca) (w 0x2264163822b0c72 0x41430385e50dae 0x1b6c33484b90202 0x1b8c36e85350dbe)) (q (w 0x22143d2885d0bfe 0x11e43ca44b98b0e 0x12e625c86d68bff 0x8041fd8c3d18f5) (w 0x2baa3cac161143e 0x139450f47a58aea 0x248462747bf824e 0x1b8242ec5330532)))) (q (q (q (w 0x3282442c4b9181e 0x32d458a4893999a 0x2ef244cc48f095e 0x13b6038819f09da) (w 0x123c0b088651629 0x21960e286e70af2 0x214c4d281211629 0x1b5a456c1c5091e)) (q (w 0xa1c14986070fa2 0x22b4432822b058e 0x12e43708d4f038a 0x333441442938dce) (w 0x1b8c14986e70af2 0x214a149c885128a 0x2e944494579963a 0x25143e8cd4f00aa))) (q (q (w 0x1e341634829910a 0x1b6c0b08b1d132e 0x1e3645681c5091e 0x1b8414986e51052) (w 0x1b82149c8850972 0x1b943e884b90f1a 0x251414986e709a6 0x2462149c6e3110a)) (q (w 0xa4c43d44d38462 0x32cc149864b15ce 0x121465042938dc6 0x1f462be86d68f1b) (w 0x322c37285830dad 0x12e437087d10dce 0x1cfa149c29300aa 0x55412a8c8b091e))))))) (q (q (q (q (q (q (w 0x55614a81d1058e 0x121436b85830f65 0x1b7c0aa86190c96 0x322c3728d4f0c56) (w 0x1b020aac4b90dc2 0x160c416848d10a2 0x42c1fc85c10dae 0x72c6c9826513b2)) (q (w 0x322c372812108d2 0x2cf2085c4b90dc2 0x95645984c910d2 0x42c0aa81eb09c2) (w 0x42e1498535052a 0x12e437084650525 0x1b7c24287b282ab 0x42c02a8ba50c96))) (q (q (w 0xa02085c1551a9e 0x22fc1c842939556 0x119629a8281099e 0x1e3225cc39b101d) (w 0x353c36f873f8a4e 0x42e08586e70fa2 0x167a3d9c3051451 0x360c149459f8912)) (q (w 0x7ac09385350b6a 0x19a4159810a8fa3 0x123c67888988217 0x42c0aa864a901f) (w 0xa6c14b8aec8217 0x20a64c882c682ab 0x246a416c8510cd9 0x322c33e48658afa)))) (q (q (q (w 0x21ee24d867c90d3 0x3282442c4010835 0x106c33a4893890e 0xa2c14685909133) (w 0x1ad452488588517 0x3552146c1390a66 0x4cc1468299053a 0x22b63b68ca0851b)) (q (w 0x30b46aa82030449 0x2922467c1330e1a 0x376445648d78272 0x2cbc37844998932) (w 0x1fec370804f0d9a 0x1c8424c852501f6 0x5bc02a88d7070e 0xa3438c88cf0522))) (q (q (w 0x9f410c8966851b 0x1266146813902c2 0x30b413e819101f5 0xa34099870d0932) (w 0x89c146c1391492 0xc9e19387208933 0x66c59381731aa9 0x30d439048cf8406)) (q (w 0x15ac2b381dd0e32 0x149437086f10706 0x8a414688f50e52 0x1ac49e4719851a) (w 0x239e406803091af 0x235a481c28d12de 0x1c3424c81e3051a 0x235e3f781ed0b36))))) (q (q (q (q (w 0x375446b8477064d 0x1c6414688f50e52 0x3282193c90300aa 0x1c84214852b1bb2) (w 0x15438c88f50e52 0x35540b08d011206 0x78c24c83270496 0xa343f781ed0b36)) (q (w 0x2602146c28d0452 0x2c405b859b1492 0x15d44124327851a 0x2c405b83270b36) (w 0x86c6aa814f051a 0x1640ed4499851a 0x1660b38b870342 0x9f238cc0b10519))) (q (q (w 0x1c6408f81670072 0xa3410d86b5003a 0x15d453f40398406 0x166091816700b2) (w 0x29fc08fc5750341 0x8f401c805911fa 0xa3410e86b50932 0x233c07c827c8073)) (q (w 0x8743868575127a 0x584093828d0436 0xa3410d83270072 0xf4c0a186f08073) (w 0x29c05d85f10dc2 0x1ca4146872b0136 0x16619381ef1baa 0x68410f8a4904f9)))) (q (q (q (w 0x166c032828d073e 0xa341cf803918c6 0xe435a8cae81f3 0xa5c60b86128287) (w 0x4cc0a181731aaa 0x3e4143826d0446 0x14d439687290de2 0xe402c85750a66)) (q (w 0x29040c440598e56 0x50e0b38a1901f3 0x16414bc16711f9 0x32a202cc28d0d6a) (w 0xc9e01c828d0d6a 0x4744bc820b15b9 0x1c3410f813304fa 0xe1c02c8039051a))) (q (q (w 0xc9c0b380031492 0xe7e5d486f0823b 0x35540a8851f0796 0x78c2ba828302e6) (w 0x47411181a10332 0x19437083870e52 0xa3404d80bb1492 0x59c00180590072)) (q (w 0xf4c4ac4039864e 0x24ac01f8ad080b3 0x59c2d3411d80e2 0x284c001811d0efe) (w 0x47609180710482 0xc4508aa7151d 0x2cc40b428d80e2 0x67c25586170fc2)))))) (q (q (q (q (q (w 0x1c456c8aa70226 0x2f1440b4327851a 0x1266038861717ea 0x12ac0cf8bc50fbd) (w 0xa34193849906ce 0x2f1430b428d80e2 0x47414681a115a2 0x6a146c12300e2)) (q (w 0xf3c591432789f2 0x2160428a628933 0x2712255c29f1b61 0xa7413f4613853e) (w 0x1f7e1e584168e33 0x114417283131a8d 0x233e0f181ef18e2 0x2c7c46bc1bb113d))) (q (q (w 0x682472c1e311ca 0x34ea481c57704ee 0x13ec1b1490998da 0x16542d7842d0d46) (w 0xd8e0f785971a22 0x244e20f81ed022a 0x1b0248cc7431941 0x1b3c36586c91aca)) (q (w 0x24ae4198d110d86 0x341240fc81f0df9 0x13ec00d492f99d2 0x25561958356928b) (w 0x256656f8c690331 0x244a4adc2f51055 0x59c4724913816e 0x1bcc45286ee92cf)))) (q (q (q (w 0x33a41d58c5e914b 0x24bc1d280f08757 0x2ec14d804907d6 0x112448980e3014e) (w 0x7bc638844b113e 0x3c60f1821b106e 0x1e4497c36f063d 0x3dc086804503a6)) (q (w 0x29c18b80e305d2 0xc10f89671212 0x112c44f891302ca 0x86c0f1883718e2) (w 0x19324b7c0f103de 0x260632d864b1752 0x3284158c2b100c5 0x4324c5c9811307))) (q (q (w 0x3c41f5896f008e 0x259c4848449014e 0x227c48980bb043e 0x78c41b8c710896) (w 0x2952078c1ef0436 0x112645e8d2b0562 0x24243ad496f9942 0x20dc489821f12ce)) (q (w 0xeaa3adc21b03de 0x112024c29b0092 0x15c0238079125e 0x29c18b80e303a6) (w 0x78c44f81650006 0x317c17480490eb6 0x112c44f80f10a36 0x20dc0f181ef18e2))))) (q (q (q (q (w 0x11e48980e30436 0x12602a8d111315 0x34444c08c831305 0x28f402a83cb1066) (w 0x2ec023810f1916 0x26c0f7883712ce 0x11e489821f0436 0x344402bc0551305)) (q (w 0x161c1cf86e080f3 0x1e460180370692 0x20cc023876d0136 0x3c605d83cb03de) (w 0x74e03384911029 0x1e218bc939006d 0x211451d40799066 0x1e40838b33058e))) (q (q (w 0x1e6188845102a2 0x300c02b8497062d 0x19c03c83510086 0x20cc023876d01c6) (w 0x3c428f87e10a36 0x87c0e98d111302 0xc10d81ef0136 0x43a03cc0bb1226)) (q (w 0x1cd42b240f19b22 0xdc3808707065a 0x2da441b80f11272 0x244c0e9821b020e) (w 0x3c6023876d043e 0x15a18bcdef0e01 0x11c3b68d1101e2 0xf2c0f780bb1066)))) (q (q (q (w 0xf4432740f180f2 0x1e407885d90c96 0x244c0e980a70176 0x43c4674079843e) (w 0x3c648980470436 0xb1c4ac826d1499 0x78c0f6876901ee 0x11c007821f0436)) (q (w 0x3c60f7891301e2 0x1e5c14a8ba30925 0x11c00780f10a66 0x3c6489800301c6) (w 0x25bc41984290091 0x1542148d111066 0x3c405380bb0136 0x1260f7804700f2))) (q (q (w 0x6fc63884ab0219 0x21640b9889f02a2 0x1940d081990aea 0x7bc078804902ce) (w 0xc10f821b03c6 0x244c07180a7001e 0xfac28e404980f2 0xb9c21e82ed0872)) (q (w 0x29c05d821b0092 0x1f1c5d486c28093 0x12f41c188a480f3 0x112415440f19a22) (w 0x192c01a864f073f 0x6640a888ce8757 0x78c0f78c7100ca 0x59c023821f0436)))))))) (q (q (q (q (q (q (q (w 0x2ac428d40479226 0xd843804451943a 0x112c63844ab8ef2 0xdcc113451d8496) (w 0x7bc44f824b0a3a 0x17ea28ec04903c6 0x25141cb45659662 0x1c0c37486d70916)) (q (w 0x1124591448b8d8a 0x1f1e0e28bd88eb7 0x2faa19bc3370d89 0x1f8628282470f6e) (w 0x349a25dc81f0975 0x211637288158706 0x229660d8c8b0845 0x24fc3c083b109b9))) (q (q (w 0x331c4db843d0112 0x7bc29a8935121a 0x5244308c7a89bb 0x59c45d87fa8f03) (w 0x1c417e84d70fd2 0x42c1e88aa490c3 0x41437485e710c2 0xabc031820f0ad6)) (q (w 0x2982430c8ed05e2 0x217c6f848bb804a 0x2b5c059810b0ef6 0x158404d80251176) (w 0x12440388ad90ad6 0x83c082810105e2 0x109242fc2af00c6 0x18941a985551086)))) (q (q (q (w 0x67c137827b038a 0x38456b80270342 0x158442f80fb0fde 0x23b4038849115b2) (w 0x41c43088c906b2 0x217e15780630202 0xd4c3808555156d 0x68c0e286250dfe)) (q (w 0x6840cf826f04f6 0x1c42b08b17004e 0x23241ac88ed0922 0x265c163427b820e) (w 0xd4e0ce8c1102c2 0x15dc29a882b0e05 0x22ec56b80b30216 0x9ec3fd809b004a))) (q (q (w 0x23b4178886110be 0xabc031820f0ad6 0x9ee248807115b2 0x1c0c42184190dd1) (w 0xb0c5fc875518e6 0x21c37d81010922 0x116a043c07101e6 0xd145e284b3065a)) (q (w 0x1bfc18c856f0ace 0x6740ad819f041e 0x21c5de80710922 0x2cc00583190216) (w 0x21e1578063041e 0x21c29982951745 0x2b641578063000a 0xc1c1be408781e6))))) (q (q (q (q (w 0xc7454b8535038a 0x2b5c05f8ba3104a 0xc1e248807115b2 0x1c4183800310c5) (w 0x3cc08281070922 0x209c57d811a860f 0x21c18382c31822 0x83c2488ad90df6)) (q (w 0x2e82043c2af00c6 0x1c40cf882715f6 0xb0c183432d8922 0x312437b4307865a) (w 0x18521a2c6090bce 0x10642f987311892 0x2142998843068a 0x18c08281010eaa))) (q (q (w 0x2cc08580f3055e 0x9c43d84345841e 0xc1c1a282c3033a 0xc642488071010e) (w 0x21e1578063041e 0x2b5a138c4190e05 0x3ec3f780e103f2 0x12440388ad9010e)) (q (w 0x126c369408784f6 0x9ec29987be84f7 0x6f40db82c318fe 0x9ee36586cd0346) (w 0x319425c85b5116d 0x2cfc0398cd909b2 0x14cc599829507ea 0xc1e1578063041e)))) (q (q (q (w 0x9ec1838da10849 0x1de408086c70ac2 0xabc03186c5020e 0x9ec6cc840684f7) (w 0x1b1408385610ef2 0x9ee1578063020a 0xa54183c91b0da5 0x158418343458ac2)) (q (w 0x142c2688aee860f 0x14cc45784b3165a 0x366411a8345060e 0x1814083856b0da2) (w 0x4142f186c50202 0x123c1578063038a 0xaa4361430784f6 0x42c5bd86cf013e))) (q (q (w 0x200431380730eaa 0xd4c608806b01ea 0x1b1c1838c8b163a 0x83c08285e30d8a) (w 0xabc03181c5104a 0x21e043827b091e 0x12cc22583ad0cb9 0x17642b08a510bd6)) (q (w 0x18c10782b31b52 0x17ec4148405055e 0xacc107864f0202 0x274a13dc2af00c6) (w 0xb0c0e8829303d6 0x8ea183c5350396 0x193c08085fb1b52 0x197c1578063041e)))))) (q (q (q (q (q (w 0x18d42d4423b8566 0x147c49d8619088a 0x10b45e483cb07a2 0xc1c4e9865b0caa) (w 0x9ec0e582c503a2 0x8ec32e85a1091a 0x36a42ec856f0cbe 0x83c32781010bf6)) (q (w 0x192432b82af00c6 0x35bc519423b8566 0xb1c2cc89f50a3e 0xf6c30c865d00e6) (w 0x176432983cb07a2 0xa54299864f1b52 0xd16204865884f7 0x23dc700437d9916))) (q (q (w 0xeb614a85331466 0x49c149858b1281 0x194c2b0837d075a 0x14cc32781070b6e) (w 0xa5403982c704f6 0xdf4183834486fb 0x41c2db8073058e 0xd1613d82950c9e)) (q (w 0x14cc18387cb0949 0x26445994307852a 0x36a42ec8235060e 0xacc15780630c9e) (w 0x25d466c4307841e 0xa5432783070cba 0x83c157806304f6 0xaa441e43078566)))) (q (q (q (w 0x42c04f83070cb6 0x193c11d827b068a 0x18c0438da90bb2 0x21e10782af0566) (w 0x251c013850d0aa9 0x303411380fb02ee 0x7b402484e30f0a 0x322c51289a7094a)) (q (w 0xc414a8101048e 0x159211dc5330ac2 0x29ca13dc0d701b6 0xc1e14081ed0436) (w 0x192c183827b0c99 0x9ec325430780e6 0x1934696854304f7 0x192411d80e301c2))) (q (q (w 0x2dc0248050868b 0xa040f6878501f6 0x14cc2b08307068a 0xd32183c6490cb6) (w 0x1e121a2c3ab0136 0xd3605380fb12d6 0x90c4a6817b0229 0x26240398c070efe)) (q (w 0x196c323834d068a 0x193414f823b00c6 0x1934603827a82f7 0x1924183817b04d6) (w 0x20120bdc64f0cb6 0x301c29985b51196 0x2f920bdc17b03de 0x192a11dc1ef180e))))) (q (q (q (q (w 0x10042b3897f122a 0x17ec11d865b0cbe 0x38c4f1861d01b6 0x190406b80e10c9a) (w 0x8a401389548477 0x1e1411d857504f2 0x38c07089e30c3a 0x1e1c3c2423b8c82)) (q (w 0x197213dc0fb00da 0x31c414386590a76 0x4840a6827d162a 0x4f4477821f0246) (w 0x196c2ba865f128e 0xeaa183c6570a6a 0x196c13e82230582 0x29c04d864d0a6a))) (q (q (w 0x2ec2c78043060e 0x278c05887850aea 0x2ea2183c27b016e 0x17641838049129e) (w 0x26c05d80a70c96 0x193429a865b04f6 0x19341cf8d2a84f7 0x190405d864b0136)) (q (w 0xc1c402865a860f 0xc1e32080b10176 0x34ac1d882b50cb9 0x2f5c142816f0022) (w 0x1b43c2888f03da 0x1584183895101f6 0x190413d86470ca6 0xc1e4ed85a08023)))) (q (q (q (w 0x3ec036884d0f09 0x4407e80a712a2 0x5ec11d827b060e 0x21c32086490c8e) (w 0x5ee08282b08023 0x1c0c40f8d570dad 0x2c5c0f7897f0dd2 0x159c11281dd0d8a)) (q (w 0x158401882470ad6 0x1374638423b81e6 0xa3c64e85b5029a 0xc412382950522) (w 0x1241118de30ac2 0x158401882470176 0x2f7c0f687aa84f7 0x8ec13d80fb044a))) (q (q (w 0xdc2b08031048e 0x21ea11dc2b10ac2 0x34c33b8497178e 0x19d416381a3034e) (w 0x210c43a867684f7 0x2ab414a85490cfa 0x7cc0f4827b050e 0x19d400581010cda)) (q (w 0x1524460867683d3 0x17f42028287155a 0xb1a183c66d0202 0x14d4183827d01a6) (w 0x7a419e89af0cfa 0x264433a800b0562 0x9ec0698a4683d3 0x19e213dc00b058e))))))) (q (q (q (q (q (q (w 0x5a42028873142e 0xa1c14a82910cfa 0x2c0f4867b04f6 0x17f433685670ac2) (w 0x8ec04389910202 0x17f20f4c0110562 0x9ee3368101197e 0x19ec29a88730cf1)) (q (w 0x8142468b1d13b6 0xa5433e840504f6 0x15841438aad0586 0x4042fe866d0ace) (w 0x19da13dc6750562 0x14cc183c9db0ae2 0x15c4336433d8b72 0x9f21a2c1070b72))) (q (q (w 0xd6428d88a10402 0x246c21283cb0f82 0x69c57a89510ac2 0x19f41a28205091a) (w 0x41c13d82c7067a 0x17f43108af51322 0x7a4158866d0202 0x21c008823b0cce)) (q (w 0x19ac1548678834f 0xb1c06982830a6a 0x2e433483d104f6 0xc03680fb0136) (w 0x5ec2ed8991034e 0x21c158866d0cce 0x19a20bdc0110476 0x14d453e86791662)))) (q (q (q (w 0x16e418386710aea 0x4042fe83ff020e 0x3cc33582b10cda 0x5ec06b8aa301ea) (w 0x21c008823b0cce 0xaa466189a28023 0x5ee2b383d10706 0x2a8c3fd80b314c9)) (q (w 0x19c40bd810b0ec6 0x14d433c817d0f3e 0x19ac299867d07fa 0x199c00884910aee) (w 0x7e4551417b810e 0x76a0d3c7fb0fde 0x29820edc27d112a 0x5ec2ed8ba7014a))) (q (q (w 0x199c0d3817d0f3e 0x21c33680870022 0x225c10f81da810f 0xcb4071816703a6) (w 0x2c24880710fde 0x31c40288c9c82f7 0x43414280df0a66 0xe1c2d3821f043a)) (q (w 0x74c0bd81bb112e 0x1584071882502ce 0x2fcc05380bb016e 0x1c456c8491010e) (w 0xe8c3b240df8022 0x2fea0bdc51910b6 0x4e4680801904ea 0x38406d8ad7021a))))) (q (q (q (q (w 0x21c06f87fb0fde 0x44248807115b2 0x124408e8bf681bf 0x4740bd8074834f) (w 0x20dc248807115b2 0xc41238a130006 0x284c3de81a70176 0x20c40188247106e)) (q (w 0x1c4043856101be 0x25a206fc0110922 0x1445ea411d8922 0xbc442d851f16e6) (w 0x169c03b821d0c2e 0x163c02187cf0342 0x2ec0538bf3023a 0x2b642b0809b016e))) (q (q (w 0x2c4203bc49100e2 0x1c4114811d8272 0x1fec08e81a104ea 0x37c03b80710922) (w 0x21e203bc0870022 0x1a6c0708ad70272 0x3ec03b8011010e 0x1b3422084ae81bf)) (q (w 0x1b4c36181791612 0x10b4302806318fe 0x55460882030a66 0xe1c13e82850d9e) (w 0x4bc099818d0322 0x21c363856f0ad6 0x8a403b80110d96 0x3840f688390d92)))) (q (q (q (w 0x1ac313808700ee 0x37e008807701be 0x1ac0cb8a390c4d 0x8a40ee892a823b) (w 0x384313813911ea 0x149406f811d01f6 0x1fbc03b80870022 0xf4c03c40df8022)) (q (w 0x15d414280490da2 0x1494360856b0342 0x1b3c05385e30136 0x1f940b380e3070e) (w 0x37c05b80b10c4e 0x1dc008817d010e 0xf4c28d86d080f3 0x31fc1058ba90796))) (q (q (w 0x9f42ba88950d86 0x4cc10f821d050a 0x59c1c386cf00f2 0x189c2f187e501c6) (w 0x26c05b80b1014e 0x1dc29286c101be 0x46008817d010e 0x30b203bc4910f2d)) (q (w 0x89c1128c330266 0x21e0088ca080f3 0x37e16982d506ad 0x129208ec4ff0dad) (w 0x28920bdc53109b2 0x31fa0d3c2a50392 0x76e1238b85145e 0x1d84480831312ed)))))) (q (q (q (q (q (w 0xc20f3c1e71996 0x160c2e841e99016 0x3dc11241f98b8a 0x9ee29989a88477) (w 0x161c0188c3d03b5 0xa5401c80770d8a 0x134429584ba80ef 0x1294193870303ba)) (q (w 0x30944d386fd0dfe 0xc401b8247144a 0x1dc01a8533052a 0x354426641db8022) (w 0x5dc26d8bdf13b2 0x30340a38deb027a 0xb4e4d38049044e 0x15dc68686a70d8a))) (q (q (w 0xa5451282470a66 0x1b3435a82d285ab 0x91c51282d50b0e 0x15dc03b81db101a) (w 0x1de29982951a1a 0x378c6128769119d 0x4720edc247144a 0x1d4486843f077a)) (q (w 0xec4111814d12f2 0x76c1488c9d0a3a 0x20dc4d486fd0b6a 0x1c0423f81e9048e) (w 0xdc38386ff0a4e 0x31aa03ac939006a 0xa3c64e8223029a 0x7a4123829104da)))) (q (q (q (w 0xdc03a81db0a6a 0x7a449c8011006a 0x3cc13e407580ee 0x30c41478bcf030e) (w 0x147411181330272 0x20dc03a8c3300f2 0x1d603b81e9048e 0x240403bc049044d)) (q (w 0x22941c74079848e 0x1b241de85270d82 0x16d4369890d0d96 0x8940088477091a) (w 0x1f0c41b8c8b0a3a 0x91c03a8c1300f2 0x20044d3411d924a 0x31b4618828f179e))) (q (q (w 0x304c28e8023023a 0x91c41b8c8b00f2 0x20043e6411d80ea 0xa0463d803f047a) (w 0x22746868c2d190e 0x7a429982951aea 0x306a0c3c11d00ea 0x61c29a803113b6)) (q (w 0x119203ac075023a 0xa742348a9b00ba 0x4760f78535136e 0x35b425a83710a89) (w 0xd402a8c1902e2 0x1a04363869b0022 0x144411589b700ea 0x16d408e84ef098e))))) (q (q (q (q (w 0x7bc090895f0fa2 0x24942468535176a 0xa6c6d08b92830f 0x1b4c2938187050e) (w 0x1a0436286cb023a 0x131c2688075091a 0x7bc29a89250b6a 0x28f41de83b0830f)) (q (w 0x1b2427f8ac30d82 0x11dc02a808683b7 0x1f440c38c7f03b6 0x14d42da890d176a) (w 0x2494246807503de 0x229c4c986d083b7 0x440ed85270da6 0xa1c03a86810d96))) (q (q (w 0x16d45da81870526 0x7bc29a8925091a 0x92460a8cc683b7 0x61c63f81db0bc6) (w 0x12342da87d11196 0x7bc29a8925176a 0x9c01288f4830f 0x8f600f8d7c83b7)) (q (w 0x1e04124cc2b0fad 0x7bc29a838702de 0x2432169c2030292 0x45e089811705ae) (w 0xb5629a8c19010a 0x16220c4c0890311 0x7bc112822905a6 0xb4c2da88be85a7)))) (q (q (q (w 0x331a0c4c5350312 0xa744488513078e 0x10f400381db0312 0x52429a84c7040e) (w 0xc1e0f78229044a 0x1fdc2898acd04cd 0xc1c60c84930c1a 0x52416989250312)) (q (w 0x14d426382070452 0x1d46a981ef044a 0x8a41698189030e 0x7bc2da890d05ae) (w 0x61c09c8d52830f 0xb4c2da890d05ae 0x61e0c481ef0452 0x61c0c480bb1009))) (q (q (w 0x62609389fa830f 0x88a183c48f0965 0x1564417407780ee 0x112c18343138ace) (w 0xc9e1258076860f 0x12341a7432d826e 0xd161158210867b 0x344410385b51269)) (q (w 0xd340a18224869b 0x34442918c190526 0xa646734143824e 0x14437f41438286) (w 0xc2ac8ce7114e 0x344429185b5135e 0x15642d1434d84de 0x38c2d7434f8ace))))))))) (q (q (q (q (q (q (q (q (w 0xd3c62582250f12 0xe1c67382950d1e 0xa1c6888523069a 0x31e414e8ce6869b) (w 0x50c6888a190266 0x5cc63c434f869a 0x8f409c8b0f0332 0xd3c07180e10b5e)) (q (w 0xd340a18d1104de 0xb4c14b838682e7 0x1ac4688834d02e6 0x4cc47e88f482e7) (w 0x50c358816118f2 0x5cc60c852303e2 0xc413342979a22 0x1ed42da8cc7159a))) (q (q (w 0x50c2ac80e119ce 0xa4c0b881210b12 0x5cc60c8523052e 0xb5411241439a22) (w 0x5cc0f881431896 0xb520a1cd110a46 0x3e4688417383e2 0x16d43bf8cc681f3)) (q (w 0x148c0b9826f0076 0x286411280f90016 0xe1a07ccd111896 0x344462580f90fd2) (w 0x13a207cc1430a5e 0x92463d41f18876 0x156415c86848493 0x50c29782950ace)))) (q (q (q (w 0x2dc0b982870456 0x339c07c85231a22 0x3294401826682e7 0xb561e7850a852f) (w 0x306453f829d15c5 0x2b340188296869b 0xd342da8cc71006 0xb4c0a48ce701c2)) (q (w 0x14bc07c817311ea 0x34442ac85230286 0x50e68c86e881f3 0x22ca0b9c34900a9) (w 0x136445b42978a66 0x96e645825a8693 0x1f421a6c4910f9d 0x14cc309434f891e))) (q (q (w 0xdf6452805486e3 0x1e8a1c7c53109bd 0xacc2cf439f800a 0xeb62c386888757) (w 0x2aca21fc0091261 0x2be4008445b931a 0x137646f80108977 0xad226fcb490021)) (q (w 0xc3ee42b58b06 0x13be29a8c6489d3 0x2dfa056c2e30159 0x1f54585450d931a) (w 0x14ee5ba80108a57 0x422a2cbe90021 0x308c00845659292 0x167e29a8b7c8b13))))) (q (q (q (q (w 0xe5a2d1c48f1349 0xb5c4fe439789f6 0x17ae27f88928b6f 0x42146c48f0519) (w 0x1c45f14605973a 0x16062c085928c1b 0x28a2c9c5330f75 0x14d464640a3931a)) (q (w 0x115607184548c27 0x2372232c9e908c9 0x15454546199956 0x13b624884ec8c4b) (w 0x128a000c4870001 0x15415d44a38a1e 0x3c21f42b7856e 0xad628282b48577))) (q (q (w 0x2b221fc53509d1 0x38430140ad85ce 0x1156032845489d3 0x18921fac53307e9) (w 0x2bc0da460380c6 0x6d626c84a2815f 0x1faa251c5330f29 0x16d44014625814a)) (q (w 0x190655d88da8c6b 0xa1c14a8a6b10ce 0x159c2ac85230502 0x3602323cce701f2) (w 0xbc45de8d2105ea 0x18d46bf83d3076e 0x34440718ce70ac6 0x192607c8a6b013e)))) (q (q (q (w 0x236a32cc52f0b5d 0x19a6643827f13c2 0x191e323864910cd 0x8d41da837f11e5) (w 0x5c43da8d7f07a6 0x1564291826f02d2 0x27c3238d110ac6 0x38c43380f914d6)) (q (w 0x1564291866919ce 0x3e4535856719ce 0xa54320464790ce 0x29ac3238281050e) (w 0x159c2ac852310ce 0x236a320cce701f2 0xa040828287105e 0x3e453585670ab2))) (q (q (w 0x344467386351afe 0x1fa2323c6410a46 0x154a324c0e10cb2 0x344429184c90972) (w 0xf3c11887a719ce 0x9bc082814311b6 0x19041d785630c8e 0x18d46bf80f914d6)) (q (w 0xa12264cd1119ce 0x132468885231876 0x14bc38b44c9875e 0x68c1a680348c83) (w 0x191e15e8547069b 0x1ac212ac29504a9 0x30aa32cc6a30a5e 0x19a62a9829d0532)))))) (q (q (q (q (q (w 0x1f9a344c30516c5 0x1b0624683051112 0x1b0e07c823114d5 0x1b3e2b185591185) (w 0x148c54d84690525 0x1b0402e888119ce 0x2e4367890b176a 0x339c1c785670ab2)) (q (w 0x141468885230fb2 0x3e4264810b0d86 0x1924142438f9b02 0x22c2089c5230226) (w 0x148c1c7811301c6 0xe3436185670ab2 0x131c26784d105ae 0x132408585230b6a))) (q (q (w 0x1822089cd1101f2 0x50a1c7c6110a5e 0x1e5c5a084d10352 0x8d414a85050ac6) (w 0x29ac082803f10ce 0x148c1408c8701f2 0x339c08988db052a 0x50c62e890a807f)) (q (w 0x8d40b88293176a 0xfc297810510ce 0x339c14a8c8714d6 0x148c07c811311b6) (w 0x6a613287d2807f 0x1ec402e803f13b1 0xa5408281a90526 0x339c688852311b6)))) (q (q (q (w 0x141407c84c90216 0x18d46bf403f8226 0xfe6888ce7007e 0x44e5c28bb508e5) (w 0x3272264c0530309 0x1e5c0f44609913a 0x41c2e846c18aea 0xc6c2c1855d122e)) (q (w 0x17440838dfe8ba3 0x2ed22e8c5830676 0x174437a46c38d82 0x1c14361865d0e4a) (w 0x4722e8c0750062 0x1d419d8c210b6a 0x1744473411d852a 0x1b0c36089a88ba3))) (q (q (w 0x47430446c391ce 0x160c36081e9052a 0x1b0c2e888e70062 0x1c3c02e89268063) (w 0x3e208ec43d0876 0x343464740f983de 0x63c0ec41e9852a 0x1dc5998797028e)) (q (w 0xd020ecc031048e 0x161c03a833b06c2 0x161c37e4341820e 0x17463f0803086c3) (w 0x13a21a0c34106c1 0x1e5c0bb84db0f6a 0x1b5c599829503b2 0x91c03b81071272))))) (q (q (q (q (w 0x7661a085870062 0x69c01a80530b89 0xc41238075170a 0x7a4122827a834f) (w 0x14cc0d38147185a 0x1dc3838b33052a 0x1edc2c3857b03b2 0x158401882470a0a)) (q (w 0x73c02985cc828f 0xe4599803504f6 0x1584018824700ea 0x4bc4358034834f) (w 0x69c03b80391666 0x15842ae8031048e 0x17420a3c939028e 0xc45b28a25051e))) (q (q (w 0xc41238b32834f 0x15dc0c78492839f 0xcec0e780770a66 0x63e018824700ea) (w 0x49c0908a4b12f1 0x73e0188247031e 0x14144af895306e5 0x7660c78031048e)) (q (w 0x4dc4bc89d70c65 0x91c0e781d90246 0x63c2d080370062 0xc41238569028e) (w 0x51c2d080370d4e 0x1e40184037831e 0x25e4260823a80f3 0x6342bb8a250416)))) (q (q (q (w 0x1e456e818f032e 0x51e0188037048e 0x73e01882471975 0x1afc2cd8c410b39) (w 0x22542ba81cf0c66 0x174415181b7144a 0xc4123807503ce 0x1e409c8133031e)) (q (w 0x51e0a380370b6a 0xb7420483cb0c31 0x444319859b002a 0x139c16381c303ca) (w 0x63c0a389790416 0x4e4018824715ba 0x69a01bc03700f2 0x11c099827d0586))) (q (q (w 0x1dc0c787ef02ce 0xdc0718031048e 0x37a41ef8978806f 0xcec03b8add006e) (w 0x63c018824700ea 0x269c25a4037820e 0x91c171831108ea 0x11e01880371916)) (q (w 0x123c0e28c391001 0x1dc01b85050f6e 0x321203ac031048e 0x32428c80470746) (w 0x89403a8c43146e 0x1dc60980230a3a 0x322c12385050f6e 0x12c2018c0370062))))))) (q (q (q (q (q (q (w 0xde1748b2d08ea 0x11e25e80f11025 0xf446d383fd0bcd 0x1d61d78407084a) (w 0x1ba436283f70dfd 0x3265d985c880f3 0x3c61c681f3099d 0x1bda0a3c03d0645)) (q (w 0x15f4644418f96f2 0x63e49c837d031e 0x1c7a0d3c939066d 0x5e444f41c397ce) (w 0x73e4018cd912e2 0x19dc34882310e55 0x79660f860e83b3 0x79e66c817912e1))) (q (q (w 0x1ec2105c1c111ad 0x4c46c0423b8a6a 0x1bac297870a848b 0x35fc1438312848f) (w 0x4c4320885684f7 0x1e644178d7e8547 0x154c4e188db050e 0x148c1c484c3052e)) (q (w 0x29ac67385670ab2 0xc46688803f03de 0xa1c14a831311b5 0xfc0f78a6b19ce) (w 0x128424943139a22 0x236c3cb81131666 0x339c291822b0462 0x344401f81ef14d6)))) (q (q (q (w 0xc4c2aa82130227 0xbe418588091afe 0x7742b185670a46 0xf1404d81ef14d6) (w 0xfc67383110786 0x16d450342139a22 0x339c32c821305de 0x35fa109c2471a22)) (q (w 0x339c4b8830b8626 0x91401a43119a22 0xfc0f78a6b0ace 0x241c18543139a22) (w 0xa7444f83110a96 0x344401f81eb19ce 0x91410b430b848e 0x159c1f4823b006a))) (q (q (w 0x7bc53581dd0ac6 0x344401f83c50136 0xb8c18585530986 0xfc67385230426) (w 0x1e0c0d042139a22 0x1bc17e89dc8617 0x196418581670efa 0xc2e688803f03e6)) (q (w 0x8c419a8c9311b5 0x130c17c8d7f05de 0x8ac1e283c70b32 0x159c10b82110136) (w 0x29ac0ee86590ac6 0x16d4503824703de 0x339c01f821300ba 0x124418543119a22))))) (q (q (q (q (w 0xc440978245006a 0x29ac2b3821300ba 0x84e688803f03de 0x50c69082458fbe) (w 0x123c122890a8617 0x29aa122cd210286 0x344401f81ef0546 0x159c12280350547)) (q (w 0x1244189424582d6 0x35fa122c16b048a 0x148c66c85530652 0x15642c58d1119ce) (w 0x219a188cd811216 0x8c41178d7f07ca 0x7bc53588db0a8e 0xc4e1098d11007e))) (q (q (w 0xc4667382950621 0xc4c18584910069 0x50c48583110ace 0x842185c2130796) (w 0x27646bf84670226 0x7742b185671916 0x17412281ef14d6 0xfc673830b091a)) (q (w 0xf844a541139a22 0x44c46d85bd1afe 0x16d42468a0700ba 0x29ac67381dd0616) (w 0x84c688803f03de 0x3444673875f048a 0x19cc04f85ec8227 0x1a02108cbdb076a)))) (q (q (q (w 0xc1a122c69106ba 0x12ac20341c18382 0xc1440e88cc860f 0x1d6217cc48d05f2) (w 0x654141430b9896 0x56c4dd43118aea 0xcde23d87088627 0x180a1a0c4d9120d)) (q (w 0xd044c7436191b6 0x37345ac876a86e7 0x101451185cc87bf 0x32465043f78b8a) (w 0x171429384830afa 0x1cc40044098062 0x7041e88c110b82 0x10941ac89051646))) (q (q (w 0x123c0e281050b62 0x171c01884091342 0x10142be85370676 0xfa0e0c3f70b8a) (w 0x263a0f5cd1103d6 0x16641a08cab0406 0x2a24651420399b2 0xb861c482e1136e)) (q (w 0x1ba21fbc57d0a71 0x14e41fb818f07e6 0x22c0fa84c509a2 0x16d42ba8ce701ae) (w 0xfde42185750506 0x2d840fa84c30a2d 0x11ac0bc83f7011e 0x127c22f843b113e)))))) (q (q (q (q (q (w 0x9440f8817d0926 0xa4413f43f784ae 0xfdc4888575193a 0x339c12b825103e2) (w 0x13442a043f788ee 0xfdc1638519050e 0x128422f884319ce 0x15c0be8493093e)) (q (w 0x2bba1fbc47719ce 0xd241cd828301d2 0x9940c481e709b2 0x5e40b885b50aea) (w 0x154c66984c482f3 0x1c466244098aea 0x1545aa8ca088cf 0x2c941eb8db700c6))) (q (q (w 0x2ec1698d1103da 0x1a1a235c77f003e 0x154342899910a2 0x188c4a8873a88eb) (w 0x2ec169801f08d6 0x2cd434a401f8efe 0x188c34b810f0496 0x15434289ef08ea)) (q (w 0x18c34786930d16 0x89c3d685bb0fc6 0xb4c3bf801f1472 0x79c101401f8176) (w 0x11ae1478d4c8407 0x2aa23ac28f1541 0xf6c40340ab849a 0x1a5405485dd08f7)))) (q (q (q (w 0x12f605b8a68893f 0x130638f82890c1d 0x131619d81871065 0x22b2023cd11008d) (w 0x344401880550022 0x136e262833b030e 0xc402a801103bd 0x4401a81871a22)) (q (w 0x8a20efc4c50676 0x4e44ee80251206 0x136c24681df00de 0x3e468841df8006) (w 0x1316018805681f3 0x25fa26dc01d10ed 0xcec0c381df017a 0x23404482d289cf))) (q (q (w 0x2360f7890d198e 0x1542c1857d1aed 0xc0348a608a0b 0xe7418e833c8a3b) (w 0x3c41b83c30b6e 0x14e66f583c68787 0x16722a0c8510b65 0x1dd22a5c0b1016e)) (q (w 0x238c01a4569841e 0xf741c483e88af7 0x12a419c43e985ca 0x37243424147828e) (w 0x16766d786fc8953 0x2322d0c84307dd 0x196c0f78535180e 0x296456945b38562))))) (q (q (q (q (w 0x442b080ff0ff2 0x15843ad8d2a8b7b 0x2dc07d45c781fa 0x442b08a588ba3) (w 0x2dcc0288c028c07 0xc7a304c09b0092 0x225c022812d05d6 0x15d414d80ed0342)) (q (w 0x1fb4304828504fa 0x59c622838701fa 0xcec2b0800300ca 0x182629280db0022) (w 0x107c30cc95b0b2d 0x15ac04d80b1016e 0x58c09646238022 0x2dcc1d882410322))) (q (q (w 0x231c0f688391472 0x18cc36b87030df6 0x1d442d8416380d6 0xec61fe85610c06) (w 0xec436f84dd0b81 0x3fc07d804f02c6 0xcec29a862302c7 0x36c07e85250022)) (q (w 0xcec16981628763 0x3f430485250022 0x23430c416381b6 0x2c405b89c7083e) (w 0x15ac1d881630136 0x58e30485250022 0x158437e83fd0ea1 0x58c07e85ed0dba)))) (q (q (q (w 0x3720b1c5bd0a4a 0x1b7430787171026 0x14d429281630022 0x15bc39e80fa8763) (w 0xbd42b5888289bb 0x37400845bd8022 0x163417b8b9881bb 0x13540cd8591025e)) (q (w 0x14f40d181b101b2 0x158429482bf0836 0x1a7436c82890aea 0x14d4371842d0c52) (w 0x1b7c03184010762 0x8fa0cdc0110a4a 0x6c60b3827711fa 0x15840cd81af057d))) (q (q (w 0x18c34f81b10512 0x11042df419b8a4a 0x1dc0f1812f04fa 0x8e465786e51982) (w 0x297c01c819b0456 0x10042ba856f0ad6 0x3741c2842d00c6 0x14d437183b10dbe)) (q (w 0x1794292869f0362 0x149434f85c106ea 0xc6c17a84dc8337 0xd7437041af8022) (w 0x66c0d88a8d084a 0x1584303869f0dae 0x14dc42185250022 0xd6c21a419b82c6)))))))) (q (q (q (q (q (w 0xbcc15a888703ee 0xe043818a0f084a 0xc6c5d78419059e 0x442b585610a52) (w 0xaa20d8c0630512 0x6c437f87231702 0x342c081809b016e 0x149403080fb1a12)) (q (w 0x14dc42185350aea 0x15ca030c19b02c6 0x1c8c1ba83830b7a 0x58c1d885350d62) (w 0x373c31e41b18336 0xc6c5d783830e06 0xcec29480610362 0x58c29b88430a6a))) (q (q (w 0x18600883b10336 0x18430889b30c29 0x4429488430336 0x18629a81630a6e) (w 0x38c209854b10e1 0x8a409c87668337 0xc6c20c841e8363 0x6c405b85af0b2e)) (q (w 0x38c13c819b0802 0x4429a806101c2 0xe0c06e406182c6 0x107c04685af0b2e) (w 0x2c40308525138e 0x87c49140dd816e 0x59c0718859050a 0x66e05b800f00ca)))) (q (q (q (w 0x14dc0cd80dd0a95 0x16ba06ec06102c6 0x16543ce8597102a 0x31f20cdc1dd03da) (w 0xa1467b82810256 0x87e29282d30336 0x1d9c47a819b0361 0x14dc2928163043e)) (q (w 0xafa030c0dd00c2 0x6640d182270456 0xa242b081b104ea 0x184035813900c6) (w 0x18403580fb01ba 0x6bc308406181ba 0x66e30785250c0e 0x23d430a852d0c21))) (q (q (w 0x66c06b84130272 0x3743f780610c0e 0x58c00885290a4a 0x100444c801080c3) (w 0xabc06b8163150e 0x3ea06ec06100c6 0x15320cdc535061a 0x6bc08583bf06fe)) (q (w 0x19e433a831b01f6 0x4419d80dd0336 0x100403182af0ce6 0x3760b18061150e) (w 0x15d4142876f1745 0x19940018167027e 0x3dc0798063055e 0x87e52f80628337))))) (q (q (q (q (w 0x19e420c8a930215 0x87c33b8bb50a6a 0x3740cd86750636 0x440308a870802) (w 0x58c03182af0a6e 0xe0c6e1864a80c3 0x376008833b06fe 0x1cec3258d270cad)) (q (w 0x8942378bdf03ba 0x4419d80fb01ba 0x12dc15886550866 0x26244ad864a81bb) (w 0x1954008856b0136 0x58e03082b100c6 0x1cc32581af0cad 0xac432a816301ba))) (q (q (w 0x16d42d940dd80c2 0x66e158843302c7 0x222a06ec06101ba 0x158432d89870a6a) (w 0x35c03188190bf6 0xac4030853701ba 0x192c0398542835f 0x38c30e81af122a)) (q (w 0x100406e80d701c2 0xac421985290bf6 0x27bc3bf40dd80c2 0x192c05d839f0e76) (w 0xac421980110676 0x34aa0d7c19b096e 0xebc2e3806107fa 0x18406e80db035e)))) (q (q (q (w 0x210c42889a080c3 0x158408081070696 0x18401880110a6e 0x87e1618c1081bb) (w 0x4419d81071069 0x68c511823f80c2 0x14dc00881011086 0x147c392427780c2)) (q (w 0x1bfc5c083db00e6 0xac06142a98796 0x394145858d013a 0xfbc29f807d01b2) (w 0x1a9411f81b30836 0x1714305866d0c62 0xaa418d84611446 0x15842948431088a))) (q (q (w 0x210c08281070022 0x18429b80310202 0x12ac2b788ea8057 0x4419d8107092a) (w 0x15c42e540c380c2 0x30e06181b38dfe 0x14dc0808843020e 0x118443742f380c2)) (w 0x111401582a90456 0x4142b0852905e6 0x18429b81011086 0x2b84ee)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,18943588250980033960444703679491620898),(3,1026919682631073927),(6,1026919682631073931),(8,639039),(10,657604719695413264),(12,12416393279),(13,16241320050),(15,968379485283106880),(17,8412544060559849742471),(21,4612194975219033038873),(23,4706014259679983407852216439144582),(24,1581239),(26,11677450286),(27,623994626362072999024821371024),(28,131953677688944),(31,1458299),(35,8928755620210845343794),(36,136901480046743),(38,9150548929847785488473),(40,9150409303963135377505),(42,1572993),(43,864758206584176687),(44,4464643538427195088921),(46,133605495595214),(47,4722915986902954262575),(48,105561505620031),(49,12885426239),(57,14429921343),(58,9297843630668228780112),(59,136901547188390),(60,927808599890739226),(61,1117024663345430617),(63,1116998272919207993),(65,9150666025084814098529),(66,137451571175571),(67,576527830432464974),(70,1126033512673755319),(73,76473782561672966346080433),(75,136349844815992),(81,995414279334772936),(85,1121496923670519943),(86,118210990121095),(87,1121528263040491673),(96,136355683680375),(97,43525941701109016349597759),(98,3246739559059535568903),(100,100065222778896),(102,968374536943911051),(103,7084346957657390940312),(105,97318457401482),(106,1080969475363045439),(110,95665900970047),(111,130855776837774),(115,1080992018103337110),(119,136353267253359),(120,1126033512673763475),(124,1499259),(132,74960522092585459421347997),(133,14362787926),(135,1139536062332600459),(136,873790146729820294),(137,1761403),(138,873796743799586950),(139,8965941872572694085766),(140,122105197422654854925770786),(141,873791246241448070),(142,1139536614236209266),(143,1130499725147291790),(150,1026919682631073959),(157,100067236446375),(158,95668787273862),(159,8781469930436605100166),(160,100067236438150),(161,1007712),(163,4787193422950823389224084419248271),(165,864776896872423488),(170,71939498833645145792250013),(171,9150666037730405367864),(174,4058644027621966733329),(175,2170465435547780508135207559380998),(177,864791745446953023),(180,95669055742090),(181,1949819),(185,133049564938337),(186,1089941486487584830),(188,76473376701747357193445528),(189,9335174031211018813617),(192,580990743364321294),(195,16308953166),(196,1139543758846927018),(199,138552290582603),(205,105564794142783),(210,137451101569178),(211,9298239990317800226878),(212,75567014180269678944166040),(215,864786796302221375),(216,58035191651570129424269375),(217,648580475862614079),(218,76473745672684018628935880),(224,477888381105830866381948821520),(225,138550679928951),(227,8892402596457726746766),(231,626472924476817994562544238760),(233,113811198886027),(235,16980517071),(236,9150666030035837517881),(237,133604018937991),(239,117661637206151),(242,100066028085276),(243,1139547611231649965),(244,1139516820677820584),(245,1482875),(248,130304208887976),(250,1089971177462849682),(252,136349106577424),(255,1130521717258764434),(257,1139547611231650008),(258,1080963977804906559),(261,8892357563211104788655),(264,55011733134137175533305935),(265,14497276027),(271,8781677105916344131752),(272,2914864813214439653393),(278,9187577545776375971992),(285,16309149871),(286,133602944868487),(287,4612194977967946326064),(289,118209849516179),(290,8855365002463449587776),(291,1876091),(292,75566829654279947266908328),(295,869296444452053116),(297,138552290541679),(298,76473782561674064180027570),(301,1139547611097399374),(303,105563519238208),(304,1116998273120780440),(306,1116994424628682904),(312,8928656527823293046858),(313,927794304494592014),(317,1116996619691630647),(325,117270416639030957860732957),(326,9187564044324550647983),(329,1126003272882438316),(331,139104597278913),(337,8254775335),(339,1121528812863496361),(342,1116993324311593079),(344,12885418031),(346,100614307520609),(347,35738289143856),(349,13087424623),(361,133602944958614),(362,4464643554371925893176),(365,14942313105852063088706),(368,75566829861465873842258054),(380,596756015640326154993389813899),(383,117661570236615),(384,549504033309073455),(385,117661167575174),(386,8892357580805304344770),(387,8855364976077251027032),(388,137455330025667),(389,1094475876803133590),(392,1076463676779872399),(393,770174366729855055),(395,1080981568514555993),(399,13826097355),(400,13691871370),(401,13826089098),(403,136901479964838),(404,1103448436743397464),(405,8781582535822331199626),(406,136901479964807),(411,15368855663),(414,72846193301955953345216706),(415,495439944778072078),(416,1139547611231617193),(417,495439394686681102),(418,6825826766117115674662),(420,1139547611231699154),(421,100067235856447),(422,932338585515204654),(423,133606837969077),(425,616566079062971036444065595534),(432,1116998272918863936),(433,58941886020768756873085015),(436,8412670175645416308881),(437,1121528814205788361),(438,68916594069877852527411339),(440,16980000925),(441,76473745663674070930456748),(444,131955422773392),(445,9335174032308651581586),(446,132504976629838),(451,133602945089690),(453,1085481323207377038),(455,10469990428),(456,117661972979858),(457,133055135768722),(458,133055269986450),(459,4722884457306039967806),(460,139104933011666),(463,118209782333587),(469,463901001410535466),(470,62128917282833),(473,531473140380483654),(474,531473140380483606),(475,531473140380385302),(476,531472590289027094),(479,968389382431228047),(481,5050926654774266365506549070626955),(486,1687663),(491,932345739924947091),(495,9150512884556414107767),(497,7084360467906450227263),(499,626472924476817982466171535513),(500,1121529912308179150),(503,549489738181656650),(504,549489738181656602),(505,549489738181591066),(506,76473745659151227567866031),(507,343046002925757517795391264486170865156143),(509,76473708765688919074701484),(515,70375254458448),(516,626471413319593015870903255196),(517,12214788192),(519,16913244316),(520,103912103747640),(521,10402971676),(522,623996740801408964641623384151),(523,62128917250127),(524,517964540790104138),(525,481935743771074586),(526,13087727702),(527,100615448510550),(528,75264672261105151725215952),(529,138552290582606),(530,70375254491216),(531,563000537063768138),(532,16107815023),(533,995362593965752394),(535,9150688575523980214422),(537,105565331505198),(543,133605092679819),(548,7896071250343856119871),(551,1117024664621342870),(552,1121529362283692178),(553,76171477306280561836654760),(554,9224444018922496581771),(555,1139548161054744749),(557,972895730300936330),(561,563012082338586641),(562,8966135554849025523890),(563,1071970522982899882),(565,1126033510458892442),(566,869295895166189723),(568,138554573168812),(569,131957301805228),(570,1126033510458892458),(573,66526963695641),(574,508963937799643153),(581,73147908220960511183274031),(587,139101174317210),(588,576527279267217495),(589,563012083009585200),(590,4464621029226963132433),(591,74961333780832852032225344),(593,5132048865246848502785161978831019),(594,9335178535360401998001),(595,1116998823144915064),(596,7084112736386806308928),(597,131955220938833),(604,121510397894811),(605,3948040130969706143770),(606,113811735658631),(608,1134992874849968189),(610,824225809937842223),(612,33248374904214966652682257),(614,8154397743114857177230),(617,544971293200973879),(619,7637771797866612899974),(621,1071971074416238727),(623,53332220043281),(627,13893034119),(628,1089989319605936283),(629,9298262528113656627335),(630,9150634513084380995722),(631,8966144543903720997018),(632,4722915982503162921015),(642,70926017052769),(643,963870386017198219),(645,4464643554371925901368),(646,1049457474863251662),(654,113811668721803),(658,118209782341695),(661,76473782525626574523875516),(668,7969961809431198228630),(669,3948067152569081397311),(672,47153420203777850956439580),(673,968375087236604039),(674,3800466176732373180438),(675,62126769504303),(676,1121529364297031849),(679,9224457511030217892013),(687,873798945037435014),(690,463919145969770518),(692,16643973175),(694,100062000963623),(697,7084337940011500634262),(700,623997044324505269521972846762),(701,6419975880147105931289),(703,1116958684124667975),(704,4464621029225822289967),(706,65289927052778483911098447),(708,4464575984432314523670),(709,121504625598552),(710,14351864145614343323654),(711,8781614063219014484102),(713,76473708774696118665003160),(714,80273610948710),(715,1089951383434608754),(716,1139547611231617208),(717,1080944184179867760),(718,83569729544279),(719,1094492919233134726),(720,9297861641767800684618),(721,8892380082308551925930),(722,1116972981198831736),(723,70427825131357038657519750),(724,1089989871509602502),(725,9224493566767822201045),(726,1080949679992873053),(727,80273610948714),(730,227),(731,75264524628593670587252920),(735,136904768463029),(744,100615649869959),(747,684627416971264024),(757,4722915978654872363070),(764,136355885244595),(767,563014832191529022),(770,481935193411149850),(774,963884131455942790),(777,8965991413818399473798),(779,114363102445743),(781,13825335392),(784,819735405792378934),(786,96217603448967),(787,927821796849270862),(789,963869287847886934),(791,80273610948698),(793,80273610948704),(794,139104933011634),(795,68725987041368),(796,4464621029226963206169),(797,436896997308817433),(799,1135006073687965820),(801,932341339932147846),(803,62568183634565000111571000),(804,85221413273723),(808,16241279087),(812,1597563),(820,9335178535359529844904),(836,72846340947968886174138544),(852,118208037240967),(863,1134987379708313724),(908,1139548156625002666),(922,783705507583754289),(923,1080969473349263407),(924,968379483135492160),(925,8929192518855072825478),(927,4722929497701433720879),(928,544997684231815238),(929,16107552879),(930,576496490189807633),(931,35667370426252419142180911),(932,510089329938044392780948045871),(933,105565330948159),(934,968374534997622918),(935,74962256181087484129321052),(937,9224444000231671324845),(938,133603280502931),(939,105565331505215),(942,118209245323399),(943,16980533486),(945,1026938926433427591),(949,16644751479),(950,1966191),(951,41874576557865098696580131602163679366),(952,4464503913093844484121),(953,136353804632183),(954,16644489335),(955,136351656640631),(957,4353868498943659786262),(958,1094481374092542086),(960,75566276274472435515187354),(965,4464621029226359283768),(966,4722915986902551609391),(967,132504104665261),(968,1139548161054187691),(969,1089987120515678387),(971,2072814),(973,9335174031211018813612),(974,963850593868234838),(975,819733752497750062),(976,9297816617319285096494),(978,1130507422131413158),(980,1135039611141693582),(983,6825826766117115576342),(984,16778911919),(985,5050916750347700426100347875229869),(986,1139547611231781052),(988,139105000005852),(991,9335178538109181067445),(994,873794546454118534),(995,1085498367449505967),(996,1121496924475826326),(1002,139105000005820),(1005,1139548157631676570),(1009,864771402401169472),(1012,10402971738),(1015,11745280139),(1016,14430003350),(1017,9224462008031902908555),(1018,9224462011331109109930),(1020,105565330866239),(1021,113811198787734),(1022,1116998272918937664),(1023,136351656632416),(1024,1085473625686343855),(1025,1139547611231699122),(1028,1139547611231748312),(1029,16913465473),(1030,16644964481),(1031,76171551093253559347970223),(1032,136351656714294),(1035,1071952929722908814),(1037,927847083804196911),(1039,7718330464),(1040,16644055142),(1041,137454323122290),(1042,130853696299147),(1046,6715191354165417132049),(1049,16242098295),(1051,16711983288),(1052,12349530259),(1053,4464643538427194843158),(1054,100067235807295),(1055,12885811264),(1056,4722929497701635285054),(1057,16912711773),(1058,614082941444634549489037434930),(1059,35666521691354353029660697),(1060,1080943082251624495),(1061,562985691710423069),(1063,76171219038323593962684585),(1064,576514084792033297),(1065,8781469930986696687784),(1066,64987400504012844940984455),(1068,75565021909392269730070662),(1070,139104060088490),(1074,68725987016733),(1075,10201554968),(1076,9187564022332639903798),(1078,4612217503663067455550),(1086,589312355476981717459817447484),(1087,6604465837232668205078),(1090,4612167953620597448730),(1094,35667111987164711735410735),(1095,75565021909392268320653446),(1101,376370346302662927150102134806),(1103,1026919683100868776),(1105,8781415882291394625582),(1108,9335169527061367193780),(1109,684599925757370391),(1114,7600635086198767337519),(1116,1080963973643624487),(1118,864786796167815192),(1119,1126033512673271955),(1120,563012083009683516),(1122,118211594215559),(1128,76167713706561583562055768),(1129,8744306190573187448874),(1130,7158165463547801419914),(1132,4722884455656503885871),(1133,12885909568),(1136,4243233079294842822703),(1137,508942495712141337),(1138,72846193171336169176514726),(1140,1121530463741739208),(1142,113813011087535),(1144,824256600021844102),(1146,133602945056918),(1148,1126006021325930650),(1149,1076466425424855194),(1150,873798944500670602),(1151,436896998114123801),(1154,623996740801390950243113902171),(1155,136905573990569),(1157,16107135088),(1158,133605831098551),(1159,76471716211036901963022470),(1163,4058720588815631785998),(1164,8855220852092679667774),(1166,8892402629997260972201),(1167,596759038582087010818897346733),(1168,137455396626602),(1170,1990894),(1172,932341341543014542),(1174,76171477148607293730848865),(1177,1071971074416623761),(1178,134156727894199),(1179,1139547061341249709),(1180,16913399937),(1182,71939498815632946306007182),(1185,963883582840430656),(1186,16241320023),(1192,113809789468811),(1195,118761685926023),(1197,35667554893689309088047126),(1198,1089975025887764626),(1200,139104530342095),(1201,4243215057748501389391),(1202,4612235510914348630090),(1206,6936795525814429106327),(1208,1139547611231781084),(1209,95664625672247),(1213,12282282131),(1214,4464621029225755320337),(1215,1089989321216409735),(1218,614076294750996169974489481358),(1222,14497276099),(1224,101717040807999),(1226,4353895520541424082966),(1227,616566079062971041391935086764),(1228,864759854173741120),(1229,53332488683585),(1230,576514084523606095),(1232,819750799357239312),(1233,4501442453732627988506),(1238,74960559017599351705911430),(1239,1125997775055700106),(1244,4722897966455654572094),(1245,481939042305957930),(1246,133605160050835),(1248,1121522214183026840),(1249,9335178535360402260172),(1251,124806851911818),(1252,14564352151),(1253,9224471048769685340372),(1254,76473745659151227567866026),(1255,596759038729620380975490383927),(1256,4722915988552020377655),(1260,139104060408001),(1261,16779190479),(1262,932353986262057098),(1263,8781614063769106317451),(1265,824254399454986286),(1266,1139548161054572701),(1267,71938244396500788295458962),(1269,616564265231199967617458257975),(1272,1071952929722949774),(1273,481935193277063238),(1275,9335178535360469106861),(1280,9335079443521531822237),(1281,1076462027915272367),(1282,1085498367919333552),(1283,1139544311555875029),(1284,972895730301067417),(1286,1139544311555596466),(1287,1089970077414260850),(1288,9150161587290858438718),(1290,9224218811453136027819),(1292,133603012305062),(1293,9334903783343110029358),(1294,133055471313042),(1295,9335178535360401997996),(1296,76473782543629427154526380),(1297,62128917282895),(1299,9335178535360469369037),(1301,9187505488733838868674),(1302,702640713217318928),(1304,139104932823221),(1305,9224462011330907766954),(1306,1135044011537080521),(1307,9187564044322335940742),(1308,100616455241875),(1309,1135041812513849533),(1312,116009685147786),(1313,1103514961828012178),(1314,119305401016411),(1316,131951798304880),(1321,517963990832963654),(1323,65425304387632),(1325,1139547611030290645),(1327,4612194984015327404061),(1331,1121529362552316105),(1332,113809789468807),(1333,12214820918),(1334,1126015916729122963),(1335,14832705692),(1338,6715317473095985897526),(1339,8412584591307564245127),(1341,105565330915391),(1342,71939498950755776856178823),(1344,7084369478404239851583),(1345,74962255829776474208657425),(1346,75566866831514665104064658),(1347,864791194482761756),(1354,119311374639250),(1358,563013731606028348),(1359,576514084523597841),(1361,100065961099318),(1364,136905506963637),(1368,134706416476306),(1370,105565330817087),(1372,873796744135131270),(1376,1135012671428460607),(1378,968356942811578464),(1380,35667554925223303646330918),(1381,9187311815255613735056),(1383,968389382431228038),(1386,6161743979463571816470),(1388,13893132463),(1389,968391031765778567),(1390,1121530463741477031),(1392,118207634554904),(1394,788223404620783751),(1398,71939498793112749145948328),(1399,9335178535358522949788),(1400,76473561196232234054680731),(1406,118209245298823),(1410,133055739748507),(1411,1134992874514653275),(1414,864790096045736000),(1415,833262149740863630),(1416,6457112609409016578111),(1418,9298244511517264707756),(1419,10402971744),(1420,76171551124784806201073842),(1421,118211594363033),(1422,9298280541963953766569),(1425,70375254491224),(1427,1071958427885191337),(1428,35667112144808293027143702),(1433,139101174431920),(1438,121510397894802),(1439,1139547607875846313),(1441,9335128978718580891786),(1447,5050852365374812762992500056113287),(1448,619045284241096699665909751958),(1449,8818512056613516525702),(1454,13825335386),(1455,12214788186),(1459,74959009283906837427200087),(1461,436899197540098077),(1462,37783433363963737209815095),(1465,136353804386393),(1472,117657945587801),(1476,1071984816164249742),(1477,589324445620770210726877937798),(1479,113261912449102),(1480,71938982405888517386354822),(1482,1121514518809747640),(1483,292188609947429303471884066854),(1487,12214788202),(1489,75565021909387870274248838),(1492,517963990832963606),(1493,968374537145409671),(1494,4501523517975896342554),(1495,4501419935184466886730),(1496,131953610121328),(1498,16779190447),(1501,576514084792131672),(1502,113812742463626),(1505,74960522106096258035064984),(1510,136355548946544),(1513,1080977166776877137),(1516,132507124932784),(1518,1135020364117237831),(1520,133602945056915),(1527,1080970025589153966),(1528,7158165463547801387146),(1529,71938244428025984411877514),(1533,828762948696924295),(1534,1116991675178483841),(1538,7342335619424651501590),(1543,16980517039),(1544,71939498851666691194478760),(1550,9335178533709792256157),(1555,76171477310752275358351477),(1558,1026921332368310440),(1559,9335174031210079256727),(1561,106115221545133),(1566,1121502422705234089),(1572,4612122915424226746393),(1574,4612235521361185693788),(1575,139104597409980),(1576,626473226892803381103231918235),(1578,36876480744838482845556778),(1580,1139544862250991788),(1581,626472622319213125289305907372),(1592,9298280542513306992820),(1593,139100369076378),(1594,100615448510488),(1595,134156727468179),(1597,1026919682631098536),(1598,68915745411550324989280394),(1600,927841584031326247),(1601,909359),(1603,139101174382762),(1605,139104932995265),(1609,139104597409985),(1610,7711657867097484165263),(1611,4243188036150669795353),(1614,98967590600800),(1615,98967590600806),(1616,576527830432464958),(1618,139104530219189),(1619,299617156619161784526542594073),(1621,16711983320),(1622,13825335343),(1624,8781442908838773768327),(1635,9224466535823403532434),(1639,1085473625216540847),(1640,436884902144081968),(1644,1139547611231649980),(1645,1139548160517415093),(1646,136355683942519),(1651,2064507),(1655,806210858115325990),(1663,616563056305785725889457619113),(1664,932341341542989959),(1665,12214788183),(1666,9187577548526832779416),(1667,75264192524147749270519960),(1670,16980418748),(1672,1982587),(1674,576514084724998173),(1680,13825433678),(1682,1139548160853246125),(1687,8929151968862079213614),(1690,9298239962829606625341),(1696,1103507265045233832),(1698,9187564034427402395801),(1701,138554572234864),(1703,14362787959),(1706,1080962878159519856),(1708,9298244511517264814256),(1720,12214788211),(1722,9335178534260957520045),(1727,16644006008),(1728,1007718),(1732,1080963428250927248),(1733,7986897002),(1734,8389615718),(1737,1139543209829400749),(1738,1117024661198004336),(1739,100065759649816),(1747,9298122867041077305433),(1748,100067236323391),(1758,626472924476808980763803721880),(1762,4612194984015662809105),(1763,4612194984015662800913),(1766,16644980855),(1771,131949382230128),(1773,133054732361806),(1774,9150553451042148909206),(1779,8855504605810728960144),(1788,76171219011314642461261996),(1792,76473708765688919074701489)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4142b084250bd1 0x125425581011086 0x14dc008833b020e 0x274062427780c2) (w 0x364072828b0b1a 0xfbc29f814500fa 0x18c4352823f0836 0x288c2e2860b0cda)) (q (w 0x1584294831b08c2 0x40442181070022 0xac03085370062 0x210c0d9843104ee) (w 0x18429b81070202 0x40442181070186 0x172a015c0610a6e 0x18408380110382))) (q (q (w 0x210c008856110a2 0x150403085370202 0x210c08380110ac2 0x1f603085370202) (w 0x333c10380e11509 0x87c576880109de 0x27629a848f038a 0x1bf402782f504e5)) (q (w 0x4419d809d1712 0x123c3a983af0df6 0x7143538535101e 0xcec29a8753006e) (w 0x71435381070022 0x4044218271091e 0x1c0400886ff0636 0x374015853700fa)))) (q (q (q (w 0x1e942bb403780c2 0x200458a821f029a 0xdc08580730f1e 0x1bec38081c5091e) (w 0x14dc01880dd00fa 0x214a01bc02b00c2 0x186247812102c2 0x2c5203ec10504c9)) (q (w 0x276247803100c2 0x2412061c61b1941 0x1ffc06140c58a6e 0x202c41284ed018a) (w 0x123c01880370a52 0x2760828537013a 0x214c4008161132d 0xc404e8b1d043e))) (q (q (w 0x41c29b848f17b2 0x17a43b88704813b 0x1a42d240c38cda 0x31601b8ca080d3) (w 0x36637980370e61 0x174435b88590a66 0x37634982af0cf2 0x1fbc5888a390b2d)) (q (w 0x1cc401586f281cb 0x8a20a2c5330057 0x19e40b3813311fa 0x1a4c15882af0cb6) (w 0xac639829518f6 0x1c3c140828502de 0x3720b7c1450d6e 0x196c33c885900d6))))) (q (q (q (q (w 0x1adc34982b1055e 0x128c159865a8367 0x9a40d980310cf2 0x5bc0a284950e1e) (w 0x1ac03285968367 0x1cbc2c485f28383 0x39403b809b014e 0x1c6c0e085d1161e)) (q (w 0x14940f681330dc6 0x283c157865b0cf2 0x7f414e86930562 0x5140d98283092e) (w 0xeb2015c02b02de 0x18542e786f307fe 0x39608081070e06 0x2ac19680cf000d))) (q (q (w 0x4e439881991c02 0x165c0e081e3006e 0x38c32d86790de6 0x1a4c15882af01b6) (w 0x22c13a826b01ca 0x22e01584950e1e 0x19e42cb80b70361 0xabc07180e10cb6)) (q (w 0x22c01586930562 0x1bcc25d87228117 0x4043818615019f 0xae01580d70116) (w 0x185438180d7019d 0x14cc3ed408b8202 0x39604580d9019f 0xa1422a88fd18f9)))) (q (q (q (w 0x3642998c730502 0x19e424786b70e1e 0xac3948693055e 0x36607282b10cb6) (w 0x56c66d831b11a5 0x68449e85330e46 0xdc09c8bfb0e62 0x38437981c10b2e)) (q (w 0x19e424780d901c6 0x1a4c15882af0cb6 0x15bc2b3870f01ca 0x36601587290022) (w 0x196c33c813911c9 0x165c34982b1055e 0x38c070808b04ea 0x36401587290e1e))) (q (q (w 0x374134819c8117 0x7b40f181c10416 0x22c06c870f0062 0x3760158729091e) (w 0x2dcc38d809f0a89 0x200403989970dc6 0x123c387826902c2 0x4142f980d9038a)) (q (w 0x19e415786930e06 0xae015872901ba 0x125c398840510a1 0x1c0c30a85cf0056) (w 0xabc3498101020e 0x442b080dd0cf2 0xc433c402b8116 0xac32d82b30562)))))) (q (q (q (q (q (w 0x22e6ba82928057 0x12c4288857513ed 0x71a06cc469096a 0x194465040dd891e) (w 0x34440b9802b0036 0xae0e2809c8037 0x30b41fd8133064d 0x3164299827f1242)) (q (w 0x6e00d8702813b 0x7e018825f003d 0x7146ac8bc31629 0xbe2072c031091e) (w 0x2ec2c2414585ca 0x17d464585f082df 0x17dc0b9c5830b0e 0xeb42d8419d8afa))) (q (q (w 0x70662d8c588367 0x9d40f484e104a9 0x343429987810292 0x3d418841c7852a) (w 0x11cc17182fe83fb 0x119408d89d90052 0xa542998275117e 0x46e07d8ca503d2)) (q (w 0x1bf40a1856513a1 0x81e406866d0e0a 0x81c285857f0ef5 0x2dcc0ab811b0136) (w 0x54c0fe819902ce 0x7a426884d90292 0x14dc085824f18b2 0x11dc14a82c70456)))) (q (q (q (w 0x16d4652848f0922 0xd2208dc0311a9e 0xa5a0a9ccd90972 0x1f20abc4b90986) (w 0x46c0b088fb02a6 0xa5416380310b6a 0x11d444f411b8ebe 0x1a9a0a9c27f164e)) (q (w 0x1ab4038869b1652 0x27c0a981c7033e 0x14dc12785e116ce 0xa541638d0d0a66) (w 0x140c009800f0012 0xd24018810b0cca 0x54e08d82d905ae 0x1ad203ec03100f9))) (q (q (w 0x123c18486ad0652 0x1f4127815316ce 0x3c00983490d76 0x46c16c800905ae) (w 0x14dc018810b058e 0x287a03ec2950a66 0x6f40db81e909c2 0xa54299807d038a)) (q (w 0x71414a8c5880fb 0x24840c587968237 0x6f40f4811b0a66 0xfd45da81c08237) (w 0x14cc018811b058e 0x62208dc07d052a 0xc403e811b02c2 0x19dc2c3866c80fb))))) (q (q (q (q (w 0x54e0ce85e88237 0x7744a280470035 0x1e44268810b019e 0x11e29980310312) (w 0x6762dc882d0ccd 0x81441e8c970365 0x67e4a2801b1942 0x67c327834b0915)) (q (w 0x34443a1810b033a 0x1b1439a8220833f 0x6ce01a85c50e02 0x5cc2c38c970de1) (w 0x67c2b0811b0366 0x6c03e810b020e 0xfe40ad85331aea 0x5b416388a904b2))) (q (q (w 0x5c44ec8127052a 0x27aa0cfc0310312 0x6ce374881f0706 0x161c1e88a530de1) (w 0xc408d81b302e6 0xcc426682f11942 0xcec00880f5081a 0x6c02380e9033e)) (q (w 0x35d43a1810b128a 0x27641d38d1100fa 0x14cc3c885130a22 0x49c0b888a904b2) (w 0xc40c4816d058e 0x13645e14047852a 0x14cc018879102da 0x379c5e1416d852a)))) (q (q (q (w 0xa5401889d919b2 0x50c27841898242 0x25ca0cfcb230cda 0xcec2a0819d0976) (w 0x67c008834b107a 0x2dcc406857708ee 0x6243da83f901d2 0x2ccc6c981c902ee)) (q (w 0x35c03e80310216 0x11c082816d11f2 0x98a0bbc2950a66 0x9fc0ab81770732) (w 0x11c082816d11f2 0x14cc01881270242 0xa543cd4047852a 0x2520abcc8b008e))) (q (q (w 0x832040c3a90102 0xe84290409584a2 0x2bbc59f814f02a2 0x20404a817783d2) (w 0xa5408085330502 0xa5408081768103 0x41c6f340958a66 0x25409181fb1666)) (q (w 0x2066458c930102 0x5441d38a6f1a0d 0x13940f48b3f029e 0x11c03e81010102) (w 0x1f402382928103 0x5a204ac2950a66 0x28cc04a8a430016 0x55c04082971462))))))) (q (q (q (q (q (q (w 0x1f414a85330062 0x14cc5104081808e 0x2cca04ac047052a 0x25603e809517de) (w 0x184a061c56d0185 0xd4403680f500ce 0x11cc16f832f0666 0x1f414a89d907f6)) (q (w 0x20345b9858b008e 0x1f401a80c3012a 0x3014018810b0102 0xd40618b730ee6) (w 0xc4085808100fa 0x17c404f8676808f 0x16c424e85ec812b 0x12742dc414f8bea))) (q (q (w 0x53c04f867b0ce6 0xd40618047012a 0xc4085808100fa 0x30c0838307020e) (w 0x2dcc018810b006a 0x11e03e8081101a 0x441a584170409 0x2dcc03e8031008e)) (q (w 0x137c4d040478102 0x30e018834b020e 0x17540b98d150bcd 0x53e080808116e6) (w 0x4042fe8d150cd5 0x53c04f88110062 0xc4085808116e6 0x53c455866c829f)))) (q (q (q (w 0x19b20a7c0310216 0x1dcc382856d1136 0x2045b980c3006a 0x5460a7807d0062) (w 0x14cc11a89db0da1 0x1dcc0988995042a 0x2dcc02380c3006a 0x1f4018810b0102)) (q (w 0x2a7c364407d829e 0x1f441085c903ae 0x2045b98047020e 0x75c2f1407d82a2) (w 0x17b40a78773132a 0x2045b9804700fa 0x199a03ec0310216 0x1f43398b2903ae))) (q (q (w 0x2dcc023814f02a2 0xc404087730216 0x179c1e986f4808f 0x1f61db83b90706) (w 0x7a4149827510b9 0xa5429981d10942 0x11e08280468103 0x30e37f85870a09)) (q (w 0x53e64e857d0c7d 0xcd407485b50811 0x1d7c26c87b519b2 0xa5424b87bf1466) (w 0xc449c880d0a66 0x14d400d40e980aa 0x55e0ad80e882a3 0x5a637e857d0e3d))))) (q (q (q (q (w 0x322c35e857d0d49 0x15f437c417380aa 0x4c40b441778e26 0x174c2be85c48313) (w 0x67e147814e833b 0x19b4408857d10d1 0x20820d9c0550062 0x2043cb41b7911a)) (q (w 0x125c0be81570396 0x20602a815b1016 0x281c14b85f91bb9 0x1d7c24685b500ba) (w 0x3cc0408b330fea 0xa540238c87092e 0xc440581050a66 0x20602a815702b6))) (q (q (w 0x9ac0e0c345058d 0x77402a85610ab6 0x7261df80fa838f 0x72405c8141005d) (w 0xa9c28c83e10986 0xa0c0a782c10896 0x414645803111f6 0x276c2bb8475020e)) (q (w 0x71c017c0550a6a 0x56c0d981690262 0x1540ab8c8b02fa 0x1fd416341418102) (w 0x154018826b04f2 0x69447c814e838f 0x145434441fd80aa 0x4c1e281c907ba)))) (q (q (q (w 0x9440fa879312da 0x15d41368bd9058e 0x5042a481c703fa 0x204645815b0062) (w 0x7020a0c05502ae 0x1542b0855b04da 0x7f20e0c13103ba 0x71c0b481c10a92)) (q (w 0x204645815b0366 0x37e20e0c05502ae 0xe8c1f582e3061e 0xb0422582a70a32) (w 0x322c14188f903fa 0x22340b441c780aa 0x9ac163822b0393 0x5040e08535038e))) (q (q (w 0x6cc2b0855b03ba 0x204645810502b6 0x12d20a0c05502ae 0xcfc383835907ee) (w 0x15842ae855b122e 0x63c2bb81010062 0x9fc148814f0896 0x276c211805308ea)) (q (w 0x67429a815b0282 0x55c0408c8b020e 0xa440cf41c180aa 0x3cc0ff419f80aa) (w 0x67c13f827d01c2 0xbc417a810b0a92 0xd0c02a8c8b0062 0x1574211818f00a6)))))) (q (q (q (q (q (w 0x7040b48107033a 0x55c0408c8b0282 0x1520fec15b00aa 0x325c37b415382a6) (w 0x54c0d981c10036 0x204645857d020a 0x6a102c05502ae 0x16d437b8aa91752)) (q (w 0x27c0e881cb029e 0xebc6d381b302a6 0x55c0408c8b020a 0x816102857d00aa) (w 0x67c163856d0f5d 0xc42b0855b163a 0x322c0828153013e 0x55c0d980550102))) (q (q (w 0x5c58b4207840a 0x7740f0827d02be 0x6c10a82170466 0x53c2da81f71552) (w 0xb0c0e881cb0312 0x15842ad848d040e 0x54c04f817702e6 0x1540408c8b020a)) (q (w 0x56c06181570366 0x106400d4017840a 0x210c374818f1552 0x7440e5814f0b6a) (w 0x404102801703fa 0x1540ab80811916 0x68c0c48182802f 0x157421181fd00a6)))) (q (q (q (w 0x41c0ce81b30ac2 0x1540ab80811916 0x3cc42a8b1682bf 0x111447040f581ea) (w 0x53c100851902e7 0x15464582c50396 0x3d413e814102ef 0xcc0cf81690276)) (q (w 0x14d4533801b0a92 0x30c0d9815f13b6 0x41c082817d02b6 0x5c08581571916) (w 0xce04080550062 0x53c55481770035 0x5a42da81410396 0x6cc02a80811916))) (q (q (w 0xfca07ac0c302ae 0x38c35f897f031e 0x14d406b80e101e6 0x42c2ac827f04fa) (w 0x4044218031002e 0xcc2be815b0dee 0x1540ab80811916 0x5040e880f4802f)) (q (w 0x1522019c15700aa 0x322c161819f0382 0x206040805502ae 0x5e0408033002d) (w 0xc4336857d0cf9 0x5a41d5803380aa 0x24c2bb40818346 0x15842ae817e8127))))) (q (q (q (q (w 0x4c441040f58346 0x204645881101ea 0x20602a8031002e 0x350207ac1a30301) (w 0x20449c413b887a 0x34e00580d28283 0x12943df8a331486 0x5ec02a80310a66)) (q (w 0x504040817d101a 0x5060b988208103 0x20442b0855b036d 0x77464580550062) (w 0x20402a82c70456 0x1ed40f880e882af 0x154406825703f6 0x1e4428983c482bf))) (q (q (w 0x11c4e681e9010a 0x57c0fa87930a66 0xc40ab880d04ae 0x20402a82c703f6) (w 0x15842ad81c8810b 0x204163822b0066 0x20604281dd00aa 0x21602a82951271)) (q (w 0x71a0abc29500a9 0x7440828549005e 0x9a4136826b033e 0x20404281571016) (w 0x672017c17d00aa 0x123408384230992 0x15842ae81d1163a 0x4c402a880b002e)))) (q (q (q (w 0x37c3d940818066 0x202c02780530846 0x5c2b0855d030a 0x2040cf404f833a) (w 0xeac0b4408582d2 0x202c12882c70346 0xcc00b8055010a 0xe24423810a81bf)) (q (w 0x131c2658575009e 0xbc01885610ab6 0x13e02a81cb0066 0x54c02788e10035) (w 0xb1c082822b0a22 0x53c09881cb020e 0x10e422585b502d2 0xcc40580c3088a))) (q (q (w 0xce06f808500aa 0x63c22f848d095d 0x15742ac845d08b2 0x5a40e5842d0186) (w 0x5c25b8549029e 0x37c02a880b0186 0xd640ae404f8066 0x276c25a8423031e)) (q (w 0x157429a827f03e2 0x13c00d8033005e 0x53c083819d0396 0x15404280df0102) (w 0x133c00d403382d2 0x4840848d92809f 0x2066458031024e 0x21635385830d75)))))))) (q (q (q (q (q (q (q (w 0x2ff206fc75f0035 0x41402a41098542 0x154152810882a7 0x14cc0d482928213) (w 0xbc0be803102a6 0xcc02a8c8b0212 0x22e299808a8213 0xc440881411239)) (q (w 0x20820a0c0551916 0x156422f815398aa 0x15464580c30aba 0xcc1be89610036) (w 0x258400d8141002e 0x30c1be848d0212 0x281429541098066 0x41c0fc41418962))) (q (q (w 0x15842ae818500a6 0xc440888210262 0xcc64580170212 0x5c07a403380aa) (w 0x2c1407983c481eb 0x1e440b685550a26 0x321c067829302e2 0xb1c4068259008e)) (q (w 0xcc017817d00aa 0x285464341098aea 0x3d607a81088263 0x24e2084c17b0035) (w 0x24e207ac03301ea 0x18d400d41578066 0x35542c38c9c82bb 0x3d414a815682bf)))) (q (q (q (w 0xcc40640f580aa 0x5a615087be82af 0x25fa0b6c10700a9 0x11c0678a4901e6) (w 0x14c36685b51006 0xeac37e40538b9a 0x5c0be85870e6a 0x1540b680310236)) (q (w 0xbc02940178066 0x24e400b816d01ea 0x5e019815700aa 0x1e5a017c5330261) (w 0x5e0198939002e 0x15412b8251029d 0x14e02e89708067 0x21424785330281))) (q (q (w 0x5c01a880d038a 0x6a042c0550ac2 0x214c0ad875f18aa 0xc42ae85591042) (w 0x123c02a81c50186 0x117c2b08017006a 0x6a07ac80d010a 0x2c9c3af815b02a6)) (q (w 0x30c042845f01ea 0x1564406848f1002 0x158400b80350aba 0x584074408580aa) (w 0x57c2b08017006a 0xd461e853302d2 0x2146458561002e 0x21602a829500aa))))) (q (q (q (q (w 0x71449c40c39016 0x1542b08017006a 0x21449c40e9810a 0x3d4247857881eb) (w 0x5c01a803101d2 0x30c04280550ac2 0x21458e819e81d3 0xd42478055038a)) (q (w 0x3d40618561002e 0x2140b080328237 0x3d408d880101d2 0x1542b08017006a) (w 0x1c443b140178186 0x15600b8ca08067 0xcec008849110f9 0x5c2538695050e))) (q (q (w 0x1204392408580e2 0x4465080c38e3a 0x3a600b80f90676 0x12440388ad50341) (w 0x3a433d833b0022 0x216042827d03ba 0x1bc680802713b9 0x279c0c689dc81eb)) (q (w 0xc35d849101c2 0x63426b8085004e 0x21407089e701d2 0x682074c6bb0922) (w 0x3840748d0100d2 0x24a2034c491010a 0x26c034408580e2 0x384042807101f6)))) (q (q (q (w 0x3d607a85a481d3 0x214034809b0fdd 0x1dda034c0e901ea 0x1daa042c069055a) (w 0x1a404280970066 0x169405a83de8067 0x37343b581ef1756 0xab401980e30eea)) (q (w 0x3bc50880698eee 0x1bd2042c0170066 0xa5405ac733006e 0xa0c04282af00c6) (w 0x2161c3867b0a6a 0x2574074c06b0ba1 0x1bd207ac005010a 0x3162998733018a))) (q (q (w 0x1a407a82830a46 0x3d600b803301de 0x1c9456788450de9 0x21400d80330e3a) (w 0x23c35d8ab903ba 0x1f207ac0f50b4a 0x1b9404d80a705ea 0x1b443f980cd0fde)) (q (w 0x6c38e80690066 0x2d203ec08501ea 0x5d203ec07d0a66 0xcc077807d00d2) (w 0x31203ec017010a 0x3bc03e8285007e 0xce00b80690066 0x1401f877d1a21)))))) (q (q (q (q (q (w 0x5c50840698016 0x2d600b884080fb 0x31636985270d95 0x31417a8d8d17b9) (w 0x28cc06981f4818b 0x3be299816881a7 0x22d2043c017010d 0x138400d40f5802e)) (q (w 0x4c6263801a8237 0xaf20a0c77d0035 0x5c15f414f802e 0x55e25b839282a7) (w 0x2c8a0afc017080d 0x14c400d416d802e 0x5ce26c801a82e3 0x6a0bbc0170a11))) (q (q (w 0x12dc1ca417b8712 0x6061c6801a82ff 0x10920c1c4c30035 0x5c29e4185802e) (w 0x63e0f7801a8313 0xae20cec1f30035 0x243400d419f802e 0x6ce492801a8353)) (q (w 0x6a0dbc0171339 0x23d400d41c192e2 0x72625b85a8838f 0x6a0e5c0171371) (w 0x12dc51a41e18b56 0x7c64e5801a83df 0x6a0f9c0171775 0x12dc3f941f59552)))) (q (q (q (w 0x7e6578801a83ef 0x6a0fec4b71475 0x1d5400d420196a2 0x81e58c801a840b) (w 0x309a106c8030035 0x24d400d4217896e 0x8ce50c801a8443 0x6a11ac7b50035)) (q (w 0x12dc275423f941a 0x94625b8e00849f 0x6a12ac4b718a1 0x31dc00d4257994a) (w 0x9a666c801a84b3 0x6a136c5990035 0x5c46c4271998e 0x9de00b874484e7))) (q (q (w 0x2a0a145c4b71a5d 0x5c20a428f802e 0xa5e00b874e8527 0x20ca150c4b719b9) (w 0x12dc6e642a5896e 0xaa625b842e854f 0x24b2156c4b71bb5 0x30bc00d42b9802e)) (q (w 0xafe6de801a857b 0x20a16cc4b709d1 0x12dc4bf4083802e 0xbce25b873a85c7) (w 0x6a028c01700a1 0x12dc06042f7887e 0xbe600b88508183 0x6a02ec05d0035))))) (q (q (q (q (w 0x167c00d42ff89de 0xc264de801a860f 0x6a186c017072d 0xd2400d430f870e) (w 0xc9e404801a8623 0x17aa194c3e70035 0xd3c00d432f802e 0xcfe25b84a2866b)) (q (w 0x12621a1c0170e7d 0x5c03a4345802e 0x61e0c3801a80eb 0x31c21a4c4b71a21) (w 0x12dc228434f896e 0xdd600b864686b7 0x6a124c2490035 0xb4c00d4117822e))) (q (q (w 0xdf625b8a1c85a7 0x2ac211ec23d0035 0x76c00d4381896e 0x79e0f3801a83b7) (w 0x6a11dc23b0035 0x73c00d437386e6 0xd061a0801a839f 0x6a078c0f10035)) (q (w 0x11ac00d430b8616 0x17e00b805e870b 0x1e321c3c0171231 0x80c00d4389802e) (w 0xb86170801a8407 0x6a1c6c3e90035 0x12dc0ba408d811a 0x2f8400d4017802e)))) (q (q (q (w 0x27625b809c82eb 0x22a1c9c3990035 0x14c00d408b896e 0x6e042801a80a7) (w 0x152042c4b701a5 0x9c0ff40d389f2 0x2e40028577102e 0x44c06b807883ff)) (q (w 0x60c38c812c80f3 0x15d412b81f9023a 0x5ec0c984910b6a 0x4b4421816c825b) (w 0x4d4248875d00f2 0x23141be837f0796 0x9c22d8afd000a 0xdc56040798006))) (q (q (w 0x27cc5c7412d956a 0xbc402a8b5f173e 0x4b41f283c7026b 0x64e2558113021a) (w 0xce40038a2b19fd 0x12c23881e103ea 0x14619835b106e 0x123c2da85750012)) (q (w 0x12e00184910646 0x12c0398135169d 0x2e43ae840f0326 0x1e4089847700d6) (w 0x124424784ab06f2 0x7a40b081988097 0x3bc3ea8c3d14ee 0xdec47440ef852a))))))) (q (q (q (q (q (q (w 0x4341f280ad14b6 0x1ac3ae800501de 0x2b603c848f0aea 0x2ae01880ab0219) (w 0x1e405580ad0095 0x62c490404b8eba 0x144c12781fd058e 0x123c03c80ef07ba)) (q (w 0x1462056c06b0aea 0x123c0de82c501ce 0xb1c039805481df 0x2b4077819904de) (w 0x44c23b80b91ae2 0x2b657e806b00f2 0x13c1008a7708d9 0x43405681f51046))) (q (q (w 0x2ac025895707ca 0x15d405c875d15fa 0xa2025c0790b6a 0x37741f683bb062a) (w 0x1ba401b87068053 0x154055c2b9009f 0x44c01483a30b26 0xfc437440298062)) (q (w 0x46c53b40ad852e 0x164c3dc8b330702 0x1403980ad1086 0x28c1e2837f0226) (w 0x1dd401483c705f6 0x1e402581050062 0x15d423b848f0922 0x1ac05c875d01ae)))) (q (q (q (w 0xc43ba805515fa 0xa6025811308ee 0x1dd4051c47700a9 0x12ec55a40ad8226) (w 0x2b43a58a870ff2 0xa9c02a40ad81ae 0xa40568525038e 0x11dc05c875d0096)) (q (w 0xa603c8afd0226 0x2eac0fd82751309 0x287c096404b844e 0x2b940dc813b00aa) (w 0x2b613582750332 0x15409682991501 0x66413f8ae50372 0x95c1c08ddc81df))) (q (q (w 0x4b45408c591686 0x37740ab82568237 0xc3ea8b43000e 0x69a09ac575000a) (w 0x46c09a8843052e 0x46e3ba80050006 0x9bc08d802d02b1 0x2b4077818b02c2)) (q (w 0x113c025877504c2 0x16d423b85750eba 0x2bf40898491091e 0xa4083810300f2) (w 0xf12025c06b0172 0x255a056c50f036a 0x2b41c081590a26 0x2b60028c59041a))))) (q (q (q (q (w 0x2e3a077c11300a9 0x3bc5af8b9f0836 0x124423b8843025a 0xb417d80ac81df) (w 0x1efc1c080070792 0x9bc0778c59041a 0x35c002818b02c2 0x124424785b50aea)) (q (w 0x39c2df8006805b 0x66413f8ae50372 0x15d457e875d005a 0x41c4e08079091e) (w 0xa4081804b00d6 0x280c28c402d8172 0x6e4073813b000e 0xb413a819915ca))) (q (q (w 0x1e42478afd1382 0x2e401481070206 0x327a016c04b00d6 0x9d40cc81b901a6) (w 0x71c5d5832d0482 0x12c01682270a4a 0x11dc08980790052 0xa603580b915fa)) (q (w 0xa6014806b03fd 0x152016c2af00c5 0xb402a404b879a 0x5343d28bb480f3) (w 0x7145ec8c111ab2 0x48442740ad891e 0xd4c0f78c9481df 0x12cc25780e50666)))) (q (q (q (w 0x3bc082810717b2 0x71424780ad1002 0x265c0b085a281cb 0x123c0e28bd90062) (w 0x2d7401582528237 0x46c06084ed00aa 0x3bc17f834901ca 0xc4056880100e6)) (q (w 0x123c0e2882517b2 0xfb44c640ad981e 0x504170817305ba 0xcfc2da8a1f020a) (w 0x1f54067816102ce 0xa42998497052a 0x1f1414140cf815a 0x152072c151040a))) (q (q (w 0x4d63ba811b8852 0x53633580370cf9 0x1ec408980ab0269 0x33c056803102a2) (w 0x5a09ac105020e 0x2e2a060c0c10eda 0x1c43fd84910a3a 0x3020acc02915b2)) (q (w 0x2b401881590156 0x4d40828107019e 0x3061a4811a8157 0x4d627e81850cd9) (w 0x3040c5c185009d 0x4044218031026a 0x2b406781070956 0x1bbc01b87268183)))))) (q (q (q (q (q (w 0x404421818a826b 0x2b406781070956 0x113412482848317 0x2e54116851f0306) (w 0x20dc0a882ef1456 0x6d60e180548327 0x66456e84d10311 0x11c40c981470f8a)) (q (w 0xa1c14882c10586 0xde4082802901ca 0x210c0da805d070a 0xe342da80f10226) (w 0x3040a8818b0202 0x2b421480ab020e 0x1ab2055c031019e 0x2ac33286a716da))) (q (q (w 0x10a40c58113036a 0x56406780ad0062 0x3cc3f840ab8062 0x221435f40ad8156) (w 0x2b43e28115190e 0x1fa42d786430c4e 0x35c07080e30826 0x152055c0290156)) (q (w 0xb42ca80ad8a02 0x16bc31384831546 0x2ac3a686430c92 0x306071802901c2) (w 0xb4067c48300a9 0xa432186270156 0xf32079c0290b5e 0x15405980c10ff6)))) (q (q (q (w 0x3ce07980ab005a 0xe9407582090131 0x2461e280910196 0x15dc0ca8a6d16a5) (w 0x8140c080908133 0x1654048c0b3033a 0xa4079850109fa 0x1d3431040cb8182)) (q (w 0x3ec014809881d7 0x1e7a04cc0c10166 0x30407d817d019e 0x14cc33a812d1ae2) (w 0x30405580910132 0xa1c0cf40998166 0x28e4115819104fa 0x90c00f852503da))) (q (q (w 0x3ac05980fb0132 0x44c06080290196 0x230415b89988133 0x2e7c0e18b5f1762) (w 0x32e09681a300aa 0x2b742688a9d0815 0x1543ba81c316be 0x3458780cb0332)) (q (w 0x2ed418f847705d6 0xa6c02287b10aee 0x2ac096876f01da 0xa140d2811300ca) (w 0x3340b38283050e 0x11601480c10132 0x176c33b86390cd9 0xd8402a82af14f6))))) (q (q (q (q (w 0xaf400d877500fe 0x10a42da800d161e 0x2a405587b1023a 0x303c0d281f70226) (w 0xa7406687ef00ca 0x2640b38283008a 0xa409f401b8182 0x33400d80650aea)) (q (w 0x6e060809902ce 0x32014c2f90ccd 0xd2022c1bf0372 0x193204cc56f090a) (w 0x30632f8035006e 0x5b2065c76d00a9 0x15d421040cd87f2 0x21a067c5550aae))) (q (q (w 0x121c02a40878676 0x236c4e78d7e81db 0x15a44ed805281e7 0x42c27e817108d2) (w 0x3492029c20f0a06 0x320c02a41158a66 0x4fe07a8432825b 0x1520a3c48900a9)) (q (w 0xb402980130576 0x4fa0acc3491916 0x33c48f83050376 0x14c094820f0a1e) (w 0x138c1a48c8b005a 0x8d42ab81590aea 0xcec02540cf88d2 0x14c60e80cf04b6)))) (q (q (q (w 0x8d41a48c8b005a 0x12a067c2ab08d2 0xaac23482350692 0xb4029825b0676) (w 0x5b4353413f9916 0x28041b5804a82b3 0xfe409f83cb02b2 0x8d40168349019e)) (q (w 0x14c23481291916 0x4b4219404b8556 0xd24040802d126e 0x33e0258053041e) (w 0x236c085823105a9 0x4fe10781130286 0x1544268805300aa 0x11a415580cf02e2))) (q (q (w 0x24dc2198c83005a 0x320c03e820f0096 0x14c10789370866 0x12e040802d0096) (w 0x322c6c9810504c5 0x1f60908127041e 0x1e2040c09900a9 0x1e61a4805300fa)) (q (w 0xa74641854f0865 0x6ec03040cf8d5a 0x1e406784890866 0x1e6299807d041e) (w 0x35fa067c23102ed 0x11dc0168055027e 0x1c92090c07d00a6 0x1542228099019e))))))))) (q (q (q (q (q (q (q (q (w 0xcc42a780f3095a 0x313c1d3840d05be 0x12c0298469053a 0x454299807d005a) (w 0x236c040404b8242 0x19fc14e854f0d1e 0x1f401680530096 0xa7411a404b8a66)) (q (w 0x12e03c84690096 0x14cc02584d108ad 0x14e05580468097 0xd203cc0b31589) (w 0xd640af405f80be 0x2066b8801680fb 0x532055c04f034d 0x2dcc5d440b38566))) (q (q (w 0x16bc18d8626819f 0x35c07087e9175a 0xf4443240f38692 0x48601b86ea822b) (w 0x15209fc48100a9 0xff437541598a4e 0x486090863e82ef 0x14cc3dc83f9175d)) (q (w 0xdc1c1831b0e2a 0x1494315870b0dd6 0x4454083e30442 0x49421e84370ace) (w 0x1540c0c1290256 0x62e240870a8313 0x7041e583f91335 0x2c3421d8439064e)))) (q (q (q (w 0xd2437d8129024a 0x1c2c29387150256 0x60414384d28327 0x88458687110ce2) (w 0x10f41a4812b0326 0x34340928129086e 0x64e38585270e2a 0x62664f84f90312)) (q (w 0x327c27c818b0169 0x4a4092863f0302 0x1c2a0cac6eb0256 0x2b464f40998132) (w 0x4ac0928bb50132 0x19c40c981810252 0x10dc0ca81510442 0x4a40c440ad887a))) (q (q (w 0x1c220c4c12b024a 0x276c08e419589f2 0x10dc0c4817103e2 0x2b605682ed087a) (w 0x2b6056818b0e11 0x47665583e51381 0x8820c4c0bd05c5 0x62e21e8437032a)) (q (w 0x13dc36d811d0e21 0x4760c586710a06 0x2b4386801b00bd 0x17e0c98181023a) (w 0x18fa056c5330f71 0x1bec1fc80ad02ee 0x2b6092812b0252 0x4ac1e58cab0099))))) (q (q (q (q (w 0x7cc02f8129024a 0x13637d80ad0dd6 0x4a4092812b03d1 0x1404384405f809a) (w 0x2b602680310ce2 0x4762ba87c70099 0x2b408e80990169 0x17c31f86eb006e)) (q (w 0x2660958129024a 0x313410b8a451955 0x1c2c1fe80990e1a 0x18fc29181510dd6) (w 0x4ac094812500be 0xcdc12380548133 0x17c090411d8e1a 0x4740958129024a))) (q (q (w 0x7541bb40ad815a 0xbac17384ad17b2 0x134056843b0872 0x1c2c29380a2823b) (w 0x327c280805f0c7e 0xacc09581250252 0xcec08e848f0ca6 0x1340188671015a)) (q (w 0x2b404c89da809b 0x13637d804d0d8e 0x17e19d817f030d 0xcf2043c0f9010d) (w 0x266026814506da 0x16e02d836906a1 0x16a056cb730769 0xfc02a405b809a)))) (q (q (q (w 0x4866738054823b 0x15d423b8d4f1386 0x496174833b0022 0x4a619d80110195) (w 0x4ae1fc82030385 0x17e05d808900bd 0xc8200ac2770029 0x516283839105d2)) (q (w 0x5de02f8089075e 0x60619d801106e9 0x13f437f813f0df9 0x1c0404c817b0cda) (w 0x1e402181130302 0x8bc0bb810b0782 0x4433686870bd2 0x1e602f82d70676))) (q (q (w 0xdfc04d80ad0215 0x4bc45140ad80be 0x10c02a82151906 0x441b383470642) (w 0x5de2b4848d0676 0x24cc01a803d0029 0x5dc00ac61706aa 0x22404d833b0022)) (q (w 0x15a405683c10172 0x4400a403d891a 0x4b401a40158676 0x13f412e828d015b) (w 0x5ec2db8517120e 0x541828367073a 0x4405c83bd0782 0x17c04482d70676)))))) (q (q (q (q (q (w 0x56026803d091a 0x141c03680250655 0x22400a803d817e 0xfa00ac48d00be) (w 0x4400a856310fe 0xd3200ac09b0676 0xdbc2dc814f04ee 0x1884033804306aa)) (q (w 0xcec00880b90782 0x4b6246805f0112 0x2fc1e8807d09b5 0x542ed812d0216) (w 0x123403c805f0112 0x17c044803c802b 0x8bc2eb403d891a 0xf0428d83c30c42))) (q (q (w 0x1fc01e80b9077a 0x17c04480150456 0x1a5c41f886c802b 0x13f424f801104b6) (w 0x2641ac868502f6 0xef41e0873906aa 0x1f8c246807905ae 0x5433080890676)) (q (w 0x23fc085403d80be 0x542ee8661007a 0x5603c805f06fe 0x2b84321857b0c41) (w 0xcec008859b0e72 0xf605c805f0112 0x4aa03ec1130251 0x3241b2818508c6)))) (q (q (q (w 0x70a04ccd710eea 0x29bc1018b07084e 0x35c45af877501fe 0x35c40bd82ef0132) (w 0xc7403e8b5f1762 0xdfc16b83bd007a 0x5403c831900be 0x141c1904015809a)) (q (w 0xe4201ec05f002a 0x5401e807985d2 0x2240a240158112 0x276c094403d80be) (w 0x32a03ec03d0226 0x4407b8355060a 0x44c1e082d70676 0xf403e8575009a))) (q (q (w 0x1884280859480fb 0x2d7c10185a08133 0x40453781010eea 0x1f404c831d05de) (w 0x2241bf82d70392 0xef405c831900be 0xf400a81130782 0x135c0564015809a)) (q (w 0xc8403380431ae2 0x44c00a82e902f6 0x2e402f833b0022 0x9ec1414015807a) (w 0x29ac67388db0652 0x15a01ec04d0a46 0x353c26b80351906 0x10c033833b0022))))) (q (q (q (q (w 0x414063803d0642 0x5fc02f80a505ae 0x1e419080430082 0x5604480150152) (w 0x941c882e50605 0x47201ec0890782 0x18842ca85010912 0x17c04482d71572)) (q (w 0x5401e88ed006a 0x482020c33b0022 0x28a03cc33b0022 0x19c1ab833b0022) (w 0xe4203ec015007a 0x84c0c18b3d024a 0x5e464940a3807e 0xd040fa837304ba))) (q (q (w 0x70c026817304da 0x16c06481ad0936 0x353c5d880a902f6 0x28c03e8b9f0eea) (w 0xe2c1a883590b6a 0x22416b806706ae 0x23b401a89c900be 0xcec0088015007a)) (q (w 0xe441ce812480b7 0x2e41ab838b167a 0x22402d804100da 0x10601e801500be) (w 0x17c6b8847700f1 0xe042ba848d1386 0x1040ab839b05d2 0x51c2ca405b8112)))) (q (q (q (w 0x16c1ab80670132 0x1041a4817f0172 0x5401e88ed006a 0x17c044833b0022) (w 0x3246e281c2802b 0xf62058bb1173e 0x1a006c04d0019 0x1345154007809a)) (q (w 0x16e0268a7c8083 0x8a02fc04d1859 0x13463d4023809a 0x1e6026899680db) (w 0x16da03ec04d021d 0x1340aa4089809a 0x28e02688e48133 0x82a052c04d039d))) (q (q (w 0x13410f40a9809a 0x276026809c815b 0x102a022c04d0089 0x17fc383404d8062) (w 0x1c0419d8011009a 0xac37440b98dfe 0x14c38380b9017f 0x1c1c05f80aa8173)) (q (w 0x13602980b9009a 0x1da055c0ef08a5 0x8e09382410046 0x259205cc52f0d41) (w 0x56205fc2cf059a 0x1d1c32240c78902 0x177c62486008197 0x404352869d0d7a))))))) (q (q (q (q (q (q (w 0x3be00d8053020a 0x149c1a480df0d79 0x1aac28080ef01da 0x4fa076c48f0d5e) (w 0x1404076802d0172 0x1a076c6af0d56 0x2a4025806f1962 0xd240f586bd0282)) (q (w 0x1abc1648527007e 0x1a64107851d091e 0x1204280805501da 0x3b400886ab0d5e) (w 0x140435784810196 0x12e16882cb0d56 0x154054c0b90d5d 0x12c359847f0566))) (q (q (w 0x140435540b98c8a 0x1aaa05cc0b90197 0x3bc01640ed8e82 0x11e435740b98172) (w 0x2e402586b300aa 0x2fc35e404b8152 0x12e065804a8173 0x2fe16782cb0765)) (q (w 0x31a065c48f01bd 0x1af4357803709fe 0x1aac34e86a10196 0x122405480568197) (w 0x1a7427f80cb0c8a 0x1aac02586630062 0x191424484c480af 0x12c3318171176a)))) (q (q (q (w 0x289c02040cb8d56 0x1060b981710406 0x32c27986b90856 0x1a8416782c9059a) (w 0x1a8405c80570d56 0x1af202bc0a90d4a 0x6141e583fd0406 0x174352835d036e)) (q (w 0xcec02b86b30d42 0x2e60258663030e 0x54405c85b50119 0x3b205cc04b0cc6) (w 0x2e435c82d10596 0x5ba02bc0570d66 0x1aaa05cc1b70796 0x13ec05f40cb89f2))) (q (q (w 0xb4425f40bf80ae 0x3e4076c057059e 0x177c05387c903ba 0x2fc1e783d10d72) (w 0x12c331805709f6 0x2a406580ec817f 0x110a054c05703ba 0xb4416586ab09f2)) (q (w 0x2a4114812f00ae 0x198c05f869d0176 0x1aba025c6a50096 0x12e355804b0902) (w 0x15e011832d00d9 0x1a020c05d0081 0xf6c0b64007865a 0xf141d08ddc80db))))) (q (q (q (q (w 0x2fe2da82be8153 0x352065c17d070d 0x2c7201cc0310072 0x35602981c5091e) (w 0xcec06a82930099 0x40408380530022 0x356018801b0216 0x2ae24782650155)) (q (w 0x2004055806100f1 0x41402980d5015a 0x186018848f038a 0x264203cc0b30181) (w 0x176a055c03100c2 0x2b66d485d90566 0x1e2059c2b30cf5 0x22a06ac03100c2))) (q (q (w 0x1e5c19a80930276 0x14cc14a8b3303d2 0x184055878f01aa 0x74459980788117) (w 0xc403080ab0116 0x2ccc042802e80c3 0xc40b4801b00e6 0xbe14a853300c2)) (q (w 0xbc042c01b00f1 0x3624128402f8062 0x18403981071666 0xc4042802f052a) (w 0x216023802f8036 0x4142558075009d 0xbc0858085020e 0x18401880110676)))) (q (q (q (w 0x41403a804c805f 0x4419d84ab00a6 0x6c085810700c2 0x2cc32e404d8062) (w 0x1cc08482c6809f 0xbc0308047052a 0xbe026803100f2 0xd2c017847b009d)) (q (w 0x13405681070956 0x18401880110676 0x1361c18604805f 0x6ba027c09b076d) (w 0x6c113830b05b2 0x14e01783af0176 0x15bc2b58ac90cad 0x1954029864b05ea))) (q (q (w 0x4bc008802f0562 0x29c41d88bc80c3 0x1dc113865d0136 0x192c17a856b00c2) (w 0xbc158865500a6 0xbc0cd40618022 0xd8c34f406180c2 0x1fbc46a82250012)) (q (w 0x26030883900a6 0x16542d78b970351 0x15bc2b58a41083e 0x4bc05b88390022) (w 0x1c7a03ac0090b6a 0xdc3738bdd1592 0x4419d856f0ad6 0x1bb45cb86d480f3)))))) (q (q (q (q (q (w 0x1f4187813500f2 0x15bc2b5807502ce 0x4cc09780530022 0x1814358407580c2) (w 0x107c5f881a90706 0x38c3f489c71482 0x18441c807501ae 0x165203ac009016e)) (q (w 0x25c20f8c750b12 0x2dc04d883901c6 0x1e603a80770012 0x107c5b38ba90d45) (w 0x2dc04d88391572 0x8cc03b8009014e 0x16c203ec0750446 0x44223858908fa))) (q (q (w 0x54a042c02f00c6 0x18c04285ed0472 0x21614381a3005e 0x21436e897d0b81) (w 0x15d402280391746 0x6840cc80a30066 0x1f4007816700ca 0x1dc11181e300f2)) (q (w 0x14c031801100ea 0x29c05b809b00c2 0x232004c02f0012 0xdc35f853312b6) (w 0x26c05b89c70fd2 0x2403980110ad6 0x3ca007c0e101c6 0xce00880e30676)))) (q (q (q (w 0x2400c80731701 0xbd406b804d14a6 0xf4437440458022 0x13600480190bce) (w 0x170a029c15f0dd1 0xcec1af8bd301ba 0x1ac02986e90022 0xcc022804d0272)) (q (w 0xcc0c781b08067 0x58a007c02f001e 0x8c0034033805e 0x640398448800f) (w 0x8e4b1802f0012 0x44007864d0066 0x1bf2007c02f0562 0x36c376860f16d6))) (q (q (w 0x3c00480190b3a 0x4418981a0801f 0x99c0dc8aca8067 0x9ac5878199013a) (w 0x123c0d881e304ea 0x1b7c36e842d0066 0x4e401b81c70dce 0x1e7420f86d500d6)) (q (w 0x38406d800f0c96 0xbc03982b101c6 0x3a4007c0090032 0x11651c879c8067) (w 0x192c01987ef1622 0xbc00480730562 0x1f1408f8284809b 0x134058821d0436))))) (q (q (q (q (w 0x192c019869f001e 0xbc00480730562 0x107c0198044809b 0xac4325804d00ca) (w 0x116004802f00e6 0x1b5429980370dcd 0x1942af800f050a 0x192c019869f009a)) (q (w 0xbc00480730562 0x14c0c8804480a7 0x1cc158864b009a 0x45a022c02f0012) (w 0x1360b3803302ea 0x165421689bb0c5d 0x14e0ad80110b5e 0x14a030c9bb0021))) (q (q (w 0x1340b3803312f6 0x14e01b862e809b 0xf4c004822b0f15 0xa2c1694063808a) (w 0x11400780110676 0xbd4027802f0562 0x442b583d30caa 0x2400c88bd008a)) (q (w 0x13e026802f0562 0x197412582410019 0xbc1588165009e 0x3ea027c04d0012) (w 0xbc158804f13c6 0x1932027c04d001e 0x56c32b842d00c2 0x13c01d89e305a6)))) (q (q (q (w 0x3c026802f0562 0x13401782b10caa 0x44011864c8077 0xc3c01782b1008a) (w 0xac432a803b001e 0x92c02f4023805e 0x1afc031829d0d76 0x175c31780370b2a)) (q (w 0x28c3f780390abe 0xa1414181ed0436 0x3c01d80090032 0x1e8201bc0230066) (w 0x25ec01782b100a6 0x15d429981a100ca 0xec0118033006e 0x9f404c85728047))) (q (q (w 0x2c440cb8191031a 0x52400c802f0066 0x24011821d0432 0x286c1404019801e) (w 0x3c01782b10a66 0x2401182190292 0xac400c80c10032 0xd7429d4009805e)) (q (w 0x1d2c33b8a7b0ff2 0x6c0858011181e 0x240a6866b0eae 0xcbc004c02f005a) (w 0x460048054801f 0x2405a4019879a 0xb600480808047 0x23c2017c5ad02d9)))))))) (q (q (q (q (q (q (w 0x1ec0b6403382fa 0xe6004811a806f 0xe1a01dc76d0021 0x5742558d4b0ff6) (w 0x17342d6828f030a 0x50408180fd0e02 0x2840058013000a 0x11633b85030012)) (q (w 0xd437082730e41 0x114370404d8012 0x16b40c24045809a 0x40c07e87010956) (w 0x284022804d8ff6 0x136050804c808b 0x15a427e83e50611 0xc241a48386809f))) (q (q (w 0x13e0048677009e 0x13c1f281d904ed 0x13401a81030b9a 0x240828691008a) (w 0x140578082808b 0x16b401b404d8e02 0x157c3e440378e02 0x4c002804d006e)) (q (w 0x11407e80a10016 0xdc0028a48806f 0x1c0418b802e806f 0x83411f8266805f) (w 0x38427e8090808b 0x24485876d00aa 0x34d4299888e809b 0x2c0098005050e)))) (q (q (q (w 0x1cdc07f819f01c2 0x7c115801114ae 0x13433b80310486 0x14485801b006a) (w 0x16b2026c0090eda 0x18dc0b6872d06e2 0xc5c38086f103da 0x1cb2027c037009a)) (q (w 0x50401783710c6e 0xc5c02780951752 0x14380804d0dc2 0xdc378800b0026) (w 0x4e0048ca68017 0x852017c009070d 0x240cf40378012 0x13e004884a809b))) (q (q (w 0xb6a029c0090395 0x2401a40558096 0x17e0048770806b 0xc32000c04b0001) (w 0x241a1404b8012 0x18e0048cd080c3 0x5a032c0090711 0x2407a40178012)) (q (w 0x1d600480d280e7 0x32a03cc009018d 0x266c34840098012 0x1ee14f82950b5a) (w 0x1cb403d80cd04d1 0x1474017407b8c6e 0xe65d8803880fb 0x42017cbb1005d))))) (q (q (q (q (w 0x242c00840818226 0x21623b80108107 0x242c0ed82fd0071 0x242c18380388117) (w 0x61c5d8807c8073 0x22c2cd80390676 0x2e1e3800b1216 0x242c2148bcd0021)) (q (w 0x1bc400583cb00f6 0x8ec01a40398e02 0x61c6ca890b0012 0xf2c03d80390676) (w 0x2e38086f10016 0x9400e89dd005d 0x61c005890b0006 0x16d407840038676))) (q (q (w 0x61c0a8851d0b36 0x242c01780030676 0x20a001c33b030e 0x2ec00184291762) (w 0x14cc4f240038016 0x760a8808c8017 0x19a2017c4f500b1 0x13cc00940398a66)) (q (w 0x16601889ac8027 0x4203dcd030421 0x320c008407d89ea 0x22e15280108107) (w 0x42046c3cb036d 0x3c34640918ed6 0x16e05e805a801f 0x24e193834101cd)))) (q (q (q (w 0x1992025c04b0f39 0x353c0084095883a 0x2662808010812f 0x25627f85010129) (w 0xf2204ec40b0021 0x80a050c3c706fa 0x8bc01b40a387ca 0x2ae0238ce6806f)) (q (w 0x1e5c393802b0ddd 0x2ae08980aa8057 0x2ac01d848f0055 0x42015c031173e) (w 0xc45cf8c8302d6 0x212015c02b006a 0x2ac018802b173e 0xee1a480748057))) (q (q (w 0x4203ac1610069 0x250c31d40858286 0x2be05588da815b 0x16e2059cce70021) (w 0x19434740b59b8a 0x21e1508086817b 0xee38e80c30075 0x42051c05d0145)) (q (w 0x22428640c1971e 0x8c33e40898a3e 0x31e17a802e8187 0xd2065c1390069) (w 0x1ac01a406f80de 0x3360be874280d7 0x124a038c0710069 0x124401a40d382fa)))))) (q (q (q (q (q (w 0x3760be813c81ab 0xd2073cbbd0069 0x27c401a40e995b2 0x3be3fd803481db) (w 0x28da078cbf30069 0x183401a40f382fa 0x3de2d3803481eb 0xe7a084c17d04b1)) (q (w 0xf5c01a410f82fa 0x46e0be890e822f 0xd208ec17d135d 0x74c01a411f93ba) (w 0x49631280348243 0x14e2093c4670069 0x147401a412982fa 0x4b63e280348257))) (q (q (w 0xd2072c0e50069 0x8c342401b8036 0xd607f85c88047 0x24a011c0230d2d) (w 0x2e4408f412f802a 0x18434b411f81aa 0x2a5459e820280c3 0x4d625486968267)) (q (w 0x4ca09cc0bb05e5 0xe4c2da8131011e 0x89a047c17102e6 0x9341f28d450252) (w 0x4c615a86328253 0x19aa02ac0550231 0x3e400840c38186 0x4ce09983108233)))) (q (q (q (w 0x1bc02d413b8b6a 0x169202dc0d503be 0x14c374406f8262 0x44c034813280a7) (w 0xf3400b40698692 0x16c15a803a8263 0x1d402b812c8077 0x9407680ee80af)) (q (w 0x4ac073811f004e 0x6400d80d500e2 0x6c1a4876b00eb 0x24600d809081db) (w 0x142da827504e1 0x1c408f802501de 0x35409380e70036 0x49e07681510256))) (q (q (w 0x24609383cd0121 0x396092841101c9 0x100c1af862d0001 0x40c1a28a2d07fe) (w 0x219c07280db071e 0x8c417a83cf005e 0x29ac6908d811afe 0x6c0858091015e)) (q (w 0x1dac042812701da 0x609383cd0036 0xbe19d803b030d 0x3bc04d80a7019d) (w 0xbc37486d7162e 0x6c19d805b030e 0x2dc03580fa805f 0x4c40e3403b80a2))))) (q (w 0x38403780b70196 0x6c3b5803b01c6 0x186c08c403b805e 0x6c3b5802f0076) (w 0x18002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644587566),(1,131955824672880),(3,136901479989383),(4,131949583581231),(5,139104597278877),(6,98967590600843),(7,864758204503547968),(8,8188248174),(9,4464575984431777832985),(10,14161666199),(11,7919788142),(12,13825425526),(13,1761326),(14,124259176734834),(15,118209782005824),(17,1135012667133378624),(20,7600878266833005101073),(21,1581162),(22,12214755438),(24,1581239),(25,824256598411100207),(26,10536927248),(27,4353724365610353369110),(28,1139544861378838696),(30,9298239977125405712432),(31,1458299),(32,76473745654659724179161202),(34,626465971271593633750669525106),(35,16980295873),(36,136901480046743),(37,64682918420222607610462299),(38,4362567736),(39,68723839270941),(41,64878367473743),(42,2028448957264014182868043046445090),(43,9187352347651857334318),(44,9150458859502760444038),(46,121510464962674),(47,544983387358937113),(48,9298023769156436361263),(49,53330676514864),(50,67078129016879),(52,1139547610090586235),(54,66526963793945),(56,13892706350),(57,113257885909039),(58,100063746375726),(59,136901547188390),(60,68727396458599),(61,6715299438357987868751),(62,67078330368087),(63,1116998272919207993),(64,14429372526),(65,8188248111),(67,9150548944691930226798),(68,75264524574549924967448760),(69,117655932395630),(70,119303521828943),(71,139104932774002),(73,76473745650156674911223922),(74,13087203431),(75,117659958984814),(76,67077592113207),(78,100063746310240),(80,968382781603332211),(81,9335174015815574036594),(82,76473745587108476802629746),(84,9150580474289180573846),(85,1581179),(86,529900603577839532360696520729),(89,16912400494),(90,450653700241579530729233498160),(92,64986515006232118101147727),(94,864758206583799855),(95,76473745533045489326555250),(96,927841586984632398),(97,1135007169575239734),(98,1135020364050128967),(99,4464575984433388511257),(100,100065222778896),(102,16107036719),(105,131957436039215),(106,16040714286),(108,626472924402940925382088851629),(110,92370185011247),(111,16980492402),(115,113812742160430),(116,13893132334),(117,968354193495605302),(119,113809789468718),(120,71938244428012789668331566),(121,9187564044321865908271),(122,963884128972881966),(123,70427825131354287999336494),(124,1499259),(132,134150284525615),(133,14362787926),(135,118209782112303),(136,873790146729820294),(137,1761403),(138,563003285573967897),(139,932345738515603502),(140,12281888878),(141,76471716120960510832197679),(142,1125997773713391663),(143,7896138786745141477422),(144,113810594684974),(148,75264524570028729596821551),(149,113811668426798),(151,626472924366083480876840771698),(153,9335174021863424802930),(154,9298023766406986326080),(156,7933027793833458450547),(157,1139547609284886642),(165,864776896872423488),(168,2056306),(182,6510313560),(185,139104933027954),(195,12281856078),(196,968387731620159603),(199,12282388594),(206,12013690994),(217,1949810),(225,138550679928951),(227,100616455241842),(235,16980517071),(237,109413688991858),(239,117661637206151),(240,9224493557421235150962),(242,100066028085276),(243,1139547609687761010),(257,1139547609688113266),(259,76171551124775457600716914),(262,1139547610090455154),(265,14497276027),(272,134155586691186),(286,100614911615090),(290,8855365002463449587776),(298,626473226892663756869795537011),(303,105563519238208),(337,8254775335),(338,14362271859),(340,9150688560678224183411),(342,113257684557902),(361,100615649935474),(379,118209782046834),(380,53332488609809),(384,549504033309073455),(392,1139547610090717298),(410,132507191648370),(416,1139547609419292786),(420,1007731),(423,9298280537012527595635),(486,1687663),(517,12214788192),(525,481935743771074586),(527,100615448510550),(557,972895730300936330),(606,113811735658631),(608,1134992874849968189),(627,13893034119),(661,76473782525626574523875516),(673,968375087236604039),(675,62126769504303),(687,873798945037435014),(692,16643973175),(694,100062000963623),(704,4464621029225822289967),(711,8781614063219014484102),(730,227),(735,136904768463029),(791,80273610948698),(793,80273610948704),(796,4464621029226963206169),(797,436896997308817433),(812,1597563),(852,118208037240967),(923,1080969473349263407),(932,510089329938044392780948045871),(934,968374534997622918),(953,136353804632183),(954,16644489335),(971,2072814),(980,1135039611141693582),(996,1121496924475826326),(1009,864771402401169472),(1012,10402971738),(1022,1116998272918937664),(1037,927847083804196911),(1057,16912711773),(1060,1080943082251624495),(1075,10201554968),(1116,1080963973643624487),(1120,563012083009683516),(1122,118211594215559),(1128,76167713706561583562055768),(1137,508942495712141337),(1192,113809789468811),(1229,53332488683585),(1233,4501442453732627988506),(1261,16779190479),(1263,8781614063769106317451),(1284,972895730301067417),(1297,62128917282895),(1327,4612194984015327404061),(1332,113809789468807),(1333,12214820918),(1338,6715317473095985897526),(1389,968391031765778567),(1399,9335178535358522949788),(1421,118211594363033),(1455,12214788186),(1479,113261912449102),(1487,12214788202),(1496,131953610121328),(1594,100615448510488),(1600,927841584031326247),(1601,909359),(1622,13825335343),(1651,2064507),(1655,806210858115325990),(1666,9187577548526832779416),(1680,13825433678),(1703,14362787959),(1727,16644006008),(1728,1007718),(1733,7986897002),(1739,100065759649816),(1763,4612194984015662800913),(1771,131949382230128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x3bc0738025023d 0x9600d80710256 0xf34008806919cd 0x353c00080250b6a) (w 0x353c03a40258036 0x4ec673402f8036 0x94070802f0692 0xd3a012c01b0002)) (q (w 0x3dc13e821d0b7e 0x3c402b80490242 0x139c08b80ef0f2e 0x16d400e80d500e2) (w 0x6400d80250002 0x6c2da801d054a 0x3d2000c02501f2 0xd2400c801b09ce))) (q (q (w 0x66071801b054a 0x6400ec5b50039 0x6012801b0002 0x46200cc0c710cd) (w 0x2d4336401b854a 0x9633b86750cfa 0x2017c0830001 0x194015403b80e6)) (q (w 0x374091834e80a3 0x1e5a02bc07701e6 0x297a02dc00101a6 0x19f433b8675080a) (w 0x13f433686610bfa 0x19602d80ff002e 0x1cdc00884fd0049 0x194000805b0692)))) (q (q (q (w 0x1bf41ae80b8804b 0x13e415682a51bae 0x1bf200bc025002e 0x13e41568dd71446) (w 0x36c1a480111086 0x1d3200bc05b002e 0x405d8951021e 0x5c016801b09ce)) (q (w 0x1fa43a6804a8037 0x139c00d80e301c2 0x40668017005a 0x320401b85e2802f) (w 0x408781388037 0xd240454025805a 0x16a012c02500b7 0x2dc07d80210142))) (q (q (w 0x160168025000a 0x18cc31783d111a1 0x420f8c750236 0xa6c08640218162) (w 0x92c1b7827d001a 0x15c4ef80430482 0x21c02487a90b1e 0x29c010806703ae)) (q (w 0x5c24680010176 0xca006c02d000a 0x400689510abe 0xb425e8005005a) (w 0x14ac06c4005800a 0x2a2006c00708d2 0xaa412a85531636 0x78c13582790a86))))) (q (q (q (q (w 0x3ac05080270452 0x2ec070820f01c6 0x340e6810c8043 0x401080070252) (w 0xbec2a180db002e 0x9c114826b04f2 0x83c07180eb0142 0x1bb2006c0bb01c2)) (q (w 0x13e41568d8b0836 0x35c00688430022 0xb4002834901b6 0x1d32006c3490116) (w 0x384071802d0312 0x1fa200bc00d000a 0x5c01681df0096 0x1407180e1001a))) (q (q (w 0x146418000800b 0x3602986c4800b 0x401584850059 0x292002c0050062) (w 0x5cc05f8d050072 0x1740468202802f 0x4d412280050d02 0x8634080050006)) (q (w 0x1a5c346850100f1 0x1434780210082 0x1ff408980bc8043 0x1a1c33080010042) (w 0x42c05686608043 0x862ee86870042 0x5442bb80d30001 0x158c0114025800a)))) (q (q (q (w 0x17434289a303ce 0x1aa406b837f0296 0xb4c11e8007118a 0x206c05d801f038e) (w 0x1a1c00280210002 0x1a0c07c800e800f 0x1e0108681000e 0x4dc2da8045040d)) (q (w 0x2ec00f81c7044a 0x1a0a007c18f02a2 0x1a5407c800f00fa 0x84000881b000e) (w 0xd42604007800a 0x8bc1fe82f9009a 0x365c0e18b5f0a02 0x154031400f8102))) (q (q (w 0xf541ec8089064a 0x8ac11b816d0796 0x3fc2fe8289009e 0x19ac1fe82f90b72) (w 0x187c33785db0cfa 0x1040008cad001e 0x44c04e80c1000a 0x1ea007c001195a)) (q (w 0x9741bf83410796 0x5e08580170622 0x32b400880c50c75 0x17bc03c85ec803f) (w 0x30c000801f0bee 0x16d40008cad002e 0x42c0a88577066a 0x14003800f1a9e)))))) (q (q (q (q (q (w 0x27c00d4017804a 0x400b85e30cce 0x1c0078d4f0216 0x27c01b4017804a) (w 0x5c2f4866d0ada 0x4007810b1a9e 0x202003c025000e 0x3e0008cad0eea)) (q (w 0x140d94017800e 0x35fc00c8d208037 0x465680111b02 0x64535803a8033) (w 0x1c00b810b0ee6 0x16d40a48044800f 0x63c05d81c7044a 0x1c00e8005000e))) (q (q (w 0x144c22d4017800a 0x16d40ed8221040e 0x71c11280e10222 0x417b80bb023a) (w 0x74002818f02a2 0x1e0028007002e 0x37a00bc6390d29 0x22e402f4019800a)) (q (w 0x7e33b85f10e56 0x198434680130d29 0x42c03f85470bba 0x198404c868c8027) (w 0x14003833b030e 0xffc00581e48043 0x2d7c4cd800b87f2 0xf2c01083010816)))) (q (q (q (w 0xc4400a81130126 0x1c19d818702e6 0x16d40018001019a 0x5c3464021800a) (w 0x61c03f85dd0d0e 0x151c00280070676 0xcec0c3807f0002 0xc0108005000e)) (q (w 0x123400c4017800a 0x5e00380170033 0x8600b8005011d 0x40108013003d) (w 0xcec0c380170216 0x1a009c005000e 0x2009c0130032 0x2b6c577401791c6))) (q (q (w 0x36c12f826b0266 0x42400a87e301f6 0x40b9820d0622 0x16d4002833b02a2) (w 0x1a34280868f00c2 0x1419d81870cc2 0x46a00cc0070002 0x268c06b895114d2)) (q (w 0xc045af840b0016 0x5409980690006 0x5cc188810906fe 0x16d419d81870002) (w 0x2e002815113b6 0x640058ce7005d 0x5c00c4015800e 0x5444ed8bb11b2e))))) (q (q (q (q (w 0x1c19d8187002a 0x29d44604017800a 0x27401e83fd01fe 0x2c0e18ce71906) (w 0x2ec40d58b5f173e 0x276c19d8187002a 0x640028151000e 0x339a005c0170002)) (q (w 0x1dd404140138026 0xcec0c3800b0026 0x1e0038001000a 0x101408382f90b91) (w 0x2e364860f0e3e 0x2bba009c0ab000d 0x5440f0829502e6 0x12140098010802b))) (q (q (w 0x5e00080070056 0x5400b85010015 0x1400381010b6a 0x2c205800c8017) (w 0x2e003802b0062 0x4428088490079 0xac2428031020e 0x5400589db0002)) (q (w 0x1400981510202 0xc404b85b5000e 0x1c01584850026 0x144003400b8002) (w 0x4c00585690002 0xc4ed80288017 0x19f408385b91b8e 0x19ac1ff8001002a)))) (q (q (q (w 0x54408085fd0cda 0x19ea001c031000a 0xac2da800300da 0x17f42ed866b07fe) (w 0x1c018866d0202 0x45433e40038016 0x19b400180470216 0x40400585fd0bb6)) (q (w 0x28a001c0070062 0x67409983e5025e 0xc002820d0622 0x40c00140078b6a) (w 0x16ec1b285808017 0x1a1c34686950d22 0x33bc535400d8e6e 0x4e01f8d7f0546))) (q (q (w 0x1dd4005800d0012 0x42003c001000e 0x1c0668ce7007a 0x1e000800b0e6e) (w 0x5cc08480050265 0x2600280010082 0x102c06482f9171d 0xf9442182130022)) (q (w 0x32b4005800301fa 0x1c2da80090002 0x346a780b2801b 0x465680070012) (w 0x3600780098b6a 0x4c34387490d19 0x2c004800d0216 0x465680110002))))))) (q (q (w 0x6a000c0090eea 0x60038001091a 0x76c0688a090039 0x1f2407180e100b2) (w 0x63c05382d3044a 0x600180050002 0x600081050005 0x25400040038cb2)) (q (w 0x1e0018010800b 0x4400080050d59 0x1ac434d84830006 0x1400340038002) (w 0x1600086ad0912 0x1400080e90005 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h80 h93 h95 h109 h111 h112 h115 h117 h123 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),Z2339,Z3947⟩,⟨(R u65 Z437 65),(R (R u93 Z1496 93) u95 95),(R u63 Z2817 63),Z4067⟩,⟨(R u80 (R u79 Z806 79) 80),(R Z1795 u115 115),(R u63 Z3036 63),(R Z4137 u112 112)⟩,⟨(R Z1153 u151 151),Z2065,(R u63 Z3269 63),(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1388 u95 95),(R (R Z2457 u16 16) u176 176),Z3984⟩,⟨(R u79 Z539 79),Z1539,Z2889,(R Z4083 u109 109)⟩,⟨(R u82 Z906 82),(R (R Z1903 u109 109) u117 117),(R Z3123 u128 128),(R Z4158 u117 117)⟩,⟨(R Z1181 u95 95),(R u98 Z2154 98),Z3639,(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z238 65),Z1424,(R Z2616 u179 179),Z4017⟩,⟨Z565,(R u80 Z1644 80),Z2945,Z4103⟩,⟨(R Z969 u115 115),(R Z1983 u167 167),(R Z3202 u190 190),(R Z969 u115 115)⟩,⟨Z1215,Z2211,Z3907,Z1215⟩⟩,⟨⟨(R u79 Z334 79),Z1443,Z2755,Z4035⟩,⟨(R u93 (R u79 Z656 79) 93),(R u98 Z1732 98),Z2998,Z4120⟩,⟨(R u93 Z1051 93),Z2021,(R u63 Z3236 63),(R u93 Z1051 93)⟩,⟨Z1251,Z2257,Z3927,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1331 82),Z2375,(R Z3951 u109 109)⟩,⟨(R u65 Z447 65),Z1516,(R u63 Z2824 63),Z4071⟩,⟨(R u80 Z815 80),(R u98 Z1827 98),(R Z3093 u188 188),(R Z4142 u115 115)⟩,⟨Z1158,Z2093,(R u63 Z3273 63),Z1158⟩⟩,⟨⟨Z139,(R (R Z1393 u95 95) u123 123),(R (R Z2461 u16 16) u176 176),Z3995⟩,⟨(R u79 Z545 79),Z1545,Z2901,Z4090⟩,⟨(R u82 Z912 82),(R u34 Z1922 34),(R u63 Z3127 63),Z4162⟩,⟨Z1190,(R u98 Z2161 98),Z3817,Z1190⟩⟩,⟨⟨Z281,Z1428,Z2690,Z4022⟩,⟨(R u80 Z598 80),Z1659,(R Z2961 u123 123),(R Z4108 u115 115)⟩,⟨(R u82 Z998 82),Z1991,Z3220,(R u82 Z998 82)⟩,⟨Z1222,(R (R Z2222 u111 111) u123 123),(R Z3912 u115 115),Z1222⟩⟩,⟨⟨Z342,(R u93 Z1478 93),Z2794,Z4039⟩,⟨(R u80 Z701 80),(R u98 Z1739 98),Z3013,(R (R Z4124 u109 109) u112 112)⟩,⟨(R Z1072 u117 117),Z2041,(R u63 Z3242 63),(R Z1072 u117 117)⟩,⟨(R u93 Z1267 93),Z2269,(R Z3931 u112 112),(R u93 Z1267 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1363 u155 155),(R (R Z2379 u109 109) u112 112),(R Z3956 u117 117)⟩,⟨Z455,(R u93 Z1528 93),(R u127 Z2852 127),Z4075⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1837 98),Z3112,Z4150⟩,⟨Z1167,(R Z2112 u109 109),Z3327,Z1167⟩⟩,⟨⟨(R Z191 u66 66),Z1401,(R u34 (R u18 Z2557 18) 34),(R Z3999 u112 112)⟩,⟨(R u79 Z550 79),(R u63 Z1562 63),(R Z2909 u128 128),(R Z4094 u117 117)⟩,⟨Z935,(R u98 Z1942 98),(R u127 Z3151 127),Z4166⟩,⟨Z1199,Z2173,Z3895,Z1199⟩⟩,⟨⟨Z306,Z1433,(R Z2696 u115 115),Z4026⟩,⟨(R u80 Z610 80),(R u34 (R u1 Z1669 1) 34),Z2965,Z4112⟩,⟨(R u82 Z1009 82),(R Z2006 u111 111),(R Z3225 u128 128),(R u82 Z1009 82)⟩,⟨Z1226,Z2230,Z3916,Z1226⟩⟩,⟨⟨(R u79 Z346 79),(R u93 Z1482 93),(R Z2801 u117 117),Z4043⟩,⟨Z722,Z1746,(R u63 Z3019 63),(R Z4129 u109 109)⟩,⟨(R u82 Z1109 82),Z2053,(R u63 Z3246 63),(R u82 Z1109 82)⟩,⟨Z1277,(R Z2299 u173 173),Z3936,Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1369,(R u63 Z2394 63),Z3960⟩,⟨(R Z511 u66 66),(R u93 Z1533 93),(R Z2881 u184 184),Z4079⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,(R (R Z3119 u123 123) u128 128),(R Z4154 u115 115)⟩,⟨(R Z1176 u95 95),(R u98 Z2145 98),Z3496,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1413,(R u98 (R u82 Z2583 82) 98),Z4010⟩,⟨(R u79 Z556 79),(R (R Z1629 u16 16) u160 160),(R Z2933 u185 185),Z4099⟩,⟨Z960,Z1955,(R Z3198 u190 190),Z960⟩,⟨Z1211,(R Z2196 u171 171),Z3901,Z1211⟩⟩,⟨⟨Z329,Z1439,(R Z2722 u181 181),Z4030⟩,⟨Z627,(R u98 (R u65 Z1695 65) 98),Z2992,Z4116⟩,⟨Z1021,Z2011,(R u63 Z3232 63),Z1021⟩,⟨Z1231,Z2241,Z3922,Z1231⟩⟩,⟨⟨Z402,(R u93 Z1492 93),(R u63 Z2808 63),Z4047⟩,⟨(R u79 Z761 79),Z1777,(R u63 Z3029 63),(R Z4133 u112 112)⟩,⟨(R u82 Z1120 82),(R Z2061 u112 112),(R u63 Z3265 63),(R u82 Z1120 82)⟩,⟨(R u18 Z1306 18),Z2329,Z3942,(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),Z2342,Z3948⟩,⟨(R u65 Z440 65),(R (R u93 Z1497 93) u95 95),(R u63 Z2820 63),Z4068⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z1796 u115 115),(R u63 Z3037 63),(R Z4138 u112 112)⟩,⟨(R Z1154 u151 151),Z2076,(R u63 Z3270 63),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1389 u95 95) u123 123),(R (R Z2458 u16 16) u176 176),Z3988⟩,⟨Z541,Z1540,Z2892,(R Z4084 u109 109)⟩,⟨(R u82 Z907 82),(R (R Z1904 u109 109) u117 117),Z3124,(R Z4159 u117 117)⟩,⟨Z1182,(R u98 Z2157 98),Z3706,Z1182⟩⟩,⟨⟨(R u65 Z239 65),Z1425,(R Z2620 u179 179),Z4019⟩,⟨(R (R Z586 u16 16) u140 140),(R u80 Z1646 80),Z2948,(R Z4104 u109 109)⟩,⟨Z970,(R Z1984 u167 167),Z3208,Z970⟩,⟨Z1216,(R (R Z2217 u111 111) u123 123),(R Z3908 u109 109),Z1216⟩⟩,⟨⟨(R u79 Z335 79),Z1444,Z2778,Z4036⟩,⟨(R u93 (R u79 Z658 79) 93),(R u98 Z1735 98),Z3003,Z4121⟩,⟨Z1052,Z2025,(R u63 Z3237 63),Z1052⟩,⟨(R u93 Z1262 93),Z2258,Z3928,(R u93 Z1262 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1332 82),(R (R Z2376 u109 109) u112 112),(R Z3952 u112 112)⟩,⟨(R u65 Z449 65),Z1519,(R u63 Z2826 63),Z4072⟩,⟨(R u80 Z820 80),(R u98 Z1828 98),(R Z3094 u188 188),(R Z4144 u117 117)⟩,⟨Z1159,Z2094,(R u63 Z3274 63),Z1159⟩⟩,⟨⟨Z146,Z1394,Z2488,Z3996⟩,⟨Z546,Z1546,Z2904,(R Z4091 u115 115)⟩,⟨(R u82 Z914 82),(R u98 Z1932 98),(R u63 Z3135 63),Z4163⟩,⟨Z1191,(R u98 Z2163 98),Z3848,Z1191⟩⟩,⟨⟨(R Z294 u66 66),Z1429,Z2691,Z4023⟩,⟨(R u80 Z604 80),(R u34 (R u1 Z1663 1) 34),(R Z2962 u123 123),(R Z4109 u117 117)⟩,⟨(R u82 Z999 82),Z1997,Z3221,(R u82 Z999 82)⟩,⟨Z1223,Z2223,(R Z3913 u117 117),Z1223⟩⟩,⟨⟨(R u79 Z343 79),(R u93 Z1479 93),Z2795,(R Z4040 u109 109)⟩,⟨(R u80 Z709 80),(R u98 Z1740 98),Z3015,(R Z4126 u109 109)⟩,⟨(R u18 Z1089 18),Z2043,(R u63 Z3243 63),(R u18 Z1089 18)⟩,⟨(R u93 Z1268 93),(R Z2271 u112 112),Z3933,(R u93 Z1268 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1364 u155 155),(R u63 Z2385 63),Z3957⟩,⟨(R Z506 u66 66),(R u93 Z1529 93),(R (R Z2855 u115 115) u117 117),Z4076⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),Z3113,Z4151⟩,⟨Z1168,(R Z2115 u109 109),Z3328,Z1168⟩⟩,⟨⟨(R Z193 u66 66),Z1402,(R u34 (R u18 Z2560 18) 34),(R Z4000 u112 112)⟩,⟨(R u79 Z551 79),(R u63 Z1571 63),(R Z2910 u128 128),Z4095⟩,⟨Z948,(R u98 Z1943 98),(R u127 (R u93 Z3154 93) 127),Z4167⟩,⟨Z1201,(R Z2191 u171 171),Z3896,Z1201⟩⟩,⟨⟨Z310,Z1436,(R Z2697 u115 115),Z4027⟩,⟨Z611,(R u98 (R u65 Z1689 65) 98),Z2966,Z4113⟩,⟨(R u82 Z1010 82),(R Z2008 u111 111),(R Z3226 u128 128),(R u82 Z1010 82)⟩,⟨Z1227,Z2233,Z3917,Z1227⟩⟩,⟨⟨Z349,(R u93 Z1483 93),(R Z2802 u117 117),(R Z4044 u115 115)⟩,⟨(R u80 (R u79 Z751 79) 80),Z1751,(R u63 Z3023 63),(R Z4130 u109 109)⟩,⟨(R u82 Z1113 82),Z2056,(R (R u63 Z3247 63) u191 191),(R u82 Z1113 82)⟩,⟨(R u93 Z1280 93),(R Z2300 u173 173),Z3937,(R u93 Z1280 93)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1370,(R u63 Z2396 63),Z3981⟩,⟨Z512,(R u93 Z1534 93),(R Z2883 u184 184),Z4080⟩,⟨(R u82 Z901 82),Z1866,(R (R Z3120 u123 123) u128 128),(R Z4155 u115 115)⟩,⟨(R Z1177 u95 95),(R u98 Z2148 98),Z3606,(R Z1177 u95 95)⟩⟩,⟨⟨(R u65 Z232 65),Z1414,(R u98 (R u82 Z2586 82) 98),Z4012⟩,⟨(R u79 Z557 79),(R (R Z1630 u16 16) u160 160),(R Z2934 u185 185),Z4100⟩,⟨(R Z965 u115 115),Z1958,(R Z3199 u190 190),(R Z965 u115 115)⟩,⟨Z1212,Z2198,Z3903,Z1212⟩⟩,⟨⟨Z330,Z1440,(R Z2724 u181 181),Z4031⟩,⟨(R u93 (R u79 Z647 79) 93),(R u34 (R Z1729 u2 2) 34),Z2994,Z4117⟩,⟨Z1023,Z2013,(R u63 Z3233 63),Z1023⟩,⟨Z1234,Z2242,Z3923,Z1234⟩⟩,⟨⟨(R u1 Z421 1),(R u93 Z1493 93),(R u63 Z2811 63),Z4048⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1781,(R u63 Z3030 63),(R Z4134 u112 112)⟩,⟨Z1126,(R Z2062 u112 112),(R u63 Z3266 63),Z1126⟩,⟨(R u82 Z1316 82),Z2330,Z3943,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1328 82),Z2345,Z3949⟩,⟨(R u65 Z443 65),(R (R u93 Z1499 93) u95 95),(R u63 Z2821 63),(R Z4069 u109 109)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u34 Z1810 34),Z3071,(R Z4139 u112 112)⟩,⟨(R Z1155 u151 151),Z2083,(R u63 Z3271 63),(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1390 u95 95) u123 123),(R (R Z2459 u16 16) u176 176),Z3992⟩,⟨(R u79 Z543 79),Z1541,Z2897,(R Z4085 u112 112)⟩,⟨(R u82 Z909 82),Z1905,(R u63 Z3125 63),(R Z4160 u117 117)⟩,⟨Z1184,(R u98 Z2158 98),Z3756,Z1184⟩⟩,⟨⟨Z244,Z1426,Z2647,Z4020⟩,⟨(R (R Z587 u16 16) u140 140),(R u80 Z1649 80),(R Z2959 u123 123),(R Z4105 u112 112)⟩,⟨(R u18 Z983 18),Z1985,Z3209,(R u18 Z983 18)⟩,⟨Z1217,(R (R Z2219 u111 111) u123 123),(R Z3909 u112 112),Z1217⟩⟩,⟨⟨(R u79 Z340 79),Z1445,Z2779,Z4037⟩,⟨Z677,(R u98 Z1736 98),Z3004,Z4122⟩,⟨(R u93 Z1057 93),Z2031,(R u63 Z3239 63),(R u93 Z1057 93)⟩,⟨Z1264,Z2259,Z3929,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1337,(R (R Z2377 u109 109) u112 112),Z3954⟩,⟨(R u65 Z450 65),Z1520,(R u127 Z2840 127),(R Z4073 u115 115)⟩,⟨(R (R u80 Z829 80) u112 112),(R u98 Z1829 98),(R Z3096 u188 188),Z4146⟩,⟨Z1161,Z2106,Z3317,Z1161⟩⟩,⟨⟨Z173,Z1397,Z2499,(R Z3997 u109 109)⟩,⟨Z547,Z1552,(R Z2906 u128 128),(R Z4092 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1936 98),(R u63 Z3136 63),Z4164⟩,⟨Z1192,Z2166,Z3854,Z1192⟩⟩,⟨⟨(R Z295 u66 66),Z1430,Z2693,(R Z4024 u109 109)⟩,⟨Z607,(R u34 (R u1 Z1666 1) 34),Z2963,Z4110⟩,⟨(R u82 Z1000 82),Z2003,Z3222,(R u82 Z1000 82)⟩,⟨Z1224,Z2228,Z3914,Z1224⟩⟩,⟨⟨(R u79 Z344 79),(R u93 Z1480 93),Z2799,(R Z4041 u112 112)⟩,⟨(R u80 Z711 80),(R u98 Z1742 98),Z3016,(R (R Z4127 u109 109) u115 115)⟩,⟨(R u82 Z1103 82),Z2044,(R u63 Z3244 63),(R u82 Z1103 82)⟩,⟨(R u93 Z1273 93),(R Z2275 u112 112),(R Z3934 u115 115),(R u93 Z1273 93)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1366 u155 155),(R u63 Z2388 63),Z3958⟩,⟨(R Z507 u66 66),(R u93 Z1530 93),Z2859,Z4077⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),Z3117,Z4152⟩,⟨Z1171,(R Z2116 u109 109),Z3488,Z1171⟩⟩,⟨⟨(R u1 Z207 1),Z1404,(R u34 (R u18 Z2561 18) 34),(R Z4006 u115 115)⟩,⟨Z554,(R (R Z1574 u15 15) u29 29),(R Z2911 u128 128),Z4096⟩,⟨Z949,(R u98 Z1948 98),(R u127 (R u93 Z3163 93) 127),Z949⟩,⟨Z1202,(R Z2193 u171 171),Z3899,Z1202⟩⟩,⟨⟨Z319,Z1437,Z2706,(R Z4028 u115 115)⟩,⟨Z615,(R u98 (R u65 Z1692 65) 98),Z2972,(R Z4114 u109 109)⟩,⟨(R u82 Z1011 82),(R Z2009 u111 111),(R Z3227 u128 128),(R u82 Z1011 82)⟩,⟨Z1228,Z2236,Z3918,Z1228⟩⟩,⟨⟨Z353,(R u93 Z1490 93),(R Z2804 u117 117),(R Z4045 u117 117)⟩,⟨(R u80 (R u79 Z752 79) 80),Z1763,(R u63 Z3024 63),(R Z4131 u109 109)⟩,⟨(R u82 Z1114 82),(R Z2058 u112 112),(R u127 Z3254 127),(R u82 Z1114 82)⟩,⟨Z1285,(R Z2301 u173 173),Z3938,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1375,(R u63 Z2399 63),Z3982⟩,⟨Z520,(R u93 Z1535 93),(R Z2884 u184 184),Z4081⟩,⟨(R u82 Z902 82),Z1882,(R Z3121 u123 123),(R Z4156 u115 115)⟩,⟨(R Z1179 u95 95),(R u98 Z2151 98),Z3613,(R Z1179 u95 95)⟩⟩,⟨⟨(R u65 Z233 65),Z1421,(R u98 (R u82 Z2587 82) 98),Z4014⟩,⟨Z558,(R (R Z1631 u16 16) u160 160),(R Z2935 u185 185),Z4101⟩,⟨(R Z966 u115 115),(R Z1979 u167 167),(R Z3200 u190 190),(R Z966 u115 115)⟩,⟨Z1213,Z2200,Z3905,Z1213⟩⟩,⟨⟨(R u79 Z331 79),Z1441,(R Z2726 u181 181),Z4032⟩,⟨(R u93 Z650 93),(R u98 Z1730 98),Z2995,(R Z4118 u115 115)⟩,⟨Z1027,Z2019,(R u63 Z3234 63),Z1027⟩,⟨Z1235,Z2252,Z3925,Z1235⟩⟩,⟨⟨(R u1 Z424 1),(R (R u93 Z1494 93) u95 95),(R u63 Z2814 63),Z4049⟩,⟨(R u80 (R u79 Z804 79) 80),Z1790,(R u63 Z3031 63),(R (R Z4135 u112 112) u115 115)⟩,⟨Z1129,(R Z2063 u112 112),(R u63 Z3267 63),Z1129⟩,⟨(R u82 Z1319 82),Z2332,Z3944,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1329 82),Z2374,Z3950⟩,⟨(R u65 Z446 65),Z1500,(R u63 Z2823 63),(R Z4070 u112 112)⟩,⟨(R u80 (R u79 Z811 79) 80),(R u98 Z1826 98),(R Z3092 u188 188),(R Z4140 u112 112)⟩,⟨Z1156,Z2089,(R u63 Z3272 63),Z1156⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1392 u95 95) u123 123),(R (R Z2460 u16 16) u176 176),Z3994⟩,⟨(R u79 Z544 79),Z1542,Z2898,(R Z4086 u112 112)⟩,⟨(R u82 Z910 82),(R u34 Z1917 34),(R u63 Z3126 63),(R Z4161 u117 117)⟩,⟨Z1187,(R u98 Z2160 98),Z3813,Z1187⟩⟩,⟨⟨Z276,Z1427,Z2652,Z4021⟩,⟨(R u80 Z597 80),(R (R Z1654 u95 95) u128 128),(R Z2960 u123 123),Z4107⟩,⟨(R u82 Z997 82),Z1988,Z3212,(R u82 Z997 82)⟩,⟨Z1218,(R (R Z2221 u111 111) u123 123),Z3911,Z1218⟩⟩,⟨⟨(R u79 Z341 79),Z1446,Z2793,Z4038⟩,⟨(R u80 Z700 80),(R u98 Z1737 98),Z3007,Z4123⟩,⟨(R u93 Z1063 93),Z2040,(R u63 Z3240 63),(R u93 Z1063 93)⟩,⟨Z1265,Z2265,(R Z3930 u109 109),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1341,(R (R Z2378 u109 109) u112 112),(R Z3955 u115 115)⟩,⟨(R u65 Z452 65),(R u93 Z1527 93),(R u127 Z2841 127),(R Z4074 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1836 98),Z3111,Z4148⟩,⟨Z1162,(R Z2111 u109 109),Z3318,Z1162⟩⟩,⟨⟨(R Z189 u66 66),Z1400,(R (R Z2537 u115 115) u117 117),(R Z3998 u109 109)⟩,⟨Z548,(R u63 Z1560 63),(R Z2907 u128 128),(R Z4093 u117 117)⟩,⟨Z917,(R u98 Z1937 98),(R u63 Z3138 63),Z4165⟩,⟨Z1196,Z2170,Z3866,Z1196⟩⟩,⟨⟨Z300,Z1432,(R Z2694 u115 115),(R Z4025 u112 112)⟩,⟨(R u80 Z608 80),(R u34 (R u1 Z1668 1) 34),(R Z2964 u123 123),Z4111⟩,⟨(R u82 Z1007 82),(R Z2005 u111 111),(R Z3224 u128 128),(R u82 Z1007 82)⟩,⟨Z1225,Z2229,Z3915,Z1225⟩⟩,⟨⟨Z345,(R u93 Z1481 93),(R Z2800 u117 117),Z4042⟩,⟨(R u80 Z713 80),(R u98 (R Z1745 u66 66) 98),Z3017,(R (R Z4128 u109 109) u117 117)⟩,⟨(R u82 Z1107 82),Z2047,(R u63 Z3245 63),(R u82 Z1107 82)⟩,⟨(R u93 Z1274 93),(R Z2297 u173 173),(R Z3935 u117 117),(R u93 Z1274 93)⟩⟩⟩,⟨⟨⟨Z88,(R Z1367 u155 155),(R u63 Z2390 63),Z3959⟩,⟨(R Z510 u66 66),(R u93 Z1532 93),(R Z2880 u184 184),Z4078⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1841 98),(R (R Z3118 u123 123) u128 128),(R (R Z4153 u115 115) u117 117)⟩,⟨Z1174,(R u34 Z2131 34),Z3495,Z1174⟩⟩,⟨⟨(R u65 Z221 65),Z1406,(R u98 (R u82 Z2577 82) 98),(R Z4008 u117 117)⟩,⟨(R u79 Z555 79),Z1606,Z2912,Z4098⟩,⟨Z951,(R u98 Z1949 98),Z3177,Z951⟩,⟨Z1210,(R Z2195 u171 171),Z3900,Z1210⟩⟩,⟨⟨(R u79 Z328 79),Z1438,(R Z2721 u181 181),(R Z4029 u117 117)⟩,⟨Z618,(R u98 (R u65 Z1694 65) 98),Z2989,(R Z4115 u112 112)⟩,⟨(R u82 Z1012 82),(R Z2010 u111 111),(R Z3229 u128 128),(R u82 Z1012 82)⟩,⟨Z1229,Z2240,Z3921,Z1229⟩⟩,⟨⟨(R u80 Z399 80),(R u93 Z1491 93),Z2806,Z4046⟩,⟨(R u80 (R u79 Z755 79) 80),Z1765,(R u63 Z3025 63),(R Z4132 u109 109)⟩,⟨(R u82 Z1115 82),(R Z2059 u112 112),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u82 Z1115 82)⟩,⟨Z1288,(R Z2302 u173 173),Z3939,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1381,Z2446,Z3983⟩,⟨Z522,(R u93 Z1536 93),Z2886,Z4082⟩,⟨(R u82 Z903 82),(R (R Z1899 u109 109) u117 117),(R (R Z3122 u123 123) u128 128),(R Z4157 u115 115)⟩,⟨(R Z1180 u95 95),(R u98 Z2152 98),Z3635,(R Z1180 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z1423,(R Z2615 u179 179),Z4016⟩,⟨Z562,(R (R Z1632 u16 16) u160 160),(R Z2938 u185 185),Z4102⟩,⟨(R Z967 u115 115),(R Z1982 u167 167),(R Z3201 u190 190),(R Z967 u115 115)⟩,⟨Z1214,Z2205,Z3906,Z1214⟩⟩,⟨⟨Z332,Z1442,Z2753,Z4033⟩,⟨(R u93 Z652 93),(R u98 Z1731 98),Z2997,(R Z4119 u117 117)⟩,⟨Z1039,Z2020,(R u63 Z3235 63),Z1039⟩,⟨Z1239,Z2253,Z3926,Z1239⟩⟩,⟨⟨(R u1 Z426 1),(R (R u93 Z1495 93) u95 95),(R u63 Z2815 63),Z4066⟩,⟨(R u80 (R u79 Z805 79) 80),(R Z1793 u115 115),(R u63 Z3035 63),(R (R Z4136 u112 112) u117 117)⟩,⟨(R Z1151 u151 151),Z2064,(R u63 Z3268 63),(R Z1151 u151 151)⟩,⟨(R u82 Z1322 82),Z2333,Z3946,(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
