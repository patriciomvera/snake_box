import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 101167352037526) (lf 4501428942383386017818) (lf 3285391)) (node (lf 7674638247921714299016) (lf 4722659250934043246624) (lf 136905372803273) (lf 12482723886)) (node (lf 102814874558611) (lf 1679437) (lf 134706483716275) (lf 13825163342)) (node (lf 58827831894059) (lf 6241820755) (lf 4722929499900524331068) (lf 58827831894059))) (node (node (lf 11208417415) (lf 136902151184537) (lf 778327) (lf 117657408552976)) (node (lf 86321931657363) (lf 1630403) (lf 1071985919098699946) (lf 13087719478)) (node (lf 8117414157133615890572) (lf 4058707078566841466894) (lf 139104933028053) (lf 16241279066)) (node (lf 1062952877965000844) (lf 48934106587207) (lf 1007679) (lf 1062952877965000844))) (node (node (lf 11476885643) (lf 102816283967642) (lf 576511335744536608) (lf 117657945423896)) (node (lf 12282159251) (lf 118211393167559) (lf 1957999) (lf 128655343566906)) (node (lf 35736342732817) (lf 7583965263) (lf 66528440295513) (lf 138555109113976)) (node (lf 16174686353) (lf 999917328870719638) (lf 8657969217) (lf 16174686353))) (node (node (lf 9731956875) (lf 12953559197) (lf 16040878279) (lf 10469720092)) (node (lf 101715094446217) (lf 13490512009) (lf 4722875450107926020144) (lf 13826023502)) (node (lf 106113677861009) (lf 1080978823360118928) (lf 8389615731) (lf 106113677861009)) (node (lf 7852204085) (lf 119311441666201) (lf 3195205) (lf 7852204085)))) (node (node (node (lf 1204363) (lf 35737953558569) (lf 8389369947) (lf 3342711)) (node (lf 1812127763) (lf 106115557105825) (lf 4501501009324950700106) (lf 13825065006)) (node (lf 837755303000948874) (lf 14832738507) (lf 134156727894194) (lf 136353267253326)) (node (lf 129205167022219) (lf 14564368595) (lf 139104597410012) (lf 129205167022219))) (node (node (lf 84122371432583) (lf 136352328261784) (lf 6376054863) (lf 133050571571216)) (node (lf 116558702772373) (lf 11953940565911115726914) (lf 13429734148749317144652) (lf 12214640694)) (node (lf 14966595735) (lf 114912858267791) (lf 138554908754132) (lf 16107044965)) (node (lf 4058562945784431853582) (lf 4353854988144777674774) (lf 778303) (lf 4058562945784431853582))) (node (node (lf 86321394720907) (lf 68723839311931) (lf 16309379299) (lf 131951596797976)) (node (lf 14429642887) (lf 14430101703) (lf 7449960527) (lf 138550948364346)) (node (lf 2214797329) (lf 5436448785) (lf 4722911483303528562776) (lf 2214797329)) (node (lf 63225878470707) (lf 8120901719) (lf 3293443) (lf 63225878470707))) (node (node (lf 13892722831) (lf 1135012671898730652) (lf 130857454813382) (lf 136349911810076)) (node (lf 6789122479188201341064) (lf 15638143177) (lf 132507057856721) (lf 1597530)) (node (lf 811043) (lf 50033618231379) (lf 8255332459) (lf 811043)) (node (lf 65424767508519) (lf 1117012018962530504) (lf 3342661) (lf 65424767508519)))) (node (node (node (lf 2617368583) (lf 35737953542169) (lf 139103053717661) (lf 85771570872336)) (node (lf 12013707411) (lf 106115490054304) (lf 131407546245347) (lf 15704342574)) (node (lf 103914386186389) (lf 15906611405) (lf 2007157) (lf 128657222615126)) (node (lf 1400973) (lf 14832836821) (lf 1139544861982818492) (lf 1400973))) (node (node (lf 109961364504713) (lf 4501284810151336165402) (lf 6241853521) (lf 10200834072)) (node (lf 100615582834835) (lf 1679561) (lf 139104127639757) (lf 136351656640566)) (node (lf 999887088542466190) (lf 8191291231262545068174) (lf 8121147447) (lf 133056611369066)) (node (lf 35737416622121) (lf 122610110881991) (lf 8658067577) (lf 35737416622121))) (node (node (lf 10537279629) (lf 68723839311925) (lf 893029) (lf 10469359644)) (node (lf 1253401) (lf 7896134315035445444742) (lf 1974511) (lf 117660629778496)) (node (lf 10805813393) (lf 114912858316945) (lf 136905641238745) (lf 10805813393)) (node (lf 133602945163411) (lf 5973385241) (lf 3195173) (lf 133602945163411))) (node (node (lf 1187857) (lf 4228341815) (lf 130857051930790) (lf 12885426211)) (node (lf 7969822190145161576584) (lf 58829979639883) (lf 1085498367650955440) (lf 16107724912)) (node (lf 12282290311) (lf 102158438002440724053245970) (lf 8255266875) (lf 12282290311)) (node (lf 4353710854812276670486) (lf 1117012018828214424) (lf 3277139) (lf 4353710854812276670486)))) (node (node (node (lf 13355786375) (lf 94300641405253634983526424) (lf 138553297895580) (lf 105562780467216)) (node (lf 12013756563) (lf 581699) (lf 1071986469458690250) (lf 16912449582)) (node (lf 6936696433977169445004) (lf 1695823) (lf 112434676543674628493180980) (lf 138552827412566)) (node (lf 1941681) (lf 14832803989) (lf 1056831) (lf 1941681))) (node (node (lf 13624254603) (lf 102816351084699) (lf 423388948413939744) (lf 105563317338136)) (node (lf 14429659287) (lf 1630279) (lf 16980517101) (lf 13087752250)) (node (lf 122056126677134) (lf 8781650092016033906830) (lf 13798705064518622036022) (lf 136355548954736)) (node (lf 35737416572945) (lf 8191327264458147414166) (lf 8658034801) (lf 35737416572945))) (node (node (lf 918820095555379338) (lf 139101174472891) (lf 15638225063) (lf 10469531676)) (node (lf 101715631349911) (lf 7047159881) (lf 1958095) (lf 133053792796736)) (node (lf 12953329809) (lf 132505178579089) (lf 136905574121688) (lf 12953329809)) (node (lf 133053122240658) (lf 103972048106303450790821912) (lf 3162419) (lf 133053122240658))) (node (node (lf 114910844559501) (lf 35738221944865) (lf 13282196222757233557544) (lf 16241279011)) (node (lf 50031738707979) (lf 129206509461643) (lf 4501537042520553046066) (lf 16644595832)) (node (lf 7046832169) (lf 963886882651390098) (lf 68727732084797) (lf 7046832169)) (node (lf 100617327796375) (lf 50033349713947) (lf 3342691) (lf 100617327796375))))) (node (node (node (node (lf 1138823) (lf 100617260679318) (lf 1810525) (lf 3309941)) (node (lf 7674638256168252850316) (lf 4722659249834531618848) (lf 136355549880520) (lf 12885426222)) (node (lf 102814874558603) (lf 6241787981) (lf 134706483585203) (lf 128656685744206)) (node (lf 12550758539) (lf 7852433491) (lf 139104664527069) (lf 12550758539))) (node (node (lf 13355901063) (lf 105565532897432) (lf 778319) (lf 9664413712)) (node (lf 117108525703317) (lf 1663171) (lf 1941613) (lf 113261912113206)) (node (lf 10805797015) (lf 4058707078016750108686) (lf 1135043461982863572) (lf 16643981402)) (node (lf 61026184060971) (lf 65426915254343) (lf 974959) (lf 61026184060971))) (node (node (lf 13624369291) (lf 1548349) (lf 1859683) (lf 10201284632)) (node (lf 14429642899) (lf 13893181639) (lf 7584211051) (lf 131953878499386)) (node (lf 2214830097) (lf 5436465169) (lf 66528306077785) (lf 2214830097)) (node (lf 132504104607889) (lf 1777753) (lf 1056833) (lf 132504104607889))) (node (node (lf 113809185431691) (lf 16980123837) (lf 16040878247) (lf 128653330300956)) (node (lf 119309428007061) (lf 14564335817) (lf 4722875450107657584688) (lf 14362001475)) (node (lf 864779649611399312) (lf 1080978823360086160) (lf 8389615723) (lf 864779649611399312)) (node (lf 7852236853) (lf 136903762043033) (lf 3227973) (lf 7852236853)))) (node (node (node (lf 1597579) (lf 35737953558553) (lf 6241869853) (lf 3187075)) (node (lf 3422773267) (lf 106115288670369) (lf 4501501009324950700074) (lf 14362001454)) (node (lf 1286173) (lf 15906480331) (lf 134156727763122) (lf 138552290541646)) (node (lf 128655344099466) (lf 14832804051) (lf 139104597409980) (lf 128655344099466))) (node (node (lf 110511187435657) (lf 1531963) (lf 14967038159) (lf 136349106503696)) (node (lf 1237015) (lf 1646787) (lf 139104396091627) (lf 128655075131446)) (node (lf 14966546583) (lf 113813078204559) (lf 138555110105300) (lf 16241279077)) (node (lf 4058562945784431820814) (lf 122610110882003) (lf 4722915986902753198142) (lf 4058562945784431820814))) (node (node (lf 9731940491) (lf 68723570860085) (lf 133056612294850) (lf 133051108442136)) (node (lf 14429905047) (lf 118211393151111) (lf 7449960495) (lf 12885450816)) (node (lf 4362346521) (lf 7583965257) (lf 4722911483303528562744) (lf 4362346521)) (node (lf 92487031301390908245950482) (lf 5973401625) (lf 3326211) (lf 92487031301390908245950482))) (node (node (lf 13892706443) (lf 4362592315) (lf 130857454813350) (lf 138548935098396)) (node (lf 7969714099905612644488) (lf 14564270217) (lf 1085498367919587536) (lf 15704342595)) (node (lf 1315106070263562274) (lf 63228026200147) (lf 8255332443) (lf 1315106070263562274)) (node (lf 4353710855362368127014) (lf 977398781112287384) (lf 3211591) (lf 4353710855362368127014)))) (node (node (node (lf 4764852231) (lf 35737953443865) (lf 139103053652125) (lf 9664053264)) (node (lf 10403111059) (lf 106115489988768) (lf 130307900334283) (lf 16107044910)) (node (lf 121506572230805) (lf 14832738445) (lf 68727597867123) (lf 131955757547606)) (node (lf 1941675) (lf 16443449557) (lf 1056891) (lf 1941675))) (node (node (lf 2885902347) (lf 4501284809600976371738) (lf 6241853473) (lf 10200924184)) (node (lf 118207768879251) (lf 1745097) (lf 16980484331) (lf 138550679928886)) (node (lf 122056529363094) (lf 8781587041621250719886) (lf 7986896983) (lf 136355146301546)) (node (lf 35737416622097) (lf 122609976631495) (lf 8658067569) (lf 35737416622097))) (node (node (lf 112710479126669) (lf 68723839311901) (lf 958565) (lf 100066027552796)) (node (lf 48932092911641) (lf 1646665) (lf 16175194319) (lf 12885639232)) (node (lf 12953329821) (lf 132505178595529) (lf 136905641238713) (lf 12953329821)) (node (lf 133603213598867) (lf 8120901705) (lf 3309861) (lf 133603213598867))) (node (node (lf 114908697059469) (lf 4228341807) (lf 1908841) (lf 14362001443)) (node (lf 1269787) (lf 129206509478091) (lf 1085497268139327664) (lf 16241279043)) (node (lf 12215181446) (lf 133605092925651) (lf 8255135803) (lf 12215181446)) (node (lf 101717107957927) (lf 67626206978131) (lf 3211609) (lf 101717107957927)))) (node (node (node (lf 10134610055) (lf 106115288719513) (lf 138553297830044) (lf 9664225296)) (node (lf 14161240211) (lf 614467) (lf 1071986469458690218) (lf 102266795671606)) (node (lf 8117288054694580748428) (lf 61028331806795) (lf 139104933028083) (lf 827482)) (node (lf 1548429) (lf 16443416725) (lf 1007735) (lf 1548429))) (node (node (lf 10403045515) (lf 103366643826858) (lf 576512435524665376) (lf 10201096216)) (node (lf 100615582834823) (lf 47834058006599) (lf 16175177933) (lf 113262180548666)) (node (lf 1318945) (lf 1712209) (lf 2039929) (lf 138554572243056)) (node (lf 62126769446929) (lf 999917878962176150) (lf 1056889) (lf 62126769446929))) (node (node (lf 1171471) (lf 12685107357) (lf 16040927431) (lf 13087506460)) (node (lf 101715094462601) (lf 14027399367) (lf 1974385) (lf 136352327729216)) (node (lf 88521223381137) (lf 132505178546321) (lf 136905574121656) (lf 88521223381137)) (node (lf 133053390676114) (lf 136903762043093) (lf 3211577) (lf 133053390676114))) (node (node (lf 114910844690577) (lf 4722659250934311747632) (lf 16712081641) (lf 16643981347)) (node (lf 10537361555) (lf 927853687049044106) (lf 4501537042520552914994) (lf 16912449603)) (node (lf 7046897705) (lf 1089987672217763986) (lf 4722929499901061333084) (lf 7046897705)) (node (lf 101167352135846) (lf 4501428942933745877066) (lf 3309929) (lf 101167352135846))))) (node (node (node (node (lf 1204359) (lf 1515577) (lf 6241869909) (lf 3342709)) (node (lf 7674638256168252850312) (lf 106115557171377) (lf 1925227) (lf 548910)) (node (lf 12550627475) (lf 7315628109) (lf 133605898215603) (lf 131955220676686)) (node (lf 15772115115) (lf 7852466261) (lf 139104664527037) (lf 15772115115))) (node (node (lf 13356032135) (lf 136352328261814) (lf 6376087639) (lf 128652524994576)) (node (lf 116558434312338) (lf 1728707) (lf 68727060930667) (lf 117659958689846)) (node (lf 10805797007) (lf 114912858300615) (lf 138555110105330) (lf 16912449626)) (node (lf 61026184060967) (lf 4353854988144777773126) (lf 974911) (lf 61026184060967))) (node (node (lf 13624500363) (lf 35738222026805) (lf 13060772240729089523746) (lf 10201374744)) (node (lf 118209782145171) (lf 14430052551) (lf 7584211023) (lf 133053390143546)) (node (lf 4362346525) (lf 62127843434513) (lf 66528305946681) (lf 4362346525)) (node (lf 131954281685136) (lf 5973401685) (lf 3162371) (lf 131954281685136))) (node (node (lf 9731956871) (lf 139101174472861) (lf 15235342503) (lf 131951865233436)) (node (lf 119309428072601) (lf 15638077641) (lf 132507192107241) (lf 14362894422)) (node (lf 319523) (lf 1080978823225868432) (lf 8389615707) (lf 319523)) (node (lf 1499191) (lf 136903762026649) (lf 3260741) (lf 1499191)))) (node (node (node (lf 1597587) (lf 66524816023607) (lf 68725718605853) (lf 3219847)) (node (lf 5570256915) (lf 869298094524989600) (lf 4501501009324950503466) (lf 737326)) (node (lf 121506840682651) (lf 14832771277) (lf 1099011914909499570) (lf 14362034262)) (node (lf 1450155) (lf 16443416787) (lf 139104597278908) (lf 1450155))) (node (node (lf 109960827576454) (lf 4501284810151336230954) (lf 1827031) (lf 138548129792016)) (node (lf 47832447000599) (lf 1679555) (lf 132507057873101) (lf 131953610063926)) (node (lf 14966546575) (lf 131405532684431) (lf 8121147507) (lf 16643981413)) (node (lf 4058562945234340462606) (lf 119311441748167) (lf 1958111) (lf 4058562945234340462606))) (node (node (lf 112709673787531) (lf 68723570860061) (lf 827491) (lf 136349643374616)) (node (lf 118209782145159) (lf 13893165191) (lf 7449731119) (lf 13087801408)) (node (lf 4362346513) (lf 7583965201) (lf 4722911483303528431672) (lf 4362346513)) (node (lf 102816619585683) (lf 66526426882073) (lf 3350935) (lf 102816619585683))) (node (node (lf 13892706439) (lf 4362592311) (lf 127558517047462) (lf 376867)) (node (lf 7969822190145161576596) (lf 15638012041) (lf 1085498367919587504) (lf 15705071722)) (node (lf 1368103) (lf 63228026216531) (lf 8255332411) (lf 1368103)) (node (lf 4353710855362368126998) (lf 1117012018962530456) (lf 3293511) (lf 4353710855362368126998)))) (node (node (node (lf 9597689991) (lf 66524816023593) (lf 138553297895628) (lf 100065222246416)) (node (lf 12013723795) (lf 106115221553312) (lf 130307900334251) (lf 16241279022)) (node (lf 103914386186381) (lf 15906480269) (lf 66528306159701) (lf 133055269191766)) (node (lf 1548465) (lf 14564368533) (lf 1056887) (lf 1548465))) (node (node (lf 9597722763) (lf 103916399648923) (lf 5973352481) (lf 100065759117336)) (node (lf 10268893319) (lf 1745101) (lf 15906726093) (lf 105565599039546)) (node (lf 122056529363086) (lf 8781650092566125297806) (lf 7986896951) (lf 138554169589866)) (node (lf 62126769446959) (lf 122609976631447) (lf 1056893) (lf 62126769446959))) (node (node (lf 13758505101) (lf 12953559227) (lf 16040927459) (lf 102265050841116)) (node (lf 3246879176145877778440) (lf 5973352521) (lf 1958123) (lf 128655746220096)) (node (lf 10805780625) (lf 114912858284177) (lf 136905641107641) (lf 10805780625)) (node (lf 102266796662930) (lf 5973286937) (lf 3326245) (lf 102266796662930))) (node (node (lf 97317584773263) (lf 4228309039) (lf 66528037642313) (lf 737315)) (node (lf 50031738724379) (lf 113813212455051) (lf 1990771) (lf 16241942642)) (node (lf 3825541159) (lf 118211795902611) (lf 2072701) (lf 3825541159)) (node (lf 101717107957911) (lf 51133398278171) (lf 3318163) (lf 101717107957911)))) (node (node (node (lf 11208351879) (lf 136902151184567) (lf 1826911) (lf 13087408144)) (node (lf 14161436819) (lf 680003) (lf 1071986469458493610) (lf 105565330604086)) (node (lf 8117414157133615939724) (lf 4058707078566841499718) (lf 136905641320661) (lf 15704342618)) (node (lf 1941693) (lf 9003002018649834406036) (lf 1007727) (lf 1941693))) (node (node (lf 11476787339) (lf 103366643826842) (lf 576512435524599840) (lf 13087473688)) (node (lf 118207768879239) (lf 47834057990151) (lf 16980484301) (lf 117660227125306)) (node (lf 35736342732825) (lf 5436465229) (lf 66528440393817) (lf 136355683172466)) (node (lf 12953460881) (lf 972895731106496662) (lf 8658034753) (lf 12953460881))) (node (node (lf 43433863553039) (lf 16980091067) (lf 16040927399) (lf 113260167282716)) (node (lf 119309428007063) (lf 14564270279) (lf 4722875450107926216784) (lf 138551351017536)) (node (lf 106113677893785) (lf 1080978823360118984) (lf 136905573990584) (lf 106113677893785)) (node (lf 3825639475) (lf 119311441764505) (lf 3350935) (lf 3825639475))) (node (node (lf 6493974569610265067656) (lf 4722659250934311747616) (lf 16175145161) (lf 16912449571)) (node (lf 10537361547) (lf 1053954476615417994) (lf 4501537041969656250418) (lf 16913031292)) (node (lf 7046766601) (lf 1744981) (lf 4722929499901061333052) (lf 7046766601)) (node (lf 101167352135830) (lf 4501428942933745877018) (lf 3342697) (lf 101167352135830))))) (node (node (node (node (lf 1597575) (lf 35737953558581) (lf 6241869901) (lf 3252619)) (node (lf 7674638256168252833928) (lf 106115557171361) (lf 59930564976683) (lf 1597486)) (node (lf 12550627467) (lf 14027432139) (lf 134156727894226) (lf 133054732320846)) (node (lf 15771984011) (lf 7852499029) (lf 139104664395965) (lf 15771984011))) (node (node (lf 7305658333200028598407) (lf 136351858475160) (lf 6376087631) (lf 131951059927056)) (node (lf 116558702747794) (lf 1859779) (lf 68726792478797) (lf 12214550582)) (node (lf 14966595739) (lf 122609573945547) (lf 136355885498580) (lf 15704342629)) (node (lf 4058562945784431853606) (lf 4353854988144777773078) (lf 909375) (lf 4058562945784431853606))) (node (node (lf 7453250302387237781643) (lf 35738222026781) (lf 13060808269526108487714) (lf 128653061865496)) (node (lf 12282159239) (lf 118210990497927) (lf 7584210991) (lf 136351925076026)) (node (lf 35736342700049) (lf 7583965261) (lf 66527500640313) (lf 35736342700049)) (node (lf 1466419) (lf 5973401673) (lf 3187075) (lf 1466419))) (node (node (lf 113809185431687) (lf 16980091037) (lf 16040648871) (lf 133051376877596)) (node (lf 119309428007049) (lf 14027399305) (lf 132507192074417) (lf 737347)) (node (lf 417827) (lf 1728595) (lf 8389615675) (lf 417827)) (node (lf 65424767508531) (lf 136903761928345) (lf 3293509) (lf 65424767508531)))) (node (node (node (lf 106662426919046) (lf 66524279136281) (lf 8389369885) (lf 83572547584016)) (node (lf 10403094675) (lf 106115490054320) (lf 4501501008774590709802) (lf 827438)) (node (lf 86322065875085) (lf 15906513101) (lf 133605831098546) (lf 14362124374)) (node (lf 1548459) (lf 14295916693) (lf 139104060407996) (lf 1548459))) (node (node (lf 109961364447366) (lf 4501284810151336230938) (lf 1827023) (lf 85772107743256)) (node (lf 10268893331) (lf 1745091) (lf 16175177963) (lf 133053121708086)) (node (lf 87971266216078) (lf 8781650092566125297862) (lf 8121147479) (lf 131957099724906)) (node (lf 1450033) (lf 119311441748119) (lf 1949918) (lf 1450033))) (node (node (lf 10537246859) (lf 35738221977629) (lf 860261) (lf 138548666662936)) (node (lf 7896026202252887867526) (lf 14430036103) (lf 16175194347) (lf 113262583201856)) (node (lf 10805813401) (lf 132505178595533) (lf 4722911483302723125304) (lf 10805813401)) (node (lf 133603213631667) (lf 8120901717) (lf 3178789) (lf 133603213631667))) (node (node (lf 927820697673220230) (lf 4362592303) (lf 130857454583974) (lf 12214255651)) (node (lf 7969822186296669536392) (lf 1663051) (lf 1085498367919390896) (lf 16107044931)) (node (lf 10846928731713944436742) (lf 50033618214931) (lf 8255266907) (lf 10846928731713944436742)) (node (lf 4353710855362368028694) (lf 1117012018962432152) (lf 3162451) (lf 4353710855362368028694)))) (node (node (node (lf 11208302727) (lf 66524816023577) (lf 121510263619740) (lf 102264245534736)) (node (lf 14161207443) (lf 1597507) (lf 129207851638955) (lf 16643981358)) (node (lf 103914654638229) (lf 8707854109071898132620) (lf 112434528969722038816768052) (lf 136353804124246)) (node (lf 1450125) (lf 16443482325) (lf 1056879) (lf 1450125))) (node (node (lf 10403029131) (lf 103916399583387) (lf 576512435524665424) (lf 102264782405656)) (node (lf 12282175639) (lf 116561924391106) (lf 139104396091597) (lf 12482797626)) (node (lf 122056529330318) (lf 8781650092566125265038) (lf 7986667575) (lf 133057014022256)) (node (lf 62125695688721) (lf 999917878962176198) (lf 8658067521) (lf 62125695688721))) (node (node (lf 13758603405) (lf 106115557187741) (lf 15638225095) (lf 105563585773596)) (node (lf 101715094462613) (lf 5436416009) (lf 16040943823) (lf 131954281152576)) (node (lf 12953329817) (lf 132505178595473) (lf 136904835801273) (lf 12953329817)) (node (lf 133053390700723) (lf 8120901657) (lf 3162407) (lf 133053390700723))) (node (node (lf 114909770817679) (lf 1581121) (lf 13282160193960214593576) (lf 16107044899)) (node (lf 50031738707987) (lf 129206375243915) (lf 4501537042520553046098) (lf 16643981379)) (node (lf 3825606697) (lf 133605092909203) (lf 68727732084829) (lf 3825606697)) (node (lf 101717107859607) (lf 67626206978123) (lf 3309923) (lf 101717107859607)))) (node (node (node (lf 13355835527) (lf 136901614297241) (lf 778331) (lf 113259361976336)) (node (lf 7748434236364146507923) (lf 811075) (lf 1062978719843958954) (lf 12214362166)) (node (lf 8117414155484147122316) (lf 4058707078566841499662) (lf 139104664576213) (lf 16107044954)) (node (lf 1941645) (lf 1761367) (lf 1007711) (lf 1941645))) (node (node (lf 13624270987) (lf 103366643761306) (lf 576512435256164384) (lf 113259898847256)) (node (lf 118209782161559) (lf 12027664485213765386246) (lf 1135039063399416012) (lf 12482986042)) (node (lf 2214830105) (lf 5436465225) (lf 66528440393785) (lf 138554706460786)) (node (lf 16174817457) (lf 999917878962077846) (lf 1056881) (lf 16174817457))) (node (node (lf 43433863536647) (lf 139100906021021) (lf 15637995687) (lf 117658213859356)) (node (lf 119307817394325) (lf 15638012103) (lf 4722875450107926216752) (lf 13825065027)) (node (lf 106113677893777) (lf 941365585509941392) (lf 136904768684216) (lf 106113677893777)) (node (lf 4094107701) (lf 136903762043081) (lf 3178821) (lf 4094107701))) (node (node (lf 7674566190327676371080) (lf 4722659250934311682080) (lf 16712016073) (lf 12214255662)) (node (lf 12550643867) (lf 1053955576127045770) (lf 134706483716307) (lf 117661569302606)) (node (lf 1400875) (lf 5973385299) (lf 4722929499901061201980) (lf 1400875)) (node (lf 828762948696850582) (lf 4501428942933745811482) (lf 3244397) (lf 828762948696850582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d0e0db81bb0d05 0x1d0c30981b50c31 0x1d16211831c8e87 0xada3a3c341098a) (w 0x6cc140474985c6 0x1ce41eb86488e97 0x82c0dd82808e9b 0x1d4622484688e9f)) (q (w 0x19fa3a9c3e1056d 0x16aa3aac26f04da 0x74400747578ae6 0xa8c15384988eb3) (w 0x1d7610281fc8eb7 0x1d223afc01b066d 0x1d8e19b8761860e 0xd561a88355056d))) (q (q (w 0xa023b2c1cf0475 0x102c3324767836a 0x3ec09a47698e3e 0x1db612386648ed7) (w 0x1dbe1a68149087d 0xefa3b8c2730d05 0x15c435f40bd817a 0x9b434d47738ade)) (q (w 0x1084386477584d6 0x14bc3454777883e 0x14dc35847798d2e 0x14c4352477b8a5e) (w 0xce23bec77b0e2e 0x6040d447638ec6 0x9bc13586808eff 0x1e0e1e4843e8f03)))) (q (q (q (w 0x1904205814f0cbd 0x10f41e483d70e1a 0x138a3c2c13b087e 0xa0421f87878a8e) (w 0x1e2e0e9800e8f13 0x72c2e7860b0bb1 0x32c09c41cb82d6 0x1e36124827a8bb3)) (q (w 0xefa3c7c1b5034d 0x162a3c8c5af08ce 0x9f23c9c18f0326 0x12ac27547958492) (w 0x1e661f1855e8f2f 0x4da3cdc51b0a15 0x2e4099479d8172 0x1a923d0c68b0f3f))) (q (q (w 0x1e8e09980b70172 0x9fa3d2c6e5001d 0x159436447a784d6 0x170c35a47a98d7e) (w 0x1eb62e186d28f57 0x3a3d7c6e9001d 0x1b3400747b18dfa 0x1ed635c800e8f67)) (q (w 0xa523dbc0fb01fa 0x1eee14887b9832a 0xa4a3dec2c9065d 0x98c2c787bf8332) (w 0x1d4e1ee87528f83 0x1d023e1c1c7045d 0x1a8a3e2c7190a5e 0x1a723e3c7090a62))))) (q (q (q (q (w 0x3a3e4c6d10a6e 0x2dc07447cb8d42 0x83438b47cd8436 0x1aca3e7c6d10d4a) (w 0xf2435847d18a6e 0x18342e847d38d4a 0x7f22e8c16b0bb6 0x1ac09a45db843e)) (q (w 0x1a6a3ebc1070fab 0x9d434047d984aa 0x1f5c00747db8d36 0x15fa3ebc6a10d46) (w 0x177c15447dd8ac2 0x1af429786c68fbf 0x11de26384768fc3 0x17360b585cd0ba9))) (q (q (w 0x4142eac0af0265 0x1f9628d855c8fc7 0x8ea3f3c7910405 0x1fa612a828f031a) (w 0x8f23e6c1570f99 0x10411d47eb84b2 0xf412047ed847a 0x1fc603587b28fdf)) (q (w 0x1eba3f9c06b0d11 0x13aa3fac107020a 0x1fc436747f7896e 0xa8415283c08fe3) (w 0x1a7413a86828ff3 0x10bc09c47fb8eaa 0x1b6c29686d88ffb 0x1a7429886da8fff)))) (q (q (q (w 0x1b4429986d89003 0x201626085ae9007 0x126a403c51b0a11 0x108421e48098892) (w 0x16dc2d886da9017 0x203e23d873a901b 0x1562408c36d07f9 0x170436d48138a36)) (q (w 0x11ec38948158b72 0x206625b84ee902f 0x206e2e185bb0db5 0x1a4a40ec5bb0d61) (w 0x6fc149481f88f6 0x1c72411c2631043 0x20963b986c10ae6 0x209e12482470cd5))) (q (q (w 0x1b12414c5610b55 0x1b62415c667048e 0x1b3a416c6d306da 0x20c6341882f899a) (w 0x3a10cc5d10431 0x1fe400745d18d0e 0xe6408980a69067 0x1b840074835811e)) (q (w 0xf741ba83ba906f 0x16fc2dd87389073 0x2c40e681fc9077 0xb8c17484f08163) (w 0x1cbc2658692907b 0x131c2618690907f 0x1274225483f907e 0x1a5a420c00b0086)))))) (q (q (q (q (q (w 0x1272421c68b0792 0xd92422c18f033a 0x15321b2c2b3056a 0xb3419b48478a26) (w 0x212e129827c9093 0x213612681810461 0x4ca427c1c9045d 0x1d2a428c0b9029e)) (q (w 0xf5c2a64853829a 0x215e252857a90ab 0x3a42cc0fb0265 0x6b242dc0c90186) (w 0x63c120485d8302 0x182c2e2485f847a 0x218e0d781aa90c3 0x2432c2eb0059))) (q (q (w 0x21522e2c5c70b8a 0x12942c045c7841e 0x219e011833690ab 0x13822bec5110af9) (w 0x6bc13f48698676 0x21b60b681ee90d7 0x1932437c1af0501 0x1a5a438c20b041a)) (q (w 0x1a0a439c6c70302 0x1c0243ac67f041a 0xada43bc41f0846 0x1b409b487986a6) (w 0x10402184a090f7 0x13bc172835e90fb 0xfc250487f89da 0x8341404881807a)))) (q (q (q (w 0x2216255849a9107 0x7aa443c397082d 0x90c2c648898392 0x12ac2c4488b8a22) (w 0x223e0da84e2911b 0x1222448c3930a4d 0x11f427548938946 0x11061a68440912b)) (q (w 0x163a44bc24304fd 0x182c2f74899872e 0x14442a645ef8bbe 0x227605681ec9137) (w 0x163244fc06d0ba1 0x6bc27048a184b2 0x229627886d69147 0x229e34981b30c4d))) (q (q (w 0x1d0c45348a9836a 0x22ae0c081a6914f 0x1b6a456c32d0b5d 0x10742d748af841e) (w 0x27c1ca80a89163 0x22d625284e09167 0xce626c82c90671 0x195a3dec4d90f79)) (q (w 0x941e048b7849a 0xe4415b48b98042 0x1b3c03687f09177 0x22f616e83ba8fe3) (w 0xf0245fc3c10da1 0x128c2bd48c18596 0x23160c086b49187 0x13ea463c5290ab1))))) (q (q (q (q (w 0x11cc2af48c98392 0x110c24448cb840a 0x233e25284dc919b 0x3a468c17308d5) (w 0x226c28548d38c7a 0x235e017807e91ab 0x21842ef48d980c2 0x14aa2efc2a90002)) (q (w 0x89c14845878b0e 0x236e030813490c3 0x80a46ec2610241 0x73c12048df839e) (w 0x238e12a823e91c3 0x15fa472c34509c1 0xe4c2c448e78a22 0x23ae28d858891d3))) (q (q (w 0x23b638680f50cbd 0x23be2da85c30db9 0x106a478c2dd05a1 0x10fa20cc419056a) (w 0x1ac09b441b869a 0x23d63a980bc91e7 0x1e9a47bc3970a0d 0xf2c21d48f9848e)) (q (w 0x167e2cf859311f7 0x202245ec8bd0781 0x14c42e3480989aa 0x23f60e7850e8b8f) (w 0x16aa47fc52d0b55 0x240e20f89018b6a 0x11ba408c5731021 0x141a482c2e505b6)))) (q (q (q (w 0x6742c449078892 0x212e2db884a9213 0x9f2485c5030a4d 0x17042d5490d8b7a) (w 0x11cc2888548921f 0xc7a488c4690a0e 0x1222489c4c50682 0x24562b184c3094a)) (q (w 0x245e00c82e1005d 0x16b448cc47b09e1 0x24760ae82909237 0xda61b783690bbd) (w 0x153c0d7847309e1 0x13aa1b7c2170502 0x123a2efc4f10332 0x12ec15b491f85e2))) (q (q (w 0x10fa490c83d09da 0x5401749238686 0xf02492c0870106 0xffa493c42b0592) (w 0xcd2494c5650812 0x16aa495c0430076 0x73c284492d899a 0x157c259852a925f)) (q (w 0x141c287817303e6 0xacc16f837908d6 0x16b424d82d111e2 0x12bc24149318892) (w 0x24ca49ac51d1267 0x14241c481f30aba 0x24ce15b89350a0e 0x16e4262834109b9))))))) (q (q (q (q (q (q (w 0x11f423f86930d2e 0x11c423981731266 0x11242d6868708d2 0x15942bd49338946) (w 0x1a5c34c85bb0812 0xadc288851d0a3e 0x24c41d982c50a0e 0x128c344868d1266)) (q (w 0x128424d82f905ee 0x2422485ad0d0e 0xea605683a89263 0x24ce0308155025d) (w 0x1a6249bc343063d 0x16c449cc6930956 0x16d449c493b8b72 0x102c21d49398b7e))) (q (q (w 0x24fe3468651127b 0x23824a0c5650d31 0x61c49849438312 0x25161eb843a9263) (w 0xa424a3c4090875 0x10242bd494984ca 0x2536207843a9297 0x11242d681930941)) (q (w 0x159c4a5868c929f 0x1a5c34c86811276 0x144428e851f0f16 0x253c24985070a1e) (w 0x24c625186871262 0x102c34c825f0ca1 0x252c34c493b8812 0x147c4a085110a3e)))) (q (q (q (w 0x252e12b891c9283 0x11aa2f4c5e90551 0x24d4234894f804a 0x16b449884490a0e) (w 0x24d626b85ae9263 0x4e24a8c0db00f9 0x52c13e495380d6 0x10f24abc24912ab)) (q (w 0x15942d549598676 0x141c24885ae92b7 0x1e2a248c4a31282 0x124434649418312) (w 0x4ec21d44919262 0x257609d81349263 0x257e12680f5045d 0x25861db80230775))) (q (q (w 0x10da4b1c14b0875 0x51421d49658676 0x4dc00a80ea92cf 0x24e42484969816a) (w 0x9401182008923 0x25ae1a084e09273 0x10ea4b6c3c3086d 0x12d415b496f8786)) (q (w 0xfea248c6870922 0x10841d24971883e 0x25d617783fa92e7 0x258a4bbc4cf0b5d) (w 0x18cc34189798796 0x25f6421843a92f7 0x1a244bfc341086d 0xbbc25049818812))))) (q (q (q (q (w 0x16ba4c1c3fb0326 0x24242c6498589aa 0x146c15b838b1213 0x178c15449878962) (w 0x11241b389828bc7 0x15944c2841d09aa 0x12444c386990812 0x13724c1c68d0d0e)) (q (w 0x9416845418a82 0x11c24c3c46908d6 0x120c2344989859a 0x1de442183a49317) (w 0x107c4c283b30d16 0x262c15c849106ce 0x1a3422484d51306 0x124623d85588767))) (q (q (w 0x25c21d9c4af0765 0x3cc1fe49838812 0x25b61a0896c931b 0x10f24c7c403086d) (w 0xbbc24e49918812 0x26560a686129327 0xedc1e080bf07e1 0x179e2f382a8932f)) (q (w 0x141a4ccc4090d19 0xd64277499b8a56 0x3ec032800e933b 0x184c07e885b026e) (w 0x5140a687a10ca2 0x216e1cf86870276 0xc7a4cfc5b70b55 0xfde21e85ab07ee)))) (q (q (q (w 0xaa24d0c5bb086d 0x3d41ff45ef8bde 0x9c434049a38ae6 0xe76051839c934b) (w 0x269e3c081cf0ea9 0x126c24c804505f5 0x10242c486989353 0x100c21e49ab8806)) (q (w 0x26be12b823c935b 0x23424d8c47309d9 0xb3400781d10906 0x11434382fa91a3) (w 0xbbc3a386889367 0x23444c582b90d26 0x234602286871316 0x21d24d9c2b51365))) (q (q (w 0x24442a682cd0eb2 0x143c34387791086 0x1d6634b85070a22 0x1d6243ac2c9076d) (w 0xc9c21584ef037e 0x147446889b30b5e 0x141c2878809008a 0x13541d984490932)) (q (w 0x234615c87468eb3 0x1a0c12489a70459 0x6340c2828f0d02 0x24460e3817f0aa6) (w 0x9400781d102e5 0x1594488846908d6 0x141c2c786991336 0x20242878045031e)))))) (q (q (q (q (q (w 0x1d6415b868d0612 0xecc22484990d0e 0x11ec275475989aa 0x1a5c28d86989223) (w 0x141c3ac85bb0b6a 0xec09b47598892 0x26ce2d68133134f 0x24324dac06f0271)) (q (w 0xae419049b7842e 0x26ee10582809373 0x26f60fe802103f5 0x15724dfc42f0b5d) (w 0x24405349c1843a 0xde615283789387 0xdea168c2a105a1 0xa8c17d437b854a))) (q (q (w 0xbf615182fc85f7 0x1d8217fc2a305fd 0x10ac3de47618546 0x229e13b88a68f7b) (w 0x23c244fc06b113d 0xe5c2c348f18542 0x146622985188b0f 0x11e215fc299057d)) (q (w 0x114c28b4479889e 0x114622884a88a2f 0x5ba1b8c29d06e1 0x5a4223416582ca) (w 0x5a60b4844482df 0x11da222c21b0fb1 0x2cc41c4447889e 0x12a621588c088ef)))) (q (q (q (w 0x23ca2e3c5bb0b8d 0x107c49447d9885e 0x1dbe2df876e9073 0x1f6a3c6c26b0f19) (w 0x16fc20d48c18436 0x59e0b381ca91e7 0x240a0e5c5671099 0x1ddc3c2484d8aca)) (q (w 0x1e162b283fa8eef 0x10fa481c5c30875 0x107c4a349298846 0xda614e8368938b) (w 0xff24e3c5bf09b9 0xf2c1d449c9883e 0x272e29b85aa8753 0x1e224abc26b12ad))) (q (q (w 0xf244d047898b7a 0x11062df84409343 0x22e4c5c90001 0x173c0b540018b96) (w 0x5ae2e9816a8b97 0xaa22e7c5e10551 0x182429c42a98bca 0x174e30585d68a73)) (q (w 0x178a2e7c60d0b9d 0x180415445d78c0e 0x17862fa85ec8553 0x179a2e4c5f50b91) (w 0x177400045e38bea 0x5be14f816e8003 0x5ba0b4c29f02d1 0x11340b4416f889a))))) (q (q (q (q (w 0x11361c6890a82d3 0x3a2eec2a7001d 0x1bd400745e5852e 0x17b6378800e8bcf) (w 0x3a2fac65b001d 0x1bb400746018df2 0x182630e800e8c0f 0x72a305c5b70f19)) (q (w 0x108c48941cb84e6 0x18762dd87768c1b 0x271232dc0411081 0x109440847778b6a) (w 0xea629b83a88f1b 0xde2408c4291341 0x210604e800f059e 0x9c4341821d0cfd))) (q (q (w 0x244e0fa81d49217 0x141c1bc809d0a11 0x27362b785aa9343 0x13ba4e7c2f107f5) (w 0x6c06749d18622 0x27562a9828e93a7 0x1e9a4ebc09b10bd 0xbc420049d98492)) (q (w 0x277605683a693b7 0x143a47bc38b11ed 0x24524efc509071a 0x13244e6491585e2) (w 0x278e26885ae93c3 0xbf24f2c4c90b55 0xae418e49e7807e 0x27ae26c85ae93d3)))) (q (q (q (w 0x6742c649ed8d12 0x27c607f823c93df 0x16aa4f9c9e50d21 0x147424849f58ef2) (w 0x31c06085dc93ef 0x27ee130829293f3 0x8024fec09706f1 0x94c13f49ff82e2)) (q (w 0x280e079811c9403 0x142a502c86f09dd 0x128c4664a0786ce 0x282e00281089413) (w 0x28360e880c103f9 0x1d72507c47b0bbd 0x21ac278475d838e 0x9642c7486b88f6))) (q (q (w 0x284e16785d09423 0xf0250ac1cf10bd 0xb3c1e04a1786ee 0x286e4c286909433) (w 0x16ba3c2c2f10f09 0x128c2774a1d89a6 0x1e044854a1f8b02 0x3d41fe490b8d02)) (q (w 0x288e26284dc9443 0x228a512c4a309b9 0x3042e848a38946 0x97c2c64a27818e) (w 0x28ae4f986889453 0x23fa516c52d108d 0x13142d54a2f8ad6 0x1532519c6891463)))))))) (q (q (q (q (q (q (q (w 0x4da445c27d1116 0x15a42d54a3580ca 0x28e65188692946f 0x28ca51dc2b91315) (w 0xa02519c6930a5a 0xbc418e4a3d840a 0x144c34c4a3f8992 0x290e47f86969483)) (q (w 0x6fc522c2550525 0x29262b585aa948f 0x1572525c5330b55 0x14844844a4d947a) (w 0x294625784ec949f 0x294e296856b1461 0x247252ac56b07f5 0x23c0524a578436))) (q (q (w 0xf0252cc121023a 0x149c2c44a5b803e 0x100c4f789aa94bb 0x1a1c15b851f14bf) (w 0xd0434a843714c3 0x13144fa4a638d26 0x32c1dd49f58d12 0xefc420820294cb)) (q (w 0x16bc06589b30f22 0x14c433f842d14ca 0xad434986871462 0x27d43468a630d2e) (w 0x1e9a3c8c6890d26 0x13ac0d78359132a 0x99c328484189da 0x2656201840b0b1e)))) (q (q (q (w 0xd9c224849912ea 0x27d61d98759099e 0x1de434a868d1456 0x99c2c74a2b8d32) (w 0x194420184b714c7 0x28242834a658816 0xadc28f83731356 0x240a504c68714ca)) (q (w 0x6542774a67828a 0x134421b833b14d3 0x5141a1843894d7 0x6fc0e086830c26) (w 0xc3420984ef0ca2 0x12dc536ca6b0b1e 0x29ac2c54a6f89a2 0x17be2f7837094d7))) (q (q (w 0x141c221889314d5 0x29bc15b851f06e6 0x1a1c26482f11412 0x25d424c48938d2a) (w 0x224c4fa869092eb 0x1a243c88a2b0d2a 0x163a3c8c6990d1a 0x262a449c4031276)) (q (w 0x112426a81891426 0x1d641bb83b31012 0x284e4bf869293eb 0xecc515c1850935) (w 0x284c535c449099e 0x1a0434883b31126 0x1a243c885730ade 0x1e4634a86990d1a))))) (q (q (q (q (w 0x100401980890001 0x28ca000c2f1091a 0x42f440338ad6 0xfec15d82bd080e) (w 0x132417883a5074e 0x12ac15b869106fa 0x1a3c34384a3096e 0xdb44ca866d0d0a)) (q (w 0x1a2434b852d0ad6 0xfec18d84368003 0x4200c5ab0113 0x1a24345836d0066) (w 0x62b586970a5a 0x1d1c009c013057d 0xce1a084c5063e 0x11aa15fca530d2d))) (q (q (w 0x290a336c47302da 0x12ac5314a338ad6 0x290e51984c90d22 0x102c32882bf0d26) (w 0x222529c6890806 0x2e431940898ad6 0x1a0c216814b0776 0xd0c27786130386)) (q (w 0xd9c21b843b0676 0x132434884ab0112 0x28c43498a330982 0x1a64344800114a6) (w 0x62b586970a5a 0x1e42044c36d0801 0xeea000c68d0002 0xada3c8c42d0172)))) (q (q (q (w 0x163c529c4110826 0x29c621685ae94df 0x1e42539c44309f9 0x29c253ac3fb06ce) (w 0x210c3468a2f0982 0x15042d54a778d2e 0x25d22a0c3410946 0x1d6422484d506ce)) (q (w 0x1a441788a7492eb 0x1a342a08a7592ea 0x141a53cc3d70c66 0x147c1b98a7b919a) (w 0x12dc34882b705e2 0x29d434384a30766 0x1a343448a790d26 0x1a4253cc3d70c66))) (q (q (w 0x1a043488a6b13ea 0x1a3453c85730ade 0x29dc34a86971086 0x6542c749f58d32) (w 0x1264183830909de 0x1a4422483b31352 0x130426284c90d26 0xca53cc6890d0e)) (q (w 0xf4c1d9869105e2 0x1a5434989950792 0x1a3c20385cf0bd6 0x29f61e983cf0d0a) (w 0xe7628f83730739 0xe74532ca65056d 0x100c205865114fa 0x29dc34a8a7913ea)))))) (q (q (q (q (q (w 0x442183d70c66 0x1a3434486970d0e 0x25b434940018d32 0x1a2415f8692873b) (w 0x173c2f5803292db 0x27d423a84dc93eb 0x11d61d9869105e2 0x1a5c342868f0946)) (q (w 0xe7c3498341098a 0xad41f48a630d2a 0x19444b6869514c2 0x100c20384050816) (w 0xe7634c8689073a 0x1a644b6c4ab13e5 0x27d62b586970a5a 0x13ba474c39111d1))) (q (q (w 0xc3424e8a61831a 0x23a415b8a5d0612 0x28bc26084c90d22 0x1a5c34384f513ea) (w 0xe2453d49f58d32 0xadc2b782f10a3e 0x128c1d984b70d22 0x13445364a778d0e)) (q (w 0x29dc47482b70786 0x27d434a8a790d0e 0x41ce86990d12 0x132451749f58d1a) (w 0x2972536c4ab0d22 0x1a5c27a8a6d11d2 0x1a3453b868894bb 0x29b634c869514f2)))) (q (q (q (w 0x297453688e914c9 0x41ce89f50806 0x1a6434686890d0e 0xe7642d86328003) (w 0xefc1db809706f5 0xacc162842d13eb 0x297642183c30002 0x216e42d88210d05)) (q (w 0x11a2228c4510af5 0xb142688a6588fa 0x297618c8a5c94db 0x297453bc13b0879) (w 0x5540004a5d89ea 0xd0c275861308fa 0x1a642558a5d0676 0x130415f86930632))) (q (q (w 0x18cc51984c90d22 0x216a52ec69707ae 0x144c3ee8243085a 0x29e61b383fc90b7) (w 0x114242dc85b0879 0x1a3c19e85d70bfe 0x216a53dc4c90d0a 0x29742898a7b14ee)) (q (w 0xf3c1e982bf0d26 0xf5c3198a331086 0x70c149485b8d2e 0x13ac23e800094bb) (w 0x10dc21d833b0276 0x1a4c18c86990956 0x132434884c1057e 0xfea000c85b1466))))) (q (q (q (q (w 0x11442ff85d706d6 0x132418d833f067a 0x1a3c00084370a26 0x28cc15f86970d0a) (w 0x52c1ce400190b6 0x1a6452186508637 0x420184090816 0x11a2000c2bf0d26)) (q (w 0x13142a042bf858a 0x210c1e18a7486d7 0x1a5434b83d70c66 0x10b41df439d8002) (w 0x2fc1ce82c508a3 0xdac51c85310cfe 0xf5c31988430786 0x29b21b5c6930d2e))) (q (q (w 0x2341b845418892 0x175e2a083b286e3 0x17fe4f286910d2a 0x216e16f82db09d5) (w 0x28ce27782e509d9 0x2982521c0b9077d 0x112424c89a9060e 0x1a4426785ff1012)) (q (w 0x210c18c868713ca 0x17fe1b580010d2a 0x128c2bd84b90d31 0xb3c0b8847094eb) (w 0x1d6417b83770ba2 0x11242a084991352 0xe7217bc4d10d0e 0xdac2ff853d14ea)))) (q (q (q (w 0xdc41fd439d8d2e 0x4c18e43719072 0x17c41b84013863e 0x1a3c2bd84a70552) (w 0x105a154c2f10d0a 0x13fc2c4858b04ce 0xacc42d8a6d077a 0xaa434c839d0562)) (q (w 0x2fc53a82f70d22 0x14c429e867f09a2 0xf4c1e183190bfe 0x1a5442183cf0792) (w 0x1a5c1eb86330002 0xb3c05e431d86d6 0xdae26a8750817b 0x13c21b8c31d12fd))) (q (q (w 0x12dc34c439d8386 0xdf41c182b70af6 0x266a1bec4a30d0e 0x12ac1d982b30892) (w 0xdc434980010d2a 0x27cc18e840106ce 0xac422489a88707 0xc6434384cf0eb2)) (q (w 0x27cc20083670d2a 0x1a4c18e80010706 0x175c17b438386e2 0x2341be85ee85ef) (w 0x1a1434783ff07f6 0x2344668a6c811b 0x128c21b833f067a 0xbc429785a3063a))))))) (q (q (q (q (q (q (w 0x14c433f82f70d22 0x1a4c1c187790d2e 0xc64000869506e2 0x1a0c216831a811b) (w 0x184c21d84ef0386 0x23421b833b0686 0x1a4c1c1877909a2 0x1a4a046c31d06e2)) (q (w 0x102434c8a3112da 0xc6e224849885ef 0x6bc3d3431d89aa 0x100c17b8a6286e3) (w 0x102434c840b0ca2 0x78428c42f7811a 0xdcc283437d8a9e 0x110c5368a088707))) (q (q (w 0x175c34882f10912 0xf4e20486990946 0x15221c1c51f0705 0x2fc1df437d86fa) (w 0x2342d183d28803 0x434a82f70ef2 0x102c328840314c6 0xf4e04684090d32)) (q (w 0x173c2f583410025 0x1a42009c6850d1e 0xb4c00982f10966 0x1a1434784a308ea) (w 0x101420380010d2a 0x168c04684090d32 0xd0434b82f70a5e 0x10fa000c3d30d26)))) (q (q (q (w 0x453140138276 0x102420586990ca2 0x10fa000c08d0806 0x133c3cb408d9086) (w 0xf4e0668a1885ef 0xeda23ac5cd0bf9 0x43464489858a 0x11c416f846a8003)) (q (w 0x14661a0843e894f 0x9f229ec259047d 0x6545194541840a 0xd0434984ab0b1e) (w 0x1a342b78a1a8baf 0x17be2cd83a48bd7 0x20422f5c5eb0001 0x175c259868d1126))) (q (q (w 0x28aa2ebc5ad0eb2 0x17c6255888d09fe 0x28ec15884b31351 0xd9c2f885ef0892) (w 0x1a1c2f585ad0bae 0x210c34586970632 0x15ac34a85730d02 0x15bc34885650d32)) (q (w 0x284a2ebc0010d1a 0x15bc348884312ee 0x175c20180010d1a 0xc6c18489a88bdf) (w 0x14042c5431b8892 0x97c07f823d0be3 0xac415984171352 0xc6434384ab14d6))))) (q (q (q (q (w 0x100c2f785ad1426 0x1a5434c86910bae 0x15ac2b2856f0d02 0x4421868d0ae6) (w 0x175e16783be8003 0xbda2f7c1d90481 0x1d1a2fec2e305d2 0x40c11f45ff85de)) (q (w 0x10b4000468f8312 0x2640fe40018bd6 0x1d4607987c28bd7 0x275a2a2c5450afd) (w 0x1942e84779813a 0x1f0e0c2823e8f2f 0xb6c4fa481184aa 0xb144fa48cd8566))) (q (q (w 0x11f42ef496d8566 0x11f417b49a989a2 0x27d60e781fa93af 0x16aa504c2f1063d) (w 0x17343024a198a5e 0x286e207843c8c0b 0xa5251dc0f3045d 0x25644354a6b8386)) (q (w 0x29b606485d690d7 0x1a4c53ac3410879 0x29ee10e828e94ef 0x11ac234802502e5) (w 0x29fe0ed820294fb 0x283a540c0c702e2 0xf7c1df4a0f89a2 0xf0c2ae4a83858a)))) (q (q (q (w 0xefc02d89b8950b 0xe243b049b98272 0x13ac0e0835e8ec3 0x120415b4a8789da) (w 0xf7c1ed82b69513 0x2a3623f84689517 0x175a15fc47f057d 0xb744c34a8f819a)) (q (w 0xf9415b4a9188d2 0x88414a4a9387ce 0xe441868748952b 0xacc24088c68e93) (w 0x163c0ca84ec952f 0x2a6626a84ab08f6 0x11b401081f702e5 0x2a6e162855f077e))) (q (q (w 0x2a76259825d0b1d 0x8ec11f809903b1 0x2a5c2578a86953f 0x1304262869308f6) (w 0x11ec4634aa18632 0x13145508693056a 0x15ac29980010b56 0xeda550c6950d1a)) (q (w 0x23461b383f911a2 0xef2551c1cd0405 0x8041c68aa588be 0x87c05f855f0aba) (w 0x2a84216868a954f 0x6344c94aa1930a 0x11ec276840314aa 0xdb426a84ab1532)))))) (q (q (q (q (q (w 0x298e2598a629327 0x429989931471 0x2a8434a868d0ad6 0x2a6621689849327) (w 0x207a4c9c9930d16 0x15ac4f24aa1898a 0x2aa634686910d2a 0x11ec3498341119d)) (q (w 0x13240008473119f 0x264c5544aab8d22 0x29dc2688a869553 0x18cc341814b1186) (w 0xad4288821f043a 0x15642af867f0566 0xc645548535118e 0x102434a856b0002))) (q (q (w 0x264c34c8aab0d1a 0x1a442648a249187 0x99c2c786930682 0x11cc201840b0ca2) (w 0x10b44684a8788f6 0x1a4c54383ff07f6 0x2aa4299868b08f6 0x1a4417886950ad6)) (q (w 0x4461868d1326 0x11a419d89e891a3 0xafa4f4c4d109d6 0x163a15fc96d0b5a) (w 0xafc15b8a87897a 0x1564345852104ce 0x102c3288aa90a66 0x112c34686950806)))) (q (q (q (w 0x446186871326 0x12f44f44aab91a2 0x1a1c2ac8521056e 0x18cc341814b14ee) (w 0x19fc15f821f043a 0x2aa429985350d16 0x1a1c22586950abe 0x264c34882f10992)) (q (w 0x234400088c30d1a 0xd641ce42bf9556 0x52c0a486830c26 0x2a2c1f186330eee) (w 0x1a4c345847b09a2 0x43438a310112 0xafc1e186950ad6 0x802461c68d0812))) (q (q (w 0x11ec50948d188b2 0x27a620483c31327 0x284e15f80010d1a 0x1a0c0a583c31205) (w 0xf8c31984d1073a 0xd041a186930c26 0x7342e84a778676 0x29de53b84369553)) (q (w 0x230c299868b1426 0xf0c34a868d0812 0x1642461c001057e 0x102c3288267144a) (w 0x1a4c1a0897f0806 0x1a34239855108f6 0x168c46186990786 0x24a2509c2bf0002))))) (q (q (q (q (w 0x2a1c13286830296 0xf0c201840b0ca2 0xf8c31986871516 0x14cc34583c3086e) (w 0x1a4c26887f69557 0x284c555833b0682 0x2a2c46186990d1a 0xafc34a85330d16)) (q (w 0x23423fbc6870002 0x11ec51c48d18aae 0x1a54346856b1427 0x26144f94aab8002) (w 0x2ab634a868d0ad6 0xadc34088410d05 0x23a4449824304ca 0x1a1c2fe84ab0b1e))) (q (q (w 0x28e420586510806 0x15ac216868b0112 0xafc1e186950d1a 0x16b455588c30d32) (w 0xec42344089955a 0x16b4044844b1522 0x1a1c3fb8aab155a 0x25d2044c2bf0632)) (q (w 0x166c20482bf8766 0x1d622fec68d05d2 0x135416e8a91075a 0x1d66343836b0892) (w 0x17f618c80890bfa 0x10242cd847f057d 0x70430947f78d32 0x210619d834309de)))) (q (q (q (w 0x1fde04487f70001 0x73c461c1850475 0x90c124868111d3 0x25d610e86830afe) (w 0x25d422484d514f9 0x166c2ac855f0a22 0x22400084090fee 0x17f634686990bfa)) (q (w 0xba41d989ab057d 0x146c18c87590b36 0xecc18d88ea857f 0xece34384d508fe) (w 0x146c18c82bf0ab2 0x404485fd0d1a 0x17f625289c6857f 0x27a400047f78682))) (q (q (w 0xe744b186829357 0xd0c349861309a2 0xe7621b833b0682 0x13ca4e3c14b1205) (w 0x29dc00049e98382 0x28e64d584090786 0x21aa53bc40912fd 0x258c3194aab8492)) (q (w 0x156c10e821f0d06 0x2abe2048001155b 0x2dc1f582e31351 0x14742aa850103fa) (w 0x2a4429b867f155e 0xf0c53b869309a2 0x1a2c00080891356 0x1a1c18c86991472))))))))) (q (q (q (q (q (q (q (q (w 0x264e52f89929353 0x90c13289550d05 0x100c205858d0ca2 0x264c2ad839d040a) (w 0x146c1e183e30c66 0x2ab21cec0890002 0x22428d83c31326 0x1a2c29b867f0002)) (q (w 0x146c52f89a9073a 0xe7600080891352 0x1a442d188cf0001 0x166c42b48cf88e6) (w 0xcec2ef49938812 0x134434c8409086e 0xf541e882a88bbf 0xaa6204808909ea))) (q (q (w 0x87c53e84ff0f21 0x13442ef82a90c66 0x1a4c2af839f0b36 0x233c2ac85111326) (w 0x404486910d32 0xd042528a228553 0x13fe239847b0d26 0x157c10f821d12f5)) (q (w 0x19fc27f84090002 0x1a64154868b0a6e 0x1a0a154c6910002 0x99c3288263028a) (w 0x13fc512858a89ff 0x168c2efc341087a 0x22428d855908e6 0x146c2ac881f0002)))) (q (q (q (w 0x297c00080890552 0x2241ce82a90a36 0x27fa154c2bf0002 0x65c09042bf8176) (w 0x207e0e7823c873b 0x2154c2a90d19 0x233e15485651426 0x27cc04483190eb1)) (q (w 0x1a341548565119e 0xc641d9497b8d32 0x264e15485aa8767 0x418c83b30eb1) (w 0x27321d9c08912f6 0xecc34884c90552 0x15944c943b38d1a 0x29f428889748eb3))) (q (q (w 0x1a4422484910abe 0x130426284c90d26 0x159420488cf0eb2 0x1a641d980010112) (w 0x233e028807c8eb3 0x177a3acc7590d19 0x146c2ac8aa108e6 0x43ac80890766)) (q (w 0x177e25c858a8767 0xaa44f944ff89fe 0x12ac26788408553 0x1a342b782a89083) (w 0x13fc21e88410d22 0x1d6428d83b30d26 0x23aa154c0010112 0x146c154840313de))))) (q (q (q (q (w 0x600080890eb2 0x1942044c255051d 0x54409a42a982a6 0xdb41d243b380d2) (w 0xb2c3af83be89ff 0x1d7e29082b68eb3 0x13ba420c4b30b15 0x27b24bac4af0382)) (q (w 0xf2c4ee497b8002 0x157c10f8a7c9327 0x26ae52782b69353 0x27761a681430879) (w 0xbe4250803d0669 0x144c3ee49ed89ae 0x27ce159841693df 0x59a4ffc2590475))) (q (q (w 0x740b9416783ba 0x284e10e829083bb 0x288e2f186030a2d 0xa4a512c3091175) (w 0x181428b4a39837a 0x78c1c28a228a2f 0xddc06283ba83c7 0x16040f1857a8c0b)) (q (w 0x15ec2a184dc83c7 0x293e50e86889447 0x21e252fc2f3065d 0xddc1dd434f869e) (w 0x1ef44f3833690f3 0x10c09a49e78592 0x2ab60a9829294ef 0x2abe2d6847b1351)))) (q (q (q (w 0x13f2558c47f0ab1 0x10bc4bd4ab3838e 0x11ba000c0010d12 0xdea4bdc171059a) (w 0x25c43a4ab58712 0x2ade164842b077e 0x249a55cc42b13d5 0x262a55dc09b0126)) (q (w 0x13ea55ec46905d2 0xb0c5464abf8a22 0x180c1be42c389b2 0x10ac2d7437d8bc6) (w 0x2a3647986128c07 0x290a560c36d074d 0x3ec0984a438ea6 0x2b1606081329587))) (q (q (w 0x1a5a27fc53309fd 0xbbc1ff4ac7879a 0x163425b875e9593 0x1a1c24082630b1e) (w 0x12e40df84ee8ebf 0x1a4c2e186831597 0x2b362da86990b7e 0xada567c2630b1d)) (q (w 0x98c186858b072e 0x1a1c17284e90ebe 0x12e40df84ec8ebf 0x1a0c566875f8ebe) (w 0x1a4c2dd86970b86 0x2b362da86990b7e 0x139c13189d50b15 0x1d242ac44e589ca)))))) (q (q (q (q (q (w 0x102c1ff44e78b12 0x194434080f513ab 0x1d242c7826504b2 0x170c34185930d0e) (w 0x1a2a568c5b50d32 0x295415b836d119a 0x98c2c78403061a 0x146c290869515a2)) (q (w 0x6fc25c84f309ce 0x133c34882f109ca 0x1a5c3498699159a 0x16ec2df85b50d06) (w 0x1a2434686870b86 0xfee1b683fa89cb 0x10e2272c4e50001 0x2ac0f648cd8816))) (q (q (w 0x134c3af8aca95a3 0x1a0c34b86930d32 0x170c2dd85bf0b6a 0x13aa272c4e50002) (w 0x1d7e25b85890aa2 0x139400085ad1599 0x13960cc858a8003 0x54c565c94d0ca1)) (q (w 0x2b4e1a084e2959b 0x120a566c13b1599 0xe4c2944ad585d2 0x184a56cc55b15af) (w 0x16640094adb837a 0x80406081da8027 0x103c2bf4add83f6 0x2b863b7861295bf)))) (q (q (q (w 0x1a32571c1530521 0x2a324c0c42f1302 0x2b2c09d8a8d82be 0xa4409d80010b32) (w 0x2dc09b4ae58786 0x2b9456687b895cf 0x1ee61e180010b32 0x1a4a566c8550d21)) (q (w 0x38c09047b98f72 0x1dbc21b86330806 0x6f40cb8613069a 0x16942cc884695cb) (w 0xf0c2cc8ae495d3 0x2b6a572c0010526 0x1944207843b0286 0x42cc829315ca))) (q (q (w 0x16644f74ae58786 0x2bb6034813695d7 0x194420789851599 0x1664572824304c2) (w 0x2a32566c0010b42 0x2b2c566813b0786 0x42cc8acd0276 0x16644c04a8d8786)) (q (w 0x43498a8d0786 0x10f23dcc6990f72 0x10ea4c0c613069a 0xf2c3454a8d8b32) (w 0x16640ac89809597 0x1a4c4c0c13b0002 0x2b3634c89990f76 0x10dc56dc34d15b5))))) (q (q (q (q (w 0x2b9600085990526 0x20a577c2551215 0x184c34480690336 0x10dc0a1833b0682) (w 0xa1413086510876 0x2664000859915ca 0x52421e4ae58d26 0x18cc309834d15e3)) (q (w 0x42cc8221037a 0x3ac1c780a695e7 0x174400f80150772 0x1f8c09b80ff020e) (w 0x1a0421680b90f42 0x18cc10d867f04e2 0x1a5c42183d70792 0xa4c4cc8af28773))) (q (q (w 0x457283b915de 0x103c15443b98d26 0x1a4c56683b91302 0x262a154c7b90d32) (w 0x25c00743b98892 0x32409c47a18042 0x260616583be8f73 0x1a8a4ccc56f0d55)) (q (w 0x240a566c6ab0992 0x3ec3e54ae58812 0x2bce0bf81a895df 0x240a57ac3cb087d) (w 0x85c3584af7881e 0x2bee1a0878895f3 0x10f257ec1b50f11 0x11242504aff8816)))) (q (q (q (w 0xefc1c487629603 0x22d2581c4a90596 0x3f457748b58986 0xf2c210843e95df) (w 0x2c1e0c48240960b 0x2152584c5670d35 0x6d413f48558ac6 0x9f40f0857e9617)) (q (w 0x102c53341e184a2 0x20661ac8818961b 0x249a587c2150b99 0x102c4e44b1186ee) (w 0x2c5621788049627 0x2c5e1c983890a0d 0x2c660a681b313b1 0xde258bc449162d))) (q (q (w 0x10bc49a4b1b8712 0x2c7e2c786b2963b 0x2c8635184cd0cfd 0xe244fe4b15962a) (w 0x41c08287ca93fb 0x126c18582fa9647 0xacc1f74b258942 0x6f44fd43ed87da)) (q (w 0x131c13985aa87df 0x74c11e4b278b7e 0x2cae2e185aa9653 0x48248bc91700fd) (w 0x2492047c11d011e 0x10da596c08705da 0x2cbe1a084230b7e 0x2cba2a1c5430af5))))))) (q (q (q (q (q (q (w 0x130435885bf1446 0xefa511c4a50682 0x1aaa597c137003e 0x288e5118b3189aa) (w 0x2cc2599c1590529 0x2cc626886ad10aa 0x2cd611f80990475 0x1aaa560c5331581)) (q (w 0x3d40e54b37930a 0x2cee17883fe9673 0x122a59ec0e70061 0x5b40d54b3f8302) (w 0x2d0e221848e9683 0x22c25a2c1bb09c5 0x1e841df48b189b2 0x21b423847a1876e))) (q (q (w 0x25400d800e90db 0x2d260c0848e968f 0xd7a5a5cab30405 0x82c13e4b4d860e) (w 0x2d4655a83be969f 0x143a5a9c095001d 0x1d841df4b5583aa 0x6ec4ec4761866e)) (q (w 0x2d660b681f096af 0x190a5adc17308e1 0x22b41e04b5d8296 0x5060a088f8915b) (w 0xb2c2548389077d 0x212626c884896bf 0x2d8625081930931 0x234a5b1c0c30265)))) (q (q (q (w 0x11c25b2c6410186 0xb1415b4b678592 0x2dae1648b5a96d3 0x105a5b6cb510781) (w 0x16342c58b6f8622 0x2dce284823516e3 0x26ea5bac1b50f4d 0x1d844934b77836a)) (q (w 0xefa3b0c2c90672 0x6aa16fc2e905be 0x133c5b04b7980ba 0x21de458887696f7) (w 0x11c2458c1810459 0xeea5bec01d003e 0x3043d24b7f87e2 0x240674b81818e))) (q (q (w 0x23e432f40cf8006 0x2e0e5c0813891f3 0x2d4a5c2c16d034d 0x2e1e10081fb018e) (w 0x1eba5c4c1c70459 0x6aa5c5c0af016a 0x1b44244b8d80b6 0x2e4607e8134971f)) (q (w 0x13aa5c9c51b125d 0x9742c54b958902 0x141c04e81d50966 0x12825cbc51b0a12) (w 0x2d125ccc49b0616 0x2d1626285c1068a 0x187a5cdc7770e01 0x21dc0004b9d8682))))) (q (q (q (q (w 0x2e863bb86d2973f 0x264a28cc5bf0a31 0x12bc24d49938a6e 0x14dc3864ba3899e) (w 0x14dc4ad4ba58d4e 0x10c21782fa974f 0x126c0ce84a1047e 0x2740ea81851732)) (q (w 0x12862d785070a12 0x1b3a5d4c0b90445 0x137426f8341036a 0x128626a84a09757) (w 0x2eb62d485a113a9 0x2ebe35f82710d4d 0x19fa4d2c2751349 0x26942228bb184e6))) (q (q (w 0x16841ff4bb38436 0x166421e4bb58b52 0x102c3534bb78b52 0x2eee1b689c89773) (w 0x29125dec1570525 0x2ecc5de4a4582ae 0x9c45d84a45948a 0x2eb25d9c21b1763)) (q (w 0x224c4ee4bad85e2 0x3fc34686510552 0x1a4c2d48599047e 0x6640de86131042) (w 0xbc459b4821831a 0x100c2068b1e9127 0x12742d68892963f 0x2ed417782f10d56)))) (q (q (q (w 0x10bc43d489384ea 0x21ec44986a290f7 0x1a9c32980b5163e 0x8fc07980ff1646) (w 0x208413a818d0332 0xa2c1428bb31182 0x8fa410c21b148a 0x23060c18893820e)) (q (w 0xdea522c36d09f5 0x103442a4b1f8716 0xe5c2934b3784a6 0x2ed62c78bb38b16) (w 0x2efe28489df0a55 0x1fea5e0c7710d69 0x41409c4bc3843e 0xbc43694bc5815e))) (q (q (w 0x2f2641087fa978f 0x13da5e5c0990405 0xf243684bcd86da 0x10f25e8c42d179f) (w 0x13ec36c4bd38686 0x2f562d285a111be 0x1e445ebc0e5026d 0xdb43688bd9885a)) (q (w 0x2f5436c86d306ce 0x2f6e05b882111be 0x2f7608281070f65 0x1a0c139885f0d69) (w 0x2f7e410822503e6 0x1a0c5ee82730d69 0x2f8e3fd817117c3 0x16a42d383431411)))))) (q (q (q (q (q (w 0x2f2410f8bde9413 0x1ad25efc82117c6 0x1a0c1018273039a 0x2f825f2c7fb0fe2) (w 0x4e44ac842f171e 0x1664367842f17ca 0x103c5e9840f0b52 0x55406c86570c32)) (q (w 0x16a42cc813b029e 0x1b4206ccbdf1042 0x2f5416f86d306da 0x11b42d684d10906) (w 0x144c10181c708e2 0x2f8636d88df0db2 0x10b45f3c4a705a1 0x2f743d981331366))) (q (q (w 0x112c0e68be1003e 0x1b3410f88df0406 0x2f9418c80d9090a 0x1ad43fd882117be) (w 0x1dc641087711042 0x1dc45efc0b70ff5 0xbc441c47719042 0x10bc07986cf0da6)) (q (w 0x1dc45ef8137025e 0x2f6a06cc82101b2 0x1b642898203038e 0x1a0c13986b511be) (w 0x20843fd821f0db6 0x168456488448ee3 0x2f3c22048398b52 0x5540728619077e)))) (q (q (q (w 0x133c09b86d70276 0x195c20688390b5a 0x2f7407f86d3004a 0x7cc120823b01e6) (w 0x61410f86db0ee2 0x1fec34182730d6a 0x1dc641080d90daa 0x7cc00e8bdd0481)) (q (w 0xd9c1b688be9073 0x2f745ea86d3003e 0x71c46f86d9025a 0x103457548bf8406) (w 0x96c32b82430da6 0x1b6428988bf047e 0x20e410f86db11be 0x36436a81850ee2))) (q (q (w 0x1a0c13986b50ff6 0x112423840d99042 0x20e6224846a8ee3 0x3664108bdf01b1) (w 0x9742598bb31539 0x28d245fc23b039e 0xbc41914ac982aa 0x2ece2d08bba95d7)) (q (w 0xde25e7c25d153d 0x7343fd4bd58716 0x226644c852697b7 0x76410f87930326) (w 0x1b7411f823d17b6 0x1b425edc82101b2 0x11344488791148a 0x1b642d285a10a22))))) (q (q (q (q (w 0x2ecc3684a45838e 0x105c20183910f22 0x16342c58b1f097a 0x1b740ec821f148a) (w 0x1b4c07986d901b2 0x64c2c74a459042 0x149a5efc793072e 0x8ec3c98bdf1786)) (q (w 0x2f6c08280ff148a 0x97441080d90dba 0x36641080d90dba 0x3644108a150ff5) (w 0x1fec5f188de948b 0x3645228bdd016a 0x3664108bc11042 0x80c06c81cd0f01))) (q (q (w 0x36442f87809043 0x126a410c82103e6 0x16640464a458966 0x169c4dc808d8b52) (w 0x1a241a1813b0b52 0x4cc0aa8613113e 0x208410f813301ca 0x232072c0d904de)) (q (w 0x23606c826f043e 0x2323cbc9330f2d 0x1e5c3098343029a 0x227c34480e5085a) (w 0x23641080d904de 0x1944309840b17a5 0x53c0aa86890d1a 0x4e4097842f0276)))) (q (q (q (w 0x9bc2d48599011a 0x282430a408d81b2 0x364046875481cb 0x23405b8754811b) (w 0xd9c4e4408d81b2 0x149644c85248eab 0x1e5e1a1834d0e09 0x2086204840b0cd5)) (q (w 0x1aec32a8bad0d7d 0x3cc08388998d82 0x3cc0828898913f 0x1ed45d687f49133) (w 0x226430388370bea 0xf4a44cc0f3113e 0x102c5d9868b0eaa 0x4b400e88df0d2a))) (q (q (w 0x2f2405b80f30b42 0x41408385d10d1a 0x2343c080ff0ca2 0x2f623aac0d904de) (w 0x16641b3897d016e 0x1a34205821f0b52 0x3fc3288bc9028a 0x364137808d0f02)) (q (w 0x19443aa840b1392 0x16843c0868d01fe 0x23407980d904de 0x3662058bb2811b) (w 0x9400e8bd70f41 0x41411c800f0406 0x2dc21687f90082 0x23cc5ce843e8eab)))))))) (q (q (q (q (q (q (q (w 0x16ba44fc5a90b32 0xf0404c820308ce 0x32c21688330136 0x194409f863292fb) (w 0x2ece2d08b12973b 0x18ba5e1c6570da6 0x190a5e4c66907ae 0x1a425ebc72307ae)) (q (w 0x1a343288689175a 0x261444c827317b3 0x1e045e0489981e6 0x25f407e88989783) (w 0xf5c49e4899885a 0x18dc32a86bf0d8e 0x2f6e04685a90b32 0x24ac34c833b1435))) (q (q (w 0x110434984d30972 0x184c0d0840b07ae 0x1a5c34686510c66 0xa1c44c8bdb04e6) (w 0x2f0410e828b02b2 0x10404685a90b32 0x4dc09d803701fa 0x32c4be842d0076)) (q (w 0x16a42cc89228883 0x194407a8bb29133 0x2262491c2730d1a 0x185c363897d87ae) (w 0x1fca5edc6370d76 0x1a5c319861312fa 0xb240378bdb04e6 0x1fce065842d077e)))) (q (q (q (w 0x248e49383671245 0x9cc30988990d11 0x2f6a491c0cb1246 0x134441e4bdb924e) (w 0x2f7c3b786c297bf 0x185c5ed838907e2 0x1fcc1e189230c6e 0x54c10e828b02b2)) (q (w 0x1764099813b1782 0x10b404685a90882 0x134424144418196 0x1414236847105be) (w 0x5c41e982cf0406 0x14065842d1502 0xf7c59e42df8882 0x2f02220c3bf004e))) (q (q (w 0x1a7216fc2df043a 0x9c63ba86b504e2 0x39635580e50d45 0x22623bac40b0ca9) (w 0xff23f9c3bb0786 0x12ac27649238816 0x2f6e16f8bb0967b 0x1f6a5efc0fb16c5)) (q (w 0x2d8a16fc2df17b6 0x2d423edc42d020a 0x1aaa5b1c8b9004a 0x1a8c32986a7175a) (w 0x22ce45983ba975b 0x1c8a5dbc343176d 0x394353497d92fa 0x2f6e065883281cb))))) (q (q (q (q (w 0x2ece3808bb30cb9 0x27225f0c09d0481 0x24ee2d0868d1276 0x9bc3698b130cad) (w 0x20cc45c83671276 0x3cc083810501fe 0x16840f982410476 0x1fec06582df085a)) (q (w 0x23412d81629277 0xefc00f883300c2 0x2a8c46f837b0712 0xb7c11a81390266) (w 0x1fec065842d0406 0x18403288329627 0xa0a5f2c0cb085a 0x1fc2141c599114e))) (q (q (w 0xa0c36986d515d6 0xae42d789e309aa 0x16c5f28b130782 0x8d409981390276) (w 0x8142d485a70486 0x80c16f8aa3085a 0xf4a141c7fb0196 0x41c419801f16a2)) (q (w 0x1b4c49e865695d7 0x16a42cc893e9627 0x24fc1378b12927f 0x16a42cc83bb0786) (w 0x1a344918650927f 0x24fc1b38bc304de 0x176409d80f301fe 0x10b42d485a1026e)))) (q (q (q (w 0x248e3fd80cb05be 0xd4099811f02c5 0xefc00f8833020e 0x10b41c4838f0716) (w 0x24fe1bd8be50196 0xf0400f88931065 0x2a8c1418923127e 0x23416f893b11be)) (q (w 0xa0e3fd80cb085a 0x248e01e801f1065 0x8e441988b90405 0xf0449185d9020e) (w 0x1ba49dc42d0196 0x22cc09c892702a2 0x2408287db039a 0x32c216893b000a))) (q (q (w 0x1fec14187791167 0x11ba49dc08d05be 0x237c1bd493f89aa 0x20cc1df801d0712) (w 0x10b409c803d1246 0x1fec14188b30196 0x22ce49d808d05be 0x8e441981710405)) (q (w 0xa0c49d88b3020e 0xb7c21687fb0196 0x22ce02e80e48507 0x2dcc15482750c2a) (w 0x136426884631766 0xdec00784410b5e 0x16a40798105024a 0xd9c0ac821d085a)))))) (q (q (q (q (q (w 0xeb454c85550712 0xb7c14182a5075e 0x1a421d6c2df020e 0x184c34686891412) (w 0x3c03680e504ea 0x1de401e805b054a 0x2a641d68139047e 0x87416f842d075e)) (q (w 0x396141828702b2 0xefc1d6c01f0271 0x60c3bc800f0192 0x1106152842d047e) (w 0x9d430a88b30d45 0x2f6413a8bac9167 0x4142eb800e9247 0x3942208123020e))) (q (q (w 0xa0c14382df085a 0x76411e40e5854a 0xcb45a987fc8883 0x26d2165c2a10596) (w 0x3241d647fd96a6 0xa8416587fd075b 0x177428342cb885a 0x30c064855503b2)) (q (w 0x60c16583c1076e 0x10b42d7823f047a 0xeb621683ac8597 0x56410e82cb05bd) (w 0xb2e0728283050e 0x9d430a87f30d45 0x25dc25a858b0552 0x155454584a91246)))) (q (q (q (w 0x4143fc83bb001e 0xb2c0798123020e 0x4ec0ac828701ca 0x87416f842d0b52) (w 0x141423640e58506 0x155c1bd823b0597 0x7c1e083bf0712 0x10b4064813703ba)) (q (w 0x9d42e844b58fb6 0x8fc08384b51646 0x8743ed8293031a 0x12d614182df04aa) (w 0xa0c25a815301c9 0xad41bd8b7e81cb 0x25f431144b58562 0x8fa3f9c7010c86))) (q (q (w 0x230441949238306 0x10b404682270196 0xa0c14380e505be 0x1a3413a86a69277) (w 0xaa45048a4e92fb 0x293e2d486130d22 0x2c4e2e882750f95 0x2dce11e809d124d)) (q (w 0x1acc4a2c40f1289 0x9d431a86530d62 0x4ec04685a90b32 0x4e45b9806e96ff) (w 0x24ec00481050186 0xa1c0ac82df085a 0x251434b493b8506 0x166431986510d32))))) (q (q (q (q (w 0x4ec072808d0b52 0x237a4a2c28302a6 0x103c3924b7382e2 0x1fca5d6c8210cc2) (w 0xeb40798bad1392 0x16841bd8389077e 0x140ac813b011a 0x25145bf80c916e6)) (q (w 0x24ec21680e502a6 0xeb61b382df0506 0xf0c3f9cbad0875 0x16a42cc83ad12c2) (w 0xa0c49d81530276 0x144c31443ad885a 0x16642a64bb38c5a 0xf5c5744bc38b4a))) (q (q (w 0x12a45af837a95d3 0x25145bf8b73075a 0x54c07282df085a 0x24ec06480050506) (w 0xfc41c8858c875b 0xf0446f82dd1122 0x28424a2c8b912c2 0xac411d84170326)) (q (w 0xe241bd83f1039e 0x11342c64961800a 0x9446f8203163e 0x10b44a28961077e) (w 0x23411380c9000a 0xa0c143815301ca 0xeb616f83ad1276 0xe241bd88df044d)))) (q (q (q (w 0x7c00e83c1077e 0x1f6c21680c9026e 0x10b45ed8b129277 0x4d401e823e928b) (w 0x24ec4a24961820e 0x10b4046825912c2 0xeb43ed80e50506 0x2dcc55a493b85be)) (q (w 0x23443083c1077e 0x7c3ed80e50506 0xeb421680c9026e 0x6341494b1385be) (w 0x1acc2068b3096ff 0x134415482750ca6 0x16642d7820312fa 0x2c4c11a82430b52))) (q (q (w 0x4dc099801d01fe 0xeb4141842d0192 0x293a589c93b05be 0x16bc2d482a9099e) (w 0x133c3564a4f92fa 0x10342d088b31446 0x9d4359897d0ca6 0x16c52782750fae)) (q (w 0x258412b806100d6 0x4cc06585af026a 0x10b43ed8945020e 0x2c4c49d80e50506) (w 0x10ea072c2df075a 0x9d43494283973a 0x9d434542df8d5a 0x8f23ebc6a5075b))))))) (q (q (q (q (q (q (w 0xaa2459c135168e 0x139249dc5a9148e 0x146c2c549458a36 0xa4c0c6823e9447) (w 0x23ee47d8634949f 0x4ec546c5a91519 0x23413a86330796 0x25f2589c0e50fae)) (q (w 0x19445898b318816 0x2c4e3fd815304ea 0x54c3298b310875 0x18d41e585990276) (w 0x1f5c2d487fb1626 0x293a589c08d01ca 0x24f2598c7fb04aa 0x2cc407f8653027e))) (q (q (w 0x166431a86a70796 0x3943eb808d0b52 0x16641e58282927b 0x1f5c04686330b52) (w 0x24f413a80ff01ca 0x3fc4be86510816 0x24ea141c93d04ea 0x2dfc29e493b84ea)) (q (w 0x24f43fd893b04b2 0x258445942838506 0x24ee12a87fa9167 0x185249ec05d0c29) (w 0xa42598c61304ea 0xa0e3fd82831276 0x24ee08280af025d 0x2a324c8c34d1321)))) (q (q (q (w 0x14445034a8d8806 0x18541368618940f 0x2f66221848a968f 0xc3c17284e906b9) (w 0x2fa6186841689d3 0x138a5f5c39714a6 0xac41b14bed898e 0xad41af436186c2)) (q (w 0x2fbe01580ea86c7 0xa025f8c259051d 0x277c15b4bf38b86 0x2256268889497eb) (w 0x2fae2c58beb0b1d 0x2fde23d84d109d9 0x13ba510c5731441 0x170c4bc4bf989a2))) (q (q (w 0x2fee43b89c692f3 0x26ea4aac5c312a9 0xd6c15b4bfd8b86 0x2b9643b8ae497ff) (w 0xdaa2abc55715a9 0x16aa56ac2e905ba 0x100c2c74c01898e 0x301623f82b69807)) (q (w 0xcc619885ad0665 0x222199c4d309e1 0x16ec3a04c07843a 0x99c2c84c098b6a) (w 0x8740fd4c0b94a6 0x2ff60a58bfc981b 0x1932607c21d0abd 0x1902608c3c90796))))) (q (q (q (q (w 0x2f2c5624c1387ae 0x2740ed4bcb8182 0x304c38b4c158a06 0x102c5104c179822) (w 0x306e17887349833 0x307631f83cb0dfd 0x307e1dd8c1503f9 0x191a610c8330f49)) (q (w 0xf2c3254c238796 0x32c2168c1e984b 0x1a5c345890b1382 0x2f0431983d70796) (w 0x9cc11583c31762 0x2ec60ab87ba9217 0x242c115808d1782 0x2c662da8b189217))) (q (q (w 0x176408381051841 0x6ec2704c1f8196 0xf0c2af8c16984f 0x1a9413686d09853) (w 0x1a9421687a29857 0x1ab41a086a2985b 0x27562b989d4985f 0x16aa618c5bf17d9)) (q (w 0x132c2d54c338efa 0x1dfe265877e986b 0x91c61bc14504fd 0x2bc05a87ca9873) (w 0x30f615a83ea9877 0x27f2225c2a70895 0x26c58f49fd875e 0x2a862668aa0963f)))) (q (q (q (w 0x2e02488c4d11221 0x10b42ec4b818196 0xce621583388bb3 0x304a5c7c42f171d) (w 0xa8c5124c138792 0x30ee05b8c3a944b 0x276243ac42b10e9 0x135c52f49d98b6e)) (q (w 0xece21783b294bf 0x2d7a45ac5b31169 0x16c44f74b5f8856 0x21562d9885493df) (w 0x2b22560c4251581 0x133c59e4ac9816a 0x2d9e26c8b66967b 0x1d624afc56512bd))) (q (q (w 0x21dc15447598856 0x2e0e2ec8b828553 0x2cfa53ac5bf14e9 0x1c47a4b3f8ae2) (w 0xea621083a891eb 0x28b24abc5b512ad 0x10ac4f34a2d8b62 0x2a060028a8093cf)) (q (w 0x2d5a521c42d1485 0x10ac3b04b578b82 0x2dde1368b768ec3 0x2bda5b5c4d916d5) (w 0xc46c4af7828a 0x30fe2d888fe91b3 0xca518c5bf1461 0xf6c55340338846)))))) (q (q (q (q (q (w 0x31062db857e954f 0x123a621c41f0879 0x16dc0f04c458ade 0x311e13781a883c3) (w 0x2c0a5d5c5bf1755 0x170459b4b03800e 0x17f626185fc966f 0x10fa1d2c4290749)) (q (w 0x9b45fe44298b76 0x3126137876697fb 0xdba625c5bd1409 0x10b44dc436f8b7a) (w 0x21b6298886c9373 0x21aa555c26b1555 0x107c21d486b89a2 0x126c02282fa989b))) (q (q (w 0x10844c940458932 0x109621284fe8843 0x2cfa27fc42314e9 0x13644f349938996) (w 0x29d626487f693cf 0x1462586c41f1619 0x13643b045198846 0x2cfe2e08b768ec3)) (q (w 0x23625bbc42d183d 0x158461f48d982b2 0x30fe264891e983f 0x2782211c4231461) (w 0x135418d49e1884e 0x286e2da8a1a8637 0xee24dbc14b136d 0x131c5d543b989aa)))) (q (q (q (w 0x2c0e2158b029463 0x2aaa5d5c5c11891 0x170c4354aab8b86 0xbf602182fc90d7) (w 0x310252dc01b14b5 0x253c1684c4184a6 0xd7a4a7c36b0892 0xc5054c49861e)) (q (w 0x3146113828e989f 0x184a629c19d09dd 0x6742798b2d0686 0x314c26986890336) (w 0x9cc14a8293011a 0x10bc50e4c538676 0x184c1a1868918ab 0x314e1398c5302b2))) (q (q (w 0x315e38583430c59 0x316630883430cb9 0x2f0262dc24d13dd 0x10da629c22b18a6) (w 0xbea62ec5a90b32 0x8ac5e04c5f860e 0x30f661e835e98c3 0x314c48585a90025)) (q (w 0x2345ce843e8027 0x242c2d48599052a 0x4c1398c6118a6 0x4c0a989fa8027) (w 0x6c100401398c2 0x16842cc8ade973b 0x314e07d8ac495bf 0x189a631c09b0a1d))))) (q (q (q (q (w 0x166421f889f0f2e 0x2b84319489f8b52 0x31961a0892895c3 0x120a633c13f0cad) (w 0x3a634c46b094e 0x17ac5624c6b8182 0x23dc4d04c6d8182 0x31c605b813298df)) (q (w 0x15d400982a918c1 0x98c1494c7384e6 0x55c0ac8ae098eb 0x16a4639869918ea) (w 0x4c3498c611216 0x634404401384e6 0x25260a9894895c3 0x317223ac47508f1))) (q (q (w 0x300c15444799216 0x2b6c23c81950332 0x9cc13586830026 0x6bc45a447989b6) (w 0x2b6e44d858a9217 0x1a4a601c40b1015 0x1a0c0098479037e 0x156a009c27304d6)) (q (w 0x2f9c238426b88f6 0x11e606085ea84e7 0x1e945c0842d0ff1 0x144c38c45eb800e) (w 0x3940fe4be78e2a 0x31861eb8bc298bb 0xeea639c89b0b19 0xbc42464c75871a)))) (q (q (q (w 0x31e6176802e98ef 0x8f263dc1bf180d 0x2fc0fe4c7d8126 0x13bc28f8be898ff) (w 0x32060e78bbe97d3 0x177a641c4b90b1d 0x7f2642c4b90a4a 0xd1445a4aa99552)) (q (w 0x12fc02c81a0990f 0x322620784fe80b3 0x27762d4859913b9 0x10f2645c25310a9) (w 0x96c11f4c8d828a 0x324626a849c991f 0x7f2649c24310a9 0x27d60e789f50042))) (q (q (w 0x163264acc170875 0x22ea226c44d163e 0xeec1e087f905ba 0x22fe0c288be992f) (w 0x326629083910ab9 0x157a5cec01d1739 0x14a264dc2e505c6 0x24c1204529839e)) (q (w 0x32760cc8bb48127 0x28b264fc1990935 0x3140fe4a2d879a 0xff4503857e9943) (w 0x2b6656c8c0e940f 0x15fa651c3c90875 0x25bc2af4ca58aca 0x156c56b855e994f)))))))))) (q (q (q (q (q (w 0x4c14186369953 0x32b6111855c9957 0x2d961cf80c916c9 0x8c2657c7790a15) (w 0x4c3404cb18026 0x4c3bf4cb38002 0x32d623d8a7c8eff 0x32de13181bf051d)) (q (w 0x123265cc51b0ab5 0x32ee2b881810996 0x21dc32a88cd0d7d 0x32f62b88230919b) (w 0x32fe00982750d35 0x29f2427c56d109d 0x330e23d8cc189a2 0x162a662c4cf1109))) (q (q (w 0xf2c5604cc784b2 0x105a665c0ad1993 0x1743834ccd82a6 0x15b42b486c0999f) (w 0x13cc1868ccc99a3 0x154c29081bf0526 0x12e41318cb70b16 0x72429a81ec999b)) (q (w 0x98c666858e99a7 0x16ec2d54ccd8972 0x50c09f860e99ab 0x2226009888899af) (w 0xc7a66cc877086d 0xd0c4664cdb80ba 0x195430b81430d76 0x337643b85aa919b)))) (q (q (q (w 0x8ba66fc1590525 0x6145224ce18026 0x338e0bf81a6948b 0x2322672c3930a55) (w 0xd3c17b48c986da 0x14dc38a45238a46 0x14445424ce78a6a 0x33a62bf843b150b)) (q (w 0x33ae01e80350341 0x33b645487430dad 0x33be26684cb0e05 0x33c62e085bd0e71) (w 0xa9c15282af1335 0x33d60c1876499e7 0x73c2854cf784aa 0x33ee2b983fe99f3))) (q (q (w 0x33f60cf81990105 0x170c43b8c17087d 0x5342e1889699ff 0x152a680c3570c42) (w 0x9442e64d0397ce 0x341607e87a484a3 0x22cc0994d07826a 0x1c32684c0ff1167)) (q (w 0x440b24d0b8812 0x69a008c1a70352 0x91458741658cda 0x19b60da827f0ece) (w 0x137a2a1c543086d 0x3fc1d9416582ca 0x343607d85d4961f 0x462e585d30021))))) (q (q (w 0x1c522e5c44919cd 0x174e38b852d0892 0x1c32687c0671091 0x2df41394d118aca) (w 0x34562398bec9a27 0x2fd268bcac90f49 0x151421d4bf5838e 0x236e07e88da8a8b)) (q (w 0x9f22a2c54504f9 0x166c2bf453f8a7e 0x54c459453f8a7e 0x8a268cc25701fe) (w 0x4c13e4d1b811a 0x347e00985aa9a3b 0x1124251857d0941 0x57d9012)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6308741166),(8,18278913336523845708099275674582581282),(9,516155),(25,12027786090100822720584),(34,8781713157805590560972),(44,41875550224947326936498483198006788234),(68,106115422945456),(70,12416393279),(71,8117414157133615882380),(73,842270998262898835),(88,842274297670213779),(94,999917878961709191),(103,963870386017198219),(108,4243161012352271491098),(114,14429921343),(160,4722659249284238778385),(178,39549117016118478766635654834431582250),(179,34458075464566542386397202),(180,23757406307),(181,1819509228529057826),(183,23757471843),(229,4612167936026263920666),(238,12215181455),(240,37783433282878050847334432),(241,1427417854162581457445396562946634865632149570),(268,297135834677153679077911314456),(296,123617277192009961460531234),(309,136905574195384),(312,105565600006207),(313,8781668110263102259334),(321,102816552321087),(340,138554572808238),(351,101167351931015),(353,136904365957321),(357,8966162570948157792422),(360,963883583378350214),(367,131953610063935),(379,1139543212648366288),(381,113263389532298),(382,128656552321179),(383,128656686538890),(397,8966180598542350532802),(398,133606502392010),(408,936862535504150670),(409,1085495067505451184),(412,118211393175694),(423,1085484072456282306),(426,954878033860771985),(432,131955422773392),(433,959381633421082768),(434,131955691233424),(436,2028466291749516060052333485178886),(437,133606435258566),(439,40047821101525890471377577928273690649),(440,6530723898583639613472),(444,117661972979858),(445,133055135768722),(446,1427416492866919709398011996156749585058431042),(449,1139544311555875029),(462,8117414166479666126996),(466,4353827965996922167366),(468,47833453879321),(470,117653516050487),(473,113809990828177),(476,9150679567226556186822),(489,999917328870596743),(502,136354006220952),(503,106113610784913),(507,21270041529267106620783295823748530190),(509,36876480672772091640733770),(512,8191327264457341984921),(524,16913244316),(525,4722875441310490427409),(528,47834259185689),(529,549504033309188158),(530,517963990832963654),(532,544987237864570912),(544,8929070911221920907410),(546,7121294494496553648182),(547,13282155690358707970088),(549,16242262243),(550,76473708765672976156090523),(552,118761685827734),(570,36271648855093902892662818),(571,999917329071677587),(572,101167351947411),(580,999917878962176201),(584,136905574195416),(592,1099011915513610422),(595,130857051955366),(596,968389382498336903),(602,614091407688958056772104536210),(626,139104597016753),(627,76473745668182069678317762),(628,130307765969102),(639,62128581632032),(651,297140974715023048830643142690),(652,62128313196576),(657,5030644245473768577275681973067970),(658,1117027414004564156),(660,9298262511619103187123),(668,15053083661530871545910),(670,1139516821147566234),(671,2596457950851631942132952361041952),(672,6825871803763126665248),(673,2596457951153937256092490911154256),(674,21270183535853053485342288740220370976),(683,131957033476281),(702,601709890199977698209051918396),(707,136355885326525),(719,553993337540182041),(738,14351864145614343323654),(739,66528238559257),(740,14942159955973048975366),(741,1058470721364090935),(742,1842027226665910306),(743,14499591248083033849922),(744,80273610948654),(745,9150643531281301692502),(746,999887088542490771),(747,999917878961684615),(748,118209782169742),(749,1121496924475826326),(750,124804368777350),(751,139104597450940),(752,3318087),(753,14942313105852063088706),(754,80273610948675),(755,1089951383434608754),(756,15052993570294320398402),(757,878302542450212950),(758,1080944184179867760),(759,8929066404872709161106),(760,9335147005764091478195),(762,702641815480746012),(766,563012083009781840),(767,111608014168134),(768,1116972981198831736),(769,15973671119),(770,8966117537701804040339),(771,1053922586415644778),(772,657604719695413264),(773,562985691509096496),(774,62127709175822),(782,117658549690448),(813,8929296118144344219787),(822,556723222385039251596321782262009140887584),(839,1058449279075721355),(929,105562780868657),(930,495439944778072134),(931,62127709175878),(932,121510599205058),(933,38688024583651682209234961),(934,1117024659184681049),(935,316946804609817446646217383953),(936,6604632503404632440891),(937,977399330331181209),(938,64986662719836433367130265),(939,38689980154717171209453627),(940,8781623074816718921863),(941,130857723322563),(942,100615380738099),(943,626472924403076050965243756749),(944,118211392749710),(945,589326562089671427694869889166),(946,1094478076094898346),(947,38689795484596856347287584),(948,131951865233501),(949,999887088743768206),(950,8855139778499468304443),(951,508958440845156369),(952,1094505567106941094),(953,12483256427),(954,837755298839748666),(955,68725584363552),(956,14161502355),(957,136351656632407),(958,136353804632183),(959,481917598943272974),(960,12482781247),(961,4722911470107442675744),(962,37782879889577884168896591),(963,316949224232560298457716695088),(964,2454451369739659004851612786491424),(965,8965991420966902775942),(966,4243165518152532975642),(967,34156212980577554080808998),(968,118761685926041),(969,16980541611),(970,38690238206454625577926688),(971,131955220422673),(972,1121523864993988761),(973,1139547611231568050),(974,999917325514907790),(975,999917325514915993),(976,67103352950434546278785162),(977,8191075029340083896374),(978,963850593868234838),(979,4722659249834732945440),(980,138550948356154),(981,105565599572026),(982,12885958746),(983,80273610948698),(984,1134987379708313724),(985,864771402066083904),(986,837749804301860922),(987,837755852756664378),(988,999917325112164487),(989,12953518240),(990,118211460325578),(991,130305081442464),(992,139102986444960),(993,129205234262170),(994,1135043459901522039),(995,1117005969500332110),(996,963875885588340800),(997,819735405792378934),(998,869295343665315976),(999,9150548936445525671993),(1000,1135007169977966679),(1001,1117010367546597430),(1002,999912927468404875),(1003,117659958689855),(1004,113810192121995),(1005,118210050654355),(1006,4722929496602459209788),(1007,14315123807345938333762),(1008,1117010367815278650),(1009,999901932352118931),(1010,1139547611231617208),(1011,8191327264456335310998),(1012,106115422945458),(1013,1139516821147631770),(1014,103366643826827),(1015,842270997189091467),(1016,864771402401169472),(1017,9297861645066536943648),(1018,102814740168794),(1019,4612194985665601798223),(1020,122060220686486),(1021,12886392895),(1022,549707644280561925062374015110),(1023,1117025761380720704),(1024,1116998272918937664),(1025,1089988770453708864),(1026,1818735),(1027,1139547611231699122),(1028,133606502391978),(1029,576511335677427744),(1030,136352327803005),(1031,1135044010932404336),(1032,129205569806490),(1033,1139547611231748312),(1034,136352327802993),(1035,1121524414682103894),(1036,9335137999662871871633),(1037,16644571265),(1038,136351656714294),(1039,1094478076094898330),(1040,138548934844507),(1041,139104395731104),(1042,15704998011),(1043,1134992872366907451),(1044,38690238445174546309562430),(1045,8929061886975671803965),(1046,1089976668779077696),(1047,927847083804196911),(1048,113262583472192),(1049,8191322725120096682118),(1050,14832328853),(1051,927821796849270862),(1052,1094505567107219622),(1053,16644964481),(1054,1085498366644265136),(1055,16108044399),(1056,139104597401788),(1057,136353803870254),(1058,130857655943357),(1059,38690238458686994794610744),(1060,999913480378237063),(1061,4611978786491785805853),(1062,563014831990071358),(1063,4243030393119402549274),(1064,999917325313589401),(1065,4722659250934043238417),(1066,563012083009683516),(1067,38690238463189494776291420),(1068,999887088743792787),(1069,1085498367919333575),(1070,33249407921889691792883726),(1071,12550815898),(1072,9150454358654328242328),(1073,6530642832140206915598),(1074,119306676412550),(1075,71939277558301695017074823),(1076,7711315545692685828144),(1077,616566980813153411068942843936),(1078,589327770314104860232867307542),(1079,6530723898583773806624),(1080,1116976274834137143),(1081,1116994970223206443),(1082,118761685926095),(1083,95),(1084,8966117537701803770003),(1085,113810192121991),(1086,1071985919098314891),(1087,72846562344923268971364496),(1088,1071985919098216587),(1089,38690090632502035633012768),(1090,9335137999664885547178),(1091,134705007132828),(1092,4353949547791953354790),(1093,42041297813759992265004813484311380000),(1094,1139544862318485724),(1095,38689795687281930933903407),(1096,136355885498585),(1097,103366643761291),(1098,132506990543049),(1099,6973445756352802979872),(1100,396360202146021393),(1101,9039481123398356762680),(1102,35666521691354353029759001),(1103,8855364976074566393888),(1104,1139544860908855483),(1105,8744553898448700424272),(1106,71939646493174924548374592),(1107,131951059542065),(1108,1080943079768596527),(1109,33249407921889691860066342),(1110,8191322758109539254415),(1111,9150449786876590481433),(1112,36876185380734129878220847),(1113,8191228170421394473114),(1114,563012083009585200),(1115,7084252354570109820987),(1116,999917328870465671),(1117,995414828352340162),(1118,999917328870744214),(1119,9335169523209855262903),(1120,12617998475),(1121,129205234262194),(1122,7084387452663326171179),(1123,9298280542513307254996),(1124,302093037177474007727421743159),(1125,136903694032953),(1126,7600896313670597541946),(1127,6493974576207536177288),(1128,9187528012229667905686),(1129,684627416971264024),(1130,601702334265841999153923293240),(1131,515043508537341656271311437958),(1132,62871522186868501603516555),(1133,999887088743751819),(1134,8117436675131752743052),(1135,1094477526070509718),(1136,1094477526070542490),(1137,106115422830746),(1138,38689795687284129889910801),(1139,9039481125597648486460),(1140,1094503914685292727),(1141,1139547611231781084),(1142,963856087936098331),(1143,16913006721),(1144,977398780709625990),(1145,508958440845213713),(1146,8191322754810400415879),(1147,133605831188693),(1148,529885489643861556370325504032),(1149,450656118203813647789911883808),(1150,1094498968359362743),(1151,38690127778220902934364222),(1152,4612235522460495888446),(1153,423388948413816864),(1154,130855911104678),(1155,134156727967954),(1156,16980541660),(1157,797205861105492048),(1158,4464404833902378024992),(1159,36876591438814822623879230),(1160,136905372827856),(1161,837771247530205330),(1162,4612194984015730270287),(1163,62871485144761566481203340),(1164,1121528814340014256),(1165,1121528813333381296),(1166,869298094524833945),(1167,36876296263881448235851818),(1168,72846562326914918312853680),(1169,103366643630219),(1170,62871522110311706454532236),(1171,118211594543254),(1172,576509136184401952),(1173,8781650092566124912779),(1174,38690127764698557099524143),(1175,1099011914909311159),(1176,725149915059814488),(1177,693638465322098827),(1178,15772401871),(1179,4058707078016749674510),(1180,109413756493959),(1181,842261101517365390),(1182,6715263404610951700495),(1183,129208187142310),(1184,73450914385104509913620614),(1185,8966176068551893532811),(1186,1139547611231387825),(1187,4722929484506220658720),(1188,139101174431901),(1189,869297544769020057),(1190,4722929484506018873373),(1191,73451025250241278253842632),(1192,458091013175300982749267083404),(1193,999912927065718923),(1194,292768064666533913),(1195,562985691509096473),(1196,941322697173598240),(1197,38690238445171796456726590),(1198,122056126611489),(1199,4612095880082298912797),(1200,999902483919929483),(1201,4722789871818059030553),(1202,941322697173598296),(1203,4722789871818059030557),(1204,8191327234217752035463),(1205,4722875450107926011952),(1206,1089993170111619273),(1207,977351494192562208),(1208,549489738181656650),(1209,531473140380483654),(1210,1085498367852282001),(1211,16175161566),(1212,423388948346707993),(1213,1071984268556034183),(1214,12214550591),(1215,4722875441310759321679),(1216,8191327264457945694343),(1217,563017029738184778),(1218,1925342),(1219,71939646574251814482936002),(1220,1071980970021011591),(1221,9150666055327558467782),(1222,5719040153687721467986),(1223,995365892702011472),(1224,38690238422645002025041937),(1225,486447590205251631),(1226,1139540454338682926),(1227,614085362801592058547415859383),(1228,1053942376617959478),(1229,9298276039463033012434),(1230,8892402629995448893585),(1231,37783433399996382318174270),(1232,1099011914909532372),(1233,3468402267055859392541),(1234,12482764855),(1235,999887088609575051),(1236,9187550532977188077721),(1237,9335174018564219273410),(1238,995365892701945888),(1239,869297544366366874),(1240,1085498367919128681),(1241,131402378166411),(1242,67102983740807103183405190),(1243,544971293200973849),(1244,534855082416361340200658010191),(1245,38688024583651132520529945),(1246,101167352135815),(1247,1949903),(1248,1121530462130938039),(1249,116560246309013),(1250,576529477887787040),(1251,423388948413816857),(1252,549489738181656602),(1253,38690127728669760617431095),(1254,38689980154724318236598334),(1255,36876185524866912287866959),(1256,8892402621749313249456),(1257,7896026202252887867535),(1258,3468397754109376307226),(1259,1139543212648169673),(1260,562985691509030944),(1261,36876185524866361928048666),(1262,508957339655839761),(1263,133605831123122),(1264,4722897966455654572094),(1265,1974494),(1266,38690127764705704931876926),(1267,1053960524265021644),(1268,1085497268139327633),(1269,1818831),(1270,8670987650219026014347),(1271,563016481593065532),(1272,103366643826845),(1273,121509726724252),(1274,1094477526137757831),(1275,1121529914053034197),(1276,124806851911818),(1277,106114684551325),(1278,14564352151),(1279,1139516821147631786),(1280,38690238206454624839532573),(1281,8117414157133615824923),(1282,4888650045273050192476414616731680),(1283,40378910957826703127137852536375443482),(1284,3948013102774872055822),(1285,837755303000883335),(1286,133603012305043),(1287,16712081616),(1288,1139540462862344379),(1289,1121502422705299616),(1290,133603213631642),(1291,8966117537150907105427),(1292,38690127778218153081495614),(1293,563001635836788765),(1294,16175055055),(1295,4888650036809388863586282358145084),(1296,3468402267056396263453),(1297,1139547611231781052),(1298,121510599155912),(1299,100615448510510),(1300,1139544860908806301),(1301,1071986469458690235),(1302,4612231017210057261081),(1303,38690090857708407898202174),(1304,7600923311626445979695),(1305,1085498367919333552),(1306,999887088273989767),(1307,38689980177243966513332286),(1308,106115489857681),(1309,5719040136093387677746),(1310,6825871803763126566944),(1311,3948026620171965292614),(1312,1134973634403524654),(1313,968386083359834265),(1314,1139541563380875451),(1315,132504104689824),(1316,38689980177243965640892478),(1317,38690127751196555317272638),(1318,616567892008685805612539707424),(1319,869298094726185114),(1320,1085498367852478640),(1321,1139532215182966941),(1322,4243174525901812154442),(1323,869298094457725081),(1324,66498742345056558871937164),(1325,999917328870269063),(1326,1085473625686147217),(1327,8670969628123868012742),(1328,1085498367919390891),(1329,139103993299101),(1330,1085498367248244934),(1331,423388948413816861),(1332,1085498367919390909),(1333,1085473625417711761),(1334,122060287959175),(1335,9335115460773275992221),(1336,1949911),(1337,8375371313497579864114),(1338,563012083009781839),(1339,999910728445051019),(1340,7785075489943191248922),(1341,1121502422705299632),(1342,130857454813366),(1343,8929061901822569136274),(1344,133053390708871),(1345,1121518367435989142),(1346,136901546647641),(1347,139102986543292),(1348,9187564044324886380738),(1349,1121515618656944322),(1350,121501940965408),(1351,999917878961954951),(1352,71939646574253464287297730),(1353,1121515617918664857),(1354,1121502421899804825),(1355,9298280542513911234761),(1356,1925335),(1357,75264192578196443431100617),(1358,139103993299131),(1359,1089974476467519658),(1360,136904834932815),(1361,842273746773524627),(1362,8597155634079757295766),(1363,1121514519010926745),(1364,56524071293044243475513390),(1365,5050916750343899865333177101279264),(1366,106115489988765),(1367,9187564040477333979289),(1368,136905573990601),(1369,6604483882421463040082),(1370,133055471313042),(1371,118761685901459),(1372,1761487),(1373,118211392790675),(1374,9150666055327558607046),(1375,9039454100151123722290),(1376,517963990832963606),(1377,8191075030989150511246),(1378,999899733328871571),(1379,1116941641694167065),(1380,122056059527303),(1381,117653717237785),(1382,1053955574717079606),(1383,139104060408001),(1384,5571448169104933314610),(1385,4722875450107657576496),(1386,133606435135689),(1387,138554908754137),(1388,76171514204269011489194167),(1389,626468993438311981215732400184),(1390,1089973376754573478),(1391,563013729324072989),(1392,133606502391985),(1393,106115490054301),(1394,562999987106488352),(1395,999899733328863374),(1396,4612231017208446648345),(1397,4908892834447809662251129562611855),(1398,999912927468372113),(1399,819741454247182390),(1400,4722789871817521831953),(1401,6309281903255759478798),(1402,4722789869068742819865),(1403,563001636373930013),(1404,9150404751430072582169),(1405,2454451369739659000348013159120928),(1406,2454451369739659004851612786483232),(1407,4722789871267766075421),(1408,1094505567106973866),(1409,8781618566815152193671),(1410,576508586428203033),(1411,1058448728715903115),(1412,837769594638655542),(1413,38689795484596856615723040),(1414,50033685176349),(1415,113812004118673),(1416,1094492920843780243),(1417,101717040701503),(1418,12214722614),(1419,133606435135701),(1420,562985691509022737),(1421,119311374639250),(1422,1925327),(1423,133055739748507),(1424,113261912383542),(1425,842273196279382070),(1426,8781708649256818393226),(1427,4501537040869875998767),(1428,1094478076094660755),(1429,4501537039220608606270),(1430,70427603630808318149271692),(1431,8191327264454791577735),(1432,100065222320144),(1433,106115221553297),(1434,103366643761299),(1435,4612194984015260295197),(1436,4612167953619255418909),(1437,36876185524866912287842330),(1438,1139543212648366256),(1439,4169256924873861890073),(1440,6161707950666083065870),(1441,8375371309098996416554),(1442,508963937799643153),(1443,864791193677455376),(1444,36876296263881447094837295),(1445,453136230334535913870138818642),(1446,941365585442832528),(1447,38688024583653881769361433),(1448,73148203409443723760812178),(1449,873796744135131270),(1450,8966135548799832473746),(1451,4612194960923368357905),(1452,6161743979463571816470),(1453,1071980969417162886),(1454,83568924041249),(1455,968391031765778567),(1456,130857656139978),(1457,73148203409419531283742855),(1458,968357492902936600),(1459,124259244040358),(1460,968390481809039554),(1461,1017931727178743942),(1462,8929224049003488002194),(1463,130306960687260),(1464,1139544860371943580),(1465,1094477526070378631),(1466,38689795484595757036986400),(1467,7932942225440269975638),(1468,33248374904215516744040465),(1469,132506923581642),(1470,130857051480199),(1471,106115489947808),(1472,100615448510550),(1473,8191178612130775646294),(1474,6161707950666083065898),(1475,873799495061913738),(1476,6604483851631446155306),(1477,84122774093914),(1478,5276264235128024588326),(1479,13960339591),(1480,999887088743727243),(1481,9335174031210079281335),(1482,9187564047075276095689),(1483,9335174031210683580598),(1484,1071985919098724522),(1485,927810248621277216),(1486,101167351849095),(1487,507950),(1488,864759853837975584),(1489,132506923581610),(1490,117659958960218),(1491,316950433047627392150577594423),(1492,968379485417554071),(1493,508942495779250208),(1494,16912711773),(1495,102266795933759),(1496,12953518233),(1497,9298248963432396005392),(1498,1139547061408858300),(1499,414374600655503377),(1500,100061799694365),(1501,4501523518525920698394),(1502,106115489988761),(1503,1135043461848514738),(1504,12886425663),(1505,544999332492337208),(1506,999901931882307726),(1507,864749957629435968),(1508,1116978479696125980),(1509,999899733731573907),(1510,36876591452328370553708631),(1511,1139543759182545066),(1512,1004408278140788800),(1513,4722789871817454780433),(1514,121510397894802),(1515,136349643128921),(1516,8375371309099063795754),(1517,8191322743262038540422),(1518,864793943195304000),(1519,999917325514940563),(1520,950362337122140307),(1521,864782948078452799),(1522,968374534997680271),(1523,9298249001915302977622),(1524,5132056293794258397812074032267420),(1525,9335115465721481019580),(1526,4722875446807511826479),(1527,65289410570967669760229521),(1528,1139516821147680944),(1529,292768064398032928),(1530,8966135545502237212723),(1531,136905372827824),(1532,132506990543024),(1533,50583440990233),(1534,35737819283481),(1535,8892285521561663324305),(1536,38690127764709003466620975),(1537,4722776358269860708381),(1538,1121524414548639938),(1539,1121502422638190768),(1540,16913465473),(1541,9335151509361906958493),(1542,1121502422369714342),(1543,1121523865061171383),(1544,136349643120727),(1545,117657945710681),(1546,134704335896755),(1547,136353804386393),(1548,423388398255300637),(1549,9298212923638247186507),(1550,963883580156223566),(1551,4612231017211601076286),(1552,8191029988944757440598),(1553,1053925882802675799),(1554,1089954680358510679),(1555,38689795687284129957158929),(1556,1044952773643403353),(1557,963875885588070463),(1558,6715335503443319767094),(1559,1080977172481056822),(1560,508963937866612783),(1561,614082943732089369670984646718),(1562,38690127764705704931737647),(1563,4722659250934311682077),(1564,4722659250934244573213),(1565,84122774093878),(1566,65592121861922765657014416),(1567,4501487493027436552234),(1568,4612235521359776063517),(1569,576511335945863200),(1570,4058765635258407272490),(1571,4058576456583313965070),(1572,1067468024477974672),(1573,4888650045273050160951217225138208),(1574,576511335945928736),(1575,102265051635847),(1576,9150454358654328373400),(1577,999899733328896147),(1578,1974479),(1579,1135020365459718225),(1580,927827294809628700),(1581,4612231017210392829981),(1582,968374537145204799),(1583,114912791191690),(1584,544999330814558233),(1585,1094498966211616915),(1586,576522880616620064),(1587,864776894657339417),(1588,1117024664956977318),(1589,873798943158386822),(1590,999900284628238483),(1591,1099011914909589718),(1592,999899733328871577),(1593,626464157735033522699033575480),(1594,9039904513996642492566),(1595,36876296268389995665547306),(1596,128103306305670),(1597,1121528811319943351),(1598,846779546229465235),(1599,968375087236792473),(1600,9298276039463032807607),(1601,139104395952316),(1602,1139547061408899260),(1603,4612194984014454849553),(1604,563012081130143773),(1605,4612194984015327404061),(1606,4722789871817522159645),(1607,102815746990234),(1608,129758144315562),(1609,851249056633938012),(1610,74961296707188074933354528),(1611,8191349782456284315798),(1612,1139547609755197624),(1613,136903225057464),(1614,1139547061408465073),(1615,1071985919098495146),(1616,968375087236792467),(1617,4722911470107778277408),(1618,4722929496600915697724),(1619,75264192388993573846745120),(1620,1135044011537268920),(1621,819743103312715800),(1622,9187577545776577298584),(1623,1099011912291991699),(1624,549472143847800858),(1625,12483018798),(1626,1121528814340161718),(1627,139104395731128),(1628,1139547611231748280),(1629,486447588594638895),(1630,3947882487940049616922),(1631,102266795712559),(1632,132506722255030),(1633,136905372745910),(1634,1139543212648317098),(1635,1139544861982597307),(1636,517963990765346838),(1637,517963990765592601),(1638,139104932995265),(1639,8929151935873978343439),(1640,128655343706227),(1641,4243030392569445408790),(1642,4501550554418611208254),(1643,83572547657757),(1644,70374918914128),(1645,33248928387619565565501457),(1646,576527830432464958),(1647,106115489988753),(1648,549472143847866394),(1649,6309281903255759478822),(1650,138555110105305),(1651,133055269232695),(1652,5050775591933961418681427186647072),(1653,1062952877964779659),(1654,1080969473349263407),(1655,128656685785135),(1656,136355549028417),(1657,138555110088899),(1658,1094478076094898315),(1659,1094480824873967755),(1660,1099011913835569335),(1661,3468402267055859392538),(1662,1067467471634702478),(1663,9150548914448447840288),(1664,4888590615990878593067447453466672),(1665,5111766447781489331753722070089784),(1666,7895913613911135404118),(1667,549710060877723473718491005014),(1668,8191228170421394473117),(1669,117656133541974),(1670,999887088743817363),(1671,999913480378261639),(1672,117656133787734),(1673,8781668110263102259343),(1674,8596759261228730548271),(1675,67103278884206483952713814),(1676,999905782857687197),(1677,136352328261695),(1678,4722659249834733010976),(1679,4722915986902753198139)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x159c690c01319b9 0x34962db827c9a47 0x349e40b8a910abd 0x34a605780fb025d) (w 0x34ae28789df06f1 0x3382696c4ff0e25 0x2a142bf4d2f81e6 0x348e2d98d229a63)) (q (w 0x33824c8c5b31321 0x23b45034d3391da 0x103c2da85670e1a 0x11a2503c65f049a) (w 0x27dc15b4d358a02 0xd641ad89f79526 0x159c4cf4d379236 0x34e64048710933f))) (q (q (w 0x294a1b8c5c306e1 0x34ee25c858f1466 0x1c3269ec013112d 0x170c13f4d3f8ae6) (w 0x350e27f86fe9a83 0x1b943be8d370b5d 0x351e1c584169a8b 0x30e26a4c0130ead)) (q (w 0xf0c4794d4b8b86 0x353e43b8d489a9b 0x34ca427c013109d 0x1632699c56d0392) (w 0x2bfc3864d518a36 0x6d44ec4d538cbe 0x1c4c6858aaa9aab 0x15026abc4c1098e)))) (q (q (q (w 0xe4c49045418026 0x205c13584d10abe 0x32ea490c6e50e26 0x3ec6824cbb85e2) (w 0x190431083b31592 0x5140a5814d0cbe 0x1c641248d248767 0x2b0a682c6bd0026)) (q (w 0xcd417c87a5015e 0x18841ab8d0f00d2 0x52c0a6865f0c82 0x10bc682813b028a) (w 0x133438987110dfe 0x1a2c26084c70996 0x4c3be87cf0b56 0x1af436885b70ace))) (q (q (w 0x355a561c8770e32 0x133437f842f0766 0x10bc1d94d058d16 0x4c4cf87188767) (w 0x12b41ac89109a1f 0x1c4c40b855f1526 0x128c4c94d258dca 0x16dc2b3857e9aaf)) (q (w 0x12842888d0b0492 0x34146878ce70b96 0x69a6acc6a50e32 0x69e009860b03d2) (w 0xc3c1ad89f70445 0x18842688bf709e2 0x6cc4908713102e 0x6040d381af036a))))) (q (q (q (q (w 0x343c6738d590e22 0x1b9443b8ac31a0a 0x1c6434586a50d7a 0x2cb427941e98da2) (w 0x2b0e00981ea93ef 0x8b2444c8890e29 0x159c6584d058026 0x356645a87109a1f)) (q (w 0x13343898c550dfd 0x8c0974d5b898e 0x23b4168801f02a6 0x26142538471085e) (w 0x357607984d50892 0x1a2c0098d5b0b55 0x16d443b86bd0ace 0x35863be8d5f8e32))) (q (q (w 0x1c4c4fdc1bf13f5 0x1c34476840910aa 0x35960a988ec9ac7 0x25c6b3c1dd025d) (w 0x172c28789df06f2 0x35a607986a51aba 0x358e6b28d630e21 0x35a40ea80951acd)) (q (w 0x3cc0f486bd1aba 0xd342018af09abb 0x6f4389811d0c42 0x88432081bf032e) (w 0x93414982910cbe 0x35946ae8d630486 0x21dc0f486bd01e6 0x357c6b087190b6a)))) (q (q (q (w 0x8bc0e38a0695e3 0x4c0a9865f049a 0x15f43884a078ace 0x1a2c687817f0302) (w 0x35622bec5b50ace 0x1c4c4048621069a 0x6fc0c68199037a 0x15f41218293035e)) (q (w 0x1c6435e8af1140e 0x30d22bec87703d2 0x30043894a078026 0x159c00988ed13f6) (w 0x21dc6738d650b6a 0x348a578c715109e 0x54c4fd8713098e 0x339c578824d0cbe))) (q (q (w 0x1a2c35286bd0afa 0x278a0f4c1e90e32 0x2b8424c84ef064e 0x1c4437f84ab0892) (w 0x131c26584cd0e26 0x15f60f4868b0982 0x1af4578c0130b56 0x1af444485c310ee)) (q (w 0x69413d48898d4a 0x4c44485ab0026 0x170c43b868b0d7a 0x1b443e7877d1a7e) (w 0x4c13d48898d7a 0xe2425b82b69803 0x13442488bf7107a 0x30040d781b50e26)))))) (q (q (q (q (q (w 0x1b940e381e70a16 0x172c5cb41e78a36 0x22c438845cb8d4a 0x4c68f81e70b96) (w 0x21dc2e1857d0d4a 0x79e35e868b03d2 0x139c2e5c521069d 0x205c37f84ab1222)) (q (w 0x1b9426384cd0e26 0x281c38885ab1803 0x1af400981e719ce 0x21dc0f4868b0d4a) (w 0x11245cb41e78b86 0x15b43888715172f 0x22240f38c358ae2 0x79e36881e90d7a))) (q (q (w 0x1b443be85c315e1 0x148a444c6bd10ee 0x162c2088a5308fa 0x1c4437f84ab0b1e) (w 0x131c26584cd0e26 0x22242d585238dca 0x21dc0f4868b0026 0x91c32f82430b86)) (q (w 0x1df436886bd03ce 0x1c42444c6bd1a7e 0x268422184491326 0x288c6a884a30822) (w 0x300438849938a36 0x339c2d58af18996 0x170c43b80131326 0x34fc123865f0486)))) (q (q (q (w 0x1af436881e71112 0x79e0f4868b0d4a 0x1c5469982650a45 0x1a2c35286bd0afa) (w 0x2252291c1e703d2 0x16aa444c4d1120a 0x21dc35e80130a46 0x34fc38b85bb0efa)) (q (w 0x355c51145238d7a 0x201c600c44304c6 0x4c5c44d0f8e22 0x7a45cb87110302) (w 0x2e5c687868b0d7a 0x1af434581e903ce 0x339c5934b898a46 0x21dc35286bd1712))) (q (q (w 0x148c66687130d16 0x148c61a81e703d2 0x752291c1e90d7a 0x201c2838b27813a) (w 0x1c442558bb49713 0x131c265857d0e26 0x148c12181e90d16 0x15f668f86bc8a47)) (q (w 0x16aa61ac51f0b19 0x1c5c3be85bb0a46 0x148e43b86bd0026 0x146c3888c011711) (w 0x7a434586bd172e 0x15f25c4c52303ce 0x16fc3458af110ee 0x7a42918ccd0e26))))) (q (q (q (q (w 0x2e2467341e783ce 0x1af469f86a503ce 0x12ac26784ee83cf 0x24fc225846c83d3) (w 0x3f407d8c208a47 0x2b2405b87a30cbe 0x1884320813b028a 0x182c0d989b704fa)) (q (w 0x9242e181e50026 0x33ea2bec1e70d7a 0x15f438b460b85e2 0x21dc4cf457d8d16) (w 0x1943d2499f8026 0x28ec578c12f1266 0x174c5df81c703a2 0x1af438c85670026))) (q (q (w 0x30fa2e9c1e7016e 0x28ee0e88bbf0886 0xbc467d80f315e2 0x18842e987110302) (w 0x267c29f813b029a 0x10244db8641016e 0x15f421786ff0e1a 0x79c009868b1ab6)) (q (w 0x9242b385c310ee 0x15f638b86bd0e32 0x1c54386840913dd 0x1c64124857d0ba7) (w 0x9ca2bec7170d7a 0x34bc578499f8892 0x151409d814d0c42 0x7f40e3870d0812)))) (q (q (q (w 0x79c0098a0d016e 0x9242b385c310ee 0x190410286bd0e32 0x174c38b857d042e) (w 0x1af438c82490e2e 0x173c2f983d88a8b 0x6340cc849c87b3 0x13c425d8a888afb)) (q (w 0xd645ff45cf89de 0x1c4a2f9c5cf0ba7 0x170c2a04a8996ea 0x150635e87190492) (w 0x25625c4c5c30f4d 0x27640d78a1f0b86 0x170c43b870d0812 0x1af438c82490ace))) (q (q (w 0x8b40458166943f 0x6c413e80130462 0x1a2c388818113b2 0x4c3878a1f099e) (w 0x9242b385c303ca 0x79c27a86bd0e32 0x7041ca85f28117 0xa42d680f101d2)) (q (w 0x2bc407e87a51592 0x188410f80b7141a 0x52c0a6865f0c82 0x1b94045813b028a) (w 0x1a2a045c1e70a8a 0x1c4c35e87191aaa 0x1d44578408b8116 0x87c05b8a0d03fa))))))) (q (q (q (q (q (q (w 0x52c0a686410c42 0x159c009808b0276 0x151435e87190492 0x9241b8408b83ce) (w 0x59e36886bd0e32 0x15140b385411241 0x9242e18b750da2 0x1b4434586bd0e32)) (q (w 0x79c10f8d2482cf 0x6c42258d268363 0x6c60f3821f0dca 0xd0421b8a850fb9) (w 0x345a118c2490b86 0x6c42d689b318da 0x2dc68586ff0462 0x190431083b3043e))) (q (q (w 0x59c09d814b029a 0x1c642a2808b0e2a 0x21dc36881e70d7a 0x59e5198bea8117) (w 0x294a0d8c52d0e29 0x1f9465c8d5105d2 0xdc652984168463 0x1af22a0c1951909)) (q (w 0x23e22a2c5c31a7a 0x22523a8c6e514a6 0x63c5f548f986b6 0x2b8440481e91466) (w 0x1504490c4ab0dca 0x16ac26686fe8a83 0x170c43b8d01143f 0x18841ab8a1e950b)))) (q (q (q (w 0x28cc5f58a850366 0x14b42b6854103d2 0x1b9425589210e2a 0x170c43b86bd0026) (w 0x1b44045868b0e2e 0x15160da85448a83 0x31a4404816d19c5 0x1af400984490966)) (q (w 0x248638981b5098e 0xf3c27b83810875 0x17e42f481690a2a 0x1e2433683470696) (w 0x248438a852d0ada 0x150438984c7036a 0x19cc38786e3090a 0x170c43b86bd0026))) (q (q (w 0x1c5c345808b0da2 0x2dc0a7813682d3 0x16c02e86ff085e 0xcec3108cff0352) (w 0x294c69d88950382 0x90c123858f0cbe 0x4c37284b90f4e 0x60426585c303ce)) (q (w 0x23fc38a43818d7a 0x11f41ad84f0879f 0x23b4201860a89ef 0xadc28f85890e1a) (w 0xd5c1ac82670dfe 0x1b9425c84ef17d6 0x18841e784f70d7a 0x4c1c081af0366))))) (q (q (q (q (w 0x15c438b85c310ee 0xe0635e87110996 0x60426580130021 0x4410a82808023) (w 0x2dd412281b50026 0x79438b87130b86 0x1c3c33986bd03ce 0x1b440b487110702)) (q (w 0x163a008c68b0116 0xcec0ca8169935a 0x170c25582f7167a 0x12e45fb421588f6) (w 0x91635e87a7035e 0x216c4c385cb1815 0x112c23484b91222 0x90c123865f1326))) (q (q (w 0x1b9423d8215048a 0x8562e188770d7a 0x1c4a122c18f1011 0x1b4400882150a8a) (w 0x28f21c0c08b0d16 0x6d42e186bd0026 0x100c3a8847f194e 0x1af41c084b30b1e)) (q (w 0x1c4c0da85c310ee 0x1b440458011042a 0x6d45c443818d16 0x4c5c2846a879f) (w 0x1c4c0da84c70d7a 0x2e1456e4515842a 0x11fc60585530a83 0x79c00986e50a2a)))) (q (q (q (w 0x85438981b5098e 0x59228ac6bd1326 0x264c22585150946 0x15141e782470cbe) (w 0x6d41c087110302 0x4410a8713098e 0x170c35e80130d16 0x275a008c08b0da2)) (q (w 0x12ac2c78a5306b6 0x162c18d852482cb 0x99c37284b314c6 0x2b2401d87a4842b) (w 0x79462987a3026e 0x23e45374381816e 0x1c4c1698032879f 0x163c1e785e114a6))) (q (q (w 0x14b40b784a30bee 0x1b942d5848f091a 0x1c442b8818105e2 0x1af40098717042a) (w 0x133413385c310ee 0x1c341d986ff0d16 0x51432f814d0c42 0x11fc1f3855e8067)) (q (w 0x294c5314215843e 0x79c372821505a7 0x205c2518a30879f 0x294c4c3858f08e6) (w 0x8c41e7844b042a 0x99c3458033043e 0x52c32f86410766 0x79c3728011028a)))))) (q (q (q (q (q (w 0x2a22008c08b0da2 0x6d457d403389a2 0x134426c87130dfe 0x1af400987170d16) (w 0xca1d9c8770982 0x1af434585c30486 0x1502019c6d10022 0x81432f8231036a)) (q (w 0x6d413f8767048e 0x60401984d10e26 0x135438883b30d16 0x79c35e80130dca) (w 0x130404586d10b86 0xe0431040338022 0x52c0a6865f0c82 0x16b4019813b028a))) (q (q (w 0x4636881e70022 0x311a019c4a31975 0xfbc008438180ba 0xf3e13082908767) (w 0x441f7c2631471 0x14561318290891b 0x15062b185650e39 0x202a2a2cba10db9)) (q (w 0xf2438485cb8686 0x10bc47785e18876 0x158439045f9975a 0x14bc299873c8c17) (w 0x19ce266895a8cdb 0x1c8a2fcc13b0bf1 0x10fa387c7410812 0x1ddc353475198ae)))) (q (q (q (w 0x1e8e0d988828f13 0x1eba405c9470da5 0x40c64748ed8eee 0x17e60a785f891ff) (w 0xf2409d87770c45 0x17e62fc862d0c56 0x8fa490c3c91299 0x26b60ce89938326)) (q (w 0x1e222fcc1550bf1 0xd242f447898786 0xa021a4c3c7078a 0x179a0dcc2090372) (w 0x3292104c533057e 0x11245cc4a1f8812 0x14dc29986ae947b 0x182e2b2860a94df))) (q (q (w 0x1a62542c4ff0e5d 0x13340004a89899a 0x197457dc5ab15e3 0x2dd61368537085e) (w 0x2e86263886b0e09 0x9b429b85ab0002 0x16ac2178af104a6 0x4ec477853704da)) (q (w 0x2e82578c8ef16ea 0x2f4c3804b75899a 0x55409d842f0c46 0x17e44778af10aca) (w 0x103c3304af1829e 0x2f4c30a48219042 0x2bc421781550d46 0x53c477813b1042))))) (q (q (q (q (w 0x6740ca8bf69043 0x2e865d6843c95e3 0x2084217815518ae 0x20860a788ef0276) (w 0x2afe1e18abf0ab9 0x199c299836d0eee 0x8f433081c7039e 0x33a410f824304a6)) (q (w 0x87c477813b175a 0x28543904bff824e 0x2ffc2b28561024e 0x30062b5872497ff) (w 0x9bc34c4c478e7e 0x1c2c54485ab194b 0x1cfc29988ef085e 0x20845ff8127142a))) (q (q (w 0x1cfc60085f9029e 0x20845ff8127142a 0x1b4a2fcc5f9029e 0x2f4c36748218aca) (w 0x23bc09d8619085e 0x1b740a78657081e 0x2ffe41885aa9513 0x17e62fc81551511)) (q (w 0x1d02544c92d0e15 0xf243154c019946 0x1c122f0c5e10876 0x1e0a651c4c90986) (w 0x1e0a653c66918b2 0x329c207874118ae 0x11ec35647838bc2 0x187c1a086269977)))) (q (q (q (w 0x63447147978f2e 0x182c6234ce38112 0x17e60ab85f88c17 0x18e2623c20d03d9) (w 0x10244bc4ce98796 0x25e630c86230c1e 0x102467fc3430e01 0x2e9a680c43b087e)) (q (w 0x30743218635099a 0x41cf8d010796 0xba41f5497992f2 0xba62ae855b0722) (w 0x18b432781b317f9 0x44bc86dd0d66 0x17e421788ef0276 0x18d24bcc1510ff6))) (q (q (w 0x18e257cc87115f2 0x1922438c871115e 0x94c2d584c510d6 0x18bc32786390aca) (w 0xe7c1e58c1d0c86 0x23bc09d843b115f 0x1fec2fc8bad085e 0x14dc47d4ba792f2)) (q (w 0x2eb4477813b174e 0x2eb464a89790bf2 0x17e409d839f12f2 0x6145d148fb91de) (w 0x467785aa92f3 0x10bc57d8c1c974f 0xf2c612864f0ac2 0x73c47785f9073e)))))))) (q (q (q (q (q (q (q (w 0x1ddc3214afb91f6 0x342e23d855e97fb 0x14a248dc1c11235 0x11ec135855f0726) (w 0x10fc1a186229a1f 0x54468bcb9b0eee 0x10bc57d88ef0276 0x348c0a887509a47)) (q (w 0x23bc09d8afb085e 0x18e4137863295f7 0xf2c68086129a47 0x9bc68086189a4b) (w 0x1b72692c3cb1a4a 0x5446918d25194a 0x23bc09d8afb085e 0x251c3904afb8bf2))) (q (q (w 0x14cc39f813b0a66 0x2bec2998c25039e 0x17e447d81cf11de 0xf2c69188ae95f7) (w 0x2bdc33348af8876 0x14cc4018c250e7e 0x2bec2178bad115e 0x23bc2fc813b073e)) (q (w 0x1cea457c8fb039e 0x345c3a848fb86de 0xe7c60b88ef02a2 0x4ec3f9813b085e) (w 0x22bc1cf8c1711de 0x2dbc51147518bf2 0x15bc39848af9aa2 0x2dbe2d58afb8ad6)))) (q (q (q (w 0x294c15b84b70b1d 0x2bce579823e994b 0x345e39c84ab0e65 0x3496331840b1899) (w 0x1d9a693ca490e79 0x9743e14d2f841a 0x25ae0da896a9a67 0x1c124c9c25d1325)) (q (w 0x133467784c70956 0x34fe3cb843e9a7b 0x10f26abca490da5 0x105c18684ef0f2e) (w 0x8fc2018397031a 0x16b412e858f0b16 0x35765cb8cee9ab3 0x357e380856f0e05))) (q (q (w 0x25ba6acc9931ab1 0x6cc1c04d618806 0x10bc09d8d588703 0x554093814f0bf2) (w 0x14840b385ce9ab3 0x264c11f85df031a 0x10e22e7c5ad04ba 0x173c36b4d638786)) (q (w 0x49c2e185bf0d9a 0x320a6accd590bf2 0x102c6534d6584ba 0x1e8c31145e18bc2) (w 0x42f087230d4e 0x13342638704994f 0x18ac10686149acf 0x9fc13e81b31ad3))))) (q (q (q (q (w 0x329e40d8ca69ad7 0x206c65385e10da5 0x10bc09d814f02aa 0x14cc5244ca79ab2) (w 0x1b3c02e86189adb 0x73c4c98bb49adf 0x35ce12e8d71847a 0x356465385f9024e)) (q (w 0x3bc1e1889e994f 0xab42e7800f002e 0x60c1cb8417014e 0x264c11f858f0b16) (w 0x23410080b104ba 0x9bc3d940ef8ff6 0x3bc6b9489f8ba2 0x53c093812902aa))) (q (q (w 0x4ec2fc8ca70ff6 0x102462140ef885e 0x18b420486228bf3 0x310e1cd89c29327) (w 0x329e33282530e75 0x35660008ced0501 0x354a6bac5610e29 0x1bfc3108343029e)) (q (w 0x10b4077842f0276 0x170c21686d09aa7 0x105a077c0ef1aa6 0x35941cb84ef06b2) (w 0x7042d685df0972 0x35de12785cc9aa7 0x1bfa077c15501dd 0x1b426bcc42f085a)))) (q (q (q (w 0x35ee216868b04de 0x35f60e78449177d 0x21aa6bfc9cb0d65 0x1b2432a86c304a6) (w 0x13344ad86be9b03 0x1a6c35d86c90a6e 0x361626689ca9b07 0x53c32a8c030d7d)) (q (w 0x1aec30b83431807 0x30e432e4d878276 0x133430f814f0366 0x15cc0a086609b13) (w 0x50629b81b30b56 0x14dc0a087570c45 0x6cc61c41419966 0x53c0a086150ca6))) (q (q (w 0x10bc6c38d891966 0x3bc6598bc10022 0x103c5ba41418b86 0x2dd6266870b0cba) (w 0x5026c3c4f7129d 0x3524369414182aa 0x352635a842f1062 0x144428d88c90db1)) (q (w 0x362c6b184909b17 0x53c32b87ad0816 0x1b5c21786cf0686 0x164c477881b0b7e) (w 0x4409d86191a92 0x50435a869d0f92 0x300a0a0c15501de 0x10bc35d83430276)))))) (q (q (q (q (q (w 0x1eb607780110c2e 0x6ac12781750431 0x36020bac27f0502 0x1b2420782531616) (w 0x5543d642198caa 0xf9415389a0849f 0x8c63f2851b0462 0x36223d6cd4d0fc9)) (q (w 0x99c6414c0382aa 0x352629986669907 0x184432e87ad0846 0x19923d6cb0b048e) (w 0x19723d6c7ad1872 0x3536123861116f2 0x358e38080f50cb9 0x33823d3cd4d0f4d))) (q (q (w 0x1844311824701ea 0x5b40e387a70366 0x53c094820103fa 0x87c2178c030276) (w 0x32cc5e08141049e 0x1740ba4d4d81de 0x19d438086230366 0x15cc0a786610e36)) (q (w 0x79409d80d11a9a 0x93c2178c030a76 0x3bc6598bc10282 0x159c392424f82aa) (w 0x1c6e1e48b0c8ceb 0x1522601c8250b55 0x1c022a4c453089e 0xf240a7865d161a)))) (q (q (q (w 0x178435f4d4d8e12 0x360609d814f02aa 0x18ac308871b0c45 0x362661c86688e37) (w 0x53c38d83430c3a 0x93c2178d811a9a 0x5540778bc10022 0x53c2f086228c3b)) (q (w 0x18740d981550276 0x3bc0088cb3085e 0x172a127c5c3049e 0x195c36986190816) (w 0x10bc0a781550d9e 0x3bc12780110276 0x7a45198b4c8b97 0x17862d684ab093a))) (q (q (w 0x6bc2f081810da9 0x1740d681ab02fe 0x1b3c100861902da 0x1b5c217812902aa) (w 0x23bc40d85bf043e 0x93c35a85cb0b2e 0x3bc5e08cb30282 0x506102820081df)) (q (w 0x93e32985310cd1 0x3ba2e5c16703d1 0x1fb42ee40ef885a 0x17860e789f51a56) (w 0xd2230ec5371655 0xa8423443498b9a 0x61454f471b854e 0x1f26c0cb971a9b))))) (q (q (q (q (w 0x60c0c6800f0052 0x96c028823f1652 0x1f941f288ae9b17 0xf9c4a78ad69b1b) (w 0x11ec2d6826b0abe 0x2dd4129870a929f 0x17746954b758cba 0x1c8420586669b1f)) (q (w 0x1c742b487209b23 0x9744914afb95f6 0x3656028811c9b27 0x365e13e8767194d) (w 0x28ae2d689ad1455 0x3c407483951385 0x8fc0c881189387 0x96c4914d9984b6))) (q (q (w 0x8f4347878a9247 0x80400b89c29b37 0x13ba05dc0bb137a 0x29424deca33169a) (w 0x29462d689c38382 0x104c5298a9317dd 0x14413380a1011e 0x36561338d94969b)) (q (w 0x2a4c15b84810abd 0x367e1508b5a9b3b 0x16b41538da1800e 0x148410a82b69b47) (w 0x369610f8a930aba 0x2a1e1338413150d 0xf946854da79b4a 0x36a610f85ad0be6)))) (q (q (q (w 0x1cca33ac5730ce9 0x2e5c397487390e6 0x1c1a6d5c73b0e6e 0x9744744dad8a5a) (w 0x16b469d8d529b5f 0x354e15380449a77 0x2a926d8c4a312d5 0x31fc2ae8201182a)) (q (w 0x288a552c21f0f32 0x2a9260ac4b304ce 0x24b2552c0bf07c6 0x16b440c4db38b86) (w 0x34be2de8d2e9033 0x31fa4bac5ad12e9 0x87c553855d0a52 0xc6c2c7452987c6))) (q (q (w 0x41c05d85d098ff 0x1a426dac0b101fe 0x184c11f8a09108a 0x227c030803d007e) (w 0x36d4097805b173a 0x2dc05886890d1a 0x32cc04687fb085e 0x1c026dac5ad0002)) (q (w 0x9bc5954db7885e 0x28026ddc4cd1b73 0x36fe2e18dbd828a 0x3fc3478b8b025d) (w 0x37066de86609717 0x36126e1ca91155d 0x16aa6c2c26f0b86 0x133413785c3174a))))))) (q (q (q (q (q (q (w 0x37160778db51b6e 0x3fc5c58b7d1b35 0x371e22486e90b5a 0x5346e38a010cc1) (w 0x2806392826f0b86 0x3fc5c580651b35 0x188c6e08b8b8dd2 0x182c2b1871d1402)) (q (w 0x9bc2e186bf0e4a 0x28060778db51b8a 0x37063be8dbb1b6d 0x20da6e2c26f1395) (w 0x3fc347812f016a 0x5145ba4dc79276 0x33bc35d8dc70cba 0xbea5bac26f099a))) (q (q (w 0x9bc30e4dc9820e 0x187602d842f16ea 0x362e37280ff1b15 0x362c6e5cdbd0cbd) (w 0x18842e18b2b19ce 0x9bc30e86ff00ba 0x187602d842f16ea 0x170c30e89cb0e31)) (q (w 0x16c2178b7504de 0x4bc0c18c3a8c3b 0x194a6c5c0ff047e 0x1acc2e18d8b1b7a) (w 0x187602d826f0c3a 0x187400889cb0d35 0x36d413785c316ea 0x1876217805b01de)))) (q (q (q (w 0x371c1e48af70cb9 0x33bc37f870b0e12 0x9bc2d54d8b899a 0x37366c58b2a9b7b) (w 0x362c6e7c77d1b71 0x1aea6e8c05b085e 0x1df46e8892d925a 0x9bc2e1842f0c3a)) (q (w 0x1ec230ec0ef1b6a 0x3fc347812f016a 0xcec4ba468f9276 0x170c27f843d1b56) (w 0x2eb4217870b0e6a 0x30046d5c66b028a 0x1a3c5d6866b028a 0x10bc385805d0c5a))) (q (q (w 0x15bc38c86c90e6a 0x16c30e85650ad6 0x28040778db50b86 0x30062b28db88c3b) (w 0x372c6e8c0ff15e5 0x9bc2e18c010a6e 0x4bc05a8d9a9b97 0x2dd46e54dd381fe)) (q (w 0x6146774dcb885e 0x4b411f817f0352 0x372e217826f1b96 0x37426eac4cd1801) (w 0x375e21786a3099a 0x375c329814502e9 0x14ec13785c301a2 0x1a8c266866f0d52))))) (q (q (q (q (w 0x4b45794175885e 0x5d66e5817495e7 0x1df42178d8b1801 0x11245be89409b17) (w 0x211c38349418b5a 0x1c241e4820d1282 0x33bc37f86e10d46 0x16ac3be85c3099a)) (q (w 0x362c096823d047e 0x159421781750efa 0x3bc6da826f0b86 0x37120bac61d1402) (w 0x211e26685c30ade 0x15ac6d58c5707ed 0x1a3c33581451afe 0x133429b826f0b86))) (q (q (w 0x10bc38588470e6a 0x9bc57987190d66 0xfde217870b099a 0x211e2178dbb0e15) (w 0x170c5d689670cd5 0x8f44a0823e95e7 0x33cc57980ff0d1e 0x211c2b7860b0e6a)) (q (w 0x14dc1fb87410792 0x36d40ba87190d66 0x5d630e8a0101de 0x14dc21785651259) (w 0x5d4008869b0d92 0x36d413785c31402 0x5145f9417581de 0x12e44b5871e87ef)))) (q (q (q (w 0x13342e18a230946 0x1a3e6c2870c8c3b 0x33f454984e90ab1 0x13a628d8a23097a) (w 0x2c92347cafb0d1d 0x360434748478b5a 0x188c374805b09d2 0x71c568468f80ba)) (q (w 0x198407f823d025e 0x1c8c1068bf3028a 0x36d41378ba50d1e 0x16c6db842f01de) (w 0x36ec30e8afa8d1f 0x24b62598a228c3b 0x230e49d81d91185 0x24b4461812d1a65))) (q (q (w 0x198230ecba50c3a 0x8345f981451ba2 0x1a9c347861d0e46 0x36d41378db7099a) (w 0x534308461d81de 0x13a46ac868f828a 0x36344578205055e 0x170c2ef89ad01fe)) (q (w 0x10bc0778db504de 0x26b2274ca230a36 0x13a651184e9025a 0x9bc2e18cef16dd) (w 0x342f348c3885e 0x6144614a01800e 0x18742748a9f19ce 0xfda568c0ef1b6a)))))) (q (q (q (q (q (w 0x27343998663041a 0x33bc13785c301fe 0x33bc6de4b6f885e 0x15bc62387329ab3) (w 0x16c09780ab1ab2 0x6a4217826f0b86 0x8f411f81c702fe 0x10bc1378cef16de)) (q (w 0x211c280884096df 0x10bc11d823f020e 0x34f43708c7e988f 0xfdc32e4d59899a) (w 0x10bc3848dc7041a 0x36160c28c469aff 0x1874568877d16de 0x199a5b7c0ef1b6a))) (q (q (w 0x8346dc856b07ee 0x9bc2e180ff1a4e 0x2d452485e687ef 0x35fc26683f7025e) (w 0x62413785c31276 0xfde3be88c3153e 0x16c5da8d3d0351 0x2dbc54f817f07ee)) (q (w 0x36d4137842f15a2 0x29221fbc61d01de 0x170c27486af14de 0x1334352861d04de) (w 0x36d41fb842f0d46 0x13344e648c381de 0x1aba49dc42f0d46 0x24ec3558d85145e)))) (q (q (q (w 0x1334461877d0d62 0x18741fb842f0d46 0x3bc6da826f0b86 0x12ac4b586c287ef) (w 0x187626685c30946 0x300c4968a490d89 0x1a6c29b826f0b86 0x300a461c4cd0d7e)) (q (w 0x24ee21786bb099a 0x18762e1861d15b5 0x1aec363820d0792 0x24ec34d8537085e) (w 0x14dc21786bb1186 0x5d41fb80110d36 0x3bc6da826f0b86 0x2c4460820882eb))) (q (q (w 0x23040074209843e 0x178410486e5057e 0x359a104c21f0162 0x177442343f79a1e) (w 0xfdc2d540bb8176 0x17840fe83f78c16 0x2c4104842f016e 0x178613785c3043e)) (q (w 0x414460c171001d 0x33cc46f823d0fda 0x33bc6dc48c3839e 0x1c5a524c42f1277) (w 0x29240d8c66d0362 0x230e05b88c30c16 0x9bc3e1812d1b99 0x230c474860b085e))))) (q (q (q (q (w 0x178446188e90362 0x82457d85aa8bc3 0x178413785c309d2 0x3bc6da842f19de) (w 0x230e0b885dc8f87 0x8f43f681051a56 0x29223f6c1cf11be 0x2dc3f68ad195f6)) (q (w 0x2dc3e187ed0362 0x2ea3e1c0ef1b6a 0x10bc07f81070472 0x2ee05b81fd0162) (w 0x36d42f0821f1a66 0x1f0c45f87c301de 0x17860778db50bc2 0x170c32a81450431))) (q (q (w 0x283c0e2421984de 0x1054188830d19d6 0x47409789330146 0x1ed402780fd0232) (w 0x87c15f80b7141a 0x1f0c29986c48f87 0x3bc6da8dbb0432 0x209421786bb0022)) (q (w 0x16aa3e1c1750bc2 0x170c3e188bf8fc2 0x3bc6da84cd04de 0x178421786bb104a) (w 0x8c46c647c382ea 0x14cc5b7c6c515b7 0x349e45f821f1806 0x9bc2e188250f86)))) (q (q (q (w 0x10bc35d84cd0022 0x3bc6da81750bc2 0x3f4440812e8f87 0x112415f8a0d0f6a) (w 0x19cc29982190d8a 0x9bc2e185ad043e 0x1b2421786bb016e 0x1b242b288bf0d7e)) (q (w 0x133435f826f0b86 0x2dba10cc42f0d76 0x1afc10f8dbb0ad6 0x10bc6dd86ba8ce7) (w 0x298c41a80e89103 0x80407e87b5002e 0x1dd44b34017816e 0x1afc2e180170caa))) (q (q (w 0x5c5c6812e802f 0x9bc1008a0d02da 0x10bc35d84cd016e 0x5c102861c802f) (w 0xf24440856b0d8a 0x1aec35f86730d8e 0x2dba00bc219085e 0x5c3f08533043e)) (q (w 0x178400887c30432 0x10b40778db502ea 0x16b4256899c802f 0x10dc2bb854c82eb) (w 0x153c23984f10676 0x1c7c29b89e08433 0x1ab439787130e0a 0x15de0da826f0b86))))))))) (q (q (q (q (q (q (q (q (w 0x178669b82a71969 0x14dc6738d450c41 0x1784537461d8b5a 0x292430e86a50c2a) (w 0x6cc0d785ad0aee 0x158c3974577885e 0x15bc39a45e18e76 0x15dc339c5410e4a)) (q (w 0x1c7c67389e08aef 0x1f0e356872f0e0a 0x112c3e185ad1969 0x9bc2e1857709d2) (w 0x3bc6da842f036a 0x209430e85aa89d3 0x170c274869b0d86 0x6cc0da81af04de))) (q (q (w 0x36d42178cef002e 0x1df459544e981de 0x1f0e1e4854e8aef 0x2206217877d1275) (w 0xe6407548bf8ce6 0x15bc38f493b8722 0x34ec31149678e5e 0x34ec312499d8dd2)) (q (w 0x26764ce856f0dda 0x259a4ccc9990d4d 0x6bc45f8881133a 0x3bc6da81b3036a) (w 0x22044128b2a9103 0x9bc67784e90efa 0x10bc0778db5002e 0x1ab44e5871289d3)))) (q (q (q (w 0x6d413785c31ace 0x8fc24a89869103 0x4b423d8bf709ee 0x13345ba86e10c3e) (w 0x1272096c42f0b5a 0x614257823f1b92 0x361a24ec42f0b5a 0x29bc30a88bf88f6)) (q (w 0x6bc2d68db90c3a 0x267621788810366 0x2674352861d1655 0x6bc1378881025a) (w 0x1c7a440c42f0366 0x12724cec73b0aca 0x18b224ec62302ea 0x267424e8565117e))) (q (q (w 0x6bc2d688810c16 0x127621781b3036a 0x359c440c99d0b55 0x1df40da826f0b86) (w 0x11242578044917f 0x1f725b7c5ad1493 0x2e6c289827984f2 0xf240ba8b6f0e0e)) (q (w 0x1c2c384861f0812 0x6cc2e184cd0dfe 0x15dc3eec1af117e 0x25322bbc26f1b82) (w 0x2e2c1e48661028a 0x1c9438687230c46 0x5d45b74b758b86 0x2dd42b2862d16df))))) (q (q (q (q (w 0x127445f85770c16 0x36d400b81b3035e 0x1276274842f01de 0x15de2178d671b71) (w 0x15dc2b58d850e6d 0x6d46c0877d0e3e 0x2fac1868d5296eb 0x7a425582e50b1e)) (q (w 0x12745ba8b8b967a 0x6bc0778db50b5a 0x1276274842f002e 0x7a425582e517d5) (w 0x18746ea86c9167a 0x1ae436186bb0d7e 0x10bc274849d0d36 0x5c0d981b5035e))) (q (q (w 0x278224ec0ef1b6a 0x1cbc3f687370a66 0x1c7c21787050e26 0x23a4525873689d3) (w 0x1b0c389899d09d2 0x6d413785c31ace 0x7f230ec0b7085e 0x292e05b821f1a1e)) (q (w 0x2cf63368afb1655 0x1c5c38a852d12b5 0x292c59e870d0e32 0x256e05b85c30fda) (w 0x36a4525c7e11655 0x256c35c8617104a 0x6cc0d7826f19de 0x5c24e861d085e)))) (q (q (q (w 0x16aa4adc0ef1b6a 0x9bc2e1812d0412 0x3132096c8e90c16 0x102428983c904f2) (w 0x1c0438587070e12 0x9e62e184cd0dfe 0x182c217826f1656 0x23a409681b111d2)) (q (w 0x3b2096c1af0366 0x2a4c6ce855d0736 0x1594525839b843e 0x1afc3648175099a) (w 0x4b435c86170d76 0x10bc05b861d12b6 0x5c0d981af04de 0x4b624e80ef1b6a))) (q (q (w 0x1cda274c0b709d1 0x1c7c27488e91ada 0x9bc6b386c30e26 0x1882274c42f036a) (w 0x19b230ec6e51a76 0x1fb430e8ad10412 0x82605b81b3035e 0x82400888251a4d)) (q (w 0x13a4217826f19de 0x36d400b849d025a 0x13a45c580ef0b86 0x16b424e812d085e) (w 0x6bc0778db50b86 0x9ea00bc42d002e 0x1294382412d841a 0x96c33042098e06)))))) (q (q (q (q (q (w 0x9bc24ec5651b7e 0x1d2408d44e99b6a 0x96c61b866a8c3b 0x170c2bb84e90cdb) (w 0x13a66da824304de 0x359c27481b51101 0x10bc6da826f0b86 0x51412d865c89d3)) (q (w 0x1334380840910d6 0x170c2d5824304de 0x170c544842f04de 0x19823f6c42f04de) (w 0x90c2e1825b186e 0x90c2e1866c90d7 0x9bc3f6849d0cdb 0x1fb46da449d9b6a))) (q (q (w 0x24cc03089508fdb 0x147417d855d020e 0x10bc0cd85f3108a 0x22062d681751526) (w 0x15942a086e90c46 0x15bc44087348a83 0x150439286fd0c5a 0x6bc0d987ed0c16)) (q (w 0x12766da84e9093a 0x13a6353820d0e45 0x1506351820d0e11 0x1fb62b28dbf0cc1) (w 0x1c643a083c915e5 0x13a413d47ed8fda 0x1fb2440c5c30aca 0x9bc45f857704b6)))) (q (q (q (w 0xf2457b4577885e 0x1fb637f865d0e12 0x170c266854104f5 0x170c2d5842f04de) (w 0x220245fc24304de 0x4b43a048818486 0x170c45f88810d66 0x33ba440c24304de)) (q (w 0x37042d587dd8fba 0x86245fc26f0b86 0x1c3439184e90792 0x6bc2e188bf0aca) (w 0x1f746dc42198b5a 0x1cd23eec42f0e4a 0x1f74305856f16de 0x6cc10c87250c5a))) (q (q (w 0x12742bb8881035e 0x10bc00b80ef1b6a 0x202442a86aa8433 0x127653785370d5a) (w 0x1a9467388551a71 0x6740c7849d0e26 0x1c6224ec4090486 0x2bc43be45778fa2)) (q (w 0x8645d28577093a 0x360c0084219802e 0x9bc2e1842f0432 0x13fa10cc0ef1b6a) (w 0x9bc6a0449d8816 0x15ac5cb86c48fa3 0x170c2d586bf104a 0x1b1a3eec4cd04de))))) (q (q (q (q (w 0x9bc2e187dd025a 0x4b635d869b0486 0x1f7632a877514cd 0x2562096c42f0259) (w 0x19543ba84ef028a 0x170c2d68267033a 0x4b40d781b50d86 0x3bc6da825d0d7e)) (q (w 0x1a6a096c219002e 0x4b412e80110a6e 0x4b621680170432 0x86645389330bd9) (w 0x2dc0fe81cf07ed 0x9bc2e1821f085e 0xfde09680ef1b6a 0x21ac3f685651b65))) (q (q (w 0x10bc12d826f0cda 0x1ce40a289208cdb 0x170c332873b0e26 0x35f413c4775836a) (w 0x11645df47ed99de 0x2cac30581cf11be 0x1dd40ce84ed0fda 0x10bc13785ad04b6)) (q (w 0xfdc33681af016e 0x4b400b80ef1b6a 0x1afa1fbc01704ba 0x10bc35d84cd1802) (w 0x19540a287d08cdb 0x1b2435c82431b4e 0xfdc0778db50cda 0xe6a3bac017025a)))) (q (q (q (w 0x6cc36186171032 0x1ae43ba81af036a 0x4b433686c9016e 0x1dd61fb80ef1b6a) (w 0xf2435f82670fb9 0x19b436487750d8e 0x3bc6da83f70022 0x197a1fbc42d002e)) (q (w 0x9bc13f466d9a92 0x9fc0da821884ff 0x343c12d866d028a 0x73c11a812f003a) (w 0x87c058820103fa 0x8d605b82430b86 0x4143bac107001d 0x33cc46f885f02e2))) (q (q (w 0x2dc11a81b1039e 0x3bc12e8db5085a 0x8d61fb812d002e 0x185c3eec0fd1265) (w 0x2c2c0a2814d0caa 0xafc3da8af10d86 0x14cc10f86c5141a 0x10b405b80110fc2)) (q (w 0x90c09683f7046a 0x36d413785c3002e 0x294430f401781de 0x102423d8aab029a) (w 0x33bc6b387010e16 0x4b621785ad099a 0x3bc6da826f0b56 0x8d62e180170cea))))))) (q (q (q (q (q (q (w 0x16aa1fbc6751b71 0x51432e47ed8cea 0x9242e1827a90d7 0x5d427b8bf49103) (w 0x69430f84491586 0x22040d781b304f2 0x1b84351870b0a82 0x16b42668cef1ace)) (q (w 0x19d46e741a584de 0x5c2178235034a 0x232211ac0ef1b6a 0x1c1c2c588bf8a22) (w 0x357469e87010d46 0x36d2474c59d099a 0x24862e180ef1b7a 0x15b4412892d0e41))) (q (q (w 0x36d447489210ae6 0x5c115801101de 0x226a474c235085e 0x1c242a0858b0792) (w 0x36e42e184cd1a7a 0x25fc2018c729137 0x1c7a490c3c90b86 0x1984311892102ca)) (q (w 0x9bc5f98145029a 0x172a0b2c6e91b6e 0x6bc0da871f0956 0x1ba439184e902ca) (w 0x23a444d8573104a 0x36d42d6842f046a 0x5c115801101de 0x33bc4a78d6682cb)))) (q (q (q (w 0x170c3f6821f085e 0x5c0778db504de 0x1164528423582ca 0x3cc0bf8933108e) (w 0x7f40e3822f045a 0x534102861f0402 0x10bc05b8ae51102 0x71c5df422f8492)) (q (w 0x9e40d18449045a 0x1c2c1e48249045e 0x33bc6b38db70e12 0x19d4217826f099a) (w 0x36d411a83f70347 0x5c115801101de 0x8545f5422d82ca 0x162c6ac85251222))) (q (q (w 0x34f46778d670dc2 0x10bc6dc822f899a 0x15b456d8720846b 0x8d610f82350ae6) (w 0x25fc20184b30b1d 0x12ac63f42798792 0x36dc2e182790e3e 0x209439087230dd2)) (q (w 0x8d46dc85730ada 0x594116842f045e 0x8ac00880ef1b6a 0x68c0d24165802e) (w 0x1c72096c42f025a 0x36f20d1c7350812 0x36d42e18675025a 0x5c115801101de))))) (q (q (q (q (w 0x110c2888bcc825b 0x8b65788d66834b 0xf241338b0d0cb9 0x13346db822d0e12) (w 0x126a116c22b0022 0x1422117c5ad031e 0x8ba11ac507164e 0x20943908449033a)) (q (w 0x8b46dc85730ada 0x36d40b2812d085e 0x4b600b822b01de 0x163c519839706e1) (w 0x4b20b2c5ad0b16 0x368c69b412d885a 0x8b629b8a6f0c2a 0x28344688b1b0a0d))) (q (q (w 0x87c28d8cb90fca 0x9e63568737016e 0x2c5008231115d 0x2fdc25b8da5055e) (w 0x9e4578822d043e 0x19a2118c5330a6e 0x100c2088cfb01ea 0xdc4019858886e3)) (q (w 0x10bc38482f10a3e 0x345c18d888c86e3 0x147c39183710e66 0x18ac27b8819056e) (w 0x8c40d886f90e72 0x6bc29785ad085e 0x11a21b8c1b3036a 0x2a0423d8aaf11e2)))) (q (q (q (w 0xfde21785ad0896 0x9ac2af88f11a69 0xfdc274c47b057e 0x87c0fe842f0b5a) (w 0xa8c5bd45cb816e 0x12b45fb47ed854e 0x2dc2e587ed0736 0xc3c0d045cb845a)) (q (w 0x3f4041826906ba 0x8640308041006e 0x283410a82bf0bda 0x1ab439b80b7043e) (w 0x14cc29b85cb114e 0xdc40d981b5035e 0x5c096822b0022 0x86621780ef1b6a))) (q (q (w 0x24cc0328a3b0c01 0xbc467d80f3025e 0x10bc38487230302 0x5d45244269816e) (w 0x18ac20482690e66 0x1f140d887230e72 0x16b421782190efa 0x6d40d7852f0b36)) (q (w 0x8ac00883710366 0x3bc6da8017025a 0x146c57885de8433 0x9aa2e5ca6f06e3) (w 0x220610f83f70a36 0x2b8448883590c51 0x12ac26d85330462 0x2dc44087ed0736)))))) (q (q (q (q (q (w 0x53416987a68463 0xe6c158823100e2 0x8040b688810fda 0x170c2e580b7043e) (w 0x10bc2d1822b04de 0xbc45a182348463 0x146c5cb86ab0302 0x8ac53786a70d46)) (q (w 0x10bc29b859b0b46 0x112c68a8468846b 0x2d3433642d38b5a 0x90c58581db028a) (w 0x87c0fe826f0b86 0x294c61c866c8737 0x3694258839b0b1e 0x854115826f0b86))) (q (q (w 0xd0416882d30dea 0x1c1c3148a81042a 0x2dc217822b0b86 0x2c6c22c850685a7) (w 0x146c5068cb90fca 0x3a405081da8737 0x1c40a6802d0f5a 0xe6c54082d3042a)) (q (w 0x2dc10f820103fa 0x170c1188279046a 0x14dc2cd822b04de 0x8b2118c42f0a66) (w 0x2aac0a686150382 0x1282116c5370b5a 0x2154355844911ce 0x924204822d0d5a)))) (q (q (q (w 0x170c2bb8a6f0d4e 0xfda116c5370b36 0x13a410f842f129e 0x7f4217822b0b5a) (w 0x10da11ac0b7043e 0x92420483411a62 0x1c1c39f87210e6e 0x268213cc42f0b86)) (q (w 0x15742ad83e508b2 0xe6e5cc82b685a7 0x1f742f68ad3106d 0x3c4076802d1886) (w 0x140423484730aa2 0xb4413c8a0d05a6 0x7f411a8215057e 0x8b405b821f0402))) (q (q (w 0x168c2e185ad0462 0xb621785330b36 0x3c62e187dd1b11 0x18040788b790c55) (w 0x80415f8a0d02da 0x2dc217870904de 0x5941338d8881e3 0x1be42e181c11032)) (q (w 0x214c31541658972 0x170c078820502ca 0x36c467540f184de 0x3f413381c5025e) (w 0xafc50686010fba 0x2dc21787090b86 0x66403e41658e72 0x18042c580650052))))) (q (q (q (q (w 0x80c63481d10a02 0x462116c0b70b5a 0x5c430080fb0142 0x18ac02887dd045a) (w 0x8141338767029a 0x3c439c8d8902ca 0x6c42d1826f0b86 0xb43be80b70a5e)) (q (w 0x5c11580110432 0x3c609680ef1b6a 0x2dec17d830712e9 0x1f7413487330892) (w 0x5140a686690c56 0x102405b842f13b2 0x280c67d41658e46 0x63c17782fb0612))) (q (q (w 0x11244238b610322 0x215431587330fba 0x59439c8b191b12 0x3c43e282490812) (w 0x1df40d88723016e 0x170c2d6842f005a 0x166c0778db504de 0x5c11580110a5e)) (q (w 0x80200bc219025a 0x10b400b402d970a 0x3c607c85c8802f 0x11424c83090b1d) (w 0x16b46e1412d845e 0x17c411d416588f6 0x16b40c288848433 0x67424d422d8892)))) (q (q (q (w 0x8c64e686d2845f 0x112a078c0f701e1 0x16fc36b816506e2 0x10b436688ef1036) (w 0x1b542b785ab085e 0x20c421687c90ff6 0x8d600b86d3085e 0x1ad2096c5ad0259)) (q (w 0x1f243fd82698eae 0x1b4c2178831085a 0x12ac27382f684f3 0x1fec2d543e588f6) (w 0x10bc418842d0f92 0x1b745cb86d887ef 0x1b4c1fb85650ad6 0x311c4a0823c8937))) (q (q (w 0x195c07f825f1ba6 0x5c1fb44e78816 0xd04273843687ef 0x1b7436c822d0dae) (w 0x2f441fb85650ad6 0x3bc13c849b0db6 0x1b4c21786cf0d9a 0xf92116c235002e)) (q (w 0x1b5c36c8165034a 0x23bc40d85bf172e 0x1b4c11a822d0b26 0x10b421786d10f92) (w 0x1b4a0d2c0170d9a 0x124c10c422d8ade 0x208436e4219892e 0x13bc0e08618846b)))))))) (q (q (q (q (q (q (w 0x9e62d6833b0686 0x26a21f2c8010b55 0x1b4a1fbc5ad1522 0xf8c55744939582) (w 0x2f042d5416582ca 0x2c46c987b2892f 0x9cc4f08bc117c6 0x87c15f85ad1006)) (q (w 0x5c36986cf034a 0x2c454380a68937 0x2fc55282b701da 0x85410f8aa707c6) (w 0x1b54225849a814f 0x5c36681a5014e 0x146c169449b81de 0x29c05b82010936))) (q (q (w 0x87c00b86cd01de 0xfec368449b834a 0xbc42b786d9085a 0x5c20486d50d9e) (w 0x1b5c23987f687f7 0xb4c280816507ee 0x1b3405b81fd0402 0x139e41886cf043e)) (q (w 0xfec27385291549 0x694369849b0dba 0x5921fdc0170daa 0x16fc36b83710896) (w 0x5c36683fb11de 0xfee205865686e3 0x36942588a730259 0x71c369856b0d9a)))) (q (q (q (w 0x126e10f80b703fa 0x21345e08be31455 0x87c05b82011062 0x139c22c8ca889cf) (w 0x2dc100849b0dba 0x87c368880306da 0x1b643698371034a 0x29c2944459802e)) (q (w 0x14741cd40a7954a 0x9cc3d982d3030e 0x16b422c8449141a 0x29c10f82bf042a) (w 0x3bc00b86cd034a 0x35ca053c42f06e2 0x1b4c4f08bc117c6 0x14bc367881b034a))) (q (q (w 0x5c05386db0da2 0x1b542d6844b04e6 0xb4e0d282bf002e 0x2dc0fe81cf092d) (w 0x206c0d286d30ade 0x1b4429786830996 0xb4c00b80a70db6 0x8c2169c0170daa)) (q (w 0x234368852f0996 0x29c36d881b05a6 0x8c600b86830daa 0xd0436b84b904f1) (w 0x8c6216823084f3 0x1b6c40d8a190da1 0x158c34184cb014e 0x5c36a82310dba))))) (q (q (q (q (w 0xb4e0ce84ec8463 0x2822118c42d0461 0x24cc097861900b6 0x2dc44f8bdd0da6) (w 0x2f0404680b1057e 0x69407786cf0462 0x8c621780170daa 0x1b64418881b1aad)) (q (w 0xdc600b80a70ffe 0x1ad222cc81b17fd 0x14bc22c44978ada 0x5c05386db0da2) (w 0x1124259812c814f 0xdc400b80a7046a 0x324200bc42d0462 0x227c01f803d135a))) (q (q (w 0x2c415f80b7025e 0x29e5e0808d0176 0x8c4053842f002d 0x1cc200bc0ef034a) (w 0x29e66886c50ae2 0x2ee38a85690e21 0x1c2a077c2631909 0x95411e412d983e)) (q (w 0x29e0538ba6834b 0x29c537842d03cd 0x11cc3fb8cba814f 0x3272118c2210f32) (w 0x96414982910442 0x29c00b823582ae 0x1cd429a8828814f 0x28dc1b8ccef0d56)))) (q (q (q (w 0x11660008cef014e 0x1a8c35982310d49 0x29bc29685350d62 0x29c1b88cef08b2) (w 0x339a053c0170002 0x27843984231885a 0x1abc38382310e42 0x333439940a7814e)) (q (w 0x20ea118c7350e5e 0x9944a48221190a 0x1da44d186c286e3 0x3d44ea44598cca) (w 0x116466686c70cd2 0x5c2dd85bf06e2 0x302440783f686e3 0xfde2da85bf0dfa))) (q (q (w 0xbc43828ccd0e11 0x5c21683f706e2 0x8c422585bb0b7e 0x29c2df85bb0b6a) (w 0x333438f4371802e 0x16fc21683f70e46 0x112c05383710b76 0x59439d4371802e)) (q (w 0x16d42df86fd1812 0x112c1b880a7046a 0x33bc60140a7802e 0x15c438141658002) (w 0x88428a42358d76 0x10b4619815706e3 0xfde00b800119de 0x116639185310d4d)))))) (q (q (q (q (w 0x20ea1fbc82507ed 0xfdc0ab882306e2 0x15bc3914371802e 0x8407543f78e66) (w 0x155c241817305da 0x20d42808a7d18d2 0x66447189ff198e 0x88452387c1031a)) (q (w 0x9642d682910526 0x5c1b880a702ae 0xbb60df8a94814f 0x1d043348b390e45) (w 0x300a1b8c6c70e66 0x4677842d0efa 0x1b0224dc01705da 0x55c24d44e78ace))) (q (q (w 0x55c176449b802e 0x29c00b849b1812 0x15c42b186c885db 0xa440ca8a948937) (w 0x14a600b84e98442 0x15a62df85b50e75 0x15a4294877d02c9 0x1aaa0b2c0a705da)) (q (w 0x1cba294c69b0ae2 0x5922e4c6c30302 0x15a45d04165885a 0x4ec0ae81610f2e) (w 0x5c17681650b97 0x291c00b4165814e 0xbb60b2801702ae 0x8842f8c2550521)))) (q (w 0x33bc2b485aa8f4f 0x10b43d3877d0ce6 0xbb40b28001002e 0x29c17685cb014e) (w 0xa7802e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6308741166),(8,117660630597718),(9,516155),(11,122608432652382),(22,455617248347785962607578832938),(25,8744238626131537256495),(34,8781713157805590560972),(44,41875550224947326936498483198006788234),(68,106115422945456),(69,1135024766727962710),(70,12416393279),(71,8117414157133615882380),(73,842270998262898835),(83,70730388623154270245208126),(88,842274297670213779),(93,1089999767046414422),(94,999917878961709191),(103,963870386017198219),(108,4243161012352271491098),(114,14429921343),(119,1139547061408899265),(120,122407096840672632358789126),(150,623984043944171852225963475006),(160,100616455241785),(179,626470506440747344016524673200),(180,76473265800575191207247904),(181,1819509228529057826),(183,23757471843),(186,8892389112049741201553),(209,138554169442397),(210,106115422896282),(211,2535595863433667105373334754680874),(216,136355683942519),(220,38688024583651132050767889),(229,4612167936026263920666),(238,12215181455),(240,37783433282878050847334432),(241,1427417854162581457445396562946634865632149570),(243,117660227911766),(244,1139543212648169648),(260,8855491110951476633678),(266,136902688039065),(268,76473524266715838768709819),(278,105561371533376),(279,1071985919098593450),(280,8633945489401927565418),(282,1053955574985613390),(290,133606502391997),(295,1116992773615968284),(296,123617277192009961460531234),(308,3894683196285715037577305930596414),(309,136905574195384),(312,105565600006207),(313,8781668110263102259334),(316,9335056909572489470016),(319,4722659249833994739744),(321,102816552321087),(340,138554572808238),(351,101167351931015),(353,136904365957321),(357,8966162570948157792422),(360,963883583378350214),(361,1085498367650799792),(367,131953610063935),(372,9187577548526832779416),(379,1139543212648366288),(381,113263389532298),(382,128656552321179),(383,128656686538890),(397,8966180598542350532802),(398,133606502392010),(408,936862535504150670),(409,1085495067505451184),(412,118211393175694),(420,2028461339989285086507948063342609),(423,1085484072456282306),(426,954878033860771985),(432,131955422773392),(433,959381633421082768),(434,131955691233424),(436,2028466291749516060052333485178886),(437,133606435258566),(439,40047821101525890471377577928273690649),(440,76171477274726775800135727),(444,117661972979858),(445,133055135768722),(446,1427416492866919709398011996156749585058431042),(448,4058639516323945988113),(449,1139544311555875029),(461,71939757254715156825915562),(462,8117414166479666126996),(466,4353827965996922167366),(468,47833453879321),(470,117653516050487),(473,7896044221049846505558),(476,9150679567226556186822),(487,106115221422237),(489,999917328870596743),(492,2434136767347830231678982132613144),(498,5030513005691547559612610664464446),(502,136354006220952),(503,139101174235281),(507,136355146326136),(509,864776896603971648),(512,8191327264457341984921),(524,16913244316),(525,4722875441310490427409),(528,47834259185689),(529,549504033309188158),(530,517963990832963654),(532,544987237864570912),(544,8929070911221920907410),(546,7121294494496553648182),(547,13282155690358707970088),(549,16242262243),(550,76473708765672976156090523),(552,118761685827734),(556,136351656632410),(570,36271648855093902892662818),(571,999917329071677587),(572,101167351947411),(580,999917878962176201),(582,9335016373882610393174),(584,136905574195416),(585,7084067686645966045206),(587,864793391291850816),(589,138550948356203),(590,508956790973792285),(592,1099011915513610422),(595,130857051955366),(596,968389382498336903),(602,614091407688958056772104536210),(626,139104597016753),(627,1053944575775694954),(628,136902150979737),(635,1085498365570318481),(639,62128581632032),(650,139101174431904),(651,297140974715023048830643142690),(652,62128313196576),(657,133056477839526),(658,1117027414004564156),(660,1053944579600900150),(668,15053083661530871545910),(670,1139516821147566234),(671,2596457950851631942132952361041952),(672,9150512902143969075257),(673,2596457951153937256092490911154256),(674,1135012665119735840),(676,576527280676577368),(683,131957033476281),(692,16913399937),(699,1135024766056366199),(702,130857655943345),(707,136355885326525),(719,553993337540182041),(738,14351864145614343323654),(739,66528238559257),(740,8855491099955487432747),(742,1842027226665910306),(743,76473745654664121420308634),(744,80273610948654),(745,1085484072456175761),(746,999887088542490771),(747,999917878961684615),(748,118209782169742),(749,1121496924475826326),(750,124804368777350),(751,139104597450940),(752,1135039063197180016),(753,14942313105852063088706),(754,80273610948675),(755,1089951383434608754),(756,15052993570294320398402),(757,878302542450212950),(758,1080944184179867760),(759,8929066404872709161106),(760,106115422945440),(761,75264524673627466696622225),(762,702641815480746012),(764,576529477887721504),(766,563012083009781840),(767,111608014168134),(768,1116972981198831736),(769,15973671119),(770,8966117537701804040339),(771,1053922586415644778),(772,657604719695413264),(773,16913416315),(774,62127709175822),(782,537329150581987266542282375308),(813,8929296118144344219787),(822,1089988768037789724),(825,16913350779),(826,16912441403),(839,85771571175457),(903,138555109081181),(909,15973810371),(929,105562780868657),(930,495439944778072134),(931,62127709175878),(932,121510599205058),(933,38688024583651682209234961),(934,1117024659184681049),(935,316946804609817446646217383953),(936,623989184498667169977530564695),(937,977399330331181209),(938,64986662719836433367130265),(939,38689980154717171209453627),(940,8781623074816718921863),(941,130857723322563),(942,100615380738099),(943,626472924403076050965243756749),(944,118211392749710),(945,589326562089671427694869889166),(946,1094478076094898346),(947,38689795484596856347287584),(948,131951865233501),(949,999887088743768206),(950,8855139778499468304443),(951,508958440845156369),(952,1094505567106941094),(953,12483256427),(954,873801142450143366),(955,68725584363552),(956,14161502355),(957,136351656632407),(958,136353804632183),(959,481917598943272974),(960,12482781247),(961,5111781300645142238344178561638432),(962,37782879889577884168896591),(963,316949224232560298457716695088),(964,977381183086575648),(965,8965991420966902775942),(966,4243165518152532975642),(967,34156212980577554080808998),(968,118761685926041),(969,16980541611),(970,38690238206454625577926688),(971,131955220938833),(972,1121523864993988761),(973,1139547611231568050),(974,999917325514907790),(975,999917325514915993),(976,67103352950434546278785162),(977,316949222461456675905573486609),(978,963850593868234838),(980,138550948356154),(981,105565599572026),(983,80273610948698),(984,1134987379708313724),(985,864771402066083904),(986,837749804301860922),(987,837755852756664378),(988,999917325112164487),(989,12953518240),(990,118211460325578),(991,130305081442464),(992,139102986444960),(993,4722911483302723117112),(994,1135043459901522039),(995,1117005969500332110),(996,963875885588340800),(997,819735405792378934),(998,869295343665315976),(999,9150548936445525671993),(1000,292766964349526048),(1001,1117010367546597430),(1002,999912927468404875),(1003,117659958689855),(1004,113810192121995),(1005,118210050654355),(1006,707149264204210315),(1007,14315123807345938333762),(1008,1117010367815278650),(1009,999901932352118931),(1010,1139547611231617208),(1011,8191327264456335310998),(1012,106115422945458),(1013,1139516821147631770),(1015,842270997189091467),(1016,864771402401169472),(1017,9297861645066536943648),(1018,102814740168794),(1020,122060220686486),(1021,12886392895),(1022,549707644280561925062374015110),(1023,1117025761380720704),(1024,1116998272918937664),(1025,1089988770453708864),(1026,1818735),(1027,1139547611231699122),(1028,133606502391978),(1029,58033162270986706405031968),(1030,136352327803005),(1032,129205569806490),(1033,1139547611231748312),(1034,136352327802993),(1035,1121524414682103894),(1036,9335137991416534663313),(1037,16644571265),(1038,136351656714294),(1039,1094478076094898330),(1041,139104395731104),(1042,15704998011),(1043,1134992872366907451),(1045,8929061886975671803965),(1046,1089976668779077696),(1047,927847083804196911),(1048,113262583472192),(1049,8191322725120096682118),(1050,14832328853),(1051,927821796849270862),(1052,1094505567107219622),(1053,16644964481),(1054,1085498366644265136),(1055,16108044399),(1056,139104597401788),(1057,136353803870254),(1058,130857655943357),(1059,8670987650768647307402),(1060,999913480378237063),(1061,4611978786491785805853),(1062,563014831990071358),(1063,517946946456313882),(1064,999917325313589401),(1066,563012083009683516),(1067,38690238463189494776291420),(1068,999887088743792787),(1069,1085498367919333575),(1070,33249407921889691792883726),(1071,12550815898),(1072,9150454358654328242328),(1073,6530642832140206915598),(1074,119306676412550),(1075,71939277558301695017074823),(1076,7711315545692685828144),(1077,927827290380312609),(1078,589327770314104860232867307542),(1079,6530723898583773806624),(1080,1116998270905163831),(1081,1117021362931564587),(1082,118761685926095),(1083,95),(1084,8966117537701803770003),(1085,113810192121991),(1086,1071985919098314891),(1087,72846562344923268971364496),(1089,38690090632502035633012768),(1091,134705007132828),(1092,132506990485670),(1093,42041297813759992265004813484311380000),(1095,38689795687281930933903407),(1096,136355885498585),(1097,103366643761291),(1098,132506990543049),(1099,6973445756352802979872),(1100,396360202146021393),(1102,35666521691354353029759001),(1104,1139544860908855483),(1105,8744553898448700424272),(1106,71939646493174924548374592),(1107,131951059542065),(1108,1080943079768596527),(1109,33249407921889691860066342),(1110,8191322758109539254415),(1112,36876185380734129878220847),(1113,8191228170421394473114),(1114,563012083009585200),(1115,7084252354570109820987),(1116,999917328870465671),(1117,995414828352340162),(1118,999917328870744214),(1119,606627495841284146276619214903),(1120,873798944232194186),(1121,1022417731935420554),(1122,7084387452663326171179),(1123,9298280542513307254996),(1124,302093037177474007727421743159),(1125,136903694032953),(1126,7600896313670597541946),(1127,6493974576207536177288),(1129,684627416971264024),(1130,601702334265841999153923293240),(1131,515043508537341656271311437958),(1132,62871522186868501603516555),(1133,999887088743751819),(1134,8117436675131752743052),(1135,1094477526070509718),(1136,1094477526070542490),(1137,106115422830746),(1138,38689795687284129889910801),(1141,1139547611231781084),(1142,5387070839947434590240),(1143,16913006721),(1145,508958440845213713),(1146,8191322754810400415879),(1147,133605831188693),(1148,132506990485649),(1149,2810217878390610458066540088819204722218237977),(1150,1094498968359362743),(1151,102815746990219),(1152,4612235522460495888446),(1153,423388948413816864),(1154,130855911104678),(1155,134156727967954),(1156,16980541660),(1157,797205861105492048),(1158,4464404833902378024992),(1159,36876591438814822623879230),(1160,136905372827856),(1161,837771247530205330),(1162,4612194984015730270287),(1163,62871485144761566481203340),(1164,1121528814340014256),(1165,1121528813333381265),(1166,869298094524833945),(1167,36876296263881448235851818),(1169,102814874550411),(1170,62871522110311706454532236),(1171,118211594543254),(1172,576509136184401952),(1173,8781650092566124912779),(1175,1099011914909311159),(1176,725149915059814488),(1178,15772401871),(1179,4058707078016749674510),(1180,109413756493959),(1181,8154420235271450837128),(1182,6715263404610951700495),(1183,129208187142310),(1185,8966176068551893532811),(1186,1139547611231387825),(1187,4722929484506220658720),(1188,139101174431901),(1189,869297544769020057),(1190,4722929484506018873373),(1192,458091013175300982749267083404),(1193,999912927065718923),(1194,292768064666533913),(1195,562985691509096473),(1198,122056126611489),(1199,4612095880082298912797),(1200,999902483919929483),(1201,4722789871818059030553),(1202,941322697173598296),(1203,131957099815024),(1204,8191327234217752035463),(1205,38689795687284129890050095),(1206,1089993170111619273),(1207,977351494192562208),(1208,549489738181656650),(1209,531473140380483654),(1211,16175161566),(1212,132506923581627),(1213,1071984268556034183),(1214,12214550591),(1215,4722875441310759321679),(1216,8191327264457945694343),(1217,563017029738184778),(1218,1925342),(1219,71939646574251814482936002),(1220,1071980970021011591),(1221,9150666055327558467782),(1222,5719040153687721467986),(1223,995365892702011472),(1224,4612194976868434444305),(1225,138548129538064),(1226,1139540454338682926),(1227,614085362801592058547415859383),(1228,128655075270710),(1229,9298276039463033012434),(1230,138554572234864),(1231,73451025250231382111993990),(1233,3468402267055859392541),(1234,12482764855),(1235,999887088609575051),(1237,9335174018564219273410),(1238,15906332826),(1239,869297544366366874),(1240,1085498367919128681),(1241,131402378166411),(1242,67102983740807103183405190),(1243,544971293200973849),(1244,534855082416361340200658010191),(1245,38688024583651132520529945),(1246,72846562344923268904255632),(1247,1949903),(1248,1121530462130938039),(1249,1085498367852478609),(1250,576529477887787040),(1251,423388948413816857),(1252,549489738181656602),(1253,38690127728669760617431095),(1254,38689980154724318236598334),(1255,36876185524866912287866959),(1256,8892402621749313249456),(1257,7896026202252887867535),(1259,1139543212648169673),(1260,562985691509030944),(1261,36876185524866361928048666),(1262,508957339655839761),(1263,133605831123122),(1264,4722897966455654572094),(1265,1974494),(1266,38690127764705704931876926),(1267,1053960524265021644),(1268,1085497268139327633),(1269,1818831),(1270,8670987650219026014347),(1271,563016481593065532),(1272,103366643826845),(1273,121509726724252),(1274,1094477526137757831),(1275,596758433233548811791408177292),(1276,124806851911818),(1277,132504104468637),(1278,14564352151),(1279,1139516821147631786),(1282,4888650045273050192476414616731680),(1283,38690127764705704931713071),(1284,3948013102774872055822),(1285,837755303000883335),(1286,133603012305043),(1287,16712081616),(1288,1139540462862344379),(1289,1121502422705299616),(1290,133603213631642),(1291,8966117537150907105427),(1293,563001635836788765),(1294,16175055055),(1295,576529479565533244),(1296,3468402267056396263453),(1297,1139547611231781052),(1298,121510599155912),(1299,100615448510510),(1300,1139544860908806301),(1302,4612231017210057261081),(1303,38690090857708407898202174),(1304,7600923311626445979695),(1305,1085498367919333552),(1306,999887088273989767),(1308,106115489857681),(1310,1094505567106998442),(1311,3948026620171965292614),(1312,1134973634403524654),(1313,968386083359834265),(1314,1139541563380875451),(1315,132504104689824),(1318,616567892008685805612539707424),(1319,869298094726185114),(1321,1139532215182966941),(1322,4243174525901812154442),(1323,869298094457725081),(1324,66498742345056558871937164),(1325,999917328870269063),(1326,1085473625686147217),(1327,8670969628123868012742),(1328,1085498367919390891),(1329,139103993299101),(1330,1085498367248244934),(1331,423388948413816861),(1332,1085498367919390909),(1333,1085473625417711761),(1334,122060287959175),(1336,1949911),(1338,563012083009781839),(1339,999910728445051019),(1340,7785075489943191248922),(1341,1121502422705299632),(1342,130857454813366),(1343,8929061901822569136274),(1344,133053390708871),(1345,1121518367435989142),(1346,8855491055973680406560),(1347,16980222109),(1349,1121515618656944322),(1350,121501940965408),(1351,999917878961954951),(1352,71939646574253464287297730),(1353,1121515617918664857),(1354,1121502421899804825),(1355,9298280542513911234761),(1356,1925335),(1357,75264192578196443431100617),(1358,139103993299131),(1359,1089974476467519658),(1360,136904834932815),(1361,842273746773524627),(1364,56524071293044243475513390),(1365,5050916750343899865333177101279264),(1366,106115489988765),(1368,136905573990601),(1369,6604483882421463040082),(1370,133055471313042),(1371,118761685901459),(1372,1761487),(1373,118211392790675),(1374,9150666055327558607046),(1375,616549754653358691810852618290),(1376,517963990832963606),(1378,999899733328871571),(1379,1116941641694167065),(1380,122056059527303),(1381,117653717237785),(1382,1053955574717079606),(1383,139104060408001),(1386,133606435135689),(1387,138554908754137),(1388,76171514204269011489194167),(1390,1089973376754573478),(1391,563013729324072989),(1392,133606502391985),(1393,106115490054301),(1395,999899733328863374),(1396,4612231017208446648345),(1397,4908892834447809662251129562611855),(1398,999912927468372113),(1399,819741454247182390),(1400,16712081597),(1402,4722789869068742819865),(1403,563001636373930013),(1404,1116992773347090489),(1405,16242262139),(1406,2454451369739659004851612786483232),(1407,4722789871267766075421),(1408,1094505567106973866),(1409,8781618566815152193671),(1410,576508586428203033),(1411,1058448728715903115),(1412,837769594638655542),(1413,38689795484596856615723040),(1414,50033685176349),(1415,113812004118673),(1416,1094492920843780243),(1417,101717040701503),(1418,12214722614),(1419,133606435135701),(1422,1925327),(1423,133055739748507),(1424,113261912383542),(1425,842273196279382070),(1426,8781708649256818393226),(1427,116010960470195),(1428,1094478076094660755),(1429,4501537039220608606270),(1430,70427603630808318149271692),(1431,8191327264454791577735),(1432,100065222320144),(1433,106115221553297),(1434,103366643761299),(1435,4612194984015260295197),(1436,4612167953619255418909),(1437,36876185524866912287842330),(1439,4169256924873861890073),(1440,6161707950666083065870),(1442,508963937799643153),(1443,864791193677455376),(1444,36876296263881447094837295),(1445,453136230334535913870138818642),(1447,38688024583653881769361433),(1448,73148203409443723760812178),(1449,873796744135131270),(1450,8966135548799832473746),(1451,4612194960923368357905),(1452,6161743979463571816470),(1453,1071980969417162886),(1454,83568924041249),(1455,968391031765778567),(1456,130857656139978),(1457,73148203409419531283742855),(1458,968357492902936600),(1459,124259244040358),(1460,968390481809039554),(1461,1017931727178743942),(1462,8929224049003488002194),(1464,1139544860371943580),(1465,1094477526070378631),(1467,7932942225440269975638),(1470,130857051480199),(1471,106115489947808),(1472,100615448510550),(1473,8191178612130775646294),(1475,873799495061913738),(1476,292766965087731744),(1479,13960339591),(1480,999887088743727243),(1481,9335174031210079281335),(1482,9187564047075276095689),(1484,1071985919098724522),(1486,101167351849095),(1487,507950),(1488,9297861645066536878112),(1489,132506923581610),(1490,117659958960218),(1492,968379485417554071),(1493,508942495779250208),(1494,16912711773),(1495,102266795933759),(1496,12953518233),(1497,9298248963432396005392),(1498,1139547061408858300),(1499,414374600655503377),(1500,100061799694365),(1501,4501523518525920698394),(1502,106115489988761),(1503,1135043461848514738),(1504,12886425663),(1505,544999332492337208),(1506,999901931882307726),(1507,864749957629435968),(1508,1116978479696125980),(1509,999899733731573907),(1511,1139543759182545066),(1513,4722789871817454780433),(1514,121510397894802),(1515,136349643128921),(1516,8375371309099063795754),(1517,8191322743262038540422),(1518,864793943195304000),(1519,999917325514940563),(1520,950362337122140307),(1521,864782948078452799),(1522,968374534997680271),(1523,9298249001915302977622),(1524,5132056293794258397812074032267420),(1525,9335115465721481019580),(1526,4722875446807511826479),(1527,65289410570967669760229521),(1528,1139516821147680944),(1529,292768064398032928),(1531,136905372827824),(1532,132506990543024),(1533,50583440990233),(1534,684615868742893592),(1535,510089329347834162360504287294),(1538,1121524414548639938),(1539,1121502422638190768),(1540,16913465473),(1541,9335151509361906958493),(1542,1121502422369714342),(1543,1121523865061171383),(1544,136349643120727),(1545,117657945710681),(1546,1139547611231772829),(1547,136353804386393),(1548,423388398255300637),(1549,9298212923638247186507),(1550,963883580156223566),(1551,4612231017211601076286),(1552,8191029988944757440598),(1553,1053925882802675799),(1554,1089954680358510679),(1555,38689795687284129957158929),(1556,1044952773643403353),(1557,963875885588070463),(1558,6715335503443319767094),(1559,1080977172481056822),(1560,508963937866612783),(1562,1139544311153205436),(1565,84122774093878),(1566,65592121861922765657014416),(1567,4501487493027436552234),(1568,4612235521359776063517),(1570,4058765635258407272490),(1572,1067468024477974672),(1573,4888650045273050160951217225138208),(1574,576511335945928736),(1575,102265051635847),(1576,9150454358654328373400),(1577,999899733328896147),(1578,1974479),(1579,1135020365459718225),(1580,927827294809628700),(1581,4612231017210392829981),(1582,968374537145204799),(1583,114912791191690),(1584,544999330814558233),(1585,1094498966211616915),(1586,576522880616620064),(1587,864776894657339417),(1588,1117024664956977318),(1589,873798943158386822),(1590,999900284628238483),(1591,1099011914909589718),(1592,999899733328871577),(1594,9039904513996642492566),(1595,36876296268389995665547306),(1596,128103306305670),(1597,1121528811319943351),(1598,846779546229465235),(1600,9298276039463032807607),(1601,139104395952285),(1602,1139547061408899260),(1603,4612194984014454849553),(1604,563012081130143773),(1605,4612194984015327404061),(1606,4722789871817522159645),(1607,102815746990234),(1608,129758144315562),(1609,851249056633938012),(1610,74961296707188074933354528),(1611,8191349782456284315798),(1612,1139547609755197624),(1613,136903225057464),(1614,1139547061408465073),(1615,1071985919098495146),(1616,968375087236792467),(1617,131955220668523),(1618,76473450376141908490027165),(1619,9298239962829606625341),(1620,1135044011537268920),(1621,819743103312715800),(1622,9187577545776577298584),(1623,1099011912291991699),(1624,549472143847800858),(1625,12483018798),(1627,139104395731128),(1628,1139547611231748280),(1630,3947882487940049616922),(1631,102266795712559),(1632,132506722255030),(1633,136905372745910),(1634,1139543212648317098),(1635,1139544861982597307),(1636,517963990765346838),(1637,517963990765592601),(1638,139104932995265),(1639,8929151935873978343439),(1640,128655343706227),(1641,4243030392569445408790),(1642,4501550554418611208254),(1643,83572547657757),(1644,70374918914128),(1645,33248928387619565565501457),(1646,576527830432464958),(1647,106115489988753),(1648,549472143847866394),(1649,106115422945434),(1650,138555110105305),(1651,133055269232695),(1652,864774697312247872),(1654,1080969473349263407),(1655,128656685785135),(1656,136355549028417),(1657,138555110088899),(1658,1094478076094898315),(1659,1094480824873967755),(1660,1099011913835569335),(1661,3468402267055859392538),(1662,1067467471634702478),(1663,113255738122257),(1664,62264402639637908516241425),(1665,5111766447781489331753722070089784),(1666,549472143847866410),(1667,549710060877723473718491005014),(1668,8191228170421394473117),(1669,136905372663992),(1670,999887088743817363),(1672,117656133787734),(1673,8781668110263102259343),(1676,999905782857687197),(1677,136352328261695),(1678,4722659249834733010976),(1679,4722915986902753198139),(1680,576527830432464955),(1681,105563317329944),(1682,70727916408125836627738656),(1684,720662262310920334),(1685,1094498968627724434),(1686,8855400976284148949024),(1687,36574175300271255224442912),(1694,1139541011677962287),(1695,72543149884024840212119584),(1696,292768064666468384),(1697,7896134267199508103200),(1699,121510196510876),(1701,292768064599359517),(1702,1090000315057922230),(1703,576525630872182843),(1704,1139547611231649980),(1706,4612194960923368480800),(1709,117655193960495),(1711,128656685883470),(1712,995414823251197984),(1713,927827290380263451),(1714,139104395952315),(1715,131955220668463),(1716,9150404794861318774800),(1717,5030488235405966308936566201245728),(1719,7600923328665922953231),(1720,9335169497371264868506),(1721,1139547057717436570),(1722,1089988765957447766),(1723,123616354697178088592392221),(1724,14965981262),(1725,122608432103487),(1735,8966081488009433268358),(1736,133051376877661),(1737,139100771532939),(1738,9335043381186522202257),(1739,5111761478491907553588130760482848),(1740,842261101785858196),(1741,601709890642780653209114591366),(1743,1071980969215836294),(1744,130857051906230),(1750,1089984367642468430),(1751,1139544312159625399),(1755,14966014030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29aa0b2c0b70401 0xd0445a42ed82c2 0x1e9e10d8bb08b97 0xa52053c017014e) (w 0x6dc30f47ad837a 0x32fc65947ed8e0a 0x2ec23fbc1570506 0x29e00b80a7011a)) (q (w 0x1ea2407c7bb002d 0x1ea62d586758cea 0x16b425789bd1089 0x20a63cb8ba09043) (w 0x203e00b8157101d 0x196c03e80db025d 0x2e8c17d844900c2 0x12bc0c7819b108a))) (q (q (w 0x16b40e18cdf02ea 0x2084149417582ae 0x55c0ba81bf0cb7 0x15b42b3873e82eb) (w 0x1b242b086c49043 0x14c466a45619042 0x203c0ba80a69043 0xac1ae4175802e)) (q (w 0x214e041807d060e 0xac424182d1127d 0x194030817305f6 0x16b4422819b10a6) (w 0x10b40ab8293014e 0x5c407822102ea 0x19a40a1862a85a3 0x1e5c3c184370792)))) (q (q (q (w 0x98c5d682d10f07 0x55c0f3829304c2 0x8840ba883b085a 0x1c22168c017101e) (w 0x16aa410c6a31042 0x359c2d5484588b2 0x35c09748538efa 0x220607e803f0232)) (q (w 0xbec543867510a5 0x20ec3fb80011102 0x10b4142828b02ea 0x203c2be81970442) (w 0x29c2d682d1002e 0x162c184888690a7 0x2eb43c148818f82 0x6f42be88531102))) (q (q (w 0x16b421681e70332 0x8840ba883b014e 0x203c16882850516 0x5845234175802e) (w 0xb440ab865a85a3 0x196e2b2862285a3 0x5c05381bf05a1 0x55c2f842d182ea)) (q (w 0x13fa2f8c175002e 0x197c37f86210286 0x8645d687830e26 0x2a7c0de857d108e) (w 0x61414980ff020e 0x10b40ab82551022 0x17c4110883b0b5a 0xb440ba8017014e))))) (q (q (q (q (w 0x5d632d862c814f 0x1c2210ccd110e31 0x1e9c05342d18a5e 0x131c2f64017802e) (w 0x17c612a8a38814f 0x163200bc42f002d 0x52c36b465b85d2 0x15cc36247838c92)) (q (w 0x15b439047a78ad6 0x18da3d3c7a70d7e 0x1ce2407c6430ae6 0x1a6a408c6ad0a62) (w 0x1c22423c6a70ae6 0x2cea429c63f07ae 0x57c51c48818ade 0x12e40df887e910b))) (q (q (w 0x9942d68a87110a 0x22361eb86c6910f 0x5a60cc879702d1 0x183a44dc265110e) (w 0x214c1a1862b07ae 0x229244fc43b087a 0x22962d6833b0682 0x163a457cc9d0525)) (q (w 0x177c0df8c8517d2 0x234613185ad0972 0xa4a473c1bd19bd 0x239c21781531136) (w 0x234469f489b84c6 0x5a453d48d1982e 0x226c468821d196e 0x10bc216826311ce)))) (q (q (q (w 0x5243104169802e 0x263c3e0489b8c82 0x87460b88870f2e 0x10b40de813b002e) (w 0x4ec1328293085e 0x3fc6b8488782d2 0x18bc0a4861091a3 0x98c47348e999ae)) (q (w 0x5c44388e911e3 0x5a409d851502d2 0x221e13c843e82d3 0x18e41e5842f0d9e) (w 0x248621686d1002e 0x23c496c5210149 0x23e4c7858d0242 0x10b43688af50c71))) (q (q (w 0x24ce21786cf04f2 0x1b6c468852f04d1 0x195c21686d10da6 0x9e4028808f027e) (w 0x1b441e5842f0d9e 0x4fc32b813b085a 0x18e449981490c32 0x4fc1338656811f)) (q (w 0x20c4367808f110e 0x5c31c83cb085e 0x23e21681690da2 0x3662134c0d90db1) (w 0x8fc0e68793125a 0x195c07f88d1047a 0x18e4490813b027e 0x2f0412e8bc1002e)))))) (q (q (q (q (q (w 0x264a047c169011e 0x10fc21d8343110a 0x193c1eb874082d3 0x221e446863684f3) (w 0x315a446c8850c45 0x234621f843b0812 0x1992490c47b181d 0x9e2496c73b081e)) (q (w 0x1c6213cc89f0812 0x2342499c64f0796 0x3224324427984f2 0x2eb427f48d18c5e) (w 0x23441e58713127f 0xd043a648d19266 0x250621d843d10a6 0x253e0a9821d079d))) (q (q (w 0x22324acc153079d 0x10bc38082610686 0x10b400b8c17087e 0x1c2c1308168911b) (w 0x22344a38017182e 0x10b400b8c17085e 0xb4437f4169929e 0x1fce0b487f285a3)) (q (w 0x32543f983c31241 0x5a45d6842d002e 0x1c8c297870c911b 0x197c59c87109243) (w 0x1c0402e8622928f 0x1fcc4688c1c929f 0x22340b4842d002e 0x14bc4a34169885e)))) (q (q (q (w 0x24843e287e106e2 0x1fce0f98c6886e3 0x5a409d821d0f75 0x18fc09f865c911b) (w 0x5a409d87ba91a3 0x190c204864e928f 0x10dc4adc9930292 0x239c4bacc170f2e)) (q (w 0x4ec2178293037e 0x13ba4c7c42d002e 0x9840ce8bad12ca 0x10b400b8c170b5a) (w 0x14bc39c4965931e 0x20241b849a18e26 0x192409f866486e3 0x108c1b881b09353))) (q (q (w 0x6740c788d11352 0x263c142896504c2 0x5c33a888d128e 0x22360b4842f085a) (w 0x23a44a3c0ff047d 0x4ec14988e7031a 0x5c446896584aa 0x49c671488d82d2)) (q (w 0x22124dec291131f 0x195430b888584c2 0x259431b813f0292 0x2234009801702d2) (w 0x1c2c104858082d3 0x2eb4474843a8413 0x202e40586dc8b03 0x70419d8b2d1149))))) (q (q (q (q (w 0x223621186d7086e 0xcec1a0891b0dad 0x223429786db086e 0x52432b861900a2) (w 0xf2c3bb813b027e 0x1b4c04586cf0812 0x1ad42b3842d085e 0x5a431c86dd1782)) (q (w 0x292045c017011e 0x159e08c811d0732 0x8f40c881cd0ea2 0x64607f825b047e) (w 0x1b4431c83cb1015 0x23c0b48017085a 0x1b440c88657027e 0x5a431c808b085a))) (q (q (w 0x1e5a045c017011e 0xa32047c1bd037e 0x139a0b4c15f037a 0x15c436141918936) (w 0x6c46f428d8e5e 0x126c0c8873489cf 0x126e1a688b48323 0x1d461a681b71169)) (q (w 0x13fa1d9c15f0765 0x2f5c680480b8812 0x227c13c89930e4a 0x5a6130816884f3) (w 0xefa446c3930a19 0x22c4f548a5957a 0x118c640491b84ee 0x73c0fe88df043a)))) (q (q (q (w 0x31406685dc92cb 0x9dc04589e293ab 0x1c1c1a186289403 0x1cec60f87369407) (w 0x4b609687069433 0x1cd2452c2c91149 0x262a515c6c90302 0x28de1648abd12da)) (q (w 0x8742d7845d15b1 0x175c2ab846c9477 0x7cc0c18c21059e 0x292611e823f039a) (w 0x1ce2096c12d0e11 0x4b609683411432 0x1c2250cc52d0e71 0xb241df4a4b9b5a))) (q (q (w 0x8044fe850694a3 0x32e43f2845d08aa 0xe0c1f849fd8a36 0xeec1e082dd08c2) (w 0x2106131884094d7 0x29be35d85730e01 0xeec1e082dd07e1 0xce4151876285bb)) (q (w 0x21023b1c2c909b2 0x149613184b30a4a 0x149e4488c750a4d 0x22462938c970b19) (w 0x34fa3f9c7f3177d 0x98448e4a7393d6 0x2a9620587209513 0x108a553c1cf0fd1))))))) (q (q (q (q (q (q (w 0xf2c44c4aaf8a66 0x2eb4474889e9133 0x19241e58712957b 0x23a44f588289587) (w 0x280413b808b12b2 0x18441a686649053 0x2b4642a871e92b3 0x10fa569cc230e21)) (q (w 0x1f524bac79712ea 0xf2c35e4ad981fa 0x25344ac4adb8c6e 0x106c39d4959887e) (w 0x23a420dc9590c5a 0xdc61b8842292b3 0x20a43d6c1590f59 0x3c0b88b869053))) (q (q (w 0x12fc1878cfc95cb 0x29de0308a7695e7 0x234257ac0c71469 0x19d421d89a906e2) (w 0x27ba1b8cc17175a 0x1ec42fa8601081e 0x1ec42fa824d0bce 0x32c09b424d8f6a)) (q (w 0x108c4684b1997ca 0x20a258dc43b1352 0x52447648299762 0x180430487b107ae) (w 0x20a410e821b11a6 0x9dc045815318a6 0xd4130856691db 0x86c59cc0fd026a)))) (q (q (q (w 0x10da59dc15318a6 0x10241308293011e 0x31c43d87c51242 0x22c0a98b3b11da) (w 0x87410d8c1704ee 0x33bc3d4408f9052 0x1aec50486c08f53 0x1ea400986170d7e)) (q (w 0x4dc02d887b12ee 0x2cec47680c702a6 0x25d413b808b1052 0x87410d8c17011e) (w 0x2cec47680c710f6 0x9dc04581531052 0x9841ce8292811f 0x2941588415073b))) (q (q (w 0xefc52d837307e2 0x314c10e821b011e 0x54c0638137003e 0x22c4148b3b11da) (w 0x305c4ba408f84ee 0x1fce22487f28f53 0xf0416e84651119 0x23b60358760911b)) (q (w 0x23a410e891b04f1 0x23e414821b011e 0x246e474893504f1 0xb4e0df82d30525) (w 0xec0378abb1065 0x874679800e92eb 0x2bd462988db1677 0x13543f94b3d82b2))))) (q (q (q (q (w 0x4c5e186c68fe7 0x14ac15a84bf06e2 0x4dc28580690a22 0x3040e88ac50136) (w 0x2bd4102818b1676 0x22c0478b3d02b2 0x305c50087f304ee 0xdc6414821d0436)) (q (w 0x1f404182e7005d 0x4d401b81bd005f 0x86c1b882e780c2 0x23c0ac8af51052) (w 0x2f2a1b8c2770116 0x7441bb8605111a 0x22c1b880cb1632 0x20a410e821b04ee))) (q (q (w 0x307a047c08f02b2 0x18043da87b10026 0x2ba436343718bce 0x4c31b86c90d8a) (w 0x22c4f58abc8a57 0x86c10e815304ee 0x3f409947f39052 0x4cc4ba8136911b)) (q (w 0x29c1b84abd8196 0x2564053cc531672 0x2a0455e8c171402 0x87410d82770116) (w 0xdc63f9808f1052 0x29e0ac8af5014d 0x4dc5d680691635 0x14ac0ac85610182)))) (q (q (q (w 0x22c1b88a01014e 0x86c60b820504ee 0x23c414821d0362 0x1584173824c8ac3) (w 0x2804053815915ea 0x23c13b808b06e2 0x936414821b043a 0x359c1e1812d086d)) (q (w 0x2eb404d8abb0776 0x9340658b190266 0x56450080a70a56 0x86c10e808f06e2) (w 0x9dc0458829040a 0x18ac02e8708811f 0x4b66678628814f 0xbf2126c10712a5))) (q (q (w 0x107400b42e78612 0xbf60658c5c802f 0x2c021b8c0b916c9 0x40c491441d89aa) (w 0x15863fb87fa8a57 0x8ca1d9c3b30021 0x4c4af42338026 0x17ae00585ea8fe7)) (q (w 0x32f23fbc39f16ed 0x109c51f48298026 0x13de26884f69247 0x34a24acc41f1831) (w 0x3334077495f829e 0x236e0a888da81df 0x31f251fc56f187d 0x17043b34ae9812a)))))) (q (q (q (q (q (w 0x264620f89908ecf 0x6e23a5c26f0e95 0x15c445841b984da 0x1d8e21587629163) (w 0x11d2580c42d1631 0x15ac464444f889e 0x23260e98cae88eb 0x69a503c571140d)) (q (w 0x13344b541a78b46 0x1e8e13787a292d7 0x34ba58cc4cd0701 0x16ec2a64b3984ea) (w 0x2d0e26681a8967b 0x220a13dc26f04f5 0x16d450f488384da 0x2d36265885c943f))) (q (q (w 0x229257fc41f15fd 0x165429f48a58856 0x150e2dd85428a7f 0xdf251bc42b146d) (w 0x107c517437d8a92 0x1526216879c883f 0x16a42b0479d82ae 0x16a600685ea8ac3)) (q (w 0x22022f5c01319a5 0x4c4584427884e 0x11d629b84749103 0x1e8a458c5c112d5) (w 0x2c4c14147a38b7a 0x28be0098d4a92d7 0x17ca441c5bd1105 0x169429f45f38382)))) (q (q (q (w 0x2aae2688aaa8a7f 0x4da1b1c2b306c5 0x2bae3ed813315d6 0x16bc11e812312c9) (w 0x25960e78aa7050e 0x106a553cce3011d 0x305c0ac81530276 0x31c635441b82ae)) (q (w 0x80451d87a89627 0x48c0ab815913d6 0x23c5008965154e 0x106a3d4c2770116) (w 0x106e3d48a01043a 0x65c14947a98f76 0x3fc12b8c530ace 0x86c60b85810436))) (q (q (w 0x22c20d87a9043a 0x239a20dc08f04ee 0x106c047858184aa 0x1ea65bf87648837) (w 0x2e74007806b04f1 0x4ec1cf85a90bb2 0x7f40e6815702b2 0x2d8c3fb49658196)) (q (w 0x2594553c0cb024a 0x32c10081fd039a 0x259606582011476 0x28ee065839f1491) (w 0x8e402c4a498896 0x41455384b50406 0x54c0658a49020e 0x874145815702b2))))) (q (q (q (q (w 0x259410e891b050e 0x22c0a9815902ae 0x106c500808f04ee 0x296c00f8b5080b3) (w 0x22c02c8aea8473 0x106c065808f04ee 0x5c40828b3a80b3 0x7f412a8cf7047a)) (q (w 0x32c02c81cf11be 0x327202cc08f0836 0x102c308408f84b2 0x10ec3b488f30c46) (w 0x1640478bf08837 0x105c1568ae4896b 0x4140cc858f1932 0x2fc425a8ce3020e))) (q (q (w 0x12d60a9805904b2 0x2ed460b84b90835 0x5640ab84b5043a 0x16412c813b02a6) (w 0xa4c509808e896b 0x23e02c8259096a 0x9dc04589e30835 0x305c0ac81530276)) (q (w 0x145402c441b82ae 0x100c3e044b58836 0x18da48dcc170876 0x22ba4b2c6170292) (w 0x246c47888e904ca 0x106c02c84b50436 0x33340ac8a72896b 0x16425a82770116)))) (q (q (q (w 0x4c4558ad29237 0xa3c0d7891b15b6 0x87456e816d04c6 0x12d4666883f02ae) (w 0x22c4c28059011e 0x98c509408f84ee 0x22ac09d808e9157 0x29ca047c059096a)) (q (w 0x9dc04581590276 0x22ae10e89fc896b 0x16404785af0836 0x1ea220dc2770116) (w 0x86c3dd47a984b2 0x1e5c21b491b982e 0x1f0420189eb1403 0x22c02c841b1236))) (q (q (w 0x9dc04589e304ee 0x16bc455805911e2 0x16413b808b011e 0x28ec58f8c96811f) (w 0x112c2c6828f0622 0x32c2938c9d176a 0x5c4419441b84b2 0x1d9411e8041020a)) (q (w 0x96420d81cf11be 0x25645eb441b8196 0x2f2444383bb06ce 0x22c20d84b50786) (w 0x23c065805904ee 0x22c4c2815702a6 0x9dc04589e304ee 0x7345538ce2896b)))))))) (q (q (q (q (q (q (q (w 0x149e065820103fa 0x2742ec88ad0ff9 0x76c00280090132 0x7f41cf85a90a4e) (w 0x149e0ac80cb043a 0x87429389fd0b5d 0x16413b808b096a 0x96445744b5811e)) (q (w 0x2a0447889748a4f 0x32c09981370a4e 0x31b45ce88328a4f 0x32c09981370076) (w 0x9943df858a9157 0x7410181090a06 0x4dc01d883314b6 0x29aa3dfc0cb0266))) (q (q (w 0x16bc3d487bf06ee 0x22ac10d80cb0a4e 0x12d4455821d0a4f 0x9dc0458059011e) (w 0x12d60db8c86811f 0x9645da81930a79 0x18a42b686168f7f 0x191c2b88636915b)) (q (w 0x185c2b98622915f 0x25d615285069237 0x21ea4fecc6d15c9 0x25c2874a3b818e) (w 0x292604782a8812f 0x2922539c1cd001d 0xabc4cb4a4993c6 0x23c65949978542)))) (q (q (q (w 0x26464c8861695bb 0x26ce09989b30211 0xf0251bc4d9146d 0xec5054aeb88c2) (w 0x1194672850c9417 0x2f2c30281d10782 0xec5058c2106ee 0xe7c0658133026e)) (q (w 0x2cee1218cb09417 0xb3c2ab82cb0405 0x308452d85d702e2 0x314c09980fd026e) (w 0x2d461cf80cb1156 0x282a5b1c489056d 0x23dc4cd4a0b96a2 0x7d4226889096a3))) (q (q (w 0x22425e819313fe 0x9643df8bb5193a 0x1efe2b686c2889b 0x224639c83c90e25) (w 0x1c8a5b2c56d0d8d 0x31943444b6f8816 0x113404786931086 0x2226ca4913d6)) (q (w 0x23c60b86971786 0x1444102821b0836 0x73c3b287930fd2 0x29244c28259089a) (w 0x3272000cadd0276 0x106e12c82930f52 0x278c524800115ba 0x11360e68ca08003))))) (q (q (q (q (w 0x265a3d4c0e51155 0xb72421c2ab054a 0x744062850b0726 0x186216ec3770c0a) (w 0x52c31b49978292 0x5445624a498d6a 0x199446d862696eb 0x2de60aa87e296ef)) (q (w 0x34225bdc0d90cad 0x29cc11e4b8584be 0x5060a08baa9717 0x2e3608280ff0be9) (w 0x1d5c3804b97820e 0x135c19a4b9b8d76 0x18e2031c06305f2 0x15cc3d74335932e))) (q (q (w 0x15cc3694ba18f6a 0xf241dd8010974f 0x15cc38f4bc38786 0x2f3610b874a9793) (w 0x2a8a5e8c3730a15 0x56c08c4be9818a 0x30060e6824097eb 0x1ad2421c843001d)) (q (w 0x15b435d4ba7974e 0xfee1fd86d29807 0x1b3a607c25f1715 0x276e36a86d313b6) (w 0x2196076886501d1 0x1c8a5e4cbc90d85 0x31c260cc6c70ae6 0xcec1b74c23829e)))) (q (q (q (w 0x30ce3f885d886df 0x14fe20482490a7d 0x1e9261bcd750e31 0x33fc31148439086) (w 0x30fe04c8c629873 0x310e0a6814b0c1d 0x2f7408381451719 0x311e1ab8062971b)) (q (w 0x105262ec1450be9 0x50c30c4c6391ee 0x1d02347c68f0cae 0x19d468f4c6b8eee) (w 0x1d763ae8ce098e7 0x13644c44c7584fa 0xdec254498982e2 0x8e2254c00516be))) (q (q (w 0x155c0ff4239800a 0x2d9c26c850508de 0x2d7e28f8bd083ff 0x2f460e883770a1d) (w 0x31f615282a1076d 0x3c15582a11315 0x17745b3498b8bba 0x2ade1648ab70f42)) (q (w 0x112c2ee89d5142d 0x73c08387ee942f 0xdcc43a47ef8fee 0x2af65808abc98ff) (w 0x279e3de830913cd 0x1acc30a8b570d35 0x1a5c25a873896af 0x1c243a087330c56)))))) (q (q (q (q (q (w 0x28d60648a34990f 0x192243cc0c310f1 0x21ea64ac627028e 0x290434a4c99816a) (w 0x32761218b4e9483 0x17b2548c47b1521 0x2cba650c105020e 0x1bc415b4b2f8192)) (q (w 0x32c605685ea995f 0xa9c152800d16a9 0x32ee1248854996b 0x1aaa65ec4ab0089) (w 0x21c434e4ccf8a62 0x1aac0e5865290e3 0x109c39241cb8d66 0x1cba669c7350e16))) (q (q (w 0x1b1a66bcca3098a 0x2b4438e48839106 0x33860c08b4295a3 0x33ae00f801b077d) (w 0x16c62d885b30e71 0x10ea679c53113c1 0x187c31f88530292 0x23bc21e4cf790ee)) (q (w 0x33f643b813b02a6 0x82636782490411 0x53430f4cff91de 0x5343694d018d9e) (w 0x5343124d0f8c46 0x345643b843c9a23 0x22d23cac0130f29 0x236c3cb8cb30fda)))) (q (q (q (w 0x21dc3818705106e 0x268e43b89a29a2f 0x181c0a68ac90c49 0x3ec659877f0daa) (w 0x4dc099805b01fa 0x347e43b813b0172 0x191a5aecb5d0da5 0x10ea693c6d50296)) (q (w 0x9245684d2990ee 0x25fc39d4ad18da6 0x21dc2b4843a9a5f 0x333e66787329a63) (w 0x2c62510ca210cc5 0x34ce36986230302 0xace15882b30829 0x1ba69ac4d114e1))) (q (q (w 0x2b243034d3799d6 0x34440a588db0c8e 0x2f4e43b8bd29a73 0x34da69dc8011099) (w 0x2e4099813701fa 0x53c07e8c709a6f 0xf5c54786391066 0x4c69d80cb0876)) (q (w 0x132436d88ef085a 0x2782419c8770da6 0x53c69b4d3b9002 0x336c3164d37885a) (w 0x336e43b870b18ae 0x34fe36784c90da9 0x351638e84c90e01 0xc6c224831118c5))))) (q (q (q (q (w 0x274618689d098c7 0x27426a4c44316a1 0x31ca6a5c3090afa 0x2a545964d538456) (w 0xc340e1815f09e6 0x24020afc3130622 0x21dc3c244f390ee 0x328c66b87028f0b)) (q (w 0x21dc00985ab1203 0x24042d88d52965b 0x21546674ca390ee 0x14fc6434d539022) (w 0x8ac505813b02a2 0x9242018d53085a 0x20ca29fcca30832 0x10b443c8a0b0276))) (q (q (w 0x1b3c36a88010456 0x10642018ca30a7e 0x14fe69a840315a2 0x21e40a98b2f1a2d) (w 0x32ca419c22b085a 0x21dc2d887c700b2 0x150c33d844e965f 0x137445a82d902f2)) (q (w 0x92c1a084a5086e 0x46a98811199e 0x2cbc21688770b62 0x8ac33a84031946) (w 0x318c29f8d351202 0x14fe1bb81d489bb 0x82611586750411 0x150e36b88550da9)))) (q (q (q (w 0x13fa2d8c2d9089d 0x2cbe213872f1a72 0x27640f081770a2d 0x4c69483850f2a) (w 0x1e7c3c141778afe 0x19dc39481770276 0x5de27a8855085a 0x21dc0f0c1b51965)) (q (w 0x52c68f8646870b 0x5dc397838513b2 0x8ac33a8b2f01e6 0x8242a1842d10f2) (w 0x29d40bc85b082ef 0x1b541a088b5086e 0x92c33886cf0dae 0x5dc0bcc8770492))) (q (q (w 0x100c20c8c630a76 0x244a0bbc4dd1a6a 0x16dc36b4209812a 0x5de69a81770b66) (w 0xe5c47b84550ab1 0x75422a85088497 0x29b21c2c9c10ab2 0x109c3034517885a)) (q (w 0x159c07980fd0a2e 0x15fc12182910442 0x105418983850a22 0x100c4c2824b1066) (w 0x16bc43c822b0cea 0x34d420c8153085a 0x141a0bbc4dd02ee 0x1422125c55908ae))))))) (q (q (q (q (q (q (w 0x270428383858a7e 0x5de2da81768a7f 0x2b42125c24b076d 0x5dc69a840318c6) (w 0x88407e85668a87 0xa4c14887af032e 0x4ec13088790a2e 0x150c20184ff085a)) (q (w 0x1c7c380841909ba 0x193a0bbcd3502ee 0x236c3168d370292 0x13fc43c85170f62) (w 0x34d439d84030832 0x5de21681770e16 0x8ac48088ef18e5 0x32ec66744dd90ee))) (q (q (w 0x282c26e88111002 0x100c4f1822b029e 0xe441f88c630832 0x1e0a26ec1770566) (w 0x1cba2a1cd2910aa 0x33fc0bc854312fe 0x137429d83e3141e 0x8ac33a840318c6)) (q (w 0xe4420a830d0786 0x5e643b88ef02ee 0x32c2ec810d026d 0x20dc53c8a5a89bb) (w 0xd9c52d454390ee 0x21dc21383fd0c0e 0x3ec40288450a86 0x2e409980f301fa)))) (q (q (q (w 0x21dc0ae80010f3a 0x19d4009840307e2 0x16d41c882b30832 0xff6115817902ee) (w 0x187a2a1c15313f5 0x150c6988149110a 0xc3450745438c7e 0x189c0de89248aff)) (q (w 0x54c3248d290292 0x15fc43b85b512fe 0xc4c18684030a86 0x105415984190786) (w 0x5dc1fe83e30722 0xd0438f417982f2 0x318c0bc43fd8e02 0x150e2a8850682f3))) (q (q (w 0x334a0bcc42d02f1 0x53c05c813301e6 0x100c1f88c63085a 0x5dc1c882b30832) (w 0x258c32745b182f2 0x1b7447785b107c6 0x5dc0bc83c30806 0x15fc69745b790ee)) (q (w 0x19c643b870b0806 0x15a40af8cdb1965 0xbc4264822b0ce2 0x21dc38587250e6a) (w 0x16dc2d88c630786 0xe440bc8419082a 0x604414415f82ee 0x358c32e8703048e))))) (q (q (q (q (w 0x278451041778d9e 0x2d520bcc8770026 0x16c643c83bb0196 0x16de40a8cf10dad) (w 0x93a338c2c711e9 0xf923cac801028a 0x273c66743e590ee 0x21dc5eb843a8f3f)) (q (w 0x20a64e3863e902b 0x21dc11581771965 0x204424e824e82ef 0x1844c685d89067) (w 0x2af4421836702c6 0x2cb441980cb0776 0x145c43c881b073e 0x2bf4332484390ee))) (q (q (w 0x4c3cb8a2f0cd2 0x1b5a422c8771202 0x33b44228657093a 0x20cc6598abd02aa) (w 0x210c3c8836702f2 0x145c40d822b104a 0x5de43b887902ee 0x198438f81e1145d)) (q (w 0x21dc11581770da6 0x145c43c8abc82ef 0x1b4c0a2866082f3 0x5e43ca8d2083c3) (w 0x8ac41281770276 0x19720bbc9011036 0x5da421c70112b2 0x20a20bbc9e30806)))) (q (q (q (w 0x294c1628a4310a6 0x21dc20984030d9e 0x215627f8810908b 0xefc16284ff195d) (w 0x104420188550196 0x5e43cf48f58826 0x100c66e88f50276 0x10445b183671036)) (q (w 0x4c48088450826 0x2d7440a417990ee 0x294c1628a430f3f 0x8ac412840302f2) (w 0x5dc20989e31036 0x2cc075417782be 0x10b40bb40b38142 0x12ac2678a3282ef))) (q (q (w 0xc441c1841682f3 0x347218dc31b0892 0xac44f94845848e 0x244e0ea850891eb) (w 0x5de216898502ed 0xefa19acc430669 0x116e06585af08b6 0x201c22b8ba9077d)) (q (w 0x15643f2845b03aa 0x8ac22dc8790a36 0x1b5a0bbc15f02ee 0x1e6a492c5bf0b86) (w 0x5da1dac3b50412 0x11842d84177885a 0x21542d545b1876e 0x4c41d8cf711d2)))))) (q (q (q (q (q (w 0xefc05c88d910ee 0x75428484610bba 0xe2c20b830d0626 0x209420185170b62) (w 0x20ec000822b100a 0x278c43b85af10f2 0x60451f45ab82ee 0x16ae47a85aa91b3)) (q (w 0x16ac13284e51559 0x1c222d5c15f02ee 0x2e443049638b76 0x20cc66e49c19366) (w 0x270409d8157102a 0x42d883671086 0x209400984031076 0x16ac2c3822b100a))) (q (q (w 0x5dc2d7887913c6 0x44c07545b190ee 0x2e4521813305c2 0x294c209815310c2) (w 0x20562dd887285c3 0x16c42c382e102ed 0x20ea170c5ab02be 0xb842d5c00113c6)) (q (w 0x2d6a170c87702ee 0xb1425383bf0042 0xb822d8c4d50892 0xada421c15f0636) (w 0x210c20984110b62 0x20ea2d8c2e102be 0xb842d8800112ee 0xb86216887702ee)))) (q (q (q (w 0xe2c1db83b50779 0xc4423f8457056e 0x156429f82631446 0x5dc170851b0fca) (w 0x312a0bbc15f0456 0x21ac36742e1841a 0x206c3ca843a876b 0x2fec31f45b190ee)) (q (w 0x1d4c3cf48438d9e 0x21ae0a286648f3f 0x10ec1da84230dae 0xed421d487390ee) (w 0x2c3433149c190ee 0x1db436b49c78daa 0x31c40798cfa8edb 0x21dc1788d290276))) (q (q (w 0x21cc2d889c1138e 0x16dc1e180130806 0xe4447a83f113c6 0x57c18d857302ee) (w 0x1b4c53386608b63 0x5dc1e184030b62 0x20a436745b190ee 0x10ec3a987830846)) (q (w 0x2042414c8770786 0x1f1e43b87c712fe 0x100c26e8be51401 0x1f1c16e85b710ee) (w 0x1d4c2db83c30806 0x5dc00984031052 0x16c420989e30b6e 0x104c3cf857302be))))) (q (q (q (q (w 0x100c4f185b70b62 0xb76216817702be 0x1376132815310c1 0xfc42d8c01713c5) (w 0x16de0bb839111ea 0x4cc1bb8aeb187d 0x4ec05c85af1366 0x20ec43b822b0876)) (q (w 0x23d41f885b7085a 0x5dc1c883c30806 0x54c29384dc8b6f 0x10b416e815f0b6e) (w 0x16dc0af84130ea6 0x99443042dd82ee 0xe442bf841689bb 0x1e0a293c17705ba))) (q (q (w 0x10dc1da857f8682 0x149c43b89250876 0x5dc16e83e30786 0xe445b882630806) (w 0x57c16e851b02ee 0xb741ef815f14a6 0xabc20a415f82ee 0x16a465a4177855a)) (q (w 0x57e1cf822b02be 0x20343a085bd0db9 0x1b2448a86c285bb 0x2c2a21bc6bb0d82) (w 0x11845a8443b84de 0x1fbc6104527876e 0x15ea2dbc39f0196 0x210a2bdc4a50b66)))) (q (q (q (w 0x21dc13c479f90a6 0x1b3c5e9861884f3 0x1b04679869a8f8f 0x217a406c6c70d76) (w 0x33446f48298f16 0x404007484382e2 0x1d9440f804110a7 0x26ce69d86d492ff)) (q (w 0x214607f842d10a1 0x24524e0c5b50e15 0x1b0c3c283671a92 0x100c35d86c10d92) (w 0x24bc2c3897e938f 0x96c4f8497f9086 0x271c2d785270a0a 0x149e0af84191a6a))) (q (q (w 0xfc24d9c2dd1365 0x149c1c889cf90a2 0x106469a89c70566 0x3372293c42d02be) (w 0x236c46949f390aa 0x27cc621814b1403 0x214428b879f1366 0x273c3fd82dd1202)) (q (w 0x266c1bb897f085a 0x271c159852711ee 0x19cc20c815f0806 0x8145d542dd9a6a) (w 0x1e7e23085ae8a4f 0x24c42b348f7876e 0xf0c47785dd0206 0x404594493190ee))))))))) (q (q (q (q (q (q (q (q (w 0xc4c1f184031262 0x3241e049319516 0x10dc47b8931059e 0x34d420c82dd0886) (w 0x100c4c648f782be 0x141411e893190ee 0x10dc33988f706ce 0x10b40af8d350886)) (q (w 0x57c221843704b6 0x172a21bc4191a6a 0x1b0c65985cb836a 0x1aec36086c90d6a) (w 0x4ec59f48f790ee 0x5443cb8cfc92ff 0x214a4c6c0ff1166 0x263447b48538206))) (q (q (w 0x266e47b825b0806 0x217a4d9c8531051 0xef41b385031262 0x210c2388cad0042) (w 0x14ac4d988f7059e 0x23dc4cd85ad002e 0x2636201898c9263 0xeac1d8854308d1)) (q (w 0x96c4c643ab8b5a 0x10dc47b89310756 0x19cc20c815f05ba 0x22c434642dd9a6a) (w 0x1b4c38e871f094a 0x34d416e87010e4a 0xeae2168d1885bb 0x2ab20aec15d044d)))) (q (q (q (w 0x324c35d83411216 0xeac36086c90d86 0x10640af82dd0806 0x3fc3dc42dd9a6a) (w 0xb7663182dc8763 0x352a21bc3971959 0x13fc3614543899e 0x1eac138880c8f73)) (q (w 0x19540a28d6091ef 0x12443dc490b90ee 0x100c32a81451216 0x242e28d87ab0d6a) (w 0x294c498ca8b1561 0x146c485898d8826 0x1aec35f82dd11ee 0x269440648f782be))) (q (q (w 0x1b1c2dd869b0d7e 0x115429f480d82be 0x23c4466453f8ab2 0x146c2d7853f0786) (w 0x2634216815f05ba 0xb7447b880d0a36 0xc6e18d82dc8a7f 0x14fe21689850a7d)) (q (w 0x188a406c9e10da9 0x203436948cd8f46 0x23de43b8cd4901b 0x21dc4808d5f1041) (w 0x100c4f08a849043 0x514331490b9036 0x242e40d890b13c2 0x198438f83411919))))) (q (q (q (q (w 0x21dc40d84031216 0x2152406c81b101a 0x100c410880d0f2a 0x21dc4e647959a6a) (w 0x198c0a286d4901b 0xc6c3fd87949043 0x22cc0a8889e8637 0x97c20180ff10a2)) (q (w 0xc6c43b82dd1036 0x4ec68447958a7e 0xc6c29f825f0f2a 0x190a18dc42d05ba) (w 0x25023cac6470ade 0x218409d88771076 0x21564f182590806 0xb3c52d82cb13fd))) (q (q (w 0x774007818d0906 0x1e743f1829312c2 0x9644f1885502ae 0x23d416e853f0636) (w 0x10b429f831b0756 0xc6e1c884368597 0x146c1d5c25d16e1 0xb74165853f0636)) (q (w 0x92c1c583aa8637 0x146c29f831b07c6 0xc6e21682dd0596 0x2dc41c5842d0495) (w 0x96466383111516 0xb2c28d853f0636 0x146c498424b85ba 0xb2c1258a530826)))) (q (q (q (w 0x278c3dc424b85ba 0x1ad40a286bb0806 0xb2e0af8655085a 0x10f416284011491) (w 0xd0436386b50b7a 0x292427f431b90ee 0x278c361831b07c2 0x1aec1658a53085a)) (q (w 0x92c16e815f0806 0xb2c42185b68597 0x118450b42cb8496 0xb2c002800917a2) (w 0x2614216824b0b5e 0x16ac12542cb885a 0xb2e21688770596 0xb2c201896f08b5))) (q (q (w 0x19540a287ab05ba 0x263443b815f0d6a 0x10b416e82cb0a36 0x177412e8cf48637) (w 0x33e41bb8b931086 0x16fc56e43ab8a36 0xeac18d8ccd0d86 0x57c16e824b0596)) (q (w 0xc74376424b90ee 0x1b3413685bd19e6 0x3447e87cb0546 0xa9c15280070016) (w 0x3744a542cb8df2 0x31f43fc841707e2 0x10b415682af0556 0x141c2c1851b0596)))))) (q (q (q (q (q (w 0x1ba437086b902ee 0x57c12582a7054a 0x14c429a873c82bf 0x1abc29686b082ef) (w 0x132439a424b82ee 0x21dc21f42cb8e16 0xc6e43b876e85bb 0x10e21d5c87707fd)) (q (w 0x21dc1d343f190ee 0xc7e43b831e874f 0xc8a190c8770641 0x21dc481432390ee) (w 0x100643b88f287ff 0x272a21bc877183d 0x21dc52a443990ee 0x10fe43b8aaa887b))) (q (q (w 0x286a22dc8771371 0x21dc57b453f90ee 0x10a643b84288b07 0x32ca2d5c87714cd) (w 0x21dc67d45b790ee 0x1eae43b8a068edf 0x27923dcc87717fd 0x21dc595485590ee)) (q (w 0x22e43b808a913f 0x23a459c877121d 0x21dc02c408f90ee 0x23ce43b893680b3) (w 0x2c6a481c8771299 0x21dc000490b90ee 0x243e43b89da8003 0x2bf2498c8771735)))) (q (q (q (w 0x21dc3ab493790ee 0x1cdc666873e8eaf 0x25d243bc5bf0b6a 0xc40134941854e) (w 0xa3c12a81d4804f 0xbc420689a28063 0x16642cb81a89297 0x25be12c8a9e929b)) (q (w 0x339a11cc01b0471 0x8845d849759572 0xd0c5528d14931b 0x53c33381550c52) (w 0x4ec4ba87070b2a 0x26c01d85e69337 0x1e444d9c1370266 0xf8c21685170172))) (q (q (w 0x5de4cd817719ce 0x266e2d285950501 0x236c390849d0ccd 0x4dc06480c30bce) (w 0x2cfc36c49b9885a 0x26e40bb864b02b2 0x25d43838ce70d2a 0x26e40968b9e9373)) (q (w 0x26e602d89750b4a 0x1d3e2d285950e9d 0x2a944ba84ff0e0d 0x272e2048bd2938f) (w 0x1cfc44286290e42 0x199c4ba87070b2a 0x338436249cd938e 0x6bc0c68695179e))))) (q (q (q (q (w 0x26141328731155a 0x16944e38667139a 0x10b44ba870703ca 0x2e7a4bac9b919ce) (w 0x25d436c85a5167e 0x199a4bac1770c96 0x52409f8629110a 0x192c4ba814b0db2)) (q (w 0x29c4673417782ee 0x5de0bb873709a2 0x87c14081470c95 0x1abc2d28595040a) (w 0x6aa4bac1bb02ee 0x8040b68695025a 0x168c2d281bb12ea 0x4b631481770d5e))) (q (q (w 0x26144bac44b08e1 0x26e626c8171059a 0x1b624e3cbab173d 0x1abc2ca808f036a) (w 0x10b41dd49cd82ee 0x309410f8d0a939f 0xc1427049db8362 0x2602182c3471a2a)) (q (w 0x5aa066c42b019a 0x2eac2f182110426 0x19e4379872b060a 0x165404786d90b46) (w 0x34520b5c1770d5e 0x2e7a182c33d080e 0x165436c8981811e 0x27960bb86af0b4a)))) (q (q (q (w 0x192a4f9c33b05b9 0x5dc357814b016e 0x236c6c84a0793ca 0x18a41a08707085e) (w 0x165420082dd1a52 0x30406385e7140e 0x2dc0658715184a 0x159a505c1770d5e)) (q (w 0x3f40a8804915e2 0x2a941ff4a178362 0x309450389e50cce 0x1abc06580b70e2a) (w 0x66448843ff82ee 0x11ec19d8a030666 0x16541ff8a1705ba 0x30406385e7140e))) (q (q (w 0x1cdc05b8715184a 0x1abc06581b11416 0x165416e433382ee 0x2466268891887ff) (w 0x2442503c4b914d1 0x14842484a0b8972 0x1abc4ed8714942f 0x31024edc3c302ee)) (q (w 0x34d44ed4a1b881e 0x6c44f98a0a93b7 0x282e4ed85951a6a 0x276c2ca89f3141d) (w 0x28be4ed83fe9443 0x280c0a885830ccd 0xeec4d982c9145e 0x6c42168517077e))))))) (q (q (q (q (q (q (w 0x276c19989e51442 0x4ca505ca0b0e7e 0xb72510c0ff02a2 0x276e4ed85951406) (w 0x112a501c42f13d5 0x280c54889db1386 0x11ec2688a0b0dea 0x2fda4e1cd350362)) (q (w 0x10ac52849db895e 0x9fa517c7151417 0x76c636814f1056 0x1cdc4e689e50b2a) (w 0xccc0fe86951386 0x179a13fc1770d5e 0x5c413f80b1049a 0x3094217821f0402))) (q (q (w 0x28bc19981770d5e 0x1cdc19984010786 0x24da058c9c30c52 0x4b2126c5a30b4a) (w 0x93439e80b10666 0x270c39b8629069a 0x34a2058c9e50d2a 0x4b62e685e9080a)) (q (w 0x364c39884a50e7d 0x192c00b892b00c6 0x1bcc395812d0426 0x1cdc4f285950cf2) (w 0x5ec22740639386 0x1c8403184df025b 0x7f40b881cd0bce 0x19e410281df0402)))) (q (q (q (w 0x273419985a30b2a 0xd2c19d80b10d2a 0xd0438384d9068e 0x1abc4e1873707fe) (w 0x1a544f28bab02ee 0xb2031c9c30e6e 0x169453187310302 0xccc0bb86af0b46)) (q (w 0x149c3628695139a 0x20ac4e187370d2a 0x18c36282490e7e 0x1654694840313ca) (w 0x1cdc4f285950876 0x266a016c6951386 0x297c3a9864b042e 0x10ac1648a0b0896))) (q (q (w 0xcec1a08707146e 0xb429d82dd0362 0xccc4f285950dea 0x1a544e18737139a) (w 0xd045058706805b 0x169429d89370362 0xccc34a89e50b46 0xb41e189c30e6e)) (q (w 0xf541e8816a80c7 0xeec4d981550c96 0x2c4199842d0a2e 0xb434a89cd0786) (w 0x31c20b5c9c30e6e 0x87c0aa89fd134e 0x5ac38a8c25002e 0xccc0bb86af0dea))))) (q (q (q (q (w 0x18c39e802d0162 0x3ec56485e6805b 0x18a400b87dd1846 0x5140a6864b0cce) (w 0x2794199802d0296 0x3372016c1770d5e 0xb466e4063898e 0x70c4a882ec8163)) (q (w 0x18e2df806282d7 0x5de0758749010d 0x337203cc0790241 0x9fe383817b899a) (w 0x3242199c107160d 0x3f408d434b861e 0x164c44543d18092 0x9bc45943d58b42))) (q (q (w 0x113e0ab813287ff 0x1cf226fc4c707fd 0x2dea314c5bb10ee 0x33a2325c0f301fe) (w 0x2b0406586d1016e 0x1ecc4a186d90da6 0x30406386d117ba 0x1a0a333c0ab0196)) (q (w 0xf2c69446798116 0x234379c6390d8b 0x1bd6205859903fa 0x199c37a81cf04d1) (w 0x1b4c07f865701e6 0x50c57a861884d3 0x27d455346f58276 0x1ea40728b870e43)))) (q (q (q (w 0x41436682690da2 0x3fc32b86f5020e 0x9a62cc867917ba 0x24a37ac4010dad) (w 0x2f1c18f4093839a 0x1cc606087fa8e57 0x28fa39ec36d12e1 0x19e239fc17f0886)) (q (w 0x19e63fd85af0b32 0x18e40558cc90da5 0x2f7447086d9016e 0x4c35a87fb018e) (w 0x20ae1e585188fbb 0x1e1233cc4d90cf1 0xdb46c986dd0812 0x1ecc33386d50da6))) (q (q (w 0x1fec0638bdd0e62 0x19e436780130d6a 0x34ac221891e90ef 0x5fc36a85a70b42) (w 0x1b640e786790d9e 0x1fec33387dd10ee 0x4c35a839f0e62 0x271436e46678da6)) (q (w 0x18e40b183cb181e 0x1a40e681fd011a 0x4ec3f8806d00d6 0x1ad436681330272) (w 0x22c36986670026 0xc643fd85990d06 0x2f8c16689748cf3 0x136433c8bdd04d2)))))) (q (q (q (q (q (w 0x1fec27a80130d6a 0x4c32586b484d3 0x226431c42cd8da6 0x1ad45108c230c32) (w 0x4cc09d86cf0026 0x16643fd86830116 0x4ec379464b8cce 0x1a0c04586670266)) (q (w 0x195c20585990ff6 0x5543e346798da6 0x192c32b840b0cf2 0x9a416681330276) (w 0x1a0c04586d30cce 0x2852134c7fb0b32 0x1ad43fd88df17c6 0x9a436c86670026))) (q (q (w 0xb3637a861884d3 0xcdc19884d705cd 0x10b4390820085cf 0xa0a198c0c9020a) (w 0x1eca325c42d0f52 0x1fea333c0c90186 0x19e613486d10196 0xc6436984090f8d)) (q (w 0x2a9c09c8c3317ca 0x1fec22681cf0402 0x39421685990dba 0x9a4368864b0276) (w 0x1bce33c80130d6a 0x2f9418c8d930ff9 0x2a9c09c8c33173a 0x1b3422681cf0402)))) (q (q (q (w 0x1b4432580e5085a 0x19e400986b504d2 0x1fea33cc7fb0de6 0x9a4368867905fa) (w 0x19e62b58cdc84d3 0x1dfa379c8531b35 0x28cc0d78b9f1ade 0x166448885d317d6)) (q (w 0x148449286cd0b5a 0x1ad440d88ef0b16 0x1c8600b82228deb 0x1b345f587319936) (w 0x206c47789251222 0xd3c37a86d48f53 0x206c2c589110a42 0x1bd649286cd11de))) (q (q (w 0xd9c1b683bd0da1 0xbbc237843d03ee 0x326c37a857d0da6 0xb6c3a48a3305ca) (w 0x16b43d4891117d6 0x206c49286d90d9a 0x288c477858f0806 0x24920fbc81b11de)) (q (w 0x23d2172c81b1222 0xb945f585cf01fe 0x163c49286cd03ee 0x24920fbc81b11de) (w 0x170c40d81f715e2 0x7dc25c892483ef 0x66c04341f791de 0xc2417d42e5832a))))) (q (q (q (q (w 0x10f60cf8080877b 0x7de49281f713c5 0x11be23d84d10e35 0x173e31c80ad0d39) (w 0x354237acaf910e1 0x1c6c4c347a984be 0x1d2c34447c788f6 0x1b3c2f9861f1a02)) (q (w 0x134438d8a1703ee 0x1f76685820508f6 0x1c6c3ee834f141d 0x1f7650b847b09a2) (w 0x337240dc1071b25 0x7dc68a485383ee 0x12ac3ad8bea90e3 0x222e3fd8b9e90ef))) (q (q (w 0x226600280c714fd 0x11624c83070089 0x2a7a459c0131261 0xb6c23448ef892a) (w 0x150436742db930e 0xa063c3828088d3 0x28f22a0cd6719b9 0x5fc64847878b5a)) (q (w 0x1384251868b0352 0xbbc1a284c503ee 0x13ba0d4c2f10e22 0x2e7a48fc35709a6) (w 0x249613b81f70e96 0xa5410d813f0c81 0x79c1d981c30cbe 0x17c21d9c13b0022)))) (q (q (q (w 0x1e92495c3b30276 0x5c56488db16f2 0x24de0a286d09263 0x24c432049439256) (w 0x1b441d989518296 0x250c32f43b39256 0x26040f343b38766 0x1c642d986bd0026)) (q (w 0xecc389813b091a 0x24dc1d9c13b0be2 0x12344a8865e891b 0xece1d980110da2) (w 0x5c09d895f1a0d 0x226c31081430cbe 0x95c11f448d8766 0xf461181e70d7b))) (q (q (w 0x343424687a50076 0x1b440a1865f002e 0xecc44d8621029a 0x44452b448d8276) (w 0x3fc00a81e70f9a 0x123405a844f026e 0x226c368865f002e 0x188409d814d0286)) (q (w 0x5ec37f43b38766 0x1f3663881e6891b 0x97c38684090e31 0x21c244dc403023a) (w 0xd0c44d86bd0766 0x1ac01a803d0dfe 0x4d431080b50f4a 0x1f343f189310266)))))))) (q (q (q (q (q (q (q (w 0x2e7409b46bd829e 0x79c3d28b810436 0x3fc07e80fb0022 0x89210dc14f0d7a) (w 0x6c07546bd8aaa 0xa40438085021e 0x1876039861c810b 0x79a3d2c0a10235)) (q (w 0x350c38947cd9262 0x226e1d98d1490e3 0x1aaa419c83308b1 0x1562495c7110a6e) (w 0x974511445788ae 0x24c625184a50e32 0x190249bc3b31499 0x19024a1c0171376))) (q (q (w 0x1a941d98017167e 0x5443a7862092a3 0x254410d8d090c82 0x1a941d986e50e26) (w 0x250c4f1421b83ce 0x1a942d285950436 0x23ac38c421b8766 0x22c445a84030946)) (q (w 0x24ac37f834109fe 0x16bc4c2871309b2 0x339c3be83b313c6 0x88c614474f8d4a) (w 0x102c4a88d29102e 0x197c3a78017174a 0x1df42ca83b30436 0xecc44b421b84ee)))) (q (q (q (w 0x86e10d85a50b2a 0x102c38c87a90cbd 0x2e7a3a7c4030812 0x345210dc5a50436) (w 0x160431047a9869a 0x2e9437f874f17a6 0x339c2ca83b3085e 0x1d3e0f3877d0d4a)) (q (w 0x24c42c088e50c41 0x16bc38984d90dfe 0x168c2ca874f13c6 0x79c3528ce70efa) (w 0xada10dc21b0da2 0x29f423f81850f0e 0x79c26a89850dca 0x1c4422484a10a3a))) (q (q (w 0x1df43528ce70436 0x225e111855e8437 0x18840da85810da1 0x79c5cf821b036e) (w 0x1d3c11148e58b4a 0x1404248855b1526 0x2bc40c984bb0476 0x205c4f18cc317ee)) (q (w 0x1df437288e50e26 0x6bc0f386a519ce 0x158c66e421b8436 0x130c12e87190977) (w 0x674122455b8e22 0x9540fb855a848b 0xffe2b183fe8ab7 0x86c3eb82450ab5))))) (q (q (q (q (w 0x131c5cf424583ce 0x1c342df880c8ab7 0x131c3eb821b0e22 0x154c018474f8d16) (w 0x29f411d8b35193e 0x112426a81850942 0xc612281e70e9e 0x29f43c3851d1809)) (q (w 0x261426a81850942 0x131c1ff474f8892 0x1f9454982e887ff 0x203628d86e50f0f) (w 0x203449b8a930445 0x146c6a88a230622 0x1d3c38883ff0e32 0xc40fb86d1036a))) (q (q (w 0x1b940f387d70d16 0x3372018c2450436 0x15bc38642458436 0x1f5c388821b19ba) (w 0x130c01887170b72 0x305c63243ff8e22 0xecc21786ff002e 0xde23a7c7170b72)) (q (w 0xc43a743798136 0x2bfa018c3ff130a 0x2a4c3f243ff8766 0x203605d8cdc8e9f) (w 0x2a7a472c56b0e19 0x2fc412c8931831a 0x2cfa49bc1e70062 0x261440649438766)))) (q (q (q (w 0x131c4a18641002e 0x24dc368868b0b7e 0xc43eb821b0d4a 0x24dc61b8cdc926f) (w 0x1f5c10d80310b7e 0x2eaa49bc68b098e 0x2740ec49438766 0x8144a1868a92a3)) (q (w 0x107c3864937926e 0x16e401887151287 0x1a2c26387d70e2e 0x6645118a9e8b73) (w 0x2ea4bac18d12bf 0x288c54f8cdd030a 0x2ee0f382590436 0x2ec0c9803112dd))) (q (q (w 0x24dc36885b90b7e 0x1a2c26387d703ce 0x2ee3eb82448063 0x1c642d9868b098e) (w 0xc410c42458062 0x14446304031848a 0x86c3e7854a8433 0x1f3c42542458a76)) (q (w 0x16ce29d83b30da2 0x79c0c28bcf03cd 0x353422545b98896 0x24de0f3825503ce) (w 0x261e1358ad71a15 0x24324cdcaf10e2d 0x90c4cd890d841a 0x18824cdc6d10766)))))) (q (q (q (q (q (w 0x1f363e687a38f46 0x86c1d98b3d1826 0x1b44352820d0d16 0x197c2dc8be7126e) (w 0x1b4461b87191436 0x269e2dc8be7126e 0x1b441d989250c41 0x2fda492c7d7126e)) (q (w 0x112c49281c111de 0x1c4c3eb89371336 0x1c5c0f386a50062 0x1c5c4c38205134e) (w 0x16e40188713134e 0x1f5c10d848c8b73 0xcec44d448d8d16 0xecc2fc870c9137))) (q (q (w 0xd4c43b87190676 0x2ec2658711091a 0x2ee01887130d16 0x97c38c84091135) (w 0x79c38683ff0cbe 0x1c5447280bb0676 0x9165f382448177 0x28121a9c5b914f9)) (q (w 0x132c4a143ff8766 0x1a2c38a84ab0e22 0x1f3c1ff82450e2e 0x11cc05d87d70da2) (w 0x1c4c1a9847b0e2e 0x86c68140bb8062 0x81423d871708e6 0x1c4c1a98255051e)))) (q (q (q (w 0x1c4c07781e70062 0x132c66e42458062 0x2ec0df824486a7 0x203205dc0310e26) (w 0x86c05d84c1099e 0x2ee3eb80310e26 0x1c6466685bb0e2d 0x7dc01887130b6a)) (q (w 0x16c411340bb8176 0xc43898ccd196e 0x13242b78c76848b 0x28142e987a287ff) (w 0x1f3c26883b30dca 0x288c28f868b0e2e 0x1a9412e84b90bbe 0x79c05d80310e26))) (q (q (w 0x9143688c2b03ee 0xde61c58378848b 0x1b4438c83b31095 0x240a246c25b0cbe) (w 0x8143e7855d0786 0xecc12d865f091a 0x79c12287190b6a 0x1a941d681e704aa)) (q (w 0x96c2d9865e875b 0x79c40b871704aa 0x123612287190062 0x30ac12b8adf0cbd) (w 0x90c1d68511091a 0x79e122871903ce 0x54c60b89030cbd 0x16d414983b302ae))))) (q (q (q (q (w 0x79e0f382450e32 0x1f5c12285b30e31 0xeb43e6865e875b 0xeb636886a50766) (w 0x16d410d8c170a9d 0x1c5c23982450e32 0xeb638b83ad0f9e 0x205c3eb81e7173e)) (q (w 0xc440b41e78062 0x1c4c0df83ac891b 0x2e7c24681e70062 0x132c25d41e78fae) (w 0x1c642da87d70d16 0x86e388821b048a 0xc438984491981 0xc610d81e70176))) (q (q (w 0x2ee57d882d121d 0x79e00982830d35 0x86e1e283c70bd1 0x268a122c1f705b9) (w 0x2bbc09943ad8816 0xf1e3dd81f6878b 0x17b2246c77f0e5d 0x1c7a080c1010206)) (q (w 0x83435a41039582 0x14d469044bb8d8e 0x16ce58286368b63 0x2fba2dcc3c91a51) (w 0xac433846a582b6 0x8fc0a98b7e8ce3 0x1e9a38ac0ff04be 0x1e8e57d860b153a)))) (q (q (q (w 0x21da3e6c25f128d 0x133c0bcc1e902f2 0xc243e6841683d3 0x12cc2c58c91072e) (w 0x182c3d3825d030a 0x22ea184c7a315f6 0xbae07480ed05d6 0x224a305c25f13e1)) (q (w 0x1ec03c47a38312 0x1ee1e1851880f3 0x1c2a0b0c161010d 0x2afc56047a78c1a) (w 0x71c29987af06da 0x7342f381f50156 0xb722f3cb81039e 0xc242f347cf8296))) (q (q (w 0xf2c30745e7839e 0x20b6299802c901b 0x3372425c30919b9 0x124c3684893905a) (w 0xd2e183834a8927 0x34a22f3c0c70bcd 0x7d44c3489b975a 0x9bc13448bb839e)) (q (w 0x23be6918acb11cb 0x22ea481c8e519b9 0x240a45dc5e71036 0x15a4047490f83ee) (w 0x10c442b49258a7a 0x2fb2218c1f70bfa 0x20b448745fd99da 0x1c64645865e90af))))))) (q (q (q (q (q (w 0x205e40b87110da2 0x1094346485790ae 0xc2442b86950d16 0x1444218893290af) (w 0xf0c5698ac30aba 0x71446d8bad10ae 0x10c6239883f0612 0x10c442bc9250551)) (q (w 0xe417a84bf0342 0xe60c18107085e 0x13c0258c0702c5 0x10c4040404f832e) (w 0xc63c813502c6 0x96c01c4081820e 0x4d402780471036 0x60c0358107085e))) (q (q (w 0x20412a803885eb 0x13c023832505ea 0x11ac15c881b0306 0x1ac09a84d908e2) (w 0x22ec0fc81f5085e 0x179c08380b70196 0x338a01cc1cf0896 0x11e2f3810703ea)) (q (w 0x2b0c5698a751265 0x20b440b404f983a 0x7dc18488e510e6 0x52c5824081975a) (w 0x1a2c34986830682 0x13c04086890c66 0x32a40c1847311fe 0x7dc05b80cb1036)))) (q (q (q (w 0x179c45d8039008e 0x1c0201cc1cf03ea 0x240c34940479582 0x23bc560404f83ee) (w 0x1a54346868b173e 0x20b41d9843a8103 0x1e8c121830909be 0x243a040c08103ee)) (q (w 0x2044018683098e 0x2c746b340818612 0x1c4c349882d009e 0x215a027c3090102) (w 0xe40c4804f0a7a 0x32c45d80ab039e 0xe62f38107016e 0xd72027c5bf011d))) (q (q (w 0x12c01740818696 0x364328404b8006 0x7d64778d2881b3 0x15320fcc2551379) (w 0x6c404786971482 0x874604842d182e 0x5c0e781f9040a 0x35cc093841a83f3)) (q (w 0x8744c78a1285eb 0x7e612a81f905ea 0x2dfa02ccc0900b1 0x69412a823b024e) (w 0x180c0af41a583f2 0xe8c19041f98b5a 0x1b244c886be85eb 0x1745a043258d86))))) (q (w 0x189c3828201035e 0x23c4217812914f6 0x165c027856904c6 0x16dc04783c70b32) (w 0x94c21d034a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1117014766332076160),(8,117660630597718),(9,516155),(11,1826969),(19,495235863667226696191766020231),(22,16241320050),(23,53198639705774138227523718),(24,14362787926),(25,8744238626131537256495),(28,1121499123834839191),(34,8781713157805590585550),(35,7600576520709833605142),(37,6493974573458757107851),(39,106115153928239),(44,1135043458492719151),(49,549504033309048879),(60,66498631664601462463430801),(61,119304595562528),(64,8855495616205808009386),(66,4381515510643743258064598974210183),(68,106115422945456),(69,1004403330808021039),(70,12416393279),(71,106115154051119),(73,842273747041968275),(75,1094498966211584147),(83,9150512881256066572303),(88,8928800659505587011646),(89,65289927079803932852248712),(93,73148646090758643333464090),(94,999917878961709191),(102,972895730905047175),(103,963870386017198219),(108,47152350125982890085171226),(114,14429921343),(119,139104463233217),(120,122407096840672632358789126),(128,8855279414832968810608),(129,8854955130916289830934),(148,1121528263577444535),(150,4427691495237410521122),(160,55314481242003827188949024),(174,9150454357005060808861),(175,133605495595214),(176,62871263855890825760309384),(178,101167352037529),(179,626470506440747344016524673200),(180,106115221397649),(181,596745435509996935711961497740),(183,23757471843),(186,138548129783824),(187,36723858606824665919647665611294736520),(188,9335137999664885235888),(189,4722915986900672561199),(200,138554170097787),(209,138554169442397),(210,122608500039863),(211,309520977762821076142776508458),(212,291313609848359779000207097529344853155854),(216,136355683942519),(220,4722659247084745785361),(229,623992508675596551167242788890),(238,12215181455),(240,105563585986593),(241,1427417854162581457445396562946634865632149570),(243,100066296062006),(244,1139543212648005808),(250,64684615583724483593625632),(251,1572993),(252,133605629862103),(255,40380168687602660638472565512914387094),(260,102266997989527),(266,136902688039065),(268,1103448433387569177),(269,15052993573043837698114),(278,105561371533376),(279,1071985919098593450),(280,8633945489401927565418),(281,549471593488007194),(282,1053955574985613390),(284,1089993170043920519),(290,105559022501920),(293,136355683680375),(294,36574396877382818128584736),(295,1116992773615968284),(296,123617277192009961460531234),(308,12885426239),(309,136905574195384),(312,105565600006207),(313,8781668110263102259334),(316,76171477148607293730848800),(317,4722659249834531618863),(319,599225243416750193356694863919),(320,21270102383928393440998323840176488480),(321,102816552321087),(326,1080992565912625264),(340,138554572808238),(345,16913244361),(351,101167351931015),(353,136904365957321),(357,1135035762783256687),(358,8855301925679783215136),(360,1117010369157455950),(361,1085498367650832544),(365,71939646574251814684311746),(366,70374650413088),(367,131953610063935),(368,4888650045273050160951217225130016),(370,936852637080494216),(371,67103537386355034053369998),(372,9187577548526832779416),(373,547231159739103878495264227476),(374,1085473625417654417),(378,35969601818099635010002958),(379,1139543212648366288),(381,113263389532298),(382,118209782366271),(383,128656686538890),(386,576510785384718368),(388,1982587),(397,62128312754193),(398,133606502392010),(399,495439944778072078),(400,495439944778039310),(401,495439394686681102),(402,9298239979324428468256),(408,64986662715332833068671111),(409,129205167079563),(410,105563317993505),(412,118211393175694),(420,2028461339989285086507948063342609),(423,1085484072456282306),(425,4722915986902551609391),(426,954878033860771985),(432,131955422773392),(433,117112015798416),(434,131955691233424),(436,2028466291749516060052333485178886),(437,133606435258566),(439,40047820886123415834520529503980355609),(440,118207634554904),(444,121510397894811),(445,133055135768722),(446,174245177351918909838624457204208132227138),(448,4058639516323945988113),(449,1139544311555875029),(450,73753441132043929946374326),(461,71939757254715156825915562),(462,990898031632294036),(466,4353827965996922167366),(467,531473140380483606),(468,47833453879321),(469,549489738181591066),(470,50032745603101),(472,8191322745461800026247),(473,14362001441),(474,927847086824210465),(476,9150679567226556186822),(478,121509860958346),(482,67102098324117011582468150),(483,12349341825),(487,106115221422237),(488,8117288054694178070667),(489,999917328870596743),(490,5131994360520091781268433927602208),(492,2434136767347830231678982132613144),(498,614076294640081489210523516990),(502,136354006220952),(503,139101174235281),(504,50583441113120),(507,136355146326136),(509,105563586011200),(510,131955220496465),(511,486447589735653418),(512,62128312811537),(524,16913244316),(526,133606435012778),(527,4722911481653858361406),(528,47834259185689),(529,549504033309188158),(530,517963990832963654),(531,481935743771074586),(532,66526359715872),(539,563016481593212990),(540,4722915982503162921015),(541,4722875425365692899360),(542,8744693536427575722120),(543,75264524164654729448087584),(544,8929070911221920907410),(546,7121294494496553648182),(547,13282155690358707970088),(549,16242262243),(550,968376736571383955),(551,999905230484349078),(552,118761685827734),(555,1121530462869323975),(556,136351656632410),(557,65289927052778483911098447),(564,9150512907648506642489),(567,16712081603),(570,4280162589091381600311),(571,999917329071677587),(572,101167351947411),(580,999917878962176201),(582,72544182757539843632652302),(584,136905574195416),(585,7896071217903967928342),(587,864793391291850816),(589,563012083009323025),(590,508956790973792285),(592,1099011915513610422),(595,130857051955366),(596,1089989321216409735),(602,4612194984014454841361),(605,9150449853946866901047),(622,76473708544980649617105048),(623,549504033309073455),(626,139104597016753),(627,8965959893569615552647),(628,136902150979737),(633,563017031550353470),(635,132504641470609),(639,62128581632032),(650,139101174431904),(651,14497276039),(652,62128313196576),(657,133056477839526),(658,1139547061408850113),(659,833228057832972320),(660,1053944579600900150),(661,12550643851),(668,15053083661530871545910),(670,1139516821147566234),(671,68724845707293),(672,72543149811963949249708079),(673,132506923540685),(674,1135012665119735840),(676,118208238657678),(683,131957033476281),(685,7584211006),(688,12215066687),(691,56825417187140972361957516),(692,16913399937),(699,1135024766056366199),(701,4612235521361185693788),(702,130857655943345),(703,8855301930077360087073),(704,12953542801),(705,68725382848541),(707,136355885326525),(719,553993337540182041),(724,13087727702),(725,50583440990237),(728,4722915985253485469751),(729,56220658998787250755944480),(731,1523758),(732,576527278931632160),(738,14351864145614343323654),(739,66528238559257),(740,8855491099955487432747),(741,4612194984014454988847),(742,1842027226665910306),(743,7084369463005371957271),(744,80273610948654),(745,1085484072456175761),(746,999887088542490771),(747,999917878961684615),(748,118209782169742),(749,1121496924475826326),(750,124804368777350),(751,139104597450940),(752,1135039063197180016),(753,14942313105852063088706),(754,80273610948675),(756,15052993570294320398402),(757,517946396499173398),(758,1080944184179867760),(759,8929066404872709161106),(760,106115422748817),(761,9187564047073665368209),(762,702641815480746012),(764,576529477887721504),(766,594269252609562850262006759471),(767,111608014168134),(768,1116972981198831736),(770,8966117537701804040339),(771,1053922586415644778),(772,657604719695413264),(773,139100771729565),(774,62127709175822),(782,4401800401567639687514377218564239),(788,133053860028530),(805,118210050654271),(813,76473745668169972097417368),(819,968379483135492160),(822,1089988768037789724),(824,999917328266371207),(825,16913350779),(826,16912957563),(828,4722897970854976249918),(839,105563586428961),(850,65289410557456870878118033),(862,1103501218603802806),(866,576511335677034521),(889,73450914385105060206190726),(890,1116998272919207993),(903,138555109081181),(906,139101174456477),(909,15973810371),(912,122608432914614),(917,58032498107127562383130638),(920,9187482966336715882678),(926,4501523518525920698442),(927,1022411130838671439),(929,105562780868657),(930,495439944778072134),(931,62127709175878),(932,121510599205058),(933,4722659247634904252433),(934,1117024659184681049),(935,76473745663660875314561177),(936,563012083009314833),(937,977399330331181209),(938,64986662719836433367130265),(939,4722897968104921874491),(940,8781623074816718921863),(941,130857723322563),(942,55313890820063541456216090),(943,626472924403076050965243756749),(944,118211392749710),(945,977399330868158606),(946,1094478076094898346),(947,4169256928722756689952),(948,131951865233501),(949,999887088743768206),(950,8855301932278463569979),(951,414381198463688730),(952,1094505567106941094),(953,12483256427),(954,873801142450143366),(955,68725584363552),(956,14161502355),(957,136351656632407),(958,136353804632183),(959,481917598943272974),(960,12482781247),(961,1080969473886650401),(962,4612167954171159003215),(963,5132066197616877846160935923237048),(964,977381183086575648),(965,8965991420966902775942),(966,4243165518152532975642),(967,34156212980577554080808998),(968,118761685926041),(969,16980541611),(970,128653062004760),(971,131955220938833),(972,1121523864993988761),(973,1139547611231568050),(974,118210453250190),(975,15235530951),(976,67103352950434546278785162),(977,129205234262155),(978,66496823744058005826723980),(979,9298086822850157166606),(980,576522880884670481),(981,576525630670594095),(982,12953518225),(983,80273610948698),(984,1134987379708313724),(985,864771402066083904),(986,837749804301860922),(987,837755852756664378),(988,62266763836405537397276734),(989,12953518240),(990,118211460325578),(991,1080966173405634672),(992,139102986444960),(993,4722911483302723117112),(994,1135043459901522039),(995,75264524673635164620439752),(996,963875885588340800),(997,819735405792378934),(998,139100771664029),(999,576509136184287257),(1000,292766964349526048),(1001,1117010367546597430),(1002,999912927468404875),(1003,117659958689855),(1004,113810192121995),(1005,118210050654355),(1006,9335174030109896605774),(1007,14315123807345938333762),(1008,1117010367815278650),(1009,999901932352118931),(1010,1139547611231617208),(1011,8191327264456335310998),(1012,106115422945458),(1013,1139516821147631770),(1014,8855364976073895190575),(1015,8966085996559346000006),(1016,864771402401169472),(1017,562999985160208413),(1018,102814740168794),(1019,968376736503939206),(1020,122060220686486),(1021,12886392895),(1022,549707644280561925062374015110),(1023,1117025761380720704),(1024,1116998272918937664),(1025,1089988770453708864),(1026,1818735),(1027,1139547611231699122),(1028,133606502391978),(1029,563012081935835168),(1030,684626314170916880),(1031,102264782938136),(1032,1117024661198004336),(1033,1139547611231748312),(1034,1117021362931638315),(1036,9335137991416534663313),(1037,16980074635),(1038,136351656714294),(1039,1094478076094898330),(1040,1053947876390813729),(1041,139104395731104),(1042,15704998011),(1043,1134992872366907451),(1044,8965991420965225054342),(1045,508954591950536729),(1046,16241320023),(1047,927847083804196911),(1048,113262583472192),(1049,74962256073003291491557408),(1050,14832328853),(1051,927821796849270862),(1052,1094505567107219622),(1053,16644964481),(1054,1085498366644265136),(1055,16108044399),(1056,139104597401793),(1057,1094492919501873287),(1058,4722659249284775673885),(1059,102266796204086),(1060,999913480378237063),(1061,1089941486487584830),(1062,563014831990071358),(1063,517946946456313882),(1064,118210050629785),(1065,864758206584176702),(1066,4722915986902551748670),(1068,999887088743792787),(1069,1085498367919333575),(1070,33249407921889691792883726),(1071,12550815898),(1072,9150454358654328242328),(1073,6530642832140206915598),(1074,55616491349509745386061958),(1075,71939277558301695017074823),(1076,7711315545692685828144),(1077,1080949679992610849),(1078,589327770314104860232867307542),(1079,6530723898583773806624),(1080,8855401038956714442784),(1082,118761685926095),(1083,76473450493254741261877436),(1084,1094496769738989715),(1085,113810192121991),(1086,1071985919098314891),(1087,72846562344923268971364496),(1088,481918149437308975),(1089,74960263297668294092652576),(1090,12953297041),(1091,1116994972370542650),(1092,132506990485670),(1093,12886392878),(1094,999887088743792779),(1095,38689795687281930933903407),(1096,1117024663345430617),(1097,8928800659505318387774),(1098,132506990543049),(1099,9187523502581048852632),(1100,1089973376687325319),(1101,1134992876594987040),(1102,35666521691354353029759001),(1103,549504033107746878),(1104,1139544860908855483),(1105,8744553898448700424272),(1106,74962256325243359974776982),(1107,131951059542065),(1108,1080943079768596527),(1109,999917327125766304),(1110,1089973374069727248),(1111,1053944577587634200),(1112,508966136822898735),(1113,62266542475474453322645563),(1114,563012083009585200),(1115,7084252354570109820987),(1116,999917328870465671),(1118,999917328870744214),(1119,606627495841284146276619214903),(1120,873798944232194186),(1121,1022417731935420554),(1122,7084387452663326171179),(1123,9298280542513307254996),(1124,134156727574675),(1125,136903694032953),(1126,43525794023552192283533344),(1127,6493974576207536177288),(1128,927827295346475041),(1129,684627416971264024),(1130,601702334265841999153923293240),(1131,515043508537341656271311437958),(1132,3948044634570407501871),(1133,122056327962763),(1134,8117436675131752743052),(1135,1094477526070509718),(1136,1094477526070542490),(1137,106115422830746),(1138,12885418031),(1139,12953550993),(1140,85772108693537),(1141,1139547611231781084),(1142,118211392749707),(1143,963875883574829119),(1144,16980123793),(1145,495439394686246926),(1146,14832705692),(1147,549505682912428094),(1148,132506990485649),(1149,2810217878390610458066540088819204722218237977),(1150,1094498968359362743),(1152,131957100494959),(1154,130855911104678),(1155,134156727967954),(1156,16980541660),(1157,39881018436209064592321533520886038590),(1158,4464404833902378016800),(1159,864758206584176687),(1160,136905372827856),(1161,9003105606937009897618),(1162,4612194984015730270287),(1163,62871485144761566481203340),(1164,136905372598448),(1165,102264246067216),(1166,869298094524833945),(1167,1085497266461343889),(1168,136353804116058),(1169,481935193277063238),(1171,118211594543254),(1172,576509136184401952),(1173,1053959972763656298),(1174,1135039057962598493),(1175,1099011914909311159),(1176,1089974476467519665),(1177,1135024764043100249),(1178,15772401871),(1180,109413756493959),(1181,8154420235271450837128),(1182,6715263404610951700495),(1183,1134992875588280352),(1184,16376553667),(1186,1139547611231387825),(1188,139101174431901),(1189,4612167953620597694493),(1190,580990743364321294),(1191,927820694115704847),(1192,133055068422323),(1193,999912927065718923),(1194,292768064666533913),(1195,562985691509096473),(1196,50033282474013),(1197,1134990678645514273),(1198,122056126611489),(1199,76473745415953549154984106),(1200,999902483919929483),(1201,136353267327054),(1202,837753103238774817),(1203,131957099815024),(1204,8191327234217752035463),(1205,102816753827903),(1206,1089993170111619273),(1207,9335142478522279706794),(1208,549489738181656650),(1209,531473140380483654),(1210,9335174000970892230833),(1211,16175161566),(1212,132506923581627),(1213,1071984268556034183),(1214,12214550591),(1215,5940360534230187761689),(1216,106115154051134),(1217,563017029738184778),(1218,1925342),(1220,124258706972807),(1221,9150666055322189250694),(1222,16711688345),(1225,138548129538064),(1226,1139540454338682926),(1227,864770297587572761),(1228,128655075270710),(1230,138554572234864),(1231,73451025250231382111993990),(1232,1117024663345487984),(1233,414381198463688733),(1234,12482764855),(1236,1080949682677350433),(1237,9335174018564219273410),(1238,15906332826),(1239,869297544366366874),(1240,1085498367919128681),(1242,67102983740807103183405190),(1243,544971293200973849),(1244,1089993169507377287),(1247,1949903),(1248,138552290582606),(1251,508942496181977120),(1252,549489738181656602),(1253,4722929482856147451921),(1255,118761685926038),(1256,1085498366912733360),(1257,7896026202252887867535),(1258,1022435325195247754),(1259,1139543212648169673),(1260,562985691509030944),(1261,136905372819632),(1262,508957339655839761),(1263,133605831123122),(1264,4722897966455654572094),(1265,1974494),(1267,1053963823269675215),(1268,1085497268139327633),(1269,1818831),(1270,8670987650219026014347),(1271,563016481593065532),(1273,114907555758112),(1274,1094477526137757831),(1275,596758433233548811791408177292),(1276,124806851911818),(1277,132504104468637),(1278,8191228168222102782090),(1279,1139516821147631786),(1280,67101175950878481436426264),(1281,207),(1283,1139543212849496253),(1284,3948013102774872055822),(1285,118761685901462),(1286,133603012305043),(1287,16712081616),(1288,1139540462862344379),(1290,133603213631642),(1292,1117024656970113136),(1294,16175055055),(1295,68727262109756),(1296,999901932150767761),(1297,1139547611231781052),(1298,121510599155912),(1299,100615448510510),(1300,1139544860908806301),(1301,9298212957725321977899),(1302,4612231017210057261081),(1304,7600923311626445979695),(1305,1085498367919333552),(1306,999917325514842247),(1308,106115489857681),(1309,113811735707783),(1311,481939042305957930),(1313,968386083359834265),(1314,1139541563380875451),(1315,132504104689824),(1316,864793393237540897),(1317,1117025762320244814),(1319,869298094726185114),(1321,1139532215182966941),(1324,66498742345056558871937164),(1325,999917328870269063),(1326,1085473625686147217),(1328,1085498367919390891),(1329,139103993299101),(1330,1085498367248244934),(1333,5132063721434420251048288940392598),(1335,113262180917326),(1336,1949911),(1337,7158178974346951868550),(1339,999910728445075595),(1341,1121502422705299632),(1342,130857454813366),(1343,8929061901822569136274),(1344,133053390708871),(1345,1121518367435989142),(1347,16980222109),(1348,106115221397657),(1349,1121515618656944322),(1350,121501940965408),(1351,999917878961954951),(1353,1121515617918664857),(1354,1121502421899804825),(1355,9298280542513911234761),(1356,1925335),(1357,75264192578196443431100617),(1358,139103993299131),(1359,1089974476467519658),(1360,136904834932815),(1361,842273746773524627),(1364,56524071293044243475513390),(1366,106115489988765),(1367,4501523530070524289086),(1369,6604483882421463040082),(1370,133055471313042),(1371,67103352950439494080872582),(1372,1761487),(1373,118211392790675),(1374,8191322743262978130054),(1376,517963990832963606),(1377,1080981568514555993),(1378,999899733328871571),(1379,1116941641694167065),(1380,122056059527303),(1382,1053955574717079606),(1383,139104060408001),(1385,1053959970750283865),(1386,133606435135689),(1388,999912927468429451),(1389,963872585039945786),(1392,133606502391985),(1393,106115490054301),(1394,873799495061749898),(1395,999899733328863374),(1396,103366643605651),(1398,999912927468372113),(1399,819741454247182390),(1400,16712081597),(1401,76171182140358783877128334),(1402,999899733328797831),(1404,1116992773347090489),(1405,16242262139),(1408,968374535937212561),(1409,8781618566815152193671),(1410,576508586428203033),(1412,837769594638655542),(1415,113812004118673),(1416,1094492920843780243),(1417,106664910053514),(1418,12214722614),(1419,133606435135701),(1420,355820107844632593),(1422,1925327),(1423,133055739748507),(1424,113261912383542),(1425,842273196279382070),(1426,8781708649256818393226),(1427,116010960470195),(1428,1094478076094660755),(1432,100065222320144),(1433,106115221553297),(1434,103366643761299),(1435,4612194984015260295197),(1436,4464621008333423632416),(1437,851247403742085146),(1438,545000433883217976),(1439,4169256924873861890073),(1441,2914864813214439653390),(1442,508963937799643153),(1443,864791193677455376),(1444,36876296263881447094837295),(1445,453136230334535913870138818642),(1446,3947882487389488463886),(1447,38688024583653881769361433),(1449,873796744135131270),(1450,8966135548799832473746),(1451,623978001565707162109170073632),(1452,6161743979463571816470),(1453,1071980969417162886),(1454,105563317551137),(1455,1139544310817661106),(1456,130857656139978),(1458,1116994970424639603),(1459,124259244040358),(1460,968390481809039554),(1461,1017931727178743942),(1462,8929224049003488002194),(1463,136347495669789),(1464,1139544860371943580),(1465,1094477526070378631),(1466,8191178613780848468113),(1467,8855437030921435578384),(1468,999901931882307729),(1470,130857051480199),(1471,106115489947808),(1472,100615448510550),(1473,8191178612130775646294),(1474,9335052407079487930525),(1476,292766965087731744),(1477,58639839069354975732777094),(1478,864793943195303969),(1479,13960339591),(1480,999887088743727243),(1482,9187564047075276095689),(1483,102814740168732),(1484,1071985919098724522),(1487,507950),(1488,837749804301860987),(1489,132506923581610),(1491,105565599522880),(1493,508942495779250208),(1494,16912711773),(1495,102266795933759),(1497,9298248963432396005392),(1498,1139547061408858300),(1499,414374600655503377),(1500,100061799694365),(1501,4501523518525920698394),(1502,106115489988761),(1503,1135043461848514738),(1504,12886425663),(1505,67103131485916270311710809),(1506,999901931882307726),(1508,131953878589552),(1509,999899733731573907),(1510,38690090632493787752112145),(1511,1139543759182545066),(1513,576511335140163601),(1514,121510397894802),(1516,8375371309099063795754),(1517,8191322743262038540422),(1518,864793943195304000),(1519,999917325514940563),(1520,950362337122140307),(1522,968374534997680271),(1524,968376736504135827),(1525,9335115465721481019580),(1528,1139516821147680944),(1529,292768064398032928),(1530,56825306493165181198278796),(1531,136905372827824),(1532,132506990543024),(1533,50583440990233),(1534,684615868742893592),(1536,842273747041992851),(1537,927843786075037774),(1540,16913465473),(1541,9335151509361906958493),(1542,1121502422369714342),(1544,136349643120727),(1545,117657945710681),(1546,1139547611231772829),(1547,136353804386393),(1548,136351925100664),(1549,9298212923638247186507),(1550,963883580156223566),(1552,8191029988944757440598),(1553,999899733127544985),(1555,38689795687284129957158929),(1556,1044952773643403353),(1558,6715335503443319767094),(1559,1080977172481056822),(1560,508963937866612783),(1562,1139544311153205436),(1564,113259362074705),(1565,84122774093878),(1566,65592121861922765657014416),(1567,133605830647955),(1569,83572547919905),(1570,4058765635258407272490),(1571,8892389111500119351435),(1572,1067468024477974672),(1573,4888650045273050160951217225138208),(1574,576511335945928736),(1575,102265051635847),(1576,9150454358654328373400),(1577,999899733328896147),(1578,1974479),(1579,1135020365459718225),(1580,927827294809628700),(1581,4612231017210392829981),(1582,5756041752418271633441),(1583,114912791191690),(1587,864776894657339417),(1588,1117024664956977318),(1589,9298275971834007191584),(1590,999900284628238483),(1591,1099011914909589718),(1592,999899733328871577),(1594,30409133081970023036149760904057323546),(1596,128103306305670),(1597,1121528811319943351),(1598,122060287959235),(1599,1094493471136981199),(1600,9298276039463032807607),(1601,139104395952285),(1602,1139547061408899260),(1604,563012081130143773),(1605,4612194984015327404061),(1607,102815746990234),(1608,129758144315562),(1610,8855121781696299016225),(1611,8191349782456284315798),(1612,113810192146567),(1613,136903225057464),(1614,57126467636042162480873497),(1616,1080966725309087856),(1618,76473450376141908490027165),(1619,9298239962829606625341),(1621,819743103312715800),(1624,4243142982560129671193),(1626,133603750527158),(1627,139104395731128),(1628,1139547611231748280),(1630,76473450493254742402777292),(1631,102266795712559),(1632,132506722255030),(1633,136905372745910),(1634,1139543212648317098),(1635,1139544861982597307),(1637,517963990765592601),(1638,139104932995265),(1639,1117021362663121002),(1640,128655343706227),(1643,1080992567254704207),(1644,70374918914128),(1646,576527830432464958),(1647,106115489988753),(1648,32341680539510592244146190),(1650,138555110105305),(1653,999917878961627271),(1654,1080969473349263407),(1655,128656685785135),(1658,1094478076094898315),(1660,1099011913835569335),(1664,927847086018904097),(1666,549472143847866410),(1668,8191228170421394473117),(1669,136905372663992),(1670,999887088743817363),(1671,105562780680225),(1672,1053921484755968033),(1673,8781668110263102259343),(1674,70374918848544),(1676,999905782857687197),(1677,136352328261695),(1680,576527830432464955),(1681,105563317329944),(1682,70727916408125836627738656),(1683,1053947876122378273),(1684,70374918914080),(1685,1094498968627724434),(1686,8855400976284148949024),(1689,58033752485730072190738479),(1690,1974487),(1694,1139541011677962287),(1695,1053955575388168256),(1696,292768064666468384),(1698,128656685785178),(1699,121510196510876),(1703,576525630872182843),(1704,1139547611231649980),(1706,4612194960923368480800),(1709,117655193960495),(1711,128656685883470),(1714,139104395952315),(1715,131955220668463),(1716,9150404794861318774800),(1717,5030488235405966308936566201245728),(1719,7600923328665922953231),(1723,123616354697178088592392221),(1724,14965981262),(1725,122608432103487),(1735,8966081488009433268358),(1737,139100771532939),(1738,9335043381186522202257),(1739,5111761478491907553588130760482848),(1743,1071980969215836294),(1744,130857051906230),(1751,1139544312159625399),(1755,14966014030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24cc5d68c5707e1 0x10b421787ad02a6 0xf1c09d8129196e 0x16dc10e808f0b6a) (w 0x16da094c017034a 0xd7a02cc1a500b2 0x28cc277858f13a2 0x10bc66f80590972)) (q (w 0x1621a5c1bf0b5a 0x166094834b04c6 0x16dc02c883b011d 0x270202cc129034a) (w 0xfaa094c963199a 0x9ac6858393107a 0x3154154434b89a2 0x1a24136826904ea))) (q (q (w 0x1f94498435d84ea 0x1f5c34b80e5051e 0x18cc1e183cb07ae 0x4c34082590ac2) (w 0x6fc200869287e3 0x184c09d80e5051e 0x1a0412c828302b2 0x139220dc3f10026)) (q (w 0x4c34082590432 0x8644b58bf08433 0x1a042b08633041e 0x9d413682690026) (w 0x2a346a8421983ca 0xa0c09d82190d2e 0xfc4009868104b2 0x9d40f2826d04d2)))) (q (q (q (w 0x1a54560897c8433 0x106c01880ad0432 0x1584319835d07e2 0x794136827504d2) (w 0x3cc07f80d88433 0x1a221aec0130d02 0x2b1c56043f19406 0x166404785608837)) (q (w 0x1664047443191ca 0x2774356446b91ca 0x10bc0ac8615143a 0x79c0a986531772) (w 0xfc423586a311ca 0x56457642198432 0x11ae10c898087e3 0x16fc25fc9eb0e09))) (q (q (w 0x6fc14a446b88d6 0x179e50e846a8a9b 0x23a301cc090001 0x8645cf85e70252) (w 0x802235c05908d6 0x8c46f45e78072 0x742734681804a 0x24c0c78ae889cf)) (q (w 0x177415288fc8127 0x1a4e5748689801e 0x80c50a8463187d 0x16ba049c1cf0126) (w 0x1eb60e7820308c6 0x16bc0498b730ee9 0x1eb447e82a5142a 0x31c0658d8e8eeb))))) (q (q (q (q (w 0x24c0e7885f020e 0x7ea049c5af0eea 0x97433945e78bce 0x33d43768b128eeb) (w 0x5c434447ad95f6 0x207c3d688df020a 0x1eb657d877519ea 0x1a4e0c78cf50d25)) (q (w 0x1f5e57d89f503fa 0x27d43eb87f511c1 0x1f5e3d6856f15f6 0x2bec47080c70fe9) (w 0x1a4a3d6c7ad0ade 0x1a4e57d87ad018e 0x2cf23d6c8070451 0x9743b248178792))) (q (q (w 0x10b400087ac907b 0x230c69588070eaa 0x19cc0838105107a 0x1f5c34988df142a) (w 0x2352349cafb0b26 0x17221d3c3a706ce 0x15c43124755836a 0x100c1ea47ad8c2e)) (q (w 0x1a4e349882487ab 0x7860f0856f1041 0x27fa3ebc8250c16 0x4ec3eb825916fe) (w 0x335a3ebc673104a 0x18a40fb48218632 0x20f602c81f68c53 0x141a42bc42d10f1)))) (q (q (q (w 0x33343ee48738a36 0x20e626a88388fbb 0x7da0fcc1f918dd 0x9742db41298252) (w 0x22ae21688aa90f3 0x10ea45dc0fb16e9 0x10bc4a9443b8b82 0xf460a883d08b83)) (q (w 0x1ea246ac14f1a19 0x20f404547a98b7e 0x23fe41181f68117 0x8623d0cc7d0f41) (w 0x4c5a649039412 0x229626c88a4924b 0x8623f7c0030fdd 0x9bc3c74937976e))) (q (q (w 0x250e2158ab68f1f 0x33824a3c42d1579 0x14cc33c49538026 0xb6e38d82da8cf3) (w 0x21238dc52f11ed 0x6544ba408582b6 0x258e1378d6a91ef 0x249a137c26f1b2d)) (q (w 0x7dc1f241ff83fe 0x25ae2d68a6a87cb 0x33724bac01318e9 0x10b41d845bd8b7a) (w 0x1e3e263878e8763 0x22aa4c0c4cf1979 0xb240ff43318662 0xf9613483e483ff)))))) (q (q (q (q (q (w 0x1b52455c5870a15 0x261e13e822d845a 0x181a4c7cb4f0459 0x327411649918ade) (w 0xe9a4cdc9ff0476 0x288c1fb83cd041e 0x166c2c982370326 0x1a4c4cc80ad15f6)) (q (w 0x164c4cd86730f2a 0x26642d086730fae 0x263a1d3c7950d26 0xe9c11e824304b2) (w 0x16842c987951332 0xe9e33987d70d26 0xf3608289910fe9 0x1f5c2c9856f1a49))) (q (q (w 0x182c3eb83c9119a 0x2e7c34989990ce6 0x41c1e68ac90b42 0xfdc1d38017047a) (w 0xf363398afb1446 0x64c1e68bbd0459 0xe9e0c683a70eea 0xe9c339825d0475)) (q (w 0x1bac2b886b6874f 0xe9e1d38824879b 0x2336374856f0dd9 0xadc2c683111445) (w 0x263e28d847f04ba 0x26624c8c25d0b19 0x271a4cdc693041a 0x10b44f189670b42)))) (q (q (q (w 0xe9c018899b0fae 0x55c5bf499b8d26 0x19cc41289ff04b2 0x269c11387e8934f) (w 0x14ec3498825045a 0x9644c3499b9336 0x20942d085930486 0x104c5b84987840a)) (q (w 0x32e454589871aa2 0x146c153898f1026 0x266c41283f7100e 0xc43398b5f0fae) (w 0x1f5e57d8693074e 0xb2400187630f41 0x261e5b58b6716fa 0x16da154c08f0551))) (q (q (w 0x40d2898f811e 0x56431541a58b76 0xbc42dd859711e6 0x266c0ac80a69337) (w 0x1ccc39185bb0632 0x1a5c00088ff12ee 0x602c860308d6 0x439c804f0d2d)) (q (w 0x73c4124001834a 0x6744fb404f8d26 0xd42b340a78336 0x159e02e8626834b) (w 0x180e235805d173d 0x166430181590c4d 0x3d417883aa8c07 0x2614118871f0ed2))))) (q (q (q (q (w 0x429d846b107a 0x1b0c2ba810b0b26 0x218c5cf410b8b7e 0x42c2f38bf102da) (w 0x165c000821d0c06 0xf1c2b485bf0b32 0xf1a085c001043a 0x19921e3c001043a)) (q (w 0x42c1e385bf02a6 0xf1e22e855e8217 0x2fc422ec10b131d 0x11722afc001043a) (w 0x23c2e846039036 0x2cd408581710c06 0x410e85e7031a 0x117622e82590abe))) (q (q (w 0x42e22e810b0551 0xaa616e84f31265 0x11760858c7b0001 0x157e02e81590c59) (w 0x1cd2301c9770215 0x1b242af8603124a 0x11740858059199a 0x410e829508d6)) (q (w 0x23e2da808e843b 0x42c0df816d043a 0x42c02c8976843b 0x11ae0df810a80b3) (w 0x11ac53d82431101 0x23c36480590e6a 0x71c22e810b199a 0x16dc000821d181a)))) (q (q (q (w 0x166122800188ba 0x23e38e8d330e01 0x18e2085c2090a15 0x1145304209960a) (w 0x255a022cb99095a 0x14c466e421d842e 0x18644ec862c848b 0x5c114445d8c2e)) (q (w 0x1c92235c00103fa 0x4a42da84ad9836 0x12b43d341298ad2 0x23aa256c70b0e76) (w 0x1a6a2afcd51033a 0x83439c44bb8976 0xa3a301c6ad0dae 0x1aea349c58f1146))) (q (q (w 0x1144c047a79166 0x1c2428c8738808b 0x218e4f98316907b 0x1afa440c33b141d) (w 0x56c05948a39016 0x56e25188b08167 0x1c7a459cb3f0c7d 0x102438548ff8a32)) (q (w 0x22ce45986a2924b 0x1b224abc3d70c71 0x94e413865504a6 0x1c02413c8fb0c9d) (w 0x5b45b348fb924a 0x19cc2818908924b 0x12244c0c3090fae 0x1e7c1c14489885a))))))) (q (q (q (q (q (q (w 0x26041db8489056e 0xc24339842d119a 0x1dd63ba88248913 0x81410686930459) (w 0x1ef46af834103da 0x12dc1dd89670156 0xfdc281830b061e 0x1dd46a8858d0b1e)) (q (w 0x16742d085930912 0x19cc21681c70b36 0xc243eb81cf1332 0x34240f04489904a) (w 0x1a4e46688250276 0x1a4a282c50510e9 0x19cc41281e104be 0xc44663822c83c3))) (q (q (w 0xb041fb82b7041a 0xeec1df87e50a06 0x7c40f580ab040a 0x71c466859b0b42) (w 0x20940e78999085a 0x12240af85050706 0x249418486730fae 0x1f5c244815f0a0a)) (q (w 0x2ce41fb41eb8612 0x1ec0f541f192ce 0x1f040f041eb9abe 0x259a160c6730276) (w 0x57c16089e303d6 0x29c426c8309085a 0xb060a88af483d7 0xb72244c26910a5)))) (q (q (q (w 0x132c69045058292 0x1dd658486b28d27 0x4600880010061 0x33623cfc3c30b55) (w 0x20922bfcd290afe 0xd0436747e5930a 0xd0436148538dae 0x7e4224882490eb)) (q (w 0x1f9618487e50a36 0x19d2492c44916c1 0x55407547e58fca 0x1f942af49818052) (w 0x1e6a3f2c3090cea 0x203a4c7c09b0132 0xb724cdcba70296 0x1f9460c49a78f2e))) (q (q (w 0x26ee00088609367 0x1b023f9c1c90fe5 0x198a4dec6c30986 0x1df466e49c38992) (w 0xf9611683e4938b 0x19724e3c82d1095 0x91c36749c39386 0x33bc5cf49cd8cba)) (q (w 0x137600084dc93a3 0x2776321820b0da5 0x309a08dc0910235 0xfc4a149e5868a) (w 0x1d663ac87bd066e 0x308a15fc21f057d 0x102c61c4943802e 0x27c669482dd18b2))))) (q (q (q (q (w 0x27ce0a9815918b1 0x24624fbc4f5152d 0x30fa502cbf7061e 0xf741dd4a098892) (w 0x129a509c42d06e6 0x10b41628ad50f42 0x34a2253c4d50892 0x104461a47a18296)) (q (w 0x6040d387aa942f 0x286e5fd8c66834f 0x28be31781450c71 0x28bc50d814b07f5) (w 0x16346a385069437 0x7dc2e087b88a0f 0x246436d45c184d2 0x13fc69486d707ae))) (q (q (w 0x1dc03a863907f6 0x1b3c03781551442 0x4cc09d813903ee 0x1d45f0892680eb) (w 0x14d42b585c10f66 0x4e427a82390d3a 0x27ac03a4077885a 0x13d411c8077007a)) (q (w 0x6b203ac42d0272 0x2e7c0c286d50996 0xf40078be902da 0x16c366826902fe) (w 0x4e427a80750472 0x272c3694075885a 0x1b7203bc13b03ee 0x2f9430c80771b26)))) (q (q (q (w 0x7460087b30fe2 0x176421680cb0266 0x1ecc40d86dc8b83 0x1fc4216823900ee) (w 0x17045518be50c32 0x285421681330bb2 0x1d436940778196 0x32c50a86d900ee)) (q (w 0x1de26a877080eb 0x1b7436982691099 0x7400f80768b83 0x7dc20f86d28db3) (w 0x1e1a3b8c6db04d2 0x21dc17b47878a36 0xbc43b742f7899e 0x21de2b2871a8f73))) (q (q (w 0x4c24f5c3d70851 0x292519c065016a 0xd0c2824a378012 0x25ee26c897a8a0b) (w 0x82251ec13b1475 0x7dc51d8ac90276 0x1ecc19d842f0002 0x1b4421788490002)) (q (w 0x82600087b300ce 0x1fc2520c3c90851 0x1b5a526c0010632 0x278c239833b0bfa) (w 0x40fb897b1092 0x8645cf8a4d0116 0x410487b30632 0x17f621780928413)))))) (q (q (q (q (q (w 0x26e2424c40f1915 0xf244b949b98126 0x13e0278308949b 0x25ea4dcc42f1371) (w 0x7fc2544a5188f6 0xc21589d50bae 0x2b920ffc98902e2 0xc52884a98aae)) (q (w 0x2756003897b000a 0x7dc3248ac30f9d 0xc00282090002 0xafe52881ff057e) (w 0x5c40fd85010ab9 0x82429389d51312 0x8645cf8003000a 0x29440ff8a3d0632))) (q (q (w 0xafc19d8b8e83f7 0x5c44dc889903f6 0x7fe00d886683f7 0x24d213dc24904f5) (w 0x67c2c842bf8856 0x203a0cfc2670242 0x16464d98217002e 0x26e433a84ab0639)) (q (w 0x28f462547cf8612 0x82426983190432 0x1f3c1938003000a 0x19d44d985910956) (w 0x25dc21689b90412 0x82602780050006 0x162193c47312f5 0x1f3e19d83c3147a)))) (q (q (q (w 0x444d983c900b1 0x1f3c066833b147a 0x8644478b9e80b3 0x2f242ce81f70632) (w 0xc9c0008ba70412 0x8640a08b9e819b 0x19c19b80250632 0x33451e834d1236)) (q (w 0x8245e484d703fe 0x13c02c8001174e 0x16443e1801080b3 0x2e9c1938059085a) (w 0x166c00081f71366 0x26c50a40599372 0x19e0e788fd1a56 0x33632185650c9d))) (q (q (w 0x16ba0a0c5fd0611 0x5043f2820988d6 0xc240e887d709ae 0xc9e0a080591742) (w 0x6d4217886913d9 0x2e7c25184ab1792 0x7dc18c82190932 0x19d40008ba70b3a)) (q (w 0x13c17c84d70282 0x13c1848449064e 0x19d4259804e864f 0x2d4c04b43378282) (w 0x112418e82f91742 0x13c26b83370eb6 0xc9c0a080590612 0x16ec2da823080b3))))) (q (q (q (q (w 0x359c487409783ee 0x8c6266890e8283 0x9dc47282810851 0x12bc6484281836a) (w 0xcde0b88c68864f 0x126606480c30c01 0x4c22c8c1d51155 0x1d822fec0fd00c2)) (q (w 0x1ee4399475b80d2 0x2a6401847b98d8e 0x18023e1c1e50a6e 0xeb23e7c0fd01f6) (w 0x4fc419486785e2 0xc2419c709049e 0x21a60f285371a6a 0x19342d2897f173d))) (q (q (w 0x14c436d88690e72 0x93c24e8708911f 0xc405c814f0ec2 0x21a439c84590a6e) (w 0x1d860f2813b0a62 0x102c26c8bd30e11 0x54c315824f0b5e 0x10b42ca888f02b2)) (q (w 0x14c422c85370062 0x93e3b081e50276 0x193402183391065 0x32405c84990f9e) (w 0x21a41278135026e 0x79429b8031085a 0x2c4430040438a62 0x93e036806b0932)))) (q (q (q (w 0xbc43b0c05b0c19 0xc4021824f0e12 0x14c43e187330a6e 0x14d401681e508b2) (w 0x1f3c69a88108f9f 0x1f3e0f285370062 0xc8a419c0b9089d 0x18041bb83c10572)) (q (w 0x168c03280610932 0x1c24178805b085a 0x14d40168043049e 0x1f0c39985370062) (w 0x93e29881e508b2 0x3241b881490c11 0x8458143718186 0x7765b38b6b03ba))) (q (q (w 0x1d644f38ad51449 0x57c164842d065e 0xd3c3a48c7e8593 0xb26268815f0592) (w 0x14741dd810b0ab9 0x21ca085c42d06e6 0x249a197c51b070a 0x165444d43858186)) (q (w 0x15543dd815308b3 0x754285879b0933 0x1f3c06183af0786 0xc429a802d0456) (w 0x269a1d7c1e50a6e 0x1f0e1e187598b2a 0x54c09980fb1225 0x264286488f885a)))))))) (q (q (q (q (q (q (q (w 0x4dc01d810906ee 0x1f0a286c42d0266 0x8ac447850d02b2 0xb41d788691572) (w 0x79429b80310a6a 0x143428d84988a1b 0x14d401687cf0786 0x54c02b88dc8933)) (q (w 0x2942af889b00af 0x16bc23083c106ee 0x1fe424c8a8b02be 0x10b42ca8ab9075e) (w 0xf8c1e18535005a 0x14dc01887cf07b6 0x157c22c43af83ca 0xc43e783c302be))) (q (q (w 0x14d401681e50a6e 0x17741bb83848933 0xe163b1806d00d6 0x30c2ee88db134d) (w 0x21a421685950192 0xf6c1c284990786 0x79429b80310f9e 0x1d62286c535005a)) (q (w 0x5442fe475990d2 0xf0c21687590ec7 0x1f3c1ed83850932 0xb40f285370062) (w 0x157a286c50d0a6a 0x1f3c1ed838502be 0xb40f285370062 0x2bcc43147c38a6a)))) (q (q (q (w 0x1d640a8805300ca 0x21a42ca85dd0f86 0xbfc0af84990786 0x11241ed83850a1a) (w 0xb43e782a71516 0x79429b80310a6a 0x4740ce88628f87 0x16543ac815100a6)) (q (w 0x143417f815f0786 0x2a2c24c80fb0892 0x1f3c1ed8385054e 0x79429b80310f86) (w 0x1eca08ec535005a 0xbfe3d885ed1aaa 0xddc07d811b0a1d 0x28d454582ff00a6))) (q (q (w 0x11640a88cb511b6 0x14d4016842d02be 0x1f3c1e188690456 0xebc0f285370062) (w 0x46e2d28b9f023a 0x46a17fc4d9130d 0x10b41ed82ff065e 0xb411587cf023a)) (q (w 0x79429b80310a6a 0x165408e82ff134e 0xf6c1e18869085a 0x79429b80310f9e) (w 0x47640586d28237 0x2e42197c2f10c19 0x115c1db43af82a6 0x1840ac804a876f))))) (q (q (q (q (w 0xbc420689708097 0x115e2b286910ca2 0x289c22cc10710bd 0x2f040e788e511be) (w 0x23840bf8c448933 0x86417885a7020e 0x174408288288a1b 0x1a4424c81710a1a)) (q (w 0x110c5e086950892 0x12663fd88e5054e 0x1a540e782fd00cd 0x126417ec8e51782) (w 0x61459244998ff6 0xc6413984570006 0x1a2c1b68bc10432 0x1a4222bc49911ca))) (q (q (w 0x1d6626a850d8f0a 0x1034345836d0a19 0x41442f450d8ca2 0x14342e8c3330ba2) (w 0x2f0422b817103e6 0x1034345836d0eb2 0x86447284990ca2 0x1e165138aa888af)) (q (w 0x1e143d18189045d 0x24e4139422f82e2 0x9ce10c831908e2 0x115c139822f0a19) (w 0x864345836d0eb2 0x1264328840d1782 0x1354117427391ca 0x2f9430989030d22)))) (q (q (q (w 0x8040b887f700b6 0x9cc07280cb089a 0x2db2117c8e51782 0x10b4226820108ca) (w 0x7f2139c0e50196 0x7cc2e8440d9566 0x2d2c5e088e502e2 0x110c2d28565081a)) (q (w 0x9cc345836d0896 0x239427a822f1782 0xe420d440d8932 0x2dc51386330666) (w 0x9cc345840d0156 0x8bc22588e51782 0xe63fd849909ea 0x4ec0a889cb168d))) (q (q (w 0x8642cc82710506 0x23bc3d0422f8072 0x9a42cc8985085a 0xbf2139c8e50c66) (w 0x86427a88e10e7e 0x23943488bc101fe 0x239439e868a85fb 0x184a206c21905e2)) (q (w 0x192c09d8151126e 0x1a4417e8695081a 0x3fc4a188e504e6 0x16640fa42739782) (w 0xe42b2827283eb 0x79a01cc409045e 0x16da117c283134a 0x2f4c5984273997e)))))) (q (q (q (q (q (w 0x4ec0a98159175a 0x8642ba8599045e 0x42201cc0390002 0xbf62248a0910fa) (w 0x313a206c42d17bd 0x32409b813902a6 0x54c206441b885a 0x15d42da82a888af)) (q (w 0x1aba154c0390aca 0x1a5413a88e50002 0x4d2058c0b10933 0x2874383450d82b2) (w 0x2c426384cd0e6e 0x9fc34a8309085e 0x1a5424c802d0612 0x1b420d402d8c52))) (q (q (w 0x9fe0a58bcc8163 0xb6a20dc4c509e5 0x1d224cca0f08f6 0x1b4203ac00117ba) (w 0x434144f39126 0x174626a899e8b4b 0x195a0d2c1a50269 0x7dc279462981ea)) (q (w 0x2bec000883104d2 0x192e491864689e7 0x2e7a328c0cb08b5 0x10bc31f8691899a) (w 0x304234ac5a7100a 0xb2357c3c3112e 0x1dc184470780ee 0x842e18cdd0f2a)))) (q (q (q (w 0x31c31a85370046 0x348c34a842d0c82 0x170c21c473784ee 0x348c21686410d2a) (w 0x4ec09780ff1336 0x1cdc0328277145e 0xbc45a4473d9886 0x11c403b84430c8e)) (q (w 0x1a5439e863514fe 0x10bc31f8b5d0b5a 0x266c52480050c66 0x4ec39b812f01fe) (w 0x9dc5178c4300ca 0x251413d864e80ef 0x81446781af032a 0x14dc32686350402))) (q (q (w 0x170c66e882d0a5e 0x6409d842d0c82 0x348c319869500ee 0x4bc07f899b1492) (w 0x310c032813b0e6e 0x18d200cc277145e 0x640b880778872 0x1cdc09780ff1336)) (q (w 0x28bc34a85c300ca 0x10b4320813b1886 0x227a00cc2771a46 0x4be13b8d230d2a) (w 0x1e54184825f0de5 0x28bc31e899b019a 0x11c6204876e84f7 0x29241778c150c9e))))) (q (q (q (q (w 0x28bc224806716c2 0x19344168b5d0b5a 0x4bc29b86350a5e 0x190413b801904f6) (w 0x100c2af46f3885a 0x2924238864f084e 0x4bc297864d105a 0x10b4320801904f6)) (q (w 0x18fc379864705e2 0x11c613b8b5d085e 0x11c407f852b1051 0x28bc31e812f105a) (w 0x6413d842d0c82 0x285403b412f84ee 0x10b413b8d230c82 0x224c07986950b86))) (q (q (w 0x10b432086950b86 0x9dc00c827b1a46 0x170c4494077825e 0x101c3ef44718c82) (w 0xbbc5b04407880a 0x2364323844912e2 0x3362295c6330c7e 0x101c2958369067a)) (q (w 0x3c42e285f702de 0x18ec31882bb057a 0x3dc31f86410c8a 0xc8a078c4f501f2) (w 0xcfc19e836900be 0x18c41fc83f519b2 0x9dc5ae85c30c8a 0x10bc31f842d0c82)))) (q (q (q (w 0xbc4492864680bf 0x193a07bc63f05de 0x25c420184091b2a 0x3e42e180f100be) (w 0x18cc691847101ee 0x10bc13b8b5d01e6 0x17e09d85ad085a 0x10cc3a283a112e1)) (q (w 0x11c407b805f086a 0x1a5409780771492 0x2d742d68c43145e 0x10bc31f842d0c82) (w 0x9dc00c827b1a46 0x28d420688d28033 0x9dc487405f91b6 0x3c651b83d080ef))) (q (q (w 0x3de57a8c531401 0x18f44cd8b850199 0x6413b8a2f0276 0x17c21c864081f3) (w 0x4ec07b8cab0c6a 0x6407c86950b86 0x666218277145e 0x16fc3268ccd0c91)) (q (w 0x30c432440f78b76 0xcec0d781c30c66 0x11cc63c807f00fa 0x192c4bb808081f3) (w 0xae416289170676 0xce45ac863f0a46 0xb40e485351956 0x193a040c0010c6a))))))) (q (q (q (q (q (q (w 0x109c323412f81ee 0x10453b808082df 0x41c31b81370156 0x18409a803701f2) (w 0x16d40974081946a 0x10740b7863e81f3 0x190c20580810672 0x4d402080f314ee)) (q (w 0x10651a88d300c2 0xeac17889850c8d 0x4dc07a80690c7e 0x1f6c0618637101e) (w 0x4ec317840b0082 0x10632180190c72 0x20609d87a90c1d 0x4be1bc85031141))) (q (q (w 0x29f20b7c5bf0d59 0x160450187fd0b5a 0x1fac2208005001a 0x2ed42a9844b0306) (w 0x64c12c818d051e 0x45e781850f26 0x18545e986a284f7 0x25f466580808577)) (q (w 0x20b40168cdd05be 0x2bec41f80310576 0x332c38f40818276 0x2040b780f70b7e) (w 0x3bc01680310b02 0x2ed41108403030a 0x9645bf818d051e 0x45e781931422)))) (q (q (q (w 0xf2c212871e8103 0xae466e80f70b7e 0x49c20b830d05ce 0x20418c8219024a) (w 0x20b4016827b021a 0x2bec077883f0062 0x28441cb8b7f030a 0x64c5da82210f26)) (q (w 0x45e7818d051e 0x146c628408184b2 0x9640008793031a 0xa4c47b886081ef) (w 0x314213dc2590002 0x45088d510332 0x25a43c542bd84b2 0x147c1f48417055a))) (q (q (w 0x20d411d858b11ea 0x293c5bf82210332 0x1f04148829312c2 0x20412c81570e2a) (w 0x20ec69442c5802e 0xaf45118403182e 0x4ec5f88cb70332 0x96404082c504f6)) (q (w 0x11842318026857b 0x48c2d788f50bba 0x16040938107024a 0x21cc471810d166a) (w 0x4bc15e82271aa2 0x3dc13d88e30476 0x9640008081058a 0x2062df871e804f))))) (q (q (q (q (w 0x3de32480ad0d59 0x40a092c42f07e1 0x16fc2e4410381ee 0x4be2db8815199a) (w 0x28aa04bc5bf012d 0x4be0fb812f0b6a 0xc7a13dc36d0061 0x291c0fb42bd890e)) (q (w 0x9644af8292858b 0x4bc16285691076 0xb160bf81f70002 0x2a2c28384551025) (w 0x35444a08311021a 0x2a7c538851b1446 0x20ec12c80270a7a 0x4360fb80010ad2))) (q (q (w 0xb9e09782c502fe 0x7da18fc5b50c59 0x49c4f1432391c6 0xb14097817f0646) (w 0x9540fb412f85ce 0x3e607c81f6858b 0x2532173c1bf03ed 0xb9c2b44323835e)) (q (w 0x7dc00089308673 0x20ec4a281d7128a 0xce417381f70002 0x55c44e80f885cf) (w 0x81440e85990b2a 0x29c40fb80010062 0xa4c0e38ccd09a2 0xce617381f7051e)))) (q (q (q (w 0x75404e8bd910e5 0x288c2518193021a 0x404b85970b26 0x273a086c1f71076) (w 0x25bc57487930aaa 0x75c0ec8951004e 0x419c883b021a 0x7dc1478293025e)) (q (w 0x31544e0410d85ce 0x56418f856900ba 0x4340fb82e70526 0x16642cb81ac83ab) (w 0x24144df835e83af 0x5b42688a0f140a 0x30240ac81d503ae 0x4bc0fb82930ad2))) (q (q (w 0x1b1a086c10d05ce 0x16d436441d58b76 0x7dc131856883af 0x333468281d485cf) (w 0x90c0e3859304b2 0x34140eb41d583ee 0xb1412181c70b26 0x4bc08682e703aa)) (q (w 0x75623d8c08821b 0x4a425184d309d9 0x165c2c9848f0916 0x330c0df8443012e) (w 0x7dc604812f0002 0x2efc016412983aa 0x75e287802c83ab 0x465b815d1045)))))) (q (q (q (q (q (w 0x55c411415d999a 0x98c0fb42c583ee 0xc7e538802685cf 0x13d45da433983ee) (w 0x59e0b384ee86bf 0x89a191c12f0645 0x33340008cb7058a 0x2532094c1f70252)) (q (w 0xbc404042c5825e 0x13643f6859711e6 0x337c0948627012e 0x25e2df82c503ee) (w 0x1b0a162c18d13fd 0x16fc33243698b7e 0x25e191809686f3 0x15a2191c9450059))) (q (q (w 0x7dc04b82630252 0xe86094883a812f 0xeae2b488f103ed 0x189c02e84d90e09) (w 0x4a404b83ab0b7e 0xeae07a8080812f 0x13940fb855315c5 0xb141b483ab06f2)) (q (w 0x8cc09481f7021a 0x164c1b481c914fa 0xb404b812f0002 0xb1409489450896) (w 0x29c2097c1f7021a 0xe2c5b84233812e 0xb428d879b1aa2 0xc40fb81531962)))) (q (q (q (w 0x3e419c83690466 0xa4c14782050442 0x4340fb8001025e 0x40b780970252) (w 0x7dc131812903ee 0x25e09485690742 0x276a07cc79b0059 0x43604b81f7037e)) (q (w 0x4a62168985012d 0x146c01684750101 0x25c0b788410a22 0x9c1b480010062) (w 0x4340fb85690252 0x133c0df81788103 0x7dc04b883b05ce 0x16645cf80811812))) (q (q (w 0x25e284802c8103 0x2712086c9df0059 0x6f449e41298102 0x3372097c0010d46) (w 0x20442a416f8102 0x7de04585a482f3 0x2040bd42338f92 0x146c0fc855e82f7)) (q (w 0x158c32742e78ce6 0x158c38143398c8e 0x1c843c343698e16 0x9744c8858b097a) (w 0xde62168027054e 0x73c17385010ce6 0x173a173c7d70fca 0x18e21d0c0ad0032))))) (q (q (q (q (w 0x52446943ab8032 0xfc601c86c887a3 0x10e21fac013175e 0x12bc22543f98102) (w 0x2962203c7c717ee 0xc2212c197032a 0x6c2213c01100ce 0x2045e944338892)) (q (w 0x10e604085b0886b 0x185a220c1bd129d 0xb1435d81bd00ba 0x9c61f8b5488c3) (w 0x1e742808503026a 0x44308461002e 0x25aa230c26300b6 0x48c4508d510a06))) (q (q (w 0x55c0c6823f02be 0x98c162893114e2 0x185a162c0270002 0x11c635d805d02b2) (w 0x63454f815f1539 0x11c223ac0270002 0x239c30b42c5858a 0x11c613186bb00ba)) (q (w 0x2a7c47b846109c9 0x98c162847116fe 0x14dc01842c58002 0x118604080c919ba) (w 0x20413a81bf0a81 0x121e2b3870488e3 0x18b4245c7971169 0x6bc11582c5091f)))) (q (q (q (w 0x6f431281bf090e 0x12bc3d68cdc895f 0x6f40df8d6700ba 0x12be040812f04ea) (w 0x9d46b3823519b9 0x122c38544e58102 0x139411582c50917 0x121c0d784af0e06)) (q (w 0xb1609781bd037e 0x121c0d7848b0e05 0x10c29a802d128a 0x6f402d812f058a) (w 0x1892245c1bf032a 0x2514245805d091e 0xb140218535005a 0x4bc0ca805b035e))) (q (q (w 0x10e0de81bf090e 0x4ba162c8090059 0x2b84021447188e2 0x22b421c448b8332) (w 0x122c0168a9f0c2e 0x6540c6800100ba 0x6f409781bf1ace 0x11042b2870a8873)) (q (w 0x10e4021819508ea 0x35e4056863e8883 0x2043d34475802e 0x122c22084708917) (w 0x10e621c81bf1ace 0x10c21c85350589 0x10e0cc818d025e 0x4be35184230d59))))))))) (q (q (q (q (q (q (q (q (w 0x76a122c0810489 0x142c01641db89ea 0x1106224802c8873 0x112a224c78b0059) (w 0x1404016444b89ea 0x76627a81d888e3 0xb721bdc4f506f5 0x20469442dd8102)) (q (w 0x123e28d802c8917 0x153a257c51f0059 0x2042a544e58102 0xdce1b9802c8a03) (w 0xb21bbc3770059 0x20427045038a06 0x141e0408d1489c3 0xb2284c08119b1))) (q (q (w 0x147401641cf839e 0x74e0e9802c8a17 0x9f20e8c1d10059 0x204271427d8102) (w 0x143e27a880289c7 0x231a28dc4f50ffd 0x23f4016451d89ea 0x14ae04089288a3f)) (q (w 0xb229ec8eb0059 0xe0c016454191be 0xdae1b5802c8707 0xb22a5c08113c1) (w 0x204690454f941a 0x107e040841e8acf 0x25b218ec31d0059 0x2040f1456989ea)))) (q (q (q (w 0x164e27a8a8083c7 0xb22cac6050059 0x2c5c01643b98772 0x16660408c4c8b2f) (w 0xb22d2c4f514fd 0x2041be44a18942 0x16c627a8b1e86fb 0xb22dacb290059)) (q (w 0x13d45d945bb900e 0x170e640802c8b7f 0xb22e2c4f51909 0x24bc01645cf93ea) (w 0x18163b2802c8bef 0xb2318ca230059 0x2324016464599f2 0x1a5604087aa8c97))) (q (q (w 0x353a379cd510059 0x107401647218102 0x1cde040874a883b 0x6c20dcc0810371) (w 0x13d433641b189ea 0x1cf627a8a4a8cdb 0xb2292c4f50a49 0x13d4077473f920e)) (q (w 0x9e6040827881df 0xb23a2c0811215 0x2044ba474b96be 0x8e627a82388eb3) (w 0x92a3b2c7ef0059 0x57c016424b89ea 0x1dbe421802c82bf 0xb23c2cdaf0059))))) (q (q (q (q (w 0x215c0164787996a 0x1e56414802c8f17 0xc123cdc4f51131 0x20433c43058102) (w 0x148e27a85228cf3 0xb23d0c8e10059 0x204c01647a790e6 0x1d3e3a7802c8f53)) (q (w 0x21122d9c0810b65 0x2044b147ab8102 0x1f0e41c802c8f5b 0xb23e3c0811609) (w 0x2042dc47df903e 0x13d404088928b73 0x24e049802c8fd7 0xc220fcc1f90059))) (q (q (w 0x1a24016430989ea 0x1fb650a802c8d13 0x2ad22f7c4f50bdd 0x13d457d47ef89ea) (w 0x9be040826e8fef 0xb2273c4e70059 0x157c01646818d02 0x1ff64c7802c8abf)) (q (w 0x2ea3ffc08113e1 0x2042bf40bb89ea 0x200e492802c8aff 0x1a4a403c08113c9) (w 0x2043ab46938102 0x20427a89c68eaf 0xb26164802c9013 0xb2409c08110dd)))) (q (q (q (w 0x2042fc4815942e 0x129e253802c8bf3 0xb240eca090059 0xe1401642fd85fa) (w 0x9fe040827e870b 0xb22c8c5910059 0x20414046d98db2 0x1b1604086c48503)) (q (w 0xb2085c10b0059 0x2040d3481f9426 0x14160408504834f 0x212a033c0670059) (w 0xb2414c08109ea 0x13d427945d18ba2 0xd4e040835289e7 0xb2040c0810575))) (q (q (w 0xb9c01642bb86f2 0xde627a840685cf 0x24c2016c4270059 0x35a430c440789ea) (w 0x13d63b686c2884f 0x1a3a416c14b132d 0x4dc099806901f6 0x5ba41ac42f0276)) (q (w 0x9b413448398982 0x1aca41dc16f04db 0x5ba420c6a70072 0x10b45ed48438a6a) (w 0xe5408b80a8908b 0x27e1dd809f01be 0x193a054c5130a01 0xddc04f40df8eee)))))) (q (q (q (q (q (w 0x30c3ed81d30b6a 0x21143e5409f885a 0xe56125816e822f 0x2e7a2daccef02dd) (w 0x1a32425c5a70996 0xe634c8b9f0072 0xfc600983f10d7d 0x1b54367894b0cad)) (q (w 0x1afe201848a8d33 0x6225ec4bd1815 0x210c35648558296 0xf1661d83c490af) (w 0x14145778a350c29 0x122a431c42d11ea 0x218c31a486f827e 0x18d2431c3c307c2))) (q (q (w 0xf0c20183e310de 0x21bc20f86b090df 0x21be32986a7162a 0x8e448b85050c29) (w 0x1ac41f186350782 0x1a9c4378aef083e 0x1a8c0f382b70626 0x1d2458a83c3085a)) (q (w 0x16c44e783910d42 0x16c435189cf10c6 0xe4633c86a68627 0x2c540f383130062) (w 0x218e1e1848a8627 0x1a9c437c40b0915 0x79c09d88738786 0x21cc329487d8ca6)))) (q (q (q (w 0x21ce09f8872911f 0x10b451a8b231065 0x50c31a869d0c2a 0x223c09d813f028a) (w 0x2ee4329488f8ca6 0x194c1e181450916 0x21ce43986529127 0x1852207c40f18b5)) (q (w 0x122c44cc14311e2 0x1ac420786b31772 0x1a74439863507c6 0xf0c447869b1126) (w 0x2c541c8440f8ca6 0xe46207803110fa 0x1a9a207c0270d65 0x107e58a86b1083e))) (q (q (w 0x52c34e826119bd 0x21f609d8a9490e7 0x28e2447c4030a0d 0x1a7430a865304ca) (w 0x4ec0a58149027e 0x50c30a48938c6a 0x51444c869c9137 0xf842eb8aee9133)) (q (w 0x1c6c0188c2d0172 0x19fc00b86ad098e 0x88442386b11046 0x53434e89490e2a) (w 0x294c449813b03ce 0x227644c86530d42 0x2cc2fe86710f95 0xac21680b907c2))))) (q (q (q (q (w 0x1a9405087ca8057 0x236c61d40b38bfa 0x1a8452980b307c3 0x2d408986a48167) (w 0x1a8452980b31466 0x1fc0248c3a8167 0x1c6c35841138262 0x211c0598b1507ce)) (q (w 0xac01881e7170a 0x185400b86a114a6 0x224c44c8653113a 0x1e943e5402b8276) (w 0x1cc030806515de 0x2b245774073826a 0x1632039c0730167 0x30ec4c080e90d7a))) (q (q (w 0x124577810f022a 0x1cc478807f0226 0x18403283c480e7 0x2bbc6ca407380e6) (w 0x5c039410f8052 0x1ce015813b021e 0x194c0a288f10d39 0x239a039c073021f)) (q (w 0x52c34e411384ca 0x43c03986350226 0xac09d87c080e7 0x43e0a6869c8057) (w 0xae03986150056 0x79c015884d0d65 0x359c33f40738276 0x20c0ce806917f2)))) (q (q (q (w 0x1560de805511ce 0x21f407387910ef9 0x6f447382e50f76 0x185409f86350276) (w 0x113c04d86530286 0x5c5648c3b0f96 0x50c30a813f0c6a 0x6f404141138ca6)) (q (w 0x1cc0898061009a 0x50c30a86a700aa 0x19fa026c13b0ca6 0x111418e80f50396) (w 0x21f414a8cdf0496 0x1854353802b037a 0x194c09f86350286 0xc3c183812f0276))) (q (q (w 0x159402683510ba6 0xad40a186150d4e 0x1acc09d81e70d42 0x2c82026c6530056) (w 0x5bc2ad86ad06ae 0x4ec353856503ce 0x4ba02ac02b0d66 0x67406d8bf9024a)) (q (w 0x79c14a8cdf05ca 0x1acc09d86a70aca 0x1560de80550056 0x1e2c61680610211) (w 0x1dec12a879d0ea6 0x21f466f824b0efa 0x4ec3508055037a 0x4fc31a404d809a))))))) (q (q (q (q (q (q (w 0x194c44d8653009a 0xa540738086809b 0xad41cc82ea80ab 0x1340a2869c80e7) (w 0x30ec074404d8ca6 0x2cc4ae41138276 0x1943e540b3809a 0x4be050811580c2)) (q (w 0x18408941cb8166 0x134059812f0166 0x9840bb81208227 0x13409d86a1037a) (w 0x14c11280e301ba 0x13435083e30ea6 0x1874172412f8226 0x37407d813117ea))) (q (q (w 0x13409d86a101c6 0x65403c41778226 0x45403e807f0e92 0x13409d86a102ee) (w 0x5ba03cc11301c6 0x2a4c3be8a210eea 0x79c350807900a6 0x2c54026802b0276)) (q (w 0x1e6097811301ba 0x3aa03ec3e10099 0x1e409d807d0396 0x2bbc2ea4079809a) (w 0xa4026813b022a 0xe72014c0b300f2 0x1854087804d0276 0x43c30a40798052)))) (q (q (q (w 0x1f543e5407d8052 0x4ec03fcc9915de 0x462059c04d11aa 0x3f45c8803504c2) (w 0x376026807d0276 0x884189815f07d1 0xacc07480eb1276 0x1f2c0998137002a)) (q (w 0x235405980dd1876 0xac09d807900fa 0x175c0184015809a 0x88407186b110ee) (w 0x19fc26681e70522 0x44435180a10f96 0x1acc09d8133002a 0x13461d86a70056))) (q (q (w 0x1e60148615021e 0xa6014814d0c29 0x35c01483cf0d39 0x4ec03c80fd0266) (w 0x28403f8015009a 0x5c026813b002a 0x18540de8872802b 0x52c34e804d0292)) (q (w 0x5ba00ac0150c6a 0x2eac33f40298432 0x95c527404d8d5a 0x351420589c280f3) (w 0x21a4412850702de 0xd3c2e98cc50d1e 0x63c13887870676 0x320c6b28263140e))))) (q (q (q (q (w 0x35da03ec4af0b1e 0x18ac10d8d410372 0x1cb433d86690db6 0x1a3c24583c90dee) (w 0x8b417083f680ff 0x294c180807e8167 0x6fc44a80d7856e 0xd3c01881af0382)) (q (w 0x12bc26882c902ce 0x86424785870806 0x13446d040dd8632 0x330423e80d681d3) (w 0x6bc0e081bf04da 0x3a416481670062 0x1f42c38403095e 0x109a03ec48f09a2))) (q (q (w 0x205c21484690686 0xe9c0b740d78792 0x3ae38484cd0882 0x27a2087c33b0a11) (w 0x1444280411386b6 0x4be0a286688233 0x99c2e241778db6 0x79e12e835e8397)) (q (w 0x1a3c48f817b0769 0x99c0ca821b9116 0xc2443481e50b8a 0x12e409d882304da) (w 0xa4660b8a1a84af 0x4ec4118267002e 0x59c15380e8852b 0x3a625c85ad0382)))) (q (q (q (w 0x266c62182450db5 0x222c00b87cd099a 0x10bc680887f031a 0xa54074868f150e) (w 0x7942d6882304da 0x20ea074c13b0972 0x6fc0f2888b099a 0x2e9c0a6891a852b)) (q (w 0xadc1a7889485c3 0x21a414a8d010f0e 0x95c25c858b095e 0x1f340df82e103ca) (w 0x12e42c78413031a 0x212c3768166852b 0x7840b742e58982 0x7a4556826d05ca))) (q (q (w 0x12e40748869052a 0xa5609d88230d1e 0x62c68488cd02dd 0x68602881a111b6) (w 0xbae20b835917f1 0x21a425c82e50341 0x70417581c103d2 0x12bc2c780e9052a)) (q (w 0x208c13684b90b16 0x2fe2074c13b04ae 0x1cc14841a1832a 0xe2c2c88439012a) (w 0x6842e984af0b12 0x98c11287870d1e 0x95c074825d04ce 0x1ce09d84b903ca)))))) (q (q (q (q (q (w 0x2561d583d71435 0x1d4c076838f0f21 0x3a605c813b055e 0x1ae412bcba10acd) (w 0x174c003800b001a 0x5dc266809501d2 0x6841da888b06b2 0x97425c868f123e)) (q (w 0x98c112819504ce 0x57a04ac86903ca 0x1714538858f09a6 0x1ce03980950972) (w 0x25635a81450ca9 0x21a425c81e50435 0x6541338ccd04da 0x3a6039825d0fca))) (q (q (w 0x333434781c117ed 0x44a0bbc4b900e6 0x294c64141138902 0x222a089c4b90226) (w 0x1e4401841a18d26 0x144427d836706da 0x320c2098a930b16 0x52c1d586170392)) (q (w 0x18c418481e5029a 0x343c09d8b850972 0x21a4074846f0226 0x86e0398ccd02ee) (w 0x144427d856904f5 0x104c5298a930b16 0xeac687830903ca 0x86c35a81c9105a)))) (q (q (q (w 0x5dc2378113170a 0x18c4666813b10d2 0x44e03984b901d2 0x44c53181a10da9) (w 0xc240f2821b0d6a 0x11bc5c284b90c62 0x1cc66680e902ee 0x2e52089c13b10d2)) (q (w 0x2a1c23782b70e62 0x162c29085ad199a 0x70440c41778972 0x14840bb868f082e) (w 0x794089858f0b16 0x3a40398ccd0972 0x5cc0018c5e80e7 0x294c22588890afa))) (q (q (w 0x13442378bf71986 0x7943ee8319141e 0x320c13384b90c62 0x1cc641840310c6) (w 0x44e42d8a6481d3 0x205a0bbc0e90395 0x7ac1168031041a 0x3ac44541a183ca)) (q (w 0x44c018834f08e2 0x1be465282c9112a 0x12e42c7858b102a 0x16d2075c4d104ce) (w 0x9b41558895069e 0x794153807c8227 0x12e413381770b16 0x3294089888a80fb))))) (q (q (q (q (w 0x79407581a100fa 0x144440a80e910d2 0x12e413381770b16 0x634162407d84da) (w 0x99c0bb807d03d2 0x105a03ec15d0972 0x2fac5fc40e9855a 0x162c1cb80e911ea)) (q (w 0x98c0df84b90b1e 0xf0c16e40e980fa 0x21a4074883a81d7 0x18a436941138612) (w 0xbdc47a858e82bb 0x330c23d8af10896 0x9f435a41778972 0x3d439141cb8976))) (q (q (w 0x281c19d888e8437 0x1f40bb85c509a2 0x1c2213dc1e500e6 0x222a148c4690a02) (w 0x7940748113099a 0x5743d6888a8227 0x44c148891f109e 0x72c13d89090a22)) (q (w 0x90c0ca84ed08e6 0x13440bb85c503ce 0x1cc43484b903ca 0x44e074826d00fa) (w 0x19a20bbc20d0a01 0x141a0e5c1770436 0x79e19d866916de 0x79c0bb83fb0a0d)))) (q (q (q (w 0x3a403e807310d2 0x13bc19d84ed08e6 0x12e45fb84b909a2 0x23c06b87b883cf) (w 0x11cc445822b0522 0x1cc43480dd09d6 0x150c20180e90382 0x18c418682c90062)) (q (w 0xe5c20b82ad0226 0x79c0ca858f0b16 0x23e0f2807d0972 0x11cc04781cb02b9) (w 0x18c4074886909d6 0xe5c20b830d0226 0x6542c7807d0b16 0x209441c84b903ce))) (q (q (w 0x162c1cb84170a86 0x8ac0f381950b1e 0x9b403e88690972 0x6841fb408f81d2) (w 0x1304267826d02de 0x5da06bc0e910d2 0x163c36381951362 0x37643484b91aca)) (q (w 0x12ec0bb88131361 0x68613681e50d8e 0x11cc42581770e65 0xc3405984eb02de) (w 0x9742c58397082e 0x1cc43484b90342 0x374074826d00fa 0x1cfa059c08f01ae)))))))) (q (q (q (q (q (q (q (w 0x150c20b84af0716 0x44c03e80dd0166 0xc2059c0d7011e 0x105c18082c900fe) (w 0x59c1cb81af0382 0xfec12e858f0b16 0x35c05986cd0d6a 0x9b403e84b903ca)) (q (w 0x1f6047811301d2 0x12e403e8af10c61 0x1cc447407d8226 0x177c0ca8bf90676) (w 0x1f428884b90b12 0x2c5b48b5a80e7 0x32ac404407d8006 0x32ac324855b0002))) (q (q (w 0x4ec1d588230002 0x4ec666886080ff 0x2b02047c00104ca 0x169c2ad871f1586) (w 0xecc000802b015a 0x409d822e8167 0xc2404780b302de 0x23e1d9807f0a66)) (q (w 0x17ac4ee80d31581 0x34e0a584928167 0xecc0f283a10165 0xecc1e5807e8167) (w 0x23c1d9807f01a6 0x1b542e989d681a7 0x1b3c211854b0f06 0x35e3668b5d0612)))) (q (q (q (w 0x10bc41a85fd0f65 0x1b3415b80d7147a 0x14cc09d814b105a 0x2cc00a80d30156) (w 0xecc03f8a490026 0x2ce04784110826 0x2e14416842f01ad 0x215413486cd056e)) (q (w 0x14cc03f808f0166 0x104c208813b0766 0x236c51a87b280ff 0x20b4047c42d081a) (w 0x2ce03f813b0756 0x29745cf80630bd9 0x99418488db146a 0x39422b842d0a6a))) (q (q (w 0xdc464b40639292 0x115c1bd842d0826 0x401580630822 0x692031c13b00fe) (w 0x10b422b806301fa 0x18e132807f0276 0x18c1d5814b0165 0xeac0a58c6680c7)) (q (w 0x2ce478806300ff 0x23a2020c42d0081 0x1452031c0630166 0x210a069c68f0276) (w 0x50c30b40d78fee 0x20fc06b40dd8caa 0x88404680e90a4a 0x1a3c000802b01a6))))) (q (q (q (q (w 0x359c0b7402b80c6 0xeaa069c309011b 0x2b243d940d7802e 0x8b2074c1b50e86) (w 0x1222089c3090db2 0x143a0b3c683099a 0x6c00e85410472 0x5dc184816682ef)) (q (w 0x7400d85410116 0x1b5200dc7f10d06 0x133402d86d90e56 0x19430c83450d06) (w 0x1a7408988430fe2 0x1fc434184cd04d2 0x128c648401b8036 0x1d43d084f309c2))) (q (q (w 0xd145ee84cd0632 0x17bc20e822c8227 0x1b4a0bbc03d007e 0x14d420e86d5065e) (w 0x1a745ee817702ce 0x186426d8ced0226 0x1ecc01f803d00c2 0x16c3f886830036)) (q (w 0x44e19d82dc8037 0x14cc1258a8b0061 0x59e58a816f0d42 0x4c34d87150ff5) (w 0xc240b388410722 0xfac21887ea82cf 0xad41588b150062 0x5de0b3867f0612)))) (q (q (q (w 0xcec1a0875f0d59 0x16b421586a305ba 0x24420cac0150786 0x59c1a086ad096e) (w 0x112c17f41a18676 0x1ef40b382b505e6 0x65419d81a10d46 0x104c0bb8273083e)) (q (w 0xb740b386b30722 0x14620cac0150786 0x1ef435141a1802a 0xad465286ad0342) (w 0x5dc1e182b10d42 0x97c2c7830f0616 0x1acc1c88413032a 0x543c4416782ce))) (q (q (w 0x53436e416782ce 0x5de68789930812 0x40c26285990e01 0x2b0c2628c1c8207) (w 0x14cc184816f0206 0xba448441038062 0x100c1398102832b 0x654143858d0343)) (q (w 0x3334013813b0002 0x29f4259844a832b 0xa1c2a981a10b1e 0x3334013813b0002) (w 0x66414741cb832a 0x72c0d08acf0b0a 0x10bc2d68ccd032a 0x9c0ab813b0002)))))) (q (q (q (q (q (w 0x10bc3ff4195885a 0x305c0a981590276 0x6560ab842d032a 0xde20d0cbad0205) (w 0x6820e5c9f7037e 0x686217842d0002 0x31220f3c2751081 0x72c0df84ed05c6)) (q (w 0x10b40d0847b141e 0x5640a9813b085e 0xe40f385ad02ae 0x1ffa0cac001032a) (w 0x5640ab8195182e 0x10b4217813b02a6 0x13341a182a8832b 0x24cc60e860f0c86))) (q (q (w 0xc429987ff0796 0x10b4000842f0072 0x89c59941a191d2 0x421189a90386) (w 0x190a0e5c42f11a2 0x108c4d4421b8cf2 0x23440e588e715e2 0xc42998309085e)) (q (w 0x72e0d0842d0002 0x29745788c170915 0x10b4000842f0206 0x72c0d08bad032a) (w 0x72e14183f08343 0x6540e580170341 0x27ec6b341a18002 0x68401c816f04d3)))) (q (q (q (w 0x10b40188533085e 0x40ca81cb0612 0x100c03181028343 0x3bc00087c1002e) (w 0x72e6b38b9e8207 0x6840ca842f0205 0x40ca822f085a 0x65600b86368207)) (q (w 0xb6a0d0c0130cf1 0x11ec0f489190896 0xc24348816e845f 0x9b600980110a66) (w 0x9b2117caf1045d 0x18fa0cac195085a 0x10bc0ca826d802e 0x9b6217826c832b))) (q (q (w 0x1e8c0c28c5f064d 0x283c24c8af10896 0x9ee217842d0b5a 0x9ec3248d23155d) (w 0x9b400b86410452 0x40c184842d032a 0x13143f58640832b 0x2eb44f7426d8c92)) (q (w 0x90c12e825b0c9e 0x96c2e280de84b7 0x9b413d8c170c9a 0x40c1d583091a46) (w 0x10b4321842f0c7e 0x9b662e87b284b7 0x1eca143c01704b5 0x1992148c609029a))))) (q (q (q (q (w 0x255214ac6c312b2 0x190c4ee8661048e 0x1f1a123c6a70da6 0xdb44ac862f18b2) (w 0x91e0188335048e 0xc460b847b0d5d 0x185c1a185b28553 0xcd413882470d76)) (q (w 0xcd43ff42478062 0x91c12d83cb04e3 0x40c217842d0062 0x8bc28e4247802e) (w 0x8be23d891906c6 0x2fcc23982051851 0x23bc0ddc1bb168a 0x8bc5618c1d101a))) (q (q (w 0x7dc19a85ad182e 0x40c00b827104b7 0x91e123842d085e 0x188437f840b0869) (w 0x10b4123865f0e1a 0x40c00b8335085e 0x1c4c0d4860c848f 0x6cc13f8717045e)) (q (w 0x1bfc3458d7b00ba 0x16b438686410c42 0x7dc00b842f085a 0x320c13c41a98206) (w 0xb7424587970806 0x2394069822f066a 0x34e12d85330b5a 0x7d43e681931329)))) (q (q (q (w 0x2e7c01c868d0b6e 0x10bc21681a901a6 0x91c0818017066a 0x2b0c0dd863881a7) (w 0xaa460e880d0796 0x18620d4c031066a 0xd0c48c862b0b7a 0x133416e833b0f2e)) (q (w 0x11d456041b3866a 0x6a40d987010d46 0xc4299888b0ff6 0xc24217842d01a6) (w 0x1e5a069c103002e 0xb720d4c33b1232 0xfb40d483c3066a 0x10b421780d3002e))) (q (q (w 0xc2448740d38206 0x320c32e41a98a66 0x1664201840b11f6 0x14cc184890f099a) (w 0x6cc0bd8db68367 0x6ce29983350612 0x1bfc0bd827b0361 0xc24217842d0022)) (q (w 0x6ee0698103038a 0x81439b808b112d 0x305c4068d0b08f6 0x7140dd81b30786) (w 0x5c19a842f085a 0x1f1a045c0d30206 0x22c5cf40d38686 0x6ce0818d7b0117))))))) (q (q (w 0xcd469180d30c25 0x22c4728219002e 0x502045c1b30206 0xc42998309085e) (w 0x34e081888b085a 0x14cc6db84cd1051 0x14cc48741b38062 0x307456041bb8062)) (q (w 0x2b40d981bb099a 0x1fec44580310612 0x18dc45f826a8367 0x6cc0ca82870c86) (w 0x14cc00b8309085e 0x34c081842d0062 0x32b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581239),(8,14362820694),(9,516155),(10,12214255649),(11,1826969),(12,83567246057496),(13,7084391977708732424256),(19,139102583791803),(20,67078129041486),(21,9335047882586253582369),(22,124259176169558),(23,53198639705774138227523718),(24,14362787926),(25,8744238626131537256495),(28,2064430),(32,7932802596809591758872),(33,927847637989056527),(34,9335137999664885547214),(35,7600576520709833605142),(37,869291495307485323),(38,8855256846250652647456),(39,15704973435),(42,537328848313710933980807831692),(43,990904630916653204),(44,13893034107),(47,67103315809225876547182616),(49,1139532211961094177),(51,1017931176080760946),(57,16980516919),(58,968376736503873600),(59,549504033107746863),(60,869297543158407322),(61,119304595562528),(62,71939425163782234421248139),(63,105563586494497),(64,7600878292671528353824),(66,534852967607865303783185719431),(68,106115422945456),(69,14966456435),(70,8855364963981951746095),(71,7932964730795029831744),(73,122058341539954),(74,864793393505976353),(75,134155586650226),(79,968376734557823090),(83,72845455328593168284450961),(84,4612231018861204144184),(88,968387732291666055),(89,9335047880387297435681),(93,70729761370768531268304922),(94,999917878961709191),(102,138548666654744),(103,963870386017198219),(105,131956362100851),(107,122608431669272),(108,47152350125982890085171226),(110,837755302262030369),(111,9297843610326659235864),(114,14429921343),(116,549703411527411632230201958447),(117,14563278880),(119,139104395731059),(120,8117522241875069771915),(123,8855256894083166822423),(124,1139547609016713330),(128,8855279414832968810608),(129,14966857843),(133,9187451444438664429682),(134,124259109585010),(135,14026506328),(137,14026473504),(138,819735406262214710),(139,968354193495605302),(140,1103448437078949944),(141,977346544041123872),(142,7084112736385598226464),(146,113812406714513),(148,9150548930943941197886),(150,4427691495237410521122),(151,1116978477548445729),(160,8855365002465127612463),(173,1067415239395909679),(174,864776894657552411),(175,121510464962674),(176,62871263855890825760309384),(178,101167352037529),(179,119309226369078),(180,106115221397649),(181,596745435509996935711961497740),(183,67078129041470),(186,138548129783824),(187,1135012668878069793),(188,549504032906534974),(189,549504031027347503),(200,138554170097787),(202,1121518914976505911),(207,9335151500563129278612),(208,517974436394754107),(209,138554169442397),(210,549702202859895983027573112971),(211,37782879758955350617096239),(212,864754357756420143),(216,136353804116083),(220,292764215100571665),(229,131955220668478),(231,102816619585650),(232,100617327632498),(233,102816350888050),(234,1135043460707270770),(235,124258908258418),(236,100067571810419),(237,102266595065971),(238,1071980970558218422),(240,1053964371481288737),(241,170161456621576387110593497139729249402946),(243,138550679429167),(244,1139543212648005808),(245,15705235579),(248,614090803668355699088503988256),(250,7896071238245201469472),(251,14966775872),(252,1099002568859426930),(253,136903090692231),(255,8781650092566124880007),(260,1117023561753968790),(266,136902688039065),(268,639039),(269,5608328172843829805080),(270,563016478237351961),(278,128655746359360),(280,864758206583922735),(281,1004420377533669440),(282,1053955574985613390),(284,999917324373909619),(290,549505682375163959),(293,136351656632435),(294,36574396877382818128584736),(295,136349173604407),(296,123617277192009961460531234),(297,1135009371148263485),(299,56220437682920203588845627),(308,7600927841067884994607),(310,7084252366119948566561),(311,76171181775474298347446304),(313,12483739711),(317,1121528813333209203),(318,292768064666533920),(320,36574175502943134731853856),(321,102816552321087),(323,122608096796696),(326,1080992565912625264),(328,7084207329024163233825),(330,8855274910680699592786),(345,16913244361),(349,626472924513706977458853953650),(350,33249481911539516882378766),(351,15772344527),(352,999899733127471239),(353,136904365957321),(354,129758144053362),(357,1135035762783256687),(358,8855301925679783215136),(360,1117010369157455950),(361,1085498367650832544),(366,5906235424),(367,131953610063935),(368,864793392701202465),(371,1121524965041987698),(372,9187577548526832779416),(374,1085473625417654417),(378,35969601818099635010002958),(381,113263389532298),(382,8781708627263230271602),(386,50033081294880),(388,1007731),(397,62128312754193),(398,129758144315506),(399,139104194404539),(400,495439944778039310),(401,1139547607540310130),(402,9298239979324428468256),(408,7932942225992777425031),(409,129205167079563),(410,105563317993505),(411,9150666055327558328455),(412,1135035759159369752),(420,2028461339989285086507948063342609),(421,9187564033877646639256),(423,1085484072456282306),(425,549504032906395695),(426,954878033860771985),(430,5719008626840726659118),(432,131955422773392),(434,131955691233424),(436,1135035762783248462),(437,129208187142258),(439,40047820886123415834520529503980355609),(440,968356942677360673),(441,118211795902578),(443,118211661160562),(444,616566986126365220976664641651),(445,116562393710707),(446,20605488398416545376658199142807961666),(448,4058639516323945988113),(449,1139534964968824946),(450,8375799208795004592242),(458,9150404782770046746686),(461,71939757254715156825915562),(466,4353827965996922167366),(468,47833453879321),(469,105563317084184),(470,50032745603101),(471,999905230685585547),(472,968376734759108743),(473,14362001441),(474,927847086824210465),(475,75264635304557812087709906),(476,9150666053676546179186),(478,121509860958346),(483,1121527713351794855),(486,128655343706179),(488,5608467799828594958353),(489,999917328870596743),(490,5131754199547896714633355968577568),(492,2434136767347830231678982132613144),(498,9150639008438073278528),(503,139101174235281),(506,138550948839487),(507,136355146326136),(508,549499633517707319),(509,105563586011200),(510,131955220496465),(511,486447589735653418),(512,62128312811537),(515,846779546498113651),(518,118208238690451),(519,7896075761092322623542),(524,16913244316),(525,4612235522460697092158),(528,47834259185689),(529,549504033309188158),(530,8117522252870723018904),(532,66526359715872),(537,1117021915439612023),(538,50582836740113),(539,563016481593212990),(540,134154512908402),(541,508942496047685664),(542,8744693536427575722120),(543,75264524164654729448087584),(544,15772442738),(547,13282155690358707970088),(548,7158178972145177116786),(549,15705333875),(550,968376736571383955),(551,999905230484349078),(552,118761685827734),(555,118210453282963),(556,12550815883),(557,65289927052778483911098447),(558,76169411023194641223909392),(560,55011696317228915020513335),(565,1117015315416760470),(571,999917329071677587),(572,101167351947411),(579,8855364976076176875535),(581,6174736416),(582,72544182757539843632652302),(583,139104933027954),(584,136905574195416),(587,864793391291850816),(588,9187564047074605056206),(589,563012083009323025),(590,508956790973792285),(592,1099007516862759026),(595,1058464123422064754),(596,72544146337003883182833802),(598,9298240005716868825102),(602,4612194984014454841361),(606,9335151492319476727965),(607,131956294418510),(622,9335169500118231785624),(623,549504033309073455),(625,508967238012370992),(626,545000433077911608),(627,842273745229897842),(628,136902150979737),(634,8855301948774091194429),(635,132504641470609),(639,62128581632032),(641,134704335839346),(642,48383813427217),(643,6174670880),(645,136905641074802),(646,999905230484283534),(647,963875881360449600),(651,14497276039),(652,62128313196576),(653,1116998268691046464),(655,1017928977057505394),(657,127556637737075),(659,833228057832972320),(660,1053944579600900150),(661,48383880978464),(668,15053083661530871545910),(670,1139547610761887858),(671,68724845707293),(672,842273746773524594),(674,1135012665119735840),(676,118208238657678),(678,132504104665248),(679,101167351881842),(683,131957033476281),(687,139104932823154),(688,12215066687),(691,67078129041467),(699,1135024766056366199),(701,4612235521361185693788),(703,8855301930078098358351),(704,12953542801),(705,68725382848541),(713,102266863411315),(714,8191327264456335057010),(715,129207180632178),(716,50583642505248),(719,553993337540182041),(722,6863013045421294633075),(724,13087727702),(725,50583440990237),(728,121510196109427),(731,1523758),(732,66526628208672),(733,1139547610090455154),(734,4501550554418610970686),(735,9297807598024261525520),(736,1135012667133378624),(737,9298276030114566692978),(739,66528238559257),(740,8855491099955487432747),(741,4612194984014454988847),(742,1842027226665910306),(743,842274297670066290),(744,8670933598224585375858),(745,1085484072456175761),(746,999887088542490771),(747,999917878961684615),(748,118209782169742),(749,1121496924475826326),(750,124804368777350),(752,1135039063197180016),(753,14942313105852063088706),(754,80273610948675),(755,1121499123901980838),(756,15052993570294320398402),(758,1080944184179867760),(760,106115422748817),(761,9187564047073665368209),(762,702641815480746012),(763,1099002566443196530),(764,68725584298016),(767,111608014168134),(768,1116972981198831736),(769,9150666030035837517881),(770,846779546565165170),(771,1053922586415644778),(772,657604719695413264),(773,139100771729565),(774,62127709175822),(792,1139547610761625714),(802,1098993770350174322),(805,134152969150578),(808,65289927183385072128098383),(813,76473745668169972097417368),(819,968379483135492160),(822,963856090151149596),(825,16913350779),(826,16912957563),(828,517974436394754110),(832,896319142465953906),(836,6899906522572792053874),(839,105563586428961),(840,7449731134),(841,549504032906371119),(842,64878367170607),(844,579418205149520476627209289787),(863,14831779872),(866,50583373611033),(889,1139547609687883890),(890,1116998272919207993),(899,129205905178738),(903,138555109081181),(909,549505682375368766),(912,64878568759355),(923,292764765259038737),(926,1117005965272440910),(930,4868288383326301803093576165031998),(931,62127709175878),(932,121510599205058),(933,1139528917520367730),(934,1117024659184681049),(935,76473745488014991617630322),(936,563012083009314833),(938,72544183090809514660061227),(939,531485235276660795),(940,453131393597983050157349142554),(941,118211392749713),(942,55313890820063541456216090),(944,78622665334858),(945,999885439006548107),(946,968376736503914610),(947,4169256928722756689952),(948,131951865233501),(949,999887088743768206),(950,8855301932278463569979),(951,968376736503881842),(952,1116998268422570048),(953,12483256427),(955,68725584363552),(956,14161502355),(957,136351656632407),(958,136353804632183),(959,481917598943272974),(960,12482781247),(961,1080969473886650401),(962,1139539910891855986),(965,118761685409906),(966,4243165518152532975642),(967,508942495175229478),(968,118761685926041),(969,16980541611),(970,7158178958401281769586),(971,131955220938833),(972,1121523864993988761),(973,837770147146031219),(974,118210453250190),(975,119303186161693),(978,66496823744058005826723980),(979,1139547610090717298),(980,1139547610493419634),(981,292766415130460189),(982,74960116079503923604742176),(983,80273610948698),(984,1134987379708313724),(985,864771402066083904),(986,837749804301860922),(987,837755852756664378),(989,12953518240),(991,1080966173405634672),(992,139102986444960),(993,129208186880114),(994,1135043459901522039),(995,47834124779545),(996,963875885588340800),(997,819735405792378934),(998,139100771664029),(999,16643973175),(1000,292766964349526048),(1001,1117010367546597430),(1003,15704932475),(1004,113810192121995),(1005,118210050654355),(1006,1139547611097399374),(1007,846779546565034098),(1008,1117010367815278650),(1009,999901932352118931),(1010,16711630971),(1011,8191327264456335310998),(1012,106115422945458),(1013,549502383840485438),(1014,102816619380850),(1015,119311172780147),(1017,4612203982416274448413),(1018,102814740168794),(1019,15704481907),(1020,122060220686486),(1021,12886392895),(1022,1139547605325471858),(1024,1116998272918937664),(1025,130857655943282),(1026,1818735),(1027,4169459615996299452433),(1028,63229301284926),(1029,563012081935835168),(1030,684626314170916880),(1031,102264782938136),(1032,1117024661198004336),(1035,545000433883209784),(1037,16980074635),(1038,129203019341938),(1039,968391028141899890),(1040,131957099716687),(1041,139104395731104),(1042,15704998011),(1043,2810217878391178372963989487137095786686824480),(1045,508954591950536729),(1047,927847083804196911),(1048,113262583472192),(1049,999917327729508505),(1050,932350686049493025),(1051,927821796849270862),(1054,9150666037728257966112),(1055,16108044399),(1057,549502383840280631),(1058,968374534997622918),(1059,102266796204086),(1060,563012083009462301),(1061,909419),(1062,563014831990071358),(1064,118210050629785),(1065,1080977173152145472),(1066,10201079841),(1067,72542264341222964734050366),(1068,999887088743792787),(1070,33249407921889691792883726),(1071,12550815898),(1073,14563377184),(1074,55616491349509745386061958),(1075,481935193209790493),(1076,16174211127),(1077,1080949679992610849),(1078,589327770314104860232867307542),(1079,50033684906013),(1080,8855401038956714442784),(1082,1080966170586767418),(1084,16980090926),(1085,113810192121991),(1088,16712081489),(1089,74960263297668294092652576),(1090,12953297041),(1091,1116994972370542650),(1093,12886392878),(1094,999887088743792779),(1095,14831714336),(1096,1117024663345430617),(1099,9187523502581048852632),(1104,1139544860908855483),(1105,6862751807501083557920),(1106,9150666048729750560918),(1107,131951059542065),(1108,1080943079768596527),(1111,1053944577587634200),(1112,508966136822898735),(1113,510086307918688286936800813088),(1114,563012083009585200),(1115,7084252354570109820987),(1116,999917328870465671),(1117,999899733127487633),(1118,999917328870744214),(1120,873798944232194186),(1121,1022417731935420554),(1122,7084387452663326171179),(1125,136903694032953),(1126,15705071739),(1128,927827295346475041),(1129,684627416971264024),(1130,122056328028307),(1131,515043508537341656271311437958),(1133,122056327962763),(1137,106115422830746),(1138,12885418031),(1139,12953550993),(1140,85772108693537),(1142,118211392749707),(1144,16980123793),(1148,132506990485649),(1151,1080913394498396192),(1152,131957100494959),(1156,16980541660),(1158,4464404833902378016800),(1159,864758206584176687),(1162,4612194984015730270287),(1164,136905372598448),(1166,869298094524833945),(1167,1085497266461343889),(1168,136353804116058),(1171,118211594543254),(1173,1053959972763656298),(1174,1135039057962598493),(1177,1135024764043100249),(1183,1134992875588280352),(1185,100615851294873),(1187,968374535937212550),(1188,139101174431901),(1189,4612167953620597694493),(1193,3947959048583220944910),(1195,864774699459747904),(1197,1134990678645514273),(1202,837753103238774817),(1203,131957099815024),(1208,549489738181656650),(1209,531473140380483654),(1211,16175161566),(1212,132506923581627),(1217,563017029738184778),(1218,1925342),(1221,9150666055322189250694),(1222,16711688345),(1225,138548129538064),(1226,1139540454338682926),(1228,128655075270710),(1230,138554572234864),(1232,1117024663345487984),(1233,414381198463688733),(1236,1080949682677350433),(1237,9335174018564219273410),(1238,15906332826),(1239,869297544366366874),(1241,12483256440),(1242,67102983740807103183405190),(1243,544971293200973849),(1245,1116998823077740696),(1246,1080992565912526906),(1252,549489738181656602),(1254,7600923335263932358715),(1256,128656685785150),(1257,7896026202252887867535),(1260,562985691509030944),(1265,1974494),(1269,66525822451737),(1273,927847636915593244),(1276,124806851911818),(1277,132504104468637),(1278,8191228168222102782090),(1279,1139516821147631786),(1281,207),(1285,118761685901462),(1287,16712081616),(1288,1139540462862344379),(1292,1117024656970113136),(1295,68727262109756),(1296,999901932150767761),(1299,100615448510510),(1300,1139544860908806301),(1302,4612231017210057261081),(1304,7600923311626445979695),(1306,999917325514842247),(1309,113811735707783),(1311,481939042305957930),(1312,66526292607008),(1313,968386083359834265),(1314,1139541563380875451),(1315,132504104689824),(1316,864793393237540897),(1318,545000431937011782),(1321,1139532215182966941),(1325,999917328870269063),(1326,1085473625686147217),(1335,113262180917326),(1336,1949911),(1337,7158178974346951868550),(1342,130857454813366),(1345,1121518367435989142),(1348,106115221397657),(1349,1121515618656944322),(1351,999917878961954951),(1353,1121515617918664857),(1354,1121502421899804825),(1356,1925335),(1357,75264192578196443431100617),(1360,136904834932815),(1361,842273746773524627),(1369,6604483882421463040082),(1372,1761487),(1373,118211392790675),(1376,517963990832963606),(1377,1080981568514555993),(1378,999899733328871571),(1380,122056059527303),(1382,1053955574717079606),(1385,1053959970750283865),(1388,999912927468429451),(1389,963872585039945786),(1394,873799495061749898),(1395,999899733328863374),(1400,16712081597),(1402,999899733328797831),(1404,1116992773347090489),(1408,968374535937212561),(1415,113812004118673),(1417,106664910053514),(1420,355820107844632593),(1422,1925327),(1424,113261912383542),(1425,842273196279382070),(1427,116010960470195),(1432,100065222320144),(1435,4612194984015260295197),(1437,851247403742085146),(1441,2914864813214439653390),(1444,36876296263881447094837295),(1449,873796744135131270),(1451,623978001565707162109170073632),(1453,1071980969417162886),(1454,105563317551137),(1456,130857656139978),(1458,1116994970424639603),(1460,968390481809039554),(1461,1017931727178743942),(1463,136347495669789),(1467,8855437030921435578384),(1468,999901931882307729),(1472,100615448510550),(1473,8191178612130775646294),(1474,9335052407079487930525),(1476,292766965087731744),(1477,58639839069354975732777094),(1478,864793943195303969),(1479,13960339591),(1480,999887088743727243),(1483,102814740168732),(1487,507950),(1488,837749804301860987),(1489,132506923581610),(1493,508942495779250208),(1494,16912711773),(1501,4501523518525920698394),(1504,12886425663),(1505,67103131485916270311710809),(1506,999901931882307726),(1508,131953878589552),(1509,999899733731573907),(1514,121510397894802),(1518,864793943195304000),(1522,968374534997680271),(1524,968376736504135827),(1525,9335115465721481019580),(1528,1139516821147680944),(1529,292768064398032928),(1530,56825306493165181198278796),(1533,50583440990233),(1534,684615868742893592),(1537,927843786075037774),(1545,117657945710681),(1547,136353804386393),(1550,963883580156223566),(1552,8191029988944757440598),(1553,999899733127544985),(1559,1080977172481056822),(1560,508963937866612783),(1566,65592121861922765657014416),(1571,8892389111500119351435),(1573,4888650045273050160951217225138208),(1577,999899733328896147),(1589,9298275971834007191584),(1590,999900284628238483),(1592,999899733328871577),(1598,122060287959235),(1601,139104395952285),(1604,563012081130143773),(1607,102815746990234),(1610,8855121781696299016225),(1611,8191349782456284315798),(1612,113810192146567),(1613,136903225057464),(1616,1080966725309087856),(1619,9298239962829606625341),(1633,136905372745910),(1638,139104932995265),(1639,1117021362663121002),(1640,128655343706227),(1650,138555110105305),(1653,999917878961627271),(1654,1080969473349263407),(1655,128656685785135),(1664,927847086018904097),(1669,136905372663992),(1671,105562780680225),(1672,1053921484755968033),(1673,8781668110263102259343),(1676,999905782857687197),(1677,136352328261695),(1681,105563317329944),(1683,1053947876122378273),(1686,8855400976284148949024),(1690,1974487),(1694,1139541011677962287),(1695,1053955575388168256),(1696,292768064666468384),(1698,128656685785178),(1706,4612194960923368480800),(1709,117655193960495),(1711,128656685883470),(1715,131955220668463),(1719,7600923328665922953231),(1725,122608432103487),(1738,9335043381186522202257),(1743,1071980969215836294),(1755,14966014030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577738 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec0ca8167112d 0x34e081801701a6 0x1a7435884cd0b79 0x133402341958d46) (w 0xc240ca80ad0352 0x1fec44580310a66 0x13340d04047982e 0xa1c31f86430c6e)) (q (w 0x5c081888b0062 0x6a20cac42d085e 0x11c0ca41a19ace 0x40c217842d01a6) (w 0x99c32e4047802e 0x1664625840b17d6 0x1c2447c814b042e 0x133469e87010dc2))) (q (q (w 0x6c4184890f1ace 0x44c41340d3982e 0x85c516814b0ece 0x44c3878bfa8227) (w 0x34e60b81b101a6 0x1464389836f05b9 0x34c1d986ff0e2e 0x1bfa069c1b1182e)) (q (w 0x3fc6ca41138462 0x1024336871902a2 0x34b400884030816 0x4437f811304f6) (w 0x34c184870d0766 0x5c045804703ee 0x16b4216842f0206 0x6560e0834a8227)))) (q (q (q (w 0x44c0d084f706f1 0x10b400b808b01a6 0x40c02381f70b5a 0x7040a040d3885e) (w 0x40c045830901a6 0x22e0898533085e 0x18fc32084cd0435 0x10b42178b9f0116)) (q (w 0x26540fa408b802e 0xd7401c8781135a 0x10b44728d7b0d1a 0x5c0458d230296) (w 0x11e081804703ee 0x22dc36e408b930a 0x87c3cc40d384a6 0x44e4538d408207))) (q (q (w 0x1ad20a0c56302dd 0x5ba069c0d304a6 0x1ac1d741a18cea 0x6ce1bd815e8353) (w 0x1b9a0ddc2431219 0x9d40a041c58ade 0x1bec342884b0a62 0x5064f1842d004e)) (q (w 0x9d421683f90dc5 0x158c4f186851096 0x50437b8ccd0df6 0x16dc4258b488283) (w 0x12141e6829f0536 0x5060a081f58d6e 0x243c29b842d0dc5 0x16bc0f2888b0992))))) (q (q (q (q (w 0x7140a086df09a2 0x90c0f441419406 0x8345f9890d035e 0x5044bb86ea838b) (w 0x1bac220897883d3 0x1334426420d8282 0x1b9c02286850df6 0x21a40f4842f0dbe)) (q (w 0x110410686b70026 0x22c0a086eb09a2 0x260a009c1410dd6 0x2932045c29d0536) (w 0x4620a0c29d0532 0xa643a3411988e6 0x83637781e98536 0x136436f40138026))) (q (q (w 0x86e21785af0026 0x4e10d80130dbd 0x25ca10dcb490dd5 0x1bba117c29d0532) (w 0x1594045423192ee 0x1b9c23d87a90df6 0x50629781408117 0x278c37b842d0dc6)) (q (w 0x19140fa408b8116 0x165c1c983890dd6 0x7d604580130d3e 0x1b7c30d814d0a55) (w 0xa5c0fa834f0ba6 0x4c34f80010d96 0x7d6045833b0786 0x34d4371852f045d)))) (q (q (q (w 0x283c37b808b0786 0x7d6106808b83ea 0x1a7c36f842f0125 0x1a120fac1f50026) (w 0x83604586ef098e 0x15cc14f829b1691 0x91e37381f50d6e 0x179415b81d10219)) (q (w 0xb0c5b082f905e6 0x1a1412386eb0882 0x1bdc0fd820d09b2 0x1a7c14b86e30282) (w 0x135c53886df0026 0xa6c263821b0dbe 0x15cc04586ef053e 0x1a1437381f50d6e))) (q (q (w 0x22e04586ef03d2 0xd0c29583c30ca1 0x4cc09d81510c36 0x4c34f80cb085a) (w 0x943f783be821b 0x3ec2d285e51172 0x10b404580ff01fa 0x434009869f0196)) (q (w 0x9450186de804b 0x131c11886ea804b 0x9421686851096 0x4362668684804b) (w 0x17920a0c42f15b1 0x1a7c62981411476 0x25ca0f4c42f0026 0x7a40a7863b0796)))))) (q (q (q (q (q (w 0xa7414c810d0dbe 0x22c01286e30a66 0xc6402c8028821b 0x1b8c29980130d3e) (w 0xe92014c08b004a 0x1b8c299829d0532 0xa436f808b004a 0x176c1848ab28053)) (q (w 0xf2c37b863b016e 0xa7414f80290792 0x1b8c29980130d3e 0x96086808b004a) (w 0xa60458533045d 0x342c086c7470ddd 0x13f20f4c29b0532 0x7d6045829d053e))) (q (q (w 0x7d402c81e90dbd 0x2dc10f85db038e 0xf241e586f70c76 0x22c29980290786) (w 0x432014c0130d3e 0x1643fb86df12ee 0x1a7c045829b0532 0xa4371842d0026)) (q (w 0x1b7c69a810c80b3 0xa4371829b0532 0x23b404e85e4821b 0x1bdc08681fb124e) (w 0x71c02c81f50a5a 0xa437180cb0116 0x186a02cc0130d3e 0x1b2c3ad86850e6e)))) (q (q (q (w 0x32c0fe82050002 0x16408680130d3e 0x19640a280290dc6 0x1a7c00086cb004a) (w 0x13545ad40138026 0xa9415088cd0a3e 0x8ca012c2a7000e 0x236c3d94029885a)) (q (w 0x1b7202cc8bb0582 0xc6424286990b1e 0x6040ae85731676 0x22c20189a28117) (w 0xce019865705e2 0x436e87370c59 0x30c3d8408b8276 0xe0c15b409d8192))) (q (q (w 0x129a086c4b1092a 0x189a0aec1890612 0x32409c80651632 0x5fc11b809f001e) (w 0x1c143788b9f0312 0x10b4508858f0dae 0x2674086815f0b42 0xafc378815d0612)) (q (w 0x5761848394821b 0x6060a8840d1601 0x10f20c4c3d70915 0x22ec4da41e980d2) (w 0x30407d8009000a 0x11fc0c2839a83eb 0x16b42508a7d0a16 0x4fc33541fb8882))))) (q (q (q (q (w 0x2740308174841b 0x1b740998135028e 0x4ec37e8d1901fe 0x1eaa0a3c20d0cea) (w 0x46404b4175827a 0x5b43eb84410f86 0x14c40f681ef038e 0x4664f183b8812f)) (q (w 0x5c408c85510941 0xb3c253836b0e0e 0x110421680030bae 0xb7420583fc8233) (w 0x100c2bf41c78916 0x1dc29989a10de6 0x1c4c12485730e76 0x7b612184cd04ee))) (q (q (w 0x64c31880ff194d 0x268435687df0c0a 0x90c38985330a6e 0x135452241ef8d86) (w 0x1cec18489670882 0x1b0c0f7877700ee 0x9dc3c18ac303da 0x79c01c4077899a)) (q (w 0x18cc13a863483cf 0x9d435841ed8ac2 0x83600081e683df 0x1344000831f04e5) (w 0x4139420d841a 0x3942038bf08437 0x79c10d82590002 0x9c10d422f8002)))) (q (q (q (w 0x41fa421b845e 0xf2c18d421b8436 0x83416f81ed1662 0x86c14181590062) (w 0x1a5a10dc22f0002 0xc8c14741ef83de 0x86c013825901ca 0x7ba0f3c00103ce)) (q (w 0x5643cb81e713d6 0xc64141813b03da 0x9cc10680010432 0x7b668d81e78002) (w 0x2f020b2c21f02c9 0x206c01c41ef83ce 0x7bc0e68ae5041b 0x8660f388e50d0e))) (q (q (w 0x8640fe820d144d 0x8360f781e711ca 0x3cc47280d90d19 0x3660f381ef01fe) (w 0x17744fc81710a81 0x83407280d900ce 0x1a2c0f78105020e 0x8340f380e511ca)) (q (w 0x3960c181ee81b3 0x289c3f680470271 0x79c0f788e501ca 0x154c29140e581b2) (w 0x3c01c801f0f26 0x1a1c1068aa303da 0x39401e8a270fda 0x3640f781e711ca))))))) (q (q (q (q (q (q (w 0x8fc12e803881cb 0x36407281e711ca 0x21e411e40e583de 0x3640f781e711ca) (w 0xe410680e503e6 0x79c3fd81e711ca 0x100c2af81a28073 0x39601c816e81b3)) (q (w 0x3920f3c03907f1 0x114c0f141ed8fca 0x2b0c25283470af6 0x305c19d82d5141e) (w 0x122c2838ad31826 0x159421681f710aa 0x21320f7c0130812 0xbd416e41f38072))) (q (q (w 0x1a42106c03902de 0x73c14642198072 0x86e54c87f70fae 0x8be1bb83330bd9) (w 0xc24117844103ad 0x8c60868240845f 0x9f2119c2cf0e0d 0x1994324820b027a)) (q (w 0x21ac3d642378072 0x90c11b8ac907c6 0x324228823b173e 0x86c356842d01fe) (w 0x27fc36b8231045e 0x6ea118c039133a 0x10b409b823b0276 0x1ce401c821b0d5a)))) (q (q (q (w 0x7c15b84b10a7a 0x1b5c11882c70046 0x26740af874b13fe 0x6ee086822f0de2) (w 0x1f2117c2bf12cd 0xb1422084b10706 0x2674378800f09aa 0x6ec0e9810d0436)) (q (w 0x1f61848967045e 0x43608c80210465 0x1f64b3830900fa 0x26a208cc81102dd) (w 0x122c1f187831a32 0x1bc442684091022 0x6ee01c83c3085a 0x28a43c187690915))) (q (q (w 0xf0c24783e31142 0x6ec39d811903a7 0x3242eb876f00fa 0x434410871f085a) (w 0x12fc01c831902be 0x10d45bb410d885a 0x1cea08cc4090b06 0x32843ca811903a6)) (q (w 0x10b437886d70f06 0x1c7c0af83e30786 0x18428641198e0a 0x26a43b484350c4e) (w 0x1bc46508d190f2a 0x43421681190377 0x1ce208cc70507c6 0xe435684cd048a))))) (q (q (q (q (w 0x74c18c811883a7 0x46601c8b9f00fa 0x14dc08d878b0e25 0x86e448848a83a7) (w 0x232117c0390fd5 0xc24072408d8072 0x8ce01c81ca8463 0x4c211bc03910ad)) (q (w 0xd22098c15500d2 0x6e42458507040e 0x2e7c39486770e6e 0x1da401c80130c4e) (w 0x4c42ea813b029e 0x1ab4057844f0dae 0x2f1427a41b98e26 0x5540a7811300de))) (q (q (w 0x1b5c00480050276 0x2f240b741138072 0x359c089c1130fc6 0x2bc2278b9f0372) (w 0xe435687130a6e 0x2bc22781128373 0x44e01c8b9f1ace 0x1f3c29a83e30f15)) (q (w 0x8ee0578a0a840f 0xf8c301814d0e6d 0x44c09886270476 0x1ab40dc8b9f040e) (w 0xe4057844f0dae 0x19943cf86d68227 0x86a0dcca0b0ed2 0xdb414a423b8ed2)))) (q (q (q (w 0x176c0e88a73047b 0x140dc87130476 0x113c38f8009001a 0x308c562813b015e) (w 0x1e5c28341b98226 0x4ec0aa87690372 0x44e0898ac51846 0x1da40a28bc30915)) (q (w 0x1ce400086d70cca 0x328407d80990bb6 0x2bc00281130136 0x44c07d87688373) (w 0x1b0c5e485668477 0x2072123c5370483 0x1c7c123883f0fe6 0x49431342478d86))) (q (q (w 0x199443581430dae 0x1c4c55d81128493 0x8f43fe821a84a7 0x94c1cf82470e76) (w 0x3284057871f0492 0x44c07d8665000a 0x86e11d81b90d5a 0xfe426082fd1201)) (q (w 0x2f24079871f1776 0x72c072423d8072 0x2f2411e8713040e 0x44c07d80051942) (w 0x86c11d81b90d5a 0x359a089c0170072 0x6e601c8b9f1406 0x72e3b489a90915)))))) (q (q (q (q (q (w 0x5d210dc13b0819 0x199427a80f50eba 0x436b85730456 0x5d60dc816e81eb) (w 0x8ee01c871f0ae6 0x74a0e5cac30395 0x1d5c38f423d8a6a 0x86c0e942478072)) (q (w 0x8ec29b85350e26 0x1ab421681f483a7 0x1c4a11dca0303a6 0x5443cb823b0f8e) (w 0x280c08986490276 0x2e7c03b827c8477 0x14cc3c1854f040a 0x1c7c11d840d0e26))) (q (q (w 0x1b5c50187050226 0xe40e986ad0002 0x74e2dd822880ef 0x15cc0dc807702dd) (w 0x3d203bc0390e3e 0x1dc08986490182 0x8f412340f58e3e 0x1dc07a86ad1352)) (q (w 0x27a03bc1b90226 0x5d204fc1050a6a 0x1dc361809f00fa 0x90c5c5409f8072) (w 0x414004800d000a 0x81413e80770d86 0x27c356844d00ea 0x1b0c00287db0276)))) (q (q (q (w 0x1da204fc03900ee 0x1ddc245873b0c16 0x1c7c00081cd0f06 0x27c56180770d86) (w 0x1e0c3bb40f58226 0x72c30589af0e76 0x3d407b8ac10892 0x1404f87131586)) (q (w 0x44c38f8009001a 0x1de03b86c3020a 0x202204fc1e70d59 0x1f401340f58072) (w 0x2f2207bc99d1792 0xe40d5407d80fa 0x5be01c81ac8227 0x35020bac03917e5))) (q (q (w 0xe421b41ab8072 0x72e01c8422835b 0x178a11dc0391895 0x4c2f4423d8026) (w 0x78e00981e2848f 0x2e7a124c039136d 0x4c1be42538072 0x9ae01c886c84b7)) (q (w 0x5e2138c0391685 0xe43a241798072 0x9d601c85bc84e7 0x1c6a13bc0390cf1) (w 0x4c1ec42798072 0x91601c82448027 0x106a13dc03913a1 0xe41a9427d8072))))) (q (q (q (q (w 0x5ee01c817a84ff 0x4a2141c03908c1 0xe442e41298072 0x71601c81c4850f) (w 0x572146c0391085 0xe40d0415d8072 0xe601c80968343 0x19943b485ab0dad)) (q (w 0x1bca04bc25f04b2 0x25e39d80970d7e 0xbbc178831d0e5d 0x25e3bb8096851f) (w 0x2a5214ac96701c9 0x50c36b8627037a 0x199409d89a910d6 0x6ee0dd8704852f))) (q (q (w 0x10b42d784d9021a 0x88409d80971586 0x22612a80890526 0xa5c03cc0ff00f1) (w 0xa0c09b42978276 0x16bc2608ca119d6 0x2b0c12a823f085a 0x1ab4274818d01ee)) (q (w 0xeea07bc3c30002 0x26345618123024e 0x140c144818d047e 0x3dc145855d0fd2) (w 0x22414b80970786 0x3de48080e48113 0x6ea091c4c101c9 0x2e421685af09b2)))) (q (q (q (w 0x20443a68272824f 0x17b403580890ed2 0x1dc68c88330272 0x1c7c000842d0de2) (w 0x434650812700fa 0xe601c80e480d7 0x1b5c43588510f05 0x157c4c1873a8113)) (q (w 0x1cbc178815f00fa 0xd9c50187051532 0x49e38f842d0776 0x10b440881cf0fcd) (w 0x2a64480812701ca 0x462093ca0300fa 0x71c33281010fda 0x49c1e1806b0112))) (q (q (w 0xe12080c10d0e0a 0x404452892706e6 0x1c7c09383c3012e 0x243a080c06b0112) (w 0x2ae438284cd00fa 0x466129806b1022 0xdfc251828f12e1 0x141c19f801303c6)) (q (w 0xe7c39480d1060a 0x236c13740138812 0x1dc2f684350c4e 0x25c00986490416) (w 0x1cec08680890812 0x94c08c853b0abe 0x1ac36b842d0d5a 0x57c382807d0e3e)))))))) (q (q (q (q (q (q (q (w 0x4e08080cb1572 0x201a035c42d0b29 0x10b451a407d898a 0x25e0d98bd48113) (w 0x205a02cc00100b1 0x135417e41018a5e 0x46629a8692821b 0x692093c4d10931)) (q (w 0x212c072418d8012 0x6ce41f80e4834b 0x6ee3568b570d39 0x3920e3c22f0061) (w 0x1f1407241e38fee 0x2b24045813684ab 0x8140008229002e 0x4143d8825309ce))) (q (q (w 0x1b240e783330fda 0x150423182088117 0x952104c6c9039e 0x8a44258209017e) (w 0x73c3eb87350002 0x22a104c6c90b86 0x170c104833313f2 0x1502045c6c9039e)) (q (w 0x41c082812b1186 0x10b4104c06710be 0x15541df4229839e 0x230c34085f700ce) (w 0x1fb408381050f62 0x8ac04582290a82 0x8a622c87b08117 0x22c0e780c1018e)))) (q (q (q (w 0x153c2e782288117 0x392045c1cf0116 0x8140ba40c799de 0x95624b80e48453) (w 0x1092137c8c50da9 0x41138ccd06ca 0x13741328322844f 0x2524149822700c6)) (q (w 0xcd4474813b04ca 0x89e1e8860880c7 0x392132c98519dd 0x5432685310432) (w 0x2b043834273819a 0x8438f80311586 0x17b405580c90046 0x1dc41f8141024a))) (q (q (w 0x133406889fb0e0a 0xa0e0008253098e 0xd5c0e180a714b9 0x4ec14188d11352) (w 0x94c26384cd01a2 0x2e3c3b587b2814f 0x10bc0348357188e 0x20c403f86d71a4e)) (q (w 0x52c068813b014e 0x29e12984c71096 0x29c3128b1d0c3d 0x524129884b099a) (w 0x191c46a8606814f 0x50421780a7163a 0x2592068c84b0276 0x3cc07f895b0f1a))))) (q (q (q (q (w 0x8403180310e0e 0x8c32381350c86 0x1b443d81ff0192 0x4ec42580d11932) (w 0x10bc00080a70982 0x8e10c863e8043 0x18e41b84c50bd9 0x4ec010826904a5)) (q (w 0x7242df84f88043 0x168c2ce84430882 0x212c31240d19746 0x63c411862b01a2) (w 0xb12068c1bf0526 0x19ac42586630152 0x63c06881430cd2 0xa4c23980dd033a))) (q (q (w 0x208c0df82d3148e 0x168c26082050442 0x844748001002a 0x2a609d854d0276) (w 0x189c068c4c704a5 0x34433240dd8152 0x8405480dd0286 0x182405788348043)) (q (w 0x1a3c09d81411932 0xeac12984cd0c3e 0x1eca054c021014e 0x20c43ec8c99106a) (w 0x50441840dd8276 0x37405a80af0f66 0xeac34780a9029a 0x2a6053813b0042)))) (q (q (q (w 0x5c26688590cb9 0x20da05ac0af04a6 0x236c32e40dd8432 0x37406b8253099a) (w 0x2d61d5813b016a 0x51405a80d71591 0x2a405383ab1062 0x13545b040b5963a)) (q (w 0x3c15185dd0316 0x16a429981a481af 0x1a240c286070fee 0x11b206bc00f01ae) (w 0x50626881730906 0x35c00785dd1b3d 0xaac2ee8141029b 0x50606b800f0542))) (q (q (w 0x14d418481231b3d 0xa942ee81410f4e 0x35e06b87cb001e 0x17b425283ff0f5d) (w 0x135426888370c0e 0x35c3d8814d09b2 0x95c3da40d782fe 0x77c16c812c8247)) (q (w 0x4b60d581750a32 0x44a0a0c24b01c9 0x29c072414d82da 0x400a87cf02e7) (w 0x1ec420487ae82eb 0x10b44c988db0112 0x1e43304185881a 0x5d40a386750aca)))))) (q (q (q (q (q (w 0x51e09f813b085a 0x15cc4dd82590ca9 0x4ec33482450cc2 0x400a813f014e) (w 0x4ec0a384dd028e 0x42e1ed810a828f 0x4fc44285810ca9 0x8ac3f2817282eb)) (q (w 0x4da0a3c14702ea 0x62e21680c30ec2 0x6bc129804312a5 0x18409a8037005e) (w 0x198c178818b0bea 0x51c43489850cca 0x5d444288d10cc2 0x5409d842d0112))) (q (q (w 0xbe501813f0002 0x10b409b8b9106e1 0x27ec31341478276 0x188c31282f10c1a) (w 0x51c02d842d130a 0xbc4748a030c3e 0x23a2017c13b0292 0x8407240418082)) (q (w 0xc2400080150a6a 0x10409d842d00be 0xec0c64149805e 0x1034675822704c2) (w 0x4ec216805f028e 0x89a0bac02f0082 0x15a0c5c1a900da 0x5d41ed8a8b014a)))) (q (q (q (w 0x62c0a4815f0c7a 0x10402f840d028e 0x15e017813b085a 0x1374052c0cd01c9) (w 0x17c01080570f9e 0x4ec216802f0082 0x392017c001002a 0x10b463e40418f9e)) (q (w 0x18241bb83c080af 0x15242168c99065a 0x104c2fa405f8172 0xf0452183770286) (w 0xec64c832d00be 0x1fe453888330a92 0x4ec017842d0172 0x17e09d87c102be))) (q (q (w 0x325a066c5dd16d5 0x1f042d8802b0826 0xbc05c842d1066 0xae478805f0276) (w 0x7aa02ac10f00a9 0x21ec13280e5130a 0xf8c3e782530172 0x17e216854919d6)) (q (w 0x44648e811110c9 0x1e2c1f18ce50871 0x17c00783770132 0x152401d8001002a) (w 0x1fe401588330276 0x51e216802f0172 0x5261958329062d 0xf0c5d6805500dd))))) (q (q (q (q (w 0xa140ce819b0292 0xeec3dd85490076 0x1fe423b82b70782 0x26c20c80b9117a) (w 0xbc21688d51066 0x1ba02ac13b0056 0x239c0cc81970292 0xadc20c80550526)) (q (w 0x26c23b88bd0782 0x20cc2a4803b11aa 0x2e43fc813b0056 0x8202ac42d005e) (w 0x1ec414981ad037a 0x51c3dd82210c02 0x152401d80550056 0x10b401788330276))) (q (q (w 0xec50f87ae8043 0x180401082430a26 0x1eec11080550f62 0x20cc09d85490076) (w 0x51c015802f085a 0x152421682388043 0x4ec01781470042 0x343c0bb89c88043)) (q (w 0x4cc0798a5b06ce 0x324170842d0276 0x84032868f10a2 0x840bd8d008057) (w 0x8417082530f9e 0xf8c675402f802a 0x25c0cf4055885a 0x33ac071850306e6)))) (q (q (q (w 0x80410183d30f36 0x1a3c428802b005e 0x7403280050042 0x10b4064805500da) (w 0x1fbc1e0401d8276 0x7aa015c42d08a2 0x7409b402f9532 0x76064813b085a)) (q (w 0x7419a813b0111 0x2094072401d8042 0x14b4097851a80cb 0xf8c1da825302f6) (w 0x42404d80690f22 0x1b6010807f0d1e 0x38e5e5846503ad 0x54097c20701c9))) (q (q (w 0x133403683c101c6 0x94c09d8069076a 0x1fc05c842d0d1e 0x84084809b0132) (w 0x2e4216813b026e 0x9b2034c02100fe 0x541da84cd025e 0x4ec0348c710262)) (q (w 0x10b43478253003a 0x1a6010807f0172 0x1a3c0348061026d 0x10b4010807f0172) (w 0x31c12940698276 0x94c08c881e80db 0x1edc0a586070032 0x10b4099808f081a))))))) (q (q (q (q (q (q (w 0x5400e80210276 0x199a04cc0690302 0x31e01080b910aa 0x330c2398a310bd9) (w 0x127c11284a30ab2 0xdd41c685dd01ae 0x28c07682530f22 0x74010813b07ba)) (q (w 0x31c15a82fb0302 0x3b642a808e81c7 0x4ec063809901c6 0x10b446d80690042) (w 0x236c063409980d2 0x1d6c034842d01c7 0x38c3ad40998132 0xc3446b40e3885a))) (q (q (w 0x57c05984150566 0x31c030804901e2 0x12600e813b0172 0x1a4010813b01d9) (w 0x31e07d87a48167 0x14c06382ad001d 0x10b400e87630276 0x127c34a860680a7)) (q (w 0x14d42ee80d70f6a 0xef40af8311081a 0x4ec059825300a6 0x1d8c0c08015003a) (w 0x10b404c80e30092 0x2da4521405380d2 0x86c3d988550ff2 0x10b43b1801d0042)))) (q (q (q (w 0x1a404c80e30092 0x86c148404980a6 0x10b44468021003a 0x8419a80b90276) (w 0xf02024c0690092 0xbc0244053885a 0x2e45c681328093 0x8409d842d00fe)) (q (w 0x23a00ec049003a 0x21441d583350296 0x4ec0108049003a 0x13fc4f185ec803b) (w 0x1f3400e842d030a 0x2c3c41b87db01ae 0x3240a887db00e2 0x8621688db1442))) (q (q (w 0x1ec2024c0890199 0x57c0da855f13b2 0x93c43485350bda 0x3943da87cb003a) (w 0x23c02480dd04a6 0x10b446d8ba1110a 0x6040a88089081a 0x146431f40218042)) (q (w 0x1aec08d86a28093 0x1c6013867280d3 0x782047c825003a 0x23e0478d27002e) (w 0x1f8a04cc01711b5 0x5c09940b3802e 0x2bc04c8606818f 0x3ec3034099818e))))) (q (q (q (q (w 0x2b2204cc09901fa 0x198c04c80c7802e 0x1b546938d11028a 0x72c39740998276) (w 0x3361aa85d30e06 0x26206bc2610131 0x39c0b040dd82d2 0xec30340e38e92)) (q (w 0x38c0878083010a 0x1bb45fa81210806 0x1ccc1e480510276 0x6f400e83b30442) (w 0x20e04c80d701ba 0x28c07080cd010d 0x1bb406e81bd0106 0x4495808f0276))) (q (q (w 0x20e0288099003a 0x20c05080fb17e9 0x191a028c0d700a2 0x24ac047805102e6) (w 0x14600e80990002 0x23c02880a901c9 0x7404c80011256 0x24ac04781b280a3)) (q (w 0x5ac04c801d0002 0x18409a8137006e 0x50c31280990276 0x144331813f0c8e) (w 0x2bc092806c806f 0x23c56480370c0e 0x191c00e80011256 0x2640a18625027e)))) (q (q (q (w 0x191c00b80510cc6 0xde0288663027e 0x247c09280db03d1 0x33bc0e182ed06ae) (w 0x1c2028c253107e 0x1c8407286c103d6 0x333a028c0510e3a 0x1460008051131a)) (q (w 0x68c00080730d55 0xb74245834d0e5e 0x1460288625006e 0x33ac01d809b0c0d) (w 0x10b42a487911066 0x263439983c90e22 0x14602883c302ae 0x1ce381827d0e69))) (q (q (w 0x1c60f580711049 0x1cbc19d81bd1231 0x141428c82dd0c4a 0x144323803715a6) (w 0x141a041ca030e06 0x278c397834101b2 0x435580370a6a 0x20c2168a030e06)) (q (w 0x98407e818c8107 0x20c072408582a6 0x94c5018cef00e2 0x17ec22380e48107) (w 0xc0c1c3817d047a 0x122c2e384e505ae 0xf5c10780d50852 0x333c12980370e4e)))))) (q (q (q (q (q (w 0x14432380830e66 0x1c0a043c0010d56 0x3fc30380b10a0a 0x54c099862501fa) (w 0x1c4421684570042 0x1c404380ab015a 0xf5c00086ab0cc6 0x14432380830e66)) (q (w 0x20c0c48732810f 0x14601b80510c8e 0x21c028840b0e39 0x20e3fb828c80a3) (w 0x190432180d104ed 0x10b460b848f085a 0x223a043c42d1266 0xd0c24780ef0756))) (q (q (w 0x18f429085f3101a 0x305c3ee86410b5a 0x163a047c3c3085a 0x2b0c25c808f15e2) (w 0x10b44998c17010e 0x23e5d58252810f 0x157410284911586 0xf0c2168c17010e)) (q (w 0x26600086390756 0x18d429b81ed182d 0x26621686410132 0x162c15d81930c09) (w 0x18fa04dc1f904ba 0x2642ac842f1542 0x21c02389090136 0xf0c2168c171266)))) (q (q (q (w 0x200c2ff8ac2810f 0x7cc1d1843f03de 0x305c2d680010c72 0x190c204842d0c82) (w 0x10bc31f8047010e 0x18d429b81f28133 0x21c32080990143 0x234a04cc42d0c86)) (q (w 0x4ac083854102e2 0x11c0e7885f020a 0x284216809915b6 0x10b432180870c82) (w 0x26421780228133 0x21c2ba80a48047 0xeac00086350a6e 0x21e21686410046))) (q (q (w 0x13144738af11585 0x10bc31f80870152 0x10b460b80230756 0x21e247809a8047) (w 0x4401881cf0411 0x11c21680230796 0x21e043855e8047 0x8c204cc1e70029)) (q (w 0x9d4368409b8362 0x392050c42d0e2e 0x21bc32f40a38362 0x12ac19d823a814b) (w 0x182c05240a98f8e 0x8c21981ef0e32 0x2962168011039e 0x1ddc02787850e31))))) (q (q (q (q (w 0xb438680a50142 0x11c011842d0022 0x61c16240a18002 0x173412340a58966) (w 0x122c182833f080a 0x1cb410882130f8e 0x10bc16889210cf6 0x11aa055c52f085a)) (q (w 0x2c4c19b860103a2 0x16b421980a5008a 0x29637c842d085e 0x1b1439c84031905) (w 0xeb433482531756 0x14bc052873305e2 0x1f8421782d11242 0x401480ab085a))) (q (q (w 0x31ac01180470142 0x8c216852f1242 0x320c33440298142 0x122c3a084030816) (w 0x296391883d0eee 0x10bc052821703ed 0x1140478bc88157 0x10bc02785ad0882)) (q (w 0x29405581f704ea 0x8c023842f0052 0x19a2014c0290342 0x23e045860b10de) (w 0x14bc490843303de 0x10b403381cf0046 0x1c8c3bb808e814b 0x19a047c1cf0046)))) (q (q (q (w 0x7da055c42d0882 0x73c05587d704ea 0x28401480a5011e 0x8643844029808e) (w 0x2a2050c42f011f 0x10bc11982170b5a 0x1c2a052c42f04f6 0x29410c86bb043a)) (q (w 0x2a6217842d0022 0x2ae2168d5b04a5 0x22c22081ef1a89 0x2a403380ab014a) (w 0xa4050842f03ee 0x402014c047085a 0x39410b82490af2 0x70427840a58a5e))) (q (q (w 0x2ae0a581f68153 0x26cc07240298052 0xa42168128815f 0x71428c8bc88163) (w 0x9d45378675108e 0x1dec01180af085e 0x33621680290062 0x10bc33489f309b9)) (q (w 0x122c16e874116de 0x8c39186db0eee 0xae4220826a81a3 0x2b406ac5ad0752) (w 0x211c06cc20f01af 0x11c06680d10162 0x19421680290062 0x10b401480310ef6))))))))) (q (q (q (q (q (q (q (q (w 0x336217827a8163 0x346014820f1641 0x2c8421680d70061 0x11c050842f01a2) (w 0x2c406680b10052 0x94c5d587388143 0x1d0422085ad008a 0x132058c7230eee)) (q (w 0x1acc22085ad008a 0x1362168031014a 0x13421083f30b3d 0x136216803104ea) (w 0x2c402680d70d4d 0x1dec0238023085e 0xa457c842d0062 0x23c57c80d4809b))) (q (q (w 0x1342178b21015a 0x10b40148031008e 0x1dec1fb80e4809b 0x19cc1ea848a811f) (w 0x1dec011808f04ea 0xa457c842d0062 0x13602680cd009a 0x1b6c3bb80270e81)) (q (w 0x1a72052c723011f 0x1ddc06c80b1881e 0x1a9a066c42d0062 0x29402380cd01b2) (w 0xa401880a1009a 0xf92052c42d0046 0x54c03c40cd804e 0x3342a28bad01a3)))) (q (q (q (w 0xa4050804d0916 0x296052842d0046 0x2c2047c42d011d 0x10b401480230eee) (w 0x23c06c804d0142 0xa401880470046 0x23e02680a1085a 0xb2a058c42f1a7d)) (q (w 0x10240588027085e 0x10b4011808f0916 0x136052804d0142 0x1c8c018804701b1) (w 0x23e21680290d4e 0x134047884b0e39 0x1e4057404d814a 0x4ec3bd86690db6))) (q (q (w 0x29c21680290062 0x1e6026814b027e 0x1e4056820f0071 0xc43bd80a7002a) (w 0x10b402680470052 0xe6038822c8053 0x11632484410089 0x6401185ad0a32)) (q (w 0x11c217863f0c72 0x6401180df0052 0x13601486430c72 0x11203cc42f0c7d) (w 0x16b440780470396 0x9c320864d0a5e 0xc64014842d009a 0x1dda022c02900f2))))) (q (q (q (q (w 0x4011864304e6 0xa4022864f009a 0x2ff2022c02900f2 0x11cc054404d8046) (w 0xcfc202860f04b6 0x192419d833d0686 0x190c28c82dd0916 0x193429780230b5a)) (q (w 0x15d4023842d0c82 0x1e401486390032 0x13432740198052 0x18fa00cc0290032) (w 0xeac00c404d82f2 0x9c45740198052 0x10bc02640798672 0x114323801900f2))) (q (q (w 0xa4320864d0a5e 0x326c61e4019885a 0x10b450781951a16 0x22043e340298032) (w 0x7bc0438718808b 0x44386802d0882 0xb600c842d0062 0x8c026c6bf0abd)) (q (w 0x11400c40798032 0xcec507873a808b 0x6403c82dd0a32 0x1c2a043c0230eee) (w 0x8c3bb808700f2 0x1140164087808e 0x21c6db802311fe 0x2ac016c42f008e)))) (q (q (q (w 0x123c133865a808b 0x72a043c019085a 0x1e0c36786dd0aca 0x88c01480870296) (w 0x1fc02280150a6e 0xecc5ae8047085e 0x7ea022c42d005a 0x11c17387e5004a)) (q (w 0x23e23d82d2810f 0xc8c14940a18b5a 0x26401840a584c6 0xb40008087085a) (w 0x2841198019008a 0xb409d80450032 0x1e4327402d885e 0xa4220822303de))) (q (q (w 0xeac216842f024e 0x64023802d0c86 0x192421780488053 0xb41d580230052) (w 0x1ddc026864e8053 0x11c01686430046 0x72c32440238032 0x18d429b80a1010e)) (q (w 0x10b432080290002 0x8c217863f0276 0x185200cc02d0032 0x26f407240238936) (w 0x5e00b80188053 0x1a8c3298c890d59 0x163412181aa8033 0x1160f38030805b)))))) (q (q (q (q (q (w 0x11e0b787550225 0x278a024c1e70765 0x5c4bb404d802e 0x21e13f86d480f3) (w 0x138a04ccd670501 0x2612050c341025a 0x12cc16240a7802e 0x2a60b6878f02fe)) (q (w 0x16ba050c4c50141 0x6d405040ab802e 0x26e00e809a815b 0x1c2a057c23501c9) (w 0x64407b40b19aaa 0x35643a86ba819b 0x2a6a06bc15f0abd 0xeda06cc01707be))) (q (q (w 0x88454440db802e 0x37e3bf803681bb 0xda024c01d0091 0x212c02840e19096) (w 0x39e0f986b281c7 0x20a05ec0170179 0x3b605380511096 0x2094077c9010081)) (q (w 0x3b405380a51406 0x3be0c880ee81e3 0x20cc05c805f0221 0x12a02fc0170442) (w 0x20dc3a8861f037a 0x1e2c28b8253131a 0x4382870b00d2 0x175a025c5370022)))) (q (q (q (w 0x1b2404e87b10236 0x1a600b85370022 0x182204ec7510c2d 0x27408d84b50a2e) (w 0x1a412985370022 0x10344428017010a 0x10d2034c5370022 0x1cec38f86270812)) (q (w 0x44442805f00d2 0x252c332405f8a6e 0x1b0c39d80698e3e 0x334025805f127e) (w 0x1440768a0301de 0x5c4f180f1014e 0x17e268808e8097 0x23e359880b0d4d))) (q (q (w 0x1dfa04ec1f30d4d 0xa4c12981b70086 0x1ab41f782630c2a 0x10e00080510d36) (w 0x14a40218ccd0281 0x280c02580a7159a 0x404e40438002 0x374042800e813b)) (q (w 0x92c0088517081a 0x2b3400c809d0a66 0x1acc0b38a03014e 0x5c000804b0086) (w 0x39402f824a8087 0x29c56685290086 0x10e0008a030096 0x2904008815f0f81))))) (q (q (q (q (w 0x461780a50d62 0x435186ad011e 0x12c021801713c6 0x38c07240439406) (w 0x185c443840080bf 0x20fc04140858d86 0x15c40424083814e 0x12c0ab815901ca)) (q (w 0x20143e780a700a2 0x2c9c3d34085802e 0x3ac3d4408f8b76 0x5642d7879708aa) (w 0x12c000808f1406 0x20e00b8083010a 0x280c12984b50cb9 0x1c92042c66b0c22))) (q (q (w 0x1e5c29f870b093a 0x5640a980851406 0x29c02880830096 0x280c21a8704810b) (w 0x54c0428627125a 0x12e025808302b2 0x4e2041c017026d 0x5c0994085802e)) (q (w 0x29600b8134813b 0x2a3a066c0171171 0x5c5c140dd802e 0x3ae00b8c2081c7) (w 0x31b2076c0171795 0x5c62940ef802e 0x3de00b89fc81e3 0x2bd207dc01711b5)))) (q (q (q (w 0x5c6384101802e 0x43e00b88ba8213 0x24a088c01716f1 0x5c1604093802e) (w 0x48600b8ae68233 0x3a2092c0171709 0x5c54140e9802e 0x16600b8058824f)) (q (w 0x20ca094c01703e9 0x1340254017802e 0x4ae00e83b28097 0x384095853700c9) (w 0x292025c04b014e 0x7409d809d13a6 0x405386aa80cb 0x219c353412d8096))) (q (q (w 0x194c0968a030d46 0x1a8400a804302a6 0x10e000804b0d36 0x10c487404b84aa) (w 0x4be0aa80ce825b 0x1aea058c0b10e09 0x130c36a41319162 0x33440d941338dae)) (q (w 0x23a09ac0a70a6a 0xa2047c13503ca 0x1dcc3604029814e 0x220a014c029014e) (w 0x1ad43618253036a 0x56c31841378086 0x1aec09cc43b0486 0x1ad409a81371406))))))) (q (q (q (q (q (q (w 0x4de12986c30086 0x1b242528a030261 0x1ad405386c1026e 0x4c612986c30086) (w 0x1f402e83450579 0x14dc014407d8702 0x6ca014c1310256 0x2092098c7cf014e)) (q (w 0x36a098c131014e 0x42c2af878b012e 0xa407287c90236 0x23c0f2848f0fca) (w 0x4c450180a7107e 0xc204bc043026a 0x36e0f2853701ae 0x17243828a3f0e3d))) (q (q (w 0x25c06d84df0e5e 0x110c09a87e51406 0x29c1298131011e 0x4c43f2883f0092) (w 0x6440d94049814e 0x392047c0a70092 0x1b4a04bc01d0f92 0x1b7450188530bf2)) (q (w 0x4cc04b80430092 0x1240c881e50086 0x2843854097814e 0x14ec024867d1406) (w 0x94c04b81b50262 0x25c01481b513b2 0x8403440db84a6 0x14dc0188a030e0a)))) (q (q (q (w 0x1cbc0d388a9121e 0x79402180db0e76 0x25c02481910052 0xa60538253107e) (w 0xa40958537011d 0x1cd403e862c8053 0xa602680288093 0x1a601480430375)) (q (w 0x250a047c04304dd 0x10c52480950f6e 0x157a04ac029002a 0x34c21d409797aa) (w 0x1d3c10a84bc81a7 0x36206dc21f091e 0x47436e40d988fe 0x1a401080188217))) (q (q (w 0x6650180290d66 0x6d45d588cb1861 0x30bc04c86b102ce 0x10c34e8a0304a6) (w 0x12a034c0290d5a 0x12e50182531ace 0x30c204cc25309be 0x3545d585190a8e)) (q (w 0x2645b2856d1806 0x280c129804b036a 0x146c33d80ac8097 0x10c025873d0a5a) (w 0x9c2025ca0304a6 0x195c02c8ced1ade 0x29c04786d3093a 0x94c0218a030d9e))))) (q (q (q (q (w 0x149c0fe408f80d2 0x2e2204cc0cb03b6 0x280c02186bb139a 0x3562938478815b) (w 0x35408dc07b08b5 0x26409480ad0682 0x6d40658a031ace 0x34e02180d28133)) (q (w 0x1a41298099011d 0x12c3f2890e811f 0x10c04780110a66 0x12e50182531ace) (w 0x1d62047ca1901c9 0x6042ec876d01e6 0x1dc36b88a917ca 0x121c19040998196))) (q (q (w 0x3563828d670f2e 0x3540c0876d0fa1 0x32c01582b90132 0x1b0c02186d704a6) (w 0x12c3df8a0300ee 0x14cc096406980d2 0x1efc5018d670022 0x12e025825300d2)) (q (w 0x1b22034c3fb09fd 0x4e435940999146 0x280c04640d593b2 0x251c0a78032823b) (w 0x1ac28b86390da6 0x2a6436a83c307ae 0x1b3c34e86db0a32 0x280c01480430d6a)))) (q (q (q (w 0x30bc14086b080d7 0x4b65018d670052 0xa043cb81810159 0x6d45018d670e12) (w 0x12c129806b025a 0x28633d80a0825b 0x6d409683410502 0x94c6b3804b00d6)) (q (w 0x35bc4a9406b9406 0xce019805919da 0x1a7454c86d50da6 0xa402186b50d9e) (w 0x4e400c412d9406 0x1ac50180290d46 0x660258253025a 0x1aec6aa855f0e15))) (q (q (w 0x276419241319406 0x60422e805d095a 0x57c098813901a6 0x4b40da80191532) (w 0x280c129804300d6 0xcc35a40198096 0x10c34e8a030d9e 0x29c36a40338052)) (q (w 0x1b4c02182530066 0x1f4c28c406b8086 0x6450180290d46 0x2be50180ae81a7) (w 0xcdc50180a90ba1 0x2c4057844109aa 0x359c02586bb05a2 0x290405040a99406)))))) (q (q (q (q (q (w 0x2a40088341036a 0x94c00c806b01a6 0x1a6c06a86a28143 0x6d40258a030052) (w 0x2a6050825300d6 0x36c2018c1d0915 0x355438580ad0262 0x12c50186bb0dc2)) (q (w 0x94c03581b50032 0x262056c0a90142 0x355449940998272 0x4e405b8519015f) (w 0x28405480ad0132 0x12c129801900d6 0x20c0aa845c8153 0x2bc190805b00ba))) (q (q (w 0xd040da80430746 0x1f9408e80990272 0x4403580a1015a 0x94c5018d670032) (w 0x2b428c80a90096 0x33b424389528033 0xbc41d686650302 0x1ab454c871f0e5e)) (q (w 0x1c1436180430052 0x359c120404b9406 0x94c02589a11406 0x121c106405d8032) (w 0x280c6b387050f2e 0x12c008805d0fca 0x17b2008c01904a6 0xeb4332811901f6)))) (q (q (q (w 0x1c7c053872f05e2 0x1c1403b86c30022 0xa400c86ad1406 0x185c03e86c08023) (w 0xce01986d48033 0x6650180190d75 0xce02180330da5 0x6d436983fb1775)) (q (w 0x4a4076816d0226 0x3cc02d803b1316 0x4ec02181090242 0x2542b68029002a) (w 0x440958a031ace 0x43c07d800e8097 0x135402380ba80bb 0x359c09580430096))) (q (q (w 0x16c08480f31406 0x4ec01480150242 0xa1c01b40478022 0x3b40b68047021a) (w 0x48402d803b001e 0x94c6b3807f0212 0x1745018043012a 0x4400a813b0202)) (q (w 0x37c00c40378052 0x7c67687070066 0x94c02d859302e2 0x250c07e81210522) (w 0x1a3c19a84c501e2 0x4ec50180431a02 0xdc0148011002a 0x48409e86488033))))) (q (q (q (q (w 0x17b402e80610cca 0xce03b813b0202 0x5c400f87070919 0x48401d85ed0b26) (w 0x32542438ced0212 0x1b0c03b803304a6 0x280c02180190dae 0xa400880150276)) (q (w 0x3bc01d800e8033 0xce10f81090242 0xeac03f814b00b1 0xce09d81010066) (w 0x250c07e821f01ed 0x10c019868f066a 0x6401480150276 0x18c09140198022))) (q (q (w 0x1c0068a030016 0x44095852f0032 0x532019c0190df2 0x484074820100b6) (w 0x2c10f80b704a6 0x52c31e4037801a 0x2c0318033006e 0x1bc4003800d1406)) (q (w 0x1b3409d8029002a 0x4600c80110086 0x1e9a00cc0e70d4d 0x1340084029812e) (w 0x42019c1070023 0x414008403781fe 0x10e11f80108077 0x42023c25f0021)))) (q (q (q (w 0x964008404b839e 0x16e0e6801080b3 0x4202ec1830021 0x2cc008406b84ba) (w 0x20e3fa801080fb 0x4204ac51f0021 0x1de400840998a82 0x2a659180108143)) (q (w 0x42056cbdd0021 0x1f6c00840af91c6 0x2ce64780108163 0x4205dc64b0021) (w 0x44400840d38be2 0x36e5cb801081ab 0x4206fc3b10021 0x214400840e79942))) (q (q (w 0x346068801081d3 0x42076c85f0021 0x2fa400840ef8f2a 0x3de198801081e3) (w 0x4207dc81b0021 0x179c00840938126 0x3fe3f6801081fb 0x42080c60b0021)) (q (w 0x19c008410589ce 0x9e013801080cf 0x42083c7650021 0x494008407580ea) (w 0x4365c680108213 0x4200dc01b0021 0x22c0084025804a 0x4600980108117)))))))) (q (q (q (q (q (q (w 0x1aca009c67301c9 0x43e35686ab0046 0x772088c4df04a5 0x9fc028411389b2) (w 0x8141e380fc8233 0x3f628c8bab0786 0x284078846700a5 0xb3c2914053818a)) (q (w 0x117c22840a182e2 0x2fe1f18103017e 0x4aa062ccef03c5 0x18400740f181ea) (w 0xa340544103814a 0x1a603486ce823b 0x1a8c329849d0d4d 0xc2411b80e50a6a))) (q (q (w 0x48e167802a8243 0x1bfc38980fd0da1 0x4960a8810881fb 0x47416780c90055) (w 0xc542c7402b8076 0x764048811f1356 0x484080804714a6 0xc2401880d90056)) (q (w 0x372015c0a70896 0x14c42280a10952 0x2ac01580fb01fa 0x33c042402b84a6) (w 0x40c007815500c2 0x1bc5a98084808f 0xae07a802a80a7 0x1aaa034c0690dad)))) (q (q (q (w 0x194c35986ad1092 0x29c11885350d3a 0x8601580310042 0x184042812f0149) (w 0x8607a80208123 0x3b2050c1d901d9 0x14d4087405380a6 0xac3fb8ced01ca)) (q (w 0x86053802104a6 0x1ec441b880b0bd9 0x6c36b40cf8f5e 0x2fe05f81648037) (w 0xf405f80b302c5 0x17644a3884500c2 0x29c2e5871080c3 0x143c38c86ff0e26))) (q (q (w 0x143a030c53300c2 0x7f41028bab00ea 0x18402d80770182 0x112c07e8d1280b7) (w 0x148c2ab80a70a2e 0x5c457280e3003e 0x94c02d8003000a 0x8c429980210056)) (q (w 0x3ac09188708007 0x3945d685331702 0xcc01b803b0612 0x280c01580210006) (w 0x7e07880038372 0x7c010c0b501c1 0x3a44ab40038006 0x1b5c03486db0a32))))) (q (q (q (q (w 0xc0ae401f8d9e 0x1cf41a0811a8057 0xc05180cb01ca 0xc2404783090056) (w 0x8c202dca030006 0x8a407b40619432 0xc2412981b50146 0xac019803b001e)) (q (w 0x184001805b0ee2 0x26a015c1b90006 0xac010802b0006 0x862688b5a8007) (w 0x48a001c04d0005 0x452015c0c90076 0x40ac80a5051a 0x17602e80ae80b7))) (q (q (w 0x33bc3fb805b00a6 0x14e00180a704a6 0x2c4042815900dd 0xc02980090186) (w 0x29c3fb8cef038e 0x26001800104a6 0x1400180010141 0xcc00740098012)) (q (w 0x222007c0090076 0xac004405382b2 0x29c0624009801e 0x94c00480310a66) (w 0xafc004c0030002 0x3c2258112801f 0x3e00480030002 0x17a004cb1d0011)))) (q (q (q (w 0xc429980090fee 0xe001800f0002 0x33bc38580490e75 0x1ec459b80e68013) (w 0x20c06d80ad0c0e 0x42007c03b0066 0xba42af402b9756 0x30bc1264049891e)) (q (w 0x2454369405b8d62 0xc06b405f8886 0x1b3c00180110216 0x21a030c04d003a) (w 0x18440080a703d6 0x1f1c31c406184a6 0x19400280ee80d3 0x1fc19a80370122))) (q (q (w 0x13442940378006 0x184018803700d2 0x6c05680a480c3 0x157c2cd85c08037) (w 0xfec0af86d31392 0x33406f80f306ce 0x1d404c80ff020a 0x184129882f0196)) (q (w 0x2ec04b40658006 0xc025848f01f2 0x22c02f806680d3 0x1b5c05386d500d2) (w 0x19403086cf0006 0x74c0ea405f809a 0x2640fe80051186 0x12c08380cb00ea)))))) (q (q (q (q (w 0x1413c86d0800b 0x17c36d80a7009e 0xc0308253105e 0xc00e802a800b) (w 0xae37a8253000a 0x74247815f0059 0x94c0018011036a 0x12e00e8baa805b)) (q (w 0x6429c82510875 0x84c33786a90d66 0xe7c1298d670416 0x660018011003a) (w 0x6432785cb0c8d 0x4429d82530096 0x14053802d0006 0xc008801d1166))) (q (q (w 0x12200cc253000a 0xb600c80030446 0x20ac31a833903cd 0xda429b84de8093) (w 0x27a024c0490d46 0xb40248d670bc2 0x146b380a7006e 0x6600c803104a6)) (q (w 0x2eac14a402b8056 0x1bd4015877d006e 0x94c6b380a70032 0xc049804d000a) (w 0x57c37940059406 0x29c03840198006 0x16400c402b800a 0x3ba00cc0ab09b2)))) (q (q (q (w 0x218c001851700ba 0xb600c80d1175a 0x141c06780530f2d 0x136401680330076) (w 0x3445d6804d0156 0x132c00080450032 0x94c00280a700a2 0x46400240198056)) (q (w 0xac00c87cf04a6 0x30bc2834019814e 0x102c055804d09b2 0x406886530d4e) (w 0x6600c80050057 0x29c070807103cd 0x400c80150256 0x4e46af4005800a))) (q (q (w 0x94c05584d912ce 0x13401c86730006 0x7c44cc4019814e 0x64053803904a6) (w 0x2a4c3d44019809a 0xa431884550622 0x136406b855f00d6 0x1424780ab0176)) (q (w 0x22d400440298006 0x194a004c1b500e6 0x14dc49585771092 0x35400d40098012) (w 0x1d4430c8155018e 0x94c36a86d70dba 0x1b800a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1581239),(1,1589363),(2,1589400),(4,188590712389020885827565194303546550486672967119413295),(7,9298240005715929555078),(8,131955824672880),(9,138554169540718),(10,12214255649),(11,118210453258393),(12,106664842715168),(13,9298240005716064075840),(14,1761313),(15,74962256221649571884302368),(16,1085491768299274374),(17,55011438017770938809368624),(18,13087236210),(19,16980295873),(20,16980582594),(21,12952453152),(23,1761403),(24,14362787926),(25,1269899),(29,1269907),(32,136347630026807),(33,12617859226),(34,963870384003596343),(35,64684689505823064528658566),(38,241),(42,1121514514984067207),(43,14497276099),(45,41210936157723575162122937133405954080),(49,8855364977177434046575),(54,128656685875318),(60,1974507),(61,119304595562528),(62,10738671763),(64,7600878292671528353824),(66,10335993998),(70,1080977168454828079),(74,124258908299378),(76,100616455241842),(78,10738679958),(82,10738679950),(83,235),(84,100065961099318),(85,238),(94,118761685459079),(99,10268844167),(104,1581213),(105,12953321617),(112,15704383521),(114,8188248174),(119,873782999367336050),(127,12282183794),(132,139101241344157),(134,105563519238177),(136,67078129066049),(137,124259244040374),(138,819735406262214710),(139,968354193495605302),(146,139101241319569),(147,136903627710614),(149,704545),(175,121510464962674),(243,67077591982135),(279,67077927714903),(297,46),(358,8855301925679783215136),(432,131955422773392),(509,105563586011200),(524,16913244316),(699,1135024766056366199),(724,13087727702),(732,66526628208672),(758,1080944184179867760),(825,16913350779),(839,105563586428961),(958,136353804632183),(971,131955220938833),(974,118210453250190),(992,139102986444960),(999,16643973175),(1039,968391028141899890),(1055,16108044399),(1058,968374534997622918),(1120,873798944232194186),(1126,15705071739),(1159,864758206584176687),(1173,1053959972763656298),(1281,207),(1494,16912711773),(1715,131955220668463)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577738 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0xf8c05e800f0139 0xb600280290172 0x14dc05481150149 0x1403e80c70222) (w 0x24ac0118576806f 0xc401b81110a6e 0x6c0da8019005a 0x8e12980a70052)) (q (w 0xf418b819d0085 0x3bc042803f006a 0x49c40f800f056e 0xc05c83e3017a) (w 0xc2007c029000a 0x1e5c1b0800f0012 0x55400d82530032 0x14011814f0832))) (q (q (w 0x2650180a70052 0x2435680110089 0x6400180a7107e 0x3e3be890e8013) (w 0x7e0048a03003d 0x16e4166812507f5 0x1b6c00f80310792 0x1f3c02d401f8012)) (q (w 0x94c0088a03011a 0x4600480190006 0x3a011c77d00d9 0x20fc00c801f0022) (w 0x3e1298009014e 0x136400d80110045 0x24053800f0156 0x11a004c04d0032)))) (q (q (q (w 0x42434780c7021a 0x2409d807d003a 0x29c0708013000a 0x2409580150a6e) (w 0xcc01d88c08013 0x2405b809901fe 0x1f04004c0050006 0x14001815702be)) (q (w 0xe5018009004e 0x140ab80d30011 0xbc020400f8012 0x1bc02a8d670056) (w 0x3c12980170066 0x1600280090f3a 0x19cc07285370101 0xc5d682531ace))) (q (q (w 0x14018800f01a2 0x1605380090002 0x94c6b380a70025 0x4ac00080150a6e) (w 0x13400180050012 0xe15380019406 0x2002c0070001 0xa840004007854a)) (q (w 0x2e00580008013 0x92006c00d0001 0x3e00086e90ad6 0x4ac372807b00ad) (w 0x1b9411780948023 0x17b2009c1170d42 0x1400580010022 0x3c03181e7001a))))) (q (q (q (w 0x34002800b0dc2 0x3c03180130002 0x1400080070006 0x1a82008c00b001a) (w 0x1e44664013812a 0x4a00ac0010022 0x1c00085370a66 0x16a401040078006)) (q (w 0xc0028011000e 0x5407280010012 0x1e437686e10992 0x44a004c0010022) (w 0x400486e5108a 0x2c0068003000a 0x132c05386ec8007 0xc00380e50002))) (w 0x253001e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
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
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h48 h79 h86 h87 h95 h109 h112 h115 h123 h125 h128 h143
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1392 u95 95) u123 123),(R Z2302 u173 173),Z3823⟩,⟨Z402,(R Z1631 u160 160),Z2690,(R Z4018 u87 87)⟩,⟨Z650,Z1905,Z2947,(R Z4104 u109 109)⟩,⟨Z1038,(R u34 Z2122 34),(R Z3201 u190 190),Z1038⟩⟩,⟨⟨(R u65 Z128 65),Z1439,(R u63 (R u48 Z2388 48) 63),Z3907⟩,⟨Z486,(R u98 (R u65 Z1689 65) 98),(R Z2752 u125 125),Z4037⟩,⟨Z723,(R Z1983 u167 167),Z3003,(R Z4130 u109 109)⟩,⟨(R u86 Z1126 86),Z2172,(R u63 Z3240 63),(R u86 Z1126 86)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1499 u95 95) u125 125),(R (R u48 Z2461 48) u176 176),Z3929⟩,⟨(R u79 Z550 79),Z1777,Z2806,Z4060⟩,⟨Z791,(R u48 Z2019 48),Z3079,Z4167⟩,⟨(R u86 Z1224 86),(R Z2222 u123 123),(R u63 Z3273 63),(R u86 Z1224 86)⟩⟩,⟨⟨(R u79 Z328 79),(R u86 Z1540 86),(R u115 Z2632 115),(R Z3951 u109 109)⟩,⟨Z605,(R u98 Z1829 98),(R Z2883 u184 184),Z4080⟩,⟨Z820,(R Z2061 u112 112),(R u63 Z3125 63),Z820⟩,⟨(R u18 Z1303 18),Z2258,Z3633,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1399,(R u48 Z2332 48),Z3857⟩,⟨(R u1 Z417 1),Z1646,(R Z2721 u181 181),(R Z4022 u87 87)⟩,⟨(R Z669 u109 109),(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z4112⟩,⟨Z1069,(R u98 Z2145 98),(R (R Z3224 u125 125) u128 128),Z1069⟩⟩,⟨⟨Z172,(R (R Z1446 u84 84) u90 90),(R u63 Z2399 63),Z3915⟩,⟨(R (R Z511 u66 66) u90 90),(R u34 (R Z1729 u2 2) 34),(R Z2776 u22 22),Z4042⟩,⟨(R u79 Z757 79),Z1991,(R (R Z3016 u90 90) u114 114),Z4145⟩,⟨(R Z1153 u151 151),(R Z2195 u171 171),(R u63 Z3246 63),(R Z1153 u151 151)⟩⟩,⟨⟨Z275,Z1504,(R u115 Z2525 115),Z3936⟩,⟨(R u79 Z556 79),(R u115 Z1789 115),(R u63 Z2820 63),Z4064⟩,⟨(R u48 Z795 48),(R u48 Z2026 48),(R Z3092 u188 188),(R u48 Z795 48)⟩,⟨Z1248,(R u48 Z2229 48),Z3325,Z1248⟩⟩,⟨⟨(R u79 Z335 79),(R Z1549 u90 90),(R (R u115 Z2641 115) u123 123),Z3959⟩,⟨Z612,(R u98 Z1839 98),Z2897,(R Z4084 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2065,(R u63 Z3135 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1350,(R Z2270 u112 112),Z3641,Z1350⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1406,Z2374,Z3896⟩,⟨(R u65 Z440 65),(R (R Z1655 u95 95) u128 128),Z2727,(R Z4029 u87 87)⟩,⟨Z703,(R u98 Z1948 98),Z2965,Z4119⟩,⟨(R u86 (R u82 Z1108 82) 86),(R u98 Z2154 98),(R Z3229 u128 128),(R u86 (R u82 Z1108 82) 86)⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R Z1471 u157 157),(R u48 Z2446 48),Z3920⟩,⟨Z541,(R u98 Z1735 98),Z2787,Z4048⟩,⟨(R u79 Z772 79),Z2006,(R u63 Z3025 63),Z4159⟩,⟨Z1187,Z2201,(R u63 Z3265 63),Z1187⟩⟩,⟨⟨(R u86 Z287 86),Z1513,(R u34 (R u18 Z2560 18) 34),(R Z3943 u87 87)⟩,⟨Z565,Z1794,(R u127 (R u115 Z2837 115) 127),Z4068⟩,⟨(R u79 Z805 79),Z2041,Z3111,(R u79 Z805 79)⟩,⟨Z1277,(R u48 Z2236 48),Z3489,Z1277⟩⟩,⟨⟨Z353,(R u63 Z1566 63),(R (R u115 Z2646 115) u123 123),Z3987⟩,⟨Z616,Z1866,(R Z2910 u128 128),Z4096⟩,⟨(R u115 Z963 115),Z2088,(R u63 Z3139 63),(R u115 Z963 115)⟩,⟨(R Z1367 u155 155),(R Z2275 u112 112),Z3703,(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1418,(R (R Z2378 u109 109) u112 112),Z3903⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1663 1) 34),(R Z2747 u125 125),(R Z4033 u87 87)⟩,⟨Z718,Z1958,Z2990,Z4123⟩,⟨(R u86 (R u82 Z1115 82) 86),(R u98 Z2161 98),(R u63 Z3236 63),(R u86 (R u82 Z1115 82) 86)⟩⟩,⟨⟨(R u65 Z227 65),Z1490,(R (R u48 Z2457 48) u176 176),Z3925⟩,⟨(R u79 Z545 79),Z1746,(R u86 Z2794 86),Z4052⟩,⟨(R (R u79 Z776 79) u95 95),Z2010,(R Z3042 u51 51),Z4163⟩,⟨Z1199,Z2218,(R u63 Z3269 63),Z1199⟩⟩,⟨⟨(R Z295 u66 66),Z1530,(R u115 Z2624 115),Z3947⟩,⟨Z597,(R u34 Z1813 34),(R u127 (R u115 Z2849 115) 127),Z4076⟩,⟨(R u79 Z811 79),Z2053,(R (R Z3118 u123 123) u128 128),(R u79 Z811 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z2247,Z3553,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z395,Z1620,(R Z2671 u51 51),Z4011⟩,⟨Z638,Z1894,(R Z2934 u185 185),Z4100⟩,⟨(R u18 Z983 18),(R Z2112 u109 109),Z3184,(R u18 Z983 18)⟩,⟨Z1381,Z2294,Z3774,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1393 u95 95) u123 123),Z2329,Z3848⟩,⟨Z403,(R Z1632 u160 160),(R (R Z2699 u84 84) u114 114),(R Z4019 u87 87)⟩,⟨Z652,(R u34 Z1916 34),Z2948,Z4109⟩,⟨(R u86 Z1057 86),(R u34 Z2125 34),Z3220,(R u86 Z1057 86)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1441 u84 84) u90 90),(R u63 (R u48 Z2390 48) 63),(R Z3908 u109 109)⟩,⟨Z498,(R u98 (R u65 Z1692 65) 98),Z2753,Z4038⟩,⟨(R u79 Z751 79),(R Z1984 u167 167),(R Z3012 u114 114),(R Z4131 u109 109)⟩,⟨Z1133,Z2178,(R u63 Z3241 63),Z1133⟩⟩,⟨⟨(R u65 Z238 65),Z1500,Z2488,(R Z3930 u109 109)⟩,⟨(R u79 Z551 79),(R u115 Z1778 115),(R u63 Z2808 63),Z4061⟩,⟨(R u48 Z792 48),(R u48 Z2020 48),Z3085,(R u48 Z792 48)⟩,⟨Z1228,Z2223,(R u63 (R u48 Z3274 48) 63),Z1228⟩⟩,⟨⟨Z330,(R u86 Z1541 86),(R u115 Z2633 115),Z3956⟩,⟨Z607,(R u98 Z1836 98),(R Z2884 u184 184),Z4081⟩,⟨(R Z829 u112 112),(R Z2062 u112 112),(R u63 Z3126 63),(R Z829 u112 112)⟩,⟨(R u18 Z1306 18),Z2259,Z3635,(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1400,(R u48 Z2333 48),Z3866⟩,⟨(R u1 Z423 1),Z1649,(R Z2722 u181 181),(R Z4023 u87 87)⟩,⟨Z671,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4113⟩,⟨(R (R Z1075 u81 81) u87 87),(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),(R (R Z1075 u81 81) u87 87)⟩⟩,⟨⟨Z185,Z1447,(R u127 Z2425 127),Z3916⟩,⟨Z512,(R u98 Z1730 98),Z2781,Z4045⟩,⟨(R u79 Z763 79),Z1997,(R (R Z3017 u90 90) u114 114),Z4147⟩,⟨(R Z1154 u151 151),Z2197,(R (R u63 Z3247 63) u191 191),(R Z1154 u151 151)⟩⟩,⟨⟨(R u86 Z276 86),Z1507,(R (R Z2539 u81 81) u114 114),Z3937⟩,⟨(R u79 Z557 79),Z1790,(R u63 Z2821 63),Z4065⟩,⟨(R u48 Z796 48),(R u48 Z2028 48),(R Z3093 u188 188),(R u48 Z796 48)⟩,⟨Z1259,(R u48 Z2230 48),Z3327,Z1259⟩⟩,⟨⟨(R u79 Z341 79),(R u63 Z1557 63),(R (R u115 Z2642 115) u123 123),Z3960⟩,⟨Z613,(R u98 Z1840 98),(R Z2906 u128 128),Z4093⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2070,(R u63 Z3136 63),(R (R u18 (R Z900 u2 2) 18) u22 22)⟩,⟨(R Z1363 u155 155),(R Z2271 u112 112),Z3644,(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1411,Z2375,(R Z3900 u87 87)⟩,⟨(R u65 Z443 65),(R (R Z1656 u95 95) u128 128),Z2732,(R Z4030 u87 87)⟩,⟨Z704,(R u98 Z1949 98),Z2966,Z4120⟩,⟨(R u86 (R u82 Z1109 82) 86),(R u98 Z2157 98),(R u63 Z3232 63),(R u86 (R u82 Z1109 82) 86)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1473 u157 157),(R u48 Z2448 48),(R Z3922 u87 87)⟩,⟨Z542,(R u98 Z1736 98),(R u86 Z2788 86),Z4049⟩,⟨(R (R u79 Z773 79) u95 95),Z2007,(R u63 Z3030 63),Z4160⟩,⟨Z1190,Z2207,(R u63 Z3266 63),Z1190⟩⟩,⟨⟨Z288,Z1516,(R u34 (R u18 Z2561 18) 34),Z3944⟩,⟨Z584,Z1799,(R u127 Z2840 127),(R Z4069 u109 109)⟩,⟨(R u79 Z806 79),Z2043,Z3112,(R u79 Z806 79)⟩,⟨Z1280,(R u48 Z2240 48),Z3495,Z1280⟩⟩,⟨⟨Z383,(R u63 Z1568 63),Z2647,Z3995⟩,⟨Z618,Z1881,(R Z2911 u128 128),Z4097⟩,⟨(R (R (R Z964 u81 81) u84 84) u87 87),Z2093,(R u63 Z3140 63),(R (R (R Z964 u81 81) u84 84) u87 87)⟩,⟨Z1369,Z2282,Z3726,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1426,(R (R Z2379 u109 109) u112 112),Z3904⟩,⟨(R u65 Z450 65),(R u34 (R u1 Z1666 1) 34),(R Z2748 u125 125),Z4034⟩,⟨Z719,Z1961,Z2992,(R Z4125 u109 109)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R u98 Z2163 98),(R u63 Z3237 63),(R u86 (R u82 Z1119 82) 86)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1495 u95 95) u125 125),(R (R u48 Z2458 48) u176 176),Z3926⟩,⟨Z546,Z1751,(R u86 Z2795 86),Z4053⟩,⟨Z777,Z2011,Z3071,Z4164⟩,⟨Z1202,(R Z2219 u123 123),(R u63 (R u48 Z3270 48) 63),Z1202⟩⟩,⟨⟨Z300,(R u86 Z1534 86),(R u115 Z2626 115),Z3948⟩,⟨Z599,(R u98 Z1826 98),Z2859,Z4077⟩,⟨Z814,Z2056,(R (R Z3119 u123 123) u128 128),Z814⟩,⟨(R (R Z1286 u81 81) u90 90),Z2252,Z3582,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z399,(R Z1628 u160 160),(R u115 Z2678 115),Z4013⟩,⟨(R u79 Z645 79),(R Z1900 u109 109),(R Z2935 u185 185),Z4101⟩,⟨(R u18 Z985 18),(R Z2115 u109 109),(R Z3198 u190 190),(R u18 Z985 18)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2297 u173 173),Z3799,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1394,(R u48 Z2330 48),Z3849⟩,⟨Z404,Z1643,Z2700,(R Z4020 u87 87)⟩,⟨(R u79 Z656 79),(R u34 Z1922 34),Z2958,Z4110⟩,⟨(R u86 Z1058 86),(R u34 Z2131 34),Z3221,(R u86 Z1058 86)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1442 u84 84) u90 90),(R u63 Z2394 63),Z3913⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 (R u65 Z1694 65) 98),Z2755,Z4039⟩,⟨(R u79 Z752 79),Z1985,(R (R Z3013 u90 90) u114 114),(R Z4132 u109 109)⟩,⟨Z1136,(R Z2191 u171 171),(R u63 Z3243 63),Z1136⟩⟩,⟨⟨(R u65 Z239 65),Z1501,(R Z2511 u51 51),Z3932⟩,⟨Z554,(R u115 Z1780 115),(R u63 Z2814 63),Z4062⟩,⟨(R u48 Z793 48),Z2021,Z3087,(R u48 Z793 48)⟩,⟨(R (R Z1233 u84 84) u87 87),(R u48 Z2224 48),Z3317,(R (R Z1233 u84 84) u87 87)⟩⟩,⟨⟨(R u79 Z331 79),Z1542,(R u115 Z2636 115),Z3957⟩,⟨Z610,(R u98 Z1837 98),Z2886,Z4082⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2063 u112 112),(R u63 Z3127 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1341,Z2265,Z3637,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1401,Z2339,Z3868⟩,⟨(R u1 Z424 1),(R Z1653 u95 95),(R Z2724 u181 181),(R (R Z4024 u87 87) u109 109)⟩,⟨Z701,(R u98 Z1942 98),(R Z2962 u123 123),(R Z4114 u109 109)⟩,⟨(R u86 (R u82 Z1103 82) 86),(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),(R u86 (R u82 Z1103 82) 86)⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1469 u157 157),(R u127 (R u79 Z2427 79) 127),Z3917⟩,⟨Z522,(R u98 Z1731 98),Z2782,Z4046⟩,⟨(R u79 Z765 79),Z2003,(R u63 Z3019 63),Z4149⟩,⟨(R Z1155 u151 151),Z2198,(R u127 Z3260 127),(R Z1155 u151 151)⟩⟩,⟨⟨Z277,Z1510,(R u34 (R u18 Z2551 18) 34),Z3938⟩,⟨Z558,(R u115 Z1791 115),(R u63 Z2826 63),Z4066⟩,⟨(R u48 Z797 48),(R u48 Z2031 48),(R Z3094 u188 188),(R u48 Z797 48)⟩,⟨Z1273,Z2233,Z3328,Z1273⟩⟩,⟨⟨(R u79 Z344 79),(R u63 Z1560 63),(R (R u115 Z2644 115) u123 123),(R Z3981 u87 87)⟩,⟨Z614,(R u98 Z1841 98),(R Z2907 u128 128),Z4094⟩,⟨Z917,Z2076,(R u63 Z3137 63),Z917⟩,⟨(R Z1364 u155 155),(R Z2272 u112 112),Z3649,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1412,(R (R Z2376 u109 109) u112 112),Z3901⟩,⟨(R u65 Z446 65),(R (R Z1657 u95 95) u128 128),Z2733,(R Z4031 u87 87)⟩,⟨Z705,(R u98 Z1950 98),Z2968,Z4121⟩,⟨(R u86 (R u82 Z1113 82) 86),(R u98 Z2158 98),(R u63 Z3233 63),(R u86 (R u82 Z1113 82) 86)⟩⟩,⟨⟨(R u65 Z221 65),Z1479,(R u48 Z2453 48),Z3923⟩,⟨(R u79 Z543 79),(R u98 Z1739 98),(R u86 Z2789 86),Z4050⟩,⟨(R (R u79 Z774 79) u95 95),Z2008,(R u63 Z3031 63),Z4161⟩,⟨Z1191,Z2209,(R u63 (R u48 Z3267 48) 63),Z1191⟩⟩,⟨⟨(R u86 Z289 86),(R u86 Z1528 86),(R u115 Z2621 115),Z3945⟩,⟨(R Z590 u140 140),(R u34 Z1810 34),(R u127 (R u115 Z2843 115) 127),Z4074⟩,⟨(R u79 Z808 79),Z2044,Z3113,(R u79 Z808 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u48 Z2241 48),Z3496,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z387,(R u63 Z1571 63),Z2664,(R Z3997 u109 109)⟩,⟨Z628,Z1882,Z2912,Z4098⟩,⟨(R u18 Z972 18),Z2094,Z3177,(R u18 Z972 18)⟩,⟨Z1370,Z2283,Z3756,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1427,Z2382,Z3905⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R Z2750 u125 125),Z4035⟩,⟨Z721,(R Z1979 u167 167),Z2994,(R Z4128 u109 109)⟩,⟨(R u86 (R u82 Z1120 82) 86),Z2166,(R u63 Z3238 63),(R u86 (R u82 Z1120 82) 86)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1496 u95 95) u125 125),(R (R u48 Z2459 48) u176 176),Z3927⟩,⟨Z547,Z1764,(R u86 Z2799 86),Z4054⟩,⟨Z789,(R u48 Z2013 48),Z3074,Z4165⟩,⟨(R u86 Z1222 86),(R Z2220 u123 123),(R u63 Z3271 63),(R u86 Z1222 86)⟩⟩,⟨⟨Z310,(R u86 Z1535 86),(R u115 Z2627 115),Z3949⟩,⟨Z601,(R u98 Z1827 98),(R Z2880 u184 184),Z4078⟩,⟨Z815,(R Z2058 u112 112),(R (R Z3120 u123 123) u128 128),Z815⟩,⟨(R u18 Z1290 18),Z2253,Z3613,(R u18 Z1290 18)⟩⟩,⟨⟨Z400,(R Z1629 u160 160),(R u115 Z2679 115),Z4015⟩,⟨(R u79 Z646 79),(R Z1903 u109 109),(R Z2938 u185 185),Z4102⟩,⟨(R u18 Z986 18),Z2117,(R Z3199 u190 190),(R u18 Z986 18)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2299 u173 173),Z3800,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z1395,(R u48 Z2331 48),Z3854⟩,⟨Z405,Z1644,Z2710,(R Z4021 u87 87)⟩,⟨(R u79 Z658 79),(R u98 Z1932 98),(R (R Z2959 u123 123) u125 125),Z4111⟩,⟨(R u86 Z1059 86),(R u34 Z2134 34),Z3222,(R u86 Z1059 86)⟩⟩,⟨⟨Z139,(R (R Z1444 u84 84) u90 90),(R u63 Z2396 63),Z3914⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 (R u65 Z1695 65) 98),Z2761,(R Z4040 u109 109)⟩,⟨(R u79 Z754 79),Z1986,(R (R Z3015 u90 90) u114 114),Z4143⟩,⟨(R Z1151 u151 151),(R Z2193 u171 171),(R u63 Z3245 63),(R Z1151 u151 151)⟩⟩,⟨⟨Z244,Z1503,(R Z2512 u51 51),Z3935⟩,⟨(R u79 Z555 79),Z1781,(R u63 Z2815 63),Z4063⟩,⟨Z794,(R u48 Z2025 48),Z3091,Z794⟩,⟨Z1235,(R u48 Z2228 48),Z3318,Z1235⟩⟩,⟨⟨Z333,(R u86 Z1546 86),(R u115 Z2639 115),Z3958⟩,⟨Z611,(R u98 Z1838 98),Z2892,(R Z4083 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,(R u63 Z3128 63),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1345,Z2269,Z3639,Z1345⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1404,(R u48 Z2345 48),Z3895⟩,⟨(R u65 Z437 65),(R (R Z1654 u95 95) u128 128),(R Z2726 u181 181),(R Z4026 u87 87)⟩,⟨Z702,(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z4116⟩,⟨(R u86 (R u82 Z1107 82) 86),(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128),(R u86 (R u82 Z1107 82) 86)⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1470 u157 157),(R u127 (R u79 Z2428 79) 127),Z3918⟩,⟨(R u79 Z539 79),(R u98 Z1732 98),(R u86 Z2783 86),Z4047⟩,⟨(R (R u79 Z771 79) u95 95),Z2005,(R u63 Z3024 63),Z4158⟩,⟨Z1182,Z2200,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1182⟩⟩,⟨⟨(R u86 Z281 86),Z1512,(R u34 (R u18 Z2557 18) 34),Z3939⟩,⟨Z562,(R u115 Z1792 115),(R u127 Z2834 127),Z4067⟩,⟨(R u79 Z804 79),Z2040,(R Z3096 u188 188),(R u79 Z804 79)⟩,⟨Z1274,(R u48 Z2235 48),Z3488,Z1274⟩⟩,⟨⟨(R Z349 u87 87),(R u63 Z1562 63),(R (R u115 Z2645 115) u123 123),Z3983⟩,⟨Z615,Z1852,(R Z2909 u128 128),Z4095⟩,⟨(R Z941 u51 51),Z2077,(R u63 Z3138 63),(R Z941 u51 51)⟩,⟨(R Z1366 u155 155),(R Z2274 u112 112),Z3697,(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1413,(R (R Z2377 u109 109) u112 112),Z3902⟩,⟨(R u65 Z447 65),Z1659,Z2745,(R Z4032 u87 87)⟩,⟨Z709,Z1955,Z2989,Z4122⟩,⟨(R u86 (R u82 Z1114 82) 86),(R u98 Z2160 98),(R u63 Z3234 63),(R u86 (R u82 Z1114 82) 86)⟩⟩,⟨⟨(R u65 Z225 65),Z1481,(R (R u48 Z2456 48) u176 176),Z3924⟩,⟨(R u79 Z544 79),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2793,Z4051⟩,⟨(R (R u79 Z775 79) u95 95),Z2009,(R u63 Z3037 63),Z4162⟩,⟨Z1192,(R Z2217 u123 123),(R u63 Z3268 63),Z1192⟩⟩,⟨⟨(R u86 Z293 86),Z1529,(R u115 Z2623 115),Z3946⟩,⟨Z594,(R u34 Z1812 34),(R u127 Z2846 127),Z4075⟩,⟨(R u79 Z809 79),Z2047,Z3117,(R u79 Z809 79)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u48 Z2242 48),Z3498,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z388,Z1606,(R Z2670 u51 51),Z4009⟩,⟨Z637,Z1888,(R Z2933 u185 185),Z4099⟩,⟨(R u18 Z981 18),Z2106,Z3183,(R u18 Z981 18)⟩,⟨Z1375,Z2284,Z3773,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1430,(R u63 (R u48 Z2385 48) 63),Z3906⟩,⟨Z455,(R u34 (R u1 Z1669 1) 34),(R Z2751 u125 125),Z4036⟩,⟨Z722,(R Z1982 u167 167),Z2997,(R Z4129 u109 109)⟩,⟨(R u86 (R u82 Z1121 82) 86),Z2170,(R u63 Z3239 63),(R u86 (R u82 Z1121 82) 86)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1497 u95 95) u125 125),(R (R u48 Z2460 48) u176 176),Z3928⟩,⟨Z548,(R Z1770 u51 51),(R Z2800 u114 114),(R Z4055 u109 109)⟩,⟨(R u48 Z790 48),(R u48 Z2016 48),Z3075,Z4166⟩,⟨(R u86 Z1223 86),(R Z2221 u123 123),(R u63 (R u48 Z3272 48) 63),(R u86 Z1223 86)⟩⟩,⟨⟨Z319,Z1536,(R u115 Z2630 115),Z3950⟩,⟨Z604,(R u98 Z1828 98),(R Z2881 u184 184),Z4079⟩,⟨Z817,(R Z2059 u112 112),(R (R Z3122 u123 123) u128 128),Z817⟩,⟨(R u18 Z1299 18),Z2257,Z3632,(R u18 Z1299 18)⟩⟩,⟨⟨Z401,(R Z1630 u160 160),(R u115 Z2681 115),(R Z4017 u87 87)⟩,⟨(R u79 Z647 79),(R Z1904 u109 109),Z2946,Z4103⟩,⟨Z1023,(R u34 Z2119 34),(R Z3200 u190 190),Z1023⟩,⟨(R Z1391 u123 123),(R Z2300 u173 173),Z3813,(R Z1391 u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
