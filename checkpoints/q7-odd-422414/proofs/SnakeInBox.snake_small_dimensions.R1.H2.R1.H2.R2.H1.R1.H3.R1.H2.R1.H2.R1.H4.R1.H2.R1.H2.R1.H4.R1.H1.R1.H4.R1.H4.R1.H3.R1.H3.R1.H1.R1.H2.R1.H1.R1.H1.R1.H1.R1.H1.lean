import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2400012 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 138552290541646) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 2751782921) (lf 62128917192777) (lf 139104597278908)) (node (lf 918828892453707914) (lf 1466419) (lf 103972048106303450790821912) (lf 3342701)) (node (lf 47830836371475) (lf 68723570860077) (lf 531481937547378726) (lf 286750)) (node (lf 3468267126628559306766) (lf 127008023044231) (lf 4501537041969656250418) (lf 113261912113206))) (node (node (node (lf 4764917767) (lf 16643981408) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 133605092925651) (lf 8658067553)) (node (lf 927837190414786698) (lf 7852171315) (lf 120960373571738) (lf 13087408144)) (node (lf 963870385950048390) (lf 4362592315) (lf 62129454243913) (lf 16241279006)) (node (lf 53328528777233) (lf 14564270217) (lf 139104664576213) (lf 786490))) (node (node (node (lf 92919001325703) (lf 133056342933606) (lf 92919001325703) (lf 92919001325703)) (lf 279249568330465294) (lf 14832836821) (lf 3227913)) (node (lf 7674638256168252850316) (lf 4353710855362368126998) (lf 139103053717661) (lf 105563317338136)) (node (lf 972865490711117960) (lf 12953551008) (lf 549498535348551722) (lf 1335392)) (node (lf 811043) (lf 6241787981) (lf 7986798647) (lf 12885770304))) (node (node (lf 10403045515) (lf 97318524526737) (lf 118761685926086) (lf 3178821)) (node (lf 7748434236364146507923) (lf 66524816023577) (lf 63229100089443) (lf 95667980976156)) (node (lf 103914654638235) (lf 1679561) (lf 1892559) (lf 11677491246)) (node (lf 1368103) (lf 423382350740144142) (lf 8389615731) (lf 16107044931)))) (node (node (node (node (lf 1597575) (lf 126458199326806) (lf 1597575) (lf 1597575)) (lf 15637749927) (lf 132505178595529) (lf 1056887)) (node (lf 43432789811215) (lf 32439284424723) (lf 119311441666201) (lf 3162487)) (node (lf 84023517546404981246148614) (lf 68723839311901) (lf 128108608643271) (lf 475166)) (node (lf 18144022470681) (lf 1646665) (lf 134156727894194) (lf 15369420854))) (node (node (node (lf 11208302727) (lf 868453) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 133605092909203) (lf 8658034753)) (node (lf 2951695242168969052172) (lf 12685058227) (lf 14094516378) (lf 126453501706256)) (node (lf 3246771085906328846344) (lf 4228341815) (lf 136904835915977) (lf 12214255651)) (node (lf 53330676293657) (lf 58829174317131) (lf 9298276040563618513076) (lf 868410))) (node (node (node (lf 900812294115631238) (lf 16241279082) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 16443416725) (lf 3293467)) (node (lf 1812127763) (lf 12282380454) (lf 6510338127) (lf 10201333784)) (node (lf 32437673615379) (lf 614467) (lf 62129722712141) (lf 868387)) (node (lf 1859747) (lf 14027432139) (lf 66528440164409) (lf 138551351017536))) (node (node (lf 13624500363) (lf 106114751783057) (lf 118211594469526) (lf 3342661)) (node (lf 99516339658901) (lf 67624059232283) (lf 1089996469384528034) (lf 13087506460)) (node (lf 121506840682645) (lf 1876173) (lf 1974385) (lf 11677728814)) (node (lf 56628540203047) (lf 14027448523) (lf 8255332411) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 1044931881915957384) (lf 1080978823360118984) (lf 1007711)) (node (lf 43432789794823) (lf 100617462112403) (lf 1117012018962530504) (lf 83572547584016)) (node (lf 118207768879239) (lf 106115557073053) (lf 128108608413863) (lf 13825064990)) (node (lf 18144022437905) (lf 14027399367) (lf 68727597867123) (lf 133053121708086))) (node (node (node (lf 13355835527) (lf 16241279077) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 6241820755) (lf 3162371)) (node (lf 114910844559503) (lf 16443220149) (lf 68725987057741) (lf 136349106503696)) (node (lf 88520954929289) (lf 4228309023) (lf 136905372803241) (lf 12885426211)) (node (lf 106113677893777) (lf 13893214411) (lf 8121147507) (lf 16912449594))) (node (node (node (lf 1812062219) (lf 136355548954736) (lf 1812062219) (lf 1812062219)) (lf 62125695688745) (lf 4353854988144777773126) (lf 3260709)) (node (lf 12013707411) (lf 100617260679318) (lf 6375989279) (lf 10201415704)) (node (lf 10537361547) (lf 1663171) (lf 139104396091565) (lf 16241279011)) (node (lf 1482915) (lf 14832771277) (lf 4722911483303528431672) (lf 14362894422))) (node (node (lf 95117487743115) (lf 132504104607917) (lf 66526963769431) (lf 3342667)) (node (lf 954862087519248530) (lf 4501284810151336165402) (lf 893029) (lf 10469810204)) (node (lf 6936696433977169445004) (lf 47834058006599) (lf 16175177937) (lf 11677810734)) (node (lf 100616656707719) (lf 1712209) (lf 4722929499901061333052) (lf 13825212494)))) (node (node (node (node (lf 2617319431) (lf 15435874400) (lf 2617319431) (lf 2617319431)) (lf 58827026554891) (lf 1080978823225868432) (lf 778303)) (node (lf 113809185431687) (lf 1089971177462849698) (lf 14832787611) (lf 95667175669776)) (node (lf 819738705199775878) (lf 139100905906333) (lf 15503777959) (lf 1875998)) (node (lf 53328528793617) (lf 14564335817) (lf 112434676557187076642734132) (lf 548922))) (node (node (node (lf 7305658333200028598407) (lf 16912449637) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433647) (lf 14564368595) (lf 3293443)) (node (lf 114910844690577) (lf 31339772796967) (lf 14832803997) (lf 10939990040)) (node (lf 7969714099905612644488) (lf 4722659250934311682080) (lf 8855486620552901755048) (lf 13825761358)) (node (lf 105563922038928) (lf 1679437) (lf 7986896999) (lf 12885688384))) (node (node (node (lf 5033385995) (lf 138555109113976) (lf 5033385995) (lf 5033385995)) (lf 62126769446957) (lf 119311441748167) (lf 3162419)) (node (lf 14161207443) (lf 35737953542169) (lf 4722803383716721328160) (lf 138548666662936)) (node (lf 51131384569883) (lf 11953940565911115726914) (lf 1135037413527748780) (lf 16912769148)) (node (lf 1482925) (lf 15906480269) (lf 16712106216) (lf 1876163))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 53332287332377) (lf 3178845)) (node (lf 30238650343447) (lf 35738222026797) (lf 1941733) (lf 131951865233436)) (node (lf 8117414155484147122316) (lf 113812943986823) (lf 1085497268139327664) (lf 138550143057966)) (node (lf 127005875298439) (lf 53331750412305) (lf 139104664395965) (lf 13825294414))))) (node (node (node (node (node (lf 1138823) (lf 14362083414) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 53331750363153) (lf 139104060407996)) (node (lf 1171471) (lf 32439284441139) (lf 136903762043093) (lf 3285391)) (node (lf 30238650327047) (lf 68723570860061) (lf 531481937547149350) (lf 1335326)) (node (lf 3468267126628559273998) (lf 7896134315035445444742) (lf 134706483716275) (lf 117659958689846))) (node (node (node (lf 4765048839) (lf 16912449632) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 16309199059) (lf 8658067521)) (node (lf 927837190414786694) (lf 4094107701) (lf 14765670554) (lf 113259361976336)) (node (lf 1253401) (lf 4362592311) (lf 62129454243881) (lf 16643981342)) (node (lf 53330676293661) (lf 15638012041) (lf 139104664576181) (lf 827450))) (node (node (node (lf 110511187370119) (lf 136354877866086) (lf 110511187370119) (lf 110511187370119)) (lf 279249018239107086) (lf 16443449557) (lf 3293449)) (node (lf 7674638256168252850312) (lf 4353710855362368028694) (lf 139103053652125) (lf 13087473688)) (node (lf 1269787) (lf 106115489988768) (lf 549497984988561450) (lf 1876003)) (node (lf 1368227) (lf 7315529805) (lf 7986667575) (lf 131954281152576))) (node (node (lf 13624270987) (lf 132503030849709) (lf 972895731106496662) (lf 3195205)) (node (lf 1220629) (lf 94300641405253634983526424) (lf 106994141352965631956762658) (lf 100066027552796)) (node (lf 121506840682651) (lf 1745097) (lf 1892527) (lf 13087653934)) (node (lf 30239724216359) (lf 423382350740111374) (lf 8389615723) (lf 16107724912)))) (node (node (node (node (lf 1204363) (lf 14362165334) (lf 1204363) (lf 1204363)) (lf 11879653513) (lf 114912858284177) (lf 1056863)) (node (lf 43433863553039) (lf 63225878470707) (lf 136903762043033) (lf 3252619)) (node (lf 100615582834835) (lf 95509714816837451367415836) (lf 128108608643239) (lf 12885426206)) (node (lf 18144022470673) (lf 7047028807) (lf 134156727763122) (lf 126456051843126))) (node (node (node (lf 13355786375) (lf 1876074) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 16309182611) (lf 8657969249)) (node (lf 2951695242168969052168) (lf 12148170901) (lf 1810525) (lf 9664544784)) (node (lf 88520954929301) (lf 4228341807) (lf 136904835915945) (lf 12215148598)) (node (lf 53330676293649) (lf 58829174300683) (lf 9150688575524852891828) (lf 16107044922))) (node (node (node (lf 900812294652502150) (lf 16643981418) (lf 900812294652502150) (lf 900812294652502150)) (lf 35737416622125) (lf 1761367) (lf 3178789)) (node (lf 3422773267) (lf 12282380438) (lf 6510338079) (lf 10201374744)) (node (lf 32437673615371) (lf 680003) (lf 62129722712109) (lf 1335402)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 70926621122649) (lf 13825065027))) (node (node (lf 7453250302387237781643) (lf 132504104607919) (lf 1777753) (lf 3211591)) (node (lf 117108525703317) (lf 2287666513556575436826) (lf 1876069) (lf 113260167282716)) (node (lf 121508719763613) (lf 1876181) (lf 62129722695761) (lf 11677769774)) (node (lf 56628003266567) (lf 14027448519) (lf 8255266875) (lf 16644595832)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 941365585509941392) (lf 1007679)) (node (lf 43433863667727) (lf 133602945179827) (lf 977398781112287384) (lf 85771570872336)) (node (lf 118209782161559) (lf 139101174472877) (lf 15504007367) (lf 14362001438)) (node (lf 35736342749209) (lf 14564270279) (lf 68727329415253) (lf 136351656640566))) (node (node (node (lf 11208417415) (lf 16242221170) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 7852466261) (lf 3187075)) (node (lf 97316510998665) (lf 16443154581) (lf 68725987057693) (lf 138548129792016)) (node (lf 119307817394327) (lf 4228243487) (lf 132506789159081) (lf 12886237248)) (node (lf 106113677861009) (lf 13758980235) (lf 8121147495) (lf 13087801408))) (node (node (node (lf 2885804043) (lf 138554572243056) (lf 2885804043) (lf 2885804043)) (lf 35737416622097) (lf 4353854988144777773078) (lf 3309861)) (node (lf 14161191059) (lf 35737953558553) (lf 4722803383716721393744) (lf 131951596797976)) (node (lf 85772310036618) (lf 1728707) (lf 132507057627309) (lf 16241680498)) (node (lf 1417385) (lf 15906513101) (lf 4722911483302723125304) (lf 786499))) (node (node (lf 112709673787531) (lf 132503030833297) (lf 53332287348761) (lf 3342675)) (node (lf 1237015) (lf 4501284809600976371738) (lf 958565) (lf 15369207836)) (node (lf 8117288054694580748428) (lf 56630687948871) (lf 16175177905) (lf 131953073193006)) (node (lf 127005875314855) (lf 53331750412365) (lf 4722929499901061201980) (lf 13825253454)))) (node (node (node (node (lf 1543626759) (lf 868448) (lf 1543626759) (lf 1543626759)) (lf 96218878664843) (lf 1728595) (lf 576527830432333886)) (node (lf 113811198697611) (lf 1089970077883973778) (lf 14832722075) (lf 100065222246416)) (node (lf 963853893275631750) (lf 864795044384964764) (lf 1044962122311188646) (lf 15435874334)) (node (lf 53330676293663) (lf 15638077641) (lf 139104933028083) (lf 1597498))) (node (node (node (lf 9740205152083120300038) (lf 16913309820) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 26941189349415) (lf 14832804051) (lf 3326211)) (node (lf 6493974569610265067656) (lf 65424767508519) (lf 16980353229) (lf 95667712540696)) (node (lf 972865490711134356) (lf 4722659250934043246624) (lf 9150634525732254580904) (lf 14362001443)) (node (lf 319523) (lf 5436448843) (lf 7986896983) (lf 12885729344))) (node (node (lf 9597722763) (lf 62126769446953) (lf 119311441748119) (lf 3211577)) (node (lf 12013756563) (lf 66524816023605) (lf 4722803383716452892704) (lf 10469228572)) (node (lf 3394471143134332141588) (lf 1646787) (lf 1974503) (lf 100067235512366)) (node (lf 1876141) (lf 8707854109071898132620) (lf 16712106200) (lf 15436636262))) (node (node (lf 112711552868493) (lf 132504104607889) (lf 66526963769417) (lf 3318163)) (node (lf 47830836387863) (lf 35738222026781) (lf 2007269) (lf 133051376877596)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 1990771) (lf 12214288438)) (node (lf 8486285992611741450374) (lf 62127843434513) (lf 139104127525053) (lf 131955220676686))))) (node (node (node (node (node (lf 1204359) (lf 14362124374) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 62128917192721) (lf 1139544861982818492)) (node (lf 17043571204103) (lf 63225878454323) (lf 119311441764505) (lf 3309941)) (node (lf 47830836371463) (lf 68723839311925) (lf 531481387455791142) (lf 11677319198)) (node (lf 3468267126078467915790) (lf 8486430125394151096454) (lf 134706483585203) (lf 12214599734))) (node (node (node (lf 9597689991) (lf 15435874405) (lf 9597689991) (lf 9597689991)) (lf 11879686315) (lf 16309215443) (lf 8658034801)) (node (lf 927837190347636870) (lf 7852204085) (lf 14765605018) (lf 117657408552976)) (node (lf 48929945346057) (lf 4362592303) (lf 108807751488355205353373736) (lf 16912449566)) (node (lf 35736342700049) (lf 8560262142083443769480) (lf 139104933028053) (lf 1876026))) (node (node (node (lf 92919001391241) (lf 138553901154406) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 14564368533) (lf 3244301)) (node (lf 7674638256168252833928) (lf 4353710854812276670486) (lf 1135028616360984732) (lf 113259898847256)) (node (lf 17044376608779) (lf 12953452704) (lf 1941613) (lf 15435874339)) (node (lf 1400995) (lf 5436448781) (lf 113038991888536552793096246) (lf 133053792796736))) (node (node (lf 11476885643) (lf 106114751783081) (lf 118761685926038) (lf 3260741)) (node (lf 46730922074131) (lf 33539064422427) (lf 1035953273856082082) (lf 10469457948)) (node (lf 103914386186389) (lf 1876169) (lf 1695919) (lf 113261375242286)) (node (lf 56628003282983) (lf 423381800648753166) (lf 8389615675) (lf 16241279043)))) (node (node (node (node (lf 1335435) (lf 131955757547606) (lf 1335435) (lf 1335435)) (lf 15637815465) (lf 132505178579089) (lf 1056831)) (node (lf 25840603750411) (lf 63225878437907) (lf 136903762026649) (lf 3187075)) (node (lf 118207768879251) (lf 106115557138589) (lf 15638257863) (lf 548894)) (node (lf 35736342749213) (lf 5973352521) (lf 133605831098546) (lf 12214681654))) (node (node (node (lf 10134610055) (lf 16107044965) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 8929188018558074372242) (lf 8657969217)) (node (lf 97316511015053) (lf 16443154611) (lf 68725987057749) (lf 131951059927056)) (node (lf 84122774184073) (lf 4228341791) (lf 128108608430249) (lf 475171)) (node (lf 88521223381137) (lf 12175202411205714526218) (lf 9298262528114529304756) (lf 16241279034))) (node (node (node (lf 1138699) (lf 16912449642) (lf 1138699) (lf 1138699)) (lf 62125695688749) (lf 48934106488855) (lf 3195173)) (node (lf 5570256915) (lf 100617260679318) (lf 6376054863) (lf 15369175064)) (node (lf 10404098780955983101962) (lf 811075) (lf 110016824881924623227781164) (lf 16107044899)) (node (lf 1384611) (lf 15906480331) (lf 4722911483303528562776) (lf 13826023502))) (node (node (lf 9887797121271134789642) (lf 132503030849681) (lf 53332287348821) (lf 3342663)) (node (lf 954848893111279762) (lf 4501284810151336230954) (lf 827491) (lf 117658213859356)) (node (lf 103914386137229) (lf 1026937276964864194) (lf 62129722499121) (lf 15369355310)) (node (lf 88859811120682653817520134) (lf 13893198023) (lf 2072701) (lf 16913031292)))) (node (node (node (node (lf 873787397950750854) (lf 827488) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827026571307) (lf 1080978823360118928) (lf 974943)) (node (lf 96216999387275) (lf 133602945163411) (lf 1117012018828214424) (lf 9663922192)) (node (lf 118209782145171) (lf 139101174472861) (lf 15504007335) (lf 786462)) (node (lf 53328528793625) (lf 15638012103) (lf 68727329415221) (lf 138550679928886))) (node (node (node (lf 13355901063) (lf 16643981413) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 5973385237) (lf 3195139)) (node (lf 97317584773261) (lf 1098981675319574676) (lf 12839492372788570325020) (lf 85772107743256)) (node (lf 119307280507017) (lf 1581121) (lf 136904835670185) (lf 1597603)) (node (lf 88521156264080) (lf 13893197963) (lf 8121147479) (lf 113262583201856))) (node (node (node (lf 5033287691) (lf 136355683172466) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 4353854988144777674774) (lf 3326245)) (node (lf 10403111059) (lf 66524816023607) (lf 3579091739248066953248) (lf 133051108442136)) (node (lf 1286173) (lf 1859779) (lf 139104127393965) (lf 16643981347)) (node (lf 1482921) (lf 15906611405) (lf 136905641238745) (lf 1597536))) (node (node (lf 112710479093899) (lf 106114751733905) (lf 66526426882073) (lf 3178841)) (node (lf 17044108140563) (lf 1548349) (lf 1876195) (lf 126454307012636)) (node (lf 8117414157133615939732) (lf 98530627489893313900199942) (lf 16175145137) (lf 133052584837166)) (node (lf 100617059360903) (lf 53331750412361) (lf 4722929499900524331068) (lf 15369617486)))) (node (node (node (node (lf 2617368583) (lf 16107044960) (lf 2617368583) (lf 2617368583)) (lf 95669055742114) (lf 12470512450370236071954) (lf 8658067577)) (node (lf 783705509597364358) (lf 1089971177395601554) (lf 14161633435) (lf 9664151568)) (node (lf 963870386017198226) (lf 1135012671898681516) (lf 1908841) (lf 868382)) (node (lf 53328528777241) (lf 14027399305) (lf 136905641320661) (lf 13825065018))) (node (node (node (lf 9740205152083657170950) (lf 15435907174) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 279249568330498086) (lf 16443416787) (lf 3350935)) (node (lf 7674566190327676371080) (lf 65424633258023) (lf 14832738461) (lf 100065759117336)) (node (lf 972861642219094152) (lf 106115489988768) (lf 58830516477995) (lf 14362632278)) (node (lf 352291) (lf 6241755211) (lf 7986896951) (lf 15369502784))) (node (node (lf 10403029131) (lf 62126769446929) (lf 119311441649815) (lf 3277117)) (node (lf 14161240211) (lf 35737953443865) (lf 4722803382616941264928) (lf 10469269532)) (node (lf 3394471143134332141580) (lf 1679555) (lf 1974479) (lf 11677417518)) (node (lf 1876149) (lf 1695823) (lf 136905574121688) (lf 868419))) (node (node (lf 112711552966797) (lf 8855301943827497320616) (lf 53332287234073) (lf 3162467)) (node (lf 47832447000599) (lf 68723839311931) (lf 1892455) (lf 136349911810076)) (node (lf 17044242358287) (lf 127008023109831) (lf 4501537042520553046098) (lf 105565330604086)) (node (lf 8486322024707295297670) (lf 62128917192781) (lf 139104597410012) (lf 133054732320846))))) (node (node (node (node (node (lf 1335431) (lf 15369683030) (lf 1335431) (lf 1335431)) (lf 11342766217) (lf 114912858316945) (lf 1056891)) (node (lf 25840603766799) (lf 63225475784723) (lf 136903762043081) (lf 3342709)) (node (lf 47832447049751) (lf 68723839311917) (lf 15638257891) (lf 12214255646)) (node (lf 1318945) (lf 8486466154191170060422) (lf 134156727894226) (lf 12214640694))) (node (node (node (lf 10134560903) (lf 15436914790) (lf 10134560903) (lf 10134560903)) (lf 12684992683) (lf 14430134419) (lf 8658034785)) (node (lf 1187857) (lf 7852236853) (lf 120960373571738) (lf 9664462864)) (node (lf 48932092846103) (lf 4362592287) (lf 136905372803303) (lf 11678277678)) (node (lf 53328528744465) (lf 1663051) (lf 139104933028021) (lf 15435874362))) (node (node (node (lf 110511187435657) (lf 16107044970) (lf 110511187435657) (lf 110511187435657)) (lf 792729753094504590) (lf 16443482325) (lf 3162391)) (node (lf 1812111379) (lf 100617327796375) (lf 6510338135) (lf 117657945423896)) (node (lf 32437673631771) (lf 581699) (lf 68727060930667) (lf 15436374118)) (node (lf 1466531) (lf 7315628109) (lf 2039929) (lf 136352327729216))) (node (node (lf 13624369291) (lf 97318524493969) (lf 118761685827734) (lf 3293509)) (node (lf 86321931657363) (lf 67624059232299) (lf 8929260084949279064226) (lf 105563585773596)) (node (lf 121508719730843) (lf 1745101) (lf 131956832059566) (lf 117659421818926)) (node (lf 30239724199943) (lf 114912858300615) (lf 8255332459) (lf 16241942642)))) (node (node (node (node (lf 1597579) (lf 133055269191766) (lf 1597579) (lf 1597579)) (lf 15637749897) (lf 132505178546321) (lf 1007735)) (node (lf 25840603750407) (lf 92487031301390908245950482) (lf 136903761928345) (lf 3219847)) (node (lf 100615582834823) (lf 139101174472885) (lf 15638257831) (lf 1597470)) (node (lf 53328528793629) (lf 5973286921) (lf 2007157) (lf 131953610063926))) (node (node (node (lf 11208351879) (lf 16108003440) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 5973385299) (lf 8657838145)) (node (lf 97317584773263) (lf 12685058197) (lf 53332555767837) (lf 133050571571216)) (node (lf 119307280507029) (lf 4228309039) (lf 136905372803273) (lf 1335354)) (node (lf 106113677893785) (lf 12175328511995280900106) (lf 9298276040562678857908) (lf 16643981370))) (node (node (node (lf 1006739467) (lf 133057014022256) (lf 1006739467) (lf 1006739467)) (lf 35737416622121) (lf 65426915254295) (lf 3227941)) (node (lf 10134659219) (lf 12282282134) (lf 6376054815) (lf 126454038577176)) (node (lf 10537361555) (lf 1630403) (lf 139104396091597) (lf 16107462768)) (node (lf 1417379) (lf 13758980237) (lf 4722911483303528562744) (lf 14362001475))) (node (node (lf 86321394720907) (lf 106114751766673) (lf 53332287348809) (lf 3244363)) (node (lf 954862087250813074) (lf 4501284810151336230938) (lf 860261) (lf 10469769244)) (node (lf 121508719730829) (lf 1630279) (lf 16175177961) (lf 126455514972206)) (node (lf 100617059377319) (lf 936862535504150670) (lf 4722929499901061333084) (lf 117661569302606)))) (node (node (node (node (lf 1105927) (lf 1876064) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 1080978823360086160) (lf 974911)) (node (lf 113809185431691) (lf 819754100241744018) (lf 14832787659) (lf 10939924496)) (node (lf 118209782145159) (lf 139100905971869) (lf 127008828350631) (lf 827422)) (node (lf 35736342749201) (lf 13490512009) (lf 112434528969722038816768052) (lf 12885426234))) (node (node (node (lf 13356032135) (lf 16644874360) (lf 13356032135) (lf 13356032135)) (lf 8707709976289488486540) (lf 7852499029) (lf 3227907)) (node (lf 114910844559501) (lf 1499191) (lf 16980353237) (lf 10200793112)) (node (lf 720660063086346376) (lf 4722659250934311747616) (lf 9150666052579048063144) (lf 13825064995)) (node (lf 105563922071704) (lf 927853687049044106) (lf 8121147447) (lf 117660629778496))) (node (node (node (lf 2885902347) (lf 138554706460786) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 4353854987594686316566) (lf 3326247)) (node (lf 12013723795) (lf 66524279136281) (lf 4722803383716721393696) (lf 136349643374616)) (node (lf 51129237069837) (lf 630851) (lf 1080994217999302828) (lf 16644333688)) (node (lf 1876137) (lf 14832738445) (lf 136905574121688) (lf 1876035))) (node (node (lf 95118293082253) (lf 132504104607913) (lf 66526963769429) (lf 3277145)) (node (lf 17044108140551) (lf 35738222026805) (lf 1908965) (lf 10469851164)) (node (lf 8117414157133615939724) (lf 118211393167559) (lf 132507057856721) (lf 136351119769646)) (node (lf 127005875364007) (lf 62128917192783) (lf 139104664527037) (lf 126457662455886)))) (node (node (node (node (lf 2617434119) (lf 16241279072) (lf 2617434119) (lf 2617434119)) (lf 94569476931722) (lf 14430150867) (lf 8658067569)) (node (lf 927820697673220230) (lf 3825639475) (lf 14765670602) (lf 105562780467216)) (node (lf 963870386017198214) (lf 1135011022027194524) (lf 66528037642343) (lf 16107044894)) (node (lf 35736342732817) (lf 15638143177) (lf 136905641320629) (lf 14362001466))) (node (node (node (lf 84122371432583) (lf 131956831289446) (lf 84122371432583) (lf 84122371432583)) (lf 279249568330498062) (lf 14295916693) (lf 3211529)) (node (lf 7674638247921714299016) (lf 4353710855362368127014) (lf 16980353181) (lf 10201022488)) (node (lf 972865490711134344) (lf 12953551024) (lf 549498535348551754) (lf 786467)) (node (lf 417827) (lf 7315497035) (lf 7986798679) (lf 126456722931776))) (node (node (lf 13624254603) (lf 106114751783085) (lf 118211661586583) (lf 3350935)) (node (lf 14161436819) (lf 66524816023593) (lf 1859683) (lf 10940022812)) (node (lf 88521223397525) (lf 1745091) (lf 1974447) (lf 105564793733166)) (node (lf 1026919682631073954) (lf 423382350740144198) (lf 16712007896) (lf 1597546))) (node (node (lf 918828891648401546) (lf 8855234388183685070992) (lf 66526963769369) (lf 3342697)) (node (lf 30238650327059) (lf 68723570860085) (lf 531481937547378758) (lf 138548935098396)) (node (lf 3468267126628559306774) (lf 118211393151111) (lf 4501537042520553046066) (lf 13087719478)) (node (lf 3825541159) (lf 53331750395921) (lf 139104597409980) (lf 136353267253326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1da242dc42508c1 0x1d7a42ec6a704ae 0x1a7a42fc25704ba 0x217e42f869904aa) (w 0x21861fb84c907bd 0x8fa431c39906d9 0x7a42824865810e 0x206428f882090cf)) (q (w 0x21ae23f86ce90d3 0x214440e847f0da5 0x210c435881890db 0x21be1cc849490d7) (w 0x1732438c48906d9 0x1d6a439c51f0b66 0x136a43ac3250646 0x60a43bc19b0996))) (q (q (w 0x66c2658879864e 0x20fc20286a890f7 0x1c7c202869490fb 0x22062d9861a90ff) (w 0xafe19182d5057d 0x220e16481e10a01 0xdb2442c3c910c5 0xb2a443c4070816)) (q (w 0xdbc2284889852a 0x22360f4823c9117 0x1be2447c2550675 0x3cc165489185f6) (w 0x10140d384da9127 0x225e0888466912b 0x22662d985b51011 0x226442185bf1021)))) (q (q (q (w 0x1ddc2da87669137 0x16d42e18792913b 0x20442db8782913f 0x16dc3c5489f913e) (w 0x170442148a18b66 0x8fa450c8a10f26 0x229638488a3842e 0x65c35348a78e0a)) (q (w 0x11c426d48a98336 0x1e7c3d087af1157 0x192c3468658915b 0x119a147c1cb051e) (w 0x7ea32cc3910732 0x140a457c03706f6 0x147c2e948b18a3e 0x22d628c84669167))) (q (q (w 0xcc40ca80f90305 0x89c11485fe916f 0x66c17e83369173 0x6bc3dc48bb8c42) (w 0x22fe18a8176917b 0x162a460c48b0bbd 0x14bc2eb48c38b36 0x1f4439e8014918b)) (q (w 0x23261908338918f 0x1c2a465c2770689 0x1c22466c7150c5e 0x54400a48cf8652) (w 0x18bc3d048d1829e 0x188c41148d38f2e 0x1e6c39788d091ab 0x1d643f6801491a3))))) (q (q (q (q (w 0x1ecc39980148fdb 0x1d043ea80148e67 0x1e6c397801491af 0xd14115831e8e5f) (w 0x8bc1a148d98682 0x129246dc3130c06 0x21c246ec4bb0762 0x133c3f74485890a)) (q (w 0x4c0a948718e22 0x133438948df801e 0x127a438c87109a2 0x17f2470c35106a6) (w 0x1e02471c4f909f6 0x1c2a472c7ff0b6e 0x1df2473c321065a 0x1c4a474c7b70b86))) (q (q (w 0x52475c7070b86 0xd0a395c77f0e56 0x23be18988ed84be 0x1edc3c182d51021) (w 0x23ce25d836c91e3 0x1e143c184710f25 0x23de24585da91eb 0x208247cc20903bd)) (q (w 0x23ee3c287b905aa 0x23f640185b51041 0x1de447fc25f03bd 0x1de2480c83b0eb2) (w 0x77a480c90104ca 0xd6239ec8070e7a 0x13ec2ff49038cc2 0x1d640ef490589f2)))) (q (q (q (w 0xc4c1a147599076 0x1e7c2da87ae9077 0x1c4c2da8722920f 0x242e2db87229213) (w 0x18f60e5863d0ca9 0x128a32ac3b50949 0x166c2ed490d81b2 0x133c2638714921f)) (q (w 0x23fe13288fe9223 0x177c27d859f11f1 0x162247cc1c30bb6 0x1e7a489c4f509f6) (w 0x119248ac7a1098e 0x71c1684917884e 0xd4c23449198386 0xcbc3af491b869e))) (q (q (w 0x1f1c2d887c4923b 0x1df42db87c6923f 0x248e135833e9243 0x214a492c59b0b11) (w 0x175a493c77904d6 0x187441049298b36 0x189c391461d8c42 0x18ac410492b8e2a)) (q (w 0x189c3e3492d8c4a 0x18a4410492f8f72 0x1e4a497c92f0c5e 0x20ea498c7850c4e) (w 0x208c3b481df11fe 0xd0a41dc741102e 0x24d6189893384e2 0x24de0e181c70591)))))) (q (q (q (q (q (w 0xb221c3c34f070d 0x23fc12289398552 0xcb43ae493b926e 0xcac384493d8e0a) (w 0x24f649e893f8666 0x24dc0fb893911fd 0x24de1da849e91ff 0x250617e82fb0dfd)) (q (w 0x1bd24a1c5e10c35 0x1eb24a2c7a705f6 0x1c124a3c6fb05f6 0x1d7a4a4c70b064a) (w 0x25264a483270666 0x252e38d88b10e3d 0x1c9e39387630029 0x5248cc9190029))) (q (q (w 0x1c4a39cc7cd0e72 0x253648888030996 0x253e40c84cb0e35 0x254639084e10e39) (w 0x132c40f84e11035 0xaac078495392a2 0x1c64265881692ab 0x1d04265870292af)) (q (w 0x256625e81728e83 0x252e39185b31295 0x256e40c86271085 0x257627a84fb0b0d) (w 0x7ea4afc3330481 0x16e440741fb8386 0x51c37a49618b7e 0x21424b1c7a70e36)))) (q (q (q (w 0x24b6496881d0c4e 0x259627b84fb0bb1 0x259e3b384710eed 0x10661b183670831) (w 0x25a6181821705e1 0x15024b5c28b05dd 0x107c231496d8a8e 0x25be23f85d088c7)) (q (w 0xdb24b8c5470bdd 0xa2c2bf4973883e 0x25de124823e92eb 0x17d2459c60b1165) (w 0x85c12149798606 0x25f6346863092f7 0x25fe0e580010c96 0x260640d84cb0e39))) (q (q (w 0x9024c1c5910e45 0x260c39249858492 0x18cc31880009307 0x18ce14082c48c63) (w 0x17d24b7c2d712dd 0x163c2f849878a8e 0xb0e16b82c29313 0x13124c5c8f1066d)) (q (w 0x13842a1498d8876 0x264618f833e931f 0x264e3d782170eed 0x1864308828b05e5) (w 0x265e0f48242932b 0x139e0e484f509cd 0x26663f884d10e29 0xcea4cdc1e90481))))) (q (q (q (q (w 0x132c388499d85aa 0x17f24ccc9990992 0x132c364499f8b1e 0x217443249a18d6e) (w 0x1e1426587069347 0x269e42e823e934b 0x127c4d4c4b711e5 0x18644d387689357)) (q (w 0x235c265870e934f 0xb023a0c741002a 0x9ac38f49ad8516 0x26c61568600935f) (w 0x267e2be8545133d 0x26ce3b484cb0e09 0x14fa4dac3771351 0x106c2c049b78a8a))) (q (q (w 0x26ee21e842c9373 0x180a4dec5450c05 0xd4c25449bf888e 0xe5410849c186a2) (w 0x94c35649c3872e 0x8e412a89c58ee6 0x271642f89c4938f 0x8f2459c6151165)) (q (w 0xec41b649c9842e 0x273621284a89397 0x173a4e7c3030dcd 0x11041b649d18a3e) (w 0xf4432c846513a7 0xbc01b83ee93ab 0x27661bf846893af 0x276e30c86150585)))) (q (q (q (w 0x128a4eec28105a1 0xaa418d49df8796 0x278e14082f293c3 0x14fa4f2c1e90a01) (w 0x7a44ed499f933e 0x279e10685de93b7 0x524f4c6191145 0x118235cc6c30d72)) (q (w 0x163c2e843eb87d6 0x25f433046c38b16 0xd024bec3590002 0x27b614b89eb8552) (w 0x25fa4f7c56309c9 0x16ba141c2830512 0x52144c5f90562 0x137c2c441cd839a))) (q (q (w 0xd14115834093e3 0x27d617a860293e7 0x9fa4fbc4430bf9 0xd142ec89f3041a) (w 0x27ee2cd85fc93f3 0x1f22272c4f509c9 0xe0a4fec6210c5e 0x101426d43838726)) (q (w 0x2806212846493ff 0x161a44bc485112d 0x108c2518a03888e 0x281e17d88c8940b) (w 0x2826234839308c9 0x282e3ad80870d35 0x5fa506c61102fd 0x28464e68a0f8286))))))) (q (q (q (q (q (q (w 0x25ba4efc9df0951 0x3ec0bf496f8b6e 0x16c430d4a13899e 0x127c03383b6942b) (w 0x16142d54a178946 0x18a419b4a19855a 0x15661ea85589437 0x173250ec62d0c35)) (q (w 0xfdc1f04a1f8b1e 0x178c2a3853e9443 0xac1cb804a9447 0x289e0d78340944b) (w 0x5fa514c0890301 0x174a515c32d028e 0x12a516c51f08fe 0x9606280c1004a))) (q (q (w 0x60a517c37d08d1 0x41c0bf4a318112 0x9d41a24a338662 0x28de1fc84da946b) (w 0x186a51cc4ab09ad 0x8140fd4a3b927a 0x28fe18a8340947b 0xb3a520c4b309ad)) (q (w 0x19a41ac4a4383e2 0x29162f2861a8cd3 0x1d6a523c03f026d 0x21cc3b94a498662) (w 0x292e28f84fe90e7 0x1dba526c5bf0c35 0xd4232487390e6 0x9dc19f4a4f88c2)))) (q (q (q (w 0x293c1c2846094a3 0x29562c785ee94a7 0xb24165803303f5 0xf541e6849e94af) (w 0x296e1fb84d294b3 0x114252ec2fd05d9 0x6643824a5f86e6 0x1982531c69914c3)) (q (w 0x19861ac867d0d1a 0x136a33ec0d90595 0x149c2eb4a65830e 0x29a60bf870494cf) (w 0x27ea535c0f902fd 0x82429c4a6d9352 0x162a538c5df14df 0x1252539c59f0526))) (q (q (w 0x29d623084690226 0x16ba333c66706b1 0x29de2c3858d055a 0x147c2d986250b99) (w 0x29e60cd87048b9b 0x1c1253dc48d0bb5 0x189c3b44a499492 0x29fe14082ec94fb)) (q (w 0x1182540c3d1093d 0x187c30d4a8386fa 0x2a1e2df8a5e950b 0x1dda544c2e11435) (w 0xdbc1f1487390e6 0x139e1aa84e69517 0x13924aac0d112a9 0x71c14d44e58392))))) (q (q (q (q (w 0x7f60e181fc8537 0x16b22d5c4fb0b55 0x72427445ad89f6 0x8760e2821c89d3) (w 0x10b210fc1c5043d 0x71c14e442d86a6 0xe161a78384853b 0xa622d4c4fb0b51)) (q (w 0x71c14b4299838e 0x16be27d85ae852f 0xeda2abc4f90aad 0xd4444243b786a2) (w 0x14de27b8536910b 0x14ea29cc4f70a71 0xcd44e2453b89ee 0x26ee1a989ba938b))) (q (q (w 0xe0a4f7c1c913dd 0x13ec50c4383869e 0xa2622382889433 0x21da457c1c3115d) (w 0xd241d748778c5e 0xeb61a483ac875f 0x1662277c4ef0a49 0x13cc2cb452589e6)) (q (w 0x13c6278854c89e7 0x7b220ec34b0839 0xd1c1ba41ed8376 0x7060e084e286eb) (w 0x25ba271c4cb116d 0x43c521454d8c4e 0x166631588948b2f 0x27fa44ac1c713d9)))) (q (q (q (w 0x6fc14748b78c56 0xa3e48d89d4837f 0x229a4b4c5e512d1 0xc9c45d48a7927a) (w 0xb1619482c49177 0x135a194c4c708a9 0x132426d496f8c5e 0x27b62688a2893ab)) (q (w 0x134a4ffc4cb02fd 0x252c38d4a298c56 0x28b63138a2c9297 0x2521c5c30c35) (w 0x18ec00046398c72 0x18d631a80008c77 0x72a000c6370001 0x19340e546378c96))) (q (q (w 0x193632781ca8c97 0x72a327c6510395 0x198c1ac41cb8ca6 0xd6633283588ca3) (w 0x191a2e2c6890b89 0x1a342e246478d1a 0x18d634786348b8b 0x1942325c68f0c95)) (q (w 0x1a2c32046518d1e 0x634580008c83 0x193a326c68b0c99 0x1a0c1ac464f8d06) (w 0x190e33d864286b3 0x18e2324c67b0c91 0x19ec33346398cf6 0x195e32f86568ca7)))))) (q (q (q (q (q (w 0x5231dc65f0c75 0x74400a41c38386 0x7260e4801483a3 0x520e2c1c50029) (w 0x73c00a41c7838e 0x197e3818014839f 0x52331c7470029 0x1d3c00a46658ea6)) (q (w 0x19ee36f80148ccf 0x52341c7570029 0x1a5c00a46898e96 0x1e00381de802b) (w 0x77a006c00d03bd 0x1cd40ef40118022 0x13b41a681c083bf 0x13b61aa84e48383))) (q (q (w 0x27ba274c4f509d1 0x10f450c468b89ea 0xa2627d82888d1b 0x77a0e4c3550391) (w 0x1c3c32f41df8fb2 0x198e3ed86628cbf 0x199a332c7e70cc9 0x1ba433d46678fc6)) (q (w 0x1a0e3f586828cf7 0x52344c7df0d11 0x16dc15f40158d42 0x1a3e2678a32857f) (w 0x288234bc32b12d1 0x6644f646a18992 0x1ba62d98a2c8dbf 0x22b2381c4cd150d)))) (q (q (q (w 0xa40fd4735922a 0x3400381c68053 0x1d2e2e0861a8e8f 0xbf4464474f8eb6) (w 0x1d5e1d984a48ea7 0x280a3ecc5e30c35 0x10f42c647eb8876 0x15843b248ad8b12)) (q (w 0x25a644e861a922b 0x155a4f7c2e1066d 0x18f2501c6010466 0x156c3b94307860e) (w 0x28860fc82ce9433 0x1c9a339c63b0ce5 0x28b60068011000e 0x27c2519c5b70c35))) (q (q (w 0x142c16449f18502 0xb240fc8726950f 0x2a3e0838182951b 0x272548c5eb0c35) (w 0x45c393409d80c2 0x8141644a93822a 0x27e413f8585152b 0x128a4fcc34513e6)) (q (w 0x284c22981430836 0xe042344a1381f6 0x2a66270857c952f 0x224a54dc0f308cd) (w 0x163c2be4a9d8502 0x2a862c885cc953f 0x1142551c5610edd 0x15743b24aa58836))))) (q (q (q (q (w 0x2aa62f3861a954f 0x3543934aab8ee2 0x29a2556c465149e 0x19c5564a6981e6) (w 0x107c556c49f0946 0x2ac62f4861a955f 0xd141a0822b04fd 0x2ad627084fe9567)) (q (w 0x186a55bc0fb0305 0x186a55cc7670b76 0x2af63b78abb8b72 0x169455fca030bf9) (w 0x2b0e0a184a29583 0x17f2562c1430949 0xe9c24f4ac78b4a 0x2b2e2c785da9593))) (q (q (w 0x16aa566c0df0cf9 0xc42344acf8562 0x17f456786028063 0x66c51f875e959f) (w 0x2b4e2d0858695a3 0x25ba516c76d1459 0xfe426a4ad58346 0x296e52d877289ab)) (q (w 0x130626084c306d9 0x1a02261c20f027d 0x11044fb46818c7a 0x1b8256bcacf13ef) (w 0x2b460c3818f15a2 0x2b662d084210b0d 0x162256dc11308cd 0xef41ef4add8b46)))) (q (q (q (w 0x6c31d43c18782 0x1561f183df00aa 0x2b7e18782751459 0x1a6446d8341068a) (w 0x61c0d181a10ebe 0x109c0a8872691b7 0x32570c49f094a 0xf3c05e4ae3861a)) (q (w 0x2a5e08b8a9695cb 0x163423485170599 0x2a5c39380db022a 0x109424f84a300ce) (w 0x16c43b7875b0eea 0x1ddc30d85b30b6e 0x119a28bc9690956 0xef429f496986de))) (q (q (w 0x109455643c7878e 0x2b9e0a884c4955b 0x1dba574c19b066d 0x145c52d85b30ab6) (w 0x25c228bc7770c36 0x236c37049718b22 0x1dd40898a0091b7 0x186c2db85b10eb6)) (q (w 0x11ac4b3847f0d76 0x1dc228bc7770a2e 0x255409e4aeb8bce 0x2bbe2c785cc95db) (w 0x136a514c3f71451 0x17ac3ae4af187ee 0x296a28bc5170ee2 0x2bce2558a5b8ab6)))))))) (q (q (q (q (q (q (q (w 0x119a46dc8db09b5 0x27fc3824af58702 0x2be607380e095ef 0x37457dc3b70949) (w 0x2bf650b842d0016 0x136228bc5170ed1 0x12e41b64aff8966 0x9ec1a24b01897a)) (q (w 0x2c161fb84d89607 0x267a583c54f0bf9 0x128c252841b074e 0x2c261fb8a18933f) (w 0x2c2e1bd848708cd 0xdb2586c52f0bbd 0x2bd2587c4870906 0x11b42694af5822e))) (q (q (w 0x12341b64b11895a 0x2b0c3474b13891e 0xf444314ac38836 0x14a42ef48638882) (w 0x1d8c0c786e11602 0x2c5625584d90eda 0x2c5e05581250305 0x177c2338511059d)) (q (w 0x65435d8b198226 0x2c760a784a29637 0x2b841d98727084e 0x275623589d495c3) (w 0x65435d848b1571 0x1dcc1fb84db0a2e 0x119a55cc46b0ab6 0x1d7451580f30a1a)))) (q (q (q (w 0x14a41b68ae10dc2 0x2bd4557876d0ec6 0x177c28b87691636 0x16f43b3876f0eb6) (w 0x1dd430d85bb0b72 0x1762557c5170e0a 0x2ae455e4ae18b4e 0x1c143b48775155e)) (q (w 0x145c5848b14955f 0x2bca55cc775157a 0x1dd455c8abd08d6 0x2bac3828769155e) (w 0xe6c2ef4aaf8eea 0x2af615885ac9573 0x4fa575c52b0bbd 0x7542d64af3808a))) (q (q (w 0xc645164b098a72 0x167c2ed4b15862e 0x154c13985789637 0x2c7e11986008aa7) (w 0x161c3b9852709c9 0x11ac3b185d51452 0x161c2ad84e49643 0x9e42a98a2c9647)) (q (w 0xfc41fc85790d32 0x2c8c2cf84d304f3 0x11ac5908a290ee6 0x1db428b8b0f14b2) (w 0x2c8655784250ec6 0x28a2592c4bb13f5 0x16fc3b78a1908d6 0x28a63b48b210ece))))) (q (q (q (q (w 0x11a4590c0f313fd 0x17542c384e50a12 0x122c35d81950ec6 0x2c8c2cf8278964f) (w 0x2c9c4ea83f70ee6 0x1aec0a18705032a 0x2c3c24584a314b2 0x9e63b68763084a)) (q (w 0x161c26f8ac91445 0x19840e049d58baa 0x7061ef8a2306e2 0x1c9c1b8c10f1441) (w 0xe9c252815107bf 0x10e421584930382 0x1d843b5839f13aa 0x1d6c25884ad0af6))) (q (q (w 0x1d9c2df876f0b86 0x12ac25986e104f2 0xfdc28b8aaf1452 0x145a330c7710ed2) (w 0xf7c24949d58bb2 0x128c1b08151029e 0x27542ce8763142e 0x1dbc2e1875b07ba)) (q (w 0x1b8413c87670b7e 0x2abc51484ab0966 0xf7e33087690a2e 0xecc1b6848f0235) (w 0x7e43938151094a 0x17642c282cb0592 0x1d8c1ef84390856 0x1dbc2e1875b0eda)))) (q (q (q (w 0x1b8413c87670b7e 0x2abc51484ab0966 0x286433087690a2e 0x9e43b385bf0ede) (w 0x1da428b8aaf0ef2 0x2c3a13cca290956 0x236a1efc42514b2 0x14ac3b98b1507ee)) (q (w 0x19862ec846b0a4e 0xf7c3b385bf0ede 0x9e42cd89fb0c02 0x1db43b18a290956) (w 0x9e655787690a2e 0x1dcc2c3854714a9 0xe5452985270a12 0x1de43b883dd0ec6))) (q (q (w 0xdb246dc4610956 0x236c2ef49d587a2 0x236e3078aad084a 0x1dcc2a38acb0bdd) (w 0x12ac24f4a198a4e 0x286425881c1074e 0x2abc2bd87610ed6 0x149c3b983f71622)) (q (w 0x2a320e0c76f0a2e 0x4ac1654a2982a2 0x28a40bc817701de 0x163c2c285f105ea) (w 0x12cc370807d0bb6 0x2c6c50c8a2d0956 0x108c1b6842b0a56 0x151c3b1876d0a52)))))) (q (q (q (q (q (w 0x145c0e085270ee6 0x1d6c2ef876f155e 0x236c3b385bf0b86 0x1dc43bc8517155e) (w 0x2abc13c890f0c1e 0x1dc2095c7690a2e 0x2a942c341c18fb2 0x9e63b784e506e6)) (q (w 0x4ac3ecc1c10ef1 0x2c3c1ef8b2491b7 0x11ac52d876887bf 0x12ac33086009433) (w 0x236c2cd87691432 0x1d9c13c8517155e 0x11ac46d859b07be 0x145c557876d0ec6))) (q (q (w 0x1dc05d412b8256 0x19862a885fe84f3 0x26a41b6854f13f5 0x243c46d4a198846) (w 0x4ae28b8aaf0256 0x14e228bca4d0edd 0x65438248db841a 0x295621e836c9453)) (q (w 0x296e04c80970e4d 0x2a36298852703f5 0x15f42c082a10a49 0x2a962d2836c8a4b) (w 0x4ac3b285b91545 0x24560958914955f 0xdb2560cac106d9 0x2aaa563c9a9158e)))) (q (q (q (w 0x122555c775155e 0x1292557c3450416 0x6d41a24ac99602 0x2c461f3849e9597) (w 0x28b2328c6510cd5 0x9bc56f4b15861e 0x2c5256fc3450682 0x6cc56f4b158626)) (q (w 0x96412d863c95bf 0x2c8e14f81be84b7 0x13ca592c1b10681 0x7ea593c6530d0a) (w 0xb3c09f837f008a 0x122c0c3811308ce 0x1d3c594ca290d76 0x4ac3b285610ede))) (q (q (w 0x145a3a7c7710bc6 0x1a643a787670ac2 0x178c26b84d3080a 0x4ac3b287790ee2) (w 0x145e3bb87730ed2 0x135c51488f70d75 0x2aac3bb85170b36 0xf2c4e9474f8ed2)) (q (w 0x125c50189fa8797 0xfba501c59b0762 0x37c52d8a031116 0x16fc2c385890836) (w 0x1a6448a876f09ca 0x1d9c26983f1080a 0x1ddc28b859b0e9e 0x1da409587650ec6))))) (q (q (q (q (w 0x284228bc7731556 0x1aec1da87051452 0x4ac3b281131526 0x28cc3ad474f81e6) (w 0x28bc3b885e30e9e 0x145c5558769084a 0x1d3e09587650ef2 0x171c3a7889d0381)) (q (w 0x7023a7c5170ef2 0x1de43a7876f0b66 0x2b4438245178a2e 0x145e3b4851709ae) (w 0xa9e1538433164d 0x10ce214811508c9 0x1d3e210859d0b0d 0x1d7c08989f908c9))) (q (q (w 0x28a453c8b290d76 0xa9c2f7488b830e 0x13641c683fd0bea 0x1d9c3b885471116) (w 0x183c2e085bf0eb6 0x1dcc2bd87610ed6 0x7043b7877708d6 0x4ac3b28779122a)) (q (w 0x243c28b8aab0ed2 0x145c2358aab0eee 0x1d6c1be8ada854f 0x1f642d985b70ede) (w 0x171c4b3847f0d76 0x145c095876508d6 0x2ab22fac2a70ed2 0x1db43b1885b136a)))) (q (q (q (w 0xa9c2e389670bea 0x4ac3b2851708d6 0x2a9a153caab0ed2 0xa5a153c2a70256) (w 0x178455d45178552 0x1dd409587651546 0x2c844ec45f58ef2 0x50c0a787050e4e)) (q (w 0x12ac21289370946 0x4ac3b284b30dc2 0x1da415387790bea 0x1b862158b1c8beb) (w 0x24543b785bf0381 0x7063bc85f50ece 0x17d606e80d5145d 0x1c9e1b3854f159d))) (q (q (w 0x21ca3b5c52b0bb1 0x2bda3ecc58f0b36 0x21ce0a18a2f01e6 0x12541bb8a6908d1) (w 0x121443984e515b2 0x127c25183b10286 0x1d8c556842507be 0xa9c25587690eda)) (q (w 0x4ac3b281c11556 0x11ac487896690e7 0x1d742f582ee9117 0xa042ab88dd0286) (w 0x18042c482f50466 0x1dc409587650bfa 0x222c272855d0fb2 0x7045558873122a))))))) (q (q (q (q (q (q (w 0x1da409587650ec6 0x1dda0e0c2a70956 0x16cc3b3875b1652 0x186c3b785bf0b82) (w 0x1a643b885e30ac2 0x4ac3b2877914c2 0x1d7a095c7690382 0x1aec382819b15be)) (q (w 0x1da40e0812b1452 0x4ae0e0876914c6 0x11820e0c89b0c35 0xb22153c3770852) (w 0x169c2ed46998502 0x1c162d386008d77 0xdb458a83d50bfd 0x1d8c1cf85310baa))) (q (q (w 0x2a923adc4410eda 0x2c5430186010a9e 0x1db43b1852f0a62 0x17fc223836c8ebb) (w 0x14c43ae8b1507a2 0x1db43b1839b0aee 0x1d962fb833e8aef 0x14c42ba8b15067d)) (q (w 0x9dc5708a2c8fb3 0x1d942ec487384e2 0x218c2eb476590e6 0x168c300488b8bfa) (w 0x21cc3b28578913b 0x1d923aec75d0ecb 0x18bc3af875d0eb6 0x18ac3b986270eee)))) (q (q (q (w 0x285a3adc6210ef2 0x1d762a7836d0872 0x1dbc3b8841b1531 0x156c3ba858f093e) (w 0x2b1c4fd85fd0792 0x1d6c1cc88630eba 0x18843bb87730ef2 0x1db43b186270c56)) (q (w 0x1da409586090c0e 0x18ac2ae87728eb7 0x1d6e3ad812b0ed2 0x1dcc3bc87d90ec9) (w 0x18ac310875f0eee 0x4ac3b4862f0c4e 0x1de431087688ebb 0x15dc2ef47638256))) (q (q (w 0x1d8c3ad862f0ebe 0x4ac31587730eba 0x29f43bb45778ed2 0x17fa095c12b0aee) (w 0x92419f4577845e 0x1d7622185ac8eb7 0x12cc2f947638bb2 0x1db649e812a8ecb)) (q (w 0x119a3b7c40509b1 0x28e4252477186fe 0x1f661c989a88ef3 0x136a439ca8b08cd) (w 0x178c4c3491588fe 0x261e049818092cf 0x18ea4dac2550671 0x18da4fcc1490296))))) (q (q (q (q (w 0x72a501c24b049e 0x2ac2508c24b049e 0x343954a298b72 0x28be00387890022) (w 0x28ce22184390b0d 0x127a52dc2a90c01 0x28ba530c4a501ba 0x66c3834a2f8f12)) (q (w 0x29a6186834094c7 0x29e6188830d145d 0x5cc0ba823100fd 0x2a2e030874094fb) (w 0x2a4e39189830a99 0x138454989b715ad 0x126c1d386110af6 0x12144d08b0f1302))) (q (q (w 0x255c4a689990762 0x15324dbc4cb0e1e 0x26dc39085870b1e 0x1c8c24e84fd09ca) (w 0xec424289a1161e 0x1c3c4ab894d1332 0x158438d49b78996 0x132c4cc89b71527)) (q (w 0x2a8e4ee89a4936f 0x186410b899505e6 0x26042b289b30c22 0x109439087091332) (w 0x26640a1894d13b2 0x8f410b8708932b 0x260430c899503c2 0x15944d9869504ae)))) (q (q (q (w 0x12944cc855d0e3e 0x1c3c4ab8863080e 0x26644a6837f08ce 0x2a960d086da932b) (w 0x2a8a168c2d11349 0x1864120858103d2 0x95c551c6110c2a 0x275c04180990d2a)) (q (w 0xdfc4ca8aa787de 0x157438f87210836 0x10944a985651366 0x15844a7894d13b2) (w 0x21bc55349959332 0x254c4ca8b0f090a 0x159438f894f1366 0x1c3c4ab855d0ac2))) (q (q (w 0x107c20d837f08ce 0x26644ec84250e42 0xa3c588486f929a 0x11041f5428f88d2) (w 0x1c3c1b6841f093e 0xfae4ab894d1332 0x26dc3a081171349 0x118443184a301aa)) (q (w 0xa3c1f583b507ce 0xdb420f87151332 0x102c4a6870f12ae 0x1d02147c999080e) (w 0x185455a43e781aa 0xfba1f5c7230a3e 0x26561bf89d9005a 0x2a9e0a186970e11)))))) (q (q (q (q (q (w 0x2c0436d84a91302 0x1c942b289b3093e 0x266438789571356 0x25c1f384a89557) (w 0x2aac1bb846907de 0xa3c4cc894d132a 0x2aae10b854087cf 0x12641ed87090a8a)) (q (w 0x25b43924aad8c22 0x2ab403588dd0426 0x26cc4c0895300e6 0xfbc1bb856506da) (w 0x1c3c4ab8611012e 0xa3c4cc8561129e 0xf9c212841f0e3e 0x2641f74aad929a))) (q (q (w 0x109c1f34ab186fe 0x157455643e7929a 0x253455883e70e82 0x2662147c28f1332) (w 0x26a425143e78aba 0x2aee0f08240955b 0x26642b088b3129d 0xf9c38f8ad185ae)) (q (w 0x1184587872308d6 0x266414783b1129a 0x1d0256fc70f12ae 0x2bde4a68115022e) (w 0x268457b8adf1349 0xed423084690912 0x25344cc8377051e 0x184430a899e95bf)))) (q (q (q (w 0x2c5657b89a49623 0x15844a789531621 0x127421284970e42 0x26044cc894d15be) (w 0x26dc58a4adf851e 0xed44a6846108d2 0x254c52549b79332 0x185427e84e515b2)) (q (w 0xdf438d4a4b929a 0x119424187231496 0xdbc1bf874101aa 0x26a420f84a3136e) (w 0x25344ab8adf06da 0xed41d887150e1e 0xf9c38f8999051e 0x2c3c1f5872095bf))) (q (q (w 0x35406d84650b1a 0x288a1f5c4270e1e 0xfac5028a2392a6 0x253c272874106da) (w 0xdbc1be837f06ee 0xe9c387894d12ae 0x1c944cc83b50762 0x26041f3871f15be)) (q (w 0x163439043eb851e 0x2c3c06b87231542 0x109c230846908d6 0x281453b4b158e1e) (w 0x11fc5508721084a 0x288a58ec7250e46 0x268458e8b0f10b6 0x139458a8741112e))))) (q (q (q (q (w 0x1c3c4a6895709fa 0xed41d883a70e2a 0x1c7c14789811332 0xfac56f872507ce) (w 0x288e2b0899889cb 0x253c272849d136d 0x1c5414783eb1446 0x22cc2ae871e851f)) (q (w 0x266457b89a505ae 0x2c3c391846908d6 0x253423084851342 0x2b9a1f5c70f12ae) (w 0xed424f84a90882 0x2534230899907d6 0xfbc4ca809c87d7 0x159424f84a910c6))) (q (q (w 0xfac1d8809d88c2 0x1c3c4cc894d12ae 0x11ac26e43eb851e 0x2c0455386da89bb) (w 0x159424f84a91366 0x2604392870f12ae 0x25344cc83eb06ee 0xfae4cc83eb07da)) (q (w 0x13962ef8b090bb5 0x184430a89830af9 0xdb45878ab89167 0xc0c25989669307) (w 0x1d040a887090db6 0x1294272845b10de 0x260c1b083b107a2 0x1c3c4cc89570c16)))) (q (q (q (w 0x107c21387250e2a 0x260e38f894d084a 0x116c12b8abb1545 0x159404184e51366) (w 0x18641b083b107de 0x109420d84fd1332 0x18f2553c94d083e 0x15944d981e5042a)) (q (w 0x8c2ca83750cda 0x13fc28085410afa 0xf7448886110c2a 0x151c38b87011332) (w 0x165428e85de8b2b 0x2a9c1b68b0f0712 0x13f438789571306 0xa3c34a88b3083e))) (q (q (w 0xf9c38f89810e4a 0x2534212872112a6 0x13922cac3eb0836 0x22cc2ca837708b2) (w 0x107c390895307ce 0x25341f5841b084a 0x19ba1f5c4fd1332 0x152c1d682a10c9a)) (q (w 0x15f42c081e50a92 0x186411e85410a86 0x1c2410b86110c2a 0x1c5c38083dd009a) (w 0x95c21287210836 0x165654f85d68a97 0x1c8c2ca851d0a01 0x26844d281e913b6))))))))) (q (q (q (q (q (q (q (q (w 0x44408b80f308b6 0x26cc2a5874110de 0x18542ae85650e3e 0xa3c34a89990c22) (w 0x1c84213841b1302 0x152e4a6842512a6 0x152c24e84971621 0x2534212872112a6)) (q (w 0x1c8a2a5c3eb1302 0xddc560836d1496 0x128c1d889b706de 0x26644a68957093e) (w 0x152c38783eb0e2a 0x68426e45958e3e 0x12fc1bb86db08c2 0x10142ca84ab1352))) (q (q (w 0x255c30583e70e3e 0x1c543878999129a 0x152c1f5828f0d2a 0x128a0d0c9991526) (w 0x85c2a1428f8882 0x1bbc34b87a087cf 0x127c41181431602 0xddc1f689ab0952)) (q (w 0x1f544a6895708d2 0x15944d981a10996 0x26821f5c9991302 0x121426ec82115a2) (w 0x11844d2846b161e 0x12a41da83ed15ee 0x1f544a6895713be 0x132c4cc855d103a)))) (q (q (q (w 0x1d022a5c3eb0342 0xfbc4ca8595812e 0x255c22e8863013a 0x132c3ea8999129a) (w 0x126c1f580d50342 0x1a5c411409d8a96 0xddc58089a90dde 0x255c3d0809d08c2)) (q (w 0x68426587d5129a 0x26644c085651366 0x137204ec54b0286 0x293c088846b161e) (w 0x2bdc3a083b1134a 0x35404e8937093e 0x157440e83eb0a96 0x1f544cc894d12ae))) (q (q (w 0x208a04ec1a10996 0xfae2a2854715ae 0x2ac4041885d1545 0x13761e983ef13ae) (w 0x2b3c30082330aae 0x17342c785911046 0x207c20f841b1042 0x116423581a10996)) (q (w 0x26cc24e856908b6 0x27421289530aca 0x26642b0894f129a 0x106c26e85fc8a97) (w 0x127422d8459103e 0x10944a985651366 0x26642b0894f013a 0x132c3ea8957161e))))) (q (q (q (q (w 0x2a7c4a6854b0342 0x207c20d86110c2a 0x253c04e842512a6 0x68426589990ac2) (w 0x7a416844dd929a 0x26cc2b0894f03c2 0xa0428089990aca 0x106c30886150b02)) (q (w 0x254c0d084cb103e 0x253c4a6809d084a 0x1502168c9990ac2 0x164c334863d042a) (w 0x14842c0857d0542 0x208c2a382d10a46 0x152c58783b909ba 0x1f4c4ab86110c2a))) (q (q (w 0x106c39f88150faa 0x116c0d084cb103e 0x254c4c085651366 0x253c4a6809d084a) (w 0x1a9a150c9990ac2 0x85c1b684071346 0x1841f787a10732 0x26cc4c082a10e82)) (q (w 0x26644ab86190aca 0x109c0d084cb0faa 0x12744a68459083e 0xfac29f42a1813a) (w 0x12941d383b1161e 0x2604511894f12a6 0x26644ab86110542 0x10940d084cb0faa)))) (q (q (q (w 0x2072150c09d129a 0x266415082d18aba 0x1e82150c1a10996 0x1e821f5c5451556) (w 0x1a9c42e808713d2 0x684265840b09bb 0x2a2a290c9991366 0x1484291c3ef005a)) (q (w 0x109c4cc837708ce 0x148a290c94d013a 0x274213899908be 0xfac1ed4523929a) (w 0x119c1bf874100ba 0x26cc21386110a46 0x10944a9852106da 0x20742b0894f1302))) (q (q (w 0x26642b284a50aba 0x253404e841f0542 0x68426587d512ae 0xf6c20384dc87b7) (w 0x26cc4c0852106da 0x15742b284a5103a 0x132c3ea899912ae 0x253404e841f0342)) (q (w 0x26641f483db8542 0x26cc4a989e487d7 0x15842b2851d129e 0x9c4d283eb074a) (w 0x1d041bb846715ee 0xf6c1d883b506da 0x26644ab86150542 0x109420f84270faa)))))) (q (q (q (q (q (w 0x684265894d013a 0x21a458785de8543 0x27424c88dd0a3a 0x266415087d512ae) (w 0x684265881d129a 0xfae10b87a087b7 0x10944a986150a01 0x13764a7894d013a)) (q (w 0x18f431a82870b01 0x184430a82150432 0x106c39f88150fa6 0x10944a98981103e) (w 0x684265894d013a 0xa1e4a781eb03ca 0x109c4cc80990b29 0x269c290c94d013a))) (q (q (w 0xdd4335866d050e 0xf6c26e81eb09fe 0x1594041881d1366 0xe241bb83ef0aba) (w 0x24444ab86151352 0x132c3ea895307ba 0x15844a784250342 0x27415084971332)) (q (w 0xfac4d34287929a 0x26cc0d084cb1302 0x266416885210106 0x2082168c1a10996) (w 0x1574272881d12e2 0xb441f7837708b2 0x207c20f86110c16 0x158421289810956)))) (q (q (q (w 0x27415084971332 0x132c1438823129a 0xa1e4cc85650342 0x21c4c083eb047d) (w 0x207430c89b310ba 0xdb420586a70812 0x27420f82a107a2 0xa1c3ea8957129a)) (q (w 0x15940d084cb1332 0xf24209409d9332 0xa1e147836c8343 0x2752147c0d7038d) (w 0xa8625484a50876 0x16342c382ad052d 0x11941c9838485a3 0xfae21383db88d2))) (q (q (w 0x1632204c4250b19 0x11662128587055a 0x163226ec22312fd 0x13962128459052e) (w 0xa1a290c25d0ea5 0x7dc167428793be 0x14fe4e4881a8a47 0x281a2a5c2171035)) (q (w 0x10e42334593833e 0x1e822cac37f13b2 0xdec1b6454b8a96 0x75414d82ca8c17) (w 0x25fa308c2cf03f6 0x23220f2c1eb03ca 0x95c34e461584aa 0x19ae4b288368c9b))))) (q (q (q (q (w 0xdd61a3865106e9 0x119a328c1e90a05 0x902336c39f072a 0x17e455e47418116) (w 0x22ce10b82ec90df 0x8a6114823500d5 0x2446308802f059d 0x11a4232837b050d)) (q (w 0x95411f42879236 0x253e0f0823c929b 0xcfc2ff822f0aad 0x1a660f0869892a7) (w 0x10b24abc23d05da 0x7a440c49718876 0xdb42118aac92ff 0xb0e07e82c29303))) (q (q (w 0xe1a4c1c1e113b9 0xe4c1c34995872a 0x15fe270857e9333 0x1a524d0c61f1489) (w 0x1a8a4d1c08b0126 0x26964d18711010e 0x21d643a891d0ef9 0x1c1a48ec62b15e1)) (q (w 0x60a4d3c333065e 0x25fc3c249b38126 0x1c2c0cc869e92ff 0x51c37549b78f72) (w 0x1be24e4c79d0e22 0x27563d5871f028e 0x276e4008a410dd5 0x29724eec4250b0d)))) (q (q (q (w 0x24c38549e98bca 0x9a43e24a078f6a 0x1c3324a238d5e 0x1a522c833001a) (w 0x1d1a525c26504be 0x87a52ec26504be 0x1c64008421f844e 0x34003872e844f)) (q (w 0x1c32f4a8b8f4a 0x89e1138719001a 0x1dea467c8cf0e0d 0x2a4e4678331065a) (w 0x2922545c0111515 0x4439949a7934e 0x29263de8007001a 0x1eda54fc41b0e05))) (q (q (w 0x16aa551c7bf06e6 0x10c09c45ab937e 0x2a9e58f85fc937f 0x16a255cc68d0932) (w 0x10143fd45a98b56 0x1a2c2c445ab87f2 0x1bf423f86b4957b 0x14ee336853a95a3)) (q (w 0x2b5e30c860d146d 0xf6a56fc47f0b31 0x10a41ed4ae78ac6 0x12a44ef83b695ef) (w 0x2c462ad84ec9613 0xf8a58ac59b0bfd 0x13843c54b1d8116 0x17fc1ea8556963f))))))) (q (q (q (q (q (q (w 0x9940ef4b218c02 0x2ca64d48602964f 0x17642ed839f14dd 0x110c1b18a709657) (w 0x1292538cb2b0b5a 0x6401e4b2d82a2 0xd8420b4019871e 0xd9c209403d882a)) (q (w 0x10560238138871f 0x186a20bc06702a5 0x14c42ef4b2f8c5e 0x2cce29885d89663) (w 0x13fa59ac40f06d9 0xc5c3004b378b72 0x2cee502836c9673 0x2cf638485e50e49))) (q (q (w 0x2cfe23885df0e45 0x1874411862710b1 0x27f446a87b88c3b 0x15742b0853891ab) (w 0x1ebc23a86be93fb 0x11c423a86c89683 0x1b5c23988209687 0x11fc3634b439686)) (q (w 0x11fc35b4b459006 0x2d263918715168f 0xa6a5a5c2650689 0xab42c28b4d81be) (w 0xe6c2af8538969f 0x2d0c5a2881096a3 0x1b1423987ee968b 0x2d5615682c896a7)))) (q (q (q (w 0x2d225abc9510af9 0x91419f4b49865a 0x2d6e2b2871096b3 0x2d76230839514a5) (w 0x106c2128b570e41 0x15942b1871b16ba 0x11cc389858f0e1e 0x2d242ed85df0e2a)) (q (w 0x185c309846b0d6e 0x11cc3684b49865a 0x11cc40f4b579036 0xc4c19f4b5f8daa) (w 0x1dbc34a4b6184be 0x248c19f871f04d2 0xb2406b829a96c7 0x7bc1134b65859e))) (q (q (w 0x155c3024b6796ca 0x2d265a4893c96d3 0x12438983a3167d 0x4ec0a0810f0226) (w 0x97c1348227055e 0x1c541a0834504ca 0x119c38942af88d6 0xe5c2ef872308e2)) (q (w 0x4c423587150746 0xc84385893d055e 0x2cfe5a4832d119e 0xb3c0f781f50091) (w 0xabc0d98131167e 0x2d24190870b127a 0x1c4a098c32d119e 0x176c391847108ca))))) (q (q (q (q (w 0x4f44aa843f0892 0x1c92224c46b0596 0xac41138b610eca 0x1c923b2c58f05ea) (w 0x97c25982270b4e 0x1d963b2833f16c6 0x2d9c19f859b063d 0x1d940ea81d304ca)) (q (w 0x1c4c23887230bb6 0x1b6c09884490226 0x1c541578187035e 0x1864309860d08d6) (w 0xcb438588cf1692 0x89a098c93d0642 0x1fa157c311061a 0x624535407f87b2))) (q (q (w 0x11841ca85de8893 0x233e1b983288ecb 0x29ae23585df1689 0x12259fc4ab0945) (w 0x119c09f8037072e 0x1a540d587149693 0xfdc3c048a99152 0x51c0c04b638f1e)) (q (w 0x9bc13a8a2e96cf 0x2db60a3869696d7 0xc0c5b7c14705dd 0x2dce049878096e3) (w 0x38c140858f0569 0xc0c0ad82ef0be6 0x51c25980e38bca 0x1e418d860296eb)))) (q (q (q (w 0xd9c2494b7787b2 0xd542744b7986c2 0x1a2e1aa868a89d3 0x1562437c44710dd) (w 0x13dc53744f989f2 0x26de45489b68ab3 0x28d2537c1af14d1 0xd441e54b7b8366)) (q (w 0x6610080188797 0x154a100c6230ea5 0x443a34553881a 0x259e30f89668e8f) (w 0x2a3a5bec09d0ed9 0x132448e4a8f899e 0x2c163158b04923b 0x1d92555c5eb1555))) (q (q (w 0x184c5064765890e 0x225e0048896941b 0x29da50bc8e1142d 0xd4c50c4a7792ba) (w 0x148631685209433 0x2532150c9c10541 0x2594595494d864a 0x2dfe315861a9657)) (q (w 0x1d4a5c0c6230be5 0x189c4f747538c3e 0x2e0e192823e93df 0x792190c32113d1) (w 0x133c55b41e58376 0x27a631384da899f 0x223a55bc8e115f9 0x1ec5bb488f864a)))))) (q (q (q (q (q (w 0x1cd6496873480f7 0x267a195c32b12ad 0xc05149578bce 0x1408f40a18142) (w 0x77c3a340a3823a 0x47e1988a8e823b 0x2c123a3c56515cd 0x188457f44c98992)) (q (w 0x27be0d489ee933f 0x2aa2547c5e31509 0x18b44474aa98b72 0x1ee1eb807a911f) (w 0x131c1b983f91639 0x208c0c786fe87af 0x2a2e3d28a8a95cf 0x2bf645685af0b11))) (q (q (w 0x54a018c02d0061 0x91a57fc003000a 0x1834520421f843e 0xc3c19f4b058c32) (w 0x1a4c1fc86ea963b 0x200c4cf881296ef 0x140fd4b858dda 0xaa41654b878536)) (q (w 0x2e2e01682ce9713 0x2caa5c6c55f1279 0x3cc1944b8f83ee 0x70a5c8c1310c2e) (w 0xb3a5c9c00d03be 0xfdc1f14b95971e 0x2e6630b88ce972f 0x1c525cdc91d0e29)))) (q (q (q (w 0x4c45cd4b9d87ee 0x1c7c388832d030e 0xd145c68565065a 0x26a43ab4b9b91ce) (w 0x1ada3abc00f1302 0x2e6c49e4b9f8b32 0x2e8628a85889737 0x2e8e35383fb0fe1)) (q (w 0x9a434a83fb16b5 0x24f45cd832d11ce 0x2e962b2893c96b7 0x2e9e2ec82ad0595) (w 0x7841568b2b1295 0x148c2b482cf0596 0x2e6c132825f044e 0x2a4c49e88e7065a))) (q (q (w 0x2ea615783409297 0x252a532ca650681 0x24f4291871b06e6 0xd024a5ca93065a) (w 0x23fc5324bab830e 0x252c5c883730e36 0x2d6c09886190c1a 0xcb45cd893d0e32)) (q (w 0x2e7a47fc8e71526 0x1a5409886190226 0xcb45cd893d04d2 0x1c8a098ca9311ce) (w 0x186628e851f0bb2 0x78430c89510a01 0xb3c38d8293055a 0x89c30b85230596))))) (q (q (q (q (w 0x2e6c49e826504be 0x4c454988e7065a 0x1c5419688ff0e26 0x4c61968ba50e22) (w 0x198a30cc31b0c01 0x97c525800d0022 0x4434148ff84ca 0x252e41b8007001a)) (q (w 0x24f409889af11cd 0x1802098c32d1736 0xe8c025432d897e 0x26be2388b0491cf) (w 0xb2a532c9a90c01 0x16a43304b058226 0x125c23045a98aa2 0x3400881c88cc3))) (q (q (w 0x70a5adc4f5000e 0x77c0068b918022 0x16b621e85ac9737 0x15fe30b86130afd) (w 0x19725cfc5650f01 0x99419f464f8c9e 0x2e962128a4e8cbb 0x27725d6c4b30991)) (q (w 0x9d41134baf8b1e 0x2ece264871e9763 0x176a5dac1b104fd 0x274a5dbc539073e) (w 0x1194234891b0726 0xc621280309773 0x1c225ddca590aad 0xbc5c54bbd8262)))) (q (q (q (w 0xe6c1cc85de805f 0x2efe52086da9717 0x1a525e0c1130d6d 0x4541654bc384ae) (w 0x2cfe20d8b3e978b 0x135a3b1c7630bbd 0x1a44e64bc788e2 0x4435c406580ca)) (q (w 0x1b3400386cd001a 0x3400386889793 0x7125e5c82b0022 0x1ce20e2c011000e) (w 0x1fd4008800d000e 0x1fdc0f48780979b 0x2f4609882f0979f 0x279627085c113c9))) (q (q (w 0x2aaa5e9c1311145 0x135446b4bd589c2 0x340038bcd002a 0x169c235809d0022) (w 0x17642ef84ab030e 0x15cc301866b0682 0x9ec13885750aba 0x13562e38a51067e)) (q (w 0x157c51688b31795 0x15ce14585e90262 0x15ca459c1311165 0x24945228a8b05ea) (w 0x19ac0088b5b023a 0x135418783130b8e 0x15cc1648a2e8ae7 0x47400880070386)))))))) (q (q (q (q (q (q (q (w 0x77c2e3866b001a 0x15ce26a830f0626 0x2982516c08712bd 0x17dc2d28579110a) (w 0x75c2ec85df0bf2 0x15cc13b84d50a62 0x2f662cd85d897af 0x122c1ae89bb1355)) (q (w 0x2e2c0d085df0826 0x75c2ec85f70af2 0xd140da8bd917ae 0xc542b982770a62) (w 0xbc25ebc55d09aa 0x17a44b54bdb8bd6 0x2e2c206836c92d7 0x13542fb85a50af2))) (q (q (w 0x15cc298827703ae 0x2f7621c8a168bef 0x285a2b9cb330ae5 0x17dc1a9835d0aba) (w 0x13545eb85730bf2 0x17a42f387a889ab 0x17de2e088408ae7 0x2cce08380f90d8d)) (q (w 0x2f5e3bd82170f19 0x235a5efc62709b1 0x2f860068011000e 0x1afc38480fb0f3d) (w 0x1af407d878297c7 0x6543534b339666 0x4c411f4be58322 0x2f8640b8be097cf)))) (q (q (q (w 0x3400880070cc5 0x189c30d4be9904e 0x2fb6187834097d7 0x257a522c0111489) (w 0x1c725f7c08703d2 0x2fc610b86ab010e 0x2f9a5f9c0871145 0x128a5f3c217010e)) (q (w 0x2fd621289df1772 0x2fde1ca839f10b5 0x35c0e383b516b9 0x2e9442d858b0a12) (w 0xdb41e584470fd6 0x27045fa89cd17ee 0xf2e21284a313be 0x28ea5fcc4d107c9))) (q (q (w 0x26825fdc70909a2 0x14c26e49a18262 0x1122029c241047a 0x4c41774449828e) (w 0x14042c789f097fb 0x223a15fc5cf057e 0xcda2e7c2e10326 0x1fc24f8c2d30326)) (q (w 0x24c4af4bff8126 0x208c4a1881e9803 0x300e04388789287 0x186a602c3271779) (w 0xcb43764c078262 0x170c407432d9026 0x27430d4c098b7a 0x30360a38bfc9817))))) (q (q (q (q (w 0x217e4e3885f0f85 0x228c3c681e91079 0xd7c53b49c78482 0xd0a607c35506a6) (w 0xdcc1f14c1184de 0xc1618283069827 0x19a2183c25b0d0d 0x13ca343c4b1095a)) (q (w 0x17c425682a5060e 0x740f642a589b2 0x163200ec23d047e 0x1a1a0f6c2950cfa) (w 0xe9c35043078c76 0x13ce0a58630895b 0x262a33ec5270bb1 0x4c419b498b8262))) (q (q (w 0x1b1a60ac2fd0c46 0x305e3c1813113e2 0x301a60cc1470dd9 0x4c46054c1b8bca) (w 0x21c62b28870983b 0x2ff260fc19b1005 0xc4439e4c218286 0x4c43a587829847)) (q (w 0x30962b188090bca 0x187c613c55f1019 0x6bc1a24c25984a 0x21c4612879e9853) (w 0x3096158831e90e3 0x29bc132825f0e79 0xc346114c299852 0x1bb461486c69847)))) (q (q (q (w 0x2dc2615c18f032a 0x30b62f28b718262 0x1cf2617c08909c5 0x202a618c3170632) (w 0x23c44e84c339522 0x20242c78811113e 0x1a2c2b18abd124a 0x1f442af880d0c5a)) (q (w 0x27463db88711026 0x163c2cd854d1021 0x153640186c70f06 0x301a613c62d184d) (w 0x2744018c358c5e 0x17a46048c06986f 0x2746138783101e 0x274461cc79f0f6e))) (q (q (w 0xbbe2f482ee9877 0x17a40988b6f0e25 0xbec3c1880f0516 0x262c3cf4b6f8f6e) (w 0x14ac2764c3d8f6e 0xa5c06f8bd90b0e 0x166c30083171862 0x30ec4098c39187a)) (q (w 0x262c3db4c3990e2 0x278611989e09317 0x262c2cd89fb0c02 0x204c61c86ed16de) (w 0x262e3cf88711876 0x1edc4c5862f1005 0x18140d6807e9317 0x764156817502f2)))))) (q (q (q (q (q (w 0xa6400580db01a2 0x8d403f429d853a 0x3440ba8179035a 0x2d3c168800b01b6) (w 0xa7430086030b06 0x262c17a82fb0dda 0x21c4409879f1876 0x2744407407f8f6e)) (q (w 0x1e0c3cf82810516 0x305c30482c0846b 0x1c4c59982d30262 0x26b214ec6c70f06) (w 0x1802302c80f1812 0xa7417a88130a9a 0x21c411a807f0f6e 0x2ccc16986050f3e))) (q (q (w 0x1e7c098807f0d8e 0x1fe38987b70f06 0x11ac04e84d71005 0xa76255859b0bb6) (w 0x3fc081804f0c61 0x51c0988a2b0302 0xa74177880e809f 0x1edc098833711e2)) (q (w 0x12fc3768c27028e 0x1bb207fc7130f6e 0x1edc07f82fb097e 0x204c3cf823500fe) (w 0x1edc3898c1f10e2 0x3fe2cd8abc80ff 0x25aa081c5e91839 0x17ac40542358262)))) (q (q (q (w 0x3fc4f089fa853b 0xb4e2cd860081ff 0x189c44f81311865 0x1e7c04e88031022) (w 0x112622486c685df 0x1c122a6c76f0d49 0x99412f873d061e 0x27b42b287ee8c0b)) (q (w 0x30ac0d986a50262 0x1bb40a383451006 0x4c4224879f062a 0xbbc04e86050f06) (w 0x21c440983150dda 0xcfc389879f00fe 0x21c440982ef0c0a 0xc4c39e444980fe))) (q (q (w 0x12ac134854c8c0b 0x1354406862b013a 0x153638988031856 0x13c1e2838d1205) (w 0x57426b84d9086a 0xc54376814702b6 0x1cec40287cf05ea 0x18ac04e84ab0f06)) (q (w 0x200c61584d5101a 0x1fc17784490e26 0xcfc3cf88711026 0x112403f82ef0a9a) (w 0x1d2a027c8711026 0x954100407f8262 0x57615e82ec82b7 0x156c406438d847a))))) (q (q (q (q (w 0x1fc0ad8809078b 0x1e0c04e88030336 0x1edc31185e50ece 0xe3221ac7131026) (w 0x10d43cf438d8262 0x15744064435809e 0x14141c584ee8893 0x1514555438b8a02)) (q (w 0xe362f2838c89df 0x4c4176454d85fa 0x188460d879e8c47 0x57412146c79026) (w 0x57640985e50262 0x934128828305d9 0x1cec40287cf0892 0xe343f785e50262))) (q (q (w 0x574046808f0126 0x1e7c409804f0ece 0x1a920aec7830d8e 0x524279424d8362) (w 0x78c31b82f304a3 0x4c40f381e3857a 0x1cec40287cf0486 0x1e0c2f287670262)) (q (w 0xcf20f3c2ff0602 0xa0e098823d0492 0x1cec40287cf03c5 0xa0c04785e50262) (w 0x79c04386a50362 0xc0c18082ff0dda 0x1e0c363815d05ea 0x1e7c409804f0ece)))) (q (q (q (w 0x85c405415d886a 0x13c3b3879f02ba 0x5763898803013a 0x202c0f1c2811165) (w 0x140426f892503cf 0x7a42cd85d90a3a 0x1fa141c7830b82 0x1e0c401862f013a)) (q (w 0x1fe3db879f053a 0x1e7c0988ae90e25 0x1c4a15ec8030c5e 0x9541e242ff8336) (w 0x4c44058217047a 0x22cc40543019012 0x1e0c15e82b9071b 0x1e7c02787670602))) (q (q (w 0x1edc3cf807f053a 0x1edc44f8c3480ff 0xa743cf809d1006 0x12fc16942b98f3e) (w 0xc0625f89bc857b 0xaf41e2cc090c35 0x200c317809d0262 0x10d617d86ed05ea)) (q (w 0x17a4196859b101d 0xbd417d82b9086a 0x1e0c3cf87b700fe 0x181203fc15d0bda) (w 0x301c3cf42b9861e 0x2044313889f013a 0xa743cf432d9006 0x203c145838c886b))))))) (q (q (q (q (q (q (w 0xae2141c7830506 0x13bc58a44498ed6 0x2494224c4df0892 0x13be405859b1012) (w 0x1e7a224c59b0891 0x13bc027876703ce 0x1d9c0ae807f0506 0xf14177879f009e)) (q (w 0x2743c1879f0262 0xbbc26a880d0c56 0x79e401807f02ba 0xa0e047808d0c71) (w 0x79e3cf829d03cd 0xbbe0988beb1021 0x7641e2c0df052d 0x13be2ab89250b0e))) (q (q (w 0xbbc26a8b7f1019 0x1e0c3cf81310b82 0x1fc401809d02ba 0xf5422484ee85df) (w 0x166c58a82d31016 0xbd402787670f3e 0x1fc0ae84d503ce 0x13e1778809065a)) (q (w 0x2743cf862b180d 0x57419684d5101a 0x302203fc80300fe 0xa743c1807f009e) (w 0x2ccc389404f8f3e 0x576274851a80ff 0x20320f3c2f50469 0x1e7c2ad829d82b6)))) (q (q (q (w 0xcb62f28c3685df 0x226a1eac5e5165d 0xcb63cf832d0ac6 0x226a1eac13107a9) (w 0xcb43b383d505de 0x1e7c389819b013a 0x802177c8131006 0xfdc2a38337054a)) (q (w 0x20142af880d1016 0x18bc04e81310e76 0x1e7c40982fd0bca 0x66c2bd82ef0b8e) (w 0x1c4c2b287ef1006 0x794127823c854b 0xa7c0a58149037e 0x179409882ed17b6))) (q (q (w 0x18520dfc21705fa 0xa7214fc62f05fa 0x66c3cf88130aba 0xa943b388030e26) (w 0xbbe2068b34853b 0x156c40481bf1175 0x202c10b8b830496 0x1fbc04988050f9e)) (q (w 0x1c4c1528767053a 0xadc40188130af6 0x20320dfc79f009e 0x1d9c0df829d8c2a) (w 0xbf4389819b054a 0x1e7c401862f1026 0xbb40658b22837f 0x2022152c13105e2))))) (q (q (q (q (w 0x4c451442ed9452 0xbb2196c62f05e3 0x18bc04e81310ac6 0x2022176c80f1006) (w 0x274406855b065a 0x1d9c0ad880f1006 0x6fc409879f05da 0xab453841bf8f6e)) (q (w 0xbfc0df42ed9656 0x186a0dfc8030f6e 0x16c4407432d92c2 0x112608588c687ab) (w 0x18bc277c1310381 0x301a279c79f0bd6 0xe7c46d45578bd6 0x1302302c90f17b2))) (q (q (w 0x243c5ec82d3073e 0x1c162948a648d8f 0x2eda3a5ca29101d 0x2c823b7cae10b4e) (w 0x21c60ec85a70552 0x13c245dc29315b9 0x27427744f18d02 0x1b1a277c8030c5e)) (q (w 0xcb4340c7d1100e 0x232417a82fb0dda 0xcb63cf85eb0262 0xaf43a5c1310e95) (w 0x202446482fb0dda 0x2c8215ec80d04aa 0x253c5b248c78b4e 0x14a424785de91b7)))) (q (q (q (w 0x25ae049871291e3 0x13ce3b3856309e5 0x228a14ec55b0539 0x25ae3cf813112d6) (w 0x13be3cf85eb09dd 0x20343f7825512d5 0x13cc277855b0ac2 0x13be04e88031016)) (q (w 0x243c279c46b1239 0x30c418b81ef16ca 0x30d24b5c80d009e 0x2743cf880b0bd6) (w 0x13224c5c8030f6e 0x258407f89ad8956 0x20243e8896b1316 0x13bc2b185650fde))) (q (q (w 0x20343db8803037e 0x18bc3a540ff8abe 0xb4a3a5c8090f3e 0x1fbc07f874b135a) (w 0x157c2b18565101a 0x6fc277809d1006 0x29fc49240ff8f6e 0xe2a3a5c2f50262)) (q (w 0xa140f2863d0cfe 0x263c45983ab051a 0x1d2c407896109c2 0x92c406855d0fde) (w 0x13b44648255049e 0x1cec40287cf1012 0x13bc2e385eb0c5e 0x1e7c07f8767042e)))))) (q (q (q (q (q (w 0x1edc40181bf1016 0x18bc17a829d05ea 0x200c3cf80ff0ece 0xc04555428d8f6e) (w 0x1e7c340880f09c2 0x2c542b78bd8853b 0xa142788aaa8603 0x13844c788b30752)) (q (w 0x1bb417d8301101e 0x1fbc127824b053a 0xaf42b4855d065a 0x17b439d88051012) (w 0x202c3cf82170bd6 0x18042d388da853b 0x1bb436389ad04aa 0x1fbc12a833905f6))) (q (q (w 0xa742ad8561101a 0x3fc3b38217051a 0x1f44403880b09de 0x274027879f0262) (w 0x6fc3db88030c5e 0x3fe3db880305fe 0x2d920dfc1ef16c9 0x3cc167428d8b4e)) (q (w 0x60c15ec1e1053b 0x22c5c142ff8486 0xd1413a8c228603 0x295a196c0ff0682) (w 0x1bfa135c52704d6 0x21521c5c6fb0b22 0xfba1d4c5b50b76 0x113c0c143ab86de)))) (q (q (q (w 0x193c18544ef89b6 0x13c61b988668617 0x2e02327c0450279 0xee41b6467f8b1e) (w 0x78402b82428d03 0x1cee04381828d8f 0x1c2c0958a070305 0x47e041811e8e97)) (q (w 0x1ac23e7c0870d25 0xe8c024486788e2 0x1a8c1fb86ac91b7 0x11341f1496b8b56) (w 0x21424c5c4db0306 0x136426b840508e2 0x26f62f1881a931f 0x2072433c08710cd))) (q (q (w 0x16fc3c549d18c3e 0xe7c24949e18b86 0x2af62ed85d90882 0x1c1a56ec91d0f1d) (w 0x3f435b4ae996e6 0xb3a591c44b1666 0x3ec4d94b358236 0x77c00681c496df)) (q (w 0x2dce4ae8832838b 0x1c7a522c8331489 0x25ac26d4b7f95e2 0xc0612983009703) (w 0x281a5dbc1c30591 0x18bc3db4bdb84aa 0x2aec1674beb9006 0x19461b986509577))))) (q (q (q (q (w 0x1b9260bc1f316c9 0x19043224c1f9482 0x191629385de8c83 0x129a613c07702ed) (w 0xd7c1a8835d098a 0xbd411b435d86a6 0x214c2f287aa846f 0x309e18c8c26894f)) (q (w 0x30ae25c80eb02e5 0x1ce2618c0e9026d 0x2eda39cc151029e 0x264c4254c33838e) (w 0xb3c36386389327 0x30d61498b048d8f 0x2f261bc2170655 0x18b430a4c3980de))) (q (q (w 0x30ee2f387208c2b 0xea61d483d51021 0x174a1eac94f059d 0x30f631782d508e2) (w 0x1fea278c5c309e1 0x1e0a61fc7f90a8e 0x1e0e4f088090b82 0x3400380110cf5)) (q (w 0x20242dd88409883 0xc9419c496192c2 0x1c8c2d9871a9887 0x311e25f8602988b) (w 0x3400380110ccd 0x312e0d186ea9893 0xa2626c0471871 0x8c40b94029840e)))) (q (q (q (w 0x1cc05d4c4f863a 0x1762039c1351626 0x252430d41358b3e 0x314e2c185d898a3) (w 0x2d9a62ac18f0dcd 0x8940e24c57831e 0x442de8664838b 0x8965178007001a)) (q (w 0x28be39085bd0e0d 0x31662de85b90f15 0x17de62c85f70f21 0x1c6a62dc18f0dc9) (w 0x2f2a62ec7111826 0x31865458c5f8bd6 0x15cc3d685eb1091 0x16a2632c61b18c7))) (q (q (w 0x135442545a98626 0x315a633c84d108e 0x1fe438e86f70126 0xf5c3554c578f52) (w 0xf5c34e4c69907a 0xf5e63485eb0f4e 0x31a63ce85eb0ff1 0xca61b984710651)) (q (w 0x31ae189830f16b5 0x31b6189830f18c1 0x31be3d785eb1095 0x31c638e85eb0e11) (w 0x31ce0c781990d25 0x31d6189830f1295 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1188999232510689289),(14,727939572995843260595935985704),(18,515043509127709532471063355532),(20,126455515504777),(23,12282093703),(24,133605092352135),(30,131955422773392),(39,14362787926),(41,1115127104774152607910333941118177508008804358),(42,8295738284802350148030596496154642),(50,133605092581515),(57,338959124852897837638193787327510108815499),(61,9334975844785841119373),(63,963870386016665623),(78,95),(80,113261375783055),(81,117659959230615),(113,31240529334034216348986673082151444506),(127,14362869846),(129,70376663965755),(142,1026919683100868776),(143,644062579161038879),(149,95663820357678),(152,516155),(154,136905507012789),(173,4612194960923368480800),(174,1089998668676251814),(208,941365585442832528),(223,1089971727218630825),(224,74961887282221612415041598),(225,873790146729820294),(226,1026919682966642856),(227,873796743799586950),(228,124804368777350),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(241,6604483876370457780271),(242,2089335797133173826439968242941962),(243,851243555451494426),(246,133605830877331),(253,1035923583082487942),(254,1035927981531652230),(256,562985691509030944),(270,11678351531),(271,6973661989615036383370),(274,73148424621736776397291639),(275,98967590600734),(276,8744666513181148037259),(282,517946946456313882),(283,8707655931444491026493),(294,7896075746796993429520),(296,117570471193471488694116358),(301,123616834470152191827386402),(309,616566985941803192001534238888),(316,53199119357155448965939336),(321,122406174417886809864421391),(323,8523422700980447428758),(324,136355885326525),(326,9335174032310664618150),(327,873796744135131270),(331,100067639189650),(332,133053122248883),(333,133052988022930),(334,12282282007),(335,37783101264002722010882080),(336,1026935627563204762),(338,20273039378020927273554197639621591080),(339,8966090515553747280019),(343,869298643206905886),(348,9335016377732847435862),(350,12281241623),(351,40377896820013243709394736621514317862),(353,36574359866791184122036249),(354,4353697344013394558998),(360,1094498968359321746),(361,1139547611231649980),(374,623997044361407791260415451303),(375,8892357580805304238225),(376,576523981135003707),(383,453114466422818081813047795726),(384,355820107844632593),(386,123617277192009961460531234),(387,20771215915288153484462596383238602758),(389,2515266397298923014271456770277404),(400,562985691509047338),(404,36574359938868021761269782),(405,55312857523171686330261546),(406,963858291724787798),(428,14794739153262386675778),(430,138551552606362),(440,127005875183751),(442,247614002861602096447494873094),(449,977398780709625990),(450,1035941177416278150),(451,1035945575462789254),(453,9298248970029465772060),(454,64682032742279203239903279),(455,959381633421082768),(468,136355683942519),(469,936862535503691847),(470,1486230763086635018),(471,1486246156249423882),(475,113263389532298),(480,423389497565749318),(482,116010692018355),(483,549497984988717133),(485,1094502817858248858),(490,6752183905009883537450),(491,69518547844130492216107055),(493,8486470663288824971398),(495,76473745663674070997852354),(499,4501487493026295537711),(501,8486470661086043594886),(516,133605831139506),(522,65289410570967669760229521),(523,111610900471954),(524,131955691233424),(526,1522279351851835410),(534,1089988771796639890),(537,1094493471136735379),(538,14362304598),(548,64684283546847403920375894),(556,133605831139509),(561,972895731307823254),(578,8412692696941886718105),(595,138554572234864),(598,914292853273387022),(608,9335079443521531822237),(609,8597155608787634299030),(612,508960090381475872),(615,3210012709596625575950),(618,139104932995265),(622,16616688737389691836617105506075492358),(625,436879402505281550),(626,1094498968694866066),(627,16242229475),(628,1982691),(630,1884387),(631,21270061779490269103459870686084063246),(632,3800470679781707800623),(633,977343248056573984),(636,138554371711148),(651,103916064104594),(656,4612194960923368357905),(657,127005875363990),(658,7545363418564829420328417107804242),(667,1117024664621465768),(668,1080992019110232232),(669,9150634525731381903510),(671,3542054117767945510950),(677,6442836011),(678,309520977762821076142776508458),(681,1085495067303846033),(683,576525630670880827),(684,1080992019110232231),(697,1007731),(699,1139544858761240749),(703,4280162597888548397106),(713,4722659249284238778385),(714,968391031765778567),(715,100616656593031),(716,4169401061505165893649),(724,76473708765689469166059693),(725,1080977166776803345),(726,1135041812513841332),(727,1135043461982617780),(738,117572463712091412198244406),(742,544999334170386520),(743,4464621008332886630425),(762,1040449725315375251),(763,133056343490679),(770,9335174031211019157681),(773,69823878766432928203858114),(776,73148498413213370851410054),(778,4169256927623446388768),(780,76473561092630748780134556),(782,16913465473),(785,549472143847866410),(792,14351864145614343323654),(793,6604465837232600956950),(794,14499438098204019736582),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(800,2203913),(801,3318025),(802,136905372786904),(803,3186967),(804,3318043),(805,14499591230488700059682),(806,648580472641036335),(807,7969754632302258978961),(808,35667149065317487917588527),(809,14942313105852063088706),(810,120960171851915),(811,3350823),(812,118211527385238),(814,106115489980585),(815,80273610948638),(816,995414279334748358),(817,1035908187906162790),(818,1089951383434608754),(819,1080944184179867760),(820,15052993570294320398402),(821,1876088),(822,128107534688406),(825,12507189738243388162054),(829,702641815480746012),(830,136905574195431),(831,9039467613147485446204),(832,1026937276696379469),(833,1116972981198831736),(835,123315045737123898500644930),(836,80273610948714),(837,1859759),(838,136355885244595),(839,391843406298734618),(843,4612167936026263920666),(844,12281339943),(848,508960089509019662),(860,684627416971264024),(861,139104932790453),(865,601702334265841999153923293240),(867,551287843544848758134280123521255644184582),(879,3579024168757156331537),(880,133605428011155),(884,4464621029226963206169),(897,463919145969926223),(898,626472924513734003457416249532),(915,9335169527061703000269),(917,819735405792378934),(919,80273610948666),(921,864771402066083904),(922,9150666042123619876896),(924,927827845304074318),(925,28412044368895702343008273),(926,963869287847886934),(928,2914864813214439620625),(931,968389380350853254),(933,510089331044808486663254966294),(935,1121529913046393045),(937,4612194960923368488992),(939,9335147001364232749195),(940,1135006073687965820),(941,12953550897),(942,1135041812513890484),(945,1135044011537268916),(946,136903627784393),(949,136905574113449),(950,11677712430),(951,9335174029561080225960),(952,972895730904776839),(956,61056436064227560790884384),(961,126458199982199),(999,5756032695184325312527),(1004,9335079443522672713922),(1013,133605831188693),(1014,1134987379708313724),(1053,58337312380965099768905774),(1069,133605160050886),(1070,783705507583754289),(1071,8855301942176215605295),(1072,508960089509019718),(1073,1026942225639678146),(1074,2287612463763440263185),(1075,614061784394123961498654203919),(1076,1117019159009239136),(1077,1117019161626460249),(1078,1117024659184681049),(1079,134706416558269),(1080,1139547611030003891),(1081,65289927034733297062764558),(1082,105565331505215),(1083,436897547735801887),(1084,3468280637427441385486),(1085,436884900063395854),(1086,8855473062466563088465),(1087,1080943081916342302),(1088,4722915988551550877758),(1089,6752310036589534044258),(1090,1026940026280878283),(1091,8412670175645416308881),(1092,133602944925843),(1093,626472924513747514806054297794),(1094,3800308532600855978026),(1095,508942495779250208),(1096,8855139778499468304443),(1097,12282380311),(1098,869294795654430866),(1099,8412683683694915035271),(1100,126458199482487),(1101,136354878636151),(1102,1139544311153000629),(1103,136353804632183),(1104,136354878374007),(1105,3947882487389555646478),(1106,3947882481342174445582),(1107,783685162256023566),(1108,9664208929),(1109,38690090776634818042658848),(1110,133605831123122),(1111,7933005284633293947047),(1112,4464643552723060965414),(1113,4501487472134567903279),(1114,1040450275608158358),(1115,4169401061505165950993),(1116,139104596893867),(1117,1139544311555612853),(1118,725165861937872960),(1119,76472675527300427052957836),(1120,136904768675993),(1121,1139547611231568050),(1122,1121530463808848073),(1123,9335174029558261653676),(1124,4722659249834732945440),(1125,132504104542368),(1126,12885958686),(1127,35667112144808293027143702),(1128,86322065752122),(1129,12885958714),(1130,16913006721),(1131,80273610948704),(1132,1135013221050351772),(1133,1049431081818857606),(1134,139102114128026),(1135,13087506587),(1136,1802435),(1137,16980418780),(1138,1117005969500332110),(1139,1049431082355728518),(1140,963875885588340800),(1141,117659958960158),(1142,869298093920985248),(1143,1139516820342284448),(1144,136904701452441),(1145,9335079443522337177794),(1146,1117010367546597430),(1147,136905573982361),(1148,1121529912374952103),(1149,1116998272918749241),(1150,136353804116064),(1151,69521647212432485109850214),(1152,9298028306845622304814),(1153,14315123807345938333762),(1154,16980418748),(1155,136353804116026),(1156,136353804115998),(1157,136347428249630),(1158,120956615057555),(1159,139104933011672),(1160,73148498413213370851410063),(1161,16309330098),(1162,38690090776634817572503577),(1163,118761685434515),(1164,7158160941804285935750),(1165,14430003350),(1166,508960090113040416),(1167,1117025761380720704),(1168,1116998272918937664),(1169,132504104698031),(1170,1139547611231699122),(1171,9298028305192797995054),(1172,1139547611231748312),(1173,16644055070),(1174,16644964481),(1175,16644571265),(1176,136351656714294),(1177,1085473625686253728),(1178,1139543209829310624),(1179,120960373612683),(1180,103916131229862),(1181,8412584596255769239727),(1182,1425471),(1183,516143),(1184,1134992872366907451),(1185,76171255436378943362154558),(1186,1035913683047817277),(1187,1089956879381569597),(1188,12886327359),(1189,1116991675178483832),(1190,508942495175229454),(1191,752135225852944426),(1192,133047819984926),(1193,9335151511561198641340),(1194,116560246309013),(1195,76472675351636949022367842),(1196,7563885732483294199948),(1197,136354877939814),(1198,16309330130),(1199,216198623187427342),(1200,133056343752823),(1201,126454307012635),(1202,2040037),(1203,563012083009683516),(1204,118761685434439),(1205,1080977169931051089),(1206,4612235519711515525162),(1207,3579091739248066830368),(1208,1089992620221554834),(1209,8412683687543608770754),(1210,36876591452328370553446455),(1211,797171222059499534),(1212,38690238463185095320100893),(1213,3947882487389488463886),(1214,2028448957264014187361744988487686),(1215,1035927976296177703),(1216,76473524235177996792119450),(1217,100615380688935),(1218,797171222059466766),(1219,28412671625756449282711578),(1220,9039481125597648617532),(1221,21269615559049232652555015964544196622),(1222,1135028616293875868),(1223,5030631831613676567078251488608273),(1224,9298028306845555589276),(1225,136351119769643),(1226,1049465171377447046),(1227,3800308532600788828174),(1228,1035947225669755014),(1229,3800308532600855977998),(1230,38690090632502035633012768),(1231,4612122919273658318877),(1232,563014832191422523),(1233,79170139185167),(1234,113259361722383),(1235,12215238719),(1236,1139536064882999490),(1237,9335079437474352136386),(1238,995357646566055968),(1239,37783396411919996259926045),(1240,1139531664621740211),(1241,28412671625756449282711574),(1242,38689795484596856615723040),(1243,12886081569),(1244,7785075503138874343474),(1245,1103514963975757970),(1246,8389615712),(1247,65289410570967669760229511),(1248,1597594),(1249,905332938320978086),(1250,1080959577744744497),(1251,69519949521939623533993998),(1252,113260167282715),(1253,8412670174545636294850),(1254,133605092835482),(1255,7084252354570109820987),(1256,131950053400672),(1257,8412710712439907877058),(1258,131951865233435),(1259,936862535503896711),(1260,968389382498336903),(1261,5111677298569236291862220029673504),(1262,134156727894231),(1263,14094540954),(1264,126456051982423),(1265,6604483851631378907162),(1266,4243233079294842822703),(1267,136903694622889),(1268,4464548966684519170080),(1269,106115020251296),(1270,2914864804417272758289),(1271,4464548950739855573017),(1272,38688024583653881769353241),(1273,12953428128),(1274,139104060407869),(1275,139104060383445),(1276,123615100291544634567647238),(1277,1139547611231781084),(1278,128106997809320),(1279,3578947591070816616470),(1280,133605160050838),(1281,117269494144196338226946082),(1282,133605831123098),(1283,927847080649941007),(1284,118211594494102),(1285,6715398548333900587023),(1286,553960348433203222),(1287,5718914035301942026262),(1288,122105197422654854925770786),(1289,4462422295065642622761284552351769),(1290,4722915988552356184126),(1291,120960373604556),(1292,76473745663681218561597640),(1293,4464404833902378024992),(1294,4501537040869876047934),(1295,9039481123398356893784),(1296,127005875159175),(1297,8929021365024385925136),(1298,109412682498185),(1299,106115489833113),(1300,4722884453457950392379),(1301,3468253615829677219862),(1302,216198623187427345),(1303,133053121749022),(1304,28412671625748202878320657),(1305,133605831155925),(1306,106114214789265),(1307,38689205319405182029922321),(1308,8154037394664548139040),(1309,783696712094892126),(1310,1035925232752582790),(1311,139101174235293),(1312,38690238350587407785787421),(1313,4722915973707069898807),(1314,1089970077414260850),(1315,5903647236803349586055),(1316,864790096045736000),(1317,8412584591307564245127),(1318,4722915978655342190654),(1319,118761685926023),(1320,132504104698025),(1321,69521204589670402503540930),(1322,9039931532844889342146),(1323,1035928531555958952),(1324,15906521293),(1325,1139544860908757171),(1326,564559297937638673671957897362),(1327,35667112131297494145056847),(1328,14765605011),(1329,819708462857895969),(1330,9335151504963860447420),(1331,1121530463808970968),(1332,106115020095645),(1333,127557711364185),(1334,76473745663678469782438082),(1335,106115020071065),(1336,623997044361407791260415459495),(1337,1121529911972389045),(1338,74961333870937287085834423),(1339,9298276039463033012434),(1340,7121294492848293650486),(1341,136905573965977),(1342,544755278406032920444406988938),(1343,6604483851631446155306),(1344,115462748348618),(1345,1040450275608510671),(1346,4612235522460697215038),(1347,1049465722005545138),(1348,4464404833902377828377),(1349,98967590600762),(1350,9187564044322335940742),(1351,4612217505313006010430),(1352,4722897966455855759419),(1353,1491007),(1354,100617260769449),(1355,1040449725516931207),(1356,36876591452328371157786706),(1357,118761685827607),(1358,12281339927),(1359,950316152130297935),(1360,4612231017211802476632),(1361,8486466149785069477952),(1362,702614870398582801),(1363,139104597278893),(1364,4722884455657577889854),(1365,486447590205251631),(1366,9335079437474217869466),(1367,7379566912182498173062),(1368,7933036814230610911367),(1369,8855306445777454497936),(1370,4353949574183454040134),(1371,8929215041255417430220),(1372,9335169510015111635099),(1373,6752183905009883537422),(1374,1121530462466654360),(1375,1139544862251253964),(1376,626472924366137526820678467778),(1377,8116959251233207746591),(1378,14765604891),(1379,76473745632148872733720770),(1380,8412625134700467560602),(1381,869291495575978128),(1382,14161469587),(1383,9335169527061367455956),(1384,9150287705671201398812),(1385,1139544311555858642),(1386,3579091739248066830365),(1387,3579064710501799034897),(1388,1139544311555875029),(1389,972895730301067417),(1390,72542264228618128427761696),(1391,4464621025928226742289),(1392,139104932921525),(1393,68915893012521213693763723),(1394,62871706699349633019265160),(1395,1134992876326101023),(1396,927841582420713487),(1397,136904701575337),(1398,65289816484907333759189128),(1399,1103448436743397464),(1400,38689795628729638756933664),(1401,7969754636150751019153),(1402,1040450275608289415),(1403,73450730012249808406995078),(1404,63475173277808086433841299),(1405,990905181410640010),(1406,9298276039463032750258),(1407,10470252679),(1408,1026942224498704541),(1409,132504104468625),(1410,118209782366361),(1411,1139544862318362829),(1412,115462546604170),(1413,1121523315238314134),(1414,136905372664009),(1415,9187505488733838868674),(1416,1974499),(1417,9187505488733100589209),(1418,1139547611231781052),(1419,15620234283016632912183898308027228174),(1420,9187518998982964994201),(1421,136905506881717),(1422,139101174407344),(1423,8486321992267675230262),(1424,1139544862250991788),(1425,819738700904062999),(1426,106115489833105),(1427,7195099482442733838508),(1428,9335115476166841483452),(1429,1121530463741853863),(1430,120959836332171),(1431,4501537032073783025726),(1432,136905372663977),(1433,963870386016215063),(1434,7896030713549163741318),(1435,517971138665267270),(1436,1139544860908757149),(1437,73450656274812013314064538),(1438,16912441374),(1439,10335526995),(1440,1116976276444995642),(1441,136349643120727),(1442,136353804386393),(1443,684613670324084766),(1444,534855082932946762949941444752),(1445,106114617516192),(1446,133055068405939),(1447,16443400371),(1448,1049465171041706152),(1449,7896134288640320413774),(1450,134702456807590),(1451,83569997979735),(1452,106115489980583),(1453,124806650757288),(1454,70428415467721786926940354),(1455,1089954680358510679),(1456,139101174358189),(1457,8855364996965891448886),(1458,133053189357734),(1459,28412044422938897871511566),(1460,76473561182718136101077164),(1461,7121262966551994310710),(1462,4612167936026263937053),(1463,232759024437092922529262329881),(1464,4612235490020875821085),(1465,15369650290),(1466,31240529334034216533454113819246977053),(1467,7600761199081552486428),(1468,119311374590104),(1469,106114214731921),(1470,1425454),(1471,594249908062301937133609549854),(1472,594273483849931492667354185760),(1473,292760367212609550),(1474,76170222544798410382901280),(1475,73148498399705322359160999),(1476,103916131229846),(1477,16711819465),(1478,1974335),(1479,9187577558970112794791),(1480,564559297457987292910505246854),(1481,68915413320611904489668742),(1482,9187577558970112794774),(1483,4169401061504562282510),(1484,31133418919791602168225814),(1485,8412526040113757872262),(1486,62127843434526),(1487,100067302817846),(1488,1099011915244781735),(1489,927820695659610193),(1490,133605160050823),(1491,1121523862846480534),(1492,869287097797943326),(1493,12953550881),(1494,4612194978516896579613),(1495,133605831139445),(1496,7121253957703136583710),(1497,8854874055127276453918),(1498,594269556058710060806878535837),(1499,7158160957197448724614),(1500,8412710711340798935190),(1501,131957301854380),(1502,516126),(1503,386275982495389233176312545310),(1504,968374535332282392),(1505,648580472037040158),(1506,118209782366355),(1507,38690090776634818378260512),(1508,810742502202212376),(1509,98967590600810),(1510,927840490828922958),(1511,8486430115490425069607),(1512,549472143847800858),(1513,481917598943272974),(1514,4243237584543737667631),(1515,100059182391339),(1516,139104933011688),(1517,7600923311622486089743),(1518,990911229328998604),(1519,4464548966684787605536),(1520,98967590600800),(1521,117657945194519),(1522,79167052046361),(1523,3947868970543292342289),(1524,1035926881885814886),(1525,117660630130774),(1526,139101174407328),(1527,3800277003555106447377),(1528,648550785088839695),(1529,32341053336695239856087057),(1530,1094500068206264470),(1531,133606300901577),(1532,355825057190371342),(1533,6420043465481356173370),(1534,549472143847866394),(1535,927794302950825999),(1536,355810761995763743),(1537,28412155049360144600317969),(1538,532543),(1539,576527830432333883),(1540,133055269232695),(1541,70376932425790),(1542,4501275802401721540637),(1543,138555110088899),(1544,869298093786661009),(1545,3800452665383265624078),(1546,562985691509096480),(1547,1089998115699065001),(1548,7895909072372517560347),(1549,576529479699775547),(1550,70376932425787),(1551,386275982495389233176312758304),(1552,698125016478736434),(1553,7896075762190894997590),(1554,1135041808956752028),(1555,76472675437228434505547921),(1556,7896075754493575372886),(1557,7859033637662647066764),(1558,562982392370028573),(1559,3579024164908865626129),(1560,6678442016945168629896),(1561,873798942822842502),(1562,1094492919233421465),(1563,55312857734841419310694447),(1564,62870046285209169762017416),(1565,133049162227742),(1566,36574359943371621388525623),(1567,1080977168656080974),(1568,8412526040113757782044),(1569,4722659249833994739744),(1570,136354877857822),(1571,139104060145821),(1572,8855464075063215849584),(1573,7600761173241754034209),(1574,515043810768819082324989821067),(1575,5111711971772919535653629929406612),(1576,7084333421016562712670),(1577,1121529913449144499),(1578,7084252339176946802719),(1579,62265435571739293001433135),(1580,126456051982451),(1581,702614872076328991),(1582,69520835109785744978460686),(1583,810742502201974843),(1584,98967590600827),(1585,1982587),(1586,1089941486487453758),(1587,869262905857409130),(1588,13825433678),(1589,1139535513248047272),(1590,1139516821281767547),(1591,16644006008),(1592,1007646),(1593,702640713216827423),(1594,9335169500120178032760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400012,get4 s2400012 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400012 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76463bc30f1641 0x2f0e5e1871e98f3 0x1c8a0f1c1e31515 0x1ebc42c86fd16da) (w 0x31f62f287a898f7 0x31fe2f585e30f61 0x3206315862110a5 0x1c925fdcbfb0f39)) (q (w 0x17ac3c64ae795ce 0x85c4234c838ef6 0x22c4514c858f56 0x2a2a643c7f10d4e) (w 0x322e5e58c89986e 0x2c12646c1470dbd 0x9fa576c11315da 0x2c0a647c1d503b2))) (q (q (w 0x85c53f4c918366 0x31cc552869494ff 0x1fe4600871c954b 0x1e7404987089927) (w 0x193632687aa992b 0x1a8a64bc5b91079 0x228a351c7fb04ae 0x63c5154c998492)) (q (w 0x2a2c2f287589937 0x17a42f28856993b 0x1ec42f087ac993f 0x62c3774c9f993e) (w 0x328e2da87fe9943 0x95c34e81470d25 0x30b43754ca593aa 0x30643cf4ca79002)))) (q (q (q (w 0x7642d18b209833 0x32ae09982ce9953 0xcfa656c1990e75 0x6543604caf84e2) (w 0x6a435b4cb18336 0x16dc4284cb38336 0x16643574cb58f1e 0x32de23985bb109e)) (q (w 0x1ad265cc73b0d49 0x1b6a65dc195031e 0x32f665d86b7033a 0x5fa624c82f1891) (w 0x30644c34cbf9392 0x1fbc578880c9983 0x1b1423f87fe9987 0x30ee61d871c998b))) (q (q (w 0x2042663cc610c35 0x1eba664c6d716de 0x11fc4a54ccb88fe 0x1a5445b871e999b) (w 0x245648a8722999f 0x1afa668c0870d39 0x26940c14ccb9996 0x1bac259880099a7)) (q (w 0x9bc13d8c4899ab 0x276e5a989da99af 0x1cf21aec8df06b9 0x6c41a24cd98b6a) (w 0x4a266ec27519b7 0xfdc4364cdf8076 0x338626b84d9198a 0x69e0cc81a70d6d))))) (q (q (q (q (w 0x69c34a81950d21 0x328e65187ee99c7 0x339640985bf1089 0x339e40685b510a1) (w 0x38a674c93916c9 0xc345e640e3828e 0x24fc664872299d7 0xb2c0fc811a9993)) (q (w 0x22ca676ca570592 0x1bdc3728cef98fe 0x33c619f82f50622 0x24fc19f827b19a5) (w 0x5241834cf38e22 0x5fc200808d011e 0x1cdc3f987fb0306 0xc4467543078f96))) (q (q (w 0x276c07d830719e6 0x112c49f87110f3a 0x2dbc34a43078246 0x2dbc36d49db927e) (w 0x2dbc38f4ceb927e 0x33ac0d88b03127e 0xc1c1fc83f713b6 0x3322183c4db0966)) (q (w 0x4724edc44b0b6a 0x9bc43e4ceb8cd6 0x3042679c33f0ac2 0xc446794c118362) (w 0x1b84676829319d6 0xc441868a4499db 0x33b465b81b10682 0x16ec091844b0472)))) (q (q (q (w 0x1bd265bc5bf0b6a 0x16fc2ae8cb70ac2 0x31fc63e4cb78956 0x2c0e0d88b0298fb) (w 0x1a52676c55d060d 0xabc38f8405164a 0x32dc6768a130db6 0xc1c25984ab127e)) (q (w 0x6545d4430789b6 0xc1c65bc187197a 0x48c65b84d70246 0x15845b78800860f) (w 0x32de0ca85bf108a 0x284e51c81951425 0xc1c3928195196e 0x276c6514307927e))) (q (q (w 0xfe427749db8896 0x156c4d287f70d52 0x9dc19f831f1606 0x74c0ea85bf127e) (w 0x264666e899099db 0x33b45c08cf384ea 0x1aa2676c1d303aa 0x6542b0883f116e)) (q (w 0x75467985bf08e6 0x33b42f6855d03a6 0x11cc2f68307032a 0x2c9618a8b2499db) (w 0x31ac679c11d1249 0x166c1698aa7061e 0x6545b787fc99eb 0x166c55e8cf499ef)))))) (q (q (q (q (q (w 0x276c4b28cf719f3 0x112c0ca8123127e 0x209c67c49db8b76 0x276c2b0889b12c2) (w 0x276e2df844b0246 0x27f2664ccc91945 0x33e65ec890f073e 0xc1e23989db060d)) (q (w 0x2f642958b6f0fed 0x16fc2dd819519ee 0x112c0ca81231992 0x33b41838cb70b6a) (w 0x14d424949db927e 0x2dbe5ec890f1466 0x15844b08cc989da 0x32dc4ed85611136))) (q (q (w 0x48c49f8ced060e 0x15844b043078896 0x124c6358a3293b7 0x243c55e839f05a6) (w 0x32fa635c59b17b2 0x2c9465bc93f1366 0x6545094cbf9702 0xc1e183893f08e6)) (q (w 0x284e42385eb0f55 0x33b66368caf18c1 0x9bc1178c470369 0x16a2623c341067e) (w 0x31f442645a983b2 0x10ac08d4cf798fe 0xb24165858d03e2 0x1e9c2f5883c99f7)))) (q (q (q (w 0x12fc5dd860299fb 0x2c8413a8b4f036a 0x2eee0e98341067e 0x30b419f83110dd9) (w 0x1cf4409879f04e2 0xdb42ea855299ff 0x13ec3b2874f14a6 0xa241b38a169a03)) (q (w 0xd740da8d010b5e 0x9c44f9833f0622 0x277421284fb023a 0x295c140829319fe) (w 0xf6a680c55b09da 0x340e1678469006e 0x2e141248c23067d 0x203404983f71146))) (q (q (w 0x34163cf87ef1016 0x341e16485150b19 0x216a629c50718a5 0x11a2684c5df0a1a) (w 0x146a685c2cf0a32 0x34242ea82c708ba 0x10946838c5313ba 0x342650784a898a7)) (q (w 0x2e040d884410989 0x144c59d4d0d88d6 0x285c686885b06f6 0x27cc68483b300ce) (w 0x341c149811d051e 0x342c0798c53181e 0x34142128a9712ba 0x2cee49f82390ace))))) (q (q (q (q (w 0x29da686c4ab19c1 0x340459d4d0f9466 0x8e40918195060e 0x20345a28af09a03) (w 0x31f453f4d118fde 0x204c3cf880b19f6 0x5840b584a3084a 0xcfc27682f5063e)) (q (w 0x24fc13b855b068a 0xd1253fc1d303aa 0x2e141248257049a 0x24c1fb880b1146) (w 0x24fc3cf87ef101a 0xc1c6808a7f032a 0x3434251424d8246 0x3424607828f00ce))) (q (q (w 0x342c68380f318a6 0x109411c8567152e 0x340453f824d127e 0x93618381950246) (w 0xcfc352824917e5 0x27cc3768c230362 0xa04149811d185a 0x2e16403823914ae)) (q (w 0x340604382571145 0x1a94196c1b10659 0xa0461686ed1a02 0x202c2768b8519f6) (w 0x204c3cf880d0ac2 0x2fa5c2c55d127e 0x174030804b04de 0x54c57f81b510c6)))) (q (q (q (w 0x273424f816306ba 0xd444e5435d884a 0x27f42ef835d1397 0x27cc14a87650e9e) (w 0x10944ae8409023a 0xfb424f435d88b2 0x109451987eb10b6 0xfb41ae8a7687db)) (q (w 0xd76212856109da 0xd0419f82750369 0x27f60e981d5063e 0x127c0b181670681) (w 0x27f44e58425139a 0x13b41f68a770eca 0x58e212895d0ac2 0xd720b3c937051d))) (q (q (w 0x9345c2835d82c6 0x14e2126c3070246 0xfb62ed85d9090e 0xc4419f822d02f1) (w 0x2fc118833e9397 0x272c0da4b8584de 0xcfc5da83409397 0x2bf42c481d90562)) (q (w 0x2ed62ad82c90a2a 0x1d6a608c3111821 0x26940da895f0622 0x17623adc2391566) (w 0x336c4fe4d07969e 0x340435849fd84ea 0x332c23f886d1096 0x332c64d8ad099b7))))))) (q (q (q (q (q (q (w 0xd041868b929a1b 0x1eba5c9cc110362 0x722689c7a70b66 0xcfa68ac115022e) (w 0x2acc13f81b5061a 0x65465b4d1783b2 0x335407186ea9a33 0x924600879d1002)) (q (w 0x345c1588b93067e 0x34143b185d9178a 0x24fc2b0855b0a1e 0x78411c8a5712ca) (w 0x1a5c37540e38592 0x30043ce88011392 0x2db433d4c019926 0x324e39787ed0d12))) (q (q (w 0x48c164803301c5 0x38e1268307032a 0x30b437681b11971 0x32e649f88130f3e) (w 0x3c5878a0f13bd 0x19f468b81b11926 0xd044b2893f0472 0x15d41f64d1b8bb6)) (q (w 0x32e408b845b1a36 0xcfc1a085db0bb2 0x35c14d82a9055a 0x65409180e30502) (w 0x38e079824d060e 0x32e60ca893f19a5 0x2102669c9b31989 0x2b8a68dc5b10b66)))) (q (q (q (w 0x31ec4254ae38622 0x2e043ad8ccc98f7 0x65409182391a2e 0x33364d987f48eb7) (w 0x1d6c6668b93196d 0x65449f8d05022a 0x78407180f3060e 0x30640bf40e38066)) (q (w 0x1584071475b865a 0x8e41648a570ab6 0x32e60798cb881c7 0x2152666c12319b5) (w 0x16e44d04cdb8b72 0x9ec2ae8cb89a0b 0xa6c1638939067e 0x1aa65cc24d01ae))) (q (q (w 0x324c68c83b5141e 0x2d405781b1022e 0x87465c8d170eb6 0x24e40ec833f0682) (w 0x38c06b82c70536 0x48c49f823901e6 0x2be1268307032a 0xcfa05acba70ec5)) (q (w 0x1414d82a90aea 0xbb2071c239151a 0xb3c05a80e30a1e 0xcfa176c9650596) (w 0xb2c49f82a9130a 0x1d6e4d282cf03c2 0x2c21380db1611 0xc1c3ad829b19fe))))) (q (q (q (q (w 0x93405782cb0502 0x37c68581fa8eb7 0xaa414d8cff000a 0x15743ad827b067e) (w 0x8e416582cf0502 0x1d6e183824d015e 0x1ebc42c8c2d0df9 0x4742088b84930b)) (q (w 0x22bc24a836b06ce 0x2942348465144a 0xb2c14d800b01be 0x136c1fb8cd4814b) (w 0x329c64a441189ae 0x92449f82410126 0xaa41a0833f0362 0x8e468b82cb0502))) (q (q (w 0x1d6c6668b80915f 0x65412680af05da 0x22bc0524a0f927e 0x344416781e103f2) (w 0x2bc176875b0472 0x48c0ca8307049a 0xcb437648af941e 0x340426b86a50966)) (q (w 0x1e7c4058b45101a 0x15844574a0f9026 0x212c6808850915f 0x186a512c7af0d62) (w 0xbb449f8a251a36 0x1d6c1268c63015e 0x173437a4a8d915e 0x85c426438b8716)))) (q (q (q (w 0xe2c2598b858f62 0x261426b823d190a 0xd0419f81b10492 0xa6c23382a908d6) (w 0x7840fd8005006e 0x65416582cf0502 0x283c4578a8d0472 0x24fc05782ed0eb6)) (q (w 0x93418381950246 0x210c6828850815f 0xbb63d7885910aa 0x18421c5caf10ffd) (w 0x1d6e56682cf006e 0x60a457c1d5182d 0x1fba507c195127e 0x2b3468186a5146e))) (q (q (w 0x269450780f30c22 0x22bc18381950472 0x2d940f8812313fa 0x157412680af03aa) (w 0x1a742a38bd4941f 0x1aac35686af0d66 0x22dc6428242946f 0x27a443e8a37010e)) (q (w 0x24fc4fe8a7105da 0x283c0eb81950246 0x7545b281e1115e 0x1192176c0af049a) (w 0x60c0798611159a 0x29ac2ef86b1010e 0x8e45b281f10412 0x27f423588af03aa)))))) (q (q (q (q (q (w 0x2bc176847f127e 0x2be12681950246 0x93668d8cdb1085 0x186a176c9b31799) (w 0x327c30d487d849a 0x28de2dc883e941f 0x21ca507c24d141d 0x24c1fb89b301e6)) (q (w 0xdf42334873998a 0x29ae1898cae86fb 0x2c4445d80f305da 0x196459442ed8aba) (w 0x19662a882710af2 0x2a3626a889b1815 0x1962594c11d0595 0x2c4445d8b290626))) (q (q (w 0x156c26a853b1236 0x14ec27d89dc8a77 0x156c1768ced151a 0x2f42176cb111176) (w 0x3cc65b453b842e 0xe361c6879e8cb3 0xe34546c4251a05 0x10d2594c2cb0502)) (q (w 0xc5432c8b29151a 0xbb413b833f05ea 0xbb62ae855b127e 0x340ef80071721) (w 0x26c618789b08cb3 0x24fc631855b10f9 0xc1c05782ed09aa 0x314c16742ed832a)))) (q (q (q (w 0x2f64295850f18d6 0x2ca60798cbe951b 0x311c39e4b918ac2 0x10946854c178572) (w 0x203448e87ee98a7 0x254c189811c98d7 0x2d3c24a836106ca 0x31ac2338d0b15b2)) (q (w 0xa4c0f985190a2a 0x2a345c882cb059e 0x65466143658ac2 0x654091836492a7) (w 0xd9605782ed060e 0xa045dd82f50719 0x13b445d8c1719f6 0xc4c623438d886a))) (q (q (w 0xa2447081669723 0x166c5c8811d1776 0x109420489dd12ba 0xa262bb8b2082cf) (w 0xe340b3c11702cd 0x15de59484ed1176 0xbb418381950246 0x12525c8c365015e)) (q (w 0x125623284690726 0x27742128ad90b36 0x2caa1c6c4ed071a 0x48c1c64bbb8b36) (w 0xd9405782ed060e 0x22d416743659722 0x3314049818301e6 0x15842358a8d168a))))) (q (q (q (q (w 0x334a45ac1950246 0x2e46079846b121e 0x11ac48781671689 0x24fc5c884ed1176) (w 0x24fc1b288b5071a 0x2bc18381950246 0x143c146416785da 0x2ca2146c5df0bb6)) (q (w 0x158417680af032a 0x342c2878d0686cb 0xb2c176830712a6 0x2da21c6c365059e) (w 0x2aca45ac1d9061e 0x47405280db1396 0x111422088b50536 0x12541b583670886))) (q (q (w 0x7e416588af08ca 0xa2419f40a5859e 0x2d3c63c829a86d7 0xb2c1c680a501be) (w 0xd940b381230472 0xc1c17680af12a6 0x11ac14640a58ac2 0x24c64c833e851b)) (q (w 0x332c6628c751096 0x48c49f88af051a 0x2bc052856108fe 0x26c414d40a582ce) (w 0xb2c6818acd1472 0xa6a1b2ccc31652 0x8240fd8a57000a 0x177c2ed85a716ca)))) (q (q (q (w 0x21b44398b44871b 0xd94235838d08d6 0x654091893f0472 0x59c17680af060e) (w 0x12bc1ba4365814a 0x140427f86ed03d6 0x2aac352856b065a 0x1384200840507fa)) (q (w 0x1e7c40584db09ae 0x203c4b08809101a 0x169c14d41eb900a 0x70a1f6ca5707da) (w 0x21bc257c93711c2 0x2d945958205067e 0x45422d83ed03aa 0x23721f6c38d022e))) (q (q (w 0x2c3c2d3829b01b6 0xb2c167891b1656 0x25941c681eb07da 0x7ae1ee8239032a) (w 0x7ae0f5824d18c9 0x5fc0c1808f13f1 0x149420d846501e6 0xefc32986690d0a)) (q (w 0x212c2708aab0a86 0x1d5441a8c631326 0x21ac12688550fd2 0x11fc1c68b451996) (w 0x7ac235847908fa 0x8e42f681950246 0x24fc0b380a506ca 0x29617680af060e)))))))) (q (q (q (q (q (q (q (w 0x12cc34a8b030db5 0x1c9426d84d707f2 0x1c445bf80a50e22 0x337415740af814a) (w 0x27f415741678682 0x1a5405281230682 0x2bc0c38cbd034e 0x294a057c0a50246)) (q (w 0x14bc2938a57169e 0x229438e41eb8a62 0xabe49f8bc3134a 0x177c2ed81eb1765) (w 0x11cc389847f0e46 0x8e438780af08d6 0x59a176c0a50e22 0x1b6c15783078362))) (q (q (w 0x7ac39282ed0966 0x11fc39185df0bb6 0x2bc23584730e26 0x2be05282390e1e) (w 0x32f40d383070d29 0x29409180af034f 0x333a0f5c55d015f 0xc1c5df42af814a)) (q (w 0x2940f58725055e 0x28a41ae872083d7 0x158438d8709127e 0x69c0f584730e26) (w 0x2be0528123015e 0x229a0f5c8810e35 0xabe11c8bc3134a 0x1c7c0d38af10e21)))) (q (q (q (w 0x29409180af09aa 0x48c546828d0ac2 0xf7c5b742ed815e 0x243c1cf853909da) (w 0x1354387871917b2 0x15b44fa832a860f 0x254410b8aab0a8a 0x136c26b84ab0e3a)) (q (w 0x1c841c685e908d6 0x1c7c176871b060e 0x48c11c84d5034e 0x69e05780a50e12) (w 0x158438883f7122a 0xbb6052855b0e3e 0xbb40c38a3f1979 0x2202057c0af0246))) (q (q (w 0x1c6c49f82ed98e2 0x2940d38723015e 0x2be5148720814b 0x1ad20d3c5610e21) (w 0x9bc0d88bc916ea 0x2f22183c33f0682 0x2db435a8c11061a 0x1b4c6808691060e)) (q (w 0x24fc35f86d90da2 0x2fcc3564307814a 0xd7649f87ab108e 0x1a4a1b2c8b70d55) (w 0xefe45b869d16da 0xefc1f6c8b70d65 0x6cc1ae83650a4b 0x289c19f83410492))))) (q (q (q (q (w 0x29bc1888c488ad7 0x275434b86f88adb 0x214c3d588470ada 0x29bc1888bca8adb) (w 0x1a1652086f68ca7 0x2eda402c84d0ca6 0x47400388738022 0x29bc188800d03be)) (q (w 0x229e28785d8914b 0x1aca2cfc59f1272 0x6cc1df87b11a02 0x167c18f822b068a) (w 0x15ac2b68805114a 0x24fc2ad8965060e 0xd422e8382860f 0x160c2b0851b0707))) (q (q (w 0x14ac16782c90bb2 0x32f21dfc1f315d6 0xc7a22ecbc9061a 0x8ac22e88a50b3e) (w 0x25940c38341068a 0xefc1838583877e 0x13bc5474307814a 0x1b1459d809307ee)) (q (w 0x1b442ad85610da6 0xefe052893f0db2 0x156c2b0841106b9 0xd0419f81b30492) (w 0x22cc545459f944e 0x2ed418881e2916b 0x31fc17a823914de 0x156c2b0856d0822)))) (q (q (q (w 0xc1c1df859f100a 0xc1e39d869083c7 0xb3c079893f13fa 0x15845c043bf83e6) (w 0x6bc1a2827704ea 0x74c1df859f063e 0x78e05281e303aa 0x8ac34889fd08b9)) (q (w 0xefe0c38341068a 0x29bc3298c9d1911 0xd14115824905ea 0x253a208c1870682) (w 0x1b9449c845d842e 0x167e49f831f0dee 0x1aac34e828119dd 0x10440f982750592))) (q (q (w 0x92411583bf0b3e 0x6641a0834505ea 0x2940f18187031e 0x8be117827e83c7) (w 0xefe4258b6d0df9 0x1172208c31f0679 0x2d945458bcb0492 0x29bc5138311068a)) (q (w 0x2fcc372459f835e 0x135c25986930dee 0x6c45348bc88e77 0x1a4448ac6b51822) (w 0x1b4c3688d0116da 0x289a4a7c6bf0db2 0x229a4a8c965114a 0x9bc18f89390562)))))) (q (q (q (q (q (w 0x15b429281b3068a 0x253c4a8856b100a 0x22bc49f80a50ab6 0x92461b456b83c6) (w 0xd1437b86e505ea 0x15ac0c3818f0682 0x156c4a78c9f12a2 0x24fc05281e3115e)) (q (w 0xd7439d83ec8ad7 0x15b21aec93f0492 0xd7419f88050a4a 0x24fc052894f0b3e) (w 0x7842b08c0086bb 0x924137831f1272 0xd740d98341068a 0x2942ad894f0b3e))) (q (q (w 0xd7649f81e3115e 0x63c37e8a150df5 0x253c2b5859f06ba 0x327c052893f0ab6) (w 0x26820f1c1e3115e 0x44c5a4435d8b62 0x66404382fe87db 0x323c158833e85ff)) (q (w 0xd041158c248a4b 0x4f22b5c1b3068a 0x15b614d80490556 0x119409d843f12a9) (w 0x32da39dc113160a 0x143c14e48058ac2 0x253c4a885df100a 0x156c0f1846b15d6)))) (q (q (q (w 0xa760528583127e 0x2d922c1cd010f3d 0x176c11c85250a1e 0x156c0f1846b0bbe) (w 0x253c4a8856b053a 0x29449f8aeb0bb6 0xa762ad81e308d6 0x1b4c3688d010d21)) (q (w 0x160c40645258d7e 0x2bb22b5c80b0d4a 0xfb41bd81af0092 0xb3c233842103e6) (w 0x15ac0898af508ca 0x11ac51284710a4a 0x24fc4fe894e8093 0x78c2ad829d0092))) (q (q (w 0x322a1f6c93f014a 0xd1417a824904ea 0x6cc67b8a6f144e 0xefc3d745839822) (w 0x2db43cf43bf90b2 0x11c440586ed1026 0x160c1dfc73b077e 0x24fc02483ed0366)) (q (w 0x156c0f1846b014a 0x37c2b64049853a 0x2bd4233846506f6 0x11c42b58113160a) (w 0x22bc2358a250a4a 0x1b5c1ae86d487db 0xd7635f86d90da6 0x6cc1df88af0b3d))))) (q (q (q (q (w 0xa7402483ed06ba 0x24fc0f1846b0ab6 0x8341a24049814a 0x29bc3b181af12a2) (w 0x25945388b6483c7 0xa046168914853b 0x1afc36c89fd14ae 0xefe2f2888086bb)) (q (w 0xb3c1f6c37f03f5 0x15b60898d0308d2 0xb3c01bc03703f5 0x81c576458388ce) (w 0x44c23282cf0842 0x201649f861a8b3f 0x1ac437e808716cd 0xa4c5e449158f5e))) (q (q (w 0x2a7464d494f94ae 0x209a4a8c6b5185a 0x10424a9c11d1102 0x10460ea81d304ea) (w 0x26c652b8b8716c9 0x272e2088a5713d6 0x253c140827119e1 0x1494024823914ae)) (q (w 0x29fa4a7c93f014a 0x1b141fc894f1316 0x1a440cc80870aba 0xd74052893f0a4a) (w 0x124052823902aa 0xbfc581869086bb 0x1b542dc89a10da6 0x1b3c10b895106ba)))) (q (q (q (w 0x24fc35f86d90da2 0x22d217fc049014a 0x289c17a86530622 0x3404354435d8502) (w 0x149641f87a7107a 0x8e452b829306b9 0x22cc355465399ee 0x3cc1408cad0d3a)) (q (w 0xbd410282cf0592 0x6bc67b8a27068a 0xd7452b46538ca6 0x8e4537834504ea) (w 0x254c675435d835e 0x33dc11c8a570526 0x24fc1ae8652916b 0xd7617f8cf70092))) (q (q (w 0x1e9c4228c2d0de9 0x15b45a785da8ca7 0x15aa2b6ca570916 0x24fc2b68a4d19fe) (w 0x194c14982ff19ee 0xd7411c8a570502 0x22044c2494f8092 0x194c67b893f129e)) (q (w 0xd7411c8a570502 0x29342b546538092 0x81429282cf0226 0xc7c67b833f04ee) (w 0x194c292c1d503a6 0xd7417f8049127e 0xd1411588b48ad7 0x6cc20881b30682))))))) (q (q (q (q (q (q (w 0x24fc1ae82ff0ad6 0x78c43e435d8092 0xbfc0248cf7127e 0x38c16741e386ba) (w 0xcfc1a0813304fe 0x76415485db0bb2 0x149452b89b1055a 0xbfc024893f0472)) (q (w 0x24fc43e81e306ba 0x38e1ae804919ee 0x78c07181b31395 0x12411c82ff06ba) (w 0xbd4124832a8093 0x85c2f28a27068a 0x7cc08e40e3835e 0x44c5828c35059e))) (q (q (w 0x29407186b683c7 0x124384871d0e4a 0x156c4b3871e81c7 0x38c36d84b30606) (w 0x12438487250e3a 0xbfe2458b1884ff 0x15b2195c8810e45 0x1c4a1aec48b0b3e)) (q (w 0x1c6c2f2835d149a 0x8e4071832b0e12 0x179405286b7127e 0x9fc38d87090e4a) (w 0x9fc38d80af0092 0x12649f80490e12 0x1afc49f88a30da1 0x1adc043833f0492)))) (q (q (q (w 0x289c0528b250d22 0x1b42071c049062a 0x302a13fc61b0bd6 0x1b3c2f5832b8b66) (w 0x135436b855b0da2 0x29435f8049127e 0x13b42258b6e86bb 0x2cac29c82cf0aee)) (q (w 0x166c546846b073e 0x32ec0248bd9121e 0xd7407180a50d6e 0x15844c386c486bb) (w 0x32ec49f85b30d9e 0x1adc07186b5028e 0x2941ae86d70d7e 0x29435f893f04fe))) (q (q (w 0xbcc10b86d084ff 0x5fc07982cb0502 0x1ad40a38cbb127e 0x1b542f486b701c6) (w 0x29605286bf04fe 0x18145dd8cab0689 0x3234358427f921e 0x15743d786fd0ffe)) (q (w 0x33d2179c4d51922 0x141c2c383531352 0x166c13f852b0a52 0x44c629427f97b2) (w 0xfdc277881106bb 0x21442b087ff0126 0x226c4f18b048823 0x183c11c89930822))))) (q (q (q (q (w 0x9fc3d786fd028e 0x1bf40c7866b05e6 0xbce33582f304fe 0x1354208cc6f0c35) (w 0x9fc2084525927e 0x24fc33582f30a4a 0xbce02480a501c6 0x258c3fb86df0d51)) (q (w 0x15742ad8c910b66 0x11ac2cf86ec8823 0x2ddc62089e91316 0x2a940a389c90de6) (w 0x2fec292caa50302 0x15744d282390822 0x24fc07182f31922 0x29458888bb14d6))) (q (q (w 0x44c5fa44118092 0xf5c36f81431832 0x1e9434e879d0822 0x15744d288bb0a4a) (w 0x3244535855b1622 0x12405280e3127e 0x330465143d785e6 0x278a208c56106ba)) (q (w 0x258c41e8b05042e 0x24fc20888990f4e 0x183c2e380a501c6 0x104617985b50b66) (w 0x1bd437981e30dd9 0x10440c3818f13e6 0x29407185b30b6a 0x17ac62b41e385e6)))) (q (q (q (w 0x22aa208c93f100a 0x1eac3ce879f07ee 0x38c2b0835d0822 0x78c1eb82f3014a) (w 0xd1413a8c6c86bb 0xd94208c1b30682 0x11c440285eb108e 0xf5c1798049014a)) (q (w 0x10d430d436583c6 0xd960f1893f06ca 0x220445b84110d39 0x1eac3d3879f08e2) (w 0x124052893f06ca 0xbce1ae83d705e6 0x11a423287d9095d 0x17ac415842513b2))) (q (q (w 0xfb423343659236 0xfb608982cf0b3e 0x12ba1b2c3651009 0x1e9421289a913b2) (w 0xa541f6848906ca 0x44c48d8b05059e 0x8e41ae856705e6 0xf5c02480a501c6)) (q (w 0x9d462041e383c6 0xd144f986f3061e 0x61c0c78c730682 0x38c02481e305e7) (w 0x1354648891483c7 0x24c1fb84ee86bb 0xd962dd884f0ffa 0xcfc30181b3045d)))))) (q (q (q (q (q (w 0xae447889a90682 0x8e445783a90fa2 0x31d45a7836a8573 0x44c58282ff1a16) (w 0x22bc2b083650572 0x201215cc35d0cd6 0xd960f1835d98c6 0x38c05281e30572)) (q (w 0xe3215cc93f0092 0xd7412689610916 0x12405281e30572 0x51c4f142b98472) (w 0x212437d8b05042e 0x171c2d883a90f5a 0x38c49f836518c6 0xbcc15c81e3014a))) (q (q (w 0x9fa0f1c0e30092 0xa3426d427f89aa 0x9fc26a871f07ee 0x78c02480a50e32) (w 0x1c4a0d3c1e3034e 0x27a423584710e76 0x1c4415783f70366 0x1c8c2ad85610e3e)) (q (w 0x78c052871d034e 0xbb439141a781c6 0x294024893f04fe 0x78c0d3871b0e32) (w 0xa362ae871084ff 0xd14189830f1761 0x1c6a157c1b30682 0x2a940d3827f015e)))) (q (q (q (w 0x2940f18709055e 0x12649f804901c6 0x12a2052c6f31881 0x1c4a057c4a5131a) (w 0x22c4bd40e38b76 0x1b4c239880c834f 0x9fe5ab880a83c7 0xabe41f85bf1019)) (q (w 0xae634e88b70f55 0x12a179ccf70c35 0x30605d80c1073a 0x24ca1aecc070e5d) (w 0x22c3ff43658622 0x83c473436b8d62 0xf5e2f68c7c871b 0xf2a1f6c23910bd))) (q (q (w 0xadc59143cb89ee 0x11ce13a8cd68823 0xbaa196c32d01fd 0x209c47f42eb8262) (w 0x13362668c12895f 0x16a2265c4cb1935 0xc8c4f844ef89aa 0x9ae298826a89ef)) (q (w 0x25e2292c5b71879 0x16dc161456b8bca 0x15b62f588b28587 0x300a2bbc32f1335) (w 0x32945e1459f832e 0x194e4e08ac88b53 0x271a35ac6270ba1 0xc8c4ce46f38262))))) (q (q (q (q (w 0x134626889b28e77 0x29c2263c4c7131d 0x64458b47d192ca 0x20460988c868fb3) (w 0x2a12039c00f00e5 0x16fc32845e18bc2 0x1cee314873a8ca3 0x1ca424c33309a1)) (q (w 0xfe426640738266 0xe3e1b1838e87f3 0xc3c42fcc8f067d 0x22c2da86a49147) (w 0x1ac2455cca306d6 0x252a459c6a50b6a 0x95c5e948b599b2 0x23fe405880d11cf))) (q (q (w 0x16d442888e71095 0x241c45588b311fe 0xb2c5a68d029157 0x23fe2a3881a9167) (w 0x206a483c51d0af1 0xea44a149158aae 0x1e82499c049127e 0x1bbc0bf8943828e)) (q (w 0x21c0d886a6929f 0x1b2407d8183129e 0x1c54401893f030e 0x250c0c0494f8092) (w 0x22f435386ef010e 0xcd438a894f0366 0x22f649f81870092 0x178e35985e30d55)))) (q (q (q (w 0x253e36885eb0d7d 0x128c24f8295082d 0x158445549518b1a 0x206c2f3880492a7) (w 0x161a2f3c049103e 0x95c355480586a6 0x1e7a4bcc217190a 0x62451549859682)) (q (w 0x1c00688729317 0x1d8a439c1df19d6 0x2e4a4c6c1d5041a 0xc7c5b280070022) (w 0x24e44538a56931f 0x2acc4c782a90562 0xd0411589650472 0x24cc45e8345131a))) (q (q (w 0xac413585d8914f 0x149c4d8426b8552 0x2634453826b0ec6 0x8e44998341068a) (w 0x237c4e0426b917a 0xea61d485e68a4f 0x179e49a88cb17c1 0xc4c5b282050cb1)) (q (w 0xea44b28341068a 0x9ae45e826b17da 0xea662489a11515 0xd021fdc3fb0999) (w 0x15b43d04763917a 0x33dc51d48a79036 0x259c3d448df8472 0x28d44a949338f62))))))))) (q (q (q (q (q (q (q (q (w 0x2e8449c49539136 0x254c45a82930562 0x8ac45e88df1136 0x22f41a2826b0ec6) (w 0x1d8e02487a084d7 0x226a179c13105e5 0x1d8c13582f30ab6 0x202c23a86d084d7)) (q (w 0xb2414088a685e7 0xd0417a8345040a 0x1e8223ac049117a 0x22aa3b1c049122a) (w 0x226c45a856104de 0x11d45f683430ec6 0x2f823b1c8bd04d6 0x11d43b188a78626))) (q (q (w 0x9ac45e8bed0092 0x1241358bed0bce 0xbc43d7426b917a 0x1a7445b87a088eb) (w 0x1e822f3c1310f56 0x179c3b1c79f08e2 0x26bc37248ab8262 0x4c43cf87b10f42)) (q (w 0x22f62af876c916b 0x1c522e6c4710b99 0x237e55286a71942 0x1e7248acc070f5d) (w 0x11541b989538aca 0x1e7c3d3898517c6 0x9ac3b6889b0262 0x1ec460f87a092cf)))) (q (q (q (w 0x33dc4b3861a931b 0x22d43d749679136 0x259c0d7861b0262 0x158c0c38cf71136) (w 0x23b245ac26b0eda 0x77449d48ed8622 0x240249dc3450682 0x97c49d83a98752)) (q (w 0x158c44d834504ca 0x22d6135876d116a 0x9ae45a826b1179 0x13842bf82811105) (w 0x1bba2bfc51f0b22 0x95c35445918312 0xd7c53a4883907e 0xdbc54d435f869e))) (q (q (w 0x2d9410289b0916b 0x99411c83a89203 0x15fc3d343a984be 0x1ec43d687ab0f52) (w 0x93467b861b0262 0x215423a88428aff 0x24743ce44758afe 0x24ee5d785f08aff)) (q (w 0x13b41d4833f05ea 0x1ea42a3847519ee 0x9ac49e81310f62 0x9ac23a84ed08b2) (w 0x24ea4b3ccf70c36 0x2b7c40c43038606 0x6bc0d886cf0d52 0x12bc61b876c931f))))) (q (q (q (q (w 0x263c1a082f5061a 0x16cc3d383030dea 0x20f427682490a8e 0x151c49d43038b66) (w 0xc0c49dc33f05ea 0x259c2d98845107a 0x11d467b84ed04d6 0x13b422c83a88607)) (q (w 0x20721d4c83f0b66 0xea61d4876d0092 0x13640d9856512d5 0x2904259877310da) (w 0x61c429881d0092 0x58c2d547738df2 0x1ab440e8c4913d2 0x6c4188830d10da))) (q (q (w 0xcfc0c38773035e 0x9ac18183a9068a 0x2b44377416388ea 0x11fc20286908607) (w 0x16ae2d98c068753 0x97c13284591295 0x208402487771276 0x212c428885904d6)) (q (w 0x13b467b847502c6 0x6fe0ea81be82c7 0x11d6188825f067d 0x2fd23b9c5b31341) (w 0xefc3d5493b8286 0x109424f43bf907e 0x1c545b6881a92cf 0x1db402486ef0f42)))) (q (q (q (w 0x219612b8864931f 0x1db4024898f1045 0x2f4a4c7c1630ac6 0x2f34545899b8126) (w 0x2f9c40d499d9796 0x1c5440e86a710ba 0x1244c781b10f42 0x204440d49af8eda)) (q (w 0xd1412485610f42 0x1db40b180490eda 0xc34124899c9023 0x15846088341068a) (w 0x26bc4088a351752 0x158c4c781630eda 0x2e3443e416382c6 0x2122408c163193e))) (q (q (w 0x156c408498f81e6 0x1fac53b481182c6 0x13b43f5c42512a2 0x6024cec81104d6) (w 0x21c0c180f31276 0x1c5440b86a7171a 0x1db4024899d0362 0x61c0b1826b1022)) (q (w 0x10244ae811c9277 0x26741b28a69084a 0x2044276893b1196 0x2f4a135c16304d6) (w 0x156c13543658492 0x58e0b1855f02c6 0x208440d85b31521 0x295a135c7a11032)))))) (q (q (q (q (q (w 0x24f41354811952a 0x15b2135c76d0092 0x2e644a9493b8502 0x1e843d3879f17c6) (w 0x267609887af0ec6 0x61c4ce81b31155 0x22ae13581310f5e 0x1cf44a5847117c1)) (q (w 0x318c455861a8e7b 0x17a440f48ab9136 0x17a43d5499d8f42 0x2034238881c935f) (w 0x2b5c34e49c790a2 0x1e745cc8be30366 0x4c43cf87a70f42 0x1e723cfc1c1030e))) (q (q (w 0x206a4e5c7a1119e 0x272c2f587f9119e 0xb3c0f78c60919f 0x33f446780f316c2) (w 0x22ec44d879f086a 0x1d8c3d7479f89da 0x1c4c5ce8c5c8ec7 0x84c12380830306)) (q (w 0x61c5fe89c90c46 0x11c440d42138262 0x84c63784350bd6 0xa0417a80f30ec6) (w 0x7bc164833f059e 0x6bc5b0873d04ca 0x22ec3cf8b45138e 0x17ac179421389da)))) (q (q (q (w 0x84a179c98518de 0x9ac0b188ab0aca 0x4c444d8cc68427 0x9ac4778b4b1516) (w 0x84e0b1821317da 0x2a2a2f3c2690bcd 0x4c42f38b1d16c2 0x21f413581bf02c6)) (q (w 0x1e822f3cc63030e 0x159430d81310afe 0x206a2bfc26b030e 0x1e7e3d0873d8bd6) (w 0x33f44ee851f143d 0x84c276857f18de 0x2bc43fb457f8bce 0x9ac0c385651157))) (q (q (w 0x26142d9838a930b 0x15fc13581870aca 0x20642d988208717 0x25421c5c57f0716) (w 0x12ac4b581b1084a 0xe2c40e84d709b6 0x13b40c385e70aca 0x252a1c5c26b0426)) (q (w 0x2a2c6308be90b56 0xe2c5f688ef1696 0x26e21c5c16304d6 0x44c58284650502) (w 0x1e9c3d486bf09c2 0x13fa2bfcc630f5a 0x28ac27080f312d2 0xc0c35b86d50da2))))) (q (q (q (q (w 0x784458430388d6 0x44c23382cf06de 0x3cc51883748bcf 0x8c5ef8467078e) (w 0x14041d4869106de 0xc0c27081b109fe 0x1adc36a86d10d96 0x11ac225851f0bce)) (q (w 0x11ec23b847f030e 0x31dc5f440238262 0x2c142328b610d1a 0x15fc011886b0226) (w 0x9341c5846b08fe 0x9ac1098c63037e 0x12fc4ab402382c6 0x5fc37783038286))) (q (q (w 0x119c07987151316 0x179c27f86c906de 0x21a440f813109c2 0x8c3d088191036) (w 0x9340c3838b08d6 0x1412011c1630426 0x106c1b785811306 0x34321bac46508ce)) (q (w 0x3cc089817f0606 0x1384098872306ea 0x215442587af1042 0x93463180231086) (w 0xe2c23581630426 0x84408e4023830e 0x2d845fb839714ba 0x11941638385069e)))) (q (q (q (w 0x10245d2885b12ba 0x159421988bb084a 0x9ac10984ed0046 0x8e1c5846b02c6) (w 0x2aa462488bb109d 0x44c5b082cf03de 0x211c3d5886d0262 0x2f22181c4ed107e)) (q (w 0x252c23f85b30bce 0x23bc5a5883b17d2 0x11ac181802317da 0x84c11c85ed0716) (w 0x1fda011c16304d6 0x157c13542138aca 0xaf412140238046 0x1fc438a80931092))) (q (q (w 0x4c410b81870ac2 0x206c3b680490f42 0x9ae011876d0092 0x21741a18a35114d) (w 0x24c5e98bed0492 0x1e8438a85610fe2 0x1db4024881d1036 0x158c0b1802304d6)) (q (w 0x8e011855b0046 0xd7a0b1c2750679 0x1c2a135c35b06a6 0x6da15eccb11966) (w 0xc0e06180bf00de 0x1f121afc20703f5 0x90a1bac7c91542 0x1f0a1c5c23d17b6))))))) (q (q (q (q (q (q (w 0x2ef419387bf06ea 0xb8437443758046 0x1e5c3d587a70d7e 0x16321d4c0230262) (w 0xf1e14a842b09da 0xeaa23bc2fd13dd 0x30143cb43ab87e2 0x1b3a27fc13108f7)) (q (w 0x16cc42287bf08ee 0x8c67b861b1a26 0x30143e143a98752 0x13841b78b3688ef) (w 0x1f0408984670a3e 0xc9c3db87bf0f8a 0x11ac2388477177a 0x283c1d4802306ea))) (q (q (w 0x11de0cd871e86eb 0x1efc3e487730f2d 0x16cc14f88448a03 0x8c280861b1a26) (w 0xa7c0cd81ea853f 0xa7e3b680230a02 0xa7a280c4ab12dd 0xa7e01184ff19ee)) (q (w 0x1d1a282c8810f7d 0x186c44c8113084a 0xdd427f829f19ee 0x194a14fc0230752) (w 0xefc429437582a2 0xa7e01184ff053e 0x11ea1d4caf10f69 0xfba1dfc1310046)))) (q (q (q (w 0x129422f89a90816 0x11ee04b83b50952 0x223c45b82e10d21 0x11ee007847a8aff) (w 0x1b3435b89b30d8a 0x15fc079888f05c2 0xc1e23f83068aff 0x26cc66286cd08f5)) (q (w 0xdb2183c6b7060e 0x11222c0c37711ba 0x12ac32a44498226 0x179e57884d70f6a) (w 0x22dc34f847b0751 0xea63de86c108fe 0x15fc079847f060d 0xa7c011811b0752))) (q (q (w 0xc1e00583bf0256 0x22041d4c5eb0f81 0x19563df857f8f2e 0x22ac23888cf1439) (w 0x11c432a8779076a 0xc1c089889b01fe 0xc1e1df802301e6 0x1b2e30d85c9111d)) (q (w 0x16045038b970f69 0x1194233841f06de 0x179c235847101fe 0x1de22c0c00f0f7a) (w 0x136c1fb8c69076a 0x1b362d98a1d0bcf 0x119423384250eb5 0x11ac23880ff0dd3))))) (q (q (q (q (w 0x24743fb46cd8d9a 0x1d6e28084a5076a 0x109442085e90d95 0x11ac23880ff08ca) (w 0x160436687a70eb6 0x4ac14f8023060e 0xbb438d4307877e 0x8c18386550336)) (q (w 0x44c48b42ed877e 0x1efc011857e860f 0x4da2bfc3bf0046 0x317a2c0c0e7035a) (w 0x1cbc0e681cf03a2 0x318a366c9c10216 0x253c36689191112 0x220444782e11382))) (q (q (w 0x10ac43e46cd8256 0x3fa3adc5010946 0x11ac238886b060e 0x3fa183c0230eb6) (w 0x140423584710866 0x17a4420842b0946 0x1b343d38663060e 0xefc2bf82ed0046)) (q (w 0x30ec25f86e0860f 0x66c32f86db03d6 0xbb42bf83070346 0x3fa0f5c3bf053e) (w 0xbb6235847108ca 0x1c2a183caef0b15 0x109468d443398aa 0x127c50e88990aff)))) (q (q (q (w 0x7ac32a80670a02 0x4ac36583bf0046 0x140601183bf0caa 0x1b360798a0d18e1) (w 0xae43adc5eb0d55 0x28f41af80be8573 0xfc436682b9059e 0x1740a188b709b6)) (q (w 0xae60f580610a02 0x3fc3748113129d 0xae4235847108fe 0xb2a15cc0230a02) (w 0x198c1afc0db01aa 0xae41df81eb1102 0x354506865e8a03 0x318a366c14301e6))) (q (q (w 0x54c06d80dd060e 0x12fc4708918860f 0x33f43668307029e 0x35422486b8860f) (w 0x1cbc2f486648d9b 0x1b3417680dd084a 0xc1c238847f01fe 0xa7c0f582b90a02)) (q (w 0x54436d42b98046 0x197c0a786da860f 0xae40d1819b060e 0xefc01181eb0caa) (w 0x22042f5884683d7 0x7ac41f87ab077e 0x44c68686b683d7 0x25144f742b981e6)))))) (q (q (q (q (q (w 0x128c08984bf0d9e 0x16cc413842517ea 0x141430d88991a36 0xea43cb43078046) (w 0xbb42128c628753 0x11fc07f894f0226 0x8c18385e708e2 0x84a14fc3bf053e)) (q (w 0x15fc30d421387ee 0x21ac07f811308ca 0x84c4f4846b08e2 0x7ac1df80231102) (w 0xc1e210858a8427 0x159426d83f718d1 0x1d1c0798d088a03 0x19c6388c63084a))) (q (q (w 0xa7c1df81eb0426 0x3fc2388500853f 0x7ac1098023053e 0xa7e0d6817083d7) (w 0x140639785eb0d11 0x141627681ed18c5 0x7ae0f582130a02 0x10cc0d1819b0db5)) (q (w 0x84e0cd865e8347 0x1c6a219c4bf0945 0x2204280c7bf0336 0x84e10987328aff) (w 0x7ac1df80230afd 0xea40cd8c708aff 0x5440a782128bcf 0x7ac2f3857e8cab)))) (q (q (q (w 0xefc44041eb8046 0x7ac50981eb107e 0x1bf21dfc91503d7 0x27fc2d78147097e) (w 0x13b422c89dd140a 0x10945fa84a301e6 0xefc44d824d0e46 0x7ac3d78131106e)) (q (w 0xefc0f58c6e877f 0x5fc54e8bfc877f 0x1bf417d87230262 0x116601187c70f5e) (w 0xefc0a181eb02a2 0x1a0c0a784588aff 0xefc0a181eb0afe 0x1c8a1dfc1eb18de))) (q (q (w 0x1f1c1df84598336 0x2fa0f5c02303d6 0x2a643e043bf808a 0x157c0f5457f8f7e) (w 0x9340118c508b5f 0x1f122f3c1eb0abe 0x1cba341c79705e2 0x296a2d5c6630b56)) (q (w 0x12fc15c46cd855a 0x3fc23f84a305da 0xe5c09e42ed88e2 0x2a8c3da46e98726) (w 0x226c2d78c508ee7 0x179c01184a3084a 0x13b425c8a768b5f 0x3fc21284650572))))) (q (q (q (q (w 0x135c235847108fe 0x8c2d784ab0bce 0x128c21281c08573 0x70601185e71292) (w 0x11c407f842505d9 0xae40e084ab09ae 0x7ac2af80230bce 0x31c215ccc630383)) (q (w 0x3fc5fa80f3196e 0x12fc0e383b5178e 0x2574254858d0956 0x4ac27689c10946) (w 0x31a2176c5050c26 0x1de430783b514be 0x33f420d842501fe 0x73463045af8046))) (q (q (w 0x3fc23885af039e 0x8c28282ed084a 0x70467b88bb1382 0x7ac2af84ed0572) (w 0x1f2425986e68383 0x85c3428b848573 0x135c15c894117a2 0x50c0a888bd131a)) (q (w 0x93427f861a8573 0xe1a176c02318c6 0x2f543e245058dd2 0x16be3e087bf0f2e) (w 0x11c467b82b906b9 0x1a3455c86188573 0x106c22980f30596 0x16ac0338151093e)))) (q (q (q (w 0x22ec23884d70956 0x8c0f581c10572 0x31c215cc4ed05da 0xae46348143130e) (w 0x3fc0e081eb0aba 0x226c01189490eda 0x36c06e858c8573 0x1b042d98b2e81bb)) (q (w 0x135c23f886b129e 0x12ac25d8bb90226 0x19c0a8849f0fd6 0x10244ae81c7127a) (w 0x8c15c826b084a 0x70417684ed01ba 0x20020e0c1eb0abe 0x6a4348426b8bca))) (q (q (w 0x15743b941a98356 0x70434185008357 0xdcc14642b98046 0x1c841788708851b) (w 0x70428082b90336 0x13b453b42b98046 0x1142176c4a3097e 0x11420d5c0ff0356)) (q (w 0x11c40d5819b051a 0xbb420d842501fe 0xaf40c3806f1856 0x14042d981a3136e) (w 0xa540858af88357 0xae40d582130856 0x7040d182bd03d6 0x8c0d186550046)))))))) (q (q (q (q (q (q (w 0x66c3de41ab8382 0xe9c5fc41c18e32 0xae608a8bf4851b 0x1632176c5a1060d) (w 0x2c82183c2950852 0xecc24f435d8636 0xd4c1a784608853 0xfae08a83ea869f)) (q (w 0x1fa214c429142d 0x22c473407f8822 0xd9c2118a168823 0x20611680808b43) (w 0x182a24dc49b07dd 0x1dea2d5c85b069e 0x179e3c686e30d2e 0xb42305c39108c1))) (q (q (w 0x184e1aa83530026 0x1e32069c0d301dd 0x1cec3d740ef8b6e 0x1dec2bb87a68c33) (w 0x65c0c686928c37 0x1486290870a832f 0x19563ff85b30fed 0x338c3648be50e29)) (q (w 0x206c0cd87c08d07 0x2682374c71d0d0b 0x27426b4719813a 0x3be077884a89af) (w 0x6a436481a50d4d 0x1f1c2d987be8353 0x15de12b85768ee7 0x1fae41e85c10f19)))) (q (q (q (w 0x20de2eb85090b0d 0x20ee41f85c10f1d 0x1d62420c9e70689 0x1362434cb7b14de) (w 0x304443444d9813a 0x21ae47f881c90d3 0x17fa436c5b3107d 0x27467042318462)) (q (w 0x1bbc0c687148bff 0x16320c6c1a30f72 0x68e23282d101ae 0x21420bfc09d02fd) (w 0x43409c486d90da 0xfdc38f487d81ce 0x18bc3e148818e22 0x189c3ff48898c56))) (q (q (w 0x189c4a548a78fe2 0x132c37b48ab97c2 0x264c313881a8997 0x1db604e876d042e) (w 0x1f0a458cc4b0f69 0x1dac27648919122 0x233e19289b4917b 0x20020c0c09d0301)) (q (w 0x208a46ec7f10c42 0x50c0c0486b90d6 0xafe16a82be91cf 0x23be41f81e90f1d) (w 0x23fe64089d11045 0x1a5248ac0930301 0x1fc20cfc6db033e 0x3cc26848b19162))))) (q (q (q (q (w 0x1164410491788ce 0x2466531878488b3 0x67a4a2cb5b19e5 0x16f442a4197832e) (w 0x16c43c9419f8b6e 0x60a3c9c19f0f22 0x2742284183813a 0x136e04e84da88a3)) (q (w 0x16620c2c09d0309 0x2742694599813a 0x115604e845489a7 0x114a22bc09d08ad) (w 0x2741f04453813a 0xf8e04e83e287c3 0x21e21f2c09d07c9 0x2744b74879813a))) (q (q (w 0x22de04e88b69293 0x290a4a5c09d1455 0x27402a4951813a 0xf0604e83c080ab) (w 0xbc24abc09d133d 0x27409542f1813a 0x257604e8a8e8257 0x27a24b4c09d1551)) (q (w 0x2742ab496f813a 0x260e04e8ad48aaf 0x306a2f0c09d0bc1 0x2743a54985813a) (w 0x167e04e859e8e97 0x1f624c3c09d1461 0x27450e47d9813a 0x12604e80489317)))) (q (q (q (w 0x32da4c6c09d1481 0x274011499f813a 0x6ae04e81aa8047 0x1b2a0f5c09d03d5) (w 0x2743bc46cb813a 0x213c26a8856813b 0x6023bcc62b0c42 0xd5440249a1828e)) (q (w 0x166c2a7836d100b 0x1c1a4d9c8e313f6 0x33aa03fcb3300fe 0x106c22949b58526) (w 0x166c46289b29373 0x272e1b983e4918b 0x60a4e8c59d0bb5 0xe9c1f049e381e6))) (q (q (w 0x11561b9845493cf 0x8fa4f4c0870305 0x158c29c49eb8c1a 0xadc2b085f693df) (w 0x27cc158822493e3 0x17dc57583410bb6 0x67c604848b056e 0x24c43d881e844b)) (q (w 0x143423380f3145e 0x122c4f887fd0bbe 0x17dc2b187751812 0x8943e2819f056e) (w 0x230460442259066 0x143448b487b833e 0x8940c38a2f10f6 0x17dc30b85630eea)))))) (q (q (q (q (q (w 0x122c4f887fd056e 0xf8a0cfc19f1812 0xacc2ed4225916a 0x143603781728567) (w 0x21ee23c847d0cd1 0x60a45ac60909b5 0x4aa48bc1950c2e 0x281604989fd8ac6)) (q (w 0x1ff430b881f122e 0x67c36a80f913e2 0x67e15b85f7145e 0x27f248bc0830305) (w 0x2d542ed49f1919e 0x283e2b1824c941b 0x60a50ac5610ff9 0x2f1250ec617044a))) (q (q (w 0x9543e242918522 0x67c3c886090092 0xe8c2ef4a1f903e 0xcfc43784a4944b) (w 0x2fc181805f00ba 0x14e433683a30226 0x67c3c885df0bb6 0x1760cf8791037e)) (q (w 0x27f2514c1990305 0x185c3578a29010e 0x1ff2514c961103e 0x28164b08617140a) (w 0x22924edc44b13b5 0x1f1437d8a27146a 0x20cc0c3819b031e 0x60c0cf8791103e)))) (q (q (q (w 0x276c50248a58c2e 0x113c3908a29114a 0x422452cb5f0896 0x9040c0801f0192) (w 0x193c29c49db8306 0xdb421e843f0bba 0x24c35787fd06ee 0x13f41dc89db010e)) (q (w 0x19dc32385c506b2 0x120423284670cea 0x1f9c41981230226 0x11ac30b87e51062) (w 0x1f140cd88a5101e 0x67c3c886090092 0x171c2b4881f0e42 0x171608b877089fb))) (q (q (w 0x193e16785590bbd 0xddc2b0819f0f22 0x1c8404987fd08ce 0x1d4c23d88568ee3) (w 0x1ff404386af1066 0x5fc0a1880f0126 0x1f140cd861701e6 0x67c3c886090092)) (q (w 0x45433287ad103e 0x1ff42e285690ee2 0x1e4440787210126 0x49c19d447b833e) (w 0x1b5423d8183024f 0x2294235861709fa 0x182402487c50336 0x207c390819f0f22))))) (q (q (q (q (w 0x11ec365885488f7 0x1f140cd860f0c2e 0x67c3c886090092 0xcea23dc81f0e42) (w 0x66c30b88550b92 0x1e4430480490f8a 0x13f640f8721033e 0x19dc21e868106b1)) (q (w 0x12042ed84650a5e 0x11ac09181131182 0x14bc52a41238b8e 0x20cc1dc85df0bb6) (w 0xf8a2e4c4650fce 0x88452246818126 0x176c31e88570b4e 0xce416c82dd060a))) (q (q (w 0x18243a888310676 0x66c2e486690c2e 0x1c8430480490f8a 0x1b542358b31103e) (w 0x11ec42784fd0246 0x67c3c888a5101e 0x20cc3f388310fca 0x24c2ae87fc8247)) (q (w 0x1243e2819b10f2 0x1e4440f87210c12 0x213c09180f3033e 0x157c095412388f6) (w 0xc1630b81230443 0x11fc36a8113059d 0x207c126885503ee 0x67c3c888a5101e)))) (q (q (q (w 0x13f60cd818288f7 0x207c0cd8609024e 0x1772093c7210c2e 0xddc29c836d087a) (w 0xf8c3fe846508ce 0x60406481090042 0xd641dc83fd0306 0x19d433b85230c8e)) (q (w 0x49c36a84810226 0x20c43f388330336 0x207c0cf87910fca 0x2294407872108d6) (w 0xc1423d85c7109e 0x8630b81230256 0x2582084cb611489 0x1244fe41278ac6))) (q (q (w 0x1f1430b881f0c12 0x288a182c19f0f22 0x4ac158833f0b32 0x1e4430487c50092) (w 0x1b5440f8617033e 0x11ac18289610916 0xd64084875c86b3 0x258424385390bb2)) (w 0x1824024812b060a 0x1f142b48617103e 0x84c19f0f22 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,1188999232510689289),(14,727939572995843260595935985704),(16,40212554611971305655649696144947544078),(17,136352395354240),(18,515043509127709532471063355532),(20,126455515504777),(23,12282093703),(24,133605092352135),(27,1035937327380496551),(30,131955422773392),(36,869295341987176495),(39,14362787926),(41,1115127104774152607910333941118177508008804358),(42,1012659133566734209357168435218),(46,186346028628709300637348362350870034085911578775838834),(50,133605092581515),(57,5050884557557899726109563908374667),(61,9334975844785841119373),(63,117659959230487),(64,918831641232777354),(78,7453178230496528367648),(80,113261375783055),(81,117659959230615),(82,810742502202245148),(87,1135019269840666778),(90,9298280542513306984598),(96,435805674616520401644369838214),(105,954879131560116373),(110,133605830647955),(113,117655731068958),(119,136351656632426),(127,14362869846),(129,70376663965755),(132,616567287582849660120770420800),(142,1026919683100868776),(143,644062579161038879),(145,599198948763516103626057973807),(147,133055269691511),(149,11677450286),(152,516155),(154,136905507012789),(173,4612194960923368480800),(174,1089998668676251814),(177,869298093518225553),(179,869282699550007326),(191,279240771163602966),(192,279240771163602958),(193,279240771163570190),(194,279240221072211982),(198,12886179873),(203,85771571175457),(207,133048893849655),(208,941365585442832528),(209,8966135552100313743542),(211,32341680539510592176963601),(212,83572547919905),(213,74961887142613322904313953),(223,133053189316777),(224,125906967076897),(225,873790146729820294),(226,1026919682966642856),(227,873796743799586950),(228,124804368777350),(229,14905419600110310195234),(230,873791246241448070),(231,873793445264703622),(232,873797843311214726),(239,107214464712872),(241,8855401009271242760281),(242,2089335797133173826439968242941962),(243,851243555451494426),(245,74962256289190918019350625),(246,133605830877331),(253,1035923583082487942),(254,1035927981531652230),(256,562985691509030944),(265,7084207325725359611937),(270,11678351531),(271,6973661989615036383370),(272,16173744174),(274,7969961757748177854478),(275,98967590600734),(276,8744666513181148037259),(279,8855504605810728960144),(280,1139544861982433421),(282,517946946456313882),(283,8707655931444491026493),(294,136355684073591),(296,117570471193471488694116358),(301,123616834470152191827386402),(309,1135020364050055227),(316,53199119357155448965939336),(319,117657945587801),(321,122406174417886809864421391),(323,8523422700980447428758),(324,1139544862250991793),(326,914274159763382286),(327,873796744135131270),(328,118209782390931),(331,100067639189650),(332,133053122248883),(333,133052988022930),(334,76171514204273412018725044),(335,56825306493165181198278796),(336,1026935627563204762),(338,20273039378020927273554197639621591080),(339,8966090515553747280019),(343,1080990368768385136),(345,136903694655637),(348,8966144558747664728211),(350,105563317608481),(351,4928942482911772913744474685235238),(353,4464503913093844484121),(354,4353697344013394558998),(360,1094498968359321746),(361,1139547611231649980),(373,270248416591036442),(374,1139544310817661106),(375,8892357580805304238225),(376,70376462540859),(377,1117010365533610073),(383,1121523315238166681),(384,355820107844632593),(385,515041091275998237371667669128),(387,1094498968694874259),(389,2515266397298923014271456770277404),(400,562985691509047338),(404,36574359938868021761269782),(405,576527830633734206),(406,117658281451606),(423,14497276099),(430,76473561182702741327544476),(431,12282192019),(434,797195961876471822),(437,9150512881256066572303),(440,127005875183751),(442,1026931779137937547),(446,1040450275608486038),(449,119310837670039),(450,1035941177416278150),(451,1035945575462789254),(453,62266763768818552872976422),(454,128103306305670),(455,117112015798416),(468,12885909568),(469,932356183070220359),(470,1486230763086635018),(471,1486246156249423882),(475,113263389532298),(479,62870636635067122243977356),(480,51132592922694),(482,116010692018355),(483,133606099312787),(485,133606300901530),(490,6752183905009883537450),(491,1024123),(493,8486470663288824971398),(495,76473745663674070997852354),(496,43985767317518),(497,43985767284750),(498,43435675926542),(499,4501487493026295537711),(501,8486470661088258187398),(502,1080969473349263407),(508,3800466176182080118798),(509,4169428079254035374094),(516,133605831139506),(520,4169446089253156413457),(522,65289410570967669760229521),(523,111610900471954),(524,131955691233424),(526,1522279351851835410),(532,120960373604491),(534,1089988771796639890),(537,139102315061402),(538,14362304598),(548,6752197464743073595478),(552,531473140380483654),(553,531473140380483606),(554,4353895520541424082966),(555,531472590289027094),(556,136347495440417),(558,6161694439867939160111),(561,972895731307823254),(569,869293696008462448),(570,106114617548957),(571,1080925489730166817),(578,8412692696941886718105),(586,9150553451042148909206),(589,8154397743114857177230),(595,138554572234864),(598,914292853273387022),(599,8486371567602402451558),(608,9335079443521531822237),(609,8597155608787634299030),(611,614090799757528876717321748497),(612,508960090381475872),(613,5755861585888155000854),(614,463918595744325646),(615,3210012709596625575950),(616,2914864812663677116438),(617,576514084792107088),(618,139104932995265),(619,576514084792107040),(620,576514084792041504),(621,576514084523606048),(622,16616688737389691836617105506075492358),(625,436879402505281550),(626,1094498968694866066),(627,16242229475),(628,1982691),(630,1884387),(631,1139543762806513837),(632,3800470679781707800623),(633,977343248056573984),(635,4722659249834464370713),(636,138554371711148),(638,3578961118362373111822),(639,1572927),(640,1035933474257379361),(642,69521130730605173787492486),(646,66496823744058005491163275),(651,103916064104594),(656,58033051536459823407415313),(657,127005875363990),(658,4464580493531110973495),(659,1597596),(667,1117024664621465768),(668,1080992019110232232),(669,4501487472134567878682),(671,3542054117767945510950),(677,6442836011),(678,309520977762821076142776508458),(681,1085495067303846033),(683,70376663900219),(684,1080992019110232231),(693,4722929492202868924445),(694,481918149437308975),(697,1007731),(699,4169428061659701846030),(703,569510451012153471174535954496),(704,5792966772361025167496),(705,69521204589655556948820118),(712,702614320642777113),(713,4722659249284238778385),(714,968391031765778567),(715,100616656593031),(716,508960090112598033),(719,292759816382890001),(720,133605428469966),(724,8855139796090580492315),(725,73450766964290252902662348),(726,1135041812513841332),(727,8929260065150082744367),(738,972895730905047175),(742,4464634545523806445655),(743,4464621008332886630425),(752,563014832325795902),(753,138548129783824),(755,6715317473095247585306),(762,1040449725315375251),(763,133056343490679),(767,614090802635468669987398058016),(770,9335174031211019157681),(773,972895731106586825),(776,73148498413213370851410054),(777,16309051574),(778,4169256927623446388768),(780,9149877826425245270048),(781,8486321960927633989646),(782,16913465473),(785,549472143847866410),(792,14351864145614343323654),(793,6604465837232600956950),(794,14499438098204019736582),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(800,2203913),(801,3318025),(802,136905372786904),(804,3318043),(805,14499591230488700059682),(806,1080943079298834479),(807,75264487744112721684521110),(808,3837386685927263756335),(809,1026931779137937562),(810,1117019165250478158),(811,3350823),(812,1026919682631073959),(814,106115489980585),(815,80273610948638),(816,995414279334748358),(817,1035908187906162790),(818,1089951383434608754),(819,1080944184179867760),(820,15052993570294320398402),(821,1876088),(822,128107534688406),(825,12507189738243388162054),(829,702641815480746012),(830,136905574195431),(831,9039467613147485446204),(832,360331405596942367),(833,10201727009),(834,105560230076447),(835,123315045737123898500644930),(836,80273610948714),(837,1859759),(838,136355885244595),(839,391843406298734618),(843,4612167936026263920666),(844,12281339943),(848,508960089509019662),(849,8855364976073895190575),(858,4464643554371925901368),(860,684627416971264024),(861,139104932790453),(865,601702334265841999153923293240),(867,551287843544848758134280123521255644184582),(869,2596450523211174855411619569459232),(870,139102986346675),(879,3579024168757156331537),(880,133605428011155),(884,12885770273),(889,8486321961477389803534),(897,463919145969926223),(898,626472924513734003457416249532),(908,68727396507707),(915,9335169527061703000269),(917,819735405792378934),(919,80273610948666),(921,864771402066083904),(922,9150666042123619876896),(924,927827845304074318),(925,544971292731113504),(926,8255176763),(928,2914864813214439620625),(931,968389380350853254),(933,62266764043539230660755478),(935,1121529913046393045),(937,4612194960923368488992),(939,9335147001364232749195),(940,1135006073687965820),(941,79173092073488),(945,136353803870266),(946,136903627784393),(949,136905574113449),(950,1116988373757026347),(951,9335174029561080225960),(953,1117019164310954048),(956,9187568525928710422625),(961,126458199982199),(969,136355683680375),(975,1007712),(999,5756032695184325312527),(1000,76171514204273412018700455),(1004,220377507796802436481744510990),(1013,126456051982442),(1014,1134987379708313724),(1026,16376553667),(1032,1035928531555983534),(1051,75264635376620353927921863),(1053,1080990366620901488),(1056,1121515067424448672),(1060,355810211233259542),(1069,133605160050886),(1070,783705507583754289),(1071,8855306453474908422288),(1072,508960089509019718),(1073,1026942225639678146),(1074,4169243409676597714961),(1075,614061784394123961498654203919),(1076,9298028294199628144764),(1077,138554572120160),(1078,1117024664419229808),(1079,134706416558269),(1080,1139547611030003891),(1081,8412539555310954938488),(1082,105565331505215),(1083,436897547735801887),(1085,123314123386405014953541657),(1086,65289927079803932852248712),(1087,1080943081916342302),(1088,1080977166776803358),(1089,8855473062466562695215),(1090,1026940026280878283),(1091,8412670175645416308881),(1092,131954281291873),(1093,626472924513747514806054297794),(1094,3800308532600855978026),(1095,508942495779250208),(1096,8855301932278463569979),(1097,12282380311),(1098,869294795654430866),(1099,8412683683694915035271),(1100,126458199482487),(1101,136354878636151),(1102,1139544311153000629),(1103,136353804632183),(1104,136354878374007),(1105,9335133471322622247056),(1106,1089936538416652375),(1107,136353267327054),(1108,9664208929),(1109,1116991675178483841),(1110,133605831123122),(1111,133056410607785),(1112,927847086824210465),(1113,73148498557346153328181398),(1114,535981687877271584),(1115,508960090112655377),(1116,139104596893867),(1117,1139544311555612853),(1118,136905574080681),(1119,76472675527300427052957836),(1120,136904768675993),(1121,1139547611231568050),(1122,76473745663681218024767700),(1123,9335174029558261653676),(1124,4722659249834732945440),(1125,132504104542368),(1126,12885958686),(1127,4722875425365692899360),(1128,86322065752122),(1129,12885958714),(1130,16913006721),(1131,80273610948704),(1132,1135013221050351772),(1133,1049431081818857606),(1134,138552290582606),(1135,10470162465),(1136,1802435),(1137,16980418780),(1138,1117005969500332110),(1139,698092029250625550),(1140,963875885588340800),(1141,117659958960158),(1142,869290946961080477),(1143,8855473083357954695207),(1144,136904701452441),(1145,9335079443522337177794),(1146,1117010367546597430),(1147,136905573982361),(1148,1121529912374952103),(1149,1116998272918749241),(1150,136353804116064),(1151,16913399937),(1152,8929260060207113183406),(1153,14315123807345938333762),(1154,16980418748),(1155,1085497266528452713),(1156,136353804115998),(1157,136347428249630),(1158,120956615057555),(1159,139104933011672),(1160,73148498413213370851410063),(1161,16309330098),(1162,2914864812663677116442),(1163,644048833722179606),(1164,100059920646177),(1165,14430003350),(1166,508960090113040416),(1167,1117025761380720704),(1168,1116998272918937664),(1169,132504104698031),(1170,1139547611231699122),(1171,9298028305192797995054),(1172,1139547611231748312),(1173,16644055070),(1174,16644964481),(1175,16644571265),(1176,136351656714294),(1177,1134969234678841402),(1178,1139543209829310624),(1179,120960373612683),(1180,103916131229862),(1181,806203161198420015),(1182,1425471),(1183,516143),(1184,1134992872366907451),(1185,52778638745627),(1186,76473745663674068514472104),(1187,1089956879381569597),(1188,436899747295928352),(1189,265729972281516054),(1190,508942495175229454),(1191,10201554968),(1192,576527828351696951),(1193,11744690234),(1194,116560246309013),(1195,563003285104230429),(1196,7563885732483294199948),(1197,136354877939814),(1198,563014832191529022),(1199,216198623187427342),(1200,133056343752823),(1201,126454307012635),(1202,2040037),(1203,133605428486346),(1204,576523981403512894),(1205,1080977169931051089),(1206,4612235519711515525162),(1207,544988887132012576),(1208,1089992620221554834),(1209,8412683687543608770754),(1210,36876591452328370553446455),(1211,797171222059499534),(1212,8855085706165807865899),(1213,3947882487389488463886),(1214,2028448957264014187361744988487686),(1215,1035927976296177703),(1216,76473524235177996792119450),(1217,436899747295928349),(1218,70377133752379),(1219,2914864804417272725521),(1220,9039481125597648617532),(1221,549504033309073470),(1222,4722929486155286315037),(1223,680086977596620831),(1224,76169447889678791387455633),(1225,136351119769643),(1226,1049465171377447046),(1227,3800308532600788828174),(1228,1035947225669755014),(1229,3947959048583220944927),(1230,16241352800),(1231,7600761145750876053526),(1232,2287661995112265916430),(1233,79170139185167),(1234,113259361722383),(1235,12215238719),(1236,1139536064882999490),(1237,9335079437474352136386),(1238,995357646566055968),(1239,131949650665584),(1240,8929260060207113158824),(1241,76473745663681218024734920),(1242,8965941876972485673080),(1243,12886081569),(1244,950324398467506198),(1245,1103514963975757970),(1246,8389615712),(1247,65289410570967669760229511),(1248,1597594),(1249,905332938320978086),(1250,1080959577744744497),(1251,1117024663345430617),(1252,113260167282715),(1253,463918595677175822),(1254,133605092835482),(1255,7084252354570109820987),(1256,136905506881749),(1257,8412710712439907877058),(1258,131951865233435),(1259,936862535503896711),(1260,968389382498336903),(1262,134156727894231),(1263,14094540954),(1264,126456051982423),(1265,680077630741143566),(1266,4243233079294842822703),(1267,111605799575566),(1268,2287607951916737413137),(1269,580990743364321294),(1270,2914864804417272758289),(1271,1080992017096761512),(1272,69820188958170200666505248),(1273,12953428128),(1274,139104060407869),(1275,139104060383445),(1276,123615100291544634567647238),(1277,1139547611231781084),(1278,15502655534),(1279,3578947591070816616470),(1280,133605160050838),(1281,117269494144196338226946082),(1283,927847080649941007),(1284,118211594494102),(1285,6715398548333900587023),(1286,1121515066753458342),(1287,136355683623031),(1288,122105197422654854925770786),(1289,16107135088),(1290,133056410042446),(1291,120960373604556),(1292,76473745663681218561597640),(1293,4464404833902378024992),(1294,534855081124773986020482080782),(1295,8928760122710826557487),(1296,127005875159175),(1298,136903694819465),(1299,106115489833113),(1302,216198623187427345),(1305,133605831155925),(1306,106114214789265),(1307,1080990362393010288),(1310,1035925232752582790),(1311,139101174235293),(1314,1089970077414260850),(1315,5903647236803349586055),(1316,864790096045736000),(1317,8412584591307564245127),(1319,118761685926023),(1320,132504104698025),(1321,69521204589670402503540930),(1323,1035928531555958952),(1324,15906521293),(1326,564559297937638673671957897362),(1328,14765605011),(1330,9335151504963860447420),(1331,1121530463808970968),(1332,106115020095645),(1333,139104395731117),(1334,76473745663678469782438082),(1335,106115020071065),(1337,1121529911972389045),(1339,9298276039463033012434),(1340,7121294492848293650486),(1341,136905573965977),(1342,544755278406032920444406988938),(1344,115462748348618),(1345,1040450275608510671),(1347,1049465722005545138),(1348,4464404833902377828377),(1349,98967590600762),(1353,1491007),(1355,1040449725516931207),(1356,36876591452328371157786706),(1359,950316152130297935),(1363,139104597278893),(1365,486447590205251631),(1366,9335079437474217869466),(1367,7379566912182498173062),(1368,7933036814230610911367),(1369,8855306445777454497936),(1370,4353949574183454040134),(1371,8929215041255417430220),(1373,6752183905009883537422),(1374,1121530462466654360),(1375,1139544862251253964),(1376,626472924366137526820678467778),(1377,8116959251233207746591),(1378,14765604891),(1379,76473745632148872733720770),(1381,869291495575978128),(1382,14161469587),(1383,9335169527061367455956),(1385,1139544311555858642),(1388,1139544311555875029),(1389,972895730301067417),(1390,72542264228618128427761696),(1392,139104932921525),(1393,8412584596254762442891),(1394,62871706699349633019265160),(1395,138548935098401),(1396,927841582420713487),(1397,136904701575337),(1401,7969754636150751019153),(1403,73450730012249808406995078),(1405,990905181410640010),(1406,9298276039463032750258),(1407,10470252679),(1408,1026942224498704541),(1410,118209782366361),(1411,1139544862318362829),(1412,115462546604170),(1413,1121523315238314134),(1414,136905372664009),(1415,9187505488733838868674),(1416,1974499),(1417,9187505488733100589209),(1418,1139547611231781052),(1421,136905506881717),(1422,139101174407344),(1423,8486321992267675230262),(1426,139101174210705),(1427,7195099482442733838508),(1429,1121530463741853863),(1430,120959836332171),(1432,136905372663977),(1434,7896030713549163741318),(1436,1139544860908757149),(1438,16912441374),(1439,10335526995),(1441,136349643120727),(1442,136353804386393),(1443,684613670324084766),(1445,106114617516192),(1447,16443400371),(1448,1049465171041706152),(1449,7896134288640320413774),(1452,106115489980583),(1453,124806650757288),(1454,70428415467721786926940354),(1456,139101174358189),(1457,8855364996965891448886),(1458,133053189357734),(1461,7121262966551994310710),(1463,76473745663672971284521112),(1464,4612235490020875821085),(1465,15369650290),(1468,119311374590104),(1469,106114214731921),(1470,1425454),(1473,292760367212609550),(1474,138546786983979),(1476,103916131229846),(1477,16711819465),(1479,9187577558970112794791),(1481,564558994783788007437322297478),(1482,9187577558970112794774),(1485,8412526040113757872262),(1487,100067302817846),(1489,927820695659610193),(1490,133605160050823),(1491,1121523862846480534),(1493,12953550881),(1494,4612194978516896579613),(1500,8412710711340798935190),(1501,9335174031211019157671),(1502,516126),(1504,968374535332282392),(1508,810742502202212376),(1509,98967590600810),(1510,927840490828922958),(1511,8486430115490425069607),(1512,549472143847800858),(1513,481917598943272974),(1514,4243237584543737667631),(1515,100059182391339),(1516,139104933011688),(1518,990911229328998604),(1520,98967590600800),(1524,1035926881885814886),(1525,117660630130774),(1526,139101174407328),(1527,3800277003555106447377),(1528,648550785088839695),(1530,1094500068206264470),(1532,355825057190371342),(1534,549472143847866394),(1535,927794302950825999),(1541,70376932425790),(1542,4501275802401721540637),(1543,138555110088899),(1544,106114483200145),(1546,562985691509096480),(1550,70376932425787),(1552,698125016478736434),(1553,7896075762190894997590),(1555,76472675437228434505547921),(1556,7896075754493575372886),(1557,7859033637662647066764),(1558,562982392370028573),(1559,3579024164908865626129),(1560,6678442016945168629896),(1561,873798942822842502),(1563,55312857734841419310694447),(1564,62870046285209169762017416),(1565,16241352734),(1567,1080977168656080974),(1569,4722659249833994739744),(1570,136354877857822),(1572,1080962878159519856),(1574,515043810768819082324989821067),(1575,5111711971772919535653629929406612),(1580,126456051982451),(1581,702614872076328991),(1584,98967590600827),(1585,1982587),(1587,869262905857409130),(1588,13825433678),(1591,16644006008),(1592,1007646),(1596,1139544862251032757),(1597,1135043456009175087),(1601,12214820918),(1602,131948911910955),(1608,132504104411281),(1610,113253590360079),(1611,126451824091242),(1620,1139544312495177909),(1625,83569393803297),(1626,1117024661198004336),(1630,85772108308513),(1636,76473745663675170307776664),(1640,648550235332927503),(1642,9298086840441269624910),(1646,106114214764689),(1647,43866308891222801248818069028651270150),(1650,1135033564296872055),(1651,1117024663345487984),(1652,133053592035494),(1653,810746350761476216),(1658,76473745663674071198998696),(1659,2064507),(1660,1139547611231543464),(1662,15436046438),(1665,8486470663288825241750),(1671,9298276039463033053394),(1673,136354877857850),(1674,1022435325195247754),(1677,133056342990967)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400012 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac5b081bf1489 0x67c3c886090092 0x2d72182c617103e 0x1f9c18285ad0aca) (w 0x207c30480490256 0x1e442ef85db0c2e 0x1240958563033e 0x1e4430b881f0c12)) (q (w 0xac45ac4305833e 0x4ac1828a0d06b3 0x185c40f86090092 0x67c3c887c50bb6) (w 0x1824024812b024e 0x1e443e28617103e 0x6fc0844305833e 0x1f14024812b060a))) (q (q (w 0x207c0cf87910c12 0x8c3e241098c2e 0x4240cf87910c12 0x4242af884e8213) (w 0x18243e280490256 0x207c0cf87910c2e 0x1c8430b89e28213 0xff608a8664860b)) (q (w 0x8223dc617122d 0x1c84084825d0112 0x9761fb88768043 0x15943fe855f109e) (w 0x120640f81090e42 0x14e43578b8b00b9 0x11e42ef81bf0042 0x1ff4240846b08fa)))) (q (q (q (w 0xaf4332847b0aca 0x45c08a87210daa 0xcd440f80f30226 0x1e442b189610212) (w 0x862af884f033e 0xa6c02ec2ad1655 0x8416582cf0abe 0x2c0cf87910ac6)) (q (w 0x70c566874688f7 0x158c4b081f508f6 0x1e4401082cf0fce 0x45c1fe4021833e) (w 0x49e0cf8791024e 0x5e2063c0c719bd 0x50c37d806f0566 0xce40bf82f502b2))) (q (q (w 0x1abc2558261148a 0x13f410680890992 0x182412e846b0bbe 0x66c01082490c2e) (w 0x1ff440f81090e42 0x49e0798565024e 0x9b435780890609 0x15943fe8127109e)) (q (w 0x424390819b0042 0x13040bd4127903e 0x8044a3885700ea 0x18243f388330672) (w 0x6e43d681090c2e 0x14bc2ed848b161e 0xab415482ab0cca 0x98c5228291174e))))) (q (q (q (q (w 0xcd43f3883304da 0x424390819b0492 0x7d40f782cb103e 0x148c4b08021059e) (w 0x5660cf8791024e 0xb2c291805d059d 0x5640cf8791024e 0xb2c005829a80bb)) (q (w 0x67c3c8812700ba 0x4f451284c082b3 0x5e40dc88570916 0x1eb44a381710402) (w 0x5640e180db01a2 0x984115822d0672 0x7d44b0805d148a 0xb3c29182cb03de))) (q (q (w 0x924390819b024e 0x18243f388330042 0x42419a881f0c2e 0x14e2010c19f0f22) (w 0x3d431d405d8cda 0x49e0cd872081a3 0x46a010c021141d 0x1ff20acc0030016)) (q (w 0x49c40f41b989a2 0x15840dc41c38212 0x10c4066897c8373 0x1dd407981b884bb) (w 0x70c39086170042 0x11e409141b992c2 0x843ba881f08fa 0x190c06382828247)))) (q (q (q (w 0xbe43d640c7811e 0xa8c16e80c70396 0x20c419d833902fe 0x185c30487510fca) (w 0x3cc01087750212 0x1b5409180a70386 0x67c3c881b90226 0x48c45a84010e42)) (q (w 0x1b540e1881f143e 0x67c3c881b90226 0x213a053c0210eea 0x24c3fe80a70aba) (w 0x60c39080210eea 0x1c840e180f30c2e 0x29c4f486ae814f 0x185c07981c30e42))) (q (q (w 0x1372053c0210eea 0x32402b801f03fe 0x60c0c08241047e 0x158468d40578546) (w 0x18c432d80f505c6 0x1f9441886370c96 0xf52063c19f0ea2 0x67c3c886170446)) (q (w 0x48e05380210eea 0x1eb20dcc8b5103d 0x135a0e1c10905ee 0x18e40a2830b0d0e) (w 0x1344064860904a2 0x1eb20a2c63d0c2e 0x51400f824305ca 0xcdc0e18a111406)))))) (q (q (q (q (q (w 0x18243a887e51062 0x207c0dc83f50126 0x1344084824b049e 0x185c3fe80210eea) (w 0x70e2ad8d1a828b 0x70c17180f70d8d 0x20c4508864b0cb6 0x1e4430b87510fca)) (q (w 0x92c12780a7033e 0x42406480210eea 0x122c29885828387 0x1b542ad89611182) (w 0x70c16d82d910aa 0x1e4430b84d1028a 0x24c0538109033e 0x6043fe80210eea))) (q (q (w 0x843ba80930c2e 0x15c19c41458ffa 0x1f9441880578676 0x42430b86090ea2) (w 0x1ff401087750126 0x516390855d028a 0x93459880a70b05 0x203c010819f0f22)) (q (w 0x156c0a2846b114a 0x203c2358a1c828b 0x843ba8093114a 0xdf440741c38e42) (w 0x1b2c26d41ff914a 0x88e30786170c12 0x207c0dc83f71429 0x70a0dcc145109e)))) (q (q (q (w 0x514427881f07ee 0x7fc3fe41c38372 0x29c0dc846b0386 0x119c1bb864e8373) (w 0x67c3c8846b0387 0x25841268145014e 0x70c3c841ff8372 0x9340a280a7033e)) (q (w 0x4a2127c1b912c2 0x1004334803b01ca 0x72c0638643116a 0x78409180530c7a) (w 0xce416c82dd059e 0x1d443f288310676 0x67c3c886170c12 0x23c1dc80a70212))) (q (q (w 0x7fc36a8599011a 0x1dd40a2884f143e 0x93c587881f0042 0x258412687e71066) (w 0x185c55d87210372 0x287c053819f0f22 0x843ba8145109e 0x8424581c28043)) (q (w 0x514053819f0f22 0x860dc824d12c2 0x177c1ca8559059d 0x14e245803b88ce) (w 0x6e44b0803b0499 0x67c3c880a7028a 0xec23584da8077 0x213c01087fd07ee))))) (q (q (q (q (w 0x49c40f8609028a 0x302c010c81f0212 0x23628e86508077 0x29e313847109a5) (w 0x30e2063c0b702f5 0xc944c540e5812e 0x12e1d0804a8213 0x136a091c28d093d)) (q (w 0x2192093c3f70c5a 0x1de442a4129927e 0x3cc22b41458c4e 0x6e60988796833f) (w 0x15f20e1c3df121d 0x4aa0ffc6090c0e 0x18bc5f0424f8482 0x18b43dc426d9492))) (q (q (w 0x1574141c889103a 0x75c0ed826c851b 0x18bc3d9429183ba 0x18bc3df42a38faa) (w 0x18bc3e042ab9032 0x18bc40f42b39036 0x181c2a085af09c2 0x234c15982170556)) (q (w 0x1e14317877c85c7 0x1fe03f845685cb 0xbde40f862f0f89 0x1fc20ffc4e103fd) (w 0xbe614687b50c5e 0x166c182c5d9125d 0x24bc46a839f05c6 0xa0c2af812b0ab6)))) (q (q (q (w 0x15bc18242e38c1a 0xa0c46a89a90bfa 0xbda185c2a30522 0x234c185859b17aa) (w 0x156c155892f11aa 0xa0c2af812b0566 0xc12171c2e30c1a 0x17f2182c2830aea)) (q (w 0x15e42ea839f11e6 0xa0c1518291125e 0x2354171854513ee 0x1824303897485c7) (w 0xc2c48082e48617 0xaac17b84e111a6 0x157c159858f0b36 0xc142d382830ab6))) (q (q (w 0xb8e46a892f05c6 0xa34177840d17b9 0xa8c17188630506 0x163c54c42e58522) (w 0x127c2fe82b30836 0xf4c0d086090c0e 0xe3c4d982f70826 0x24bc46a8283051a)) (q (w 0xb942ad82ab0343 0xa4415188630506 0x13b2171c2e30732 0x2d742eb42e58a0e) (w 0x153c50b430594ce 0xe3e54c82b28617 0x8ac15581a10af1 0x12ec2a986030ab6))))))) (q (q (q (q (q (q (w 0x8820d0c8d506c2 0xa0c30688cd0126 0x12dc586836c87ab 0x24bc15182910976) (w 0xa4646a82e30506 0xd841b188c5156d 0x24bc14888d5051a 0xdb2151c28305c6)) (q (w 0x9b42d285510342 0x238c4708ae10bae 0x24bc59888d50522 0xaca0d0c28305c6) (w 0x48c50c82f7156a 0xdcc15181a10a3a 0x1824225855b0556 0x238c1ea892f0506))) (q (q (w 0x48e46688d50522 0xe3a0d0c2e30bb5 0x19145ae82ab0836 0xa3430486070bbe) (w 0x163c17188e10506 0x2fac0d0859b05ee 0x24bc46a82910246 0xaf40c987b88247)) (q (w 0x48e09182f88343 0x302a136c6f30c35 0x21d409542838246 0xa461928c0a851b) (w 0x200a151c4ff0505 0xcb438986ed031e 0x200c0cc87128557 0x2522155c2ab0d4a)))) (q (q (q (w 0x12440142b38956 0x232c409880d0c3e 0x289c3b38c23062a 0x3fc0278c29035e) (w 0x104087813685c7 0x202c2e1878c85ef 0xcec15d823c85f3 0x136215dc6170c12)) (q (w 0x28cc4e8432d880a 0xf5630f8c0a871f 0x243a196c62b0659 0x76446343fd9626) (w 0x103616b86b48803 0x1932209c2d51435 0x10c6120824312f2 0x11e6236846f0cd1))) (q (q (w 0xa0a23dc6211319 0x100c4814283866a 0x27cc09143ff87fe 0x127c20b84a28807) (w 0x12062b181ea88fb 0x8a260c061048d 0x64c0c144d1925a 0x45408b86668327)) (q (w 0x6d609981b489a7 0x13e226ec4250bed 0x307227cc2330bf6 0x183c4b644fd8b7a) (w 0x153e2dc80208a83 0x15da29cc39f0a71 0x11c426b4553810e 0x15d60a3817e8adf))))) (q (q (q (q (w 0x24c11f82e71191 0xcc45de42e78c0e 0x4c412a82e68aef 0x15f61e48ae485cf) (w 0x4f22c1c4711239 0x6b420a413d8086 0x11260878448882b 0x274a296c52d0749)) (q (w 0x166609b813b0742 0x136a05cc0b9018d 0x6cc06240c788e2 0xe345a880be8b4b) (w 0x16b61998182871b 0x1f522d7c54f1815 0x18ac38a45c98426 0x68438a45d58e3e))) (q (q (w 0x114a0d0c2bd0d92 0x8215ec4d7167e 0x17ee60585f78b76 0x1c9430bc95d0e39) (w 0x2c4c08d461b8e3e 0xc940dc462f961e 0x7060e08816864b 0x18c64b58ba31039)) (q (w 0x30231bc17f0e29 0x1bba060c00300e2 0x18145b246439296 0x21745164647840a) (w 0x69c40d464b8d4e 0x1e820d3c7a10d4e 0x193e4c9876d0c4e 0x194645384d511b9)))) (q (q (q (w 0x24f232dc6210e49 0xf52332c13112a6 0xf6c40087ef0b7e 0x33dc2b287fb0fee) (w 0xab45a78ceb16c2 0x2e5429181ef03ea 0x171c33282cf0596 0x2dc438843d58046)) (q (w 0x26245c7466d8502 0xbd461f866d0592 0xcfc67b88010dd6 0x8c12f8b6108ea) (w 0xd645e6466d8f3a 0x19b401181ef171e 0x17641cf89ee8ceb 0x99452e8a0d055a))) (q (q (w 0xb2406b87cd12ca 0x16fc15e46778046 0x128c21287ef16a6 0x6bc0b0816b0fe2) (w 0x26e20b5c187063e 0x1fbc23585870b7e 0x5ac0e1890f0b36 0x1fdc49c8ce909da)) (q (w 0x19dc1a28563067e 0x25943e6866d0cea 0x15941ea80f30046 0x1e842ba86ee82d7) (w 0xd140c38cdd0e2a 0x207442e853e87ab 0x295c1ea812b0f42 0x4ac0248561147a)))))) (q (q (q (q (q (w 0xb1c01981e101e6 0x21744af871487ab 0x8ac5cd4575903a 0x26d2336ca35068a) (w 0xd041a28ce90456 0x19d616485c7146a 0x1e8417a856d1035 0x1c5432187a08cef)) (q (w 0x12433a81870362 0xa22357c02301e6 0x27a438a42898b36 0x3cc0c380490d4e) (w 0x1abe09583d50d5e 0xa0433bc0490ced 0xf5435783410592 0x2fc421843d58256))) (q (q (w 0x28b438446af847a 0x8ac67546b58d3a 0x25e42d482ea8d8f 0x81455942eb8d5e) (w 0x193435a45a9868a 0x14fe024853e8c9b 0xd1451a82a90d8d 0x33aa357c5c70682)) (q (w 0xcfa35ac20504de 0xb3c2e386b50cee 0x8c1ea82cb0502 0x92429f46778256) (w 0x78433b82a9067e 0x1e841ea82cb059e 0x1c54325812b0092 0xf5416781e1103a)))) (q (q (q (w 0x1243f8812b0092 0x5ae332816b0256 0x25945f6866d0681 0x111406780ec87ab) (w 0x169c18786bb056a 0x9d41378b9a819f 0x46c22d847c81db 0xad406a890c856b)) (q (w 0x2cac5dd85df10de 0xc4c5cd81f30412 0x6cc06780ed067e 0xcc47f8b2507aa) (w 0x5ac4b282c90596 0xcc43888fe8067 0xcfa067c16b125a 0x472076c31304de))) (q (q (w 0x23fc0768965019e 0x33e0b5892d0066 0x181c3d589d517f9 0xcc35781b10502) (w 0x33c13a833f05ea 0x1c5215ac16b125a 0x18ac3d086ef181a 0x9d419f82f5056a)) (q (w 0xa0435781b1019e 0x5ac303892d0066 0x4ac175864c8067 0xb3c165828103c2) (w 0x81419f82f5062a 0xcc33282cf03de 0x1e8461b881a819f 0x4ac19f82f510ba))))) (q (q (q (q (w 0x181c33281ef040a 0xad60b5862b0066 0x13b40e1838f0925 0x14ac2cd880503ae) (w 0x243c1a28133073e 0xbae5b28bd9041a 0x33e0ea80cf056a 0xad60ea82eb059d)) (q (w 0xc540da893b0595 0x16a419f85df05ea 0x7bc10282090256 0x33c3d58847056a) (w 0x5ac47f80330cca 0x5aa067c16b125a 0x3cc4a541b5925a 0x158467c89b08413))) (q (q (w 0x1fe2175c8a3056b 0x1a8c4d2823f042e 0x199409582eb0f3a 0xce0da80cf0066) (w 0x2f34175c5a718f1 0x33c019856516c2 0xe7c2ac4033836a 0xa4c58d81350592)) (q (w 0x5ac01988fe819f 0x4d649c83408067 0x22aa0b5c61d0045 0x1354465893517da) (w 0xe3e2ae8032836b 0xe3c3f886510091 0x157c01986650256 0x6c442f40338066)))) (q (q (q (w 0x15621c7c30d14d2 0x199460543d58a22 0xf3430144458246 0x4f6589813c8a23) (w 0x285a29fc53514ad 0x16a64d4872712e6 0x3fc238873d0ec5 0x183c229464d8b8e)) (q (w 0x249454384ec8cef 0x1a8e67b8c6317b2 0x632357c30f1951 0x145416446b58866) (w 0x17ac3d0451589da 0x1a161d486850336 0x114a363c75b0d39 0x106c637860f0c9a))) (q (q (w 0x145420484350b1a 0x181c351802318c6 0x66463844359126 0x17ac37b45158d8e) (w 0x63c63846a38dca 0x58c6088c608d8f 0x318c18a86010b46 0x31c20b1ccf7097e)) (q (w 0x1a8c0c381630d0a 0x1e7c0b1c5150d8e 0x1c2c0c5869e8a2b 0x48a0c5c1970dce) (w 0x166c2c34145828a 0x19463288122832f 0xfaa342c4bb0e4d 0x18b446743eb800a)))))))) (q (q (q (q (q (q (q (w 0x1b1e197888c8d47 0x48a365c1311341 0x4c44bd41b5836a 0x6ae31381aa8dab) (w 0x1202214c9370851 0x74c06044818abe 0x1bce1a78a528183 0x8fa37dc34f16b9)) (q (w 0x18ac26d47218666 0xcc6198817e8e4f 0x14fa22ac5bf08a9 0x18942e9453f8a52) (w 0xc96192838a8ba7 0x9721c5c62d13e1 0xd6c09e425d8696 0xd2e0dc874a827b))) (q (q (w 0x15a15fc629057d 0x48c19c4057864e 0xe0c2ef4327866a 0x7cc2b082cf0a36) (w 0x171c0d543398a56 0xcbe19789968357 0x14a09ec10f0279 0x170415f40538226)) (q (w 0xd6e0838676857f 0x19da1c1c9bd1045 0x17ac3cc462988e2 0x22f467a462d8fba) (w 0x238c63189250b36 0x12ec1fe467799ee 0x318c33b86131226 0x19dc55e8cf7086a)))) (q (q (q (w 0x1cf667b8c630b36 0x1e7c39e856f18dd 0x112c28a86070956 0x11c4561835a8e7b) (w 0x31c421a8c830a2a 0x1e7c39e867718de 0x106c314879e8a2b 0x10d46418c71020e)) (q (w 0x112c28a864c8c53 0x18a42c5858f0ba2 0x318c307860705aa 0x10d464185150752) (w 0xd6c235890e8a2b 0x31bc2cd858b0836 0x318c6418c710a2a 0x3c21adccf7086a))) (q (q (w 0x158450b40f182be 0x1e3c48e878482bf 0x17462ad878e8a2b 0x183c30384250d85) (w 0x318c21a835b009e 0xecc06a81c88c53 0xdec2d58aad1356 0x216c1a7846509da)) (q (w 0xbb42128409174a 0xd6c027891319ee 0x11ac176cc63086a 0xb5464146298c52) (w 0x54a314c629086a 0x17e421484a301aa 0x14440af45f9862a 0x253a0afc42512ce))))) (q (q (q (q (w 0x12ec242879f081a 0x144c23485f902be 0x11ac2c78c830752 0xbb42c5835509da) (w 0x183c31484250812 0xd6c027891319ee 0x31ba0afcc63086a 0x13c67b84251186)) (q (w 0x57c631843506b6 0x7fc2e5845082bf 0x20641b986091036 0x7fe313881f1006) (w 0x18242c2819f0595 0x156c40c83730836 0xbd4311419f8066 0x67c2c486010502))) (q (q (w 0x181c0ff855f0c9e 0x189c401841b0f42 0x8c30e84ed0066 0x248c408419f8ab6) (w 0x1804185868d067e 0x156c01983dd0c06 0x15c410383a483ff 0x14cc567845b08be)) (q (w 0x16a420f88b319d2 0xf743428a17033e 0x23842ad88e30066 0x7fc187831317c2) (w 0x67a103c92d0c4e 0x81c0f6847d084a 0x7fc18a855b09da 0x67e0b58023125a)))) (q (q (q (w 0xbd412186990ad9 0x212c3b6860d067e 0x1ddc1b580230f5e 0x25dc01983dd0abe) (w 0x183401983dd06d6 0x8c3d7876d0eee 0x24c36541ff8abe 0x6c439186fd040f)) (q (w 0x61c01987af03fe 0x1ddc0b58023036a 0x8fa0dac4d10abe 0x1a9c04582490c9e) (w 0xcc0b58b1d04f6 0x6d4313855f0256 0x7fe26880230c1a 0x8c3138a6b17c1))) (q (q (w 0x13440b581ff036a 0x8440f081a683ff 0x14cc2bc839d05de 0x9dc27c84b71352) (w 0x157c09581ff14a2 0x183431388170faa 0x67c268802302d6 0x249a011c033036a)) (q (w 0x16b20b5c24917a6 0xc3c44e419f81e6 0x1eac31287ae834f 0x7543238022836b) (w 0x14ac5ec88ae83ff 0x19ac439423f8046 0x7fa13dc0230b8e 0x2fb413d81ff847e)))))) (q (q (q (q (q (w 0xf52185c34505db 0x1b2c38a4355872a 0xe560c3862b0f42 0xd1420182ed1045) (w 0xbb630f862b072a 0x2d8407689a30255 0x70c0df43958066 0x200c38a80930ed2)) (q (w 0x171c33580330faa 0x1f54532439d8046 0xc3c2d385c70cd6 0x9ec35d8ae1073e) (w 0x8c3068395073a 0xe7630f862b1046 0xf562768b6f037d 0x9a458e856304f6))) (q (q (w 0x2243b486a70366 0x10d601180330126 0xf56011823f07a9 0x208c1ca84350e29) (w 0x24c39243958c1a 0xac45c7812b086b 0x100c18588d9026a 0xe7422583950682)) (q (w 0x18ac30680230066 0xbb60aa82ed0c3e 0xe5601980890e3d 0x9ec0df81c307a9) (w 0x24c0958269163a 0x1ab407681b30e3e 0x171c3358033072a 0xe563f1860d0046)))) (q (q (q (w 0x4cc1cf81c30925 0x243c5ec8a33059e 0x8fc0df81ef09da 0x171c3358b6104f6) (w 0xf742b341c38046 0x1c7a1cec23f0066 0x1eac1ca81870d96 0x97c127439585da)) (q (w 0x23fa127c60d0492 0x18341204395872a 0xf54049871e87ab 0xac40f08b8f0256) (w 0x92418588d9026a 0xe541a083450806 0x8c019815505da 0xc2c47f42ed8c1a))) (q (q (w 0x2e3c45143958806 0x9ea1eac0230b4e 0x224127c205049e 0xc543538715067e) (w 0x23fc3778b2507aa 0x78417680330c56 0xc54127833e8807 0x1ab447f808907aa)) (q (w 0x100c37c81b10e3e 0xbb401981e1072a 0xcfc1178b14849f 0xc4c5b080ed16ca) (w 0x3b601181d903a6 0x8be076839d04f5 0x11ac377891d0df1 0xcc11786bb071e))))) (q (q (q (q (w 0x3b4185818705da 0xbb6011824f11fe 0x8c0ea85630edd 0x70c2cd8804871f) (w 0xbb41c78b650387 0x93c47f80ed0616 0x27b401940ed8046 0x9ec5b089b0849f)) (q (w 0x8c30281ff0ede 0x2d841c7827a85db 0x1a9c42e87408617 0x267409885ae871f) (w 0x1245dd87a11032 0x8fc0768b7d045e 0x2c7419f831304f6 0x70c0df423f8046))) (q (q (w 0x2c74189827b047e 0x70e011833f068a 0x7fe0e181ff0615 0x169c570830f0e09) (w 0xbb401185c70cd6 0x2df402487d50386 0x206a11fc0ed03fe 0x4c411f822f08ba)) (q (w 0x7fc5be80490f42 0x70e0e1824901da 0x1e8440185bf0e31 0xf1c46b41ff88d2) (w 0x70c0ea81f10fa2 0x2d3c0ff422f8046 0x8bc52b8037058e 0x208c40e80231656)))) (q (q (q (w 0x70c5be80491032 0x19d434141ff81da 0x1c540878849030e 0xb2416780f3051e) (w 0x1f54011803303fe 0x7fe0768b7d0092 0x104435381b10ce9 0x1c5461686ef1036)) (q (w 0xcc16482810f42 0x124411881d0046 0x8be0e180ed16fa 0x11a440185f70e31) (w 0xa5405a87a106aa 0x124411881d058e 0x2b340e180ed16fa 0xc3433640b58046))) (q (q (w 0x61c0c483410dde 0x60c01185c70cd6 0x24fc38a80930c96 0xb2c079810b0d92) (w 0x7840fc88d7016a 0x12440e81ff045e 0x2d6076803316fa 0xab450685390bb1)) (q (w 0x158c0e1829d037e 0x62601182c9016a 0x292c0ffc21f067d 0x33c2e3866b005e) (w 0x8c05a85630312 0x87e12f8b26805f 0x255c04f81b10cf5 0x87c1a281ff030e))))))) (q (q (q (q (q (q (w 0x235c3f6866707ee 0x624067802f1866 0xf7416482cf01ae 0x158c0e180230066) (w 0x2eb433d402f816a 0x7b446b87ed0cce 0x9ec23a88d9030e 0x70c0118033019e)) (q (w 0x13b401781f503de 0x2caa04fc0b50ac6 0x158c04f87d106b2 0x8c0e1802f016a) (w 0x27e5a78b2a805f 0x2e9a05ac1c319ed 0x7540c180f300ba 0x1760e18023053a))) (q (q (w 0x200c12781430795 0x2074044813107f6 0x297426041898066 0x10241ed89df058e) (w 0x177c587842500ca 0x206c20887690312 0x200c02e80cf09da 0x1c54044813107f6)) (q (w 0x207435387a11032 0xc01185c70cd6 0xf74017800b001e 0x12f456540658066) (w 0x10a452e811306da 0x10243a783db0eca 0xcc1ee80cf084a 0xc01185c70cd6)))) (q (q (q (w 0x13b4017800b001e 0x2df402ec05d0313 0x4c407680650092 0x1b3a0ffc0330112) (w 0xa74537818301f6 0x3ee40481c30046 0xd140f781af1669 0x3ec06784af04f6)) (q (w 0x21144ab86f508ea 0xbc00580030046 0x70c076804916fa 0x23e43e840cf8262) (w 0x176c16582cf055a 0xb8c23a846b0236 0x204c4ab86ed09b6 0x8c0ff80cf07f6))) (q (q (w 0x25ac017800b0006 0x1940248b7d07ba 0xcc04481c301da 0x1741578c0a819f) (w 0xcc05a8089019e 0x3b4032804916fa 0x624352405d8262 0x1aac4ae854f0b7e)) (q (w 0x3b4032804916fa 0x1aa40e186b30d5a 0x1c4a02ec13100ba 0x2df42a785bf0312) (w 0x185c38d80ed0092 0x4c402e871f0e4a 0xca02ec0650386 0x234437240b58d42))))) (q (q (q (q (w 0x136425584b3094a 0x1c2404480b5074e 0x1743d587b10d3a 0xcc1ee806512d6) (w 0xbc00181c301da 0x22144b3849280bb 0x12c05f839910c6 0x1674038838d0bbe)) (q (w 0x7bc158829d04f6 0x70c2e3866b1656 0xbc04a800f0006 0x9a41a281b3067e) (w 0xc7a025c05d0046 0x12c49c82470436 0x25419f83450362 0x17401781c304d2))) (q (q (w 0x6c432187148097 0x8c167867501e6 0x74c4c840658f42 0x1940fd8a3d03aa) (w 0x1740258b7d0092 0xbc00181c301da 0xc1228a3c8097 0x1a0c245880280bb)) (q (w 0x1a9c40c808b07f6 0x2df44208049103a 0x19d409a8a5d04f6 0xd14115805d0592) (w 0xcc02581870682 0x3b401185c70cd6 0x12e017800b001e 0x8c33a818700c9)))) (q (q (q (w 0x12c2b1822e80bb 0xcc0f0838e80cb 0x1243d08131103a 0x12c03281f716fa) (w 0x81c38a407181da 0x51c0c24095830e 0x3cc38a81310126 0x1bbc04a83411712)) (q (w 0x2c00181f31726 0x1c42e3866b005e 0x2df407680490f42 0xcc032804b03ee) (w 0xcc04a88d90046 0x1c45c986ef0f42 0xbc005800303e6 0x12401185c70cd6))) (q (q (w 0x12c03281f716fa 0x2132017c0ed0386 0x13543d884350daa 0x12e0118033005e) (w 0x1c543d080930da9 0x126310804880cb 0x12401980651035 0x5aa025c1e10096)) (q (w 0x15a4674833f086a 0x12442687b10066 0x196011802f09aa 0x171c13882771369) (w 0x15b2038c02f0046 0x1c6038833f05ea 0x1243d8884d00ca 0xb24140802f09aa)))))) (q (q (q (q (q (w 0x1c2011c0230096 0x12c3d082c90502 0xd9419f40498046 0x22c3d0804919d2) (w 0x8c025805d0d4e 0x8e011881b0066 0x8c019c55f16f9 0x16fc3894023805e)) (q (w 0x167441b402f8e36 0x32f42c886c88093 0x176366811c8097 0x23b2032cc4f02e9) (w 0x257440e4071835e 0x2d62db8c0a812b 0x2122067c65b0e29 0x8cc08e40ed81f2))) (q (q (w 0x3ee49282d313f6 0x2a4a09ac4590f8d 0x1e9a0b5c4ff0046 0x27ea0c2c77b0b82) (w 0x16020c4c2d30466 0x121443e41c3821a 0x7de5ff871483e7 0x1fea0fdc3f707c5)) (q (w 0x3820ffc71f0126 0xc243d840e1821a 0x2ce2103c9410dca 0x25c4254421b8b46) (w 0x29bc46f421f894a 0xdd2119c683045f 0x41c38d423f876a 0x8c02742458f16)))) (q (q (q (w 0x19ac4d440ff81fe 0x318c2cd88050b8e 0x97e25f831a849f 0x93c5ec839f121d) (w 0xfdc3da424f98c6 0x9ac3ce427b8f86 0x93e1278cf684d7 0x4fa14ec18f1679)) (q (w 0x4f4087804301e2 0x1b942f286fe81e3 0x59417b8c32858f 0x31a418d823f02c2) (w 0x58c14b891d0046 0xf3450984a514c2 0x123458989b30f3e 0x11ac4fd82d3091e))) (q (q (w 0x57c366811d0bb6 0x201412788e30312 0x58e6318cf70b36 0xf7c5ec852b1991) (w 0x57c366811d0bb6 0x201412788e30312 0x58c6318cf70b36 0x136c1fa8686823b)) (q (w 0x2e9407f416389ae 0x1c7a0b2c46b08e2 0x2dec0ef424f92ba 0x1bac17d87b483bf) (w 0xbb60028af685c7 0xc2610b854d1815 0x1e32185c6210bdd 0x85c363431b963e))))) (q (q (q (q (w 0xcbc29e84f0863f 0x114a197c37307ca 0x2c1c57d435988e2 0xdd636586e686cb) (w 0x1f1a107c20f11b5 0x1efa1c6c123018e 0xe562df838f8ac2 0xe7601187b70046)) (q (w 0x302a1cfc0230341 0x48c1ee86650752 0x25ba1cec39d0046 0x8c22243c788e2) (w 0x94c043805687ab 0xfee4eb82ce84a7 0x172201c3ef006a 0x8c4db405d91c6))) (q (q (w 0x100c01683fa886b 0x1ab4043871e87f7 0x4f40b4813e8807 0x43c1b684c50746) (w 0xb3a09ec0091626 0x2a041b64169821e 0x259400483e91716 0xe8c1d883fa8747)) (q (w 0xab415a87d10b3a 0x7e42ae8b2b169e 0x5a40f8810f0596 0x4f425143a38aca) (w 0x2c4c1b685df01e2 0xad43e8859d0746 0x25945958b4f055a 0x7e40f8855d0596)))) (q (q (q (w 0x14004810f02d2 0x56c42240058aca 0xabc2df80f18f4e 0x56c411413d81fe) (w 0xf520b4c7a1103a 0x8da0fcc11d07ba 0x8de19d83370492 0x2764167809f0595)) (q (w 0x27e2ae8561022e 0x2dbc45d8abd01f5 0x7e44b0813d0b36 0x13b44b2809f000a) (w 0x1594095855d0ac2 0x1a7a04fc3dd0cca 0xec41f884051562 0x15743e1812309b6))) (q (q (w 0x1714587846b0f72 0xe7400480230f7a 0x141cf409f813e 0x15f45584005813e) (w 0xdfc0048897110e 0x8c0e0803f0132 0x27e0878595030e 0x3ac09c84410171)) (q (w 0x1dc11580bd110e 0xde4248407784f2 0xbdc579803901d6 0x30c403b800703e2) (w 0xfc04f818d0382 0x240c384350132 0xe608780050046 0x1de0eb81db18c1))))))))) (q (q (q (q (q (q (q (q (w 0x26041b6849d15a5 0xa4c2cb8c608133 0xbca04fcc6302be 0x253a0f8c46b0b8a) (w 0xea4638809f0b9e 0x284c0028c6f0046 0x140f8409f8aba 0x183c4a782e10ba6)) (q (w 0x31bc28f80230752 0x7c62ae8a13000a 0x19942b2809f0255 0x158467e409f87ba) (w 0x10c1d241f183e2 0x193439341f986f2 0x9e650983f10f3e 0x7e41fd83b10131))) (q (q (w 0x2401185c504f2 0x15840e9853709da 0xe42ae800518de 0x33dc04f81db03e2) (w 0x125c553409998c6 0x163c2e642798b0e 0x12143cf80ff04f2 0x33f400483fb0762)) (q (w 0x1574509800518de 0x33dc04f81db03e2 0x15842768c630132 0xfc4393879e813f) (w 0xe404c846b013e 0xe62ae8a1303e2 0x6aa04cc11713b1 0xe4637879f0ac2)))) (q (q (q (w 0x18846334039823a 0x119a04fc1230c4e 0x8c0c64037806e 0x9e62d885e083e3) (w 0x293a111c2230521 0x9e437e42919a1e 0x93e127872484f3 0x1c6a15ac5210e3d)) (q (w 0x68a179c5c1031e 0xbb20d1c42509da 0x13b4168858d01ae 0x842e1804f084a) (w 0x156c17bc2b70b7a 0x108437943798aba 0x1bca1bfc3630906 0xbcc23d439d8c16))) (q (q (w 0x21144b38b010dea 0x121c58783df0762 0x228417b81a308d6 0x170c02787db104e) (w 0x20642de8021056e 0x56c39940218b82 0x820d1c7ed0cce 0xc4400842f38ac6)) (q (w 0x1242304011861a 0x2082024cb0f06da 0xb0e3c286c90586 0x60c0bf808504a1) (w 0x45c16740858262 0x120441042f783ea 0xe7e17b80230246 0x13fc01185770f21))))) (q (q (q (q (w 0x82c1a2403b8076 0x4ec1d08aae8417 0x18d431f413b826e 0x239c4f384a88743) (w 0x318c0a2803a8747 0xf3c1e480be8077 0x11341f14145876e 0x21ea1e4c91d07ee)) (q (w 0x48c27b40d181a2 0xec40f4335866a 0x8c2b1875e8077 0x1a7c0c889e8879f) (w 0x45439941918372 0x14ea1eac023022e 0x266a1fdc14305fa 0x273401d443584aa))) (q (q (w 0x22411289868883 0x111665986c8844b 0x16aa225c4bf117d 0x114625e84b9161e) (w 0x1b4a204c4090075 0x189c31586d709aa 0x11145d586c088b3 0xc3466e8bc888bb)) (q (w 0x1114360845d0622 0x11163648cbd0d06 0x116631084590db1 0x11761698499032d) (w 0x11d63c7862b0f09 0x208222cc4590d91 0x11ee39186b10332 0x1e3a161c97f0585)))) (q (q (q (w 0x15d207ec6d301fa 0x12064bf86a7010e 0x5fc0c1814719a1 0x152a246c1830f9e) (w 0x193c26a8c850c56 0x18ac04f449196fa 0x18845c2409f9036 0x8e409184910f42)) (q (w 0x1d62248c09f042e 0x2112257cbe10c42 0x156c260c8190c42 0x116409144d183d2) (w 0x1e14310879488b3 0x1b1c278c1230046 0x12bc156867d0982 0x9c413b82490c3a))) (q (q (w 0x183411e42778246 0x156c4ad423d8492 0x1354498823d03d2 0x48c011849104ee) (w 0x9de12489ea847b 0xa62156c23d11fd 0x8c49682890802 0x8f6156823d0246)) (q (w 0x8f4144c33f0245 0xab62ae8650847b 0x48c26a892b0126 0x24c2ae88dc895f) (w 0x12be25780cf819e 0x13de3d086270f5d 0x8f417a84910c45 0x135427b86070502)))))) (q (q (q (q (q (w 0x134436a44f78246 0x18843d844d189e2 0x12bc27b84d10f42 0x1dac5ad409f813e) (w 0x37c2cd819709da 0x23fc18985170532 0xaa40918023125a 0x27e11e809f01bf)) (q (w 0x13040f480cf0485 0x124430684f10ab6 0x8f62c6803a819f 0x183412180931255) (w 0x24c42ad895b03d2 0x135424882ad0046 0x9da067c123019e 0x18ac3d042778922))) (q (q (w 0x18ac37742998f56 0x9dc14442ad8df2 0xa2606788fe84ef 0xec49282e517b1) (w 0x2f82172c6230516 0xa62257cc490c56 0x8c303847505ca 0xbd4067809f0922)) (q (w 0x9de09182770512 0x24b2144c0cf1259 0x100a13bc0cf04ee 0x175404386a70c56) (w 0x9bc13a84ae85cb 0x250c19844918246 0x6c422c82ad01f2 0x11d41a181870366)))) (q (q (q (w 0xb12198c1230046 0x2dec145845901f2 0xc4c257828b8532 0x25fc492803b0662) (w 0x18240fb856109da 0x17540118475013e 0xbac13b82e50922 0x33c091828911fe)) (q (w 0xc4c1458c48858b 0x48c01184750c12 0xec19f85d511fe 0x158427688ef124a) (w 0x1244162862b0ff6 0x27c2ea809305ca 0x23fc175802304ee 0x27e09180cf0512))) (q (q (w 0x24942cd88bd1289 0x9de461803a819f 0x27c095855f1259 0x2d8425742898c1a) (w 0x27c095865d05d6 0x48c14484d50c1a 0x183404f82208517 0x33c0f3803a8443)) (q (w 0x37c18984af03ae 0xa2c187828909aa 0x51c2ea40cf8246 0xa2426a82ad019e) (w 0x33e091828b062a 0x8c49884d508e9 0xa62067c0cf0246 0x37e09180cf09aa))))) (q (q (q (q (w 0x33c06f855f0369 0x27e306809f0256 0x27e04f822111fd 0xbb401d40cf9816) (w 0x48e134834481bf 0x1a5438481a50569 0x69635b870b0e4a 0x20f20dac18f12ad)) (q (w 0x26ac42287a70d2e 0xed41b18827083e 0x2b0442141e78fb6 0x63c42280c71352) (w 0xfc440c871b036a 0x79c404838707de 0x209c3ed836306ce 0x15741da80970006))) (q (q (w 0x31e04f85650256 0x20240f5824502fd 0x17ea0dac09f0e36 0x20242f581b51252) (w 0x1e9c04f871b031e 0x1a5c3d341b58006 0x20640da86f5108a 0x20f42b2812b0aba)) (q (w 0xfbc0018999132a 0x209c37a80c7110e 0x1fdc04b83b50fb6 0x6d604f84fc818f) (w 0x40a0f3c95d0d65 0x27c05a4103813e 0x8865a38722816b 0xa6a122c4250075)))) (q (q (q (w 0xa4c01d42898af6 0xa4e2c5803a8517 0xcea14cc57b09d1 0x27c26d429b813e) (w 0xad604f84d6855b 0xea162c59b0075 0x108c01d42e58842 0xbb62bd842c85d7)) (q (w 0xea198c42b0075 0x27c2f8433b8b0a 0xd0e04f84d8867f 0xea210c09f0be5) (w 0xa5401d44238b3a 0xcde04f8336852b 0x247a212c09f1191 0x15ec4dd442b8af6))) (q (q (w 0x11662bd84e6885b 0x254223aca770075 0x29cc01d4491813e 0x130656c803a895f) (w 0xea268c09f1839 0x216c01d44d5915a 0xf7e1ef803a89af 0xea178c09f05e1)) (q (w 0x1b8401d42a7854e 0x136e272803a89b3 0x164a272c57b0c21 0x15ec48844e7813e) (w 0x13c604f896889d3 0xea27bc9250075 0x27c2ab44f995fa 0x14465d2803a89fb))))))) (q (q (q (q (q (q (w 0xea28bc9dd0075 0x2c5401d45218eae 0x14ce607803a8a57 0xea29bcbd90075) (w 0x29b401d42d185a2 0xf2e1e5803a8a73 0xea29ecbf50075 0x243c01d42d385a6)) (q (w 0x153604f89848a97 0x17fa263c09f098d 0x27c621454f813e 0x15a62bd89608aaf) (w 0x932195c09f0655 0x15ec4d8424d8af6 0x13be2bd84ee8ae3 0x15aa2bacbbb0075))) (q (q (w 0x15ec0df456b813e 0x7ae04f81ea837f 0xea183c3070075 0x27c04e41ed83da) (w 0x15de2bd8c3a813b 0xea15cc2b90075 0x15ec3c940dd81ba 0x16162d0803a8b03)) (q (w 0xea2c3c9670075 0xafc01d45898b56 0x162e309803a857f 0x15a2c6c6050075) (w 0x15ec0ae4057813e 0x65e0cb803a82bb 0xea2c8c8050075 0x26cc01d45939252)))) (q (q (q (w 0x165e58d803a8b2b 0x15ba1fec3fd0075 0x27c15e456f813e 0x166e489803a857b) (w 0xea10fc57b043d 0x251401d41898312 0x69e0d3803a8af7 0xea10dc21b0075)) (q (w 0x27c0b140fb81f6 0x5960b2803a82c7 0xea129c09f04a5 0x27c11140498092) (w 0x1676500803a8447 0xea11bc09f046d 0x27c18442918522 0xc261bf803a813f))) (q (q (w 0xea018c0310075 0x117401d437f88a2 0xee357803a88a3 0x1ee222ec8910f55) (w 0x2694218416982d2 0x14e17f80528863 0x33a17fc5bf019d 0xc8c0dc45a18b72)) (q (w 0x33a191c0cf0373 0x163c21045a38ae6 0x16a62de80ce8b4f 0x322d5c2451611) (w 0x33a130c26704c2 0x7543b742678cca 0x16be25582b483ab 0x1c722e3c91d0f01))))) (q (q (q (q (w 0x16ba2e5c6f7031e 0x1e122d7c78508d6 0x4c43bd45cd856a 0x173e48e8b9e8263) (w 0x33a2e9c56118b1 0x4c42d145d598b2 0x16062c081028263 0x316423585610b8d)) (q (w 0x4c43718785033a 0x4c462c855b0f1e 0x1af42458580833b 0x4c20cec77b033a) (w 0x4c60ce804f0b76 0x6760cd83410ef9 0x29e45b580450b49 0x1df434d816f061a))) (q (q (w 0x66c0cc819d0d7a 0x1e1409885af032a 0x1e243bf88630e0e 0x5be25583428263) (w 0x1b8c383818f0f09 0x1c1c0ca8784833b 0x1c1c0cc87848b03 0x29bc5b545a58d36)) (q (w 0x16be0ce89190efa 0x2dac2e3c9190ef9 0x16bc06145d981d2 0xcf42e345af830e) (w 0x17860ce818702da 0x61c48c83450ef9 0xc345b540b7816e 0x218c05c85c70bdf)))) (q (q (q (w 0x61c3bf87890282 0x2dc05d85d9033a 0x2de0ce81870b5e 0x1df419e8b7b14f1) (w 0x67405b80b11232 0x17bc14f40b1830e 0x2e60ce8187018a 0x2b419e8b7b0021)) (q (w 0x35448c877d0172 0x2c40ce87890e56 0x2dc0c38137005a 0x5cc09884408023) (w 0x1bc03180610242 0x4dc01680110016 0x2dc0ce81870282 0x61c2f080c48023))) (q (q (w 0x672056c0110162 0x4600880ad0bb2 0x171a056c22b0639 0x44022819d14f2) (w 0x1e24580819c808b 0x2c63bf8011008e 0x61c0748b6b0679 0x2cc19e40b7833a)) (q (w 0x1df405b80b102f6 0x61c00880451232 0x1af2008c5a5033a 0x2282008c0110b02) (w 0x16f428b82c50ab6 0x2c4415b85c3009e 0x1ee447d8236808b 0x2c62b781b9056e)))))) (q (q (q (q (q (w 0x1ac43e382530e45 0x2c43f488350eaa 0x714116818b051a 0xadc139827104c6) (w 0x15440ed81d303b2 0xfe2058c4bf0956 0x2ce3ff86b106d6 0x2cc207808d0af1)) (q (w 0x20843bb88430ffe 0x157c2ae82b7009e 0x15e2046c5510ab6 0x22c28e86a7081e) (w 0x25fc40c832f057e 0xadc3dc881b0fe2 0xfc448385028117 0x12ac0228373014e))) (q (q (w 0x157c15b828d03d2 0x22c415a40a78aa2 0x260c3df40b388e2 0x11c405980a70dea) (w 0x234535828d0116 0x2c42ae855f0ab6 0x12ac2a882b7009e 0x22e0ed89a9097e)) (q (w 0x2ee420480d705a1 0xadc588808b048a 0xadc2c584bb03b6 0xb4406e84a28117) (w 0x13c1ad8322811b 0x1a3412282b7008a 0x2a9c1898b11011a 0x15440458603056e)))) (q (q (q (w 0x14bc44585788117 0x12ec2c8822b158e 0x22c0c482c50a56 0xc8a045c55103b6) (w 0x15cc022808b09de 0x47406740458116 0x1efc5f7870a8117 0xab2046c73b0d3e)) (q (w 0x140440c40a788d6 0x2ce11989b68163 0x2de004800f0b91 0x5205cc01303e5) (w 0x1c5200ac8d70332 0x17a40da40c5997a 0x37406b853c8263 0x1e2406ec4db0812))) (q (q (w 0x676008817e8317 0x3cc0ce8563134d 0x62c276838108d2 0x91438384a30286) (w 0xec42898384833b 0xa4c1c9844306da 0x35406d84690b3a 0x128c033819d0e56)) (q (w 0x9143c4877f0b0e 0x442e640d58316 0x35606a84ab08d6 0x13b20cec4ab0841) (w 0x62c06a84d70a26 0x269c2e985a281ab 0x442ad8adc8317 0x168c62c818b0f02))))) (q (q (q (q (w 0x62e4d3878508d6 0x442af85cf0f1d 0x62e0c5846b0f0a 0x6e63c083f70ba1) (w 0x23d400885150f01 0x1060208136838b 0x4de10389cf0f91 0x1da0e9c563104d)) (q (w 0x766151807783ba 0x7742cd83c516e5 0xbf449d859a83e7 0x76c0ee81d71492) (w 0x7740eb85708467 0x166c1408320846f 0x1dc04f8789046e 0x76c0ee81d71492))) (q (q (w 0x13fc09587a5042e 0x8ce11987a4813f 0x5544bd80910299 0x2bc0f286490c72) (w 0x50c1d380591422 0x14ec2a180cb050a 0x92c11984e10ada 0x2fa43fa8217013e)) (q (w 0x4ac2ad855d1056 0x1d643d282fd0abe 0x1f5c3a184eb06d2 0x76c0ee81d71492) (w 0x238a03bc07709fe 0x76c0ee890504be 0x74a03bc077013f 0x145c40340cb8b72)))) (q (q (q (w 0x13ec27a8be90b7e 0x32c0ed81dd03ae 0x56a065c56303b2 0x1d64065812b0382) (w 0x75c52487a5013e 0x20bc27f81db03ba 0x40c0f9407780ee 0x27e03b80230f4a)) (q (w 0x1e2404f85bd03e5 0x235a03bc0770046 0x26dc04b809f8426 0xe41ee82668197) (w 0x24241ac414d805e 0x1c540aac7130e46 0x5362b0814c8383 0x152c0f541d3883e))) (q (q (w 0x17141da865e83af 0x7660a680d908b6 0x69601181d70349 0x1c6c0d285b90545) (w 0x44c38a80390ac2 0x116c2e280230aba 0x221c1f741a5829a 0x7640d281d7812e)) (q (w 0x171422f865f03a6 0x3641a9814d08b6 0x25440d414d80ee 0x2afc0f5824d1046) (w 0xb9421e843b0bb6 0xfbc2b08887080e 0xd4c1ee86650aba 0x1ae204ac0770b8a)))))))) (q (q (q (q (q (q (w 0x20c04b87330326 0x3cc1ee8665012a 0x116c2e2802301b2 0x26dc2d640958226) (w 0xf7433285650256 0x53404a802301e6 0x2d3c16441938106 0x176c5c585df0ab2)) (q (w 0x167c34882e10d62 0x19940d4829b0ac2 0x116c0a680f307ba 0x69601183ed0226) (w 0x4ac0d281910d81 0x64c2ae83ef0aca 0x3cc1ee8665012a 0x256089814d0046))) (q (q (w 0x176c2ef833b0a7d 0x30cc1da80948323 0x3641a9845b0b8a 0x112417f8662812b) (w 0x114a087c0d9021e 0x1444d80ff168a 0xf74332810f0236 0x36401c841b01e6)) (q (w 0xa82087c561012a 0x32c4db83ef0816 0x8c1da81f102a2 0x5ca08dc0770006) (w 0x75a02fc05f00ce 0x1234095417380ee 0x5cc1ee86650aca 0x7ac0b44193876a)))) (q (q (q (w 0x4ac00180230ac2 0x6961ee86650aca 0x69424785650321 0x54411f84a5097e) (w 0x3cc175855d0326 0x5340ac811b06a6 0x43c1da809501b2 0x2b140bf415980ee)) (q (w 0x10ec0c9c3dd0cca 0x46c079815905da 0x36408783b5029a 0x226c22b4095812a) (w 0x15841c389990322 0x3fc1b7841b0aca 0x43c2dd8456821f 0xdbc20d80f301fe))) (q (q (w 0x25604a845f006a 0xc9a087c1ad0a19 0x2794355411b938a 0x100a0a6c69b0d52) (w 0x5660c1808703ce 0x211a0c8cb3d019d 0x1e34355883d0aa6 0x4ac0acc19102b2)) (q (w 0xe343dc4191936e 0x4dc1038796834b 0xd9c21d8a7c826f 0xc5442084f88353) (w 0xbb41a08ab3112a 0x74e06c80eb025e 0x75e229846b0281 0x26dc46f80b303a6))))) (q (q (q (q (w 0x28c027841b01e6 0x13b42ae8565004e 0x15843c180d90242 0x502059c187012a) (w 0x221c0e9c439087e 0x75a0ecc07706a6 0x61c027841b01e6 0x36409080a3004e)) (q (w 0x1c10681f883b7 0x76c074812f03bb 0x20411681d306da 0xfbc05e80c30762) (w 0xd4c0c380b303b2 0xd401380030146 0x1e0c06c8121005a 0x2ce03b80950ac2))) (q (q (w 0x8b41b680e903b9 0x2f406183b10102 0x10fc097888707de 0x9c01a800306a6) (w 0x3cc0eb8077005a 0x9c051804f0836 0x15843c180d90242 0x2afc67b4081812a)) (q (w 0x33c2b9815f0676 0x15741f784970762 0x15843c183dd0cca 0x64c0aa86368187) (w 0x10ec15085db0286 0xfa4443840b087a 0x199404081330186 0x106c1a980f307ba)))) (q (q (q (w 0x48401680350146 0x1dc059809501b2 0x1a340af82a28103 0x5840c884510c02) (w 0x199424c8aff035e 0x30e3c184ed07ba 0x5860d784bf0321 0x58424683430e29)) (q (w 0xbb406184a50956 0x15741f883e90832 0xf7433285650256 0x702061c5610f06) (w 0x1dc1fe8161891a 0x4ac20d835302b2 0x5663c183dd0cca 0x56421685db02c1))) (q (q (w 0xf74332812b0836 0x10b41fe815482b3 0x1c544ae8725157e 0x106c1a9871d0e3e) (w 0x2afc0c8415580ee 0x1994067815f0676 0x219c0c1416187ba 0x58421685db057a)) (q (w 0x5640d781550902 0xfbc24e84970762 0x13c07981330186 0x48401680350146) (w 0x1594095855d01b2 0x15843c183dd0cca 0x28e04080b3012a 0x282c0d4808d18f5)))))) (q (q (q (q (q (w 0x64c0c185db093a 0x10e421f843b157e 0xfb4176842d06ce 0x2361ee86650256) (w 0x15942b0849702c1 0x5bc55f40c38aba 0x644067815f0676 0x1e0c06183ef07e2)) (q (w 0x159409585610902 0x30e2ae83dd0cca 0xec41f783d10325 0x1594001808d0186) (w 0x2aca046c5610aba 0x11ac23886b11082 0x2340c1808708a6 0x1574027841b0902))) (q (q (w 0xf7433285650256 0x57a043c5610f06 0x1c6c0f480cf0c66 0x20405180870e0e) (w 0x158409587830166 0x3cc1ee86650aca 0x364090802d006a 0x5432f402d812a)) (q (w 0x1c240ca86be806b 0x19942b085d48103 0x9142b9809507ba 0x17c0c6402d805a) (w 0x255c3e4405f830e 0xc7a043c6e70f72 0x20643d0881d04ae 0xd0c3c2881b0d4e)))) (q (q (q (w 0x28e26e8782811b 0x23622b83ab0119 0x57c67b86cd052d 0xed40a884a88167) (w 0x6bc4ac40c3805a 0x1dc007848500ea 0x464090812f02a2 0x82a03ac0230006)) (q (w 0x8c0018119035e 0x4be03b8ae281b3 0x46406c8133944e 0x6bc0a080230006) (w 0x1d401180030232 0xf8c5e7824081b3 0xc513811882ab 0xdbc0aa41598046))) (q (q (w 0x8c124820d074a 0x23bc11d812882ab 0x10c4136861b029a 0x22840b589a509ae) (w 0x270c108851d0a6a 0xc01181fd02aa 0x4ac4d2812f062a 0x536318803d02d6)) (q (w 0x4bc0a6837b0a59 0x874035403d807a 0x28401e836d0766 0x2d2c03b8311001e) (w 0x1d406181af0242 0xc08c80eb025a 0x5640b6812f0046 0x5640978b7b01b2))))) (q (q (q (q (w 0x54401180030232 0x1d629888c0807b 0xf409981af1195 0xf601180030232) (w 0x286088834f039d 0x1212061c07706d9 0x1dc4d440d980ee 0x3603b800c8243)) (q (w 0x2c3a003c077000d 0x1dc560412d80ee 0x4ce03b83de825f 0x2c020a6c07710c5) (w 0x1dc589415580ee 0x58603b82a082b3 0xa1a0b6c0771355 0x1dc290416f80ee))) (q (q (w 0x64e03b85388323 0x1ca0d4c0770a79 0x1dc329407380ee 0x73e03b82b88383) (w 0xbba0e9c0770b11 0x1dc2cc41d780ee 0x76e03b888683b3 0x18ba0eec0770cb1)) (q (w 0x1dc2bd41e580ee 0x3ee03b80fa83cf 0x1220f4c077047d 0x1dc1bf404980ee) (w 0x7ce03b826083e3 0x37205cc0770171 0xde4268407780ee 0x334339841c81bb)))) (q (q (q (w 0xdcc22a8457085e 0x60c0bf80510122 0x336276840880a3 0x2a40c0815700d9) (w 0x3241d0801880db 0x60405581bb003e 0x22dc3ec82410306 0x864390401f84ae)) (q (w 0x190403640a984ae 0x22dc1a181250032 0x4a410a80ab0306 0xccc00f83570482) (w 0x6604180a904ae 0xd341a483e716f9 0xdf200fc7990c5a 0x5d2036ca83005a))) (q (q (w 0x2182054c155029e 0x82055c349068e 0x159400f40c98ac2 0x2ac3e5801f8fba) (w 0x12dc09740ab8fa6 0x2ae05587e0824b 0x2fe4049855f0ec1 0x1c340558349068e)) (q (w 0x303200fc01f0f96 0x6cc1a240ab85f6 0x94115827c8253 0x55e20f80c2804b) (w 0x54e2528a6102a5 0x57a0fcc013016d 0x7f62db82c10502 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(2,136903090692231),(3,98967590600839),(6,98967590600843),(8,12214255649),(10,5387097863744825597983),(12,2900664380113412069922025073008657),(14,727939572995843260595935985704),(15,67),(16,15436013623),(17,1581239),(18,326705636228948679571119993354664251891852),(20,126455515504777),(22,14161666199),(23,126458199466014),(24,118207097659506),(25,1974318),(26,657604719695413281),(27,69521204589650608743833750),(28,13893034107),(29,1139542660073562226),(30,869281049879920779),(32,6235720156976914792583),(34,139104395567159),(36,616563962963247941515067539570),(37,85772107784223),(39,14362787926),(40,160632220774926504427579590641329524432918),(41,1121528263040491673),(42,1012659133566734209357168435218),(43,2028404388097168380447688350752782),(46,1139531664017686696),(47,8117481728719608438817),(50,623988277804270923362629533844),(54,127008090284239),(56,869290946961055897),(57,616559730283776518244101374091),(58,1121528812796190873),(59,124259243835506),(61,9334975844785841119373),(63,64684246648837511509065798),(64,83569393745953),(66,963137300016918435932225585169),(67,9298023790045345349664),(69,16711073854),(70,179610332589660088761567506341472214347695300333010966),(74,116012369764503),(76,968389382498607239),(78,909811793634459680),(79,864771402066083873),(80,65289927138348528850583690),(81,126457998655607),(82,810742502202245148),(83,119303521828896),(84,60453449164196759454515347),(85,4501298320399858393117),(86,1135012671898681521),(87,1135019269840666778),(88,126456722931745),(89,120958494064763),(90,67078329974839),(91,107215269806113),(92,64987289796530653948436616),(96,53199119357152700186869899),(97,116561924391106),(98,85772107784222),(99,4665484094330155487073866736975898),(100,13892509751),(101,7637816817918155997217),(102,126458267058290),(103,8188248126),(104,136129065463146919049809389030130734678022),(105,954879131560116373),(106,118209714733110),(108,977399330331181209),(110,132499338911799),(111,8486470661086043594866),(112,64987511238522682488291475),(113,117655731068958),(114,62871780292669494613074056),(118,2914833287466285522969),(119,136351656632426),(120,76170812646958381748576288),(125,76473745587108476802629746),(126,8855256894083166822423),(127,1753174),(129,7919788091),(132,549504033309073455),(135,66496713050082214595928203),(141,72541969292369486036828192),(142,2039931),(143,644062579161038879),(144,139103053611202),(145,106114617442449),(146,76473745650155024905994434),(147,4169401058206027358240),(148,106114684493969),(149,11677450286),(150,1121515618656944322),(151,76473745650158873196691650),(152,7718002743),(153,9335174016915689980018),(154,136352327729185),(155,138551351279677),(157,58336574443642661029150854),(158,623994323835474645951596322848),(162,62267169880960587116134536),(166,121510599205058),(169,120959836323978),(170,121509458231453),(171,968389932053233858),(172,1121515617918664857),(173,4612194960923368480800),(174,1044962120431878259),(175,1458299),(176,114912522731674),(177,1010196854678518973768973959200),(178,608052477799702617),(179,869282699550007326),(180,9298239982619742036000),(181,63),(182,1139526168003281090),(183,1040449725516693654),(185,64080706301457851414093963),(191,279240771163602966),(192,279240771163602958),(193,279240771163570190),(194,126456051982394),(196,1139547609687761010),(197,119309226369078),(198,12886179873),(200,1139520667223416946),(201,9335174027360043810930),(203,1139547610090717298),(206,995364245313847356),(207,680069384403935246),(208,12886147105),(209,5111761489372904341708802294669344),(210,9150449799522517778464),(211,1139531664957284466),(212,118207835979890),(213,1035928528602734689),(218,67077927297079),(220,8523323603639119519798),(223,100617059377267),(224,111064097464474),(225,7932807100959110078600),(226,9150666042132076609590),(227,873796743799586950),(228,124804368777350),(229,14905419600110310195234),(230,873791246241448070),(231,968374535534567538),(232,873797843311214726),(233,8523368657785053610098),(234,1139547611030405301),(235,1085484072456175761),(236,66800678679076634308558996),(237,954878033860771985),(238,98967590600871),(239,7195099482442398113937),(241,8855401009271242760281),(242,75263639076779642816970886),(243,9335173996571838972018),(244,113812876533899),(245,9150666050926625734753),(246,124257096065138),(248,75264155662186448107577458),(249,810745251450986635),(251,113256140496911),(252,13087801377),(253,508960089508986894),(254,4538444011776080535574),(255,1080977167783157775),(256,562985691509030944),(260,680075981473701917),(263,128102769434758),(269,1139531664151781490),(271,963881381267652723),(272,1116976276981882910),(273,302093943761077183414962348064),(274,534855079685923435325660848145),(275,98967590600734),(276,8744666513181148037259),(279,869294244153655329),(280,1139544861982433421),(282,517946946456313882),(286,124258908258418),(290,14430134386),(294,136354877857907),(295,9298239941938550128670),(296,117570471193471488694116358),(297,247607957531388113819781029905),(301,123616834470152191827386402),(302,2028471242300489109506482273075206),(309,138552290533454),(315,1139547609016713330),(316,74959156763271189135605788),(317,8855365002463449587776),(319,117657945587801),(321,67078128672830),(324,98968060182643),(325,100617462112370),(327,873796744135131270),(328,76171477238713925323776114),(329,134154512908402),(330,100617327632498),(331,100067639189650),(332,1859699),(334,1134974732572303389),(338,20273039378020927273554197639621591080),(339,7969961827575354515570),(341,14362001441),(342,53332220182560),(343,1080990368768385136),(345,995348849868939296),(346,53332488683552),(349,35967941457989171128123424),(350,46547997923662166885662742),(353,614087779435475900283545436207),(354,139104933027954),(355,138548935090204),(360,1017928976721657970),(361,1139547609687883890),(369,7600923335263932358715),(371,304567404733485990960005644319),(373,14295916658),(376,7718363195),(377,11745026103),(379,118209782341767),(380,117659958960234),(383,67077122220094),(384,355820107844632593),(385,515041091275998237371667669128),(386,616567892931419408538531381442),(387,1017931725567844466),(388,9187514494833447780466),(389,4612235521360850067548),(397,1035927977571672118),(402,7600923311622351831078),(403,292768064666468384),(404,36574359938868021761269782),(405,67078330310718),(406,508960090381090833),(408,14161174642),(410,292766964819157017),(411,292768064666533920),(412,1121523315976364201),(413,134704335839346),(415,563017031416119356),(417,53332488618016),(421,7600923345158597246998),(426,131957033328807),(429,11946385495),(430,76473561182702741327544476),(431,12282192019),(434,76473561187221735862386826),(440,127005875183751),(442,58034195013916011658469390),(449,16912441440),(451,1035945575462789254),(453,8522904704549994856480),(455,113812339212352),(458,932350683968626752),(462,8486475169637500330190),(463,1117010917370224760),(465,63471557364638282770800654),(468,12885909568),(470,1486230763086635018),(471,1486246156249423882),(475,113263389532298),(479,62870636635067122243977356),(480,51132592922694),(482,116010692018355),(483,544988887064903712),(484,34155733464320174276665358),(485,128107534303346),(487,127005874454574),(490,968374535333167168),(491,1024123),(493,8486470663288824971398),(496,43985767317518),(498,43435675926542),(501,1035946125621125267),(509,46850487745583290681614383),(511,117269494288329120636485649),(512,1139547611030061237),(516,124259243802738),(518,36574359997414816983998489),(520,4169446089253156413457),(521,4464404833902378016800),(522,65289410557456870878118033),(523,111610900471954),(529,136905641074802),(530,292766965087731744),(532,14765670539),(533,1116998268691046464),(537,139102315061402),(538,34156102363165156679475231),(544,118211057238130),(546,10200817688),(549,9334921783996583198860),(555,531472590289027094),(556,15436898419),(558,1080969474155085885),(561,972895731307823254),(569,869293696008462448),(570,9298276030116244635762),(571,1080925489730166817),(572,123314123386405015691821122),(573,136349106503713),(574,120960373194898),(576,594280738807008921465844523039),(584,67076048273463),(586,9150553451042148909206),(589,8154397743114857177230),(595,138554572234864),(598,914292853273387022),(599,1121511768218574962),(608,1139534964968824946),(609,8597155608787634299030),(611,74962255690162136645107729),(612,508960090381475872),(613,5755861585888155000854),(614,463918595744325646),(615,3210012709596625575950),(616,8188248123),(617,8855405529915917942896),(618,124259109585010),(619,118761685827698),(620,120956816351346),(625,436879402505281550),(626,69519986919880963575038067),(627,292766414593564689),(628,69519986919880963575111795),(630,1884387),(632,63229100089406),(633,977343248056573984),(635,1139547610090455154),(638,7919722555),(642,69521130730605173787492486),(648,118761685311602),(651,134155586953330),(657,127005875363990),(658,4464580493531110973495),(659,1597596),(665,138555109695602),(667,139104932921458),(669,4501487472134567878682),(672,4612222008912633413674),(677,139104932790386),(678,8389574715),(679,74962256181087482048905248),(683,292766964349526048),(692,126458199466099),(693,563009333223710749),(695,544988887400505376),(697,1007731),(698,9335174029561080111218),(699,8255332382),(702,7564079388915934544008),(703,569510451012153471174535954496),(705,4464621025927757422624),(706,120960574931058),(707,120960709116018),(709,13087719538),(710,9335174029561080193138),(713,1139547610493419634),(714,76473745654662473360932978),(715,136903694655602),(718,118761685434482),(720,67077927657534),(721,7919788094),(723,1103450636370542652),(724,67077927321655),(725,968387179918213234),(741,85769021300769),(753,138548129783824),(755,6715317473095247585306),(762,1040449725315375251),(778,4169256927623446388768),(780,9149877826425245270048),(781,1135039055412051998),(792,131955220938833),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(802,136905372786904),(810,1117019165250478158),(811,3350823),(816,995414279334748358),(817,1035908187906162790),(819,1080944184179867760),(820,15052993570294320398402),(831,9039467613147485446204),(832,360331405596942367),(833,10201727009),(835,123315045737123898500644930),(836,80273610948714),(837,1859759),(839,391843406298734618),(849,508942496047685664),(858,1139526167331815457),(869,265729972281516046),(879,3579024168757156331537),(884,12885770273),(889,8486475169637500305608),(893,8597218685024632193230),(897,463919145969926223),(908,68727396507707),(915,508960090113048608),(919,80273610948666),(921,864771402066083904),(922,9150666042123619876896),(924,927827845304074318),(937,4612194960923368488992),(946,136903627784393),(949,136905574113449),(953,1117019164310954048),(961,126458199982199),(975,1007712),(1013,126456051982442),(1014,1134987379708313724),(1053,1080990366620901488),(1060,355810211233259542),(1072,508960089509019718),(1076,9298028294199628144764),(1077,138554572120160),(1078,1117024664419229808),(1080,1139547611030003891),(1085,123314123386405014953541657),(1087,1080943081916342302),(1088,1080977166776803358),(1089,8855473062466562695215),(1095,508942495779250208),(1098,869294795654430866),(1100,126458199482487),(1101,136354878636151),(1103,136353804632183),(1104,136354878374007),(1108,9664208929),(1116,139104596893867),(1120,136904768675993),(1125,132504104542368),(1135,10470162465),(1136,1802435),(1138,1117005969500332110),(1140,963875885588340800),(1141,117659958960158),(1144,136904701452441),(1147,136905573982361),(1150,136353804116064),(1153,14315123807345938333762),(1156,136353804115998),(1157,136347428249630),(1162,2914864812663677116442),(1165,14430003350),(1166,508960090113040416),(1168,1116998272918937664),(1177,1134969234678841402),(1189,265729972281516054),(1190,508942495175229454),(1194,116560246309013),(1195,563003285104230429),(1198,563014832191529022),(1201,126454307012635),(1223,680086977596620831),(1225,136351119769643),(1226,1049465171377447046),(1228,1035947225669755014),(1231,7600761145750876053526),(1234,113259361722383),(1238,995357646566055968),(1239,131949650665584),(1243,12886081569),(1247,65289410570967669760229511),(1248,1597594),(1251,1117024663345430617),(1252,113260167282715),(1253,463918595677175822),(1258,131951865233435),(1263,14094540954),(1264,126456051982423),(1273,12953428128),(1274,139104060407869),(1276,123615100291544634567647238),(1278,15502655534),(1279,3578947591070816616470),(1283,927847080649941007),(1284,118211594494102),(1288,122105197422654854925770786),(1289,16107135088),(1296,127005875159175),(1306,106114214789265),(1307,1080990362393010288),(1311,139101174235293),(1315,5903647236803349586055),(1324,15906521293),(1332,106115020095645),(1335,106115020071065),(1341,136905573965977),(1348,4464404833902377828377),(1349,98967590600762),(1355,1040449725516931207),(1359,950316152130297935),(1365,486447590205251631),(1375,1139544862251253964),(1389,972895730301067417),(1392,139104932921525),(1395,138548935098401),(1396,927841582420713487),(1397,136904701575337),(1410,118209782366361),(1412,115462546604170),(1413,1121523315238314134),(1414,136905372664009),(1430,120959836332171),(1438,16912441374),(1441,136349643120727),(1445,106114617516192),(1447,16443400371),(1453,124806650757288),(1457,8855364996965891448886),(1468,119311374590104),(1469,106114214731921),(1470,1425454),(1473,292760367212609550),(1474,138546786983979),(1504,968374535332282392),(1509,98967590600810),(1510,927840490828922958),(1512,549472143847800858),(1513,481917598943272974),(1515,100059182391339),(1520,98967590600800),(1526,139101174407328),(1534,549472143847866394),(1544,106114483200145),(1546,562985691509096480),(1552,698125016478736434),(1555,76472675437228434505547921),(1557,7859033637662647066764),(1559,3579024164908865626129),(1567,1080977168656080974),(1570,136354877857822),(1572,1080962878159519856),(1574,515043810768819082324989821067),(1580,126456051982451),(1581,702614872076328991),(1588,13825433678),(1591,16644006008),(1592,1007646),(1601,12214820918),(1602,131948911910955),(1608,132504104411281),(1610,113253590360079),(1611,126451824091242),(1626,1117024661198004336),(1630,85772108308513),(1642,9298086840441269624910),(1650,1135033564296872055),(1651,1117024663345487984),(1659,2064507),(1662,15436046438),(1665,8486470663288825241750),(1673,136354877857850),(1674,1022435325195247754)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2400012 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x71c033816d19ed 0x282423480db0702 0x246c0af82450352 0x81e0b582fe80cf) (w 0x602067c16b019d 0x1ab2105c16b12c6 0x8360b589d50dbe 0x71a091c1b30245)) (q (w 0x3fc06a8409060e 0x8462df85b90b82 0x2032109c16b0581 0x57c29d42158d1e) (w 0x1eac06d8143108e 0x5ac095814f08ba 0x1eac4d781b48433 0x33210ec35f0f1e))) (q (q (w 0x1c7c0a1821501b6 0x33610e835f0f1e 0x1be438f818f1039 0x3360a780cd042b) (w 0x20342fa81ff13f9 0x50c0bf81070d96 0x85437c87ab0e3e 0x334011878f029e)) (q (w 0x158c10c41ff82d6 0x4aa066c0cd03fe 0xbf45e88563190a 0xa4c67382c510a6) (w 0x3341988295039e 0x8c3e187ab0c1e 0x134c0b7412b82d6 0x16ec0b7c80d084e)))) (q (q (q (w 0x334005878f0256 0x277c2b083b68257 0x16f440683310882 0x334005812b0b86) (w 0x20ec51b81ce8257 0x13620ffc0cd055e 0xbf42c7860f033a 0xa5414982c510a6)) (q (w 0x3340e78ce70662 0x8663d580230f86 0x109419b82030549 0x7c426c420382d6) (w 0x1e3c65a85c3101a 0x8660ff80130432 0x16f42dd816f0f1d 0x2c09589d50432))) (q (q (w 0x2072095c1ff019a 0x11ac2438851081a 0x1c7c0ca881c82df 0x5bc1538b0883ff) (w 0xa4c2c784470186 0x6a408680d70da6 0x277c095800b0026 0x35e19880cd0946)) (q (w 0x4ac07e81e30579 0x1e3c06b880d019a 0x7c04283fe81fb 0x506023814082df) (w 0x39c0b786ad035a 0x5fc23689d502aa 0x20b43a68343056a 0x4c0ac87ab0956))))) (q (q (q (q (w 0x1c7c083816b0e3e 0x128c4ef881d01fa 0x35c4068331019a 0x50435640fd8f1e) (w 0x20740ac80e70332 0x8540ff81550da6 0x4c07e81870e3e 0xcc406684a313be)) (q (w 0x29bc239834481fb 0x7fc15e41418362 0x131a0acc71f020e 0x1b4c0a086ad0332) (w 0x128c255812b02b2 0x203438f8331019a 0x50606b89c7103a 0x50437c82151295))) (q (q (w 0x203438f81070f56 0x10cc42940d781ae 0x66c209845d05fa 0x1c7c40e80d70f86) (w 0x21443d58331019a 0x12ac2b740d782d6 0x169a0acc4a30283 0xa543e1829305fa)) (q (w 0x5be42983310046 0x35e3c780fd01ad 0x3f63d584a702dd 0x9dc40e89c70569) (w 0x73c25184ab01fa 0xcc406b8295019a 0x1c7c0cd881c819b 0x35c01187c3019a)))) (q (q (q (w 0x15cc09580ce819b 0x5ac27840cd819a 0x3f636586f881af 0x104a095c16b0921) (w 0xbf419a416f82d6 0x142c29b41cf8f56 0x5ac0bf41e389ee 0x7fe086846482ff)) (q (w 0xc9a10ac16b0485 0x5ac0c1421982d6 0x6060b581808307 0x27fa10ec16b066d) (w 0x7c000422b82d6 0x8b600f86388003 0x240a119c01f0c75 0x7c3344237803e))) (q (q (w 0x15600f80548477 0x133a11fc01f13f1 0x5ac4ae424182d6 0x760b5801c8487) (w 0x94212bc01f0d0d 0x5ac1954251803e 0x15e00f805684bf 0x21ea130c16b0715)) (q (w 0x5ac1414263803e 0x9b600f847884cf 0x58a05ac16b0169 0x7c1294163803e) (w 0x93e0b5824e84a7 0x2a22138c16b04f1 0x7c042427382d6 0x9de0b583a2810b)))))) (q (q (q (q (q (w 0x31a13cc16b1229 0x7c06840c782d6 0xa0e0b582c281a3 0x186a112c16b0449) (w 0x5ac2d0428582d6 0xa360b585a2850f 0x14208dc16b0235 0x16a200fc01f02d6)) (q (w 0x5ac045405182d6 0x5ae0b581fc8117 0x199a0fec14302fd 0xa041094295819a) (w 0x207423b87c28537 0xf6005803c853f 0x2252025c04b0189 0x16cc19440c58046))) (q (q (w 0xa8e2dd80ce8543 0x31c44184e70d51 0xf743d387bf0dea 0x2df40a881430046) (w 0x3fc2df85610aca 0x157401c80cf048a 0x1c2c1ba8796818f 0x1bc436e8252854b)) (q (w 0x1cb412942a78d26 0xa9c365869d0f46 0xa9e01780ce84a7 0x2df40c682a504a6) (w 0xe41ca80ce84a7 0x8c1da844101fe 0x32c0ed8c4c854b 0x6340f488a90342)))) (q (q (q (w 0x2c0078003030e 0x2df409e80ce8573 0x110401c85610aca 0x8c15282b90aba) (w 0x12a417584a5097e 0x1584129413d876a 0xe401180830136 0x8a4118806a8137)) (q (w 0x2d3c145835d1172 0x12a404a80230596 0x26a035c55d076a 0x4f4262806b012e) (w 0x12a4175844106c2 0x46a035c3b5094a 0x15841c34095812e 0x159409b809507de))) (q (q (w 0x1ac0c8816103d2 0xae42ae84410006 0xed425482eb054a 0x16cc268406b8046) (w 0x7ac41087a11032 0x158427684c5032e 0xc1b083630aba 0x2c0a8847d0072)) (q (w 0x1eaa04ac06b018e 0x8f41408bfd1266 0x50c01c84ed0aba 0x4dc005847d0956) (w 0x31c1da809502da 0x1ac0a88023001e 0x3c451b406b8ac2 0xe406785b90ac2))))) (q (q (q (q (w 0x15945be855d00d6 0x1c642dc838e812b 0x2543e187970f92 0x634011855d00d6) (w 0xb427240958046 0x2c00184a90137 0x1584063c06b076a 0x15840a880c68237)) (q (w 0x118204ac0950aca 0x4841bb849b0732 0x26c24f40c78932 0x3c0018561018e) (w 0x25403583b50016 0x3fa04ac11b00c2 0xe404a809b8546 0x1a6a035c56500d6))) (q (q (w 0x2563c78785065a 0x46e2208c590519 0x2761418b430139 0x26541cb8593027e) (w 0x4de10f804f1332 0x12a42b080a30519 0xfba09ec06b076a 0x1c520a6c999029a)) (q (w 0x2320b0cb7d0902 0x2541a1887f020e 0x4f4122804f02c2 0x106c2ae856516fa) (w 0x158405184a50956 0x2361da84a900d6 0x12fc04accf7019d 0x28c252808d11be)))) (q (q (q (w 0xed4254806b0ac2 0x76c07280ae811b 0xc1c3839706c2 0xbac0b985610882) (w 0xed4046813d0952 0x6b403f40a3801e 0x28c262804f13c2 0xdbc252806b0836)) (q (w 0x1104001838706c2 0x12a417581730ac2 0x3c1da808d027a 0x28e4aa850480ff) (w 0x6dc051835b019d 0x272051c04f13c2 0xbac09b80a30366 0x11041c3804f0952))) (q (q (w 0x12a04ec4a5097e 0x164c04e8187027e 0x26541cb807f097e 0xbac0a68173070e) (w 0x12a42528561005a 0xc046813d0882 0x1ac1da800b001e 0xe0a016c56516fa)) (q (w 0x1fe2f18b3d0332 0x4402785c3019e 0xc065844b00d6 0x16c04b88df0016) (w 0xa3202dc187005a 0x16c220808d8b7a 0x16e0358011076a 0x158403583b50235))))))) (q (q (q (q (q (q (w 0x1e342028018813b 0x1a5200cc69b0f1e 0x62051c71f065a 0x15840b080a3023e) (w 0x25c2b28b7d0aba 0x1ac027805b005a 0xed425284ab013a 0x316403b87828033)) (q (w 0x1e3427e877a805b 0x1dc027817f020e 0x64276802d0286 0x15241d6405b80d6) (w 0x8cc55585430ce2 0x1e343c78bd70ef6 0x41c08087290636 0x31c30140978ae6))) (q (q (w 0x2f443ca854505ea 0x2f5c2f3877b1556 0x50c007831b0f1a 0x642b9806102a2) (w 0x2762b28b7d00d6 0x15cc0da80d70f4d 0x28c0da87a88147 0x25c027809d0147)) (q (w 0x15cc0bf81810036 0x50c02683dd00b6 0x642ae856516fa 0x31c4268401b80d6) (w 0x13b4016805b8e12 0xdbc0b988de812f 0xb4426a841b08ae 0x63402780c5020e)))) (q (q (q (w 0xed4005800f00ee 0x61c276802d02a2 0x6404b801b0022 0x15cc051400b80d6) (w 0x25c00d80110016 0x128a005c56100d6 0xfc2be4019848a 0x66c43487c88037)) (q (w 0x1acc0ca86d915ce 0x1ae39288230332 0x216204bc1430301 0x2df204ec84504be) (w 0x50c11540a38126 0x31644d80ce815f 0x33a063c43516f9 0x66c38440cb8ad2))) (q (q (w 0x66c3e440d78f2e 0xfdc13b40e58e4a 0x238425f85268237 0x4de2d880ce823f) (w 0xfcc1f083bd0685 0x5362b18b7c827b 0x1c220b0c25500ad 0x61c51f417398b6)) (q (w 0x1a0c0b38cbc8323 0x6d62c7833e835b 0x11140c381950359 0x76e48580ce835b) (w 0x2f820f4c1870689 0x7a4137827514d2 0x1a0c02581ad030e 0x1bfc13886f88097))))) (q (q (q (q (w 0x29bc60881de835b 0x44401e81cc83bf 0x7a60c38a34839b 0x291a094c1290095) (w 0x11c054421f8222 0x5c2054c0e90386 0x2a40e8806f02a2 0x1da054c0e9043e)) (q (w 0x2a2c01180110262 0x77c054813196b6 0x9bc0f481870096 0xc3409840a98252) (w 0x7a4094826f0152 0x89c0c78be08153 0x48423e40a5814a 0x135c2ce837b021a))) (q (q (w 0x9bc1a24129848a 0x172c40d4131830e 0x4c45bd80a482e3 0x12a052c0a90096) (w 0x91414941319922 0x63e0c781ad0387 0x1e840a382350385 0x440ed818f0dde)) (q (w 0xaa447b82f50046 0x12c052830f0562 0x61c1a080a90262 0xb1c14e83828263) (w 0x2a40c3813117da 0x12c11780a5814a 0x4c00a870e8153 0x1a00ac009001e)))) (q (q (q (w 0xd2020c1110082 0x237c025810d007a 0x53c01a4131814a 0x4ea0c7c8df02a2) (w 0x61c18880410262 0x2a405288df0096 0xac23180c28277 0x1f406c81390086)) (q (w 0x5ec0c781110082 0x12c0c3813b02ea 0x2a4052801511be 0x122408889be8083) (w 0x10c09881d88087 0x12c0c38155097a 0x104052801511be 0x1c00680348083))) (q (q (w 0xd605a8010800f 0x208c35981990e49 0x177c0e684c28087 0xac107407d8916) (w 0x282015c13f08ce 0x1f4003802b007a 0x540c3848b0bbe 0x12c02080e70152)) (q (w 0x702003c0a511be 0x8c01a40158766 0x1c23d85ed00fe 0x90c40d4007814a) (w 0xd62b28b7c8057 0x1c021819111bd 0x296406c4007814a 0x1022020c59d048a)))))) (q (q (q (q (q (w 0x12e0e48043838e 0x11d203ec021019d 0x6c06c407f89da 0x61c2c381a1136e) (w 0xc42888009000e 0x55424481a08037 0x1c0c685110036 0x4dc09a401b8012)) (q (w 0x68400d85730916 0x44401f813f000e 0x1c0c381a1136e 0xc606b87a08037) (w 0x128201fc5b10519 0x27a050c427029e 0x63400d80a1165a 0x40c01840a1800e))) (q (q (w 0x27c0a88441000e 0x296003818d0036 0x2c400881131615 0x16c42dc85bd026a) (w 0x5540a88441014a 0x68400d80b7013e 0x2960508007031a 0x39c0aa80d90829)) (q (w 0x12f40528013021a 0x26dc0c681a10142 0x1ad403540a1800e 0x1c0c68427029e) (w 0x296072882280d7 0x7cc102815d0acd 0x2ec0eb839b0722 0x30c0068047017a)))) (q (q (q (w 0x6407480eb184e 0x2c0a880630766 0x27c25f806f00be 0x6c0c3806b014a) (w 0x1c4db818d0342 0x2b202fc0a106a2 0x1bc087817701d2 0x2f405d83910cc2)) (q (w 0x30ac06c80c3008e 0x61c03780630766 0x1c4db818d0342 0x2e2031c5ed06a2) (w 0x11e25e8155008e 0x11c0ba82a900c9 0x27c073842701c2 0x68400d818700c6))) (q (q (w 0xd4400389b7031a 0x53c04f40478bda 0x28402f804702a2 0x1e00d8007031a) (w 0x6e18c83170019 0xb3a023cc45019d 0x44c56d85df06aa 0x18e21580ce80bf)) (q (w 0x2f2a032c3770185 0x1b446088a6f16f6 0x5c40cc81950d56 0x1aaa035c6e90e3a) (w 0xfdc4f981b3044a 0x19145e587f9108e 0x122c575859700da 0x16f43f582f901de))))) (q (q (q (q (w 0x1c74011878d00d6 0x15cc050c0cf013f 0x433783ae814b 0x2a627680768003) (w 0x4a2056c0a50046 0x2cc01e81210912 0x33dc088810d051e 0x1f7c050815f00ce)) (q (w 0xf605680a50046 0xf4405806b0d1d 0x286011878d0e3a 0x23c355812316f9) (w 0x9b411b823f010a 0x1ac414874908de 0x1e3401e880b020e 0x1ac347871d0046))) (q (q (w 0x202c38e80230f1a 0x1ac15a4085807a 0x2b6132833c811f 0x6bc05680711795) (w 0x95c11f817e80e3 0x1a2406180170712 0x12943fc83b50762 0x39c0388b7d1092)) (q (w 0x1d240ba80e901d6 0x41c03587df1052 0x8c3c6803d1016 0x1bdc3d481af0e3a) (w 0x1a3a038c4ab0966 0x5c1c48257047e 0xed41d886890186 0x128c25287f905d6)))) (q (q (q (w 0x1d245be884909b2 0x41c03587df1052 0x12cc37b84ab1016 0xc441868bcb1696) (w 0x1c74011878d00e2 0x1bdc3d481af007a 0x1ac0fe80a50966 0x1e3401e880b020e)) (q (w 0xaf2038c71d0046 0x1ac05080ad8286 0x8c3c68107013e 0xb4c42584710e3a) (w 0x1c442680a5062a 0x132c01e880b0956 0xf440581070f52 0x1c638e80230f1a))) (q (q (w 0xd0c18583c30109 0x1ac3d48cf70306 0x1c74011878d020e 0x163c426846d00e2) (w 0x202c238884b0bb6 0x23a042c46b007a 0x152c042407180e2 0xf440584711096)) (q (w 0xf6038846b014a 0x46400180270289 0x109c430836f08ce 0x9a425284a3074e) (w 0x5fc04186ab0286 0x1c7407c84e3185e 0x1fe41fb83430956 0x1ac2af8565108e)))))))) (q (q (q (q (q (q (q (w 0x9fc23580230f1a 0x211a013c03d0da2 0x9c035891d0abe 0xa6c0af40278ff2) (w 0x9e2b2802680e3 0x8c2b087eb019d 0x3b438e4085823a 0x1b44011878d00d6)) (q (w 0x2143fc802716fa 0x3e41154027807a 0x33dc25f81a680d7 0x3e438e40858ae6) (w 0xf436880230f1a 0x33c16b8070811f 0x9c42580ef011e 0x8c3c6803d0da2))) (q (q (w 0x4042268054804f 0x15647e80ce807b 0x982038c1a316f9 0xbd4130408f85fa) (w 0x2862bb80ce813f 0x2960de81bb0429 0xab2058c2070161 0xf413640b3889e)) (q (w 0x2de1258202816b 0x2df205cc12b0555 0x2dc5c140bb8a46 0x16d426840bd842e) (w 0x36613c814c81af 0x3861f984b10685 0xb6431e826302c5 0x28442ab40e181c2)))) (q (q (q (w 0x3dc1168c1505b2 0x16d406740e585fa 0xb540b5826681cf 0x28e2b180a281d3) (w 0x544251801502ad 0x3b622f82ce81d7 0x3be4c980931299 0x40e5be87ff10a2)) (q (w 0x40a086c1f702c1 0xfe2ad8563007e 0x18a087c2090a45 0xfe2b08573007e) (w 0x15842ad85630205 0x12ac0a1801880c7 0x532081c2b502fe 0x91413b8111992a))) (q (q (w 0x1eac1fb87350f3a 0xfc3ce87a10ab6 0x48e29d8b7c8233 0x136421481c908e9) (w 0xfdc07e41298b0a 0x1fea07ec09304ee 0x3f607e82e30c2a 0x12fc26c84290095)) (q (w 0x2a5c07e804b848a 0x284a098c11f048a 0x3fc0738c6905ce 0x4c62b18b7d0262) (w 0x55450481130a9d 0x2a5c07e81290956 0x2df407380ff048a 0x4c467b85330ac6))))) (q (q (q (q (w 0x156c08c8063007e 0x205439f810c81cf 0x39c086c81d029a 0x1c02a40e78ab6) (w 0xc4374819b0bd6 0x99a073c0e700ab 0x3cc10941198b6e 0x4640af80670502)) (q (w 0x3a608380e88233 0x3542db82d50231 0x227c07481c48233 0x18c01f811901fe) (w 0x5fa031c55b01ce 0x85c10140ad815a 0x18e2b0806281cf 0x2b2074c11f0a65))) (q (q (w 0x91407f411988e2 0x156c13d81a504ee 0x281c3da87b9007e 0xaaa01fc063079e) (w 0x1f1c01f800701ae 0x158403187970752 0x35e1d480ce807f 0xfe031803f1242)) (q (w 0x2da031c563018d 0x214c642820105fa 0x272a05bc7ab105a 0x106c1d3845702fa) (w 0x1bbc25f8433094a 0x31e1b98143028e 0x4a601f824d0519 0x33a098c68f01fd)))) (q (q (q (w 0x31209ac03f1a26 0x216437e84bf0032 0x258a09bc1470286 0x16cc12288450866) (w 0x4dc06781431132 0x4de094803f026a 0x2a409cc1170355 0x2a60a181a90f42)) (q (w 0x1e9c0a18a9f1611 0x3fc23880390f3a 0x1e840d580030152 0xfc09481370f5e) (w 0x180419d84a28277 0x57c2b782f50956 0x3fc3d787a102de 0x1ec4054813b0ef6))) (q (q (w 0x50c094803f0f5e 0x4e40d440a9826e 0x12fc19d83648273 0xc37b815f1612) (w 0x51c2f581430356 0xe637879f0072 0x3fc0a08a9f0945 0x50c0d5813902ca)) (q (w 0x208c01c826b108a 0x1be2001c00310b2 0x20fa09dc9c90b06 0x109209fc91d0e06) (w 0xb6c16f81cb04b2 0x1fcc39b822d043a 0x10cc20d813f0ff6 0x59400b80ff0276)))))) (q (q (q (q (q (w 0x51c0a181ab0272 0x31bc3cf81490296 0xc67b803905d2 0x2a409b8129007e) (w 0x31bc0b7878c8007 0x2a42f582e90006 0x22840674003826e 0x33c13c8654802f)) (q (w 0x10a054c55f16fa 0x7b400582450132 0x2662ae80a88087 0x2a61cf80ef16f9) (w 0x180c08b80410929 0x1bd417a84bf0096 0x130412280ab17fa 0x16cc27684090502))) (q (q (w 0x21b407486550152 0x10a04cc89b0132 0x226c04c804389da 0x4d404e80cf01d2) (w 0x5c0018129007e 0x59448e4017807e 0x6040498c688133 0x5c01c855f16fa)) (q (w 0x2640f5409d8006 0x31a45098c6f0f3e 0x5c01f809d0072 0x1dc09840998252) (w 0x5c04c84ed1906 0xe094803f0006 0xf941dd80590001 0xf5c09a4001899a)))) (q (q (q (w 0x12e403f40178006 0x9cc36440598dfa 0x6408980590272 0x3140a182450352) (w 0x4a42f6803f028e 0xc00b82fd0bca 0x1fe276829080b3 0xf740bf80f307b6)) (q (w 0x1ffa04cc2450bda 0x10e07480990086 0x2064122807f0355 0x33c02185ed0b66) (w 0x179402c80c50bca 0xc094803f002e 0x22842a680168087 0xe01f80030086))) (q (q (w 0xfc001877301ad 0xc00380c48007 0x1540014017807e 0xc1d480168007) (w 0x15a00bc08b0007 0x23c400403f814a 0x15617a86a28087 0x1b1202bc255007d)) (q (w 0x45406f4059866a 0x7dc12a8bd280ff 0x158c0b08b7c811f 0x1eac088872d0f46) (w 0x13cc2a540998ab6 0x143c0cf82ce813b 0x2962b18b7d0126 0x12fc054c9d50301))))) (q (q (q (q (w 0xc640db80248157 0x4bc03d85550c06 0x1ee24385de804b 0x18c41fb80251891) (w 0xc64054402587e2 0xce462485550c06 0x1ec090812f15c2 0x3b2062c003023e)) (q (w 0x15544fa40d78a32 0x35c28d81dd0aae 0x9413b80c504aa 0x2b8403d8121025e) (w 0x24c14c8339014a 0x47c2b18b7d00a6 0xfa012c55b0006 0x24c12a87531072))) (q (q (w 0x2960aa80a8807f 0x31614a84d31441 0x31206bc0f501c9 0x14a405280a901d6) (w 0x158c5be80930006 0x158c5be803f0ab6 0x2122052c0250132 0x314369804d01ae)) (q (w 0xfc3a6882d10a6 0x1362b18b7d1182 0x4c038c56300e1 0x1340528009001e) (w 0x156c04c8003004a 0x96001811d0136 0x100430185551799 0x1fec090812f013e)))) (q (q (q (w 0x13614c83390f9a 0x13403dc52900f5 0x9404d87fb0086 0x264001811d0ab6) (w 0x47c099854a804b 0x3f40878b7c809b 0x9140f889ad0df2 0x121c0e9409b8006)) (q (w 0x46a04fc36106c6 0x26c21482950146 0x26e1228a970ab6 0x3c009855b00e1) (w 0x91454b804d0136 0x184039409b8006 0x12940a9820d059a 0x1741e6821b03c6))) (q (q (w 0x49c24981e704fa 0x4842c28189025e 0x11ac162876b0326 0x17600185630a96) (w 0x2afc25584c90155 0x2df4049805d06c2 0x17600182c50ac6 0x2df200ac1510029)) (q (w 0x158c5be803f016e 0x156c02e82b7023a 0x264012809b0006 0x156c08f8070807f) (w 0x176004800f0026 0x2df4159805505a5 0x10c2a5856308d6 0x17401f855b0ff6))))))) (q (q (q (q (q (q (w 0x960018099004a 0xc08e82870f4d 0x107c24186f2807f 0x1562438b0c8087) (w 0x13a41678029017d 0x5540758663022e 0x924061807903ae 0x82c1808b830d52)) (q (w 0xfac2dc8c97042e 0x2df404980550086 0xc08e855f019e 0x4740658025007e) (w 0x82a014c0250006 0x12b42524043897e 0x28dc02181810286 0xb6410e40558b72))) (q (q (w 0x95c02f825b0d9e 0x1760758389090e 0x82c10c89ad0992 0x209402a884505fa) (w 0xbdc3318a370e8a 0x91a02ac3eb0b72 0x5e4034801b03de 0x6dc0a8806f094a)) (q (w 0x2c14060841f01a6 0xa240f9800d0852 0x198c51b81d5135a 0x360df85b905ee) (w 0x86437a84ab00b9 0x211417e89570992 0x20c04486a9001a 0xc17b866300aa)))) (q (q (q (w 0x1d1441283eb007e 0x9451b83f70b72 0x24c02b400d8052 0x28dc412800d16fa) (w 0x33c01280290b72 0x60a006c003023a 0x34065401b8792 0x360128003023a)) (q (w 0x343fb82f10f39 0x16e400b400d804a 0x36012800d0fb6 0xc0a014c4ed032d) (w 0x135c1ce81f3072e 0x44c0f285ab0186 0x1fc0d489df022e 0xfe12284af0612))) (q (q (w 0x50c11580f31a05 0x22434e803f00ab 0x3fc122811b0106 0x157c3d387ab0b7e) (w 0x1d940aa403f8006 0xc2425189df098a 0x154014c2450052 0x940068003048a)) (q (w 0x15e059818280ab 0xf4c5bc858d077d 0x152c55f80fb07b2 0x7544d685fd09da) (w 0x308202ec55f058a 0x17e11e84a30502 0x24411f826d0559 0x8ac227891c80c3))))) (q (q (q (q (w 0x18626484b100c2 0x224354805d19ca 0x20943a280570106 0x3fc15785bf07ee) (w 0x157c012803f00aa 0x4740678003001a 0x26b43f1403f8006 0xfe2af803f11c2)) (q (w 0x277c08b81e50bbd 0x25c12281a90796 0x81c07f405580fe 0x4743d3805500bb) (w 0x4cc18240558126 0x6a2034c245058a 0x24c037c097131e 0x1654297853680e3))) (q (q (w 0x20f2021c0430b0a 0x16fc0498825017a 0xabc0218ce505fa 0x4742df805707ee) (w 0x3fc02a8093056e 0x10e08e80cf00e2 0x47c34483fb0fd9 0x3c009879b1382)) (q (w 0xfc5be80430012 0x340128003023a 0x4cc37d85d68013 0x672007c245058a) (w 0x13b428b805f0b1e 0x1f340078801048a 0x474007880105fa 0x1743ce87cd0006)))) (q (q (q (w 0x9400680090fee 0x432004c003023a 0x2062006c0090ab6 0x243d0800d05e2) (w 0x158c0478b7c801b 0x1e842ad881d1036 0x16fc0638278804b 0x1f543d0806901fe)) (q (w 0x1bc3f8403f8fe2 0x342af8b7d03ee 0x39c00040438012 0x9e408081050496) (w 0x16fc1b9801f0402 0x208c17e804301fe 0x157c5be81f7007e 0x1cfc3d082b7023a))) (q (q (w 0x9440c87f1102a 0x60048003001a 0x13b443581b50a2d 0x3c41182fd023a) (w 0x3e01287a10faa 0xb3c2ba802b1045 0x3fc2df801f01e6 0x2064000881d001e)) (q (w 0x1cfc3f8800d004a 0x142000c0030012 0x3e3bd800d823a 0x116400fc02d019d) (w 0x474000855b004b 0x4007402b8006 0x18c3c6400f8006 0x33c2de87810f1e)))))) (q (q (q (q (q (w 0x40078003023a 0xc08e80250056 0x2bc4ef400f8002 0x14242ee842303a6) (w 0x9142ce84d701e6 0x2ba015c077004b 0x4b435f89df01f2 0x9142c5802b0916)) (q (w 0x12ac33f402b81aa 0x72428484290bba 0x91408e851109ae 0x13442982fd019a) (w 0x122c19a86d2805b 0x13442982fd005a 0xb42798024805b 0x14240da85dc805b))) (q (q (w 0xfe17e811d09ae 0x30fc01f848b00b1 0xac016880105fa 0x35403b804d0ab6) (w 0xae001800f0002 0x1e54394878700c1 0x15c3bd878f013a 0x33c3c08b6301fe)) (q (w 0x3fc2ad812b023a 0x3c000811d0056 0x1e0c045402b8006 0x4ac07f402d81aa) (w 0x10e01181b8807f 0x362028c8490299 0x3fc04681a90286 0x48a02ac0f3020e)))) (q (q (q (w 0x3354301856305ea 0x1ce415a80410956 0x1fc43ce87f90d8a 0x50c235838100aa) (w 0x19c0d4859d08d2 0x41c07c80ff048a 0x10604680e901e6 0x9c3cf405580a2)) (q (w 0x11ac25c81d280af 0x914081801913be 0x50c4e4811901fe 0x1ffc3f888e502fe) (w 0x8c046804100aa 0x1b4a006c00d0083 0xdbc2ad86c903f6 0x9142ce84690916))) (q (q (w 0x3cc08380f901fe 0x1042b18b7d0126 0x2df40498183001a 0x122c2ce40558ac6) (w 0x41c07c80ff0d8a 0x7f44ef405981e6 0x162c122809f0092 0x30445e640498046)) (q (w 0x11ac4d2859715d6 0x170c0568183133e 0x1fc402c804901fe 0x342b18b7d00aa) (w 0x1a045be400d8082 0x1e04233836f0ac6 0x8ea020c0430046 0x11bc226803d0782))))) (q (q (q (q (w 0x3fc1a182ad08da 0x1e1c3c080f30082 0x1e14021818b0e52 0x1e0201ec00d0046) (w 0xf4006802300a2 0x212409e80b4807b 0x158c5be8ae9055a 0xf406a80ff0086)) (q (w 0x1e143c087870e52 0x362b08023001a 0x2e201ec42314f5 0x17ac02b4041800e) (w 0x3400880410087 0x2dec54540498046 0x2040b98c1114de 0x343d081990d3a))) (q (q (w 0x9c40d400d8092 0x10c276801e804f 0x33a00fc023001a 0x7c0068023030a) (w 0xcc406d81588087 0xec03b829701fe 0x13b467b857302be 0x1ebc3d08023001a)) (q (w 0x12600f8043023a 0xa5a028c2a10f39 0x57c04284bf09b2 0x1240b9857319ee) (w 0x10c00f87a10046 0x1e843d380510aba 0x3fc083811d0f5e 0x13b4021857300ee)))) (q (q (q (w 0x8c00f877b001a 0x33a00fcc71001b 0x1c1a00fc01f0192 0x8c00f8043801a) (w 0x16f400680a0803f 0x105c21381fe8093 0x3fc00c85870096 0x11ac11081650956)) (q (w 0x1c8c48e8343078e 0x12c026803e8097 0x31c4388871f1102 0x1c54024801f001a) (w 0x84121403f801a 0x1a542088b7d0ac6 0x1c944ab86db02ce 0x1c24388871f1102))) (q (q (w 0xfc013801f001a 0x89a00fc00d0e2a 0x11400688cb17da 0x3406e8708807f) (w 0x7e00f803f19ee 0xfe006809d0095 0x23ac03b84df0a81 0x8c01f8725049e)) (q (w 0x3438f8709042e 0x9c38887151102 0x7c021403f801a 0x7e006870f0046) (w 0x1162a384b30ad5 0x34025c90b00b5 0x13dc1e28196809b 0x2df42b0803e80a3))))))))) (q (q (q (q (q (q (w 0x162c02884ed0ac6 0x12402680230076 0xfe022871e8077 0x1b438884110299) (w 0x21fc05386950e3e 0x23ac01f86db0362 0x8c3848725019e 0xec03e811d001a)) (q (w 0x13408e8027003e 0x1f200fc00d0e2a 0x3402d4027823a 0x1f2010c021001b) (w 0x156c010403b99ee 0x7d45be401f803e 0xfe3458b7c8043 0x2df2022c2390695))) (q (q (w 0x8e401b404985e6 0x13600382aa806f 0x7c02685c30019 0x13a006c0230086) (w 0x34018401f8a4a 0x1e5c00787088047 0xac3d04043801a 0x49202ac00d0f2e)) (q (w 0x194230405786c6 0x5b202bc12d00ae 0x15e02b83610762 0x14627b887100a1) (w 0x7a02cc08d056e 0x33f4276851f00ee 0x31bc3d58797011a 0x534006811d056e)))) (q (q (q (w 0x61200fc7a1019e 0x7e15b801f029a 0x1eac00f82550c31 0x15200fc00d0f2e) (w 0x17638480558ac2 0x1a8c17a89ad05a5 0x16402e84ec80c3 0x15403e401f803e)) (q (w 0x8c384801f19ee 0x34001804a803f 0x12e04e87b48047 0xaa02ac06b0d81) (w 0x122c036405d801a 0x234283853680c7 0x166011805909da 0x1c5438f80610e21))) (q (q (w 0x16401d40618e16 0x122c0a180548077 0x1dc0f880250032 0x21c00687b3056e) (w 0x23a4067401984f6 0x158400c4025800e 0x1ee401d80cf11d2 0x23402c8cf70046)) (q (w 0x34385800d056e 0x33dc15b800d004a 0x16404a401980b2 0xaea024c049004b) (w 0x6412a8059170a 0x95410080250092 0x7e0248019003e 0x18c36981cf0e3d))))) (q (q (q (q (w 0x16442980190046 0x9402e871e804b 0x7c06785c3009e 0x16467b82b70076) (w 0x3402481690032 0x33dc020401980b2 0x8a00cc01900b2 0x6600c855b004e)) (q (w 0x1c6c391803904bd 0x3400180190e0e 0x340018046803f 0x7e2b0801e8047) (w 0x13b40288c590211 0x343be801f023a 0x643ca80350f1e 0x1dec3be815b0ac2))) (q (q (w 0x643c7800d0022 0x1efa012c55d006a 0x7c08e800d050e 0x4740848034804f) (w 0xbc43df4039803e 0x15c21386628077 0x2c00285690b72 0xa5401a811d0212)) (q (w 0x2c012801f000a 0x16e40784041804e 0xd401380410072 0x9400f8005052a) (w 0x47c0d140278016 0x2c01380130f36 0x940028035001a 0x22c00f4013803e)))) (q (q (q (w 0x68c08f8210804f 0x2c0f6872f0cc6 0x940028035001a 0x9c00984ed003e) (w 0x2c402640058ac2 0x7c08e800d0ac2 0x1c1a002c55d000a 0x64006877d001e)) (q (w 0xac016400b800a 0x1df438387850006 0x4e0028019001a 0x11ac1b7846701fd) (w 0x2474340801b01e6 0x281c3da870b008a 0x6e13d8005001a 0xea00fc7c30f72))) (q (q (w 0x1f0a012c00d079e 0x10c3dc80250036 0x6e006800b000a 0xa342dc814d0e35) (w 0x34002801b0002 0xb7400e40258016 0x641318657111e 0x4bc1dc872704aa)) (q (w 0x1ec35b83f70242 0x16e4071871b00a6 0x56c3918725019e 0xfdc01282170446) (w 0x1c4438f87150e3a 0x6c00087170e1e 0x342b9800b0086 0x14025400b800a)))))) (q (q (q (q (q (w 0x5a00dc00d0f86 0x841674017801a 0xa40a8873307aa 0xf3c03f87b30006) (w 0x3fc002800d0002 0x6c04380170b7e 0x1ee413d83cf0f7e 0x1400680030002)) (q (w 0x167200bc00b0026 0x2474235847f1782 0x1c8c1e380ff0e46 0x1c4438f871507ee) (w 0x5c002800b0026 0x1c7c04e82848037 0xfc28b802e803b 0x13b2010c2c5029a))) (q (q (w 0x10a402f8d150176 0xba012c2fd048a 0x13242558025029a 0x6c00e80210e4a) (w 0x1c4438f871518e2 0x3400b87090e16 0x5e0058013000a 0x140068001003d)) (q (w 0x4e00b800b0026 0x88c39280610e45 0x1c5463883f702b6 0x1c2438587110e3e) (w 0x3400580170026 0x242402d400b800a 0x34001800b000e 0x4e151804c800f)))) (q (q (q (w 0x2c026800d0161 0x53400bc007023a 0x2c08e80128037 0x540614013800e) (w 0x42c0e388f1007a 0x4c1b882cf0592 0x440d08017031a 0x2c00680070032)) (q (w 0x1c0f08324800f 0x1401886e9042e 0x2c006829f0036 0x2c00681f8800f) (w 0x31c40114007800e 0x1c2ad800d0006 0x2e01980068007 0xb2008c55b000d))) (q (q (w 0x640068001001e 0xdc1674001800a 0x44c007c48b00ea 0x1efc04585bf01fe) (w 0x6400680010efa 0x22c0014013800e 0xc009800a802b 0x97421b857e8027)) (q (w 0xad40b184b507ea 0x3440d48679055a 0x52c0a38251047e 0x4f407980f70286) (w 0x1cc43cb804504f2 0x281c3dc87b50f76 0x5e00686c1000a 0x16e4503806f0f69))))) (q (q (q (w 0x1efc08e8013002e 0x140058001001a 0x90407f40178006 0x450386c1002e) (w 0x2c0098003001a 0x2f040074001800a 0x92c100400f8d6e 0x1c0460a82dd01c2)) (q (w 0x16e403487250e2e 0x1c2c3848715002a 0x1c6c0028711001a 0x64383800b001e) (w 0xa9c00380030002 0x44001811d0002 0x1342ad80b08003 0x34001811d0002))) (q (w 0x243874001800e 0x643bf800503f2 0x43ea800d0f66 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h79 h92 h93 h95 h109 h111 h112 h117 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2400012 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4113,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z973 18),Z2028,(R (R Z3226 u125 125) u128 128)⟩,⟨(R Z298 u66 66),Z1235,Z2247,Z3817⟩,⟨Z525,Z1509,(R (R Z2616 u55 55) u179 179),(R Z3961 u79 79)⟩,⟨(R Z748 u143 143),Z1792,(R Z2938 u185 185),Z4038⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4139 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2093,(R u63 Z3267 63)⟩,⟨(R Z350 u79 79),(R u18 Z1297 18),(R (R u109 Z2324 109) u111 111),Z3905⟩,⟨(R Z564 u79 79),(R u63 Z1557 63),Z2653,(R Z3978 u79 79)⟩,⟨Z792,(R u98 Z1840 98),Z2997,(R (R Z4056 u93 93) u112 112)⟩⟩,⟨⟨⟨Z175,Z4155,Z175,Z175⟩,(R (R Z1154 u55 55) u151 151),(R u98 Z2154 98),Z3353⟩,⟨Z403,(R Z1364 u155 155),Z2374,Z3925⟩,⟨(R Z617 u92 92),(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R Z2722 u55 55) u181 181),(R Z4000 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1916 34),(R u63 Z3036 63),(R Z4074 u117 117)⟩⟩,⟨⟨(R u65 Z231 65),Z1211,(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨Z455,Z1413,Z2499,Z3943⟩,⟨Z700,(R u98 Z1735 98),(R u127 (R u119 Z2849 119) 127),Z4020⟩,⟨Z917,(R (R Z1982 u55 55) u167 167),(R u63 Z3125 63),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4118,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1000 82),Z2043,(R u63 Z3233 63)⟩,⟨Z309,Z1247,Z2258,Z3850⟩,⟨Z536,Z1516,Z2623,(R (R Z3965 u79 79) u93 93)⟩,⟨Z778,Z1799,(R (R Z2960 u123 123) u125 125),Z4043⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4143 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2106,(R u63 Z3271 63)⟩,⟨(R Z377 u136 136),(R u82 Z1319 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3912⟩,⟨(R Z587 u140 140),(R u63 Z1566 63),Z2681,Z3983⟩,⟨Z796,Z1855,Z3013,(R (R Z4060 u93 93) u117 117)⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4159 u117 117),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,(R u98 Z2163 98),Z3447⟩,⟨(R u1 Z417 1),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u63 Z2390 63),(R Z3931 u112 112)⟩,⟨Z630,(R u34 (R u1 Z1666 1) 34),Z2756,(R Z4007 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z3081,Z4078⟩⟩,⟨⟨(R u65 Z239 65),Z1216,(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨Z497,Z1457,(R Z2539 u117 117),Z3948⟩,⟨Z710,(R u98 Z1740 98),Z2859,(R Z4025 u112 112)⟩,⟨Z935,(R u119 Z1987 119),(R u63 Z3137 63),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1021 u92 92),(R Z2058 u112 112),(R u63 Z3239 63)⟩,⟨Z318,Z1264,(R Z2270 u112 112),Z3895⟩,⟨Z547,Z1540,Z2630,(R Z3969 u79 79)⟩,⟨Z782,(R u98 Z1826 98),Z2966,Z4047⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4147,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1119 82),(R u34 Z2122 34),Z3317⟩,⟨Z389,(R u82 Z1332 82),Z2343,Z3916⟩,⟨Z596,(R u63 Z1572 63),Z2691,Z3987⟩,⟨Z817,(R u109 Z1880 109),(R u63 Z3019 63),(R Z4064 u93 93)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4163,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1189,(R Z2191 u171 171),Z3493⟩,⟨(R u65 Z440 65),(R (R Z1393 u95 95) u123 123),(R u63 Z2402 63),(R Z3935 u117 117)⟩,⟨(R u109 Z653 109),(R u98 (R u65 Z1692 65) 98),Z2794,Z4011⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),(R Z3094 u188 188),Z4082⟩⟩,⟨⟨Z276,Z1223,Z2229,Z3670⟩,⟨(R Z510 u66 66),(R Z1471 u157 157),(R u34 (R u18 Z2560 18) 34),Z3953⟩,⟨Z718,Z1751,(R u119 Z2888 119),(R Z4029 u117 117)⟩,⟨Z951,Z2011,(R Z3199 u190 190),(R Z4105 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4135 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1039,(R Z2063 u112 112),(R u63 Z3246 63)⟩,⟨Z333,(R Z1283 u93 93),(R u109 Z2309 109),Z3900⟩,⟨(R Z559 u79 79),Z1546,(R u119 Z2639 119),(R Z3974 u79 79)⟩,⟨Z786,(R u98 Z1836 98),Z2991,(R Z4051 u93 93)⟩⟩,⟨⟨⟨Z139,Z4151,Z139,Z139⟩,Z1129,(R u98 Z2145 98),Z3325⟩,⟨Z399,Z1343,(R u109 Z2362 109),Z3921⟩,⟨Z613,(R Z1630 u160 160),Z2696,Z3994⟩,⟨(R (R Z828 u79 79) u112 112),Z1905,(R u63 Z3029 63),(R Z4070 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4167,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1197,Z2198,Z3553⟩,⟨(R u65 Z447 65),Z1406,(R Z2459 u176 176),Z3939⟩,⟨Z681,(R u34 (R Z1729 u2 2) 34),(R Z2804 u117 117),Z4016⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4090⟩⟩,⟨⟨Z288,Z1227,Z2236,Z3742⟩,⟨Z518,Z1502,(R u98 (R u82 Z2586 82) 98),Z3957⟩,⟨Z722,Z1779,(R Z2911 u128 128),Z4033⟩,⟨Z963,Z2020,Z3222,(R Z4109 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4115 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),Z2029,(R (R Z3227 u125 125) u128 128)⟩,⟨Z300,Z1236,Z2252,Z3823⟩,⟨Z529,Z1510,(R (R Z2619 u55 55) u179 179),(R Z3962 u79 79)⟩,⟨(R Z749 u143 143),Z1794,Z2947,Z4039⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4140 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),(R u109 Z2096 109),(R u63 Z3268 63)⟩,⟨(R Z351 u79 79),(R u18 Z1299 18),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3906⟩,⟨Z565,(R u63 Z1560 63),Z2654,(R Z3979 u79 79)⟩,⟨Z793,(R u98 Z1841 98),Z2998,(R Z4057 u93 93)⟩⟩,⟨⟨⟨Z176,Z4156,Z176,Z176⟩,(R (R Z1155 u55 55) u151 151),(R u98 Z2157 98),Z3357⟩,⟨Z404,(R Z1366 u155 155),Z2375,Z3927⟩,⟨Z618,(R (R Z1656 u95 95) u128 128),(R (R Z2726 u55 55) u181 181),Z4002⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1917 34),(R u63 Z3037 63),Z4075⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R Z2218 u111 111),Z3633⟩,⟨Z459,Z1418,Z2512,Z3944⟩,⟨Z701,(R u98 Z1736 98),(R u127 (R u119 Z2850 119) 127),Z4021⟩,⟨Z922,(R (R Z1983 u55 55) u167 167),(R u63 Z3126 63),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4119 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1008 82),Z2044,(R u63 Z3235 63)⟩,⟨Z310,Z1248,Z2259,Z3854⟩,⟨Z541,Z1525,Z2624,(R Z3966 u79 79)⟩,⟨Z779,(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z4044⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4144 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),(R u109 Z2109 109),(R u63 Z3272 63)⟩,⟨(R Z378 u136 136),(R u82 Z1322 82),Z2329,(R Z3913 u117 117)⟩,⟨Z592,(R u63 Z1568 63),Z2682,Z3984⟩,⟨Z797,Z1868,Z3015,(R Z4061 u93 93)⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4160 u117 117),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1184,Z2170,Z3488⟩,⟨(R u1 Z423 1),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u63 Z2392 63),Z3932⟩,⟨Z632,(R u34 (R u1 Z1668 1) 34),Z2757,(R Z4008 u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3083,Z4079⟩⟩,⟨⟨Z244,Z1217,Z2223,Z3644⟩,⟨Z498,(R Z1468 u157 157),Z2541,Z3949⟩,⟨Z713,(R u98 Z1742 98),Z2871,Z4026⟩,⟨Z936,(R u119 Z1990 119),(R u63 Z3139 63),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R Z2059 u112 112),(R u63 Z3240 63)⟩,⟨Z320,Z1265,(R Z2271 u112 112),Z3896⟩,⟨Z548,Z1541,(R u119 Z2632 119),(R Z3970 u79 79)⟩,⟨Z783,(R u98 Z1827 98),Z2971,Z4048⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4148,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1120 82),(R u34 Z2131 34),Z3318⟩,⟨Z391,(R u82 Z1334 82),Z2345,Z3917⟩,⟨Z598,(R u63 Z1573 63),Z2692,Z3988⟩,⟨Z820,(R u109 Z1887 109),(R u63 Z3023 63),Z4066⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4164,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1190,(R Z2193 u171 171),Z3495⟩,⟨(R u65 Z441 65),Z1400,(R Z2456 u176 176),Z3936⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 (R u65 Z1694 65) 98),Z2795,Z4012⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),(R Z3096 u188 188),(R Z4085 u112 112)⟩⟩,⟨⟨Z277,Z1224,Z2230,Z3706⟩,⟨Z512,(R Z1473 u157 157),(R u34 (R u18 Z2561 18) 34),Z3954⟩,⟨Z719,Z1763,(R u119 Z2889 119),Z4030⟩,⟨Z952,Z2013,(R Z3200 u190 190),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4136 u112 112) u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1052,Z2064,(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z342,(R Z1286 u93 93),(R u109 Z2311 109),Z3901⟩,⟨(R Z560 u79 79),(R Z1547 u93 93),(R Z2644 u123 123),(R Z3975 u79 79)⟩,⟨Z787,(R u98 Z1837 98),Z2992,(R Z4052 u93 93)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4152,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1130,(R u98 Z2148 98),Z3327⟩,⟨Z400,Z1350,(R u109 Z2363 109),Z3922⟩,⟨(R Z614 u92 92),(R Z1631 u160 160),Z2697,Z3995⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),(R u63 Z3030 63),Z4071⟩⟩,⟨⟨(R u65 Z221 65),Z1200,Z2200,Z3582⟩,⟨(R u65 Z449 65),Z1407,(R Z2460 u176 176),(R Z3940 u79 79)⟩,⟨(R Z694 u142 142),(R u98 Z1730 98),(R u127 (R u119 Z2837 119) 127),Z4017⟩,⟨(R u82 Z912 82),Z1955,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4092⟩⟩,⟨⟨Z289,Z1228,Z2240,Z3756⟩,⟨Z519,Z1503,(R u98 (R u82 Z2587 82) 98),Z3958⟩,⟨Z723,Z1780,Z2912,(R Z4034 u93 93)⟩,⟨Z966,Z2021,Z3223,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),Z2031,(R Z3229 u128 128)⟩,⟨Z305,Z1242,Z2253,Z3848⟩,⟨Z530,Z1513,(R (R Z2620 u55 55) u179 179),(R Z3963 u79 79)⟩,⟨(R Z750 u143 143),Z1795,Z2948,(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4141,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1103 82),(R u109 Z2102 109),(R u63 Z3269 63)⟩,⟨(R Z352 u79 79),(R u18 Z1303 18),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3907⟩,⟨Z574,(R u63 Z1562 63),Z2673,(R Z3980 u79 79)⟩,⟨Z794,Z1850,Z3003,(R Z4058 u93 93)⟩⟩,⟨⟨⟨Z184,Z4157,Z184,Z184⟩,(R u119 Z1162 119),(R u98 Z2158 98),Z3375⟩,⟨Z405,(R Z1367 u155 155),(R Z2381 u112 112),Z3928⟩,⟨Z620,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2753,Z4005⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1918 34),Z3042,Z4076⟩⟩,⟨⟨(R u65 Z237 65),Z1213,(R (R Z2219 u111 111) u123 123),Z3637⟩,⟨Z463,Z1455,(R Z2537 u117 117),(R Z3945 u93 93)⟩,⟨Z703,(R u98 Z1737 98),(R u127 (R u119 Z2852 119) 127),Z4022⟩,⟨Z924,(R (R Z1984 u55 55) u167 167),(R u63 Z3128 63),Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1009 82),Z2053,(R u63 Z3236 63)⟩,⟨Z314,Z1254,Z2265,Z3866⟩,⟨Z542,Z1538,(R u119 Z2626 119),(R Z3967 u79 79)⟩,⟨Z780,(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4145,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1114 82),Z2114,(R u63 Z3273 63)⟩,⟨Z382,(R u82 Z1323 82),Z2341,Z3914⟩,⟨Z593,(R u63 Z1569 63),Z2683,(R Z3985 u93 93)⟩,⟨Z814,(R Z1874 u45 45),Z3016,(R Z4062 u93 93)⟩⟩,⟨⟨⟨Z194,(R Z4161 u117 117),Z194,Z194⟩,Z1186,Z2179,Z3489⟩,⟨(R u1 Z424 1),(R (R Z1391 u92 92) u123 123),(R u63 Z2399 63),Z3933⟩,⟨(R Z640 u45 45),(R u34 (R u1 Z1669 1) 34),Z2779,Z4009⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),(R Z3092 u188 188),Z4080⟩⟩,⟨⟨(R Z272 u2 2),Z1218,Z2224,Z3651⟩,⟨(R Z507 u66 66),(R Z1469 u157 157),(R u34 (R u18 Z2551 18) 34),Z3950⟩,⟨Z714,(R u98 (R Z1745 u66 66) 98),Z2875,Z4027⟩,⟨Z941,(R u119 Z1996 119),Z3177,Z4102⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4133 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1027,(R Z2061 u112 112),(R u63 Z3242 63)⟩,⟨Z329,Z1277,(R Z2275 u112 112),(R Z3897 u79 79)⟩,⟨Z554,Z1542,(R u119 Z2633 119),(R (R Z3972 u79 79) u112 112)⟩,⟨Z784,(R u98 Z1828 98),Z2972,Z4049⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4149,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1121 82),(R u34 Z2132 34),Z3319⟩,⟨Z393,(R Z1337 u92 92),(R Z2354 u45 45),Z3918⟩,⟨Z600,Z1606,Z2693,Z3992⟩,⟨(R (R Z825 u79 79) u112 112),(R u109 Z1893 109),(R u63 Z3024 63),Z4067⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4165,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,(R Z2195 u171 171),Z3496⟩,⟨(R u65 Z443 65),Z1401,(R Z2457 u176 176),Z3937⟩,⟨Z671,(R u98 (R u65 Z1695 65) 98),Z2799,Z4013⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z3111,(R Z4086 u112 112)⟩⟩,⟨⟨Z282,Z1225,Z2233,Z3725⟩,⟨Z513,Z1500,(R u98 (R u82 Z2577 82) 98),Z3955⟩,⟨Z720,Z1768,(R u119 Z2892 119),Z4031⟩,⟨Z960,Z2016,(R Z3201 u190 190),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4137 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1071 u93 93) u117 117),(R Z2089 u45 45),(R u63 Z3265 63)⟩,⟨(R Z347 u79 79),(R Z1287 u93 93),(R u109 Z2320 109),(R Z3902 u93 93)⟩,⟨(R Z561 u79 79),(R Z1548 u93 93),Z2647,(R (R Z3976 u79 79) u117 117)⟩,⟨Z790,(R u98 Z1838 98),Z2994,(R Z4053 u93 93)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4153 u117 117),(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1151 u55 55) u151 151),(R u98 Z2151 98),Z3328⟩,⟨Z401,Z1356,(R u109 Z2364 109),Z3923⟩,⟨(R Z615 u92 92),(R (R Z1653 u92 92) u95 95),Z2719,Z3996⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),(R u63 Z3031 63),Z4072⟩⟩,⟨⟨(R u65 Z225 65),Z1202,Z2205,Z3602⟩,⟨(R u65 Z450 65),Z1411,(R Z2461 u176 176),Z3941⟩,⟨(R Z695 u142 142),(R u98 Z1731 98),(R u127 (R u119 Z2840 119) 127),(R Z4018 u93 93)⟩,⟨(R u82 Z914 82),Z1958,(R (R Z3121 u92 92) u123 123),(R Z4093 u117 117)⟩⟩,⟨⟨Z293,Z1230,Z2241,Z3765⟩,⟨Z522,Z1504,Z2594,Z3959⟩,⟨Z735,Z1789,(R Z2933 u185 185),Z4035⟩,⟨Z969,Z2025,(R (R Z3224 u125 125) u128 128),Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z999 82),Z2041,(R u63 Z3232 63)⟩,⟨Z308,Z1245,Z2257,Z3849⟩,⟨Z531,Z1515,(R u119 Z2621 119),(R Z3964 u79 79)⟩,⟨Z777,Z1796,(R (R Z2959 u123 123) u125 125),Z4042⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4142,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1107 82),(R u109 Z2103 109),(R u63 Z3270 63)⟩,⟨Z353,(R u18 Z1306 18),(R (R u109 Z2327 109) u125 125),(R Z3909 u112 112)⟩,⟨Z575,(R u63 Z1563 63),Z2678,Z3982⟩,⟨Z795,Z1852,Z3004,(R Z4059 u93 93)⟩⟩,⟨⟨⟨Z185,(R Z4158 u117 117),Z185,Z185⟩,(R Z1176 u95 95),(R u98 Z2160 98),Z3422⟩,⟨(R u1 Z411 1),Z1381,(R u63 Z2388 63),Z3929⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),Z2755,Z4006⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),Z3071,Z4077⟩⟩,⟨⟨(R u65 Z238 65),Z1214,(R (R Z2221 u111 111) u123 123),Z3639⟩,⟨Z486,Z1456,Z2538,Z3946⟩,⟨Z707,(R u98 Z1739 98),(R u119 (R Z2855 u117 117) 119),Z4023⟩,⟨Z934,Z1985,(R u63 Z3135 63),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4121,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1012 82),Z2056,(R u63 Z3237 63)⟩,⟨Z317,Z1259,Z2269,Z3868⟩,⟨Z546,Z1539,(R u119 Z2627 119),(R Z3968 u79 79)⟩,⟨Z781,(R u34 Z1814 34),Z2965,Z4046⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),(R u34 Z2119 34),(R u63 Z3274 63)⟩,⟨Z387,(R u82 Z1331 82),Z2342,Z3915⟩,⟨Z595,(R u63 Z1571 63),Z2690,(R Z3986 u93 93)⟩,⟨Z815,(R Z1877 u45 45),Z3017,(R Z4063 u93 93)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4162,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1187,Z2180,Z3491⟩,⟨(R u65 Z434 65),(R (R (R Z1392 u92 92) u95 95) u123 123),(R u63 Z2401 63),Z3934⟩,⟨(R u109 Z651 109),(R u98 (R u65 Z1689 65) 98),Z2793,Z4010⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),(R Z3093 u188 188),Z4081⟩⟩,⟨⟨Z275,Z1222,Z2228,Z3665⟩,⟨(R Z509 u66 66),(R Z1470 u157 157),(R u34 (R u18 Z2557 18) 34),(R Z3952 u112 112)⟩,⟨Z717,Z1746,(R u119 Z2886 119),Z4028⟩,⟨Z948,(R Z2006 u111 111),(R Z3198 u190 190),Z4103⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4134 u112 112),Z88,Z88⟩,Z1038,(R Z2062 u112 112),(R u63 Z3243 63)⟩,⟨Z330,(R Z1282 u93 93),(R u109 Z2307 109),Z3899⟩,⟨Z558,Z1545,Z2636,(R Z3973 u79 79)⟩,⟨Z785,(R u98 Z1829 98),Z2989,(R Z4050 u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1126,(R u34 Z2134 34),Z3321⟩,⟨Z395,Z1341,(R u109 Z2361 109),(R Z3919 u79 79)⟩,⟨(R Z612 u92 92),(R Z1629 u160 160),Z2695,Z3993⟩,⟨(R (R Z826 u79 79) u112 112),(R Z1901 u117 117),(R u63 Z3025 63),Z4068⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4166,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R Z2196 u171 171),Z3506⟩,⟨(R u65 Z446 65),Z1404,(R Z2458 u176 176),Z3938⟩,⟨Z680,(R u34 Z1715 34),(R Z2802 u117 117),Z4014⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),(R (R Z3118 u123 123) u128 128),Z4088⟩⟩,⟨⟨Z287,Z1226,Z2235,Z3729⟩,⟨Z517,Z1501,(R u98 (R u82 Z2583 82) 98),(R Z3956 u117 117)⟩,⟨Z721,Z1777,Z2897,Z4032⟩,⟨Z961,Z2019,Z3221,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4138 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1074 u93 93) u117 117),(R u109 Z2091 109),(R u63 Z3266 63)⟩,⟨(R Z348 u79 79),(R u18 Z1290 18),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3903⟩,⟨(R Z563 u79 79),(R Z1551 u93 93),Z2652,(R Z3977 u79 79)⟩,⟨Z791,(R u98 Z1839 98),Z2995,(R Z4054 u93 93)⟩⟩,⟨⟨⟨Z172,Z4154,Z172,Z172⟩,(R (R Z1153 u55 55) u151 151),(R u98 Z2152 98),Z3352⟩,⟨Z402,(R Z1363 u155 155),(R u109 Z2365 109),(R Z3924 u93 93)⟩,⟨(R Z616 u92 92),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z2721 u55 55) u181 181),(R Z3999 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),(R u63 Z3035 63),Z4073⟩⟩,⟨⟨(R u65 Z227 65),Z1210,Z2211,Z3613⟩,⟨(R u65 Z452 65),Z1412,Z2488,Z3942⟩,⟨Z698,(R u98 Z1732 98),(R u127 (R u119 Z2841 119) 127),Z4019⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1979 u55 55) u167 167),(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z4094 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1231,Z2242,Z3800⟩,⟨Z524,Z1507,(R (R Z2615 u55 55) u179 179),Z3960⟩,⟨(R Z747 u143 143),Z1790,(R Z2934 u185 185),Z4037⟩,⟨(R u18 Z972 18),Z2026,(R (R Z3225 u125 125) u128 128),Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
