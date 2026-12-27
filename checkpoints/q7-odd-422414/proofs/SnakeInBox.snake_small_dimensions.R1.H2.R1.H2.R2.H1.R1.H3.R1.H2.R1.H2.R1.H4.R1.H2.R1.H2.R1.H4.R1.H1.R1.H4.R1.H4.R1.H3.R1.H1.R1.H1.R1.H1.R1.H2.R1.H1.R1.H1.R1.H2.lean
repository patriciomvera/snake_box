import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 133603213598867) (lf 1843297) (lf 1597603)) (node (lf 792713258540826760) (lf 106115557138589) (lf 7449960551) (lf 126456722931776)) (node (lf 121506572230805) (lf 58829979623499) (lf 136905641238745) (lf 16241279082)) (node (lf 32438747488267) (lf 14295916693) (lf 3342661) (lf 32438747488267))) (node (node (lf 11208351879) (lf 4353710854812276670486) (lf 1089996469384528034) (lf 11677491246)) (node (lf 46731190542357) (lf 106115557171377) (lf 4722875450107657584688) (lf 1597546)) (node (lf 18143888220177) (lf 14027415751) (lf 8255266875) (lf 18143888220177)) (node (lf 8707709976289488486540) (lf 972895731106496662) (lf 15369109520) (lf 8707709976289488486540))) (node (node (lf 11476885643) (lf 864792845361676440) (lf 1071984270166769830) (lf 1597494)) (node (lf 118207768879239) (lf 1646787) (lf 134706483585203) (lf 136353804124246)) (node (lf 10773348927599370633250) (lf 62128917192721) (lf 1007711) (lf 10773348927599370633250)) (node (lf 1071952929991475342) (lf 123709622509721) (lf 10201284632) (lf 1071952929991475342))) (node (node (lf 9731956871) (lf 1126003273486450858) (lf 9150666052578913616040) (lf 12482986042)) (node (lf 972878684850667656) (lf 15503909063) (lf 8121147507) (lf 15033401440)) (node (lf 127005338427527) (lf 132506252353681) (lf 8658034785) (lf 127005338427527)) (node (lf 106114751766673) (lf 4501428942933745877018) (lf 10469720092) (lf 106114751766673)))) (node (node (node (lf 1597575) (lf 12416622771) (lf 4722803383716452892704) (lf 15033720928)) (node (lf 936845489248239752) (lf 851282596235411612) (lf 1974511) (lf 136352327729216)) (node (lf 846763051944411276) (lf 1679437) (lf 136905574121656) (lf 136355548954736)) (node (lf 96218878664843) (lf 16443482325) (lf 3187075) (lf 96218878664843))) (node (node (lf 13356032135) (lf 35737953558553) (lf 1941733) (lf 123156980039726)) (node (lf 99516339658901) (lf 12953551024) (lf 1085498367919587536) (lf 16643981379)) (node (lf 53328528777233) (lf 14027382927) (lf 4722929499901061333084) (lf 53328528777233)) (node (lf 4058562945784431820814) (lf 1777753) (lf 133050571571216) (lf 4058562945784431820814))) (node (node (lf 24740957921293) (lf 1116998273120665752) (lf 66528037642313) (lf 827446)) (node (lf 1253401) (lf 1745097) (lf 1126034063570387122) (lf 15435874394)) (node (lf 1417385) (lf 15101206729) (lf 974911) (lf 1417385)) (node (lf 62125695688721) (lf 136904298930389) (lf 10201415704) (lf 62125695688721))) (node (node (lf 11745222795) (lf 1548349) (lf 4501501009324950700074) (lf 126456320278586)) (node (lf 50031738707987) (lf 8486466154191170060422) (lf 7986896999) (lf 16108003440)) (node (lf 1384489) (lf 50033618214931) (lf 8657838145) (lf 1384489)) (node (lf 132504104607913) (lf 68725987057755) (lf 10469851164) (lf 132504104607913)))) (node (node (node (lf 1335443) (lf 12416622741) (lf 15101296848) (lf 16107462768)) (node (lf 12013707411) (lf 4228341815) (lf 1958063) (lf 737347)) (node (lf 990895282651824268) (lf 15906480331) (lf 8389615731) (lf 16644014200)) (node (lf 11879686315) (lf 4353854988144777773078) (lf 95667175669776) (lf 11879686315))) (node (node (lf 92919001391241) (lf 66524279021593) (lf 4353927054535982366758) (lf 11677810734)) (node (lf 1237015) (lf 614467) (lf 1085497268139327664) (lf 14362034262)) (node (lf 53330676293657) (lf 16040681615) (lf 4612235521360850026556) (lf 53330676293657)) (node (lf 131403519221931) (lf 53332287348761) (lf 10939990040) (lf 131403519221931))) (node (node (lf 95118293082253) (lf 4501284810151336165402) (lf 132506789404841) (lf 16107044918)) (node (lf 101715094462601) (lf 1876181) (lf 68727597867123) (lf 16643981402)) (node (lf 1876141) (lf 15101206673) (lf 4722915986902753198142) (lf 1876141)) (node (lf 97318524526737) (lf 123709622395033) (lf 10201563160) (lf 97318524526737))) (node (node (lf 1171591) (lf 68723570860077) (lf 68726792478765) (lf 136351925076026)) (node (lf 102814874558611) (lf 13490512009) (lf 7986798647) (lf 1015909)) (node (lf 12416589993) (lf 963886882651390098) (lf 3326211) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 123709890928797) (lf 10469998620) (lf 8855234388183685070992)))) (node (node (node (lf 9597689991) (lf 9002857885867424759956) (lf 63229100089443) (lf 1335420)) (node (lf 12013756563) (lf 4722659250934311747632) (lf 62129856716849) (lf 1876163)) (node (lf 1261718) (lf 14027432077) (lf 8255332459) (lf 1261718)) (node (lf 11879686285) (lf 119311441748119) (lf 13087408144) (lf 11879686285))) (node (node (lf 10403029131) (lf 106115288604825) (lf 127008828350631) (lf 11677958190)) (node (lf 10268893331) (lf 1663171) (lf 138005152948451) (lf 126458199326806)) (node (lf 1368227) (lf 130855844003982) (lf 1056863) (lf 1368227)) (node (lf 792729753094504590) (lf 136903762043093) (lf 105563317338136) (lf 792729753094504590))) (node (node (lf 1171471) (lf 138001394393243) (lf 136905372803241) (lf 105565599039546)) (node (lf 119309428007049) (lf 14430052551) (lf 136905641320629) (lf 15033253984)) (node (lf 30239724216359) (lf 132505178579089) (lf 8658067569) (lf 30239724216359)) (node (lf 132503030849705) (lf 8265118743802991411352) (lf 102265050841116) (lf 132503030849705))) (node (node (lf 44532435656719) (lf 106115557187757) (lf 1957999) (lf 117660629778496)) (node (lf 837755303000948874) (lf 15638143177) (lf 4722911483303528562776) (lf 133056342933606)) (node (lf 15637881001) (lf 1744981) (lf 3326245) (lf 15637881001)) (node (lf 63225878470707) (lf 121510263619740) (lf 1335350) (lf 63225878470707))))) (node (node (node (node (lf 1138823) (lf 837768498751226002) (lf 4722803383716721393744) (lf 14362001443)) (node (lf 936828446616682632) (lf 106115557073053) (lf 7449960495) (lf 12885770304)) (node (lf 103914386186381) (lf 58829979607051) (lf 136905641107641) (lf 16643981418)) (node (lf 58827831894059) (lf 14832836821) (lf 3318163) (lf 58827831894059))) (node (node (lf 13355835527) (lf 1515577) (lf 827491) (lf 13087653934)) (node (lf 86321931657363) (lf 106115490054320) (lf 132507192074449) (lf 16107044931)) (node (lf 35736342732825) (lf 16040730827) (lf 8255135803) (lf 35736342732825)) (node (lf 1433647) (lf 118761685926038) (lf 126453501706256) (lf 1433647))) (node (node (lf 13624369291) (lf 1116998273120764072) (lf 1071983720075411622) (lf 14362001462)) (node (lf 14429642899) (lf 1679555) (lf 138005018599635) (lf 14362312790)) (node (lf 1384611) (lf 15101206733) (lf 1007679) (lf 1384611)) (node (lf 1450033) (lf 136903762043081) (lf 123155503644696) (lf 1450033))) (node (node (lf 11745239183) (lf 1126003273486450842) (lf 61030211084363) (lf 123157785346106)) (node (lf 972878684850651272) (lf 14430036103) (lf 8121147495) (lf 15436914790)) (node (lf 783718705347707014) (lf 8855446076609772716176) (lf 8658034753) (lf 783718705347707014)) (node (lf 132504104607917) (lf 4501428942933745811482) (lf 123155772080156) (lf 132504104607917)))) (node (node (node (lf 1204363) (lf 12685058227) (lf 123709890961617) (lf 1876131)) (node (lf 1204243) (lf 4362592315) (lf 16175194287) (lf 12885917760)) (node (lf 990878240020267148) (lf 7315529805) (lf 136905573990584) (lf 16107143280)) (node (lf 102816082649227) (lf 14832803989) (lf 83572547584016) (lf 102816082649227))) (node (node (lf 13745036271623) (lf 66524816023607) (lf 2007269) (lf 11677769774)) (node (lf 117108525703317) (lf 12953518256) (lf 1085498367919587504) (lf 16644595832)) (node (lf 53330676293661) (lf 16040730767) (lf 4722929499901061333052) (lf 53330676293661)) (node (lf 4058562945234340462606) (lf 53332287348821) (lf 136349106503696) (lf 4058562945234340462606))) (node (node (lf 86321394720907) (lf 1531963) (lf 66528037642281) (lf 1876022)) (node (lf 3246879176145877778452) (lf 1876169) (lf 1099011914909499570) (lf 868442)) (node (lf 1482921) (lf 16174948553) (lf 909407) (lf 1482921)) (node (lf 62125695672337) (lf 123709622493337) (lf 131951596797976) (lf 62125695672337))) (node (node (lf 1171595) (lf 35738222026781) (lf 4501501008774590709802) (lf 12483117114)) (node (lf 10537361555) (lf 14027399367) (lf 7986896983) (lf 16242221170)) (node (lf 11879653543) (lf 133605092925651) (lf 3162371) (lf 11879653543)) (node (lf 132503030800529) (lf 53332555816989) (lf 131951865233436) (lf 132503030800529)))) (node (node (node (lf 1597587) (lf 16443187381) (lf 15101264080) (lf 16241680498)) (node (lf 10403111059) (lf 4228341807) (lf 1974385) (lf 1597530)) (node (lf 10403111055) (lf 13758980237) (lf 8389615723) (lf 10403111055)) (node (lf 12684992683) (lf 4353854988144777674774) (lf 9664118800) (lf 12684992683))) (node (node (lf 900812294115631238) (lf 106115288703129) (lf 128108608643271) (lf 131953073193006)) (node (lf 47830433718291) (lf 680003) (lf 1990771) (lf 123159664394326)) (node (lf 53330676293649) (lf 16040648847) (lf 1056891) (lf 53330676293649)) (node (lf 97318524477583) (lf 66526426882073) (lf 95667712540696) (lf 97318524477583))) (node (node (lf 112711552868493) (lf 103916399648923) (lf 136904835915977) (lf 16241279030)) (node (lf 119307280507017) (lf 1026937276964864194) (lf 68727597867093) (lf 1015898)) (node (lf 1876149) (lf 16174948497) (lf 2056431) (lf 1876149)) (node (lf 132503030849709) (lf 136904298930329) (lf 10940022812) (lf 132503030849709))) (node (node (lf 11745222791) (lf 68723570860061) (lf 132507057627309) (lf 12483264570)) (node (lf 102814874558603) (lf 14564335817) (lf 7986667575) (lf 1876092)) (node (lf 11879653513) (lf 8929188018558074372242) (lf 3350935) (lf 11879653513)) (node (lf 8855301943827363070096) (lf 123709890863261) (lf 11677319203) (lf 8855301943827363070096)))) (node (node (node (lf 10134560903) (lf 65424633258023) (lf 106993846205060452603936802) (lf 11677384750)) (node (lf 14161240211) (lf 4722659250934311747616) (lf 4722875450107926216784) (lf 15435874371)) (node (lf 1261710) (lf 15906611405) (lf 8255332443) (lf 1261710)) (node (lf 15906250925) (lf 119311441649815) (lf 117657408552976) (lf 15906250925))) (node (node (lf 10403045515) (lf 136902151184553) (lf 1071984270166999238) (lf 12482723894)) (node (lf 118207768879251) (lf 1728707) (lf 138005152948435) (lf 14362165334)) (node (lf 1400995) (lf 130855843971214) (lf 1056831) (lf 1400995)) (node (lf 1071953480082866342) (lf 119311441764505) (lf 10201096216) (lf 1071953480082866342))) (node (node (lf 9731956875) (lf 138001260109979) (lf 9150666052579048063144) (lf 12482797626)) (node (lf 828746454143238280) (lf 15503794375) (lf 134706483601589) (lf 131956428636256)) (node (lf 30239724199943) (lf 132506252353737) (lf 8658067553) (lf 30239724199943)) (node (lf 106114751783057) (lf 9150562459341049888920) (lf 105563585773596) (lf 106114751783057))) (node (node (lf 97316511015049) (lf 106115557187741) (lf 7584211051) (lf 12885639232)) (node (lf 3394471143134332141580) (lf 14564270217) (lf 4722911483303528562744) (lf 136354877866086)) (node (lf 15637749897) (lf 14564368595) (lf 3350935) (lf 15637749897)) (node (lf 63225610002451) (lf 6510338139) (lf 12482723875) (lf 63225610002451))))) (node (node (node (node (lf 1204359) (lf 1089973376486105250) (lf 4722803383716721393696) (lf 14362632278)) (node (lf 936845489248256140) (lf 864795044787683484) (lf 7449927727) (lf 131954281152576)) (node (lf 121508719730843) (lf 13758980235) (lf 136904835801273) (lf 1015914)) (node (lf 58827026554891) (lf 16443449557) (lf 3162467) (lf 58827026554891))) (node (node (lf 11208417415) (lf 35737953558581) (lf 1876195) (lf 117659421818926)) (node (lf 99516071190675) (lf 106115490054320) (lf 132507057856721) (lf 16107724912)) (node (lf 53328528777241) (lf 14027415695) (lf 16846315707) (lf 53328528777241)) (node (lf 4058562945784431853606) (lf 118761685827734) (lf 9664544784) (lf 4058562945784431853606))) (node (node (lf 13624500363) (lf 1116998273120764056) (lf 1908841) (lf 737334)) (node (lf 14429642887) (lf 1745091) (lf 1126034063570518226) (lf 15033172058)) (node (lf 1417379) (lf 16174948557) (lf 974959) (lf 1417379)) (node (lf 35737416622097) (lf 119311441666201) (lf 15369175064) (lf 35737416622097))) (node (node (lf 1187983) (lf 1126003273486385306) (lf 59930564976683) (lf 12483076154)) (node (lf 1269787) (lf 15503777927) (lf 8121147479) (lf 1876074)) (node (lf 1035920284480454790) (lf 1728595) (lf 8657969249) (lf 1035920284480454790)) (node (lf 132503030833297) (lf 4501428942383386017818) (lf 15369207836) (lf 132503030833297)))) (node (node (node (lf 1335435) (lf 16443154611) (lf 123709823844560) (lf 15436374118)) (node (lf 10134659219) (lf 4362592311) (lf 1958119) (lf 14362001475)) (node (lf 990895282651873428) (lf 14027432139) (lf 136904768684216) (lf 136355683172466)) (node (lf 783720904639398026) (lf 1761367) (lf 85771570872336) (lf 783720904639398026))) (node (node (lf 40133852274697) (lf 66524279136281) (lf 1892455) (lf 15369355310)) (node (lf 954862087250813074) (lf 1597507) (lf 1085498367919390896) (lf 1015875)) (node (lf 35736342700049) (lf 16040681671) (lf 4722929499901061201980) (lf 35736342700049)) (node (lf 97318524510375) (lf 53332287348809) (lf 9664692240) (lf 97318524510375))) (node (node (lf 112709673787531) (lf 4501284810151336230954) (lf 136905372803303) (lf 15435874358)) (node (lf 3246879176145877778440) (lf 1745101) (lf 1126033512673722546) (lf 16107044954)) (node (lf 1876137) (lf 14027399313) (lf 909375) (lf 1876137)) (node (lf 62126769446929) (lf 136903762026649) (lf 133051108442136) (lf 62126769446929))) (node (node (lf 11745222795) (lf 68723839311931) (lf 1941613) (lf 131953878499386)) (node (lf 10537361547) (lf 14564270279) (lf 7986896951) (lf 16643981413)) (node (lf 12416524455) (lf 118211795902611) (lf 3187075) (lf 12416524455)) (node (lf 132504104607889) (lf 68725718605853) (lf 133051376877596) (lf 132504104607889)))) (node (node (node (lf 873787397950750854) (lf 12685058197) (lf 123709823844560) (lf 16643981347)) (node (lf 12013723795) (lf 4228309039) (lf 62129856946257) (lf 15033172035)) (node (lf 10335993998) (lf 14832771277) (lf 8389615707) (lf 10335993998)) (node (lf 15906218155) (lf 4353854987594686316566) (lf 102264245534736) (lf 15906218155))) (node (node (lf 900812294652502150) (lf 136902151184565) (lf 128108608643239) (lf 133052584837166)) (node (lf 47830433718279) (lf 811075) (lf 4501537042520553046098) (lf 14362124374)) (node (lf 352291) (lf 130855844004038) (lf 1056887) (lf 352291)) (node (lf 96218744414351) (lf 66526963769369) (lf 10200989720) (lf 96218744414351))) (node (node (lf 918828891648401546) (lf 103916399583387) (lf 136904835915945) (lf 16643981366)) (node (lf 101715094446217) (lf 1630279) (lf 68727597867061) (lf 15369764960)) (node (lf 1026919682631073954) (lf 132506252353741) (lf 2048238) (lf 1026919682631073954)) (node (lf 106114751783081) (lf 136903761928345) (lf 95667980976156) (lf 106114751783081))) (node (node (lf 1433743) (lf 68723839311901) (lf 131957302001836) (lf 12885450816)) (node (lf 12550627475) (lf 15638077641) (lf 2039929) (lf 15435907174)) (node (lf 15637815465) (lf 1089987672217763986) (lf 3178789) (lf 15637815465)) (node (lf 1466419) (lf 123160135106716) (lf 11678277678) (lf 1466419)))) (node (node (node (lf 13355786375) (lf 4353710855362368126998) (lf 106994141352965631956762658) (lf 102266258800686)) (node (lf 14161436819) (lf 4722659250934311682080) (lf 4722875450107926216752) (lf 15436636262)) (node (lf 1228942) (lf 14832738445) (lf 8255332411) (lf 1228942)) (node (lf 12684992653) (lf 118211661586583) (lf 9664413712) (lf 12684992653))) (node (node (lf 11476787339) (lf 136902151184537) (lf 1071984270166999206) (lf 12885426230)) (node (lf 10268893319) (lf 1859779) (lf 134706483716307) (lf 131955757547606)) (node (lf 1466531) (lf 130855441318030) (lf 1007735) (lf 1466531)) (node (lf 1071953480082866318) (lf 123709622509769) (lf 13087473688) (lf 1071953480082866318))) (node (node (lf 9731956875) (lf 138001260044443) (lf 8855486620552901755048) (lf 13087752250)) (node (lf 972861642219094152) (lf 13490512007) (lf 1103514964915290292) (lf 133055940280416)) (node (lf 56628540203047) (lf 123709085524113) (lf 8658067521) (lf 56628540203047)) (node (lf 132504104607919) (lf 9150593986187708924056) (lf 13087506460) (lf 132504104607919))) (node (node (lf 114908697059465) (lf 103916399665309) (lf 7584211047) (lf 123158187999296)) (node (lf 86322065875085) (lf 15638012041) (lf 4722911483303528431672) (lf 15436054630)) (node (lf 1400875) (lf 14832804051) (lf 3178821) (lf 1400875)) (node (lf 133603213615283) (lf 6510338135) (lf 12483584058) (lf 133603213615283))))) (node (node (node (node (lf 1335431) (lf 1089970077883973778) (lf 4722803383716721328160) (lf 1335386)) (node (lf 936845489248256136) (lf 864795044787617948) (lf 16175194343) (lf 133053792796736)) (node (lf 121508719730837) (lf 112163810721930) (lf 136905574121688) (lf 133057014022256)) (node (lf 102816082665643) (lf 14564368533) (lf 3309923) (lf 102816082665643))) (node (node (lf 13355901063) (lf 35737953558569) (lf 1908965) (lf 11677679662)) (node (lf 99516339626131) (lf 12953551032) (lf 132506789224625) (lf 16241942642)) (node (lf 35736342732817) (lf 16040730823) (lf 16846307514) (lf 35736342732817)) (node (lf 4058562945784431853582) (lf 118211594469526) (lf 131951059927056) (lf 4058562945784431853582))) (node (node (lf 15944059559947) (lf 1116994424494424216) (lf 66528037642343) (lf 15033172022)) (node (lf 963853893275631750) (lf 1679561) (lf 1126034063570518194) (lf 1876058)) (node (lf 1482915) (lf 14027432081) (lf 974943) (lf 1482915)) (node (lf 62126769446959) (lf 136903762043033) (lf 126454038577176) (lf 62126769446959))) (node (node (lf 11745239183) (lf 1126002723126591642) (lf 4501501009324950700106) (lf 15369453626)) (node (lf 50031738724379) (lf 127008023044231) (lf 8121147447) (lf 16107044965)) (node (lf 1035923583015338118) (lf 63228026216531) (lf 8657969217) (lf 1035923583015338118)) (node (lf 106114751733905) (lf 1810525) (lf 126454307012636) (lf 106114751733905)))) (node (node (node (lf 1597579) (lf 12685090997) (lf 15101296856) (lf 1335402)) (node (lf 10403094675) (lf 4362592303) (lf 16040911023) (lf 14362894422)) (node (lf 990895282651873420) (lf 14832738507) (lf 2056315) (lf 16241361010)) (node (lf 837764100167843978) (lf 4353854988144777773126) (lf 10939924496) (lf 837764100167843978))) (node (node (lf 84122371432583) (lf 66524816023577) (lf 4353927054535982596166) (lf 126455514972206)) (node (lf 954862087519248530) (lf 581699) (lf 1085498367650955440) (lf 1597564)) (node (lf 53328528744465) (lf 13624729743) (lf 4722929499900524331068) (lf 53328528744465)) (node (lf 97318524510351) (lf 66526963769431) (lf 85772107743256) (lf 97318524510351))) (node (node (lf 112710479093899) (lf 4501284810151336230938) (lf 132506789404873) (lf 868406)) (node (lf 119307280507029) (lf 1876173) (lf 2007157) (lf 16241279066)) (node (lf 1482925) (lf 16175079633) (lf 778303) (lf 1482925)) (node (lf 106114751783085) (lf 136904298930377) (lf 136349643374616) (lf 106114751783085))) (node (node (lf 11745222791) (lf 68723570860085) (lf 68727060930667) (lf 133053390143546)) (node (lf 12550643867) (lf 15638012103) (lf 7986798679) (lf 16644874360)) (node (lf 15637749927) (lf 133605092909203) (lf 3293443) (lf 15637749927)) (node (lf 7084346957107568115856) (lf 68725987057693) (lf 136349911810076) (lf 7084346957107568115856)))) (node (node (node (lf 1105927) (lf 16443220149) (lf 1859683) (lf 16644333688)) (node (lf 14161207443) (lf 1581121) (lf 62129856946225) (lf 15033983072)) (node (lf 10335993998) (lf 15906513101) (lf 8389615675) (lf 10335993998)) (node (lf 12685025453) (lf 119311441748167) (lf 105562780467216) (lf 12685025453))) (node (node (lf 9597722763) (lf 136901614280857) (lf 128108608413863) (lf 136351119769646)) (node (lf 47832447000599) (lf 1630403) (lf 4501537042520553046066) (lf 15369683030)) (node (lf 811043) (lf 114362766901390) (lf 1056879) (lf 811043)) (node (lf 131403384971407) (lf 123709622509781) (lf 102264782405656) (lf 131403384971407))) (node (node (lf 918828892453707914) (lf 138001394393259) (lf 136905372803273) (lf 1015862)) (node (lf 119309428007061) (lf 56630687899719) (lf 136905641320661) (lf 126458870415456)) (node (lf 1368103) (lf 123709085556881) (lf 8658067577) (lf 1368103)) (node (lf 97318524493969) (lf 9150593986187843240136) (lf 10469425180) (lf 97318524493969))) (node (node (lf 1187857) (lf 106115557187765) (lf 130307430383788) (lf 13087801408)) (node (lf 12550627467) (lf 14027399305) (lf 66528440393785) (lf 131956831289446)) (node (lf 12416524425) (lf 1089988771729391762) (lf 3309861) (lf 12416524425)) (node (lf 63225610018867) (lf 123160135041180) (lf 442403) (lf 63225610018867)))) (node (node (node (lf 10134610055) (lf 4353710855362368028694) (lf 1035953273856082082) (lf 105564793733166)) (node (lf 15944596496403) (lf 4722659250934043246624) (lf 4722875450107926020144) (lf 868419)) (node (lf 10335993998) (lf 8707854109071898132620) (lf 8255266907) (lf 10335993998)) (node (lf 15906349229) (lf 118761685926086) (lf 123154966773776) (lf 15906349229))) (node (node (lf 13624270987) (lf 136901614182553) (lf 8781695141208057757862) (lf 548918)) (node (lf 14429659287) (lf 11953940565911115726914) (lf 134706483716275) (lf 133055269191766)) (node (lf 1859747) (lf 1712209) (lf 1007727) (lf 1859747)) (node (lf 1071953480082833550) (lf 136904298930391) (lf 117657945423896) (lf 1071953480082833550))) (node (node (lf 9731956871) (lf 846779546229620890) (lf 9150634525732254580904) (lf 117660227125306)) (node (lf 972878684850667668) (lf 127008023060679) (lf 1117027413064843444) (lf 136354475212896)) (node (lf 127005338443943) (lf 132505178546321) (lf 8658034801) (lf 127005338443943)) (node (lf 132503030849681) (lf 4501428942933745877066) (lf 117658213859356) (lf 132503030849681))) (node (node (lf 114910844559497) (lf 103916399599773) (lf 7584210991) (lf 15369502784)) (node (lf 103914386186389) (lf 1663051) (lf 4722911483302723125304) (lf 16107044970)) (node (lf 58827026571307) (lf 16443416787) (lf 3293509) (lf 58827026571307)) (node (lf 133602810945683) (lf 6376087639) (lf 12886237248) (lf 133602810945683))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c4e0e481cd0c3d 0x1c4c2c881c70b2d 0x1c5617982d28e27 0x1c5e19e82eb0671) (w 0x18ba38cc7130941 0x18ca38dc6f708fe 0x1c6e38d847d090a 0xa7a38ec1c5053d)) (q (w 0xf1416941cd839a 0x111c27184f88e3f 0xa3c146861a8e43 0x1c9629185508e47) (w 0x1182393c47d0aa1 0x7c19d472982de 0x1cb618687148e57 0xd34169472f8676))) (q (q (w 0x5740d24731868e 0x1cd60e3829e8e67 0x1cde36683eb0bd5 0x1ce61a0812f0811) (w 0x1cee28f85210cc1 0x1cf6145828d0c75 0x1cfe23d84810ded 0x1d061fd83fd0d61)) (q (w 0x1d0435983ff0d89 0x18dc27286248e83 0x139427986548e87 0x1b0427386428e8b) (w 0x1cbc19e47478e8a 0x138c273864c8e5f 0x195427886fa8e93 0x111c38c47498e92)))) (q (q (q (w 0x1d2e0c181a68e33 0x1d362cd82e10b45 0x1d3e177843708bd 0x154c1a283050669) (w 0x1d4e13682988ea3 0x6923aac21309bd 0x12aa3abc293038e 0x1d662a984af062e)) (q (w 0x1d6e17582f30749 0x155c3aec44709fd 0x824101475f89c6 0x1d8e1a784a88ec3) (w 0x5523b2c37b0e59 0xf4420947678466 0x1dae1a784128ed3 0x4623b6c0bf0239))) (q (q (w 0x1dc6312876f817e 0x1dce08c80bf0c85 0x523bac0750235 0x3723bbc68f0c0a) (w 0x186a3bcc3c1017e 0x1a400a477b80ea 0x1df630d86410bf2 0xaaa3bfc28b0539)) (q (w 0xd6c209478183d2 0x198428a86728f07 0x1e1e2ae86e08f0b 0x181e34986070029) (w 0x1b0a3c4c76f0e81 0x523c5c6d307fe 0x523c6c6190d5e 0x523c7c6770bfe))))) (q (q (q (q (w 0x52304c6090d2e 0x3b43c8c65d0bfa 0x65c144479381d6 0xcd23cac2a70556) (w 0x8e43b3479785c2 0x1c7e1dd871e8ecf 0x181a3ccc0750c4d 0x1ac304479b80d6)) (q (w 0x1e7e111821e8f3b 0x187a3d0c4910aa9 0xd0c16947a38922 0x19123d3c67f0f4b) (w 0x1b1a3d4c64307fe 0x523d5c6b707fe 0x1ebe16987ad8c16 0x1ec633c84f30c79))) (q (q (w 0x1ece32085f90029 0xaa23dac1890379 0x8ac36047b7839e 0x19523dcc6790c86) (w 0x1eee3238643075e 0x1b7a3dec3c70a15 0x1efe323867d0456 0x3dc3e0c06b0235)) (q (w 0x18e40e781548f87 0x1d9a3e2c6f30c32 0x18ec32585f904f2 0x1f2603a81bc8f8f) (w 0x1d9c14a81cf0c39 0x17f62fe86670c76 0x19042fc87c30029 0x1f2e288852c8ecf)))) (q (q (q (w 0x1f163e281d50c71 0x1f3635b860502a9 0x1866379861902a9 0x1f3e32b82950f89) (w 0x1f461e083d30e8d 0x15ce0a085730af1 0x187c2bcc0690235 0x18f43c7829501ee)) (q (w 0x2e408c47d38cb2 0x1f4c3ebc0f50fab 0x10ac26347d38cb2 0x1f5c00a47d9884a) (w 0x17e631d86410bf2 0x181a3edc06b0f1d 0x47a3eec0f701ea 0xaec1d347df80d2))) (q (q (w 0xa5430f47e1856e 0x1e3c14687b28fc7 0x523f2c0f701ea 0x47a3f3c0f701ea) (w 0x139c34447e980ea 0x139c36f47eb8c7a 0x77415247ed8c8e 0x15742ab86888fdf)) (q (w 0x1af422686b88fe3 0x156c2ab86de8fe7 0x1fde18784108feb 0x1d424883430672) (w 0x1fee0f182a88ff3 0x8541c58107015d 0x1ff615b82e8820f 0xcd415c830f05a5)))))) (q (q (q (q (q (w 0x148c36547ff8822 0x1ffa39dc73b0cd6 0x23408348018686 0x23c07f80ae9007) (w 0x9b413585f0900b 0xadc15e8442900f 0x17d431180149013 0x19e41ff867a9017)) (q (w 0xe2c08080ae901b 0x10ac2624101811e 0x62c0de480f884a 0xdb41d1481180da) (w 0xbd422f48138776 0x1bfa40ac4ad0956 0x142240bc48108fa 0x12ba40cc4270856))) (q (q (w 0x18ca40dc2f305f2 0x18c240ec6ff0906 0x207640e847f08f6 0x207e31283af0c6d) (w 0x18a4410c4830db1 0x1b841f686c49047 0xb341b148258bc6 0x134427e48278592)) (q (w 0x20ae172833a9053 0x942416c2750535 0x20c6139882f8306 0x916124814b0489) (w 0x9260a4814f048d 0x20ce2a785390e39 0x11da41ac1f9049d 0x20de25784ab062a)))) (q (q (q (w 0x12bc255831708ed 0x126a41cc14d02f2 0x7ba41dc46f088e 0xaec1d0483d82e2) (w 0x20cc2ce483f856e 0xfec33d879900ca 0x19140ae86c89067 0x210e23785289083)) (q (w 0xa22422c3fb0f35 0x72424f4847841e 0x31406180149093 0x213621484769097) (w 0x20ee2a585391075 0x6aa427c27304a1 0x153c2a588518306 0x21562c4856a90a7))) (q (q (w 0x215e0a080010aea 0x13ea0bfc17f030a 0x150425b4859888a 0xaac0e181a8896f) (w 0x1ec06d485b82ba 0x217e17d803290bb 0x2186381822b0d05 0x15ae2b6856b0001)) (q (w 0x14ba2b6c1f50441 0x9c19d486388de 0x219e116821e90cb 0x63a434c229043d) (w 0x1ee414d486b8322 0x21be0e1829c90db 0x21c6114822b0b9d 0x21ce33881830c6d))))) (q (q (q (q (w 0x13f243ac15d043d 0xd2c1694877845a 0x21ee139852c90f3 0xa7a43ec0710239) (w 0x9ac14d487f8456 0x69a440c54f0a72 0x8ac35541a780b2 0x5740d448838cee)) (q (w 0x221e058821e910b 0x22260c981970379 0x594445c16b0379 0x223e0f38080911b) (w 0x11aa448c34b0675 0xa72449c54b0a82 0xfec364489584d2 0x21143ce48978dae))) (q (q (w 0xfec331484580e2 0x87244cc0f50cc2 0xd3c206489b816e 0x1c403a880a913b) (w 0x228617d8088913f 0x228e2a785390399 0x71c31981c50b4d 0x14e43ae48a58346)) (q (w 0x1114283475d8a8e 0x1c6638c84a10d12 0x1a12453c1830349 0x8b434448a98952) (w 0x124424681669157 0xb641db82d2915b 0x19ea457c3a70746 0xb641d248b187f6)))) (q (q (q (w 0xc841d248b3877a 0xb4c1bd837d081a 0x19f245ac8b3115e 0x11bc24f48b79162) (w 0x1234170833c9173 0x1e5e24687969177 0x1e9e33b83490f4d 0x103a45ec2730bb5)) (q (w 0x1e840b348bf876e 0xedc2ff839f05c2 0xe8c40647a18f4e 0x230e020888a9183) (w 0xb8408d816702ca 0x1e843ed8553073e 0x19dc46080c31096 0x1e9c40683b70bfe))) (q (q (w 0x9401483a08f43 0x20343d383b70f42 0x9401483a68f43 0x23161c182d29183) (w 0xce23d0c7a1116d 0x59c463c0750922 0x1e843cb85ff1193 0xa419b48cb901a)) (q (w 0x1e8446588cd8042 0x231c03881668f43 0x17fc3d383390f2e 0x1f6a465c553101a) (w 0x230c08f47db80e2 0xe743c7816702ca 0x1f6c19e802905c2 0x17fc2a988cb06da))))))) (q (q (q (q (q (q (w 0x15523d0c7a1101a 0xa41d248c3915a 0x17fc1db88c3004a 0x23223d0c7a1101a) (w 0x17fc3d38797119a 0x1e8645b87a1101a 0x212c08f87e7031d 0x17fc33b81bd008a)) (q (w 0x5240b587a1101a 0x17fc170816702ca 0x59a461c029101a 0xcb4461488d911a) (w 0xcb63d0832f0f42 0xdbc45684210875 0x212c0b183a702de 0x54196867f00ea))) (q (q (w 0x19dc2ff87a1007e 0x1d40b348c3901a 0xe820b3c5ff1186 0xcec3d3836d076e) (w 0x19ec1fd867d115a 0x59c196880d1096 0x230e33b85ff002a 0x22b419d8349116d)) (q (w 0x23260b3832d0bfe 0x6f4120814f03e5 0x5bc23081630a16 0xdac1bf84210876) (w 0x223408f839f017e 0x1e9c1a78351076e 0x17fc33f86770676 0x1140b3832d101a)))) (q (q (q (w 0x22c433e88c90086 0x17fc45687a11186 0x23043b283a482cf 0x1e84406867f0cee) (w 0x1d960b38025065a 0x1a243d0c22d0eb9 0xf041df888d8b72 0x1a141d488b10cfa)) (q (w 0x123424483a50d02 0x18f440687650676 0x59c0128021065a 0x1d7422288a882cf) (w 0x5d422f432d89fe 0x213a3b2c4a9095a 0xb4a427c54f0a82 0x18f2454c3b7077a))) (q (q (w 0xb8c1d348ad845a 0xc34208867c9183 0x19ec18383fb061e 0xb4a461c0430cee) (w 0x10341d2830d05d6 0x153c2a388669193 0x23361a784ac9197 0x47a467c3cf05a5)) (q (w 0x134425a48c39186 0x1a0420c868b11a3 0xdbc34384210886 0xefc34483a706ca) (w 0x1504187840d0d06 0x17fc33f86770a8e 0xcc4192832f02ce 0x230c3ed83ff0cf2))))) (q (q (q (q (w 0x19ec1ff8679116a 0xc9645b867f0cee 0xcdc1a188a90749 0xefc446863c916b) (w 0x103434283a90782 0x1e5c19a86810912 0x22d43ed836d0f4e 0xffc33c83fb0cfa)) (q (w 0x19ec33b867f064a 0x19ec1ff8679074e 0x230e1be82d2911b 0x19dc18a83a70eb6) (w 0x1d7a3adc88d0cfe 0x16e4344868b115a 0x22c433e83c1077e 0x12241d286850752))) (q (q (w 0x1d6c3cb83350d02 0x13723adc80d064a 0x2236283850d0426 0x462427c183109d) (w 0x14e419648b18136 0x16e434488ad0a8e 0x22a41e083bf0636 0x19fc33b84130752)) (q (w 0xccc19287970d02 0xffc33c84110eb6 0x26408c43258cf6 0xc96192811c865b) (w 0x1c4c2a585390e31 0x7043408685067e 0x19dc2ff80150082 0x59c3ad83270652)))) (q (q (q (w 0x47c192834f06a2 0xedc457836d06fe 0x19fc33b82e105c6 0xd0c3ad83290f4e) (w 0xc9645b880d064a 0x10c411184450a19 0x153c2a58547043e 0x1c660ae88ca8863)) (q (w 0x19ec1fd84130cf9 0x22a418283368eb7 0x19f433f875b0736 0x17fc33b884b07f6) (w 0xc9433d80c30fb6 0x142c0bc845c8eb7 0x1c6434488ad8a0e 0x187c22188b78d02))) (q (q (w 0x11419181c10842 0x59c2ff867f0cee 0xd3c1a483250162 0x1e8c24688b69197) (w 0xdac1bf88cb067a 0x212c058867f073e 0x30c3ed85ff0cee 0xc9405f85b90c7a)) (q (w 0xd3c3d383b70692 0x19ec1fd867d0eb6 0x152c29c84a0916f 0xc9405884309197) (w 0x234e0ba850c8863 0x7040c481f302e2 0x57421841f3837e 0x7ce0b381f30c3e)))))) (q (q (q (q (q (w 0x187c0df81c30941 0x7cc34484470e32 0x2c40b3854b0a72 0xcfc2dc87db064a) (w 0x19f41a7868506a2 0xb84193868107f6 0x1e9c1db88b705aa 0x30c05f863d0eb6)) (q (w 0x19ec1fd867d1096 0x59e19285ff0cee 0x20320f9c46f0935 0xd243d2416782ce) (w 0x10c62378848864b 0x17fe2a7854b0e95 0x1d6e1a88065066d 0x1e9624880750679))) (q (q (w 0x1e9e244834f0669 0x19042de87190d55 0x1a7405880bf077e 0xadc24687e1073e) (w 0x10ec0b781628fb7 0x8b43ae869d1012 0xefc32085bd0d56 0x1f841cf80bf0752)) (q (w 0x2415e82b70c02 0x202c3d386a50fb6 0x1a4c1ff868f0f4a 0x240078013056e) (w 0x181c1ff87768fb7 0x16f42d880149013 0x203638c860c8b63 0x1f6e15c82bb0fb5)))) (q (q (q (w 0xc9c192837d073d 0x185c1df8413081e 0x1f6c00a860b101a 0x124440585b10f66) (w 0x30c05f80b1091a 0x10ac10184c68c17 0xb4c1ba8153084a 0x103c1a4834306fa)) (q (w 0x154c1ce8399066e 0x104c193839e901b 0x1b8c38c86ee864f 0xc942e2862d0c96) (w 0xefc1cd83b7066e 0x10c3f3880d064e 0x1234248806b0236 0x3406180bf0162))) (q (q (w 0x83c154480d801e 0x53c0f888498556 0x20ec36548b78296 0x235e01a808291ab) (w 0xafc00088550af9 0x28404f802d0056 0xae09080cb019a 0x1d84101820b054d)) (q (w 0x27e247841e805b 0x2860e485ff0d95 0xfe2065c21709bd 0x203430540cd84f6) (w 0xe8c1be840e8afb 0x50e0a180148c17 0x185c30687a10c21 0x26c00a85b10f66))))) (q (q (q (q (w 0x12342448333074e 0xcac20983a90782 0x47408c803b0fc2 0xccc1d247a18afa) (w 0x15f408e87a1077e 0xa9c0b882468afb 0xd6c16947a18552 0x215602d811a901b)) (q (w 0x15f446cc0c510f9 0x104c18a840e8afb 0xb1c16683db11b7 0x1ac038880891bb) (w 0x104c176833691bf 0x213c3c548e18692 0x1f9c076865f0bbe 0x46c07287db002a))) (q (q (w 0x189435d860511be 0x1b02302c57d0922 0xcdc19287190792 0x1fda3f3c7db0f56) (w 0x1172191c3070646 0x141c285817911c2 0x103c38c83890d82 0xc8c19b87e7064a)) (q (w 0x9c05e87a90b7e 0x189435c86050006 0x1224248848d0f56 0x237c08e80b10fb6) (w 0x10c42ce46058afa 0x104c19f83510f16 0x1244313854b0a72 0xffc36584890d9a)))) (q (q (q (w 0x1282218c57d0c0a 0x167436881c9088e 0xcfc19283510792 0x1244313854b0a72) (w 0xffc36484890d9a 0x1eac3ed848d0c0a 0xcda218c4310afa 0x181c02188e105d2)) (q (w 0x9c19183368fcf 0xffc21887e70006 0x237c08d811d0c0a 0x10c62be87db091a) (w 0x474330805910a5 0x574365809301ea 0x12343d486270d92 0x18162be84910862))) (q (q (w 0x16743f3c1c90351 0x181408d805900ca 0x189c36686c902ba 0x1ea4244854f0a96) (w 0x18162be8491091a 0x16403287e70b35 0x1af42a7854b0236 0x189435c815d0912)) (q (w 0x12343d4860507fe 0x21423f3c57d0922 0x3d408e865f00b2 0x1ae40ae87e70126) (w 0x18141ff86bb0c4a 0x12343d4854f0a96 0x10c62be84910862 0x46c2bec0930239)))))))) (q (q (q (q (q (q (q (w 0xaac0cb82a68c0b 0x1fde41786ba8fcf 0x20be20882f3081d 0x213e32f83ff0cc1) (w 0x170436487190da1 0x39c2ef48518c4e 0xffc36448538d62 0xffc31348df8d72)) (q (w 0xffc2e048e18c4a 0xfb429748e38b7e 0x150429c846f11cb 0x1af41ff86cc91cf) (w 0x107e212841e91d3 0x23ae2ad85690d15 0xfd61fa82cd07ed 0x4721fbc3410811))) (q (q (w 0xe2426248ed80d6 0x23c6135877e91df 0x23ce28381790a15 0x23d61d382ed0745) (w 0x154247bc3570821 0x156c2a848f989c2 0xd9c1f048fb87f6 0x20b247fc52311fb)) (q (w 0x158c14d482d8aba 0x11de18d84769203 0x119a27cc4cf09f1 0x119e289847b08de) (w 0x7600e82f10069 0xb4a178c44d095d 0x233a481c3d10796 0xd5440648cf8792)))) (q (q (q (w 0x12a40cd8476901b 0x11cc1694905895e 0x1552483c81b0956 0x6401a49098a4a) (w 0xe9a485c089010a 0x222c0e0490d85c2 0xec19c488b8922 0x5dc019490f8086)) (q (w 0x18bc27185509223 0x19419d49138e36 0x245e032811c922b 0x175208ac05b0229) (w 0x101248cc12501da 0xfa4294491b87d2 0x247e1f78404923b 0x15422c0c581057d))) (q (q (w 0x1c8431949218a2e 0x248e06880808e43 0x101a492c06b023d 0x12942834927867e) (w 0x24a61f48402894b 0x18ba495c5150aa1 0x39c12747218e42 0xfc42ea892d84e6)) (q (w 0xce40118334925f 0x24ce19f84029263 0xaaa49ac22309f5 0x5e415549378446) (w 0x24ee19f849a9273 0xba249ec0650b21 0x100a174c3351262 0x13bc2a8493f8752))))) (q (q (q (q (w 0x250e1df88ac9283 0x14324a2c3bf0819 0x251e22a843d02da 0x110a4a4c4f30c35) (w 0x1ca4221494b85ca 0x113428347298876 0x188c2fa884a929b 0x25462ac8638929f)) (q (w 0x189a15fc57f057d 0x83426f457f87d2 0x24f2106c4c5099a 0x17c00a493d8266) (w 0x3b4425811d01d6 0x4cc3b885d50b22 0xe3431185f50256 0x212e2ae85508beb))) (q (q (w 0x254e29180e707c5 0x1872489c5151225 0xe0c20949558522 0x9ec13149578822) (w 0xb841cf495981de 0x257622684a892b7 0x1c824afc5590aa1 0x8a414f49618752)) (q (w 0x107e09f841e92c7 0xdc20b1c13902c5 0x10ac26e43718576 0x108609f842089bb) (w 0xdd2103c13d040d 0x4ec0c743758576 0x63609d818c831f 0xdda1b9c2bb06e5)))) (q (q (q (w 0x4e40b243778576 0x1d3e213874e82cb 0x80a102c13d0409 0x10ac3aa4203827a) (w 0x137e21584de8eab 0x1cb2183c2b9060d 0x109c22d472d8572 0x1176213845c88b7)) (q (w 0x11d2230c42708c1 0x109c22f44758852 0x1d8609e876088bf 0x21aa44fc06b113d) (w 0x4fc04f486b8276 0x32e1c480ca813f 0x106a20ec1370839 0x2ec4094137826e))) (q (q (w 0x204e24888108837 0x1d4a39cc5650e71 0x4f401647538516 0xfde2b283f6805b) (w 0x20c225bc4ed096d 0x145447d48318a2e 0x25961f8840e91f7 0x22ba110c2910441)) (q (w 0x4d40bf48af8fc2 0x259e1fe839282ff 0x246a4b4c5690809 0xb1c400491b87f6) (w 0x25ae27985509003 0x22b7c56f0001 0x15d40a040018ae2 0x5062bb81408ae3)))))) (q (q (q (q (q (w 0x15ba2bac5890b09 0x160c15f456f8b06 0x62bd8000857f 0x5209cc1390029) (w 0x4fc00a4147828e 0x4ee09d8014827f 0x5209ec13d0029 0x183400a4145828a)) (q (w 0x15ee30980148aef 0x522c1c6110029 0x185c00a45858ba6 0x174e30780148b13) (w 0x55200ac58f0029 0x340aa4007800e 0x460088154801b 0x10720aac60102a9))) (q (q (w 0xad409b441d856a 0x1076211841c826f 0x1eb209bc423026d 0xaf420f44238d32) (w 0x108621284208b1f 0x27a300c16f0e9d 0x10ac065409f884a 0x4fe15e813e8197)) (q (w 0x15da0aac69902a9 0x1a9c2bd45778d3a 0x160e35285828af7 0x16222c2c5dd0b09) (w 0x1a842e945898d56 0x562cc80148ba7 0x20c2306c55d0ea5 0xae4191460f8526)))) (q (q (q (w 0x184623f87568647 0x2002309c55b1235 0xffc47f4617859e 0x1d3e16a83348d33) (w 0x147c24088e10aa1 0x1d4e27186310c4e 0x1d5e1c28389081d 0x111c24d846f0c71)) (q (w 0x154224dc6310902 0x18c428f87ad8902 0xdf41bd840e9003 0x52422f84ae9063) (w 0x1d9447fc84d0336 0x25be148861a92db 0x189447084ef0aa2 0x189c28f862f0902))) (q (q (w 0x24ba4b8c61d0c62 0x126c319492f8a3e 0x24bc206889d067e 0x7d431786310c6e) (w 0x126c3b0850a8937 0xedc1d1809512de 0x189c31682d312e2 0x149430e86390996)) (q (w 0x126e311841f098a 0x2541d1889b0c49 0x88c30d87610b66 0x187c1e4850b047a) (w 0x14ec2ab855d0c6e 0x7d431c849b0a6a 0x107c26284cb0a4a 0x1d5c311862d05a6))))) (q (q (q (q (w 0x20c4311862d05a6 0x126e311862d05a6 0x14943abc96f0c39 0x188c20f84c5113b) (w 0x25be04b88b0925f 0xe644b8c89f0239 0xb344b7837111b6 0x4f2497c49b125e)) (q (w 0x20024b7c00d000e 0x26444f480189c6 0x1ffc1cd811d0232 0x236c166862d0686) (w 0x131426585530ea6 0x24bc24d8623083e 0xc8c45a47538c5e 0xd0c3ff88ed113e))) (q (q (w 0xe64166862d0c46 0x2741b888db072e 0x147c2a848b5859a 0x107c45a84c692e7) (w 0x22d63a9849b0c46 0xfcc1f080e70ba9 0x200431b497587ce 0xe7418788c89003)) (q (w 0x227c19d8339072e 0x2004470836f0686 0x18dc3a988b50aa6 0xb34317862d0c46) (w 0x1d4e49786270936 0x2502400c8db0935 0x22d61df862511c2 0x12043a988c99002)))) (q (q (q (w 0x18c4313851f0c5e 0xc6c2564753925e 0xa9c1058288925f 0x2414256850503c6) (w 0x10441aa831b07e6 0x18dc30f835511b6 0x15642ab855d0c66 0x132c2a985250c72)) (q (w 0x18e24a0c62d098a 0x25d420849778aae 0x18742ac863306aa 0x27426385250c72) (w 0x18dc40083bf06e2 0x14e44a0836512ee 0xb34311841f0ea6 0x18c4313851f0936))) (q (q (w 0xfcc43d85d48ea7 0xd0c208487b87ce 0x25d61aa87209283 0x188c20f862d0419) (w 0x1c824bcc49b059a 0x10444ba862d120a 0x137c0a5845f12ea 0x20041d489790aa6)) (q (w 0x133c24d82cd0c6e 0x7c06349798ea6 0x94c08d811912f7 0x1f9c15382890402) (w 0xf4c281861f07e6 0x236c3918941077e 0xd0c206494189b2 0x13344a088c892fb))))))) (q (q (q (q (q (q (w 0x18bc2408623083e 0x18c4313851f0936 0x25f2464c75312f2 0x189c28f849b10f6) (w 0x1d4c31c84cf0c62 0x21ee46485250c3a 0x238427787570aa1 0x149443d83bf0c4a)) (q (w 0x18bc24089791192 0x21ee31886270a3e 0x9840a780410319 0x1d5c06584df04c6) (w 0x64c0c648c98822 0x26c4a0c26704c6 0xefc1b887570016 0xb341a188011192))) (q (q (w 0x21ec26084bb0936 0x9b43bf44c18ea6 0x122444f833a8eff 0x25cc470836f072e) (w 0x18dc271897512c2 0x189c24d862f0902 0x1d4c43d84cf0c62 0x22d440083a90982)) (q (w 0x18bc24084c11002 0x130631886270a3e 0x25ba400c9770c6d 0x140c25887e703d2) (w 0x188c18d88db0a02 0x80420883550c5a 0x188c20f8525099a 0x21ee24d835509b2)))) (q (q (q (w 0x9441f184650a61 0x175407382730a3e 0x133c31883e707e6 0x187431c853b0a72) (w 0x187c1aa887b0822 0x18e42ac855d0c66 0x1552232c49b1002 0x1564319849b8912)) (q (w 0x130423284bb0c72 0x202a232c6270ea6 0x254431944c1860a 0x3bc086453186aa) (w 0xdf4477475384f6 0x131c1bf84cc9003 0x22d6072811a90f7 0x1542464c48d0aa9))) (q (q (w 0x121c2aa48ef903a 0x25d601f830692c3 0x15424bbc33b066a 0x66c42649798e86) (w 0x11924bec4a9095e 0x25cc318497f9192 0xdac4704973903a 0x239613988e49303)) (q (w 0xaa24c1c4d71299 0x22742a849858506 0x9cc4318632930f 0x18e41f3876b0c62) (w 0x262620783f10baa 0x261e287881d130d 0x261c4c5c34f0821 0xedc1c188cf0e86))))) (q (q (q (q (w 0x188c31682d31312 0x25fc292861d0a1e 0x23841db895a930f 0xb4c23289871302) (w 0x25e24c0c6230c5a 0x261e1a1830f0f2e 0xdc24c4c09706e1 0x854056498d813a)) (q (w 0x464085810f011a 0x207428f8978815b 0xfcc47b49798c62 0x26464b5861a931f) (w 0x99c13c803d0319 0xa724c9c11b04c6 0x139c2a8499584ea 0x44003880a932f))) (q (q (w 0x23ba4cdc00d1333 0x2676318851f06aa 0xd5440e89970c35 0x227644e897e932f) (w 0x147c4c384630a5d 0xfcc2ea827307ce 0x39c1f3851f07c6 0x260423283f30baa)) (q (w 0x149430e86390c62 0x186a4c3c89d12fe 0x265c4c0499f89ce 0x227431b86310a3e) (w 0x267244ec9870822 0x236c1df86251292 0x2604292889d0eae 0x1134482498792fe)))) (q (q (q (w 0x18cc23788e4932f 0x10441f985d5132e 0x18e4318851f0c5a 0x113443784ae933b) (w 0x22744c3899c90df 0x25fc2a985250c3a 0x2276313898108ca 0x227c061836f074d)) (q (w 0x12341a182e10676 0x11944c0889d11c2 0x25fe1e48982913b 0x15642ab86330c6e) (w 0x188c31682d30c72 0x18da4c0c465113a 0x18cc2ab8487132e 0x119431689510c72))) (q (q (w 0x104444e89810a62 0x119644e89810a62 0x134427084190969 0x18bc28d83670c62) (w 0x18941938554896b 0x18e41be8383096a 0x188c31682d30c4e 0x12d631b84650c6a)) (q (w 0x134428d88430c61 0x18d431b83e70c72 0x14c6313863308ca 0x22b225ac4b512c2) (w 0x18b416983890706 0x1dac46484b50c46 0x188c31682d30706 0x8d411d899a896b)))))) (q (q (q (q (q (w 0x70c49b489d8c5a 0x25462378630926f 0x18b416983830ed5 0x24ea298c5310c46) (w 0x18c440e841308de 0xcea49dc6390c66 0xc1c01f80030ffa 0x24ec4a6834f05d2)) (q (w 0x14c428384450aa6 0xb4c1c184b50712 0x154225ac6230c5a 0x256c456493b8a36) (w 0x120421749818c5a 0x18bc27486310832 0xe7c16a8981129a 0x119431a837d096a))) (q (q (w 0xe242988507088a 0x188c31682d30706 0xfb413a852c8833 0x1872217c4d10a36) (w 0x106420744b581de 0x1c8626887208a63 0x18d42aa848d0c72 0x4e24c0c3a908ca)) (q (w 0x146c47c49878042 0x14c44c08636933b 0x260420c898a9303 0x268601f880a9303) (w 0x15424d1c05f0239 0x8bc45149a58a3a 0x14ae237852a934f 0x23824d4c1751271)))) (q (q (q (w 0x26624d5c40f076e 0xa9c0f181e90502 0x4724ccc62d0556 0x65c0f849ad8162) (w 0x16024d7c2ab054e 0x1ca4000862f05ae 0x2cc05a83030602 0xe3c1c883e505aa)) (q (w 0x17cc310862b0c5a 0x39405881188003 0x18c421080010722 0x143c31b84e106f2) (w 0xf2c2d983a90aa6 0x14c41db862506ce 0x18d4311862d05a6 0x2604208834f08ca))) (q (q (w 0xb4a000c6270832 0x1064311862d1356 0x9e415440018002 0x129c15540b383c6) (w 0x41e48530816b 0x6311862d05a6 0x103a16bc27511cd 0x8c1d343798792)) (q (w 0x1066316899a87cb 0x1062298c12b12d1 0x2fc1d145f3832e 0x18ae1b283de8c43) (w 0xdd22fac5f50b65 0x239e1d2839f012e 0x113c21d498185be 0x58a4cdc2df090e))))) (q (q (q (q (w 0x7b415449ab804a 0x17d609885f49363 0x106216fc2df0875 0x7b425749b38466) (w 0x26de2688842936b 0x10f24dcc50f0aa9 0x137a4ddc44305de 0xb9c1d249bd842e)) (q (w 0x9941058206937f 0x2ec40549c184ce 0x203420840c18182 0x271617c897c9387) (w 0xa9c070880301c5 0x22fe45f89c29007 0x189a4c0c2c91301 0x113c4be49c79256))) (q (q (w 0x101a227c2c7090e 0x39412749c987de 0x27360f682aa9397 0x187c2c885b3047a) (w 0x273e0958129024a 0x26fa437c92710dd 0x3141d24927818a 0x16c097859093a3)) (q (w 0x1dc408d894f0b66 0x58a4e9c6250232 0x275621e843b0052 0x1cb24cbc487132d) (w 0x115c16949d786f6 0xf0c1dc82d293b3 0xb7e22982de8787 0xf561ea83cd05a5)))) (q (q (q (w 0x2232229c23d0555 0x276e226894d0712 0x1c561c183150e29 0x277616484571119) (w 0x22324efc23d0a19 0x18d24f0c2c905ea 0x85c26e493b9276 0xb24166800093c7)) (q (w 0x11740a584dc93cb 0x18d4276861a88bb 0x251e4a389d493cf 0x21ba4f4c4f10c35) (w 0xbcc22749eb84da 0x27be4a4862493db 0x13224f8c4730831 0x131a4f9c4d903fa))) (q (q (w 0x15424c6c4c5131a 0x27de30d89f589e2 0x46a3a7c2ff0e9d 0x1d3c1ef49f980ca) (w 0x27ee1d4874f871e 0x120440e844d0c5d 0x3ac44f49fd8c62 0x1234170843a93ff)) (q (w 0x1944a7811c9403 0x4bc4e985911232 0xcd417682e89233 0x24661c6891893a7) (w 0xf1c501c5b3080a 0x281e1d48629140b 0x1544499847913f5 0x281c31284eb06ce))))))))) (q (q (q (q (q (q (q (q (w 0xea431a86290a36 0x1cac1d249fb8c4e 0x26ac221472b85c6 0xb845008455074a) (w 0x281e02881089357 0x187c4ef823d0169 0x101c09781330b66 0x2d619f83530b22)) (q (w 0x27f424089470c5d 0x24ec23c86310842 0x189c4fd862313ce 0x1cac4d0833a9277) (w 0x18c24a3c2e10f2e 0x1c7c50149a18f5a 0x251c04b83a493cf 0x24fa4a3c95b05c2))) (q (q (w 0xf419c493f867e 0xe9406085b293f7 0x58a4fec3a9076a 0x5bc19d8a038042) (w 0x280424682e10886 0x18a2504c6230842 0x2826504833f0806 0x28244fe800302c5)) (q (w 0xb84500844302de 0x108449d86370c52 0x1d3a4fec48d0c46 0xd9c24686310a32) (w 0x189449984e10c4e 0x13443e54a098c6a 0x27f440f8a088f97 0x27f649d86370c52)))) (q (q (q (w 0xf7c4a78365074d 0xcd419d82ff007e 0x28263d6862e929f 0x1384318851913fa) (w 0x24ee31a893b0c6e 0x134420184950a51 0x144c4a488ee892b 0x136420c48ef8c62)) (q (w 0x142c153819702ea 0xf1c11e82ab13be 0x24642fa85b30c3e 0x17d631b88ef0c4a) (w 0x1012477c23d054d 0x24ec31486390bea 0x231618788c48beb 0xb84201833f129d))) (q (q (w 0x123431486390a2a 0x25e431349198c4e 0x24662fa84f51232 0x18e448c89130c4d) (w 0x130c4d545f58bea 0x1892489c48d12b6 0x143c40e89131322 0x244e31b88c90752)) (q (w 0x24661b584d70989 0x271c4bcc9e90c5d 0x24ec31c89130e36 0x25cc31345f58bea) (w 0x12a22fac5f5133e 0x11343cb89138622 0x18a24b9c3450912 0x28144f74991880a))))) (q (q (q (q (w 0x143c4d0499f8c52 0x16441a9897c9343 0x16cc1ec812f059a 0x26624d5c4890c52) (w 0x1ac49e861f113a 0x12a40cd83110672 0xf3416983450eb2 0x26444e785d51356)) (q (w 0x1224316862313da 0x17d42268629140a 0x26462fa84890aaa 0x4bc44f80b90b65) (w 0x26ae4d0862e9333 0x15524e3c37b07b1 0x21e24e7c4891356 0x26444e74879868a))) (q (q (w 0x28024c8c5f5133e 0x11344a6895b097a 0xd2c22b897c933f 0xce24e7c48905a6) (w 0x25e24efc30500d6 0x24ec2fa8991133e 0x27a61b783a292f3 0x1eb631885130f59)) (q (w 0x24ec4cf862f12f2 0x25e64c886390bea 0x25f426c817113e1 0x253428684a9095e) (w 0x144c2448a09089a 0x18e431289490c62 0x26444bc89331293 0x25e62fa893b0c52)))) (q (q (q (w 0x18c4289899f1411 0x1d824c8c6370752 0x13c44c849ef812a 0x267c31786390c36) (w 0xea44a486370752 0x25e41d480b50c6e 0x17d431b893b0c52 0x25260b884ae816b)) (q (w 0x130c40580210885 0x1d44060890d06de 0x18b431182e10e5e 0x26823a8c2cd0912) (w 0xf743a8862f09c6 0x13d42fa82c7059a 0xcea3a8c93b016a 0x25d6170879712ea))) (q (q (w 0x18b4311875113cd 0x24323a8c3a90c52 0xc1406086270c56 0x189a060c79705fe) (w 0x107c1068397129e 0xf7431885130182 0x18b431182c7059a 0x13d42fa84891276)) (q (w 0x279c31c8751016a 0xea4314862d0c46 0x3061d486291266 0xf7616382cd07ad) (w 0x2c408e89ff0231 0x7d449683930baa 0x25dc16a84330996 0x143c31c848912fa)))))) (q (q (q (q (q (w 0x18ae31385250c3a 0xcf43a8c0430235 0xdec49f862a929f 0x26ac4f683d7070a) (w 0xea42fa893b0c52 0x3041ee87430c4a 0x17d2060c0b509ea 0x21e2060c0c10936)) (q (w 0x188c4ad894706d6 0x1eb21ebc4890c5a 0xf5e1eb862f09c6 0x18e2315c31111fd) (w 0x29c08443d787ae 0x175420c889f0502 0x394073845103c6 0x187c1f184a9095a))) (q (q (w 0x24f417f83110626 0x1eb6244833b066a 0xa9a47fc20b0405 0x24fe26f8755042e) (w 0x227c08c80eb0ba9 0xc442c883390252 0x227e24484a9136a 0xc442c889990671)) (q (w 0x122425489b5113e 0xaac10585f2913f 0x78c25645f3854e 0x82420c8473128f) (w 0x114421984cb0be6 0xb34244893f113e 0x47405c84c0913f 0x4c449e85b30672)))) (q (q (q (w 0x1eb4172889f0c3e 0x149430e84f50912 0x67c15444c18c4e 0x82420c81e3095a) (w 0x243c08d45f38be6 0x187c49e8339060e 0x10cc27c84cb0be6 0x25f44bb844508a2)) (q (w 0x1d0c24484050982 0x18c428984f5103e 0xd943a744c18c72 0x189424486270982) (w 0x144c27a881f0e86 0x25f2260c6390c62 0x13042aa44f99226 0x18ac3b244c18912))) (q (q (w 0x188c26082e90be7 0x24cc27a84890c5a 0x25f2260c4f5103e 0xb1c244897705de) (w 0x3041eb84c10696 0x2d42fa893b0c52 0x30618788c2816b 0xca1ebc1e11365)) (q (w 0xb9419e44c180f6 0x18a42bf86388beb 0xdec1ba40b5816a 0xe9404b895a8c3f) (w 0x24c486462b85c2 0xbe439447438136 0x8fc28647ad8876 0x5ac0b1423f88aa))))) (q (q (q (q (w 0x230e1b38390913f 0x17d21ebc3d70b65 0x3ac08b4913860e 0x279419284109267) (w 0x24ee311862d016a 0x25da43bc4d110ed 0x24fe209893d85da 0xc9449d83f30002)) (q (w 0x188c31680b513ca 0x18dc3b287208003 0x279419283bf05c2 0xea4311862d016a) (w 0xd9c275874e8e43 0x185c18d87210c4a 0x10441d483f9058e 0x2d44f283250826))) (q (q (w 0xfb428886230c5a 0x42ea86390c4e 0xc941fc84108e43 0x4311862d13ca) (w 0x1c8431a8465058e 0xf3c2094001816a 0x18bc23c89f6816b 0x43188513091a)) (q (w 0xe2416940018c72 0x1c862ad86388c5f 0x1d3e169831b0951 0x249dc0b10439) (w 0x25744e947218e42 0x104418789798636 0x18b431188cf077e 0xd3c24485570c6e)))) (q (q (q (w 0x18a400085590c66 0x18cc1a784130e42 0x18a400086390ab2 0xd0c46740018e42) (w 0x1c8611d850c8c5b 0x142c153838913c5 0x266626585269323 0x65c20c82770ead)) (q (w 0x141415582a702ea 0x26a4230499f8002 0x13724cfc99f05f2 0x85c28444dd870a) (w 0x153429d849e9343 0x79c2c8834112a2 0xaac0e181970832 0x18cc00082a71342))) (q (q (w 0x127e4cf86290c72 0xaa40f087390b21 0x227411e82790b66 0x18cc000849f0eae) (w 0x1d5a24fc3a90c52 0x267e000895184f6 0x267c2ea83ef0a5d 0x150c29d863108de)) (q (w 0x18a415382690002 0x18c64318630933f 0x4424cfc99f0c65 0x100c2d983e701ae) (w 0x6642c883410e72 0x20a206bc41903c2 0x88c1d485490a76 0x14944ac48298002))))))) (q (q (q (q (q (q (w 0x82430d82910c3a 0x5c41d4853b01ae 0x20a431a80010552 0x4941eb859081af) (w 0x17541f784050252 0x14ec154817101ae 0x1f2a06bc3a90002 0xfbc31843d78a76)) (q (w 0x35c13489510baa 0x18cc00085430a76 0x18e424f8637133e 0x8c427f40d78c52) (w 0x8c62a4853b0896 0x1752225c99f0c71 0x186c0928291096a 0x46c20c82330b66))) (q (q (w 0xd042c8806503c2 0xaa40b884050806 0x227224fc0010a76 0x21225ac75704f2) (w 0x8e40328419033a 0x49419f85910b66 0x175420284030252 0x127c150820f12a2)) (q (w 0x18cc2bf80010a76 0x18c60978406893f 0x7842d985910682 0x429d889d047a) (w 0x3741c080ae8b23 0x202c01180190742 0x1f5c08e80ef01ee 0xa4430e80bf0ee2)))) (q (q (q (w 0xebc2d982330c36 0xe8631b881f076a 0x12d4154857f0b21 0x18cc000849f0742) (w 0x35c31486390896 0x9404b813881af 0x112e28f864e8743 0x127e3a382e10e91)) (q (w 0xe922bfc0eb0f65 0xfbc4b445918782 0x207e13a85d68ee3 0x1952414c7390b69) (w 0x2fc2da4951845e 0x267e020813a92d3 0x19543dd83b512d1 0x76c0df47bb8802))) (q (q (w 0xcf41a3830692d3 0xe941bd872e9353 0x22e24d5c8c105c6 0x3b42bf48b988f6) (w 0xec41fe84088aff 0x218e28988629367 0x26d61f983f105a5 0x14c24f3c52512c1)) (q (w 0x13a44d2453187d6 0x4400687b2934b 0x6cc44f49ed8c96 0xbcc4bb41b38042) (w 0x227e23c82c705da 0xcea4f8c36f1219 0x193c24184790ef6 0x27f600389ec93ef))))) (q (q (q (q (w 0x195a4ffc1df0379 0x11fc30d49299252 0x28260e981bc940b 0x1dec3d28751060d) (w 0x19441a284830c36 0x27de4fb864f08f6 0x193a505c37b06e1 0x24a2506c65108f6)) (q (w 0x19142a585370752 0x24a61a78647067e 0x222e44581650381 0xce4494c9291419) (w 0x25f2507c06d08f2 0x194432681c1086e 0x114327847b0902 0x1b45078321060a))) (q (q (w 0x193a182c9f708f2 0xc16182861b0906 0xc860df886b0381 0xb4c507c30f118d) (w 0x192c32083830e2a 0x193c241861b113e 0x7fe0ff84ca913f 0x190416689c307b9)) (q (w 0xb8423d86510c96 0x27dc32784810c9a 0xc1c46343dd913e 0x120c30d830507ba) (w 0xc4446343058c9e 0xc14226895d12fa 0x186c328864d1252 0x193c241847b0902)))) (q (q (q (w 0x3bc08d430588f2 0x227e03a833a87bb 0x24a617680270ff9 0xc1a4c4c37b1311) (w 0xfb432b49f7861a 0x3dc07a87b29423 0x27f632589fc9427 0xaaa50ac3510821)) (q (w 0x28660f38a178472 0x27b6141828113d9 0xa0450dc233054d 0x26160f08984943b) (w 0xa9a50fc20104c5 0x5cc00e4a218502 0x27f2511c083010a 0x242a512c2830502))) (q (q (w 0x289e044817b05fa 0x131a514c16f02c9 0x6320fec1fd09b2 0x13f2515c26101ee) (w 0x218c3274a2d8a92 0x6ea517c4890ca2 0x9dc4fe4a3182be 0x2641304a3384f2)) (q (w 0x13ac4614a3584ca 0x4340ce80549187 0x39c3074a378216 0x24c48787b29473) (w 0x8cc11c89fc9477 0x11a60c18468947b 0x1176446845d1159 0xe861cf83a10749)))))) (q (q (q (q (q (w 0x223604a801f0279 0x2052235c18308d5 0x117a51fc14903a6 0x11142504a418a0a) (w 0x153c0d44a438882 0x8a414d4a458a96 0x9ac2a78539148f 0x292e114821c9493)) (q (w 0x2304526c61f0749 0x3143044a4f85c6 0x226407b874114a3 0x294e331811d0236) (w 0x1d0252ac0950279 0x5240c74a57818a 0x104190888b02ca 0x27dc19d4a599116))) (q (q (w 0x47252dc7a513ef 0x1041904a5d80ea 0x275c1d24a5f8382 0x23043d289d78676) (w 0xb8444548c185c6 0x298602180410f4a 0x30c3048a638236 0x1d43a08a5d14ae)) (q (w 0x72c0a04a578922 0x151c2a78a4a8283 0x4ec09c81c08397 0xadc15c87a49497) (w 0x1d406288c094cb 0xb843d248c18922 0x6f40b6804502ca 0x299e2488075037e)))) (q (q (q (w 0xce417080451115 0x258a534c4910676 0x21a2535c54f0a72 0x181a434c5470a9e) (w 0x230452e80c314c6 0x1d424886c70d62 0xff652b83fd07f6 0x181a4a7c06b129d)) (q (w 0x211252bc0c50186 0x295c08e81190e86 0x1d04170848d129e 0x110c0b7816294c7) (w 0xd4c2ce41638876 0x29b60e381c50d9a 0x45c04d80ed0c0d 0x178403280bf0c42))) (q (q (w 0x4c4095859d0b82 0x26c42241178266 0xf1c08e83a314df 0x170436880bf0f12) (w 0x1e263a082290456 0x3b43308a490bc1 0x2fc52b87dd0b82 0xa5c419811d0236)) (q (w 0x16741cd89169067 0xb8c4198133022e 0x20cc09885c0822f 0xe9a419c0c5017e) (w 0x20cc08e811914de 0x1b143a08789022e 0x12bc3ae86cc822f 0x8ec0b881790da2))))) (q (q (q (q (w 0x724522475d8446 0x1e243c086cc8f13 0x216a3aec15d0eba 0x20ce313854b0a9e) (w 0x12ba3c4c15d0f11 0x1b340d481c31482 0xea43ae88330f12 0xe8c16c83330652)) (q (w 0x167408c809b074e 0x1ac422806514ae 0x1d042a5854f00b2 0x225c1fe862702ba) (w 0x191408b816714c6 0x151c2a7879e8667 0x474058862702ba 0x70c45386ca8ebb))) (q (q (w 0x1f74330875d0556 0xccc08e811b018a 0x19140ae811702ce 0x153c3138a63112e) (w 0x45e3a083fd0a96 0xaac0e188a70db1 0xff4314854b0a9e 0x1e7c08b83fb14a6)) (q (w 0x153c06280c30f3a 0x18a40ae87410a8e 0xcce1fe811707f6 0x1d7612881830db1) (w 0x87c11182a704d2 0x46442280e51132 0x151c2a78333023a 0xfec314815d0a82)))) (q (q (q (w 0x1d72199c3fd022e 0xff431485410a9e 0x1d7413986e08ebb 0x39444c80eb0bc6) (w 0x2c408e8119108a 0xcce08b83fb0666 0x1d0e06187430231 0x18243aec0c50239)) (q (w 0xb844a78743108a 0x45c1fd8741091a 0x225c19986468e87 0xcce08b83fb0e86) (w 0x3b42f181231491 0x2fc30485c30c8e 0x47408d8a53018a 0x45c1fd8741108a))) (q (q (w 0x23c23a1c33302ce 0x167c2f181c5024e 0x464032889901d6 0x14e43a180c3023a) (w 0x45c1fd86290e82 0x45e199816707fa 0x17d2199c12d1145 0x123441543fd80e2)) (q (w 0x1d0606181188beb 0x16c23a1c2f90881 0x110a3c4c5bf0186 0x1ee414f482b85c2) (w 0x211617081629067 0x127242dca4d074d 0x225e286849d888a 0x1b8a44cc1c712c5)))))))) (q (q (q (q (q (q (q (w 0x228e21284271402 0xb8445d89d71219 0x23c61708440914f 0x9324ebc35303dd) (w 0x8c2214a418306 0x2c0634a458042 0xb744484a498006 0xbbc19d48918912)) (q (w 0xbbe244834b12fa 0x29aa1a5c44d0879 0xfc41924a53825a 0x2f43034a638826) (w 0xc942094a6b8172 0x45c06f80ab14df 0x1042538ca6b0d26 0xf2c481832507e6))) (q (q (w 0x29c6349811714e2 0x29c42f081271329 0x14e452985c10da6 0x26561ff87ab0a9e) (w 0x29c60328a6b0239 0x29c447180b710d1 0x21a61ff89950b3a 0x21c19d817b0039)) (q (w 0x1945388489095e 0x71c536859d11d2 0xffc43481c3038a 0x5ee0498808803b) (w 0x47408d833b004e 0x6a2434c1170862 0x152c2a7886900b2 0x219a4cac2ab0386)))) (q (q (q (w 0x1b444718867816e 0x151c2a7862d1206 0xd0c1ff86930f56 0x23543684a6d822e) (w 0xcfc536850d0da6 0x45c1a788e907fe 0x4740bd811a91ab 0x11040bdc32905ca)) (q (w 0x5ac0ba88d511be 0x26541a78351135e 0x7433d84310556 0x760d183ff022e) (w 0x290a46ac525109d 0x12342a5853902f6 0xd442ce81c9067e 0x45c1a788e907fe))) (q (q (w 0x740ab815d11be 0x265603885f482f7 0xb6c20988c50821 0x123408b83390676) (w 0x29b630786ca9487 0x213c369811901ca 0x26544048a6b0fae 0x178400e815d11be)) (q (w 0xe0c3d582d307e6 0x45c0bd84110d26 0x127421e4a7387fe 0x1494365842108de) (w 0x7242aa80a1109e 0x29cc1ed895d11d2 0x14e416986d30636 0x1640ab848d0a96))))) (q (q (q (q (w 0x237c52180650b3a 0x1eac349801d02ba 0x45c208838307fe 0xb6c3a1449d82f6) (w 0x237c0ab849d091a 0x5ec209801d02ba 0x9408e401d822e 0xffc00e864482f7)) (q (w 0x17840938880803b 0x1e6c3ee80eb109e 0x127608e811900e2 0x12745358a5311c5) (w 0x7411183ff038a 0xcda24ec1670f52 0x233c187831d1446 0x104c20882450e87))) (q (q (w 0x1674032835114e2 0x1a4c3d58117093a 0x21a2122c01d07fe 0x127608b806506a2) (w 0x9c440c3070679 0x21a404983430c0e 0x10c41ff811d0236 0x22e43694869822e)) (q (w 0x23a40e485390d96 0xffc08b833f069e 0x108405088d49487 0x1a4c11d850513aa) (w 0x10c42aa81a307fe 0x39430740a1822e 0x29ac3eb8119109e 0x185c3fe80a111ba)))) (q (q (q (w 0x1e6c2f083f9058e 0x1044365838300e2 0x21a402c8a430826 0x914218849d0b3a) (w 0xffc369801d022e 0x2c416d88508143 0x240c46782d312ee 0x28407583f30232)) (q (w 0x1e6c0d186930f56 0x104c208838300e2 0x12742ce88691486 0x1ea408b843107fe) (w 0xc6c4a380108143 0x5e41ed82d30466 0x23a4482850505f2 0x1e6c34987ab0142))) (q (q (w 0x104c208838300e2 0x12742ce88691486 0x45c122843107fe 0x18b4208401d803a) (w 0x91608b80a1881e 0x3216dc30f060d 0x292408e41a18342 0x1e6e17687fc893b)) (q (w 0x3943ee8a6d109d 0x1ac36980030236 0x46a428c01d07fe 0x21442f0886981da) (w 0x761ff801d00d6 0x8842aa81f51331 0xe241be81570872 0x103c3fe81c1109e)))))) (q (q (q (q (q (w 0x253c02080f70f52 0x151c53580bd1206 0x46c08e80b10922 0xd0c00e88e10f32) (w 0x1eac1ff8693064a 0x296a427c1170692 0x213c24e8607004e 0x47408d80930922)) (q (w 0xffc00e879911c2 0x243c0138606909f 0x46c049884f0676 0x12441ff8799023a) (w 0x20b200ec01d11c2 0x215a3ccc2290a9e 0x2482023c0470092 0x1f8c31e40498ab2))) (q (q (w 0x184c33d47e38e46 0x213e07781188cf7 0x214632284f30d61 0x1a1a42bc5670e15) (w 0x15ea46ac5a903b6 0x2486375800d000e 0x251e0ea81cf000d 0x199a4ccc193031d)) (q (w 0x1e42521c0110fae 0x294e333800d000e 0x29ae00680070c0d 0x472536c2910f21) (w 0x1eca538c0bd00de 0xa443224a6d94da 0xa544aa4a738cc2 0x1f1c149861a92ab)))) (q (q (q (w 0x123c0b247c792aa 0x1d453ac1bd0372 0x9e40c987c714e2 0x6ea3e3c2a90472) (w 0x34003813b0272 0x204c2114a7782aa 0x294c2488a7714e2 0xa5414884191486)) (q (w 0x8e411987c713fa 0x1f1e1f586448847 0x6f40dd803b130d 0x9e414a84189027) (w 0x4452949879466 0x28f40e7861a9487 0x97a53cc2910526 0x46c0d78069027a))) (q (q (w 0x29ee3eb815514e2 0x9842a980751495 0x29c407b813b027a 0x73c0aa87d714f6) (w 0x17f415082390466 0x81a53dc42314f2 0x29f6132825f0a4a 0x3dc40580bd12e1)) (q (w 0x10640c887d714fa 0x29fe05e887c92e3 0x6443eb8a7d1426 0x29ec4b88295147a) (w 0x108c1508a790bfa 0x204a211c2390466 0x4453b45fd946a 0x17f62fe826492e3))))) (q (q (q (q (w 0xfb44314a35830e 0x218a53cc27514ef 0x443c74a7b8a76 0x2a0633f8007001a) (w 0x1d5251fc48b147d 0x1e3a541c4c710f6 0x122c0dd4a8580de 0x2a2618b884c950f)) (q (w 0x1f4a545c4ab095e 0x1f8c31e829114e2 0x3d408f44238846 0x1bc0a347d38172) (w 0x1a45424a8d80d2 0x3d407b878e950b 0x2a46148863c951f 0x9821ebc3ed07ad))) (q (q (w 0x5b40dd4a93841e 0x2a4432c4a9582e2 0x2e43be811a9523 0xa341478119017a) (w 0x8245494a978846 0x5c40b681b89527 0x18ec5388a129533 0x108c146828b0e46)) (q (w 0xfac2f84423952e 0x3d430443eb87d2 0x16ca391c66301ee 0x131a54bc5d5024a) (w 0xf8204fc553013e 0x12ba54dc54f0a86 0x1ce43364a9d901a 0x1cf639e8a90953f)))) (q (q (q (w 0x2a46037806914d9 0xa444fe4aa1823a 0x3145504a5394a6 0x73c0dc818914da) (w 0x8d411d8a9114a6 0x12441904aa18e7a 0x199a552c00b1547 0x2a9e00889fd0522)) (q (w 0x2a8655080751549 0x29b40e7818914e9 0x474061802514a6 0x8d411d8aa100ea) (w 0xa4c31d4aa18e7a 0x2a8655089550eae 0x592552c2c907f1 0x12440e04aa99176))) (q (q (w 0x1040218a991552 0x46c06180c514da 0xa44149861b023a 0xa44149861b00ea) (w 0x2aae03a89549553 0x5b40b28003031d 0x2ab455581be955b 0x18ec4aa84230492)) (q (w 0x584533818e9557 0x9245558075037e 0x2aa4550863b12aa 0x18ec4aa87c90846) (w 0x77454f4a679552 0x255439e854f14ce 0x2a8433883b50c76 0x299e2118aa90b6e))))))) (q (q (q (q (q (q (w 0xe8c08d80c31521 0xf7c1f1836501ca 0x150c539866b0602 0xf9c31d89550a9e) (w 0x197418488a9081e 0xafc0a043018cce 0x14ec11884491172 0x77441b88be8283)) (q (w 0x199432d81408463 0x19ac180833f0bf6 0x104450788a88283 0x8c433681410826) (w 0x197412484d509a6 0x255421185b70cce 0x111427e873d0c76 0x19c4111854909fe))) (q (q (w 0x19cc29d8aa11552 0x22e433541419552 0x14ec10782a90386 0x2a4408287408463) (w 0x5b415481bf0512 0xcfc118824703aa 0x108c124840f0826 0x1cf431d89551542)) (q (w 0x1d02082caa90ce6 0xa24548823181d6 0x7540b682a9037e 0x108c5508249048e) (w 0x1cf4554863b12aa 0x299c0a08662857f 0x41433641419552 0xafc10782a903ba)))) (q (q (q (w 0x5041d4863b12aa 0x2aa453386630e7a 0x104418c8110820b 0x3ac084414187e6) (w 0x25542488104857f 0x29d2082caa90c76 0x1e4402083019532 0x47408d80c3018a)) (q (w 0x4142ca81db00c6 0x1cf4554863b12aa 0xf7e12a82a8820b 0x52224c0f50e81) (w 0x134e037806300d2 0x13f611a823b000d 0x1bc542828d0ef9 0x3143f245fb8346))) (q (q (w 0x11242fd811d0236 0xaa412b85548ccb 0x6de33281b7035e 0x9741ef81b10aa9) (w 0x41433281b70236 0x29542a98260836f 0x29d41508a651496 0x46c54c80c501ee)) (q (w 0x41422481b7023a 0x6de082866500ea 0x1f8a12bc36d05a5 0xa5444e43df836e) (w 0x199611d823513fa 0x236450982951015 0xaa40c88a7d01ee 0x199413c82350892))))) (q (q (q (q (w 0x1d061ef8105036e 0x1df631382950c89 0x1f9640582950f65 0x18a631482950c8d) (w 0x1b4a405c525143d 0xfae1f585e107de 0x20de2d684d10b51 0x3dc08d803d04c9)) (q (w 0x108c54987a0913b 0x2556082874107be 0x255415481910319 0x255600183df036e) (w 0x163a42dc52510b5 0xef42324a0f890e 0xfb45174a1f81ae 0x287c14a85d70cae))) (q (q (w 0x1d541ba84c7141e 0xe9c1d2837b0efa 0x9a42a7853b0aaa 0x18dc1eb8634943f) (w 0x287a517c5d50c72 0x3bc42d895504a6 0x31408e81190046 0x11243a083df036e)) (q (w 0x236c1fc43df820a 0x1f0c3f24741881e 0x4140db83df0892 0x195c1eb865287bf) (w 0x28bc14a85d70caa 0x25560c6825e87af 0x21da50fc209029e 0x21de1d985490a76)))) (q (q (q (w 0x18ca533ca970809 0x1892319c651052a 0x632539c643052a 0xd9c54d4a919492) (w 0x195c32983ed152f 0x21dc31a4a998bae 0xa542d986370c72 0x2a4413085251532)) (q (w 0x287c07280ef0efa 0x1f8c0a78209046a 0xf7c2118a4914e6 0x17541f68a9a943f) (w 0x2a4631c80e501de 0x2a6608d888d04bd 0xd9c20c81911522 0x1494154863502e2))) (q (q (w 0x22341314a9f8c46 0xf3c3a0488d8236 0x2cc06b89e508ca 0xaa40b882470832) (w 0x1f8c211854f0a76 0x5c40c884189543 0x2a8410382610552 0x2a7c446809301de)) (q (w 0xf7c5248a730fc6 0x1df43118423143e 0x153c1d883f68833 0x131426b832487ef) (w 0x1904191858f066e 0xd942aa82950c96 0xfdc314848d1536 0x96c1038a110aaa)))))) (w 0x24c072877d0c66 0x48450980270226 0xfde14a80ef0bae 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(14,14362075223),(21,136127569817955574348880391086603411529738),(22,106115355795602),(35,16616688715103144019930474951534026758),(36,37783285803525794504884283),(79,9003105614084372316335),(80,1121521666642116802),(86,8117522241875204046988),(89,132504104689837),(90,136904298856649),(96,8412710709141305884866),(101,136355885326525),(102,8154415755863763951803),(107,8855446067811665559598),(128,121508115734677),(130,118209983750207),(131,121508719665298),(138,84672462856331),(139,1835103),(155,194620672491619),(156,873790146729820294),(157,873792345753075846),(158,873796743799586950),(159,124804368777350),(160,1013422628717961364),(161,873791246241448070),(162,873793445264703622),(163,873797843311214726),(170,107214464712872),(177,8781690634857772073094),(178,126455112851590),(179,12885680192),(189,11208343687),(191,2170465435547780508135207559380998),(198,95669055742090),(199,102266125508746),(208,4787213223945863495938016134922379),(211,5276264235128024588330),(217,11879637135),(219,118209916559423),(229,3505174138220519301142),(230,38689795484596856347164689),(249,38690238422653799192395856),(254,9224493566767821971637),(255,9003105606938620502163),(257,102266662445202),(258,133053390684339),(259,133052988022930),(262,75567014405474952301674706),(272,4353697344013394558998),(280,14429692051),(287,1121523315305160857),(290,1121521666306359391),(292,136351858401432),(299,68916704768357243050016915),(351,846763051541749900),(363,37783101309055213106634781),(365,14832722058),(367,9187550532427432255689),(372,71939572733229025312964802),(375,132504843001998),(376,9187564047074940551344),(384,6826088037025628405894),(386,14563532854),(387,13691871370),(400,8781487944834846146698),(401,131406740676746),(402,1026944424327389378),(403,1076484020496949458),(406,12013715603),(409,4169392038360845066257),(421,9187564047074940698790),(440,117661972979858),(441,1089988771796639890),(442,133055135768722),(443,133055269986450),(444,136904298954965),(464,7969961822627082592394),(481,9187505488733838868674),(490,9187505488733100589209),(491,74962329823950787431620668),(494,12550643854),(495,14429921343),(498,968389378673074311),(501,10469777501),(506,15034196124),(507,186345845349966823891526695418689788793162455706705937),(510,130857387507847),(524,56826413437432737292607534),(525,118211795427475),(526,194621209362531),(527,15436898498),(528,16242204866),(529,12416393279),(535,38690238458685343916367901),(536,16040861791),(548,14429937811),(549,8255135798),(551,132506654998729),(553,136902151110809),(557,1117024664621465768),(558,616567288431679170618536394952),(559,1117020816129196200),(560,1117024664621220008),(562,1094498417932353582),(563,563012083009732682),(564,36876296268389996135145519),(565,36876296263881447094837295),(570,16108069036),(571,130307430523052),(586,174245343525708220499559552772610842132568),(589,2048241),(590,117657945882763),(591,16644628599),(594,9187577559523492823249),(602,75262753565505164088434734),(603,4280162592940209135666),(608,7379494858986439647366),(617,96217066496016),(622,134706416525492),(623,136355885252788),(636,1085498367650955467),(638,9187505475537685807239),(661,38690238463189494776291388),(664,3579091738698311016477),(693,14351864145614343323654),(694,6604465837232600956950),(695,14942159955973048975366),(696,14315123789751604543522),(697,15089887040847405711394),(698,3187043),(699,1035908187906162790),(700,11745312907),(701,1089951383434608754),(702,10403078286),(703,86322065752118),(704,15052993570294320398402),(705,1080944184179867760),(706,702641815480746012),(708,1116972981198831736),(711,1884387),(712,1013428126947156118),(728,684627416971264024),(745,80273610948714),(761,614091106047866530116069318856),(762,127007552815239),(764,689126618283065398),(765,864787345521631295),(766,619041957887140688030858600618),(767,3948031106177258872846),(768,136355079839911),(770,1204366),(771,80273610948698),(772,1008886590141939808),(773,1013428677844312214),(774,562985691509096496),(775,4612167936026263920666),(776,4169256927072885227558),(777,563003285842886688),(779,1071980420601061574),(780,98967590600828),(783,133055471313042),(784,118761685926041),(788,123156980039743),(789,127008090284179),(790,9187505493132019638466),(791,9039931538342447481026),(792,38689205319407381120229393),(793,131953073193023),(818,9187347845151943131199),(829,7084112727590109184032),(844,4243165518152532975642),(905,864786795631353905),(906,1026942225639678146),(907,130855441342606),(908,36573806500493921026777110),(909,131956831797359),(910,38688024583651682209234961),(911,8412692696941886718105),(912,1121523865061171369),(913,1008891537675518010),(914,38689980154717171209453627),(915,38690127764709004070862910),(916,614090803816416130059610947782),(917,1071975473000087687),(918,1026940026280878283),(919,71939498959765728111640718),(920,1026937277300359313),(921,33249260347934903160397866),(922,38689795484596856347287584),(923,1080949679992873053),(924,4169401061505165893649),(925,1523835),(926,12886425663),(927,131956831281259),(928,123709555376284),(929,41376846315334957961766270066295447694),(930,16643973207),(931,16644751479),(932,16644882551),(933,33249407921889691860066318),(934,896295497529737232),(935,4888650044064862661540323073261762),(936,13624262795),(937,990898033444233364),(938,136355885252793),(939,102266258841646),(940,1130536013192077488),(941,123708615737489),(942,14429569159),(943,4612231016111619637304),(944,102266997989522),(945,1085498367919587553),(946,614091106047893552814687387848),(947,102814136188982),(948,123709018415257),(949,16175079640),(950,14429659278),(951,14429667481),(952,37782510954694209209368605),(953,84672663699510),(954,1433754),(955,963850593868234838),(956,1013428123927216264),(957,9597009966),(958,11677679679),(959,4722929468561154244640),(960,132504104665257),(961,132506252411081),(962,12483256378),(963,123153960140865),(964,5608490317826732245016),(965,14362312799),(966,80273610948732),(967,864771402066083904),(968,837749804301860922),(969,837755852756664378),(970,869296995013394588),(971,127008023118026),(972,37782437037095381020942361),(973,1035947225669755014),(974,1008886590477484128),(975,6825826766117115576342),(976,1116998823077904536),(977,131404524945454),(978,13557612719),(979,132506252296390),(980,14362075190),(981,15369683039),(982,614090803816416130059611087046),(983,64080595611984007657504902),(984,117660630048832),(985,80273610948662),(986,8781442908839042203787),(987,106115489980589),(988,1117010368217661497),(989,1116975727226069046),(990,1121530462063755417),(991,1117015865775882297),(992,1261707),(993,1532043),(994,869293696008290350),(995,53332555513885),(996,130853696299178),(997,4722929499351238279228),(998,963869287847886934),(999,869293696008290367),(1000,123709622001783),(1001,102814606057614),(1002,10336018579),(1003,12550611091),(1004,137455262802098),(1005,15101091935),(1006,102814740168794),(1007,96217603424395),(1008,14430003350),(1009,12886327359),(1010,783706608773414975),(1011,12953518253),(1012,11745312918),(1013,136352327721024),(1014,136354475204704),(1015,1085473625686343855),(1016,136352327803005),(1017,9187528005075795230806),(1018,136354475286653),(1019,529875212224760240690902196250),(1020,15101173935),(1021,132504104698029),(1022,1035945575462789254),(1023,71939498995794525801742534),(1024,1126033512673812693),(1025,8154433764214355206280),(1026,954867036932235413),(1027,85766269542459),(1028,963850593868234847),(1029,1094478076094660755),(1030,8892357587952331268290),(1031,137455262802130),(1032,1071959527463968907),(1033,71938244396500788295458962),(1034,614091106047893552814687125672),(1035,16107036775),(1036,16711983288),(1037,1085498366644265136),(1038,16107552879),(1039,702630265709109302),(1040,123152752181295),(1041,123156980162656),(1042,123155772080221),(1043,1080987070167130256),(1044,45943350546417413804965905),(1045,1071983720075550886),(1046,4611978786491785805853),(1047,15101296841),(1048,15101239507),(1049,5030567478075590503226951418118176),(1050,36876480528639309231087642),(1051,1089950282781990928),(1052,8892402601955956195497),(1053,37783396483988588099002448),(1054,7084382987553988771984),(1055,118761685803158),(1056,126449877377063),(1057,38690238463189494776291420),(1058,8781690634858912923782),(1059,851282596570955932),(1060,12953493680),(1061,37783433399996382318174270),(1062,15906472108),(1063,12550643862),(1064,14362271834),(1065,963856087936098331),(1066,10335953035),(1067,131950053392449),(1068,8596759265629327753272),(1069,9261233907786281304210),(1070,55617118538808251510825103),(1071,977373487780929670),(1072,1116998267818156087),(1073,4722929494952654897212),(1074,1071971070658068615),(1075,36574359866791184122036249),(1076,10537255051),(1077,102266461053066),(1078,5030567478075590503226951418216480),(1079,2776770848967992793961636349407734983503085600),(1080,1116976274834137143),(1081,9150422825756194070571),(1082,35667111987164711735386134),(1083,37783396492984789552783385),(1084,1085492868750647490),(1085,1126033512673747122),(1086,1228935),(1087,38690090632502035633012768),(1088,1071968874788929674),(1089,1116999922856960055),(1090,33249260347934903160397838),(1091,5571448169104933314598),(1092,1071960626908471438),(1093,8781686103218718883974),(1094,75565021909394467344015498),(1095,7121204400513036157064),(1096,132504641192071),(1097,481939042574352426),(1098,6973445756352802979872),(1099,616559428347356908882406244400),(1100,316946804609817446647224074265),(1101,35666521691354353029759001),(1102,137451571470475),(1103,130855843971247),(1104,8006823787225169404044),(1105,15369691238),(1106,1080943079768596527),(1107,8781690635958424354958),(1108,8412728726839155589314),(1109,9150449786876590481433),(1110,75264635363109006095352008),(1111,8412728725739308417174),(1112,14161199251),(1113,123709488177302),(1114,1163291),(1115,1080970025589129360),(1116,4722929494952654798896),(1117,127008023068814),(1118,7084252354570109820987),(1119,8892357587952868188354),(1120,125358755405959),(1121,4243174525351855054870),(1122,8412710712439840768194),(1123,13960298671),(1124,2048231),(1125,508963938873507888),(1126,1085498367919530160),(1127,9187505493132019597506),(1128,37783433413511580656353362),(1129,1121515066820534441),(1130,8929021365024385925136),(1131,515043508832489561450664263814),(1132,1761415),(1133,15101264077),(1134,1117016417008984216),(1135,126458199326815),(1136,117659421892654),(1137,117657945497624),(1138,38690238463185095252992029),(1139,1089989871509602502),(1140,131955757547615),(1141,12885958753),(1142,1228939),(1143,136902151209113),(1144,1071984270166909094),(1145,136905573990569),(1146,118211594494102),(1147,123709823754385),(1148,38690127778220902934364222),(1149,4612217503663067455550),(1150,36876480672772091640733722),(1151,103916332540050),(1152,4464404833902378024992),(1153,8412728726838417309849),(1154,8892402627797969510608),(1155,4888650044064862643525923624059053),(1156,16309403835),(1157,62871522110316104501043340),(1158,127008023134358),(1159,130855843618955),(1160,900821639964467334),(1161,8781690622759385776263),(1162,130855843971217),(1163,1228945),(1164,9224493566767822201045),(1165,4722929486155488100384),(1166,38690238463189494440665179),(1167,38690238350587407785787421),(1168,8929034874177625145458),(1169,55919313100224310939861132),(1170,10335993995),(1171,127008090284167),(1172,1035947225669755031),(1173,38690238445171796456726590),(1174,37783433278372801751171101),(1175,8892402621749313249456),(1176,130855844003975),(1177,86321730314382),(1178,6825871834553210798184),(1179,12952477745),(1180,128106058088617),(1181,5571448169104933314610),(1182,1071976022286106825),(1183,1071980420332617929),(1184,9224214307853307166858),(1185,616567892894588977933727752392),(1186,1121520017039089872),(1187,8412584591307564245127),(1188,8892402627796627038377),(1189,1071983720075149447),(1190,1121530463808970968),(1191,15973531787),(1192,1116928445541433369),(1193,3468402267055859392541),(1194,56826413405907541311045770),(1195,15101239504),(1196,1126006022265520285),(1197,127008090284242),(1198,9187564047075276284112),(1199,37783433399998032659595326),(1200,16779190503),(1201,38688024583651132520529945),(1202,123709555384477),(1203,4353868498943659786262),(1204,8781519470032237764750),(1205,38690127728669760617431095),(1206,614091106047866530116069327048),(1207,68915929865480813025755282),(1208,71939498793112749145948328),(1209,1121528813870309581),(1210,1071983719337296076),(1211,130855844020422),(1212,41377110018846246454928697825842249922),(1213,963853893275631759),(1214,1085498367650955468),(1215,9187573055923462873301),(1216,1089998117913944265),(1217,9187573055923462799573),(1218,106114483200145),(1219,58337644507937817933185087),(1220,119311374639255),(1221,16175079644),(1222,9224471048769685340372),(1223,123708816728209),(1224,9187568541327712329912),(1225,9224241334399142314138),(1226,15503851655),(1227,9187564043226448634064),(1228,103916332474506),(1229,1085494518957662409),(1230,38690090857708407898202174),(1231,873792346357121158),(1232,1121523863249158325),(1233,10067517575),(1234,38689869474257676955795515),(1235,36574175435380891769315345),(1236,8781591540269250101386),(1237,71939498950748630030598279),(1238,1163287),(1239,8855306451275415355536),(1240,132504104698001),(1241,4722803379867624931353),(1242,8412728729037172129949),(1243,316950433490470860305430569052),(1244,1949819),(1245,1071983720075436198),(1246,136355885252797),(1247,1040450275608019079),(1248,9224462010780346433682),(1249,8892357587952868163778),(1250,8892402619550289985737),(1251,8265118743802924302488),(1252,38690238350587407248916509),(1253,5719040136093387677746),(1254,132504104665233),(1255,9187564041576107311298),(1256,118761685827719),(1257,71939572746743123132629186),(1258,8781695141208057561256),(1259,72845492235592665281167528),(1260,75264524651118265860980930),(1261,75264561580636860640370904),(1262,9187568552323634102473),(1263,130855844028555),(1264,9187568545176003158217),(1265,134706416484541),(1266,1013427025824710702),(1267,133606837903547),(1268,1094493471136465043),(1269,22747306794745796968203050523316419566357688311840),(1270,7121294485150973870134),(1271,102266997989527),(1272,1094501717473673363),(1273,9224493566766748229813),(1274,38690127728674708889518135),(1275,1071968325033115786),(1276,1261713),(1277,1071971074080858251),(1278,98967590600758),(1279,8892402596457995182222),(1280,127558852821207),(1281,95668787273871),(1282,95665095827510),(1283,6936754980772325261457),(1284,8892402596458196713614),(1285,119311374639250),(1286,16107036726),(1287,16175194339),(1289,102814740168758),(1290,15101296785),(1291,106114684625049),(1292,106114214731921),(1293,106115490029721),(1294,106115020071065),(1295,56826413437436587127529535),(1296,106115221594269),(1297,7674741834561635860620),(1298,869298643206905910),(1299,8597119583838369095820),(1300,128108541042822),(1301,75564800543957036742049947),(1302,4722911482202137550904),(1303,614091405917804850639836512302),(1304,8781690607368437842089),(1305,869298644482064438),(1306,619041957887140688030858600621),(1307,66498447057536491931697290),(1308,4612167953619255418909),(1309,8781587013030525321270),(1310,869296444452053046),(1311,74962293209726508034547885),(1312,36876185380734129878220847),(1313,8412553066109837049914),(1314,1071983720074961031),(1315,38688024583653881769361433),(1316,117657945956491),(1317,71938244391981243870298246),(1318,8929192521607073153170),(1319,1089989317391171719),(1320,8265109701964690702432),(1321,6862999537922155364415),(1322,873796744135131270),(1323,118207634554970),(1324,71939572607110090650140806),(1325,1071965574710542474),(1326,1433750),(1327,8781487944834846253198),(1328,71939019155237287473799302),(1329,8412728729038245871773),(1330,1597615),(1331,3529525554271551641152215610753070),(1332,7933036796634398285958),(1333,8412526040113757700186),(1334,837749804301860927),(1335,1026944424595849410),(1336,11745304711),(1337,117659421818943),(1338,6494042137350315819142),(1339,38690238422652148850851869),(1340,38690238422652148850892829),(1341,4612194984015327387708),(1342,6936818043812565958802),(1343,1253511),(1344,864790096045736000),(1345,9224489063168194584754),(1346,864787345521631296),(1347,1085464278964977830),(1348,15906513068),(1349,1085498367650693292),(1350,873797845257437327),(1351,864793943195304000),(1352,56523702232029540366409774),(1353,1126002723596443818),(1354,1071958427885191337),(1355,4243165518152533008410),(1356,58639839069347828907303050),(1357,414381199000592410),(1358,596759038582136557562832109744),(1360,4929091055666235389037331492626478),(1361,837765749099577482),(1362,121509726724252),(1363,6862999537922155372607)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195c32983ed11f9 0x175c1fb82610a4a 0x1df454c80e501de 0x2cc0c881e10b26) (w 0xaa40b8824713fa 0x106414a86410b6a 0x1f8c2a78543143e 0xf7c2118a4914e6)) (q (w 0x97c04a8a7c87ef 0x284c1fb887c8833 0xda402380fa91fb 0x17dc31f81211536) (w 0x15a00bc0170c92 0x17c04080870632 0x28b426a80170b26 0x5dc1f686550766))) (q (q (w 0x28cc32b84fd02d2 0x23f413482a104f2 0x284c07785d70c8a 0x1f8c29d80e501ee) (w 0x16d41ef8a730446 0x264a00bc64b0846 0x9a41eb80478a4a 0x9ec524864114aa)) (q (w 0x9e4332811b003e 0x1f8c00b811907ee 0x5e3be83df0846 0x153c29d83b114cd) (w 0xf7c53984230b66 0x3ee00b829501de 0x2a840a7818d1525 0x1194163882f019a)))) (q (q (q (w 0x27943f180f701de 0x33600b82950a76 0x29cc0668a970c69 0x1df414a80e507be) (w 0x33607d8629002e 0x149431a83671521 0xf7c5398295019a 0x18e2066c0170efa)) (q (w 0x1df42ea80cd07da 0x33600b829501de 0x9ec52a8047145d 0xfdc00f8269096a) (w 0x1f8c08c811b1492 0x5c14a862307be 0xa5431380cd0846 0x22744464017802e))) (q (q (w 0x1f8c13b8986808f 0x29544c987e2819b 0x193a07dc7e50026 0x5a629d85d714ee) (w 0x18dc1b4c9e30a11 0x18d406b887713ca 0x18cc0b482950b66 0x3343e781e902ea)) (q (w 0xa9c134827b04ee 0x2e407d85250556 0x5c3f1854f0a76 0x1f942248a730efa) (w 0x7c08d40fb8232 0x1f0407d41698232 0xd9c31a40fb82d2 0x153c06b8a9108ca))))) (q (q (q (q (w 0x5a607d877d0fc6 0x279416383f9105d 0x153c29d80d702d2 0x35e07d80ef0fc6) (w 0x1554266848d083d 0x2a6c1b283670ca6 0x175c1f682530012 0x31453980d7052a)) (q (w 0x1f94072825910fa 0x3340f480f701ea 0x5c15587cf01de 0x3ec3be87e304ee) (w 0x5e3f18017054e 0x33615482550371 0x296a06bc277054d 0x9740e040fb8922))) (q (q (w 0x6c454941698aaa 0x9dc1538a5b0aa6 0x9c01280cd128e 0x29c408e85b90b8a) (w 0x5c03780030236 0x29c42da40cd851a 0x46a066c017019a 0x1a42fc41b19426)) (q (w 0x6c612580170362 0x16d212ac17301b5 0x46a0d8c0cd0362 0x29ec2e9425d81ee) (w 0x9a413b87c507da 0xa9c0ee85830346 0x1e3c155811b0fba 0x16141b3c01704ba)))) (q (q (q (w 0xf5e21187d304ba 0xf5c1fbc075002d 0x107e07a811a87af 0xa341eb825d0b61) (w 0x107c1fb80cd0362 0xc7402a40cd87ee 0xf720d8c109021a 0x33606683d787ee)) (q (w 0x27f21fbc3f70235 0x296a232ca81051a 0x12d608e802701ee 0x5c24880171426) (w 0x12d40d187a289ab 0x1e3c00b84d5051a 0x5c2fd84d5051a 0xfda26ac3f701ee))) (q (q (w 0x124400b806f096a 0x6dc1b344b5802e 0x32400b8113018e 0x161426a8297019a) (w 0xfdc07b83d7096a 0x33452e8016819b 0xb1c55240cd883e 0xd9e04a8118836f)) (q (w 0x20ba1ebc3eb1049 0x1d406643f7836e 0x8ec1554017802e 0x149404d84c8819b) (w 0x5840df441f9016 0x1494210843c896b 0xd5c1ae82d289ab 0x7c01281be8bab)))))) (q (q (q (q (q (w 0x6fc01e818e8bef 0x5c40b68149152a 0xb04406844e8bf3 0x121c255444f8592) (w 0x121c22f45fb889a 0x1422311c4ad0962 0xd7c16946278476 0x103c1c487408c53)) (q (w 0x7ce2ac81f28c67 0x12ba324c4550879 0x53c14346658912 0xc3c4bb4285850a) (w 0xa1e2a982e90ffa 0x1fd437085610e21 0x23ac3c3867c8efb 0x1e8e21180de8f0f))) (q (q (w 0x1f1632a83b30b69 0xaa4134852d0cad 0x8d426789fd039e 0xbd428685070476) (w 0x103c1f385430a76 0x123c45645438826 0x2222251c5070946 0xaa425187cf80ea)) (q (w 0x142c11a89fd039e 0x150c169838911e6 0x192c46d8413081e 0x65c4fe44a38c82) (w 0xa9c155821702ea 0x190c082850b0a1a 0xea425186470762 0xa4c30d828b0c7a)))) (q (q (q (w 0x1182251c2910496 0x30c4cf454385ea 0x22bc4ad811b1116 0xdf446080750922) (w 0x75451281b705a6 0x236c20782a70556 0xed43218647020a 0x16d425186550f8a)) (q (w 0x18f432586410c36 0xa4c145824b0752 0xecc2e141058522 0xec436f43b3875e) (w 0x16fa1d9c3b30b9e 0x18ba251c6b3076a 0x104c46d840f05ea 0xecc25186c08c5f))) (q (q (w 0x1b641d885c88767 0x17341d886dc8947 0x1f4e01e81ba8f8b 0x85c3d1850b0f75) (w 0xea432389fd042a 0xaac0e781d5054e 0x92c30d873d0846 0x1e8e08282910526)) (q (w 0x76c3ddc2f70065 0x103c155880303aa 0x108c538873d0826 0xea43d1861b0fcb) (w 0x41414882930496 0x1e8e0368a68820b 0x1e0a3e9c7d3037d 0x292a3fac2c71206))))) (q (q (q (q (w 0xb1c177480b8186 0xb1c183871685df 0x20be22c8a8a904b 0x13f400680110ba5) (w 0x21de11d82350dca 0x19e2446ca650271 0x155244ec643051a 0x23144bc48c1891e)) (q (w 0x7a40f189fc91d7 0x7840f389fc91fb 0x10441db832492f3 0x264e4548412930f) (w 0x278e40685d503e1 0x1d2a4f2c4830aa1 0x2f43d9474b8906 0xc8430d4a118172))) (q (q (w 0xf6250fc24b0526 0x10821ecc2c7059a 0xe3400e4421857a 0x10c62188116803b) (w 0x45a4c4c3991311 0x10a423b47db8fb6 0x2576243895c88ef 0x302462c2b91189)) (q (w 0x15743bf40c18576 0x22e62ac88b88eff 0x7f24b7c01112dd 0x155c3e541fd8a4a) (w 0x218e2ac88628f97 0x28c21ffc3ff1185 0x2f44d148c3891e 0x13562a984d4945b)))) (q (q (q (w 0x294a415c48d1055 0x14544964a2f954e 0x277616589dc925b 0x185a234c52108d1) (w 0x203c1064617859a 0x239628b88e4841b 0x222a4dbc519136d 0xc3d14a318922)) (q (w 0x226614688988f47 0x18ba422c48d1089 0x4ac3b8462f884e 0x20be0a4882e8ee3) (w 0x241a47cc55711f1 0x155c217490782a2 0x294e2ae852c885f 0x26aa4b1c28d12c5))) (q (q (w 0x122c2aa49ab8012 0x299e2b38a7894bb 0x2962534c5610811 0xa3c39a4a598922) (w 0x12562a5849494ef 0x225a53cc5570aa1 0xa2c4f548978ab2 0x21be243886e8517)) (q (w 0x25ba4f5c3fb0809 0x80420f496f82aa 0x11a62418468883f 0x25d24dbc55f136d) (w 0xfec2984975891a 0x14c624688a687f7 0x2262453c151147d 0x144447c48998ace))))))) (q (q (q (q (q (q (w 0x27262ad89c891f3 0x29da51fc07514b5 0x14dc24a45678ace 0xa2e2b4828a892b) (w 0xc1a437c56910dd 0x199c5214a5b8086 0x21ec26f84c69487 0xf9600f83e494ef)) (q (w 0x19cc53dc27514a5 0xa9c0ea89ec9523 0x16d42eb84230556 0x14ec204812f0252) (w 0x1bc39e81050a9e 0xa4c30d80630b26 0x6e24f6c2910496 0x31c52480251332))) (q (q (w 0xaac154842307be 0x6e608e811b0126 0x4a44e443df8e7a 0xa9c51285d70cae) (w 0x76c2c9854f0846 0xa44149861b03aa 0x1944414824b0e7a 0x153c0ed81dd0b26)) (q (w 0xa4c30d873d020a 0x1cf40dc82910496 0xa4412582930c36 0x6e6148864713da) (w 0xa0405380eb0361 0x268415340a78016 0x9450f41b1846a 0x12441c680c71492)))) (q (q (q (w 0x181414882930c36 0x29845364829823a 0x18144148643018a 0x1dec248811d0236) (w 0x92c14882930c36 0x124416a894e9053 0x36c0588a110726 0xf4401982150c86)) (q (w 0x1f9453882a70782 0x75451788290846 0x153c2a481db039e 0xa4c30d873d020a) (w 0x41612581b90522 0x186c082877b07bd 0x416148824b0526 0x21aa0dcc2490549))) (q (q (w 0x6fc1efc1c1008a 0x186c19f84910672 0x414148824b0526 0xa421b8a288e7b) (w 0x47451d811a8fcb 0x1cf4248833b0052 0xcfc14882930c36 0xa44149877b020a)) (q (w 0xa46163884c820b 0x12aa149c8cf0825 0x117a39ec4270852 0x20943fe42918522) (w 0x209609285da8ef7 0x1182409c0411025 0x1042230c43d1376 0x1a44344829918a))))) (q (q (q (q (w 0x2666031811c90d7 0x22424ddc44d0a11 0xf9c3e5489180e2 0x340088a4a9393) (w 0x73c0ea8155128e 0x340088588928f 0x259a4f6c6ef000e 0x1344361496785aa)) (q (w 0x24c4aa4a1f8d7e 0xfb43e549558016 0x29861f988a89477 0x1bbc37584d10de5) (w 0x1e34268892094db 0x1c00680110b12 0x4409f4a6d94da 0x2a562128007001a))) (q (q (w 0x1c1a54bc0110271 0x117254cc70b09a2 0xadc19a445d8712 0xfb443149d393a6) (w 0x2a7e1f488629537 0x97a550c27510c5 0x1432552c27b01e2 0x2a2a553c2f505e6)) (q (w 0x137428642918522 0x115611d84550a12 0xaac20781731005 0x189c11a8a949553) (w 0x5c2db46278a12 0x17fc2e44aab820a 0x162c22481c90b6e 0x1ac03285cb0b62)))) (q (q (q (w 0x24c419c876500b2 0x231c2d987970b8a 0x22a4462831b0862 0x16f42e288e3077a) (w 0x238a2ffc4f50816 0xc9438a837d12b6 0x2ab608b85bd0b8a 0x1ac454862b0b61)) (q (w 0xb843cb833b061e 0x123408b85bd0b8a 0x2ab64718aad132a 0x104a557c2690f95) (w 0x45c4718ab1877e 0x173c2ff84129567 0x22322ffcab3022e 0x46c30280250082))) (q (q (w 0x1d40de81bf023a 0x232c0e181c90b66 0x250c19385cf088e 0xe241be858b11c6) (w 0xc941a887150b96 0x17fc19f8349069e 0x16f42e28aad0b8e 0x3143c445ff822e)) (q (w 0x442d8488d871a 0x171400385c5001a 0x3400385d29197 0x4ea556c6e50022) (w 0x942559c011000e 0x120c37a4ab5820a 0x1d5c0004ab7890a 0x1d2e082874a8eaf)))))) (q (q (q (q (q (w 0x18ea55cc1051481 0x20d255dc105052a 0x7a406648358a3a 0x2afe24389d4957b) (w 0x14643354ac1889a 0x13c437c45198a3a 0x2b0e2b085508a3b 0x3400880070c11)) (q (w 0x16140948014958b 0x340088007158f 0x4a4092858a9593 0x43401c80549597) (w 0x63c0de40558222 0x2b360068014821b 0x100a562c6d51589 0x10041da8561022e))) (q (q (w 0x4400385768ac3 0x2482567c6e3001a 0x45c2a849218022 0x2b4e243843c95a3) (w 0x93a024c1050091 0xe143aa4ad5820a 0x2b5e00f81188eab 0x2b6627684f30d7d)) (q (w 0xf4c285862f0a19 0xbdc03e80328c5f 0x10ac213850680fb 0xf401b81a095b7) (w 0x22943898684806f 0x6860ed82a8807b 0xaf415d82c50419 0x229621885548e27)))) (q (q (q (w 0xaa24ffc06313fd 0xc8c19d4add83c2 0xc9403882dd066e 0xc8e076877685bb) (w 0x11c08c4adf94e2 0x146c358404781de 0x17f60cf85fc95c3 0x252a571c3e90d61)) (q (w 0x18c1ee494b82c2 0x2b9e07789f895cb 0x1f52078c0f10eed 0x1842fa47d581d6) (w 0x2ba6031811a80c3 0x122575c5150d61 0x3b442a4aed88f6 0x13de27b829a95df))) (q (q (w 0x13de27b853d0a59 0x1dda578c27b008d 0xf4c2854af381ea 0x19260af864895eb) (w 0x157414dc1050535 0x6545454af784da 0x74c3e64af98bf6 0x4142a84afb83b2)) (q (w 0x104a57fc51715fb 0xfc42ea4b0186a2 0x2c162098b03881e 0x14aa583c98f1206) (w 0x3943ba452b899e 0x145c082824f1613 0x21be43786bc849f 0x28c40018029147d))))) (q (q (q (q (w 0x2c360be8b0b8382 0x49c2df87d50bbd 0x1a42cd8777025a 0x1dda587c06300de) (w 0x21ec1b84b118082 0x14ac35d487b899a 0x1a3c245809f0d7a 0x157428b852b8aaa)) (q (w 0x2c4e32f867904da 0x7e4127c26d049d 0x19e4321865f0d7e 0x2c5e1158af6962b) (w 0x942589cb131629 0x41403a88b5161a 0x6f42fb8b1084a3 0x145c12848b58126))) (q (q (w 0x9462a9867904da 0x1acc1f4886310dd 0x8a42df862f022e 0x1a3c57b82230f72) (w 0x19e41368643020a 0x94612886bb0d62 0x49c2df8adf0bbd 0x47408d8093025a)) (q (w 0x3b4142486f961e 0x33c53882190eee 0x8a444b84d90b7e 0x11bc30682230f72) (w 0x75c35e87cd08f6 0x21bc2cd81df03a2 0x46c04988b50386 0x1aec1288b0f023a)))) (q (q (q (w 0x154c32f86790c86 0x93c33c40cf9626 0x74632186bf03f2 0x86658789cb0235) (w 0x33e32f80cf03a1 0x1f320e8c97f1019 0x8e43e6424f8506 0x94615482ab0506)) (q (w 0x21be35c84f115fd 0x1f32128ca1d04a1 0x334127489782da 0x211a45ac2a91092) (w 0xaa412882ab1112 0x93e140824e84a3 0x1aea56fc47b0d75 0x177c13986b11536))) (q (q (w 0x77435e865f143a 0x33c0ea81cf0f9a 0x1b041d98a68961b 0x271a1d9c6b3022e) (w 0x142c28484c905f2 0xd041d984d9046a 0x127407c43b38d66 0x29a608d84c98c0a)) (q (w 0x15642954b0f80ea 0x197c28b81dd0d7a 0xb74169452b819e 0x4741f880ed018e) (w 0x237454680550236 0x2c4611a8211014e 0x9a413982a70bbe 0x1a3c35b83b30a56)))))))) (q (q (q (q (q (q (q (w 0x1f340ed859b0cbe 0x77435e81d5039e 0x142a1d9cb0d019e 0xc82295c4d9046a) (w 0x3b40638b13804a 0x29c546811b023a 0x2c5447285de962b 0x154c35886bb08de)) (q (w 0x197c3478b0d0766 0x7540e787cd03b6 0x33c0ee86bd0ab2 0x77456f86bc8767) (w 0x15645684b0d819e 0x2c66058822095a3 0x9cc58dc85315a9 0x197c28b8a1d0bbe))) (q (q (w 0x93c5888a20963b 0x2c3c3e6868f0d6e 0x145c0828b1d15a2 0x7540e787cd03b6) (w 0x2b6406781dd0d7a 0x190c1d986bf03f2 0x2c6a1d9cb0d0cbe 0x1d41284ad18a2e)) (q (w 0x12043f9425188f2 0x1fbc35d84ab048e 0x11e43e68193032a 0x222444b4b0f8d7a) (w 0xaac4248075037e 0x1143d248978552 0x53c545818f086e 0x6f40df815f161e)))) (q (q (q (w 0x1aec24086b900ea 0x11e456f82510d7a 0x27d2128c3b3019e 0x123c35e86b90ab2) (w 0x4142aa84310916 0x27d632f85170c86 0x1f3c3e6425184a2 0xaac42485530bf2)) (q (w 0xecc1288adf8552 0x2c3444b4251819e 0xece4fa80cf08f2 0x28742ef82731535) (w 0x1af40ea81cf0f9a 0x225e35d86b103ba 0x16fc0908b150bbd 0x94432f868f112e))) (q (q (w 0x76c2cd83b30aa6 0x33c0ea81cf0f9a 0x33e06783b315be 0x9461ea898305a5) (w 0x16fa1d9c3431205 0x1a452a4897948e 0x272c53881190236 0x7d428b81050d1e)) (q (w 0x197c33c826d019e 0x15743218105112e 0x86432f867904da 0x33c0fa8517020a) (w 0x86632f867904da 0x1f32425c5171095 0xa9c0ea81cf0412 0x25419648978552))))) (q (q (q (q (w 0x33c44b82810406 0x7d456842038432 0x197c2ef8273019e 0xbdc25740cf8406) (w 0x84514420385fa 0x1ae424086ba8433 0x1c96082872485fb 0x270a206c3250819)) (q (w 0xe1c088437986f2 0x33e06786c2912f 0x175241ac1051069 0x272e20784110796) (w 0x26924fac1f915a9 0x88c15349a58902 0x28a611a82a6943b 0xa2a523c1c70efd))) (q (q (w 0x121435e86b915c6 0x932568c47908fe 0x241a56fc1a50436 0x121c545850d070a) (w 0x1a3c35e87f31376 0x120c35d49078d72 0x2b7a586c62515c7 0x121c54e4adf820a)) (q (w 0x1adc35e87f312fe 0xc8a54ec6b90d1e 0x166c4fc8a2d01d6 0x4c409985df0b7e) (w 0x2c342a843238256 0x145c06781050e8e 0x1b0c32f86790aba 0xc8c5684b0f822e)))) (q (q (q (w 0x157443743238c4a 0x41442586c290df 0x9b428b8ade9097 0xd7c128824095a3) (w 0x2a2c2578317029e 0x166c24385fb105e 0x71448386bd0fe6 0x60c56881c3038e)) (q (w 0x10b44258ad90d76 0x1acc587832310de 0x197c34786b7022e 0x1b0c06786250c86) (w 0xc6c16942518cf2 0xd7e256881b0647 0x255c4e184130912 0x70c0e2859b06c2))) (q (q (w 0x57430886bd0c1a 0x60c361868f0d6e 0xc8c4e146118d76 0x113c1b084ad12ae) (w 0x71435e859b090e 0x1ae430681c3038e 0x1a3c35b87b90c22 0x19e412886250c86)) (q (w 0xc8e32f80cf0d86 0x88c114862f0b7d 0x289c258460d8c1a 0x233c1e9831b063a) (w 0x166c1b084130822 0x70c0e381c50d7a 0xc8c306868f0d6e 0x190c347867904a2)))))) (q (q (q (q (q (w 0x197c36180cf0c4a 0x946082824c838b 0x145c55a432383f2 0x184645c86ba8c1b) (w 0x206e4ab835f0821 0x18940828ae30aa1 0x45c32f8517019e 0x1d1c36186b30ab6)) (q (w 0x21be51487cc9097 0x22d40f481e3049e 0xfa443186bd049f 0x241e35d86b110a6) (w 0x166c1a083e70c61 0x6640f086bd021e 0x8ec2df87cd03c6 0xa9c2ef8235047a))) (q (q (w 0x241c13482730552 0x45c0e2865f01ca 0x212c36186b30ab6 0x18340c186ba821f) (w 0x1842483c6250c63 0x78435e859b0682 0x8d411d87cd03c6 0x9a415482a70386)) (q (w 0x33c32f810f120e 0x212c35981c50d86 0x184608289e4821f 0xb4a425cae315fd) (w 0x28dc1f88325127e 0x1ddc04680b911ba 0x212c21889f900d6 0x155c34786b710a6)))) (q (q (q (w 0x46c08c801f0d82 0x24dc10f484b81ca 0x46402c80b10352 0x2c43cf49078236) (w 0x1640e1811d0556 0x1b0a3cfc1ab034a 0x212c3fb46318c62 0x43c32f8517020a)) (q (w 0x1b0c3a380cf0c4a 0x11041a785428fef 0x3b43bb8027132a 0x110608e811b0c0a) (w 0x1ddc181808b0ad5 0x110403580711126 0x15c42ba86b1083a 0x5740ad81590d72))) (q (q (w 0x2bf421881a502ae 0x70c0b886bb0306 0x9bc15482a70bbe 0x1fdc134827304e2) (w 0x1a3436087470aae 0x190c08286030d6a 0x43c32f86c30a2e 0x18940e28ae30966)) (q (w 0x4143cf408b819e 0x57435d826f8306 0x12e4313427195c6 0x1fcc4b081e315a6) (w 0x2bfc2ac86bd153a 0x1aec571826f02ae 0xa4a137c2710d72 0x9c61f883f3064a))))) (q (q (q (q (w 0x9bc318824510a6 0x9be361868f0d6e 0x912024cae30091 0x1af4024829384e2) (w 0x9bc13985df049e 0x126361868f0d6e 0x6742cd801b0101 0x181442381c9018e)) (q (w 0x114c1558a9d023a 0x70c02c88b50552 0x2b8c08281a50356 0x12427886bb0306) (w 0x43c0e286430116 0x86c06786250cbe 0x1b0c28b8105049a 0x22c02486bb0306))) (q (q (w 0x197c08781c50c86 0x233a024c0cf0c4a 0x86e208841307e6 0x1af410d833f1171) (w 0xaa42ef81c3049e 0x1aec024826904e6 0x1b0c34786b70116 0x12608781c50cbe)) (q (w 0x472045c48515f9 0x206c3b5424d9632 0x70c0e486bd069e 0x16403281a90b36) (w 0x1adc0458431049a 0x57424281050d1e 0x1afc0fc8ad90117 0x2724208426f8c86)))) (q (q (q (w 0x1afc23f86bd069e 0x145c08285510d86 0xc0e361855715b2 0x2b542a580e5120d) (w 0x1b0c28b81050606 0x107635f81f915b2 0x12da074c0e90d61 0x3a42b78587026e)) (q (w 0x180c34682510302 0x1afc28b883503f2 0x7e428b8ab881d3 0x56c0748302826f) (w 0x145c1378137083a 0x1b0c2ab86430d7e 0x1dda074c6c1143e 0x47401d80eb00e2))) (q (q (w 0x28742ef893b0232 0x414074826904e6 0x1afc0fc8ad90d86 0x145c04540e98c86) (w 0x214c32f408b8d86 0x156435e8ad5049e 0x2b6436185170116 0x3a432186bf03f2)) (q (w 0x43c32f86250092 0x2c6a045c0cf038a 0x1640d481c3116a 0x4de0fc8105049a) (w 0x914138892d0bbd 0x1a3c35b86b115fa 0x3a458681f9020a 0x43c02486bf15b2))))))) (q (q (q (q (q (q (w 0x197c3618517038a 0x60606786250c86 0x1fcc24384210879 0x55c0c085590d7a) (w 0x145c04586b9026e 0x190c56c86bf0d86 0x189402480e9161a 0x33c0e2810f0cbe)) (q (w 0x1a3c149895e8117 0x177c12786bd0d6e 0x3a4586808b04e6 0x714087804915b2) (w 0x197c08286c30a2e 0x12606786250c86 0xd7a045c3610821 0xd3c25740cf8706))) (q (q (w 0x12bc23989d881d3 0xd64314410f895a 0x7943e64137821e 0x4144d2418183d6) (w 0x86c4678b02838b 0x233c2074245931e 0x86a126c41106ae 0x20a127c3f1101a)) (q (w 0x13442f8426f81a6 0x205c37a43038bda 0x1454365435f8e7e 0x19ec345441d8a26) (w 0x11ce11585d68883 0x2a2a25bc5110d9d 0x184c3224543830e 0xabc15983948ad7)))) (q (q (q (w 0x12d603984b48adf 0x14b22b8c3a90ad5 0x12da296c3e90a2a 0x133c52944b78a2a) (w 0x67c0cb85fa8aeb 0x1c3c28d86d28b0f 0x189e23d86cc8c07 0x1b6a25bc4b70c05)) (q (w 0x13bc32646038ab2 0x25442da44ef89e6 0x22ac2dc462990e2 0x1134286463190e2) (w 0x5540068ab28cf7 0x1cfe24288848d6b 0x248239ac22b0e69 0x9d4385479f8dd6))) (q (q (w 0xadc21d47f78bd6 0x3cc0784817857a 0x1c0088acc81e3 0x206e439870281e7) (w 0x1b1239ac5630e69 0x4cc2c648358a46 0x1364285484b8256 0x144c37f4853846e)) (q (w 0x147c38248738e16 0x37220ec41d0da6 0x1912442c3830716 0x9f43e6444b8896) (w 0x22ae10b850a9127 0x27b2239c4730bdd 0x190a45ac9fd0456 0x13be27786b909e2))))) (q (q (q (q (w 0x3400380110b09 0x4560768114920f 0x3400380110b05 0x24b607685d29243) (w 0x24de255819f1515 0x24ee38283e90d95 0x1314263809d0ec1 0x131626c8508813b)) (q (w 0x1ad249fc19f0955 0x13a432649518322 0x1474329495f89da 0x1484380451d92be) (w 0x1afa4d2c5190cde 0x4443d49c995c2 0x78c54a49d992de 0x28f427389ec93cb))) (q (q (w 0x1c0a50ec2330472 0x21ea513c6710a42 0x156c3854a9d92de 0x14843274ab38aca) (w 0x139c3884ab98c76 0x53c0f84acd8cae 0x2aec3ab41f18296 0x139c3384abb802e)) (q (w 0x14542ce4ad58c76 0x9cc55a4adf8b5a 0x2c3613c8adc95ff 0x2c3e2e581310d09) (w 0x2c4628d85230cdd 0x2c562e085230b6d 0x2c662da84f10b8d 0x2a760088a951539)))) (q (q (q (w 0x2482535c01114d5 0x1b1c53549218dd2 0x3ce2d080f294d7 0x2b2c2d7812f0b19) (w 0x232c09289069597 0x2c761f785ee9637 0x2c7e0f081ed1241 0x33258ecb1d0e21)) (q (w 0x4942f24b2183ce 0xa8a58dcb1b1196 0xd0445c4b2383c2 0x22e2593c1c3164b) (w 0x2cae1a08b298392 0x1be2591c2831645 0x1c32596c4e109c6 0x149c2aa4b2f89d2))) (q (q (w 0x19cc0c187049663 0x1eb44c087289667 0x1ca621682e11146 0x1eb65968b2f0df5) (w 0x239a48ec46f1239 0x2606170895b06fe 0x2a5a596c2e10749 0x2a5e0068155000e)) (q (w 0x22ec397c2b90e5d 0x2a2a597c2e1091a 0x5240f48b3588a2 0x1cbe397833c966f) (w 0x1af2483c5e5120d 0x1aea1d8c5cb0762 0x3b43e044a38946 0x2cee02d87509673)))))) (q (q (q (q (q (w 0x24fe0f1893f0551 0x20404282f70069 0x2cf614187fa85ef 0x296a59fc0ed0231) (w 0x6403e4a5b861e 0xf60d1803c80fb 0x2872446c0bf1119 0x79c58f4a1d847a)) (q (w 0x113e165844e963f 0x27fa4f9c52513e5 0x124451f49ff8916 0x255604a8954947f) (w 0x1fd2053c14f014d 0x52c22a47f58582 0x2aa611c8aa888ab 0x290238ec28f0e39))) (q (q (w 0x1cf440a4a418a42 0x278616589e0902b 0x1842433c4e710cd 0x151456846118a42) (w 0x1cfe14a873e95a3 0xa6239ac2950e69 0xa3443f4299851e 0x43e0a8810e90ff)) (q (w 0xb7209bc151026d 0x14d427b42dd8592 0x2aee2a78aba89ef 0x1fd244fc491113d) (w 0x156c29647f58596 0x29060828a408a5b 0x12524f0c2f313c1 0x158c43f44958a7e)))) (q (q (q (w 0x33e39e80ce90ff 0xb7209bc1e5026d 0x152427b42dd8006 0xa2e243828a89ef) (w 0xf961f280231499 0x1b62526c1950d69 0x148c2ce4b4188de 0x2bbc3044b438b2a)) (q (w 0x104c4ab83da968b 0x2d26194811c968f 0x103a5a5c0e70be1 0x27b244bc3f1112e) (w 0x1e7a5a6c27904ee 0x270a5a7c27904ee 0x15425a8c40f0796 0x24f45a34b53934a))) (q (q (w 0x242a49ec8dd0826 0x198a450c4131142 0x1be232fc65f075e 0x2052485c7010902) (w 0x80c01942918522 0x2d563af89208407 0x1eee20987bb01c5 0x168a3dbc2830f6d)) (q (w 0x2b3a5abc6f70392 0x248453684fb088e 0x123439447ad8f5a 0x1754454860a8e53) (w 0x1b121abc3570fc2 0x182e2f186d91472 0x1f344f683af1589 0x197e32f867096b3))))) (q (q (q (q (w 0x159a41ac8350cc5 0x4bc2cb422f845e 0x976034825c8acf 0x2a16542813309a5) (w 0x2d6e32c81310b6d 0x292a5aec6130cc1 0x3bc2c24b5f94ca 0x16e25b0c0f701ea)) (q (w 0x148c30345678ace 0x124419e4b638f22 0x102424c829e96cb 0x217c06d44998aa2) (w 0x1d54265485f81be 0x3d407b85888eab 0x27ee02289fa96cf 0x2da62bb84810ba5))) (q (q (w 0x1d925b5c4890679 0xcd416382cf0622 0x184c3394b6d92ee 0x2dc643c833496df) (w 0x2dce09981310b15 0x165a5bac08f01b9 0x2dde42585db0252 0x293a039c0731545)) (q (w 0x141f24a4f800a 0x150454885d887cb 0x124403a8b5e9523 0x2a444038a529547) (w 0x22a44c4880e9523 0x2d7e1928334901f 0x2de608b83b70736 0xefc1db89890419)))) (q (q (q (w 0xdac1ce8b5e96f7 0x1ed40064b5f822e 0x135c4a1400d928e 0xc941b588ae8f6b) (w 0x104c08b4b7d8686 0x4c12b88ae96ff 0x150454842579166 0xadc15c8334915f)) (q (w 0x1b9441d86f29167 0xadc1cf483b8dd2 0x2a840b34a918576 0x17cc21384f89703) (w 0x25f4213896c8be7 0x2db416c87650636 0x10a4254496d8912 0x133c4574b6d884e))) (q (q (w 0xe8409f882a915f 0xb4a5c1c2e10c56 0xefc1de86ef0d56 0x5443d686ee970b) (w 0x7ca3d6c153029a 0x1bbc37186e5088e 0x7ce2a586e90de6 0x152e3cb830f12e9)) (q (w 0x14e427d496d92da 0x22b2223c4470a8e 0x49c2c5445d88ba 0x268e06289a28a8f) (w 0x16325c3c0590e95 0x132a5c4c123025a 0x1ac07c8099115e 0xce41cb858f0232))))))))) (q (q (q (q (q (q (q (q (w 0x1ffc4da879716f2 0x104c4ab83e7118a 0x154c4598525022e 0x228c5b68b54915f) (w 0x22bc0a9814d02a2 0x45c20983a90aa6 0x4f40a38a76915f 0xe5c476833700e2)) (q (w 0x163c5bd820d06de 0x83638981170f2e 0x296c183880f1249 0x22bc389820d061e) (w 0x104c4ab83c10c52 0x8bc31c420d822e 0x23142ff88c70246 0x1c2c2f884130782))) (q (q (w 0x1abc379896d136a 0xa9a106c117041a 0x26426587550196 0x163c08c806b01f2) (w 0x1e5c5bc8339072e 0x2dfc4da88c50ffe 0x45c4ab84311166 0x1bca065c8a50a4a)) (q (w 0x2db4490822d0ebe 0x5340a8864b1146 0xf042ff80cb02a6 0x59c2188b7f0752) (w 0x17ba106c117041a 0x26d406587091702 0x1bbc388870312da 0xf9c3ed8117041a)))) (q (q (q (w 0x8362448b6c8197 0x32e08b80cb0821 0x2a643808a670d9d 0x179a117c30309a2) (w 0x294c13a87f7088e 0x288a117c541045e 0xc0e08b875b00ca 0x1e342c189b70ba5)) (q (w 0x155429384490af6 0x10c419c893100d6 0x10441f3896d118a 0xe5e06581170826) (w 0xce4498806b0b11 0x28e433884490862 0x26d446385ef0c6e 0x1c0c2098411118a))) (q (q (w 0x45c1cb86d10e22 0x8343d643978fb6 0x10441e085ff045a 0x1bbc32589750826) (w 0x45c29c8397059e 0x30c4f440cb8196 0x1b341f6822e841b 0x16ba117c5eb0e16)) (q (w 0x4b42e543978a8e 0x29ec2c644478b4e 0x15062a088370b5a 0x95e08b80c304ad) (w 0x24c42a3c06b0eed 0x1f5c46284310672 0x2dfc08b8b470822 0x32c00e80490f56))))) (q (q (q (q (w 0x4e40a184608197 0x11864ca813f132a 0x45c06583bd0825 0x45c3b4893d0c6f) (w 0x3d440446398196 0x2c416e811911da 0x238c46f88e10e32 0x18dc3d480490d82)) (q (w 0x18e424684910ed2 0xb2c1608117003a 0x15042d540cb8196 0xb7609680148597) (w 0x27422a0c5750a0d 0x90440c457585c6 0x20ba31bc153029a 0x2b042268ad302d6))) (q (q (w 0x26bc28289d48c73 0x23a416b816708aa 0x24241748421132e 0x1e2c02486bb0d62) (w 0x233c18e8303118e 0x177c1e983cf118a 0x10443d5868f04e2 0x45c20983bf003a)) (q (w 0x45a065c4310196 0x3045af4271881e 0x256c5c188a311da 0x1f6c1a4842d091a) (w 0x32c08b840b0aea 0xccc0e586508183 0xe2405884cb03ea 0xd3c1928b7d06fa)))) (q (q (q (w 0x163c06581170fb6 0x269c37441cb8182 0xd3c09681cb0dde 0x32431480cb022e) (w 0x2e243cc858c8397 0x164c2d085ad136a 0x32c08b834906a2 0x132a0e5c1cb0fb6)) (q (w 0x1eba181c37d0712 0xb418183f91672 0x72c0b384311212 0xd0c10680c10b1e) (w 0x102c2ba87db0692 0x1c22060c0cb022e 0x32c08b834f045e 0x72c0e682ca8397))) (q (q (w 0x153c29c86291712 0x324065811706a2 0x51c0a182468397 0x149c12c80f7054e) (w 0x72c0b388a50236 0x26d41be839f0652 0x1ca40f9832504ae 0xcfc06480c10842)) (q (w 0x1f6c1a4834f0686 0x45c205857507ce 0x2d242c840c18196 0x45c06085ff017e) (w 0x22a413840c18196 0x1f6c08b80cb0686 0x20ec45140c18182 0xd3c19f80c10dde)))))) (q (q (q (q (q (w 0x2592060c0cb022e 0x299c47185df1206 0x1ac43d581170666 0x8ac361801d0d1e) (w 0x23a435d87a90686 0xc941a8859b069e 0x7434781170f56 0xe1c3a941cb8196)) (q (w 0xf9c1f6840f0bbe 0x24243c586bf136e 0xc940e581670862 0x1a3c02486bb11d2) (w 0x30436087ab0d62 0x32c08b834f003a 0xe244ad89428183 0x72e1df8adb06fa))) (q (q (w 0x1f6c56d8325081e 0xefc065834f0692 0x28c20e6c0c1022e 0xa4c08b41f38316) (w 0x1814063811c845f 0x32c0b1832904af 0x1c448942938862 0x22b421082930006)) (q (w 0xe241a483431212 0x23bc192862d04e2 0x8d411d87cd039e 0x218c13482a9054e) (w 0x59c02483ed0862 0x1a3c11785df05ae 0xd3c47480c10f56 0x1ac435d80cb022e)))) (q (q (q (w 0x734361801d039a 0x924423401d803a 0xb4a060c2ab0552 0x2152065c6e90d4a) (w 0x1ac45d411781ee 0x736038811e82cf 0x193a117cb89072d 0x742a8427189ce)) (q (w 0xb2e318863c8527 0x195c327860f0bad 0x157c2ab870a85af 0xe5e5a586d28667) (w 0x8e011801f0749 0x1c22218c50f0a81 0x1a0229cc5570ab2 0x16922a0c63d09e2))) (q (q (w 0xa04514454f8266 0x15d600e89528aa3 0x150658c81310a81 0x163634181310b91) (w 0x1c0a202c01d0809 0x1e0c4da427184e2 0x153e2a786d88b23 0x167a2ffc4d91299)) (q (w 0x183e5b985c3025a 0x24ba318c01d15f9 0x26c42c94315862a 0x13c43224713944a) (w 0xd761ae84128e33 0x174a394c05b0ba5 0x13c4327475b95de 0x2b6c456475f8dea))))) (q (q (q (q (w 0x15642ae86848f17 0x1bdc27886508f33 0x8ec46980cc8f53 0x1eb627885928f57) (w 0x1b6a3d7c3330e21 0x261456747db9682 0x1fde2d185511642 0x195a364c7190d91)) (q (w 0x2034209471989e2 0xf8600e83e08fff 0x20a2c6c58d0db1 0x74392480980b6) (w 0x9ae135829a8e4b 0xa6e30785670cf9 0x1a2a2b3c4f10c8d 0x1fc63f887110ac6))) (q (q (w 0x49c2d881170b15 0x21545c4458b8246 0x162c2d7858501ee 0x47402f822e8b17) (w 0x162e224858b018a 0x188e31189390961 0x1eba407c41d0525 0x156429447af8a72)) (q (w 0x52459a452988de 0x7ac5214837890e 0x3bc3b741eb83ca 0x22961e084129077) (w 0x1b5a3ffc3bf0ffd 0x18a414c45678ace 0x192624786488533 0x101a3edc7db0dc1)))) (q (q (q (w 0x215c3454407803a 0x57432847998f32 0x180c37048578dee 0xe243c546039566) (w 0x22be00e8ac2915b 0x234e2f5812b0db5 0x237e2e4851f0b81 0x1c3245bc8b70f41)) (q (w 0x1952470c4e709da 0x238e470865309c2 0x10221c7c01d071d 0x7439c4409803a) (w 0xf8e00e83e28e73 0xe4a201c01d0805 0x741ca4393803a 0xe4600e8390872b))) (q (q (w 0x25aa474c01d11f1 0x7453c48f9803a 0x249600e899c9227 0x2145c01d0515) (w 0x743b84001803a 0x1d5e00e87568ee3 0x2bb2495c01d1255 0x74308492f803a)) (q (w 0x71600e81c48c23 0x1c9a2b7c01d0add 0x745a94727803a 0x247e00e891e9287) (w 0x1c3a00ec01d0931 0x257417444998ab6 0x23ac46749538636 0x1a9c375876b077e))))))) (q (q (q (q (q (q (w 0xd3c208834f0912 0x23ac1e789dc91d7 0x25962a8879e91d7 0x5924b5cabd167a) (w 0x116439040218042 0xe4629a83908e43 0x22c650589891161 0x19fe379855d0cfd)) (q (w 0x25b6357855d0ced 0xe4a2bac3ed0ae9 0xc16d439385aa 0xa1e2a9828705d2) (w 0x274a16dc4571209 0x233c18d895d0912 0x262c20983cf118a 0x25d6558867f12da))) (q (q (w 0x46401b809901f1 0x82414289ef023a 0x163c40083030a4a 0x23cc28584a5094e) (w 0x26d426b897f0a0e 0x25d41ad840b101a 0x19fc4b6898b11d6 0x5c423b84b0806f)) (q (w 0x2b6c3ff42858292 0x2a72160c2c90582 0x1c8456d81b7167a 0xb0422b850709b2) (w 0xb06475898b006e 0xd6c160855305b5 0xcb2160cadb1316 0x163c265802d13de)))) (q (q (q (w 0x1d044a6850b06fa 0x14944c580370c66 0xb6e01b8b3d11d6 0x55418189b50e81) (w 0x2b6c16d8a9512de 0xdc29582c10e42 0x12242aa88eb1316 0x140c3f389d882ab)) (q (w 0x2af44c6842b09b2 0x23ac01b8555141e 0xde0aa83bf0792 0x2db44cb88c513a5) (w 0xf3c1df80370aa6 0xde4c581550816 0x55611d823512e1 0x86654382190379))) (q (q (w 0xb0649085590c31 0xf9216dc23b046a 0x7c4fb435b803e 0x2b64170848d149e) (w 0x58a252c0030a3a 0xee43968421113e 0xb8424688e10dd6 0x140e252851d15b2)) (q (w 0x14d425081c314e9 0x192401f80450a8a 0x1084500844502c6 0x23844c0894d0e0e) (w 0x1a9c5c18977067e 0x140c47382cd094a 0x14742468ad905c2 0x2b6428e81670943))))) (q (q (q (q (w 0x12960118b8282cf 0xd1c38387390b51 0xf0c36e8b710b9a 0xea41df83b9078e) (w 0x123447086a70dd6 0x1474250879705c2 0x59c252450395b2 0x1a9c25088bb0a06)) (q (w 0x114a0b3c51d15b2 0x1db407089af00f6 0x1ee11e83c7017e 0x902070c3e90d9d) (w 0x30c2bd44a18426 0x140e434811d018a 0xc9228ec0e1080d 0x1c72324c3490396))) (q (q (w 0xf942bd471d825a 0x33e067841287cb 0x1022390c48b1411 0x121c178472d867e) (w 0x1ce64ae819b05e3 0x15ea0b3c1670ca5 0x28b43ffc11901d6 0x16c2bd4801822a)) (q (w 0x11fc14948e180be 0x4cc40085a891cf 0x4c42e6812b0bda 0x23ae0b382929003) (w 0x2e405e8aef0af5 0x17342f685a91002 0x2006098812b0266 0x23ce05e80b90af5)))) (q (q (q (w 0x1582070c0e10e1d 0x1c9c37c8061067e 0x25922b0c1670aca 0x15843868b2115ba) (w 0x26942e689b10e0e 0x46c077866f020a 0x40c447879e8ac3 0x1584447c2830502)) (q (w 0x15ec08d801b01c2 0x16a4400868711c2 0x2ce447985cd025e 0x38404989f881c3) (w 0x23cc2e6812f0b52 0x248c4e640e19672 0x11fc31a456183da 0xc43868a75115e))) (q (q (w 0x24860b3808108a6 0x76c31a856511cd 0x4142b087071242 0x10401c8b110cde) (w 0x16c08d86cf01ee 0x17342d480bd11e6 0x3842f681250252 0x386400868702ce)) (q (w 0x1e7a2b2c1e70f3d 0x462400c2390466 0x1c42bd492181c2 0x248e08e803b01d6) (w 0x17b409480650b51 0x384490811d1246 0x3ac470811c81c3 0x159415548e18232)))))) (q (q (q (q (q (w 0xa4a2b2c9851442 0x18d423f89218abe 0x1c344d881a10e0e 0x6c27e8105111e) (w 0xf742bd866f134a 0x1594032811b0c0a 0x1bac577898511c2 0x18c4337401b82ce)) (q (w 0x15960b3827b09fb 0x29c54683dd09f9 0x159415487a103e2 0x124c19984b702ce) (w 0x1bac353821b0e1a 0x7c607086dd0036 0x153423f889f0001 0x10444da82ed03e2))) (q (q (w 0x38436e86a70dd6 0x17dc140894683e3 0x4741c380c700aa 0xd0c19285030c0a) (w 0x11fc00087b700ea 0x38436e854d08f2 0x1a9c0f887150036 0x44c1f243338dd6)) (q (w 0xc6405680eb01da 0x1b7428188a9076e 0x1a9c0f8871501c2 0x1d4c4a143e58dd6) (w 0x1c341ed855f070e 0x1bac353871502ce 0xf9419981f105e6 0x38431686dc8667)))) (q (q (q (w 0x13f637586a703e2 0xe1c08287530cdd 0xf9427e83db0666 0x1bac0f8871505e6) (w 0x262c38341f18d4e 0xcce07086dd03e2 0xa160f482850555 0x15ea1f2c4790525)) (q (w 0xa541f28891129e 0x29c42481dd0c6a 0x155c32982850f3e 0x1c3c25b82ed05f2) (w 0x1c34199840b136a 0x7c4383896b167a 0x1b740b386a70dd6 0x19ba00dc01b01c2))) (q (q (w 0x103a0f8c105002e 0x1bac00d833394c6 0x6e07086dd0d4e 0x13f60b381f10525) (w 0x1182281c5590e1d 0x1be4597848d1492 0x1a9c37581f10e4e 0x12dc3a1849302ce)) (q (w 0x2854302811d12ae 0x140c03283511602 0x38436e86a70dd6 0x6c2f681210b52) (w 0x5e414244618b9a 0x67445042858556 0x26c442482850f3e 0x1c1c0f683610116))))) (q (q (q (q (w 0x17b409085a908c2 0x38436e85cd0036 0xf960b383e48037 0xcc03588f301b5) (w 0x8541f28a7f0672 0x7a4400879f054e 0x7c431181ed03c6 0xc6c25b870f0aae)) (q (w 0xf4c48188c50e1a 0x1a9c37584130822 0x6c07086dd0fea 0x37c05e87ba87cb) (w 0x140e034872088c3 0x38436e834f07c9 0x8f4490870c87cb 0x108c0b383e50e0e))) (q (q (w 0x240c5ba45658036 0x1f453f83430af6 0xec00d86a70dd6 0x38436e811d0232) (w 0x231c00046f98292 0x1044462856508fe 0x1b7437584130ed2 0x108c1f2870701c2)) (q (w 0x2d3c4d286f90036 0x40406e45658292 0x12dc1494101881e 0x73c31a847f0df3) (w 0x108c0b385650552 0x6c11e870d0abe 0x322b2c3e50e0e 0x11e423f800100d6)))) (q (q (q (w 0x23cc37c8149029e 0x8f4386855f0aca 0x6c0b386eb0846 0x108e3f383e50e0e) (w 0x12dc380847b0525 0x1c1c2af81f102ce 0x11821f2c70d07ca 0x2aa4401810700fe)) (q (w 0xf941e9840f0826 0x200415382ab0172 0x38436e801b0846 0x2aa403e880280ff) (w 0x1302083c40f0826 0x1e7c10a80db0032 0x5cc40280da87cb 0xf441e583e50296))) (q (q (w 0x1fc08e8119020e 0x108c40082ab054e 0x6e00d80e10dba 0x17b44da83490ed1) (w 0x1b7435386eb024e 0x16a400d868701c2 0xe41378b0080ff 0xd4408d811d11e6)) (q (w 0x1fc07086dd00ca 0x41e005881280ff 0xece20883b3081d 0x38436e86a70dd6) (w 0x2b9431a407f80fe 0xf2e082828f0cde 0x22425880511099 0x16444da82fb05f2)))))))) (q (q (q (q (q (q (q (w 0xf964c783610116 0x11e4387855d0525 0x48c2f683cb02ce 0x1fc2e6812d0b52) (w 0x23aa211c01b0d0e 0x16a409185ed0796 0x157403f85cd025a 0x2452230c01b0d0e)) (q (w 0x26d42ea835d05da 0x1b7435386eb07e2 0x17b409685a901c2 0x1a1c03f85cd0246) (w 0x11821aec4230036 0xd74045870708fe 0x4b42d480e10dba 0x6c343807f0b9a))) (q (q (w 0x2c4c2bd435d8e1e 0x26645728ae90126 0x108c1ae800100c6 0x16a409185ed0796) (w 0x1a1c03f85cd025a 0x12c404435d8036 0x102c17d84b706ba 0x48c2f68b05136a)) (q (w 0x1fc2e6812d0b52 0x38436e801b0d0e 0x42a17dc6eb0d4e 0xd72025c04b01da) (w 0x17541c3804b096e 0x17b458282fb0822 0x173409681230b52 0x1b7400d868700fe)))) (q (q (q (w 0x6e35386eb01c2 0xa4a025c0930af5 0x5c32c407f9216 0xd3c39c40e1820a) (w 0xd7652d833685f7 0xe1e06280c30f1d 0x2221e5c51b0525 0x254a211c197033a)) (q (w 0xefc24489c3061e 0x233c1aa83c9079e 0x1e6433f87f112da 0xd3c3c343558f0e) (w 0xd543c384130f32 0x11640b8866486ab 0x205a28dc50d08c3 0xb2a2aec44d090e))) (q (q (w 0x175420842cb8c52 0x1646548868e8acb 0x16a600780130029 0x2314c3550525) (w 0x74c51a467f8fc6 0x156414947218916 0x1d4e3a382928e87 0x48433c8a1b0b7d)) (q (w 0x1a3c0234769824e 0xd84142808a808f 0x8e42df81250d66 0xaac13d87cd0bbe) (w 0x7b458689b11092 0xf942ef47878092 0x1a3c09881230d66 0xf963c386790d6e))))) (q (q (q (q (w 0x28b457787d70eed 0x28b408b87768f33 0x45e2df80490fae 0x154c4e243e587ca) (w 0x86c4c78047168e 0x1a3c1b08b070826 0xf940c0827d0d6e 0x1e642df40478092)) (q (w 0x11c0c0c6b30262 0x11e3c386790092 0x177c08bc123022d 0x11e3c38679008e) (w 0x11fc13ec92b0d61 0x1af436186c10abe 0x76c3128017008e 0xa9c11a87471092))) (q (q (w 0x210a1f2c04904ee 0x17c04046b187ce 0x3dc07a80570eee 0x49435988dd13f2) (w 0x8e40bb85df0b7e 0x33415482ab04f6 0x2c341f287cd03ce 0x45c33c40578092)) (q (w 0x9a414c408180ae 0x281c4aa41178c4a 0x71c3bb808d022e 0x2c14312805f119e) (w 0xf7442a884f131e 0x1adc3478ae5160e 0x1241aa80470d7a 0x2042ef80570cf2)))) (q (q (q (w 0x2042ef804901de 0x19e404085df0302 0xf72023c0570092 0x177c02480ef15ae) (w 0x166c53f85bf0242 0x106408c4057808e 0x4842ef80ef00bf 0x8f411a85bf12a2)) (q (w 0x124023859b0d6e 0x20615482a702e2 0x1f5c3bb80f714f9 0x1e844a8804900ae) (w 0xaa415381710d6e 0x29c06340818102 0x1da42ef80f10232 0x166c15380810466))) (q (q (w 0x2060248057008e 0x16fc3eb87c30eed 0x20413d85df0242 0x15c023859b0092) (w 0x1fd44da8b508103 0x1f5c2a383dc811b 0x4b409385bf0bbe 0x15c04080490cf2)) (q (w 0x372023c0470b36 0x22404380fd003e 0x9fc4494057805e 0x21e1c580ae8103) (w 0x2be35d84f30c9d 0x141a078c20f1341 0x107c50540fd8866 0x5de11a84c4822f)))))) (q (q (q (q (q (w 0x2b6429288c909dd 0x1f320c0c0490c86 0x143213fc27704f2 0x6fa14cc5070942) (w 0x144c3a1438b80c6 0xa4a20cc6c307cb 0x11c419441f8302 0x128633c889d06aa)) (q (w 0x13160c0889d0525 0x860de80210375 0x1354210816d13a9 0x29cc20f41bb8aa6) (w 0x151e00b8048883f 0x1aec23d81810831 0x11ec1f244198a8e 0x1994194843e87cb))) (q (q (w 0x11440af8547837e 0x166e24587cd15f6 0x2bca332c2fd0525 0x2a2c0d6825f01ee) (w 0x122c0a780f10412 0x61c19481bc8e87 0x10ec57d859b05e2 0x166e360844d0916)) (q (w 0x10ec01485090e86 0x1b04226848b087a 0x166e109859a8e87 0x2a2c27c81b30671) (w 0x13741c2814f10f2 0x1243a1859b0cf6 0x122c21e86b70d1e 0x106435e86c1089a)))) (q (q (q (w 0x166e419867889bb 0x122c25585fd1515 0x77443f86788bfb 0x190c02387438386) (w 0x13ea3b4c4190d7a 0x155c27a81810f72 0x9fc49a87ee89f7 0x1b0c2ab818109f6)) (q (w 0x13ee20c86bd0092 0x12bc21dc3290875 0x6f446184fb088a 0x1d0c20c86bd0916) (w 0x106435e8643008e 0x19e43dc882c89f7 0x28fa3a1c4f5008e 0x13d403a81bf0c02))) (q (q (w 0x62c20c86bd0916 0x106435e848b1516 0x13ec3b48049030e 0x2a2a0c5c4dd143e) (w 0x155c245818710b2 0x2a2a26ec1dd0d86 0x122c01082190292 0x285c2df44fb83ba)) (q (w 0x61c26e8291045a 0x60432181dd09f6 0x106435e848b0092 0xbf4262422d89ea) (w 0x8b417ec6c30aae 0x1992116c18b1392 0x13160c08355113a 0xa9226ec18b1392))))) (q (q (q (q (w 0x61c417815504fe 0x13ec0ee848b0d6e 0x8b436084dd09f7 0x62c20c86bd0092) (w 0x1af427d8048845b 0x134436084c50832 0x27240c5822d0d86 0x24020c5c4210d7e)) (q (w 0x62c20f422d8456 0x2b840c5862515c6 0x6cc19d418b8d7e 0x107e24182928367) (w 0x2cc55e827f10dd 0x13161aa85570d82 0x1af4024818b0d86 0x28ac131418b8832))) (q (q (w 0x11c22c886c84c7 0x106435e86c3098a 0x107a26ec6790092 0x11c41644fb8a26) (w 0x2042ef86790d86 0xf4c48f86b28c03 0x8a428585bf0752 0x177c30082230f72)) (q (w 0x11c33c84dd0102 0x1af436184c50c86 0x137613480490832 0x106435e81e91271) (w 0x137602484dd04fe 0x13140c084510cc9 0x144c02484190d7a 0x118c1f146018d86)))) (q (q (q (w 0x5c26e44638a5e 0x13ec31244dd8092 0x13ec35d466594e6 0x2043a185de8d67) (w 0x1fcc22886c104fe 0x106435e80490d72 0x60435940818d86 0x1af413fc6c3098a)) (q (w 0x1aea2efc0490832 0x8640c387cd0c02 0x177c000848b15f6 0x85c02484190d7a) (w 0x5c040842d09ba 0x230414840818092 0x1c840bc81550523 0x29cc0ee87ef0916))) (q (q (w 0x1af435b868f113a 0x1240c585250832 0x177e2ef84dd8102 0x424587210521) (w 0x62c292868f0bbe 0x20402484190d7a 0x1fbc17e429189ba 0x1af422886c10102)) (q (w 0xbf614881790832 0x1b0c26284850525 0x137402484190d7a 0x1ae417e86250302) (w 0xa4420c86bd08a2 0x122148c6c315d6 0x163c0fe427f84fe 0x439087cd03fb))))))) (q (q (q (q (q (w 0xa4422c844d0bbe 0x149420c86bd0d1e 0x137404080490316 0x7f60fe8afa8103) (w 0x7f4312848504f9 0x62c0c0844d0fe6 0x137402486c3098a 0x9f620c86bd0102)) (q (w 0x166a148c4850e65 0x9f42ef800103ba 0x11c26e80810386 0x106435e86c3098a) (w 0x21fc36040818092 0x136408b89f284fb 0x7740e184a10bfe 0x62c20c86bd15f6))) (q (q (w 0x131402388950092 0x227402481c30d86 0x106435e81dd0cf2 0x45c0fe827c822f) (w 0x190c02381dd0cf2 0x1240c584190d7a 0x1af426286650386 0x60436180490832)) (q (w 0xa5413f41178d76 0x60620c86bd0c86 0x20424585430bf9 0x1af4347818b0a4a) (w 0x60431281170832 0x5c31d40818092 0xc3c19a4117820a 0xeac1d685808303)))) (q (q (q (w 0xa9c0b889508317 0x9b455a41fd8552 0x9fe45c865684fb 0x42a17ec2970c51) (w 0xd7408d410b8632 0x104c49483198822 0xc621d5c48d023a 0x104c08e83ab0736)) (q (w 0xbb617688c48633 0x104a1d5c3390676 0xce419d841105da 0xeb605b865085db) (w 0x6ea20cc7e706a9 0x231450a41bb8a4a 0x1e6a1e8cb0107a2 0x20c19b848d005e))) (q (q (w 0x240c18e80650672 0xd4458089cb0782 0x67c23b431d87a2 0x128602c873e87a3) (w 0x1c32179c2f306c5 0x15642ab8707006e 0xa9c10481fc86c7 0x46c12982a6898b)) (q (w 0x150e38d829289bb 0x14462e885110b99 0xcf22c0c4eb02cd 0x121c1a5459b93ee) (w 0x177e244894e8697 0xd54149828f01c1 0xec61d886da851f 0x1cf22c0c5810df1))))) (q (q (q (w 0x76c15545fd83ba 0x189627187268c03 0x260c4dd83cd0481 0x53c243813709ae) (w 0x74439c41378292 0xc9410d41d182a2 0x157435246298c82 0x41400b86608c87)) (q (w 0x28ec265866e8ccb 0x19c407186731312 0x9a40788217042a 0x8cc082802d054e) (w 0x22ec063828d01c2 0x28c401987e50872 0x7540ed89470382 0x21a408380410bb2))) (q (w 0x47404980271496 0x299414680e10eea 0x1e9403a84910e2e 0x5c08286670cca) (w 0x1c3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(3,1026919682631073927),(6,589328374592813001318297878667),(8,1026919682631073939),(10,657604719695413264),(11,1531967),(13,16241279009),(14,21270122678718304475071195484671901728),(16,8781686103768810471592),(17,118761685377159),(21,136127569817955574348880391086603411529738),(22,106115355795602),(27,1121528813466951794),(30,1080969473349263407),(35,14362001441),(36,14362820694),(37,8928922272640055427186),(42,66498447197157976588845200),(43,534852967607865303783185719431),(47,846779546363838618),(48,127007552839815),(57,837765749099544711),(61,75264487676546081145290905),(62,114910240563337),(63,73148498165486801895964734),(64,1753174),(67,995394484165582994),(69,132506252443793),(70,8892357587951122882713),(78,9224471048769685110969),(79,9003105614084372316335),(80,1121521666642116802),(83,869294244422115472),(86,8117522241875204046988),(87,14362271850),(89,132504104689837),(90,136904298856649),(96,9150454357554413928600),(101,1080980472493310064),(102,136902151110825),(103,72846562295391919676080304),(107,106115422945461),(112,111062418972727),(116,1085498367651094704),(120,136904768463029),(121,810742502202146832),(125,108863396364426),(126,9187577554025263595719),(128,68010047157495888950247560),(130,516155),(131,8781523974182225010827),(133,8117508757464802345108),(134,71937949248595609076744330),(135,616566986126356214876518875309),(138,86321730297995),(139,516150),(155,616567590700032047329567940753),(156,873790146729820294),(157,873792345753075846),(158,873796743799586950),(159,124804368777350),(160,1013422628717961364),(161,873791246241448070),(162,873793445264703622),(163,873797843311214726),(170,616566079062971041391935086764),(177,8781690634857772073094),(178,126455112851590),(179,16241320050),(180,8781492448434473623694),(187,1121529913448865973),(189,11208343687),(191,2170465435547780508135207559380998),(192,1071978221309370566),(197,123314123386405015691821122),(198,95669055742090),(199,102266125508746),(208,106115489980561),(211,5276264235128024588330),(216,136904768495797),(217,1071971073812471975),(219,14832705692),(220,9150454358653925695640),(221,75868655510506361046114478),(226,576523981403512891),(229,75264487721597473333616840),(230,10335993991),(232,75264598474125007857926317),(245,8892168412026620747834),(248,16241279039),(249,8486344543253510054022),(254,1026926830530494635),(255,9003105606938620502163),(257,72846562074686396581355654),(258,133053390684339),(259,133052988022930),(262,133605160050835),(268,72846562331425662349729962),(269,9187505493131415535773),(272,4353697344013394558998),(278,4464404833902378016800),(279,702645114417717281),(280,14429692051),(287,1121523315305160857),(290,9187505493130475708561),(292,136351858401432),(294,9187505493132220842129),(295,75264524628598619060584605),(296,549472143847866410),(298,6789199049178161004692),(299,117657945882758),(302,12550791307),(305,9224218816401005461676),(309,4722659249284775673885),(311,65591900248762061748813964),(312,16643973226),(318,4612235493320014774298),(319,508965587134103600),(322,8892326053407815499945),(323,75868581678505066459889858),(325,5050916748228279694518374927654944),(327,864758206584176687),(328,3800308532600855978026),(329,576527830432464958),(332,9187523502581048737944),(333,1008911879848984609),(351,846763051541749900),(352,1080962878159519873),(357,136352327991353),(363,702593981087080474),(365,9187559518733214253185),(366,44131105699797613446176793),(367,9187550532427432255689),(372,71939572733229025312964802),(374,1071982070740942990),(375,16174882958),(376,1121528813870252208),(377,8855446081008154804368),(379,53198934853679317580349574),(381,1121528813870391469),(382,549504033107746878),(384,6826088037025628405894),(385,1094498969097773234),(386,14563532854),(387,13691871370),(394,1085498366912733360),(396,131406740717710),(398,1026944423118971025),(400,8781487944834846146698),(401,4501523500931586908202),(402,1026944424327389378),(403,1076484020496949458),(406,12013715603),(409,1026944424595701917),(421,1121528813870399654),(426,1572993),(427,8412728725739240865937),(429,133055336538247),(430,995409880146993294),(431,16108011631),(433,1089994813539852402),(435,12013748371),(436,9187568547374757814456),(440,117661972979858),(441,1089988771796639890),(442,133055135768722),(443,133055269986450),(444,9187564041576979857602),(451,968379483135492160),(453,1071953480082833553),(455,531473140380483654),(456,581012736281559062),(457,896281202939060246),(458,531472590289027094),(459,85770228949019),(464,7969961822627082592394),(469,8781677121311386239118),(470,1080925489058750487),(472,8855446079355061403737),(473,1026944424864137369),(481,9187505488733838868674),(485,4722897970854976249918),(488,15906611389),(490,9187505488733100589209),(491,15033663581),(492,1008925627905581208),(494,12550643854),(495,71938576482931211188355214),(496,549489738181656602),(497,549489738181591066),(498,563014832191529022),(501,10469777501),(506,15034196124),(507,15101141148),(509,436899197540114461),(510,130857387507847),(511,517963990832963606),(513,576514084792107088),(514,576514084792107040),(515,576514084792041504),(516,576514084523606048),(518,8412728728488490205378),(524,12349448321),(525,118211795427475),(526,123),(527,4722915986902551609391),(528,1982691),(529,936852637952909448),(535,4612231017210325770269),(536,621521163913794005111881080892),(541,8781695141208057847951),(544,864744460675186720),(547,8855121781696299016225),(548,14429937811),(549,1007670),(551,132506655137993),(553,136902151110809),(554,1121529363625943209),(557,1117024664621465768),(558,616567288431679170618871972040),(559,1117020816129196200),(560,1121528812326559913),(561,2596457951153568316700270065582106),(562,864790096045735999),(563,563012083009732682),(564,486447590205251631),(565,36876296263881447094837295),(569,1116978473857392668),(570,16108069036),(571,15906611372),(586,309521584070648515997811310680),(588,133049564938337),(589,2048241),(590,117657945882763),(591,16644628599),(592,644071375254192175),(593,1008923974476578905),(594,8523368657783845150858),(602,1071983716719779975),(603,1982587),(608,7379494858986439647366),(610,1026926830530486443),(612,7896044218850689089678),(617,96217066496016),(618,9261310487122358526118),(622,869297544769200270),(623,136355885252788),(631,15436791927),(635,37783396511001936975593504),(636,1085498367650955467),(637,4722929497701433720879),(638,1089941486756053102),(641,1085463729074946187),(648,133051108515864),(652,12483256435),(653,9187564043775399035049),(654,73144735016180566809247776),(660,4612235521361185693788),(661,1121529912375124149),(662,563013731606028348),(664,1040456872677785742),(668,136355549028477),(672,8486367048605719339041),(673,72544035462848368971006014),(675,596759038582150068909053960358),(677,127008425828560),(679,1008885488482263073),(680,136902151151773),(686,136905372786883),(688,72844901764127625510502540),(690,8412728728488221622417),(691,126458870554720),(693,563003285641281568),(694,6604465837232600956950),(695,64877025058838),(696,977349845126135840),(697,15089887040847405711394),(698,562999986166915101),(699,1035908187906162790),(700,11745312907),(701,1089951383434608754),(702,10403078286),(703,86322065752118),(704,1089941485950525502),(705,1080944184179867760),(706,702641815480746012),(707,1121528813870096557),(708,1116972981198831736),(709,7932942210597533524001),(710,1008911879848673313),(711,1884387),(712,14497112150),(717,130855172423818),(724,107212048482320),(728,684627416971264024),(745,80273610948714),(746,8412728724089973784721),(751,16174858379),(761,74962293218733705947341000),(762,127007552815239),(763,1071953480082710663),(764,1071958978312134825),(765,1121528814205984944),(766,1085498367449505967),(767,9187573055923462799541),(768,106115221545105),(769,16107962497),(770,1204366),(771,80273610948698),(772,1008886590141939808),(773,8264843975289668591663),(774,562982942729912346),(775,1008889889078911009),(776,576525630670594095),(777,563003285842886688),(779,130856984879302),(780,98967590600828),(783,133055471313042),(784,118761685926041),(785,74962293209714411527741616),(786,4722915988552222040126),(787,131948845293658),(788,9187505493131683668022),(789,127008090284179),(790,9187505493132019638466),(791,1121520015294005401),(792,576527830432464955),(793,134705275666588),(795,136904567160984),(796,9187564047074940698798),(801,136904701403248),(804,616566683526024983688425119938),(815,9150593984536695742522),(829,1121528813870317752),(831,12886327342),(844,4243165518152532975642),(856,66797874463208162963890283),(858,1026919682631098536),(868,15436013658),(892,1089941486487584830),(905,8892199930625599651856),(906,1026942225639678146),(908,8322474087),(909,131956831797359),(910,4722659247634904195089),(911,8412692696941886718105),(913,1008891537675518010),(914,576525630872182843),(916,657605269786771562),(917,1071975473000087687),(918,941322697374892064),(919,8781677119112027357326),(920,1026937277300359313),(922,4464621008333423632416),(923,1080949679992873053),(924,1121528813870252205),(925,1523835),(926,132507124932784),(927,463901001410535438),(928,123709555376284),(930,16643973207),(931,16644751479),(932,16644882551),(933,481917598943272974),(934,896295497529737232),(935,4888650044064862661540323073261762),(936,13624262795),(937,9150548901257127247934),(938,74962366951659658565591218),(939,12483674158),(940,1130536013192077488),(941,707145415577878634),(942,14429569159),(943,15436013674),(944,102266997989522),(945,1085498367919587553),(946,614091106047893552814687387848),(947,102814136188982),(949,16175079640),(950,14429659278),(951,14429667481),(952,563003285641371677),(953,84672663699510),(954,1433754),(956,1013428123927216264),(957,71939572733224073483600006),(958,16644833409),(959,562985691509030944),(960,132504104665257),(961,132506252411081),(962,12483256378),(964,5608490317826732245016),(965,9187577558973267247304),(966,80273610948732),(967,864771402066083904),(968,837749804301860922),(969,837755852756664378),(970,869296995013394588),(971,127008023118026),(973,1035947225669755014),(974,1008886590477484128),(975,1089970077414260850),(976,1116998823077904536),(977,118211460063371),(978,13557612719),(979,132506252296390),(980,131956831346800),(981,136903694753961),(982,79172823998480),(983,16644964481),(984,117660630048832),(985,80273610948662),(986,5050921702712394336472547949453512),(987,106114617548957),(989,557138306461838821665126088838),(990,1121530462063755417),(991,1117015865775882297),(992,1261707),(993,1532043),(994,8929233021562488823895),(995,53332555513885),(996,130853696299178),(997,563016481593065532),(999,130854568714413),(1000,123709622001783),(1001,1071953480082833547),(1002,10537345171),(1003,12550611091),(1004,137455262802098),(1005,131956428611680),(1006,102814740168794),(1007,96217603424395),(1008,14430003350),(1010,15637995687),(1012,11745312918),(1013,136352327721024),(1014,136354475204704),(1015,1085473625686343855),(1019,9187514482735060926480),(1020,15101173935),(1021,132504104698029),(1022,1035945575462789254),(1023,8928931279289554354290),(1025,8154433764214355206280),(1027,85766269542459),(1029,589324445620770210726877937798),(1030,8892357587952331268290),(1031,70376663924798),(1032,1071959527463968907),(1034,74962293218737005958398120),(1036,16711983288),(1037,1116994973847191595),(1038,16107552879),(1039,702630265709109302),(1040,123152752181295),(1041,123156980162656),(1042,7084252339176946802713),(1043,1080987070167130256),(1044,8412728726838685819080),(1045,127008761372838),(1047,1121528814339752105),(1048,15101239507),(1050,123157785567328),(1051,132506654736553),(1052,8892402601955956195497),(1053,118210050629785),(1054,7084382987553988771984),(1055,118761685803158),(1056,126449877377063),(1058,1040455773166354566),(1059,851282596570955932),(1060,12953493680),(1061,702640713217089569),(1062,15906472108),(1063,12550643862),(1064,14362271834),(1065,1121529912375025817),(1066,10335953035),(1067,1080990361922691111),(1069,9261233907786281304210),(1070,55617118538808251510825103),(1071,55616786497414924738887814),(1072,1116998267818156087),(1073,563012083009683516),(1074,1071971070658068615),(1075,4464503913093844484121),(1076,10537255051),(1077,11745337483),(1080,1116976274834137143),(1081,16107135088),(1082,35667111987164711735386134),(1083,1121502422503882858),(1084,1085492868750647490),(1085,9224466535823403532434),(1086,1228935),(1087,544971292731113504),(1088,1071968874788929674),(1089,1116999922856960055),(1090,995412625906122888),(1091,5571448169104933314598),(1092,1071960626908471438),(1093,8781686103218718883974),(1094,118207634554904),(1099,1013427026764472460),(1100,4169256924873861890073),(1101,35666521691354353029759001),(1103,13960265903),(1104,68009751991583457846370444),(1105,15369691238),(1106,123709488234649),(1107,9150670557827942441133),(1108,8412728726839155589314),(1109,1121515067156136117),(1110,75264487744115471537578184),(1111,4501550554418611232830),(1112,14564376787),(1113,15973613763),(1114,9150395803062139101241),(1115,74962256122560483270262928),(1116,563012083009585200),(1117,127008023068814),(1118,7084252354570109820987),(1119,8892357587952868188354),(1120,16779108527),(1122,1026942225639629000),(1123,13960298671),(1124,2048231),(1125,810742502202212376),(1126,1085498367919530160),(1127,9187505493132019597506),(1128,37783433413511580656353362),(1129,8855446047466539458593),(1130,8929021365024385925136),(1131,515043508832489561450664263814),(1132,1761415),(1133,15101264077),(1135,10201554968),(1137,16644980855),(1138,4722929492202801815581),(1139,4722915986902954262575),(1140,563016481593212990),(1142,1228939),(1143,136902151209113),(1144,1071984270166909094),(1145,1089955232597753970),(1146,118211594494102),(1147,123709823754385),(1148,4722915982503162921015),(1149,4612217503663067455550),(1150,1085473625149415478),(1151,103916332540050),(1153,8412728726838417309849),(1154,8892402627797969510608),(1155,810742502202245148),(1156,16309403835),(1157,133056342933615),(1158,127008023134358),(1159,130855843618955),(1160,900821639964467334),(1161,4612235524110300332094),(1163,1228945),(1164,9224493566767822201045),(1165,4722929486155488100384),(1166,316950433490448341207379353691),(1170,4722911481653858361406),(1171,127008090284167),(1173,4722929497701635285054),(1174,707150363447312490),(1175,563014832191529019),(1176,130855844003975),(1177,86321730314382),(1179,1085498367650799792),(1181,7114334301),(1182,9150657040980672905368),(1183,1085498367650832557),(1184,9224214307853307166858),(1186,1121520017039089872),(1188,8892402627796627038377),(1189,1071983720075223175),(1190,1121530463808970968),(1191,15973531787),(1192,1026919682966642856),(1195,15101239504),(1196,1126006022265520285),(1197,127008090284242),(1198,1121528814205984976),(1199,15436013683),(1200,16779190503),(1201,4722659247085215547417),(1203,7342335619424651501590),(1204,8781519470032237764750),(1208,71939498793112749145948328),(1209,1121528813870309581),(1211,130855844020422),(1212,869293696008462390),(1213,963853893275631759),(1214,1085498367650955468),(1215,9187573055923462873301),(1217,9187573055923462799573),(1219,8412728728488557338818),(1220,14564352151),(1221,16175079644),(1222,9224471048769685340372),(1223,123708816728209),(1224,9187568541327712329912),(1225,8412728725739174199490),(1226,15503851655),(1227,9187564043226448634064),(1228,11745280145),(1229,1085494518957662409),(1231,873792346357121158),(1233,14429593735),(1236,8781591540269250101386),(1237,8781677118008354521223),(1238,1163287),(1239,8855306451275415355536),(1240,132504104698001),(1241,4722803379867624931353),(1242,8412728729037172129949),(1244,1949819),(1245,1121530463808970936),(1246,136355885252797),(1247,1040450275608019079),(1248,9224462010780346433682),(1249,8892357587952868163778),(1251,8265118743802924302488),(1253,8412728728487013326993),(1254,132504104665233),(1255,9187564041576107311298),(1257,8781686126311416398026),(1258,8781695141208057561256),(1259,72845492235592665281167528),(1261,75264561580636860640370904),(1263,130855844028555),(1264,136905439715529),(1265,4624946526731039330177480918401192),(1266,8892353066758370107560),(1267,133606837903547),(1269,4722803382617142657056),(1270,1116991675178483832),(1271,102266997989527),(1272,1094501717473673363),(1274,4501523500931586908186),(1276,1261713),(1277,130855843750027),(1278,98967590600758),(1279,132502896590993),(1280,127558852821207),(1281,95668787273871),(1282,95665095827510),(1285,119311374639250),(1286,16107036726),(1288,84122774093878),(1289,102814740168758),(1290,15101296785),(1291,106114684625049),(1292,106114214731921),(1293,106115490029721),(1294,869296444452053111),(1296,106115221594269),(1298,869298643206905910),(1299,136351925100664),(1300,136902151209141),(1302,10268844167),(1303,837768498281513023),(1304,1035924132972314758),(1305,869298644482064438),(1307,66498447057536491931697290),(1308,4612167953619255418909),(1310,869296444452053046),(1311,13288988810),(1312,481918149437308975),(1314,1071983720074961031),(1315,4612194960923368480800),(1316,117657945956491),(1317,71938244391981243870298246),(1318,1067478468093370536),(1320,8265109701964690702432),(1322,873796744135131270),(1323,118207634554970),(1324,8486340039654755123334),(1325,14832722075),(1326,16779190447),(1327,8781487944834846253198),(1328,68917073748281861346967709),(1329,8412728729038245871773),(1330,1597615),(1332,963872585308897422),(1333,98967590600794),(1334,9150675030637351862389),(1335,1026944424595849410),(1336,11745304711),(1343,1253511),(1344,864790096045736000),(1345,9224489063168194584754),(1346,7084337934513203847201),(1347,1085464278964977830),(1348,15906513068),(1349,1085498367650693292),(1350,873797845257437327),(1351,864793943195304000),(1352,14497276099),(1353,1126002723596443818),(1354,124806650757288),(1355,1026919682631073959),(1357,4612194984015260254237),(1359,4612194984015663161404),(1360,4612194984015327404061),(1361,96217066455174),(1362,7121285483450149871763),(1363,136903225057464),(1364,1013428676367556761),(1365,10201063448),(1366,98967590600810),(1367,851249057170874460),(1368,136904298914000),(1370,549472143847800858),(1371,15435948079),(1372,12483256374),(1373,1425471),(1374,136905372475561),(1375,8892375605650314870952),(1376,9187564043226314031272),(1378,1008905284121591904),(1379,47153494062834282639663137),(1380,564555065922452715531917860897),(1381,702645114417979425),(1382,16644014199),(1383,1035926881885814886),(1384,309520977762821076142776508458),(1386,136351925067834),(1389,16711983320),(1390,106115489964177),(1391,9664684048),(1395,12550643857),(1396,11745312913),(1399,10537279627),(1400,1126006572424061085),(1402,1121530462734844057),(1403,562985691509096480),(1404,75264524673638464295927979),(1407,4612235490020338933786),(1408,15101264017),(1409,68917073725759463754014865),(1410,8412728726287990104209),(1412,1433627),(1413,1071983166896816270),(1414,106115422855313),(1415,8855301930079440609313),(1417,71937949244078813296541831),(1418,102264782938136),(1419,4612230989720387510304),(1420,126454038716440),(1421,54408008319310178454085665),(1422,1116978477548707933),(1423,869293696008462448),(1424,136902151053457),(1425,869295894763380881),(1426,4612194984015662809105),(1427,6530710414176190996497),(1428,4612194984014521950225),(1429,4612194984015662800913),(1430,127008090284182),(1431,8523422702080295075982),(1432,16242294970),(1433,102262903267371),(1435,1085498367583723689),(1436,1286283),(1437,13624287371),(1438,132504104575133),(1439,10537320587),(1441,102264246067216),(1442,8264848490437457002592),(1443,9150598488137800417432),(1446,9150454359204419666040),(1448,8892357587952868016281),(1451,8855473062466562695215),(1452,74961665921321318558793817),(1453,7084387477404552478753),(1454,6862751798705594515488),(1456,102814740168732),(1457,837749804301860987),(1458,111063963394190),(1459,1116995522328051832),(1460,1035908187906162799),(1461,132504708759694),(1462,132507124932816),(1463,6862625694617493258272),(1467,864776900026572833),(1470,73450656270314461604626582),(1473,8523368657783845109894),(1474,8302012232500166361208),(1475,644073574545883183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47402180250f21 0xf7c03a81050eea 0x1dd2146c0750922 0xa341efc0750afa) (w 0x1e440148a3e851b 0x6f402281bf020a 0xf7c03a8491051a 0x1872070c0e1002e)) (q (w 0x41414a80e1002e 0x6f6431865081c3 0x1432070c0e1022d 0x41c3ba428d919e) (w 0x15f62488a6503b6 0xa4a30ec39b0f35 0xae419e466581c2 0xc3419d4679856e))) (q (q (w 0x5ac4d7430d867a 0x7d452046b38556 0x1b062ab86188d73 0xd8c38746c393da) (w 0x1c5e0ee82aa86c7 0x1b0613b86c11699 0x1c8622c848b095d 0xa8a393c4291499)) (q (w 0x2e12399c1e70472 0x12443e44743876e 0x2d61a480b48ed3 0x41a3bbc487166d) (w 0xb6c1aa4107801e 0x3a624480e885b7 0xa420c4c1890a05 0x123425a4291852a)))) (q (q (q (w 0x7462ae81d0852b 0x72a1d0ca910741 0x2db448241cb8592 0x140e5b68764896b) (w 0x1ed2174c8b305d1 0x122c10c47658592 0x1e1e27583ca8433 0xbf23ccc4e5115d)) (q (w 0x157409b42fd820a 0x18a63258628826f 0x117200ec5690039 0x158c149445d95b6) (w 0x9c30e8b008ac7 0xcdc19c811d091a 0xa723cdc35100ca 0x187214ec29706aa))) (q (q (w 0xb6c3d7461d804e 0x1b06360835485b7 0x1d92312c55f0c49 0x121c31c476585a2) (w 0x8e411980068c73 0x1ed62268a8a800f 0x17ec17881371511 0x1ee63b48000826f)) (q (w 0x148634f85210cb5 0x1a4e349851f0d41 0xb840018b2f0741 0xe86422882b148a) (w 0x1b4a3e4c4bd073d 0xaa2368c6d10aae 0x188a3e6c1cf1112 0xaa40cf8b3d07ee))))) (q (q (q (q (w 0x155c33947e383c6 0x155c2f747e78ce2 0x1b4636880e7072e 0x6a23f8c5570e05) (w 0x17aa0d4c53b0a6e 0x1ed23f9c5f10ab2 0x198a3dac4870b0e 0x1eb42d147f596b6)) (q (w 0xdbc10084cc8f5b 0x1c6638c86fc9003 0x1944342822b0e11 0xe161c284de900b) (w 0x137e31d84f10cd1 0x19ca404c3a90c25 0x201e40385d904ea 0x204e363851f0dc9))) (q (q (w 0xd443cd88291601 0x1c543a7481787ee 0x49c2cf474f8706 0x20a65bb85e30cfa) (w 0x472416c3831159 0x1c8200cc0bd0032 0x145c2f8472183b2 0x22a458148338bb2)) (q (w 0x12d2421c98f1326 0x70c39f44b58aa6 0x121c3a789da90b3 0xefc3b5486d889a) (w 0x19b423d866a90df 0xf8e07383e29113 0x1e5c19d803f1705 0x4cc2d5403f8e56)))) (q (q (q (w 0x8d406b46df8dbe 0x17ec18b82f08e57 0xdac1dd83a2862f 0x22463bb89e4911f) (w 0x224e0c18ad10525 0x16e204ec09d0a15 0x16be2d785c30256 0x2c2a44ac1230bc5)) (q (w 0x26d4208489d80ea 0x29c405c899e915b 0x22be4cc8ae913fe 0x3723ccc5150f31) (w 0xbe43b540dd86f6 0xe3a22dc45b08be 0x2dbc330438f875e 0x198600f886488bf))) (q (q (w 0x372432c0711355 0x156c38240dd8702 0xc03681f29187 0x2b6c1ab841283e7) (w 0x237623f88e886af 0x14ba470c47b0bd1 0x162224bc55b092e 0x2bda475c0c50186)) (q (w 0x19429849018596 0x23ac02188ba920b 0x1d24273811b023a 0x162248ac4f30102) (w 0x1c403588eb13e2 0x13b40b38749122a 0x23ae27384f30102 0x314446812f0029)))))) (q (q (q (q (q (w 0x228c1e149158186 0x204278855d12e6 0x266a48fc8eb09e6 0x25f416982eb0f92) (w 0x188414c42eb890e 0x17fc4a68891097a 0xa6633d8171089a 0x10f431c81d3152d)) (q (w 0x19ec24381710532 0xa6656d844d0bfe 0x2b6c14c887905e1 0x23ac2ae891f1306) (w 0x13b40b384f30102 0x260c175894c8533 0x121c39e83170786 0xd2a175c44d0aba))) (q (q (w 0x6ca18bca97152a 0xb84500882b094e 0x944d541b3890e 0x10f641588451406) (w 0x1a023e4c30d05a5 0x78c48fc0011126 0x15142a4853503a6 0x70c14c84f10a7a)) (q (w 0x142c4f784ca9243 0x12241a289de9247 0x135c49183a29253 0x163c4e7892386d6) (w 0x20449489358786 0x92c276816709e6 0x1d24278869d0dc6 0x1b8c49a49298532)))) (q (q (q (w 0x198443249358d3a 0x13cc04084f10dc6 0x7fe1b781fe90cb 0x2b3c22c84610a11) (w 0x70c48f41ff83fe 0x2b3c3ac872103d2 0x14d40ff84d90a02 0x1bf429e85450a92)) (q (w 0x21942bb858f0ebe 0x1d2449a83450936 0x20427681670496 0x24a414c848909e6) (w 0x2484087446189e2 0x1bf41a284890d3a 0x13c449a875f059a 0x13cc040824b0e92))) (q (q (w 0x43e14c84ed02ce 0x136456784590a35 0x15dc08781ff08c2 0x24d41a2858f10ca) (w 0x20427884891252 0x92c276816709e6 0x1432087c2990e92 0x179a0ffc4591292)) (q (w 0x49409785410fee 0x2c6427883bf0dae 0x13cc0408749078e 0x2762c7809c88b3) (w 0x11861df876514dd 0x92c276809d02cd 0x1164202409d8e92 0x1b5c1f4809d0752))))) (q (q (q (q (w 0x13cc040853508c2 0x1d2408784ed02ce 0x1bf4364869d0dc6 0x246c36b409d89e2) (w 0x11661d483bf08b2 0x1d2427980810a6a 0x118627886fd0d92 0xb1c16c82f512ed)) (q (w 0x154c230878b0a0e 0x43c2798081013a 0x247436b409d8e92 0x43c3d4853d0a6a) (w 0x27426786fd0d92 0x1ac420642d989e2 0x14f429a875f05b2 0x1a74371810f0f52))) (q (q (w 0x135c26784f10dfa 0x13b40b38749013a 0xb6629a8406813b 0x1b2437e84590139) (w 0x20427885350e92 0x30c486409d89e6 0xe84261813f081b 0x1554038806b00ea)) (q (w 0xb84451848d0e5e 0xdbc04c84ca88b3 0x46408e803b01f2 0x59c278845888c3) (w 0x23ac1dc809d09da 0x103222cc4f30102 0x1c4035813f06de 0x2cba206c425165e)))) (q (q (q (w 0x472280c8a300ea 0x14360318aef1016 0x1b5416982e10619 0x228c3e4451b891e) (w 0x1e8c413853d85c2 0xfac2868b8300da 0x1b6200848f124e 0xcfc27987a30101)) (q (w 0xfac2698a4a87d7 0x13c403682d90682 0x8344938591021e 0x23ac24782df08b2) (w 0x2042768167013a 0xdac29e406d89e6 0x1b42c1806912b6 0x249c2c8810f09e2))) (q (q (w 0x59c24782df041a 0x274279808109da 0x146a036c8eb08b2 0x248c169806911b6) (w 0x123c16f8adb0496 0x13b40b3806d0b22 0x23ac04e84f30102 0x16444938b8308b2)) (q (w 0x13cc040809d08b2 0x12e407e839e80db 0x23ac03688c10986 0x13b40b38459013a) (w 0x193a036c4f30102 0x161c10c40fd837a 0x2cc54541bd8326 0x5e44b842d98916))))))) (q (q (q (q (q (q (w 0x1cf415588490166 0x7f216cc2d90916 0x55411a8219037a 0xaac245873d089a) (w 0x124c29c8292837b 0x1c0c23d8a27020a 0x152c49e42198ce2 0xb7e20882771436)) (q (w 0x144c1f5c36309f9 0x130e387870708f6 0x13f2269c0f50af5 0x126437c44fd896e) (w 0x1c02286c1f102ce 0x7c40b382930906 0x14e651481fc8a37 0x146e31a84b70a35))) (q (q (w 0x14f624c83630db9 0x33c208451b8a36 0x21ac47987fe819f 0x19822a0c51b14e2) (w 0x1afc3e284910e5a 0x100400d851b018a 0x146a2a4c8f30932 0x15242bd80f50eea)) (q (w 0x3dc2bc851a8a93 0x151a2a4c5490a97 0x1146228815f03b2 0x1c1a16cc1dd05b1) (w 0x11ec330843f094e 0x9c38084211216 0x10fe28d85f7004a 0x231c0e0843709f1)))) (q (q (q (w 0x1c1c1a78075147e 0x154c1f5890b08f6 0x152436e851b04ce 0x1a9c52a8701096e) (w 0x99e2a5857b0126 0x6bc25684770821 0xc3c4e143eb869e 0xfac19c8307059a)) (q (w 0x1bac23d8707069e 0x1c042a486dd0d4e 0x146c13381870a96 0x1b741b182930aa6) (w 0x59c25b81f10a92 0x1b741b184fc830f 0x297438342678a92 0x146c0c3826708f6))) (q (q (w 0x11e421f41878e02 0x1b741b184fd030e 0x74c3cf41878a92 0x1c0423d870708a2) (w 0x99e28d848f0842 0x104a1b1c0750a35 0x130c38043eb8756 0x183413482a903ba)) (q (w 0xd3c17644378a36 0x9f613e8686887f 0x147221bc517086e 0x235438383410a7a) (w 0x10dc36e851b03ba 0x21243cf4341852e 0xd8c0df815f0f6e 0xd061a0851b0922))))) (q (q (q (q (w 0x145c1a08aff0bd9 0x7c40b3807e8683 0x9f41a0853d0a2e 0x19ea03fc70f0a2e) (w 0x1f141d7870d046e 0x3ea13ec4010752 0x2be21a0cb65008a 0x1f9419d4363889a)) (q (w 0xfec367433b837e 0x6cc34386bf04fa 0x11ec133870703ba 0x146c21087011216) (w 0x258c34341b38a1a 0x11ec38381dd0ca6 0x126400d851b0e02 0x15042e681c30a1a))) (q (q (w 0x1fa20d9c1b30bda 0x146c0c3881109a6 0x99e19d84ae830f 0x61c3378b0900fd) (w 0x1da40be890b052a 0x143423c801b0a36 0x113421d401b8366 0x14f427e407f85e2)) (q (w 0x146c083804a830f 0x123c0da811d0236 0x146c3b4851b02c2 0x12c03a81be8097) (w 0xbb2025c51b091e 0x1c3c45c833f00ea 0x70c380848f0dd6 0x774383801b0dba)))) (q (q (q (w 0x10fa025c51b0096 0xa4c23d870700ea 0x1b740f881670dd6 0x12dc28d848f0036) (w 0x6e02583550e02 0x61a025c48b04cd 0x23c200dc01b1216 0x144c4894167891a)) (q (w 0x172424080e10ba2 0xefc2e785c709c6 0x6ce20e8664830f 0x7c62e785570ba1) (w 0x6cc23d88bf0b95 0xc3c2da84e703e2 0x22a42e481870f2e 0x16f419283bf0b9e))) (q (q (w 0xf8a0c3c3b70b8a 0x6e454541b387da 0x6e624581dd126e 0xc0a0f8caab0525) (w 0x61c3b542678b1e 0x11ec276829284fb 0x143c29285c90036 0x2aac13e85cb1182)) (q (w 0x203a176c5b506aa 0x171c58c847d06aa 0x2aac13e85cb05da 0x61c17183a485db) (w 0xb8e44680f50b62 0x71c315873f0b8d 0x9f42e585b90b66 0xb8c08f85b500b2)))))) (q (q (q (q (q (w 0xbb60c382ed111a 0x47c17680230b61 0x1f0c446818705c6 0xb8e23d85c8823f) (w 0x2c62176c2fd0b71 0x10c58a82ed1176 0xb8c08f85b70236 0x47e035827d0b96)) (q (w 0xbb608f888d0231 0xbf62d8809b0745 0xcee08f888d0239 0xbb419d802305f9) (w 0x8e0c3811f111a 0x144426885290b91 0x47e2e885cb0036 0x2bc43a0837d064d))) (q (q (w 0x16f408f85250aaa 0x173c20783e704fa 0x104a08fc023030e 0x61c2de85c50c92) (w 0x61c207811f04fa 0xbb60c38412823f 0x17141768649081d 0xbb613e81870b7a)) (q (w 0x16dc2e082e30e49 0x9f42e5855f023e 0x16d417685cf09ce 0x16cc24185c8823f) (w 0x3bc58985b084fb 0x2ba4031811d0126 0x24e23c827d10d6 0x2bbc4d182310b61)))) (q (q (q (w 0x9f447c85be84fb 0x24c2b48aab0b6a 0x170c14b85af11be 0x156c2e840938c1e) (w 0x7c658c81f0852f 0x11e4242888b0b65 0x46c02085c703e2 0x170c14b88bb0b62)) (q (w 0x46c07b8b151676 0x7c64d185b100b6 0x7c60f880c3122d 0x264214bc3ad0b95) (w 0xd5411e80370966 0x103c46186d907a6 0xb8e46186d907a6 0x21bc11080b70101))) (q (q (w 0x18e42e486f502ba 0x12cc0fc842105c6 0x193c0d18535006e 0x7e637f88c30db2) (w 0x7e440d85571665 0x35a0fcc1a30cd6 0x2af40598aad10ee 0x7e438285570e06)) (q (w 0x1c120fcc3550dfe 0x2cca0fcc1f90ab2 0x7e40c186630ab6 0x1abc2ab86aa8443) (w 0x54c0a686c285c7 0x154c16f850285db 0x1b0c36082a71526 0x22fc18d862303d2))))) (q (q (q (q (w 0xb8c17688a9101a 0xef41db87af0166 0xb7e0be8355077e 0xf6c54982f90969) (w 0xd5413b8a1b054e 0xa1217cc40b0706 0x2cc17c86c303d2 0xa1620583550f5e)) (q (w 0x232c05b83ff14d5 0xd5401b8abd11fa 0xbf6259836885f3 0xe441b2856d0999) (w 0x163c42b82fd0036 0x1944040853b0a6a 0x135446442fd8ab2 0xc6c14382fc8637))) (q (q (w 0xea42ac86a5052e 0xf4c20583830102 0x5f416f8285079e 0x6a2143c355054e) (w 0x16418c41a982ba 0x195c37e82e90352 0xa1c357831b0353 0x5340b58175118a)) (q (w 0x10640e182f90582 0xd5404083a90556 0xa141e783d30816 0x16b2143c17d05be) (w 0x2dc2f883090056 0x174410d88cf161a 0x1bcc35786570c32 0x102c1d486f10d5a)))) (q (q (q (w 0xd5411d822307a6 0x190c0dd88c885fb 0x4d40d182fd0ab2 0x141404081f9030a) (w 0xa1c0be82df050a 0xa5c01587f285fb 0x1b9c35185cb0b4e 0xbe605982f88057)) (q (w 0x4d418483f30056 0x2041d481f9030a 0x5f416f828507a6 0xd5458f82870446) (w 0xac17c80ca8057 0xe0c1aa80810752 0xb7c14283cf07a6 0x23140d4402b82fa))) (q (q (w 0xbf401585590de6 0xb7c14283cf0816 0xb6a015c1c302fa 0xaa413c83d10962) (w 0xd5414385050056 0x5f416f82850816 0x5f41aa82850e56 0xd3c16d402b85be)) (q (w 0x53c13b82a70822 0x5e4074413586aa 0x2cc36181e901d3 0x2b3a0c2c3550f5e) (w 0x27f431c80b710ea 0x14d40598a951196 0xf4c0d183550a76 0x32c2ac86ae8353)))))))) (q (q (q (q (q (q (q (w 0xf3c20883430c5a 0xb040a880cb8792 0x88c0c2823b0352 0xb7c040802b026a) (w 0x534065418586aa 0xac09a898b0582 0x1b0a0d4c1850832 0x10640d487af03d2)) (q (w 0xac09a81850556 0x4d63b5802b86aa 0x104c2078adb0c91 0x6163d780810b22) (w 0x6a62d685590b4d 0x56c0fd81f702fd 0x14d410f821d02b2 0x1a8c14b81598a76))) (q (q (w 0x5620adc5590dce 0x1bc435685d1016e 0x1564328415982b6 0x8f40ac415b8cae) (w 0x6c20789910446 0x56c0c287af06aa 0x14d444d85d082b3 0x23bc0ad81850a76)) (q (w 0xb0420c822304f2 0xd543d7852b0f56 0x156414b821c82ff 0x98411181f502fe) (w 0xb0413c841911de 0x564292852b0f56 0x4d43d7818502b6 0xd5429d85350056)))) (q (q (q (w 0x126a015c1f902fa 0x19b401b84b30a4e 0xac59987e70ab2 0x1862015c1f90306) (w 0x1cac09acac50ab6 0x2ce1aa80b3157a 0xac11086030efa 0x1abc2ac86a48057)) (q (w 0x5fe292801a82b3 0x60e36b855b0df9 0x4d20c2c9e70035 0x7de1aa827904ee) (w 0x7e6323855b0cad 0x18e40fdc291159d 0x82447e8a950d86 0x7a40e1802b0346))) (q (q (w 0x195210ec35503c6 0xa9a110c6570aae 0x174210ec355043a 0x96c02f42858ab2) (w 0x1d82143c82d1192 0xc6216fc9ef065a 0x5440388287064a 0x3dc09e825b0aaa)) (q (w 0xfdc0ac805f0132 0xb7c104805f01de 0xd5415382db0322 0x64610e86030f5e) (w 0x64412dc0cb081d 0xd5415382db02a2 0x64610e87af0c06 0x64410ec2a906a9))))) (q (q (q (q (w 0x26ec25f84208323 0x42c16942878c72 0x42e10d8aa7136a 0xbe637e85590ded) (w 0xaac160827905bd 0x1ebc1058355019a 0xb3414642df8322 0x1e5404c80910216)) (q (w 0x246105835511fe 0xf4c08c897b09b9 0xd5410087ab077e 0xd9c103410b8f5e) (w 0x5d404882530216 0x1ebc0ac82c1029a 0xd5416f82a1032e 0xd9a048c1910416))) (q (q (w 0x12cc102820704a6 0x2440c8820b006e 0x9e412887e68217 0xac1aa85330d86) (w 0x644105826903ea 0x3a4155410b8216 0x42e04883550216 0x23f4361828703f5)) (q (w 0x70c150819703d2 0xac0d183550216 0x24604881910416 0x42e331855b0ce5) (w 0xd543bb85870269 0x94408541fb8efa 0x2cc13481f50a66 0x64404886030efa)))) (q (q (q (w 0x2af43be40918056 0x271c28540b386aa 0x14cc19141918976 0x39444381188403) (w 0x14cc1558223156a 0x42c0ae853b0a6a 0xd5413480b303ee 0x1182102c02b03f2)) (q (w 0x132c22b81911312 0xa04078852b098e 0xa840cb8135042e 0xac100801b040a) (w 0xd540fc877d0122 0x42c216858f04d2 0x22c20c8c0b303ee 0x85c29584cb0f7a))) (q (q (w 0x106410081350036 0x7dc0858191047a 0xac216858f0166 0xd540fc877d0122) (w 0x3c40fd410b84d2 0x1df40858183089a 0x18e40bb842081e3 0xa440c1410b889a)) (q (w 0xa940e181a30216 0xd54078877d046a 0x4d20c1c1f90056 0x3c41aa80b30ff6) (w 0x154c54140b38306 0x80440a801b01e3 0x88436187e7033e 0x285c15584531092)))))) (q (q (q (q (q (w 0x9a4048802b06aa 0x2a2a09ac42d0b1e 0x8040bc801b01e2 0xac11082470492) (w 0x3c6216858f0122 0x27f40cf84891199 0x3c401b823b0402 0xd5413480b30056)) (q (w 0x12cc59840f1841e 0x12243f380370307 0xaac09a80b301e2 0x96424d40f186aa) (w 0x5740d580590236 0x14ec29b823b1466 0xd5401580f10556 0x4d407486c0826b))) (q (q (w 0xd5407882790556 0x155c37d40e98166 0x1b043bb80f18dfa 0x18e209ac35504f2) (w 0x4d455e8acf152a 0x4d61aa827904ee 0x18e433483230c99 0x14cc01b84b30842)) (q (w 0x3a409a82690056 0x2ad20c8c1a30166 0x7de3f385330da2 0x7dc14082830d85) (w 0x4d40c880f10eee 0xac0d1835501d2 0xce2074c21d04d2 0xbfc09ac489069e)))) (q (q (q (w 0x6463a5857500b2 0x19a415382810bce 0x2b3c11a86fd0dea 0x3a40e181e303d2) (w 0xdc25984210c72 0x35c0d183550166 0x7a456782351082 0x12cc210863903c6)) (q (w 0x3a40d180b3006e 0x6442eb40d786aa 0xa9c13b82810c76 0x23f432b82351082) (w 0x70c06b815d0c9e 0x12cc210863901d2 0x68c1aa80b3006e 0x70c29d8537034a))) (q (q (w 0x1c1201bc02b01d2 0x10f45a340d78fe2 0xb8c22781bb094e 0x2cc50d82a705da) (w 0x149421085530d86 0x78c0f486c104c6 0x2440d1835501d2 0xa440784191806e)) (q (w 0x70c015819101e3 0x64601b822101d2 0x88401581c301e1 0xeaa078c03701d2) (w 0xd3c3b58411170e 0x6443f380f1090e 0x78c01b82ed01ae 0xd5405980e90386))))) (q (q (q (q (w 0xadc15c87a6806f 0x35e07c811a8167 0x3a638285590dfd 0x154c0ae88c905f1) (w 0xa12078c03702b6 0x2de0ad8297016e 0x14ec29b80f10355 0xdc3d740f18056)) (q (w 0x24316831882b7 0x1eac1e983bf04ae 0xd540a680f100b2 0xefc264415d82b6) (w 0x85c13b8af50a16 0xb6c16082a70aa2 0x5740c8c3550236 0x56c0788059006e))) (q (q (w 0x18b4416840e82bb 0x123418c8349064a 0x3c402c803702b2 0x180c0ae815102b6) (w 0x1eac1aa40f1806e 0x56c20580ca82b7 0x68c4d7814d0436 0x1ebc03b860302b2)) (q (w 0xc92065c355006e 0x86c1548199112e 0x32c16d81510506 0x180c0ac87af06aa) (w 0x96c30140cb806e 0xdc16d81510f5e 0x57651c86cc82b7 0x20405b83930669)))) (q (q (q (w 0xefc1e7840b118a 0x1ebc07885350752 0x2ad205bc0370c06 0x19b20d2c673072e) (w 0x1fcc074855902ba 0x694074c0370196 0x9e4134802b0a66 0xdc065835505b6)) (q (w 0xc1c0d3833c82bb 0x99c1818433129e 0x20434c801b0a0e 0xe2433983970da6) (w 0x236c3a080e90396 0xac29d8537016e 0x54430180f10122 0x8f40ad83e705b6))) (q (q (w 0x70c01b80cb0f5e 0x2de1aa815d0552 0x3a63d783fd08b9 0x514074840b1261) (w 0x14941fb8a5b01ee 0x2dc02f826101ea 0x5440ad815d0a72 0x2441aa82db046a)) (q (w 0x180c0ac87af01e2 0xba202fc0cb006e 0xefc20588c50636 0x180c0ac87af01e2) (w 0xaac0ba814d0d66 0x106406582a70512 0xdc02f89af0296 0x1eac1aa80770346))))))) (q (q (q (q (q (q (w 0xdc02f89af0f5e 0x6dc1aa80770346 0x26bc0a680a10196 0x68c1aa807700be) (w 0xdc30181590f5e 0x5340a882c080bf 0x69c0c8407782a6 0x1ebc015853b0a6e)) (q (w 0xb6c15581c30c06 0x35a015c03706aa 0xd4445040918c0a 0x2b740f0823d033a) (w 0x6a41aa802b0832 0xdc30187af00be 0xd5402f81a91642 0x1062015c0370f5e))) (q (q (w 0x33a01bc6c3048e 0x2860f6805f86c2 0x1eba05bc15105d9 0x14ec01580010e2e) (w 0x285c0dc40cb86aa 0x40ee80cb02f2 0x1ebc1aa853b0056 0x77442480368197)) (q (w 0x14ec01580010f5e 0x4e201bc0cb06aa 0x6244428a870172 0xc541fc82030326) (w 0x17c0468a710d86 0x874424803716a2 0x2dc0ee848b0196 0x43be87af05c6)))) (q (q (q (w 0xde1aa853b0056 0x1eea02fc35508a6 0xf4c477821514e2 0x73c0ed86030582) (w 0x8f402f81dd03aa 0xd5429d802b0002 0x142c01b405f806e 0x2361aa82a7042e)) (q (w 0x14ec01580750001 0x9dc04683bf14d2 0xb0416d8a21054e 0x7740ea81cf0c06) (w 0xd5429d802b0002 0x1ee202fc05f006e 0x17e02f853b0056 0xaac0ea88ab12a1))) (q (q (w 0xd5429d802b0002 0x64c16d8077006e 0xd5403b853900be 0x552046c05f006e) (w 0xdc15582a90326 0xd540ee873d00be 0x14ec01580010916 0xb6a046c08d016f)) (q (w 0x2dc10e82ab0326 0x29a205bc05f06aa 0xf4c1aa828104ee 0xa9c01b808d0c06) (w 0x17c0ea86b5035e 0xefc03b81cf05b6 0x77401b808d0c06 0x14ec0158001016e))))) (q (q (q (q (w 0xde3a9802b86aa 0x285416782d107f1 0xac149405f902e 0x1ce42ff831680ef) (w 0x2de015892a811b 0x16e2065c02b08c5 0x4bc2d840d78126 0x3c601588f881d3)) (q (w 0x6a0aac9bd054d 0x136c00d415989b2 0x576265801a82b7 0x6a0bac4b30841) (w 0x12f400d41898972 0x696015829e8323 0xdd20d3c4b3040d 0xac20441a98966))) (q (q (w 0x6be01584048357 0x6a0dcc02b09fd 0x12cc1b941bb86d6 0x7e6259837683ef) (w 0x14ba0fdc36f0035 0xac20342018056 0x81601584028407 0x6a103c4b30a4d)) (q (w 0x242400d420b89ae 0x8864c1801a843b 0x18c2124c97f0035 0xac47242538056) (w 0x966015892484af 0x278212dc9190035 0x263400d42618966 0x9e601589ea84ef)))) (q (q (q (w 0x6a142c02b12c5 0x12cc536409f813e 0xa362598454850f 0x712148c02b0c21) (w 0x21ec00d41c58056 0xa5e25984b68527 0xd6a14fc7550035 0x2df400d42a18966)) (q (w 0xb0625988e2854b 0x6a167c5ff0035 0x12cc22e420d841a 0xb7e015878685b7) (w 0x1c72171c52b0035 0xac13542e98056 0xbb601589b284d7 0x6a17cc02b0795))) (q (q (w 0xac27d417782ee 0x4de09b801a85fb 0x27020e8c1d10035 0x12cc30f43038966) (w 0xc563ec801a8613 0xc6601584b30b01 0x21b218dc8010035 0x103400d43238966)) (q (w 0xcd601588e6865b 0x107a19dc02b0a85 0x223c00d43558056 0xbae175801a86b7) (w 0x1be21b3c02b1125 0x6a015c02b0966 0x23400d426784ce 0x6e429801a811b)))))) (q (q (q (q (q (w 0x20a21b4c4e900ed 0x47408c806501d6 0x13c414c86d686d7 0x95c11885e28533) (w 0x1b840bf87db0cc6 0x13c436b82991182 0xdce03a853086df 0xdd60ee87b50fdd)) (q (w 0x1da1bbc06f0eb9 0x52441c438388f2 0xe4627680768713 0x1da1c9c95f00ed) (w 0x3dc551439789e2 0x2a8a1d6c37701ea 0xeb42bc844906ee 0xf2e19f8202875b))) (q (q (w 0x1da21e7c0ed0fbd 0x1d445d8aa3008a 0xf461608076808b 0x154c1a581ad06c5) (w 0xf6e2878076835b 0xf8e2a684830001 0x6321fcc0e10001 0xc444fd833900ea)) (q (w 0x6542a9884d068a 0x1b2a0cac19508ea 0xd7c03b43118c4e 0xff6098809287f7) (w 0x1da1ffc9a31689 0x207403b4403860a 0x2bbc4d187b2880b 0x96432a44078462)))) (q (q (q (w 0x1954474865684b3 0x102e16f86448813 0xeac1ae848d0c39 0x1f1c0d7435d8226) (w 0xefc32381250752 0x10362eb83c70b6a 0x106609088f70b25 0x45c18282f90c89)) (q (w 0x102a17cc40d0582 0xbe40408117060a 0x102e3e8807685f3 0x962206c11700ed) (w 0x191408b83050792 0x192c3208411064a 0x1c5410d840884b3 0xc14320864b04b2))) (q (q (w 0xaa212cc2f9022e 0x4c431e8b21144a 0x123c0eb838a85f3 0x112c03b41d782be) (w 0x106418285b50fa2 0xe2e2eb811711b6 0x102608b80b70cad 0x27340ed8a050ca1)) (q (w 0x19404244198556 0x8cc51e897900a6 0x18843a340538832 0x108c3ca845301b2) (w 0x16d40a781e115ba 0x175c0948593024a 0x28f442e82aa883f 0x1f5c04d808f083e))))) (q (q (q (q (w 0x28443d98119023a 0x164c09285b5145a 0x107e2eb86470252 0x34c4bc84eb05c5) (w 0x21404180810e8e 0x16c026876d023a 0x19140298409083e 0x4942da81290b26)) (q (w 0x14e2eb838b0c8e 0x14a069c2d70c35 0x191c0948593068e 0x1022029c5d70716) (w 0x19140f08a3d0832 0xe2e23f87b8868f 0x1dc1c583530ca1 0xaac1548a3d0326))) (q (q (w 0x191428a8117068e 0x34448b43478cae 0xaac1548a3d0846 0x106403b40d1868e) (w 0x45c06881e1147a 0x34632b86450a2a 0x18ec1a3c0e705ad 0x28f430d82a71466)) (q (w 0x175c0f081e703b6 0x16c07c41e78c8a 0x1db438f820d0ee6 0xb043a387451466) (w 0x79c2298a170552 0x14c320864b01a2 0x79e05b864481a3 0xc141c5c657022e)))) (q (q (q (w 0x103c2b283b70e8e 0x191c320864b049a 0x175c06885b5024a 0x191c481840e81a3) (w 0x164c09081290b6a 0x175c320864b01a2 0x3461fa805380a6 0x34206cc0d90111)) (q (w 0xd8407e424d80be 0x34e0e780d281fb 0x3dc31d80e505ad 0x28f406983010c36) (w 0x1c5455480331006 0x39405e86410c96 0x6dc07b863b0082 0x4842da811d1422))) (q (q (w 0x34408d824d0b26 0x104a069c5d700a6 0x47408d80d306ba 0x34e02980d10c96) (w 0x104c18287d103cd 0x4842da8657022e 0x175c068824d0b26 0x22140358a10836f)) (q (w 0x34c554807d0e82 0x192c32081b70e2a 0x9342c981210b6a 0x14e2eb805301a2) (w 0x255a068c3050815 0x272c1f3827501fa 0x4ac32386410cae 0x16d409385930c96))))))))) (q (q (q (q (q (q (q (q (w 0x175c029863d0246 0x34c068874081a7 0x191c3228515022e 0x18f409185b50256) (w 0x14e32b85d700a6 0x29fc2bf87c10f65 0x6a068c0530faa 0x1d1c0f3401b87a6)) (q (w 0x190432582451086 0xc140298657022e 0x192c530803681a7 0xc1402981170c82) (w 0x45c45f803681fb 0x289406680fd060a 0x14c32285150552 0x18f432b864b0c82))) (q (q (w 0x3442da8593025a 0x1dc0b38746806f 0xdc32886250c9a 0x5b40bc80cd0caa) (w 0x45c15482ab144a 0x1454096863d060a 0x3442da85930c8a 0x1d2a01bc65700a6)) (q (w 0x186c327827f00f2 0x289413d81d50c76 0x19440e180530f42 0x4b431e803711fa) (w 0x3442da80d30b26 0x1e61e48628806f 0xcca01bc053006e 0x33602986410c96)))) (q (q (q (w 0xcd430d4037806e 0x45c312864d03ae 0x289432a84070e8e 0xbe43d0827b1572) (w 0x18f4097859312f2 0x16d401b86470262 0x1032069c05301a2 0x9ec55c84070e8e)) (q (w 0x164c4bc82f90f42 0x4c431e8053025e 0x3442da80370c8e 0x3f423c838881fb) (w 0x289415580d30ca2 0x164c4bc82f90f42 0x4c431e8053025e 0x3442da80370c8e))) (q (q (w 0x4c4424863c806f 0x34e01b80d10b6a 0x18f40968b050b25 0x34c32382591092) (w 0x16d402986410c96 0x2c1207ec03701a2 0x4c42c9864704b2 0x14c320864b025a)) (q (w 0x3320b6c0d10b6a 0x237430d40cd84b2 0x164c38981db0ca2 0x19540668647025e) (w 0x18f414082a7046a 0x195c08b80fd02da 0x52c06885b500a6 0x45c3cc40cd806e))))) (q (q (q (q (w 0x195420380810cae 0x11fc02980370aa2 0x7b432881db0c36 0x4c431e812f0b26) (w 0x191c06980d10b6a 0x1d1c20140d38c8a 0x192c2038b0501fb 0xdc2a881170c82)) (q (w 0x4720b6c0d300a6 0x2a343d983dd1626 0x334320809f10d6 0x14c51082130412) (w 0x264c07e409f806e 0x27c45b89e30f06 0x29c02a89b507e2 0x2884108814102da))) (q (q (w 0x190432582810aa2 0x52c0688053022e 0x14540698037029e 0x3f202ac6570c8a) (w 0x164c4218b05048a 0x15404fc63d025a 0x14c08b86410c96 0x145406980d10b6a)) (q (w 0x27a02ac6570c8a 0x14c08b86410c96 0x145406980d10b6a 0x15442486570c8a) (w 0x261c2074037806e 0xfcc1a4899280a7 0x298a029c053136a 0x15618286410c96)))) (q (q (q (w 0x15602a8305081d 0xe7c01f81bb0649 0xd0c456403f891a 0x127c01f88a9077a) (w 0xe2c3a387490582 0xfe320864b00aa 0x14a4327405580f2 0x191432b851507ce)) (q (w 0x141c267824f0ca2 0x86c20789b505ea 0xfc02a864b0c82 0x1d241df84ee807f) (w 0x1e60878ad480ab 0x1a2204fc82300ed 0x49c00a40cd8dbe 0x34e242807681a3))) (q (q (w 0xbb207ec4450371 0xbc0714117867e 0xf8c1474007800e 0x2bbc4d1878e805f) (w 0x4bc2d040e38462 0x29420a0c6d50b8a 0x4c444a416d8186 0x5e4412867c82f3)) (q (w 0x4842e0417981ae 0x241a0dbc59d0bc2 0x1012079c0f30252 0xcd400041b99576) (w 0xea42b58656839f 0x75612c8647006e 0x18220f3c2310f65 0x1a6034806f150a)))))) (q (q (q (q (q (w 0x5430481330f1d 0x2534109831680df 0x74e0ec81d30cf6 0x8460ba848f1295) (w 0x844109c3df1545 0x86e1fc821184ba 0x8d640388bd0d15 0x28ba122c5fd0dd1)) (q (w 0x5440a68153002e 0x9361f486c6802f 0x5440a9814d08c9 0x96613686f2849f) (w 0x97621484270ec5 0x1b9412e83e50dd1 0x109413b86190aa6 0x53412782d10856))) (q (q (w 0x1ba212ec15102a6 0x109c23c847d0ec6 0x12243b142778852 0x22d213fc429084e) (w 0x2b6a111c2231032 0x1da160c63707a6 0x139c12e42d1883a 0x97632582c10dde)) (q (w 0xb4216bc3c10c41 0x1bbc27382ed849e 0x228a160c64b0582 0x27d217ac2c104ee) (w 0x1dd433380e504b2 0x2a0417a825d0422 0x204c325815102a6 0x109c13b86e313aa)))) (q (q (q (w 0xb0423c814d084a 0x168409981a48423 0x53454081c303be 0x1b54127815102a6) (w 0x88c245873d0422 0x5440a9814d1502 0x2b3c27482ec8447 0x9761f186e484b3)) (q (w 0x97417684ed0c95 0xe5c56742778446 0x109452e8abf04ba 0x5440a9814d084e) (w 0x5fc3258813049e 0x275c39e427784ee 0x53423c82c18952 0x88c214842702a2))) (q (q (w 0xbd635c831485db 0x53421484270581 0x962160c22302a2 0xbd40a9814d02a2) (w 0x54c0a68a8104da 0x93c000866702a2 0xb042a984870dca 0x186413b822305da)) (q (w 0x88e0a88153029a 0x18da12cc2910001 0x1b1a13bcadb078e 0x1ba410886d5153e) (w 0x2a0430c826d0446 0x199c0a88153029a 0x9dc37742c18dca 0x192c27984e70d6e))))) (q (q (q (q (w 0x73c1d682c084ef 0x93c13b82230dd2 0x93430c41cf9026 0x54c0a882110daa) (w 0x2b6c5ac424d829a 0x5440a681530752 0x1b920e7c1cf0422 0x179430c827510c6)) (q (w 0x5440a9814d1502 0x88e12682230dd2 0x168409981cf04f1 0x934363822315ce) (w 0x2a0410886d50582 0x73e0a8814d02a6 0x1ada108c47b0dc9 0x192c27984f11146))) (q (q (w 0x54451783db0447 0xf8a126c14d02a6 0x1b94126847b048a 0x73a122c553039e) (w 0x2da126c5530bfa 0x384111824d04ba 0x5440a686190d8e 0x2b9c58d424d82a6)) (q (w 0x8f41d486130282 0x14a41438adb1032 0x1b941f4824d0dd2 0x143c122817f0d8e) (w 0x53430c8401039e 0x1da0a0c15302a2 0x5c37482111026 0x50424d40178446)))) (q (q (q (w 0x9fc00b4141802e 0x28fa00bc1410daa 0xebc4b34141929e 0x1743988336829b) (w 0xf8c2e9405d802e 0x8d4403865882a3 0xb341be8a3682a7 0x123427782d0839f)) (q (w 0x1da108c0e108f2 0x3841fd42238e76 0x9165b48076846b 0xc92126c09d09bd) (w 0xaec1d9841306fa 0xe744a7424f802e 0xaec418832484bb 0x282c2094277802e))) (q (q (w 0xe64209427f812e 0x9de13b827f04ee 0xc1a13fc37f0f15 0xa1e5248371059a) (w 0xdc2160c2850ba1 0x25c14342ed859a 0x126c4648234850f 0x5b217cc41d05eb)) (q (w 0xe742a98277129e 0x1e345b488fa860b 0xaec0708b8314ae 0x253c1cc80c5012e) (w 0xe7417c8553060a 0x13c42bb42f9850e 0x1d42182cb830f66 0xbe4182831580d6))))))) (q (q (q (q (q (q (w 0xe6406280970576 0x2adc1474287850e 0xbb418a830685f3 0xa1e04b8287017e) (w 0xc5619e801f02c5 0xb541ce83950101 0xce216ac3650162 0x1ecc1f4806b0796)) (q (w 0x214427986470cae 0xb243fe848d05aa 0xe74013808106e2 0xcce1438277012e) (w 0xcf400f806b027d 0x1e9404b848d062a 0xb4218ac2870666 0x1ecc2bb84f1090a))) (q (q (w 0xccc3d28001012e 0xce618a80e1050e 0xe0a1a1c0e105a1 0x1ac19e834981c2) (w 0x1c621aec2870666 0x1743d681c91172 0x1d7c27787a90376 0xcdc19f841d06ba)) (q (w 0x415d806b16d6 0x38414383330f4a 0x84419e405d862a 0x17419c8071018a) (w 0x1e3202ec333050e 0x11e41a14315816e 0xce602e848d12be 0x129418280d30aed)))) (q (q (q (w 0x31419c833d00d6 0x402e829703f2 0xa1c4c483330f4a 0x604b82bb01c2) (w 0x2b240fb8381039d 0x40328113122a 0x50c0a282770c12 0x5c04b82bb028e)) (q (w 0x14fc18a860680bb 0x54403b40d381c2 0x25c55180e101a6 0x15dc0dd83a081a7) (w 0x13b427984f1008e 0x25c551813f01a6 0x34e00b8001006e 0x34c03880270b35))) (q (q (w 0x34c12e8a4881a7 0x34c16a894e8227 0x44c05f808109e6 0x235a069c001006e) (w 0x3140b689150286 0xb1c18982ed017e 0xcc408d8043060e 0x413b80970576)) (q (w 0xb241b8411381a6 0x25c1ce80270ffa 0x295448a829282a3 0x154c00082bb00ba) (w 0x194069848d0b1e 0x9dc04b801f0f3a 0x44c0a8833700d6 0x1cc202ec0d3091a))))) (q (q (q (q (w 0x5c15d834d04fe 0xd0c47585671596 0x11e401b8277017e 0x402e8489091a) (w 0x912000c98901a6 0x107400080ed060a 0x46c4c48211018a 0x34c246805d0656)) (q (w 0x607082bb012e 0x1d7c3d68b250e31 0x1cba02ec5670f52 0x25e00b839b0776) (w 0x572069c2970725 0x5c42141138b1e 0x73e11c878082a3 0xb4a0fbc93b04f1))) (q (q (w 0x5c19241f9802e 0x91600b88a88423 0x1cba12ec0171019 0x5c4674277802e) (w 0x9fe00b899684f3 0xf0a008c0170021 0x5c45f4287802e 0xb1e00b87148527)) (q (w 0x26aa169c01707a9 0x5c29842d5802e 0xc1600b85d485db 0x2312183c01710f1) (w 0x5c4b84315802e 0xcae00b8b2e864b 0x32152c0170549 0x5c530400d802e)))) (q (q (q (w 0xcce00b83aa8663 0xc7219bc0171325 0x5c0fe431d802e 0xce600b895083fb) (w 0x2a5a19ec0170e61 0x5c1d0434d802e 0xd8600b874e86bb 0xc8a1b8c01707d5)) (q (w 0x5c21e4323802e 0xc5e00b831686fb 0x24121bfc0171159 0x5c1d94383802e) (w 0xe4e00b84c48713 0x19221bcc01706f1 0x5c0464395802e 0xdce00b8372811b))) (q (q (w 0x1a029c01700a5 0x5c0e94007802e 0x20d40ee809e802f 0x198c323810f020a) (w 0x41412c86d8813f 0x2b120e9c647021e 0x122c42482a90f9e 0x43c129425983a6)) (q (w 0x122c2fc8258872f 0x74e04f866303a6 0x966417836302c9 0x27e04f81d30555) (w 0x1b6423d883500ed 0x27c36d8663020a 0x21f40138a3e813f 0x27c12580f70e46)))))) (q (q (q (q (q (w 0x21ac2f1409f8eea 0x1b841b782570c12 0x198c27683770d8a 0x191c2798081075a) (w 0x27c32382990fb6 0x41628f8690813f 0x1ab415982b511a1 0x74e2738185052e)) (q (w 0x6140ba82d91581 0x6160e986a90eee 0xac43ab83e308d5 0x74e32d8521056a) (w 0xd3c354838f0d29 0x1da40df804b04b2 0x77415982af00ea 0x2cb2025c65b021e))) (q (q (w 0x11212bc95b0002 0x1a34022c3730186 0x77424382950096 0x19fa025c18503a6) (w 0xa1c12b402f805e 0x1a3412cc973030b 0xab427384f30d52 0xa1c147867e850f)) (q (w 0x29741f181050096 0xbc0d1821b02fe 0xbe14381050096 0xbc0e980751359) (w 0x16ea082c2870ade 0x2fc1a7860f050a 0xdcc44f81c303be 0x1a341708377008a)))) (q (q (q (w 0x19d401781d3020a 0xb42017c69f0096 0x1a6c34f848109e2 0x119a017c0e1005e) (w 0xbc35182b50562 0x1da017c69f0d5a 0xefc12b404b8a46 0x74e0ec81be820b)) (q (w 0x9da017c02f0c7d 0x12341708257076e 0x123c0af81d283b3 0x314061878c83a7) (w 0xa1614b83d084ef 0x1a5c33b81330b31 0x103c47b8244850f 0x49409086e115be))) (q (q (w 0x2b7a14ac6af0be2 0x46c096827700b6 0x2bc4077868b0232 0x9de39d850f0d5e) (w 0x4841fa805f15bd 0x9de13b85f1052a 0x1da091c12304d5 0x38405b426b81c2)) (q (w 0x34e07080d2816f 0x1a1214ac17f1191 0xcfc102429983b6 0xab6242826a840b) (w 0x13cc22c820d0d79 0xac611482e8855f 0x48a159c3df1039 0x13b415741238452))))) (q (q (q (q (w 0x38402586cc855f 0x12e1598651055e 0x384159887300ed 0x1af4279865080ef) (w 0x1dc025866d0892 0x1de070822c8097 0xc62078c0e101e1 0x38419d422d81c2)) (q (w 0x69607081a4855f 0x87a14ec0e10539 0x384474421f81c2 0xad607088668567) (w 0x72168c0e10c49 0x3842b1401d81c2 0xb7e07082de85d3 0x62a18cc0e107c9))) (q (q (w 0x38417e402f805e 0xbf607083348317 0xd9a19ac0e106a9 0x384015433b81c2) (w 0xd5607083688057 0xa121b1c0e10721 0x384111428581c2 0x21cc3d482ae81c3)) (q (w 0x17aa111c295075a 0x5fc18d4295824e 0xc6e20083fc855f 0xd521b3c17f1181) (w 0x22442c743558902 0xdbe1a7839486d3 0x9aa03fc48d00fd 0x2adc135438f87c6)))) (q (q (q (w 0x5960a481648723 0xe0406e891101bd 0x11ec135439586f6 0x1f4c3f28a8a8733) (w 0xe764af826a8737 0x1a0c3358b170e05 0xaa1cfc7050c9e 0x9aa1d0c95f156e)) (q (w 0xf8c12943ab8a32 0x12ba129c64f0c76 0xdc420840fd81fa 0x9ec1c982648767) (w 0x52132c0ef12b2 0x212419240e981d2 0x5ee0bd8aa2864b 0x2b2c03a83df1672))) (q (q (w 0x77c14c43938192 0x245c0128aa28533 0x176c1ef857d0777 0xeea1e1c131024a) (w 0xe4c1e183df1672 0xa6423d858c8727 0x11e403181bf03b6 0x1dd40778a5e8533)) (q (w 0xa64565847900ea 0x32420081310726 0x8ee11d83168533 0x212411d8837048d) (w 0x3240f68b3d139a 0x40c042423b903a 0x26c403289f906a6 0x17a411d871b03da)))))))) (q (q (q (q (q (q (q (w 0x163414c83e3024a 0x100414c83e30192 0x4bc14c83e30b4a 0x17243ea85d28193) (w 0x8ee1f18b390192 0xf8c11d8a7f0b91 0x94039423b8192 0x1dd408e8aa301de)) (q (w 0x2ce411d807507be 0xf8c03a87cc804b 0xf8a039c4790b4a 0x1cc09485e90ed2) (w 0x3cc0f182a90326 0x9456581cf0466 0x2040a685de80e7 0x2c405c80bf158e))) (q (q (w 0x29fc4dd885f0bde 0x16920a6cacb0bce 0x85c10a814d0252 0xf8c0f1848501e6) (w 0x1c5c15582a707f2 0x2b2c2a281cf00e6 0x11ec2d24073804a 0x17aa0a6c0730b4e)) (q (w 0x534094819391c2 0x84a012c02500e6 0xdaa039cb3914fe 0x2ce453f80150172) (w 0x9406480d71052 0xdac3c7414d8802 0x1e3a0e7c8ed14fe 0x73c05e80b91672)))) (q (q (q (w 0x35c414814d0266 0x5360648401004a 0x58c22181b50cf1 0x73e05986a4836b) (w 0x4fc0da41e388f6 0x6d6246813b056e 0xfe4242869304d5 0x15dc09d87b309e2)) (q (w 0x299409d41b5836a 0x594190413b836a 0x13bc1354165831e 0x84e2788640836b) (w 0x9aa11dc0130275 0xdc47582998192 0x145413285e0856f 0xadc28782770e76))) (q (q (w 0x245443e4265824a 0x55c0b34277802a 0x18041fc4167843e 0xd4e04e826a856f) (w 0x1864422809d125d 0x78454a8b1f155a 0xee4195436b83b6 0xdac0ac82e30226)) (q (w 0x67408188468657 0xcac15582a905ee 0x30c0168b2106c6 0x268c48b811b0002) (w 0x40e125873b00ca 0x2b2c1188b3904ed 0x2d843c985d884ef 0x1944d181030236))))) (q (q (q (q (w 0x4bc064803704ee 0xaa081c265024a 0x21a448a412f89da 0x7c45654265823a) (w 0x1c407441f18802 0x9f411882651672 0x170a074c10303e2 0x8c41ff4103823e)) (q (w 0x5b443e860883e3 0x9aa0b6c2311672 0x3a40b642658ace 0x1c8c42a860882db) (w 0x9de4d1824b0892 0x9dc370860b0cc5 0x4842cf809f07f2 0x3a4081816d0bc6))) (q (q (w 0x9de032809082db 0x9dc0a882b90f35 0x3bc02f415182da 0x5460b6815113f2) (w 0x5b40a88b3b0f35 0x165409085d882a3 0x9f63a6894e84ef 0x9f409088bb0bcd)) (q (w 0x3b41c68479090a 0xd4a13ec0430076 0x23ac13542f79176 0x9f429182f68657) (w 0xec02181b704ee 0x3a4081803701da 0xcc4056404382a2 0x13b41d540ad876e)))) (q (q (q (w 0x10e02187c084ef 0x9f623f81cf00a5 0x1d341a78617066d 0x9f42f481210b4e) (w 0x11fc1f18485039e 0x9f60d1838d08f2 0xc540f4879708b5 0x33c1de83bf06c2)) (q (w 0xd3c3b584890526 0x169c09085ea819f 0x16ac16885a283d3 0x2d0c18783bf0f2e) (w 0xa4e19b84110826 0x168c060805910b1 0x103c12b81cb0122 0x33c1498211076e))) (q (q (w 0x24425085e68183 0x24610883b704ae 0x1e5c2f782d10bcd 0x104c419830f077e) (w 0x72404883370822 0x33c0f480c10242 0x5b40748103006e 0x1772021c04302a2)) (q (w 0x40c02185990242 0x1aba021c15101d2 0x5540ae40918566 0xefc3a18091053e) (w 0xaec16282c31522 0x5b4118802d057a 0x30647580e08123 0x9f4021809100a5)))))) (q (q (q (q (q (w 0x5440b680e90206 0x16b409085f08087 0xdc27380b68123 0x2440f481b708fe) (w 0x68c27a88b704f6 0x3a408181510086 0x24605980ce8087 0x16aa021c16d0086)) (q (w 0x104a05bc5ef0242 0x2dc1df840f06de 0x5b40a880e90206 0x2de0b680530086) (w 0x2dc16187430b21 0x10e0b6838d0086 0x10c05bca6507f1 0x1d452c877481d3))) (q (q (w 0xeb412b88d90207 0x9120a8c04307f2 0xfe407481510ff2 0xb2021c16d0086) (w 0x2ec133855502fe 0x84412b824f064e 0xf04209840f054a 0xbb404b82568177)) (q (w 0x36c0b982a2812f 0x8e412a40e98472 0x5460478011142e 0x21f20aac0650ed9) (w 0x3fc42f416d817e 0x287413541b7854e 0x940798515036e 0x1e340a1860914d6)))) (q (q (q (w 0x1dbc3b6803b02a2 0x2fc3f081550176 0x44a05dc04302da 0xf1c1c2829f065a) (w 0x7ec04c820d0f2a 0x2ec0a284490faa 0x1dbc3b6803b02da 0x10c05f87e106b6)) (q (w 0xf1400c84c08133 0xa9c10a80df01b6 0x52c05f876d1092 0x26400cc0430466) (w 0x23c14480e88133 0x5240a184490faa 0x1dbc3b6803b017e 0x2d9c18b807a811f))) (q (q (w 0xfb439f87cb0aee 0xa241d687dd07f2 0x1e34134876f0b0a 0x6dc07f885c80f7) (w 0x1643f0808f00f6 0x5440e1876d0076 0x2fc15382ab032e 0xca418f407b8ede)) (q (w 0x67c0ce808f865e 0x1ec11c80110eda 0xe9c01b80990032 0x23d43f0841b03f2) (w 0x26c16b83f5017e 0x2ee02187d50ede 0xaa40cd8199011d 0xe9c0fc83f50176))))) (q (q (q (q (w 0x26c20d82d711ea 0x1dbc3b687d50022 0x26400c807b0472 0x10c05f87e1006e) (w 0x1cfc17085768023 0xeb413183f910b6 0x23e05f81a701f2 0x14e05f87e100a5)) (q (w 0xacc24a8b1f0049 0xf841b283a30752 0x181c029860907d2 0x16415481c3011e) (w 0x16243c6829701ca 0x26400c807b047a 0xec0088145006e 0x2fc3f0876f0eda))) (q (q (w 0x14b430440258086 0x1941ca405385ae 0x181c02981a90592 0x9a4268803b017e) (w 0x443c68589004a 0x1db401d807b047a 0xdc04c80430ede 0xa843b640118032)) (q (w 0x4602180990022 0x1a2c2d681330dc1 0xe9418483a68033 0x10e126826a804b) (w 0x8bc2cb81210bb5 0x16619083f880a7 0x6fc0e081710671 0x44032882880f7)))) (q (q (q (w 0x440bc80bf023a 0xe1a04cc1f1011f 0x2bbc00880bf0636 0xfe204cc099011e) (w 0x2a8c2bb824d055a 0x26408a83831266 0x23c01b88d900ca 0x2140b980348133)) (q (w 0x8c403740358106 0x2fc59f801111b2 0x23c04c80110536 0xb5c096878880df) (w 0x3c33b85990fc2 0x2364008838d0576 0x266029811e8107 0xf04076804f0159))) (q (q (w 0x13c16e878e809f 0x8c420a83c1030e 0x13e46c801107e6 0x441e08053030d) (w 0x266008809880a7 0xcda029c0530825 0x13e0418053009e 0x1dbc3b6807d0201)) (q (w 0x4b4011888d0782 0x1e3c00a81470286 0x8c404188d90022 0xb5a00ac04f1672) (w 0x46401d80f90136 0x5404c80bf0eda 0x51c121401580de 0x3741b680df0062))))))) (w 0x4418286210702 0xf0441f835711b2 0x8e1e08413017e 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1728663),(3,65289115477105685801607303),(6,71938207521027039251513483),(8,14429986849),(10,968376184130715681),(11,9187564043225642967215),(12,1008911879311949857),(13,1121520014421336178),(14,302093037066712476841127903264),(16,8781686103768810471592),(17,8302003191211554324513),(18,968382781603332211),(21,7919788142),(22,106115355795602),(23,15052993577442018517068),(26,62871522002217068389302406),(27,442401),(30,1080969473349263407),(31,15100780598),(33,1035930177064779831),(34,1040449723235164294),(35,14362001441),(36,14362820694),(37,16107331696),(42,126458938466423),(43,534852967607865303783185719431),(44,8781487939885433176110),(46,8855473106449846951984),(47,15100772497),(48,127007552839815),(52,8265006132367400755233),(54,788195359691563040),(55,1008924526514225185),(57,11745337497),(59,544971293066715168),(60,1117025211222253623),(61,8781483443984602022030),(63,9187564043226314047631),(64,1753174),(67,995394484165582994),(69,132506252443793),(70,75264524642104469267742834),(71,123159731994657),(72,132506252402881),(73,1008889883777048600),(75,1071983719336845454),(78,126451823632439),(79,123158255755360),(80,8892402623947396882577),(83,869294244422115472),(87,14362271850),(89,16175079619),(90,16711950537),(91,1597486),(96,136351924994103),(100,61029405171737),(101,309521886154502435021900972058),(102,9150593972439249518625),(103,1085491219684409537),(104,44131105699797613446176797),(105,15435980910),(107,1008911879848075288),(108,65591900392890994256912524),(112,12483215470),(113,968379483538202688),(120,67077591982135),(125,108863396364426),(126,596759037696458597663236620344),(129,126456320876678),(130,136904701649111),(131,1071953480082743435),(133,9187564043224099496110),(134,71937949248595609076744330),(135,132499137585207),(137,1099004767009914994),(139,941305654273114137),(145,292766415063326745),(151,7718420535),(154,132506252296334),(155,75264524642091272980537458),(156,873790146729820294),(157,94018043199622),(158,873796743799586950),(159,124804368777350),(160,15973531823),(161,873791246241448070),(162,873793445264703622),(163,873797843311214726),(166,79172287078433),(169,105565599793213),(172,136905640812658),(173,134704470073458),(174,1099002567986659442),(177,8781690634857772073094),(178,589328978797445871402046537862),(179,70126220901749340775047190),(180,8781492448434473623694),(186,1859699),(187,1121523863517569138),(189,788221753809813642),(191,16845856882),(192,1071978221309370566),(193,15973433459),(194,1121523315238338754),(196,138005152817266),(197,68727396458543),(198,95669055742090),(199,102266125508746),(200,134705409843314),(201,131951865225244),(202,16846266539),(208,106115489980561),(210,35737886392352),(211,98968060182643),(213,53332220182560),(214,75869282744861207026852011),(215,53332488683552),(216,136904768495797),(217,4612235507614672707613),(218,126458199490670),(220,131953073274998),(221,118211795902578),(222,9187564044323611082927),(226,63229100089403),(230,10335993991),(231,15101091952),(232,9187564043226246914162),(233,1085494515534733454),(234,14563565622),(235,127005338443921),(236,127008694263950),(241,123708145262699),(243,968360240809558070),(245,8892168412026620747834),(248,1008924524568256608),(249,126456387985547),(251,477434892922847264),(254,106115490021547),(255,9187564047073933918377),(256,563017030879117372),(257,53332488618016),(258,114905475416152),(259,16845848691),(261,136905641074802),(262,118761685409906),(264,123709286916290),(265,13087203431),(268,9150422798818159280241),(269,127006143307822),(270,15973441650),(271,531455546046595094),(272,9187564043225643262066),(273,1080982120619196528),(278,7718420567),(280,14429692051),(282,131956831371382),(285,107213860454534),(287,1121523315305160857),(290,1013429227600052418),(292,9187564043226247241842),(294,126456320417847),(296,549472143847866410),(297,837765196390776886),(299,15503917271),(300,1121528813870309570),(301,9224493557421235150962),(302,1085491219483205826),(304,136903225057395),(306,1035951067785707616),(309,8188248174),(311,65591900248762061748813964),(312,16643973226),(315,102262299803703),(316,1121520016837673154),(319,1121528813870358736),(322,16643940462),(323,1008913531800780833),(325,5050916748228279694518374927654944),(326,1121523313761656947),(327,864758206584176687),(328,64878367170607),(330,8855139778499468075025),(331,1007731),(332,549504032235069465),(333,1008911879848984609),(334,35738154827808),(342,67078128984111),(343,1017931725836279922),(344,292764215503167505),(346,544983387358937113),(347,106115221299246),(351,846763051541749900),(352,5608368680499316916256),(355,121510599205058),(357,136352327991353),(359,9187564043225642999922),(361,1121515617918664857),(362,1071974918881656967),(364,132504104689839),(365,75264487744115471537471603),(366,44131105699797613446176793),(367,63229301317719),(369,1121515067424546930),(372,549505682912428097),(373,9187564043225575850098),(375,16174882958),(376,1121528813870252208),(377,8855446081008154804368),(378,16778215542),(380,1035933475599728687),(381,1121528813870391469),(382,67078129066031),(384,6826088037025628405894),(385,9224214303453918412915),(387,132505379938498),(390,130855642644622),(392,16107036762),(395,9187564043223227007144),(396,68727396507755),(398,123708078497937),(401,75264524642107217510154355),(402,8781519470582597779624),(405,136347630026807),(406,8523418198480667705458),(409,1071978221913374862),(410,67078129016879),(413,2535603291075452371180973009010735),(414,116562259886225),(416,108863396601998),(417,966766),(419,5755794011002688102429),(420,16040018038),(421,1121528813870399654),(422,98967590600871),(426,67077927690343),(430,8781690634858913235118),(431,16108011631),(432,72846562326917117671702722),(435,127006143799410),(436,1085492317719527601),(440,1071980421205065870),(441,127008022847638),(442,9187564043224099520687),(443,14429839495),(444,1121528813467697346),(446,8781690634858912923816),(447,1013424278791012509),(452,123709823664281),(453,7919747126),(455,95665699864683),(456,126452025442351),(459,1085434587788042295),(460,67078129066091),(461,72846562178273588138049675),(462,126452025417838),(463,1116998273187266592),(464,15435980847),(470,14429937839),(472,8855446079355061403737),(473,130856984903822),(485,114905475416096),(487,96217804750987),(491,15033663581),(492,1008925627905581208),(495,1433747),(497,11677851755),(507,15101141148),(508,1425454),(526,123),(535,4612231017210325770269),(536,621521163913794005111881080892),(544,864744460675186720),(547,8855121781696299016225),(548,14429937811),(551,132506655137993),(553,136902151110809),(556,119304998051895),(559,837722862910914592),(564,486447590205251631),(569,1116978473857392668),(587,309521886228307428464094838833),(589,2048241),(590,117657945882763),(593,1008923974476578905),(623,126456320417850),(631,15436791927),(635,37783396511001936975593504),(640,8523373161384680743014),(652,12483256435),(679,1008885488482263073),(686,136905372786883),(688,72844901764127625510502540),(691,126458870554720),(696,977349845126135840),(697,15089887040847405711394),(699,1035908187906162790),(700,11745312907),(702,106114617319563),(703,86322065752118),(705,1080944184179867760),(706,702641815480746012),(708,1116972981198831736),(709,7932942210597533524001),(710,1008911879848673313),(711,1884387),(712,14497112150),(717,130855172423818),(724,107212048482320),(745,80273610948714),(761,74962293218733705947341000),(762,127007552815239),(764,1071958978312134825),(765,1121528814205984944),(772,1008886590141939808),(775,1008889889078911009),(777,563003285842886688),(779,130856984879302),(784,118761685926041),(791,1121520015294005401),(793,134705275666588),(796,1121528813870399662),(801,136904701403248),(815,9150593984536695742522),(829,1121528813870317752),(868,15436013658),(908,15436054647),(912,1121528812326477993),(915,130304208887976),(916,657605269786771562),(921,869298093518168209),(922,4464621008333423632416),(923,1080949679992873053),(924,1121528813870252205),(925,1523835),(931,16644751479),(932,16644882551),(941,707145415577878634),(943,15436013674),(947,102814136188982),(949,16175079640),(950,14429659278),(951,14429667481),(952,563003285641371677),(954,1433754),(955,132506654875817),(956,1013428123927216264),(957,71939572733224073483600006),(959,562985691509030944),(962,12483256378),(965,9187577558973267247304),(966,80273610948732),(967,864771402066083904),(968,837749804301860922),(971,127008023118026),(973,15101149329),(980,131956831346800),(981,136903694753961),(982,126453501845520),(984,117660630048832),(985,80273610948662),(991,1117015865775882297),(993,1532043),(998,1071962825931726990),(1002,10537345171),(1003,12550611091),(1006,102814740168794),(1009,9150670551779152240813),(1012,11745312918),(1013,136352327721024),(1014,136354475204704),(1018,8265006138415116664865),(1022,1035945575462789254),(1026,1117024661869035577),(1028,977349845126438944),(1038,16107552879),(1039,702630265709109302),(1040,123152752181295),(1041,123156980162656),(1044,1008911880117420065),(1045,127008761372838),(1047,1121528814339752105),(1053,118210050629785),(1054,7084382987553988771984),(1058,1040455773166354566),(1060,12953493680),(1061,702640713217089569),(1063,12550643862),(1072,1116998267818156087),(1073,563012083009683516),(1077,11745337483),(1080,1116976274834137143),(1087,544971292731113504),(1088,1071968874788929674),(1089,1116999922856960055),(1092,131953878491194),(1094,118207634554904),(1100,4169256924873861890073),(1102,130857320177834),(1103,13960265903),(1106,123709488234649),(1107,9150670557827942441133),(1111,1085474174569488529),(1113,15973613763),(1117,127008023068814),(1120,16779108527),(1124,2048231),(1129,8855446047466539458593),(1132,1761415),(1141,16643973175),(1152,74960485050447180499214368),(1159,130855843618955),(1163,1228945),(1174,707150363447312490),(1175,563014832191529019),(1181,7114334301),(1182,9150657040980672905368),(1183,1085498367650832557),(1184,9224214307853307166858),(1186,1121520017039089872),(1190,1121530463808970968),(1191,15973531787),(1198,1121528814205984976),(1199,15436013683),(1200,16779190503),(1204,8781519470032237764750),(1211,130855844020422),(1214,1085498367650955468),(1226,15503851655),(1233,14429593735),(1236,8781591540269250101386),(1239,8855306451275415355536),(1244,1949819),(1245,1121530463808970936),(1247,1040450275608019079),(1257,8781686126311416398026),(1258,8781695141208057561256),(1271,102266997989527),(1276,1261713),(1277,130855843750027),(1278,98967590600758),(1279,132502896590993),(1280,127558852821207),(1286,16107036726),(1289,102814740168758),(1290,15101296785),(1292,106114214731921),(1302,10268844167),(1304,1035924132972314758),(1311,13288988810),(1312,481918149437308975),(1315,4612194960923368480800),(1316,117657945956491),(1317,71938244391981243870298246),(1326,16779190447),(1327,8781487944834846253198),(1333,98967590600794),(1336,11745304711),(1343,1253511),(1351,864793943195304000),(1357,4612194984015260254237),(1360,4612194984015327404061),(1361,96217066455174),(1362,7121285483450149871763),(1366,98967590600810),(1367,851249057170874460),(1368,136904298914000),(1371,15435948079),(1372,12483256374),(1374,136905372475561),(1382,16644014199),(1386,136351925067834),(1395,12550643857),(1399,10537279627),(1403,562985691509096480),(1415,8855301930079440609313),(1419,4612230989720387510304),(1420,126454038716440),(1422,1116978477548707933),(1425,869295894763380881),(1426,4612194984015662809105),(1427,6530710414176190996497),(1428,4612194984014521950225),(1429,4612194984015662800913),(1436,1286283),(1443,9150598488137800417432),(1451,8855473062466562695215),(1454,6862751798705594515488),(1456,102814740168732),(1457,837749804301860987),(1459,1116995522328051832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xd2018c9ff07f1 0x23641de82450626 0x1943cd84130572 0x5403783510046) (w 0x9140268034809f 0x23644528413077a 0x13c1a8805b001e 0x1c4200ac06f002a)) (q (w 0x82c08940358432 0x1204135404d8376 0x5620e8014809f 0x213c57382dd1119) (w 0x5422487c30f1e 0x342029c8d90022 0x14c2c585850046 0x236400887c30f1e))) (q (q (w 0x23c011c0150892 0x7c409880e280a7 0x14c41d80d70536 0x4600880150046) (w 0xfe404e82ad0aed 0x1ecc5b18aa3108a 0x2bbc4d1813f0f22 0x1d6a00acae70462)) (q (w 0x174a011c1190172 0x28b401180ed01d6 0x18417289a88047 0x8c2f440538006) (w 0x1a0c2c6854f0256 0x7c39440238802 0xa0c50c8aac80c3 0x6e2037c0230502)))) (q (q (q (w 0x8cc15181db03da 0x2bc20e8051155a 0x8c03787330022 0x245c030826e80a3) (w 0x2c8c003892c80c3 0x1c1638060800f 0x2ab405481090222 0x1bc39986a11646)) (q (w 0x362003c0510046 0xec2e94061858e 0x184102808500ae 0x1a84084811107ce) (w 0x8f438183af00a2 0x2ab40f08011008e 0x1bc39980070466 0xcf404440578046))) (q (q (w 0x78402b80ab01aa 0x1a840038233155a 0x144011806f0e66 0x1c05182be800f) (w 0x1722003c06f00a2 0x2bc20e80070532 0x53413540078022 0x2bc20e800700a3)) (q (w 0x15f40dc40078022 0x169400880af083a 0x1c2f480230252 0x46c08e80390ac2) (w 0x4a42d2802300b6 0x1c2f481250b92 0x174c05c89168047 0x4942e48a2d0046))))) (q (q (q (q (w 0x1c2f481290b4a 0x1c49d81ae800f 0xe61ef83f88047 0x603a80010239) (w 0x142c3d582171559 0x29fc0814057854e 0x174a02dcab707f2 0x1dbc4df803b0136)) (q (w 0xee3b680bf0c42 0x114c153819700ad 0x1aec1d78703047a 0x8c02d83a90076) (w 0x92c39d826b0496 0x1f5c3e185d280af 0x15e02b866b14fe 0x2bc13883c70075))) (q (q (w 0xc0201dc0570ebe 0x7741ba81ad00fe 0x12ac393802080af 0x81c0de82eb05c6) (w 0x7744178a5d05b2 0x8d2010c7030916 0x128c1da802104ae 0x172420080230752)) (q (w 0x19aa010c41d0076 0x1d7c247821d00da 0x193c003802109da 0xd740ba832c8043) (w 0x8e01082570772 0x1d7c55b89b904d5 0x8e01083f90046 0x16e01180af04d5)))) (q (q (q (w 0x42c1b4811705e1 0x16c40e8ab70c72 0x841fc80071372 0xec2e480230d76) (w 0x12343af83488043 0x7da010c41d0042 0x8438183b5000e 0x86365803b0b92)) (q (w 0x69423c81c301f9 0x1bfc0d582e9067e 0x843418007003a 0x87a011c29709da) (w 0x8a457b403b82ae 0x186116808080b7 0x193a037c72107f1 0x2c942c9407d8902))) (q (q (w 0x20e444826a80ff 0x216385847b0e09 0x11a044c0f10101 0xfa427b408f81e2) (w 0x1954566826d0fda 0x4e441540998fd6 0x28e0c089768137 0x197a054c3350d05)) (q (w 0x122055c3a904ae 0xea41d780ad84ae 0xba00ec01d015f 0xe6436c402f8ae6) (w 0x346506826a8177 0x3563bf887f0cad 0xfe203bc15300ed 0x11c401740d9891e)))))) (q (q (q (q (q (w 0xbe10182010616 0x376381847b0e11 0x37e402822b0069 0x37606e8b170109) (w 0x1a0c345892f0d09 0x13c32740e38cb2 0x1f4326404f8c9a 0x396183890e80fb)) (q (w 0x4d2074c74904d5 0xd3c17784890be6 0x3b652e83f881d7 0x232078c7bf15ed) (w 0x1422046c48703fe 0xfe2079c159046e 0x77c09b40f99182 0x3fe04f83f881fb))) (q (q (w 0x208a04dc13f0135 0x19c179409f813e 0x40612b88bb0f2e 0x18e40b0805714b9) (w 0x96202bc1750696 0x4404741038aba 0xf8c0038822811f 0x1e00386d88213)) (q (w 0x1932010c0210db1 0x1cec11a411186aa 0xdc419789d28227 0x2443b584110146) (w 0x432048c34f0912 0x124403381db0f9a 0x17e4107800c8147 0x124403380a30342)))) (q (q (q (w 0x297a006c3f9056e 0x1dd403a83df02f6 0x227402080678922 0x26a020c4910eea) (w 0xdec4a783a70186 0xb8446c8845065a 0x140404dc48d04ae 0x1240c28257059a)) (q (w 0x23ac27884f309da 0xf8c01040a3849a 0x74c192410d80ce 0x45603a81dd0f9a) (w 0x15e448783d70795 0x8408683e31672 0x28c1358479013e 0x13ac056409f8e76))) (q (q (w 0x2ae406840a383aa 0x3461a385d6815b 0xfe40688b3903cd 0x18ec27788d90082) (w 0x50404d41178c8a 0x164a04dc48d05c2 0x19c0068107164e 0x15fa006c1a30eea)) (q (w 0x164c03289f900a6 0x341fc80d11656 0x45c246864f0cae 0x191c31d8651015a) (w 0x8343d9400d8c8a 0x2ae4027405391b2 0x19144048052809f 0x46c02680e480a7))))) (q (q (q (q (w 0x2c035802d015b 0x13bc3a4865700a6 0x191c0108111009e 0x27c00684891572) (w 0x28c1c780208017 0x122400581151572 0x27f2027c09f001a 0x1d1c085844d127e)) (q (w 0x1ddc32783e304d6 0x2c08a804f0136 0x27c55c800d0912 0x3603189688017) (w 0x113449f81b1062d 0x1642027c487157a 0x9aa029c4f308b2 0x240078b63021a))) (q (q (w 0x2c32e80530026 0x10e39d80428027 0xd4450a806506e1 0x1960ed83f880a7) (w 0x4a04fc24d0225 0x632051c09f0122 0x68c0f740d18346 0x18e03183f881cb)) (q (w 0xfe203ac07507f1 0x12441fc410782be 0x4360d1881c8217 0x26ba088c1a31079) (w 0x68c4ea41138346 0x47e51883f8822f 0xfe2090c37707f1 0x292c1fc4125947e)))) (q (q (q (w 0x4ae45383f88253 0x2112096c1a302c5 0x29c41fc41398346 0x5060b483f8827f) (w 0xfe20a4c7e907f1 0x68c31c414b913e 0x54e0d1894082a3 0xfe207dc0fb07f1)) (q (w 0xd9c1fc41558eea 0x57e3e683f882b3 0xdf20b0c1a306b9 0x1b41fc41638346) (w 0x5a644e83f880db 0xfe20b6c8af07f1 0x21ac1fc417383e6 0x5ee1a083f882f3))) (q (q (w 0xfe200bc01707f1 0x75c1fc418186e6 0x6361d683f8830f 0xfe20cbc3cf07f1) (w 0x297c1fc406980d2 0x11602283f88333 0x94a0cdc1d307f1 0xe6c1fc419d8346)) (q (w 0x1ee03d83f8833f 0xfe20b2c16507f1 0x1cc1fc40018002 0x45608a83f880e7) (w 0xfe2084c1a30211 0x19c1fc400d801a 0x40608083f880cf 0xfe207ec0fd07f1))))))) (q (q (q (q (q (q (w 0x3c11d40418082 0x44023400f8012 0x11c27980e0808f 0x10424180130343) (w 0x57c1a641a38042 0x194031800d1092 0x3fc02880d9030e 0x4c02384f3083a)) (q (w 0x4240d0400d8346 0x2a006c013001a 0x2e0068641006e 0x222006c0b901b5) (w 0x28c20e812f0136 0x1a8419f8b288027 0x73c05b85a90d5e 0x14c00980091166))) (q (q (w 0x68400580a3091a 0x4e11e862e8013 0x11340e88177062d 0x8440ad815c80a3) (w 0x243c083834d0872 0x6640af802d129e 0x55401c800100ce 0x2c23c810d00ea)) (q (w 0x2423c818306be 0x8cc052800c805b 0xccc556806b028e 0x24f43f184830066) (w 0x33c3b589950822 0x11e4050834f022a 0x24422787770122 0x3601680090016)))) (q (q (q (w 0x14401cc32306f1 0x34048844f0eee 0x1a82006c00b005a 0x24006802d83c6) (w 0x2a6c32240098016 0x175c31d8273001b 0x193c3288657007e 0x14e005800900a3)) (q (w 0x193a032c00b0122 0x195c1398651001a 0x33c3a3819c801b 0x121c55c8641022a) (w 0x24005806500a6 0x14c027800c80a7 0x18ec01f85d700ca 0x4a2004c00b0012))) (q (q (w 0x4fc42587d500d2 0x2e098809302da 0x2c0078031050d 0x363ea88288017) (w 0x1a5c09f816d0c12 0xd3c03a83b2801f 0x14e09f85828063 0xb6a032c4970efd)) (q (w 0xefc558840f04c2 0x26e1d886128127 0x1e32050ca49032d 0x28e0bc813f0faa) (w 0x2960c282b90201 0xc5a05bc3e90515 0xb4c33d823f046e 0x48c2f440b98aba))))) (q (q (q (q (w 0x13b411a40db8b92 0x1cc05040ff8a32 0x1a4006829a8143 0x11ec341400d80c6) (w 0xfbc03240638d0a 0x3fc10380f880cb 0x234c0398b0e80d3 0x18c003847b0db6)) (q (w 0x3fe086826a81f3 0x1a6276851900d2 0x292041c7850105 0x36403a82e1061a) (w 0x13cc0408ad5014b 0x204082808309be 0x20c27984df15aa 0x406196825681b3))) (q (q (w 0x582083c3a916b9 0x61412b82cd065a 0x137c0408115891a 0x1cd433882fd09e6) (w 0x196432e80690e76 0x36606c866d0012 0x20a091c1050101 0x662041c04709e6)) (q (w 0x36201dc0b10076 0x5e402940838106 0x1cec1af832a80a7 0x12e025805281b3) (w 0x23a029c3c704ad 0x2bc220412981f2 0x24097c67d0d12 0xd400e80ba827f)))) (q (q (q (w 0xc4200ec8eb0e76 0x1c2419580af0c26 0x37c00e870b0db6 0x24475873b027e) (w 0xec08d401d81b2 0x36004800d023a 0x23ac39d80f904d5 0x23ac07f801d0012)) (q (w 0x18c021401d8e76 0x2407140358012 0x9aa01dc08300da 0x1cec01d80110f62) (w 0x1ec205dc00900c6 0x1a401a826b022a 0x18c33b801d0e76 0x9aa01ac0bb0012))) (q (q (w 0x1722031c73b010a 0x192029c05300b6 0x284033405b84da 0x11ec029805b0326) (w 0xd400e873b0106 0x14e0708063013e 0x17ac39b80e70195 0x1cc04d405b84da)) (q (w 0x1bfc052831100b6 0x20c03180e100a6 0x27c01a801d0e76 0xc62029c08300da) (w 0x1b6c36c86e100da 0x10a029c08300a6 0x38202dc053021a 0x1960298063821a)))))) (q (q (q (q (q (w 0x7403486af0229 0x13cc040805300b6 0x20c0e3877f00ca 0x45201ac053006a) (w 0x204352801d00d2 0x16c01a828f09e6 0x14c086873b0012 0x2407f8128803b)) (q (w 0x7402384f30e76 0xd60bc8066803b 0xec04180dd0181 0x27bc21a815c80a7) (w 0x10c4000863300f6 0x6c1e9862f023a 0x36a000c0750aaa 0x39c1f680010196))) (q (q (w 0xd413683110326 0x11e41af8085005a 0x1cec01d808301c2 0x1b400e805300d2) (w 0x23aa000c0630106 0x4279809d0246 0x17a2000c01d0106 0x200dc5a5024e)) (q (w 0xa5201dc73b011e 0x11ec22385a70096 0xec01a805f0036 0x6000801d0176) (w 0x6000810d0075 0x7603a81990291 0x21c4441816d0199 0x102006c00d0456)))) (q (q (q (w 0x3201ac043156e 0x1e401a84870012 0xe5c32c400d8002 0xee39d80010012) (w 0x198c1758107002d 0x13cc08780810ce6 0x4060803501c2 0x2c007401784ee)) (q (w 0x3f4307882902f2 0x121c0048277002e 0xec0608001006a 0x64431082408017) (w 0x19ec4a682cf02e2 0x19cc331810705d6 0x384279810f0102 0x2c0a881750012))) (q (q (w 0x3e06080350002 0x3cc2ca81eb026d 0x2433187f50266 0x5440ba803b089a) (w 0x30401a80010016 0x2e406b4017801e 0x6409881e506b2 0x17ec0e1833b0dc2)) (q (w 0x5c234846d12ba 0x54420b800f000e 0x1cec00080090016 0x1e01d80c1006a) (w 0x97413f89450111 0x190c39d82770492 0x401a80c10926 0x5b42dc4007800e))))) (q (q (q (q (w 0x19dc33e80c9029a 0xd2005c109001a 0x117a006c009025e 0x3e01a86630156) (w 0x11404b81c30581 0x1da00bc0750242 0x16200cc0090146 0xad40ab801d1492)) (q (w 0x5c04080190ba2 0xd4243871100ea 0x59a00bc00d0002 0x2c40a582cb094e) (w 0xb840908045012e 0x151424380750302 0x1dc4136802e8033 0x11cc3768615163a))) (q (q (w 0x8ac112822710c2 0x204480807315ee 0x3400780170032 0x439d8035000e) (w 0x3c00b80f10012 0xe7a006c009001a 0x1c006800f8906 0x1c000800b0012)) (q (w 0x121c018400b8012 0x36000800b006a 0x3e0038009001e 0xdfc5a3831d0035) (w 0x342418683069e 0xb4227800f0022 0x401a80090016 0x3cc1ec400b800e)))) (q (q (q (w 0x234037897d062e 0x3622684870e72 0x3e000820701d9 0x121c092843900b1) (w 0x127403a8001006a 0x26ec120820902ba 0x88410583cd06f6 0x66c007800d060e)) (q (w 0x190c004810300ea 0xd400580010926 0x1c1405b86ca801b 0x208408486830cd6) (w 0x1c004800d0906 0x1e01a80010016 0xe2006c27f0821 0x3e22784930c86))) (q (q (w 0x3c124825d0019 0xd40058643000e 0x47a000c0010926 0x802003c10b02ca) (w 0x195c136846f07d2 0x194432386450c9e 0x4004863d0c76 0x1dec07d400b8e76)) (q (w 0x4028400d8216 0x71431d400b8016 0x3e000864d0c9e 0x3540c781c3033d) (w 0x2431e86550256 0xc1a008c0010c76 0x1c0fa89fb009a 0x9ac277812104a2)))))))) (q (q (q (q (q (q (w 0x9b403e8ab90c82 0x2431e863b0cae 0x5ec0ca801102fa 0x1554007816900ea) (w 0x1e085800b0002 0x184a008c0b70c89 0x195432b8647015e 0xbfc0d940178002)) (q (w 0x6601f81350bae 0x6432380b7002d 0x1c03a86450cae 0x2431e863b1572) (w 0x401b800b0002 0x193424280e8800f 0x2e39d80070002 0x191200bc335000d))) (q (q (w 0x2ae432780170132 0x5e00080090c76 0x431d82910c9d 0x40409c401b800e) (w 0x95c0ec83b700e2 0x1c27084e50092 0x195400d80170016 0x2e00080370002)) (q (w 0xb5200bc17502a1 0x195a00dc071018a 0x18f431d8651148e 0x7600380010012) (w 0xb632684ef0559 0x257c52081f50159 0x1904244806b04d6 0x195c136864f0906)))) (q (q (q (w 0x15c4106402f8206 0x6c01787b3073a 0x193c24184890206 0x44016402f8cae) (w 0x18ec3238657005e 0x1c00080090c7a 0x46005801d0e76 0x1ecc32b806b0031)) (q (w 0x15400d820d0c8a 0x1934242826b09de 0x1cec00380010c76 0x3c00e80110912) (w 0x3c00b8006801f 0xd2a00bc01d0016 0x26ec0b589610312 0xd84045811101ca))) (q (q (w 0xbec1788017011a 0x74059834f089a 0x44007848d016a 0xdc00580070012) (w 0x1e07b80018002 0x2004c0ef0001 0x9ec000400b81ea 0x4612f8000801f)) (q (w 0x200bc17f0001 0x1d9c00040198fae 0x763ee80008037 0x2016ca130001) (w 0x2a3c000402f8282 0xd622480008063 0x201ccaa50001 0x2d84000403b96ce))))) (q (q (q (q (w 0x10e0a980008083 0x2022c1590001 0xabc00040498606 0x1360b980008097) (w 0x2028cae70001 0x1f0c0004053831a 0x16610d800080ab 0x522000c2230001)) (q (w 0x340148027005e 0x42c03a804d024a 0x9d414e400d80a6 0x18f401f85d70cae) (w 0x195c03f86468053 0x32017c6510c9e 0x36006804500b2 0x3fc006403f8722))) (q (q (w 0x5bc0b14045852e 0x136246882b1402 0x92029c3350041 0xfbc550402585ce) (w 0x175c32b86510c9e 0xac27686470c7a 0x561168081002a 0x1240d3814f01a1)) (q (w 0x13b4017402b8086 0x3414b803d04d6 0x4f40084015802a 0x154c2cd40118276) (w 0x340868014805f 0xf60a8800c802b 0xa5c00a8175073a 0x9c0174049850a)))) (q (q (q (w 0x1403881cd0056 0x2c01240038006 0xd144404005818a 0x9624485f505ca) (w 0x340ba8139156d 0xebc01140278092 0x193c01e88610e06 0x2040ba8ab71042)) (q (w 0x1242418015004e 0xe0068003001a 0x8e00580070ba5 0x8c0388025156d) (w 0x1242418003000e 0x34a001c015001a 0x842418175009a 0x3200ac003001a))) (q (q (w 0x204275829700a6 0xe2001c003002a 0x3e00780a703fa 0x340ba804d0741) (w 0x8e19a85d2802b 0x193a00ac01500c1 0x1a0c2e485a50562 0x27e400680150906)) (q (w 0xa5c02a8022802b 0x2fc05e808109d6 0x3400a80190232 0x24c1238112802b) (w 0x4e40678143028e 0x7c00680c300aa 0x5d400181190236 0x1414209402393f2)))))) (q (q (q (q (q (w 0x4b408b81130652 0x18cc3c54025851a 0x943fe861704f2 0x154c00183f7001a) (w 0x9402b8090804b 0x3fa012c1750006 0x154c012893d069e 0x13ac04a800f0086)) (q (w 0x8c04080c71492 0x7c006829713f2 0x3e00181190236 0x1e342c483e7155d) (w 0x4c02a83890022 0x46c00f800f0032 0x3e00a80030232 0x13b404080050059))) (q (q (w 0xa3c002c4eb12be 0x140224011852e 0x4340084013801e 0xbe2008c00f001a) (w 0xa5c0068005007a 0x160ba8011001e 0x14009804f0121 0x265407540058006)) (q (w 0xea00ac34f00e2 0x104018878d085e 0xc0088015003a 0x14007800b000e) (w 0x33c1a78b468023 0xc00883f7000a 0x16009800f0012 0x20416f84830ba5)))) (q (q (q (w 0xfdc01980870ef2 0x50c0a3805f0712 0x2c0028a7f003a 0xc00780070012) (w 0x10740544003801a 0x2644c800c800b 0x2e00180171191 0x18f434084f10009)) (q (w 0xfa002c00b001a 0x12007c00b083a 0x126c3d48b190012 0xc005800f002e) (w 0x14440f88628013 0x2adc132805d07d2 0x1b243af8719083a 0x126c00787a9038e))) (q (q (w 0x140058003002e 0x240148009001a 0x1400787a9038e 0xc00b800d0936) (w 0x10741c840058016 0x11c01b84f30016 0x172002c00d000a 0x27e413584f116ae)) (q (w 0x2600680210906 0x15dc59589a30f59 0x1c135871909e2 0x3401084830012) (w 0xc000858f0096 0x1b842b3818a8003 0x107400b849b0002 0x14001800d0042))))) (q (q (q (w 0x107400581b50016 0x3400280210906 0x11e408280888003 0x1600180170aaa) (w 0x5c558825b0421 0x142c781b50006 0xc00b855508f2 0xc00b82f4800b)) (q (w 0x1074000800511d6 0xd446c801a8003 0x12141c540038002 0x13bc00680010c9a) (w 0xab2000c00b0006 0x1454005857709e2 0x50c0a3878d14d6 0x6402a801b028a))) (q (q (w 0x6000800d14fe 0x84c0004003857a 0x42798640800b 0x12140028342800f) (w 0x4347804d0d3a 0x120c35040038006 0xc003826b0002 0xd083a)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h79 h80 h91 h95 h103 h109 h111 h117 h123 h126 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1280,Z2435,Z3992⟩,⟨(R Z400 u80 80),Z1538,(R u63 Z2817 63),Z4073⟩,⟨Z704,Z1860,Z3111,(R Z4159 u117 117)⟩,⟨Z1037,(R u98 Z2152 98),Z3641,Z1037⟩⟩,⟨⟨(R u65 Z126 65),(R Z1367 u155 155),(R Z2539 u117 117),Z4020⟩,⟨Z472,Z1643,(R Z2884 u184 184),(R Z4094 u117 117)⟩,⟨Z788,(R u103 Z1985 103),(R u63 Z3139 63),Z788⟩,⟨Z1126,(R Z2218 u111 111),Z3911,Z1126⟩⟩,⟨⟨(R u65 Z237 65),(R Z1441 u91 91),(R Z2645 u123 123),(R Z4037 u91 91)⟩,⟨Z547,(R u98 Z1730 98),Z2948,Z4122⟩,⟨(R u18 (R Z900 u2 2) 18),Z2031,(R u63 Z3239 63),(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1181 u95 95),Z2256,(R Z3930 u109 109),(R Z1181 u95 95)⟩⟩,⟨⟨(R u103 Z333 103),(R Z1495 u95 95),Z2699,(R Z4055 u109 109)⟩,⟨(R Z616 u80 80),(R u103 Z1789 103),(R u63 Z3019 63),(R Z4140 u126 126)⟩,⟨Z962,Z2057,(R u63 Z3270 63),Z962⟩,⟨Z1222,(R Z2299 u173 173),(R Z3951 u109 109),Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1316 82),(R Z2460 u176 176),Z4000⟩,⟨(R Z405 u80 80),(R Z1551 u126 126),(R u127 (R u103 Z2840 103) 127),Z4077⟩,⟨(R Z718 u80 80),Z1905,(R (R Z3119 u123 123) u128 128),Z4163⟩,⟨Z1052,(R u98 Z2160 98),Z3866,Z1052⟩⟩,⟨⟨(R u65 Z130 65),Z1400,(R u98 (R u82 Z2586 82) 98),Z4025⟩,⟨Z497,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2906 u128 128),Z4099⟩,⟨Z792,(R u103 Z1991 103),(R Z3198 u190 190),Z792⟩,⟨(R Z1154 u151 151),Z2223,Z3915,(R Z1154 u151 151)⟩⟩,⟨⟨Z261,(R Z1445 u91 91),Z2664,(R Z4042 u91 91)⟩,⟨Z565,(R u98 Z1736 98),(R Z2961 u123 123),(R Z4127 u109 109)⟩,⟨(R u82 Z906 82),(R u103 Z2042 103),(R u63 Z3243 63),(R u82 Z906 82)⟩,⟨Z1192,Z2261,(R Z3935 u117 117),Z1192⟩⟩,⟨⟨(R u79 Z340 79),Z1500,(R Z2722 u181 181),Z4059⟩,⟨Z637,Z1796,(R u63 Z3029 63),Z4146⟩,⟨Z970,Z2077,(R u63 Z3274 63),Z970⟩,⟨Z1226,Z2332,(R Z3956 u117 117),Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1328 82),(R (R (R Z2485 u80 80) u111 111) u128 128),Z4010⟩,⟨(R u65 Z440 65),(R u63 Z1566 63),(R u127 (R u103 Z2852 103) 127),(R Z4083 u109 109)⟩,⟨(R Z723 u80 80),(R u98 Z1937 98),(R u63 Z3125 63),(R Z4167 u126 126)⟩,⟨(R u82 Z1103 82),(R Z2193 u171 171),Z3900,(R u82 Z1103 82)⟩⟩,⟨⟨Z184,Z1414,(R Z2619 u179 179),(R Z4029 u117 117)⟩,⟨Z512,(R u34 (R u1 Z1666 1) 34),(R Z2911 u128 128),(R Z4114 u109 109)⟩,⟨Z796,(R u103 Z2000 103),(R Z3202 u190 190),Z796⟩,⟨Z1159,Z2230,Z3921,Z1159⟩⟩,⟨⟨Z287,(R Z1471 u157 157),Z2680,(R Z4046 u91 91)⟩,⟨Z599,(R u98 Z1742 98),Z2966,(R Z4131 u109 109)⟩,⟨(R u82 Z912 82),(R u103 Z2046 103),(R (R u63 Z3247 63) u191 191),(R u82 Z912 82)⟩,⟨Z1211,Z2267,(R Z3939 u126 126),Z1211⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z1509,Z2762,Z4063⟩,⟨Z650,(R u98 Z1829 98),(R u63 Z3036 63),(R Z4151 u126 126)⟩,⟨(R u82 Z1007 82),(R Z2112 u109 109),Z3327,(R u82 Z1007 82)⟩,⟨Z1231,Z2368,(R Z3960 u126 126),Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1337,Z2499,(R Z4016 u126 126)⟩,⟨(R u65 Z449 65),(R Z1628 u160 160),Z2869,Z4090⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u98 Z1944 98),(R u63 Z3135 63),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2200,Z3905,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1437,Z2636,(R Z4033 u126 126)⟩,⟨(R u79 Z539 79),(R u98 (R u65 Z1692 65) 98),Z2943,Z4118⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R u103 Z2008 103) u111 111),(R u63 Z3235 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),Z2252,Z3925,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,Z1483,Z2691,Z4050⟩,⟨Z611,(R u103 Z1777 103),Z2995,(R Z4136 u117 117)⟩,⟨Z922,Z2053,(R u63 Z3266 63),Z922⟩,⟨Z1215,Z2271,Z3945,Z1215⟩⟩,⟨⟨Z362,Z1528,Z2806,Z4068⟩,⟨(R Z669 u109 109),(R u98 Z1839 98),(R Z3092 u188 188),Z4155⟩,⟨(R u82 Z1011 82),Z2117,Z3496,(R u82 Z1011 82)⟩,⟨Z1248,(R (R Z2380 u109 109) u126 126),(R Z3984 u91 91),Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1282 u91 91),(R Z2456 u176 176),Z3995⟩,⟨(R Z401 u80 80),Z1540,(R u63 Z2821 63),(R Z4074 u117 117)⟩,⟨Z705,Z1872,Z3113,(R Z4160 u117 117)⟩,⟨Z1038,(R u98 Z2154 98),Z3756,Z1038⟩⟩,⟨⟨(R u65 Z127 65),Z1394,(R u34 (R u18 Z2551 18) 34),Z4021⟩,⟨Z486,(R (R Z1653 u80 80) u95 95),Z2891,Z4095⟩,⟨Z789,(R u103 Z1987 103),(R u63 Z3140 63),Z789⟩,⟨Z1129,(R (R Z2219 u111 111) u123 123),Z3912,Z1129⟩⟩,⟨⟨(R u65 Z238 65),(R Z1442 u91 91),(R Z2646 u123 123),(R Z4039 u91 91)⟩,⟨(R u79 Z551 79),(R u98 Z1731 98),Z2955,(R Z4123 u126 126)⟩,⟨(R u82 Z901 82),(R u103 Z2039 103),(R u63 Z3240 63),(R u82 Z901 82)⟩,⟨Z1182,Z2257,Z3931,Z1182⟩⟩,⟨⟨(R u79 Z334 79),(R Z1496 u95 95),Z2703,Z4056⟩,⟨(R Z617 u80 80),(R u103 Z1790 103),(R u63 Z3023 63),Z4142⟩,⟨(R Z964 u91 91),Z2063,(R u63 Z3271 63),(R Z964 u91 91)⟩,⟨Z1223,(R Z2300 u173 173),Z3952,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1319 82),Z2472,Z4004⟩,⟨Z406,(R u63 Z1557 63),(R u127 Z2841 127),(R Z4078 u126 126)⟩,⟨(R Z719 u80 80),(R u34 Z1917 34),(R (R Z3120 u123 123) u128 128),(R Z4164 u126 126)⟩,⟨Z1063,(R u98 Z2161 98),Z3895,Z1063⟩⟩,⟨⟨Z146,Z1401,(R u98 (R u82 Z2587 82) 98),Z4026⟩,⟨Z498,(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2907 u128 128),Z4100⟩,⟨Z793,(R u103 Z1994 103),(R Z3199 u190 190),Z793⟩,⟨(R Z1155 u151 151),Z2224,Z3916,(R Z1155 u151 151)⟩⟩,⟨⟨Z275,Z1447,Z2665,(R Z4043 u91 91)⟩,⟨(R Z588 u140 140),(R u98 Z1737 98),(R Z2962 u123 123),(R (R Z4128 u109 109) u117 117)⟩,⟨(R u82 Z907 82),(R u103 Z2043 103),(R u63 Z3244 63),(R u82 Z907 82)⟩,⟨Z1198,Z2262,Z3936,Z1198⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z1503,(R Z2726 u181 181),(R Z4060 u117 117)⟩,⟨(R u79 Z645 79),(R u98 Z1826 98),(R u63 Z3030 63),Z4148⟩,⟨(R u82 Z997 82),Z2093,Z3317,(R u82 Z997 82)⟩,⟨Z1227,Z2333,Z3957,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1329 82),(R (R (R Z2486 u80 80) u111 111) u128 128),Z4012⟩,⟨(R u65 Z443 65),(R u63 Z1568 63),Z2859,(R Z4084 u109 109)⟩,⟨(R u79 Z761 79),(R u98 Z1938 98),(R u63 Z3126 63),(R u79 Z761 79)⟩,⟨(R u82 Z1107 82),(R Z2195 u171 171),(R Z3901 u91 91),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1432,Z2623,Z4030⟩,⟨Z516,(R u34 (R u1 Z1668 1) 34),Z2912,Z4115⟩,⟨Z797,(R u103 Z2003 103),(R u63 Z3232 63),Z797⟩,⟨Z1161,Z2233,Z3922,Z1161⟩⟩,⟨⟨Z289,Z1479,Z2681,(R Z4047 u91 91)⟩,⟨Z600,(R u98 (R Z1745 u66 66) 98),Z2977,(R (R Z4132 u109 109) u126 126)⟩,⟨(R u82 Z914 82),(R u103 Z2047 103),(R u127 Z3254 127),(R u82 Z914 82)⟩,⟨Z1212,Z2268,Z3942,Z1212⟩⟩,⟨⟨(R u103 Z345 103),Z1510,Z2795,(R Z4064 u126 126)⟩,⟨Z652,(R u98 Z1836 98),(R u63 Z3037 63),(R Z4152 u126 126)⟩,⟨(R u82 Z1008 82),Z2114,Z3328,(R u82 Z1008 82)⟩,⟨Z1234,Z2370,Z3981,Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1356,Z2511,(R Z4017 u91 91)⟩,⟨(R u65 Z450 65),(R Z1629 u160 160),(R Z2880 u184 184),Z4091⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1948 98),(R u63 Z3136 63),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),Z2205,Z3907,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1438,(R Z2641 u123 123),(R Z4034 u91 91)⟩,⟨Z542,(R u98 (R u65 Z1694 65) 98),Z2944,(R Z4119 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u103 Z2009 103) u111 111),(R u63 Z3236 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1177 u95 95),Z2253,Z3926,(R Z1177 u95 95)⟩⟩,⟨⟨(R u79 Z328 79),Z1492,Z2695,Z4051⟩,⟨(R Z612 u80 80),(R u103 Z1778 103),Z3001,Z4137⟩,⟨Z934,Z2054,(R u63 Z3267 63),Z934⟩,⟨Z1216,Z2273,Z3946,Z1216⟩⟩,⟨⟨Z385,Z1529,(R u63 Z2808 63),(R Z4069 u109 109)⟩,⟨(R Z695 u142 142),(R u98 Z1840 98),(R Z3093 u188 188),Z4156⟩,⟨(R u82 Z1012 82),(R u98 Z2145 98),Z3613,(R u82 Z1012 82)⟩,⟨Z1251,(R u63 Z2385 63),Z3985,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1283 u91 91),(R Z2458 u176 176),Z3996⟩,⟨(R Z403 u80 80),(R Z1549 u126 126),(R u63 Z2824 63),Z4075⟩,⟨Z707,(R u103 Z1882 103),Z3117,(R (R Z4161 u117 117) u126 126)⟩,⟨Z1039,(R u98 Z2157 98),Z3765,Z1039⟩⟩,⟨⟨(R u65 Z128 65),Z1395,(R u98 (R u82 Z2577 82) 98),Z4023⟩,⟨Z488,(R (R Z1654 u95 95) u128 128),Z2897,Z4096⟩,⟨Z790,(R u103 Z1988 103),(R u127 Z3163 127),Z790⟩,⟨(R Z1151 u151 151),(R (R Z2221 u111 111) u123 123),(R Z3913 u117 117),(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1443 u91 91),Z2647,(R (R Z4040 u91 91) u109 109)⟩,⟨(R u79 Z556 79),(R u98 Z1732 98),(R Z2959 u123 123),(R Z4124 u109 109)⟩,⟨(R u82 Z902 82),(R u103 Z2040 103),(R u63 Z3241 63),(R u82 Z902 82)⟩,⟨Z1190,Z2258,Z3933,Z1190⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z1497 u95 95),Z2710,Z4057⟩,⟨Z618,(R u103 Z1791 103),(R u63 Z3024 63),(R Z4144 u117 117)⟩,⟨(R Z967 u91 91),Z2064,(R u63 Z3272 63),(R Z967 u91 91)⟩,⟨Z1224,(R Z2302 u173 173),Z3954,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1323 82),(R (R Z2482 u111 111) u128 128),Z4006⟩,⟨(R u65 Z434 65),(R u63 Z1560 63),(R u127 (R u103 Z2849 103) 127),Z4081⟩,⟨(R Z720 u80 80),(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),Z4165⟩,⟨(R Z1072 u117 117),Z2170,Z3896,(R Z1072 u117 117)⟩⟩,⟨⟨Z159,Z1404,Z2594,Z4027⟩,⟨(R Z509 u66 66),Z1659,(R Z2909 u128 128),(R Z4101 u126 126)⟩,⟨Z794,(R u103 Z1996 103),(R Z3200 u190 190),Z794⟩,⟨Z1156,Z2228,(R Z3917 u126 126),Z1156⟩⟩,⟨⟨Z277,(R Z1469 u157 157),Z2678,(R Z4044 u91 91)⟩,⟨(R Z590 u140 140),(R u98 Z1739 98),(R Z2964 u123 123),(R Z4129 u109 109)⟩,⟨(R u82 Z909 82),(R u103 Z2044 103),(R u63 Z3245 63),(R u82 Z909 82)⟩,⟨Z1202,Z2265,Z3937,Z1202⟩⟩,⟨⟨(R u103 Z342 103),Z1504,Z2753,Z4061⟩,⟨(R u79 Z646 79),(R u98 Z1827 98),(R u63 Z3031 63),Z4149⟩,⟨(R u82 Z998 82),Z2094,Z3318,(R u82 Z998 82)⟩,⟨Z1228,Z2339,Z3958,Z1228⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1331 82),(R (R Z2487 u80 80) u128 128),Z4013⟩,⟨(R u65 Z446 65),(R u63 Z1571 63),Z2862,Z4085⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1942 98),(R u63 Z3127 63),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u82 Z1109 82),(R Z2196 u171 171),Z3902,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1433,Z2624,Z4031⟩,⟨Z521,(R u34 (R u1 Z1669 1) 34),(R Z2933 u185 185),Z4116⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R u103 Z2005 103) u111 111),(R u63 Z3233 63),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1167,Z2242,(R Z3923 u91 91),Z1167⟩⟩,⟨⟨(R Z296 u66 66),Z1481,Z2682,(R Z4048 u91 91)⟩,⟨Z605,Z1746,Z2978,Z4134⟩,⟨(R u82 (R Z916 u66 66) 82),Z2051,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1213,Z2269,Z3943,Z1213⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z1516,(R (R Z2801 u117 117) u126 126),Z4065⟩,⟨(R u79 Z656 79),(R u98 Z1837 98),Z3071,(R Z4153 u117 117)⟩,⟨(R u82 Z1009 82),(R Z2115 u109 109),Z3488,(R u82 Z1009 82)⟩,⟨Z1235,(R (R Z2378 u109 109) u126 126),Z3982,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1364 u155 155),Z2512,Z4018⟩,⟨(R u65 Z452 65),(R Z1630 u160 160),(R Z2881 u184 184),Z4092⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1949 98),(R u63 Z3137 63),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2211,(R Z3908 u109 109),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1439,(R Z2642 u123 123),(R Z4035 u91 91)⟩,⟨(R u79 Z543 79),(R u98 (R u65 Z1695 65) 98),Z2946,Z4120⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R u103 Z2010 103) u111 111),(R u63 Z3237 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1179 u95 95),Z2254,Z3927,(R Z1179 u95 95)⟩⟩,⟨⟨(R u103 Z330 103),Z1493,Z2696,Z4052⟩,⟨(R Z613 u80 80),(R u103 Z1779 103),(R Z3016 u126 126),Z4138⟩,⟨Z935,Z2055,(R u63 Z3268 63),Z935⟩,⟨Z1217,Z2275,Z3948,Z1217⟩⟩,⟨⟨Z386,Z1532,(R u63 Z2811 63),Z4070⟩,⟨Z702,(R u98 Z1841 98),(R Z3094 u188 188),(R Z4157 u126 126)⟩,⟨Z1023,(R u98 Z2148 98),Z3632,Z1023⟩,⟨Z1268,(R u63 Z2388 63),Z3986,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1285 u91 91),(R Z2459 u176 176),(R Z3998 u109 109)⟩,⟨(R Z404 u80 80),(R Z1550 u126 126),(R u127 Z2837 127),Z4076⟩,⟨Z716,(R (R Z1903 u109 109) u117 117),(R (R Z3118 u123 123) u128 128),Z4162⟩,⟨Z1051,(R u98 Z2158 98),Z3773,Z1051⟩⟩,⟨⟨(R u65 Z129 65),Z1399,(R u98 (R u82 Z2583 82) 98),(R Z4024 u109 109)⟩,⟨Z491,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2904,Z4098⟩,⟨Z791,(R u103 Z1990 103),(R (R (R Z3175 u109 109) u117 117) u126 126),Z791⟩,⟨(R Z1153 u151 151),(R (R Z2222 u111 111) u123 123),Z3914,(R Z1153 u151 151)⟩⟩,⟨⟨Z249,(R Z1444 u91 91),Z2652,(R Z4041 u91 91)⟩,⟨(R Z562 u91 91),(R u98 Z1735 98),(R Z2960 u123 123),(R Z4126 u109 109)⟩,⟨(R u82 Z903 82),(R u103 Z2041 103),(R u63 Z3242 63),(R u82 Z903 82)⟩,⟨Z1191,Z2259,Z3934,Z1191⟩⟩,⟨⟨(R u103 Z336 103),(R Z1499 u95 95),(R Z2721 u181 181),Z4058⟩,⟨Z628,Z1792,(R u63 Z3025 63),Z4145⟩,⟨(R Z969 u91 91),Z2076,(R u63 Z3273 63),(R Z969 u91 91)⟩,⟨Z1225,Z2329,Z3955,Z1225⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1325 82),(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4008 u117 117)⟩,⟨(R u65 Z437 65),(R u63 Z1562 63),(R u127 Z2850 127),Z4082⟩,⟨(R Z721 u80 80),(R u98 Z1936 98),Z3124,(R Z4166 u126 126)⟩,⟨(R Z1074 u117 117),(R Z2191 u171 171),Z3899,(R Z1074 u117 117)⟩⟩,⟨⟨Z172,Z1413,(R Z2615 u179 179),Z4028⟩,⟨(R Z510 u66 66),(R u34 (R u1 Z1663 1) 34),(R Z2910 u128 128),(R Z4102 u126 126)⟩,⟨Z795,(R u103 Z1997 103),(R Z3201 u190 190),Z795⟩,⟨Z1158,Z2229,Z3918,Z1158⟩⟩,⟨⟨Z282,(R Z1470 u157 157),Z2679,(R (R Z4045 u91 91) u117 117)⟩,⟨Z595,(R u98 Z1740 98),Z2965,(R Z4130 u109 109)⟩,⟨(R u82 Z910 82),(R u103 Z2045 103),(R u63 Z3246 63),(R u82 Z910 82)⟩,⟨Z1210,Z2266,Z3938,Z1210⟩⟩,⟨⟨(R u79 Z343 79),Z1507,Z2755,Z4062⟩,⟨(R u79 Z647 79),(R u98 Z1828 98),(R u63 Z3035 63),Z4150⟩,⟨(R u82 Z1000 82),Z2106,Z3325,(R u82 Z1000 82)⟩,⟨Z1229,Z2345,Z3959,Z1229⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1332 82),Z2488,Z4014⟩,⟨(R u65 Z447 65),Z1606,Z2863,Z4086⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u98 Z1943 98),(R u63 Z3128 63),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u82 Z1113 82),Z2198,Z3903,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1436,Z2630,Z4032⟩,⟨Z522,(R u98 (R u65 Z1689 65) 98),(R Z2934 u185 185),Z4117⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u103 Z2006 103) u111 111),(R u63 Z3234 63),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1171,Z2250,Z3924,Z1171⟩⟩,⟨⟨(R Z298 u66 66),Z1482,Z2690,(R (R Z4049 u91 91) u126 126)⟩,⟨Z607,Z1754,Z2994,Z4135⟩,⟨Z917,Z2052,(R u63 Z3265 63),Z917⟩,⟨Z1214,Z2270,(R Z3944 u91 91),Z1214⟩⟩,⟨⟨Z353,Z1527,(R (R Z2804 u117 117) u126 126),Z4066⟩,⟨(R u79 Z658 79),(R u98 Z1838 98),Z3075,Z4154⟩,⟨(R u82 Z1010 82),(R Z2116 u109 109),Z3495,(R u82 Z1010 82)⟩,⟨Z1239,(R (R Z2379 u109 109) u126 126),(R Z3983 u91 91),Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1366 u155 155),(R Z2537 u117 117),Z4019⟩,⟨Z460,(R Z1631 u160 160),(R Z2883 u184 184),(R Z4093 u117 117)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1955,(R u63 Z3138 63),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1120 82),(R (R Z2217 u111 111) u123 123),Z3909,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1440,Z2643,(R Z4036 u91 91)⟩,⟨(R u79 Z545 79),(R u34 (R Z1729 u2 2) 34),Z2947,Z4121⟩,⟨(R u82 (R u65 Z866 65) 82),Z2011,(R u63 Z3238 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1180 u95 95),Z2255,Z3929,(R Z1180 u95 95)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1494 u95 95),Z2697,Z4054⟩,⟨(R Z614 u80 80),Z1780,(R Z3017 u126 126),Z4139⟩,⟨Z950,Z2056,(R u63 Z3269 63),Z950⟩,⟨Z1218,(R Z2297 u173 173),Z3950,Z1218⟩⟩,⟨⟨Z398,Z1534,(R u63 Z2815 63),Z4072⟩,⟨Z703,Z1852,(R Z3096 u188 188),(R Z4158 u117 117)⟩,⟨Z1027,(R u98 Z2151 98),Z3639,Z1027⟩,⟨Z1271,(R u63 Z2394 63),Z3988,Z1271⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
