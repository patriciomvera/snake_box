import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2577348 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100617059377319) (lf 58829979639883) (lf 133605831098546)) (node (node (lf 3154255887) (lf 131955220676686) (lf 3154255887) (lf 3154255887)) (lf 62126769446957) (lf 102158438020455122562727954) (lf 139104597410012)) (node (lf 5838921751) (lf 101167352135846) (lf 51133398212635) (lf 3309923)) (node (lf 8117288054694580748428) (lf 35738221977629) (lf 108807751488355205353373736) (lf 128653330300956))) (node (node (node (lf 9597689991) (lf 12483084346) (lf 9597689991) (lf 9597689991)) (lf 11879653513) (lf 6241755149) (lf 9298276040563618513108)) (node (node (lf 44533509529617) (lf 1876058) (lf 44533509529617) (lf 44533509529617)) (lf 132504104607913) (lf 14564368533) (lf 8657969249)) (node (lf 48932092846103) (lf 35737953443865) (lf 68725987057693) (lf 102264245534736)) (node (lf 4362346525) (lf 1597507) (lf 15772442795) (lf 13825064995))) (node (node (node (lf 110511187435657) (lf 131954281152576) (lf 110511187435657) (lf 110511187435657)) (lf 129205167022219) (lf 423382350740144142) (lf 66528440393817)) (node (node (lf 5570224147) (lf 1876070) (lf 5570224147) (lf 5570224147)) (lf 102816619585683) (lf 119311441649815) (lf 3195173)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 778327) (lf 10200834072)) (node (lf 106113677893777) (lf 1876169) (lf 9298240007368016167116) (lf 16241279011))) (node (node (node (lf 13624369291) (lf 15704342595) (lf 13624369291) (lf 13624369291)) (lf 26391433494542) (lf 62128917192777) (lf 1121530463204868280)) (node (node (lf 117108257235091) (lf 131957099724906) (lf 117108257235091) (lf 117108257235091)) (lf 16443154611) (lf 53332287234073) (lf 3260741)) (node (lf 85232590957988797898440714) (lf 549472143847800858) (lf 893029) (lf 131951596797976)) (node (lf 1384611) (lf 963880284776317062) (lf 132507057660081) (lf 15369355310)))) (node (node (node (node (lf 1597575) (lf 133053121708086) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 113813212455051) (lf 68727597867093)) (node (node (lf 5301723147) (lf 14362034262) (lf 5301723147) (lf 5301723147)) (lf 106114751783085) (lf 963886882651390098) (lf 139104597410012)) (node (lf 100615582834823) (lf 100617260679318) (lf 4501428942933745811482) (lf 3285391)) (node (lf 990879889489035404) (lf 95509714816837451367415836) (lf 1117024664621449416) (lf 138548935098396))) (node (node (node (lf 10134610055) (lf 136351925076026) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 13758980237) (lf 9298276040562678857908)) (node (node (lf 97316510998665) (lf 16241279066) (lf 97316510998665) (lf 97316510998665)) (lf 8855234388183685070992) (lf 9003002018649834406036) (lf 3187075)) (node (lf 101715094462613) (lf 106115288719541) (lf 138553297895628) (lf 113259361976336)) (node (lf 6509830169) (lf 811075) (lf 68727060930637) (lf 737315))) (node (node (node (lf 1138699) (lf 13825065027) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 14027448519) (lf 4722911483303528562776)) (node (node (lf 10403094675) (lf 16108003440) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 118761685926038) (lf 3162407)) (node (lf 7969822190145161576584) (lf 7084382990303170461848) (lf 53332287299617) (lf 102264782405656)) (node (lf 105563922071696) (lf 1026937276964864194) (lf 1974447) (lf 16912449571))) (node (node (node (lf 95117487743115) (lf 16241279043) (lf 95117487743115) (lf 95117487743115)) (lf 11879702695) (lf 132505178595473) (lf 8389615675)) (node (node (lf 954862087250813074) (lf 133057014022256) (lf 954862087250813074) (lf 954862087250813074)) (lf 1499191) (lf 119311441764505) (lf 3211591)) (node (lf 85772310036618) (lf 12550815914) (lf 1941733) (lf 10940022812)) (node (lf 1482921) (lf 14027399367) (lf 4501537042520553046098) (lf 133052584837166)))) (node (node (node (node (lf 1335443) (lf 12482797626) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 1053954476615417994) (lf 112434676557187076642734132)) (node (node (lf 96216999387275) (lf 14362132566) (lf 96216999387275) (lf 96216999387275)) (lf 132503030849705) (lf 7852466261) (lf 70376932425822)) (node (lf 118209782145159) (lf 66524279136309) (lf 53332555817037) (lf 3252619)) (node (lf 423355958903881742) (lf 576496490458251296) (lf 58830516477995) (lf 12215148598))) (node (node (node (lf 13355901063) (lf 113262583201856) (lf 13355901063) (lf 13355901063)) (lf 58827026554891) (lf 15906611405) (lf 8121147447)) (node (node (lf 7674638247921714299016) (lf 1876064) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878470707) (lf 47834326425623) (lf 3293443)) (node (lf 119307817394327) (lf 106115288719513) (lf 6510338139) (lf 15369109520)) (node (lf 53328528777241) (lf 1859779) (lf 132507057873101) (lf 1335397))) (node (node (node (lf 2885902347) (lf 737347) (lf 2885902347) (lf 2885902347)) (lf 15906218155) (lf 1712209) (lf 136905641238745)) (node (node (lf 12013723795) (lf 16644874360) (lf 12013723795) (lf 12013723795)) (lf 8929061901273685835922) (lf 53332287348821) (lf 3277107)) (node (lf 3959660571) (lf 33539064422427) (lf 4722803383716721328160) (lf 113259898847256)) (node (lf 352291) (lf 56630687948871) (lf 131957100495022) (lf 105564793733166))) (node (node (node (lf 95118293082253) (lf 16913031292) (lf 95118293082253) (lf 95118293082253)) (lf 1450033) (lf 941365585509941392) (lf 8255266907)) (node (node (lf 1677910023) (lf 138554706460786) (lf 1677910023) (lf 1677910023)) (lf 531455546046693398) (lf 136903762026649) (lf 3162451)) (node (lf 1286173) (lf 102816283967642) (lf 531481937547378758) (lf 105563585773596)) (node (lf 1876149) (lf 14564335817) (lf 134706483716307) (lf 105565330604086)))) (node (node (node (node (lf 1543626759) (lf 12482986042) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 7315497035) (lf 139104664576213)) (node (node (lf 113811198697611) (lf 136353804124246) (lf 113811198697611) (lf 113811198697611)) (lf 106114751766673) (lf 16443416787) (lf 8658067521)) (node (lf 963870386017198214) (lf 66524279136297) (lf 68725718605853) (lf 85771570872336)) (node (lf 51678791516174) (lf 12953518256) (lf 549497984988561450) (lf 12886237248))) (node (node (node (lf 84122371432583) (lf 12885729344) (lf 84122371432583) (lf 84122371432583)) (lf 129205167038635) (lf 1695823) (lf 7986798679)) (node (node (lf 1204243) (lf 16241279072) (lf 1204243) (lf 1204243)) (lf 100617462112403) (lf 4353854988144777674774) (lf 3162391)) (node (lf 119307817394325) (lf 136901614297241) (lf 6376087639) (lf 133050571571216)) (node (lf 53330676293657) (lf 1679555) (lf 139104396091597) (lf 15704342563))) (node (node (node (lf 13624254603) (lf 1597541) (lf 13624254603) (lf 13624254603)) (lf 1062946280693907596) (lf 62128917192783) (lf 136905574121656)) (node (node (lf 14161436819) (lf 16107044966) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 66526426882073) (lf 3350935)) (node (lf 6107127827) (lf 67623924949019) (lf 106994141370980030466244642) (lf 10201374744)) (node (lf 1400995) (lf 118210990497927) (lf 16175177937) (lf 117659421818926))) (node (node (node (lf 918828891648401546) (lf 13825253454) (lf 918828891648401546) (lf 918828891648401546)) (lf 62125695688745) (lf 50033618214931) (lf 4722929499901061333084)) (node (lf 3691175955) (lf 101717107957911) (lf 51133398278219) (lf 3277145)) (node (lf 121506572230805) (lf 68723839311931) (lf 531481387455791142) (lf 10469720092)) (node (lf 56628540203047) (lf 15638012041) (lf 134156727894226) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 12214648886) (lf 1138823) (lf 1138823)) (lf 96218610196615) (lf 50033081278475) (lf 2007157)) (node (node (lf 5301739535) (lf 133054732320846) (lf 5301739535) (lf 5301739535)) (lf 35737416572945) (lf 133605092925651) (lf 16980541676)) (node (lf 84023517546404981246148614) (lf 101167352135830) (lf 67626206978075) (lf 3342691)) (node (lf 990879889489084564) (lf 68723839311925) (lf 136905372803273) (lf 131951865233436))) (node (node (node (lf 10134560903) (lf 128655343566906) (lf 10134560903) (lf 10134560903)) (lf 15637815465) (lf 14027432139) (lf 9298276040563618513076)) (node (node (lf 2951695242168969052172) (lf 835674) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 132503030800529) (lf 16443482325) (lf 8657969217)) (node (lf 3246771085906328846344) (lf 66524816023593) (lf 105181121517887267174711324) (lf 105562780467216)) (node (lf 6509830173) (lf 581699) (lf 1062978719843958954) (lf 13825761358))) (node (node (node (lf 900803498022609030) (lf 133053792796736) (lf 900803498022609030) (lf 900803498022609030)) (lf 8633859947400709554314) (lf 423382350740111374) (lf 66528440393785)) (node (node (lf 3422773267) (lf 15704342629) (lf 3422773267) (lf 3422773267)) (lf 133603213631667) (lf 118211661586583) (lf 3260709)) (node (lf 7969714099905612644488) (lf 136902151184553) (lf 778319) (lf 10939990040)) (node (lf 106113677861009) (lf 1745101) (lf 8855504637150434525356) (lf 16241680498))) (node (node (node (lf 13624500363) (lf 15705071722) (lf 13624500363) (lf 13624500363)) (lf 25841342136334) (lf 62128917192721) (lf 8389615731)) (node (node (lf 99516339658901) (lf 133056611369066) (lf 99516339658901) (lf 99516339658901)) (lf 12416622741) (lf 66526963769369) (lf 3293509)) (node (lf 102814874558611) (lf 549471593488007194) (lf 958565) (lf 133051108442136)) (node (lf 1417379) (lf 1646665) (lf 1085497268139327664) (lf 11677777966)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 819747502366670982) (lf 129206375243915) (lf 68727597867061)) (node (node (lf 3154239495) (lf 14362083414) (lf 3154239495) (lf 3154239495)) (lf 97318524526737) (lf 1089987672217763986) (lf 1056891)) (node (lf 118207768879239) (lf 1515577) (lf 4501428942383386017818) (lf 3277173)) (node (lf 2214813719) (lf 1581121) (lf 1080992018976014504) (lf 11677319203))) (node (node (node (lf 11208351879) (lf 138550948364346) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 14832771277) (lf 8121147507)) (node (node (lf 114910844559497) (lf 16643981402) (lf 114910844559497) (lf 114910844559497)) (lf 8855301943827497320592) (lf 1761367) (lf 3195139)) (node (lf 119307280507029) (lf 101717107974297) (lf 121510263619740) (lf 117657408552976)) (node (lf 4362346513) (lf 1630403) (lf 68727060930605) (lf 1335386))) (node (node (node (lf 1812062219) (lf 13826023502) (lf 1812062219) (lf 1812062219)) (lf 4094009387) (lf 13893198023) (lf 4722911483303528562744)) (node (node (lf 12013707411) (lf 16241279077) (lf 12013707411) (lf 12013707411)) (lf 8929061901273753084066) (lf 118761685827734) (lf 3309863)) (node (lf 7969822190145161560200) (lf 9150418326558640242840) (lf 4722803383716721393744) (lf 105563317338136)) (node (lf 105563922038928) (lf 1630279) (lf 1925327) (lf 16912769148))) (node (node (node (lf 112709673787531) (lf 16241942642) (lf 112709673787531) (lf 112709673787531)) (lf 11745452199) (lf 132505178579089) (lf 8255332459)) (node (node (lf 954862087519248530) (lf 136355548954736) (lf 954862087519248530) (lf 954862087519248530)) (lf 65424767508519) (lf 136903762043081) (lf 3162443)) (node (lf 102265051635858) (lf 12550815898) (lf 2007269) (lf 95667980976156)) (node (lf 1876137) (lf 14564270279) (lf 4501537042520553046066) (lf 136351119769646)))) (node (node (node (node (lf 1597587) (lf 13087752250) (lf 1597587) (lf 1597587)) (lf 7046766631) (lf 1679437) (lf 139104933028083)) (node (node (lf 113809185431691) (lf 128657222615126) (lf 113809185431691) (lf 113809185431691)) (lf 106114751783057) (lf 7852499029) (lf 8658067577)) (node (lf 819738705199775878) (lf 35737953558569) (lf 68725987057755) (lf 3187075)) (node (lf 51679194202134) (lf 576496490189815840) (lf 549498535348551754) (lf 12482723875))) (node (node (node (lf 13356032135) (lf 117660629778496) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 14832738445) (lf 7986896999)) (node (node (lf 7674638256168252850316) (lf 835680) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 92487031301390908245950482) (lf 65426781003799) (lf 3326211)) (node (lf 101715094462601) (lf 136902151184567) (lf 6510338135) (lf 9664512016)) (node (lf 53330676293661) (lf 630857) (lf 139104127639757) (lf 1876131))) (node (node (node (lf 9597722763) (lf 1597530) (lf 9597722763) (lf 9597722763)) (lf 11879686285) (lf 53331750412365) (lf 136905641238713)) (node (node (lf 14161207443) (lf 16912449637) (lf 14161207443) (lf 14161207443)) (lf 3825639475) (lf 53332287348809) (lf 3309875)) (node (lf 6107144219) (lf 67624059232299) (lf 4722803383716452892704) (lf 117657945423896)) (node (lf 417827) (lf 56630151012359) (lf 1974385) (lf 11677491246))) (node (node (node (lf 112710479126669) (lf 117661569302606) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622125) (lf 1728595) (lf 8255266875)) (node (node (lf 3691192343) (lf 138555109113976) (lf 3691192343) (lf 3691192343)) (lf 531455546046595094) (lf 136903761928345) (lf 3342675)) (node (lf 51129237069837) (lf 35738222026805) (lf 531481937547378726) (lf 13087506460)) (node (lf 1026919682631073954) (lf 15638077641) (lf 134706483716275) (lf 12214362166)))) (node (node (node (node (lf 2617368583) (lf 12483035194) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 6241787981) (lf 139104664576181)) (node (node (lf 927837190347636870) (lf 138552827412566) (lf 927837190347636870) (lf 927837190347636870)) (lf 132504104607917) (lf 14295916693) (lf 8658034801)) (node (lf 963870385950048390) (lf 66524279136281) (lf 68725987057749) (lf 10939924496)) (node (lf 1318945) (lf 12953518240) (lf 15906726115) (lf 1597475))) (node (node (node (lf 92919001325703) (lf 15369502784) (lf 92919001325703) (lf 92919001325703)) (lf 129204227498123) (lf 44535523139655) (lf 7986798647)) (node (node (lf 1812111379) (lf 16643981408) (lf 1812111379) (lf 1812111379)) (lf 133602945179827) (lf 4353854987594686316566) (lf 3211543)) (node (lf 119307280490633) (lf 106115288703129) (lf 6376087631) (lf 136349106503696)) (node (lf 53330676293649) (lf 1745091) (lf 139104396091565) (lf 15704809578))) (node (node (node (lf 10403045515) (lf 1876163) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 53331750412305) (lf 136905573990584)) (node (node (lf 7748434236364146507923) (lf 16241279078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852236853) (lf 66526963769429) (lf 3178821)) (node (lf 3959644171) (lf 67623924883483) (lf 1053967672365564066) (lf 15369175064)) (node (lf 1466531) (lf 118211393151111) (lf 16175177905) (lf 11677679662))) (node (node (node (lf 918828892453707914) (lf 15369617486) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622097) (lf 63227757748243) (lf 4722929499901061201980)) (node (lf 5838659603) (lf 101717107859607) (lf 67626206978131) (lf 3244381)) (node (lf 121506572230797) (lf 68723570860085) (lf 1908841) (lf 10469769244)) (node (lf 56628003266567) (lf 8560262142083443769480) (lf 134156727894194) (lf 12214550582))))) (node (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 100616656707719) (lf 99740291179273090748661770) (lf 68727597867123)) (node (node (lf 43433863553039) (lf 136353267253326) (lf 43433863553039) (lf 43433863553039)) (lf 62126769446953) (lf 118211795902611) (lf 16980541660)) (node (lf 100615582834835) (lf 828762948696850582) (lf 4501428942933745877066) (lf 3211625)) (node (lf 990879889489084556) (lf 68723839311917) (lf 136905372803241) (lf 133051376877596))) (node (node (node (lf 11208302727) (lf 131953878499386) (lf 11208302727) (lf 11208302727)) (lf 12416524425) (lf 14832738507) (lf 9150688575524852891828)) (node (node (lf 2951695242168969052168) (lf 15704342618) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 132504104607889) (lf 14832803989) (lf 8657838145)) (node (lf 88520954929301) (lf 66524816023577) (lf 139103053717661) (lf 9664225296)) (node (lf 2214797329) (lf 614467) (lf 1941613) (lf 14362001443))) (node (node (node (lf 900812294115631238) (lf 136352327729216) (lf 900812294115631238) (lf 900812294115631238)) (lf 8633913990596238000266) (lf 423381800648753166) (lf 66528440164409)) (node (node (lf 5570256915) (lf 15705350250) (lf 5570256915) (lf 5570256915)) (lf 133602945163411) (lf 118761685926086) (lf 3309861)) (node (lf 7969822190145161576596) (lf 136902151184537) (lf 53332555800657) (lf 95667712540696)) (node (lf 88521156264080) (lf 1876173) (lf 1974507) (lf 16643981347))) (node (node (node (lf 7453250302387237781643) (lf 16107044931) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524510375) (lf 114912858316945) (lf 8389615723)) (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 16443187381) (lf 103972048106303450790821912) (lf 3342661)) (node (lf 102814874558603) (lf 102816351084699) (lf 1876195) (lf 136349643374616)) (node (lf 1482915) (lf 5973286983) (lf 1990771) (lf 128654538260526)))) (node (node (node (node (lf 1335435) (lf 138550679928886) (lf 1335435) (lf 1335435)) (lf 819750800901554310) (lf 129206509461643) (lf 112434528969722038816768052)) (node (node (lf 5301723143) (lf 14362124374) (lf 5301723143) (lf 5301723143)) (lf 106114751783081) (lf 5973385299) (lf 1056887)) (node (lf 118209782161559) (lf 35737953558581) (lf 1810525) (lf 3309941)) (node (lf 2214780943) (lf 576496490458316848) (lf 1117020815994978472) (lf 11678277678))) (node (node (node (lf 13355835527) (lf 12885450816) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 15906513101) (lf 8121147495)) (node (node (lf 6493974569610265067656) (lf 16912449626) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497287824) (lf 48934106587159) (lf 3227907)) (node (lf 88520954929289) (lf 136901614297269) (lf 138553297895580) (lf 9664413712)) (node (lf 6509830161) (lf 1663171) (lf 110016824881924623227781164) (lf 786467))) (node (node (node (lf 2885804043) (lf 14362001475) (lf 2885804043) (lf 2885804043)) (lf 11879686315) (lf 13893165199) (lf 4722911483303528431672)) (node (node (lf 14161191059) (lf 16242221170) (lf 14161191059) (lf 14161191059)) (lf 8929043885775664726162) (lf 118211594469526) (lf 3326247)) (node (lf 1269787) (lf 9150449853405299277976) (lf 3579091739248066953248) (lf 10201096216)) (node (lf 1335331) (lf 56630151028807) (lf 1925295) (lf 100067235512366))) (node (node (node (lf 95118293049483) (lf 16643981379) (lf 95118293049483) (lf 95118293049483)) (lf 11745452175) (lf 132505178546321) (lf 8255332443)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 65424767508503) (lf 119311441666201) (lf 3293515)) (node (lf 102265051635850) (lf 12550750362) (lf 65427854876711) (lf 100066027552796)) (node (lf 1482925) (lf 15638012103) (lf 4501537042520552914994) (lf 138550143057966)))) (node (node (node (node (lf 873787397950750854) (lf 113262180548666) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825606697) (lf 5436448843) (lf 136905641320661)) (node (node (lf 96216999387271) (lf 131955757547606) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607919) (lf 14564368595) (lf 8658067569)) (node (lf 963853893275631750) (lf 35737953558553) (lf 53332555816989) (lf 3219847)) (node (lf 51679194202126) (lf 106115288670369) (lf 549498535348551722) (lf 12483584058))) (node (node (node (lf 7305658333200028598407) (lf 12885639232) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218878664843) (lf 15906480269) (lf 7986896983)) (node (node (lf 7674638256168252850312) (lf 15704342624) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 92487031319405306755432466) (lf 4353854988144777773126) (lf 3350935)) (node (lf 119307280507017) (lf 101717107875993) (lf 6510338127) (lf 128652524994576)) (node (lf 35736342700049) (lf 11953940565911115726914) (lf 139104127639725) (lf 835619))) (node (node (node (lf 10403029131) (lf 786499) (lf 10403029131) (lf 10403029131)) (lf 15906250925) (lf 53331750412361) (lf 136905641107641)) (node (node (lf 12013756563) (lf 16913309820) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 66526963769431) (lf 3211577)) (node (lf 50031738724379) (lf 67624059232283) (lf 1859683) (lf 10201284632)) (node (lf 811043) (lf 98530627489893313900199942) (lf 62129722695761) (lf 13087653934))) (node (node (node (lf 112711552868493) (lf 13825163342) (lf 112711552868493) (lf 112711552868493)) (lf 62125695688749) (lf 50033618231379) (lf 8255135803)) (node (lf 5838675991) (lf 531454995955236886) (lf 977398781112287384) (lf 3178841)) (node (lf 121506840682651) (lf 35738222026797) (lf 468430992672604198) (lf 113260167282716)) (node (lf 1368103) (lf 15638143177) (lf 134706483585203) (lf 13087719478)))) (node (node (node (node (lf 2617434119) (lf 12483076154) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 7315529805) (lf 139104933028053)) (node (node (lf 1187857) (lf 786522) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 14832836821) (lf 8658034785)) (node (lf 1253401) (lf 35737953542169) (lf 53332555767837) (lf 95667175669776)) (node (lf 2214830105) (lf 12953452704) (lf 15906726059) (lf 1335363))) (node (node (node (lf 110511187370119) (lf 12885737536) (lf 110511187370119) (lf 110511187370119)) (lf 102816082649227) (lf 44535523139599) (lf 7986667575)) (node (node (lf 1812127763) (lf 16912449632) (lf 1812127763) (lf 1812127763)) (lf 102816485367955) (lf 119311441748167) (lf 3244315)) (node (lf 119309428007061) (lf 136902151184565) (lf 778331) (lf 138548129792016)) (node (lf 88521223381137) (lf 1679561) (lf 132507057627309) (lf 16107044899))) (node (node (node (lf 11476787339) (lf 835651) (lf 11476787339) (lf 11476787339)) (lf 26391433527334) (lf 62127843434513) (lf 1121530463204868280)) (node (node (lf 46730922074131) (lf 16643981414) (lf 46730922074131) (lf 46730922074131)) (lf 12416622771) (lf 53332287332377) (lf 3195205)) (node (lf 6107127819) (lf 549472143847866410) (lf 1089996469384528034) (lf 10201382936)) (node (lf 1859747) (lf 963883583378350274) (lf 16175145137) (lf 11677728814))) (node (node (node (lf 1171471) (lf 13825261646) (lf 1171471) (lf 1171471)) (lf 62126769446959) (lf 63228026183699) (lf 4722929499900524331068)) (node (lf 3691175943) (lf 100617327796375) (lf 51133398278171) (lf 3318163)) (node (lf 121506572181645) (lf 68723570860077) (lf 66528037642343) (lf 15369207836)) (node (lf 88858040197222780681601030) (lf 1663051) (lf 134156727763122) (lf 12214599734))))) (node (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 100617059360903) (lf 99740291233316286277107722) (lf 66528306159701)) (node (node (lf 3154239499) (lf 138552290541646) (lf 3154239499) (lf 3154239499)) (lf 62126769446929) (lf 133605092909203) (lf 16980476124)) (node (lf 118207768879251) (lf 101167352037526) (lf 4501428942933745877018) (lf 3342701)) (node (lf 990878240020267148) (lf 68723839311901) (lf 136904835670185) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 133053390143546) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 15906480331) (lf 9298262528114529304756)) (node (node (lf 97316511015053) (lf 16107044954) (lf 97316511015053) (lf 97316511015053)) (lf 8855301943827497320616) (lf 16443416725) (lf 3162371)) (node (lf 84122774184073) (lf 94300641405253634983526424) (lf 139103053652125) (lf 13087408144)) (node (lf 4362346521) (lf 680003) (lf 68727060930667) (lf 14362632278))) (node (node (node (lf 900812294652502150) (lf 138551351017536) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633913991695749628042) (lf 14027448523) (lf 66528305946681)) (node (node (lf 10134659219) (lf 16107044965) (lf 10134659219) (lf 10134659219)) (lf 133603213598867) (lf 972895731106496662) (lf 3326245)) (node (lf 7969822186296669536392) (lf 136901614182553) (lf 53332555800609) (lf 100065759117336)) (node (lf 105563922071704) (lf 1876181) (lf 1974479) (lf 16644333688))) (node (node (node (lf 86321394720907) (lf 16107724912) (lf 86321394720907) (lf 86321394720907)) (lf 11879702699) (lf 114912858284177) (lf 8389615707)) (node (node (lf 954848893111279762) (lf 138554169589866) (lf 954848893111279762) (lf 954848893111279762)) (lf 1098979476296319124) (lf 136903762043093) (lf 3162439)) (node (lf 837755303000948874) (lf 102816283967642) (lf 1908965) (lf 138548666662936)) (node (lf 1417385) (lf 5973352521) (lf 67627817787443) (lf 131953073193006)))) (node (node (node (node (lf 1597579) (lf 105565599039546) (lf 1597579) (lf 1597579)) (lf 1384489) (lf 927853687049044106) (lf 112434676543674628493180980)) (node (node (lf 5301985295) (lf 15369683030) (lf 5301985295) (lf 5301985295)) (lf 97318524493969) (lf 6241820755) (lf 1007735)) (node (lf 118209782145171) (lf 31339772813337) (lf 53332555817045) (lf 3342709)) (node (lf 1812127759) (lf 576496490458316832) (lf 1925227) (lf 12214255651))) (node (node (node (lf 11208417415) (lf 13087801408) (lf 11208417415) (lf 11208417415)) (lf 58827831894059) (lf 14027432077) (lf 8121147479)) (node (node (lf 7674566190327676371080) (lf 827488) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1466419) (lf 48934106488855) (lf 3285391)) (node (lf 101715631349911) (lf 106115288719529) (lf 138553297830044) (lf 9664462864)) (node (lf 6510092321) (lf 1728707) (lf 139104396091627) (lf 1335392))) (node (node (node (lf 5033287691) (lf 14362894422) (lf 5033287691) (lf 5033287691)) (lf 11611234445) (lf 936862535504150670) (lf 4722911483302723125304)) (node (node (lf 10403111059) (lf 16643981413) (lf 10403111059) (lf 10403111059)) (lf 8929061900174174208146) (lf 1777753) (lf 3162419)) (node (lf 1946378251) (lf 1531963) (lf 4722803383716721393696) (lf 13087473688)) (node (lf 319523) (lf 56630687899719) (lf 1695919) (lf 102266258800686))) (node (node (node (lf 112710479093899) (lf 16644595832) (lf 112710479093899) (lf 112710479093899)) (lf 792729753094504590) (lf 1080978823360118984) (lf 8255332411)) (node (node (lf 1677910035) (lf 136355683172466) (lf 1677910035) (lf 1677910035)) (lf 531455546046693414) (lf 136903762043033) (lf 3342667)) (node (lf 102264984453258) (lf 102816283967642) (lf 65427854647335) (lf 102265050841116)) (node (lf 1876141) (lf 13490512009) (lf 4501537041969656250418) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 117660227125306) (lf 1105927) (lf 1105927)) (lf 11879653543) (lf 6241755211) (lf 136905641320629)) (node (node (lf 113809185431687) (lf 133055269191766) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 14832804051) (lf 8658067553)) (node (lf 963870386017198226) (lf 66524816023607) (lf 68725718605909) (lf 83572547584016)) (node (lf 51679194169358) (lf 106115221553312) (lf 549498535348355114) (lf 12885426211))) (node (node (node (lf 9740205152083120300038) (lf 12885688384) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102815948431499) (lf 8707854109071898132620) (lf 7986896951)) (node (node (lf 7674638256168252833928) (lf 16107044960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816619602099) (lf 4353854988144777773078) (lf 3293449)) (node (lf 119309428007063) (lf 136901614297257) (lf 794719) (lf 131951059927056)) (node (lf 53328528744465) (lf 1646787) (lf 130307900154029) (lf 1335398))) (node (node (node (lf 11476770955) (lf 1597536) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 62127843434569) (lf 136905574121688)) (node (node (lf 14161240211) (lf 15704342630) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 53332287348761) (lf 3277117)) (node (lf 3959644179) (lf 32439015923739) (lf 63229100089443) (lf 10201333784)) (node (lf 1368227) (lf 118211393167559) (lf 16175177961) (lf 113261375242286))) (node (node (node (lf 112711552966797) (lf 13825212494) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622121) (lf 63228026216531) (lf 2072701)) (node (lf 47832447000599) (lf 101717107957927) (lf 1117012018828214424) (lf 3211609)) (node (lf 86322065875085) (lf 35738222026781) (lf 531481937547149350) (lf 117658213859356)) (node (lf 56628003282983) (lf 14564270217) (lf 133605898215603) (lf 113261912113206)))) (node (node (node (node (lf 4765048839) (lf 15369453626) (lf 4765048839) (lf 4765048839)) (lf 12416589993) (lf 7315628109) (lf 139104933028021)) (node (node (lf 44532435656719) (lf 827482) (lf 44532435656719) (lf 44532435656719)) (lf 106114751733905) (lf 16443449557) (lf 8658034753)) (node (lf 48929945346057) (lf 66524816023605) (lf 68725987057741) (lf 100065222246416)) (node (lf 2214830097) (lf 106115221553312) (lf 130307900334251) (lf 1597603))) (node (node (node (lf 92919001391241) (lf 128655746220096) (lf 92919001391241) (lf 92919001391241)) (lf 129205167055019) (lf 423382350740144198) (lf 2039929)) (node (node (lf 3422740499) (lf 835685) (lf 3422740499) (lf 3422740499)) (lf 133603213615283) (lf 119311441748119) (lf 3178789)) (node (lf 119309428072601) (lf 136901614280857) (lf 6376054863) (lf 85772107743256)) (node (lf 106113677893785) (lf 1745097) (lf 139104127393965) (lf 16107462768))) (node (node (node (lf 11476885643) (lf 1597542) (lf 11476885643) (lf 11476885643)) (lf 26391433527310) (lf 62128917192781) (lf 136904768684216)) (node (node (lf 86321931657363) (lf 16912449638) (lf 86321931657363) (lf 86321931657363)) (lf 12148170901) (lf 66526963769417) (lf 3227973)) (node (lf 6107389979) (lf 549472143847866394) (lf 827491) (lf 128653061865496)) (node (lf 10773348927599370633250) (lf 927851487757353094) (lf 132507057856689) (lf 11677769774))) (node (node (node (lf 1140973579) (lf 128656685744206) (lf 1140973579) (lf 1140973579)) (lf 62125695688721) (lf 102158438002440724053245970) (lf 139104664527069)) (node (lf 5838659591) (lf 828762948696850582) (lf 67626206978123) (lf 3162467)) (node (lf 720662262378037388) (lf 68723570860061) (lf 62129454243913) (lf 10469818396)) (node (lf 88859811120682653817520134) (lf 50033081294923) (lf 1099011914909499570) (lf 12214640694))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23d6397827f0fb9 0x23de13f82870fa1 0x23dc38e827d0e45 0x116429a843e91ef) (w 0x73c0ea857291f3 0x23f61f883c891f7 0x97a47fc62d0ae1 0x9ec1c949018102)) (q (w 0x24160fc85789207 0x241e459857d1175 0x64a484c4e30eb9 0x14c40d7890b82be) (w 0x1d82486c8ab1052 0x243e47588b709c6 0x242646e89091165 0x206a488c14d06d5))) (q (q (w 0xfc427b491382be 0x245e27683c8922b 0x24662be862d0c91 0x6bc48dc5370aa5) (w 0x247e33a8690923b 0x248646c84630e65 0x1a42491c2190605 0xc5c17749258c5a)) (q (w 0x24a60fa8572924f 0x24ae23284670791 0x972496c1f904b9 0x9f41c9492f845a) (w 0x229c28a87829263 0x24d626a864c9267 0x154a49bc0ed0605 0x132a49cc463036e)))) (q (q (q (w 0x19cc40c493b8216 0x18bc448493d8ce2 0x18e444c493f8c5a 0x6524a0c93f11ba) (w 0x18f4405494382be 0x18c43fc49458c5e 0x200a4a2c9451132 0x23724a3c62d0c62)) (q (w 0x251e4a3880b0c76 0x252629b853d1139 0x1cba4a5c22f04bd 0x524a6c1af0356) (w 0x1b3a4a7c1db058e 0x77c15986bf0e26 0x1b3e1bc838c8567 0x9724a8c2e50c51))) (q (q (w 0xfc4265495384fa 0x15f42bb495587d2 0x25662be864e92af 0x6a44adc0f3032d) (w 0x257e16e82c892bb 0xe3a4b0c2510d05 0x6fc41b496386f2 0x259e277865e92cb)) (q (w 0x7ca4b4c6130bf9 0x1e9c00a496b8676 0xa841cf496d909e 0x1d2c352875692df) (w 0x2064333882a92e3 0x203c352881a92e7 0x25de34c88bc92eb 0x25e644e86a51069))))) (q (q (q (q (w 0x1eae42987ab0029 0x25ee40c816302ca 0x25f63e588710029 0x1e6641787990029) (w 0x25fe3d788570029 0x1e5640987950029 0x1b1c1da86b50dc9 0x1a1c12a839c9303)) (q (w 0x25ae1a0896a9307 0x5aa48bc4e9122d 0x1f420b5c16d0016 0x520b6c8310b9e) (w 0xabc1af47b38f66 0x15a42b58680930b 0x221431887f6930f 0x1fd43c880149313))) (q (q (w 0x262e144839c8f23 0x20cc3fc83171131 0x263e31e880c931b 0x1ff43fc84d51015) (w 0x264e277865a9323 0x22ea4cac21d03e5 0x7ca4cbc88b0c5e 0x1f2c3f689998512)) (q (w 0x1abc368499b91aa 0x1fb2357c6c3056a 0x7ca368c99b051a 0xed23d3c88f0f4e) (w 0x76c1b4499b8db6 0x15ac341499d83b2 0x25ac4d0c569133f 0x1f2c0f9496b933a)))) (q (q (q (w 0xd044b587cb91aa 0x18bc414499d8676 0x1ad436349a3902e 0x184c32d46b583be) (w 0x266614689988d8f 0x26961cc824d06d1 0x197c2b586171329 0x17ea4cac1d70cb6)) (q (w 0x26a62b289a78ad6 0xc224d5c05f06d1 0x13324d6c1d703b6 0x21124d7c3ab075e) (w 0x22ea4d8c7f10c62 0xe624d9c7fd0c62 0x184c2fd49b5852a 0x1a643498844936f))) (q (q (w 0x26ee23b85069373 0x26f63f6829511d9 0x21124dfc6130cad 0x22ea4e0c69b0d46) (w 0x22ea4e1c6970d26 0x21124e2c69b0d42 0x22ea4e3c8370d3a 0x271e4e386a50d3e)) (q (w 0x27263fe869d1015 0x22c43ee89990739 0xa6c1ce47af8f5e 0x272e2a087d89333) (w 0x22921f0c3ab07c1 0x24f649e88230cea 0x22224e6c5430fad 0x1a424e7c5410a7a)))))) (q (q (q (q (q (w 0x1f5400a49d18cc6 0x26b400a49d38f1a 0x5e407549ad935e 0x520bcc0c9094a) (w 0x22d23d1c84b0f46 0xb7c07549d58aae 0x1dec0a9889c93af 0x22cc34e88dc93b3)) (q (w 0x15942b585f893b7 0x13a424284c893bb 0x27860eb820893bf 0x278e31c8633112d) (w 0x279641081510efd 0x271445b869d11d5 0x279e15b8368938b 0x27a62b3856b0cb1))) (q (q (w 0x27ae08282c10605 0x27b63ec84d50fd5 0x1dec45e85191139 0x27c61c3838e93df) (w 0x27ce1bf822f06c1 0x27d60f381ed0695 0x2b24fbc36b1035 0xd24fcc05700ba)) (q (w 0x7e445149fb87b6 0xac42f549fd8ff6 0x280615785ea93ff 0x97a501c22707f5) (w 0xb741b54a0584e2 0x28261bf867c940f 0x1a9a505c22f04c5 0x435f8a0d8e26)))) (q (q (q (w 0x9c41304a0f83be 0x1aa435380009423 0x1aa62d3867c8d4f 0x912509c31b05e5) (w 0xc5c3b24a15849a 0x155c2cc4a17862a 0x20a411787ea9433 0x28760fc82629437)) (q (w 0x15760ee85650ab9 0xe4a50fc1f904c1 0x7e41774a21862e 0x289615882ee9447) (w 0x1892513c5af0d01 0x3cc1784a29893e 0x245c08384c69457 0xb8434244c78026))) (q (q (w 0x28be2d28592945b 0x1d5a518c4730bdd 0xcbc1cc4a339426 0x17862f085c2946b) (w 0x1a1a51bc2af05dd 0x1c4c3784a398946 0x1c4c37546f18db6 0x1f9c13d87368dd7)) (q (w 0x28f626c864e9477 0x28fe12d827d1475 0x192a51dc8f71475 0xc6c4224a418c06) (w 0x29162e7820c9487 0x2782523c3d70995 0xcc26649239246 0x12741e44a49805e))))) (q (q (q (q (w 0xac019844e9497 0x293e01984ca949b 0x294624f83f70791 0xc22529c3db0999) (w 0x79c1a64a55855e 0x2966117880e94af 0x189a52dc4970791 0x297632b865f05ca)) (q (w 0xaaa52fc2af06c5 0x97a155c2ad03ce 0xabc1b842ad810a 0x298e15885ec94c3) (w 0x162a532c2dd0691 0x299e32b865b044e 0x2782534c2230cbd 0x248c1844a6b8432))) (q (q (w 0x1d3c3a1801494db 0x29be301864c8e87 0xed40008a0d0db5 0x29c62e6855a941b) (w 0x52539c06d02fd 0x87c1a541e183c2 0x297253ac39d0736 0x17ea53bc6570ad6)) (q (w 0xb0c1844a798aaa 0x29f613f826094f7 0xb0c1b84a7f8e56 0x2a0e197839a9503) (w 0x7a419482090601 0x26064c081de950b 0x1a02543c6030cf5 0x14fc3ec4a89893e)))) (q (q (q (w 0x5543bb4a8b8fae 0x15942ad4a8d9112 0x1a5c35288468ab7 0x14b41e1852e951f) (w 0x14be23185528a5b 0x17e249dc9171275 0xddc1c84a918946 0x2a56345838e9527)) (q (w 0x2a5e2c384eb0cad 0x2a6632b82270cb5 0x2a6e26683eb0991 0x2a763e680810e3d) (w 0xb542f386af03bd 0x1abe33a88a68bcf 0x2c254fc671114d 0x52550c42b0866))) (q (q (w 0x64a551c10f0222 0x3d40c94aa5829a 0xb0c3004aa78a82 0x2aae31586909553) (w 0x2ab629886970d21 0x28324ddc6751375 0x27c2557c3ff0806 0x17d431249f18d32)) (q (w 0x1a8c3484ab185c2 0x2ad630186489567 0x11a55bc4590881 0x89455cc02707de) (w 0x2af60df839a9577 0x283255fc15f0a11 0x1422560c47908ea 0x2b0e338840102a6))))))) (q (q (q (q (q (q (w 0xda2562c4010b31 0x20c0ca4ac785c2 0x2b2e0a881929593 0x2b362be84e30c9d) (w 0x2b3e38b819f0e7d 0x2dc0598021008d 0x199c28985088043 0x1acc36c86ee95a3)) (q (w 0x17ea377c001080a 0xabc2fe4ad38586 0x54c0c94ad58c06 0x2b6622d844095af) (w 0x20c0cb4adb8106 0x2b7e08084b895bb 0x64a570c5150a9d 0x199c3f64ae38202))) (q (q (w 0x2b9e1208a8095cb 0x153a574c4e30a9d 0xa7c1cf4aeb8a26 0x2bbe2bd857095db) (w 0x153a578c45b0aa5 0x144c33c4af38a1a 0x2bde290854e95eb 0x2a9a57cc0cf14d9)) (q (w 0x2bd43f64afb829a 0xc1a57ec6030c32 0x2bf257fc205066a 0xed2572c61915ca) (w 0x19a434846e58dca 0x2c0601c814095fb 0x64a48cc9190fcd 0x15f447f4b038336)))) (q (q (q (w 0x2c1e3f187e7160b 0x152a584c07d032d 0x166c2fc4b0b8a26 0x2c3e3338690961b) (w 0x1f742d28ae51619 0x18e43484ae58fb6 0x2c460808196961b 0x10fa48cc9190fc5)) (q (w 0xc42644b1387a2 0x6e42a74b15898a 0x2c66185864a962f 0xe7a58dc1b30a9d) (w 0xa841cc4b1d844e 0x2c8635087dc963f 0x1a5c3ee4b238fce 0x2b9459185af0fda))) (q (q (w 0x2c541ef84c495cb 0x2c9630186789647 0x2c9e3f686950bf2 0x152a594c1ad0aa1) (w 0x166c5934b2b899e 0x199c2d887e70b4a 0xf242d987ed0a26 0x16c63f087d515ca)) (q (w 0x2b963f08b2b14cd 0x27822d8c5b10fb9 0xc041818b27805e 0xc0c0f48b269657) (w 0x2bbc32f4b278602 0x16c62d887da95df 0x2b92596c4590a95 0x2b963f386a10bea))))) (q (q (q (q (w 0x17ea597c6a11649 0x1164597859b15ca 0x16c42d285cb0fae 0x57c2834ae58fce) (w 0x2cc619c8744965f 0x1fb4333851315c9 0x299a572c5310b66 0x2b941e484950932)) (q (w 0x2b962d887d50fc2 0x199c35085310d21 0x1fac31685b30fda 0x1f8c3f387dd15ca) (w 0x2cd61e884b49667 0x2cd459bc5cb0fad 0xf2424187d913da 0x2b943f5862d1666))) (q (q (w 0x16c423987d50fc2 0x17143ee85310fc6 0x14f434845b18fb6 0x1bfc38986da95cb) (w 0xcbc18046db876a 0x2ce659687d69667 0x17ea59dc0d30605 0x1f3259ec6170576)) (q (w 0x2cc631e84d71662 0xc1a36fc6df0769 0x102c2d14b3f8666 0x2c2e2988b0a9683) (w 0x184c340850d0a95 0x14c42d88b0b0fda 0x11643ea8b23099e 0x2c2e2e587e70fae)))) (q (q (q (w 0x1a025a1c15f0f9d 0x6c42a74b458c26 0x2d1428685270ed6 0x1f7458587da968f) (w 0x2d2632a83029617 0xc025a5c15f06c5 0x2d360f98337132a 0x199c5a7cb0d0fc5)) (q (w 0x2c2c2e58a8b0fb2 0x2a2e3ed87e71642 0x172c4e58b390fb9 0x2d14533850d099e) (w 0x1f8454587ed0c26 0x16c43f38b211616 0x2a2e10e858a9397 0x43427b4b0b8cbe))) (q (q (w 0xed2590c4c5099a 0x144c3ed46e38dc6 0x2b963338ae49673 0x17e430082e10c51) (w 0x18b434d8ae496a3 0x1f6c3f187e70fd6 0x2ad42fc4b539396 0x15f4316869b0aaa)) (q (w 0x1a0a5aac7e70fc6 0x172c59184cf156a 0x18b434d87d50b62 0x1f9c4e587eb0afa) (w 0x2ad65a987ed0fc6 0x1f5c1e88b55160d 0x1fac3f189ed0b96 0x1a6c3244b078fb2)))))) (q (q (q (q (q (w 0x1f725a9c57d0c5a 0x272e4e58ab5160e 0x160255ac1a90a9d 0x84e2b885790426) (w 0x15422c0c0830881 0x17144e54b078a26 0x2d56267854e9397 0x196a378c6f10769)) (q (w 0x19d455f4b5789e2 0x19d40aa8508957f 0x12a607284a896b3 0xe625adc1a915d5) (w 0xf2c47c4227844e 0x2d7e34a869096bb 0xc0c18482190411 0x82626583090066))) (q (q (w 0x110a48cc9190fd5 0x8ec5a64b618796 0x1f3430b82091546 0x1e34316863b0fd6) (w 0x8263f187d50fc2 0xc023c6c3150725 0x196a551c303005e 0xec42ae4b4d8666)) (q (w 0x32e06589d68abb 0xb3a2adc1dd0ab5 0x75c10642cf83b6 0x18862b58620841b) (w 0x1892244c3af0911 0x15ac31346258ad6 0xf761d583dc8c4f 0x122a166c1db0599)))) (q (q (q (w 0x764122448b875e 0x90e0ec8242848b 0x82a207c3ad081d 0x76c168420b83ae) (w 0xf7e1d583de85a3 0xb2a311c56b0c45 0x76c16442cb83b6 0x25462b589508593)) (q (w 0x91a314c56b0c51 0xeb4208424783b2 0x170e2b485c28823 0x162a2c4c5670b11) (w 0x15a42e0458b8ace 0x16362b3858c8b83 0x28ea4afc1db12bd 0x75c52249d78716))) (q (q (w 0x29162b58a509477 0x2852514c56b1451 0x7745384a1583b2 0x29c62b58ab094a3) (w 0x2472307c5630c1d 0xe94203491d8d4a 0x10161d28404880f 0x1832308c5630c21)) (q (w 0x74c15a460d8ac6 0x7f60e781fc856b 0x12022b0c5610b59 0xe9c23f4481874e) (w 0x7fe0e781fe88ff 0x15621eac3a307a9 0x14dc4ae455983aa 0x257608389de8b5b))))) (q (q (q (q (w 0x242a2f0c5690bc1 0x42457f49df8a7a 0x2b462988ad09563 0x14ba49cc6a11271) (w 0x74c159452f8d42 0x27ce33489f28567 0x2ab2542c1e51509 0x158c2f34aad8cce)) (q (w 0x179e1d286ee8ac7 0x2aba299c5330971 0x199c28246ef874a 0x2bfe352854e955f) (w 0x2b225b1c5350aa5 0x14c45754ac98a86 0x2b061d38ac096cb 0x141a5b3c5370325))) (q (q (w 0x18f456f4b698a62 0x2b3634e8acc95bf 0x277a5b5c63d0d21 0x1ac40004b6d834a) (w 0x1ace35980008d63 0x2355c6ab0001 0x1afc0ef40018d5a 0x1afe36081de8d5b)) (q (w 0x77a360c6c303bd 0x1b741da41df8d8a 0xed637083b48d87 0x1b9a362c7130dfd) (w 0x1c4c35c46dd8e26 0x1b2638986c88d73 0x1afa355c7150d55 0x1c5436146bf8e2a)))) (q (q (q (w 0x638880008d87 0x1b0236fc7110dbd 0x1c241da46c18e12 0x1ade37e86b6876b) (w 0x1ac2370c6fd0dd9 0x1bf437146b18dfa 0x1b3636c86cc8dc7 0x52359c6d90d65)) (q (w 0x79400a41d783ae 0x7760ee801483cb 0x520e6c1cd0029 0x76c00a41d983b2) (w 0x78e0f1801483b7 0x5236cc79d0029 0x1edc00a46e78f62 0x1bf63e180148ddb))) (q (q (w 0x5237fc7bf0029 0x1f1c00a47098ed2 0x1c4e3dd80148e23 0x7ca00ac71b0029) (w 0x340f94007800e 0x4600881f2801b 0x15620f9c79f03e5 0x1eca2acc55f0752)) (q (w 0xec42ad471590b6 0x1da62b28a508e37 0x7723cec49914e1 0x1e6c0e641dd8762) (w 0xe861d086d8839b 0x7ca36cc8590dcd 0x10b42f041f390b6 0x1b9e42f86ec8bc3)))))))) (q (q (q (q (q (q (q (w 0x1bfa376c86b0df9 0x1dcc38446fd90ce 0x1c2643787108dff 0x52388c8630e25) (w 0x1a6436740158e4e 0x1c4e31889268d9f 0x2ada393c54115c5 0x74c2b147738a6a)) (q (w 0x1e6e29e8abe8ac7 0x2d923cfc1ad1591 0x150456f47b18d2e 0x1ede29c89ba8f67) (w 0x2c4a3ddc62d1599 0x19c434847bf8802 0x257a3e3c7e50f87 0x944f0485985f2))) (q (q (w 0x3400381da90b7 0x26ee29e87c2924f 0x17ea528c4010a09 0xe62538c48901b2) (w 0x17c1214ab78ca6 0x140698a6c959b 0x2b8e02f816895bf 0x24442834b1386d6)) (q (w 0x2dbe31d869096cb 0xde41c84b718f9a 0x1b4e35886d296e7 0x1a425bac1530e4d) (w 0x125c5484b778cca 0x17ec24c86009523 0x2dee08082f096f3 0x2b2a5bec325071d)))) (q (q (q (w 0xe1435a4b7f81ea 0x2e0e06984889703 0x90a2c0c45d0b01 0x18c45724b8580ba) (w 0x2e2635986f2970f 0x34008800713a5 0x2e3623985fc9717 0x29e25c7c6310d21)) (q (w 0x69c5534a79855e 0x2e463398690954f 0xe6a5c9c2170601 0xb0c1b54b958666) (w 0x2abe2008aae972f 0x1f8419e83431715 0x2e6e0aa85069733 0x64a5cec66d0d21))) (q (q (w 0x3b42654b9f81da 0x24de15789369743 0x2cd25d1c1530329 0x20c0c84b3588ee) (w 0x2e9633586908323 0x1a425d3c30b0725 0x100421f4ba98cde 0x16ac2d489809757)) (q (w 0x260607a81968b53 0x1f8c5d6c6330d21 0x18743424baf8cda 0x2ece0a687269763) (w 0x141a5dac4730991 0x2b7a5dbc1530a32 0x19b42824adf81b2 0x2eee1988abc9773))))) (q (q (q (q (w 0x1a125dec02d0999 0x1f845c54bbf8a1a 0x2f060d98afe9717 0x11fa2a6c45b0a99) (w 0x18b43f146f18de2 0x29425e1c7eb0d22 0x14343434bc588e6 0x2f2659687e6978f)) (q (w 0x10ec2a54bcb8b8a 0xf2221dc4b50a0a 0x1a1c5e6c5250a4e 0x2f462398504979f) (w 0x12a630c84830951 0x1a1a5e9c2290291 0x12745444bd58b72 0x2f5e0dc87449513))) (q (q (w 0x13125ecc6050cf1 0x122a5edc3cb08e6 0x2f7626584c501a6 0xe725efc19b0aa1) (w 0xcec5c54be1854a 0xcac1814be38682 0x1424025844497cb 0x15e400e86ef0d4e)) (q (w 0x266c38085590972 0x11e42a584530dc6 0x1f8c1e8843b08ea 0x193c16c860e88eb) (w 0x186424185f885b3 0xb6616c864888f3 0x13e625a84f911f1 0x17ea324c10d0995)))) (q (q (q (w 0x1c0615d86ef8c36 0x10fc02780190d65 0xe6c3e84be78886 0x148a5f4c19b0366) (w 0x101a291c6df0df6 0x13e221843f009e 0x1d12203c429015d 0x6c45f487d117c6)) (q (w 0xf2c26546df8366 0x107c20b85928df7 0x107e0d7838e882f 0x2d4a5f1c0cb028d) (w 0x11642a94be98c06 0x18a44a88b2697d7 0x12d427d854a964f 0x1f9c22c87e307a2))) (q (q (w 0x19c43f2868f0b8a 0x1a3c25a4bed8fb6 0x1f645f68bc2896b 0x1c3416c49ed93da) (w 0x144428782d98dc6 0x1b6a5f6c57d0a96 0x2c1421f855907fe 0x2fbe1e586db88b2)) (q (w 0x2fb426784db098a 0x17143f187e708b2 0x1f4c3ef89cb07c6 0x2fc63f487e50fb6) (w 0x19c43f285b10d0d 0x19b43f486670fda 0x2e7a2d8cbc30fb6 0x6122a3c5030a8e)))))) (q (q (q (q (q (w 0x1c740b28bf380ce 0x66c36f81ad0ed6 0x1f3c2da85470aa2 0x1f9433387ed0cea) (w 0x24ec4e986870ce2 0x1fb43f087d50996 0x19b43f484870cce 0x138c3a284cf0fb6)) (q (w 0x1f8c5f684db17de 0x11642d883bd07c6 0x1f7c5f885c50fce 0x27b434787eb0fa6) (w 0x19c43f286670cda 0x2e7a2a3cbc30fb6 0x1dac26581530346 0xf242a58527099e))) (q (q (w 0x1f843ea89cb0906 0x14343f487e50fda 0x1b7e0b2836c8b63 0x24ec4e9876b8482) (w 0x138c2628745090e 0xefc295854b099e 0x1f843ea85b1077a 0x1f9428687db0fd6)) (q (w 0x136c36d45b18fd2 0x1f7c3f18bc909be 0x19b433887eb0fa6 0x11642d883cb0fce) (w 0x19d43e785c50fce 0x19b433887e50cce 0x14344f68bc30fb6 0x2a941b545478a8e)))) (q (q (q (w 0x1b6e06f80da8b63 0x27b614283230d9d 0xe32323c6470cf5 0x18242d48323050a) (w 0xc8e33e867b0c16 0x2f722d4c23906d9 0x2aaa304c3bf07d2 0xb0c1804bc38cd6)) (q (w 0x2fb620084409793 0xe3a2a3c5470fb9 0xa941cf4bef8616 0x2fd622c855097e3) (w 0xe625fbc3d90995 0x16e43404bf98666 0xc1c16e82ce97f7 0x5340ca4bfd8612))) (q (q (w 0x11ec07d84ba97ff 0x13ac27383c888f7 0x13cc27883c89803 0x300e1a2839e89e3) (w 0x23f624e842b11f9 0x30161df858314b9 0x197a603c6270cb5 0x47c0cb4c09868a)) (q (w 0xcb432c40a5814a 0x16d4343411f8c3e 0x303630f86849817 0xda41b680d50599) (w 0x30461608308981f 0x197a609c32d0cb5 0xfc0a44c15866e 0x2f5e5eb87d0982f))))) (q (q (q (q (w 0x30662c581e90c4d 0x2bfa60dc0f70f99 0x18cc59a4c1d899e 0x1fa45d787da966b) (w 0x2d265a485fa975f 0x1f6c28984cf1795 0x272c1f684c49797 0x304e30b8c12983f)) (q (w 0x2e2a610c68f0a09 0x2a0411c82091532 0x18ec3e68c130586 0x141c0a68b430fc6) (w 0x2f2c3478c1f08e6 0x151c5d787ed0a26 0x82431c87d88413 0x8e41b442098fc6))) (q (q (w 0xde43e78b438586 0xcdc3e88b8b0cf6 0x18ec3f14c1f8666 0x180c30b8c1f0f9a) (w 0x82434786570cbe 0x2f2c5d785470a26 0x8263ee87db0fda 0x30045e5c5b30d05)) (q (w 0x1f543f186390fb2 0x1a0a60fc6130fc2 0x304c5c58c238b6a 0x1f343098c1f1532) (w 0x2ebc10487e30c76 0x2f442fc42098a8e 0x2bfa60fc7d50ab6 0xa742f14c258372)))) (q (q (q (w 0x30822dec5bd184f 0x57c5684c2188e6 0x308455487cf1853 0x1f8c31d87cd0a26) (w 0x10045d787d50ab6 0x307a610c7ed0fca 0x184c3f284010d1e 0x2efc2a38baf1842)) (q (w 0x151c5d78c210c26 0x2d9a104c2090fba 0x8243ed4c1f81da 0x11d2610cb0f0413) (w 0x1f7c2c789cb07c6 0x2ebc2f2878b0fa6 0x133c3ee843b08e6 0x30843ed443b8412))) (q (q (w 0x1e2e5bb87e488eb 0x1d1223ac4750fd9 0x300427785b3168e 0x133c3ee87e10faa) (w 0x2d1e5d784750a8e 0x133c3ee84f90875 0x1f6410487e307a2 0xb0c60d44f9968e)) (q (w 0x272c2fe84f30e8a 0x12d43e7853308e6 0x1f9a25ac4cf0cea 0x10ec27c850d144e) (w 0x1f743f183d1096a 0x11d42a386130412 0x1f6c5a387d9175e 0x10ee3ed82090f8e))))))) (q (q (q (q (q (q (w 0x2f5a25ac2090d21 0x13ce5c58b99067e 0x154227cc6130d05 0x1f9427c85b509e6) (w 0x2a643ee87db0ce2 0x116434886130cb6 0x2ebc21d82090fba 0x1a0a104c54708ea)) (q (w 0x19c425a443b8b76 0x1f9c2e287e50fb6 0x11d43098bbf0412 0x17e2104c547175e) (w 0xb0c595447594e2 0x151e111858a896b 0x1f3e1df861d14cd 0x274a4e5c4990791))) (q (q (w 0x1012513c0970126 0x1842202c99b0dd6 0xb562f485ef05aa 0x2cda2f4cbb10791) (w 0xf5c5ee46118412 0x198c5ec46eb877e 0x2cde07080da94e3 0x14aa374c6c30dd1)) (q (w 0xa1435a4b47877e 0xb4c1594b778502 0x2ec60e0839a8567 0x1836371870d0c19) (w 0x5241ed803f13c1 0xce408684cb060e 0x6a43a284ef0336 0x8243eb87e316e2)))) (q (q (q (w 0x1f625b8c7e50cca 0x118c38e8b71169e 0x1f94332854f0a96 0x1f9c3ee87ed0c22) (w 0x95c0574b4f8fd6 0xfe42438683144e 0x2a6453385f909e6 0x13bc2ad865b0cae)) (q (w 0x114423187450e3a 0x153c2a5819b0352 0x8243eb87e10faa 0x2d3c30886130fce) (w 0x13ce3ee8baf0fd6 0x1f6a38ec4251495 0x1f8c31c87458f86 0x18443f284f30fb2))) (q (q (w 0x1f5c2e587c689e7 0x1f6c3f1862d0412 0xbba279c4f30f8f 0x2ed42834a278616) (w 0xb6c248860c969f 0x121c08784c88c1b 0x2ed630a85f896e3 0x2e543e84bd78906)) (q (w 0x19e25ecc19b035e 0x117c306c67d0c1a 0x169c5ec855107ce 0x18ec3e685cb0fca) (w 0x17943e987df0d1e 0x2f663f187eb0fce 0x1fb45ec86110f15 0x2ebc3ee82090fae))))) (q (q (q (q (w 0xbe4265478b89e6 0x18ec1f685fb0f9a 0x1f643f18a670ab6 0x1f743f087d51662) (w 0x1e2c30986570cb6 0x1fac27984cf175e 0x18443f287450c22 0x15cc00f83d489e7)) (q (w 0x13ce3e384f28ab7 0xdc2308c10113bd 0x171c2794745858e 0x296a279c2090fae) (w 0x198c5d6478b884a 0x1f7459c87ec8f8f 0x125424547cd89e6 0x2cc630185ec94b7))) (q (q (w 0x246630186131231 0x13542ac855b11fd 0x1f9c3e1857d09be 0x1f8c5d785e50412) (w 0x137c4cd86dd0d8a 0x144428787df0fa6 0x1fac31684f30fba 0x2ebc3e686131232)) (q (w 0xf0c2e1455b8fc6 0x171c2ad86848d8b 0x1f3428682090fae 0x12da104c4f30fb6) (w 0x250434844f388ee 0x1b764a7836a8ab7 0x1f3631a80f509e5 0x196a3efc67f0cad)))) (q (q (q (w 0x2adc34147e38c3e 0x196247fc5d70bba 0xa845cc8b8b0c3e 0x2e641cc49198536) (w 0x195a55bc9190b76 0x1a1a340c68111fa 0x1fb43f087d511fa 0x18243ec4b398d2e)) (q (w 0x10ac5dc83c908ee 0x1fa459c86870a1a 0x178c34086130c3a 0x100447f8919156e) (w 0x1f9c3f685c50fca 0x1a8434b87d10fd6 0x1f543ee86a50d3a 0x1a063eb87db0fc2))) (q (q (w 0x1a0a3e8c61b0d09 0x1a0410447e18c36 0x1a842e387e68d03 0x8263ee86810412) (w 0x1a0a340c3430cbd 0x9c41cc47e584aa 0x23fe24f86268fdb 0x15542b949198cb2)) (q (w 0x2ce60d1854e956f 0x2e6601780d303ad 0x1fea5d6c3db0995 0x19c44024baf8cce) (w 0x306e11e836c97b3 0x202a610c22d04bd 0x14542a84c2b864a 0x2d865b084ca985b)))))) (q (q (q (q (q (w 0x652354c6650d51 0x9f41c84c2f811e 0x55c0ad86b29863 0x9cc13b86ac9867) (w 0x5640ae86b0986b 0x107620e8560986f 0x77a2b0c5151781 0x2ea261cc27304ee)) (q (w 0x8a432f4ba98c66 0x1e4261dcab91576 0x30f64008011001a 0x30f261fc51516d1) (w 0x12542fc4c3d800e 0x310e1e48c41893e 0x1222622c9df0fdd 0x12545c14c47892a))) (q (q (w 0x312615f83689707 0xe7a61ec8011879 0xe6a625c29f0682 0xa641ce4c4d8676) (w 0x3146163836a989f 0x2bc05982211571 0x614064818898a7 0x8a41fc802098ab)) (q (w 0x185c2fd4021816e 0x3541b44c57857e 0x18d42794c5986da 0x316e200850889e7) (w 0x317619d83411879 0x317e0a9853d0329 0x113a630c22f0b29 0x982631c3db012e)))) (q (q (q (w 0x30645334c6583ea 0xb841664a5d94ba 0x13145cc84ca9833 0x31a6117859898cf) (w 0x76a635ca5b0995 0xb841644c6d81a2 0xf7a637c6010bf2 0x13342648c7187d6)) (q (w 0x31d61258a0e98e7 0x22d263bc1b90ea9 0x121c36d4c79845e 0x294c24a84ca8db7) (w 0x31e440d4c7b87b6 0x864167830298f3 0x31f65fe89e103d2 0x7de0fd81f7141d))) (q (q (w 0x1a1434184310a55 0x31fe13f8720941f 0x97417a822d14c1 0x32064f488d094c3) (w 0xf561d186e907a9 0x1a0a374c27d0f19 0x7e42bb4c8385c2 0x321614d83988aef)) (q (w 0x321e1fa83ed0995 0x192644c22f06b9 0x31c2645c25104ae 0x31c626684c9005a) (w 0xdac2ce879d0d05 0x13dc2644c8d86da 0x32461628a6c991f 0x22ca649c1f504b9))))) (q (q (q (q (w 0x3dc5094c9583f2 0x284e0fa8a5481ef 0x17aa52ac3eb07c1 0x184c5694c978aae) (w 0xebc60084749933 0x310430985f91796 0x2f2c2b484f89797 0x159c61189269797)) (q (w 0x196c54c865705ba 0x17e41d780d91796 0x2bf25e5c6130bf6 0x2043944c9b8d2a) (w 0x27341044c9d811e 0x1ff44ad8756939b 0x32863508bea993f 0x328e45387b1116d))) (q (q (w 0x3cc652c08f032d 0x1ff2653c7fd0eae 0x9f41304c95992a 0x40431e84b69953) (w 0x32b662084749957 0x32be41b81ad0e45 0x32c640a81510ee9 0x32ce41281510f05)) (q (w 0x32d63fd863d1111 0x2dc4a6c94d195d 0x1a8c4764caf8336 0x32e60478830996f) (w 0x32ee39c82931085 0x233400680070dd9 0xa341448006997b 0xa341448cbc997f)))) (q (q (q (w 0xa3414489269983 0x3400387949987 0x1c3d54cc5903e 0x446624cc7801a) (w 0x15ac1e38474998b 0x332e24b848a9993 0x333634184a30c49 0x1c00680110f31)) (q (w 0x2de44a84ccf9076 0x173441f4cd18bf6 0x2b462008ad099a7 0x33362da8ccd1815) (w 0x17f466ac4970911 0x28e651c862499af 0x170a01ec03d0285 0x90c2188cd98b92))) (q (q (w 0x336e4b086850d06 0x9ba66ec2dd06d1 0x188a66fc21f0432 0x118c44046239472) (w 0x14543c44a3988b6 0x16fc3414ce18a26 0x33963dd884099c7 0x2b863b78ae11031)) (q (w 0x1cfa673c7690bf5 0x1d52674c78709c6 0x1632675c8ab09c6 0x14543b74ced990e) (w 0x138c49c4cef9036 0x33ce2438c7299e3 0x33d6524803318d5 0x1a67bc2070611))))))))) (q (q (q (q (q (q (q (q (w 0x323a67cc33d0686 0x323e1de83c30916 0x33843bc85211159 0x1c6a67dc54f19c3) (w 0x10bc03d4cfd8b8a 0xdb267fc0ad016a 0xffc5604d01849a 0x10c42e143ff8806)) (q (w 0x1a14341823f0807 0x34161728cdd1a07 0x2c1a683c28d03e5 0x180c5c64b0788c6) (w 0x3426239850a971b 0xe7a4f7cce113dd 0x15542ca4ce18686 0x314406b85fc9a17))) (q (q (w 0x1a0c20186849a1b 0x3416682839a8807 0x343e2648b150225 0x14aa688c09504dd) (w 0x344e2518bcd0856 0x196432d83f51515 0x127c1df8b0a9a2b 0xc02585cd150c4e)) (q (w 0x1040a14d1784ca 0x346e35283929a33 0x1a1a68ec5af0d0d 0x2fb2689c6831a26) (w 0x19d45cd4d1f8a76 0x16362c685e29737 0x3092690c6a50d21 0xd0c1cc4d239292)))) (q (q (q (w 0x349e2d786829a4b 0xf22694cc9d04bd 0x18cc2b84d2b88da 0x2f7400283de9a5b) (w 0x30046234d2f8916 0x34ce66883029a63 0x1ea69ac06102dd 0x2d405881c100ae)) (q (w 0x23ca69bc3bd07de 0x270e4e188bd0d3a 0x25de5478977106d 0x162a547c3330601) (w 0x13643a44d398b8e 0x13643844d3b9052 0xccc32f4d3d8e86 0x135426c87569a7f))) (q (q (w 0x1d9426b88ba89b3 0x138c3a944d989b2 0xcbc1cf4d419116 0xb3a6a2c28d1a87) (w 0xb842fa8d4781b2 0x13646a088989a93 0x350628a8b9a89b3 0xc026a5c40111cd)) (q (w 0x26b44b64d4d85c2 0x13141f68b229a9f 0x354e14483989aa3 0xc1c18080d1059d) (w 0x13141f6865e9aab 0x14ce1e885329aaf 0x3566267865f09b1 0xf1c2b384f50cad))))) (q (q (q (q (w 0x31b26adc3c10ad6 0x35761b5836d047a 0x1126afc3450735 0x11643fb4d6187de) (w 0x6b40ca4d63900e 0x359e0a881949acb 0x35a614c829f1879 0xd7a6b5c15113e5)) (q (w 0x52a6b6c37f02a2 0x23c3fb4d6f81c6 0x1b9404386b29ae3 0xddc0d983909ae7) (w 0x13c419f8d6e9aeb 0x1da61d887689aef 0x2e622f0c2550bc1 0x12fc5c14b99875e))) (q (q (w 0x332e06b8cca9707 0x3172545c5671515 0x6fc6264c5d8662 0x35ee0e18c4a9af3) (w 0x1e2a38ec3ad0e39 0x6fc6af478b875e 0x35f634c8b729abf 0x249a2dec46b0b79)) (q (w 0x1a5435449278022 0x32ae2a08caa8d53 0x33da6bfc53909e5 0x14ec5614cf78222) (w 0x12a627484a89587 0x2eda3dfc53b0f7d 0xfc43044bb78a7a 0x250e29e89428c13)))) (q (q (q (w 0x301259ac53b1669 0x150423d4c058782 0x36064a4820888f7 0x3282588c5411621) (w 0xebc6984ca18a6a 0x360e3508bf49a63 0x31826c2c1ed1999 0x13ac6ab4c618ce6)) (q (w 0x24ee004893a9aaf 0x1bc25a8c9dd16a1 0xf1c3e746f1874e 0x10161d284048f9f) (w 0x3452682c1ed1a09 0x7c46bb4d1593d2 0x2aae3498aaa9aef 0x1a4233cc6950cf1))) (q (q (w 0x150c2c04d878d42 0x362634c867a8b03 0x142a5bec69d16f9 0x14c42a84d8b8a72) (w 0x14f629e87cc9b1b 0x26020e7c1cf03ed 0x1a742a941f78a82 0x64629f81908a83)) (q (w 0x4623e6c5430d21 0x249a08bc117000a 0x1494254411983e6 0x249e3338bb68953) (w 0x1baa23dc63508f5 0x173c639498189d6 0x360e29a8d82976f 0x1582686c2c71a19)))))) (q (q (q (q (q (w 0x1a8c37445618a62 0x2aae3318aaa8dd3 0x1f0a29ac5351b0d 0x1a945b947c38a76) (w 0x2df60dc8b7c96e7 0x2e925afc66516bd 0x1a4c5c34d8f8c66 0x36463518930970f)) (q (w 0xe626c9c2510b85 0x1842084d9593ea 0x22f40d187889b2f 0x331640f8cc48f13) (w 0x18a65bc86290bf5 0x2ff25dec0291779 0x140b34d99840e 0xe1c6c441678006))) (q (q (w 0x366e19483989b13 0x3676443845b0e79 0x367e38c845b0ee9 0x27826d0c47318e5) (w 0x132a6d1c2cf000a 0xa41834da587be 0x36a606b86009b4f 0x36ae00681f303ad)) (q (w 0x2d8a6d6cd15060d 0x11642214b6388b2 0x237c2be88f29b5f 0x36ce59a889c9b63) (w 0x36d645988771172 0x21da560c3cf1581 0x362a22ec72f08ba 0xb841814d8b88ee)))) (q (q (q (w 0x443734db78cb2 0xa341448cbf001a 0x3400887089b73 0xccc6ddc8d1000e) (w 0x36f610f82890652 0x36fe44b86051135 0x44a6e0c4990991 0xfe40234dc3819e)) (q (w 0x371e0ba81c49b8b 0xdaa6e4c29b17f1 0x2b341b54dcb819e 0xbfa6e6c1ed13ce) (w 0x373e00280cf13c2 0xc0a6e8c2a11469 0x14345614dd3821a 0x375e1618cd09bab))) (q (q (w 0x18a26ecc5bb0d0d 0x188c21d4ddb8e36 0x85c5e44ddd8b76 0xbdc1b44ddf896a) (w 0x5a26f1c26f1bc3 0x440ee4de5800a 0x379e2b28007001a 0x75a6f4c2b70231)) (q (w 0x7cc0068deb8022 0x23b430288e89bdb 0x1e1c28c88aa9bdf 0x37ce64b87809be3) (w 0x279c6fac2650731 0x1b0636086d69bef 0xd0c36bc28d0731 0xdb403081689bf3))))) (q (q (q (q (w 0x128c52e4dfb98b2 0x37f628986a894bb 0x1aca6ffc5211b05 0xe1c3544e0181e2) (w 0x381615b83669c07 0x37a2703c55d0b45 0xda2704c299053e 0x7041ce4e0b8586)) (q (w 0x383e0b183669c1b 0xc0a708c031060d 0x384e1618bc9005e 0xbc1028de90605) (w 0x385e17285fa9c2b 0x1a12311c6230d05 0x292a665c79d1996 0x132426689af07d6))) (q (q (w 0x8e47058d849c33 0x188c36286249c37 0x387617286c58806 0x100a70fc17502d1) (w 0xac6d34e218b9a 0xfcc1f8865e9b4f 0xb0c15b86269c47 0x38160b28e049c4b)) (q (w 0xc0a713c0cf06e1 0x38a61608367019e 0x38ae36282550c45 0x5a2716c10f0605) (w 0xadc3624e2f9b9e 0x38ce25f8aa89c63 0x2e362838b8d0cf5 0x161448cc9191a7d)))) (q (q (q (w 0x38de26a854e9c6b 0x38e632c88ff0cbd 0x38ee19683371bcd 0x23fc31384991629) (w 0x23fe2ce82428c4f 0x1d6c00680110e85 0x1c4271ec75b000e 0x2314008800d000e)) (q (w 0x390604189429c7f 0x762721c23318b1 0x18a2722c011000e 0x391e199832f1bce) (w 0x4400680070f45 0x7e43fb4e4990f6 0x5443bc4e4b90fa 0x3182726c1951286))) (q (q (w 0x15344bf4e4f8aae 0x340038e49002a 0x187c26789490022 0x196432f850d0336) (w 0x176c3438c810736 0xa9414d85dd0b8e 0x153631f8b1f0732 0x1962728c08104c1)) (q (w 0x100444e4e538c26 0x19cc1b04e5590ee 0x3966200879a9caf 0x16ec5c5c5c91715) (w 0x396e2a68343067a 0x1b9c72783691989 0x26dc37681d91cb6 0x46400880071c7e))))))) (q (q (q (q (q (q (w 0x16ec6f381f3001a 0xcf42b485a50b5e 0x2892727c54d0686 0x3314512c63b03f2) (w 0x1b9c4db8cbd06d2 0x30f418581db03b2 0xd0c0f98de70666 0x1a72dc54d067a)) (q (w 0xd0c19e8e5b133e 0x3272dce4f0a9a 0xd0c7278e5b133e 0x4272dc54d067a) (w 0xcf47278e5b133e 0xcf45c5854d0686 0x8224cfc54d0686 0x396e4a48b8b8b92))) (q (q (w 0x1ff43a384d70a79 0x19bc33588229cbb 0x398631d88da9cbf 0x20243fd8e5d0ff1) (w 0x40407987529cbb 0x2f7472e81971cc7 0x25242388c9d07d2 0x11c60cd842b09f2)) (q (w 0xe7423881c10a55 0x18742f185c70856 0xccc34186530caa 0x267c14d854d068a) (w 0x393c3438e5b1c9e 0x267e34e855088e3 0x206c3a4869d15d1 0x1c4bf4ae99292)))) (q (q (q (w 0x1dba727c00d0022 0x3d43fc4e5d82a6 0x1cba731ce630e8e 0x52732c1a50352) (w 0x22c47274e67801a 0x4400386e69c9f 0x1a42734c8c1001a 0x4465e4e6b8d3a)) (q (w 0x202c0fc88dc997b 0x57c0408d649cdb 0x39be11789009acb 0x31d2738c5430889) (w 0x136130825d009a 0x1c4c2b9860314f1 0xafc3774a798c96 0x39d61e88e709ce7))) (q (q (w 0x15ca73bc1f901ed 0x7622acc7030ab2 0x44a381c1070216 0x2c001833f065a) (w 0x25dc30f89c69cf3 0x39f604788769cf7 0x64a73fc08f04c1 0x127c3104e8193b2)) (q (w 0x5fc03985288c43 0x274445c4e838306 0x2040cb4e85917a 0x298e23b8a629d0f) (w 0x195a744c9490d21 0x235a745c56b0ace 0x110c22083d10802 0x28fc47b88409d1b))))) (q (q (q (q (w 0x1b3c65b838c9d1f 0x1b3e10f82a6871b 0x3a46351869f11d5 0x2cc0578221054d) (w 0x3a4e0d3875c854f 0x2d4274ac2930739 0x3a5e1d883af0776 0x17f274cc2371c15)) (q (w 0x3442644e9b8586 0x1da42d082429d3b 0x3a861e884429d3f 0x142252bc1ed14ad) (w 0x398c0c94ea38cea 0x2e061c18b809d4b 0x1b92387cb770e1d 0xc1a5bbc51f0a36))) (q (q (w 0x6c0ff4ea78212 0x1ad200dc25d04be 0x1e6a188c3190622 0x19c0bf431987fa) (w 0x3aae0b1836a9d53 0x6e35686c90035 0x2222364c30b1b21 0x1acc5bb4ead8cce)) (q (w 0x3ac61168c929d5f 0x19ea321c643071d 0x1a9a321c6430d1e 0x17344494eb382b6) (w 0x164e20085929d6b 0x122275bc1af1115 0x225275cc60116f2 0x32844454ebb9b06)))) (q (q (q (w 0xd043d34ebd899e 0x16b62d687529d7f 0x1e9a760c1bf0739 0x3b046bc828d0512) (w 0x185c19e865a9d83 0x3b1626c864c9d87 0x1a9a583c695160d 0x19a46b640fd81fa)) (q (w 0x14de29b890a9adb 0x5fa378c6f10a0d 0x19d44444ec784a6 0x3b2e06f811a9d93) (w 0xe4a766c4970a55 0x1a946ba4ecf8d46 0x3b462e488949aeb 0x1a12769c2510d0d))) (q (q (w 0x19cc4494ed58c26 0x66c4e78ea49daf 0x3a962da84f8939f 0x2fba76cc27d1af9) (w 0xbca5f7c3790d32 0x55c7594edb9cc6 0x1a5c4a48afc9d67 0x3b7640b889b1116)) (q (w 0x1fe476e863b1121 0x3f607c80fc9dbb 0x2dba76fc33d0735 0x222c3528ee19292) (w 0x23c1314ee38ff2 0x205c7648ee29dcb 0x1a9420f4ee39066 0x3b8e7718890883f)))))) (q (q (q (q (q (w 0x1c4a20ec41d0b2d 0xc442ac459783f2 0xf0c54885e88623 0x21c3584559877e) (w 0x39ac44c45e98116 0x3b9e06c82c89cd7 0x39ac2388d871129 0x252476e87f90c76)) (q (w 0x1a12735cee31116 0x39ac4484edd8c32 0x361e4a48d869cd7 0x39ae40b8ec91cd5) (w 0x19a4289815f1719 0x3b8e76c8894971b 0x2e32751c4011d45 0x2616334815f130a))) (q (q (w 0x226c28985c91d75 0x173c439888b035e 0x1bdc2724b8d9112 0xde46184ebb8d86) (w 0x171c7714c318d4a 0x222c0d788171136 0x2222771cb8d0fb2 0x3b8c439808f1286)) (q (w 0x222c0d78b8d0fb2 0x11ac6954b8d902e 0xd7406182b29a57 0x1c405942b386c2) (w 0xd865c6883286bb 0x2e3668a82e11615 0x1a0a771c6a50721 0x18ac44b4ee985ca)))) (q (q (q (w 0x3bb6082896c9dd7 0x205c33986a50ab5 0x394c1fa85469ddf 0xfd45e645478d8e) (w 0x3bc63638e531daa 0x196a779cba9112d 0x47c30f858b07ea 0x25047648d20823f)) (q (w 0x193c248860e9d93 0x25242ad44918c96 0x3bd67788ef28c1f 0x3bcc309855908e9) (w 0x213c44788910e36 0xe4c1858ef48ab3 0x3b2477183770eee 0x1f6444a889104fa))) (q (q (w 0x213c44785cd0b8a 0x224a764c6a5102e 0x25244458ec91dde 0x3bbe2678ca09dc7) (w 0x3b247718559102d 0x20cc44586a51292 0x20cc44581af06c2 0x1566047894286c3)) (q (w 0x8046aa4ec990e6 0x9840fa8d549dc7 0x3bd61958d6e9de7 0x1e9a75bceb71065) (w 0xd84194832f189e 0x3bde1b0839b1cd6 0x3be633286671149 0x23ba77dc6631151))))) (q (q (q (q (w 0xad277ec62f0c6a 0x940a342b58da6 0x3bfe0408b108da7 0x1b7a780c2331bd1) (w 0x3b46bf4f03847a 0x3c1e393880a9e0b 0x600086bd02c1 0x5861d183a70975)) (q (w 0x30e0e980c30569 0x74e18982830725 0x201a141c6c10711 0x199c77d42b59b06) (w 0x199433188e28627 0x1af66c188e08713 0x51a360c3d11209 0x104c1e44efb807e))) (q (q (w 0x3c2e31e8b7a9e13 0x2cc62678b310cb5 0x3c360fa805104c5 0x3c3e478866d1159) (w 0x3c461048cb9032d 0x1cda789c3f90089 0x28e651c872908b2 0x154c0cb84af0885)) (q (w 0xc4e1898f0e9e2b 0x3c3e3c38ad71155 0x203278bcca51109 0x1a5445b4f198cca) (w 0x3c7629788a69e37 0x3c7e31e86391005 0x154c289845b10e9 0xfd427a4f218a9e)))) (q (q (q (w 0x3c8e32d8659093a 0x1d1a792c00f0485 0x1d2a615ca171856 0x22a250bca171486) (w 0x3d46524a4395d6 0x7cc0068e449e4f 0x3ca62b486829c8b 0x3cae30f833f0cb5)) (q (w 0x11d2796c48f0a45 0xd1c0a34f2f8c26 0x12b42834f31807e 0x440068168895b) (w 0x19b433888e29e67 0x3cd43b586ec9e6b 0x2f541e44f378cda 0x22c6b94bd5979a))) (q (q (w 0x317c23e848d082a 0x153c1f385070a12 0x19b40a985150aa2 0x2dee18b8b7a88fb) (w 0x64a498c3171261 0x12da256c54f095a 0x13f62a7819309fa 0x22d26b9c9dd1199)) (q (w 0x117c5064f398ce2 0x21fc33588829e77 0x32f64668cbc9e7b 0x154a79fcb11100d) (w 0x19c443f4f419472 0x1f0c45a4f4390ea 0x1cec18b871e9e8b 0x3d1e1c8838f04f6)))))))) (q (q (q (q (q (q (q (w 0x2ffa7a4c4511239 0x75c1804bff811e 0x3d36003800d1e97 0x3d3e41880850e45) (w 0x36327a8c0ed1949 0x144c4534f538a26 0x144c3964f5591da 0x23c62f4f578e7a)) (q (w 0x129e25380ca9eb3 0xe1e3c1838711d9 0x229a7adc05b02d1 0xdc27aec78302a6) (w 0x148a7afc1191c8a 0x11f44744f61913e 0x219445387bd118e 0x317c4554f638f06))) (q (q (w 0x27827b2c08f0f0e 0x1a9441946d38da6 0x31941834f679116 0x57c33a84ac98cb) (w 0x15de1e885769ed3 0x31927b5c08f1acd 0x3196047819701da 0x22b27b6c6350f09)) (q (w 0x2044a14f6f8cd2 0x3dce49e86909ee3 0x221a549ca930ef1 0x14547b44f759afa) (w 0x3de618583069eef 0x3dee130839303ea 0x1e1a7bec5591139 0x20d27bfc76d0c62)))) (q (q (q (w 0x3e064078cb91286 0x28327c1c21104b9 0x56479d4a0d82b2 0x134426984ad0aa2) (w 0xd7614e835c9e77 0x14442a884150a11 0x229433588a8882b 0x11f43bb45099e6a)) (q (w 0x213444687a51112 0x37a459547a5912e 0x3e1603881849e6b 0x37927c3c3130d21) (w 0x37a41b54de58006 0x3e2e57981849f13 0x1cf439c8aab0e75 0x1c0088e669f1b))) (q (q (w 0xc002816e9ccf 0xd76234835c9f1f 0x602234c15f0fdd 0x3940c04f9180e6) (w 0x3e5613d8e6e9f27 0x3d2a7a6c1191e99 0x86c1834f4b83b6 0x3dbe33a8f6e9f2f)) (q (w 0x22ac47985131ed1 0x6bc35284fc9f33 0x286e50d88e49f37 0x3c361838f0d0d61) (w 0x39fa175c2eb1cfd 0xcd460b4f9d83f2 0x1aee35d8102982f 0x3e7e19582bb1ba5))))) (q (q (q (q (w 0x24c27d0c5591109 0x18bc5bd49318d3e 0x3e8e5d9836a96f7 0x25fa755c2c11d55) (w 0x2ba7d2c16502c6 0x24dc1af4fa780ce 0x3ea633a889c926f 0x22ca712ce250cb5)) (q (w 0x1f0c4024fab924a 0x3bf477588989f5b 0x324e64983069dd7 0x196a77ec5a70cf1) (w 0x237a7d7c33f0c2e 0x19944704fb18a26 0x19c44734fb391da 0x193a77ccef9115a))) (q (q (w 0x3ed6352831709aa 0x3ede24e84a50285 0x1fea54fca9f11c1 0x18f43604bd997b2) (w 0x3ee615f836a8d83 0x3eee00780130dcd 0x3ef64768667114d 0x3efe3fb83171109)) (q (w 0x1fe24c7c98f1135 0x3f0678f88910c76 0x1bfa7e1c5151b05 0x3f1600680070022) (w 0x278c448863511b5 0x3db67b6877693c7 0x3400380110df9 0x3f260d987749f8f)))) (q (q (q (w 0x216a7e5c50f0dc9 0x3644af485b8436 0x22727e6c5f90bf6 0x16147294f459e8a) (w 0x3e5e7cb81489f9f 0x2dd27e8c6711069 0x26c43484b758346 0x3cee79d854e9fa7)) (q (w 0x20d27eac6170cb1 0x10543724fd78cda 0x22c0c6818f0d66 0xf3c23d418d810e) (w 0x143c28884050bce 0x19b423b85070a16 0x12dc56084b8879f 0x68c3b844058c72))) (q (q (w 0x179e1178b4a88f7 0x14545614ac1855e 0x35fc0c585069697 0x5943cc418b88ee) (w 0x3f6e29586869fb3 0x200a7eec24d1c89 0x20227efc6370c66 0x282a730cfdf1cc2)) (q (w 0x1dba7f0c08f03f2 0x19cc71f4fe38346 0x19cc4714fe5998a 0x46272fce5f104e) (w 0x3f9e4d086c50542 0x3fa644b866b1125 0x239a7f5ce5f0d21 0x2d2c3b64fed8cd6)))))) (q (q (q (q (q (w 0x238423888e49fdf 0x10042c04ff191ce 0x4640088eb89fe7 0x23c0d18e4c9feb) (w 0x251c3484ff78ef2 0x20647fb88749ff3 0x22ac31887fa9fef 0x20a433988e49ff7)) (q (w 0x68c0d687189ffb 0x40060f684029fff 0x400e47286711155 0x228a802c79f0e69) (w 0xe72803c8d70ce2 0x19a441150098386 0x403662f8ff6a017 0x1c82807c1511591))) (q (q (w 0x2a421b5011835a 0x199441544378156 0x1a5c47650138ce6 0x8bc47050158d42) (w 0x250c4155017904a 0x203431888f2a033 0x1e7e0a8879ea037 0x3d360f980111e99)) (q (w 0x2f8e0868be31ba5 0x40760f481ed0551 0x20525f8c1c317e1 0x31fc412501f811e) (w 0x1ddc6ff887298ff 0x37fe08688951136 0x2062810c63311ad 0x25ca811c76f18be)))) (q (q (q (w 0x3dbe34889739ede 0x33ba812c1a31595 0x33be2a88ff71c9a 0x23c2806d00d0edd) (w 0x209a813c66f0cd2 0x198e813882b0cc6 0x271451c8c9d19dd 0x1dec807872e99df)) (q (w 0x1fbc3188828a01f 0x40a6333872ca04f 0x1cba815c6671145 0x40a439e502d9592) (w 0x3ab6756889aa053 0x6540a68c2106d9 0x67e0cf877a9843 0x75a817c62f1109))) (q (q (w 0xc0c1808aa3020a 0x1c840a887189547 0x652659ccb304fe 0x2a3440b5031993a) (w 0x2ebe5d7880c951b 0x40ce7b48e5d0959 0x40d6453852f0e59 0x1a1281bc131060d)) (q (w 0x6e442050399e46 0x19d4413503b8ec2 0x6a43a5503d8cda 0x242c3a4503f835e) (w 0x19bc45450418eaa 0x1d22821d03d1032 0x41163a887550ab2 0x411e3aa86750e91))))) (q (q (q (q (w 0x4126403863111d5 0x3e6e44a8f9b114d 0x412e3a3863b0eb9 0x41363aa866d0ec5) (w 0x413e3fd86750fdd 0x13f626b80f509f9 0x18d447489390e71 0x3a1c395505189ae)) (q (w 0x123e2478f60a0a7 0x38f2663c011198d 0x6b40d487170532 0x1dfc7bb88a29ec3) (w 0x409440c4f779042 0x410682084fd0ef2 0x1d5482385152065 0x40ce82080f50e7e))) (q (q (w 0x41060d481a30e7d 0xe6c1cc82a50389 0x3f1e4648fc6a0ab 0x1d2282bccb10325) (w 0x3dae39f87511ed6 0x2a364398a8d185d 0x225282cc08f03ed 0x1a4282dc87317d6)) (q (w 0x138c442505d9dd6 0x19c462d505f8ea2 0x1d94793889898b7 0x331e4508cc6a0c3) (w 0x1564831c4e31051 0x4116675905f208a 0x116c39d84e30e2d 0x41962a7855120be)))) (q (q (q (w 0xda2833c32d0fc5 0x41ae6f490699c8a 0x3e644d1506d9342 0x23ca4d1c4ab0c5e) (w 0x40327ccc76709c6 0x418c3a4500da03e 0x41be64e8196a0c7 0x221a838c5210f0d)) (q (w 0x3672839c7750a42 0x41d62a9854f0a26 0x153c7ab852f1ea9 0x41942898f989eab) (w 0xa641528fc6a0ef 0x41c683888f2a0f3 0x1e9a83ad07720e9 0x70467050778c5e))) (q (q (w 0x7041cf507b853e 0x246283fc29f20fb 0x7a410b82231792 0x2e341835081865e) (w 0x42166c188a6a107 0x243a843c0370245 0x153c2a8905f08b2 0x6b40d48716a113)) (q (w 0x4236197896ea117 0x228a817d02f10e5 0x1d72847c8890c72 0x214396509189ae) (w 0x1cb453e909390ea 0x2aac65e5095914e 0x42666c18840a12f 0x5fc0c284a501d1))))))) (q (q (q (q (q (q (w 0x42764ef8834a137 0x46284fc4fd1069 0x428667e8b2b167a 0x21c04581571d5d) (w 0x320408c4eaf88c2 0x70414c8396a147 0x402e809900aa14b 0x3d40d48ca5110d)) (q (w 0x42a67938874a14f 0x3d5a5adc1a916b6 0x229c5ca81c10a5e 0x171c2a7851313de) (w 0x268e0d489a316b6 0x2d6e41589df1159 0x268e07a81a91346 0x42ae40a89df10e9))) (q (q (w 0x154a856c1c117c1 0x229c0c981971d5e 0x1ea4428889f0b8e 0x329485585131032) (w 0xe62757c1a901ea 0x3c747ab50af853e 0x268a78ec6770a26 0x26da858c4d70cee)) (q (w 0x3c9c44150b38232 0x2ec47bb4f278352 0x6a4199854d1e82 0x3dde26b89a30c72) (w 0x3ddc817d061205d 0x18bc25581a9023a 0x1b1c1fa8d389eef 0x2ec47b650619ca6)))) (q (q (q (w 0x4184454905115ae 0x12ac0d483330a9a 0x3db64a0863501ea 0x135c25589a31eee) (w 0x3d40d48b5a9347 0x31042c384f496b7 0x100a27ace530d8e 0x171c4a086130b96)) (q (w 0x79c5ad8f7713c6 0x268e25590b11346 0x3c9c5adc3330969 0x40bc4d1863504b6) (w 0x18bc25581a9023a 0x2d6c52188f09e4f 0x18d426b81a904b6 0x12ac4a04a439346))) (q (q (w 0x12ac7938f6d1486 0x4540678b969487 0xb0c70983031e4f 0x290c19789e31edb) (w 0x268e255811d1346 0x415a521cca52155 0x3d045d88f77994a 0x153c75788aca05f)) (q (w 0x268c26b81a909fa 0x54424784b69d5f 0x2144453841b08c2 0x64c2a785531032) (w 0x3abc33b854d09fa 0x3d426b81a90666 0x19cc412448f9346 0x32147f2454d91c2))))) (q (q (q (q (w 0x329443a50518b8a 0x42a627e90a8a0af 0xb62858c1a91346 0x2d4c230841b0926) (w 0x228c2a0854f0afa 0x22ac428889f114e 0x19dc27e90b10b8e 0x135c0d485e51d5e)) (q (w 0x377216cc48f1346 0x35fc441448f83da 0x135c0d48ca510ea 0x12da16cc2d901ea) (w 0x5c420d84611e5a 0x154c428889f114e 0x171c27e90330a9e 0x474757867705b2))) (q (q (w 0x268c07a84d70352 0x12d467e8dd685b3 0x12de0148a7a8837 0x37761b5814d16cd) (w 0x6a485387b120ad 0x376a757c0f509ae 0x3abc2e58f2d9b9a 0xb6412d82c316b6)) (q (w 0xe6c0e08f1c96b7 0x153c45689ef0b8e 0x6a41998eaf09fa 0x23c278ec9a309ae) (w 0x23a21c4c3891fda 0x228a7f6c8a709e6 0x22a4455860516a6 0x171c7f684fd115a)))) (q (q (q (w 0x6a45ad8f1d1d5e 0x18164d180f509ae 0x6a41618afb06d5 0x3abe7048b2a96b7) (w 0x34741cd817520a9 0xdac72283291b9a 0x11c42478de906d2 0x6a48544f1d9342)) (q (w 0x37a42df8d929fdb 0x14341b6836b0d0e 0x172c0c9854f029a 0x26845ad8f1d1fda) (w 0x47412d82d90c0a 0x268c07a84d70352 0x404c80588e685b3 0x208433988d68c0b))) (q (q (w 0xa8427e903496b7 0xb641978399053e 0xb660d484d71346 0x31ca4d1cc850f4d) (w 0x3fb618384cd0066 0x42223f6c7ed1295 0x127c591500b8a1a 0x252a809c951077e)) (q (w 0x3bda819c08104fe 0xa7c0e24ef78382 0x41561cd8399206b 0x3b264448ec9102d) (w 0x196482bc4eb0b15 0x33ea853c333169a 0x34fc2678f410382 0x429c6a48d570b16)))))) (q (q (q (q (q (w 0x96c1998b2b0736 0x9541cc50a98b8a 0x360a858c23b0b46 0x1f2c7e390b58a26) (w 0x76c8588cc71c92 0x61a858c25b1656 0xe6285bc39904a6 0x42dc0e250b98532)) (q (w 0x4641cd90b90a52 0x132c27b83bd0782 0x3e3c08883070066 0x1f2c6148cc4a173) (w 0x27bc8444c29998e 0x14a461490b72177 0x42c420583fd1a6a 0x17dc07490b903b6))) (q (q (w 0x171412d8b2b0576 0x120c24390a91d2e 0xe54552817e8817 0x3b485d806d04b2) (w 0x42c612d8a6d03ba 0x133c7a081c11d05 0x44418480330996 0x16842cd90b11f1e)) (q (w 0x3a42e28cd11c8e 0x1eec4604e838652 0x42c608c8fc71b76 0x6240a681c12061) (w 0x10c45a05031830e 0x1b411d90310a52 0x95c20785a28477 0x40c25a0c24f00ee)))) (q (q (q (w 0x42c411d8b412016 0x3a485d8e830bee 0x120c205830b0652 0x42a42e2811d090e) (w 0x8ee0d482d91d92 0x418c205c53719d5 0x42ec0e08f411683 0x3a0e7f680ed0736)) (q (w 0xa6405880712175 0x13dc1e1846f1e82 0x13241ec8ab9099e 0xbe46398c71099a) (w 0x404c2fc85fd1bce 0x3a5c11d8e830652 0x3b2408e85c52152 0x428211dc1a905b2))) (q (q (w 0x174419989e9190a 0x38fc2008c289573 0xaec6428cc71c92 0x1f0a614c25b1656) (w 0x38fc6dd88c10c5a 0x3a0e08c8cc71c92 0x3d5c4568ceb1e41 0x704790d06520ea)) (q (w 0x2da2805c29b073a 0x40347fb901382be 0x40364b981a913de 0x1f2c66285132025) (w 0x192809c973198e 0x40644565031884a 0x3b1e1ca8ec6a033 0x3344194900b1d05))))) (q (q (q (q (w 0x40342e8871b1852 0x8ec55c811d08e6 0x2c8a614c25b0352 0x1c6c5a883bf1882) (w 0x8ec55c8e971852 0x6a416c8ec904b6 0x6a40768a428477 0x415483f8f209573)) (q (w 0x3d0467e86009853 0x2ccc4ca84cf097e 0x2d32741c32f03ce 0x8aa790cd491706) (w 0x133c7a082a10b0a 0x355c1ef8043098a 0x44474182fd1e42 0x352432c4e83865e))) (q (q (w 0xc1c7f6821d2017 0x415483d8e830606 0x41f482a4e83865e 0xcbc614500d853e) (w 0x474764823b1d06 0x277a11dc2d90352 0x2b041814c298352 0x172c4498c2901da)) (q (w 0x2b064b98889102e 0x3a0e415815f1159 0x133c7aa90a519f5 0x3c846ab8d391a7e) (w 0x171c59582bb0232 0x1cea764c9e904b6 0x138c48788e52066 0x6a408e8f5520c6)))) (q (q (q (w 0x331c6148cc49e43 0x418c8128ce8a0ab 0x4294812c9ef0a9e 0x2cac15d8f2120aa) (w 0x6a408e825b0b8e 0x2b04764823b0b96 0x3b40d4823b05b2 0x243c583873a9d93)) (q (w 0x4747cc84e319d6 0x171c85390b8a0ab 0x294c63d8d4901d2 0xb1415d830713c2) (w 0x96c5608ec90606 0x2b0611d82d9023a 0x4092764c71b19a1 0x313a812c1a9023a))) (q (q (w 0xbe476450758382 0x8ec2e58ac10666 0x226c26c8aea9d93 0x2bae0d4811d1112) (w 0x3d5283fc5c70475 0x18b441450a1a0aa 0x1c6c69950a99042 0x42de83a8cfa9a67)) (q (w 0x464809847313b9 0x2aec1fb84caa027 0x310c2654abb808e 0x26bc224846708ca) (w 0x24c03480b09887 0x13da4d6c9ad1576 0x25c26589fb07ee 0x310c4d683db18f6)))))))))) (q (q (q (q (q (q (q (w 0xbdc80981ef0532 0x1c6c7908d33058a 0x172c7648aeb20fe 0xca411d82d9023a) (w 0x2fe24d6cac10666 0x133c69f89fb8446 0x1c82560c5c71eaa 0x64c040872d02be)) (q (w 0x171c8504aeb832e 0x403411d81a91582 0x8ee08e89ad065e 0x376a4d6c2170731) (w 0xca47234ac183d2 0x34ce6ef83989887 0xb0c6edcb431886 0xb0c07685b09c8f))) (q (q (w 0xccc38d8dd68b63 0x391c2d882c30606 0x3b265c18aa88b63 0x6a412d85b10475) (w 0x7b41548d9a8477 0x3d5612d8b2a9e43 0x70482950138666 0x226c40b8d6d0eee)) (q (w 0x414c2ee90a6a0a7 0xb845fc8b950cb2 0x404c15780d1059e 0x8ec16c81a90666) (w 0x6a4837501381da 0x1f2c84b8dbaa0a7 0x41bc83a8f76a0df 0x18b446d507f8352)))) (q (q (q (w 0x42dc83750978c56 0x42de6528872a143 0x414a85ccca510f5 0x2047c6505381da) (w 0x3e3607681a9032e 0x41fa85dc23b2026 0x404c85d85c701da 0x41fe7aa83290476)) (q (w 0x326a85dc63311dd 0x243c48488ef0c66 0x42848318f9909c6 0x3d54194907f1f1a) (w 0x404c11d81a9023a 0xa942e390529eab 0x8ec06882cf1b36 0x3c840e090249f1b))) (q (q (w 0xbe4167839b1f1a 0x3b48098f5501a2 0x2462790c23b04b6 0x1ce27aac3331b6e) (w 0x2fe27c6c88308b6 0x3d545c685dd8bba 0xccc4f48303060e 0x226455588969eab)) (q (w 0x171c63950139136 0x2ff4184800501b2 0x29266358a48a04b 0x40944f0800519e9) (w 0x3c847aa825b2026 0x1e1a67ac2d90476 0x409641488f31ada 0x2044128943114d))))) (q (q (q (q (w 0x153c2a98f5708c6 0x133c67d907520a7 0x36483790130992 0x3d545fe83090572) (w 0x6a416c823b1e42 0x36fc5a942b999ea 0x226426c88951122 0x23b455588e89b7f)) (q (w 0x220c5558886a0ff 0xcc5248dbea143 0x96c15c89e1000a 0xb6411d8f211eaa) (w 0x1a4215cccf5023a 0x8bc4734a49a12e 0x23c6d74cf59056 0x36fe5f588849b5f))) (q (q (w 0x2b7c5fe803318f9 0x65a790c4c90996 0x2bc44394f558352 0x31f456f8fed0e56) (w 0x96c64e8f5501da 0x47480682d90352 0x7a41978d55040a 0x2bc62e3823b0572)) (q (w 0x6a408e900d20a5 0x2bc615c832f15e2 0x3b463e8adf0991 0x34fc39d8081032e) (w 0x3554102821d1ab2 0x133c19781e904b6 0x2bc4271832f201a 0x8ec0d4811d0572)))) (q (q (q (w 0x27a46e48f348573 0x425c7c34af18666 0x2bc40d480ed1e2e 0x13dc6334d5984b6) (w 0xf041e380030066 0x37a40f987a713c2 0x2cac6428307056e 0x41d439d4f3595e2)) (q (w 0x154c2a7845b20e2 0x41d48394f55910a 0x5340ca808f193a 0x11442f1825106da) (w 0xa6c7aa85410a9e 0xca4809906f19da 0x6a408e8d591e6a 0x96c15c8af105b2))) (q (q (w 0x42ec46e4d598476 0x171c6ac4f35a12e 0x373615b8dcc9ab3 0x36aa7aace090731) (w 0x36ae7aa8301134a 0x3922809d0a11109 0x2fac7245053994a 0x41fc475506f9f8e)) (q (w 0x3d52809d01317d6 0x3d5612d8b2b2172 0x6a47aa82f91bb9 0xae40d48f4101da) (w 0x420c5954ddd9ab2 0x6a4809833313d2 0x377412d8d590476 0xefc1fa8c069bbb)))))) (q (q (q (q (q (w 0x2cac15b89190b16 0x3cd43484c078666 0x172c1c48c071eab 0xe24348501384b6) (w 0x35648098ddca0e3 0x38d26acc2b90476 0x23aa6eec32f03d2 0x3d0271ac8e90c56)) (q (w 0x18cc46c5013a15e 0x220a83fc8e920e7 0x2fe2841c87d0c66 0x6a48095081a102) (w 0x404e6ac8dd1065e 0x404c79a85cb20e1 0x8ec15c8d592102 0x3e645568cea9ab3))) (q (q (w 0x47412d8af11e6a 0x404e6ac82b90476 0x116465280ed16c1 0x2f725b0d05f011e) (w 0x144c33c50718932 0x3cd44e850a18b4e 0x3e667cc89d191de 0x47412d9013180e)) (q (w 0x356427182b90476 0x404c8408f98a027 0x8ec15c8d5909c6 0x11c478b423b823a) (w 0x356664290528573 0x57c2dd8bc716d1 0x208437388a3001a 0x11cc2b586910c5a)))) (q (q (q (w 0x43c17c86010bf6 0xae485b81111ab2 0x171c67e870101da 0x2f1e76b88168573) (w 0xae62e2893d0571 0xa6c2f189551a25 0x36ec6768d598b76 0x11c4468889910de)) (q (w 0xc2c537843a9daf 0x171434790511fca 0x3c5e238860e94df 0x3e6608c800714d9) (w 0x26bc67e87011ab2 0x2684676c47119da 0xae476b8a6f1e2e 0xae667e870104b6))) (q (q (w 0xae2537c0ed1eed 0x5d46f242b99ba2 0x26642dd86871ab3 0x2b7c02f81d90486) (w 0x2aa41b4836b075e 0x96c67e82b90586 0x1c6f542b98b8a 0x3d526f5c00d03e6)) (q (w 0x17142388f179cbe 0x6a416c823b0572 0x3c766e88f1ca027 0x47412d82b92026) (w 0xae611d82d90352 0x1c046428b1f1b75 0x3b5a58fc47119fa 0x1c0458f832f1ea2))))) (q (q (q (q (w 0x11c42e38cfd20be 0x84c5ed82d4963f 0x1b0c1da87050e16 0x155c2cc85950832) (w 0x2c7c47789091e6a 0x19dc12d8a1b1ffa 0x21b426c84cf0ba6 0x11c42e288e5119e)) (q (w 0x417c5ff836a8427 0x84c78e85c70586 0xae426e84e109c6 0x6a408e825b08e2) (w 0x17e2109c23b05b2 0x3b481742b99706 0x1c2e3f284028e0b 0xae630982b90d8d))) (q (q (w 0x24943bf8ad71145 0x2bac5d887e59e1e 0x172c38d893d0572 0x183a58fc0ed0e0a) (w 0x2d4c373460f978e 0x2f6e0068dbb1f8e 0x2bac5ed90750fc9 0x15ac3078111127a)) (q (w 0x18042fd8adf0c06 0xbe455c85cb0e36 0x2c7c1948333065e 0xb640d4825b01da) (w 0x1502307c23b0426 0x39248518fc708b2 0x19d443a47e58606 0x3d944424ab9902a)))) (q (q (q (w 0x2ffe357882497b7 0x352461189ad0fc9 0x96c2e8905b1fda 0x8ec10982d90352) (w 0x183c18182bb060e 0x13341f584f68fcb 0x13d48304ed78992 0x24f438d86911282)) (q (w 0x184c68a44f58b96 0xef42088a4c9e1f 0xf6c63384f7122a 0x26b44f049158006) (w 0x26bc23c8f0f122a 0x1f942e5871b09ea 0x84c08e825b060e 0x226227ac60f0476))) (q (q (w 0x1f9644888950f76 0x3e642da90751fb5 0x319c27b83bd0782 0x29b400180331e82) (w 0x96c2e889af0612 0x42c46a48c2298cf 0x183c08e848318ce 0x96c2e8832f0652)) (q (w 0xc2c19987e50476 0x6a416c821309ea 0x16d454484f698cf 0x13242668f9907d6) (w 0x17443f28c6713ba 0x84c16c811d04b6 0xca4185860f0476 0xfae27a832f0666))))))) (q (w 0x29b23f2cbc70ab5 0x24564d78309122a 0x35240d48af30d09 0x1f9423c8ed7122a) (w 0xccc1f585cb0e36 0x47412d860f09ea 0x1f5c23b05b2 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,16949685320931284596141119062757670946),(16,70427603630808318149271692),(30,65289410570967669760229511),(38,136123914136696357036982884273683326713862),(39,817072465930964022916178083910),(82,232759628936833159349678514190),(97,282270278373146871828672757766),(101,116560246309013),(123,4464643538426188316697),(126,14351864157160289263626),(139,117659959230615),(140,1026919683100868776),(143,76473745650139080577949864),(176,531476438915244054),(179,102265051635847),(181,12483526811),(182,105558351282222),(188,121508115734677),(197,302092129671348974720958259233),(198,95792116369272006887319331236736997121464944734388239),(200,3210089270789955305489),(207,85768349687825),(230,80273610948643),(231,2089335797133173826439968242941962),(233,4722659247084745785361),(235,873790146729820294),(236,873792345753075846),(237,873796743799586950),(238,124804368777350),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(251,47830903496718),(254,10846928735012546469894),(255,10847144912192706764806),(260,11677712430),(261,100066833784966),(262,100067236438150),(265,596745436358434543421679329305),(275,128106058088617),(285,623980117222712909469460062233),(289,1053937981860438154),(290,1053944578930204810),(291,1053944579064422538),(321,2515266397298923014271456770277404),(339,4868293345967603203088656224075916),(341,1080969475564880016),(342,355810761995796497),(345,20273039378020927273554197639621591080),(346,72542264228620327451017248),(348,9335174031210079256727),(356,837769598330101906),(357,1089973376620331187),(358,1089971177462849682),(359,1089973376486105234),(360,1089973376620322962),(362,7545363418564829420328417107804242),(364,477900168243207539112190271513),(373,4390680905253208326191),(392,1349355716731938515893365635073846723798679586),(393,16913416315),(396,111606604980283),(401,1427417854162601737376701989169079187713523746),(430,72845418363038630533013646),(432,117660630597718),(451,9298239962829606625341),(452,138554707361915),(454,76171181365643983679062064),(464,80273610948675),(474,14794739153262386675778),(487,10505725098024339336615936311408534032746813669382),(490,247614002861602096447494873094),(494,117661570236615),(495,113263121064070),(496,117661167575174),(501,40379215337589332105057176539183308825),(511,2028466291749516073564784185065478),(513,1139544862251368620),(514,140212952428145792825306702194147428745222),(515,62871706699349633019265160),(517,74959009063203512617533462),(519,113263389532298),(520,128656552321162),(522,316949525873647335261576888346),(523,549497984988717133),(525,623996742166850855707648311464),(526,7383104141735320859473370535002154),(527,53330676514872),(539,71334740848004539675189385),(541,139104597450925),(558,927820695659610193),(564,837769592356388891),(568,139104932995265),(570,1099011914909532372),(572,1139544311555875029),(573,864776896872185889),(574,174243681544441050604823563028229368578077),(575,12470512451469814947858),(576,12470512453668838203410),(580,117661972979858),(581,133055135768722),(583,1139547061408899245),(584,7545373322689643506665528953864244),(595,134702188167317),(596,9335146994218279608473),(598,2596450515956918974974137769132058),(602,8965959894120512471208),(603,8965959893569615552647),(611,68916704763853643288092819),(620,136353804386393),(632,9187505488733100589209),(633,4243174525351855054870),(636,139104933011692),(638,316948316947827720633073270809),(644,16242262139),(657,2515266406971510306941989988876316),(662,16913244316),(663,4169401061505165950993),(665,35667112144808293027143702),(666,549504033309335631),(667,436899195593687062),(670,517963990832963609),(672,4464548966684519170080),(675,9335174031211018780849),(678,1080992565912625264),(684,409871000759820320),(685,1117010363922989150),(686,1982691),(688,436899197540114461),(689,37178785752499914044407826),(699,35667149065317487917588527),(704,62127709175825),(708,136355549880520),(709,131957033337000),(710,74962293209714411527602344),(713,4501492001575336108111),(715,4464575972337149952047),(724,129205167038618),(726,7895891064023134167054),(728,623995229164658733470718869536),(734,1085495067303846033),(736,1135039063399416012),(737,1080994218401956012),(750,1121528814004347063),(752,130307833077937),(755,4501487489176998133807),(756,14942159963120948363279),(770,138554170097787),(772,133055337078985),(774,1427417854162581457445396562946634865632149570),(776,409875398806396960),(784,1135043461982863577),(785,1139547061408858292),(786,1117027414004367540),(787,9298262528113656627335),(788,9298276039463032750258),(801,316950433453568352311151394848),(803,316950433490470847659435851833),(804,972895730301067417),(817,138554706968699),(828,4612235521361185701980),(832,1121523865061171369),(851,14351864145614343323654),(852,563012083009683516),(853,14499438098204019736582),(854,14315123789751604543522),(855,131949650640955),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,3318025),(860,3186967),(861,118477903405421912725274630),(862,72544182730539139542409248),(863,14499591230488700059682),(864,3800470679781707800623),(865,14499591248083033849922),(866,76473708765688922161709228),(867,1139547611231617208),(868,833228057832972320),(870,3350823),(871,8855301948225745174700),(872,9298028306845622304814),(873,534845713979210185906270158996),(875,106115221545129),(876,80273610948709),(877,601703845423247139973876596883),(878,8965991420965225054342),(879,102815746990219),(880,3318091),(881,14942313105852063088706),(882,15052993570294320398402),(883,80273610948710),(884,4169256924873861890073),(885,1089989871509561545),(886,1089951383434608754),(887,1139544311555596466),(888,1360500642486940681195683245894506461473751058),(893,118761685434439),(894,1080944184179867760),(895,702641815480746012),(896,1139544311555612853),(897,7932973744041330139274),(898,2676369848565416012383130787411303806401896480),(900,1116972981198831736),(901,1139544862251368625),(903,112736502093620529255030818),(904,1053922586415644778),(905,544971292731129894),(906,125903880405126),(909,1917155),(910,1026942225639629000),(915,47832447057946),(929,684627416971264024),(930,1094477525197996179),(948,1859759),(949,129205166907531),(953,508960089509019662),(964,138548935098401),(965,1026942225236975816),(966,4722659247085215547417),(968,819735405792378934),(970,837749804301860922),(972,864771402066083904),(973,50583642390587),(974,136355885244595),(975,436892598523895825),(977,927821796849270862),(978,4908873009573348153707145768329248),(979,963869287847886934),(981,80273610948698),(983,869293694867210286),(984,563003285842886688),(985,48384350666807),(987,4243165518152532975642),(989,4464621029226963206169),(991,3948067152569081397327),(993,576525630670856271),(995,576529479498522718),(997,1135006073687965820),(998,70376932425807),(999,1139547611030290645),(1000,139104530170037),(1007,9335174027911947329752),(1008,139104530301109),(1009,1139547609419415733),(1014,7121271933611154989070),(1068,837771247530205330),(1069,11678310537),(1146,783705507583754289),(1147,864786795631353905),(1148,508960089509019718),(1149,64878166204451),(1150,1026942225639678146),(1151,1067448780742549642),(1152,26391433527313),(1153,4722659247634904252433),(1154,4353895526037841174575),(1155,136347026006112),(1156,136349643227225),(1157,423388396711575574),(1158,9150422796067836272662),(1159,1117024659184681049),(1160,12550815771),(1161,102261024579611),(1162,41210814485557944149826619194150682774),(1163,8412692696941886718105),(1164,623997044361371742119478616244),(1165,576514084523606048),(1166,53332220182593),(1167,576525629798441019),(1168,1080943082252017745),(1169,6752310067380087865478),(1170,576527830633734238),(1171,68725584314397),(1172,752166015937077346),(1173,8412670175645416308881),(1174,463901001410535466),(1175,94011465785382),(1176,4464621008333423632416),(1177,1080949679992873053),(1178,38690090871222505516490808),(1179,55617339760076063580045335),(1180,4169401061505165893649),(1181,8412683683694915035271),(1182,15704998011),(1183,14362288247),(1184,16644751479),(1185,50031738748942),(1186,136353804632183),(1187,16644489335),(1188,95),(1189,481917598943272974),(1190,12886081569),(1191,8965991420966902775942),(1192,1135043461982617785),(1193,508942495175229478),(1194,118211527385238),(1195,4464643552723060965414),(1196,38690090871220856651710520),(1197,423368603690278926),(1198,118211795427475),(1199,837771247731761298),(1200,139104596893867),(1201,4722929468561154310176),(1202,725165861937872960),(1203,1121523864993988761),(1204,1139547611231568050),(1205,9334921798841869369497),(1206,963850593868234838),(1207,1085473625417785504),(1208,105563317870616),(1209,16912957563),(1210,105565599572026),(1211,16913006721),(1212,12885958746),(1213,707150362641645626),(1214,1134987379708313724),(1215,80273610948704),(1216,1121529362552316105),(1217,1139531664957218976),(1218,601677549331045401008961716283),(1219,16980418780),(1220,1117005969500332110),(1221,106114617548960),(1222,9150548936445525671993),(1223,1135024766056366199),(1224,1117010367546597430),(1225,1121530462063755417),(1226,9187573042176412975271),(1227,136353804116064),(1228,132504104575136),(1229,14315123807345938333762),(1230,7121285487298574753916),(1231,4464548966684787605536),(1232,2072805),(1233,72845676707540850697371734),(1234,869297544769192109),(1235,133606032556210),(1236,16309330098),(1237,102816283844747),(1238,106115221495975),(1239,14430003350),(1240,1116998272918937664),(1241,136351656632416),(1242,132504104665263),(1243,1139547611231699122),(1244,136352327803005),(1245,70376663900251),(1246,9298028305192797995054),(1247,1139547611231748312),(1248,136352327802993),(1249,16913465473),(1250,16644964481),(1251,16644571265),(1252,136351656714294),(1253,9039931532844889342146),(1254,13825851438),(1255,963870386621186074),(1256,9150675002046895030366),(1257,783706608773414958),(1258,1053905541636317280),(1259,1080959577744744497),(1260,10469769243),(1261,16644055142),(1263,50031738748950),(1264,95668787273862),(1265,16242098295),(1266,102265051201563),(1267,102816619602090),(1268,16711983288),(1269,842274297670213779),(1270,4612231016109069262889),(1271,16912711773),(1272,562985691307573277),(1273,4612167936026263920666),(1274,1116994424628682904),(1275,97866870423610),(1276,6494024117452704669832),(1277,1121524413273399465),(1278,100061598310439),(1279,36876591452328370553446455),(1280,6604483882421530288226),(1281,65289669010057027776749704),(1282,97309933518862),(1283,102816753819802),(1284,38690238463185095320100893),(1285,481917598876090382),(1286,16617195854582279560451134473835200518),(1287,139104597213340),(1288,97309933486094),(1289,100615380688935),(1290,1053944579265749130),(1291,1116998270905163831),(1292,4501523526773063106602),(1293,9150639005139001606187),(1294,463901001343385614),(1295,463901001410535438),(1296,4722911454162376327200),(1297,4353895502947090317359),(1298,4243215040154167599151),(1299,833230805940977702),(1300,1117027414004408500),(1301,531455546046693401),(1302,139102986346675),(1303,1067420189077553226),(1304,7785075503138874343474),(1305,45943645788899282629476374),(1306,106115154444457),(1307,806209208243904550),(1308,1080977169931051089),(1309,113811668656262),(1310,38690090871215907775381529),(1311,1080943079768596527),(1312,9039481123398356893752),(1313,7600896279579227062294),(1314,1103501219409182857),(1315,972895730905194646),(1316,1089941486756110430),(1317,8412710712439907877058),(1318,936862535503896711),(1319,972895728220422279),(1320,36876185524866912287866959),(1321,968389382498336903),(1322,119311374540934),(1323,1116998273120706712),(1324,7084387452663326171179),(1325,133055471313042),(1326,5111783788315420822728589188989128),(1327,806211407468380186),(1328,463036122690466711801891700758),(1329,302093037177474007727421743159),(1330,7084382990303103352984),(1331,9187577558973133029576),(1332,1121515066820534441),(1333,101716503879814),(1334,824256600021844102),(1335,62266542601593383756881952),(1336,4722929499351238410332),(1337,6383294111765882896523),(1338,9150454355355659141272),(1339,9298280542513307254996),(1340,40377896820013243709394736621514317862),(1341,1094477526070509718),(1342,508932598966394894),(1343,64682844520629929244934158),(1344,1094477526070542490),(1345,106115154387104),(1346,7121267470701444841606),(1347,9039481125597648486460),(1348,139104060383445),(1349,131957033336999),(1350,529900603356744319703963787296),(1351,1121502422369714342),(1352,133605831188693),(1353,47152829736813112009818144),(1354,553978492321464352),(1355,1121530462063894697),(1356,136905573990569),(1357,118211594494102),(1358,819750799357165583),(1359,131957099815024),(1360,8154384215269987958920),(1361,7158165463548002771082),(1362,85218459648022),(1363,47833118097433),(1364,1094498968359362743),(1365,68727597850718),(1366,68727396376667),(1367,37782879889577884168896591),(1368,100616656593031),(1369,549504033309311041),(1370,4722803383716721393689),(1371,1022381993579307046),(1372,113262180917326),(1373,64986588856281901023961222),(1374,106115221397657),(1375,423388948615217211),(1376,9298276039463569604777),(1377,481935743771074589),(1378,4501487493027436552234),(1379,134702725243050),(1380,43432856993809),(1381,423370802713567254),(1382,1053937981860438171),(1383,702645114417455128),(1384,4612167956919938048026),(1385,1099011914909311159),(1386,133604756594739),(1387,423388394899611670),(1388,3579091732100301332494),(1389,436900846203650065),(1390,423381797829787665),(1391,116010759078035),(1392,460560847443929816516740464672),(1393,94018714427538),(1394,70377133752411),(1395,8966176068551893532811),(1396,6862873409089941487648),(1397,6862837365446495436822),(1398,869295894494970001),(1399,75263602093177718186983494),(1400,75264524470951738831388840),(1401,8154037394664548139040),(1402,38690238463189494440665179),(1403,38690238350587407785787421),(1404,6752310067379282534534),(1405,85217989885977),(1406,576529479699775547),(1407,3579091739248066830368),(1408,55616491349509745386070151),(1409,88516994482198),(1410,544997684231815238),(1411,37783101264018667076845585),(1412,78621389881366),(1413,623997044361407790157951041703),(1414,576527829425700951),(1415,576529479699775579),(1416,47832447057934),(1417,842270998330048658),(1418,118761685926023),(1419,38689205319407381657427993),(1420,6825871834553210798184),(1421,38689205319407381657427997),(1422,1049444827861950624),(1423,23112704507539667507290492882709992135378570960928),(1424,74961333870937287085834423),(1425,7969961829224957935810),(1426,9039481125597648617564),(1427,76171477324280667164786862),(1428,4722803383716721328145),(1429,828762948696916136),(1430,38689795628729639025442895),(1431,4501428942933745877051),(1432,616549754653358691810852618290),(1433,869295345343209638),(1434,4243215057748501389391),(1435,64383048328715367900954771),(1436,4722803383716721393693),(1437,950360688727310483),(1438,1121529913046130869),(1439,1121502422369616022),(1440,74960263689502904432197654),(1441,1094503914618151085),(1442,1139547611231781084),(1443,121509726724252),(1444,75264598406563314047271062),(1445,481938492550144029),(1446,1121530462130938039),(1447,534855082268661278025188073498),(1448,9298276039463033012434),(1449,544999334170386520),(1450,8006463442074871758880),(1451,1121530461929537689),(1452,3468402267055859392541),(1453,128655343706214),(1454,896278454763905098),(1455,563014832191529054),(1456,337596001502685290508881277602272972759072),(1457,4722875442959758254112),(1458,56523849657364992278356050),(1459,53328461643798),(1460,4501442453732627988506),(1461,576527828821663799),(1462,409860003361636369),(1463,576527829425700919),(1464,1094493471136735379),(1465,4612122903329330561056),(1466,436899197472923677),(1467,123315045737123898500644930),(1468,133605831123122),(1469,544983388030165042),(1470,544988885588344857),(1471,3468379731462717677593),(1472,123617277192009961460531234),(1473,14564352151),(1474,1053937981860438159),(1475,68727597654071),(1476,12507189738243388162054),(1477,16174006318),(1478,623997044361407790157951033511),(1479,576527830633660471),(1480,576525630670880827),(1481,828762948696940713),(1482,136902151168160),(1483,133603213631642),(1484,116009685147786),(1485,3468402267056396263453),(1486,576525631207751771),(1487,83019436392474),(1488,118761685827607),(1489,423388394899611662),(1490,576525631207858270),(1491,833236304170188832),(1492,576523981135003707),(1493,3948026620171965292614),(1494,972895730904776839),(1495,138550679920694),(1496,106115221397649),(1497,85217990074400),(1498,1121529913046376658),(1499,968389380350853254),(1500,4243174525901812154442),(1501,106115154288793),(1502,118211594018951),(1503,16980541533),(1504,3579091739248066830365),(1505,576527280475299934),(1506,63775338472162517446254671),(1507,1053959973032124502),(1508,1094477526137757862),(1509,1139547611231772898),(1510,9335079443521531822237),(1511,9335115476166841483421),(1512,7785075489943191248970),(1513,70427898814747242860322966),(1514,76473450448206100000424093),(1515,1121529913046393045),(1516,128655075270710),(1517,9150512887853136338976),(1518,1089989871509602502),(1519,5940428105819401977936),(1520,132504104468625),(1521,534855084556336815274632355976),(1522,824258249557745814),(1523,8295738284802350148030596496154642),(1524,1103448436743397464),(1525,38689795628729638756933664),(1526,3948026620171965292558),(1527,833234654902837280),(1528,1085473625417654417),(1529,8117288054694580723851),(1530,38689795628729639025369120),(1531,972895730502123655),(1532,136902151168176),(1533,1139544862318362829),(1534,8929061901822569136274),(1535,131953878589552),(1536,9187505488733838868674),(1537,1121502421899804825),(1538,9298280542513911234761),(1539,5111783787408652459349597444489384),(1540,1121523865061171353),(1541,139103993299117),(1542,139104932823221),(1543,1089973926376145066),(1544,842273746773524627),(1545,1121529912375042229),(1546,1121523865061089449),(1547,65288746528717261354746001),(1548,1103514961828012178),(1549,102816082509963),(1550,8006323828837021392928),(1551,83019637719066),(1552,6899505648323778576398),(1553,139104597401773),(1554,3579091739248066830361),(1555,8892393620597372199057),(1556,436899195593629718),(1557,1116992773347090489),(1558,38689205319406831364472861),(1559,423381798836502554),(1560,37783101264002722010882080),(1561,15089733922307694616582),(1562,117269494144196338226946082),(1563,14942272563556993163270),(1564,122105197422654854925770786),(1565,1121515067826962569),(1566,819754099772031030),(1567,4501442453182267760666),(1568,133605831155925),(1569,76171292622637906039029932),(1570,6863008500583537836054),(1571,119311374639250),(1572,133603213615274),(1573,869287647553724561),(1574,106115020095641),(1575,106114483224721),(1576,133603213394067),(1577,62871485144761566481203340),(1578,990879889489027212),(1579,1121529913046163637),(1580,12550750355),(1581,3948026620722459303962),(1582,869296444452053046),(1583,50029926785038),(1584,486447590205251631),(1585,7933036814230610911367),(1586,55617339633985718636109856),(1588,4501487493026295537711),(1589,8929192521607073153170),(1590,873796744135131270),(1591,8966135548799832473746),(1592,968389382431228047),(1593,968389382431228038),(1594,16616688737389691836617105506075492358),(1595,684600475714592801),(1596,1053944573828915243),(1597,968391031765778567),(1598,73146875099734884410867846),(1599,8855274904080005603375),(1600,15369437304),(1601,139104060088499),(1602,132504104665261),(1603,128107534688406),(1604,4501487472134567903279),(1605,8744666513181148037259),(1606,9335169523211398766746),(1607,74962330008625314283045010),(1608,8965941874222230036614),(1609,6789226060323517489194),(1610,100062000963623),(1611,36876591452328371157786674),(1612,9335174031210079281335),(1613,563014832191422523),(1614,113259361722383),(1615,6715299442756503732238),(1616,508960090113040416),(1617,1080932637562568736),(1618,423381798836502550),(1619,55011733035061281728880672),(1620,508942495175196686),(1621,48384350765111),(1622,1099011914909556950),(1623,7674710322558048206881),(1624,927843788289327131),(1625,72542412068313880431288347),(1626,117659958960218),(1627,1135039056150757441),(1628,927847080649941007),(1629,8929021365024385925136),(1630,1089970077414260850),(1631,8412584591307564245127),(1632,73147133340642768407642226),(1633,564559297937638673671957897362),(1634,837768498281513018),(1635,98967590600794),(1636,133606032556246),(1637,9335169527059689398427),(1638,9335169527061300019373),(1639,864790096045736000),(1640,9298276039463032791218),(1641,105564861186112),(1642,121510397894802),(1643,9003105604190109843602),(1644,1067481768238899372),(1645,1139544861848199306),(1646,102816753819818),(1647,833262149740863630),(1648,1121502421899878560),(1649,139104597156013),(1650,594269251760900024081905549337),(1651,1099011912761753775),(1652,9150287705671201398812),(1653,1116976276981891161),(1654,42041764588987667476736490867946487958),(1655,41210936157724785453141242400406364192),(1656,4464621025928226742289),(1657,8966086007002491936902),(1658,9298212957725321977899),(1659,968374537145409671),(1660,9187505475537685807239),(1661,76168082596386720312918048),(1662,1974499),(1663,435806883542358030672054009992),(1664,102816216883354),(1665,76473561182699992212930731),(1666,76473413397078220452782240),(1667,7195099482442733838508),(1668,7785075489943124000794),(1669,1022384192871030826),(1670,134156727574675),(1671,7969961829223346929810),(1672,6494042137350181625991),(1673,9335115476167445512386),(1674,1121530463741477031),(1675,6789226075725338370219),(1676,65289410570967669760229521),(1677,436884901741330464),(1678,139104396075228),(1679,481935193277063182),(1680,549504032235569217),(1681,436899747295928345),(1682,136902151110825),(1683,139104597450987),(1684,927820691297132586),(1685,8892357580805304238225),(1686,517971138665267270),(1687,73147982048515389874880712),(1688,9187505488733570433170),(1689,8965986917367611318446),(1690,111612913737874),(1691,4219238909606520932819894937985166),(1692,128106997809320),(1693,9150422813659485626426),(1694,74959009283906837427200087),(1695,1121523865061171383),(1696,3579091738697908314141),(1697,869295345208991904),(1698,869295345141883040),(1699,1089987120784113843),(1700,134704335896755),(1701,9298212923638247186507),(1702,1103483076057931942),(1703,6752183951195412414550),(1704,8597155634079757615298),(1705,106115221545133),(1706,8929061902373466046630),(1707,1121514518809747640),(1708,121506840666247),(1709,136904567341208),(1710,7158178969947227742342),(1711,136902150955161),(1712,896308694488260742),(1713,8855364996965891448886),(1714,3579091738696364711953),(1715,423370802713567246),(1716,7121262966551994310710),(1717,563008781253206045),(1718,68723436568605),(1719,65288783476248604570755208),(1720,927841582420713487),(1721,15369650290),(1722,436884901942657053),(1723,616555801939071663091001532552),(1724,106115020071065),(1725,106114214731921),(1726,562985691509030944),(1727,517963990832963606),(1728,1425454),(1729,508960090381475872),(1730,1139547061408850093),(1731,67078129066081),(1732,4612235521359776063517),(1733,4501523517975896342554),(1734,4722803382617142591520),(1735,576523981403512926),(1736,508942495779250208),(1737,1080994218401956011),(1738,9150454355355390812312),(1739,128656552321179),(1740,73146875099735434166681735),(1741,106115154485424),(1742,9298086833846011830353),(1743,7600761199081552486428),(1744,968387179649744979),(1745,73146875086226835918618791),(1746,7969961827025531617414),(1747,101167351849095),(1748,1094498966211616915),(1749,37886912847968799182903890071195361414),(1750,9187577558970179969174),(1751,4169401061504562282543),(1752,1135043453861634153),(1753,4243215060497280458831),(1754,1089984365964492887),(1755,9187523484988258820246),(1756,8412584591307564245094),(1757,1116991675178483832),(1758,7121276479000144109688),(1759,5030547651691853797018091156865056),(1760,1103500670391722134),(1761,819740354534367366),(1762,1049431082355728518),(1763,995384038738034832),(1764,1121528811319910573),(1765,102816283811987),(1766,1053945129424298158),(1767,55617340012340322191499411),(1768,132504104657065),(1769,968375087236792473),(1770,995354347628519453),(1771,76171477315281164759933111),(1772,139104395952301),(1773,623995230714212259459713351854),(1774,76171514204273959291510953),(1775,8965959894120512495790),(1776,842274847426166951),(1777,56524108186546687029100686),(1778,10470252679),(1779,124806650757288),(1780,8412557571359201657000),(1781,1026919682631073959),(1782,8412526040113757872262),(1783,9298249016208954138736),(1784,1116978477884440669),(1785,4746470121423339370177796216602652),(1786,869295894897713319),(1787,58337570707452373950128295),(1788,136902151102633),(1789,111612980969628),(1790,4612194984015663161404),(1791,41875550155616336695268997042327437344),(1792,123615100178949695544115210),(1793,4612194984015327404061),(1794,6899906541816393212043),(1795,1090000867967975594),(1796,68915893003520062491336849),(1797,133603213631658),(1798,106114684526737),(1799,842270998262947987),(1800,896317493198766215),(1801,1094477526137757831),(1802,68915671629080378624761991),(1803,1094498966681591986),(1804,8412710711340798935190),(1805,9335169523209788121261),(1806,626472622319213125292392915116),(1807,995384038737985674),(1808,1139544862250885292),(1809,136903225057464),(1810,623997043402050974995499638963),(1811,842270998262898835),(1812,842274297670353043),(1813,76473708765688922161709233),(1814,968375087236792467),(1815,455617249381091919392830349450),(1816,5132063721132225743660579619758252),(1817,73450582447309368270971031),(1818,1117025764601946224),(1819,38690090776634818378260512),(1820,9298280542513306992820),(1821,1121521114201645228),(1822,810742502202212376),(1823,1053941280395296874),(1824,409871000759697425),(1825,102816082665619),(1826,1026919682631098536),(1827,76171292811793488703578286),(1828,927840490828922958),(1829,927841584031326247),(1830,702613222875987982),(1831,98967590600800),(1832,26391433494545),(1833,1139547611231748280),(1834,113256879095883),(1835,481918149437243418),(1836,481935743771074619),(1837,1974318),(1838,837755298705260571),(1839,133056611958907),(1840,16241836151),(1841,117659959230487),(1842,9663946777),(1843,8412526040113757683728),(1844,98967590600806),(1845,117660227911766),(1846,1116992771199459367),(1847,481917598943272977),(1848,43435675926542),(1849,1139544311555645621),(1850,463918595677175822),(1851,36574359938862522055385113),(1852,1121498024188764299),(1853,134703060787329),(1854,113256140496911),(1855,43433930907686),(1856,702614324736426006),(1857,138550948364315),(1858,9298248954636101484638),(1859,423364205643743249),(1860,8590934134),(1861,16711983320),(1862,70725628845217064331894798),(1863,8855301942176215605295),(1864,136355549028417),(1865,83569729347617),(1866,106114617442449),(1867,138555110088899),(1868,1094477526070567051),(1869,1099011913835569335),(1870,972895731106341011),(1871,124806113878154),(1872,3800452665383265624078),(1873,32342234076958386618327066),(1874,1139547611231772845),(1875,828762947891437703),(1876,5903665253400882323595),(1877,102816619405459),(1878,138552827404374),(1879,4624867291011816306505173653848209),(1880,94019451748399),(1881,14351864159359312551942),(1882,117659489091670),(1883,117660629778465),(1884,1094498968627724434),(1885,2434136767347830231678982132613144),(1886,8006850760438381666336),(1887,64684652625860011387723862),(1888,7896075754493575372886),(1889,1121529912375124149),(1890,614082942625284724699192787000),(1891,58337496888945382551404692),(1892,8966135552648190288023),(1893,64684246671374755394920582),(1894,121510196510876),(1895,508942495779258400),(1896,117659489140822),(1897,139102986281131),(1898,139104933011676),(1899,9150553451042148909206),(1900,4612194960923368480800),(1901,64684246648837509428469798),(1902,139104530170069),(1903,136902151151776),(1904,70376932302903),(1905,73146875104243433854066857),(1906,43433863757862),(1907,950361788171845811),(1908,139104060121269),(1909,136355683942519),(1910,64684283546847403920375894),(1911,977343248056573984),(1912,76473745663674069454094493),(1913,599219200853962210123991867406),(1914,65288746582760457151651976),(1915,7896075760540889260118),(1916,16913350779),(1917,65288783422201560281809041),(1918,4612235521361185693788),(1919,391843407305375761),(1920,68915671624574580175495336),(1921,102816082534539),(1922,680106771759169623),(1923,9150404781668655431706),(1924,1026937276696379469),(1925,47832514355250),(1926,551288010367875723304795123988209699241990),(1927,9335174031211018780839),(1928,62266764043555723469389846),(1929,1049431081818857606),(1930,316941969976562748142406336526),(1931,9150675060325105008734),(1932,1135007169910759478),(1933,131950053400672),(1934,626470808782689045236732510360),(1935,12214788183),(1936,73147982048501094344409238),(1937,9187577548526832779416),(1938,1053949526866755755),(1939,73450139590326015885500550),(1940,16980541669),(1941,1139547609419391129),(1942,623996742166819330510256750766),(1943,9335174031210079502548),(1944,75263602025642968384438417),(1945,8412526040113757782171),(1946,16644980855),(1947,73146911876114047281619035),(1948,128651115626587),(1949,95792116514230934564692798379218934797241341391749126),(1950,1089999766509543502),(1951,8855256872091256094734),(1952,594273483849931492667354185760),(1953,128656685883470),(1954,1053912689468506191),(1955,614073270923579871696223854624),(1956,114905475383361),(1957,7158165463545855164550),(1958,8412544060560386654376),(1959,7600923328665922953231),(1960,680095226081435680),(1961,4722929486155488034848),(1962,1117025757085778014),(1963,1134986277444886544),(1964,409870999954391069),(1965,85772310036623),(1966,131951865233435),(1967,8412557569709464420506),(1968,58337312421501896340807713),(1969,4908937382455391061037084737658912),(1971,117660630130774),(1972,316941969976585272188394233888),(1973,510087516992257503336004321304),(1974,8966081492959786098840),(1975,1135009369269649502),(1976,409860004838113297),(1977,1053944575976980574),(1978,76169927045596515364372512),(1979,62266542601562044521250838),(1980,100616455241785),(1981,453131393819343972443988688910),(1982,432388998896672800),(1983,1116992773615968284),(1984,7600923351755667136544),(1985,256731570193645609),(1986,8117346603139205382289),(1987,1135040155595227230),(1988,8412557571358731862170),(1989,3245574296305412597255825357733920),(1990,8929151952371149709393),(1991,12483518599),(1992,66498483964537087903039633),(1993,66498779112442267255906444),(1994,481920898216353809),(1995,65288783485260751829147798),(1996,68915524037108442636550294),(1997,4868308178880659230709915534762006),(1998,463914196019839023),(1999,1094492919233421465),(2000,74961001415147364190380064),(2001,842270992692076576),(2002,842259452384034912),(2003,62870046285209169762017416),(2004,8255176763),(2005,576527830633676894),(2006,70728875638824266594115638),(2007,1121529912375025817),(2008,1134963187700703323),(2009,1135039063197180016),(2010,36574359943371621388525623),(2011,8154420235271450837128),(2012,133603213615258),(2013,13087326310),(2014,138554572234864),(2015,9150512902143969075257),(2016,14362787959),(2017,4169401059855294529565),(2018,8412526040113757782044),(2019,1080962878159519856),(2020,7600761173241754034209),(2021,1010189298781447905144931418178),(2022,9003105606937009922230),(2023,9335174031211085889705),(2024,105561371533376),(2025,74960485185556822413262912),(2026,1121529913448792245),(2027,105561371598912),(2028,58035339130936131205513280),(2030,1026919682966642856),(2031,12214788211),(2032,3948067145970132377647),(2033,837755299107913761),(2034,8633913994994351669371),(2035,5132063721132004198080261823799468),(2036,1089999767046414422),(2037,8929278076251399962718),(2038,7933045820878902190230),(2039,55011880658555117379379254),(2040,8633945489401927565418),(2041,508965587872505873),(2042,73450656274817509529845928),(2043,62266542601563696943284271),(2044,1116992771736944734),(2045,136351656632410),(2046,1117021362931589240),(2047,85771571437601),(2048,1139544862251368629),(2049,136355146326136),(2050,8633724803123037986842),(2051,15704481894),(2052,106114684493969),(2053,9187523499831867146419),(2054,869295894494904465),(2055,5756032722125581672480),(2056,837748702038147105),(2058,138554572284001),(2059,8855491099955487432747),(2060,1135009369000509454),(2061,1135043457754038391),(2062,1080963428250927248),(2063,927843781712404495),(2064,128650847346794),(2065,837755296490455054),(2066,9298276008122253246514),(2067,1116994974384054330),(2068,138548129783824),(2069,8389615718),(2070,648571128201347098),(2072,66800715464475091397607563),(2073,508965585724760081),(2074,7121240442505469853848),(2075,8006715690937836904601),(2076,9335174031759029764248),(2077,8855301930079440609313),(2078,133053390217307),(2079,105563317608481),(2080,85772108308513),(2081,16241868923),(2082,614080526028132165648063520800),(2083,102264782938136),(2084,1117024661198004336),(2085,100065759649816),(2086,133051108515864),(2087,102266796204086),(2090,5111781310920568771522882997321753),(2091,9187559540725594644648),(2092,391856601444909081),(2093,4868308205477617558042116084121632),(2094,9150675049326096367710),(2095,9150512885652569923662),(2096,9335174031208804188328),(2097,9150422813660022513722),(2098,5030547658946294225975398674169888),(2099,1139547609419407541),(2100,8412557569709867106472),(2101,8412557571359268765864),(2102,9334894775044746346664),(2103,39881018495636232582884395811708010528),(2104,9039994585989189886150),(2105,131949382230128),(2106,106114483200145),(2107,7896017206049890050167),(2108,7121253957702868148336),(2109,1121502421430018193),(2110,869295894964707473),(2111,133057014063216),(2113,133054732361806),(2114,8854874055128015036448),(2115,43866308891222801248818069028651270150),(2116,5030631855189759344536765025976352),(2117,83572548182049),(2118,1085473625350676640),(2119,14362271834),(2120,684603224963620951),(2121,927820694115704847),(2122,8855364976074700480550),(2123,16241336439),(2124,72542633163501801642131488),(2125,54407565547911714012545164),(2126,864726316786909206),(2127,3894539592218068549116304753426457),(2128,37783433390990833203552347),(2129,6789212565475876470904),(2130,869295894763380881),(2131,75264635363100757409063080),(2132,136351925067834),(2133,927843783054458902),(2134,132504104444049),(2135,106115221495953),(2137,626472924476817994559859818664),(2138,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577348,get4 s2577348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13d618089ad1655 0x3b426786c71681 0x183c1998b408c1f 0x1b1c822460f81da) (w 0xccc82247e5899e 0x179c67547e58fca 0x418c7fe88e5055e 0x172c26786c70606)) (q (w 0x352467149dd8fca 0x11e41eb89150792 0x21bc6dd84cb0992 0xccc19784d911a2) (w 0x172c38d870113ba 0x133c271860f0fca 0x6a408e825b07d6 0x28b416743eb8476))) (q (q (w 0xc0c7f68adf15e6 0x3faa307c25b0e0a 0xcbc79a906f199a 0x416c30783290666) (w 0x2cac00282ce8c1f 0x187c6aa821d13c2 0x1362382cd3f0cb6 0x1f96267890f16c2)) (q (w 0x133c3f283330e09 0x6a408e825b0c1e 0xfac109823b05b2 0x7ec28e83d48c1f) (w 0x3bdc2b985710eee 0x117c630872b0baa 0x153c2ab846108c6 0x225440b88930aa6)))) (q (q (q (w 0x223444b89e31122 0x429c30f82ce8a3b 0x85c5fc45d59656 0x17540f48d550fcb) (w 0x1f944f045d5821e 0x34546a48a53111b 0x14742ea8303060e 0x10e412d81a90b96)) (q (w 0x3cd42e58fea8a3b 0x30ca28ec51d0bab 0x3b40c981970116 0x1c3416a84730992) (w 0x166420c86e30dca 0x286c472855718c2 0x21b43e288cf1cbe 0x418c4848f3511de))) (q (q (w 0x138c38285cb09b2 0x147426784dd09c2 0x96c33b81a9023a 0x28a46e0862485ab) (w 0xb5419985d48833 0x8ec16c83eb0c1e 0x384c0ec42d58426 0x39141d78adf065e)) (q (w 0x2d0c2d087011552 0xdac02f89a10ba2 0x96c1f5ce0b0586 0xe746ac81d88a3b) (w 0xebc56f85998d0e 0x90c5548251049a 0x17c28e85cb0e36 0x96c1618e0b06d6))))) (q (q (q (q (w 0x147611d82d50426 0x175620c8e190d09 0x183e1b681750d0d 0x37a40e2824d04aa) (w 0xbe466584c88c4b 0xe64128836906da 0x38ac362862309b2 0xc0c7048f408dc7)) (q (w 0x38245428daa8e1b 0x3d04088810f053e 0xccc5fc870d20b6 0x3aba386c9a104b6) (w 0xe647a08915853e 0x41aa4eec9a104b6 0x36144ee8329065e 0x1c344d0825b0ba2))) (q (q (w 0x302c0ba85a88e1b 0x2cac7048de9038a 0x2fe45ca8d3f0446 0x37a24eec9a10666) (w 0xe641818307042e 0xcbc7cc4a299342 0x3d445148329150b 0x17444ee905f1b0a)) (q (w 0x47412d870d099e 0x268410982d90352 0x1c3628e823b05aa 0x1cac157829f1655) (w 0x154c2ab84630bd6 0x224444a8fe91126 0x18924eec89713c6 0xccc4d08b2b1b56)))) (q (q (q (w 0xdb2312cb9517f2 0x26840ba8bcd1e4a 0x109c584844e95e7 0x2bcc34385c30bc2) (w 0x71469f84eb0982 0x18940f3829f0446 0x37340768111021e 0x17865fc8b950b96)) (q (w 0x9540e28981179d 0xc0c4d78a291c12 0x1c2c30189dd0bc2 0x26841998bf9172a) (w 0x3fa434845e18b96 0xbe466585d51e6a 0x16fc128836906da 0x38ac36286230732))) (q (q (w 0x26842e58dcd0bc2 0x118c05245e184b6 0x382444a872b0102 0x88c2c58b2b1302) (w 0xccc5fc8d3f04e2 0x1784267825b1342 0x4740d482130a3a 0x8ec38682d505b2)) (q (w 0x133c2e58dcd0dc6 0xb5428e870d0bc2 0x6a416c823b0426 0x2bc2052c11d04b6) (w 0x35c2cc42139bba 0x2aa41b5824d04a2 0x8ee1618e991c16 0x1d5216ac19b1729)))))) (q (q (q (q (q (w 0x35e473342d99aca 0x14760d68fff0e62 0xaa22ccc19b0735 0x6fc1cb45e184aa) (w 0x1c5c16c87488c4b 0x198e33186908dc7 0x205a386c1c31729 0x224c39588952066)) (q (w 0xb6616c87168e63 0x154a371c0a50dc5 0x277651c8abd1ffe 0x129c1fc8a6f028d) (w 0x3ffc32d8b2b0b16 0x27742678d3f157a 0x1b8c12d85c50b96 0x27742678d3f13f6))) (q (q (w 0x277637185c50b96 0x27ee4f48b0b1aa9 0x35b439f81c11729 0x1d9c8068b2b055e) (w 0x27743868a6f8e92 0x2492386c0a504b6 0x1d9c3b2875d0cd2 0x27824eec0a50e92)) (q (w 0x3fb4266830707b6 0x2af44ee43db821a 0x3ffc6774af38e1a 0x2bcc2e2870d0b96) (w 0x2c2601989e095e7 0x2f8a5b0c4cb060e 0x132418384830436 0x2046b34be3821a)))) (q (q (q (w 0x30ce414873b0f0e 0xe6a386c70d13b9 0x2bcc38689dd8386 0x2cac6d18d548e1b) (w 0x29bc492876495e7 0x1c34302825b0dc6 0x1cca371c0a50eba 0x236441088d72066)) (q (w 0x318655e86e294df 0x208446f8d6d0efd 0xf6c6a4865a98cf 0x1cc21edcb2b09de) (w 0x18141ed8b0d1346 0x319c15d86e30e1a 0x318412d8b2b055e 0xf6c492902487b7))) (q (q (w 0xabc633870d0c0a 0xf6e630825b1656 0xc1c0868b0d0e61 0xe64150821714de) (w 0x1c341ed87318c0a 0xf6e37189dd0dc6 0x23a44708def192d 0x366c2ee82a89347)) (q (w 0x2bcc17081ed0cb2 0x1c3412d87311656 0x18147aa83db0dc6 0x3d522eec3db0e1a) (w 0xf6c2ee81c3172a 0xf6e38686050dc6 0x1d5216cd07505b1 0x1d943ae862d161e))))) (q (q (q (q (w 0xf6c19883330ece 0x240438b43db814a 0x17761cc8bb104e2 0xca419782d91c79) (w 0x17143af822f0bba 0x1d7216cc0a50e92 0x1c363b286e38c5a 0x2943a7875b1de2)) (q (w 0x1a42398c3db1776 0x2945dd8731208e 0x1cc40408ef28e63 0x2ec41388717203a) (w 0x2eec16c825b0732 0x1b8c34842d9814a 0xb641998765208e 0x3a2216cc0a51776))) (q (q (w 0x1d7433986e38c5a 0x11c43b285c50ebe 0x1cc6052874907b6 0x133c68a8b1f060d) (w 0x41041ed86c70c26 0x294386873105b2 0x41042e58f6a8e63 0x1d7a537c0a505b2)) (q (w 0x1cc4537ca6f1722 0x1d7a398c0a50e92 0xd8c3a8822f0b96 0xc0c0ca82af011e) (w 0x544820819301da 0x1d8c33782d90e7e 0xd8e05287490e62 0x2941b183330e19)))) (q (q (q (w 0xd8e052874914de 0x151c78790371805 0x2f6c337c3310d8e 0x1cea386c5c50b96) (w 0x20a43c388850f3e 0xcc42388bf10b8e 0x250452f8dd28e63 0x1a3c12d870d1436)) (q (w 0x19bc414878702a2 0x1e1c0d183310e62 0x1a42386c7310cde 0x11c42e287319ffa) (w 0x172c61788848f3f 0x54439887870346 0x1e7c33788290f0e 0xf6c1b182d90e1a))) (q (q (w 0x133c5f187768cdf 0x367c7e285411e2a 0x3ffc0a88cb10efa 0x1c048118fff032a) (w 0x33f42e38fff193a 0xcc416c8bf1190a 0x1c3633783db06c6 0x21f40478c5f1145)) (q (w 0x1cc631685cb0efe 0x374c3cfc22f14bd 0x24fc41089e511ae 0xd8c19882d90e62) (w 0x1664337862d0d1e 0x3d02398c3630662 0x1c341b1833113ba 0x279426a8a8c93cb))))))) (q (q (q (q (q (q (w 0x27962e5866f05b2 0x50414f803913c1 0x32c67781c3073e 0x374c1838fed0906) (w 0x2794198825b021a 0x18fc1b182d90b96 0x1cc47b9870d0cde 0x32e1b183310b32)) (q (w 0xcc42388bf11865 0x2b2c4ef87788cdf 0x278c27787048e1b 0x982382c3311e6a) (w 0x70c64e81951966 0x3b418381f50736 0xd8c33783311eee 0x3fac2e583db05b2))) (q (q (w 0xf6c1b180cb0e0a 0x410c52442d984b6 0xcc42cc80cb05b2 0x38cc4ca40cb86c6) (w 0x26941818f6d0e36 0xccc1618bc91c8e 0xb643e3876285b3 0x96c3b387650eba)) (q (w 0x2f6a16cc0cb014a 0x4c469f8ac10b96 0x377c181821d073e 0x96c1618bc9096a) (w 0x32c16c8331157a 0x4344f18f86843b 0x301c0f48b0b060e 0xcc412d89e90426)))) (q (q (q (w 0x274447942138196 0x84e16c821d0426 0x8760cd8b950ec9 0xcc45ca8abd0f0d) (w 0x84c0cd81a3043a 0x2aac3b14213814a 0x32c109825b0b62 0x38f210ec0a50ece)) (q (w 0xe6c194832f20ea 0x66c0d690410e2e 0x1b7a10ec0a5043a 0x13547a042d9846e) (w 0x172c2e281c31bfe 0x377c1818ac1073e 0x18fc12d82c3096a 0x8741988abd0426))) (q (q (w 0x18fc7aa83638196 0x84e1b183130426 0x84a1b1c77d1f89 0x84e10e83310b32) (w 0xaa42f0824d0c1d 0x7141cc8d331e3a 0x2f4000421d8736 0x65c33681fb00a2)) (q (w 0x1a4413085dd032a 0x2f243b1875d0c66 0x5c4040821d042e 0x1d043a681c50e2e) (w 0x9c41a780a504b6 0x84c1cd819b0732 0x373c57141fb8196 0x32146f4836906d6))))) (q (q (q (q (w 0x1b4c183421d9342 0x153c0c984cf01da 0x16667118d1287b7 0xdb4286814d07b5) (w 0x9343438683094e 0x87415485e1134a 0xe6c0cd839904b6 0x32c10981fb157a)) (q (w 0x1674552836c8553 0x4c469f86231c56 0xe6c0cd8a2901da 0x2f2411181e703d2) (w 0xaa415081fb042e 0x7ee10980cb0732 0xdac6e682411c5d 0xa7c7048e3d06d2))) (q (q (w 0x7ec5d881c30532 0x29412d83990736 0x7ee10980cb1342 0x8ea154cbc30ec5) (w 0x1d7c154874f0e36 0xcbc71e87651c36 0x7ec19483310666 0x29606580a50426)) (q (w 0xe6c69f81311451 0x18b446040cb8662 0x1d8426b889483f7 0x236431c88948427) (w 0x1dfc31c87768553 0x129e302869087b7 0x371226bc4251b2d 0x96c74745b18452)))) (q (q (q (w 0x183e14f90788bbb 0x3a82337c8c11b71 0x14ec5d5453f8a7e 0x1c162988d408da7) (w 0x2b12398c471091d 0xcb46db474f8ce2 0x27460688dca8f8f 0x2c1a4f2c2b706d5)) (q (w 0x18c47da4a498a62 0x29be7b0903e94bf 0x2822546c4711bb9 0xfa469b4a098cd2) (w 0x3de31880f6960f 0x3222531c66d14c5 0x3cdc81e4b0d8ce6 0x2c7e0d58e86961f))) (q (q (w 0x19322f3c6710bcd 0x14e47464bab8d3a 0x2b5e2988ad69777 0x13ca2a1c5431949) (w 0xccc48c44f38a62 0x2c2e4f48b0a9233 0x2e32321c68d0c85 0x14e40c54b8d93d2)) (q (w 0x268e31689a28317 0x2612202c5390809 0x1a8c19145398a62 0x11f6298847c8647) (w 0x298a298c53b18b5 0x18e42bb453b8c7a 0x26161948df68aef 0x2b5a531c69f1441)))))) (q (q (q (q (q (w 0x68c62f4ad78346 0x62e336818a9787 0x14e24d1cfb31345 0x68c23e45398d2e) (w 0x2fc6680839888fb 0x268e47589a311b1 0x31aa603cf351f0d 0x1bf2617cbbd005a)) (q (w 0x1d0c00a870919e2 0x316e1288e449867 0x1b9a62fc11920d1 0x40746cd4c618aae) (w 0x20540428ad898cf 0x41dc6dd4ad98e42 0x3226126824298d7 0xe6a658c29f1a85))) (q (q (w 0x2a145144cb38652 0x33b42474a859342 0x26846e68a8503ce 0x351c7f64a858b8a) (w 0x3ca47cc4ccd8606 0x106620c8ccd065e 0x366c18185db1905 0x171c39884190652)) (q (w 0x169c45a4419950a 0x320e6d98876950b 0x14fa666c57b0bc5 0x11744598ce3810a) (w 0x22d4677c5cb10ee 0x3a12699c72f1722 0x1dea69bc0a51dd6 0x3d40a8875712ca)))) (q (q (q (w 0x2040e0872e9a83 0x1d5c07a81971d02 0x350e052888b0336 0x65416181511035) (w 0x2040cb80ed0606 0x70c4b2872f0ef6 0x2941c58d430662 0x1cd269bcd370336)) (q (w 0x3f9c51a4d438cca 0xdb41b58c5b04a2 0x227251ac6231342 0x222c26c87570a7a) (w 0x9c46104d479172 0x2046a383310732 0x30860cd80a50e5e 0x7043ab80f51d01))) (q (q (w 0x66c6108d478386 0x652610c0a51116 0x35060cd81971a82 0x35040408d470e5d) (w 0x222c6108d599036 0x30860cd80a50716 0x269418583311d89 0x17c66d82430c06)) (q (w 0x22ec1618e0b06d6 0x66c1c5825b1ab2 0x2944458d371842 0x222c0fb875699b7) (w 0x70c4b2900e9ab3 0xfac047881b1ab2 0x336c2e285cb10ee 0x66c052838b04b6))))) (q (q (q (q (w 0x1d224b2cd371842 0x1cb2610c75f0ce6 0x259266dc7210cea 0x3a124b2c0a5132e) (w 0x2e9445a4997814a 0x1cbc67780a51172 0x265c23888b71116 0x66c6a380a512ca)) (q (w 0x3db24cbc0a51116 0xc0c4d289950262 0x269619982c31792 0xe2c39780811a81) (w 0x265c4d2881b1116 0x1dea5d2c0a512ca 0x70c0e0875716fe 0x66c4d2881b174a))) (q (q (w 0x2944b289971116 0x259431c88b292cb 0x17e24b2c0a51116 0x36c451e4997875e) (w 0x31640b281da934b 0x417251ec36d06d2 0x69438c4b7f8626 0x246238ccacf033a)) (q (w 0x2dfa48cc1e90446 0x228a567c965172a 0x25941cd4ba587a2 0x316c6f4836899df) (w 0x26843118e2b0b6a 0x34dc821905c9a6f 0x32cc677832f073a 0x393a567c965159e)))) (q (q (q (w 0x32cc8468999014a 0x25945ca8965159e 0x2a0e4b28a82959f 0xb0c705824d1885) (w 0x3f1c64d8cc49887 0x34ec4ac882099df 0x205e40b8829104a 0x226c47989a50ecd)) (q (w 0x23b24acc6910cd2 0x310c40b895915fa 0xe741cd830b0662 0x205e4a08acf12ca) (w 0xca414d8c6b0d21 0x106c1cd839d0c0a 0x96c54188170b8a 0x213220dcacf12ca))) (q (q (w 0x934836416182c2 0x205e6598e0b073a 0x206c72782991a65 0x3dca4acc88b116e) (w 0x106c5678a83102e 0x1cba4d2c94112ca 0x22cc43b845d19c6 0x294658888b116e)) (q (w 0x2a0e4d285cb12ca 0x32cc05289590739 0x172c1f5894112ca 0x96c20d8acf134a) (w 0x33247fa441b9506 0x106c4cc908d19fa 0x106e56789651966 0xda24accdb51115)))))))) (q (q (q (q (q (q (q (w 0xe2482e49659a2e 0x2a0e2e68208934b 0x1cba4d2c41b134a 0x2f220cfcfff033e) (w 0x375c567c629130a 0x2bf616182090ed2 0x1a44621c5cd0c09 0x250420d8afd0412)) (q (w 0x249446f49a5934a 0x1b4667786d095fb 0x375c2e48ac11655 0x2b062e2871b0586) (w 0x3d52635c64f1051 0x319443b4cb18712 0x33260ce877a98cb 0x376c671c2c31e59))) (q (q (w 0x2c82677cc070586 0x2e8268bc3ab0776 0xb0c5674ba18796 0x173438d8cb11bae) (w 0x85c5794acf99de 0x96c3684cb19aaa 0x129a368c289051a 0x129a677cacf1e6a)) (q (w 0x146445144a7959e 0x33c44594d339412 0x6fc0e0875d0e66 0x34cc3bf839b19e3) (w 0x235c2d3862d1042 0x144c4514d3b8c5a 0x18b469d88de9a83 0x2db269dcacf094e)))) (q (q (q (w 0xc0c453876101da 0xa4c15d8f9f0e6e 0x236431688250da2 0x82405288b68da3) (w 0x173c51c46d18da2 0x1f9c48785510386 0x22dc0528af70a42 0x2bde3c1819b11da)) (q (w 0x328a5b6c7b1114d 0x66c57b81bf121e 0x34ec47686d1073e 0x1b466778acf134a) (w 0x19bc10480a51165 0x1b4419484a70c5a 0x1b46674877a8cdf 0x269627184630e2d))) (q (q (w 0x18b46998cf10efd 0xe742d3862d1042 0x129c31688df11ae 0x2362253cacf0cde) (w 0x1814253866f924a 0x37c450444a7959e 0x292445546058f0e 0x1cec479819b1176)) (q (w 0xca41978dbb20ea 0x169c30288289413 0x181647988eb11ca 0x23ac39d90550a5d) (w 0x7040df88bb0eca 0x23aa57bc39b0336 0x39bc1044a099412 0x28241ce82711b7a))))) (q (q (q (q (w 0xcbc6dd90750e76 0x23943028af70652 0x129e56784a71052 0x181679a8acf0cc5) (w 0x3b8a331c6691f55 0x18b464d466983d2 0x294331881a9413 0x2b3c25385cd0412)) (q (w 0x173410480a5117a 0x29445d4663894e 0x198c25385cd0412 0x206c6b588b4894f) (w 0x9fc48046638ef6 0x29433188bc959f 0x39bc45a46638412 0x328e076854295ef))) (q (q (w 0x206c3978f711139 0x171c64e4ce98382 0x2b042e2866299df 0x2946748605094e) (w 0x129c3028ac10412 0xabc31446638336 0x331471f8cc70bce 0x198c84689991966)) (q (w 0x1714560871b0412 0x19a2302c4a70c0a 0x17243024663865e 0x106c10444a7894e) (w 0xbe466585d48c0b 0xe642df8c5b06d2 0x1b143118e2b03ce 0x16fe4d08dcd146a)))) (q (q (q (w 0x7143b58c3312fd 0x434088810f122a 0x36144d083951452 0x175625386050b7e) (w 0xe646cd832f20d9 0x18142df8d850baa 0xcbc69b45bf894e 0x16fc1ce8cb30736)) (q (w 0xebc11d45bf894e 0x1c6c1218aa90477 0xfac1b5805f0b96 0x129c2df82c31c16) (w 0x34740ba821c8b7f 0x32cc1b58dcd0652 0x2684247906d1bd2 0x8ec121421d9ba2))) (q (q (w 0x1c6c1b5860100be 0x8742e282c31c16 0x279a10ec4a70b7e 0x2c0a11dce2b04ce) (w 0x261417f80ed029a 0x37a4715836b072a 0x268410e828d0512 0x32843d142ff894e)) (q (w 0x25622dfc6fd12fe 0x13642df80951e82 0x173c02d8e430336 0x41b451a8c5b1bc6) (w 0x366c198832f0c46 0x129c4d082ff0732 0x332c63842ff843a 0x316c1b48de305f2)))))) (q (q (q (q (q (w 0x366c1978623146a 0x26842e7823b0732 0x32cc715423b8b9a 0x173411d82ff073a) (w 0x41b211dc4a7043a 0x1bbc13582331666 0x17341618e0b0e36 0x129c10e85c90476)) (q (w 0x319211dcf17043b 0x8240528271072a 0xcbc72742ff8336 0x29417f83991b36) (w 0x82411d85cb1b0a 0x2ea465e42ff894e 0xe6c1978cc51cd2 0x361410e82ff1966))) (q (q (w 0x2e4211dc4a70476 0x22cc45d88b50c5a 0x8747b942ff9036 0x17565c98b2a8b7f) (w 0x87410480a505fd 0x181615785e685ff 0x192c30185fb113a 0x22ec45a89070c5a)) (q (w 0x1c6c40d88b71166 0x29463246698616 0x19d4451491584e2 0xe624f3c82112b3) (w 0xbfc2e5819b122a 0x290461149158412 0x22ec72789070c5a 0x17ea51ac8b71166)))) (q (q (q (w 0x1a0c6f385690232 0x2b243994a419846 0xca41978a349583 0x29417f89150616) (w 0x2c3217fc4a70412 0x19a41cd4915855e 0x8ec10e8209014a 0x6741b1423b85fe)) (q (w 0xbfc1cd46699c7a 0x1c6414c86689607 0x32cc0528a348cd3 0x2c0c197830b0476) (w 0x8ee253820905fe 0x1e9c6dd84d51c9d 0x1fe03f86b285ff 0x17344a0821d1fd5))) (q (q (w 0x135445b47198476 0x205251ac8eb112a 0x22d2581c81b0a66 0x2c0c339887f0a66) (w 0xc1c1008fe48a67 0x3d461083311aa6 0x2f1c5ad853301da 0x1c6c38089410ab6)) (q (w 0x354c36b82fe8a67 0x1c0429984d90662 0x1c642e685cf0e36 0xbfe11d821d094e) (w 0x1fa299c30b0f75 0x16fa03fc0f101de 0x21f22dfc23b0b9a 0x66c36bc5cf17d6))))) (q (q (q (q (w 0x18b46df47198476 0x8ec0cd85cf0e32 0x18b445d47198b7e 0x16fe2df87191166) (w 0x154c51c81c11265 0x173c2df88b70a9e 0x36ea2dfc23b0336 0x35147f28e69124a)) (q (w 0x8742df8cb31316 0x28c22dfc23b0b9a 0xcc46e984c9055e 0x208c3a48557021a) (w 0x1c6672f88271042 0x155c07686fb0ae1 0x1b443b1875f1596 0x7d44ab46d1899e))) (q (q (w 0xcc426583070796 0x2b741ea47bb821a 0x267c265841701da 0x269438b83cb003e) (w 0x155c0e085710ae6 0x1d8c3af87590da2 0x133c255857d0f76 0x137c26d84e30336)) (q (w 0x1dfc61688a2803f 0x24240e181bf1242 0x133c2718719003e 0x397c79a819b0b7e) (w 0x87411d82ff0b9a 0xf564ef889c803f 0xf2c265841781da 0x241c45c85570ae2)))) (q (q (q (w 0x7c40d88b3116a 0x3cd40cd85bf099e 0x87411d82ff0b9a 0x17bc5098578803f) (w 0x132426584730796 0x3b4086840a8ae3 0x20a445d85570ae2 0x7c46e88ef11ca)) (q (w 0x173410e8f351cbe 0x16fc267823b05fe 0x354c08c401f8336 0xcc40df8dd317c6) (w 0x102e26788c11212 0x1cea2b8c5cd1ee5 0x3f0c3c381c10b02 0x22ec44288ab0802))) (q (q (w 0x102c2b8862d11ca 0x87400f87010b9e 0x8ec17f85cd0e36 0x7e0cd85bf094e) (w 0x363c7e3870111d1 0xcc46a983070402 0x2364470890f021a 0x1eec71e440b8e36)) (q (w 0x39a46dd84e30c5a 0x32cc4c58d450f5e 0x16fc267840b003e 0x8ec17f85cd04b6) (w 0x173c43e401f894e 0xbfe0aa85308477 0x105c20c8dd119d9 0x106c40d88b10336))))))) (q (q (q (q (q (q (w 0x824052801f094e 0x2664727421d843a 0x7c10e908d1966 0x7c2e48209014a) (w 0x876156872e803f 0x24a2156c2c11c59 0x8cc722440b8aaa 0xedc1d78d16882f)) (q (w 0x106e1628e2c8833 0x3b5a253c57d18d5 0xb1408785fd093e 0x14fa24fc48716e2) (w 0xc946c8457188b2 0x1e6437e87430ae7 0x2c403381c68af3 0x86c4f045bf816a))) (q (q (w 0x203c0dc87488437 0x2f241358ac68da3 0x1da46738dd70c52 0x18a238cce970586) (w 0xb0c573871b13ca 0xb0c4918a7a8f77 0x2dfc38c8f271253 0x2df2499c9411ede)) (q (w 0x43c53649a586f2 0x59467d49e58582 0x28c62bc8a138f76 0x138c3a18aa50f75) (w 0x29b407682091462 0xb0c81f8719093e 0x24ce499801f180e 0x26943ae4a319ede)))) (q (q (q (w 0x42a431688df107a 0x24ce499801f1462 0x4144f58a6b1821 0x27ae0868d4e934b) (w 0x68c3dd81650ee1 0x3d2a518c1af0f32 0x29ae74b81dd1bae 0x172c6ff84d51426)) (q (w 0x1eec0b28eb90e36 0x26940868a3114d6 0x301c16187191252 0x2ff238cc933003e) (w 0x203a3ddc30901b2 0x282641e88471412 0x42a43168c3111bd 0x6bc00f8a090d22))) (q (q (w 0x25cc104801f1412 0x249441e4a098e32 0x28c63d888189427 0x1a443168d410c85) (w 0x6bc57e8a3106f2 0x1c645048c431426 0x6bc5b64a31803e 0x7c518884111da)) (q (w 0x228c85088d69463 0x1906348862d0c82 0x173c44384590da5 0x173432088e7115a) (w 0x25cc26583cb1412 0x133c26a8361021a 0x7c49987191462 0x229c3168aac8c83))))) (q (q (q (q (w 0x190632088ed11b2 0x1c6616089231821 0x2b9c491c71b1d71 0x13ce27988349267) (w 0x28267818eab0f31 0x210a518c23d1c15 0x24ca279c83309e6 0x13ce27989338586)) (q (w 0x1444230808b1419 0x15040cb81930c0e 0x20d4303cb530a9e 0x8243cb8839105a) (w 0x20fa506c04901da 0x24945738a6b9fa2 0x20d2506ca0d1086 0x2bf60b2877115ae))) (q (q (w 0x1d2c2718799141a 0x427c4194a0d81da 0x20f43168a0d021e 0x3f5c5094a0d8e96) (w 0x283650689291086 0x2c0e3b8847d1069 0x40fc5064b0d82ca 0x6f40338f8a941b)) (q (w 0x2bf42794b338ee2 0x3b408681050f32 0x20b423e8b3289e7 0x1e6441a87971072) (w 0x2bf6421852f0e46 0x2bf4599c2c106d5 0x2bf610484f31252 0x1e5c41c882d1619)))) (q (q (q (w 0x1e640b18b02961b 0x24a44218afd161a 0x1e5c41c882d09e6 0x5cc29144f38412) (w 0x28c33685510842 0x2042318691032a 0x20b410488f70e46 0x3aa2051c62d1072)) (q (w 0x11f424d8771037a 0x20e441688350916 0x5ce4218b0d0f2e 0x3e22210c3351df5) (w 0x28a291c36d046e 0x1e64494884302e6 0x20cc4d2810d0992 0x133c26a84db09be))) (q (q (w 0x20f4104867709e6 0x1dac11b86c48147 0xb0415b82c303b6 0x68c3b8836d06d6) (w 0x58c7ec4173905e 0x5cc26fc1a30ee2 0x190400f8a0d0146 0x5ce00589328147)) (q (w 0x1d043ac86070ec5 0xc945cb87550e9a 0x13ce07680491b22 0x13cc303c5730eb9) (w 0x20b6826869089e7 0x24a479a8d91064a 0x13ce051820909e6 0x7c2798b330af1)))))) (q (q (q (q (q (w 0x2b5c3aa44f38412 0x1d8a47bc5730e7e 0x1d3439f875508fa 0x236a39fc7590e82) (w 0x22fc3bf88a308fa 0x1cfa23ec7b510ba 0x3b43a0c9290ae6 0x1d36104816511ee)) (q (w 0x15e406781630e81 0x82400f84f30e9a 0x18b441644f38146 0x1d7c3388ab28af3) (w 0x138c675857915ce 0x15e60768aa50c5a 0x125c1b68d930d11 0x323c39f848b0ed6))) (q (q (w 0x133c26c84c909c6 0x1a240b2873e8d13 0x24a42648a6d0f3a 0x24244f287430af2) (w 0x13cc26784e309b2 0x40fc05182090c82 0x8dc71844f3803e 0x15e61b6836b0482)) (q (w 0x13cc086864102e6 0x236c5ce88a282e7 0x15e649485788d13 0x21aa0b9c64102e6) (w 0xdac0ec82c31afe 0x25b43d5873f86da 0x1d06076810d020a 0x124c230818d04bd)))) (q (q (q (w 0x2d4c2a7854101f6 0x1bb43d5866d0e7e 0x353c36c81cd0742 0xdb41b5822d0582) (w 0x1d04494820904fa 0x7363a089290d12 0xdb41b582c103b1 0x24a479a81cc8743)) (q (w 0x13cc05181730e82 0x21d43d083ce839b 0x3fc2e588791106 0x12410487a516ce) (w 0x332c7f643cf8b1e 0x142465083cf0b96 0x8246c8830b0d22 0xda479a8165029a))) (q (q (w 0x307c494847d00be 0x28c320820902ca 0x3ae21e7c1cd029a 0x5345cf447d8586) (w 0x38a475883008927 0x1a2613e81690582 0x1a240b18b0f12f5 0x8246c886910616)) (q (w 0x124c4948f35069e 0x73605181cd079e 0xf3e441866d10e9 0x722249cf791b21) (w 0x72619a8f970842 0xe82210c10d1dd9 0x10846a786898026 0x73426a84f302e6))))) (q (q (q (q (w 0x7244f0849282e7 0x1e94264848b0936 0x2c0b28b9f1252 0x7260a68209003e) (w 0x353c4f281630f49 0x5cc0e484211252 0x8240e684cf09aa 0x28c0d784f30146)) (q (w 0x23a42808a188147 0x8b41618c250326 0xdb41b588e1153e 0x229c56b87830ed6) (w 0x229a0b9c8d901da 0x24a4474862d173a 0x2104487876102e6 0x5ce05188d9003e))) (q (q (w 0x3b40868a351f35 0x23820e4c01f1082 0x7242bc41cd8cd6 0x2364316864102e6) (w 0x24a47b141738146 0x124e34486fc8393 0x2b5a0b9c0a302e6 0x229c7b1892901da)) (q (w 0x13ce10481650f06 0x1bf406781630391 0x28c104817309e6 0x7c0518841035e) (w 0x5ce33a89248147 0x364419290471249 0x203c48588348393 0x228a280c0ed09e7)))) (q (q (q (w 0x14040e488211216 0x3b40518209003e 0x205448588748a03 0x1b662e5893c8af3) (w 0x13cc65285791566 0x3b4280810d1282 0x13ce0518209003e 0x153c35984611f95)) (q (w 0x140627180ef0aa6 0x5ce40781731069 0x724104473f907a 0x2ae20e4c2090c0e) (w 0x154c22c86078b96 0x18b45598741927a 0x1b646d78ab88e9b 0xd8426583cb124a))) (q (q (w 0x1d663a684cf09aa 0xa9c0208bcd1f09 0x6f4033879d815e 0x3c22889210126) (w 0x154c22c887d1182 0x36423d2c5610efe 0x1e94416c6910c8a 0x1d6441088a30cea)) (q (w 0x82400f873f0392 0x13ce32080a309e6 0x11945e68f930791 0x3c049879d08ce) (w 0x6bc39f479d80ce 0x28c00f84f30f4b 0x20f400f817289e7 0x1eaa0b9c0a3003e))))))))) (q (q (q (q (q (q (q (q (w 0x50247bc7950cea 0x2a4a487c0df037a 0x86c4878ae10cea 0x23dc1628105060a) (w 0xc948218cdb208e 0x86e6c8852f0616 0xc16104892504fa 0xd848218b7111ed)) (q (w 0x249418284cf09aa 0xb1436d4305803e 0x24fc84b810f093e 0x1b6e4518821123e) (w 0x24fc84b84cf16e1 0x1b6c3bf8ab30ac2 0x208437389591146 0x5cc27980a3060a))) (q (q (w 0x20d20b9c173035e 0x95421b43058cea 0x2bc1538bcd0792 0x6f422783d70166) (w 0x114422c892110fa 0x24fc84b85530952 0x15843bf81c90d22 0x154030800f1146)) (q (w 0x1cfc49288c100b6 0x28c320801f02e6 0x12a63cf8a6c8393 0x1cfc104882d0391) (w 0x1d620e4c01f0146 0x138c1b09047021a 0x7244f3874d09aa 0x7c051873f0412)))) (q (q (q (w 0x135426483608393 0x35457c44f3899e 0x7240b989250dce 0x35c279821a8ac3) (w 0x82413e88f7019e 0x5cc39f81c90ac2 0x1cfc0d7801f0146 0x1e720b9c0a3003e)) (q (w 0x1abc49241c9837a 0x5cc46c80a3104a 0x5ce2e685088147 0xdc41618f350d22) (w 0x4345a0421b847a 0x1c3c248456181da 0x192c1c7839305b6 0x2ff418385e50616))) (q (q (w 0x255c58281f50abe 0x140216dc57d11f6 0x12460af819301e2 0x3e12280c03f0019) (w 0x1ccc734855f837a 0xc2c183852f0402 0x425c7cf862d0726 0x140405646af927e)) (q (w 0x1ccc03381bd1f0a 0x14064608271050e 0x3e7c316807d0d5e 0x1d744a1893f212e) (w 0x144428a877f0922 0x57c5cf854f0a1a 0x21743da80491146 0x1cca248c62d117e))))) (q (q (q (q (w 0xe4c14385010122 0x2cbc28685150efe 0x4347cf84f308e6 0x228c24886451212) (w 0x24fc84b90a90c5a 0x86c00f8a130d22 0x203c3398cd28923 0x132c1e582da8a03)) (q (w 0x2c4f39047021a 0x135427183610d1e 0xb6e2808741099e 0x19dc00f821b0922) (w 0x8ea10dc0a30c82 0x14544cf823b88b2 0x594492877f1146 0xf7c4aa80b28923))) (q (q (w 0xa1c39985cf037a 0x19141c9816b04e2 0xd8408684cb0d22 0x150426784d51212) (w 0x124450989250476 0x16c02a80a3003e 0x120c2fe421b8436 0x124651881728477)) (q (w 0x19dc051821b05b6 0x1d0a10dc01f0c82 0x4f406d42db93d6 0x121c5b8841b093e) (w 0x43c3489097058a 0x86c49286e70ab6 0x19b423e86ec8c83 0xd32357c1dd0f56)))) (q (q (q (w 0x3d2c0f081e5023a 0xb6e255841905b6 0x203a20cc8f70d5e 0x173449e4305860a) (w 0x7c32084190d12 0x1b9a320c21b0146 0x38dc4484689924a 0x1abc5aa84c88d5f)) (q (w 0x2494451877f0a2a 0x1a2406b80cf02c6 0x1b5a357c6410436 0x1a2406b80cf09e6) (w 0x86c35789250c82 0x2aa2344c01f0146 0x1abe06b81730ed2 0x410c184840b0c01))) (q (q (w 0x1abc4f3868f0afa 0x106406a80cf01ae 0x7c10d86410d12 0x6bc23d421b8146) (w 0x102c0d78a088817 0x11ee0d788308833 0x2494320c1af1079 0x137e0d784de8d13)) (q (w 0x1a2236bc1af0f31 0x1402344c21b003e 0xc1220cc419035e 0x10643444501835e) (w 0x86e051801f0436 0x2ffa20cc49117fd 0x106620c86fd0d5e 0x19ba344c041015d)))))) (q (q (q (q (q (w 0x17340e6466f8436 0x8f41b882c311d2 0x124c5ff41cd97fe 0x86c051866f039a) (w 0x73420c866e839b 0x3cd2051c21b0146 0x23ca0e6c691172e 0x9f46ba421b9db2)) (q (w 0x113a20cc8290fd6 0x2f341eb84670632 0x72407481870a1a 0x97c39d807d00ce) (w 0x286c23c87011cde 0x21bc468871b11ca 0x211447587eb04fa 0x20a479a89410016))) (q (q (w 0x1a4420c87870b96 0x7c42288290436 0x156444288eb0fd6 0x73445587eb1052) (w 0x2acc42241c98146 0x43c648421b803e 0x1c2410d89411e6a 0x72605188eb0392)) (q (w 0x28c00f8d211089 0x86c5408f348437 0x4210dc1c9047a 0x29ec50382330402) (w 0x3cd408782ad0e8a 0x86c38486911282 0x86e0e480a311a2 0x153c2678c1f169d)))) (q (q (q (w 0xc662e781c8855b 0x1bdc35980ef09c9 0xf7c1f186c30dca 0x250c076808d0996) (w 0x1f142a984cf121a 0x7c42288cf10da 0x116446e86390092 0x22146c1850f0a22)) (q (w 0x20a434889410632 0x28c45588eb0436 0xb8c09e834c8437 0x2dc418480db0402) (w 0x43c16284870836 0x86c384855b1eaa 0x36e051801f0392 0x22ac33a83a11051))) (q (q (w 0x2b9c47741c990de 0x400c33a866d1052 0x19d4455421b9156 0x86c0e443199052) (w 0x3cea06dc0a301b6 0x1f1444c819301fe 0x145415688cf10da 0x23ac0b287871156)) (q (w 0x36c024814d0146 0x3b43028a6c81ff 0x239441487eb121a 0x7c42280ff1156) (w 0x342426441c98146 0x154c48684cf01da 0x2214455840108b2 0x53447281c90b9e))))) (q (q (q (q (w 0x7c42280ff0ab6 0x72605180db11d6 0x22ac41485cb1f41 0x10642e687ea8833) (w 0x3fe05180ff0392 0x145415684ad1131 0x5340b187871156 0x36c05180ff0e12)) (q (w 0x11840c689428393 0xab42a9890b0a1e 0x233c43687c50fd6 0x132426780b9029a) (w 0x23ac2ad80cf01ae 0x3fc38488291156 0x63606d81c90146 0x1a4479a87690c01))) (q (q (w 0x1c2406b80d5031a 0x3fe05180db01fe 0x5942e58bdb0fd5 0x26920c6d0030922) (w 0x1d940c687090d5e 0x36c347889909fa 0x72605180ff1156 0x63438486af13c9)) (q (w 0x28c06d80ff0392 0x6bc05180ff0632 0x28e00f80a3108a 0x122c1df84951b49) (w 0x3fe49288a281b7 0x20f44218d8f107d 0x36e06d8c72831b 0x3b40868c290eb9)))) (q (q (q (w 0xab61bc86428393 0x28c2e3855910f9 0x82434890a90c5a 0x73605185c9039a) (w 0x20aa20cc5c50145 0x73407f441b8f62 0x124e2e28508839b 0x28c24ac5c51279)) (q (w 0x7340518493172e 0xe8660d83a0839b 0x31f2256c0d91675 0xab446f455395be) (w 0xab6854862d107a 0x1354279856106c1 0x17142848f5489e7 0xb6c4b6455b8146))) (q (q (w 0x181602f8e0a8ac3 0x2de406b848905b6 0x73400f82c31552 0x3dca321c71b0ab6) (w 0x3dca337c6431282 0x72425446af8c86 0x1abc854862d11ae 0x82433781cd029a)) (q (w 0x3fe321893d01fe 0x18b41568fb11145 0x28c2e480fe8393 0x73606a8da881ff) (w 0x1c5a07fc41901fd 0x1a420ddc1bb0372 0x1e92156c62d0a02 0x156c5cb80ff003e))))))) (q (q (q (q (q (q (w 0x190426f82ac8833 0x3fe07f801f0832 0x3d52156c1af1075 0x86e07f87090436) (w 0x150c20cc5c71109 0x12a63f5892901da 0x12a441485590831 0x7c42281af0146)) (q (w 0x3fc455821b0fd6 0x10661bc85388437 0x86e05185c90435 0x250444c84fd0ec9) (w 0x28a254c9e5134a 0x20a43f58fa10b8e 0x6bc10d88ab0952 0x172407f801f108a))) (q (q (w 0x375c709421b8146 0x31ec2458a528953 0x1461744df800a 0x8ee30c823a8ab7) (w 0x190e16284870c01 0x1312337c5cb0e35 0x34b2357c3af0756 0xa6c72246c38aae)) (q (w 0x1bde52e8a668db7 0x2362387cd911191 0x1f9c39fc8070b2e 0x2a6453285fa8e83) (w 0xd244f447458cb6 0x17fa1a4c1f103d6 0x31ba2ffc4970946 0x1d361d883af0026)))) (q (q (q (w 0x7623acc3790d51 0x33e41cd479d8482 0x1e9631888048f3f 0x1db23f3ca170fe1) (w 0x21b6406880513e6 0x23ee34d869311d9 0x239c44385311159 0xb401484ca9213)) (q (w 0x1c364a4870c805b 0x239c4438e591159 0x1a4c34a88ea9267 0x2566564873c92af) (w 0x25b643d8e591189 0x242c0cb80830e59 0x15e64a485791292 0x1cf24d2c949165d))) (q (q (w 0x18c43e149eb8106 0x2214316887c93e7 0x283623989a49413 0x284e3f8863b1079) (w 0x3f4a50bc94914a1 0x18ec3e14a199292 0x1ff45c788ba9463 0x22d472a879a94a3)) (q (w 0x422c732875694bb 0x11ee23d887694cb 0x2a0645a81af107d 0x2272549c1af1069) (w 0x6843bc4aa594ba 0x2b864a48c9a95bf 0x2be682581b91425 0x153a57ecc771069))))) (q (q (q (q (w 0x1e944724b039292 0x2c3672c88a68f4b 0x2afa587c1af1b05 0x3cc4ef4abf8802) (w 0xef41df8528965f 0x1d5c0da872e9667 0xa8467041bb8376 0x221c51888de9677)) (q (w 0x2d3e15989629683 0x25cc2868a0d1645 0x107a5adcb33069e 0x107e4a4854f0c8e) (w 0x9dc1398a1d169d 0x2734117808f04be 0x229443a88a30b92 0x17941bc8b5b113e))) (q (q (w 0x191e4bb834f12e6 0x20d44188e59107d 0x2a02323c50d0c8e 0x191c23d850d157e) (w 0x2a4c44e4abf9292 0x17143238abf169f 0x2afe21e879a8c8f 0x13225b6c62d15c9)) (q (w 0x14c445a4b7d97a2 0x42b438f4b7f90ee 0x2e2e0528b8a971f 0x1c6c5488a0d16a1) (w 0x28361a789730a1a 0x22ec5c8cb6d1165 0x2e2e4a48b8a9727 0x2e3c31d8be10e65)))) (q (q (q (w 0x3f843fd4b8b9716 0x172400f89cd171f 0x252445288751146 0x178c6018020973b) (w 0x10c421582a50382 0x18ec3fd40218866 0x1cb422d8b28973f 0x2a44294845b8042)) (q (w 0x14b42868b9d0e36 0x17144a48875113a 0x191c5ad889d0d2e 0x154455f90188c8f) (w 0x2afe4a488ad069e 0x2422594c5851829 0x22b40af85c50a1a 0x256444346478c8e))) (q (q (w 0x2524557495982be 0x2114316883c955f 0x25244ab8690973b 0x2f1e323834f12e6) (w 0x2f46472862d11ad 0x18b445986410391 0x255c1a789731d12 0x22ec20c88448393)) (q (w 0x72632381c90833 0x287a5edc4870591 0x251c5e34be384fe 0x7243238957003e) (w 0x6a484441c99292 0x2fae4a488770ea2 0x2b060cd81c11581 0x228c37083cd009d)))))) (q (q (q (q (q (w 0x115c2d5860b03be 0xc8c33e867b0766 0x21442c7850d13da 0xde443a87a9113e) (w 0x255c1a789731292 0x2f1a027c8ab114e 0x72445588a30c5a 0x21f431d87f68393)) (q (w 0x235c31d88048647 0x115e19c8dd28767 0x21022d5ce8b14cd 0x30a2305c6950d32) (w 0x6a46c1467b81e6 0x17ec19e8bda8dc3 0x27b65a6865b0bf2 0x21dc4408a490e51))) (q (q (w 0x236431d880694cf 0xd0c5348ce0978f 0x25242868bde94d3 0x2f7e31d871e97b7) (w 0x40b45608ac9155a 0x2b060e0819b02be 0xde45998a870b55 0xd3c4b9850d106a)) (q (w 0x2d6c45386950392 0x1a545ed4a878c8e 0x2f6e453887508b2 0x162c60486e10ea9) (w 0x2ccc44e8bdb14d2 0x2d6c43a88a7150e 0x726323850d0392 0x22b2323c8fb11e5)))) (q (q (q (w 0x1f2a0e4c1c916b6 0x154247dcd7b1af2 0x41d447d45519292 0x2a1e13e8a8291f7) (w 0x2dca542ca85116d 0x18b446c4b5b8372 0xd3c4b989a496e7 0x2274549854e97b7)) (q (w 0x1c6c5a8847317b6 0x2f6e4a48977099e 0x2e443d88b6d0c81 0x1066267841912ee) (w 0x106441a85c5009d 0x72424e850d17b6 0x106681f854e809f 0x252428684cf14ba))) (q (q (w 0x20d4612889c96db 0x133c2868b6d0eaa 0x72402784ef12ee 0x2a1c45b4b6d9292) (w 0x1d5c0d38d7d0b8a 0x10644a484ef106e 0x25dc02784ef16da 0x25240e484cf0a1a)) (q (w 0x252400f89b2809f 0x1004286879a950f 0x22745b6c877116a 0x163401f80b69723) (w 0x229c0d6872d054a 0x21d47fd85350a9e 0x13dc00f81bf141a 0x14b426789730a1a))))) (q (q (q (q (w 0x10cc218842b1666 0x2e4434b849d0a52 0x25241a7804f0392 0x2f6e55a8750941b) (w 0x252434b84cf0a1a 0x84532854e9807 0x30464a48c078a1a 0x2cb43b0867b100d)) (q (w 0x3f1a33dc9490d2e 0x2cf45968d531bf2 0xccc34b850d0ed2 0x19ec05282091292) (w 0x133c2868c031822 0x1a5c24e85290a5a 0x19ee4a484ef1722 0x13bc33d8ab50ea9))) (q (q (w 0x14345c88697141a 0x252402781c9099e 0x270c5c9889c8cf7 0x21d422c88a6941b) (w 0x2e464a38ae4956b 0x2e4443a8535114d 0x7c4a38a0d0b8a 0x25241a789731386)) (q (w 0x2cc1498208941b 0x39940cc807d011e 0x2b043fe80f31216 0x1cba560c94902be) (w 0xe6c0cd81c11c82 0x10cc2158ac10666 0x13bc44e88770eae 0x14b4294867b141a)))) (q (q (q (w 0x2b0602781c9093a 0x2e464a484cf180d 0x2524541c0a51505 0x2f6e4a48bda9727) (w 0x153c29a81a90ec1 0x1b848254c039292 0x2f6c5c88c03178e 0x143426784ef0d2e)) (q (w 0x2b0434b89731726 0x12742968529141a 0xd3c027867b0392 0x19ee58688e0809f) (w 0x23b2506cb9f1145 0x237c31685350b8a 0x25cc28688f31266 0x13c45e8887069e))) (q (q (w 0x13bc58b87669267 0x143442389771266 0x72402788bd099e 0x18ec4064ac19292) (w 0x40540108958961b 0x13bc3b381a9157e 0x22f42948ac11266 0x13c44388ad0a5a)) (q (w 0x13e28681c9093a 0x1e1c47281551d45 0x270474888408393 0x25242ac82088f0f) (w 0x25661ec893a9267 0x1e924e0c5c91265 0x1a447fd8f7f05fe 0xbfe4a4834f127a)))))))) (q (q (q (q (q (q (w 0x252444e8ceb0a9d 0x2b066128750957f 0x22d43bd8e5516b1 0x2b7c41a4b179292) (w 0x21d4382877495bf 0x2bf455f470590ee 0x20dc0d0877a95fb 0x421444e440b8816)) (q (w 0x31bc068860096b3 0x24f44d24b918992 0x24347884b9f869e 0x2e4407685c909e6) (w 0x1c6c5cf84730992 0xd3c2868a5d0a9e 0x2e42279c949138e 0x243623984c9021a))) (q (q (w 0x40fc603c71b173e 0x13cc1a7850d14ba 0x3a2431688a289e7 0xd3c49e84f31156) (w 0x1c6c5c844f3938e 0x297460390889823 0x301e2868949069e 0x40fa60ac1af1361)) (q (w 0xd3c52e8b9f121a 0x271c2868c070e36 0x2a4c6c1490d89e6 0x21d444e8a5d914e) (w 0x13ce28684f3121a 0x23aa486c9490325 0x41c0a14b7396e6 0x19c3d54c0781be)))) (q (q (q (w 0x247e4a4891e9837 0x242a60fc5c50f0d 0x141c23984c901da 0x242e4a4815f0cea) (w 0x141e4a486750a0d 0x252445d89c71f55 0x2d1a610c89d0cea 0x57c2834b47877a)) (q (w 0x21d42e290848a0f 0x3084279850d1216 0x309684288749217 0x2fda0fdc1fb11a1) (w 0x11cc2834bf78222 0x25245cd877a9853 0x19d45ce86909737 0x308460f81af1292))) (q (q (w 0x308454984f31216 0x11e450744f39216 0x13c27986130e36 0x17ec24388589217) (w 0x2f34643871b1aa2 0x3a2c363834f1216 0x13c27986130cae 0x2d1c2e285aa90b3)) (q (w 0x1a94420490b8c26 0x3b44ef4c1f8d42 0xf5607683d5184a 0x2272610c63b0ff9) (w 0x3a946f34c258a0e 0x309481f833f1796 0x2f342c18c8707aa 0x21646a884731216))))) (q (q (q (q (w 0x2a6474586c70a1a 0x13c27986130cae 0x221472c8ff087ab 0x2a9434e88ab0d3a) (w 0xb2438d85fa89e7 0x1c6c2fc4859890e 0x22945c788a29217 0x2945c7cb9f10ea)) (q (w 0x17241048aa509e6 0x11cc33b850d0ba6 0x252402783d51216 0x7c42c890a954b) (w 0xf545529001138a 0x21664a4834f009e 0x242e43b869d1109 0x89e2c682270bc5))) (q (q (w 0x2a96727869d1b75 0x14345918473171d 0x2d1c4a485c90412 0x19a44ef8cc6973f) (w 0x19fc68982270536 0x33b408680ed0c36 0x21642b585c91ba2 0x2d1c5cf804f07aa)) (q (w 0x11cc17f87048cd3 0x14344e2801f1646 0x2d1c4a4866907aa 0x286c34e88b485ff) (w 0x25241a78209045e 0x22ac34e889c8cd3 0x17245c782088e0b 0x141c43a4b8f9292)))) (q (q (q (w 0x229c7fd8534973f 0x2e3c5cf89a5113a 0x24f42868c1108e6 0xa6c2f14b8f869e) (w 0x35441f48119173f 0x1c12608c4c50c02 0x37446088473134a 0x2e3c00f89c519fa)) (q (w 0x19fc30d82ff179a 0x143449e88590ad6 0x252402783d5069e 0x1c164e2891e85ff) (w 0x251c3828ff71139 0xbfc2e682090b8a 0x2902382c949069e 0x21660f881eb0ad6))) (q (q (w 0x22144408b0510f9 0x25240af8199011e 0x229c58288a2923f 0xf2c2aa891f1156) (w 0x13242628b9101da 0x17342e2834f0412 0x35ba2aac94905fe 0x331a48fc2c912be)) (q (w 0xe741cd9075043e 0x10455b891f0dde 0x15f43aa9095037e 0x1fec45186e103f2) (w 0x21d4455889d114e 0x155423984870a0e 0x171442c83c9128e 0x143438285270a4a)))))) (q (q (q (q (q (w 0xf5417f85cd0412 0x15564a4834f009e 0x7c382c5c51389 0x25241ea82ff0aaa) (w 0x3dfc5a5898885ff 0x24322aac9b30f4a 0x70474a47a581e6 0x379c611871a923f)) (q (w 0x1b1c54c89ed067a 0xd3c1ea82ff0c26 0x3f2441842ff809e 0x2c5c205854e87ab) (w 0xbfc4e384cf0a1a 0x2c6c3bc49a59292 0x17144d28835113a 0xbfc267850d138e))) (q (q (w 0x1f0c43b49a59292 0x18b445949b3916a 0x26ce4e388bb1366 0x27b64188d230ea1) (w 0x133c28689170831 0x25b44a489c70a4e 0xbfc027850d1366 0x245c57e496d934a)) (q (w 0x25b44d9c8a1113a 0x269429389c70b8a 0x25b617f804f0a1a 0x14d442081b30f05) (w 0x26964a4854f07aa 0x11cc5a98ad506bd 0x2e6c459815506ee 0x22ec41b877b116e)))) (q (q (q (w 0x2cb450441558cea 0x5544d2835f96e6 0x1e1c267850d0cea 0x5564a482ff12da) (w 0x20d444e8bc10ef1 0xbfc267850d02aa 0x3eac45d41559292 0x252433a896d0f0e)) (q (w 0x14d4560883086ef 0x2cb48244ab7a076 0x153a560c9491312 0x25243c384cf156e) (w 0x21ec29a88c8956f 0xd7a55bcab7122e 0x25243c384cf0a1a 0x143433a8377156e))) (q (q (w 0x554293896d05fe 0x55429389b3009e 0x13c286896d0f0e 0x16ec5cf415585fe) (w 0x22ec33a8faa86bf 0x25245b685c5138a 0x66c5f08ffe86ef 0x554267850d0a9e)) (q (w 0x1e1e4a4837705fe 0x1e1c34e81c91215 0x7264a483770a1a 0x68c3ba85350f05) (w 0x252433a87878a9e 0x25244e2801f0aaa 0xbfc267850d0392 0x29920e4c37702aa))))) (q (q (q (w 0x153c2aac19b17c2 0x13cc4a484cf0a1a 0xddc17f86770a1a 0x245c0aa804f0ba6) (w 0x72402789a10a4e 0x300c5f544f385fe 0x271433a896d9582 0x245c27989c5003e)) (q (w 0x14340e485271342 0x13c0aa82ff099e 0x1e1a0e4c94906ee 0x25244e2801f128e) (w 0xbfc267850d0b8a 0x7241bb867502aa 0x271400f896c89e7 0x171442c89171292))) (q (q (w 0xddc0e484f30a4e 0x133c027850d0cea 0x2ce20aac15505fe 0x227434e84cf0a1a) (w 0xbfc0aa87791156 0x6a455f41c99292 0x22ac44e869d06ef 0x72429389170eaa)) (w 0x13c17f88a10a1a 0x15582aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,16949685320931284596141119062757670946),(15,1116998822741934174),(16,75264524597062424673362065),(22,118761685377159),(30,65289410570967669760229511),(38,136123914136696357036982884273683326713862),(39,76171292748755189823455291),(63,123615100178949695544107023),(81,74962256077494797095149662),(82,7121267441558950232111),(97,282270278373146871828672757766),(101,626472924070831977511016300697),(109,8929192518855072825478),(123,544983387358937113),(126,14351864157160289263626),(127,74960152927990713460465758),(139,117659959230615),(140,1026919683100868776),(143,76473745650139080577949864),(170,74962366929140560648749115),(176,963835197752107030),(179,102265051635847),(181,12483526811),(182,105558351282222),(185,16241778811),(188,121508115734677),(197,4243165518152600313889),(198,8929278079549934649408),(200,3210089270789955305489),(207,10470162465),(221,83572547919905),(230,133605830647955),(231,2089335797133173826439968242941962),(233,4722659247084745785361),(235,873790146729820294),(236,873792345753075846),(237,873796743799586950),(238,124804368777350),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(251,47830903496718),(253,16644874359),(254,10846928735012546469894),(255,10847144912192706764806),(260,11677712430),(261,100066833784966),(262,100067236438150),(265,8855401009271242760281),(269,74960153018066005012521054),(270,5313094682226509340714),(275,74962293209714411527741616),(285,1139544310817661106),(289,1053937981860438154),(290,1053944578930204810),(291,1053944579064422538),(321,2515266397298923014271456770277404),(339,4868293345967603203088656224075916),(340,131955757604976),(341,1080969475564880016),(342,125906967076897),(345,20273039378020927273554197639621591080),(346,72542264228620327451017248),(348,9335174031210079256727),(356,837769598330101906),(357,1089973376620331187),(358,1089971177462849682),(359,1089973376486105234),(360,1089973376620322962),(362,136902151168033),(364,102815948316811),(365,74961333780850447507079302),(373,4390680905253208326191),(383,73450397975365032823242811),(386,105565599522880),(392,1349355716731938515893365635073846723798679586),(393,16913416315),(396,136351925100664),(401,113261912449102),(420,1121522214183026840),(430,72845418363038630533013646),(431,9335137996364538454189),(432,117660630597718),(433,810742502202245148),(443,74959009202819501327597593),(451,9298239962829606625341),(452,138554707361915),(454,76171181365643983679062064),(464,7158178974346683564166),(473,128655075237994),(474,14794739153262386675778),(487,133054732394574),(490,7600923335265207566369),(493,117658214129692),(494,117661570236615),(495,113263121064070),(496,117661167575174),(501,626471110977309010840566292654),(511,2028466291749516073564784185065478),(513,1139544862251368620),(514,17115838912022843758725403590038470662),(515,62871706699349633019265160),(517,12886179873),(519,113263389532298),(520,128656552321162),(522,316949525873647335261576888346),(523,8412557569709665771688),(524,58034047728214693015945304),(525,76169189261416255499747360),(526,7383104141735320859473370535002154),(527,2596457951153937206545746238079008),(528,6752197464743073595478),(539,71334740848004539675189385),(541,139104597450925),(555,1121514516997619865),(557,2776770846142856121219335424850908481699135567),(558,927820695659610193),(564,837769592356388891),(568,139104932995265),(570,1099011914909532372),(572,1139544311555875029),(573,113262583201825),(574,8966135550998922846354),(575,12470512451469814947858),(576,12470512453668838203410),(580,117661972979858),(581,133055135768722),(583,1139547061408899245),(584,842273747377414267),(585,16242319483),(586,16174760059),(591,9150679553479170785427),(595,41209840714467895687758130748242477112),(596,76171477315281164759916679),(598,116010826260627),(602,8965959894120512471208),(603,8965959893569615552647),(611,68916704763853643288092819),(619,128657693171867),(620,136353804386393),(623,1089989321216409735),(632,9187505488733100589209),(634,869295895434641582),(636,139104933011692),(638,316948316947827720633073270809),(640,864793391291703329),(643,50583642456123),(644,16242262139),(654,58337017233056073467568161),(657,8412557571358463312011),(662,16913244316),(663,4169401061505165950993),(664,481935743771074586),(665,6825840304956765904921),(666,549504033309335631),(667,436899195593687062),(668,8965680623108684742715),(669,4280162589091381600311),(670,517963990832963609),(671,463918595744325646),(672,4464548966684519170080),(673,43433863675926),(675,9335174031211018780849),(678,1080992565912625264),(680,576514084792041504),(681,73147797450454318183530630),(682,132504104402977),(684,409871000759820320),(685,1089989317391147143),(686,1982691),(687,8117346601489736605841),(688,74960485190070318719352918),(689,37178785752499914044407826),(696,4169428084752130891790),(697,4464621008332886638617),(699,3837386685927263756335),(700,7600896307067823063062),(704,62127709175825),(708,136355549880520),(709,131957033337000),(710,74962293209714411527602344),(713,4501492001575336108111),(715,4464575972337149952047),(716,76473745632148873069215928),(724,129205167038618),(725,1121530463741739208),(726,7895891064023134167054),(728,128103306305670),(734,1085495067303846033),(735,515041091275998237371667669128),(736,1135039063399416012),(737,1080994218401956012),(746,828762948696940718),(750,1080969473349263407),(752,8855504605810728960144),(755,481935191867539503),(756,14942159963120948363279),(767,1094498969097773234),(770,1094477526070419595),(771,129205099520078),(772,133055337078985),(773,131954281291901),(774,1427417854162581457445396562946634865632149570),(775,869293696008462448),(776,409875398806396960),(784,1135043461982863577),(785,1139547061408858292),(786,869295894964707481),(787,9298262528113656627335),(788,9298276039463032750258),(800,105559962165281),(801,1094498968694874259),(803,1135043461646393468),(804,972895730301067417),(817,8929093428670369226921),(820,9150638998538911440939),(823,1859791),(828,4612235521361185701980),(829,8855491059272215289915),(832,1121523865061171369),(836,62871558931738411075223692),(851,14351864145614343323654),(852,563012083009683516),(853,14499438098204019736582),(854,14315123789751604543522),(855,14497276099),(856,14942159955973048975366),(857,15089733908562725388294),(858,15089887040847405711394),(859,3318025),(860,3186967),(861,118477903405421912725274630),(862,72544182730539139542409248),(863,14499591230488700059682),(864,3800470679781707800623),(865,517972787999858758),(866,76473708765688922161709228),(867,1139547611231617208),(868,833228057832972320),(870,3350823),(871,8855301948225745174700),(872,7084387477404552478753),(873,481935193277063238),(875,7084207325725359611937),(876,13893058683),(877,72846193216372715340259496),(878,8965991420965225054342),(879,102815746990219),(880,508960090381475865),(881,70376932450407),(882,15052993570294320398402),(883,80273610948710),(884,4169256924873861890073),(885,1089989871509561545),(886,1089951383434608754),(887,1139544311555596466),(888,1360500642486940681195683245894506461473751058),(891,623997044361407790160434364616),(893,118761685434439),(894,1080944184179867760),(895,702641815480746012),(896,1139544311555612853),(897,7932973744041330139274),(898,16644923521),(900,1116972981198831736),(901,1139544862251368625),(902,85765866651670),(903,8855468515433139003424),(904,1053922586415644778),(905,544971292731129894),(906,125903880405126),(908,6899906537966760255622),(909,1917155),(910,1026942225639629000),(915,47832447057946),(920,1139543762806513837),(927,72542264336717712684630063),(928,72542264575413443891830834),(929,684627416971264024),(930,616567893005251421378190950552),(934,133603750527158),(935,481939042305957930),(940,4612194984015327404091),(948,1859759),(949,129205166907531),(953,508960089509019662),(964,138548935098401),(965,1026942225236975816),(966,4722659247085215547417),(968,819735405792378934),(970,837749804301860922),(972,864771402066083904),(973,50583642390587),(974,8670843515787013144710),(975,9187505475536813293703),(977,927821796849270862),(978,30238717460505),(979,963869287847886934),(981,80273610948698),(983,869293694867210286),(984,563003285842886688),(985,48384350666807),(987,4243165518152532975642),(989,8929174493463661822102),(991,3948067152569081397327),(993,576525630670856271),(995,1121523862846480534),(997,1135006073687965820),(998,70376932425807),(999,1139547611030290645),(1000,139104530170037),(1007,9335174027911947329752),(1008,139104530301109),(1009,1139547609419415733),(1010,1121502422369640615),(1011,9150449851754151936057),(1014,7121271933611154989070),(1035,76473524077542662844252320),(1046,2596450523211174877942812047171616),(1069,11678310537),(1078,623992508675596551167242788890),(1094,9187347844052431462534),(1146,783705507583754289),(1147,837749804301860987),(1148,508960089509019718),(1149,9298028294199628144764),(1150,1026942225639678146),(1151,1067448780742549642),(1152,26391433527313),(1153,4722659247634904252433),(1154,4353895526037841174575),(1155,136347026006112),(1156,9298212968720438624282),(1157,136353267327054),(1158,2147696662),(1159,55616380669045303061651592),(1160,12550815771),(1161,102261024579611),(1162,806203161198420015),(1163,8412692696941886718105),(1164,76171514204247570341306537),(1165,576514084523606048),(1166,53332220182593),(1167,106114617417873),(1168,1080943082252017745),(1169,1094503366674235538),(1170,576527830633734238),(1171,68725584314397),(1172,8965959893570152480902),(1173,8412670175645416308881),(1174,463901001410535466),(1175,94011465785382),(1176,4464621008333423632416),(1177,783676368243613728),(1178,38690090871222505516490808),(1179,55617339760076063580045335),(1180,4169401061505165893649),(1181,8412683683694915035271),(1182,15704998011),(1183,14362288247),(1184,16644751479),(1185,50031738748942),(1186,136353804632183),(1187,16644489335),(1188,95),(1189,481917598943272974),(1190,12886081569),(1191,8965991420966902775942),(1192,1135043461982617785),(1193,508942495175229478),(1194,118211527385238),(1195,136355549028477),(1196,8412683683695116361863),(1197,423368603690278926),(1198,118211795427475),(1199,837771247731761298),(1200,139104596893867),(1201,4722929468561154310176),(1202,6899911046516069245103),(1203,1121523864993988761),(1204,1139547611231568050),(1205,9334921798841869369497),(1207,1085473625417785504),(1208,105563317870616),(1209,16912957563),(1210,105565599572026),(1211,16913006721),(1212,12885958746),(1213,707150362641645626),(1214,1134987379708313724),(1215,80273610948704),(1216,1121529362552316105),(1217,1139531664957218976),(1218,7121285486199667286183),(1219,16980418780),(1220,1117005969500332110),(1221,106114617548960),(1222,9150548936445525671993),(1223,1135024766056366199),(1224,1117010367546597430),(1225,1121530462063755417),(1226,9187573042176412975271),(1227,134156727894211),(1228,132504104575136),(1229,14315123807345938333762),(1230,7121285487298574753916),(1231,4464548966684787605536),(1232,2072805),(1233,76171477310785264867475506),(1234,39881018525341956346688527943133266008),(1235,133606032556210),(1236,16309330098),(1237,102816283844747),(1238,106115221495975),(1239,14430003350),(1240,1116998272918937664),(1242,132504104665263),(1243,1139547611231699122),(1244,136352327803005),(1245,70376663900251),(1246,9298028305192797995054),(1247,1139547611231748312),(1248,1085417543277436960),(1249,16913465473),(1250,16644964481),(1251,16644571265),(1252,136351656714294),(1253,9039931532844889342146),(1254,13825851438),(1255,963870386621186074),(1256,12550594707),(1257,783706608773414958),(1258,1053905541636317280),(1259,1080959577744744497),(1260,10469769243),(1261,16644055142),(1262,106115221364881),(1263,50031738748950),(1264,95668787273862),(1265,16242098295),(1266,7932942225442417565830),(1267,12483256422),(1268,16711983288),(1269,1134986279256711183),(1270,62266763944478182814187598),(1271,16912711773),(1272,562985691307573277),(1273,4722911477254536683575),(1274,1116994424628682904),(1275,97866870423610),(1276,6494024117452704669832),(1277,623997044361407767068206882996),(1278,100061598310439),(1279,36876591452328370553446455),(1280,6604483882421530288226),(1281,65289669010057027776749704),(1282,97309933518862),(1283,102816753819802),(1284,136353267245134),(1285,481917598876090382),(1286,12214788186),(1287,139104597213340),(1288,97309933486094),(1289,105565331054656),(1290,1053944579265749130),(1291,4501487489728901693519),(1292,9150449851752541798464),(1293,9150639005139001606187),(1294,463901001343385614),(1295,463901001410535438),(1296,4722911454162376327200),(1297,4353895502947090317359),(1298,4243215040154167599151),(1299,833230805940977702),(1300,76471679376112044857458838),(1301,531455546046693401),(1302,139102986346675),(1303,1067420189077553226),(1304,4722848424660730241079),(1305,45943645788899282629476374),(1306,1117024663345430617),(1307,806209208243904550),(1308,1080977169931051089),(1309,113811668656262),(1310,873801143456866438),(1311,1080943079768596527),(1312,9335151513212546351272),(1313,7600896279579227062294),(1314,1103501219409182857),(1315,972895730905194646),(1316,4612194978517701885969),(1317,8412710712439907877058),(1318,936862535503896711),(1319,972895728220422279),(1320,9150404786069051277406),(1321,968389382498336903),(1322,119311374540934),(1323,1116998273120706712),(1324,7084387452663326171179),(1325,133055471313042),(1326,8855301899841528610895),(1327,4464580493531110973495),(1328,463036122690466711801891700758),(1329,544971292731113504),(1330,10201727009),(1331,72543149884023190743269408),(1332,1121515067424448672),(1333,128655746359360),(1334,824256600021844102),(1335,6641625096038661234721),(1336,4722929499351238410332),(1337,6383294111765882896523),(1338,9150454355355659141272),(1339,9298280542513307254996),(1340,40377896820013243709394736621514317862),(1341,1094477526070509718),(1342,508932598966394894),(1343,64682844520629929244934158),(1344,128655746220065),(1345,8670839009985476436062),(1346,1080992561818869856),(1347,1116998819050872928),(1348,139104060383445),(1349,131957033336999),(1350,9187568552321285021865),(1351,1121502422369714342),(1352,133605831188693),(1353,105559626563617),(1354,553978492321464352),(1355,1121530462063894697),(1356,136905573990569),(1357,118211594494102),(1358,819750799357165583),(1359,131957099815024),(1360,8154384215269987958920),(1361,7158165463548002771082),(1362,1116991675178483841),(1363,47833118097433),(1364,1094498968359362743),(1365,68727597850718),(1366,68727396376667),(1367,4612167954171159003215),(1368,100616656593031),(1369,549504033309311041),(1370,1080977166776877137),(1372,113262180917326),(1373,64986588856281901023961222),(1374,106115221397657),(1377,481935743771074589),(1378,4501487493027436552234),(1379,134702725243050),(1380,43432856993809),(1381,423370802713567254),(1382,1053937981860438171),(1383,62125561430033),(1384,4612167956919938048026),(1385,1099011914909311159),(1387,53332421091350),(1388,510087516549287947589281857583),(1389,436900846203650065),(1390,423381797829787665),(1391,105563585986593),(1392,68727396507707),(1393,94018714427538),(1394,70377133752411),(1395,8966176068551893532811),(1396,6862873409089941487648),(1397,6862837365446495436822),(1398,869295894494970001),(1399,75263602093177718186983494),(1400,75264524470951738831388840),(1401,73146875104243433854058664),(1402,38690238463189494440665179),(1403,8633508604499112353809),(1404,7084369463007519711265),(1405,85217989885977),(1407,3579091739248066830368),(1408,55616491349509745386070151),(1409,576514084792107040),(1411,497712046973484638866670493838),(1412,109413085282471),(1413,76171514204273408931692711),(1414,1135007169977966695),(1415,508960090381475905),(1416,47832447057934),(1417,842270998330048658),(1418,118761685926023),(1420,6825871834553210798184),(1422,1049444827861950624),(1423,423374102255026193),(1424,74961333870937287085834423),(1425,7969961829224957935810),(1426,9039481125597648617564),(1427,76171477324280667164786862),(1428,1121528812863414441),(1429,828762948696916136),(1430,38689795628729639025442895),(1431,409860005374984217),(1432,616549754653358691810852618290),(1433,16913244361),(1434,4243215057748501389391),(1435,64383048328715367900954771),(1437,1121528811319795872),(1438,1121529913046130869),(1439,1121502422369616022),(1440,76169927270808935547494455),(1441,1094503914618151085),(1442,1139547611231781084),(1443,14832705692),(1444,75264598406563314047271062),(1445,481938492550144029),(1446,1121530462130938039),(1447,12885639201),(1448,9298276039463033012434),(1449,544999334170386520),(1450,8006463442074871758880),(1451,1121530461929537689),(1452,1080914494144241696),(1453,4612122903329330561049),(1454,896278454763905098),(1455,563014832191529054),(1456,65289927187904618969759894),(1457,4722875442959758254112),(1458,56523849657364992278356050),(1459,53328461643798),(1460,4501442453732627988506),(1461,576527828821663799),(1463,576527829425700919),(1464,1094493471136735379),(1465,136355548946544),(1466,436899197472923677),(1467,123315045737123898500644930),(1468,133605831123122),(1469,544983388030165042),(1470,534855082268661278025188073546),(1471,8634004020802041372698),(1472,123617277192009961460531234),(1473,14564352151),(1474,1053937981860438159),(1475,68727597654071),(1476,12507189738243388162054),(1477,596745435510014937464342061072),(1478,76171514204273408931684519),(1480,73450582442805770187129014),(1481,1058452027586117729),(1482,136902151168160),(1483,133603213631642),(1484,116009685147786),(1486,136352327721024),(1488,118761684787223),(1489,423388394899611662),(1490,49483862368327),(1491,833236304170188832),(1492,576523981135003707),(1493,4464643554371925901368),(1494,972895730904776839),(1495,138550679920694),(1496,106115221397649),(1497,85217990074400),(1498,1121529913046376658),(1499,968389380350853254),(1500,4243174525901812154442),(1501,8633486101896286035982),(1502,118211594018951),(1503,16980541533),(1505,53332421091342),(1506,63775338472162517446254671),(1507,131953610121328),(1508,1094477526137757862),(1509,1139547611231772898),(1510,9335079443521531822237),(1511,9335115476166841483421),(1512,136355146293354),(1513,70427898814747242860322966),(1514,76473450448206100000424093),(1515,1121529913046393045),(1516,128655075270710),(1517,62265288096865894993166414),(1518,1089989871509602502),(1519,819734305005428752),(1520,132504104468625),(1521,4169428061659701846030),(1522,824258249557745814),(1523,8295738284802350148030596496154642),(1524,1103448436743397464),(1526,3948026620171965292558),(1527,833234654902837280),(1528,869297544769151130),(1529,8117288054694580723851),(1530,38689795628729639025369120),(1531,972895730502393991),(1532,136902151168176),(1533,1139544862318362829),(1534,8929061901822569136274),(1535,131953878589552),(1536,9187505488733838868674),(1537,4868154677338471422051116882001999),(1538,9298280542513911234761),(1539,65289927079803932852248712),(1540,1121523865061171353),(1541,139103993299117),(1542,139104932823221),(1543,1089973926376145066),(1545,1121529912375042229),(1546,9150449851751937613857),(1547,65288746528717261354746001),(1548,1103514961828012178),(1549,5792935244414451761242),(1550,8006323828837021392928),(1551,131954281291873),(1552,100063544926304),(1553,139104597401773),(1555,8892393620597372199057),(1556,116004651491387),(1557,1116992773347090489),(1562,117269494144196338226946082),(1563,14942272563556993163270),(1564,122105197422654854925770786),(1565,1121515067826962569),(1566,819754099772031030),(1567,4501442453182267760666),(1568,133605831155925),(1570,6863008500583537836054),(1571,119311374639250),(1572,133603213615274),(1573,869287647553724561),(1574,106115020095641),(1575,106114483224721),(1576,133603213394067),(1577,62871485144761566481203340),(1578,990879889489027212),(1579,1121529913046163637),(1580,12550750355),(1581,1067478468093370536),(1582,869296444452053046),(1583,1026923531458674856),(1584,5387070839946763657315),(1585,7933036814230610911367),(1587,8855306450726129352848),(1588,4501487493026295537711),(1590,873796744135131270),(1591,8966135548799832473746),(1593,968389382431228038),(1594,16616688737389691836617105506075492358),(1596,1053944573828915243),(1597,968391031765778567),(1599,8855274904080005603375),(1600,15369437304),(1601,7600576528956774875223),(1602,132504104665261),(1603,128107534688406),(1604,1053939631262097546),(1605,8744666513181148037259),(1606,9335169523211398766746),(1609,6789226060323517489194),(1610,100062000963623),(1611,36876591452328371157786674),(1612,9335174031210079281335),(1614,113259361722383),(1615,6715299442756503732238),(1616,508960090113040416),(1617,83018429882400),(1618,423381798836502550),(1619,55011733035061281728880672),(1620,508942495175196686),(1621,48384350765111),(1622,1099011914909556950),(1623,7674710322558048206881),(1624,73146875104243433854083246),(1625,106115154485408),(1626,117659958960218),(1627,1135039056150757441),(1628,927847080649941007),(1629,8929021365024385925136),(1630,1089970077414260850),(1631,8412584591307564245127),(1632,73147133340642768407642226),(1633,564559297937638673671957897362),(1634,837768498281513018),(1635,98967590600794),(1636,85768349687833),(1638,1085497266528452713),(1639,864790096045736000),(1640,9298276039463032791218),(1642,121510397894802),(1643,9003105604190109843602),(1644,1067481768238899372),(1645,102264246067216),(1646,102816753819818),(1647,833262149740863630),(1648,1121502421899878560),(1649,76171477315285562806427822),(1650,594269251760900024081905549337),(1655,132500815208463),(1657,8966086007002491936902),(1658,9298212957725321977899),(1659,968374537145409671),(1660,9187505475537685807239),(1662,1974499),(1663,435806883542358030672054009992),(1664,102816216883354),(1665,76473561182699992212930731),(1666,76473413397078220452782240),(1667,7195099482442733838508),(1669,1022384192871030826),(1670,134156727574675),(1671,7969961829223346929810),(1672,6494042137350181625991),(1673,9335115476167445512386),(1674,1121530463741477031),(1676,65289410570967669760229521),(1677,436884901741330464),(1678,139104396075228),(1679,481935193277063182),(1681,436899747295928345),(1682,136902151110825),(1683,139104597450987),(1684,927820691297132586),(1685,8892357580805304238225),(1687,73147982048515389874880712),(1688,9187505488733570433170),(1690,111612913737874),(1692,128106997809320),(1694,74959009283906837427200087),(1695,1121523865061171383),(1697,1053921486031511568),(1700,134704335896755),(1701,9298212923638247186507),(1702,1103483076057931942),(1704,8597155634079757615298),(1705,106115221545133),(1706,8929061902373466046630),(1707,1121514518809747640),(1708,963853889583710222),(1709,136904567341208),(1710,7158178969947227742342),(1711,136902150955161),(1712,896308694488260742),(1713,8855364996965891448886),(1716,7121262966551994310710),(1719,65288783476248604570755208),(1720,927841582420713487),(1721,15369650290),(1723,616555801939071663091001532552),(1724,106115020071065),(1725,106114214731921),(1726,562985691509030944),(1727,517963990832963606),(1728,1425454),(1729,508960090381475872),(1731,67078129066081),(1732,4612235521359776063517),(1733,4501523517975896342554),(1734,4722803382617142591520),(1735,576523981403512926),(1736,508942495779250208),(1738,9150454355355390812312),(1740,73146875099735434166681735),(1741,106115154485424),(1742,9298086833846011830353),(1744,968387179649744979),(1747,101167351849095),(1750,9187577558970179969174),(1752,1135043453861634153),(1757,1116991675178483832),(1761,819740354534367366),(1763,995384038738034832),(1764,1121528811319910573),(1766,1053945129424298158),(1768,132504104657065),(1769,968375087236792473),(1770,995354347628519453),(1772,139104395952301),(1775,8965959894120512495790),(1776,842274847426166951),(1777,56524108186546687029100686),(1778,10470252679),(1779,124806650757288),(1780,8412557571359201657000),(1781,1026919682631073959),(1782,8412526040113757872262),(1783,9298249016208954138736),(1785,4746470121423339370177796216602652),(1786,869295894897713319),(1788,136902151102633),(1789,111612980969628),(1790,4612194984015663161404),(1792,123615100178949695544115210),(1793,4612194984015327404061),(1794,6899906541816393212043),(1795,1090000867967975594),(1796,68915893003520062491336849),(1797,133603213631658),(1798,106114684526737),(1799,842270998262947987),(1800,896317493198766215),(1801,1094477526137757831),(1802,68915671629080378624761991),(1803,1094498966681591986),(1804,8412710711340798935190),(1805,9335169523209788121261),(1806,626472622319213125292392915116),(1807,995384038737985674),(1808,1139544862250885292),(1809,136903225057464),(1810,623997043402050974995499638963),(1811,842270998262898835),(1812,842274297670353043),(1813,76473708765688922161709233),(1818,1117025764601946224),(1820,9298280542513306992820),(1821,1121521114201645228),(1822,810742502202212376),(1825,102816082665619),(1826,1026919682631098536),(1828,927840490828922958),(1829,927841584031326247),(1830,702613222875987982),(1831,98967590600800),(1832,26391433494545),(1833,1139547611231748280),(1834,113256879095883),(1835,481918149437243418),(1836,481935743771074619),(1837,1974318),(1838,837755298705260571),(1840,16241836151),(1841,117659959230487),(1844,98967590600806),(1845,117660227911766),(1846,1116992771199459367),(1848,43435675926542),(1849,1139544311555645621),(1850,463918595677175822),(1851,36574359938862522055385113),(1852,1121498024188764299),(1853,134703060787329),(1854,113256140496911),(1855,43433930907686),(1857,138550948364315),(1860,8590934134),(1861,16711983320),(1865,83569729347617),(1866,106114617442449),(1869,1099011913835569335),(1870,972895731106341011),(1871,124806113878154),(1874,1139547611231772845),(1875,828762947891437703),(1877,102816619405459),(1878,138552827404374),(1881,14351864159359312551942),(1882,117659489091670),(1883,117660629778465),(1884,1094498968627724434),(1885,2434136767347830231678982132613144),(1886,8006850760438381666336),(1887,64684652625860011387723862),(1888,7896075754493575372886),(1889,1121529912375124149),(1891,58337496888945382551404692),(1892,8966135552648190288023),(1893,64684246671374755394920582),(1894,121510196510876),(1895,508942495779258400),(1896,117659489140822),(1897,139102986281131),(1898,139104933011676),(1899,9150553451042148909206),(1900,4612194960923368480800),(1901,64684246648837509428469798),(1902,139104530170069),(1903,136902151151776),(1904,70376932302903),(1906,43433863757862),(1907,950361788171845811),(1908,139104060121269),(1911,977343248056573984),(1912,76473745663674069454094493),(1914,65288746582760457151651976),(1916,16913350779),(1918,4612235521361185693788),(1919,391843407305375761),(1920,68915671624574580175495336),(1921,102816082534539),(1922,680106771759169623),(1923,9150404781668655431706),(1924,1026937276696379469),(1925,47832514355250),(1926,551288010367875723304795123988209699241990),(1929,1049431081818857606),(1932,1135007169910759478),(1933,131950053400672),(1935,12214788183),(1936,73147982048501094344409238),(1937,9187577548526832779416),(1941,1139547609419391129),(1943,9335174031210079502548),(1944,75263602025642968384438417),(1945,8412526040113757782171),(1946,16644980855),(1948,128651115626587),(1950,1089999766509543502),(1951,8855256872091256094734),(1953,128656685883470),(1954,1053912689468506191),(1955,614073270923579871696223854624),(1956,114905475383361),(1957,7158165463545855164550),(1958,8412544060560386654376),(1959,7600923328665922953231),(1961,4722929486155488034848),(1963,1134986277444886544),(1964,409870999954391069),(1965,85772310036623),(1966,131951865233435),(1967,8412557569709464420506),(1971,117660630130774),(1972,316941969976585272188394233888),(1978,76169927045596515364372512),(1981,453131393819343972443988688910),(1982,432388998896672800),(1984,7600923351755667136544),(1985,256731570193645609),(1990,8929151952371149709393),(1991,12483518599),(1992,66498483964537087903039633),(1994,481920898216353809),(1996,68915524037108442636550294),(1998,463914196019839023),(1999,1094492919233421465),(2001,842270992692076576),(2002,842259452384034912),(2003,62870046285209169762017416),(2004,8255176763),(2006,70728875638824266594115638),(2007,1121529912375025817),(2011,8154420235271450837128),(2012,133603213615258),(2013,13087326310),(2014,138554572234864),(2015,9150512902143969075257),(2016,14362787959),(2017,4169401059855294529565),(2019,1080962878159519856),(2022,9003105606937009922230),(2023,9335174031211085889705),(2026,1121529913448792245),(2027,105561371598912),(2030,1026919682966642856),(2031,12214788211),(2033,837755299107913761),(2036,1089999767046414422),(2038,7933045820878902190230),(2039,55011880658555117379379254),(2040,8633945489401927565418),(2041,508965587872505873),(2042,73450656274817509529845928),(2044,1116992771736944734),(2045,136351656632410),(2048,1139544862251368629),(2049,136355146326136),(2050,8633724803123037986842),(2051,15704481894),(2052,106114684493969),(2053,9187523499831867146419),(2056,837748702038147105),(2058,138554572284001),(2059,8855491099955487432747),(2061,1135043457754038391),(2062,1080963428250927248),(2063,927843781712404495),(2064,128650847346794),(2065,837755296490455054),(2066,9298276008122253246514),(2067,1116994974384054330),(2068,138548129783824),(2069,8389615718),(2072,66800715464475091397607563),(2074,7121240442505469853848),(2076,9335174031759029764248),(2079,105563317608481),(2080,85772108308513),(2081,16241868923),(2084,1117024661198004336),(2085,100065759649816),(2086,133051108515864),(2087,102266796204086),(2091,9187559540725594644648),(2092,391856601444909081),(2095,9150512885652569923662),(2096,9335174031208804188328),(2098,5030547658946294225975398674169888),(2099,1139547609419407541),(2104,9039994585989189886150),(2105,131949382230128),(2106,106114483200145),(2109,1121502421430018193),(2110,869295894964707473),(2111,133057014063216),(2113,133054732361806),(2115,43866308891222801248818069028651270150),(2116,5030631855189759344536765025976352),(2118,1085473625350676640),(2119,14362271834),(2120,684603224963620951),(2121,927820694115704847),(2122,8855364976074700480550),(2123,16241336439),(2124,72542633163501801642131488),(2125,54407565547911714012545164),(2126,864726316786909206),(2129,6789212565475876470904),(2130,869295894763380881),(2132,136351925067834),(2133,927843783054458902),(2134,132504104444049),(2135,106115221495953),(2137,626472924476817994559859818664),(2138,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xecc1918bc50bf1 0x283a0e4c9490e36 0x55430982ff093a 0xa7c67044f3809e) (w 0x21664d08bcc8f0f 0xbfc0aa84eb09e6 0xeec294404f809e 0x184c59041558772)) (q (w 0xeec3a685f902aa 0xec41db83af0756 0x211a027c34f009e 0xbfe4dc88f30d3e) (w 0x2c9a279d0a90f85 0x20fa3a6cad30586 0x1dc24b6c8310f86 0x26ce418883f1586))) (q (q (w 0x26e653d8a4f1251 0x293e64e85dd04bd 0x208c40a8dd51031 0x178a55bc04f0ede) (w 0x239255fc58d163a 0x3be47444ac18f86 0x191e4ab86469587 0x3fe24abc9491ff1)) (q (w 0x1e9256ac9490c8e 0x2d04406419d833a 0x1a6441a4afd91ce 0x7e438f4b05915a) (w 0x8cc08c4b178e66 0x3a746874b1b857e 0x2c8678186dc963b 0x27b643b905f13d9)))) (q (q (q (w 0xdaa56dc94915b5 0x294258dc36d1636 0x25240ca4a519292 0x208c4f987ee832b) (w 0x2ce64a48b7c964f 0x153c0768b41899e 0x17c0b181d896db 0x206a5bece0b172e)) (q (w 0x208a5c7c80f035e 0x255a5cdc81509e6 0x1c6c3a682ff1df2 0x13c17f85c91736) (w 0x329217fc71b1522 0x1a6440d81af16da 0x20ac40782090802 0x13c28688151046))) (q (q (w 0x1a664a485c91df2 0x22d44598a310ff9 0x2db6191869092af 0x14125cdc94912ee) (w 0x2d5459145059292 0xecc200850508e6 0x255c56185059292 0x2b0e4bb8ef91736)) (q (w 0x2d564598f9d0ff9 0x2b0e599850d1585 0x6bc5408a310fe1 0x2b0c23d89570c82) (w 0x2e0c5a44ac392ee 0x26e40888b7c9693 0x2b0c1618aa91692 0x14b417f85c90d32))))) (q (q (q (q (w 0x249445542ff8e36 0x1a664a48b051146 0x194c1b4824d0bc5 0x2d245948cc7096a) (w 0x1fec1618aa915a6 0x10ac21885c91dc2 0x2c1434c8c570a52 0x2a4417f88191146)) (q (w 0xbfe77c804f0e36 0x20ac414869309e5 0x13ce02788151046 0x1a664a389c30d21) (w 0x172477c84f319c6 0x8456c44f39292 0x824200881b0a52 0x24964a488151046))) (q (q (w 0x25243fb895b0ea1 0x2b6661088b29587 0x32745618e890a0a 0x1a5c443450594ca) (w 0x357c64f4ac390ee 0x36745f64b059292 0x2b0c582869711ce 0x82464e8a650a0a)) (q (w 0x2ccc6af8ef90a1a 0x1c6c54885290042 0xbfc29684f30b92 0x374457840219292) (w 0x1c6c54889250042 0x14b402785c909e6 0x424c50f402185fe 0x10c41138271054a)))) (q (q (q (w 0x1fec59985290856 0x2a442e487db19c6 0x8440c871b1146 0x116a279c2ff009e) (w 0x2a4444e85290d2e 0x21d445684f30e36 0x14b428682ff0042 0x58c0ee40219292)) (q (w 0x116e22c88e085ff 0x253c0b181d906d1 0x14167818b2109e7 0x1fdc3a881b90dd1) (w 0x249643b88311102 0x116a17fc16505fd 0x252422284430802 0x2384370875e888b))) (q (q (w 0xbfe17f836a88b7 0x116a582ca851179 0x594279445b8a62 0x329a298c6dd09e7) (w 0x20dc3ab81a71292 0x2aa220cc9250832 0xd2a590c2c31692 0x299c4434b49837e)) (q (w 0x22dc47a821c94cf 0x28e480a8550843b 0x66c0e08a67043a 0x8b402b82bf2136) (w 0x14c41b68c5106d6 0x13ce6c08d5f09e6 0x299c0e08c4f0f3d 0x21dc43d87510352)))))) (q (q (q (q (q (w 0x8b410e479f9abe 0x8760ba81c106da 0x2994533c14d0329 0x33e4126907506da) (w 0x23c10e839d0736 0x154210ecd5f1162 0x14340cd81c11472 0x534644836c9737)) (q (w 0x40545cd839d08b6 0x13cc001879f043a 0x8766c08d5f0a1a 0x20544118aaf1055) (w 0x12a47fc445b8a1a 0x1d347fc44a98a0a 0x191c38d84a889e7 0x13c22d84f31292))) (q (q (w 0x843238ef90a5a 0x1c6c5488b5108e6 0x2d7c456445b9292 0x22ac31688a7114a) (w 0x8422d88a31292 0x1434587880e88b7 0x12a640d8825102a 0x13ce34a8a310fdd)) (q (w 0x8246a98df91989 0x13cc1998b3d014a 0x208434a881b0952 0x2054411882b104a) (w 0x211a254c9490e36 0x762279c60b196e 0x13cc5b6460b847a 0x17d42d5479f9292)))) (q (q (q (w 0x3be40e44aaf9646 0x1f0c5e385a7164a 0x300a0e4c4f31df2 0x14d2592c8b50766) (w 0x22f44068b3d8c76 0x2c940e488df11da 0x13cc77c84cf09de 0x285c1d98aac8393)) (q (w 0x2c8c57e847312ae 0x1e7c2798b330392 0x143477c802108b6 0xb0c67b8b7c8393) (w 0x12a40e485d109e7 0x13c296802108b6 0x1e7e0ba839c8393 0x14146fc8cbf1636))) (q (q (w 0x14a41e281c9043a 0x14b402784a918ae 0x116c38d8a910042 0x13cc59e87fa8393) (w 0x21d477c852d113a 0x20644518021114e 0x842e8804f0392 0x1a420e4c5cd0043)) (q (w 0x20a434989732152 0x8764a4804f1056 0x116e40d86d115d1 0x2b54254c5c50041) (w 0x1b4618b8a7889e7 0x20344798db103f2 0x199c7de884711be 0x251c323820909e6))))) (q (q (q (q (w 0x13ce4a481c90952 0x29e624b849d1645 0x2a4645e86e10ecd 0x40a234cc9490d31) (w 0xa646c18ad5835a 0x6fc55e839d133a 0x221c45e86e10ece 0x143434c86671f7a)) (q (w 0x14b410e84f30952 0xf141e3852889e7 0x2ba62d08e0a8d33 0x845998a790e9a) (w 0x125c2518e9a8e9b 0x7243a684f295fb 0x2dbc3f741c9843a 0x25dc02789731042))) (q (q (w 0x25245b2421d9292 0x13ce5918aaf08e6 0x1d3646c81f9100d 0x13cc26784ef0831) (w 0x252410489770a1a 0x2c8c2f885aa8833 0x17c649785a289e7 0x360a497c27d09e6)) (q (w 0x13bc4974b258372 0x20340fc8b250ece 0x221c42388df117a 0x171420c86671f7a) (w 0x109421881c90a1a 0x14a410e85cd0412 0x25240108b3314f2 0x171429a8824843b)))) (q (q (q (w 0x20843f7881b0c76 0x84027881512e6 0x5d453480068833 0xda41b581d90472) (w 0x16ac55784870c2e 0x24be3b585c51646 0x22da534cbdb10ed 0x23d2557cbc71806)) (q (w 0x2cb45aa82711c1a 0x2abe4a48a69155e 0x2c9680a8f1b1179 0x199c7de8a91110d) (w 0x24bc2678b25155e 0x10646af85c50412 0x14b4286821d0b9a 0x1a640108b330392))) (q (q (w 0x2c3c412421d9292 0x2054407881b0952 0x168a20cc04f0a1a 0x13cc5b881110f3a) (w 0x2ba459044a99372 0x10942188b330952 0x2bf429485c50b9a 0x72601081c9043a)) (q (w 0x360c41244198832 0x206c34b8a828953 0x10640e489491056 0x726010804f043a) (w 0x21d428685c514b9 0x8760e4889d0042 0x331a20cca2b0ea9 0x41d44ee83411af2))))))) (q (q (q (q (q (q (w 0x7e437090950eaa 0x17342e287db114e 0x87444e88a310ea 0x1fec010852d0a1a) (w 0x15f436844f38392 0x1a5c052469983f2 0x22742e687db043a 0x840e488ad09e6)) (q (w 0x28c441040219292 0x20644ba81c99046 0x87602787ef102a 0x206c414869d164d) (w 0x13ce02788151032 0x11c441286a10391 0x2064010821d09e6 0x13c40d87ef102a))) (q (q (w 0x6bc2e284a88393 0x72440a850d101e 0x2f0a10ec04f1036 0x20642e68209203e) (w 0x2524027876f1036 0x4a40bf44a98392 0x2b44aa805b09e7 0x9841388397016e)) (q (w 0x104603879500ce 0x25646c181ad0e42 0x1b843a481bf09da 0x209441081f9203e) (w 0x14342e685c50412 0x206c0e487ef102a 0x13c40f8bcd0a4e 0x2524010821d0952)))) (q (q (q (w 0x8764d988348393 0x22aa254c08f0329 0x252456e479d9582 0x24be58e86008fb7) (w 0x1bc24adc94912b5 0x10541f384db01f2 0x25244cf854f0326 0x21d4442877502a6)) (q (w 0x3e643b8f4310f2 0x298c1388ccd0da1 0x21f472583d50327 0x21dc41888850fee) (w 0x20fa1f3c947138e 0x1fea20ac7810366 0x3d643c044db9f5a 0x7e40c9454f8f86))) (q (q (w 0x8742a788ab1146 0x8241f384db0816 0x14344a389c70b92 0x11e429584310856) (w 0x64e4a480210e36 0x21dc3fb83d501f1 0x255a07cc9c70956 0x1f0c35e421d938e)) (q (w 0x2d644a389c7043a 0x1f0c20a821c87ab 0xf5456f8947138e 0x14342f2819301f2) (w 0x64e079854281f3 0x8767df8d911101 0xf7c013802d1541 0x158c32643d58996))))) (q (q (q (q (w 0x2fc1ea84cf134a 0x9cc39f82f301da 0x288413885dd04ee 0x236445b831703f2) (w 0x271c4a3850d11d6 0xf9e6c188ba87ab 0x13c28683d51262 0x1ff21eac21d168e)) (q (w 0x8741ea82b5856a 0x173429582090b8a 0x2d1c07c850d14f2 0x42621eac40b1292) (w 0x20dc418850d0b8a 0x3e41ea840b082b 0x22ec49888b681f3 0x229c3e188e087ab))) (q (q (w 0x251c7a1869089b7 0x19c298454f9292 0x6f40208959016e 0x3cc39a89550ebe) (w 0x150c138827b01da 0x25242e482091442 0x256460d80b68a63 0x1d540de8041090e)) (q (w 0x3cc39689551c32 0x150c138827b01da 0x149c29887c31442 0x844d08bcd138e) (w 0x1e744a485c90412 0x251c07c89c70a9e 0x256428245318392 0x153e10e89ed0fae)))) (q (q (q (w 0x271c28690891e89 0x24c426d464d9292 0x136c5fa88ea89b7 0x2564282820907aa) (w 0x1434298854f0c9a 0x26845e689c70a4e 0x251c01080f90392 0x3eb43fb43d59292)) (q (w 0x271c4a383d50ff6 0xdbc157873e87ab 0x256437e824102ca 0x3cc70c8761090e) (w 0x136e498854301da 0xad21f3c3e711d5 0x82410e83e709b6 0x14341ea85c50b9a))) (q (q (w 0x7244d08bcd0a4e 0x8764a4802101f2 0x11ec31881af1e89 0xf560d788ba856b) (w 0xad21f3c1af0ff9 0x8741f383d5138e 0x22cc34c88b6856b 0x173410481af0c62)) (q (w 0xf541f382b50b8a 0x8764a489c7043a 0x20d44e3841512d9 0x20fa15ac21d1362) (w 0x301c3cc89bb0ed6 0x40fc27689590082 0x2f3415a819b129a 0x20ec41a88371362)))))) (q (q (q (q (q (w 0x271c0e48527043a 0x1d5a07cc02101f2 0x255c44e421d8326 0x10560c9875e856b) (w 0xdac11e8de503b1 0x136e24385f506d2 0x330c1cc813f0739 0x2c8c30084f7058e)) (q (w 0x29e47398a0f09b6 0x72407c89a10ed2 0x1c2c6ca413f8042 0x19c43aa44db8806) (w 0xa6c62f45318ebe 0x10ac21882270542 0x29e42e88e730a56 0x89e01089a10e36))) (q (q (w 0x153e1cd8c4f12d5 0x72407c813f044d 0x130c2008b38827f 0xe6411283fb082a) (w 0x17ec2eb85db0232 0x39cc4d086830876 0x2c4c1b444158e36 0x4fe5a3813e8baf)) (q (w 0x166c1b485f30d05 0x17d42eb45f38b42 0xa7c694464d890e 0x13dc4ce839904e2) (w 0x8e4722864d1646 0x10c421285a3045a 0x11e45a3852b141e 0x173410485f31ce6)))) (q (q (q (w 0x7244d08677027e 0x4fe4a4802101f2 0x21dc485905f14d1 0x193483282b48c9b) (w 0x105420c42b59292 0xc2c15a868b1392 0x1a0c2ec85db0732 0x66c4a3892f0bea)) (q (w 0xabc38d8e7314ea 0x25242e482090c9a 0x87434e8764882b 0xc2c15a89c91456) (w 0xd7c08c82a10732 0x82420a88fd07ea 0x251c4d08bcd0b92 0xdac15781c10336))) (q (q (w 0x1c6c7398a7502ea 0x3e40e4813f0c9a 0x8764a4850d0042 0x133c3ce8bab1e89) (w 0x17d41cc8b1d0616 0x271426d82670c06 0xdac326821d0ba2 0x143453a817506da)) (q (w 0x4fc38d8e73128e 0x8760e4802101f2 0xe744b5824d1479 0xad60df8abd12b2) (w 0x327470c80ed032d 0x66c0ba81c1191a 0x17cc1048e7314ea 0x2f3415a821d0b9a))))) (q (q (q (q (w 0x3e44d0813f0a4e 0x3e64a480210392 0x46209fc2a10db5 0x100456d421d851a) (w 0xd7e10f8546856b 0x22d445b8ff30e5d 0x29e45074415913a 0x2d1c01080f90c26)) (q (w 0x136e6f390b28833 0x4bc0ed816502fd 0xb1c64389590252 0x1c6c12b89b70e8a) (w 0x195c2c18ef10806 0x17ce30989a11802 0x16d42cf8cdd1bcd 0x3bc454b85f31796))) (q (q (w 0x26845e686130a4e 0x1c2c3cf836c8be7 0x17cc19e8a4118b6 0x3bc454b86570b06) (w 0x13e44d08bcd1802 0x3e430984190a4e 0x3fa07cc0210392 0x116a0e4c94917ee)) (q (w 0x203c34f81c909da 0x2adc5e6881b1052 0x84027850d103e 0x25240cb41c981f2) (w 0x382a20ccc9d032f 0x33f43218b9715c6 0x17ce3028b9688b7 0x12ac2e88cf70ac2)))) (q (q (q (w 0x3e40e4845b0586 0x121c0828c7288b7 0x3e422d8005093e 0x90c4ac8a5688b7) (w 0x17cc67b8e130792 0x149c5be8e0b1342 0x7241618afd08b6 0x2e8a0e4c0f90042)) (q (w 0x203c40c901f0342 0x7242e682090ede 0x129a22dc949009e 0x17143a48825064a) (w 0x42a45fb8959099e 0x2f3440d80ff1042 0x3e4010845b0a4e 0x203c34f881f0392))) (q (q (w 0x116e4a4804f1052 0x26e408885f305b5 0x24a216dc49f09ee 0x3e7c6e98335000e) (w 0xf142e682db021a 0x2bf41618b470a56 0x3e422d81c91686 0xac0568a4e85b7)) (q (w 0x273453d86cf004a 0x5ec0888e13045a 0x2e5c5be8e0b02ea 0x2d0c2e282db0b9a) (w 0x5ee07c81c908b6 0x7c0e4c69d1035 0x3e40bd89491052 0x2d1c11342db809e)))))))) (q (q (q (q (q (q (q (w 0xb6c00f89c50b92 0x89e4a4817b01f2 0x37441138175102d 0xb0c1b5801f138a) (w 0x840bd82db01f2 0x17141f542279292 0x89c1618369047e 0x3e4010817b05b6)) (q (w 0x1c6c17c89b682f7 0x30043638657190e 0x3e455b8527179a 0x207c010817b0c26) (w 0x30742d54227809e 0x206c5a381b30b8a 0x203c309850d0ede 0x840bd8227009e))) (q (q (w 0x304c66241b39292 0x3a945e68c01152e 0x6cc40f86130a4e 0x5ec07c804f044e) (w 0x2e0c18141b38042 0x1c6c5a18e3b0d8e 0x184c64c82c31d36 0x36b43b482b8844f)) (q (w 0x206c35080a50412 0x6cc1998471104a 0x3e40bd8613044e 0x864a4804f0042) (w 0x17347dd85970fa9 0x20bc34f89f310c6 0x3c0098aa90f22 0xebc30082af0012)))) (q (q (q (w 0x2af207cc86f0762 0x26bc29584f7026e 0xee41dd83b70d5e 0x5542fc861301f2) (w 0xebc429884b1026 0x8602780210762 0x845918a791a5d 0x18c431b88ee809f)) (q (w 0x2024315880a81f3 0x43c0ec40f981f2 0x66209bc30919ee 0x252449c41559292) (w 0x6664a4854a82f7 0x12ea0d9c9490971 0x252428542099292 0xb6e4a48440844f))) (q (q (w 0x10fa1dbc9490885 0x252457f43bb9292 0xfae4a4852e878b 0x2b2a21fc9491555) (w 0x25245b544419292 0x116e4a48bb88887 0x2ea224fc94917cd 0x25245af44a79292)) (q (w 0x12ee4a48d8e8973 0x393227bc9490a81 0x25247b4450b9292 0x15064a48b1e8a5f) (w 0x2aca27ec94909f9 0x2524052454b9292 0x15864a48aea814b 0x5822cbc9491485))))) (q (q (q (q (w 0x252400f41619292 0x3fe4a480fe803f 0x28a0c6c9490319 0x252441640a39292) (w 0x86e4a4821a8c0b 0x1a5c474847111e1 0x54c486464d8d42 0x1a062c286808d23)) (q (w 0x265a34cc1510329 0x16e41e486bd8762 0x1b6e4c38b450c26 0x3842378c2bb2145) (w 0x7e417a473f8066 0x11d430b8ff48e8b 0x1dd607681968c2f 0x1e764398f0b0fed))) (q (q (w 0x408a3cfcf0b0e8d 0xf440d9450b8a16 0x10045dd88928367 0x24344ef8e5c8fab) (w 0x20b60408196902f 0x2a3c70a89d10229 0x2a344f48de90606 0x224241dc3331b92)) (q (w 0x204395492f943e 0x25267998f5e9273 0x255e1cc833d181d 0x255c19e89a1082d) (w 0x156a20bc3991a4a 0x6bc45c455b8052 0x9f41758d9092db 0x267e5d083b6932f)))) (q (q (q (w 0x22a24d2c0670301 0xc2c1c649b18a26 0x137427086e4871b 0x26e6346891a9367) (w 0x209a4e6c68d0725 0x54c0ce49ed92c6 0x283e1748e6093e7 0x3602510c14d1219)) (q (w 0x65c0408a318b9e 0x290603e8196947b 0x196a3edc0ed0fb5 0xc1a521c32d1a9a) (w 0x23c13081f50fb6 0x293e24c848a8fb7 0x240a52ec42d1a25 0x267c0cb41b5836a))) (q (q (w 0x29413e8842933f 0x22e450788090d1a 0x9bc19b8f0094c7 0x81c67b830717fa) (w 0x2aea534c0050222 0x1a413780b105f6 0xcb419c8cbd046a 0x2334507880914d2)) (q (w 0x2c403881c694d3 0x2a0e0d6819694f3 0x2a0a548c4ab13c5 0x2f40814a838102) (w 0x65c1308195003a 0x1974798858a8207 0xf5c1e484990936 0x20404787391106)))))) (q (q (q (q (q (w 0x1ae41da84130206 0x132426586f50df2 0x47419c810d09ca 0x21a4465886b119a) (w 0x6bc5488897099e 0x202434680a51086 0x18fc2e988b9141e 0x126e0888bac8207)) (q (w 0x19761838a8b0cbd 0x1e1235cc1c70159 0x5340b288a9187e 0x1bb432e83370a46) (w 0x22e412d868f0e32 0x233450788090936 0x132c1eb84c908e6 0x13242a9808f1106))) (q (q (w 0x23c441849b04b6 0x22a22a9ca0f1012 0x117c34685510a22 0x56445446f59172) (w 0x243437a899b0d4e 0x21a4465855301da 0x29442181af0f82 0x22c2e988b90d1a)) (q (w 0x283c4048897010e 0x65c09083928aa7 0x133c08187630aa6 0x29442181af1522) (w 0x22e450788090d1a 0x40c30288ee8207 0x29442181af0d1e 0x22e450788090d1a)))) (q (q (q (w 0x23bc32283928207 0x1a340528843035e 0x48645c8a0f1012 0x1be424c8f090769) (w 0x139432d84c90b06 0x47419c810d12ce 0x272a1dac63f099e 0x2e9c32f865b0b06)) (q (w 0x6bc43588cd0826 0x202434680a51086 0x139626488b9141e 0x32f22a9c08f076d) (w 0x1ad4478861f0492 0xc741908b810cb6 0x232c1c983910616 0x1394372868d0f82))) (q (q (w 0x1a340528843035e 0x1d8c2678b291172 0x40c4748121076a 0x283c4048a91112e) (w 0x233443588cb10d2 0x23c2e388828243 0x29442181af032e 0x283c40488b90d1a)) (q (w 0x40c474812101da 0x114c28885508207 0xb846a98cbc8243 0x1a340528d810606) (w 0x283c40483331172 0x2fe40bd8cba876b 0x1a3442180a51b02 0x1d8c45c8a0f1012))))) (q (q (q (q (w 0x139626789e309de 0x36040878cc10731 0xccc45c868d014a 0xed2322ca0f1012) (w 0x2946c083070402 0x202419988b90d1a 0x20245a68645141e 0x9a45fc43b5941e)) (q (w 0x2946c083b51486 0x202442188b90d1a 0x3cd427289e3141e 0x13962288550876b) (w 0x36041da85c911d1 0x20243468843014a 0x1bb21dac8b9141e 0x116448e4645821e))) (q (q (w 0x220c2e488e90deb 0x1be645c83b50b9e 0x196c6a884c320e1 0x173c37c84cf0cbe) (w 0x36a37cc86b13c6 0xc1c10389e30b9e 0x2c50788090df2 0x75c2568bb68e33)) (q (w 0x1be418382070e32 0x283c404886b13c6 0x278c08886448df3 0x2ee05d90868c8b) (w 0xbe417b87bb176d 0x1be419682cf000a 0xb3e4f18a0f1012 0x283c40486450611)))) (q (q (q (w 0x1c66643858a8c8b 0x14343438257030d 0x3f0c20087850f36 0x35c06688e31152) (w 0x173c5db85cd1106 0x75c4f185c911d2 0xb3c322820705f6 0xcdc1968cbd10d6)) (q (w 0x1be419c87630372 0xed445c8a0f1012 0x25439c40cd904e 0xe4c13882871bc6) (w 0x390c2e486ed11d2 0xc2c34680cd0466 0x6e419b832d197a 0x202437c83390ec6))) (q (q (w 0x3361da88b9141e 0x10b417d895508dd 0x1a4534826f04b2 0x9c414387390122) (w 0x1a342e488e90726 0xce43b181b90616 0x33411a83b51172 0x1be419b832d197a)) (q (w 0x173c4f18a0f1012 0x2742e78f8c80d3 0x1ce41458a68819b 0x278c45c8451019a) (w 0x1be419b832d197a 0x1542066ca0f1012 0x22e40dc868d1362 0x1d8c03488f1076a))))))) (q (q (q (q (q (q (w 0x283c40486f90672 0x426c3c240cd819a 0x22e43b181b913e2 0x16c02981cb076a) (w 0xe2c00580cd0122 0x1be419c832d0616 0x23c41da8a0f1012 0x3bc359405380d2)) (q (w 0x8d614388e8819b 0x1ce2167c2c11c1d 0x1bb404a85c9046a 0x1e144138233059e) (w 0x1a341c989f112c6 0xcdc1968cbd0616 0x1be419c87630372 0xed445c8a0f1012))) (q (q (w 0x14e029806911e2 0x258c1388de3104d 0x6e4185868d0726 0x202437c83390ec6) (w 0x23c41da88b9141e 0x27b2029c05300d2 0x1a447880530466 0xcb465e830b0d1a)) (q (w 0xce43b181b9066e 0x22e450788090df2 0xed2029cf35076a 0x150c3f4406992da) (w 0x8d603480ed00a6 0x26040a98bcf0f09 0x16942d388f11152 0x172c471886b119a)))) (q (q (q (w 0x1652167c5c711d2 0xb3c486446f8d1e 0x298c12e856d08de 0x236c79a88e311d2) (w 0x8d444185cb0b8e 0x3b402987e913c6 0x225a11ac069045a 0x137408142cf9522)) (q (w 0x14c3f488b909c2 0x1adc05d85e88207 0xdb441340bb8116 0x2ec0ef837508df) (w 0x243416b8321029a 0x21a446583930722 0x1fa41da868d0f82 0x8d403480ed00a6))) (q (q (w 0x4343b18103013a 0x11845078809059e 0x22e453181031372 0xb3c086876300d2) (w 0x14c3f48a0f1012 0x2ec2e388e88177 0x14c3f4808f1106 0x2ee03480ed032e)) (q (w 0x1a405d882d0e71 0x1a602987e901da 0x14400e821118e9 0x654130825f017a) (w 0xc9a028c2d7032e 0x1a9c36a80ef212e 0x21a446586ad0d7e 0x324a05dca0f0f82))))) (q (q (q (q (w 0x1fa450788090496 0x22e2108c06900a6 0x100420e42359372 0x635980010e0e) (w 0x74000815d1151 0xdb4471822d04c6 0xe0c1c088270b8a 0x1a3c3e0886906e6)) (q (w 0x9cc04782350ba6 0x150c05e814d076a 0x2c0a000c0530fd2 0x1ac40a7828316ee) (w 0x150c05e868d1d66 0xd44237414f8d6a 0x53c00e8263045a 0xe3c0008c39186a))) (q (q (w 0x1a343e088691196 0x22e411a8455011e 0x5341da827304ee 0x220c02987e90a86) (w 0xc9c0788f0c8003 0x30e435f86d5212e 0x20243e088691196 0x9cc13b8069141e)) (q (w 0xc2c05e80530fd2 0x16145b0401d876a 0x1d8c4f1896709de 0x7418f831d11de) (w 0x20242a180010616 0x23c03483b5141e 0x644180530fd2 0x16f4600836d1e41)))) (q (q (q (w 0x21ac4668c5b1f32 0x20243e389e300a6 0x2ca200ec069141e 0x178c2dc801d1802) (w 0x283c404886b119a 0x40ca401d93c6 0x220c02987e9011e 0xe4c02883908003)) (q (w 0x1f0443488cb00a3 0x2f604783b50d1a 0x444180530fd2 0x53e3468b028003) (w 0x2d2000c5c70001 0x160c00e423594f2 0x26c1ef805b180a 0x32f461d8235005a))) (q (q (w 0x2c24183832d0672 0x2ca4034838b0996 0x9c450788091e6a 0x14c3f4827b0e72) (w 0x171c5488897076a 0x2d8200ec001099e 0x7408187630672 0x283c4048f351652)) (q (w 0x225c267806900a6 0x267a00ec0011522 0x23c5488897099e 0x220c22880530fd2) (w 0x600e80010b8e 0x1a3c34686051235 0x6e7c1801a803b 0x197419c81030ec5)))))) (q (q (q (q (q (w 0x202426784cb07ae 0x23a45318069141e 0x3cd402987e90002 0x1b2432e410393c6) (w 0x283c40484cb07ae 0x1a402987e9076a 0x278c79a800111d2 0xdc06e8122846b)) (q (w 0x1adc4dc84610dca 0x13435a81df0176 0xc8418381f50422 0xe4c1c8830b063a) (w 0x1a343e088691196 0x1a41da8a0f1012 0x5ec043808b0826 0x23a453181030ec6))) (q (q (w 0x22e402987e90002 0x21ac46682351802 0x1a347bd89e31e6a 0x1a41da8a0f1012) (w 0x1fa400088e914c6 0xf5c32e403780a6 0xdc27783390996 0x40348a0f1012)) (q (w 0xc1a01bcf3513c6 0x132c32f83ed1516 0x142026c4ef0672 0x298c05e4069811e) (w 0x23a401b88830fd2 0x246a000c0530002 0x6bc0004037899e 0x1a22000c8b9076a)))) (q (q (q (w 0x14e2928bcd1a56 0x32f205dc0011b0d 0x38c05690a5053e 0x23a205ec1270252) (w 0x2ee42182a50176 0x2ec05681330c49 0x19c02d81652086 0x2ee39c87631086)) (q (w 0x52c06ec33b1979 0x62447e8299053e 0x233405e80af015a 0xcec4ee410390d6) (w 0x1e14038829f197a 0x3761a080dc8247 0x1c4091817b872e 0x1bb401480230206))) (q (q (w 0x1d8c42180cf0176 0x1e1205dc7850e72 0x1e1403880dd1762 0x40c05e817e8207) (w 0x23f40a540bd8f0a 0x38c0bf41038302 0x29c14f8cbd0247 0x13cc85240a782f6)) (q (w 0x2ec05e80a700e2 0x68c3b187390f0a 0x210c0cd81a9035a 0x2bb465e40a7835e) (w 0x35e465e40bb81c6 0x2ec06e8141007e 0x23f405b40bb81ba 0x41d405d40bd8286))))) (q (q (q (q (w 0x6b40d187390f0a 0x29c0d788430336 0x29c0d48762814f 0x2ee0478154814f) (w 0x381a053c0a71171 0x24c7d340dd885a 0x60409d80b682f7 0x17346c0413b80e6)) (q (w 0xb7c09c80e88423 0x15c0c381850942 0x594005836d06d6 0x8d62848e888273) (w 0x142413e85c511d1 0xb3e35084fc8497 0xb5e34e864d11dd 0x389a193cdfb1c0d))) (q (q (w 0x3fc42243518582 0x81c16081d68703 0xc0a1cbc3070606 0xff411343b5866e) (w 0x113c2e584d687fb 0x11be3368e88883b 0x103a26bc401044d 0x9846c0440f884a)) (q (w 0x333c3528e4e89bb 0x13ce57b872e89c3 0x307c45b86a3106d 0x13822cac5c70adb) (w 0x16f60f881eb03de 0x181642b86a5105d 0x20f2312c68312ed 0x20fa322c8b30d4a)))) (q (q (q (w 0x303a326c8b50d4a 0x1a943f8465d99ba 0xcfc33046ad8ffa 0x1a94421433f9cf6) (w 0x1a9443b46619172 0x1dc235bc5951062 0x184c65646bf8d4a 0x25dc4bc8b350cc2)) (q (w 0x3d9c35b89c7099e 0x164a36ac5b91802 0x1adc4bc85570d16 0x15b432285c50c9a) (w 0x271c4bb86130cc2 0x164c36a86248b27 0x18142de89c712ee 0x164e2b6864519fa))) (q (q (w 0x271c2f186510c49 0x19462c985a50ada 0x1b56346868b13fd 0x25d436a8cb10d59) (w 0x1b5632286610aae 0x2147a786a50e5d 0x1a343458a008df3 0x175449686ac8e0f)) (q (w 0x9c42e48d810e0e 0x19842ab86550c06 0x169432886250c26 0x19144e389770b26) (w 0x1c1e2b685c50c9a 0x1b54383822d181d 0x193430186130caa 0x187c2b685c90b8a))))))))) (q (q (q (q (q (q (q (q (w 0x164c2d286510c4a 0x1be236ac977138e 0x17522cac6b70b2a 0x19842ab86d51402) (w 0x189430186130caa 0x19342c985a50ca2 0x1a2c2e285c90c8a 0x15b44e389770d1a)) (q (w 0x189614e84e08b27 0x114435b8d1f12f1 0x164c2b685c50c9a 0x15b42ec85928c8b) (w 0x16f42c98d2b1512 0x16542b689770c0a 0x164e2b68e5b0c8a 0xb6a2cacc2b0fcd))) (q (q (w 0x1abc42745d98106 0x19460cd89428c8b 0x15b436ac08f1cb5 0x1c1e3ef85e28df3) (w 0x1d8e81f81a7106d 0xbc765477192e2 0x259c115814b0292 0x2ca41518347007e)) (q (w 0x256c35647bb8b0a 0x1be432f834712e2 0x164c2b685851652 0x1eec3b846ad938e) (w 0x15b42c9894d0816 0x1ab6356819b138e 0x11b419f86250e0d 0x164c4bb8bcd0b06)))) (q (q (q (w 0x181435689c70ada 0x1dc4205894d0b7a 0x376479584e0867f 0x164c4bb8771067e) (w 0xcfe35689c70ada 0x25dc6ec8c0d09c1 0x189635689c70ada 0x25e40a986bf13b1)) (q (w 0x164c32b46bf832a 0x2f3435f4657938e 0x25dc32b85830d7f 0xcfc37c89c70ada) (w 0x195e31286050b7a 0x16f419f86f90d7d 0x16f64bb86250c0a 0x1c1a302c5c50ad9))) (q (q (w 0x11dc7b386091a02 0x187c270859308b6 0x16f42c186610d5a 0x25dc32b86130ada) (w 0x25d40a68401138e 0x1814326819502be 0x1be4312850d067e 0x65219fc6b712f2)) (q (w 0xcfc744445b8102 0x15b63358e8889c3 0x164e38688171031 0x2ca4833843b1c91) (w 0x18160da87288b7b 0xabc304c6531655 0xa7469585eb0e0e 0x21fc2ab81b50e52))))) (q (q (q (q (w 0x16ec343887b0b8a 0x420c44185c90fae 0x16f4301861d0c26 0x2ca48338e4910fa) (w 0x171479e41b59096 0x6d62de8613036a 0x143443b89b31a45 0x1ad42dd88490d0e)) (q (w 0x21e418e87a10642 0x2ca48338e490492 0x187442583c90826 0xc2c32f858310f6) (w 0xcfc41885bd036a 0x280459541b58b8e 0x171443f85570b92 0x6d43a88339079e))) (q (q (w 0x420c3018b2910fa 0x171c2de86131106 0xc760d3878c836b 0x3a22190d02b11bd) (w 0x58c75c44138c72 0x12ce259890c8b7b 0x12c60aa84b11ce1 0xb6a312c1cd1d71)) (q (w 0x199c3e6464d8faa 0x1d4c0d4888a8caf 0x19860cd839b0676 0x19843d3829f0739) (w 0x198675b819b189e 0x198439581ad1115 0x1ad61a08abc8d5b 0x1ade356807d0329)))) (q (q (q (w 0x2d40bb80290285 0x26a35fc039016e 0xc41fd409b8b92 0x1be6356855087f7) (w 0x2732176c2ed1399 0x118c2a8470785d6 0x24340a68b1a8e1b 0x1dc619e8fd48e53)) (q (w 0x3a223c6ce630a85 0x12e444d47a18cca 0x1c36350870c8f77 0x22223e3cfc11d11) (w 0x35c24447d59376 0x1896312836a8faf 0xc72106c02b0419 0x1a443bb431d84fa))) (q (q (w 0x28841b546918382 0x1a8428a86f88fbf 0x2b5a37cc4631112 0x7040e187771cc6) (w 0x13c436347e78736 0x19c42e588928fd3 0x3f043f388330a96 0x1f6404788731272)) (q (w 0x205e3568d908fcf 0x1f9e44587e71111 0x1fe4419827d143d 0x70c2d648278fb2) (w 0x1fe4413839b1116 0x7e43f38a7f0fce 0xb322d6c7d90ff2 0x16b444847e781b2)))))) (q (q (q (q (q (w 0xc2c40b87d88b5b 0x70c62748178b5a 0x5345034827933a 0x313c14f87a7121a) (w 0x209c73186ad073a 0x16b433b88171066 0x209c73186911cd6 0x19dc2d686ad1cd6)) (q (w 0x24ba2d6c8171066 0x16b4395893904fe 0x9fe44487d90ff2 0x93412a84f90cb9) (w 0x1a4619d8ebe8b5b 0x1f1a40bc27f1d59 0x205c13f889b0d2a 0xa042b1864a84ff))) (q (q (w 0x22642be8393050a 0x1ab415780bf136e 0xbbc17980bf912e 0x1c6c3d0889b1d12) (w 0x1fe418585cd1126 0x20cc19f8fc1069e 0x158e735827f1122 0x1c6c33280bf1135)) (q (w 0xbcc2e688911126 0x2fe1a78e8905de 0x199444d8ebd0d8d 0x173443988931d12) (w 0x158c05f898d0b9e 0x3f043fc86ad112e 0x20cc19f8e6b04fe 0x158e7f48e88817f)))) (q (q (q (w 0xcfc13f8fc10b9a 0x1f1a05fc0bf0bca 0x222a325c8930cd6 0x192e32587c78d42) (w 0xe640e1830b1db5 0x3f043fc82931d2a 0x226240bc0bf04fe 0xa346fc83990a66)) (q (w 0x3b043a98e630e52 0x205c39586f90eee 0x225c448888f0d5a 0x2fc3258e6b04fe) (w 0xc3e18780c2817f 0x1ada05fc0bf1115 0x173405f4533829a 0x173413f40bf84fe))) (q (q (w 0xa3458c83988c97 0x186c34d857d1c8a 0x26dc20188990c06 0x22442e98fc1111e) (w 0xda4119864b0e36 0x3f043dd827f1cd6 0x9ba35bc64b1126 0xd9406a82bf1986)) (q (w 0x9fc447884f0d6e 0x14cc05f81f51cd6 0x14ce3e38562817f 0x2fe3258fc1017e) (w 0xc2c3488a2b0ea5 0x1fe458d828d0732 0xdac1578fc1111e 0x9fc05f836d0466))))) (q (q (q (q (w 0x192c7e085331cd6 0x7b430f8402817f 0xcfc7e087d48a67 0x2fe13f8eb5017e) (w 0x188a13fcac70d05 0x2fc768464b9dd2 0x22542e285628d23 0x222a2b1cfc1017e)) (q (w 0x16bc56646b78d2e 0x1be67748cdd140e 0x11c444c869d1115 0x2fc44a86b71136) (w 0x1f522b1c563067e 0x1714449888b0d3a 0x225423888991f82 0x343466a4729817e))) (q (q (w 0x335a3a9c6850bfa 0x26323ddcd0d057e 0xda23e3c30b1f9e 0x22523eac36b159a) (w 0x1ca42b180bf0f8e 0x1fe451b87d48f8f 0x1e9c3e38e6b1f82 0x33f44488e7303f2)) (q (w 0x1fe434887d90b8a 0x39ac2b180bf112a 0x18040e684888d23 0x7e451b87a786d6) (w 0x1f644c68cfd1122 0x10ec2e484f90c32 0x3f043fc86910b76 0x39ac2b180bf112a)))) (q (q (q (w 0x125c3eb45638e52 0x17143d088928d23 0x158c44d86b71f82 0x1f5205fc0bf112a) (w 0xafc0f685638b8a 0x1ca67eb88428d6f 0x134626884d30dc9 0xe741cd821f1fb9)) (q (w 0x1f5e238880c8f8f 0xcfa3ecc38b09c1 0x40741cc47f98736 0x31b402d826e902f) (w 0x2252417c10905fa 0x17bc2398477176e 0x173445388e10aae 0xabc474907f0922))) (q (q (w 0x31641b48e0b0dfa 0x3a22248c20711b2 0x14cc19f8b73153e 0x8cc1328e451b36) (w 0x8044648491047e 0x81c43383a084cb 0x12ec5c686468923 0x236417b85cd11c2)) (q (w 0xbde1328e0b11d2 0x12ee0b181650df9 0xbda2f7c2331bc1 0xbde2f783030466) (w 0x34344758def1b11 0xca4172832d1082 0x14641cb878311da 0x26ac37e88a71f7a))))))) (q (q (q (q (q (q (w 0x219c17b8de91f8e 0x99447682011192 0x81c24884bb0f06 0xbde6fa8e2884cb) (w 0x173483f856d11c1 0xccc00f439791d2 0x14664e2801e8923 0x268a2f7c265167e)) (q (w 0xcfc1cb48439c56 0x9961328a7b0bde 0xcd619583351f8d 0x2dcc54f832f09c1) (w 0x65a1cbcfc70b9a 0x8f466e45ef834e 0x69c57d8a069093 0x212466e8137112a))) (q (q (w 0x219c1cb83291082 0x1d8413282f905f6 0xcdc7e34137866a 0xda209bc137065a) (w 0x99417c81370466 0x6860d0890c826f 0x1e0c1378cc31082 0x23244338f0300b6)) (q (w 0xcd61b6814d06d2 0x31b4014884304dd 0xadc17e85cd066a 0xd441b48e0b055e) (w 0xe5e13280ed10ce 0x2f245cc871b1551 0x229a421c23d047e 0x1b1447686470cae)))) (q (q (q (w 0x9ac1808881056e 0x8cc4218e350b9e 0x4dc1328397047e 0x6cc2678aee872f) (w 0x1bf2323c3d10aae 0x994709884306a2 0x15b44744351826e 0x1bf22b6c35111c2)) (q (w 0x15b232bc10f0222 0x225431a85cd067e 0xd4447482650cae 0x1bf417b830086a3) (w 0x4dc132886718da 0xc046fc8de885ef 0x23246a982f7005e 0xd441cb813704ca))) (q (q (w 0xd463358c9685ef 0x3b411e800b0669 0xc0415b82f704ca 0x6843c14335826e) (w 0x3b41b8814d02ca 0x99417e82f7047a 0x3f1a0d0c841066a 0x6846a98d15158e)) (q (w 0xbdc11e83350402 0x209209bc137072e 0x20da0d0c8a702be 0x1cc44e24265a07e) (w 0x287a17bc33f1386 0x18dc744433580fa 0x15b63198000872f 0x2f8a362c3f50b15))))) (q (q (q (q (w 0x135458148438102 0x97c1a983909093 0xd4e13e868b011e 0x32f2203c423080d) (w 0xe741cd821f05ca 0x21e60de8d1890d7 0x220e65e866d198d 0x224634180a51831)) (q (w 0x23c1e7c5cb079d 0x225e2e585089127 0x142034c68b00d1 0x224c02848998102) (w 0x5cc6c0824b035e 0x21a43e085090d16 0x26ca125c8b91196 0x1ce40ca890d00fe))) (q (q (w 0x1e140df81c1209a 0x246c28185110a2a 0x21a43e0868b0aa2 0x66c45c88a91196) (w 0x1ca4605868510d6 0x1fe18985090496 0x202400f83331451 0x54c48689f301da)) (q (w 0x7040e18785209a 0x1a2c03f84630e72 0x347447488b91152 0x302c342886b0336) (w 0xc4c284824b0e52 0x11641e7407fa086 0x22e428485c511d2 0x143445c868b0aa2)))) (q (q (q (w 0x3d6a03fc0a700fe 0x4074166424b81aa 0x1f0644880a50b5e 0x1972404c99d1579) (w 0x1246821868b0922 0x5040a283f71495 0x21ae0b1817e90d3 0x192a1bbc68b06ed)) (q (w 0xc4c44183430b3a 0x192e28490430472 0xc4c325859d1dd1 0x224c0cb464b8a12) (w 0x14240b98d8101e6 0x220e325839b0336 0x41340e189010e59 0x8b40b98d811106))) (q (q (w 0x192c1cd839904e2 0x192e03f866d0ff6 0x1a2c32580a51139 0x5cc6c0807f0cda) (w 0x1a2c3e0889c8c97 0xda40b98d810a12 0x410c189864b18b2 0x1242189c07f0cda)) (q (w 0x6743fd44918c96 0x70c7048779209a 0xe641cd83131762 0xda41b6814d0922) (w 0x19b445090430c96 0x9f4034419d80fe 0x227c44e8a93079e 0x229c28487a910a2)))))) (q (q (q (q (q (w 0x1ca403f866d0926 0x1fe0b98d81033a 0x221a0b9c1c3016d 0x65a0cec8bd0ee6) (w 0x1f43ba4313929a 0x2e540cd8196879f 0x3a22248c07d01da 0x25341e7449393c6)) (q (w 0x38921e7c4910122 0x38e42c583bf07ea 0x215a325c2b70586 0x12440cb87298dae) (w 0x1f416081db01da 0x11dc5988d7e8923 0x219a3b9c6350f56 0x318438847c188e2))) (q (q (w 0x1082448c5cd1107 0x150c0d387430ee6 0x172c441442181da 0x22444e984211096) (w 0xbe415786030bd6 0x1e640ed82c30dda 0x3d244bf47738582 0x196c42584cf089e)) (q (w 0xabc3cc87730842 0xeac16186ed05f2 0x76c4e98491075a 0x1f0443843ad8582) (w 0x25fc05286970d42 0xb040ed89d3075a 0x8b456287aa875b 0x133c37a897e8843)))) (q (q (q (w 0x3b43cc86470c8a 0x19146a9821c8c8b 0x1b9c37e842104de 0x1c443d188910b92) (w 0xadc1d685cd0b9e 0xb0c37682fd05f2 0x124416081db0e2a 0x8742b68fba843b)) (q (w 0xb040ed82c300fe 0xeb65468af0843b 0x1d72210c07f1d11 0xe7a248c8b30352) (w 0x1d8c3ab46459c12 0x29943228647a07e 0x23c6ac46458336 0x1bd64ea88b28ddb))) (q (q (w 0x44419f807f0925 0xe62249c2c3043a 0x20b439747159986 0x2254109853c8ec7) (w 0xb5c3508761114e 0xe647048763014a 0xb0c41d80ed1b02 0x1c5408486450222)) (q (w 0x874004849313d2 0x84e16082b705f2 0x876058824f0485 0x243206ec42301b9) (w 0x5340b284710816 0x108e4f481e70a46 0x3a4c2e385432105 0x15b44f1883d021a))))) (q (q (q (q (w 0x2532249c47101da 0xd44399477388e2 0x65c04087350e72 0x178a1a8c2a30ee6) (w 0x291402185b908d6 0x10e11583f7026a 0xa446c0849306a1 0x2ca432c86030086)) (q (w 0xabc21181190b0a 0xbf407682b70586 0x27a4109800f0006 0x452021c5c505f2) (w 0xdb2148cc0109e2 0x102c1a8c90d029a 0x8dc36f83ad01da 0x10c71c85850232))) (q (q (w 0x27a42e482c3056e 0x2292021c21305f2 0x1e121d6c8a9192e 0xeb61d681531be6) (w 0xeb43bf81531145 0x2d8c20a43ad921a 0x1fc84183ac8847 0x133c30184230927)) (q (w 0x88c147865f0cb2 0x2d9c20a4423867e 0xa2c38586030926 0x53421181190c96) (w 0x1c541378d5d1e06 0x3b415b82c1055e 0x27a4007800305fa 0x84c11e813705f2)))) (q (q (q (w 0x3b452080430586 0x173417c89e90c8a 0x1c546c044159b02 0x84c00782b70582) (w 0xeb2211c2f913d2 0x1fc38589e30c06 0xb0c15783a1105e 0x434007800301da)) (q (w 0x84c2e6823d082a 0x192a1d0c0431b02 0xf3c13784158446 0xbe415b82c31c72) (w 0x84c11e804305fa 0x3c0c20583a0879f 0x108c6c083cf0426 0x17b423b8b4e8743))) (q (q (w 0x1fc095865b0c06 0x19c0538a9102fe 0x253408681650cc2 0x66c1cd86450816) (w 0x27a410982c3055e 0x149c09c40a785f2 0x108e12d85d08273 0xc9a1d0c0430742)) (q (w 0x8dc12c43278482 0xe8412083508927 0xe86053821301da 0x196a2f6c05706d9) (w 0x22c2322ca5b149e 0x117445b42ad855a 0x10541cc46619472 0xbe402182c31c72)))))))) (q (q (q (q (q (q (w 0x34e432f4415856e 0x7143438131168e 0x27a47ee86df0bc2 0x71236fc39b0732) (w 0x34fc06582910272 0xc36f81e70446 0xe6c1cc89e9001e 0x1c5420a83991c12)) (q (w 0x84c00782b70582 0xbe44f483a10086 0xfb420e85228197 0x4e64f48e230b0e) (w 0xeb220ac82d0e65 0x8a455084150ada 0x2f341e4807f0446 0x173c6c081391a72))) (q (q (w 0x197c4f4800f0b96 0x4e632d861d0c06 0xdb402b81870759 0x1dfa02bc90d029a) (w 0x72c0a9814d030a 0x16fc451873308b6 0x11242b68223086a 0x2f7402b8d390792)) (q (w 0x4542d880e90dd6 0x3604007800301da 0x6120e5c07f0b9e 0x49420ac1650bda) (w 0x4344f18057075a 0x4e4343807f0396 0x196c32f86030c3a 0x29c4f480ed055e)))) (q (q (q (w 0xadc17c80cb0b96 0xb0410983a10586 0x4e626083e080af 0x102409c8a5d089d) (w 0xc02b8291077a 0x84c1d089e9001e 0x3b452082c105f2 0x30dc4514057814e)) (q (w 0x22c1c1838503be 0x9f40288391121a 0x237c42e87b5117e 0xcfc2b6907f107a) (w 0x3b4325820f1d12 0x360417c833f014e 0x172c16183890196 0x10c02b83cf0742))) (q (q (w 0xcdc2c28e388087 0x15c5c6830680af 0xadc1618119066e 0xce46ad40578086) (w 0xaec5f240a793d2 0x4e60cd8b028197 0x3d320e5c4410ef5 0x83e31f83331902)) (q (w 0x84e10b835f1aa9 0x222c44e853d1171 0x1bd42f542918eae 0x1cbc47a8e508583) (w 0x286c33481c88707 0x242c2388ac28393 0x54c2598926870b 0xe8631c883c8713))))) (q (q (q (q (w 0x16f21d6c5130a5d 0xf6c5a18b970e36 0xe2454882c30956 0x1ff485a87f6879f) (w 0xf3e1e78f1e886b 0x12b44a883b50c2d 0x3ae45bc856b01a6 0xed61618ad31552)) (q (w 0xf6c71d8e1316f9 0xec454884ab1282 0x12ac5488677076a 0xe261c483cf1e3e) (w 0xe261c486391041 0x18e434683ad1165 0xb846a990a2876b 0xc1c1818dad0402))) (q (q (w 0xf3e00f83330c7e 0xf6e00f83331aa5 0xa4c0cd85791029 0x8047248d9b172a) (w 0xf6c1e780ed003e 0xb84362865887b7 0xa3466184419486 0x344425833313d2)) (q (w 0x42aa256c01f151e 0xf6c256839f0336 0xf3c076801f0666 0x423c1da88de879f) (w 0x173c1e743b58c72 0xf6e0e5881a879f 0x12b645b88f504c1 0x2e540cd81c107b5)))) (q (q (q (w 0xf6e00f80ed014a 0x1d8a259c6130e15 0xf6c076819b014a 0xf6e00f8b951b02) (w 0xe6410b82992145 0xf6c18183070c7e 0x345229ec01f0666 0xc0c183853d05c2)) (q (w 0xe0c00f833307b6 0xf6c18381f5116e 0x3604052801f0666 0x31c07343cf879e) (w 0x187c3f182e70942 0xa7c14c8dec818f 0x2e540e180c70732 0xc0c0178b251762))) (q (q (w 0xf3c19989e9151e 0x2c94199811e805f 0x2fe2063c3cf138a 0x31c08c43db8532) (w 0xbc1ed833313d2 0xccc85783cf138a 0x26b2017c3cf138a 0x88c1cc40c7865e)) (q (w 0x7a40638d551ca6 0x27141e78b25065e 0x27141e740c7879e 0x12868308af2865f) (w 0x2fe42f084f915e5 0xccc063802f18ce 0x14cc724402f865e 0x173c29ec3331aa6)))))) (q (q (q (q (w 0xcbc063802f0b9a 0x2a3c1fa8a8a805f 0x31e15d8ec30ee2 0xbe1e7802f1649) (w 0x2a9215dc9c3003d 0x11c484689991966 0xf3e2e3802e865f 0xf3c43b83850149)) (q (w 0x24321e7c02f1b02 0x17241e74579926e 0x70440b402f805e 0x17521e7c3291966) (w 0xade6cd82b70652 0x1a8400f8df90a79 0x4dc2e685cf10ee 0x19ac1604329805e))) (q (q (w 0x15b445c82af0c06 0x175445988b50e16 0x2fe443b85cb1bbe 0xbc00f80a50666) (w 0x1072160c3291b02 0x2fc46d386870b32 0x85c58489e104aa 0x175402183071452)) (q (w 0x268442b8877083b 0x14f60178bf90666 0x1a8444088670839 0x27141998bf90a7a) (w 0xbc4d083290582 0x377c48c864a8583 0xaec1998bf909ea 0x37b2194c02f0582)))) (q (q (w 0xc041008207130a 0x27a41948d5300ae 0xbc16082bb0666 0xca602183068583) (w 0x3b2220ec333151e 0x11c402b830319fa 0x372420e899513d2 0x15e199802f0582)) (q (w 0x37b42e289b51b99 0x372470a8057151a 0xbc19989e9083a 0x171c485402f8582) (w 0xbe160802f003e 0x16ec34380210f4d 0x2bc2c316f2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16241320050),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(13,16949685328359529442341665865445228578),(14,299617459219596615550576746528),(15,136352395354240),(16,133605495595214),(22,118761685377159),(23,12953509966),(27,977351494393790496),(30,65289410570967669760229511),(33,1121499123834839191),(38,9187559530827707785366),(39,8154433776310459891906),(40,2596396037224945206889814532816910),(41,344405802942299363384357241212484979900556),(43,626471111014292578127358386349),(52,2494983993135732738567514806829088),(63,1982587),(77,1085480769491648646),(81,9150666025084814098529),(82,869295341987176495),(83,136904567341239),(93,43433863626774),(94,310374242490502703344517289643383903584392),(95,14362787926),(97,282270278373146871828672757766),(99,9187573055371156578485),(101,1094475326912929942),(102,123615100178949695544049670),(109,8929192518855072825478),(110,1090000316467355818),(123,544983387358937113),(124,136355683680375),(126,14351864157160289263626),(127,9150409292967616389217),(129,310372248648528833011484091986929035346056),(139,117659959230615),(140,1026919683100868776),(143,76473745650139080577949864),(144,4722803382066581446688),(145,6678442016945235763340),(155,1080966727188471920),(156,725149915261141080),(157,36558171682014199202284711022618157201),(159,8892357570357997478059),(167,535981688145772576),(170,1745010702),(176,117655663566870),(179,102265051635847),(181,12483526811),(182,105558351282222),(185,62871263855890825760309384),(188,121508115734677),(189,62871780292669494613074056),(197,4243165518152600313889),(198,1089999765570060352),(200,3210089270789955305489),(201,355814610286411801),(202,2147696654),(203,2147663886),(204,576514084792107088),(206,9298086822850157166606),(207,10470162465),(208,131953878499355),(217,4353895520541424082966),(218,76473745654660272995360846),(221,83572547919905),(228,9150639005139001679915),(229,702614322387615766),(230,133605830647955),(231,2089335797133173826439968242941962),(233,4722659247084745785361),(235,873790146729820294),(236,873792345753075846),(237,873796743799586950),(238,124804368777350),(239,14905419600110310195234),(240,873791246241448070),(241,873793445264703622),(242,873797843311214726),(249,107214464712872),(251,47830903496718),(253,16644874359),(254,10846928735012546469894),(255,10847144912192706764806),(260,531472590289027094),(261,100066833784966),(262,100067236438159),(263,9187347844052834156712),(264,1925166),(265,5132066196405848931071673605955753),(269,9150409303963135377505),(270,4746598883509989897574609851596936),(275,549489187821797402),(282,133056611483766),(285,1139544310817661106),(289,1053937981860438154),(290,1053944578930204810),(291,1053944579064422538),(293,98416760938639),(306,105563317338145),(319,1139540460647653546),(321,2515266397298923014271456770277404),(328,1089988767769165912),(339,4868293345967603203088656224075916),(340,131955757604976),(341,1080969475564880016),(342,15369502753),(345,20273039378020927273554197639621591080),(346,481938492550144017),(347,869297544702107822),(348,9335174031210079256727),(349,138555109679287),(356,837769598330101906),(357,1089973376620331187),(358,1089971177462849682),(359,35667481079691416485232665),(360,1089973376620322962),(362,136902151168033),(363,1089977221353717857),(364,102815948316811),(365,43985767317518),(373,4390680905253208326191),(374,4390617853758443618327),(379,136355683606657),(383,1022419931696963718),(386,105565599522880),(391,18942837722587165978532398015749111814),(392,1349355716731938515893365635073846723798679586),(393,105562780123150),(396,136351925100664),(398,4722875425365357355033),(400,16912441446),(401,113261912449102),(403,8929287110392649318539),(404,9187320823005027131558),(407,9335137974922383720577),(410,644071375254192175),(415,1572993),(420,1121522214183026840),(424,102815745966102),(425,37178638273130614130860064),(430,72845418363038630533013646),(431,9335174031211018723497),(432,117660630597718),(433,810742502202245148),(443,74959009180301503190745113),(448,74960485190063720978194496),(449,6420115518126115119142),(450,1085480772847018062),(451,9298239962829606625341),(452,4612221996816663003168),(454,76171181906078687809724464),(459,70376932401207),(464,105561102934080),(470,38690238350585758451458080),(473,128655075237994),(474,9298122848896652107808),(475,43985767284750),(477,43985767317574),(482,436899747295928352),(487,8855306450726129352861),(490,136347495440417),(493,1121502422369673361),(494,117661570236615),(495,113263121064070),(496,117661167575174),(499,100059920646177),(501,508960090112655377),(509,70125667467947568205463687),(510,914297800673083418),(511,2028466291749516073564784185065478),(513,1139544862251368620),(514,17115838912022843758725403590038470662),(515,7564079388915934544008),(517,12886179873),(519,121509860958346),(520,128656552321162),(521,70376932302935),(522,990894733097410699),(523,626472924439766858985140256943),(524,927820691229900822),(525,76169189261416255499747360),(526,1121502422638190758),(527,2596457951153937206545746238079008),(528,16241393782),(529,131957100494895),(538,62266394888008314709786656),(539,71334740848004539675189385),(541,139104597450925),(543,8389599347),(544,616566681902522332024986206374),(545,70376932171831),(546,72544182690003443488702478),(555,1121514516997619865),(557,25840670949393),(558,927820695659610193),(564,837769592356388891),(567,70376663965787),(568,139104932995265),(570,1099011914909532372),(572,1139544311555875029),(573,113262583201825),(574,8966135550998922846354),(575,12470512451469814947858),(576,12470512453668838203410),(580,117661972979858),(581,133055135768722),(583,1139547061408899245),(584,10201382945),(585,8707705472689860870283),(586,16174760059),(589,972895730905047175),(591,1012659133566734209357168435218),(592,5132066186432210919250982914605224),(595,70376462540859),(596,43433863675930),(598,72541969292386527460245518),(600,3210107311030209298446),(601,9335174031211019190449),(602,8965959894120512471208),(603,8965959893569615552647),(604,68727396507755),(605,8855279414832968810608),(611,68916704763853643288092819),(616,123314123386405015691821122),(619,4501487489178541875226),(620,136353804386393),(621,76473745663674068514472104),(622,95660733153294),(623,1089989321216409735),(624,12885901430),(626,941322697374924832),(632,9187505488733100589209),(633,8633724797622929457199),(635,544988887132012576),(636,139104933011692),(638,38689980096168726517514265),(640,864793391291703329),(642,8965991420966634496134),(643,50583642456123),(644,16242262139),(645,102265050628110),(652,136355549552823),(654,58337017233056073467568161),(657,8412557571358463312011),(662,16913244316),(663,38689205310399632579715104),(664,128653062004760),(665,1139547611030438069),(666,549504033309335631),(667,436899195593687062),(668,8965680623108684742715),(669,4280162589091381600311),(671,463918595744325646),(672,35737282199569),(673,43433863675926),(675,9335174031211018780849),(677,67078129066049),(678,1080992565912625264),(679,9334921798840191492241),(680,576514084792041504),(681,43985767284783),(682,132504104402977),(684,409871000759820320),(685,133055336538247),(686,1982691),(687,8117346601489736605841),(688,837748698682490902),(689,1085470326480289964),(694,16241320039),(696,4169428084752130891790),(697,4464621008332886638617),(699,3837386685927263756335),(700,55617339760076063580094490),(704,62127709175825),(708,136355549880520),(709,131957033337000),(710,74962293209714411527602344),(713,102265050628118),(714,1116998272919207993),(715,927843780974084118),(724,129205167038618),(725,1121530463741739208),(726,76473745411448850015985837),(736,1135039063399416012),(737,1080994218401956012),(747,102816283852946),(748,43985767317521),(750,1080969473349263407),(752,8855504605810728960144),(755,481935191867539503),(756,14942159963120948363279),(758,102814673117323),(759,35735805804558),(760,71335294344902334478671910),(761,133603213631627),(767,1094498969097773234),(770,510074822237800599287195099161),(771,129205099520078),(772,75264672225046114243821736),(773,7158178969948368552070),(774,1427417854162581457445396562946634865632149570),(775,869293696008462448),(776,409875398806396960),(784,1135043461982863577),(785,1139547061408858292),(786,1094498968627798194),(787,9298262528113656627335),(788,9298276039463032750258),(800,105559962165281),(801,1094498968694874259),(802,1121529362283692178),(803,12886147105),(804,972895730301067417),(806,8634040046849475862542),(808,88516793425934),(811,8855405529915917942896),(814,1089973926577488042),(816,131955220938833),(817,8929093428670369226921),(823,1859791),(828,4612235521361185701980),(829,8855491059272215289915),(832,1121528812863496361),(836,62871558931738411075223692),(840,121510397894811),(844,32437740740622),(851,14351864145614343323654),(852,563012083009683516),(853,14499438098204019736582),(854,14362001441),(855,14497276099),(856,14942159955973048975366),(857,15089733908562725388294),(858,106114214764697),(859,1094507213153018030),(860,475422173577717847109814812808),(861,118477903405421912725274630),(862,16376553667),(863,4381515510643743258064598974210183),(864,3800470679781707800623),(865,517972787999858758),(867,1139547611231617208),(868,833228057832972320),(870,3350823),(871,8855301948225745174700),(872,4928942482911772913744474685235238),(873,481935193277063238),(874,16173883407),(875,7084207325725359611937),(876,13893058683),(877,76473745663681218024734920),(878,8965991420965225054342),(880,508960090381475865),(881,70376932450407),(882,15052993570294320398402),(883,80273610948710),(884,4169256924873861890073),(885,1089989871509561545),(886,7895891063472908525600),(887,1139544311555596466),(888,73449032767664997121982584),(890,128650578780256),(891,623997044361407790160434364616),(892,76473450263543670596026540),(893,118761685434439),(894,1080944184179867760),(895,702641815480746012),(896,1139544311555612853),(897,7932973744041330139274),(898,16644923521),(899,35968458011863079627120672),(900,1116972981198831736),(901,1139544862251368625),(902,508960090381090833),(903,8855468515433139003424),(904,1053922586415644778),(905,544971292731129894),(908,1080992018103337110),(909,1917155),(910,1026942225639629000),(915,47832447057946),(916,7195094960148791214113),(920,1139543762806513837),(927,109413756493959),(928,72542264575413443891830834),(929,684627416971264024),(930,4353895502396998934550),(934,1080963973643624487),(935,481939042305957930),(937,9335151513211137122482),(940,4612194984015327404091),(948,1859759),(949,129205166907531),(952,1121529913448865973),(954,10133700622),(963,1121502421430042769),(964,138548935098401),(965,1026942225236975816),(966,7896026202248055218208),(968,819735405792378934),(970,837749804301860922),(972,864771402066083904),(973,50583642390587),(974,7896134305131719491634),(975,6715299437806151417880),(976,70377133752427),(977,927821796849270862),(978,30238717460505),(979,8966135551000600600754),(981,80273610948698),(983,869293694867210286),(984,563003285842886688),(985,48384350666807),(987,4243165518152532975642),(989,9003105604190109917365),(991,3948067152569081397327),(993,576525630670856271),(995,1026926829993549984),(997,1135006073687965820),(998,70376932425807),(999,1139547611030290645),(1000,139104530170037),(1002,1053945129088696492),(1003,9187564022332639903798),(1004,8188248129),(1005,55617339566414681728090129),(1007,102816282837014),(1008,139104530301109),(1009,1139547609419415733),(1010,1121502422369640615),(1011,1089987120515678387),(1012,626472924476817982466171535513),(1014,7121271933611154989070),(1020,12349341825),(1028,7121285480150742540412),(1043,7121285487297299619964),(1046,25840670916625),(1057,508963386433069073),(1060,4722911471757045719072),(1068,1139532215182966941),(1069,11678310537),(1076,4624936620792319960538468557439124),(1077,6899802945829347680396),(1078,623992508675596551167242788890),(1084,65289410557456870878118033),(1094,9187347844052431462534),(1099,16242040955),(1100,2596396037224945206889814532816913),(1146,783705507583754289),(1147,837749804301860987),(1148,508960089509019718),(1149,9298028294199628144764),(1150,1026942225639678146),(1151,1067448780742549642),(1153,4722659247634904252433),(1154,4353895526037841174575),(1155,136347026006112),(1156,9298212968720438624282),(1158,2147696662),(1159,55616380669045303061651592),(1160,12550815771),(1161,102261024579611),(1162,806203161198420015),(1163,8412692696941886718105),(1165,576514084523606048),(1167,106114617417873),(1168,1080943082252017745),(1169,1094503366674235538),(1170,72543150100227313032085551),(1172,8965959893570152480902),(1173,8412670175645416308881),(1174,463901001410535466),(1176,4464621008333423632416),(1177,783676368243613728),(1178,38690090871222505516490808),(1181,8412683683694915035271),(1182,15704998011),(1183,14362288247),(1184,16644751479),(1185,50031738748942),(1186,136353804632183),(1187,16644489335),(1188,8412557569709464420508),(1189,481917598943272974),(1190,12886081569),(1191,8965991420966902775942),(1193,508942495175229478),(1195,75264561364439886183399594),(1196,8412683683695116361863),(1197,30238717452302),(1198,118211795427475),(1199,837771247731761298),(1200,139104596893867),(1202,6899911046516069245103),(1203,1121523864993988761),(1204,1139547611231568050),(1205,9334921798841869369497),(1207,1085473625417785504),(1209,16912957563),(1213,707150362641645626),(1214,1134987379708313724),(1215,80273610948704),(1216,1121529362552316105),(1217,1139531664957218976),(1219,16980418780),(1220,1117005969500332110),(1221,106114617548960),(1223,1135024766056366199),(1224,1117010367546597430),(1225,1121530462063755417),(1227,35969712453515984687718432),(1228,132504104575136),(1229,14315123807345938333762),(1230,7121285487298574753916),(1232,2072805),(1234,66496823744058005491163275),(1235,133606032556210),(1236,16309330098),(1239,14430003350),(1241,123314123386405014953541657),(1243,1139547611231699122),(1246,9298028305192797995054),(1247,1139547611231748312),(1248,1085417543277436960),(1249,16913465473),(1250,16644964481),(1252,136351656714294),(1255,963870386621186074),(1256,12550594707),(1259,1080959577744744497),(1260,10469769243),(1261,16644055142),(1263,50031738748950),(1264,95668787273862),(1265,16242098295),(1266,7932942225442417565830),(1267,12483256422),(1268,16711983288),(1269,1134986279256711183),(1271,16912711773),(1273,50031470288921),(1274,1116994424628682904),(1275,97866870423610),(1276,6494024117452704669832),(1277,623997044361407767068206882996),(1278,100061598310439),(1281,65289669010057027776749704),(1282,97309933518862),(1284,136353267245134),(1285,481917598876090382),(1286,12214788186),(1288,97309933486094),(1289,105565331054656),(1290,1053944579265749130),(1291,4501487489728901693519),(1292,9150449851752541798464),(1294,463901001343385614),(1295,463901001410535438),(1296,10402136086),(1297,4353895502947090317359),(1298,4243215040154167599151),(1299,833230805940977702),(1301,531455546046693401),(1302,139102986346675),(1303,1067420189077553226),(1304,1695790),(1305,45943645788899282629476374),(1306,1117024663345430617),(1308,1080977169931051089),(1309,113811668656262),(1310,113801601138705),(1311,1080943079768596527),(1312,9596829718),(1313,1121515066753458342),(1315,972895730905194646),(1316,4612194978517701885969),(1318,936862535503896711),(1319,134706416476306),(1320,1116992771736944736),(1321,968389382498336903),(1322,119311374540934),(1323,1116998273120706712),(1324,7084387452663326171179),(1325,133055471313042),(1327,4464580493531110973495),(1328,463036122690466711801891700758),(1330,10201727009),(1331,10402136078),(1333,128655746359360),(1334,824256600021844102),(1335,6641625096038661234721),(1336,4722929499351238410332),(1337,6383294111765882896523),(1338,9150454355355659141272),(1339,9298280542513307254996),(1341,1094477526070509718),(1342,508932598966394894),(1344,128655746220065),(1345,53329468243985),(1346,1080992561818869856),(1347,1116998819050872928),(1349,131957033336999),(1351,1121502422369714342),(1352,16241320023),(1353,105559626563617),(1354,553978492321464352),(1356,136905573990569),(1357,118211594494102),(1358,819750799357165583),(1359,131957099815024),(1360,8154384215269987958920),(1361,7158165463548002771082),(1363,47833118097433),(1364,1094498968359362743),(1366,68727396376667),(1368,100616656593031),(1370,1080977166776877137),(1372,113262180917326),(1374,106115221397657),(1375,614091105973980459235259318432),(1377,138552290582606),(1379,134702725243050),(1380,43432856993809),(1383,62125561430033),(1384,4612167956919938048026),(1385,1099011914909311159),(1386,1134986279189749793),(1388,12214788192),(1392,68727396507707),(1394,70377133752411),(1395,8966176068551893532811),(1396,1094503917302538423),(1401,73146875104243433854058664),(1402,38690238463189494440665179),(1404,7084369463007519711265),(1408,55616491349509745386070151),(1409,576514084792107040),(1410,1135039063197065312),(1411,497712046973484638866670493838),(1412,109413085282471),(1413,76171514204273408931692711),(1414,1135007169977966695),(1415,508960090381475905),(1416,47832447057934),(1418,118761685926023),(1419,819734300173066256),(1421,8966144543353965183130),(1425,7969961829224957935810),(1426,16913399937),(1429,828762948696916136),(1431,409860005374984217),(1435,64383048328715367900954771),(1436,65289927034748691030958154),(1437,1121528811319795872),(1440,64985297376998169187655754),(1441,1094503914618151085),(1442,1139547611231781084),(1443,14832705692),(1444,614076596982460083579682824349),(1445,481938492550144029),(1447,12885639201),(1449,544999334170386520),(1451,1121530461929537689),(1453,4612122903329330561049),(1454,896278454763905098),(1460,4501442453732627988506),(1464,1094493471136735379),(1465,136355548946544),(1466,436899197472923677),(1467,123315045737123898500644930),(1468,133605831123122),(1469,544983388030165042),(1470,8965991420967171367046),(1471,8634004020802041372698),(1474,1053937981860438159),(1475,68727597654071),(1476,12507189738243388162054),(1477,596745435510014937464342061072),(1478,76171514204273408931684519),(1479,105565598990369),(1480,73450582442805770187129014),(1481,1058452027586117729),(1482,136902151168160),(1483,133603213631642),(1486,136352327721024),(1490,49483862368327),(1491,833236304170188832),(1493,4464643554371925901368),(1495,138550679920694),(1496,106115221397649),(1497,85217990074400),(1498,1121529913046376658),(1502,118211594018951),(1503,16980541533),(1507,131953610121328),(1509,1139547611231772898),(1510,9335079443521531822237),(1512,136355146293354),(1513,70427898814747242860322966),(1514,76473450448206100000424093),(1515,1121529913046393045),(1516,128655075270710),(1519,819734305005428752),(1520,132504104468625),(1524,1103448436743397464),(1527,833234654902837280),(1529,8117288054694580723851),(1532,136902151168176),(1533,1139544862318362829),(1535,131953878589552),(1536,9187505488733838868674),(1539,65289927079803932852248712),(1540,1121523865061171353),(1541,139103993299117),(1542,139104932823221),(1543,1089973926376145066),(1546,9150449851751937613857),(1547,65288746528717261354746001),(1548,1103514961828012178),(1553,139104597401773),(1555,8892393620597372199057),(1556,116004651491387),(1564,122105197422654854925770786),(1566,819754099772031030),(1568,133605831155925),(1570,6863008500583537836054),(1571,119311374639250),(1572,133603213615274),(1573,869287647553724561),(1574,106115020095641),(1575,106114483224721),(1577,62871485144761566481203340),(1578,990879889489027212),(1579,1121529913046163637),(1581,1067478468093370536),(1582,869296444452053046),(1583,1026923531458674856),(1585,7933036814230610911367),(1588,4501487493026295537711),(1590,873796744135131270),(1591,8966135548799832473746),(1593,968389382431228038),(1596,1053944573828915243),(1597,968391031765778567),(1599,8855274904080005603375),(1600,15369437304),(1601,7600576528956774875223),(1602,132504104665261),(1604,1053939631262097546),(1605,8744666513181148037259),(1610,100062000963623),(1614,113259361722383),(1616,508960090113040416),(1617,83018429882400),(1620,508942495175196686),(1621,48384350765111),(1623,7674710322558048206881),(1625,106115154485408),(1626,117659958960218),(1628,927847080649941007),(1631,8412584591307564245127),(1633,564559297937638673671957897362),(1634,837768498281513018),(1635,98967590600794),(1636,85768349687833),(1639,864790096045736000),(1640,9298276039463032791218),(1642,121510397894802),(1644,1067481768238899372),(1645,102264246067216),(1646,102816753819818),(1647,833262149740863630),(1650,594269251760900024081905549337),(1655,132500815208463),(1657,8966086007002491936902),(1658,9298212957725321977899),(1659,968374537145409671),(1662,1974499),(1663,435806883542358030672054009992),(1665,76473561182699992212930731),(1666,76473413397078220452782240),(1667,7195099482442733838508),(1669,1022384192871030826),(1671,7969961829223346929810),(1672,6494042137350181625991),(1673,9335115476167445512386),(1674,1121530463741477031),(1677,436884901741330464),(1682,136902151110825),(1683,139104597450987),(1685,8892357580805304238225),(1688,9187505488733570433170),(1690,111612913737874),(1692,128106997809320),(1694,74959009283906837427200087),(1697,1053921486031511568),(1700,134704335896755),(1701,9298212923638247186507),(1704,8597155634079757615298),(1705,106115221545133),(1706,8929061902373466046630),(1707,1121514518809747640),(1708,963853889583710222),(1711,136902150955161),(1712,896308694488260742),(1713,8855364996965891448886),(1716,7121262966551994310710),(1719,65288783476248604570755208),(1720,927841582420713487),(1721,15369650290),(1723,616555801939071663091001532552),(1724,106115020071065),(1725,106114214731921),(1726,562985691509030944),(1728,1425454),(1729,508960090381475872),(1733,4501523517975896342554),(1734,4722803382617142591520),(1736,508942495779250208),(1738,9150454355355390812312),(1740,73146875099735434166681735),(1741,106115154485424),(1744,968387179649744979),(1750,9187577558970179969174),(1757,1116991675178483832),(1761,819740354534367366),(1763,995384038738034832),(1766,1053945129424298158),(1768,132504104657065),(1772,139104395952301),(1778,10470252679),(1779,124806650757288),(1780,8412557571359201657000),(1781,1026919682631073959),(1788,136902151102633),(1789,111612980969628),(1790,4612194984015663161404),(1792,123615100178949695544115210),(1793,4612194984015327404061),(1794,6899906541816393212043),(1795,1090000867967975594),(1797,133603213631658),(1801,1094477526137757831),(1802,68915671629080378624761991),(1803,1094498966681591986),(1805,9335169523209788121261),(1806,626472622319213125292392915116),(1807,995384038737985674),(1808,1139544862250885292),(1809,136903225057464),(1822,810742502202212376),(1825,102816082665619),(1826,1026919682631098536),(1828,927840490828922958),(1829,927841584031326247),(1831,98967590600800),(1834,113256879095883),(1835,481918149437243418),(1836,481935743771074619),(1837,1974318),(1841,117659959230487),(1844,98967590600806),(1846,1116992771199459367),(1848,43435675926542),(1849,1139544311555645621),(1850,463918595677175822),(1851,36574359938862522055385113),(1852,1121498024188764299),(1854,113256140496911),(1855,43433930907686),(1857,138550948364315),(1860,8590934134),(1861,16711983320),(1871,124806113878154),(1874,1139547611231772845),(1875,828762947891437703),(1877,102816619405459),(1881,14351864159359312551942),(1884,1094498968627724434),(1885,2434136767347830231678982132613144),(1889,1121529912375124149),(1891,58337496888945382551404692),(1894,121510196510876),(1895,508942495779258400),(1897,139102986281131),(1898,139104933011676),(1899,9150553451042148909206),(1900,4612194960923368480800),(1902,139104530170069),(1903,136902151151776),(1906,43433863757862),(1907,950361788171845811),(1908,139104060121269),(1911,977343248056573984),(1914,65288746582760457151651976),(1916,16913350779),(1918,4612235521361185693788),(1919,391843407305375761),(1922,680106771759169623),(1923,9150404781668655431706),(1925,47832514355250),(1929,1049431081818857606),(1932,1135007169910759478),(1937,9187577548526832779416),(1943,9335174031210079502548),(1946,16644980855),(1948,128651115626587),(1951,8855256872091256094734),(1953,128656685883470),(1955,614073270923579871696223854624),(1957,7158165463545855164550),(1961,4722929486155488034848),(1963,1134986277444886544),(1966,131951865233435),(1978,76169927045596515364372512),(1981,453131393819343972443988688910),(1982,432388998896672800),(1984,7600923351755667136544),(1991,12483518599),(1992,66498483964537087903039633),(1994,481920898216353809),(2001,842270992692076576),(2002,842259452384034912),(2004,8255176763),(2007,1121529912375025817),(2011,8154420235271450837128),(2012,133603213615258),(2014,138554572234864),(2016,14362787959),(2019,1080962878159519856),(2022,9003105606937009922230),(2030,1026919682966642856),(2031,12214788211),(2033,837755299107913761),(2038,7933045820878902190230),(2039,55011880658555117379379254),(2040,8633945489401927565418),(2045,136351656632410),(2048,1139544862251368629),(2049,136355146326136),(2050,8633724803123037986842),(2051,15704481894),(2052,106114684493969),(2053,9187523499831867146419),(2056,837748702038147105),(2059,8855491099955487432747),(2061,1135043457754038391),(2062,1080963428250927248),(2063,927843781712404495),(2064,128650847346794),(2066,9298276008122253246514),(2067,1116994974384054330),(2068,138548129783824),(2072,66800715464475091397607563),(2074,7121240442505469853848),(2076,9335174031759029764248),(2079,105563317608481),(2080,85772108308513),(2084,1117024661198004336),(2085,100065759649816),(2087,102266796204086),(2091,9187559540725594644648),(2092,391856601444909081),(2105,131949382230128),(2106,106114483200145),(2109,1121502421430018193),(2110,869295894964707473),(2113,133054732361806),(2119,14362271834),(2120,684603224963620951),(2126,864726316786909206),(2134,132504104444049),(2138,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f742f18d2b0c09 0x360419f8e0b04a2 0xbc418887b1096 0x17ec329830b16f2) (w 0x15c31483390ea2 0x79c59586b719fa 0x158c2e385c90586 0x29ea160c2c30b92)) (q (w 0x12da019c0330062 0x379c4d344b78056 0x7741d78aa889eb 0x382c4e8853d83b2) (w 0x7343b489288ac7 0x166600289d1172e 0x37922d8cae90e35 0x18a449d86870a4e))) (q (q (w 0x11f424d8655069a 0x382c5a18c5b0ba2 0x2e5c2cc8033000e 0xb942b583090432) (w 0xce16183030bf6 0xbc01985f303ad 0xebc18485990582 0x75e16185b11552)) (q (w 0xc240eb826b1c15 0x2a9c43941d78586 0x96c2e7816d0ea2 0x4245cb814d005e) (w 0x75c2f985630222 0x79c74f862482db 0x9ae70585f30586 0x295c1a68e9f1c2d)))) (q (q (q (w 0x1f542e58e488583 0x1664161892288fb 0xcb423e8b430222 0x4440b6826b0582) (w 0x382c2b18e130212 0xbc16181d70be6 0x75e2c3860882db 0xc02135c1ed181d)) (q (w 0x81419b83298652 0x2c401c81c688fb 0x1eec34245878166 0x158e2f985628b63) (w 0x16f62848e130606 0x90a2dfce0b0a11 0xc0f686ef0ed2 0x1da475c45d58a12))) (q (q (w 0x142400280030486 0x1a1a2fdc5bf0222 0x94452b87c71c3e 0xc2de85fb03de) (w 0x3be42ea8109000a 0x15a462d45fb8b7e 0x17ec23e84f90c0b 0x16fc2848ef90baa)) (q (w 0x13d472245d586d6 0x14242ea856289eb 0x175626a8baa8ac7 0x7d46c08ee502d9) (w 0x158c53d8e0b045a 0x1c6c37745fb8a12 0x29ec10c823309ea 0x3be42de85090ac6))))) (q (q (q (q (w 0x13d62848e0b0bf6 0x158e4078673107d 0x227227ac4f51279 0x19c454045bd9e72) (w 0x18262de85fb9526 0x32243e382951a09 0xe744d0836b00be 0x24f40cd860906d2)) (q (w 0xb5c19f46179df2 0x189630985f885af 0x27921c2c385067d 0x1a34543464b800a) (w 0xcbe197833e8cd3 0x256207fc69d01fd 0x1724051466b877a 0x1b163578b228d6f))) (q (q (w 0x344a36fc6af1aa1 0x1a8448d46ef9342 0x11be31a846e8e2b 0x1afa1c0c33f0701) (w 0x18ec3a246bf837a 0x6ce31c81b28e73 0xc7237cc1ed0df1 0x6a427e431d8d46)) (q (w 0x1a6e34d86e289fb 0x4ea027c6af009d 0x17fc3d3413b837a 0x1a8e19f8a188bff) (w 0x14a37bce8b0ded 0x4741bb4053837a 0xc9e3b58326823b 0x2e2a1bbc6a5083d)))) (q (q (q (w 0x1a7c368441f8d1a 0xe2c19f83908d3f 0x3fe31f80fe8723 0x632335c3c10cd5) (w 0x1a4c538418d867e 0x47e196811e8d27 0x132167c1a9059d 0x18ec34f404d821a)) (q (w 0x1a9639380be8d3f 0x1b461a0833b000d 0x36023b1cf191009 0x109c2084773811e) (w 0x218433988108f0b 0x214c33888628f4f 0x1f062ea8f068f77 0xf24342843109f1))) (q (q (w 0x201c65087fc902f 0xa1e1438ece905f 0x2f6449e86171f45 0x121c2eb483b89ea) (w 0x2fc38d8601127a 0x5c428484f51076 0x13d418b8bd890e3 0x1e04338877890e7)) (q (w 0x142417f86008f03 0x5941b542ff927a 0x2fc17f84870e22 0x24f428484f51076) (w 0x90e769824285ff 0x21ee33880952009 0x1afa441c2711a35 0x2b241e48735085a)))))) (q (q (q (q (q (w 0x21ec01a83d91106 0x138c298810b0076 0x218c3478bab099e 0x173c7a182030ce2) (w 0x180c30d80070b7a 0x8cc1b586870d0a 0x26a411d86170486 0x142427a883b017e)) (q (w 0xc77c893d10e6 0x21c43c0867105fe 0x14c2101c93d06d2 0x2f3433582438f4a) (w 0x19c443182ff0406 0x2fc4d48ef90c2e 0x13d45ec85091076 0x14c2101c8710f02))) (q (q (w 0x2f3433585bd023a 0x1f5208ec8530a1a 0x173c343836904a2 0x18fc28489a9023a) (w 0x21c449e82030f02 0x13d441d80bf1df2 0xa3c0718fdc823b 0xbfe0de80ad0312)) (q (w 0x5dc03989170285 0xe41b4836b05fe 0x23c3968d81037a 0x214c0ca8ac900fa) (w 0x4747a180210216 0x142441d80bf1352 0x80c3d285310f02 0x21c427a8bd9127a)))) (q (q (q (w 0x25ec1b5411d8c2e 0xd3c3c08203023a 0x73208ec871127a 0x14243d581778e36) (w 0x24f41b4836b00be 0x35e40df87c68407 0x1412185d709c7 0x14244d486170406)) (q (w 0x29ac1b484f517b2 0x3792101c93d023a 0x5dc388424389c6 0x17c28489a90486) (w 0x5de49e836906d6 0x13d45ec86170f49 0x80c33881770a62 0x26da08ec11d14d6))) (q (q (w 0x3be408e90030e36 0xb40f1411d8a12 0x4720bbcb8500ba 0x336208ec93d1222) (w 0x374472742039aa6 0x33f438086870b76 0x28bc34342438576 0x171437a88b51caa)) (q (w 0xbc21c82431172 0x1a7415d801f0d16 0x1942121c01f138a 0x17243f588ab011e) (w 0x7c15d832f1052 0x1c6c02b45d7805e 0xbc21c848f1c36 0x185e2e28dcc80af))))) (q (q (q (q (w 0x175c6e880571b76 0x15e28c82bb0b92 0xd3c2e281c904bd 0xa94397808504e2) (w 0x17246c0802f1b36 0x146400f80570d3a 0x175c30b881a8baf 0x15c00f869d0b92)) (q (w 0x8437645d78a32 0x393c17b8c850662 0x66c121802f0872 0x17242eb8d81065e) (w 0xaec02b801f0d3a 0x7e28c8dd10a32 0x15e138894b1379 0x19341db8ba51111))) (q (q (w 0x13d4161893c8487 0xbde4d08c5e8577 0x7a400f83330425 0x10e422e853e8427) (w 0x3562197c6a1005e 0x1a840cd832f0386 0xcbe00f8b950956 0x7a198c2011b01)) (q (w 0x1a84459420f841e 0x14660f4811e89eb 0xe7c6598213041d 0xcbe19784f48baf) (w 0x393a04ec09d0389 0xf6c14f8293056e 0xccc04e872f0732 0x1c6204ec6a1003e)))) (q (q (q (w 0xe640868967042e 0x7c19983291116 0x206a04ec6a1013a 0x2740cd86a10d32) (w 0xccc3fc8171065e 0x354c3b9409d803e 0xcbe00f8333005e 0x1da427ac2b9060d)) (q (w 0x23c3ee86630402 0x185e00f8333005e 0xcbc30b811f041d 0x1a5435088bd003e) (w 0x7c19985d68c2f 0xbdc4b282b68baf 0xe6419782171bd2 0x27430b8329117a))) (q (q (w 0x18fc64086a10d2a 0x1cda04ec01f0666 0x360415b860f010a 0xccc01781370732) (w 0x20c017432f803e 0x198c10084f48c1f 0x366c27ac20f0e36 0x23c6c085cd0526)) (q (w 0xcbc307873707b6 0xcbe00f8333005e 0xccc6a985cd09e9 0x8479144f5803e) (w 0x174415c859b168a 0x10e41838d550c26 0xae600f8333005e 0x2094197819b0d31))))))) (q (q (q (q (q (q (w 0x28446c0460f813a 0xca409b839903ea 0x7c199832f0c1e 0xa2426e409d813a) (w 0x274592432f84e2 0x1fe204ec01f172a 0x345226ec01f0666 0x183e00f83330c3e)) (q (w 0xcbe10b832f041d 0x183c39783990106 0x1a84592877b1762 0x27400f8333005e) (w 0xcbc1cc461783ea 0x1cdc59280830c1e 0x137430b87830382 0x7c199802f03ea))) (q (q (w 0x178427c432f813a 0x354c1ed8d550732 0x107419981ed03ce 0x4c415c43db803e) (w 0xccc1838d550d8e 0x7c20e83db0bae 0x1dec65087828263 0x4c43f183cf099e)) (q (w 0x66c04e8333005e 0x107459283db0bae 0x7a04ec01f065e 0x2c9404e84f50a32) (w 0x27600f832f083a 0x2bca098cbf9003d 0x84c08f820f1aa6 0x4c400f83330a8e)))) (q (q (q (w 0x381c193840e823f 0x382c12a86870ba2 0x9a415b8fdd041e 0x4c408f8329042e) (w 0x18fc640802f0872 0x2b8208fc01f0666 0x133440d888b0c72 0x2c2425a85f505fa)) (q (w 0x7b40f38b0b1656 0x29445988bd116e 0x345404e811f1b02 0x2e32109c01f0666) (w 0xccc31f8b2b0de2 0x84c3f2811f003e 0xb542a14213803e 0xbc109830701da))) (q (q (w 0x84e6c0801f0666 0xccc4fd86630881 0x10745478213023e 0x32fc5fc4217803e) (w 0x31c199863f1902 0xade00f8213042e 0x3d2c09882891a0d 0x34410b80c7056e)) (q (w 0x7c1998a8f060e 0x9a41cc40c78426 0x7c19980c70426 0x3466a48d14818f) (w 0x17346c088f50fb5 0x1cbc45b801f0666 0x39542ec4213805e 0x117410988b50872))))) (q (q (q (q (w 0xbc21c88b70e5e 0x31cc6a48dac8427 0xccc01784390606 0x85e0638003003e) (w 0x28e45c982430eea 0x20c04e82130872 0x85c3954243805e 0x3d5c29b852f01da)) (q (w 0x27410982430e5a 0x292440c4217823e 0x1c8408f882b104a 0x12b2109c213042e) (w 0x10e46c080a5193a 0xca40fa809d005e 0x85e00f83330426 0x360c45e8a850cf1))) (q (q (w 0x16fc1078e0513de 0x4dc6a985cd0402 0x31c08f8217047a 0xca468a8603005e) (w 0x80600f83330426 0x7a45858ca31251 0x47c0178d8113c2 0xccc19480c70006)) (q (w 0xa4c098411f803e 0x47e100811f0263 0x72a098c1310401 0xc1c5ca80ed0382) (w 0x72e40d801f0666 0x4c46c080a5111a 0x27400f8201023e 0x7c16a80c70006)))) (q (q (q (w 0x2e540cd81ca813b 0x2fe2063c01f083a 0x7d40178e7f04e2 0x47e00f83330652) (w 0x3602098c5c90139 0x27208fc131023e 0x282c47341318b8a 0x11c4415808f0262)) (q (w 0x7c017811f013a 0x206c0478a0a8397 0x29634b80a48403 0x29401782011169) (w 0x4c408f81f50396 0xe6404780568397 0x20ac199802f0ba6 0x27423880a511ce))) (q (q (w 0x15e08f8131003e 0x47c40d83330fd9 0x7c063872f010a 0x7e01780570396) (w 0x15c00f85c51169 0x7e04e8e5b013a 0xbe31c83b51041 0x15e8208cc90ead)) (q (w 0x203204eca2d0231 0x3cc3fd40a58cce 0x144c72c40c78eaa 0x4c67418908823f) (w 0x5bc0b580550311 0x5140e1804482d7 0x6fc4c541cb828e 0x83e25c88b68403)))))) (q (q (q (q (q (w 0x84e0cd8a75207d 0x205210bc6311d11 0x135a121c87502be 0x2f7c399426982be) (w 0x121c1638600856f 0xb5602d816e8573 0x211c2898d831061 0x22b217ec841106a)) (q (w 0x23b40ce83279a96 0xb4c061419d910e 0x237a197c2f505e6 0x42d45064333961a) (w 0xf6e84e880e879f 0x10760cd81850815 0x1d2a1eac3d51089 0x20dc41e884519ca))) (q (q (w 0x1fbc31d88208883 0x12d60a6855e88bb 0x243a26bcd7d1179 0x245c60344dd820e) (w 0x13fe27f82da89eb 0x2f1c15b8a4915b1 0x221a2afc333141a 0x23c44045bf8a26)) (q (w 0x227433388bc8ba7 0x7e405289fc8baf 0x5ac0c1460f8642 0x16fe2df887482d7) (w 0x231230bc1f9200d 0x1a12326c8a10ce2 0x47477c86518bea 0x176c2e8466380fe)))) (q (q (q (w 0xc5c53582030732 0x4741618bd90616 0xbc4101c93d00fe 0xfb44df90030d0e) (w 0x2f64157868f07ae 0x131426480ed0586 0x24f408e8ef90cc6 0x1c6c23c43ed80fe)) (q (w 0x3be43dd83ed0792 0x36021f6c64d00fe 0x4741618bd90c2e 0xbd22e8c93d00fe) (w 0x1b142e78d810c2e 0xb0c5ec82af0d1e 0x24f408e84c901da 0xef434285f500fe))) (q (q (w 0x1fc08e8ef907da 0xf24218868287db 0x132426585f507ae 0x1eec34782f501da) (w 0x24f41618bd9055e 0x8438d84790c9a 0x1fc77c811d07da 0x198c30b8a308cc7)) (q (w 0xb0c5ec83ed0042 0xfb649e807f023a 0x16f47a186179dde 0x172430b8a9e8cc7) (w 0xe7230bcf430b7a 0x185c0cd85fb1986 0x47415f82c70f76 0x16f4326807f127a))))) (q (q (q (q (w 0xe7410f81188c2f 0x174233cc9830736 0x173c2e846178c2e 0x2fa480145d18c2e) (w 0x1fc77c8ed50d0a 0xabc3478a268c2f 0x1fc08e82c317b2 0x4e41cd4695927a)) (q (w 0x1a2c30b850d0d2a 0x14c209cd007153e 0xc5c18a900309de 0x2f6453585fb1b22) (w 0x24f403f811d0586 0x198a30bc3ed0b7a 0x16f42fd86171462 0x133c2de8a9f0272))) (q (q (w 0xbba09cc5d107da 0x1a1c80185b90406 0x2f64157868f08e2 0x171c01085d10586) (w 0x24f408e8ef90272 0x13ac36d420380fe 0x80c53587132006 0x33f42e384790042)) (q (w 0x2f6477c82af0272 0x24f403f811d0586 0x67a09cc5d107da 0xfb653282039af2) (w 0x2fa2e8c4f11811 0x207a1b0c361003e 0x2f2a30bc8a10cea 0x13e403f893d0b36)))) (q (q (q (w 0x1164418459b80fe 0x166c4b946639082 0x1a5622c88248b37 0xc6234cc1a920b1) (w 0x4447b43198b36 0x2dda35fc00d000e 0x1b1e581891b08aa 0xdb2376ce131251)) (q (w 0x7c53a46f184da 0x1c0606f886a8deb 0x1802395c6031df9 0x1cb616284870e36) (w 0x50a3b9c15f0f6d 0x7ca3c0c14905c6 0x184c54c41f39af6 0x1a8e53586a28f4b))) (q (q (w 0x1fea2bcc30b0af1 0x1e9426d446988d2 0x100425882268f6f 0x33ca258c08f0ce2) (w 0xafc3e34671800a 0x13223edc36b06da 0x3b723eec48309d2 0x3f3432d47e58a4a)) (q (w 0x1a1476685f88fd7 0x1c9c4c8891a8fdb 0x26445a947f9817e 0x248439388071016) (w 0x1fe64e280bf0ff2 0x1fe441dc7270ff9 0x2fc4af836d029a 0x21ae117892c8ff3)))))))) (q (q (q (q (q (q (q (w 0x39c450e85910d81 0x104c41e46c187a2 0x104e5358833067e 0x312408c835f1a49) (w 0x3c4a1afc6130ea6 0xce475348718452 0x7c1d0883290e7 0x21ee00f86468743)) (q (w 0xe8419f85cb0469 0x158c7444235803e 0xcfc21c816d0b96 0x8d61d08235003e) (w 0x11dc1d0c15f044d 0x158e00f84e088ef 0x872441c27b1131 0x2934183421d9912))) (q (q (w 0x223622780311113 0x224621c816d13c5 0x158a449c01f1299 0x224421c816d00fe) (w 0x223401488889123 0x223604087369113 0x1d5a15dc2bb00fd 0x135c40d45738ae6)) (q (w 0xd841da8e8889af 0xed420d8818876b 0x4ec2c343b589ae 0x4ee1388a3f012e) (w 0xaac217842d04b1 0x7c711892b0792 0x91c4f485c70012 0xed220dc0030b96)))) (q (q (q (w 0x8d400f833f13ae 0x4ec1da44d79122 0x135c20381bd02ce 0x224411a801f067e) (w 0x133c21484251b02 0x66c05788928277 0x10a469c865f0276 0x94015859b077a)) (q (w 0x2c2c30a841b1112 0xb8425089e91bd6 0x42418185c71a2a 0x173c4488873040a) (w 0x106c44484110672 0x12846f58b0b0c2a 0xc0c4f48d1505c2 0x21cc10285cb0b8e))) (q (q (w 0x224400181090672 0x3b6446f40258b9e 0xaa431c88210057 0x166c2b1413b86c2) (w 0x36621dac89102cf 0xbc1b0441b800a 0xd840129090805f 0xcfc48d84cf0936)) (q (w 0x12862e38921003e 0x128444880370935 0x171c00f833f1242 0x128621c816c806f) (w 0x135e1818a8b2015 0x171c4eb833f174d 0x135c1834587803e 0x44452984eb0b0e))))) (q (q (q (q (w 0x15b425083610936 0xdc12d85c70c72 0x166c0b68896806f 0xcfc21c80371d12) (w 0x44426f4037803e 0x12844f183b48943 0xed46c882a889af 0x9622c3c30b0b8e)) (q (w 0x109c439c39304e2 0x3004495807518c6 0x172c123870f000e 0x126c0888c7b02da) (w 0xcb419b84d70b0e 0x2400184390616 0x96c2e3801f067e 0x3441814037806e))) (q (q (w 0x171c0888a53060e 0x224470984a080eb 0x184c7918ed481a3 0x941da89e30276) (w 0x171c01b80d100ea 0x206c5f788bc806f 0x296c0b68b4500ea 0x24ac631871d084e)) (q (w 0x44463d8a53000a 0x22c424d8c0109d6 0x10e42e78d81006e 0x220c39740758012) (w 0x215400f833f00ea 0x360401b87ad115e 0x18e41da40758b9e 0xdc45980751116)))) (q (q (q (w 0x211a01bc5cf1b02 0x2da428685131daa 0x5b4407883502be 0x20dc21c868f0ada) (w 0x294c239801f107a 0x59c01b82350222 0x1d401984de80eb 0x171c2e785cb0e36)) (q (w 0xdc11a801f0222 0x94277849a8067 0xaea012c03310f6 0x44452940338b8a) (w 0x1d67d4881a806f 0x185a068c5cb0575 0x15942b5807f15a6 0x3ae406b8b968277))) (q (q (w 0x1d9a0b3c2c31552 0x3fc211ac7550cce 0x91e19f869d0d2e 0x53a1dacb090995) (w 0x15f452f414f899e 0x12860798592884f 0x18f405f85c70041 0x135e31b800105d2)) (q (w 0x11cc5068513142d 0x171467e83b31722 0x43478ed511be 0x171c43e834f0c6e) (w 0x135c31e80bf1166 0x137e31d82e9128e 0x237c5068513029d 0x18dc00084e70db6)))))) (q (q (q (q (q (w 0x2fc45984df09d6 0xba44a384d70c7a 0x107c3bf414f8c76 0x66c0db8af90362) (w 0x137c277904b029e 0x251c31e80bf1166 0x141a0a7c63b05d2 0x237c50688b30a26)) (q (w 0x18f405f80211daa 0x251c31b80010c76 0x174432041b185d2 0x3b41de85370922) (w 0x11cc26486c50dbe 0x283442f88c10362 0x22cc4a3863d017e 0x12420d8c63b05d2))) (q (q (w 0x2fc4a384ef0c76 0x32840dbc2e90c7a 0x21f40d884cf1166 0x18ec174814f178e) (w 0x13ac27388168363 0x217c460863d017e 0x18dc00086130c76 0x1faa20fc2e9128e)) (q (w 0xd3c20f84918cde 0x18dc00086130362 0x220fc2e9128e 0x251c1a786370922) (w 0x2c0a248c1b105d2 0x144c24884cf036e 0xba4506868d1166 0x6de31d841f11be)))) (q (q (q (w 0xba45068af51165 0x107c46f81b70c06 0x6de346868f0c76 0x6dc2d385cb0765) (w 0x237c0d8814f178e 0x6c6174863b083e 0x25f437e8ed90f31 0x107e85a8834836f)) (q (w 0x7440ea874f0f71 0x1d5c07b88ba83a3 0x1a5c7a941d58ffa 0x16042e488ea8923) (w 0x221439d88ab0802 0x190c38480990122 0x266477871b11ca 0x20a445581ab1285))) (q (q (w 0x26404a84b70e76 0x23bc00f884500fa 0x1cec0d58ece8133 0x337c13881190516) (w 0xb7442288d104de 0x6ac14344d78616 0xbfc81241ab908a 0x1cec01c8aa10d0e)) (q (w 0x19ac3ee83c90356 0x914128824f14ae 0x172447584d7142a 0xc1c53d82af0616) (w 0xc103811119ee 0x6ae00f88d110de 0x7c19f86b71175 0x91404c81aa848b))))) (q (q (q (q (w 0x8841cf40998bca 0x91627183668357 0x1f1a000c0010841 0xb5c45c424f9dbe) (w 0x194c21d40018002 0x1b92143c5bb0bc6 0x2c0c48d850f08aa 0x89a090c1211366)) (q (w 0xb5e0ac890d0182 0x26ca17fc3791cad 0x81c07f40cd819a 0x1c8c0d2882c86cf) (w 0x15241ff83ba834b 0xf440d9820909a6 0x143c288899a87ff 0x134e0d787568843))) (q (q (w 0x1d8226bcbcb0001 0x1a74350876508e2 0x139e83d8e3c89bf 0x137e34b84df0ecd) (w 0x100a287c5390001 0x64438f45379c3a 0x1e7c3ce80951456 0x16c157894f1cc6)) (q (w 0x9b43788369029a 0x3f042e7819b017e 0x170c1de83dc8323 0x17fc0f08687006a) (w 0x39cc17b8365039a 0x2fc0fb879e84db 0x1c7c04187f68a73 0x66c05f85391e16)))) (q (q (q (w 0xd41ee8b07003e 0x9b41b582af129e 0x7c1ce830b022e 0x89410c8677133a) (w 0x8f41cc8e7305ee 0xbdc10c819104de 0xe641858677133a 0x17242e785cd073a)) (q (w 0xd600f87691ce6 0x45e76a86910c49 0x1fe20c8c6910ca1 0x209c0c885f90c06) (w 0xdb41b4811713ea 0x1da401a82331c86 0xe6433b801f0b92 0x2c6a01ac39d0336))) (q (q (w 0x1fd40cd81e71766 0x2fa44334117803e 0x34f42e486bd10be 0x18944378117133a) (w 0x241d7800f0026 0xe641ce80350762 0x268433b801f017e 0x312430d8d02806b)) (q (w 0xa54146828905ee 0xa547104035806a 0x45c1338ac6822f 0x14da08bc28d05ee) (w 0x105c32e823f0b92 0xd408b8399003e 0x45c119826a822f 0xe0a01ac01f006a))))))) (q (q (q (q (q (q (w 0x45e6c086a1192a 0x45c403874d05e9 0x1a843fe41179b02 0x3a241788191900e) (w 0xabc28480bf1522 0x1cc400f8e6306d6 0x94431183450472 0x9341cc830b03da)) (q (w 0x1d5a133c01f04d6 0x1c9c0c8426d89be 0x26844e787c6852b 0x7b41288623068a) (w 0x99c0a6824d0732 0x3652128c01f04d6 0x7c4b0824d0c26 0xe742d68a7484cf))) (q (q (w 0x9ae0f6801f0736 0x1a1c76a85e11b29 0x20ea1c1c1e7003e 0x6b445d43dd8f82) (w 0x3c2c3fe44df8e76 0xf7426f89350a6f 0x271434182af0c06 0x9540a68369128a)) (q (w 0x313c3e3830b068a 0xe6c1ce89990fb6 0x9440f689a1017e 0x2a740ca4539803e) (w 0x66c1ee80be8a93 0xd144a2830b0a72 0x175429b43dd803e 0xf740a6836b055e)))) (q (q (q (w 0xd144a2830b017e 0x212441d43dd803e 0x14344e2836d029a 0x180c342843b12c2) (w 0x66c00f80bf07ba 0x1cea1eec3450a72 0xd141ee880b1dfe 0xd400f8d81017e)) (q (w 0xf7629c81c30336 0x14de00f87270a91 0xe64126836d029a 0x14e40cd81c307ba) (w 0xf7601a801f017e 0x321414c8dc70705 0xdb413580350732 0xe0e12883dd04ce))) (q (q (w 0x92c02384e50161 0x14341ca8b471bca 0x5d40e284f904ae 0xd2c2388ed5052a) (w 0xdb40a681e703da 0xda4135819b0706 0x2fc12883dd04ce 0x66c0a6883b003e)) (q (w 0xf74133826b06da 0x92e00f80bf04a2 0x100c5e5859f06bd 0x92c4d0861309f2) (w 0x45c581425188e2 0x5d41b58291055e 0x11c432f84cf038a 0x398c28680bf1522))))) (q (q (q (q (w 0xa7c111821f006a 0x66c12582f71a4a 0x94400f8c0f0f8e 0x71630f81179342) (w 0x71408b82dd1e45 0x129406480e6822f 0x39e19e82e68193 0x39c17b90351a49)) (q (w 0xda412781750192 0x26840e2811706d6 0x1a8444e40c98496 0x16743ea40e7914e) (w 0x7c6078687006a 0x92c0648c0d04a2 0x306400588fe822f 0x1a1c6068c0f022e))) (q (q (w 0x7c12880c90d0a 0x3da064c24b006a 0x20438b873b162e 0x22aa08bc01f032e) (w 0x1fc45188a70d36 0x27143a9800108de 0x29d437c82e505ba 0xd400f80bf0736)) (q (w 0x2c0c52841c58192 0x1f7c516850d00fe 0x16c2127c01f138a 0x7c731824f0c36) (w 0x3240e2819b09b2 0x75664a81d4849f 0xa7c1cc830b1e15 0xb3c3fd4117822e)))) (q (q (q (w 0xabc08b88070e8e 0xbdc0e2819b128a 0x398c0ea824b049e 0x2fc06480351b02) (w 0x66c73187df003e 0x398a08bc01f038a 0x28cc3fe424f803e 0x36044a288bb192a)) (q (w 0x93c01a801f0192 0x95e2e3811684a3 0x95c72580f71109 0x7c05f80c91b02) (w 0x150c6c04257806a 0xd40e2819b04ae 0x171c3a84257849e 0x66c12b8197011e))) (q (q (w 0xd40e281171b02 0x13f43fd4117849e 0x94405f89c90e8e 0x45c00f80c9128a) (w 0x1cbc04084ac8193 0x66c29b4117992a 0x53400f80bf0736 0x25ac01a839b0386)) (q (w 0x9fa0e2c24b0192 0x176c17b87d506ca 0xbd2127c2a10b8a 0x1c7c31e8101162e) (w 0x404567880684a3 0x360400f8251105a 0xdac157836d045a 0x46c24e81ca84a3)))))) (q (q (q (q (q (w 0x3224001852b168e 0xb7c3418d270b72 0x4fc04e82e1057a 0xdb41b582510542) (w 0xe6c0cd81c3038a 0x324404896b0732 0x2fc4d080350496 0x31e201ac677003e)) (q (w 0x72423890170d42 0x1a84123409d9b02 0x4fe0af80ba8193 0x33d2064c0c91169) (w 0xcfc04e881b0d2e 0x276064822f04b6 0x71672786970f95 0x26642388b3b1dbe))) (q (q (w 0x87c17b41c9867e 0x270c1cd839d19ba 0x72619f89990392 0x14cc1ce84b3181d) (w 0x2740e48b25138a 0x726116833f003e 0x10c40ba871b0fd9 0x303c30984f91daa)) (q (w 0x2c944e2836d0a66 0x8b40e5c33f003e 0x237a123c09d0392 0xd42125c8b30d2e) (w 0x8b40e4809d0336 0x321412783988393 0x272434b87d6849f 0x94619f801f0ffa)))) (q (q (q (w 0xf2c62b86c30001 0x132c38d81c5838a 0x32142bd858511be 0x1d9c1a2896709de) (w 0x92a12bc9c3067e 0x1614265871b038a 0x259c2778c850af6 0x95c34b8757068a)) (q (w 0xdb20e2c33f1386 0x276a127c33f049e 0x93c18582579446 0x7141b48471055e) (w 0x2fc07980ed0d1a 0x91c12881c90202 0x7c12d822d0192 0xcfa04ec09d067e))) (q (q (w 0x1a5c40641c584da 0x72619f801f0ffa 0xa941388cef04bd 0x2c94123c09d067e) (w 0x30640058c88849f 0x7c3858533181e 0x712128c4b3067e 0x70c0e0819b0942)) (q (w 0xb2c19e901d0736 0x27140c884b304a2 0x91c12d833f003e 0x1a3412b4247849e) (w 0x11c419f801f1392 0xcfc1cc830b055e 0x342c312424f848e 0x18140e5895f01b2))))) (q (q (q (q (w 0xb7434584f90b4a 0x27141a1801f0192 0x195426440c9867e 0x255c17b89d112c2) (w 0xb2c16687e7006a 0x93c4e283430192 0xb741ce809d003e 0x326123833f0732)) (q (w 0x7140e4868d1455 0xe6418589c3068a 0x32412382af067e 0x91e08082f48193) (w 0x2b0a127c5c70709 0x7e4131808f0b8e 0x72604e81c90496 0x331a125ccd10001))) (q (q (w 0x2128ce490e9e 0x2d244cc42578c02 0x7c0f681e7190a 0x7e4772426788e2) (w 0x93c00f89c913b6 0xcfc0e48471013a 0x27604e8a048393 0x7240c8819b12b5)) (q (w 0xe740e2833f003e 0xe640e489c5068a 0x1a8440d424f867e 0x1a843bd426b904a) (w 0x274127426d8f06 0x3f1c3508e4e813b 0x9fe0e489c4849f 0x20439786a11119)))) (q (q (q (w 0xa6414f824e8523 0x5444fb4295867e 0x9b4079890d029a 0x66c0e181c1038a) (w 0xcfc00f8191073a 0x27414882950192 0x72413f8b250a66 0x3cc3ef882482a3)) (q (w 0x70c18581c5144a 0x41ce83990336 0x1a8438d88d9136e 0x324148829502a2) (w 0x14cc00f8191013a 0xcfc0e4827f164a 0x3261ce833e813b 0x54645986a111b1))) (q (q (w 0x72643386a110ad 0x272136c61b2001 0xcf4127427f8b8a 0xa564b480008523) (w 0x16a41308b2f18fd 0x2d1c83a8175193a 0x1a1c0cd8655009e 0x39c61180c90732)) (q (w 0x2c940a881f90b96 0x7c13f8191013a 0xd0c14840c9867e 0xa461cc8175867e) (w 0x32619f827f0192 0xe62165c0211689 0xcfc06481c5068a 0x3242da82908193))))))))) (q (q (q (q (q (q (q (q (w 0x9fc592809d067e 0x197c111824e8193 0x5d460082238fc6 0x2742b485b50b66) (w 0xa4613f81c9164a 0x88e0ba82231649 0x13ac343871d0be1 0x2c940ba89e90446)) (q (w 0x9fc0c881f9013a 0xa44138833f003e 0x17440748ec68447 0xf2452786df1aae) (w 0x2c0308c010a56 0x1874703840f084a 0x7bc611824d0d0e 0xb2c2ae822303da))) (q (q (w 0x172c0a880c90522 0x27459281c9067e 0x14ec07340c984fe 0x308c30186130002) (w 0x7c05f809d0322 0x2c94064803504d6 0x91a0e4c27f067e 0x2fc0fc82b10d1a)) (q (w 0x7240ba85470002 0x2c94064803504d6 0xcfc00f827f0322 0x5d41cc827f02a2) (w 0x1c1413f833f0392 0x17244e2409d813a 0x396a064c09d1b02 0x14cc1274151813a)))) (q (q (q (w 0x2746c082891bf2 0x5d619f80c908e2 0x1794597841704d5 0x11c40c8809d1b02) (w 0x9aa0e4c33f003e 0x184c4b081cb165e 0x6440e281c90002 0x11c46fc801f049e)) (q (w 0x3241cc8345067a 0x36040ba839d0336 0x11c4073833f013a 0x1fea064c33f0192) (w 0x173406440e7988a 0x2c9204ec09d1b02 0x3a2404ec09d02a2 0x14220a8c9470193))) (q (q (w 0x2c002811d129e 0x64604e87c282eb 0x2b920e2c6710001 0x19943b341c9813a) (w 0x199443f41cb8ebe 0x199446b4223910e 0x66c4c58264848f 0x99629f8320849f)) (q (w 0x9ae1b08167017d 0x9fe4a08f2f1521 0x221a148c09d072d 0x23c42542cd8cce) (w 0x85e04e8216859f 0x215fc2bf0001 0x17f400042dd8c36 0xb864a7800085bf))))) (q (q (q (q (w 0xe4a172c5f70001 0x1794245433f813a 0xd4604e891a8697 0x21afc09d1605) (w 0x186400043658c26 0xe1604e864e8707 0x21c9c4830001 0x17d40004395890e)) (q (w 0xe6604e867c872f 0x6621eec09d0aa1 0x17941684199813a 0xb0e161800085a3) (w 0x2201c6150001 0xb1400042c7858e 0xe3e04e838e858b 0x220bc5e514ed))) (q (q (w 0x2b9c00044839552 0x122e5a28000890f 0x110a24eca7b0001 0x11e40004443813a) (w 0x128604e87cc88f3 0x2252cbd70001 0x27430644ad89f2 0x11d623a80008967)) (q (w 0x1baa26ccb710001 0x27425344e58bca 0x13ae04e8d8c894f 0x260227ccc410001) (w 0x315c00044fd8bca 0x14e62f28b0a8a6f 0x229dc9b70001 0x1794247453f8c52)))) (q (q (q (w 0x151e7098000891f 0x22a4cad30001 0x179431345519c16 0x15b663780008abb) (w 0x22c0c5e51c0d 0x3ae400045879daa 0x14be04e852e8b27 0x74a2d2c09d1205)) (q (w 0x17944f141d3813a 0x16c604e86e28b5b 0x420a2e8c5e51e69 0x17940c645db8bca) (w 0x17864948000831b 0x2051c09d0145 0x17942ad423b8476 0x36e2f280da8ab7))) (q (q (w 0x210dc09d0435 0x179407c41cd839a 0x86010800081f3 0x2282c5050001) (w 0x17cc00045f19722 0x17d65be80008be7 0x22fbcea50001 0x1a7c00045f99686)) (q (w 0x17fe2f286f68bfb 0x142300c6dd0001 0x2742374051813a 0x18162f28c0e88df) (w 0x2306c09d1ef5 0x189400046139e5e 0x185e35e80008c2b 0x230cc9bf0001)))))) (q (q (q (q (q (w 0x1fa4000461b9d86 0x187e04e8f468c3b 0x1e82311c7710001 0x2741d64625813a) (w 0x5b60b68000875b 0x188203fc5e500fd 0x179432246218bca 0xb0616080008c4f)) (q (w 0x229ec53d0001 0x179406e4629972e 0x14262f2850881bb 0x22ccc5990001) (w 0x26a400044b7896e 0x19162f28a4e8c87 0x2327cbb50001 0x1edc00044db89b6))) (q (q (w 0x194e3e880008ca3 0x232ac7db0001 0x274363465d8f4a 0x19c639680008cdf) (w 0x215cc2b90001 0x1f94000467d8dda 0x1a367dc80008d17 0x48204cc0990001)) (q (w 0x179420d4121813a 0x17963ee80008837 0x204ec09d10e5 0x1f84000416782ce) (w 0x9b613680008d23 0x2165c2cb0001 0x32c00046979f5e 0x613580008197)))) (q (q (q (w 0x9ae82783170631 0x20d440785e7107d 0x179e31c80c88633 0x3234ec6330191) (w 0x322147c28f0516 0x5bc0c2469f80fe 0xd7a350cc5502df 0x6e426946b78a1a)) (q (w 0x134e267835e8373 0x1a7a35ecfdf0191 0x41d462e46358c6a 0x1db43a3871f0736) (w 0x68c0d481ad0fe2 0xf9e0cd87fd07ce 0x2032361cbaf0191 0x3f0406446c58392))) (q (q (w 0x251407c80208d8f 0x1b6e7ef869e81f3 0x409a36ec1c10ca9 0xba44a3414f829e) (w 0x1b7c2e382ca8dbf 0x18f405f86370b76 0x11b42f142cb85d2 0x17f4042857b0e5e)) (q (w 0x21dc64a88b30d82 0x2161748837116a 0x322236c46d184d 0x2c4405f45fd8b36) (w 0x1b7e165869e8d83 0x215c1e485c70109 0x17142dd86830706 0x322042cd8103de))))) (q (q (q (q (w 0x26644a645fb8bf6 0x11ac2c646e38336 0x212235c52b168e 0x2fc16585c90bf6) (w 0x11ac1ea85270b8a 0x1a1c3418383053a 0x266437181e70b76 0x216174819b0dbe)) (q (w 0x123c34385c70041 0x4c394446b8b76 0x212247c009001e 0x1a7c256408588d6) (w 0x11ae2dd82cb010a 0x12b22c1c58308d9 0x17522fdc5bb0dbe 0x16f453580bf062e))) (q (q (w 0x3242eac2e90272 0x16ec34186030596 0x15ec2bb80be8dc7 0x171c23688850042) (w 0x21ac141446d85d2 0x169413d81d3061a 0x2f54236861f0e76 0x21bc42288e511ba)) (q (w 0x360437188cf0f8a 0x7bc17486770b92 0x17ec0b8846b0492 0x16ec36f86870d16) (w 0x14aa0b8c2670b8a 0x1bbc2c641d38772 0x1a0c25181d3168e 0x11c42dd81e70d0e)))) (q (q (q (w 0x2dd440d41d38536 0xba405f876f1032 0x5c60b881d283cf 0x400a0e9c07f0521) (w 0xb2c2e280c90baa 0x1b7c2dd84ad02e2 0x5c4301843a82e3 0x92622f819882e3)) (q (w 0x2532133c6411165 0x3c394428387da 0x133c78242cb8012 0x13746b7890f0d5a) (w 0x1040cd8ee90d22 0x11ec0c88a80861b 0xee600984f48323 0x16bc38d827f0321))) (q (q (w 0x1ab42928b4f061a 0xab45e680410772 0x191c0cd894d0026 0x2da13fc5c70a4e) (w 0x2d214ec29d00e2 0xa7400882a30136 0x34ac02085c704fe 0x25341568647179a)) (q (w 0x2c00980050336 0xd04008409b8a4a 0x9fe00988690676 0x37c0bf80cf1342) (w 0x2145f08a6500f2 0x26c00f847107ce 0x1e6005819b0a4e 0x26e45881a30ef9))))))) (q (q (q (q (q (q (w 0x34ac1e4804102e5 0x1dcc16f40cf854a 0x1ddc01a876f02e7 0x14636810701a6) (w 0x9fa156c00b0026 0x128c3bc82ad01c2 0x4c286807b019e 0x10ac55f42ad8016)) (q (w 0xa9423883bd0b72 0xd40b981e6861b 0x9fc63681070d5a 0x38424b84a3113a) (w 0x15c15680cf0346 0x26c00980050a1a 0x66c0cf830d00f6 0xf9c23880850016))) (q (q (w 0x1e603c840b003e 0x38619d83410019 0x68c37f4173873e 0xa467f41e792fe) (w 0x2401c80cf1f6e 0x15c0b9807b03ce 0xa9418683e7010a 0x67c04d801f08e2)) (q (w 0x15e03c819b0816 0x53c2e2893d0191 0x5203dc471003e 0x1ea04dc97f035a) (w 0x21433b80571012 0x155400f83e708e2 0x21e4276841280f7 0x5f403386d70052)))) (q (q (q (w 0x66c2e28caf016a 0x191c020805700f2 0x642042c1af129a 0x13b42e386ad0c5e) (w 0x1902067c6470b8a 0xc2c07682f303f2 0x52c0a183e7182a 0x35dc1ea80cf1dea)) (q (w 0xa8c6c08ccf01c6 0x149c0d78085052e 0xa7403c82cb169e 0x15c4a686470082) (w 0x42c4bf40858336 0x33e0be80670286 0x5fc0858fa505a9 0xa8c72780e30f02))) (q (q (w 0xa740678caf00a6 0x2140cd86470082 0xb2c1e4894d1a56 0x15c292852700f2) (w 0x177c1fd405380f6 0x1e046b78ee90236 0x1e41518e4f1dea 0x66c02b8041053a)) (q (w 0x50c014897e819f 0x32bc05a817d00ce 0x1040cd8053019e 0x253469580850c8e) (w 0x149c03c82cb0792 0x14e03d80570a4a 0x22cc33f8c8308e9 0x133c2f185c70e36))))) (q (q (q (q (w 0xb7a067c5c507ea 0x57c16e881b057e 0x393c2e38b7f0316 0x311c35680cf0546) (w 0x14c26785c509da 0x34ac020829d010a 0x191c5a782cb0792 0x14340cd807b129a)) (q (w 0x15c293852500f2 0x172c01040539342 0x87c171800c80af 0xf9a03cc39d0736) (w 0x21600f807b83a6 0x2bc62983f70989 0x53e34e8802819f 0x5ce1f3882f0fed))) (q (q (w 0x5020bec7b111d9 0x15c4c3403b8076 0x1fc333813911aa 0x159403f84751142) (w 0x23420c5c3c70ad6 0x39a425681f90e26 0x200446a82af1b02 0x4ec33386430b9a)) (q (w 0x333c2b488a100fe 0x19340f781f103d6 0x6e43d8413b89c2 0x320420b8339099e) (w 0x18dc315880111a2 0x333c2b383c70276 0x7bc0f587cb1162 0x32020c8c8a103e2)))) (q (q (q (w 0x7e417787130616 0x17246c08e690c76 0x7bc0f881eb199e 0x190c2a482af1002) (w 0x6462b585650322 0x7c43218ee71ae5 0xde448a86428373 0x7bc0f881eb199e)) (q (w 0x155c128427f903e 0x2314734822f04fe 0x17246c085c50b8e 0x7ac3e58191103e) (w 0x6464d081ef03e2 0xd22128c1110835 0x230213fce8b09de 0x2d6c3ad42978c66))) (q (q (w 0x7ec2d580a709de 0x22c42b583c10372 0x4ec4d087cb103e 0x7ac6678d8104fa) (w 0x64446481ef03e2 0x18ac1c68c80814f 0x23246c0827d014e 0x26843e583790322)) (q (w 0x7bc0f881eb199e 0x29e2e6813b103e 0x23244588dfd1141 0x26843e583790322) (w 0x7bc0f881eb199e 0x29e05388c5103e 0x15ac2b282970a91 0x9fc46840a7814e)))))) (q (q (q (q (q (w 0x200431e8631111e 0x322053c13b014e 0x18ec460413b8316 0x4ec053801f1002) (w 0x4ee36b897e814f 0x3220c5c94d0126 0x24ac227419181a2 0x83c45a41b98126)) (q (w 0x1a1405185d1117a 0xe4c24c84970b56 0x113c49584670b96 0x29c24d83af0b8e) (w 0x1e642f7874283d7 0x3b40f5807d0126 0x12fc24d801f01a6 0x3b418941eb821a))) (q (q (w 0x7be03e81eb003e 0x2a2c18083291a91 0x1cec32d8e230cbe 0xc2c2a08717064a) (w 0x12fc07681bb067e 0x7c600f85dd021a 0x7c40d2c1a50e95 0x171c22785cf1b02)) (q (w 0x7c07681eb03de 0x7c0d241eb821a 0x158434e816c834b 0x6940dd85410e66) (w 0x34421c85cf1b02 0x195a0d2c0ed021a 0x173c2e38d811b22 0x34c3cc8743034e)))) (q (q (q (w 0x43425f849b003e 0x170404e41bb8616 0x19142d5409d8a76 0xcdc006809d09ca) (w 0x1c6c2e3830b1486 0x1394125409d814e 0x8941a680471dd2 0x295c2e186cf0162)) (q (w 0x7c04e83da83df 0x1c6c0f7864706e2 0x7c2e785c7088e 0x103420480930936) (w 0x34c076806100b2 0xbe417d810d097e 0x18c0f581bb034a 0x22da04ec1eb0376))) (q (q (w 0x86c45d88370ae6 0x69624d801f0c4e 0x6ee45b869b1165 0x75a0f7c21b1176) (w 0x7bc32d865f072e 0xebc0d283930792 0x29c6c0849b01a2 0x1842e785c70c8e)) (q (w 0x12fc00f80d30812 0x3d2c04e81eb021a 0xebc25f849b013a 0x2504270406181a6) (w 0x7c06885c70b56 0x311c24483bf0932 0x6e2030c0d300c2 0x6f44d2409d814e))))) (q (q (q (q (w 0x12241df83e0834b 0x18426180d30062 0x18605386548063 0x1a140dccef90191) (w 0x335401885cb1f82 0x75e06984890932 0x22ca0f5c1a90e91 0x3220f7c7331506)) (q (w 0x7ee7ef81f18272 0x83e01885cb03ae 0x22c3928b17065d 0x173c6c08a9d0102) (w 0xada10dc34f0092 0x5940d280c9147a 0x75c2e5813901da 0x34c01880030226))) (q (q (w 0x89641682b6834b 0x86e486821b032d 0x92e2e78d81044a 0xebc04e80631bf5) (w 0x3b40d2824b8496 0x75c261820f0726 0xe4c12541a58062 0x3b40d28125082a)) (q (w 0x44c0eb820f0986 0x49606980310006 0x19c0de86890f15 0xebc4958093013a) (w 0x18c1b641a5814e 0x86a031c165089e 0xfcc30c821b928e 0x18c21583c90a52)))) (q (q (q (w 0x290405383af0726 0x16aa031c393034a 0x102404e821b06ca 0x18c296852b168e) (w 0x171c25f80ed024a 0x75c261820f0726 0xc40018113075e 0x277c506406381a6)) (q (w 0x49609c80c908ba 0x4920d2c5611461 0x75c2e580ed00c6 0x172c0f840638062) (w 0xf2210dc1d7024b 0x27420480590d12 0x59432a40598126 0x29c0cd894d033e))) (q (q (w 0x29c49580588497 0x9fe0d8845c80b3 0xf9c02c824b0436 0xc08980630336) (w 0x130c01880d3075e 0x18e0eb820f0726 0x86e04d810b14c9 0x18c10d80ed0349)) (q (w 0x520d2c0d303ae 0xc3c1794015947a 0x7e4392871705ea 0x65c0258a9d0102) (w 0x8946c081ef121a 0x5c08585cf1b02 0x86c0d2834f002a 0x18c01880d301da)))))))) (q (q (q (q (q (q (w 0xda200ac1d7041e 0x18ec2d580e7072e 0xdb407341a5928e 0xb4c40880c281cf) (w 0xbd41798a6106ae 0x12c07381f9125a 0x6944868197029a 0x16ac0a840e7802e)) (q (w 0x20845108371072e 0x9c407388a313be 0x36041de84290162 0x318c2e7821d0822) (w 0x3b401180290b8e 0x172c09c84bf0062 0xebc00a892b00c6 0x29c0eb820f0726))) (q (q (w 0x53430087948163 0x2c43d5890d13be 0xebc03180d301da 0x49c0c440b1841e) (w 0x101c011811303ce 0x113c2088429084a 0x18c261803101a6 0xebc00a892b0b96)) (q (w 0x66c0eb820f0726 0x1e5200ac0a70162 0x554117814d06da 0x5dc38886e7143a) (w 0x360400a807d0052 0x12fc06983af01da 0xf9c0eb80630b96 0x562e780310162)))) (q (q (q (w 0x8e3c8863b0dcd 0xc60328237054d 0x66c030894d00ce 0x1b74018406382ca) (w 0x29c0b28067037a 0x322c03684928063 0x20b458b406d82ca 0x196032822d04ba)) (q (w 0x17742f6816501da 0x1860b28d8100c2 0x193c1e4806f00c9 0x1b408c822b0b12) (w 0x4b40df82ab0bba 0x343c0188061025e 0x59415f8d8101da 0x1abc12b82e100c6))) (q (q (w 0x29c38d85f1162a 0x113422585cb0b9e 0x28ec26283d70892 0x172c0fd8015162a) (w 0x29c271836c8063 0x18e00a84c480c3 0xbd415890111035 0x7bc2b083e703f2)) (q (w 0x7c01840659fbe 0x7c001811b0b8e 0x1bc0df817e8063 0x19438d856c80db) (w 0x27403681650b96 0x4ac48b84e90812 0x173c6c080310982 0x46c00780ed002a))))) (q (q (q (q (w 0x29c00f80030226 0x1b6010816a8063 0x1bc057842b02d5 0x22ea058c16500b6) (w 0x4c40cc8a850d26 0x17340b5850d179a 0x198400f80651b02 0x133c007806d014e)) (q (w 0x13bc0df80b102ca 0x29c007891709da 0x4d448b806f02fe 0x46c00780ed0256) (w 0x7c0018113037e 0x6aa032c0a70062 0xd2c010406d837e 0x44c0998abc8163))) (q (q (w 0x382069c01f0006 0x6fc069814b14e6 0x19400f80030226 0x40c40c24065814e) (w 0x392c130406f80de 0x4a455e40d3876e 0x7c001811300ca 0x5ac34f802080cb)) (q (w 0x5940df8abd0252 0x46c089803100ca 0x5aa073c01f0006 0x6fc094834501f2) (w 0x44c018806502ca 0x2af4073801f0006 0xc600f80030226 0x25ba032c58512cd)))) (q (q (q (w 0x266407040e78682 0x44c0df8031157a 0xc6053801f0006 0x38608586af03c5) (w 0xf2207cc3c30161 0x29c48b4113814e 0x4a605384c68237 0x32008c0a70021)) (q (w 0x29c003400d814e 0x4ae0538c00800f 0x13c2096c0a711f9 0x29c08c412f814e) (w 0x4c60538d308233 0x3852099c0a71bd1 0x29c7224135814e 0x5de05385228297))) (q (q (w 0x2f20c2c0a71a55 0x29c4a440bd814e 0x40e05381028333 0x1f1a0d2c0a70c39) (w 0x29c7ee41d7814e 0x79e053892a83c7 0x1b420f7c0a71bd5 0x29c26d41fb814e)) (q (w 0x86e0538650841f 0x19e210ec0a70d7d 0x29c1224225814e 0x916053828e846f) (w 0xee2125c0a70db9 0x29c03c428f814e 0x29e56c80c880f3 0x120214bc5bd003e)))))) (q (q (q (q (q (w 0x82424680c51712 0x12c04683d10366 0x161a062c197121a 0x4d419442098a1a) (w 0x4c209ac1ed065a 0x12f452a429d8812 0xe946348d808547 0x20442c787a70752)) (q (w 0x213408081608557 0xab62e2886082c3 0x19d41d383a50741 0xea41d189048563) (w 0x23e2165c85d0c76 0x1f4a16ec3a50746 0x32409c85cd0596 0x18ec42e416182c2))) (q (q (w 0x144c1bb416182c2 0x172415582ac8597 0xe94113814d0c52 0x5843f98851074e) (w 0x58401987f28557 0xb7442a40338556 0x1fcc0b6803310ca 0xac4408403382c2)) (q (w 0x1fca019c8510066 0xcc31981610ac6 0xce019807f10ba 0x58609a847d0295) (w 0xaae044815d0329 0xab601980ef1c01 0x1a158c0210b0d 0x16840b342dd88fa)))) (q (q (q (w 0xb0216fc07f0576 0xb7c0888309040a 0x14f40b085470586 0x7c15d823900fe) (w 0x2ac4195814a8583 0x14f411c85470582 0x34420a5c07f0576 0x69c2a1428b8516)) (q (w 0x167c23c81128583 0x192c0a542df8b66 0x13241ca81d88297 0xef408d87030cd6) (w 0x13341eb81c485c7 0x194c0eb42ef872a 0xb040cb88410336 0x1fc44085d30042))) (q (q (w 0x3cc2e587611f7a 0x201c43382e30ec2 0x90403f823f1b02 0x52e11f82410296) (w 0x3ef416f80210d0d 0x172c433814b00fe 0x75e2428b368297 0xd7c1a885151569)) (q (w 0xb7609a82dc8583 0x108216fc579071d 0xd7c22a82ab01fa 0x1b4a07ec03306a2) (w 0xcc2a2842107ca 0x4ce099836885c7 0x3b45ff8a21090d 0x7c42081a70cae))))) (q (q (q (q (w 0xbe603f810d0ec2 0x142408e82c30a99 0x52c2fc813285f7 0x4dc24e8a6d040a) (w 0x2ffc17d82f90586 0x52c1b4413380fe 0xbee2e58a9e85f3 0x1a14076839718e5)) (q (w 0x174c1b6814d02aa 0x52c7de85cd1b02 0x2a7c17d82f90042 0x64c3b0430180fe) (w 0x36040b4819b037e 0x201c2e6836d044a 0xabc099874082d3 0x21042c388eb05f2))) (q (q (w 0x22047de813302d2 0xc16382bf0042 0xbec17c83010b9a 0x52e54f807f0296) (w 0x174c0d780fd032d 0x201c26788c70f7a 0x22dc45388410872 0x6b439b40fd9b02)) (q (w 0x23644468a1e82d3 0x9c47e382891b02 0x6fc1ce86b51af2 0x18120dfc01f100e) (w 0x85415942258472 0x3cfa10ac391071e 0x17d441242b38ba6 0x2104009800506f2)))) (q (q (q (w 0xce455142bf803e 0xbe6162800b0026 0x210447682bf070d 0x1405142bf803e) (w 0x5f217cc2f9116e 0x6bc16288a7052a 0xe5445b801f1082 0xb2a0bec4d9099e)) (q (w 0x3b5c11d88ed057e 0x43c099817d11d6 0x6bc16288a7072a 0xbe445b801f1082) (w 0x4cc55388948267 0x7c42082f90ec2 0x52e0a58bfe8267 0x1aca0bec0330d61))) (q (w 0xcc4cd423b8066 0xb2e01986a6857f 0x127a17cc0330d55 0xcc25942fb8066) (w 0x73e01981ce8603 0x3aca186c0330bd1 0xcc061430f8066 0x187))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,124259176169558),(3,98967590600839),(6,98967590600843),(8,98967590600851),(10,14161666199),(13,16949685328359529442341665865445228578),(14,299617459219596615550576746528),(15,1581239),(16,121510464962674),(17,819735405792378999),(18,136903090692231),(21,76166496059285196444655648),(22,118761685377159),(23,1135024766324760608),(24,869281049879920779),(25,67),(26,139102583791803),(27,968389382498607239),(29,55616823422429918951276679),(30,65289410570967669760229511),(33,1121499123834839191),(38,1121528263040491673),(39,995414279334772936),(40,247607957531392624566368206862),(41,139104395960353),(43,129207449084018),(44,524949145873950733104911097995),(48,869297542957056153),(49,972895730905170071),(50,9187564034427402395801),(52,2494983993135732738567514806829088),(54,7121271967702592987273),(55,61963720868897068829229195),(58,12483256416),(60,869289296821133451),(61,12214755361),(63,1007731),(66,12952952865),(76,74962034860708041845571698),(77,657604719695413281),(78,64080706301457851414093963),(81,1117024661265236065),(82,1135007169910628406),(83,12214812768),(88,8154429271061900673170),(93,43433863626774),(94,36723858606824665919647665611294736520),(95,14362787926),(97,34456525915544701768908806),(98,19608425387565177549578439393622097942),(99,100065759412247),(100,999542),(101,824258247879999602),(102,16617317561419301641822431885672923142),(103,4361238062473167932601977978077324),(104,13893034107),(105,62266394685322689092378638),(109,7933027775691516592243),(110,1058460825155879027),(112,65289927138348528850583690),(115,1085473624411078809),(123,544983387358937113),(124,8154429270511809306770),(126,72543555928596936118894671),(127,100614307520609),(129,34730016632954332886450009156426498184),(137,116561924391106),(139,8855256906179942285359),(140,98968060395688),(141,977399330331181209),(142,15704932475),(143,4612167956919938048059),(144,1010189298781438891347935494169),(145,6678442016945235763340),(146,14430101622),(148,7933045819780329840787),(149,1121515618656944322),(150,121510599205058),(151,1121515617918664857),(152,1121515618388508818),(153,8855261394934149546010),(154,1121499123834855559),(155,1080966727188471920),(156,15705235579),(157,864771402066083873),(159,409871000759820310),(165,131955824746608),(167,100063746351158),(168,16644489338),(170,1745010702),(176,9187320822454533054599),(179,1017931176080760946),(180,1080943082923106337),(181,8117405149934361149586),(182,102816619053134),(183,66497782988262286403141770),(184,139104395567159),(185,1080977172481114166),(186,1053948977983152251),(187,842273746907775115),(188,121508115734677),(189,62871780292669494613074056),(190,1823976541990764550),(194,1085484072456175761),(197,7637816817918155997217),(198,128655746293824),(200,13893034102),(201,355814610286411801),(202,2147696654),(203,2147663886),(204,842272097908883612),(206,9298240005716868825102),(207,10470162465),(208,131953878499355),(210,76473745488014991617630322),(213,869295894494969993),(216,7986438199),(217,463919145969901590),(218,76473745654660272995360846),(219,5111761489372904341708802294669344),(220,16913350774),(221,131949583605856),(223,8855306436430598897776),(226,968387179649851506),(228,8389574747),(229,1135035759159369752),(230,124255217016946),(231,255045873156951779398740230154),(232,128648968003619),(233,942135),(234,9150404799261445906479),(235,64987621918987124745617555),(236,873792345753075846),(237,873796743799586950),(238,124804368777350),(239,14905419600110310195234),(240,873791246241448070),(241,98967926169768),(242,873797843311214726),(243,954878033860771985),(245,837753100084658209),(247,98967590600871),(248,15705235574),(249,7195099482442398113937),(251,47830903496718),(253,869296444452053127),(254,10846928735012546469894),(255,10847144912192706764806),(256,869290946961055897),(257,869294244153655329),(260,139104931954781),(261,100066833784966),(262,100067236438159),(263,9335173996571838972018),(264,1925166),(265,9150404814658366873633),(266,20273039378022438467731211272763818016),(267,8188272695),(269,9335174016363585175666),(270,837768498281513083),(273,1135035762783248462),(274,8670811987841446682739),(275,549489187821797402),(282,138548666654744),(283,7121285483449277431961),(285,1841990940500246534),(289,113262180548635),(290,810745251450986635),(291,128651250065510),(292,508960090381549645),(293,7121285471904203939954),(295,788225052746711073),(296,7932937721842857205875),(299,124258908258418),(306,9297713003737905750030),(307,12885737505),(308,4501487489178541875259),(309,837769594503962681),(310,1139542662825025650),(319,102266796171319),(321,12147884065),(323,76473745654655874479030445),(325,6457139642003507781767),(327,64987289796530653948436616),(328,8188223543),(330,1139547609016713330),(331,15705055328),(334,75263639108311990523805835),(337,119311173214342),(339,4868293345967603203088656224075916),(340,131955757604976),(341,50033080926219),(342,1841990940970115082),(344,1139547609352487026),(345,72543150055152829489078304),(346,481938492550144017),(347,100065222778896),(348,1017931725836279922),(349,15704973435),(351,1747451636638908488),(352,8855364950236042887197),(353,102816619585650),(354,100617327632498),(355,102816350888050),(356,837769598330101906),(357,1751918947952836614),(358,1135020364050161742),(359,113262784274447),(360,837769598262722675),(362,102264984453263),(363,549489187284582419),(364,102815948316811),(365,43985767317518),(366,1121499123834781831),(367,55312857545690234961002522),(368,7158178972145177116786),(369,960673812940915499691307376719),(370,124808731189362),(373,4390680905253208326191),(374,4390617853758443618327),(375,968384430870782066),(379,1139513522142937256),(380,1769933346462318598),(381,123615616890470482393096210),(382,76171182000724101455937568),(383,4612167939325604216858),(384,20771662185251023817211120256314605640),(386,105565599522880),(390,1823983689890152463),(391,1751932692922064902),(392,1349355716731938515893365635073846723798679586),(396,8633941019883402051631),(398,508942495712141337),(400,16912441446),(401,113261912449102),(403,1135035757279961163),(404,1121499123901980838),(408,100616656707630),(409,138550679928951),(410,644071375254192175),(421,116562393710707),(424,53332220182560),(425,37178638273130614130860064),(430,72845418363038630533013646),(431,53332488683552),(432,14362820694),(433,810742502202245148),(434,139104933027954),(435,824254950284402785),(448,9150449852302700060736),(449,139104664330354),(450,545000433077911608),(452,4612221996816663003168),(455,35738154893344),(456,35738154827808),(457,118211795902578),(458,118211661160562),(459,134704335839346),(460,563017030879117372),(470,4612122917624860860448),(473,128655075237994),(474,7969961809431198228630),(475,43985767284750),(477,43985767317574),(482,436899747295928352),(487,55010737014474539411300384),(490,136352327729185),(494,53332488618016),(495,113263121064070),(499,12214255649),(501,508960090112655377),(510,914297800673083418),(511,160630393025609833785637342896454925205510),(513,136905641074802),(514,17115838912022843758725403590038470662),(515,7564079388915934544008),(517,12886179873),(519,121509860958346),(524,927820691229900822),(525,6863013050369096867955),(526,990897481473687585),(527,58033051536480717282738208),(528,117269494288334069109948482),(529,131957100494895),(531,36574175471427284665638967),(538,62266394888008314709786656),(539,71334740848004539675189385),(543,8389599347),(544,9150666030033823858744),(545,8187994167),(546,72544182690003443488702478),(555,1121514516997619865),(557,25840670949393),(558,102266796171322),(564,102266795638811),(567,7718264919),(568,139104932995265),(570,1099002568255373426),(571,4501523517975896342587),(573,113262583201825),(574,1121499123834757255),(575,12470512451469814947858),(577,1017928977057505394),(581,1139547610761887858),(583,13087801377),(584,563003285842821152),(586,16174760059),(590,842273746773524594),(592,8188248143),(594,1121520566459342962),(595,7718363195),(596,43433863675930),(598,139104932954226),(600,3948013107173992554522),(602,8117346601489669431323),(603,842273745229897842),(604,68727396507755),(605,8855279414832968810608),(616,123314123386405015691821122),(617,119303521927200),(619,1139547610694828146),(622,64986551913254707258335368),(623,136349106503713),(624,12885901430),(627,616552476876518354750654259224),(629,436899747497377824),(633,8633724797622929457199),(635,544988887132012576),(636,124259378307186),(638,1121514518608420979),(639,4538317926931043573774),(640,864793391291703329),(642,7158178969947428929650),(643,50583642456123),(644,15704481907),(645,102265050628110),(647,4612199482117329485883),(652,1139547611030020277),(654,58337017233056073467568161),(663,3579082731498989117472),(664,128653062004760),(665,1139547611030438069),(666,549504033309335631),(667,1121520564580032626),(668,76171514195235423082831987),(669,1139547610090455154),(670,56524034345510701504708722),(671,9298276030114096889970),(673,43433863675926),(675,842274297670066290),(677,67078129066049),(679,9334921798840191492241),(680,102816619511922),(681,43985767284783),(684,409871000759820320),(685,118207097659507),(686,9298262513267900473459),(687,9298239977125405712416),(694,8338874179505261527154),(696,4169428084752130891790),(699,3837386685927263756335),(704,1062978718233084019),(705,9187564045973415370897),(707,139104932823154),(708,136355549880520),(709,131957033337000),(713,1017931175476478066),(714,1116998272919207993),(715,927843780974084118),(716,102816619323506),(717,16711630971),(724,129205167038618),(725,1121530463741739208),(726,14362271859),(728,8188272743),(734,15704481888),(735,1135020362305347662),(744,16643973235),(745,1080977167783157775),(747,16912441440),(748,43985767317521),(749,113257684557902),(752,6899906537966760149106),(754,968391028141899890),(755,8188125271),(761,102816619257970),(763,1139547610694393970),(764,1058448729051603058),(766,16711630966),(767,76171514195255766464135283),(771,129205099520078),(772,128655746359329),(773,7158178969948368552070),(774,55313890563351764820819982),(775,1135007169910267943),(776,409875398806396960),(777,9335174021863425343602),(778,1139547610090717298),(779,16376160370),(780,1139547610493419634),(781,1121515067424546930),(784,1135043461982658675),(785,1121523863517569138),(786,8389574763),(787,1121512318041210995),(788,102816619380850),(794,942167),(803,12886147105),(804,972895730301067417),(805,968376736504201363),(809,139102986346610),(814,1139547609419292786),(816,131955220938833),(817,8855365002463449587776),(820,136352394829920),(821,118210990121095),(823,1010196854678518973768973959200),(824,1053960522586808434),(829,8855491059272215289915),(830,6899911046515800588402),(832,1121528812863496361),(838,102816485163122),(841,563016481593196636),(842,8855274878243026100282),(843,1121515066619011186),(844,436896997912731673),(845,67078330392679),(846,8188223591),(847,966771),(848,8117405149934361084042),(849,1117021363334725696),(850,963870379506663450),(852,563012083009683516),(854,14362001441),(858,106114214764697),(859,121502545149984),(860,475422173577717847109814812808),(861,118477903405421912725274630),(862,12214812787),(864,963870379506663438),(865,138550679879734),(866,1135007169575084086),(867,14362787962),(868,833228057832972320),(870,3350823),(873,481935193277063238),(874,16173883407),(876,13893058683),(877,1491059),(880,508960090381475865),(883,80273610948710),(884,4169256924873861890073),(887,1139540462124204226),(890,1116998822540869784),(893,118761685434439),(894,1080944184179867760),(896,6899802945829683224716),(899,35968458011863079627120672),(900,1116972981198831736),(902,508960090381090833),(906,508960090113048608),(908,1080992018103337110),(909,1917155),(915,47832447057946),(917,9039467613148895076444),(924,463901001544753174),(927,109413756493959),(930,4353895502396998934550),(934,1080963973643624487),(940,4612194984015327404091),(945,1135035761172635702),(949,129205166907531),(954,10133700622),(960,7969808679346279465096),(962,130307833028746),(963,1121502421430042769),(964,138548935098401),(966,7896026202248055218208),(970,837749804301860922),(972,864771402066083904),(973,50583642390587),(977,927821796849270862),(983,869293694867210286),(984,563003285842886688),(985,48384350666807),(989,15705071739),(991,3948067152569081397327),(997,1135006073687965820),(999,1139547611030290645),(1002,1053945129088696492),(1004,8188248129),(1057,508963386433069073),(1068,1139532215182966941),(1069,11678310537),(1078,623992508675596551167242788890),(1080,128102769434758),(1084,65289410557456870878118033),(1146,783705507583754289),(1147,837749804301860987),(1149,9298028294199628144764),(1155,136347026006112),(1158,2147696662),(1161,102261024579611),(1167,106114617417873),(1168,1080943082252017745),(1170,72543150100227313032085551),(1176,4464621008333423632416),(1177,783676368243613728),(1182,15704998011),(1183,14362288247),(1184,16644751479),(1185,50031738748942),(1186,136353804632183),(1187,16644489335),(1190,12886081569),(1193,508942495175229478),(1198,118211795427475),(1203,1121523864993988761),(1209,16912957563),(1215,80273610948704),(1217,1139531664957218976),(1220,1117005969500332110),(1223,1135024766056366199),(1225,1121530462063755417),(1227,35969712453515984687718432),(1228,132504104575136),(1239,14430003350),(1241,123314123386405014953541657),(1248,1085417543277436960),(1260,10469769243),(1263,50031738748950),(1264,95668787273862),(1267,12483256422),(1269,1134986279256711183),(1271,16912711773),(1273,50031470288921),(1276,6494024117452704669832),(1278,100061598310439),(1281,65289669010057027776749704),(1284,136353267245134),(1285,481917598876090382),(1286,12214788186),(1289,105565331054656),(1295,463901001410535438),(1296,10402136086),(1304,1695790),(1306,1117024663345430617),(1315,972895730905194646),(1316,4612194978517701885969),(1324,7084387452663326171179),(1330,10201727009),(1331,10402136078),(1333,128655746359360),(1334,824256600021844102),(1335,6641625096038661234721),(1342,508932598966394894),(1344,128655746220065),(1354,553978492321464352),(1357,118211594494102),(1359,131957099815024),(1366,68727396376667),(1370,1080977166776877137),(1372,113262180917326),(1374,106115221397657),(1384,4612167956919938048026),(1386,1134986279189749793),(1388,12214788192),(1408,55616491349509745386070151),(1410,1135039063197065312),(1412,109413085282471),(1415,508960090381475905),(1416,47832447057934),(1418,118761685926023),(1436,65289927034748691030958154),(1440,64985297376998169187655754),(1445,481938492550144029),(1447,12885639201),(1451,1121530461929537689),(1454,896278454763905098),(1460,4501442453732627988506),(1465,136355548946544),(1469,544983388030165042),(1475,68727597654071),(1479,105565598990369),(1486,136352327721024),(1502,118211594018951),(1503,16980541533),(1507,131953610121328),(1512,136355146293354),(1513,70427898814747242860322966),(1516,128655075270710),(1529,8117288054694580723851),(1533,1139544862318362829),(1540,1121523865061171353),(1541,139103993299117),(1542,139104932823221),(1547,65288746528717261354746001),(1556,116004651491387),(1564,122105197422654854925770786),(1566,819754099772031030),(1571,119311374639250),(1573,869287647553724561),(1574,106115020095641),(1575,106114483224721),(1578,990879889489027212),(1585,7933036814230610911367),(1593,968389382431228038),(1602,132504104665261),(1610,100062000963623),(1614,113259361722383),(1616,508960090113040416),(1617,83018429882400),(1620,508942495175196686),(1621,48384350765111),(1626,117659958960218),(1628,927847080649941007),(1634,837768498281513018),(1635,98967590600794),(1642,121510397894802),(1645,102264246067216),(1659,968374537145409671),(1663,435806883542358030672054009992),(1690,111612913737874),(1697,1053921486031511568),(1711,136902150955161),(1712,896308694488260742),(1713,8855364996965891448886),(1716,7121262966551994310710),(1719,65288783476248604570755208),(1720,927841582420713487),(1724,106115020071065),(1725,106114214731921),(1726,562985691509030944),(1728,1425454),(1729,508960090381475872),(1733,4501523517975896342554),(1736,508942495779250208),(1744,968387179649744979),(1757,1116991675178483832),(1761,819740354534367366),(1772,139104395952301),(1778,10470252679),(1779,124806650757288),(1793,4612194984015327404061),(1822,810742502202212376),(1825,102816082665619),(1828,927840490828922958),(1829,927841584031326247),(1831,98967590600800),(1834,113256879095883),(1837,1974318),(1841,117659959230487),(1844,98967590600806),(1846,1116992771199459367),(1850,463918595677175822),(1851,36574359938862522055385113),(1852,1121498024188764299),(1854,113256140496911),(1855,43433930907686),(1857,138550948364315),(1877,102816619405459),(1885,2434136767347830231678982132613144),(1900,4612194960923368480800),(1903,136902151151776),(1907,950361788171845811),(1911,977343248056573984),(1916,16913350779),(1918,4612235521361185693788),(1966,131951865233435),(1978,76169927045596515364372512),(1982,432388998896672800),(1984,7600923351755667136544),(1991,12483518599),(1992,66498483964537087903039633),(1994,481920898216353809),(2002,842259452384034912),(2014,138554572234864),(2016,14362787959),(2031,12214788211),(2033,837755299107913761),(2038,7933045820878902190230),(2039,55011880658555117379379254),(2045,136351656632410),(2049,136355146326136),(2051,15704481894),(2052,106114684493969),(2059,8855491099955487432747),(2061,1135043457754038391),(2063,927843781712404495),(2064,128650847346794),(2068,138548129783824),(2076,9335174031759029764248),(2080,85772108308513),(2084,1117024661198004336),(2085,100065759649816),(2087,102266796204086),(2091,9187559540725594644648),(2105,131949382230128),(2106,106114483200145),(2110,869295894964707473),(2119,14362271834),(2134,132504104444049),(2138,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ca028c03300a1 0xcc75d43138066 0xcbe01984d08657 0x19ba034c03300d1) (w 0xcc090433f8066 0xd2601984208243 0x312066c0330199 0x1adc2c340338066)) (q (w 0x322062c7b111da 0x1d34179434d978e 0xd5e5e388071b02 0x132c53682051611) (w 0x36040d38ca30612 0x7c09b82c31082 0x322102c881069a 0x7c5e383098296))) (q (q (w 0xdde5b980c886e3 0xd32102c14b0409 0x21021a6c43902da 0xd321c3c8b7035e) (w 0xb0c22b434d8296 0x161c4768aad178e 0x229c102876106ee 0xd3401088b70296)) (q (w 0xb5c21e8194840b 0xd2415582cb02b2 0x5c27b835f08aa 0x23ac0a587bd118e) (w 0x229c10284cf018a 0x22041b88387116e 0x141431480fc8297 0x219c16087830976)))) (q (q (q (w 0x133c1b88387116e 0x3f60a58881040a 0x10e40b690490611 0x81426780c501fa) (w 0xdc41c388b7114e 0x3f6174827e818b 0xc20a5c01f1ad1 0x7c0da400b8016)) (q (w 0x2c60588cd48063 0x39da0dac1ed0449 0x6b422d41ed8c5a 0x89683980c8840b) (w 0x32213fc4630e41 0x142406442c18ba2 0x45e08b8d808613 0x1e240d788fb108d))) (q (q (w 0x6b439e81a90ece 0x6bc45e4349917a 0x6b445e434d908e 0x25cc06443718e7a) (w 0xe3603f869c86ef 0xe86130856f076d 0x3221d1c9410191 0x25041bb43a58b5a)) (q (w 0xe9e07682f486ef 0xea630c865d0e31 0x1d921dcca59107d 0x14721dfc3e7042e) (w 0x29940cd899901ce 0xe9e1d389ae81cf 0x1eea0aec15d0475 0x176c06443c18b9a))))) (q (q (q (q (w 0xf261c6887c878f 0x243404681590475 0x1ffc09082ad032e 0x1420acc2ab0f1e) (w 0xf6e047805184fa 0x2ad41db43e19b02 0x57c40743e5888a 0xbe435d43ed906a)) (q (w 0xaac4a189df011a 0xfce34e88b285f3 0xfde08580390f01 0x3b7a0d8c1b10191) (w 0x410453284e70336 0x410453290750352 0xfec00f83be87f7 0x84c0108652877f))) (q (q (w 0x7c11a85310b96 0x6a41df83fb0352 0xfec3b286310d3e 0x84e0d4801f07ce) (w 0xefe10985cd052d 0xe721fdcc9505e5 0x1e40bf44098336 0x7c1fd407980ce)) (q (w 0x188a206c6691b02 0x22ec042861b20ae 0x1d5c00f83e70636 0x3b7c206431b8426) (w 0xa6472780f30636 0x66c20482a5053e 0x84c3ab801f07ce 0x7ca109ca65077e)))) (q (q (q (w 0x7820f9cd7920ea 0x84a0f0c10b0016 0x84a152c19b1896 0x2e1c3e5431ba012) (w 0x7c1f38cc71b76 0xefe0cd854f0532 0x1e2206c10b1601 0x38c20681e502ca)) (q (w 0x66c0f983bf0676 0x357c18d8299054a 0xaf411b40798426 0x84c03c81630022) (w 0x1e618d8299054a 0x842e5871b0399 0x149c06a82e70c42 0x13bc08d8c5502fe))) (q (q (w 0x41c26e81450152 0xa8c2b640a981c6 0x8402c85cb0e36 0x1884173405989d2) (w 0x13b442c805905a2 0x19c0a2818909de 0x103405481e50016 0x16600f833b01c6)) (q (w 0x1f2c2898c2904ad 0x36ea054c1191bce 0x214054820f042e 0x447278cc711ee) (w 0x164662800d000e 0xf9c10981f300f2 0xa64152819b003e 0x68c72740598636)))))) (q (q (q (q (q (w 0x66c627407986c6 0x1641098d7b00f2 0x1660cd8213189a 0x26a042c2130406) (w 0x2a6004800f0026 0x1a06ac1ad0e69 0xee08581fb0076 0x84c083800b0135)) (q (w 0xe720a2c059033e 0x5020d1c03b04a6 0x4a20d5c3410356 0x4403b828f1ac2) (w 0x51404d80d70356 0x60c0c480550346 0x1640cf82130336 0x42c01e4077810a))) (q (q (w 0xfbc265403d89da 0xd04036412989da 0x67c1098129008a 0x393a022c14500b2) (w 0x6ea036c29b01ce 0xd1426f8fa500ea 0x50c08d843302fe 0x1b40cf80770152)) (q (w 0x1140a083410812 0x214109819b028a 0x14d444340e780b2 0x494010807f087e) (w 0x102403680e702d2 0x13b426f88590c62 0x5040a18341068a 0xf9c0cd8145008a)))) (q (q (q (w 0x2a40cf8213003e 0x11603b808500b2 0x840da84b901a9 0x2c1206ac3e70c62) (w 0x8406a8693036a 0x6fc26f8631024a 0xa6c0bf8f8f1abe 0x143400f83e704a6)) (q (w 0x21641a480850076 0x2a403b819b007a 0x84c0228059033e 0x1b201dc19b073a) (w 0x3404d403d8542 0xf42044045800e 0x2f4a01ec059010a 0x13bc604834503c2))) (q (q (w 0x132c013887080db 0x2c07040278292 0x30240368045004e 0x2a40cd84ef068a) (w 0x84c01d80df010a 0x512005c059033e 0x67a013c2130216 0x1b61098059157a)) (q (w 0x18c4064867715a9 0x2c00f83e709be 0x172c069407780b2 0x23d404084b9116a) (w 0x137c31882011b02 0x1cbc00f83e70016 0x1dc26583cb116e 0x21406f8341008a))))) (q (q (q (q (w 0x4f402c819f007a 0x9c109803b00da 0x22cc50f8a30804f 0xf9c330809f0142) (w 0xf403b872f003e 0x260a013c02700b2 0x1ad417b806102f2 0x22cc421872e80c3)) (q (w 0x22dc02c801f07ce 0x2140cd87af007a 0x6b466d80c8807b 0xf9c00584df0c62) (w 0x21401e8061003e 0x1640138371033e 0x2e109803b0336 0x9e0ee81db0a7d))) (q (q (w 0x2b201dc0fd0191 0x280a01ec0b5085e 0x1c4089800707b2 0x2ba02cc00900e6) (w 0x25340cd8039005a 0x18600586470016 0x162036c00b0c8d 0xfdc0a4814301ca)) (q (w 0x1b4085894d0072 0x102c005819b00c2 0x12dc0b740598016 0x66c05780050006) (w 0x1864a6840b00e6 0x1841f3833504cd 0x145de855b01f2 0x2546c080b704e2)))) (q (q (q (w 0x66c01c80af012e 0x102c004811b00e6 0x191c02c800b129a 0x2c4a640598016) (w 0x18401c864680c3 0xce41f340618016 0x12e434d863b07aa 0x1a82036c6470cca)) (q (w 0x3742d182e506d2 0x1a1c1a4806d1502 0x101c58a82670006 0x87c0f1842d085e) (w 0x44c01e83f70292 0x6141c3802d0cd6 0x184085814301ca 0x164004840b0c8e))) (q (q (w 0x3e40cd800b129a 0x143358b150226 0x42c0a180e503ce 0x102c32380610336) (w 0x164004800b129a 0xf62808074805b 0x199c030c69b04cd 0xf543438349169e)) (q (w 0x6141c3842d09de 0x46c096894d09d2 0x191c01680590012 0x884023402d8016) (w 0x44a023c0af0166 0xf7a02cc9af1536 0xe1a036c3e9005a 0x191c27783d500c2))))))) (q (q (q (q (q (q (w 0x13a44a681850016 0x1312030c00b0c8e 0x35ba03ac1d30726 0x1de12280ab1cf2) (w 0x60402f820b04dd 0x1dc056803f024e 0x19c323819b0122 0x4fc6c0894d0816)) (q (w 0x2c4064863107aa 0x19241f3847b169e 0x2e3c016813b0c8e 0x18426284cb01da) (w 0x1d4036800b091e 0x123c030864907ce 0x17e005864700da 0x18402f81070995))) (q (q (w 0x2c247864700da 0x4340d883e680bf 0x191c0f38b8f0bca 0x2c02f894d091e) (w 0x17e0058267071a 0x2c13385b107a9 0x1b61ca84c880c3 0x1d6005838d04cd)) (q (w 0x360203bc1070389 0x9c4122807d143e 0x38c09380b7015e 0x1cac1c3408580ce) (w 0x21641ae834d0b56 0x2a0401f8041001a 0x66c04985cb02f6 0x123c4a6840b0c8e)))) (q (q (q (w 0x41c03640918a1a 0x1a5c048813b00db 0x191c277802d0042 0x171c2ff40918016) (w 0x123c20584fd10b2 0x244005864709de 0x36c086807a8127 0x13c1de8041051e)) (q (w 0x102c01680910126 0x66c32384ef129a 0x35c7c8404f8016 0x37c4ae84c90226) (w 0x10dc089407b820e 0x62469a825501ca 0xfc0208bf3001a 0x62c033817b0166))) (q (q (w 0x102c323819b0276 0x1ea020c48f129a 0xf9a03dc10705de 0x2160cd810d010a) (w 0xfbc05782d517e5 0x5ac04284cb07be 0x1ec09d804100ce 0xb402780750d2e)) (q (w 0x99c247894d0816 0x66c02f864709de 0x2c01e80610016 0x1c0416c813a8083) (w 0x104016819b00e2 0x2c4a6840b0c8e 0x17e1b68040809f 0x17a030c10d182d))))) (q (q (q (q (w 0x104005840b02ca 0x9740fc826680bf 0x66c1f8806107ce 0x186005894d0c8e) (w 0x184089842b0839 0x9c410f810301ca 0x1744fc8d81015e 0xfc02f822d047a)) (q (w 0x66c0b28123001a 0x253420586470082 0x36027800b091e 0xfc26e821f0179) (w 0x37c09181810022 0x3409d8163020e 0x191c020802d0336 0x2c247894d0816))) (q (q (w 0xaf40eb400d809e 0x21e401f81130022 0xa3c0b1810701be 0x19c039813b0236) (w 0x2534247804f001a 0x2c0cd86470816 0x9a005c041005a 0xc54179400d83ca)) (q (w 0xb62d9848a804f 0x3be201fc0cf008d 0x1cd2020c93d006a 0x4e4020404787d6) (w 0xecc027c0c90083 0x12bc17d405d803e 0x8cc6c0405f81f6 0x423c01988a280c3)))) (q (q (q (w 0xc1406440338f52 0x1c62de80c880cf 0x29aa03ad0030191 0x72445e407b8082) (w 0x244c44e4085913a 0x24e0be8c388123 0x22b440686111055 0x1160088044812b)) (q (w 0x25e41085b11051 0xcba04dc5e704cd 0x9cc10a405f80be 0x2861668874813f) (w 0x97a054c4430d59 0xd8204fc22f013e 0x2d7426540ab88de 0x32844ef80ed099e))) (q (q (w 0x13fc58740ad8802 0xd4c10840b1a03e 0x2de80f8050816b 0x2f6229851f07b9) (w 0xf82067c313067d 0x39f402840d38b9a 0x23aa028c8af0f5a 0x233c3e2888507b6)) (q (w 0x1e4c05b882481ab 0x39546c540b7903a 0x1a7a06bc07f113a 0x171418440dd8ba2) (w 0x22ac2d888a281bf 0xc1a070c09702be 0x172c40a40e586ce 0x12540d0893d1b06)))))) (q (q (q (q (q (w 0x206c07088190a06 0x3e61358a9481cf 0x125412180b5114d 0x19d41aa80f901a2) (w 0x2d6070893d01ce 0x84440a84590161 0x206c412893d1032 0x25c49e85c50db2)) (q (w 0x360425488848163 0x262070c5c90b8e 0x26606a8d810b9a 0x79c63187850d0d) (w 0x172c4728f950e76 0x173c5b48d810a1a 0xc01b84730726 0x22ec455886f0146))) (q (q (w 0x5441d180e10132 0x2c405a80dd11e6 0x28242ac88a28133 0x17246c080c90c5a) (w 0x23c10840a38b8e 0x6540648a0901ab 0x228c05688b281c3 0x18b45b98a0917a2)) (q (w 0x26405180e10192 0x2b61d180b50162 0x114449083fd18c5 0x173c2398d81003a) (w 0x2dcc49f80ff006e 0x18b445188b30c5a 0x2c404c80a30192 0x760a880ad016a)))) (q (q (q (w 0xde23f823b0de5 0x65449e80d51571 0x7436c80b5003a 0x19dc4b98096803b) (w 0x24c6c04097803a 0x24407f80e5002e 0xc7c1928755021a 0x227c6be838f0616)) (q (w 0x56c0ab88ab0f52 0xde416f837902be 0x7433b8973012e 0x5c33b8376802f) (w 0x19dc4b98151003a 0xde42874017803a 0x46c5238112803b 0x5c5ce80668127))) (q (q (w 0xf400583a2802f 0x3df46c04017802e 0x19e248882a807b 0x14ba04bc6951029) (w 0xe3441040998412 0x106c6d083608147 0x360423b8227015b 0x250c25480ed087a)) (q (w 0x2c60af859b13be 0x2d600b859b078d 0x408420086d505b5 0x28c05a80b10192) (w 0x2c600b859b0b8a 0x39d420085c51045 0x2644108815203e 0x17246c082b106c2))))) (q (q (q (q (w 0x3b42698b388133 0x17246c08597016b 0x166c2e288230802 0xbc4158513102a) (w 0x3562cd80c90132 0x24ca070c9c1110d 0x26407040e58b9a 0x5c05880d5003a)) (q (w 0x2c61c688a28133 0x149c5fd40d58132 0x1d542858339034a 0xcc6c080f5011e) (w 0xd9415885c906c2 0x712019c87510a6 0x23c04f40e7821e 0xba42cd85c91b02))) (q (q (w 0x22b41bc8875113e 0x171445288190066 0xce04c801701aa 0x39404cc0b70421) (w 0xaac165409f8792 0x100417183d305ae 0x208c1a886d307ba 0x1e4c4108815012e)) (q (w 0x230c09040b7903a 0x11cc17c823b04d2 0x74406d8c730172 0x250c07680190112) (w 0x2dc17484ab13be 0x9441e380170b36 0x152a00cc0170b36 0x36042ac88810bb6)))) (q (q (q (w 0x166c04f80b70032 0x2c40558033002e 0x9f42c38f748033 0x17346c085591102) (w 0x17c650409f8042 0x234c3e4845913be 0x14bc28883ad11da 0x3942c3888680bf)) (q (w 0xd841d6852f0a1a 0xcc00b8099013e 0x161c03340998032 0x208c3df83610042) (w 0x19e4108815012e 0x328416b80cd05f1 0x1444044808d13be 0x1f2422c879b05b6))) (q (q (w 0x12ac19388ed11a6 0x144c6c1867a813f 0xba42cd8587013e 0x1d6204fc02100ce) (w 0x21fc44088870b7e 0x19c010809f0b0e 0x161c02f8886813f 0xd841d6852f0a1a)) (q (w 0x5c04c8067013e 0x229a02fc0190066 0x1ea444f887501a6 0x8542c8857480cf) (w 0x15fc1e681fd0776 0xc3c0be82bf0d96 0xe44140828507b6 0xf9204cc15702b6)))))))) (q (q (q (q (q (q (q (w 0xf7a04fc08d07a6 0xcac19c83e30e7e 0x133c06684cb0eaa 0x3b40ca80891942) (w 0x146c04f8099121a 0x22b41bc83dd0a3e 0x18fc25580210b0e 0x21d4453881905d2)) (q (w 0x228c3d4889f156a 0x5c03388a50b36 0x19c84780c880cf 0x166c019801900be) (w 0x173401e4019802e 0xce00c88771036 0x360406b80ad04d1 0x206c48684a901da))) (q (q (w 0x22d4048889d10ee 0x206c2e4803c80bf 0x30401b403d90ee 0x250c155808d04d2) (w 0xde4354851713be 0x12ac3d68587117a 0xde44e88770042 0xdc1b086390941)) (q (w 0x22d402f803d116e 0x206c45988770066 0x6600b859b0032 0x6400b859b0d79) (w 0xde22e80c88067 0x824415403d8b36 0x206404b849107ba 0x1f6400e833280bf)))) (q (q (q (w 0x25200ec0210b0e 0xeb4297850d0b0e 0x166c00e806786c2 0x28343ec401d80be) (w 0xcc2e2801d0113 0x7600c80170b36 0xecc1918ad101c1 0x161c064803d02be)) (q (w 0xf4033859b0042 0xf450680c8807b 0x47c199403d8b36 0x161c3ec83b30646) (w 0xf402f859b0042 0x22401e805f00ce 0x5c2cd801d0066 0x166c00c80a70032))) (q (q (w 0x100c5ab4019802e 0xce00580a8803b 0xa4c14482830089 0xf60cd839f051a) (w 0x11600586350d59 0x53a02fc67300b9 0x19e02f8291003e 0xe6c19e814b0739)) (q (w 0x32438f89470382 0x360402f886d040a 0x22600f84690ffa 0x185429d83950591) (w 0x3244a38fc10123 0x1c6c00f808904da 0x17c01d806700be 0x22602f80c880cf))))) (q (q (q (q (w 0xdfc3b6891f0abd 0x7c0338089101a 0xa5c289805f0732 0x17440685a70ff6) (w 0x242033c01f100e 0x251c7e0806704da 0x7c40180890c66 0x19e02f803b0e36)) (q (w 0x7c033800b0d8d 0x93c71e406780be 0xe2c1a28343067a 0x7c363403d807a) (w 0x173403340898016 0x1fec6b889428123 0x19c0488d810b96 0x98a04ac01f0076))) (q (q (w 0x279a04cc18f13fa 0xd6c04c809f8e72 0x21d204cc67506b2 0x26433a85cb0952) (w 0x19c0488d81012a 0x7c04a904f003e 0x360204cc089012b 0x1ab40808091013e)) (q (w 0x25400f83e70016 0x181a048c09906b2 0x1ab40808155011e 0x24400f83e70016) (w 0x25404c85cd1b02 0x2462e4806780ce 0x1fec4a185c71ae1 0x7c0488d810076)))) (q (q (q (w 0x17a044c08900ce 0x17e03380890b8a 0xde02f801f006d 0xbd417982d30185) (w 0x12e02581f90116 0x19e01b85cd0081 0xf2c044ceef0995 0x205404b901f076e)) (q (w 0x3b408083610b96 0x19c6c088251036 0x24602f801f0fde 0xf5c08d80630125) (w 0x12c0cb40638226 0x360403f804b921a 0xdc22e80911042 0x17c00f87ef00ce))) (q (q (w 0x872033c0370082 0x7ac6bd90751af2 0x19c7f181ad0e42 0x171401b805f1036) (w 0x237a01bc0370082 0xf7202fc8a3216a 0x12443fd40678412 0x3b9c30a4091901a)) (q (w 0x166c01d40938a76 0x25611f8d808077 0x278204bc2071b01 0x33dc6c0409984b6) (w 0x29e7218d80813f 0x1782054c25b054d 0x96c32540ab84b6 0x2c612d885a815b)))))) (q (q (q (q (q (w 0x360205bc25b0fa9 0x96c10640b9826e 0x33612d867c8187 0x3602069c25b0769) (w 0xa2c6c040d58c16 0x38612d835681af 0x3602072c25b022d 0xf46c040f98782)) (q (w 0x3ee00586ac807b 0x15da07ec037002d 0x1a5c10d4103920e 0xec07e41078bee) (w 0x4bc293802c8077 0x1f3c089410f820e 0xffa08bc4fd0256 0x21042b88101011a))) (q (q (w 0x23607d8839106e 0x203a08dc21903dd 0x20da08fc0370032 0x133c37d412385fa) (w 0x24e2998092824b 0x62033c66300cd 0x17f407e4127806e 0x4ae01b8f808253)) (q (w 0xee2096c0150751 0x18944234137806e 0x3f7c2a5413b907e 0x3f42cd871b0126) (w 0x203440380370fe2 0x1fc42e58ed90076 0x201c01b83e70fde 0x24e2e38a310076)))) (q (q (q (w 0x166c01b869d1079 0x129c41e413d81fa 0xdd400d8d90827f 0x1ed445f839106e6) (w 0x4084319827d045e 0x172c01d812920e6 0x6e09e80a31462 0xc6201dc4f90f9d)) (q (w 0x1c6c518853b055e 0xdc07e85cb0036 0xc3413c81de8147 0x4f60e78a0b04ba) (w 0x20d440780c10a0d 0xdc1f6890d006e 0xe641be837b027a 0x28c42385a70a26))) (q (q (w 0xd8433887990092 0x4dc41b88350c72 0x20e4420883d107e 0x166c01b880f0f2e) (w 0x4a451880fd004a 0x28e04985cb0036 0xa7438a809d04fd 0x541d484cf0546)) (q (w 0x204c38d86150076 0xd843388795104a 0x3f401288210c72 0x117c180835e8183) (w 0x4de28983dd08c2 0x30441581418b4e 0x208c412881b1032 0x3f42cd863f103a))))) (q (q (q (q (w 0x11c45a40c18252 0x113c03e825e808f 0x8bc518871508a2 0x2742798a31008e) (w 0xea426782a3053a 0x185c00a82c503b6 0x185429d803b0c26 0x1c6c07e802506ca)) (q (w 0x24c2e5801b0182 0x11e51880a304fa 0xc1a0a1cd7d11cd 0x24320a2c339021a) (w 0x7d40a2876701de 0x1f240248953027a 0xdcc1ba822f11a6 0x9f407e8e830722))) (q (q (w 0xdc0db8ed91462 0x19c451880fd004a 0x11c01781430056 0x28c0608a3104fa) (w 0x24c2e5801b0252 0xa8c14e809c8057 0x185401d80150752 0xbfc476402f804a)) (q (w 0x4cc39b86fd005e 0x23840d082a91f2a 0x3040158867202e 0x9451881290146) (w 0x172c38d80fd0126 0x33542c3401b8036 0xbe04d80fa8057 0x3f42cd803b806e)))) (q (q (q (w 0x4fa00dc5c70036 0x6400d811f006e 0x19a023c01b006e 0x211a024c0370036) (w 0x20c441b8049083e 0xdc00b80191082 0xaa00bc0470036 0x34c183401981b2)) (q (w 0x12600d812a808f 0x3f42cd803b002d 0x6c09340179cb6 0x13bc03280468037) (w 0x6c024403b8672 0x2f40674017802e 0x166c01780168037 0x25fa00bc03701fa))) (q (q (w 0xac30a402f81fe 0x11e1a78016806f 0x5a01ec1a90079 0x90400b40498472) (w 0x24e04a801680cf 0x5a04ac2e1002d 0x58c00b409b82ca 0x28e1b48016813b)) (q (w 0x5a05ec36d002d 0xb0c00b40c186de 0x1860308016819f 0x5a069c2c7002d) (w 0x127400b40d98906 0x3fe3b5801681fb 0x5a08fc5a9002d 0x154400b41278a6e))))))) (q (q (q (q (q (q (w 0x4ae1b580168253 0x5a053c0a7002d 0x2b400b40ab8156 0x4ce0bb8016815b) (w 0x5a09ec5f3002d 0x2dc00b413f8332 0x2e605c8016816f 0x5a0a1c0470711)) (q (w 0x11f400b414582da 0x53e19480168297 0x5a021c043002d 0x18a400b41578a7a) (w 0x57e15c801682b7 0x5a066c0cd002d 0x59c00b41638d1a 0xd601a801682cb))) (q (q (w 0x5a0b3c175002d 0x151c00b41698bf2 0x35606a801682d7 0x5a0b6c24b002d) (w 0x4d400b416f8a9e 0x5860b08016826b 0x5a0bac2dd002d 0x3aac00b41778b32)) (q (w 0x316062801682f3 0x12a00bc2d9002d 0xcc40a74047808e 0xaec064404b866e) (w 0x25e04b80d682f7 0x542017c02f0e11 0x109c00040d780fe 0x2f6403d8139200e)))) (q (q (q (w 0x24c38d8151153e 0x1c4049894700ea 0x1d606b89470126 0x2f2048cd630121) (w 0x1c9c000407580ea 0x1a92000c807018a 0x8440648bd90272 0x1d603a814d128e)) (q (w 0x11ec26a83d10f65 0x24e07d83d504ce 0x24c0a882110081 0x1d6518807507ce) (w 0x24e108894700e1 0x24a038c21100e1 0xac4015407580ea 0x1af429d861501a6))) (q (q (w 0x24e51882110e36 0x1fc09c8167006d 0x84438d809301af 0xf3c199409380ea) (w 0x8440dc8bc70646 0x11ea049c0931462 0x2d3c3cb808d1462 0x3f0401e81af04ce)) (q (w 0x1d4049800b07ce 0xf456c8070807b 0x21640c3403d9cb6 0xf4108817a80e3) (w 0x4f401740758ba2 0x59421c809f01ce 0x1c6c03a8145019e 0x352017c03d0422))))) (q (q (q (q (w 0x302030c06102c2 0x3b4021890d029a 0x46053801080eb 0x10c399809701b5) (w 0x116420080a30bb2 0x176c81088a31cd2 0x2e4108869f0c66 0x12c28c801100c2)) (q (w 0x176a008c07f074a 0x44064863300be 0xbc518807f0172 0x1282008ce5b007a) (w 0x1fc005847b0b5a 0x12c00883f28097 0xf400f807f1462 0x39c03081288023))) (q (q (w 0x10e4108871b02ca 0xf40178011028a 0xbe06b8ef88023 0x350c4f5403d8192) (w 0x88c3b18b110106 0x2fc1578b7a8097 0x67ae800080bf 0xf2030c2290b15)) (q (w 0x16b434f403d8e36 0x203421a87fa8107 0x50c65a408d900e 0x1cf2049c0bf131e) (w 0x25e40688df1086 0x2212034c0690fed 0x19204fce6d1cfe 0x70c0b74065868e)))) (q (q (q (w 0x2e62a18010814f 0x20da06ac59f0181 0x3b4092405180a2 0x11642a18ca10aa6) (w 0x2104418883701af 0x25fc06b87a281cf 0x16d42078580824b 0x4940ba80491816)) (q (w 0x1d406d413d815a 0x2b409e800300ce 0x574090413d8022 0x12a407780f1114e) (w 0x220445b8761032e 0x4f446387bd0ba6 0x3be00886db009a 0x157438c86c90cb1))) (q (q (w 0x4860a581350222 0x36c092806700e9 0x3bc07380ad0242 0x89400886db003e) (w 0x1d604180dd00fe 0x1d603a84230021 0x63203fc7750c19 0x7d40a74083803e)) (q (w 0x4cc116833704c6 0x44402186e70182 0x189c7f64043815a 0x36e00880ad0183) (w 0x16ec14385830ddd 0x39e19b832d1cd2 0x39c008804301b5 0x9ec39985ad011e)))))) (q (q (q (q (q (w 0x20c06f863304e2 0x4436d80750b8a 0x16c02a86b88087 0x44408686e70136) (w 0x2c402180c1003e 0x9ec39980e7029e 0x16b4056863304e2 0x1d42e2808301be)) (q (w 0x23c03f80110db6 0x1b6c03a85c50106 0xabc05b40438022 0x161432c86030bd6) (w 0x37646068e49066e 0x133c2ab835f0a1a 0xc443e887710fe 0x171428480430bb6))) (q (q (w 0xc600880750db6 0xab40ff823104c5 0x9dc00d80f10d9a 0x1d7403f808f0a86) (w 0x237c4598ca30076 0x408431987b5117e 0xba404780df0b5a 0x142404183c70b8a)) (q (w 0x1b6c00880310b8a 0x172c00dc0dd00ea 0x71c04d80708063 0x64400d403b807e) (w 0x7c41e403f8db6 0x9f403f40438c66 0xd2c01d405591b2 0xf0c035846501d2)))) (q (q (q (w 0x7c08b8533009a 0x4436d80ad004a 0x26201dc01b09fa 0xc2c0a7853903d2) (w 0x1ccc01d88d91b22 0x10c02a807d0102 0x4405686e70062 0x6c36d80250c66)) (q (w 0x6c2e3803f0b5a 0x6c06882c0804b 0x20da00dc0250db6 0x6a012c01f0702) (w 0x313c03c401b808a 0x393a018c19b033e 0xe74532829914de 0x66c76f80311abe))) (q (q (w 0xee0cd87870063 0xd0c0cf8abd14c9 0x380a018c0310076 0x12e40ce403b8a42) (w 0x392c0138750807f 0x25406a8682804f 0x10e00d836509ae 0x288402180670179)) (q (w 0x6c1588e630c8e 0x1ff434c87468087 0x40e4185892505e2 0x2fc731801106ca) (w 0x6c14a82af1f82 0x14015801b0562 0x1600d82b10086 0xac40ba81150155))))) (q (q (q (q (w 0x6c008816902ee 0xac2e280048057 0x3146c88440800b 0x191c00285950036) (w 0x3644159402b8022 0x2fc32385950882 0x171400280110056 0x1fc40c988308057)) (q (w 0xc2c0b540438e96 0x42012c0250882 0x328c06640459b22 0x51400880450616) (w 0x7dc44a40458036 0x11406285d30ec2 0x6c0088647004a 0x6540a6815a804b))) (q (q (w 0x514008808f0036 0x171401240458036 0x1fda002c0050056 0x10a012c751062a) (w 0x31432380111b22 0x191c091402b8036 0x31c18a80a4809b 0xe8202ac0b9046a)) (q (w 0xbac56c88031ac6 0x9f404780550192 0x94008801b018a 0x191c002802b009a) (w 0x9611a80c8800b 0x1714002402b81e6 0x136023887c800b 0x4400d85430fee)))) (q (q (q (w 0x1402ace631f82 0x10c00840058c8e 0x191c02280048087 0x10e3238042800b) (w 0x32202dc01b0561 0x140f8406b8446 0x1d6079804680e3 0x16e038805b128d)) (q (w 0x150c07981cb0191 0x5643fd40718022 0x1c603887470ffa 0x144c20080b50a85) (w 0xecc1998ad9141a 0x1c600880710d1e 0x16c038832300d5 0x2e202dc647000a))) (q (q (w 0x9c3fb406b9cc6 0x16c7318fc100d6 0x9e02186470022 0x10e013800b0089) (w 0x2ea02dc01b02b5 0x443a5883301ea 0x16c0a6801b028a 0x42021c0270086)) (q (w 0x1ae00d81450952 0x69c3af84b10ea9 0x514008806b01f6 0x9c02d814d0036) (w 0x11a002c043000a 0x1fc441e80f30c76 0x172c00240278e96 0x1fc403a883c8087))))))))) (q (q (q (q (q (q (q (w 0x23ac3a680f680b7 0x2112035c8070ec2 0x1d2c3f8883d03da 0x1c605f85951b22) (w 0x10e40a280270021 0xf12013c01b000a 0x9c2a58ad9177e 0x5409c83a9099e)) (q (w 0x10e40a283650c2a 0x10c38d80c5000a 0x16c3a540758036 0x10e40a289470022) (w 0x446c8801b000a 0x1421c81450b2a 0x6c06280750036 0x185202dc0050b8e))) (q (q (w 0x10c38d853b0032 0x1aa00cc05b0036 0x2fc008801900e2 0x1421c814500b6) (w 0x171c00240198036 0x1d7200cc6470032 0x6c008831d008e 0xc54070405b8d86)) (q (w 0x3f0402d88070ec2 0x4202dc0111cc6 0x4dc3fe406b8dd2 0x1ac3ff85a70036) (w 0xecc199904b141a 0x1421c81450372 0x3140218ef90036 0x10e40a2802700b6)))) (q (q (q (w 0x18fc00c801b000a 0xc82013c0050b8e 0x5144a38011008e 0x251c064801b0872) (w 0x1b0c00d8439028a 0x51401389470032 0x10e00d80050872 0x10c063802b0d89)) (q (w 0x51401389470032 0x191c00d80050872 0x37940e08418800b 0xe5c02c80ed1b86) (w 0xe0c37a80bd0146 0x1a1432985b30b3a 0xac400880210d0e 0x1400f801b006a))) (q (q (w 0x9e4a3804e8033 0x7c008842308e2 0x13200cc019000a 0xae008801b0a86) (w 0x144c370404381e6 0xc8c1998a0d15b2 0x31400c801f0086 0x13600d80050b8a)) (q (w 0x7c026904b0049 0x7c04680050032 0x15400285c50032 0x1ec2012c005003e) (w 0x1d5c28984011682 0x3b407980c70ece 0x6400f80410a86 0x14012805d0022))))) (q (q (q (q (w 0x44002801f0f1a 0x9612388de8033 0x643a883230085 0x56200cc005003e) (w 0x1ff400f87fb003e 0x7c00c87f70e8e 0x4c41d44019800a 0x12b430a8431002a)) (q (w 0x1c6c0af85c70b0e 0x6c00280350b96 0x642e58040802b 0x251c020c0c9000a) (w 0x640028015003e 0xabc3a28024802b 0x1a3c08e81cb01e6 0x642e580150022))) (q (q (w 0x5b43bf40258192 0x3cc48689f3029a 0x18ec4518a49056e 0xccc8258bc715b2) (w 0x171c00a801f004a 0x9600280190036 0x5340a9816d0ed9 0x117c2754043803e)) (q (w 0x21c15687b10626 0xadc021890d032a 0x6c0088a490a26 0x1ff400f87ff0f1e) (w 0x203440380410ff6 0x7c2e380250e8e 0x5600a8019000a 0x6600d80470021)))) (q (q (q (w 0xf7477e84630e79 0x3240d48234804b 0x2c01a801103aa 0x7c1f380fb0c7a) (w 0x1600a80050062 0x56002801b020d 0x325473e8ca9116d 0xfe40304041906e)) (q (w 0x4465c8b108087 0x2fc080802a809b 0x102027cfc10057 0x2fc008804d078a) (w 0x172c016850d02e6 0x5426784ef025e 0x32200ac0050036 0xb600880d70142))) (q (q (w 0xbf401689970645 0x24400d80c50022 0x4400d80c500a2 0xb4027808c805b) (w 0x40400c4015802a 0xb63f8883d0033 0x22200ac5cb0029 0xedc1e5819701da)) (q (w 0x172c65c88310cc6 0x40402340418022 0x20dc41e8041017e 0x251c008801b0fe2) (w 0x24c404f4041802a 0x542e5801104fa 0x9f403440478082 0x13842e587ff0f1e)))))) (q (q (q (q (q (w 0x251c0088041008e 0x6405f4041802a 0x6c062880711b2 0x7244234019928e) (w 0x10400c4047906a 0x562e28045002a 0x6600d806d0009 0x106002801b021d)) (q (w 0x6c188827504c1 0x440fc857d070a 0x922026c63d09aa 0x404655840509f6) (w 0x22c043863d0192 0x13600884d5009a 0x13e2d780530d0d 0x20dc133804d169d))) (q (q (w 0x3ec2c787971072 0x13c1c3804107aa 0xfea026c0150816 0x40402681af062e) (w 0xf5407d83e70c7a 0x4400a840b0082 0x3ec31e80468083 0x11e00a83e70082)) (q (w 0x3ec020863d0109 0x5402381af07ce 0x4140848156802b 0x46a020c0050036) (w 0x10407e83030196 0x33c09480670092 0x5600a80050036 0xac2020c0930191)))) (q (q (q (w 0x34c01b84ef025a 0x1400d853b0c2a 0x11e509813a806f 0x93401c806f0045) (w 0x53405480b3015e 0x640cb890d00fa 0x1cc00281bd0022 0x1dfc03181e705da)) (q (w 0x1c1c31d803b0646 0xecc56c855f0666 0x314252827d0192 0x4400d800509de) (w 0x1c6c01b8047005e 0x1c6c01780370082 0x13bc6234019802a 0x14ec30a821b01a6))) (q (q (w 0x6c093800502e2 0xee00a803c8047 0x1dfc2e38b4b0645 0x65425a82b6807b) (w 0x84191808f056a 0x2834002801b0022 0x39a401e85c70083 0xecc56c8a0d0c76)) (q (w 0x49c00280650076 0x5438d80190036 0x24c3ec802c8077 0x64011803b017e) (w 0x6600a871b005e 0x201c01b81411019 0x1fec3ff863f0036 0xb65ec80c88047))))) (q (q (q (q (w 0x1fec3fb80411fdd 0x19461e85c71f82 0x49c011802d1f82 0x1ff44028bd90e36) (w 0x6c00a80050032 0x8e00a86a30033 0x400c09c805f0239 0x251c00a80230fb2)) (q (w 0x251c00a802d0032 0x182200cc0450032 0x18f40648019002a 0x8e00c80fb07ce) (w 0x540bc871b0b25 0x102c01180cf0016 0x2f200ac01b0032 0x15c343859d14ce))) (q (q (w 0x327401a800b0036 0x1400a80a70022 0x6415880268033 0x5400d8035003e) (w 0x171c01b81508033 0x172c38d807b003e 0x6600a838b0032 0x2fc00c804b0191)) (q (w 0x8e00a801f128a 0x1622013c62506e1 0xa4115814907ea 0x7c00280110186) (w 0x41f467f4029802a 0x7ec003829f0052 0x540e180030072 0x32745884003800a)))) (q (q (q (w 0x3b7c627813e8053 0x540e18d5f0f0e 0x313409f402d800a 0x540e18d7b189e) (w 0x360c050402f800a 0x251c00c80850192 0x644f78015003e 0x16dc12c4035805a)) (q (w 0x38c00182990092 0x179408980730312 0x3fc006810b0cd6 0x1dc0628021006a) (w 0xb400281c30036 0x23401580150032 0x7c01689470032 0x58c7344003802a))) (q (q (w 0x5540a68571023e 0xca006c1010036 0x28d40d940218142 0x40c459402b91b2) (w 0x404047802b001a 0xf9c07d800b0022 0x35ec0108015003e 0x64002800307ce)) (q (w 0xe00a801f005a 0x5400190ad005d 0x10c3ba81468007 0x1dc4b3861b01d6) (w 0xd1400e8d5f09de 0x3600d8015000a 0x3405f80290119 0x6400a801f0062))))))) (q (q (q (q (q (w 0x29f2006c011193a 0x7c00890290c1e 0x3140648029802a 0x344a38c9d0036) (w 0x7c00c80110006 0x6404686c1002a 0x7c0018011193a 0x994064402b802a)) (q (w 0xac07d83e70042 0x7c330800d128e 0xc64e8019002a 0x276425440038022) (w 0x1714001400d90ee 0x5400f81508007 0xb400c80031df2 0x27bc1ee800c8043))) (q (q (w 0x42d47fd402b9abe 0xfc334901b1312 0x7c00d8023018a 0x54001805d0032) (w 0xac0108011193a 0x843308005002a 0x32011c0110032 0x4fc34084cf06be)) (q (w 0xd1409389ef190a 0x6400880051abe 0x6c00a80230e36 0x3be400f81510006) (w 0x3600a80190006 0x251402e8021004d 0x34018801f0016 0xe00c8003002a)))) (q (q (q (w 0x1c00a8c4d0009 0x540e18d7b189e 0x4640954007800a 0x6c04d801702c6) (w 0x28c04e81d8801b 0x1c00d80950256 0x140178d7b001a 0x1cac04b4007802a)) (q (w 0x7c00880c51326 0x141a280070032 0xc00d85cb00ba 0x94000400d802a) (w 0x3423a80e50c06 0x7402e8ef90e36 0x6c00883450b96 0xc00a801f000a))) (q (q (w 0x600c89ef000e 0x642eb870d2051 0x644f780071f7a 0x7c00089470192) (w 0x2040144001802a 0x6400890291f7a 0x357c0a8400d800e 0x5400f80050002)) (q (w 0x2b542eb4001801a 0x2c01889450192 0x5400f80070002 0x171c00140018032) (w 0xe1d880018002 0x2002c0090001 0xeac0004007875e 0x2e00780008013))))) (q (q (q (w 0x213a006c0130001 0xabc1db83d1074e 0x3643fa825703f2 0x217c425868f0cda) (w 0x1c001800110a6 0x18ec06c87f4801f 0x400180070c66 0x116400780c88007)) (q (w 0xc37e884b10ae 0x14005800110be 0x1600082cf001a 0xc06480f90001) (w 0x16000800510be 0x3ec0cb80ed0999 0x40048007109e 0x2672d8004800f))) (q (w 0x1e00082cf000d 0x214c2008e7510bd 0x171443182cf000e 0x24000884b000a) (w 0x32400087bb0b96 0x885f0006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  intro h15 h31 h79 h94 h95 h109 h112 h115 h119 h123 h128 h184
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2577348 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z948,Z1866,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u15 Z308 15),Z4110,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1197,Z2089,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u15 Z531 15),(R (R Z1389 u95 95) u123 123),Z2285,Z3773⟩,⟨Z719,Z1512,Z2673,Z3956⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4059 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1008 82),(R u34 Z1923 34),Z3012⟩,⟨⟨Z373,(R Z4126 u109 109),Z373,Z373⟩,Z1226,(R u98 Z2158 98),(R u63 Z3272 63)⟩,⟨Z575,Z1411,Z2345,Z3902⟩,⟨(R u15 Z780 15),Z1659,(R u119 Z2739 119),Z3993⟩⟩,⟨⟨⟨Z185,Z4075,Z185,Z185⟩,Z1069,(R (R Z1982 u55 55) u167 167),Z3074⟩,⟨⟨(R u1 Z421 1),(R Z4142 u115 115),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1273,Z2205,Z3489⟩,⟨Z612,Z1437,(R u63 (R u15 Z2401 15) 63),Z3920⟩,⟨Z817,(R u98 Z1737 98),Z2800,Z4011⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4093,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R Z1154 u31 31) u55 55) u151 151),Z2028,(R Z3123 u128 128)⟩,⟨⟨Z489,Z4158,Z489,Z489⟩,(R u82 Z1323 82),Z2241,Z3637⟩,⟨Z643,(R (R Z1471 u31 31) u157 157),(R u34 (R u18 Z2560 18) 34),Z3936⟩,⟨(R u82 Z901 82),(R Z1796 u115 115),Z2901,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z966 u115 115),Z1882,Z2977⟩,⟨⟨(R u15 Z315 15),(R Z4114 u109 109),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1210,(R Z2112 u109 109),(R (R Z3228 u94 94) u125 125)⟩,⟨Z546,(R (R Z1393 u95 95) u123 123),(R Z2300 u173 173),Z3823⟩,⟨(R Z723 u94 94),Z1525,(R Z2694 u115 115),Z3960⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4063,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),(R u98 Z1938 98),Z3017⟩,⟨⟨Z391,(R Z4130 u109 109),Z391,Z391⟩,Z1231,Z2166,Z3318⟩,⟨Z594,Z1421,(R (R Z2376 u109 109) u112 112),Z3906⟩,⟨(R u15 Z784 15),(R u34 (R u1 Z1669 1) 34),Z2767,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z194,Z4079,Z194,Z194⟩,Z1076,(R u119 Z1990 119),(R Z3092 u188 188)⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,(R (R Z2219 u111 111) u123 123),Z3498⟩,⟨Z616,Z1441,Z2453,Z3924⟩,⟨(R (R Z827 u79 79) u112 112),(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2841 119) 127),Z4015⟩⟩,⟨⟨⟨Z276,Z4097,Z276,Z276⟩,(R u119 Z1162 119),Z2047,(R u63 Z3128 63)⟩,⟨⟨(R Z509 u66 66),Z4162,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1341,Z2253,Z3644⟩,⟨(R (R Z666 u79 79) u109 109),(R (R (R Z1495 u94 94) u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3942⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R Z2933 u185 185),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),(R Z1903 u109 109),Z2991⟩,⟨⟨Z329,(R Z4118 u115 115),Z329,Z329⟩,Z1215,(R u34 Z2131 34),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191)⟩,⟨Z558,Z1398,Z2331,Z3854⟩,⟨(R (R u15 Z746 15) u143 143),(R (R Z1630 u31 31) u160 160),Z2719,Z3984⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4067,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1039,(R u98 Z1948 98),(R u63 Z3025 63)⟩,⟨⟨Z402,(R Z4134 u112 112),Z402,Z402⟩,Z1248,Z2185,Z3325⟩,⟨Z598,Z1426,(R u63 Z2385 63),Z3911⟩,⟨Z790,(R u98 (R u65 Z1695 65) 98),Z2782,Z4003⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4083 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1109 82),Z2011,Z3111⟩,⟨⟨(R u65 Z446 65),Z4150,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1287,Z2224,Z3559⟩,⟨(R u15 Z621 15),Z1455,(R Z2459 u176 176),Z3928⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,(R u119 (R Z2855 u115 115) 119),Z4019⟩⟩,⟨⟨⟨Z287,Z4102,Z287,Z287⟩,Z1182,(R Z2059 u112 112),(R u63 Z3138 63)⟩,⟨⟨(R u15 Z517 15),Z4166,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1364 u31 31) u155 155),Z2265,Z3697⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R (R Z2615 u55 55) u179 179),Z3946⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),Z2946,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4055 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),(R u34 Z1911 34),Z2997⟩,⟨⟨Z342,Z4122,Z342,Z342⟩,Z1222,(R u98 Z2151 98),(R u63 Z3268 63)⟩,⟨(R Z563 u79 79),Z1403,Z2339,Z3896⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2726 u55 55) u181 181),Z3988⟩⟩,⟨⟨⟨Z172,Z4071,Z172,Z172⟩,Z1058,Z1958,(R u63 Z3035 63)⟩,⟨⟨Z406,(R Z4138 u112 112),Z406,Z406⟩,Z1264,(R Z2195 u171 171),Z3422⟩,⟨Z604,Z1430,(R u63 Z2394 63),Z3915⟩,⟨Z796,(R u98 Z1731 98),Z2793,Z4007⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4089,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1126 u94 94),Z2019,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z452 65),(R Z4154 u115 115),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),Z2233,Z3613⟩,⟨(R u15 Z631 15),Z1466,Z2513,Z3932⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,(R u119 Z2888 119),Z4023⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4106,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1189,Z2077,(R Z3198 u190 190)⟩,⟨(R u15 Z524 15),Z1370,Z2281,Z3729⟩,⟨Z704,Z1504,(R (R Z2620 u55 55) u179 179),(R Z3951 u109 109)⟩,⟨Z935,(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4044 u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,Z949,Z1867,Z2965⟩,⟨⟨(R u15 Z309 15),Z4111,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1199,Z2093,(R (R (R Z3225 u94 94) u125 125) u128 128)⟩,⟨Z536,(R (R Z1390 u95 95) u123 123),Z2286,Z3774⟩,⟨(R Z720 u94 94),Z1513,Z2690,Z3957⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1009 82),(R u98 Z1932 98),Z3013⟩,⟨⟨(R Z377 u136 136),(R (R Z4127 u109 109) u115 115),(R Z377 u136 136),(R Z377 u136 136)⟩,Z1227,(R u98 Z2160 98),(R u63 Z3273 63)⟩,⟨(R Z587 u140 140),Z1412,Z2354,Z3903⟩,⟨(R u15 Z781 15),(R u34 (R u1 Z1663 1) 34),(R Z2751 u125 125),Z3994⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4076,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1072,(R (R Z1983 u55 55) u167 167),Z3075⟩,⟨⟨(R u1 Z423 1),Z4143,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1274,Z2211,Z3493⟩,⟨Z613,Z1438,(R u63 (R u15 Z2402 15) 63),Z3921⟩,⟨Z820,(R u98 Z1739 98),Z2802,Z4012⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4094,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R Z1155 u31 31) u55 55) u151 151),Z2031,(R u63 Z3125 63)⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R u82 Z1328 82),Z2242,Z3639⟩,⟨Z650,(R (R Z1473 u31 31) u157 157),(R u34 (R u18 Z2561 18) 34),Z3937⟩,⟨(R u82 Z902 82),Z1799,(R Z2911 u128 128),(R Z4028 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z967 u115 115),Z1888,Z2978⟩,⟨⟨(R u15 Z317 15),(R Z4115 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1211,(R Z2115 u109 109),(R u63 Z3232 63)⟩,⟨Z547,Z1394,(R Z2302 u173 173),Z3847⟩,⟨(R u15 Z725 15),Z1606,(R Z2696 u115 115),Z3981⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4064,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,(R u98 Z1942 98),(R u63 Z3019 63)⟩,⟨⟨Z398,(R Z4131 u109 109),Z398,Z398⟩,Z1232,Z2170,Z3319⟩,⟨Z595,Z1423,(R (R Z2377 u109 109) u112 112),Z3907⟩,⟨(R u15 Z785 15),(R u98 (R u65 Z1689 65) 98),Z2768,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4080,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1081 18),(R u119 Z1996 119),(R Z3093 u188 188)⟩,⟨⟨(R u65 Z440 65),Z4147,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1283,(R (R Z2221 u111 111) u123 123),Z3505⟩,⟨Z617,Z1444,(R Z2456 u176 176),Z3925⟩,⟨(R (R Z828 u79 79) u112 112),Z1746,(R u127 (R u119 Z2846 119) 127),Z4016⟩⟩,⟨⟨⟨Z277,Z4098,Z277,Z277⟩,(R u119 Z1168 119),Z2053,(R u63 Z3135 63)⟩,⟨⟨(R Z510 u66 66),Z4163,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1350,Z2257,Z3661⟩,⟨(R (R Z667 u79 79) u109 109),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3943⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),(R Z2934 u185 185),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4052,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z974 18),Z1905,Z2992⟩,⟨⟨Z330,Z4119,Z330,Z330⟩,Z1216,(R u34 Z2134 34),(R u63 Z3265 63)⟩,⟨(R Z559 u79 79),Z1399,Z2332,Z3866⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),(R (R Z1631 u31 31) u160 160),(R (R Z2721 u55 55) u181 181),Z3985⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4068,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u98 Z1949 98),(R u63 Z3029 63)⟩,⟨⟨Z403,(R (R Z4135 u112 112) u115 115),Z403,Z403⟩,Z1259,Z2186,Z3327⟩,⟨Z599,Z1427,(R u63 Z2388 63),(R Z3912 u115 115)⟩,⟨Z793,(R u34 Z1719 34),Z2787,Z4004⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4084 u109 109),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1114 82),Z2013,Z3112⟩,⟨⟨(R u65 Z447 65),Z4151,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1290 18),Z2228,Z3560⟩,⟨(R u15 Z622 15),Z1456,(R Z2460 u176 176),Z3929⟩,⟨(R u18 (R u1 Z838 1) 18),Z1765,Z2859,Z4020⟩⟩,⟨⟨⟨Z288,Z4103,Z288,Z288⟩,Z1184,Z2064,(R u63 Z3139 63)⟩,⟨⟨(R u15 Z518 15),Z4167,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1366 u31 31) u155 155),Z2269,Z3706⟩,⟨Z680,Z1501,(R (R Z2616 u55 55) u179 179),Z3948⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),Z2947,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4056 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R u34 Z1916 34),Z2998⟩,⟨⟨(R Z352 u79 79),Z4123,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1223,(R u98 Z2152 98),(R u63 Z3269 63)⟩,⟨(R Z564 u79 79),Z1404,Z2341,Z3899⟩,⟨Z777,(R (R (R Z1655 u94 94) u95 95) u128 128),(R u119 Z2727 119),Z3990⟩⟩,⟨⟨⟨Z175,Z4072,Z175,Z175⟩,Z1059,Z1959,(R u63 Z3036 63)⟩,⟨⟨(R u1 Z411 1),(R Z4139 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1265,(R Z2196 u171 171),Z3424⟩,⟨Z606,Z1432,(R u63 Z2396 63),Z3916⟩,⟨Z797,(R u98 Z1732 98),Z2794,Z4008⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4090,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,Z2020,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z455,(R Z4155 u115 115),Z455,Z455⟩,(R u18 Z1306 18),Z2235,Z3632⟩,⟨(R u15 Z632 15),Z1467,(R Z2537 u115 115),Z3933⟩,⟨(R u82 (R u65 Z864 65) 82),Z1790,(R u119 Z2889 119),(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4107,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1190,Z2080,(R Z3200 u190 190)⟩,⟨(R u15 Z525 15),Z1375,Z2282,Z3745⟩,⟨Z706,Z1507,Z2647,(R Z3952 u112 112)⟩,⟨Z936,Z1850,(R (R Z2960 u123 123) u125 125),(R Z4040 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z951,Z1875,Z2966⟩,⟨⟨Z310,Z4112,Z310,Z310⟩,Z1200,Z2094,(R (R (R Z3226 u94 94) u125 125) u128 128)⟩,⟨Z541,(R Z1391 u123 123),(R Z2297 u173 173),Z3794⟩,⟨(R Z721 u94 94),Z1515,Z2691,Z3958⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1010 82),(R u98 Z1936 98),Z3015⟩,⟨⟨(R Z378 u136 136),(R Z4128 u109 109),(R Z378 u136 136),(R Z378 u136 136)⟩,Z1228,(R u98 Z2161 98),(R u63 Z3274 63)⟩,⟨Z592,Z1413,Z2374,Z3904⟩,⟨(R u15 Z782 15),(R u34 (R u1 Z1666 1) 34),Z2753,Z3995⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4077,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1074,(R (R Z1984 u55 55) u167 167),Z3081⟩,⟨⟨(R u1 Z424 1),Z4144,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1277,(R (R Z2217 u111 111) u123 123),Z3495⟩,⟨Z614,Z1439,Z2446,Z3922⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1740 98),(R u127 (R u119 Z2834 119) 127),Z4013⟩⟩,⟨⟨⟨Z244,Z4095,Z244,Z244⟩,Z1156,Z2041,(R u63 Z3126 63)⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,(R u82 Z1329 82),Z2247,Z3641⟩,⟨Z652,Z1490,(R u98 (R u82 Z2577 82) 98),Z3938⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),Z2912,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4049,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z969 u115 115),Z1894,Z2989⟩,⟨⟨(R u15 Z318 15),Z4116,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1213,(R u34 Z2119 34),(R u63 Z3233 63)⟩,⟨Z548,Z1395,Z2329,Z3848⟩,⟨(R u15 Z729 15),(R (R Z1628 u31 31) u160 160),(R Z2697 u115 115),Z3982⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4065,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u98 Z1943 98),(R u63 Z3023 63)⟩,⟨⟨Z400,(R Z4132 u109 109),Z400,Z400⟩,Z1233,Z2174,Z3321⟩,⟨Z596,Z1424,(R (R Z2378 u109 109) u112 112),(R Z3908 u109 109)⟩,⟨(R u15 Z786 15),(R u98 (R u65 Z1692 65) 98),Z2779,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4081,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1103 82),(R u119 Z2003 119),(R Z3094 u188 188)⟩,⟨⟨(R u65 Z441 65),Z4148,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1285,(R (R Z2222 u111 111) u123 123),Z3506⟩,⟨Z618,Z1446,(R Z2457 u176 176),Z3926⟩,⟨Z830,Z1752,(R u127 (R u119 Z2847 119) 127),Z4017⟩⟩,⟨⟨⟨Z281,Z4099,Z281,Z281⟩,(R u119 Z1171 119),Z2056,(R u63 Z3136 63)⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,Z1351,Z2258,Z3668⟩,⟨(R (R Z668 u79 79) u109 109),(R (R (R Z1497 u94 94) u95 95) u125 125),Z2609,Z3944⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R Z2935 u185 185),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4053,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z981 18),(R u34 Z1906 34),Z2994⟩,⟨⟨Z332,Z4120,Z332,Z332⟩,Z1217,(R u98 Z2145 98),(R u63 Z3266 63)⟩,⟨(R Z560 u79 79),Z1400,Z2333,Z3868⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),Z1649,(R (R Z2722 u55 55) u181 181),Z3986⟩⟩,⟨⟨⟨Z139,(R Z4069 u109 109),Z139,Z139⟩,Z1052,(R u98 Z1950 98),(R u63 Z3030 63)⟩,⟨⟨Z404,(R Z4136 u112 112),Z404,Z404⟩,Z1260,(R Z2191 u171 171),Z3328⟩,⟨Z600,Z1428,(R u63 Z2390 63),Z3913⟩,⟨Z794,(R u34 (R Z1729 u2 2) 34),Z2788,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4085 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1115 82),Z2016,Z3113⟩,⟨⟨(R u65 Z449 65),Z4152,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),Z2229,Z3582⟩,⟨Z628,Z1457,Z2488,(R Z3930 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1768,Z2871,Z4021⟩⟩,⟨⟨⟨Z289,(R Z4104 u109 109),Z289,Z289⟩,Z1186,Z2065,(R u63 Z3140 63)⟩,⟨(R u15 Z519 15),(R (R Z1367 u31 31) u155 155),(R Z2271 u112 112),Z3725⟩,⟨Z701,Z1502,(R (R Z2617 u55 55) u179 179),Z3949⟩,⟨Z917,(R u98 Z1839 98),Z2948,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),(R u34 Z1917 34),Z3003⟩,⟨⟨Z353,(R (R Z4124 u109 109) u112 112),Z353,Z353⟩,Z1224,(R u98 Z2154 98),(R u63 Z3270 63)⟩,⟨Z565,Z1406,Z2342,Z3900⟩,⟨(R u15 Z778 15),(R (R (R Z1656 u94 94) u95 95) u128 128),(R u119 Z2730 119),Z3991⟩⟩,⟨⟨⟨Z176,(R Z4073 u115 115),Z176,Z176⟩,Z1063,Z1962,(R u63 Z3037 63)⟩,⟨⟨(R u1 Z417 1),(R Z4140 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1267,Z2198,Z3445⟩,⟨Z607,Z1433,(R u63 (R u15 Z2398 15) 63),Z3917⟩,⟨Z814,(R u98 Z1735 98),Z2795,Z4009⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4091 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2021,(R Z3121 u123 123)⟩,⟨⟨Z463,(R Z4156 u115 115),Z463,Z463⟩,(R u82 Z1316 82),Z2236,Z3633⟩,⟨(R u15 Z633 15),(R (R Z1469 u31 31) u157 157),(R Z2538 u115 115),(R Z3934 u115 115)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1793 u115 115),(R u119 Z2892 119),(R Z4025 u112 112)⟩⟩,⟨⟨⟨Z300,(R Z4108 u115 115),Z300,Z300⟩,Z1191,Z2083,(R Z3201 u190 190)⟩,⟨(R u15 Z529 15),Z1381,Z2283,Z3756⟩,⟨Z715,Z1509,Z2652,Z3954⟩,⟨Z938,Z1852,(R (R Z2961 u123 123) u125 125),(R Z4041 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,Z960,Z1877,Z2968⟩,⟨⟨(R u15 Z314 15),Z4113,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1202,Z2106,(R (R (R Z3227 u94 94) u125 125) u128 128)⟩,⟨Z542,(R (R Z1392 u95 95) u123 123),(R Z2299 u173 173),Z3817⟩,⟨(R Z722 u94 94),Z1516,Z2693,Z3959⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4062,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R u98 Z1937 98),Z3016⟩,⟨⟨Z382,(R Z4129 u109 109),Z382,Z382⟩,Z1230,(R u98 Z2163 98),Z3317⟩,⟨Z593,Z1418,Z2375,Z3905⟩,⟨(R u15 Z783 15),(R u34 (R u1 Z1668 1) 34),Z2755,Z3996⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4078,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1075,(R u119 Z1987 119),Z3087⟩,⟨⟨(R u65 Z434 65),Z4145,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1280,(R Z2218 u111 111),Z3496⟩,⟨Z615,Z1440,Z2448,Z3923⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 Z1742 98),(R u127 (R u119 Z2840 119) 127),Z4014⟩⟩,⟨⟨⟨Z275,Z4096,Z275,Z275⟩,(R u119 Z1159 119),Z2044,(R u63 Z3127 63)⟩,⟨⟨(R Z507 u66 66),Z4161,(R Z507 u66 66),(R Z507 u66 66)⟩,(R Z1337 u94 94),Z2252,Z3642⟩,⟨(R Z665 u79 79),(R (R Z1494 u94 94) u95 95),(R u98 (R u82 Z2583 82) 98),Z3939⟩,⟨(R u82 Z906 82),(R u34 Z1810 34),Z2919,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4050,(R u65 Z30 65),(R u65 Z30 65)⟩,Z970,(R Z1900 u109 109),Z2990⟩,⟨⟨(R u15 Z320 15),Z4117,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1214,(R u34 Z2122 34),(R u63 Z3237 63)⟩,⟨Z554,Z1397,Z2330,Z3849⟩,⟨(R u15 Z735 15),(R (R Z1629 u31 31) u160 160),Z2700,Z3983⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4066,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,(R u98 Z1944 98),(R u63 Z3024 63)⟩,⟨⟨Z401,(R Z4133 u112 112),Z401,Z401⟩,Z1235,Z2179,Z3324⟩,⟨Z597,Z1425,(R (R Z2379 u109 109) u112 112),(R Z3909 u112 112)⟩,⟨(R u15 Z787 15),(R u98 (R u65 Z1694 65) 98),Z2781,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4082,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1108 82),(R Z2006 u111 111),(R Z3096 u188 188)⟩,⟨⟨(R u65 Z443 65),Z4149,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1286,Z2223,Z3553⟩,⟨(R u15 Z620 15),Z1447,(R Z2458 u176 176),Z3927⟩,⟨(R u18 (R u1 Z833 1) 18),Z1754,(R u127 (R u119 Z2852 119) 127),Z4018⟩⟩,⟨⟨⟨Z282,Z4100,Z282,Z282⟩,(R Z1176 u95 95),(R Z2058 u112 112),(R u63 Z3137 63)⟩,⟨⟨(R u15 Z513 15),Z4165,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1363 u31 31) u155 155),Z2259,Z3670⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1498 u94 94) u125 125),Z2614,Z3945⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),(R Z2938 u185 185),Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,Z4054,Z88,Z88⟩,(R u82 Z997 82),(R u34 Z1910 34),Z2995⟩,⟨⟨Z333,Z4121,Z333,Z333⟩,Z1218,(R u98 Z2148 98),(R u63 Z3267 63)⟩,⟨(R Z561 u79 79),Z1401,Z2335,Z3895⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R (R Z1653 u94 94) u95 95),(R (R Z2724 u55 55) u181 181),Z3987⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4070 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1057,Z1955,(R u63 Z3031 63)⟩,⟨⟨Z405,(R Z4137 u112 112),Z405,Z405⟩,Z1262,(R Z2193 u171 171),Z3357⟩,⟨Z601,Z1429,(R u63 (R u15 Z2392 15) 63),Z3914⟩,⟨Z795,(R u98 Z1730 98),Z2789,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4086 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),Z2017,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4153 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),Z2230,Z3602⟩,⟨(R u15 Z630 15),Z1464,Z2499,(R Z3931 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,(R u119 Z2886 119),Z4022⟩⟩,⟨⟨⟨Z293,(R Z4105 u112 112),Z293,Z293⟩,Z1187,Z2076,Z3177⟩,⟨Z522,Z1369,(R Z2275 u112 112),Z3726⟩,⟨Z702,Z1503,(R (R Z2619 u55 55) u179 179),Z3950⟩,⟨Z924,(R u98 Z1840 98),Z2958,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1007 82),(R u34 Z1922 34),Z3004⟩,⟨⟨Z362,(R Z4125 u109 109),Z362,Z362⟩,Z1225,(R u98 Z2157 98),(R u63 Z3271 63)⟩,⟨Z574,Z1407,Z2343,Z3901⟩,⟨(R u15 Z779 15),(R (R Z1657 u95 95) u128 128),Z2733,Z3992⟩⟩,⟨⟨⟨Z184,Z4074,Z184,Z184⟩,Z1064,(R (R Z1979 u55 55) u167 167),Z3071⟩,⟨⟨(R u1 Z420 1),(R Z4141 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1268,Z2200,Z3488⟩,⟨Z610,Z1436,(R u63 Z2399 63),Z3918⟩,⟨Z815,(R u98 Z1736 98),Z2799,Z4010⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4092 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R Z1153 u31 31) u55 55) u151 151),Z2025,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z486,(R Z4157 u115 115),Z486,Z486⟩,(R u82 Z1322 82),Z2240,Z3635⟩,⟨(R u15 Z634 15),(R (R Z1470 u31 31) u157 157),(R u34 (R u18 Z2551 18) 34),Z3935⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1795 u115 115),Z2898,Z4026⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4109,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1192,Z2088,Z3220⟩,⟨(R u15 Z530 15),(R Z1388 u95 95),Z2284,Z3765⟩,⟨(R Z718 u94 94),Z1510,Z2653,(R Z3955 u115 115)⟩,⟨Z941,Z1854,(R Z2962 u123 123),Z4042⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
