import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 133051511095326) (lf 141838208024582) (lf 141838208024582)) (lf 8707709976289488486540) (lf 12470512453668838203410) (lf 2040039)) (node (node (lf 11879456909) (lf 138554169589866) (lf 11879456909) (lf 11879456909)) (lf 30239992635415) (lf 990912328639266970) (lf 3522833)) (node (lf 50029859659795) (lf 4228341815) (lf 194621209395299) (lf 3424599)) (node (lf 56628003266567) (lf 1053955576194228362) (lf 132507057873101) (lf 3187075))) (node (node (node (lf 9740205152083657170950) (lf 136351656640566) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 132503030849709) (lf 14832836821) (lf 16712114409)) (node (lf 14161240211) (lf 66524279136281) (lf 68725987057693) (lf 3244331)) (node (lf 102815008776339) (lf 6912860231) (lf 15504007367) (lf 3440993)) (node (lf 7046766631) (lf 8707854109071898132620) (lf 13577380161132188991536) (lf 95667175669776))) (node (node (node (lf 15944059559947) (lf 1917034) (lf 15944059559947) (lf 15944059559947)) (lf 63225610002451) (lf 5973385241) (lf 139104597410012)) (node (lf 1677910023) (lf 32439015923739) (lf 123709890928797) (lf 3506487)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 136905372803273) (lf 3359083)) (node (lf 58827831877675) (lf 44535523123217) (lf 1666395641519816786) (lf 102264782405656))) (node (node (node (lf 13892837515) (lf 131956025983066) (lf 13892837515) (lf 13892837515)) (lf 7852204085) (lf 136904298930377) (lf 3187075)) (node (lf 48929945346057) (lf 33539064504349) (lf 778271) (lf 3342661)) (node (lf 15100780689) (lf 58829174317131) (lf 129758144512202) (lf 3359091)) (node (lf 837765199746654346) (lf 132505178595473) (lf 68727597867093) (lf 119857237147676)))) (node (node (node (node (lf 9799024774) (lf 119858445107246) (lf 9799024774) (lf 9799024774)) (lf 1360121175547961386) (lf 133055538430163) (lf 1892535)) (node (node (lf 3422740499) (lf 136355683172466) (lf 3422740499) (lf 3422740499)) (lf 11437260579116744491030) (lf 120410617757850) (lf 3408159)) (node (lf 50031738707987) (lf 4228309023) (lf 16242262243) (lf 3211609)) (node (lf 127005338443943) (lf 6241755211) (lf 139104396091597) (lf 3416479))) (node (node (node (lf 1138699) (lf 119859250413626) (lf 1138699) (lf 1138699)) (lf 132503030833297) (lf 9003002018649834406036) (lf 136905641238745)) (node (lf 15944596496403) (lf 136901614297269) (lf 105181121517887267174711324) (lf 3440943)) (node (lf 120409073901723) (lf 12027736546106405347334) (lf 66528037642343) (lf 3162467)) (node (lf 12416524455) (lf 1504253957957607498) (lf 132507057856721) (lf 113259361976336))) (node (node (node (lf 918820095555379338) (lf 2064508) (lf 918820095555379338) (lf 918820095555379338)) (lf 100617462112403) (lf 8120901705) (lf 1139544861982818492)) (node (lf 3691175955) (lf 11584834533905444192282) (lf 139103053717661) (lf 3440955)) (node (lf 10551960982613777399830) (lf 99135754527527676485877768) (lf 1080992019110232232) (lf 3506539)) (node (lf 58827831861259) (lf 53331750395921) (lf 16443662563) (lf 123155503644696))) (node (node (node (lf 13892968583) (lf 128657893703776) (lf 13892968583) (lf 13892968583)) (lf 16443154611) (lf 1117015867454554312) (lf 3293443)) (node (lf 10330573028832560988168) (lf 68723570860061) (lf 106390194929471084095537232) (lf 3162443)) (node (lf 123155772539024) (lf 58829174300683) (lf 1941613) (lf 3506547)) (node (lf 1053944579064422538) (lf 132505178546321) (lf 13724936103172250435636) (lf 131951865233436)))) (node (node (node (node (lf 4764917767) (lf 102266795671606) (lf 4764917767) (lf 4764917767)) (lf 11879702699) (lf 6241820755) (lf 66528306077785)) (node (lf 5570453523) (lf 12282388647) (lf 68725987057755) (lf 3522847)) (node (lf 87421711769739) (lf 1679561) (lf 57731273252903) (lf 3473755)) (node (lf 127005338427527) (lf 7315628109) (lf 1135037413930401964) (lf 3408255))) (node (node (node (lf 1155211) (lf 131953878499386) (lf 1155211) (lf 1155211)) (lf 1080961229026295952) (lf 5570617367) (lf 14020102025498824900700)) (node (lf 117110136283283) (lf 136901614280857) (lf 139103322218715) (lf 3162419)) (node (lf 8043492070650799079562) (lf 113263121064070) (lf 66527500754985) (lf 3424615)) (node (lf 11879653513) (lf 13893198023) (lf 132506990739664) (lf 128652524994576))) (node (node (node (lf 13892722827) (lf 128656685744206) (lf 13892722827) (lf 13892722827)) (lf 133603213631667) (lf 66526426865689) (lf 210015311609918)) (node (lf 3691175943) (lf 102816351084699) (lf 9298167940976408625308) (lf 3211583)) (node (lf 1302679) (lf 14564335817) (lf 59930564976683) (lf 3285391)) (node (lf 102816082665643) (lf 62127843385361) (lf 16309313715) (lf 133051108442136))) (node (node (node (lf 927837190414745734) (lf 138553498501216) (lf 927837190414745734) (lf 927837190414745734)) (lf 12685058197) (lf 12765570287955625001034) (lf 3449251)) (node (lf 32437673631771) (lf 139100906021045) (lf 12987084341976450662480) (lf 3408207)) (node (lf 1482921) (lf 120410416455883) (lf 68726792478797) (lf 3309941)) (node (lf 7315365933) (lf 1728595) (lf 139104933028053) (lf 100066161770526)))) (node (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (lf 1450033) (lf 7852499029) (lf 13872528070710125199448)) (node (lf 10403111059) (lf 31339772813337) (lf 68725718605853) (lf 3260709)) (node (lf 120407060603027) (lf 1630279) (lf 1612345298024710182) (lf 3293533)) (node (lf 1035927981531652230) (lf 13758980237) (lf 62129722695761) (lf 3539327))) (node (node (node (lf 1663115) (lf 1687630) (lf 1663115) (lf 1663115)) (lf 63225610018867) (lf 1540282755110715414) (lf 139104664527069)) (node (lf 1237015) (lf 1116994424494424216) (lf 139103053766861) (lf 3359031)) (node (lf 51129237069837) (lf 5436416071) (lf 13282196226605859799080) (lf 3211625)) (node (lf 15637749897) (lf 62127843434573) (lf 1085497268139327664) (lf 138548129792016))) (node (node (node (lf 11745353873) (lf 138552290541646) (lf 11745353873) (lf 11745353873)) (lf 3825639475) (lf 103972048137830297449857048) (lf 8658034801)) (node (lf 100615985488007) (lf 103366643761306) (lf 778331) (lf 3195205)) (node (lf 10671562897) (lf 15638012041) (lf 1630361895557480490) (lf 3457393)) (node (lf 102816082649227) (lf 123709085573321) (lf 66528306159701) (lf 100066027552796))) (node (node (node (lf 1225023082331250700) (lf 136354877866086) (lf 1225023082331250700) (lf 1225023082331250700)) (lf 34638441930803) (lf 121510733439179) (lf 3383707)) (node (lf 32437539397643) (lf 139100905971869) (lf 123709823844560) (lf 3539279)) (node (lf 30239724216359) (lf 120410416439435) (lf 13429734148749316948012) (lf 3408249)) (node (lf 12685025453) (lf 63227623530515) (lf 1117027414004367540) (lf 123155906297886))))) (node (node (node (node (node (lf 1138823) (lf 136350046027806) (lf 1138823) (lf 1138823)) (lf 1433647) (lf 133605361361107) (lf 2039991)) (node (node (lf 1204243) (lf 133057014022256) (lf 1204243) (lf 1204243)) (lf 11437260579666835947558) (lf 120960977617050) (lf 3522841)) (node (lf 32437673615371) (lf 4228341807) (lf 133606435250403) (lf 3473751)) (node (lf 56628540137479) (lf 1053962173263995018) (lf 132507057873069) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 138550679928886) (lf 110512261243017) (lf 110512261243017)) (lf 97318524493969) (lf 16443449557) (lf 16712114393)) (node (lf 14161436819) (lf 66524279119897) (lf 68725718556701) (lf 3309867)) (node (lf 120407194820755) (lf 5302181895) (lf 15504007335) (lf 3473761)) (node (lf 7046832169) (lf 1695823) (lf 13577312604388730732592) (lf 100065222246416))) (node (node (node (lf 24740957921293) (lf 1966192) (lf 24740957921293) (lf 24740957921293)) (lf 63225878437907) (lf 6510288969) (lf 139104597409980)) (node (lf 3691192343) (lf 11584834534455804051498) (lf 139103322218701) (lf 3522871)) (node (lf 1302559) (lf 7047094345) (lf 136905372803241) (lf 3391851)) (node (lf 32438747488267) (lf 62128917192783) (lf 1666395641519816754) (lf 1245208))) (node (node (node (lf 13892968587) (lf 136354072559706) (lf 13892968587) (lf 13892968587)) (lf 7852236853) (lf 123709622395033) (lf 3195139)) (node (lf 48932092846103) (lf 68723570860085) (lf 6375989279) (lf 3162439)) (node (lf 15100747921) (lf 58829979623499) (lf 129758144512170) (lf 3391859)) (node (lf 1053944579064430763) (lf 132506252353741) (lf 68727597867061) (lf 123155772080156)))) (node (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (lf 1360121175547961382) (lf 133055135768722) (lf 136355684073654)) (node (node (lf 5570224147) (lf 138554706460786) (lf 5570224147) (lf 5570224147)) (lf 12416639155) (lf 1810525) (lf 3440927)) (node (lf 50031738707979) (lf 4228243487) (lf 1892455) (lf 3359067)) (node (lf 127004935774343) (lf 7315497035) (lf 139104396091565) (lf 3441021))) (node (node (node (lf 1812045835) (lf 123157785346106) (lf 1812045835) (lf 1812045835)) (lf 132503030800529) (lf 5973368903) (lf 136905641238713)) (node (lf 46731190542357) (lf 101717107875993) (lf 105181121531399715324264476) (lf 3457327)) (node (lf 120409073868947) (lf 127007486189767) (lf 62129454243913) (lf 3342691)) (node (lf 11342766217) (lf 1504253957957607494) (lf 132507057856689) (lf 119856431841296))) (node (node (node (lf 918828891648401546) (lf 119860592590926) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816485367955) (lf 5973286937) (lf 1056863)) (node (lf 30238650327047) (lf 103916399648939) (lf 139103053652125) (lf 3473723)) (node (lf 1288081174635470874) (lf 14027399367) (lf 1117020816129196200) (lf 3539307)) (node (lf 10994520702001000833034) (lf 62127843418129) (lf 16443662547) (lf 126454038577176))) (node (node (node (lf 13892968607) (lf 131956428636256) (lf 13892968607) (lf 13892968607)) (lf 12685090997) (lf 1117012018828214424) (lf 3326211)) (node (lf 12416393365) (lf 68723570810909) (lf 12986944728738600517712) (lf 3244363)) (node (lf 434217) (lf 58829979607051) (lf 68727060930667) (lf 3539315)) (node (lf 3288703019) (lf 132506252353681) (lf 139104933028083) (lf 133051376877596)))) (node (node (node (node (lf 1122439) (lf 1490998) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 7852433491) (lf 66528306077753)) (node (lf 10403094675) (lf 12282388631) (lf 53332555816989) (lf 3178789)) (node (lf 102815008792731) (lf 1745097) (lf 1612345848116297798) (lf 3490139)) (node (lf 819750800968704134) (lf 14027432139) (lf 1135039063399170220) (lf 3441023))) (node (node (node (lf 13624254603) (lf 133053390143546) (lf 13624254603) (lf 13624254603)) (lf 1080961228892078224) (lf 1540282755513466950) (lf 14020102025498824900668)) (node (lf 810733705035423890) (lf 136901614182553) (lf 123709890977949) (lf 3277107)) (node (lf 8043618171440365453450) (lf 126457260597382) (lf 66528037642313) (lf 3457383)) (node (lf 15637815465) (lf 114363102478534) (lf 132506990739632) (lf 131951059927056))) (node (node (node (lf 10671497351) (lf 131955220676686) (lf 10671497351) (lf 10671497351)) (lf 133603213598867) (lf 66526963769417) (lf 8658067577)) (node (lf 87421443301523) (lf 846779546229620890) (lf 6510338139) (lf 3350935)) (node (lf 10671595673) (lf 15638077641) (lf 1630362445917470794) (lf 3375473)) (node (lf 129204361732267) (lf 62128917192721) (lf 1099011914909499570) (lf 136349643374616))) (node (node (node (lf 927837191354269830) (lf 128658296356966) (lf 927837191354269830) (lf 927837191354269830)) (lf 16443220149) (lf 12765570287955625000986) (lf 3482023)) (node (lf 50029859676187) (lf 103916399599773) (lf 15101305049) (lf 3440975)) (node (lf 1482925) (lf 129206509478091) (lf 68726792478765) (lf 3342709)) (node (lf 11879686315) (lf 6107603027) (lf 139104933028021) (lf 1294366)))) (node (node (node (node (lf 13356032135) (lf 126456051843126) (lf 13356032135) (lf 13356032135)) (lf 26941189365777) (lf 14564368595) (lf 13872528070710125199416)) (node (lf 12013723795) (lf 66524279136309) (lf 68725987057749) (lf 3309861)) (node (lf 102814874558603) (lf 5302198343) (lf 15638257891) (lf 3318163)) (node (lf 1384489) (lf 14832771277) (lf 62129722695729) (lf 83572547584016))) (node (node (node (lf 11476885643) (lf 1785946) (lf 11476885643) (lf 11476885643)) (lf 63225878454323) (lf 1777753) (lf 139104664527037)) (node (lf 1677910035) (lf 1531963) (lf 121510733389981) (lf 3408183)) (node (lf 51131384569883) (lf 5973286983) (lf 136905372803303) (lf 3260777)) (node (lf 1400875) (lf 44535523155985) (lf 1990771) (lf 85772107743256))) (node (node (node (lf 13892837521) (lf 123159932829786) (lf 13892837521) (lf 13892837521)) (lf 4094074931) (lf 136904298930389) (lf 8658034785)) (node (lf 711652314142883974) (lf 846779546229620890) (lf 6376087631) (lf 3227973)) (node (lf 15100797081) (lf 8560262142083443769480) (lf 130307900334283) (lf 3482023)) (node (lf 129205167055019) (lf 132505178595529) (lf 66528306159669) (lf 102265050841116))) (node (node (node (lf 1225023082331250696) (lf 138553901154406) (lf 1225023082331250696) (lf 1225023082331250696)) (lf 31339772796951) (lf 121510733373595) (lf 3211529)) (node (lf 50029725442059) (lf 139100905906333) (lf 1859683) (lf 3162451)) (node (lf 56628003282983) (lf 129206509461643) (lf 13429788191944845393964) (lf 3424633)) (node (lf 11879686285) (lf 7718264915) (lf 1135041812513849524) (lf 126454441230366))))) (node (node (node (node (node (lf 1204359) (lf 138549069316126) (lf 1204359) (lf 1204359)) (lf 11142112670088899674150) (lf 120410819158163) (lf 1990887)) (node (node (lf 3422724115) (lf 136355548954736) (lf 3422724115) (lf 3422724115)) (lf 11437260579666835947542) (lf 120960977551514) (lf 3244315)) (node (lf 50029859659787) (lf 4228341791) (lf 15705358563) (lf 3490135)) (node (lf 100617059377319) (lf 1053962173398212746) (lf 139104127639757) (lf 3375485))) (node (node (node (lf 756688309946753158) (lf 1523770) (lf 756688309946753158) (lf 756688309946753158)) (lf 132503030849705) (lf 14564368533) (lf 16712016089)) (node (lf 7748434236364146507923) (lf 66524279021593) (lf 68725718491165) (lf 3359023)) (node (lf 102815008776331) (lf 56630151012359) (lf 1044962122311188646) (lf 3490145)) (node (lf 7046897705) (lf 44535523139655) (lf 13577380161132188794928) (lf 102264245534736))) (node (node (node (lf 9887797121271134789642) (lf 1982578) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 11289668611578937106450) (lf 8120967257) (lf 139104597278908)) (node (lf 30238650327059) (lf 11584834534455804051482) (lf 123709890863261) (lf 3359035)) (node (lf 34636696870935) (lf 7047159881) (lf 132506789159081) (lf 3441003)) (node (lf 58827831894059) (lf 53331750412305) (lf 1666395641519685682) (lf 113259898847256))) (node (node (node (lf 11745353863) (lf 138553095848026) (lf 11745353863) (lf 11745353863)) (lf 12416622771) (lf 136904298930329) (lf 3227907)) (node (lf 48932092846089) (lf 33539064438813) (lf 1843297) (lf 3342663)) (node (lf 86871888822416) (lf 58829979639883) (lf 129758144315562) (lf 3424627)) (node (lf 1053937981860438154) (lf 132505178579089) (lf 13724918087124272185396) (lf 126454307012636)))) (node (node (node (node (lf 2617319431) (lf 133052584837166) (lf 2617319431) (lf 2617319431)) (lf 1360121175480811558) (lf 1744981) (lf 2039929)) (node (node (lf 3422773267) (lf 138555109113976) (lf 3422773267) (lf 3422773267)) (lf 12416639143) (lf 53332555817045) (lf 3473695)) (node (lf 85231410240267290920763402) (lf 11732412989545260630046) (lf 57731273482311) (lf 3391835)) (node (lf 100617059360903) (lf 6241787981) (lf 132507057627309) (lf 3359103))) (node (node (node (lf 2885902347) (lf 126456320278586) (lf 2885902347) (lf 2885902347)) (lf 797232803100295312) (lf 5973368855) (lf 1121530463204868280)) (node (lf 99516071190675) (lf 136901614297257) (lf 123709890978005) (lf 3506479)) (node (lf 120409073868939) (lf 113812943986823) (lf 62129454243881) (lf 3359079)) (node (lf 15637749927) (lf 1504253957890457670) (lf 132507057660081) (lf 123154966773776))) (node (node (node (lf 10671497355) (lf 123159127523406) (lf 10671497355) (lf 10671497355)) (lf 133603213615283) (lf 8120901657) (lf 1056831)) (node (lf 2080563207) (lf 103916399648923) (lf 8265136760400524181660) (lf 3506491)) (node (lf 1288081174635470870) (lf 14564270279) (lf 1925227) (lf 3244397)) (node (lf 10994736874783114616842) (lf 62128917192777) (lf 16443662515) (lf 128653061865496))) (node (node (node (lf 783713206245867654) (lf 133055940280416) (lf 783713206245867654) (lf 783713206245867654)) (lf 12416622741) (lf 1794139) (lf 3350935)) (node (lf 7969822186296669536392) (lf 68723570745373) (lf 12987084341976450695256) (lf 3342667)) (node (lf 160532187676712) (lf 12175328513094859710474) (lf 62129722712141) (lf 3178869)) (node (lf 7315234859) (lf 8265082710607389065360) (lf 139104664576213) (lf 136349911810076)))) (node (node (node (node (lf 1237127) (lf 113261912113206) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 6241853525) (lf 70926621024345)) (node (lf 12013707411) (lf 828762948696850582) (lf 51133398294557) (lf 3195173)) (node (lf 120407194837147) (lf 1745101) (lf 1612345848116297766) (lf 3539291)) (node (lf 1035923583082487942) (lf 14832738507) (lf 1974385) (lf 3473791))) (node (node (node (lf 1269899) (lf 136351925076026) (lf 1269899) (lf 1269899)) (lf 1466419) (lf 1540282755513466902) (lf 14020102025498824769596)) (node (lf 954862087250813074) (lf 833265998702641304) (lf 139103053766869) (lf 3309875)) (node (lf 8043618172539877081226) (lf 126457663250566) (lf 66528037642281) (lf 3506535)) (node (lf 12416524425) (lf 1712209) (lf 132506990543024) (lf 133050571571216))) (node (node (node (lf 11745239175) (lf 133054732320846) (lf 11745239175) (lf 11745239175)) (lf 1089971177462849682) (lf 66526963769369) (lf 8658067569)) (node (lf 100615582834835) (lf 103366643826858) (lf 794719) (lf 3547567)) (node (lf 10671595665) (lf 14027399305) (lf 1630362445917470762) (lf 3408241)) (node (lf 102815948431499) (lf 123709085573325) (lf 2007157) (lf 138548666662936))) (node (node (node (lf 1187857) (lf 131956831289446) (lf 1187857) (lf 1187857)) (lf 16443154581) (lf 12765570287955624935450) (lf 3514795)) (node (lf 32437539397651) (lf 139100906021037) (lf 15101305041) (lf 3457359)) (node (lf 12081004712) (lf 129207314784459) (lf 68727060930637) (lf 3252619)) (node (lf 12684992683) (lf 7718215763) (lf 139104664330421) (lf 113260301500446)))) (node (node (node (node (lf 13745036271623) (lf 128655075131446) (lf 13745036271623) (lf 13745036271623)) (lf 62125695688721) (lf 14832804051) (lf 13872528070710125068344)) (node (lf 14161207443) (lf 31339772715033) (lf 53332555767837) (lf 3326245)) (node (lf 120407060603019) (lf 56630151028807) (lf 15638257863) (lf 3375457)) (node (lf 3825541159) (lf 15906513101) (lf 70926084186193) (lf 85771570872336))) (node (node (node (lf 13624369291) (lf 1835104) (lf 13624369291) (lf 13624369291)) (lf 32439284424723) (lf 6510288981) (lf 139104664395965)) (node (lf 30238650343447) (lf 33539064487963) (lf 139103053766813) (lf 3424567)) (node (lf 12684861595) (lf 7047028807) (lf 132506789404873) (lf 3309929)) (node (lf 32438747504683) (lf 53331750412361) (lf 64329148424243) (lf 86871619387416))) (node (node (node (lf 13892968593) (lf 126458467762266) (lf 13892968593) (lf 13892968593)) (lf 7852171315) (lf 123709622493337) (lf 8657969249)) (node (lf 1253401) (lf 102816283967642) (lf 6376087583) (lf 3260741)) (node (lf 15100797073) (lf 1663051) (lf 130307900137643) (lf 3506545)) (node (lf 129204361715851) (lf 132506252353743) (lf 68727329415253) (lf 1277980))) (node (node (node (lf 1450129) (lf 131957099724906) (lf 1450129) (lf 1450129)) (lf 34638441930775) (lf 120410684874907) (lf 3326221)) (node (lf 50031738724379) (lf 851282596235411612) (lf 63229100089443) (lf 3359063)) (node (lf 30239724199943) (lf 129207314768011) (lf 13429788193594314162220) (lf 3449251)) (node (lf 15906250925) (lf 6107586579) (lf 1135043461982617780) (lf 128653464518686))))) (node (node (node (node (node (lf 1204363) (lf 1425454) (lf 1204363) (lf 1204363)) (lf 1360113478899417126) (lf 133605361344659) (lf 1990839)) (node (node (lf 1812127763) (lf 138554572243056) (lf 1812127763) (lf 1812127763)) (lf 11437260579666835849238) (lf 990912328639266970) (lf 3359007)) (node (lf 50031738740763) (lf 4228309039) (lf 16242229475) (lf 3539287)) (node (lf 96218610196615) (lf 5436448843) (lf 139104127639725) (lf 3391869))) (node (node (node (lf 900812294115631238) (lf 113262180548666) (lf 900812294115631238) (lf 900812294115631238)) (lf 132503030849681) (lf 16443482325) (lf 16712016057)) (node (lf 1220629) (lf 101717107974297) (lf 105180088500219139439820828) (lf 3408175)) (node (lf 120407194820747) (lf 6912794631) (lf 1908841) (lf 3514795)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 13577380161131920359472) (lf 1179664))) (node (node (node (lf 774704907479523466) (lf 2031736) (lf 774704907479523466) (lf 774704907479523466)) (lf 102816619602099) (lf 6510288921) (lf 139104060407996)) (node (lf 2080563219) (lf 11584834534455803985946) (lf 139103322218653) (lf 3391803)) (node (lf 1288081172555055126) (lf 5973286921) (lf 136904835670185) (lf 3457387)) (node (lf 58827026554891) (lf 62127843434513) (lf 1666395090623021106) (lf 119856968712216))) (node (node (node (lf 13892837511) (lf 126458870415456) (lf 13892837511) (lf 13892837511)) (lf 12685058227) (lf 136903761928345) (lf 3260675)) (node (lf 10330573028832560988180) (lf 68723570860077) (lf 70925010280529) (lf 3375433)) (node (lf 123155906789520) (lf 50033081278475) (lf 129207784521898) (lf 3473779)) (node (lf 1053944578930204810) (lf 132506252353737) (lf 13724936101522781667380) (lf 128653330300956)))) (node (node (node (node (lf 2617434119) (lf 138550143057966) (lf 2617434119) (lf 2617434119)) (lf 97318524510375) (lf 5973385299) (lf 70926621122649)) (node (lf 5570256915) (lf 12416639127) (lf 53332555817037) (lf 3490079)) (node (lf 87421711769747) (lf 178126521466952) (lf 57731273482279) (lf 3440987)) (node (lf 127005875364007) (lf 7315529805) (lf 1080994218401956012) (lf 3383707))) (node (node (node (lf 5033385995) (lf 128655343566906) (lf 5033385995) (lf 5033385995)) (lf 1080961229026328720) (lf 5973270551) (lf 2072701)) (node (lf 99516339626131) (lf 136901614297241) (lf 123709890977997) (lf 3522863)) (node (lf 6862900449933387776138) (lf 127007083520135) (lf 66527500755017) (lf 3408231)) (node (lf 12416589993) (lf 14027448523) (lf 132506789224625) (lf 126453501706256))) (node (node (node (lf 11745239179) (lf 126457662455886) (lf 11745239179) (lf 11745239179)) (lf 102816619585683) (lf 66526963769429) (lf 778303)) (node (lf 3691241495) (lf 103916399583387) (lf 9298154428528259072156) (lf 3522875)) (node (lf 1302683) (lf 15638012103) (lf 59930565173323) (lf 3309933)) (node (lf 10994736881380184383498) (lf 53331750363153) (lf 16309313747) (lf 131951596797976))) (node (node (node (lf 927828394321723526) (lf 136354475212896) (lf 927828394321723526) (lf 927828394321723526)) (lf 16443187381) (lf 51133398278171) (lf 3416479)) (node (lf 1269787) (lf 103916399665309) (lf 12987084341976450695248) (lf 3359055)) (node (lf 1417385) (lf 12175328519691929477130) (lf 62129722712109) (lf 3277173)) (node (lf 7315267629) (lf 8855378520966094717072) (lf 139104664576181) (lf 138548935098396)))) (node (node (node (node (lf 1368199) (lf 119858981978166) (lf 1368199) (lf 1368199)) (lf 96768768688294) (lf 7852466261) (lf 70926620893241)) (node (lf 14161191059) (lf 1515577) (lf 51133398229021) (lf 3227941)) (node (lf 102814874558611) (lf 14228750536) (lf 1612345848116068390) (lf 3244381)) (node (lf 1035927981128999046) (lf 15906480331) (lf 70926084186217) (lf 3506559))) (node (node (node (lf 1400971) (lf 138550948364346) (lf 1400971) (lf 1400971)) (lf 32439284441139) (lf 1540282755513368598) (lf 14020102025498287898684)) (node (lf 954862087519273109) (lf 1116994424628740264) (lf 121510733455517) (lf 3326259)) (node (lf 1286173) (lf 1646665) (lf 13282160193960348811304) (lf 3539303)) (node (lf 15637881001) (lf 53331750412365) (lf 132506722107568) (lf 136349106503696))) (node (node (node (lf 13892722823) (lf 136353267253326) (lf 13892722823) (lf 13892722823)) (lf 1482805) (lf 66526426767385) (lf 8658067553)) (node (lf 100615985488019) (lf 103366643826842) (lf 6510338127) (lf 3178821)) (node (lf 15100797085) (lf 15638143177) (lf 1630362445917274154) (lf 3441009)) (node (lf 129205167038635) (lf 132505178595533) (lf 68727597867123) (lf 95667980976156))) (node (node (node (lf 1225023080250834952) (lf 133056342933606) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 1499191) (lf 12765570287405265141786) (lf 3547567)) (node (lf 50029725442067) (lf 139100906021021) (lf 15101272273) (lf 3490127)) (node (lf 1368103) (lf 129207314800843) (lf 68727060930605) (lf 3375481)) (node (lf 15906218155) (lf 63228026200147) (lf 1135043461982863540) (lf 119857371365406)))) (node (node (node (node (lf 40133852274697) (lf 131953610063926) (lf 40133852274697) (lf 40133852274697)) (lf 62125695639569) (lf 16443416787) (lf 13872528070709319761976)) (node (lf 12013756563) (lf 66524279136297) (lf 68725987057741) (lf 3195179)) (node (lf 120409073885339) (lf 6912811079) (lf 15638257831) (lf 3408225)) (node (lf 2751782921) (lf 15906611405) (lf 13577380161132188991568) (lf 86871082516496))) (node (node (node (lf 13624500363) (lf 1884262) (lf 13624500363) (lf 13624500363)) (lf 63225878470707) (lf 8120901717) (lf 139104127525053)) (node (lf 2080579607) (lf 33539064422427) (lf 139103322218709) (lf 3473719)) (node (lf 14832607389) (lf 4899528713) (lf 132506789404841) (lf 3342697)) (node (lf 58827026571307) (lf 62127843434569) (lf 63228563054643) (lf 100065759117336))) (node (node (node (lf 11745353867) (lf 128657491050586) (lf 11745353867) (lf 11745353867)) (lf 4094107701) (lf 136903762026649) (lf 3162371)) (node (lf 31337759301641) (lf 1548349) (lf 778319) (lf 3293509)) (node (lf 15100780697) (lf 50033081294923) (lf 129207851638955) (lf 3539313)) (node (lf 129205167022219) (lf 123709085573265) (lf 68727329415221) (lf 113260167282716))) (node (node (node (lf 1712273) (lf 136355146301546) (lf 1712273) (lf 1712273)) (lf 34638307680295) (lf 120960977617098) (lf 3490065)) (node (lf 32437673615379) (lf 1135011022027194524) (lf 194620672491619) (lf 3408215)) (node (lf 56628540203047) (lf 981897982156300426) (lf 139104396091627) (lf 3539321)) (node (lf 15906349229) (lf 7718199315) (lf 2040051) (lf 131951999451166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223e3d3821d100d 0x169a448c351062d 0x1e3c3964893911e 0x1a1e3c78686912b) (w 0x1f3a44bc4550f95 0x2266442886b08aa 0x225e43c889710cd 0x1d5a44dc77d0ef5)) (q (w 0x169c44ec77b0efa 0x22863c786a4913f 0x1dec451c77d0e41 0x1874453c4f1114b) (w 0x22ae29486189153 0x1942343c6870e39 0x1a3c33a88ad8f2e 0x1942458c14d115f))) (q (q (w 0x1ddc459c6790f1a 0x22de3c78776916b 0x194438e878f0f19 0x1dda45dc4f11173) (w 0x14a44558513112a 0x21d41e987ae917b 0x1ffc1e9879e917f 0x1b7c38d869a9183)) (q (w 0x187234dc30f02da 0x19cc39948c3916a 0x22aa463c519118b 0x22dc35c48c9916a) (w 0x22de1bb847e8d73 0x1e34465c78f0ea5 0x14a432885a70f1b 0x1a4633b8690919b)))) (q (q (q (w 0x19443cc81070296 0x1b6c3ba874c919f 0x19fa2bdc30f0af6 0x23463ae867f8e4e) (w 0x22aa469c17f0409 0x1d6c346489f913e 0xf4c27848d58d56 0x2366181880691af)) (q (w 0x204c46dc3090fe5 0x24203838291bb 0x2386083814a91bf 0x822449c5291125) (w 0x111427848e3838a 0x239e129800891cb 0x18ca358c7810d61 0x23a632985e305c6))) (q (q (w 0x23ae30f889d0b41 0x52a476c0390ac9 0x7dc32148d591aa 0x57c41e48ef83ea) (w 0x20f4258884891e3 0x15fc2d848f39076 0x1c5c3ba86da91eb 0x1582253c4a7061e)) (q (w 0xbdc41248f78afe 0x1e2438f48f99092 0x19e43c248fb8f0e 0x23fe393872491fb) (w 0x1bda480c75b0de9 0x240e35686f78e4e 0x1c2a35ec6710d79 0x241e38e89058f1e))))) (q (q (q (q (w 0x1b1a366c6750d99 0x242e34489098f12 0x2122366c6cd0e25 0x243e478890d8cae) (w 0x244608b811b0011 0xc5a489c9050f09 0x194248ac4af07b2 0x12fc18b47938f26)) (q (w 0xde441c49178986 0x12e41b884849233 0x2024035884a9237 0x247633986aa9013) (w 0x20f248fc0610011 0xf5418b492189aa 0x1fca492c8391247 0x49c004492789c2))) (q (q (w 0x1b02495c1231253 0x1df4380492d8cea 0x10dc498c68b125f 0x1bf63c786fc9267) (w 0x1fca49ac6bd0d15 0x1d6c3ca4937860a 0x82c355c6510d56 0x1abe33b86ae9273)) (q (w 0x1bca49dc7070416 0xeac21b893d925e 0x250625c8316927f 0x250e40c84451041) (w 0x1e1a4a2c6fd0e39 0x19d434749478f12 0x1a3e25683168ceb 0x1a724a4c6d7061d)))) (q (q (q (w 0xeaa336c16d0cda 0xde4242469d8dde 0x253645c84ee9297 0x224a7c1d90011) (w 0x85a4a8c1250242 0x247c41c495383b6 0x255e183880692ab 0x256641c881300d6)) (q (w 0x159234ec6790d39 0x1a7438e495b83b6 0x23f647e86ee92bb 0x13ba4afc4b10905) (w 0x1e3c377496189aa 0x1c324b2c71d12c7 0x25a637f89678f12 0x194c423496b88e6))) (q (q (w 0x25be32c884692db 0xeac4b8c9010d19 0x20f432d884692e7 0x25de462870292eb) (w 0x25e61d9803900d9 0x1bca4bdc9330299 0xfec42e497d8efa 0x21124c0c87712ff)) (q (w 0x261641d898387f6 0x261e3f9830b100d 0x20ea4c4c5290a2d 0x2554091898b89b2) (w 0x24fc41c498d89be 0x263e27e8868927f 0x16d42d983530a95 0x1fec07887e49323)))))) (q (q (q (q (q (w 0x1c9c3cb47e5905a 0xd441ab85b68f2f 0x265633987589327 0x1f8c438849910b5) (w 0xf6c29e835a932f 0x7d40ff85649333 0x1d063c787409337 0x27c12a499d8eee)) (q (w 0x1d924cfc2d505b2 0x268e36489a18efa 0xbfa3b0c78f0ec1 0xe742c8478f82a6) (w 0x6dc4d2c5b70b66 0xe742a585b6934f 0x26a64c885910622 0x54c3f949a7934e))) (q (q (w 0x26b613582fe9357 0x26be0b78173056d 0x120c24483950701 0xb5a4d9c06b1363) (w 0x6bc11649b5849e 0x26e60338008936f 0x21724ddc13f05fd 0x187a4dec81702fe)) (q (w 0x19c43c549bf8eee 0x1642338c77b0c6a 0x1dee2db85b307ae 0x2706132826b05ad) (w 0x7924e1c9470ef1 0x271616b82dd03ea 0x271e030806712a2 0x1a4c4e4c7810cbd)))) (q (q (q (w 0x71c4e5c16d0002 0x176430e49cd837e 0x27463c48762939f 0x271a4e9c2190b69) (w 0x1e2439749c7849e 0x175c42449d58ec6 0x198432f800093af 0x36406b80088cbf)) (q (w 0x1d564a387548cc3 0x79a4ecc5d70b89 0x1e2435349db83e6 0x277e09f84d093bb) (w 0x20924f0c41d09a1 0x4a424149e3838a 0x279e133825493cb 0xc5a4f4c17f050d))) (q (q (w 0x5fc10649eb87b6 0x19de33b86ce93db 0x2172367c5d70c69 0x27be327880913da) (w 0x1afa4f8c17f0a31 0xf42b346738ce6 0x15a42b1403b8076 0xd4c1f649f38376)) (q (w 0x159a4fac5b30b6a 0x158a4fbc0370072 0x232c37749f98afe 0x232e2ea86408ddf) (w 0x19124fdc2f102e9 0x19024fec5d505be 0xddc41c49ff8afe 0x2064301886e9403))))) (q (q (q (q (w 0x281631f85609407 0x281e30085ff0a0d 0x282630386090a0d 0x2502505c2d703c1) (w 0x283623f8941896a 0x17e24f6c64f13d9 0x9a43224a0f8846 0x1d8e4ee87629423)) (q (w 0xbc4509c2f502e9 0x17042b488ca942b 0x28660958482942f 0x1b2c50dc75b0e8d) (w 0x191c13986408d97 0x19ce3398732943b 0x191c32082730bf1 0x287e11f82c48e67))) (q (q (w 0x7142ab86cb058d 0x28863c487428d97 0x100c23f4a238d76 0x289e20f840a944b) (w 0x28a630285050ba5 0x163a515c26904a9 0x13f42ac4a2d8b5a 0x1d943be8744945f)) (q (w 0xb0a3b2c5c10aa6 0x14f42d84a318cee 0x28d60bb85249467 0x14f401281ab0a49) (w 0x27743a141ab9332 0x193c2ac82091333 0x28de09482dc93bb 0x1bea51cc4270c8d)))) (q (q (q (w 0x144a37dc6d70f02 0x1e043744a3b8a4e 0x28f60ad87c28dd3 0xa140618921124e) (w 0x216251fc64f0d76 0x12b448a4a418bae 0x290e1ee84f8922b 0x28f44904a458962)) (q (w 0x29261bb8488948f 0xf742db85270c3d 0x8644318861089a 0x1eac1048601043a) (w 0x193c325880913de 0x1a9c26c84df1242 0x2092404c05b0ef2 0xeca4f7c83b0252))) (q (q (w 0x210c1ee85b70a3a 0x223c4e28377107e 0x5fc41282090432 0x1ac0308809100e) (w 0x30c143815d13de 0x1364490864f148e 0x8fc11a86bb0d4e 0x249c26f8839147e)) (q (w 0x149c2db88428a3b 0x82430f8809843a 0x1f0c3d38807089a 0x56c0ae806b108e) (w 0x192c40989270c06 0x1de435389210c9e 0x28fe035880693df 0x8641048a47924e))))))) (q (q (q (q (q (q (w 0x14744f786a70c9e 0x27be2b586368a3b 0x192c24588f305d2 0x121405089289497) (w 0x282c2b3492988fe 0x5c4051850705fe 0x654244840702de 0x1ac030898d12aa)) (q (w 0x12bc25883170656 0x6c49484b3095a 0x20e41bb89271242 0x282e26c883b09be) (w 0xf641ea868f1251 0xddc50583b300ce 0x137c41c89271242 0xeca347c4d91076))) (q (q (w 0x12b4257831707b2 0x20e449389211252 0x19c26c883b09be 0x282e26f8839124e) (w 0x175c22688bd1085 0x2114423877b09fa 0x101c301816f034e 0x1ac4aa8199032a)) (q (w 0xc6434788410c96 0x12c426a88f30912 0x1f0c195883f069e 0x12b4257831702b6) (w 0x282c00d892b090a 0x137c41c84d91076 0x5d200dc9271242 0x1dee320864704e6)))) (q (q (q (w 0x2092505c2a1108d 0x18cc0e282df133e 0x192c2eb856b0aae 0x283c3204a4d908a) (w 0x2934479884909f2 0x19e433787850e86 0x223c10586a50d4e 0x7942db88430b1e)) (q (w 0x5bc0b881a7108e 0x64c28f86050c02 0x24840bb864f0332 0xd74347884109aa) (w 0x136441d837106f2 0x249c02d806700d6 0x137c41c83af148e 0x87442141998036))) (q (q (w 0x6b40e285b713ba 0x65441284fd034e 0x18244e38845107e 0x1a3c42081990c0e) (w 0xebc523806b06ba 0x1e9c00d806712aa 0x249c26f883900b6 0x6662b585a48037)) (q (w 0x1cc2347c16f05fd 0xf64492477d8efa 0x12bc18b49259072 0x2936257847e93bb) (w 0xc5a527c2e90fb9 0x19c4aa4a518842 0xe5424149559072 0x295603587f294a7))))) (q (q (q (q (w 0x152a52bc1730465 0x29662d885b50366 0xc5a52dc1f905f9 0x297e20d8a5d88c2) (w 0x824421856913a5 0x1e143538a4b0c6e 0x1b1436386790cde 0x714245864f0c96)) (q (w 0x204a362c8f305d2 0x28a414a8845047e 0x29405b827504da 0xba436282c3046a) (w 0x210400d864f038a 0x211a13ac7dd11e6 0xa8441f86c58c02 0xebc353851d13da))) (q (q (w 0x6ac42149d3948e 0x155c27e856b107e 0x274c33787430ab2 0x19c02d83b106ba) (w 0x16820d5c7c3124e 0x223c2b586370eaa 0x16d41ad88430a4e 0x5bc0fc81ff004a)) (q (w 0x6ec16c82df05fe 0x204c42285090356 0x271c4e288e70496 0x192c0ad8275104a) (w 0xddc42083af0072 0x23cc23d84b30916 0xc5c25884e508da 0x16c0358a47095a)))) (q (q (q (w 0x11e4493895500ce 0xe8c1d8898b06e2 0x1e2428e41ab89e6 0xa542ac82970e86) (w 0x149441f860b09fa 0x2114284831706ae 0x237c051840514be 0xe41ae801b0906)) (q (w 0x19c1bb88410762 0x249c0a783a312aa 0x6ac4c5837109f2 0x28c2414275875e) (w 0x6ec0e2882505ba 0x291c4aa814f04ea 0xddc42081ab124e 0x6ae49083a31316))) (q (q (w 0x209213ac16f0571 0x147611a823f05ba 0x6ae0d584df1071 0xecc492840512a9) (w 0x249c26f847f1072 0xeca3a1c9210356 0x1d0c4c54755924a 0x20ec25687548e87)) (q (w 0x248426f84d91072 0x27723a1c1ab0e86 0x8644044755895a 0x1a94396820b0a2e) (w 0xb5c41246a58c9e 0x210a396c2df05d2 0x15842d888410ad6 0x113430e48098ad2)))))) (q (q (q (q (q (w 0x211c14b88df8bae 0x5fc4098603052a 0x19e433786a50ef2 0x202431b87850f0e) (w 0xcac41f85070e5a 0x28c18b8845069e 0x12bc3ee87c3080e 0x55c0ad8489095a)) (q (w 0x263426c883b11e6 0x16c4aa88070f4e 0xc6400d864b00d6 0x20e400c848b09ca) (w 0x249c3a181ab09be 0x20ec00c89288037 0x6ac00d892709b2 0x137c4aa401b8e86))) (q (q (w 0x11fc24280a1124e 0x8ba0d5c98b0356 0x6aa117c23102de 0x6e490801b09ea) (w 0x6ae41f84fd1081 0xa1a118ca170aa5 0x6a325c5170ce6 0x155a00dc92702a2)) (q (w 0x7fc2c7466f9436 0x248a339c6410c8a 0xf741d946a587b2 0x19e43c286368e5b) (w 0x44e486d68cf3 0x7c00e86d7861e 0x39c07480ab0152 0x18f413985fc8153)))) (q (q (q (w 0x17f61f383168157 0x19023a1c25105b9 0x106c23f48098846 0x249e393875c9247) (w 0x1912494c3770765 0x294c244498b8962 0x138405f8148931b 0x274e3c486889393)) (q (w 0x13b24f6c5d71185 0x259c3c848b99172 0x28a63288471142f 0x291e26986570922) (w 0x292e1af83670dad 0x120c23f803d0701 0xa1449a814c94a7 0x29861cf859094bf))) (q (q (w 0x171a531c12905ad 0x1c2a160c5590582 0x186233cc4710cf2 0x154a385c5270baa) (w 0x14ec2db4a658ad6 0x10dc4a284f094cf 0x41c182814894d3 0x1c364e9870c94d7)) (q (w 0x274e083847514d6 0x29b61fe83f30dad 0x29be231845d062d 0x2972538c5270b6d) (w 0xf8c2fe4a5d88b6 0xd9407984748bfb 0x16c40fe8a6094e7 0x1d6c3884a758b6e))))) (q (q (q (q (w 0x1d1e2ac84710e8e 0x9a6134827305a9 0x187a343c68709e1 0x229e2948455114e) (w 0x11cc53bc90709d9 0x1704393876894f3 0x16142b04a7b8e26 0x1c9253fc37314fb)) (q (w 0x24b43824725924e 0x522496c285124f 0x24d414248af915e 0x1c0445184ec926b) (w 0x10d4498814c8e03 0x2a0624988b89147 0x33c499c9330291 0xef42784a838612))) (q (q (w 0x2a1e22a84ec950b 0x22ba544c5010a25 0x1e5c3824a8b820e 0x1c7c27647978ca2) (w 0x1942546c7870f12 0x128445c4a8f8f22 0x2a4e0fb81e09523 0x1e4254ac4911171)) (q (w 0x1e1e32887870f12 0x1b8418747918c62 0x1e563ca86508dc3 0x7dc2b34a978eb6) (w 0x1c9c3824a998b26 0xb2433b87988e0b 0x56c4c34a9b8ca2 0x1b0e36a86c2953b)))) (q (q (q (w 0x2a7e32882850f32 0xeca550c0c30542 0x641d94aa3876a 0x2a9e17482c4954b) (w 0x13ba554c3dd1549 0x2a941994aab8786 0xf4c2774aad8766 0x1d6c39184f0955f)) (q (w 0x522391c59f0eb2 0x1e343284759819e 0x1e3629485128eb7 0x2ac6390892f0869) (w 0x11c236dc6db061d 0x1e245474a7794ee 0x1e2616386c78d8e 0x2a52559c5eb0c81))) (q (q (w 0xdcc5564a9589a6 0x2ade18b86a5156b 0x11d2526c3751499 0x1b7c1874ab9820e) (w 0x2aee0ad846a8dbf 0x18620f7c1ef0af5 0x68429c457b914a 0x13ba55ec5130a32)) (q (w 0x292a55fc3a912ca 0xc3a1f9c3fd07e6 0x257427843fd8df6 0x1c4e39387128df7) (w 0x1bd2393c12d0911 0x33c14246f5952e 0x1b1e36382c492bb 0x158c2b0803f06fd)))))))) (q (q (q (q (q (q (q (w 0x1cc64be8730952f 0x25f62f684bf0c81 0x2532560c35d0ac1 0x285c2394ac38916) (w 0x245c3204a178ca2 0x2b1e19083a6958b 0x52a564c53b0b61 0x109c055497392e6)) (q (w 0x22ae32c88aa8157 0x235a535c4dd14d5 0x196445e48d78cba 0x1d661848758917b) (w 0x297a565c4d511c9 0x13545344a5f8612 0x29e62698a7894d3 0x229a4b9c4e312e5))) (q (q (w 0x6c49f48a78cb6 0x19a63348000927f 0x2335c66b0001 0x199400046638cc6) (w 0x633380008ccb 0x5b2333c69302d9 0x1a5c0b646938d2a 0x5b634c816c8d2b)) (q (w 0xc3a186c6d10619 0x1b7418746978db2 0xd263738348861f 0x1a02328c7990ca1) (w 0x1b5434146818daa 0x1a663c087288d07 0x1a7a368c7810dc5 0x1e0c331469f8f06)))) (q (q (q (w 0x1a4e3c186928cc7 0x199234bc7830d2d 0x1dd434a46658eea 0x1b563ba86da8d2b) (w 0x236cc7510e75 0x1d440b640018ea2 0xc3e3a8830e82db 0x19a236dc71b0e31)) (q (w 0x1c6c36f46698e36 0x19f6369867c8dbb 0x19aa35bc6d30d6d 0xe74516466b8da6) (w 0x1b7e27087588da7 0x2b2a371c4dd13a5 0x196444946e78cb6 0x1c6e32b8a948e33))) (q (q (w 0x144a394c06b138d 0x3dc525473b92ee 0x1e5448083ac8ea3 0x1dd61b28ac68eb3) (w 0x2a9a3c0c9670de1 0xd94514478381fa 0x224e1cf85b48f33 0x14c629785310d35)) (q (w 0x25de00380a11389 0x2ab24e3c75b0b49 0x24f41d649d386e2 0x28b607986de9453) (w 0x52a54ac58914b1 0x11da553c3ad12e2 0xe41c14ac792d2 0x1642566c3b31597))))) (q (q (q (q (w 0x2b3e2d885b703fa 0x53406680c70cd5 0x2b4e3ad859e95a3 0xea256ac49914e5) (w 0xdc0f246f58dea 0x2b6607989c895af 0x271a56dc53b14e9 0x7e411649c78ad6)) (q (w 0x16c42da86470a7e 0xfc42414add8b12 0x2b864d086f295bf 0x1e042384ae38b82) (w 0x1cbe4a3872e95cb 0x10d2489c91308e5 0x11ca573c47312d2 0x1cd2574c7690e26))) (q (q (w 0xc8428984710e26 0x244c31a4aeb86ca 0x18c2576c2e901fa 0x251c23885c10a9e) (w 0x2bbe5658aac8a9f 0x18d43c185bd08e5 0x51e49881468f07 0x1912578c41f0c89)) (q (w 0x7dc2c94af385ee 0x2a6654c856095eb 0x2257bc0c30869 0x19c430e4af9802e) (w 0x2bee36e873c8ce3 0x2bf622680bf1145 0x170257fc66b0e7d 0x24f42194b0193a2)))) (q (q (q (w 0x2c162bf8a969607 0x15e4583c6dd0e9d 0x286c3814b0983e2 0xc8427e84330aa6) (w 0x2992585c3fb06ca 0x175c27e88ab133a 0x2c360948484933b 0x11f401a8aa50011)) (q (w 0x2c4601380ec961f 0x1a6a576c49915d9 0x19ca589c5770aea 0x17c43204b158be2) (w 0xfc41ae847e962f 0x2a661bb8a989633 0x1e0e24c80fd0f05 0x191a58dc3210a25))) (q (q (w 0x26843874b1d84e6 0x29ee53d8470963f 0x1582590c5270b61 0xc8c36b4b23872a) (w 0x2c9e0d28536964b 0x132626484cb062d 0x10844044b298c8e 0x18c2595c7331013)) (q (w 0x1d342bc4b2d8ad6 0xd3c1a585b08af3 0x16d41a985b28e9b 0x2cc62818560965f) (w 0x186430f82610bcd 0x15fc2c48a529667 0xe341c483a6966b 0x10dc0458400966f)))))) (q (q (q (q (q (w 0xe5c1c044018866 0x1864593861c9673 0x2cee13d8244964f 0x158259ec3c31175) (w 0x7ba59fc58106ea 0x14a42cf85a70722 0xe441c4855283df 0x2d0e336873e9683)) (q (w 0x2cb2546ca8d0c69 0xdf42424b2d8bae 0xbd40f24b45825a 0x2ac42764b4785ba) (w 0x2c8659085129563 0x2a5a5a4c3b50b61 0x2cc62818b31072a 0xb745a5c9e705b1))) (q (q (w 0xd441ab88f4969b 0x1b0c11a8284969f 0x2d4e08d82d896a3 0x2842054b5583be) (w 0xdd45268b57890a 0x10ca526c315095e 0x28c4bb4b598642 0x2b3a5adc40b12ef)) (q (w 0x12125aec3110a7a 0x16243994b5f86ba 0x2d8e1c0848496c3 0x294c20580070142) (w 0x2a5c29e850696cb 0xc5a5b3c57f11ea 0x2bd225dc4bb096e 0x2bd62b08567073e)))) (q (q (q (w 0x73634a86a10399 0x8c2350c5890c81 0x120c24283f106ba 0x2da62c085608463) (w 0xc5a5b5c541062d 0x224222fc46708be 0x16c2448c4210736 0x6bc0ba4b6d8b02)) (q (w 0x2d5e5ab847e96df 0x2dc603d80e10299 0x191a53ec37514f9 0x19125b9c58705ea) (w 0xeaa5bac5f305e2 0x26842e04b778642 0x9cc2fd4b798f26 0x2dee17d864684e7))) (q (q (w 0x23d25bec1f30459 0x241c23a4b7f8bfa 0xed42db490789da 0x2d661fd8b589703) (w 0x2d625b6c5fd16d9 0x7fc32247978f2e 0xe7c1cb847e9707 0x2e1e47f8748970b)) (q (w 0xb625c4c39b062d 0x162c3214b8b8252 0xc5c2c48ab2971b 0x1e0a5c7c4031282) (w 0xc545ab478385d2 0x2ab25c8ca9915ea 0x2d5a5c9c3b3069a 0x1440044b9586e2))))) (q (q (q (q (w 0x1ba41b64b9780ae 0x9742f4436d9292 0x22da374c5c10b8e 0x2bda5ccc427083e) (w 0x2c5418b4af7888e 0x250458b8316962b 0x2e461bb8b90962f 0x12125cdc5d50c59)) (q (w 0x8e42e14b9d8976 0x441944b9f8bbe 0x1cca194c4350866 0x159a5d0c3170b0a) (w 0xeca5d1c37b006e 0xdcc5b44ba58656 0x12140508b0e96d3 0x13b2587c377116e))) (q (q (w 0xc4c26648a5914a 0x2ea6067814c974f 0x179636e87710bc9 0x1792528c39514a1) (w 0xeca131c263082e 0x98c31845e5869e 0x4ac24442638c6e 0xe5c2d84637880e)) (q (w 0x27ae1eb89ea9757 0xc5c1ed8541159d 0x2ad61888ab4975b 0x2d3c5d7c809062d) (w 0xc542344bb18afe 0x33c53544698622 0x2ed65d58ace9767 0x120a5dbc25305b9)))) (q (q (q (w 0x1acc12242cd859a 0x2ee636e87708d67 0x15625ddc4050905 0x43c05241c98392) (w 0x15ee2bd84f0977b 0x2d825dfc7050ed1 0x69c0c94b61862a 0x2f0618a858e8327)) (q (w 0xf4c46b87250b4d 0x2f0e1fd84348e4b 0x169a5e2c3fb0865 0x239c16b4bc78a52) (w 0x2fc1fd88a29793 0x11c44b484389147 0x1b3636682c69797 0x2d5a5cac4af1729))) (q (q (w 0x2e825e6ca5d095e 0x2d3c5664ba1922e 0x1b825e7c311069a 0x97435bc2450d6e) (w 0x22d645a861e97a3 0x2f4e1b28ae50ee9 0x1d225eac5a90c81 0x2c0437f4bd78dee)) (q (w 0xc5c1cf85b09603 0x2f6e314864097b3 0x294a5eec5890b62 0x102a5efc3170836) (w 0x19a43b84be18146 0x2f8e2508a8c8ee3 0x91244fc529113d 0x17042e183f904f2))))))) (q (q (q (q (q (q (w 0x199c39586b109fe 0x2f8a122cb130cda 0x175c33842798c9a 0x178458943f98c9a) (w 0xe6402545e38bc6 0x14d429982448733 0x22ac17682eb05d2 0x2cb4318861d0c32)) (q (w 0x1d8432685d70c6a 0x226c38f89470e3a 0xa9430f42458e42 0x11ca175c64d0a6a) (w 0x76416c42ed81fa 0x22cc38e88d68a67 0x81e0bb82068a6b 0xb72338c1db05b9))) (q (q (w 0x40c33546b183be 0x414334472b81fe 0x130418b4b138202 0xe3c2be44c1898a) (w 0x2f8e0948488898b 0x2f9616c826705b9 0x17025f3c4bf0c8d 0x84c0c94be98bae)) (q (w 0x124c53c4193802e 0x147e28f821694f3 0x25aa5f5c1db05b1 0x27724b5cbc507f6) (w 0x28423f49dd8842 0x79c10b4bed890a 0x25ee05f897a97df 0x2db622d8b6d14b9)))) (q (q (q (w 0x2fc6210841b0905 0x2fce28285d30c15 0x29da4dfc6fd137d 0x28a45ac4bf58926) (w 0x2b1c5ac4a298642 0x25a42194ac787f6 0xe5c1bf496988ee 0x2cca5fbc5670ac6)) (q (w 0x89c4c94b339772 0x2fe612982d69773 0x2fee0fc81fd0c8d 0xb520d6c1ad032d) (w 0x16d25fec2d9013e 0x13740a54bff83f2 0x281c2b14c0181e6 0x172c20f85f89807))) (q (q (w 0x2c864628b20980b 0x11a603c9410905 0x27542e04c0983f6 0x30360df866c9817) (w 0x303e0b782211321 0xfb2608c6af0411 0x99c17f4c138726 0x2260bc1f9182b)) (q (w 0x10745c4409b8136 0x18ca5c4c489090a 0x7645a64c198ae6 0x30760bf820a9837) (w 0x2a4e2b38a930ac1 0x15624ccc9990aad 0xddc2b34c1f9436 0x6040bd89ca9843))))) (q (q (q (q (w 0x308e11f85c482f7 0x1712612c5270a29 0x1abc1024c2793a2 0x30ae11f82829853) (w 0x164a139c63d04e5 0x6c40764c2d83fe 0x30c62eb861a985f 0x1212619c5d70c61)) (q (w 0xb5a61ac115097a 0x10742424b47968e 0xde461bc7270816 0x270e4e186329873) (w 0x301a61dc41d0815 0x2bc618984b515e2 0xb0a538c3b514e1 0x8de180823705c6))) (q (q (w 0x714171c4fd0aa9 0x30fe1a78332987b 0x272a620c34d0665 0x16c2020c0410086) (w 0xe5c2b340438a82 0xf1c4b94c438ac6 0x311e1e385a6988b 0x204a355c6ab0419)) (q (w 0xf0c391495792ae 0x5fc49c47238cba 0x312638d883a9273 0x312e4438a910fd1) (w 0x158a626c0cf0869 0x33c52f4c4f8b06 0x31461e183a894bf 0x20e2629c3210759)))) (q (q (q (w 0x30b416c4c558786 0x1942616cc430ac6 0xc8434e4a319462 0x72c33486a298af) (w 0x316e5fe800898b3 0xb6410b8017006a 0x2be262fc1d118bb 0xb6257cc217006a)) (q (w 0x109c2fc4c61824a 0x31963238c638c86 0x85a633c28b05a9 0x270c30d428d851a) (w 0x7440ba49c38c9a 0xa9c1558c6718d3 0x24dc412898711ba 0x15ac29489c298d7))) (q (q (w 0x31ac0fc828c9387 0xaac4128c6902ea 0x24dc4c388dd054e 0x31ae0328008851b) (w 0x175c4e189911085 0xb7c41f8607108a 0x5d40ff81f9108e 0x270e13582970556)) (q (w 0xa344e189af0f1d 0x85a3c7c26b0c5e 0x7d40fc8065032e 0xabc159895702ea) (w 0x1e3e146826b0f1e 0x26be02f806518b5 0x12842778c570e39 0x20f41e281530fba)))))) (q (q (q (q (q (w 0x1644ac87a702b6 0x255c146864f0c9a 0x17c63549c3907e 0xfe2636c95718b7) (w 0x20f417484a1088a 0x54c0ad8c6f8fba 0x26d44128607108a 0x211c146878f052e)) (q (w 0x2bb24dac9c3055e 0x181c42283fb0bae 0x48c41287dd1076 0x19344da8121021e) (w 0xabc423828d0c9e 0x316c40349b59386 0x31ce412830318e3 0xfec24c8ae90b81))) (q (q (w 0x4a4089883b0fba 0x2ba632780ef18e6 0x54c0ad8c6f1049 0x175c27e8ae905ae) (w 0x20f2574c607108a 0xa2c5744c6f82b6 0x270c1578847136a 0x1e3c41f828d052e)) (q (w 0x2296452861c8f1f 0x1643d383c5157d 0x193c32682af12ae 0x28c24449b5851a) (w 0xf141b28abe9387 0x256255fc64f0c9a 0x18144224ae98c12 0x31d646c882498e7)))) (q (q (q (w 0xb7416b81d11359 0x102a4d6cc5b0146 0x26b44ab89770c0e 0xa342448485083a) (w 0x31de3048812935b 0x26b44124c798602 0xea441d835d18f2 0x1c744b1814f157e)) (q (w 0x128457483c509de 0x56c3ee87a7107a 0x193c326815302b2 0x1e3c2a6862f051a) (w 0x158c0ff82d48f1f 0x5d40eb8a090516 0xc0c15382ab104a 0x21044d6c80712ae))) (q (q (w 0x12846374ae98f1e 0x31f60a987dc98f7 0x181463fc321107d 0x15a44ad88249903) (w 0x175c367863105d2 0xeac1ae8c81108a 0x1c7c4b189470752 0x31ec1e284ef0e3a)) (q (w 0x54c0ad87dd107a 0x1e3c420864f0c9a 0x1643d3806b1072 0x26d2641cae9051a) (w 0x266c3ee835d18f6 0x56c5fe883d05e6 0x5d418081d3104a 0xabc15882b31026))))) (q (q (q (q (w 0x316c41c8c83108e 0x2104574828d00d6 0xa9c409478f8f1e 0x26d641281750602) (w 0x26d2574c2d51049 0x2bb24dac1db03a6 0x9ac16a4aed87f6 0x320e504856298f7)) (q (w 0xaac0ba89b50b0e 0x26d63c78849054e 0x32160d781a9042d 0x2ff413582f502ea) (w 0x204c180882503b6 0x21241468c5b136a 0x318c5b949b58f1e 0x26b2631c2f50b0e))) (q (q (w 0x181c2fc49ad936a 0xabc3238643084e 0x5d43c7884905ea 0x319a4dac2a70556) (w 0x212417a89b503ee 0xa9c15581750f1e 0xaae44a8514854f 0x20f41e284450df5)) (q (w 0x182441f832102b6 0x1ac02c88390f4e 0x211c146864f0c9a 0x20941818807055e) (w 0x2afc4ac42a7854e 0xc0e17a899e855f 0x1e9c41e8493055d 0x54c0ac815b0fba)))) (q (q (q (w 0xa9c4d68841051a 0x94c62d42af9076 0x101c07580a4912b 0x255c44a8c5b01a6) (w 0x209414682af0252 0x34e15388130602 0xc641908525107d 0x13c438e89630756)) (q (w 0x211c41e83c5088a 0x6dc0d4815b0f4e 0x5d402c89590566 0x193c326826b05ea) (w 0xa344ab878f1092 0xa9c4098301104a 0x3ae4d680d30a12 0x99412a80a31365))) (q (q (w 0x3ac16c82d703b2 0x2094157812901a6 0xa9c4ab88130602 0x17e2069c9ad051a) (w 0x2e0c32040eb9472 0xa9e58183aa851b 0x158a157c58b181d 0x1bea3c7c1d30b0e)) (q (w 0x99463d46fb878a 0x3ae07585f6912b 0x17de1e283d310a5 0x26b624884930fdd) (w 0x1eea4d9c64d14f1 0x1f1a3ddc7ed08aa 0x16da4dac86308aa 0x193437d4a398bfa))))))))) (q (q (q (q (q (q (q (q (w 0xf4c45346fb8c9e 0x2c0e180881294f3 0x15fc2d94b83904a 0x1940d4819698cf) (w 0x85416e41a9842e 0x2e1e5c3855898f7 0x2b963278ae50759 0x26b43f084a110c9)) (q (w 0x29065208854935b 0x1ed63dc85d70f69 0x2b9a643c25505b9 0x17ac3214ae78c9e) (w 0x322e19088149913 0xd22380c7011785 0x7c29783ab12c6 0xfe21a4c64f0782))) (q (q (w 0x163a1fcc2a1089a 0x92c1694c8d873e 0x32460ed8bf6991f 0x2fca649c1db0acd) (w 0xc4c2674bf38c0a 0x26b44cb44cf8622 0x190c6468644932f 0x269264ac26f191b)) (q (w 0x5d264bc21703b6 0x326e1128c998442 0xe6c48b89410999 0x313a266c4270992) (w 0x4742424c9d83a6 0x340104c9f86fa 0xc541f6400d868e 0x321401b81e68043)))) (q (q (q (w 0x14a42d04ca182de 0x10cc49e83a68b43 0x9640448b3a9947 0x15fc58e89fe8113) (w 0x190c266864684b3 0x2c7629d85b2899b 0x1bd626d83650de9 0x2cee2f982f10c85)) (q (w 0x190a652c5fd09f1 0x17cc3204ca78afe 0x32ae1f483169953 0x144a656c11f0905) (w 0x302c2894caf8e62 0x19542b58ad29817 0x32c60e2855495a7 0x82a659c4910fed))) (q (q (w 0x122c3234cb59206 0x2436486883c996f 0x231e27e88c70f29 0x1efa65cc3fb1795) (w 0x211a65dc821089a 0xbb265ec7c3089a 0x180c4094cbf87f6 0xc061808cbd1983)) (q (w 0x330e035805907dd 0x3316222844d0f91 0x33143e9844710dd 0x144c4ea85c6998f) (w 0xc4c18a83ee93ab 0x1cbe39785149993 0x1f3643484470f99 0x332e3e8844710d9))))) (q (q (q (q (w 0x211a666c037042d 0x20f4667c603088a 0xc040ad82bb1706 0x7744764301926e) (w 0x2f0c5df85c699a3 0x150c4d24bbf87f6 0x31ee1278c7a99a7 0x29a266ac24b05ad)) (q (w 0x76404d4a698642 0x1b4a66bc2d705b2 0x109c13946d383fa 0xce019839884e7) (w 0x321ccc95911b9 0x137455c400d833e 0x66632a8198833f 0x1b3a4acc3db0085))) (q (q (w 0x19544f746cf8ca6 0x2ae62708c4c93df 0x29ca5e1c4d91785 0x136c3ba4a7389b6) (w 0x3136271814a8eeb 0x238256ac4db15a9 0x136c5ac48e189ba 0x2f3e1a88bce96b3)) (q (w 0x1c8a5d4c4e11751 0x1974555472389ae 0x318e0b98c629557 0x334a3cbc4db0f2d) (w 0x19644644cd382de 0x27b632989ec9193 0x2bf24e9c31113a5 0x136c5634afd89c2)))) (q (q (q (w 0x25a626c8968958f 0x228a5e5c4d91795 0x13844bd48a389ba 0x328e26f8ca292f7) (w 0xd222bdc65b0af5 0x1384568431d863a 0x2b4622d8bcc8693 0x2372575c4df15d5)) (q (w 0x135457b4bcd98da 0xc1618288e095ef 0x2ea2470c4d91789 0x135c6284ba98612) (w 0x2aae26b8aaa978b 0x306a596c6591659 0x136c3cc4c1b800e 0x2d9e1888b668f33))) (q (q (w 0x28a24b5c4d912d5 0x137c5e94a2989be 0x314626c8cb897a7 0x2c2a18ec4570639) (w 0x137c62b4b0b89be 0x7be32c81ee98af 0xeaa2c7c1f70b1d 0x31b626a8321078a)) (q (w 0x4be0018005025d 0x26ca65cc2271471 0x122c24149b387f6 0x336e27e851499b3) (w 0x337642c83c50f71 0x337e3ce83c50fbd 0x152a670c1f703cd 0x33346704ce38c06)))))) (q (q (q (q (q (w 0x2c2c4224ce1842e 0x339658183010c0e 0x339441d88f30909 0x18bc4208381029e) (w 0x339649b84e51072 0xaec63a805f126d 0x1ac2b4858919ca 0x33840c7883f126e)) (q (w 0x31d458183b50b6a 0x1643d34ce58576 0x20f4674c3c519cf 0x24dc035883919ca) (w 0x338a672c2bb18ea 0xaec63a8185031e 0x1cbc3674ce39606 0x1f7442282e909fa))) (q (q (w 0x211c0ab848b0c0e 0xc4c1ab8541194a 0x1e9c1e2883d19c6 0x5dc0c7883f00b2) (w 0x149c0358ce11072 0xed458185b70b6a 0x210415d8c75126e 0x20e2670cce51092)) (q (w 0x129a671c06b19d2 0x18cc31883f505d2 0x1bf44a3843316b2 0xc8430c87770ef2) (w 0xf0441f88450bae 0x1e9c30486070776 0xc04327864d00b2 0x1ac41c85691606)))) (q (q (q (w 0x16d42bf8849126e 0x338415d8c75076a 0x338619085168ef3 0x31d449b8ce30ef1) (w 0x180c42385270576 0x1dda3bccb031702 0xc842eb86190d3a 0x1824303883f108a)) (q (w 0x20e44248603108e 0x16d4293806b0afe 0xc04327864d0b6e 0x31d449b87791606) (w 0x2bc5de469d8576 0x16451c8168815f 0x2bc05280ad0162 0x2bb441d40b181ae))) (q (q (w 0x2bc3ee80b10246 0x16a42bf88490bae 0x614148899102ea 0x24dc06b864f0c9a) (w 0x282464e86090d3a 0x181c42282bb18ea 0x2be5818603108e 0x120c2ae84f513e9)) (q (w 0x20ec59f81230912 0xeac379892f16b2 0x1ac02c88390642 0xc0432780af042e) (w 0xaec63a89370ef2 0x182441f8a090d3a 0x2be5818607108a 0x1ac41c8321054d))))) (q (q (q (q (w 0x20fc05780b187e2 0x1de4180864f0c12 0x2c0c49b82bb18ea 0xc0432780b0815f) (w 0x20fc49b82bb18ea 0x28a2058cb030c12 0x26c441d82a786ca 0x1a76420806b1072)) (q (w 0x20ec03582a71071 0x2114058869d0246 0xc043048607107e 0x1c15d8c750ef2) (w 0x2bc4208b03126e 0xaec49b8c7518b6 0x2164190887a815f 0x5c430481948163))) (q (q (w 0x9e63278278854f 0x1f7234ec6fb0f4d 0x5743d3477982ae 0x2c0a576c83d078e) (w 0x1ac41c4b818c06 0x37c0208076977b 0x187c17580c104c2 0x226c3ee87c30c32)) (q (w 0x1bcc0ab815b0d02 0xeac49f883d0df2 0x20fc29483210df6 0xf1c180864f0c9a) (w 0xaec63a806b1072 0x20c3d38c79126e 0x31d44238c5b00b2 0x2bc15d89371086)))) (q (q (q (w 0x26fc21b40419702 0x193c32683210a52 0xf0c3268a68815f 0x21ec294888c81bf) (w 0x10741f784f885d7 0x7821f7c313062a 0x26fe2b18561007e 0x24da483c493120d)) (q (w 0x29a61e988d919ce 0x21325c0c603108d 0x25a23d6c7ad078e 0xf1c5de496987f6) (w 0x236441e815d0f4e 0x1b3a534c93714d2 0x310c2c94ce385d2 0x14a444445938ac6))) (q (q (w 0x13c441e488990ee 0x169c3ae88ff02ba 0x20fc42382330a52 0x193c326817102e6) (w 0x165402082190602 0x180c304893714d2 0x32fc4794ce59606 0xbf43224cbf8916)) (q (w 0x1f7465f8bfb19cf 0x20f42eb81571092 0x23fc44d84f11156 0x1d4c3ae8757120a) (w 0x211442385290b4e 0xaec327864d107e 0x29a402082190602 0x180c3038609126e))))))) (q (q (q (q (q (q (w 0x211a3aecce51606 0xc04326883f113e 0x182453480410432 0x1d742ea8b030c06) (w 0x21b45e1885a8ebb 0x227e1b2847690db 0x241a534c3650ab1 0x2122483c64f0c9a)) (q (w 0x122c24c884104b2 0xc044b4896b06ca 0x210c112822102ea 0x25a602088d90eba) (w 0x25a2672c6071089 0x43c41d87dd0642 0x19124b4c0ef0246 0x18742eb8849197e))) (q (q (w 0x55c4b387770fba 0x10cc41e86ff0dfa 0x25a405283f10df6 0x181c1908847108a) (w 0x9ac137826d0552 0x92441c8295052e 0x316c035821301ae 0x2c0c180864f0c9a)) (q (w 0x89c3d38c79107e 0x210c112822102ea 0x24dc02088d90eba 0x84e04c81308083) (w 0xb5a124c3f10149 0xebc2b0426d822e 0x1a6a3aec5b50603 0x81c14a42a5854a)))) (q (q (q (w 0x23662c58646840f 0x2e3249bc3fb0b81 0x18ca4b4c58b01d6 0x19342b584fd0e5e) (w 0x12602482008e5f 0x158a468c8d100f5 0x91c0ba4b0383b6 0x221c2eb888298f3)) (q (w 0x33ae293862c99d3 0x1792676c5d71041 0x2e4a1a9c54906a6 0x14a430d45e589ee) (w 0x4ac4e182d699df 0x33c60ed8c5c9387 0x2abe327864d155d 0xb7463c82f305b1))) (q (q (w 0xbbc12382d299e7 0x33de12284ec99eb 0x2267cc09905b9 0x5cc64a4cfb806a) (w 0x193c3268a86992b 0x33f62268bc2950f 0x32346328bc10bf1 0x323608d8cf49783)) (q (w 0x193c24c89130d9d 0x14a4397464f87f6 0x7f42b1472f8bae 0x8743cf49138b26) (w 0x666377819899eb 0x3362377c35d0911 0x1e1c3674cd987e2 0x23ec36747878ca6))))) (q (q (q (q (w 0x4ac57c48fb89da 0x340619087f499ff 0x9ce13984f30c59 0xb5a681c23f0509) (w 0x7445fe4d0585e2 0x213c0bf88149a0f 0x1f8607887e09a13 0x1040e2899911c5)) (q (w 0x170c3b182049333 0x1b2e02086ca8ec7 0x342e426836510b5 0x190a3f0c1070fc1) (w 0x288c141462b8c56 0xc1c27e817f1962 0x104c57d4a23847e 0xcf40d185390716))) (q (q (w 0x14642ac85c70b86 0x71451182050a2a 0x286c462891d09fa 0xa0c35d89d10d7e) (w 0xcf6183817f047e 0x13aa1c5cb1f0b8d 0x30c2238bc3128a 0x1efc22388a289d7)) (q (w 0x248452f88171032 0x1260f480488d77 0x25320f4c17f0c95 0x196c45d464b8cb6) (w 0x25160208c2a9243 0x288e06780bf0f7d 0x16da52fcc290ca1 0x138c5534afb87c2)))) (q (q (q (w 0x30a60678286954f 0xa22363c0410d8d 0x17cc4ba423d847a 0xfec6114c2b921a) (w 0x343618587f29847 0xea4190836510e5 0x223c4214d0f8756 0x20740bf88729a23)) (q (w 0x9d2689c20b11c6 0xf1c4e3427582e6 0x1b3423a49c78caa 0x1b7624d86dc8d9b) (w 0x1b8268ac1ff18b9 0x159a68bc49f0936 0x114c5424d1986fa 0x1b7624f86dc950b))) (q (q (w 0x2266ac11719a9 0x286c2aa4d1b822e 0x347e24884ee9a3b 0x2a92690c37717d9) (w 0x1cac0a54d2386ee 0x321444a82b88e57 0x349e02088b29a4b 0x15922bcc6950af1)) (q (w 0x274a34ac58106ea 0xc545ca4d2987aa 0x19541e98d1e972b 0x34ae29f8c669a3f) (w 0xd561ac83550b6d 0x2502539c70d14e5 0x5c0d64d2d965e 0x104e20985e8835b)))))) (q (q (q (q (q (w 0x28e2508c2671421 0x10450f4d2f8a82 0x34c62f58644943f 0x199a363c23f0d8d) (w 0x196467742e585ca 0x264c1cf831699df 0x5e41414d338b6a 0x140428a4d35853e)) (q (w 0x34de24886348a03 0x28c602081c51461 0x13fe333869909fd 0x171a333c5f113d5) (w 0x16d2209c5c30826 0x10846994d398afe 0x34ee1ee85b69a67 0x34f60f981fd0ac9))) (q (q (w 0x16d42db858d16d5 0x2dae1f28caa8b1b 0x714161458d8b1a 0x9bc13586429957) (w 0x34fe27e85c684df 0x28ca5f7cccd17dd 0xfa42db4d4187d2 0x35045944d438a7a)) (q (w 0x2a3c51085589653 0x151418b4d4589fa 0x35261d784f89a8f 0x205a624cc491091) (w 0xbcc0ba48178e36 0x7444d24d4b85de 0x2d4e0ec8b529a9b 0x215a1b6c02f06d9)))) (q (q (q (w 0x13b42778445078a 0x354629f8afa9a9f 0xb5c16e81f505fd 0x33c49a86de9aa7) (w 0x27c619089f0926b 0x1eda6aac8b10fe5 0x353e6a784ed088a 0x355e3f68cdf11c9)) (q (w 0x12844468cdd11c9 0x9a472cd4f1aae 0xf0c3d94d4f86b2 0x2aba2fbc5f70f52) (w 0x21aa122c4a1048a 0xf1442547a98caa 0x2abe27684f10922 0xf842a1822b0b6d))) (q (q (w 0x282e50587c29aaf 0x1ef240bc8171045 0x313a3deca230186 0x2fc0a6482383ae) (w 0x19443488c009ab3 0xaae155871c9ab7 0x10d2540c4451501 0x22e4457870508de)) (q (w 0x15142db4d5d915a 0xfc2ae8b389abf 0x1ee424887aa9673 0x32ce65988049ac3) (w 0x30026b1c0350261 0x32d45bb4a7394e6 0x268c6114cb582fe 0x16245ed4d65943e))))) (q (q (q (q (w 0x359e5978c1297b7 0x2c226b4c6751801 0x18d63188635071e 0x2c260ba8c791a09) (w 0x3542280c6990a01 0x93c1364d518456 0x8ac2a28afa84db 0x1994342810c95f7)) (q (w 0x1a160bf8ce0821b 0x3386247848d0dc1 0x35ae440849110bd 0x121a6b6c8f90fb9) (w 0xfd436b448787e2 0x171c4d182c89adf 0x124c3ee49a38c9a 0x35ce2c48ac89ae3))) (q (q (w 0x4146bac36b08ed 0x35e60f981749aef 0x5fc66d4d7b8366 0x21445ac887299b7) (w 0x33d667a87fe9afb 0x35fe32e8657110d 0x357622380bf1ab9 0x1a1a6c0c2f902e9)) (q (w 0x21d2343cd590786 0x1a1e343897b0642 0x35663e2845510ad 0xf143db84550f35) (w 0x13be27684ef1ab2 0x2dc6348868116e1 0x22326acc1550f4d 0x22e26c1c7d508aa)))) (q (q (q (w 0x21626c2c4e5132e 0x33726c3c7df0942 0x362627884ed0922 0x362427784911b05) (w 0x362e6ae883a9b13 0x18626c6c3771525 0x1e4c44d87910b32 0x1a1e22386868b33)) (q (w 0xe3444d84191665 0x1e4c29488c9079a 0x26fa1e6c9211172 0x2bc45f049bf8afe) (w 0x47c25e8cad05ae 0x21944da8aae97c3 0x26d62778d891ac2 0x220a2fdc4270bf5))) (q (q (w 0x361a441c88713da 0x2abe27684f10786 0x22aa441c8831109 0x1edc45f87b30f6a) (w 0x1ede0ef85668f67 0x2692442c5291169 0x166427448bf8a7e 0x1c72274c8ad11fe)) (q (w 0x16661e184f118ae 0x13a247dc49111f5 0x1f443e385d70922 0x13a63ea87d30f9e) (w 0x1d6e10e875b188d 0x8c23e7c21d0e49 0x1fac3f38c5789fa 0x1f9607787e501e2)))))))) (q (q (q (q (q (q (q (w 0xd743f5c1c5145d 0x1c745578c4a945f 0x12845964aaf9166 0x235646a8208965b) (w 0x278624289e10911 0xc541ba8af516ad 0x35863018c649897 0x337e66e84a119bd)) (q (w 0x2a443ce83d30fd1 0x14d444347e99176 0x1ee63f485358f72 0x34423f4c5d71191) (w 0xbbc66a48878406 0x1ef613b87bc99ab 0xb1a162c0410589 0x10416442c78082))) (q (q (w 0xb0e02082c28593 0x238a186c0410619 0x137c5bb48e38082 0x32561358c9496ef) (w 0x314a26ec4dd1aed 0x135c54244df89be 0x168632c85a089af 0x25a2542c4d31a3d)) (q (w 0x106c1f7496982e6 0x314e0908c7a87df 0x34ba366c0410d99 0xc2449a4c7b8626) (w 0x13862708a82926b 0x2a6a49cc3071271 0x196c4544a838082 0x2a6e0208d129153)))) (q (q (q (w 0x1c920f4c30703d1 0x136468747258cba 0x13ae26a84ea9a1f 0x1e22271c4e31161) (w 0x134c38047898082 0x2f8617b8be08e03 0x32fa3c1c0410f05 0x136c3ac4cbf8036)) (q (w 0x135626a88e48eb3 0x30a2269c4d31ab5 0x10468148e58612 0x135e32d84d69853) (w 0x2572681c3071a69 0x195c69b495d8612 0x32ae0208caa9a23 0x163226cc4d9177d))) (q (q (w 0xc2c271458d8452 0x2efe1838cb489c7 0x233a625cb3f1895 0xf141d444db89b6) (w 0x344e01c8c36996b 0x22aa010c3130041 0x214e429884f1482 0x2d8a3d9c3d30f65)) (q (w 0x26c4205841d062a 0x2d8e29487ce9483 0x10ca68fc56b10d1 0x1c6894d2f9602) (w 0x259c4e8854e9a6b 0x186428685c08a9f 0x1bf43b0889b11c2 0x1e2e1fd87850f16))))) (q (q (q (q (w 0x1fea69bc5270b71 0x2e646644d019a02 0x262c50785f909f2 0x3f43f745f98962) (w 0x99c1538294941f 0x22d44f682ea854f 0x35de1f88cac9ab7 0x164a6c3c3c716ed)) (q (w 0x22744554d8983fe 0x3cc0a3489d8b42 0x363e0c28952828f 0x22226c8c24f0011) (w 0x226c30f82eb0bae 0x235c1e987211152 0x12443d9886085d7 0x22e429a88bb0eee))) (q (q (w 0x111441545359166 0x600086b28f67 0x1ace45a8d5b1111 0x25ea1aac355004d) (w 0x222640287d50162 0x21c2359c6b31105 0x39430c4883888a 0x1a0444d807b0c36)) (q (w 0xf1c623875f0eae 0x1784251863081cb 0x17863dd87e28947 0x15ea3abc2110ac9) (w 0x175c294845507a6 0x20b43e0882b0f4a 0x3c416247bb9066 0x12646714c4785d2)))) (q (q (q (w 0x356e48b864699c7 0x1f860778c070fc1 0x33f23adc5290eb5 0x12c46904147828e) (w 0x1ece3d988349b27 0x33da6cac49310c5 0x26466b4cf78942 0x365e00a8cd781b6)) (q (w 0x20d441b87bb1061 0x20d60c28ccc8f77 0x1ddc3e885291861 0x115444b8d831132) (w 0x2dda359c6b31166 0x2d8c3d347d18786 0x201c44bc83f1086 0x211467b87dc9133))) (q (q (w 0x5545b1c8431092 0x30e2618c9871132 0x14d400485f71222 0x139466389210f72) (w 0x2abc61c89ac8f73 0x26b609281551172 0x331c27486871965 0x1444298d1309ca)) (q (w 0x214e2728cc7006a 0x1fa642487e91089 0x22cc45c877710a5 0x30c43dc8009135a) (w 0xbfa3dcc4e5198e 0xb5c0b8816f02aa 0x48414a81951132 0x214e127898701ae)))))) (q (q (q (q (q (w 0x7945c885f71241 0x4ac16e82d703ea 0x14d600385070a6a 0x65416b81710d1d) (w 0x35c090829502aa 0x362c6594195849e 0x139466388b909d2 0x25dc1bb807289d3)) (q (w 0x13a40958a19090a 0x65400388b90916 0x331c12788530a6a 0x210a039c7b909ca) (w 0x31d40cac83f0fd2 0xa5c61886b289d3 0x139466384e900e6 0xb4e17982d280e7))) (q (q (w 0x13a6039805f0011 0x37c29ac0631071 0x210c359c0bf0d1f 0x1fcc00487c3107e) (w 0x1cc2728cc709d2 0x35c629829489d3 0x1743d347b9849e 0x20e42bd83d30fd3)) (q (w 0x2fc06f85290bae 0x20fc4218849108a 0xbac67440df8f86 0x1642fb88a90f6a) (w 0x13a43dc829700d6 0x139466380df0fe6 0x331c0ca42eb80e6 0x4b400444e989ca)))) (q (q (q (w 0xbae17584e88f6b 0x1fcc67b81550fb5 0x20dc41888330f76 0x1394663804101be) (w 0x331c0ca82eb00e6 0x20e2039c60709ca 0xc64391857b1546 0x267427e88bd06ba)) (q (w 0x37e294856b0bae 0x203c40582451019 0x54c44b87a10fae 0x2102122c98702b2) (w 0x20fc424884501be 0x244c08b8af881bf 0x2d8c06f81db185a 0x1cc42182450a0e))) (q (q (w 0x181c6678195199e 0x37e020882480e7 0x181c2228073032a 0x16c2cc883880e7) (w 0x333c41f89871132 0x9163478008832b 0x2c22175c0b901ae 0x1c02274c2d905ea)) (q (w 0x2e1c543457b8926 0x120c244848b06ba 0x210427e857b1076 0xb743ee81bb03b6) (w 0x335c04c809d05ee 0x2e414982eb01b6 0x1acc3f940db8f86 0x20e2175c83f00be))))) (q (q (q (q (w 0x229c3d383c300ba 0x61414a829714f2 0xb746828c688d1f 0x20ec4d987dc8d67) (w 0x1acc077812b022e 0x24127868f0e03 0x20fc3e180db05d6 0x2e406a824481b7)) (q (w 0x13f41554245907e 0x159c249884109da 0x4b401e87dd1076 0x5dc0c284e90236) (w 0x1c943d342ab83b2 0xaac6668219009e 0xa540c28700809f 0x9140278009049e))) (q (q (w 0x22027c0d3107e 0x91617b8b5304da 0x20fc294804f01b5 0x13e2838845199e) (w 0x13a06dc05902d1 0x209403981950c0e 0x20e2027c8430082 0x30e441d4195967a)) (q (w 0x181c3438d5d1072 0x1e9c004804d0fe6 0x115441f85290f9e 0x20ea136c8070f86) (w 0x4b4155c7dd09a6 0x1fcc13682eb8236 0x1f3c3d38009009a 0x1f0c22a883f0a52)))) (q (q (q (w 0x28145f6426d900e 0x2d1c16b868786ee 0x1fcc6ae883b0256 0x93c2cc883900b6) (w 0x181c283826d000e 0x14a440387cf0f4e 0x9b63e18455107e 0x1a3e3d38ccf0f9d)) (q (w 0x1c0641f852902b2 0x1e9c2cc80511071 0x2441f85290f9e 0x134c343883a8e47) (w 0xbdc2cc87dd1072 0x1c1278b4705ae 0x1fcc30385070e46 0x134e41f88070e02))) (q (q (w 0x2409581170555 0x1c043f984d305d6 0x75458442ab900e 0x333c15542eb89d2) (w 0x9b6027807304da 0x210a155cd9105ad 0x122c4a5426d84da 0x122c55844d39072)) (q (w 0x13a6244848507e2 0x20fc4aa875b0f4d 0x1666003804d100e 0x20943f988cf1075) (w 0x1666136804f0b32 0x333c45c8b3d09a5 0x1a3a269c04f0b32 0x115459e459980b6))))))) (q (q (q (q (q (q (w 0x1c441c81590f86 0x166629488070b32 0xd741bb87eb1081 0x13b41e6848b090a) (w 0x2a3c51088b30e3a 0x233c41d8ccf032a 0x201c31785990fe6 0x13c039883f104a)) (q (w 0x1f720cac4d304da 0x233c24987f3021e 0x2fb4517884089a7 0x20e4269883b116e) (w 0x22e41e68b3d0916 0x2a3c51080a10c5e 0x201c01a8009199e 0x9b40ca883f104a))) (q (q (w 0x1ce4218073009e 0x20e2050c1dd1a31 0x1c7459e88d70fd2 0x1cc0278ccf1166) (w 0x76c12782dc809f 0x6566b8883a80e7 0x12f4241426d9172 0x166617b82aa89a7)) (q (w 0x210441d889f1071 0x211c02788428d0f 0x1e9c6368954809f 0x13b438e804d12c6) (w 0x20ec41f80070926 0xf141b28ca28d1f 0xfec030883918fe 0x19e2380c1550f4e)))) (q (q (q (w 0xb7c47c835d0922 0x158c5aa85670ad2 0x210233cc2bb03be 0x1a3c3ee86790e02) (w 0x211441d83fb088a 0x19e63f986070a0e 0x1f7422280f31365 0x2a043ee468f908a)) (q (w 0x1c8e303868f0e03 0x13b4335831f19c1 0x2f0c06680c711c2 0x1c1441f8845088a) (w 0xc7c36b472591fe 0x2f0c47080cd018e 0x261c39288ac8eb7 0x2fa23d0c1430052))) (q (q (w 0xfec27e88490ed2 0x211442082450e4a 0x181c01487a1107e 0x141c33c872313ee) (w 0x1c7a33cc83b0c0e 0xfec2eb84ed0a9e 0x21144208849088a 0xa9e4e082a68a9f)) (q (w 0x21143ee83fb17e9 0x15fc2b0835d0e47 0x23ec47c47a185fe 0xa9c3d082df108a) (w 0xaac16e81f503ca 0x2412780d7199e 0x141c15d804f130e 0x2124667871a8f43))))) (q (q (q (q (w 0xce42ed86b68f77 0x10cc0418b790b8e 0x21ec00484fd07f6 0x12342478d6b1116) (w 0x1c1445c89210e36 0x1ade3c989a1115a 0x1eea3e7c3fb1a7d 0x19e43d087010b32)) (q (w 0x2124248854e8b33 0xd945de87f28a9f 0x210412287230d1e 0x153e66785990a9e) (w 0x1ada391c0730011 0x91438046b7888a 0x153c15d82770d6e 0x181c33c85990e46))) (q (q (w 0x25543f942459076 0x20fc422872516b2 0x11143828029000e 0x153e12280df115a) (w 0x16665ac875b0fe9 0x153a33cc71b1091 0x2a5418b454f8c0e 0x27fc38588f48e03)) (q (w 0x248444d848b076a 0x20d2385c7931172 0xce45e84725844a 0xfec47085c716f2) (w 0x1e4c4d088ad0e0a 0x13c4246848f0eb7 0x22cc38e827709da 0x20bc27e808318ea)))) (q (q (q (w 0x2427287b3105a 0xdac6a247a19066 0x2524420865f038a 0x2f0c47080110672) (w 0x166426e87f48f67 0x1eee1fd8b591afa 0x223ebc3051001 0x1ece42287b30106)) (q (w 0x2b3418c88e10fad 0x153c3d987a08fd3 0x13c4276848f091a 0x22b438288b30e3a) (w 0x1ece1228c75100e 0xca4085836908ed 0xce44a486d10cbe 0x20c5e188e10022))) (q (q (w 0x2443b898110e6 0x22b438987050f66 0x1234278854f0f42 0x22cc38e84ed091e) (w 0x181c222824518ea 0x1e8622286788a9f 0x26fc4fc81f512d1 0x31d428387a10f67)) (q (w 0x181c027854f048a 0x19e606f86788a9f 0x13f43ad47a1888a 0x24419882f0106) (w 0xe5c52c475b905a 0x1fae56683b30622 0x20fc3cb8bbd0f75 0xed447083190fd6)))))) (q (q (q (q (q (w 0x1c4c246848f108a 0x22b445c88bb0e0a 0x153c22280df009e 0x9143d0454f848a) (w 0x1d76112875c8f43 0x9645b0817506fe 0x1e823ddc57f0ac2 0x11142a780df0e16)) (q (w 0x1c02122c04f048a 0x9122a7c31507ae 0x61410b42458c0e 0x160c60747a1844a) (w 0x916122883a9017 0x20364fc81f5137d 0x203e01f8007186d 0x2462418cb8b0556))) (q (q (w 0x25dc69780090642 0x122c656848507e2 0xb7c13c8a8d0fba 0x210427e89871062) (w 0x14cc1554835908a 0x1d9c0dd8c1e8a67 0x5d41ae85c10f42 0xbcc177848507e2)) (q (w 0x2a343ee848b195a 0x20d429982df04f2 0x20d6422884109fa 0x2de43ee848b1aed) (w 0x20d4429ca911172 0x20fc027884109fa 0xddc0384835908a 0x122c0aa8b45090a)))) (q (q (q (w 0xb7c13c8a8d0fba 0x30da13cc9871062 0x21de039872306fa 0xfc4286c50d0865) (w 0x1ddc3828cad0c32 0x22b442987dd0916 0x9e454888b91166 0x20d442285d710ee)) (q (w 0x21142eb883f048a 0xb6213cc849199e 0x2d1a407c2ab101e 0x34e241acd351b22) (w 0xddc038807f00fa 0x15fc4fc856103be 0x210241ac507106a 0x2684510885398ae))) (q (q (w 0x1e4c547870b0916 0x222e41f88451172 0x13c122883504f1 0x225e31f8d2c906b) (w 0xe0418b89eb1abd 0x120c2428b61080a 0x8943928009112e 0x14cc178887702ea)) (q (w 0x13c13c8835055e 0x14345bc4279848a 0x1864245848307e2 0x349c3bb85d71172) (w 0x20fc4568705104a 0x333c42488250082 0x14361228279108a 0x13c286888b0489))))) (q (q (q (q (w 0x1c96222827918ea 0x20d602f806b0701 0x211243bc27901bd 0x502429c83f10a6) (w 0xcc0ba87e505f2 0x1743d080970296 0x1f961bc81e70012 0x315c41787fd10a2)) (q (w 0x1ff624284830642 0x102c32f840d1291 0x1b92417c0070052 0xe041d183290e56) (w 0x20b43fd80c7105e 0xfc421a84330022 0x20043f288548dcb 0x1b9419087fd1066))) (q (q (w 0xfc42198339106a 0xe34241848516c2 0x1c144d08a210916 0x1c2c45c88bb0cea) (w 0x21dc4568793151e 0x1c942868445055e 0x91613c8245009e 0x91213ccc7f1071)) (q (w 0x27ac1d942458c0e 0x1fcc347883a8a1b 0x1b9601a82448d1f 0x2409081170d1d) (w 0x1c2c35b883a8e17 0x91413b86e50576 0x19e6222883b0cf2 0x1f7235bc12b0f69)))) (q (q (q (w 0x22e4372c8490942 0x47608e80df0e4b 0x37c00481190e49 0x111435b811d0e4b) (w 0x361208ec2450cf2 0x141c01d8009022e 0x47401d870b088a 0x2233cc2450a0e)) (q (w 0xec33c870b8256 0x19e608e8507048a 0x111433c80df1891 0x141c01d87248e57) (w 0x47433c872b088a 0x1a3c136411d848a 0x24092811b0cf3 0x45c33c468f848a))) (q (q (w 0x1114122868f0242 0x4ca33cc2450d6e 0x4ce33c8245006a 0x91409981110011) (w 0x11dc1b2884e8223 0x4ce1fd8d7d0b32 0x44412280350269 0x26cc3ed41118cf2)) (q (w 0x9b402088331052 0x44422280ef021e 0x1fa2087c679048a 0x4d63f583330622) (w 0xfec6be8d750265 0x12343ad81350fae 0x22b438987050cea 0x22e445d838d076a)))))))))) (q (q (q (q (q (q (w 0x1c07782771076 0x44408780df088a 0x43e33c804f048a 0x83c0ba826f0529) (w 0xe5454b875d1322 0x2404f80990f76 0x1ecc01d8561181e 0x914087857f13f2)) (q (w 0x19e4027811d0a0e 0x44667d8244821f 0x22b433a814b0fe5 0x3bc088812301be) (w 0x37e33c810f048a 0x20fc4128c3d1089 0x9ac17e410f9082 0x37e30380de8223))) (q (q (w 0x47612789770149 0x4ce41c84fd14d1 0x4d6422883b1082 0x211a122c3ff1add) (w 0xdc452e426d81be 0x19e61f7840a8b33 0x262a347c26b0529 0xddc2b38a99059e)) (q (w 0x1c9608f81408d6f 0x30da395c91709f1 0xd6a3adc007025a 0x714163475d804a) (w 0x1eee0918bba8f6b 0x1f5e18a839716ad 0x16d23f2c1db0459 0xd424247e994c2)))) (q (q (q (w 0x76c40347fd86f2 0x33aa417c5631003 0x1ae46144833852e 0xc542018a528d73) (w 0xd6c0d8802490ef 0x173c24440258b6e 0x6cc0f987e49117 0x1f962da85630b62)) (q (w 0xb7244cc1771289 0xe4c1c0489f93ce 0x22a656f89d8914f 0x204a45bc39d0ac1) (w 0x283c43248bd9416 0x6c0838472919f 0x1e9a386ca6b0e1a 0x54c3e148fb844e))) (q (q (w 0x26061e28d589233 0x6c42c8cdd0751 0x6c0bf86aa933b 0x224e1cd88928d57) (w 0x210a4d6c3951a7a 0x6c56149e78caa 0x253600d894c940b 0x22e2505cd1f10d5)) (q (w 0x283e32b88b98036 0x349a4b7c96f1085 0x15fc5974a2f8036 0x29e61888ba694d7) (w 0x13b2540c65d1085 0x25b442444ed8036 0x1ebc0bf87a292db 0x22fe0b788be950f))))) (q (q (q (q (w 0x2712546cb531791 0x346c5464a9591ce 0x282c4384a8d96a6 0x279e4f388489417) (w 0x2a8e1cf839512b5 0x1ea66bf87a910e1 0x1b5a325c01b0c95 0x6c3c94aaf86c6)) (q (w 0x1f7453988408f27 0x22ce00d88b294e7 0x6c50b4ab18e3a 0x15fc2668a58942f) (w 0x2b7e2a185b09587 0x522452c01b1149 0x6c0a641498036 0x10ce00d8432829b))) (q (q (w 0x52a278c01b09e1 0x6c46b414b8036 0x11d600d847491af 0x11c2239c01b08e5) (w 0x6c21b44718036 0x10e600d8438886f 0x11da21ac01b0869 0x6c1d444778036)) (q (w 0xeae00d83aa8753 0xeb21d3c01b074d 0x6c45843ad8036 0x27b600d89ec9163) (w 0x2a8254fc01b153d 0x6c4614aa18036 0x194600d86509187 0x22b2547c01b151d)))) (q (q (q (w 0x6c3ca48ad8036 0x29ee00d8a7a8f2b 0x1002541c01b1505 0x6c45744018036) (w 0x1e0e00d8782915f 0x1d1a584c01b166d 0x6c19447478036 0x22ee00d88ba8653)) (q (w 0x2b4a176c01b05d9 0x6c4634ad38036 0x2cde00d8b78918f 0x1e42464c01b1191) (w 0x6c3c347918036 0x1b3600d86cc8f0f 0x24824e3c01b138d 0x6c51849218036))) (q (q (w 0x2d1600d8d449463 0x24e252fc01b14bd 0x6c5df49398036 0x2d5600d8d5496a7) (w 0x13ba3c4c01b0f11 0x6c5b844ef8036 0x1b1e00d86c696c7 0x23521e6c01b0799)) (q (w 0x6c44248d58036 0x2dc600d8cb4910b 0x22d24dac01b1369 0x6c54848b58036) (w 0x37e00d80de9523 0x13a343c01b0d0d 0x6c0a3404f8036 0x2cf600d8b3c828f)))))) (q (q (q (w 0x24ca466c01b1199 0x6c54549338036 0x13a600d84e89517 0x9b253bc01b14ed) (w 0x35a4456401b8036 0x2de638988ac84db 0x2e1e19083650759 0x16d455683971595)) (q (w 0x188c3204b9187ba 0x2eaa5ddc397174f 0x2eae1ee8a5d0c4a 0x24ce32680bf1265) (w 0x1fc25dfc705086d 0x10ca3deca230f7a 0x2c6058887b0e76 0x1cee1ee85991725))) (q (q (w 0x24b6326892d0869 0x30c0bf893b086d 0x32bc1d6493b8c9a 0x17fc4224a238642) (w 0x20941748caa9793 0x2f4642488410fba 0x10e2366c0fd0d99 0xc8421c4be99262)) (w 0xcd619a875c97eb 0x1d7600c801306b5 0x65a496c0c31259 0xc0f802e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,1188999232510689289),(13,9150620989088540393569),(16,1008923428546789520),(18,4888635183947949998675866315522182),(25,111611974123661),(29,129207784136843),(32,516155),(33,1121528814205796553),(36,321265438430319699119964784956359499186314),(39,74962256289190918019350625),(57,8670811988390866796691),(68,1378133375638200343),(77,98416425255046),(80,1058470171944280203),(84,5679292589441038684265956960772106),(85,136355885326525),(87,299615645461891779186087362582),(88,623991300635076561630015455314),(105,12416393279),(109,1008902534470008984),(111,74961887142613322904313953),(114,2596448045819939077694473355075601),(117,9150688575525389566132),(134,17530531315172179787726854),(135,109416715953224384858914863),(136,851282596570955932),(142,579412462419916994552028889235),(151,837756402579759239),(153,109415387251655096578826282),(154,109416715953217789131284522),(163,36574249204324096199041046),(164,1288063580369010710),(165,157234323775514),(166,157234323775510),(182,220455571390504),(189,31131758528153741401669642),(201,12215263399),(202,119857237205085),(204,12359881541468409167920),(207,12765561280205473407007),(212,69520060742900351029821599),(213,128658296430691),(214,128108541165735),(228,13355924648406880313355),(230,32038452888361113923944458),(244,31435871654542306642878486),(247,61147003124512628533347499552801423432),(259,747771401068382013159069048874),(265,8043492070650799120522),(279,131953275027600),(280,7505387898412236316570225952514146),(283,11585118260682304167978),(286,93694038682141518159069203),(290,4243124977508542398470),(292,6567734527056520831059),(300,1139543212648267957),(305,63140926257734053179022696360545189960),(308,134702725243050),(310,576510784243490845),(311,139104060121269),(313,75264561540101164989128888),(314,136351858401432),(316,15436726343),(326,139104597278893),(338,299606879753503323454850826265),(339,467997858884264306003884032134),(341,6936818045460759527558),(343,9335169526511208620205),(352,7505387856700126030729720984199195),(353,1414163272303001642),(354,1414163272303001626),(355,1414163272302936090),(356,1414162721943142426),(358,8117553796212002873523),(361,6899884019420209848474),(369,13355960682703672369194),(370,14314948153214964662301),(373,9334894775043940892811),(374,12765561280206010277917),(384,1062978719844016335),(385,76473487157030168680571050),(386,157236270161951),(390,1765445692169764894),(391,220457719136328),(398,36573806428446223667240977),(404,103375185313602399072010312),(410,38552277366824368913276026352047358086),(414,2434173912501107104681488659439663),(420,1842129481918308362),(425,8855486620551492485288),(426,8892123369431062618246),(438,32039633624114613744893979),(453,1562812299193499698),(460,12214452287),(467,1504246261309063238),(468,183623811194954),(469,183623811194950),(470,183623744045126),(486,2596455474971368998528150712025150),(503,8855450582408893153424),(505,3357681263619953197062),(508,309521584070553914014874132505),(510,186372858675272),(512,103375628089504463544025158),(521,921139219441970303187357696050),(537,188022394601542),(538,188022394601494),(539,188022394503190),(540,188021991850006),(559,136903761952921),(564,136354476007629),(568,1558296054712647754),(569,1558296054712647706),(570,1558296054712582170),(571,1558295504352788506),(579,990912328102002771),(593,114852675792889122365546525),(595,29017651170518961222123548),(605,121510733349021),(608,123709890822301),(610,13429788193594314203180),(612,139103053611165),(614,1139540462124204220),(615,1135028616763613340),(617,1139531116342124698),(618,871585959134056323021737558113),(619,1585333595798102089),(620,4243192539750364233750),(621,4722776353870606458911),(622,12765628834200420605963),(623,183625354698826),(624,396355253806817306),(625,576504186167091222),(628,66196141802131443843530774),(629,34760196396652087292125209),(630,1585337444088905816),(631,871584748658467005222938746972),(632,1585337444088873040),(639,3911169165217732329512),(640,117581244339748101895807014),(646,1085484072322023622),(654,765696606766293043),(655,1049465718582927530),(664,36573880323514957748928556),(665,6936818045462168944774),(666,11745189966),(679,76473708761179823164465352),(700,33853944816841031007174696),(701,38689869415704284327288854),(710,1121528812594897041),(711,1080994218401956011),(713,9298240006267967209642),(716,9187491979034602627275),(720,13577348635934797389872),(752,9150593952648576835612),(753,37783396502006285545832488),(754,1035951623917658314),(763,1080977169931051089),(764,42041866003515193329132112970132127888),(765,1135041812513923252),(766,132506252378321),(789,9335174027362258354361),(794,63140926257732844179407098236942032968),(795,1094495119531794579),(805,544988887400448062),(807,309521584070549410415246549018),(808,28992077886),(815,213856219643910),(816,100615985488010),(817,216055242899462),(818,218254266155014),(819,9335174032310597722319),(820,222652312666118),(821,224851335921670),(822,224853617901608),(823,1914089222441615402),(824,1058448728716075162),(825,9335151511563212128460),(826,3514655),(827,3547451),(828,73148867537266374115213456),(830,3350797),(831,3514641),(832,3547409),(833,3547417),(834,13208337187767436369967),(835,12766200861180406939674),(839,6973693518111768363158),(840,3547423),(841,216057524879400),(842,1085496717511073962),(843,216059672625224),(844,3187043),(845,3099395317540793450536),(846,5313099190776019599423),(847,3219755),(848,1139544862318362829),(850,123709286916303),(853,4722830387719816208426),(855,3547439),(856,1058448728715903115),(857,9334894772295631700122),(859,40546322231644941599426053730656018587),(860,13909362977973501091862),(861,4543799548086835721376121225625631),(862,3449143),(865,3547447),(866,1892472),(867,4722884429816101527578),(869,32644945066126123295170586),(870,27808651491857247890653213),(871,14020088512500852293692),(872,3187015),(873,130307833077937),(874,218258695880776),(875,3099395317538511470598),(876,3285353),(877,3318109),(878,1824026575072108616),(879,157233854013466),(880,224306009833544),(881,3394610777814538117142),(882,138548934877277),(883,193522167455824),(884,921139219441970303187357958226),(887,120410617364555),(890,4722848418062922276926),(891,3514703),(893,3579064710502269050897),(894,3383639),(896,76473708761179823500034248),(898,3514711),(901,986391133134340230),(902,3394610782212584628246),(905,3514715),(908,111227595520068409375907920),(909,563003285842886718),(913,71031291808897980798419078),(914,66499000599488434212601996),(915,986403780672577675),(916,8634008574435555270803),(917,1139534415280079048),(918,1085491219147604166),(919,2535600816706752625042968336105510),(920,2941263),(921,9335169527061367455956),(925,75264524637605818181296335),(928,3383659),(929,1094477526070542490),(931,32342381650910976496189482),(934,132506990485703),(936,225330477507074490446836359174),(938,123709890977992),(939,1062978718233141423),(940,4722776353871411855422),(941,1089991519904424075),(942,1044953874766045319),(944,3383667),(945,2353044269853599608671035514503206),(946,35063092006408789468790858),(952,205060126621702),(954,12322906983029065515087),(956,15100796956),(957,1139540462862172328),(958,3449191),(960,2842959),(961,7708172398800220013494626989596701),(963,4612231017210392854588),(964,576493741612023834),(965,943349000026321984230041280600),(966,13208413754460270772294),(967,1139539913509036205),(968,4722929496601989447742),(969,28186771518),(970,28455206974),(971,38689869442725882091921470),(972,38689574245281106435366974),(976,1085468127255675049),(980,138554573062273),(982,8265069165717538734161),(985,626472622208528154501192302766),(986,11585037196439035699226),(987,1058470170803527819),(988,6899911046515867771027),(989,990912328840241299),(990,100066162573335),(998,1053965468308422745),(999,13651108587333000847410),(1000,1504264404861722703),(1003,1090001416717295821),(1008,76472306623941944652587035),(1010,72846488553454369890590864),(1012,76171219020328988810018988),(1013,614091105900292572028834799814),(1022,120960977592459),(1024,129205167022126),(1028,139104060383445),(1029,9150670557278186627245),(1030,76473450479738993235148974),(1031,73148092607368896418365574),(1035,76170370235846239772459062),(1041,1085496717980688557),(1047,1062978719843835950),(1048,599229174639565999459586490502),(1049,1121530462130217017),(1050,1053954476615262367),(1065,7505387898413048040905252072546458),(1078,103372086810108639601950742),(1083,8966171583096624423118),(1089,1135030259722166361),(1090,38690090848697359949873208),(1091,131951059410991),(1092,623991300635229710407369949246),(1093,1094499518719279258),(1095,95667176218673),(1096,14832836817),(1097,132505983885488),(1098,102816753819818),(1099,9335137990317962666160),(1100,11437733490063571353655),(1101,3449209),(1102,36574286196933771584536624),(1103,73146985798218124566413458),(1104,3383599),(1105,4243161012901960212505),(1106,38690090862204860565749816),(1107,1053957225595887754),(1108,916142128071627735384957280306),(1109,13872496542763753201752),(1110,28723642430),(1111,576494839244472342),(1112,70372905181206),(1113,27717009470),(1114,4722911475605067776056),(1115,1058470171273437386),(1116,576514084792107070),(1117,576514084523606078),(1118,136351656902713),(1119,9298244509318174343337),(1120,8855148803293056737310),(1121,4722911482202137542712),(1122,3481959),(1123,38689869460746876463071270),(1124,4464634545523806371902),(1125,139104060407925),(1126,38690090848697359413002288),(1127,9298140883638609731611),(1128,1661872246186188808),(1129,91277699689437103546294314),(1130,2287612463763440263194),(1131,1585329197751664657),(1132,1139543211641372845),(1133,10603716663),(1134,12215107647),(1135,113643749973274493660364825),(1136,1540294300586934342),(1137,1360145915297792047),(1138,1396146674501730335),(1139,1094477525801844870),(1140,14020088512500382261301),(1141,316949224232551299505336025136),(1142,129758144053387),(1143,139104596893867),(1144,10537345120),(1145,121504357154906),(1146,1139543212648366288),(1147,1139543212648317130),(1148,103914385932346),(1149,132503030849552),(1150,3121487),(1151,3514721),(1152,3481935),(1153,2744623),(1154,3383643),(1155,29319808829433625991946266),(1156,3416379),(1157,2580767),(1158,16913268865),(1159,138549002444929),(1160,102814874558598),(1161,9298240006267967250602),(1162,1013431426891784399),(1163,139103322218696),(1164,10671595544),(1165,1139531116141191322),(1166,3481903),(1167,113810124980358),(1168,544988887132012606),(1169,990912329109119178),(1170,123709286916174),(1171,2810167),(1172,1058466322915647686),(1173,120407194820742),(1174,38991104678854723226714137),(1175,3449175),(1176,2810143),(1177,4759656326269260480537),(1178,252231819058208794),(1179,1666395641519816795),(1180,576517380843634735),(1181,319419663222425426811811127321),(1182,2810191),(1183,927789907119226902),(1184,139103053766856),(1185,1117015865104736310),(1186,11437499272096421175334),(1187,3416445),(1188,213310893555784),(1189,990912328437547147),(1190,576514084792041534),(1191,842269349062525062),(1192,102815008776326),(1193,1058448728581857446),(1194,10671505486),(1195,12215238719),(1196,1121528814205788361),(1197,1062978718233223343),(1198,1396146674501828639),(1199,1139534415481421978),(1200,1585337444088905808),(1201,3383631),(1202,2892111),(1203,3416411),(1204,9335169527061702738093),(1205,4243165518152600174618),(1206,16913465473),(1207,16644964481),(1208,2744607),(1209,2951834874651158503450),(1210,16644833409),(1211,1053958323832209555),(1212,62871780463815627174445190),(1213,396355254276579353),(1214,1139544312227045589),(1215,1035947768780996691),(1216,716158658924912719),(1217,16241090643),(1218,16242131027),(1219,11678236735),(1220,13208413754460270542886),(1221,1139544861244612796),(1222,120410617782426),(1223,8634085096041432768608),(1224,9150670557827942449320),(1225,132505715417264),(1226,3481969),(1227,1135030266030686301),(1228,3984978645767281836079),(1229,129206173802669),(1230,100954604024655382099796042),(1231,8929070911221921120426),(1232,3449203),(1233,319423290368873197568212156442),(1234,9298244509318241452204),(1235,623996742093032377855052742828),(1236,623996742093032377854448730280),(1237,10537345054),(1238,1085496717645291693),(1239,846779546028294303),(1240,8634062630277010899082),(1241,34760196392146837256249370),(1242,7140032177226632345236223594332257),(1243,833263249520951440),(1244,113810124980362),(1245,1135028614817284268),(1246,8486484158686758821927),(1247,76473450479738993033724076),(1248,102816753819802),(1249,986399381686542483),(1250,8633918497494601515146),(1251,37783101309046415067316241),(1252,1288063580369010713),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1255,113643749955256794804297784),(1256,3416435),(1257,1035948324778795213),(1258,34760454700612563551961138),(1259,138546586230899),(1260,13651153631026661179442),(1261,1053944579265749130),(1262,1013431426891849928),(1263,9298167940976408625341),(1264,76170591763467142023053466),(1265,102261762416683),(1266,990912328639144095),(1267,16913399937),(1268,93695551328666912121282582),(1269,132505379938511),(1270,4612231017210124419128),(1271,14020088508102268911676),(1272,13208332681419029930031),(1273,129207783759915),(1274,72846488503903778604712080),(1275,15772434571),(1276,1139543212648317098),(1277,1139514622124327080),(1278,139102985822269),(1279,1139544862318485724),(1280,129207314767950),(1281,123153356161078),(1282,995365892903272510),(1283,2040035),(1284,1859767),(1285,9298240005718076661856),(1286,1139531116342493384),(1287,563003285909995582),(1288,139102986346675),(1289,1139514622124392616),(1290,139100906021032),(1291,4722780864068645797914),(1292,990912328639144083),(1293,3481963),(1294,139104060407989),(1295,11585073225236054728730),(1296,3416427),(1297,468430992672677962),(1298,1094495670428672202),(1299,134706416476306),(1300,4243215057748501323850),(1301,1103514961828012178),(1302,1288079524898267165),(1303,27717009467),(1304,4722848401019082522671),(1305,1085497268072218825),(1306,1044962122311188519),(1307,986391134678106271),(1308,1085495068646342832),(1309,1612416766616289350),(1310,15100796952),(1311,13892837422),(1312,73148646149313139567640714),(1313,1085491220020134095),(1314,9335137992516986142927),(1315,4612122917624525439038),(1316,1058466323049865370),(1317,27506161805062804009533446),(1318,1090000317541212365),(1319,85770296074299),(1320,121510599155912),(1321,8634067138824709456076),(1322,13892968478),(1323,1080963428250878096),(1324,9150670557827942711496),(1325,851282596235452572),(1326,136904298930380),(1327,4722645732437975711782),(1328,1135037413930541228),(1329,986391685037965471),(1330,13356005721448725102666),(1331,1121528813870252208),(1332,13355924648408021327914),(1333,1139543212648112304),(1334,3357681261970483920902),(1335,123709622419609),(1336,132502963167313),(1337,70727916245988002899673119),(1338,9298244509318241820880),(1339,38689205310399632647012426),(1340,1008927827197239452),(1341,35063091961364546388115530),(1342,1139539913509396685),(1343,1139539913509298381),(1344,16107184225),(1345,576493191252230170),(1346,12987070839973862924305),(1347,8486322008206566809616),(1348,108211921663782136115421254),(1349,4722776344524556066838),(1350,8965964399368870273158),(1351,27918336062),(1352,4722929486155286560797),(1353,8670987639222433071242),(1354,73450877460084016599351430),(1355,8707921672962785788108),(1356,76171182131347190535807180),(1357,91282533493058972573630511),(1358,123706736320575),(1359,4722645736836559159318),(1360,4722911452513108901913),(1361,1058467422225785007),(1362,114363102478471),(1363,2914918868505602547738),(1364,1085491219147604103),(1365,1585329197751697487),(1366,1035942277397692616),(1367,264946674568858425581021249542),(1368,23690477630),(1369,1139547611231781084),(1370,1058472370229600461),(1371,8671005666267071373512),(1372,1540279456575709215),(1373,9150598489787336294559),(1374,891425031574052344718489616454),(1375,32342344757422828875669521),(1376,129758144512075),(1377,76473708761182573486997692),(1378,1139544861982859464),(1379,34760417753075722844979226),(1380,1121528814205984976),(1381,128657491853515),(1382,8634058125577939419334),(1383,9298244509318241714380),(1384,9187568543526937108682),(1385,4612194984016132833342),(1386,104576695564619044209549341),(1387,128654538801323),(1388,10551947471814895312921),(1389,76171514199766513923891408),(1390,626470506182420868841535291536),(1391,1121528814205796521),(1392,3039567),(1393,1508769654561849426),(1394,27808651527896491276943423),(1395,27808651554919737570050070),(1396,103366039781434),(1397,264950604278852041718247342159),(1398,716134469601992783),(1399,70730646931628794983317704),(1400,1139531116543705242),(1401,1139544860908806301),(1402,9298240006267967611082),(1403,1540284404378034201),(1404,792729753094414482),(1405,1085481323140030609),(1406,544980639049572377),(1407,198463056855046),(1408,1544798451580813394),(1409,1062978719843836079),(1410,76473450479738995181469900),(1411,200666509836360),(1412,1504253408134668358),(1413,34760602292582301121052751),(1414,990912328102273183),(1415,1058466873409667279),(1416,4381495706021261461097490666356870),(1417,1824007878944710662),(1418,76473745650166570851860680),(1419,9335174027361318961352),(1420,120960976576587),(1421,1612345848116297807),(1422,1121528814205984944),(1423,3039579),(1424,128457260727661745998151750),(1425,1062978719844114637),(1426,25390357139784017641619466),(1427,7627077366491404415415201427030088),(1428,76473450484245341574242449),(1429,9335169527061367455961),(1430,940872213253382008009491488797),(1431,132506990485680),(1432,73450951463264434129682638),(1433,62476312257366017395436919340032163912),(1434,76473450488742895968469198),(1435,4722888963654916128830),(1436,130305953980587),(1437,1139547610761617589),(1438,4722875442959758254142),(1439,1085496717980950733),(1440,1630361895557636173),(1441,198465338834984),(1442,38689869460746876731506730),(1443,76473192009122789901680778),(1444,132506990739537),(1445,73146911988722182323912850),(1446,8929066404872709161106),(1447,1139543212648243401),(1448,15975686546254390026262),(1449,3800389610588757950511),(1450,86870009036822),(1451,1089992070801293514),(1452,12618090917005437370447),(1453,8929278090550621724846),(1454,9298244509318174605513),(1455,120960977158219),(1456,9335169527061703000269),(1457,1072082975572384044922563665937),(1458,73148646153823889913397452),(1459,626470808782878213465190285513),(1460,1085496717980852429),(1461,132505379938449),(1462,9187564045425740357849),(1463,101716906614956),(1464,1504255607157899281),(1465,1139539913106481325),(1466,1139547609687875765),(1467,183625354707023),(1468,23287824446),(1469,1139540462862180509),(1470,797232803033186448),(1471,9335137998015416770772),(1472,1499256),(1473,12483739711),(1474,130306826453197),(1475,1504261106326790223),(1476,986403230916870298),(1477,986391685037899935),(1478,1139544862318100653),(1479,76473745663681217957617864),(1480,596757829582516451991310893232),(1481,1035947225267167434),(1482,1089994819580321997),(1483,13892731025),(1484,1103511116020621519),(1485,1121523865061097589),(1486,986399382491603098),(1487,13651153627726985224245),(1488,76473708765686172778922184),(1489,129207784562827),(1490,1040445877025063113),(1491,1139547610761887961),(1492,19193585695),(1493,9187564039927175438539),(1494,76171514199766512648708300),(1495,1139540462661107912),(1496,1139543212648243404),(1497,1288079525166899231),(1498,9298244509318241714379),(1499,1094477525197996179),(1500,1085486820698218641),(1501,9335174018565091729611),(1502,11745353806),(1503,235851150311446),(1504,626472622208523650349258932396),(1505,1540294300586934294),(1506,1504264404458922058),(1507,111225898316026437949849648),(1508,2039922),(1509,3394610782213591580694),(1510,12215009343),(1511,9335137988668561154249),(1512,94909975052706117683920943),(1513,32342566118351713591754831),(1514,9335151512112900833489),(1515,2974031),(1516,8892375600151817486536),(1517,76473745654669620723523789),(1518,76473745654662473696542925),(1519,70730278001255868154872008),(1520,1139543761330069661),(1521,986403780672577695),(1522,102816485294234),(1523,1139540463198052540),(1524,157785422086166),(1525,1058449279075868826),(1526,120960977551507),(1527,8633913992795529773222),(1528,120411087610010),(1529,74962403921718345498804402),(1530,1540287702913114134),(1531,8670987648019868237962),(1532,1094478076094660755),(1533,139102986313901),(1534,103366643761299),(1535,1085497266528559277),(1536,1288079525368029213),(1537,136905037275306),(1538,136355885244596),(1539,1139531116342476954),(1540,797222905616375946),(1541,35063091988392191936053318),(1542,15089918566044998656040),(1543,126456052383911),(1544,1950092726733496362),(1545,8265082710607321956496),(1546,1135011021960085660),(1547,1135011021960126620),(1548,114852675792886373519163437),(1549,8929066404873044705419),(1550,11142297325370740178991),(1552,1058470171944542378),(1553,13651113095329869160503),(1554,1612416766616289318),(1555,1878064824006098994),(1556,11437499272096421175318),(1557,134705208270977),(1558,76171182131347188388020378),(1559,65288783458239153595138196),(1561,114852675792889122835497052),(1562,1139531115805270173),(1565,133055739748498),(1567,128108541304966),(1568,126458401448070),(1569,129207784546474),(1570,34155069304962981151588369),(1571,11585118260681968443421),(1572,1135026959375073342),(1573,9298249013467222335693),(1574,1288072928298262554),(1575,1085496717980573866),(1576,4243165518151660650518),(1578,113257281757265),(1580,17531121683048928624328710),(1581,11745353874),(1582,846779546095444138),(1583,846779546095444141),(1584,846779545692659851),(1585,9335169527061300076717),(1586,9335169527061367193780),(1587,1139543212648366256),(1588,842272098110234792),(1589,96217938935946),(1590,1504258906900783121),(1591,10671562848),(1592,10671505454),(1593,1892466),(1595,1892406),(1596,842273747646120104),(1597,1121528813467541680),(1598,10671562780),(1599,15435685959),(1600,16308101191),(1601,129758144159914),(1602,101716571013289),(1603,73146911988722732079726738),(1604,1139547611231781052),(1605,927841585709244470),(1606,6899906541816393212043),(1607,6936818044362321772691),(1608,71032730812578761746538634),(1609,1058470170803527855),(1610,1139542662825058485),(1611,623994626140594960057253593254),(1612,1085466478122492072),(1613,132503232192687),(1614,1085496717980590253),(1615,1058466873409249419),(1616,1053944579802652841),(1617,3246996296128092782662),(1618,1085491220020134100),(1619,1139544862318485692),(1620,1139547610761887925),(1624,13355929156955920621615),(1627,139104060145757),(1628,8892375602350840471697),(1629,1116992773347287094),(1630,16644243545),(1631,104580237416055585389371421),(1632,2039862),(1633,8855378519866314449055),(1634,123155503849561),(1635,136354475475033),(1636,1080981022584717456),(1637,1089994265327452249),(1638,96768768655499),(1639,12281716825),(1640,129758144094347),(1641,9298280541963685331113),(1642,102816485187731),(1644,120406858768467),(1645,108203104088588605979025455),(1646,9298086833846011830353),(1647,76169927396920719559073873),(1649,114852565094406981922807837),(1650,1499250),(1651,76473561092627450245251228),(1654,9150404784419448447030),(1655,13872496542763753201720),(1656,1058449279075877039),(1657,6899906535768945041562),(1658,8855148803289835233310),(1660,842270998262898835),(1662,12618117945200270843926),(1663,8080516174183870578843),(1664,1035941174596657182),(1665,11437526291494759424041),(1666,1139513522210095258),(1667,846779546028318867),(1668,8486430115490425069607),(1669,8265123242997524987979),(1670,10603716655),(1671,12323479010000729931855),(1672,14020088509750865256508),(1673,8929210522808490279051),(1674,8744598960837414461610),(1675,1837537373954220104),(1678,1914089222441812010),(1680,1058466873409659027),(1681,1058466322915647623),(1682,9150427335406826897560),(1684,1035951624051876045),(1685,9335137998015349260457),(1688,1139547611231649980),(1689,1085489020795486384),(1690,1089991518897520779),(1691,1085497266528452713),(1692,1139543212648169648),(1693,1085495068646301872),(1694,129206173704365),(1696,1085497268072161425),(1697,1085494517279621265),(1699,1085495617529675945),(1700,1013430876934627531),(1701,103916399558813),(1702,623994626214584604382704558251),(1703,1049431081818857606),(1704,1085494517682217105),(1705,9298001285247925452954),(1707,1121528812259319953),(1708,10671595536),(1709,1139540463197946044),(1712,9335142502161846821044),(1713,981871590655615122),(1714,35063091929821754662772762),(1715,596758433823993266230007300240),(1718,103912170799132),(1721,9335174030110903369933),(1724,98967926169768),(1725,128105185681579),(1728,1139514621117661341),(1729,9298275989428407902297),(1731,1504264404861575185),(1732,76171182140359338062487722),(1734,71032730817082911062605962),(1735,8670811988390934077609),(1736,842273747645841542),(1737,9335110970919221846163),(1738,9150566911255912357917),(1739,6936818041062981566615)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba60fc75509f1 0x2ab20cbc197199a 0x2db43164c318aba 0x6b60d68216986f) (w 0x258261cc3e31ae5 0x27ba61ec3b7091e 0x25c41d549ef8916 0x50604b814098a7)) (q (w 0x33ca62bc0f10295 0x23c36b4c75823e 0x162c5ff408f8822 0x1a16293868497ff) (w 0x1ac2655c6910ca1 0x251c54746b1824a 0x32be0e28a82995b 0x50c686821d0411))) (q (q (w 0x32d622687c29967 0x2c2c01681ed0395 0x1044208687026a 0x259c3818a1b07f6) (w 0x20ec4228b590dfe 0x17c64841cb9072 0x28f441e4ccd9412 0x33340e58445089a)) (q (w 0x1824423883f00d6 0x209440386070c06 0x50c186869f0082 0x124c41e41cb84ee) (w 0xc360aa815d0fba 0x51434387810759 0x24041d6469f8746 0x333621c87030f03)))) (q (q (q (w 0xd94666469f8d3e 0x38403b4ccd8642 0x13e40ad83b50f86 0x1a1c21981390876) (w 0x1bcc3408967125e 0xe8c1d686f90de2 0x11b434f87f30916 0x11b434f87f30ef2)) (q (w 0x6ec698813481c3 0x1bc416c88471442 0x1dd417b8113088a 0xf1442487dd1946) (w 0x38441e84910926 0x1fcc1d18041104a 0x11b42a683650d3e 0x3862458ccd0642))) (q (q (w 0x1fcc070830d0f4d 0x11b42a683650d3e 0xc841b28ae50642 0x2ec5258ae481c3) (w 0x11cc387892f0872 0x32d209ac44b0882 0x281c423830d82b6 0x2e0234fc1db0ace)) (q (w 0x255c0ad87c3089a 0xd94420835d0d3e 0x1e9c66786fa8d3f 0x244aa805318fe) (w 0x9e434e4cb5849e 0x14033805312aa 0x333c301884701be 0x2d6234ec64d0c12))))) (q (q (q (q (w 0x11cc387892f026a 0x20e441f827907f6 0x333622686c4826b 0x333457380c318ed) (w 0xfec077800b026a 0x258209ac83b108a 0x1f0c0ad883d078a 0x4c43268839026a)) (q (w 0x1c7409b80050006 0x21141fd8473120a 0x26ca09ac83b01de 0x56441e87c3088e) (w 0x211409a87a702ba 0xc098883b01de 0x2aba09ac137000a 0x273c00f801d010a))) (q (q (w 0x3a4073855909ba 0x1a0c50d89670eee 0x1c1c38186ff0dfa 0x19341fd8bc309b2) (w 0x93c67c401d817e 0x2163048c7e803f 0x210c074c3c70f4d 0x76c6c787a10446)) (q (w 0xeb41d583651082 0x23744c38041104a 0x13664fb8c90826f 0x10e40a286871412) (w 0x1bc43798967125e 0xfec23687f3026e 0x23744c38607108a 0x2141d18041104a)))) (q (q (q (w 0x178c2e0413791ba 0x286c4e888f90aaa 0x51c38186ff0fba 0x365c42387c319fa) (w 0x93c14a860301aa 0x6ec0ec80690012 0x4dc41c819b0fe6 0x614303884507f6)) (q (w 0x10441288dd130e 0x7c14a41459082 0x1a40318009049e 0x209446e8987030a) (w 0x151469d41478082 0x51441e88431722 0x180c05c884701be 0x20fc14a84fd063e))) (q (q (w 0x8440048609049e 0x2114326884100d2 0x11b446e81850c0e 0x4dc41c814703b2) (w 0x5164c38041104a 0x274428986130b81 0x1bfc226801d118a 0x211c21c87c30e06)) (q (w 0x13f430180b901aa 0x1824127883f052a 0x17403487a70012 0x181c42283fb0fe6) (w 0x21040ec81bb11ba 0x104412898703b6 0x20e40a381db028a 0x23744c38185026e)))))) (q (q (q (q (q (w 0x2206ac041104a 0x516127813780d2 0x13f441f431f852a 0x184e03489868bc7) (w 0x120c25884b31aa5 0x37c095809d107a 0x193414986130012 0x10441281d902e2)) (q (w 0x23743018847130e 0x35441d8609063e 0x20940ec88dd030a 0x2902149c9870082) (w 0x26c218fc24f05a2 0x22309c12b013a 0xa543098905802a 0x181c0ec8293063e))) (q (q (w 0x209446e8987030a 0x35606a883b0082 0x1e343d387311b0d 0x85c42384fd0446) (w 0x2143048603107e 0x1e840a388431072 0x181c422884101aa 0x35646e8987030a)) (q (w 0x1d4c2d285691905 0x1e9c1e383ab12c6 0x88c4218839010a 0x363c3d081470432) (w 0x209432680d503b6 0x21646e89870082 0x323408d82d302e9 0xb5206ac041104a)))) (q (q (q (w 0x46e0208825142a 0x20ea0a3c609107d 0xb7c077812d0c9e 0x212416a82dd108e) (w 0x35408d86030fba 0x11da06ac041104a 0xd941fd85c7163e 0x20ec2b3884109fa)) (q (w 0x20fc077812d007a 0x35411a86090a0e 0x10441281d9108a 0xf646e8085130e) (w 0x1fcc1fd838b15a9 0x2374304883f09fa 0x88c689883a8447 0x1f740ff8cd11082))) (q (q (w 0xbac67985331092 0x8d40038003007a 0x76442280d518f2 0x209404288dd130e) (w 0xf646e86070082 0x210406ac3fb01c1 0x88e28380e19922 0x104412818f107e)) (q (w 0xf41d188dd130e 0x2102149c84508da 0x182441f80d50e46 0x211400a80090132) (w 0x261c02088250c0e 0xa4a169c03d11ba 0xb4c46e82950c0e 0x94411188448527))))) (q (q (q (q (w 0x11b4304883f0526 0x23744c38041104a 0x2122111c03d0746 0xf1c6c388410332) (w 0x1e9c421856318ca 0x8640fc822103fa 0x24634821700aa 0x180c123824f18f2)) (q (w 0x209401e8085052a 0x1824283883f0082 0x210a0ccc8dd130e 0x210442389a90e5e) (w 0x21240e8820f05be 0xb7429980730c06 0x24127812b0d66 0x21140cc8177031a))) (q (q (w 0x88c41d803d010a 0x182441f8041104a 0x237430388dd130e 0x4ac03986128333) (w 0x88c41d8199120a 0x10441283a3007a 0x20e201ec8dd130e 0x1ce4c3803d00d2)) (q (w 0x26a20ccc211130d 0x7440428b810c1a 0x261c3048041104a 0xb7c4f7422391ba) (w 0x2128c80f1432 0x137421c85c7064e 0x1e14128883b07f6 0x1d0449789a10e26)))) (q (q (q (w 0x15ac2aa87450e92 0x20fc27e82231086 0x31a412b81990c12 0x1fcc18488dd0376) (w 0x240418841108a 0x10441286b31092 0x27400f8987010a 0x1cc004809b0132)) (q (w 0x10441286070172 0x7c482407391ba 0x104412807303b6 0x261c03188dd130e) (w 0x261a00fc03d1072 0x1f72039c03d0a6a 0x45c16f883b0c9e 0x2442480ef0256))) (q (q (w 0x46c16e82d5031a 0x20e40428145052a 0x21143018847007a 0x261c00f80730c0e) (w 0xf646e8041104a 0x74463c82150529 0x2094042801f007a 0x7e46e89870082)) (q (w 0x39c21a80a70491 0x1dfc3bb86830dfa 0x34ec42185290c3e 0x4ac4e08175036e) (w 0x1743d3801d1076 0x2fc13a82970c9a 0x180c423844d0fe6 0x8440dd80d30f86))))))) (q (q (q (q (q (q (w 0x76c42084fd003e 0x20fc0208825130e 0x237430388450c12 0x231451d85b6803b) (w 0x24fc4218703076a 0x20e413c80af086e 0x210427e801d007b 0x10441281db0422)) (q (w 0x211441f8297130e 0x11343f980bf0c0e 0x34c3e18603108e 0x7600f88dd0c12) (w 0x1400e80df1079 0x349442386090c9a 0x7c06988dd0c06 0x760208825130e))) (q (q (w 0x7400480690079 0x76c108884109fa 0x211405f844d1a4a 0x180c303883f108e) (w 0x1fcc02088250c12 0x1f0c14b88dd130e 0x38200ec01f01a6 0x20e4020882508da)) (q (w 0x2374145801c807b 0xa2c16e401d803e 0x261c00e81d9006a 0x10441288dd003e) (w 0x7600f88dd051e 0x124441e84990ef1 0x1ce0a8801c803f 0x22042c2271085)))) (q (q (q (w 0xb74127809b9a26 0x29e094883103ea 0x313c16c82f51859 0x140338a4103ae) (w 0x209409480a70006 0x1824283801d0082 0x12c433c89e4814f 0x55c17f89f9015f)) (q (w 0xb741238cb5107a 0x14c05386090a0e 0x4a400180671482 0x1400e8041104a) (w 0xbfc63380ae81c3 0xae441e81b702ae 0x34c4e089b70d3a 0x38416582950c06))) (q (q (w 0x1940298017014e 0xc03980671482 0x7402088250252 0x289c4f240af800a) (w 0x2e02069c4b11316 0xeb437889d113b2 0x2c344f2835d07e2 0x38600e8041104a)) (q (w 0x221c42385d701c9 0x149c2a285471086 0x13cc27a875506b6 0x1f0c069884901c2) (w 0x31e465a883d02b6 0x201c05782d7046a 0x4c4aa82790f4e 0x19c02980650032))))) (q (q (q (q (w 0x4a43268003000a 0x182400e8041104a 0x1ee2057c0a7108a 0x34e09482a71382) (w 0x15741cb88350239 0x27943dd80970e66 0x55c17f84b1161a 0x34c301801b107a)) (q (w 0x20c404d824f05ba 0x1cc32680a7015e 0x7402088250252 0x155204dc6070c12) (w 0x29e2b58d8717ae 0x3b44498ca501b5 0x189431382ef062e 0x26941aa81750a82))) (q (q (w 0x2124053884319a6 0x1643d380650732 0x211427e8097080a 0x1ac02f89b1080e) (w 0x4a404d8bcd12ae 0x209400e884100e6 0xe5c2d940a78082 0x225c2a18b0d16ca)) (q (w 0x171c13f8518815f 0x1bc437989d10efa 0x1acc05788431b0e 0x211427e860b014e) (w 0x26c41f88405080e 0x6ec0e882111082 0x204c16e82d70ce2 0x1e9c035805f179a)))) (q (q (q (w 0x31fc41f895700b2 0x2094094809b0732 0x3052053c01d0082 0x158c09f81ff0c7e) (w 0x28644d881db17d6 0x29c12980a30a0e 0x255c035805f179a 0x209400e81290136)) (q (w 0x25945b840a78082 0x2be32683c512c2 0x1f0c30083f9108d 0x2bc41e88f302b6) (w 0x2864244848b06ba 0x2edc16f80a3108a 0x204c0ed8beb0ce2 0x1643d38399179a))) (q (q (w 0x2094094809b12ae 0x20ec053801d0082 0x23cc1fc87c281a7 0x211440984e502b6) (w 0x180442382d705be 0x17c4d884070146 0x4a40698bcd00d6 0x255c00e8041104a)) (q (w 0x122c41d80a70136 0x9f44e786d681c3 0x13a444d80110636 0x1c841b483610df6) (w 0xf144b080af088a 0x122c23c80e1107a 0x20c1cc88130c9a 0x211442080590f4e)))))) (q (q (q (q (q (w 0x26c42038601108e 0x34c5e6806b00be 0x7402088250252 0x20ec053809b12ae) (w 0x18cc47e83a8815f 0x210c2eb83c70ad6 0xe4c39985b51092 0x2c345b2835d072e)) (q (w 0xb7c3008847015e 0xb7416b88450422 0x26c40518405080e 0x1e9c05380d31082) (w 0xe6402f806b00b2 0x4a404d8957179a 0x104412864d1076 0x2e84424409b803a))) (q (q (w 0x11c4373801f107a 0x1bc44b189670e3a 0xfec2dd801d0752 0x3292053c60d0136) (w 0xf14421883d1576 0xc4418a80a7078e 0x7401c837f070a 0xe8c306809b08da)) (q (w 0xcfc36b40a786ba 0x33f403b8ca30182 0x3dc24b8495089a 0x1f743e180fb0272) (w 0x1b9c41e815702b6 0x24bc38e847108ee 0x1bcc4b1868112ce 0x741d486f90de2)))) (q (q (q (w 0x11da03bc09b07f6 0x1a0c4b380a901f6 0x30c67e87070dfe 0x18341fd8813117a) (w 0x28a441f86090f86 0x55c0ad843b0fba 0xeec1e2883d09f2 0x26c00e8077076a)) (q (w 0x212400f8c3280ef 0x7432685690afe 0x15845048956815f 0x251c069c0af12b6) (w 0x13e421d88e10dfe 0xf1c1e28843107a 0xd9442083b5074a 0x38602088250136))) (q (q (w 0x34e02080d31049 0x255c072c14f0ce1 0x141c2e38609046a 0x2d62073c5bb09f6) (w 0x169441f87530dfa 0x15a44ab888f0c12 0x19342b3856103b6 0x45e02088250136)) (q (w 0x46e5bb893d16b1 0x10441280e7022d 0x210c04d83fb003a 0x56c3e1844d01a6) (w 0x251c4e8809b003a 0x26c1b2884100ea 0x1d6053807701c2 0x292c0a980bb0f85))))) (q (q (q (q (w 0x26c249848d0fba 0x2242e240d3803a 0x19a44e785d90d6a 0xd9c32680411496) (w 0x21c06984728113 0x1bf444d8bc30112 0x1c74390831b0646 0x20f422286e70df6)) (q (w 0x38404d83fb00ea 0x27444b380a700ee 0x1f0c0618cfc80eb 0x1b9c41e815b01a7) (w 0x182404d801d1026 0x1bc437f83ab04f2 0x1dc07080750e3e 0x22203ac3a3014e))) (q (q (w 0x1d8444d88e10636 0x13b438e87210dfa 0x124c07b80c114ee 0x33143ee857b1366) (w 0x5640aa883d0f86 0xfec00e864d02ba 0x1d43d340778136 0x1ac00e407580ee)) (q (w 0x15845958d488113 0x210c443889c814f 0x26c326878b015e 0xa5c10340af8ad2) (w 0x14a43af88eb0d5e 0xed442188870e32 0x15742f284f90afe 0x6ec6a980a70ad2)))) (q (q (q (w 0xaac22682dd054e 0x1843e1824f0e52 0x5740ab895500ce 0x104412864d153a) (w 0x7441c860d00e6 0x182441f8a09100e 0x4844aa40a792ae 0x20942dd8089014e)) (q (w 0x7403a88390082 0x386033801c814f 0x20f407086090035 0x20e40448957014e) (w 0x1d6326860d00ea 0x4d2044c60312ad 0x29e04d846d0746 0xf2070c12118b5))) (q (q (w 0x7441f850700be 0x180401ec5bb0136 0x211c044801d00d6 0x2dc052407580ea) (w 0x124c6b640898812 0x2de00e8041003e 0x2e1a073c0751791 0x10dc38180f79202)) (q (w 0x45e226809b0642 0x45c08ec605107d 0x56c3e188130186 0x45e3038847003a) (w 0x17c64885d101c9 0x45c420860712ae 0x209404d846d003a 0x2eda072c3a30082)))))))) (q (q (q (q (q (q (q (w 0x255c0ed8bcd029e 0x181c00e8041104a 0x2fe405b8abe822f 0x209402c8bcd0f4e) (w 0x26c4ab801d0082 0x210405bc0e5107a 0x1d442280e7022e 0x44c48387dc826b)) (q (w 0x74020882501de 0x21041b28607026a 0x39441e8445022e 0x211404d80e7108e) (w 0x181c4ab40e580ea 0x39441c806b01cf 0x1d600e8075108a 0x354c0ad84bf0111))) (q (q (w 0x93c09f82a7107a 0x19c4aa82ab0036 0x209432683a300c2 0x180c30380750082) (w 0x72c10180730c12 0x1ce04d846d003a 0x25ac18e85d90ea1 0x2c3ee87c3015e)) (q (w 0x1c40ab815b0d3e 0x1a744fb8561107a 0x2b9442087a706ba 0x20e413c80d500ee) (w 0x211c41f820300e6 0x180c50486090396 0x2094303884507f6 0x26c236801d0082)))) (q (q (q (w 0x255a039c0750916 0x22600e807300ca 0x1c3c0ad892f01a5 0xd9455f8471107a) (w 0xfec40980750916 0x20e403b87a70136 0x74039895700d6 0x266c31f82fe80ef)) (q (w 0x92c09f837f12b6 0x2a8c60d800917d6 0x22403b88410ce2 0x209403a809b08da) (w 0x7403588450082 0xf4362807312ae 0x1cc4ab806b108a 0x2dc41c403d803a))) (q (q (w 0x74039895700d6 0x1de01e85ff007a 0x21040ed8bb71799 0x1cc4ab803d00ee) (w 0x38401ec041104a 0x39c0208825003a 0x1d424580a680e7 0xf408987dd12a2)) (q (w 0x1cc00e8041104a 0x209401e812112aa 0x30b200ec01d0082 0x285a01ec5630b06) (w 0x2fa40a4407387f6 0x15fc5358d5a80eb 0xfa41f28b1680ef 0x26e11f89348113))))) (q (q (q (q (w 0x29e08380f31ad9 0x201a057c3b5074d 0x193462240b791f6 0x35647887c281a7) (w 0x2baa070c225100d 0x180444440e589fa 0x39e232843b0c9a 0x45e396831912f5)) (q (w 0x45c2cc88a31075 0x19340ab880501ce 0x11943e1843b1792 0x39e48689e712da) (w 0x24344b68bab13cd 0x4d63008aac822f 0x29741f18461022e 0x45e4f3890d12da))) (q (q (w 0x2c427e85611101 0xfec43d85070a4e 0xe7c41d8ac90b62 0x10ec5e485bb13ba) (w 0x25b452e83e308c2 0x2c608b890d13ce 0x11c116805f02c9 0xe842a181fb0102)) (q (w 0xf8c23285b10b6a 0x24344f3896d14ba 0x2c2c568883a808f 0x11c2b485811102) (w 0x10ec5e485bb10f6 0x2c408b883901ce 0x24344f3896d14ba 0x288a023c96d0c02)))) (q (q (q (w 0x13f4040c5b10a4e 0xd7441c8bc91102 0x11c1cb8ac910f6 0x25b44f38a5d07c6) (w 0x1f92058c117121a 0x233c3f9883702ba 0x293441d8ac701e6 0x2b2443d85070162)) (q (w 0x20e4023835d072e 0x16ec07387ef022e 0x29741f1843b1792 0x11e48689e712da) (w 0x116c55b8a291071 0x14ec41f843b08c2 0x16ec526883b16da 0x25b452e89e71792))) (q (q (w 0x14ec2838ac1121a 0x2f242dd8b6d0b02 0x24344f3896d14ba 0x20e430085e48163) (w 0x3302073c35d06ca 0x1f0c21d8bc30186 0x24344b68bc908ca 0x259c0738470822f)) (q (w 0x210400f81170dfe 0x2f241fd80b1008e 0x1fca023c90d12da 0x193402380e79146) (w 0x11943e1843b1792 0x202023c90d12da 0x13f4568835d072e 0x21045e485bb107e)))))) (q (q (q (q (q (w 0xf8c023883b0162 0x24344f3896d14ba 0x2e544b686011072 0x16ec52e80471076) (w 0x11e486896d1792 0x5c40d785fb186d 0x1f41088b7c8103 0x45e1bb80b18ace)) (q (w 0x1f45d48a550459 0x180c40985b103fa 0xd7423887150d22 0x20ec1fd848b0162) (w 0x34ec53a8081022e 0x16ec52186010a0e 0x11c1ee896d1792 0x313a058c90d13ce))) (q (q (w 0x141c035822d16fa 0x279c5e485bb0c02 0x2ea4660414592da 0x1f40a287f30333) (w 0xe5401c83830a86 0xd7423887150d22 0x122c30083dd155a 0x1d5441d8bc907f6)) (q (w 0x290c4b680b10a82 0x51602389e7121a 0xa220ccc19912d9 0x204c0bf80c30a3a) (w 0x53c30187c3100e 0x6643f9815b00d6 0x2f24300883f0c9a 0x16d42ae890d12da)))) (q (q (q (w 0x1c5434886c3028a 0xe541fd84710706 0x2ab441d835d0072 0x180405885410eaa) (w 0x2f241ee8a430916 0x11c486896d13ce 0x5161ca837e8163 0x1f0c0ccc15b0fe5)) (q (w 0x72e48680c3019e 0x1c5433b8a1f1981 0x1f7407e82ed05d2 0x25b45e483fb1092) (w 0x1abc10641fb9076 0x5fc0e584390e0e 0x180441f83210c9a 0x2f241fd80b11072))) (q (q (w 0x6ec301881312da 0x20946488567100e 0x141c245814503f6 0x13e405885bb0c02) (w 0x25b45e4883b008e 0x7ec4124207921a 0x72c628835d0f6e 0x33044b68bc91076)) (q (w 0xc84283848b040e 0x16ec27c8601107e 0x25b4023890d1792 0x21020fdc0b11072) (w 0x1d5441d83fb01ca 0x20e453a85270a82 0x180441f848b0162 0x11c4868bc909f2))))) (q (q (q (q (w 0xcd2103c96d13ce 0x150463d875d0102 0x18042608161121e 0xcd40ad806e8447) (w 0x31ec3ae808100fa 0x7ec3aa89f70a82 0x180428382070446 0x279c5e485bb09f2)) (q (w 0x2c4023890d12da 0x1be27a890c808f 0x24bc21c81cb1981 0x20fc1908b770de6) (w 0xed4058883912da 0x72e10588068103 0x11c4b686010101 0x1be4348814a8103))) (q (q (w 0x53c1d487f303f7 0x11fc241835d01de 0x2041f883fb1076 0x25b45e4864d00de) (w 0x11c1da80b11072 0xe9c4b886de808f 0x11fc241835d01de 0x206300883e80df)) (q (w 0x2c63268c530299 0x20f2103c1f902e9 0xcf440942239502 0x92641f8841108a) (w 0x2ffc1164251900e 0x2cec509864284eb 0x1724321427d808e 0x8b44fc8bff0a0e)))) (q (q (q (w 0x209213fc04716fa 0x3b417880b90dc6 0x172413780ad0c86 0x27e428381750012) (w 0x1a410887f302ca 0x122c13f82af00d6 0xd64597883b098e 0xe41ae85b10a8a)) (q (w 0x12c43a687eb0e5a 0xf7452189171466 0x2b6023896f12ea 0xfec13fc5d31089) (w 0x181c409428b87e2 0x1fcc4228bb3051f 0x1f0c289815b09fa 0x24bc219844d0c2a))) (q (q (w 0x1c443878691118a 0x20fc3ee82ed0e2a 0x131c2458841108e 0x2b3419583191076) (w 0x290c48b84c30962 0x25bc4ba83dd008e 0x1fcc0e28a3e8527 0x1a4433b8a2d0592)) (q (w 0xae641d80fd1082 0x60c21b86150a2d 0xdac1b18a6d01a2 0x1c1c38a873708ea) (w 0x3f430388130572 0x211c41f87dd108a 0x8d41fd83371082 0xa4c41d85050516))))))) (q (q (q (q (q (q (w 0xcac18c84c70916 0x245c26184b1159a 0x25d41ee80471486 0x25446b1429392de) (w 0xa4c41282d917fa 0xcb431f8639098e 0x12c4056857f159a 0x11c52189170986)) (q (w 0xa4e4b7897507ba 0xae601b821103c9 0x2b341a78d3b0526 0x245c056858b0afe) (w 0xf7452184b10986 0x2b6023897512de 0x1a82149c1f30571 0x249411142b98c42))) (q (q (w 0xb2425f8b148593 0x11c11183d907aa 0x17c447742d38746 0x18c0f342eb808e) (w 0x150c13e430983c6 0x11ca18fc5b3063b 0x1a2416b896701de 0x1ef435d814d046a)) (q (w 0xfec326806b0fe6 0xacc0ba432d9076 0x2b5c196833d8562 0x17fc422862d052e) (w 0xc7c31f85a90c06 0x17c424582eb0612 0x11c14983dd13d6 0x1922175c0ad05a6)))) (q (q (q (w 0x1f32196c58b03ea 0x24bc5e48bc305c6 0x534344868b1442 0x1ac15987f30f7a) (w 0x15a42d486030c5a 0x2b5c5ba831f02ea 0xbac41f832d0612 0x20ec4f585f10c02)) (q (w 0x11c32682d307ba 0xb4e14981bb015a 0x16242a083831559 0x299c2da85b7006e) (w 0x1ac159816485c7 0x32544778ad702ea 0x13e426380ad0c5a 0x23ca175c0470446))) (q (q (w 0x11c317830987f6 0x3c57f432d9502 0x1c1428c8abd0872 0x1d9c3b4836b118a) (w 0x21d427e85c10e8e 0x347219fc86110fa 0x170460587670b2e 0xcfc420883f09fa)) (q (w 0x211417585d5065a 0x2419b80830bfe 0xc645528aad187e 0x183401b8acd0706) (w 0x13e4261848b0376 0xa4c16982e30446 0x2b43008047015a 0x204c067870c85a7))))) (q (q (q (q (w 0x18bc47987f3104a 0xb8e035848b008e 0x10e2175ca8103b6 0x56c18c87c30186) (w 0x28b41ae87f30766 0x259c497867508e2 0x81435386a90d5a 0x1f74479881302fe)) (q (w 0x2a04317864d107e 0x11c11184c70916 0xcb41758807110e 0x180430185ff108a) (w 0xb4c0dd80ad09f2 0x242c16142eb8446 0x1fcc11f81070dbe 0x11c317815711f2))) (q (q (w 0x76c447433f85be 0x26540b885a305fa 0x18b434685270a92 0x5943f9833d145a) (w 0xcfc3ee88430c02 0x17fc42286031026 0x6ec111804711de 0xa1c41985a2867f)) (q (w 0x1aa445086bd0ea6 0x201c447817f040a 0x1f0c0618cc30c9a 0x20ec409833f02b6) (w 0x180c3008843107e 0x12fc32286410ad2 0xf641ea82c90be2 0xe8c11182eb076a)))) (q (q (q (w 0x11c16981bb015a 0x9f4366882485d7 0x1f0c19e862d0a86 0x11c4387892f15ee) (w 0x1584422835d07f6 0x180c50385ff1026 0x245c16f87dd107a 0x27fc321848b0992)) (q (w 0x11c2bf81bb11de 0xc5c5648ab4867f 0xcfc2f8835593d6 0x11c2bf89591076) (w 0xd564ac8354867f 0xb4c175833f0159 0x9bc10384cc85a7 0x1b4c2d7862d035e))) (q (q (w 0x3f44d142eb808e 0x71440987dd047e 0xfec27e81ad100e 0x20ec30185ff108a) (w 0x11c2648841107e 0x211404d8812867f 0x16cc19f86408137 0x11c2f8831f104a)) (q (w 0x17c4175860105a6 0xf6c02383d7062e 0x124c275431f815a 0x20f43ee88130f86) (w 0x924412833f85ee 0x5d464282b3100e 0x180c422829704d6 0x162c2d485ff0c5a)))))) (q (q (q (q (q (w 0x1654169860d063e 0x18042f8883b076a 0x2b41ed83d7062e 0x267a18fc3dd008e) (w 0x9244128359912a 0xa5c30686030bfe 0x18b42d484cc86c7 0xdae607821686cf)) (q (w 0x180c1b18807190a 0xbac18f83670b2a 0xc5c30085f105a6 0x11c05683db07ae) (w 0xbac50389f885d7 0xbae16980ad008e 0x6be2a181af0b6d 0x16dc2c4854115dd))) (q (q (w 0xc7e69c85b514ce 0x11c5ff826b02e9 0xc7c2d5862a86cf 0x1fcc083809a870b) (w 0x99416a882500d6 0x162c11681750c06 0xd9c1c285b10bfe 0x11c18f82d31076)) (q (w 0x2b417581af052e 0x8140bf8812870b 0x714087874b0d5e 0x210441f8225100e) (w 0x18ec4cf882502ea 0x18b430186010be6 0x15a42c5857f0b56 0x11c2ff82190c9a)))) (q (q (q (w 0xe2e5ff8174840b 0xe960238647143a 0xe44fc8383072a 0x16c455685070a86) (w 0x17fc10289591592 0x11c175831f070a 0x122175c2d3015a 0x9cc31c82010062)) (q (w 0x2b3448b834f0c5a 0x17fc27c84c70986 0xc430183028063 0xbac11182d3045e) (w 0xc602380ad0bfe 0xc4301830305c5 0x21141968a8105a6 0x17fc175822309f2))) (q (q (w 0x300a018c047015a 0x2b416980310b0e 0x2c7c1764031808e 0x267c40988251846) (w 0x18b430182730baa 0x20ec3ee89170a8e 0x122c169803102ea 0x17fc422832d098e)) (q (w 0x88c27c8047015a 0x223c60e403185d6 0x28b43f9806b100e 0x11c438a86af0d22) (w 0x20ec3ee8813107e 0xd4c1ae864d1086 0x17cc31686030c02 0x2114196803102e2))))) (q (q (q (q (w 0x131c24580ad0bfe 0xbac111804709f2 0x201c36189e88063 0xcb421c806b0e0e) (w 0xc641958845107e 0x1f0c1ad85ff0186 0xacc0da81b702ca 0xa5c26380ad0c9a)) (q (w 0x13e402389170062 0x2ba2024c2eb0446 0x18bc2ff8845197e 0x88c26387dd1502) (w 0xa1c3608713008e 0x20fc0d4880702fe 0xa5c16980ad0c9a 0xbac11184f90062))) (q (q (w 0x1f0c06186011026 0x99413582b102ca 0x204c02481750466 0x11c01884c7015a) (w 0x126175822309f2 0x12415482ad02e9 0x2b2024c031015a 0xc245e441a98c06)) (q (w 0x3cc344896708e6 0xad40ad87f3145a 0x20ec3ee81a91026 0x122c54080ad0c5e) (w 0x88c02384f9098e 0x5bc0b9803105d6 0xebc2b340318092 0x17c41698a070ce6)))) (q (q (q (w 0xb2402384bf015a 0x88c1d1803107aa 0x1a40f0403185d6 0x2fb42b386b70012) (w 0x27dc1bb8587090a 0xb2458a8b170be2 0x12c427c8d2907b2 0x180402383a30446)) (q (w 0x1260568031140e 0x155412e8c0d0ee5 0x13f42e086e90b8e 0x274449784351996) (w 0x524344868b1442 0x33fc3f987bd100e 0x18bc32682cf161a 0x9420d4c0ef008e))) (q (q (w 0x6d614b88251942 0x28345c483f10351 0xacc0da83af008e 0x18b413581750336) (w 0x180c30685a90b5a 0x180441f85950bfe 0x15a41468645081a 0x210418a8313162e)) (q (w 0x291405685f113fe 0x66e02380310092 0x6a62a181af0c59 0x6de3f987bd0299) (w 0x1014004806702cd 0x5d413882f90852 0xa340cd87fd0352 0x291405685f10c8a))))))))) (q (q (q (q (q (q (q (w 0x66e02380310092 0x80661582b10c59 0x8040ba81af185d 0xec4012422f8b6e) (w 0x25c002809d045e 0x15044f584830816 0xdc418b89590b16 0x29140cd85ff16ae)) (q (w 0x12402380ad0062 0x81414b809a845f 0x48c41289db0fe6 0x22102c0ef1432) (w 0x8bc23e82050eba 0xc5c4ac85410b6e 0x27ac1b8837906ee 0x17fc301819b16ae))) (q (q (w 0x66e0188049015a 0x3c435e8c290fb1 0x20940a6809b0d16 0x1ac4e187f30f7a) (w 0x17fc42286030c9a 0x18b415882970c7e 0x16dc11680630012 0x18e40d48175097a)) (q (w 0x15043ae89590b16 0x66c4a083db015a 0xec402480470062 0x18b40ba82b1004a) (w 0x162c31c875d0352 0x25044ac83db0a82 0x2b401880490336 0x11841114025808e)))) (q (q (q (w 0x25dc673403192de 0x8b40b88009180a 0x19c0a7806b0906 0x16c42c5899302ca) (w 0xd34494803106ae 0x11c258835108c2 0x1c92024c02508c6 0x2d44cc882505ee)) (q (w 0x8b40368171000a 0x26e10c8047100e 0x2b608c81410905 0x1a40ba82f90012) (w 0x55c420809b044a 0x264c25884630092 0xd3449485690626 0x162c019837906ba))) (q (q (w 0x11c1a883570b62 0x382019c0250062 0xbdc41281751332 0x12610c804705f2) (w 0x12f402486230c89 0x162c1ae85691326 0x11c1a883570b62 0x6da024c9750062)) (q (w 0x1240b4409b8c9a 0x119c1a689291082 0x941a8803312ea 0x25d40d783668067) (w 0x14340198bce8093 0x11c189834d0062 0x1eec4dc4033804a 0x11c4a083790136))))) (q (q (q (q (w 0xdc422f8033062e 0x2be440340b5804a 0x2d630180b48283 0x2f220cdc14b0fe5) (w 0x1a24510855309fa 0x1804420883f016a 0x20242b4837706ba 0x940198371062e)) (q (w 0x53c0b240b5808e 0x2d44ba8a6f027a 0x301c4a084230c8a 0x941b883170836) (w 0x1f0a05ac0470066 0x17fc5ab41af9266 0x88c258845b036f 0x2d4023802512de))) (q (q (w 0x106c5c7840a840b 0x944a08a0d17da 0x81405a80470066 0x1ff45f68008845f) (w 0x8bc4ba84b11552 0x2d602380b5040a 0x1fcc537897b0f85 0x1934031806115ba)) (q (w 0x11c48b80250876 0x8164ba83dd0066 0x16d2117c3fb1259 0x16241d0815f1812) (w 0x8ce48b831708d6 0x211440988bd045d 0x2943028609046a 0x25ec3f9814f02a2)))) (q (q (q (w 0x106c212845d0f86 0x193410280090466 0x2d441d80250876 0x1cb418c8aad1552) (w 0x25d41ee8033008e 0x2ab461c8316814b 0x292102c3dd08b6 0x1dc209ac033026a)) (q (w 0x1ba4084810b0022 0x26841638bc311c2 0x1d2c3a28677125e 0x18bc412810f038a) (w 0x211427e83fb008e 0x11c19f883f1082 0x21141da80250876 0x42616f80b51076))) (q (q (w 0x1ef404d89310869 0x15a4084880700d6 0x10ec30186451012 0x117c5d888910c1a) (w 0x27ac211840d07ae 0x21141fd81350c02 0xcc05282051076 0x17fc05a8047004a)) (q (w 0xe8c164409b814a 0x94111845b1726 0x25bc300809b12de 0x4e403c409b8136) (w 0x2fc05d8011021a 0x11c42ce81c5038e 0x15645e188e108ee 0x286c38287130aa6)))))) (q (q (q (q (q (w 0x1dac3b387690d02 0x1702052c4fd07f6 0xfec27e80a51196 0x1f0c1cb8ab3108a) (w 0x210c443846514ba 0xd7421d80470446 0x294405a883b0f4e 0x29601980250136)) (q (w 0x18a42a182750c91 0xf5c2c4831f0b62 0x2ee05a8025008e 0x294405d80b51595) (w 0x80c012809b0066 0x2962a6883f014a 0x2ee4b7854f1595 0xcc023854d014a))) (q (q (w 0x88a052c09b016a 0x2ec418b896f08b6 0xcc012804706e6 0x1ac07341098136) (w 0x1f0c1cb8ab3108a 0x11c111846514ba 0x294405a883b0876 0x201c01980250136)) (q (w 0x19340848841014a 0xe45ee8382814b 0x26c52880b5008e 0x2940848033004a) (w 0x42405d809b075e 0x26c05a8033008e 0x2ee3008974814b 0x1de43f940e7814a)))) (q (q (q (w 0x4d607e8107021b 0x11c3228609113d 0xc540848aca840b 0x11a05ac09b016a) (w 0x1dea084c96f15ba 0x16c429f81090442 0x29bc52883970b6a 0x11c4b7846b07ba)) (q (w 0x29404d8033004a 0x29430080b501ce 0x3cc48d883a804b 0x2112019c04701de) (w 0xe5c41d8ab31146 0x24cc18c83b306e2 0x1f743f987c30066 0x10ec023864d14ba))) (q (q (w 0x58c0b0815d09f2 0xc54235409b804a 0x28cc5d740a58622 0xc5c03e8d42816b) (w 0x42602e880681cf 0x15a423f835d0d96 0x2b3418c81ae845f 0xbc441287e1045e)) (q (w 0x108c20d864505be 0x162c0ba80e70626 0x2945d88841016a 0x26c4b787f31aa2) (w 0x57427c843b008e 0x26e012816302c2 0x2024012822f1049 0x108c32282df1082))))) (q (q (q (q (w 0xe41c18c0701de 0xc545d8809b0bca 0x11c27c841b0626 0x15c00440a592de) (w 0xe0c0528a19016b 0xc5420d80391762 0x25bc02385e5004a 0x264a052c09b09f2)) (q (w 0x25bc052846b00fa 0x296012816309f2 0xe5c41d8ab31305 0x10d402385e51a52) (w 0x19344e4868b125e 0xc5c0b087dd0066 0x1f0c05f846108b6 0x940ae87f302c6))) (q (q (w 0x13e404d80a50876 0x120c077822e8067 0x180c02d87bc8137 0x29621d83f1086a) (w 0x24bc052809b1595 0x2e4c1ae85530e8a 0x20942c4856908be 0x211427e82df16ea)) (q (w 0x20fc2bf88410bfe 0x5d461586450c02 0x355c02383a50b16 0xcc4ba80250446) (w 0xe420280b48137 0xc5c556831f0852 0x26c31685410b56 0x191402482710c02)))) (q (q (q (w 0x162c2c481751856 0x25d41118d57074a 0xce02380250066 0x941f083df0445) (w 0x201c56b83628093 0x18fc31c82270c5a 0x163430085b711ea 0x250425a854112b2)) (q (w 0x25d40248025008e 0x18b204dc2230b2a 0x18fc2d5829306c6 0x89c40385950afe) (w 0x8a40ba8c2b0c02 0x11c024809b063e 0x25d411180251aae 0xe0c0f089f8814b))) (q (q (w 0x17fc01c83950a0e 0x2944ac8b3b155a 0x8a411381750c02 0xcc023809b063e) (w 0x941118d570092 0x323c412409b92ea 0x15c56b80091332 0x1434028835d08f6)) (q (w 0xc5c420834d179e 0x15a42c4857f0c7e 0x16340ba8219008e 0x201c4ba8d570842) (w 0xcc04d8d33044e 0x15e11180250092 0x26c02b86250b61 0x15e02489750446))))))) (q (q (q (q (q (q (w 0x34ea04dc07d0b69 0x15fc566834f00fa 0x12c401289170136 0x12401980570986) (w 0xcb45e4407d808e 0x2724344896708e6 0x20ec4b7848b0c9a 0x5743f980f30f86)) (q (w 0x1f43ee883b02c6 0xcc02b84b1098e 0x960248025008e 0x2c8438140339072) (w 0xc845858b590ad2 0x10643b2404989fa 0x1d144d0846f0dd2 0x10ec02440578aa6))) (q (q (w 0x20ec5e480330446 0x2f745ef404992ea 0x1abc471407d9282 0x210415d810f0e96) (w 0x2965dc81688137 0x2d9425e84670446 0x11c1898311004a 0x8644ba809b100e)) (q (w 0x1f44c980430ad2 0x11c42080490bfe 0x20fc1118975004a 0x12431288f48093) (w 0x1261118975008e 0x23d456f862904f9 0x88c4ba80470afe 0x16c4314831c8137)))) (q (q (q (w 0x2f22073c22312ea 0x25d421d883b1616 0x6fc349410f8066 0x2af42aa81a10e72) (w 0x231450d85130a32 0x1ef456b8b8a835f 0x201c0d78703086e 0x183421d8257014a)) (q (w 0xcc19082230b2a 0x11c5f08603066e 0x25d42ff884509fa 0xfc3ad40a59082) (w 0x267c11281af83ca 0x2d9431f80a502ea 0x15a401286030bfe 0x88c2c4845f0b16))) (q (q (w 0x2961898975008e 0x7862f5863916c9 0x43c03e80a51325 0x26c42080e70ad2) (w 0x11c41f8049104a 0x18041118975004a 0x8fc3b1404992ea 0x2e9a03ec64d02fe)) (q (w 0x88c02388910b5a 0x20ea04dc04912ea 0x20fc42280a58236 0x11c58e8ab30112) (w 0xed4019822312ea 0x210408780808113 0x15a402383e51762 0x224404d89750112))))) (q (q (q (q (w 0x294c02482230876 0x2dac1f2841b1762 0x22441118025008e 0x19340cd40898092) (w 0x2c343da882481cf 0x1dac348867701ce 0xb7c2ea84fd0b82 0x190442083f101de)) (q (w 0x2cfc23f8b89099a 0x21141f6839d1826 0x11c11180250bfe 0x20fc28380a512ea) (w 0x17fc1ce8845163a 0x9404d808907da 0xcc11189750876 0x1241a88891076a))) (q (q (w 0x89465481748137 0x88c4ba80470442 0x2945ed85b2814b 0x201c04483ed073a) (w 0x12444883510136 0x9402389750446 0x174c5048bf28093 0x26e27b80488113)) (q (w 0x39e3e180c31025 0x1b0c40988bd0509 0xc8407384370e0e 0x8d43028607107e) (w 0x108c21d864d0112 0x2ec4019845d0836 0x12422d8047062a 0x14940028330821f)))) (q (q (q (w 0x14fc2db81a7040a 0x155c0ba883f0376 0x15a42c582f11616 0x4d44128b2b0c8a) (w 0x286c4b3847701de 0xc4c21d87030dfe 0xcc1b2809b0846 0x21141fd85091082)) (q (w 0x2ec4529883b021e 0x9421083150836 0x46e024845b008e 0x11745e1860901cd) (w 0xcc08d8b59107e 0x20ec08788450876 0x108420d8bb114a6 0xc540248047004a))) (q (q (w 0x7c40f682c6821f 0x69e2588b648237 0x259c595848b08e1 0x2c2c1fd86ff0ad2) (w 0x69c41d836516b2 0x12421d8047107e 0x81642080251072 0x204a117c4c316c1)) (q (w 0x2f0c38386c3050e 0x18240bb88bd01ce 0xd340d385251076 0xc5c537850906ae) (w 0x19341178bb1040a 0x43c21d8025008e 0x29740d3c049108a 0x130c5ee42058092)))))) (q (q (q (q (q (w 0x69c04d8047040a 0x142c38041a78092 0x16ec5e4810f008e 0x8161ab809b034e) (w 0x81441f853f0715 0x11c3238a1d0136 0x24ea102c09b0b62 0x20e421d811d0642)) (q (w 0x8ce0d38813004a 0x8ca128c2191325 0x29bc3e188070c0e 0x69c02382050b12) (w 0x43c18b82510092 0x8ce02382050b12 0xeb41dd83690151 0x1f0c3ee8025127e))) (q (q (w 0x1c1c38186831202 0x22f407387a70866 0x181441f86070642 0x191404482f907e2) (w 0x8940ba85ef1422 0xd5c1198cb91326 0x162c2c48a6f062e 0x43c21d8841040a)) (q (w 0x2f240128839008e 0x2a602481a70b76 0x96429f82070c8d 0x1c042bf88f51a72) (w 0x43c04d80a9169e 0x69c2dd8bc9008e 0x1c1c5a8828a8137 0x22f407384371796)))) (q (q (q (w 0x20ec32686071026 0x124279809a8153 0x43e2ff896e8137 0x18044b741a78136) (w 0x21145148080840b 0x26c4b7843b034e 0x3394409408186ca 0x81e5808432834f)) (q (w 0xc418b84c31775 0x11c4b7804908b6 0xc5c26181b70136 0x124018896f08b6) (w 0x11c04d80811076 0x130c2c28ba68103 0x25bc22d8317008e 0xcc04088410062))) (q (q (w 0x1f0a018c0490136 0x1c1c3488ad902c6 0x1f745e4864d1786 0x126111896f02c2) (w 0x240421a83f30751 0x1a34191831b125e 0x19340a680b10d16 0x210c02487a7078e)) (q (w 0x1240678cc08093 0x58c3d3404992de 0x17fc4c184388103 0x1a2c497820504f2) (w 0x58c3e180bf15b2 0x9432681610fba 0x9e204dc22312de 0x9407980d30c02))))) (q (q (q (w 0x26c3d3884312de 0x1c5c255847281a7 0xd7c52586d50202 0xc8c4b389010752) (w 0x2c4344868d0856 0x2fc2258441029a 0x34c3ee815f0f86 0x2a04023862f0c9a)) (q (w 0x210c1e380490446 0x10e2024c09b0f4e 0x34e1d3809b927a 0x18044098279019e) (w 0x12141f8835d0c06 0x20ec4b780250906 0x12447984f9076a 0x88c023862f1502))) (q (q (w 0xfc45f440f38062 0x9e4067806f0dbe 0x9430186011026 0x13e41da883b12de) (w 0x18bc540804911e6 0x3bc1118031008e 0x53c3f9404981e6 0x39c069406f8092)) (q (w 0xed4300860304f2 0x1243f9835d02b6 0x25bc01884f9004a 0x12c4037848307e2) (w 0x37c0470446 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,1188999232510689289),(13,9150620989088540393569),(14,63),(15,87419563778139),(16,1008923428546789520),(18,1695873),(24,1777793),(25,1056846),(29,129207784136843),(30,76170997623352613229904026),(32,516155),(33,1121528814205796553),(35,2064513),(36,131950053023775),(39,74962256289190918019350625),(43,506360767446465011121712687435460838506523),(55,1080984320716316751),(57,4722884447410435112986),(58,3025581314149223448598),(59,9335137998014946705584),(62,21436154476303134535663187721095340074),(64,15100747792),(66,97318524297328),(68,9150684072475383972018),(71,28110587807869520008265734),(77,184173701152790),(80,1058470171944280203),(82,8707872130065598111873),(83,851248505401106459),(84,337600654368627544166969641801722179960902),(85,136355885326525),(86,8117553784115227156620),(87,1504317179809054790),(88,4759620302422661128214),(90,113809252556938),(91,132503029792784),(93,15503982721),(106,10536878104),(109,1008902534470008984),(111,74961887142613322904313953),(112,132503030800430),(114,284758551638698843234070315087),(115,12215058455),(116,79172421165135),(117,9150688575525389566132),(123,1914088672417505359),(132,13892722734),(134,15099740188),(135,16309420161),(136,851282596570955932),(139,8670987648569691218088),(141,1414190210337841178),(142,1990758),(151,837756402579759239),(153,109415387251655096578826282),(154,123701165514779),(155,113811198722186),(160,792727003308638254),(162,995415378242396298),(163,1499238),(164,1288063580369010710),(165,157234323775514),(166,157234323775510),(182,220455571390504),(189,31131758528153741401669642),(201,12215263399),(202,119857237205085),(203,4665464295148688608783003817214086),(204,15100747806),(205,157240766480410),(207,12765561280205473407007),(211,933942),(212,9187577559522083471529),(213,128658296430691),(214,8597218666330316988586),(215,73148646149302695549567147),(218,4908922549542187450466483064209520),(228,13355924648406880313355),(229,1360182749138649126),(230,32038452888361113923944458),(240,5132066197918887998685253174149324),(244,31435871654542306642878486),(247,61147003124512628533347499552801423432),(253,184172358656026),(256,75264192569185943292158081),(259,4280162592939739594822),(265,8043492070650799120522),(273,16107962497),(279,9335169527061703041229),(280,7505387898412236316570225952514146),(283,11585118260682304167978),(286,93694038682141518159069203),(290,4243124977508542398470),(292,4908922549542039583741427319242799),(300,1139543212648267957),(305,63140926257734053179022696360545189960),(308,134702725243050),(310,576510784243490845),(311,139104060121269),(313,75264561540101164989128888),(316,15436726343),(319,1099002567986659442),(325,1099002565838463059),(326,139104597278893),(327,1990710),(329,15704924331),(338,299606879753503323454850826265),(339,467997858884264306003884032134),(341,6936818045460759527558),(343,9335169526511208620205),(348,9335174030111037685965),(352,7505387856700126030729720984199195),(353,1414163272303001642),(354,1414163272303001626),(358,8117553796212002873523),(370,14314948153214964662301),(384,1062978719844016335),(385,76473487157030168680571050),(386,157236270161951),(390,123705729425497),(391,220457719136328),(399,76473745654661373580927152),(404,103375185313602399072010312),(410,38552277366824368913276026352047358086),(414,136901614207129),(420,1842129481918308362),(426,9187564045975697391823),(428,8929070911222122463402),(433,616564870210915885059058565167),(437,8486322025807343861928),(438,32039633624114613744893979),(460,12214452287),(466,8892393614000302391425),(468,183623811194954),(469,183623811194950),(470,183623744045126),(486,2596455474971368998528150712025150),(503,8855450582408893153424),(505,3357681263619953197062),(510,186372858675272),(512,103375628089504463544025158),(521,921139219441970303187357696050),(537,188022394601542),(538,188022394601494),(539,188022394503190),(540,188021991850006),(559,136903761952921),(564,136354476007629),(568,1558296054712647754),(571,1558295504352788506),(579,990912328102002771),(593,114852675792889122365546525),(595,29017651170518961222123548),(605,121510733349021),(610,13429788193594314203180),(612,139103053611165),(614,1139540462124204220),(615,1135028616763613340),(617,1139531116342124698),(618,871585959134056323021737558113),(619,1585333595798102089),(620,8670987648019868377263),(621,4722776353870606458911),(622,12765628834200420605963),(623,183625354698826),(624,396355253806817306),(625,576504186167091222),(630,1585337444088905816),(631,871584748658467005222938746972),(632,1585337444088873040),(639,3911169165217732329512),(640,117581244339748101895807014),(646,1085484072322023622),(655,1049465718582927530),(664,36573880323514957748928556),(665,6936818045462168944774),(700,33853944816841031007174696),(710,1121528812594897041),(711,1080994218401956011),(713,9298240006267967209642),(720,13577348635934797389872),(752,9150593952648576835612),(753,126451555590243),(763,1080977169931051089),(764,42041866003515193329132112970132127888),(766,132506252378321),(777,70730241049204429214081162),(794,63140926257732844179407098236942032968),(795,1094495119531794579),(805,544988887400448062),(808,28992077886),(815,213856219643910),(816,100615985488010),(817,216055242899462),(818,218254266155014),(819,9335174032310597722319),(821,224851335921670),(822,224853617901608),(823,1914089222441615402),(824,1058448728716075162),(825,9335151511563212128460),(826,3514655),(827,3547451),(830,3350797),(831,3514641),(832,3547409),(834,13208918152119367163951),(835,12766200861180406939674),(839,6973693518111768363158),(840,3547423),(842,1085496717511073962),(843,216059672625224),(844,3187043),(845,3099395317540793450536),(848,1139544862318362829),(850,123709286916303),(853,4722830387719816208426),(855,3547439),(856,1058448728715944075),(860,13909362977973501091862),(862,3449143),(865,3547447),(867,4722884429816101527578),(871,14020088512500852293692),(872,3187015),(874,218258695880776),(876,3285353),(877,3318109),(878,1824026575072108616),(879,157233854013466),(880,224306009833544),(882,138548934877277),(883,193522167455824),(887,120410617364555),(890,4722848418062922276926),(891,3514703),(898,3514711),(901,986391133134340230),(902,3394610782212584628246),(905,3514715),(908,111227595520068409375907920),(909,563003285842886718),(913,71031291808897980798419078),(915,986403780672577675),(916,8634008574435555270803),(917,1139534415280079048),(918,1085491219147604166),(921,9335169527061367455956),(925,75264524637605818181296335),(929,1094477526070542490),(934,132506990485703),(938,123709890977992),(939,1062978718233141423),(940,4722776353871411855422),(942,1044953874766045319),(946,35063092006408789468790858),(954,12322906983029065515087),(958,3449191),(960,233651523108934),(961,7708172398800220013494626989596701),(963,4612231017210392854588),(964,576493741612023834),(966,13208413754460270772294),(967,1139539913509036205),(968,4722929496601989447742),(969,28186771518),(970,28455206974),(971,38689869442725882091921470),(972,38689574245281106435366974),(976,1085468127255675049),(980,138554573062273),(982,8265069165717538734161),(985,626472622208528154501192302766),(988,6899911046515867771027),(989,990912328840241299),(990,100066162573335),(999,13651108587333000847410),(1000,1504264404861722703),(1003,1090001416717295821),(1012,76171219020328988810018988),(1013,614091105900292572028834799814),(1022,120960977592459),(1024,129205167022126),(1029,9150670557278186627245),(1030,76473450479738993235148974),(1035,76170370235846239772459062),(1041,1085496717980688557),(1047,1062978719843835950),(1065,7505387898413048040905252072546458),(1078,103372086810108639601950742),(1083,8966171583096624423118),(1089,1135030259722166361),(1090,38690090848697359949873208),(1091,131951059410991),(1093,1094499518719279258),(1095,95667176218673),(1096,14832836817),(1098,102816753819818),(1099,9335137990317962666160),(1100,11437733490063571353655),(1101,3449209),(1106,38690090862204860565749816),(1107,1053957225595887754),(1108,916142128071627735384957280306),(1109,13872496542763753201752),(1110,28723642430),(1111,576494839244472342),(1112,70372905181206),(1113,27717009470),(1114,4722911475605067776056),(1115,1058470171273437386),(1116,576514084792107070),(1117,576514084523606078),(1118,136351656902713),(1119,9298244509318174343337),(1120,8855148803293056737310),(1121,4722911482202137542712),(1122,3481959),(1123,38689869460746876463071270),(1124,4464634545523806371902),(1126,38690090848697359413002288),(1128,1661872246186188808),(1129,91277699689437103546294314),(1130,2287612463763440263194),(1131,1585329197751664657),(1132,1139543211641372845),(1133,10603716663),(1134,12215107647),(1135,113643749973274493660364825),(1136,1540294300586934342),(1137,1360145915297792047),(1138,1396146674501730335),(1139,1094477525801844870),(1140,14020088512500382261301),(1142,129758144053387),(1145,121504357154906),(1146,1139543212648366288),(1147,1139543212648317130),(1151,3514721),(1152,3481935),(1153,2744623),(1156,3416379),(1160,102814874558598),(1161,9298240006267967250602),(1162,1013431426891784399),(1163,139103322218696),(1164,10671595544),(1165,1139531116141191322),(1166,3481903),(1167,113810124980358),(1168,544988887132012606),(1169,990912329109119178),(1171,2810167),(1172,1058466322915647686),(1173,120407194820742),(1175,3449175),(1179,1666395641519816795),(1180,576517380843634735),(1184,139103053766856),(1185,1117015865104736310),(1186,11437499272096421175334),(1188,213310893555784),(1189,990912328437547147),(1190,576514084792041534),(1191,842269349062525062),(1192,102815008776326),(1193,1058448728581857446),(1194,10671505486),(1196,1121528814205788361),(1197,1062978718233223343),(1198,1396146674501828639),(1199,1139534415481421978),(1200,1585337444088905808),(1201,3383631),(1202,2892111),(1204,9335169527061702738093),(1207,16644964481),(1209,2951834874651158503450),(1210,16644833409),(1211,1053958323832209555),(1212,62871780463815627174445190),(1214,1139544312227045589),(1215,1035947768780996691),(1216,716158658924912719),(1218,16242131027),(1220,13208413754460270542886),(1221,1139544861244612796),(1222,120410617782426),(1223,8634085096041432768608),(1224,9150670557827942449320),(1226,3481969),(1227,1135030266030686301),(1229,129206173802669),(1230,100954604024655382099796042),(1231,8929070911221921120426),(1232,3449203),(1234,9298244509318241452204),(1235,623996742093032377855052742828),(1236,623996742093032377854448730280),(1237,10537345054),(1238,1085496717645291693),(1239,846779546028294303),(1240,8634062630277010899082),(1242,7140032177226632345236223594332257),(1243,833263249520951440),(1245,1135028614817284268),(1246,8486484158686758821927),(1247,76473450479738993033724076),(1248,102816753819802),(1249,986399381686542483),(1250,8633918497494601515146),(1251,37783101309046415067316241),(1253,1918659564040838266886),(1254,32340684347767820887670790),(1256,3416435),(1257,1035948324778795213),(1258,34760454700612563551961138),(1259,138546586230899),(1260,13651153631026661179442),(1263,9298167940976408625341),(1264,76170591763467142023053466),(1265,102261762416683),(1266,990912328639144095),(1269,132505379938511),(1270,4612231017210124419128),(1272,13208332681419029930031),(1273,129207783759915),(1274,72846488503903778604712080),(1275,15772434571),(1276,1139543212648317098),(1277,1139514622124327080),(1278,139102985822269),(1279,1139544862318485724),(1280,129207314767950),(1281,123153356161078),(1282,995365892903272510),(1283,2040035),(1284,1859767),(1285,9298240005718076661856),(1287,563003285909995582),(1288,139102986346675),(1290,139100906021032),(1292,990912328639144083),(1293,3481963),(1294,139104060407989),(1295,11585073225236054728730),(1296,3416427),(1298,1094495670428672202),(1301,1103514961828012178),(1303,27717009467),(1304,4722848401019082522671),(1305,1085497268072218825),(1306,1044962122311188519),(1307,986391134678106271),(1308,1085495068646342832),(1309,1612416766616289350),(1310,15100796952),(1311,13892837422),(1312,73148646149313139567640714),(1313,1085491220020134095),(1314,9335137992516986142927),(1315,4612122917624525439038),(1316,1058466323049865370),(1317,27506161805062804009533446),(1318,1090000317541212365),(1319,85770296074299),(1320,121510599155912),(1321,8634067138824709456076),(1323,1080963428250878096),(1324,9150670557827942711496),(1325,851282596235452572),(1326,136904298930380),(1327,4722645732437975711782),(1328,1135037413930541228),(1329,986391685037965471),(1330,13356005721448725102666),(1332,13355924648408021327914),(1333,1139543212648112304),(1335,123709622419609),(1336,132502963167313),(1337,70727916245988002899673119),(1338,9298244509318241820880),(1340,1008927827197239452),(1341,35063091961364546388115530),(1342,1139539913509396685),(1343,1139539913509298381),(1345,576493191252230170),(1346,12987070839973862924305),(1347,8486322008206566809616),(1348,108211921663782136115421254),(1349,4722776344524556066838),(1350,8965964399368870273158),(1351,27918336062),(1352,4722929486155286560797),(1353,8670987639222433071242),(1354,73450877460084016599351430),(1355,8707921672962785788108),(1356,76171182131347190535807180),(1357,91282533493058972573630511),(1359,4722645736836559159318),(1360,4722911452513108901913),(1362,114363102478471),(1363,2914918868505602547738),(1365,1585329197751697487),(1366,1035942277397692616),(1368,23690477630),(1372,1540279456575709215),(1374,891425031574052344718489616454),(1377,76473708761182573486997692),(1378,1139544861982859464),(1383,9298244509318241714380),(1385,4612194984016132833342),(1387,128654538801323),(1389,76171514199766513923891408),(1391,1121528814205796521),(1392,3039567),(1393,1508769654561849426),(1398,716134469601992783),(1400,1139531116543705242),(1401,1139544860908806301),(1402,9298240006267967611082),(1403,1540284404378034201),(1405,1085481323140030609),(1406,544980639049572377),(1409,1062978719843836079),(1410,76473450479738995181469900),(1411,200666509836360),(1412,1504253408134668358),(1413,34760602292582301121052751),(1414,990912328102273183),(1415,1058466873409667279),(1416,4381495706021261461097490666356870),(1417,1824007878944710662),(1419,9335174027361318961352),(1420,120960976576587),(1421,1612345848116297807),(1425,1062978719844114637),(1426,25390357139784017641619466),(1427,7627077366491404415415201427030088),(1428,76473450484245341574242449),(1429,9335169527061367455961),(1430,940872213253382008009491488797),(1431,132506990485680),(1432,73450951463264434129682638),(1433,62476312257366017395436919340032163912),(1434,76473450488742895968469198),(1435,4722888963654916128830),(1436,130305953980587),(1437,1139547610761617589),(1438,4722875442959758254142),(1439,1085496717980950733),(1440,1630361895557636173),(1441,198465338834984),(1442,38689869460746876731506730),(1443,76473192009122789901680778),(1444,132506990739537),(1445,73146911988722182323912850),(1446,8929066404872709161106),(1447,1139543212648243401),(1449,3800389610588757950511),(1450,86870009036822),(1451,1089992070801293514),(1453,8929278090550621724846),(1454,9298244509318174605513),(1455,120960977158219),(1456,9335169527061703000269),(1457,1072082975572384044922563665937),(1458,73148646153823889913397452),(1459,626470808782878213465190285513),(1460,1085496717980852429),(1461,132505379938449),(1463,101716906614956),(1465,1139539913106481325),(1466,1139547609687875765),(1467,183625354707023),(1468,23287824446),(1469,1139540462862180509),(1471,9335137998015416770772),(1472,1499256),(1473,12483739711),(1474,130306826453197),(1476,986403230916870298),(1477,986391685037899935),(1478,1139544862318100653),(1479,76473745663681217957617864),(1483,13892731025),(1484,1103511116020621519),(1485,1121523865061097589),(1486,986399382491603098),(1487,13651153627726985224245),(1489,129207784562827),(1490,1040445877025063113),(1492,19193585695),(1494,76171514199766512648708300),(1496,1139543212648243404),(1497,1288079525166899231),(1498,9298244509318241714379),(1502,11745353806),(1503,235851150311446),(1504,626472622208523650349258932396),(1505,1540294300586934294),(1506,1504264404458922058),(1507,111225898316026437949849648),(1508,2039922),(1509,3394610782213591580694),(1511,9335137988668561154249),(1512,94909975052706117683920943),(1513,32342566118351713591754831),(1514,9335151512112900833489),(1515,2974031),(1516,8892375600151817486536),(1520,1139543761330069661),(1521,986403780672577695),(1522,102816485294234),(1523,1139540463198052540),(1524,157785422086166),(1525,1058449279075868826),(1526,120960977551507),(1527,8633913992795529773222),(1528,120411087610010),(1530,1540287702913114134),(1531,8670987648019868237962),(1533,139102986313901),(1534,103366643761299),(1535,1139543210836074669),(1536,1288079525368029213),(1537,136905037275306),(1539,1139531116342476954),(1541,35063091988392191936053318),(1544,1950092726733496362),(1546,1135011021960085660),(1547,1135011021960126620),(1548,114852675792886373519163437),(1549,8929066404873044705419),(1551,1013430327178821832),(1552,1058470171944542378),(1553,13651113095329869160503),(1554,1612416766616289318),(1555,1878064824006098994),(1556,11437499272096421175318),(1557,134705208270977),(1558,76171182131347188388020378),(1560,71637525817823699488276651),(1562,1139531115805270173),(1565,133055739748498),(1566,12987084341976249262157),(1567,128108541304966),(1568,126458401448070),(1569,129207784546474),(1571,11585118260681968443421),(1572,1135026959375073342),(1573,9298249013467222335693),(1574,1288072928298262554),(1578,113257281757265),(1579,1288063582248099869),(1580,17531121683048928624328710),(1581,11745353874),(1582,846779546095444138),(1583,846779546095444141),(1584,846779545692659851),(1585,9335169527061300076717),(1586,9335169527061367193780),(1587,1139543212648366256),(1589,96217938935946),(1590,1504258906900783121),(1591,10671562848),(1592,10671505454),(1593,1892466),(1594,8080516178031825715357),(1596,842273747646120104),(1597,1121528813467541680),(1598,10671562780),(1599,15435685959),(1600,16308101191),(1602,101716571013289),(1603,73146911988722732079726738),(1604,1139547611231781052),(1605,927841585709244470),(1608,71032730812578761746538634),(1609,1058470170803527855),(1610,1139542662825058485),(1611,623994626140594960057253593254),(1612,1085466478122492072),(1613,132503232192687),(1614,1085496717980590253),(1615,1058466873409249419),(1618,1085491220020134100),(1619,1139544862318485692),(1621,19261292606),(1622,25569525822),(1623,4722848400468722704410),(1624,13355929156955920621615),(1625,11142342353119804121105),(1627,139104060145757),(1629,1116992773347287094),(1630,16644243545),(1635,136354475475033),(1636,1080981022584717456),(1639,12281716825),(1641,9298280541963685331113),(1642,102816485187731),(1644,120406858768467),(1645,108203104088588605979025455),(1646,9298086833846011830353),(1647,76169927396920719559073873),(1649,114852565094406981922807837),(1650,1499250),(1654,9150404784419448447030),(1655,13872496542763753201720),(1656,1058449279075877039),(1658,8855148803289835233310),(1662,12618117945200270843926),(1663,8080516174183870578843),(1664,1035941174596657182),(1665,11437526291494759424041),(1666,1139513522210095258),(1667,846779546028318867),(1668,8486430115490425069607),(1669,8265123242997524987979),(1671,12323479010000729931855),(1672,14020088509750865256508),(1674,8744598960837414461610),(1675,1837537373954220104),(1678,1914089222441812010),(1680,1058466873409659027),(1681,1058466322915647623),(1684,1035951624051876045),(1685,9335137998015349260457),(1690,1089991518897520779),(1691,1085497266528452713),(1692,1139543212648169648),(1693,1085495068646301872),(1694,129206173704365),(1696,1085497268072161425),(1699,1085495617529675945),(1701,103916399558813),(1702,623994626214584604382704558251),(1703,1049431081818857606),(1705,9298001285247925452954),(1707,1121528812259319953),(1708,10671595536),(1712,9335142502161846821044),(1713,981871590655615122),(1714,35063091929821754662772762),(1715,596758433823993266230007300240),(1724,98967926169768),(1725,128105185681579),(1728,1139514621117661341),(1729,9298275989428407902297),(1731,1504264404861575185),(1732,76171182140359338062487722),(1734,71032730817082911062605962),(1736,842273747645841542),(1737,9335110970919221846163),(1738,9150566911255912357917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3324037810f16ad 0x11c25884f902ba 0x1fcc1118031004a 0x13f4571406f8092) (w 0x2dda069c3fb0eea 0x10e438180f39202 0x1e9c1e3815b01ce 0x9e441f86031086)) (q (w 0x21141fd80250c02 0x1243f9815d0bfe 0x1bc41d896f0446 0x1be0ad80e68093) (w 0x16c2058c0cf0161 0x18842fe8ca50c72 0x32f421b410f8be2 0x13ec28987350e0a))) (q (q (w 0x17bc32182670516 0x7a440382af02ea 0x22f407385270a8a 0xc8430385b11026) (w 0x329448b8a33107e 0x56c422897d0bfa 0x2f244ba80470062 0x2ca0dbc04907f6)) (q (w 0x10a404480951422 0x1afa0f4c4bf0bda 0x10b445e828501ee 0x141405486071976) (w 0xd94236864d0a16 0xc4652848b1082 0x22411a89750092 0x329431c811d07e2)))) (q (q (q (w 0x55c0ad857f03d2 0x6dc0188975108a 0xfc41fd8bc9008e 0xfec4228c810092) (w 0x319c28d89908113 0x7d40b78bfb13f2 0x15fc12c8be705fa 0x329427c839314a6)) (q (w 0x55c258847f13ca 0x9402389751076 0x2f5c5bb40a98062 0x13f416e81bb0aaa) (w 0x217c42e8121012a 0x9c452982fd0166 0x19144ff85690b16 0x17f427a84290c82))) (q (q (w 0x55c01283b507c6 0x2a408786011792 0x1240ad83f10112 0x13e2059c0470062) (w 0x139431780b311e6 0x2ce04480470062 0x2ffc0fc858d1acd 0x287432385f105fa)) (q (w 0x2cd401280470c82 0x11fc24189e5022a 0x18b207bc047004a 0xc40238c2b04de) (w 0x18045a9883e836f 0x12411281e9900e 0x13f403e42058432 0x210430081c5107e))))) (q (q (q (q (w 0xea203ec807108a 0xd74111c5c315c2 0x1f44fc856509f6 0x7e40f986430baa) (w 0x8fc10281750442 0x2cbc40983b50432 0x211441286030086 0x25042a081b70bfe)) (q (w 0x2cc023883b01ee 0x1241f880890152 0xfc0eb89b08467 0x4a424482f51716) (w 0x1c01f8c8684a3 0x29ac1da820484cb 0x204c13289b111ea 0x122412881750c06))) (q (q (w 0x940db82330252 0x3dc4a085410bfe 0x22405480b31076 0x8ce023804907e2) (w 0x12e401280390701 0x9246384267808e 0x12240918129104a 0x18b4301829704ce)) (q (w 0x8cc2bf86390c02 0x3dc4a085410bfe 0x2a430680b31076 0xc402383f10112) (w 0x31c2044c0490b2a 0x79c300862d06c6 0x16542c5863f0c72 0x11c4ba80310a82)))) (q (q (q (w 0x190c2ea807c8167 0x8140ba81f90442 0x2cbc40983b50432 0x2cc0db86030086) (w 0x3dc4a085410bfe 0x48c02389750092 0x2ce0948825024e 0x15fc119ca070ac1)) (q (w 0x25d402484890166 0x13ec11140b3808e 0x20944fc85d5047e 0x7e412881f30c86) (w 0xed4409820502ea 0x23d453581b70c06 0x17fc42280250afe 0x12407b89410a82))) (q (q (w 0x2cc1ae804712ea 0x88e1128174840b 0x99a124cc9b100d 0x12407b80b3040a) (w 0xc4c20540b392ea 0xe0400389750bfe 0x94023857f0b12 0x5d413281b481ef)) (q (w 0x2bc4316826b0c06 0x3dc18b85f10c02 0x1654012847d0702 0x15fc2c4858b0c1a) (w 0x11c4ba80310bfe 0x1914088862c81ef 0xc5c4a085f1161a 0x11c61a89750062)))))) (q (q (q (q (q (w 0x201c10080da8223 0x79c0da836302ea 0x102c31f80071386 0x1804316860316ca) (w 0x15fc3068595004a 0x30d44ba80310bfe 0x162c2c481110626 0x44418981e1008e)) (q (w 0x162c4ba802501ee 0x36e023857f0b12 0x2094190823f13a9 0x21145ba84fd1026) (w 0x2e3c0ba883f0c06 0x15042a1853b1282 0x15fc42080db0a4e 0x25d404480490b16))) (q (q (w 0xae206dc0b3008e 0x25d42a08b171282 0x7e42d940f7808e 0x12e40dac6470223) (w 0x6d40234205808e 0x88469e807c836b 0x180c59788130432 0x11e408886430baa)) (q (w 0x17fc1028b17036a 0x6d6412804712ea 0x864112823300f9 0xbf43218b2f0baa) (w 0x20944a08479097a 0x6d40ba86031026 0x25d402381b70bfe 0x8161da83a880fb)))) (q (q (q (w 0x1d9c1ae89010b62 0x175417e85c5186a 0x8fc03e86410c8e 0x20940da86031026) (w 0x3dc2ff8845036e 0x12404480b301b6 0x7a203ec04712ea 0x16cc1da8219014a)) (q (w 0x204c4ba80490b62 0x36c02480f70c06 0x84416e40a592ea 0x15842058b5b0146) (w 0x11e425a85b3140e 0x17fc03e8129014a 0x11c05980db01ee 0x2af203ec9750092))) (q (q (w 0xc843ba86d90682 0x11c402b876f1616 0x1df437b871308ee 0x13f42a987450e92) (w 0x183402485950c5e 0x25d42ff884506ca 0x2b7c1d24057808e 0x15845828393072a)) (q (w 0x2964ba8025008e 0xc840fc8d371815 0x190450e85d502ea 0x13f404480470c8e) (w 0x16ec28380a51082 0x25d45e480bb107e 0x34a059c04900fa 0xed4069c6410baa))))) (q (q (q (q (w 0x20fc41d80470166 0x2ec28380a51082 0x1f44ba8bc90b76 0x34c02340b38092) (w 0x294420883f1076 0x2f242dd80bb0a0e 0x2d24024807d12ea 0x1244ba80b30a86)) (q (w 0x139c1408a028167 0x268447085190b8e 0x2f4c5e588c5125e 0x11c4388870f0642) (w 0xd9427e80b30916 0x183404480a51082 0x2ec283883f1076 0x1f44ba8bc90b76))) (q (q (w 0x15c42040a58092 0x20fc05285690afe 0x11c03e883b0176 0x1caa02bc0890092) (w 0x13e203ec5410b52 0x1c4c238848b040a 0x13f42a987490dee 0x18042b4883f06ca)) (q (w 0xc404480571792 0x1242bf88411076 0x99452040a5808e 0x9ac17e8129161a) (w 0x17c43dd898b0c5a 0x2942588ca50c06 0x942c5857f00fa 0x16ec023803102ae)))) (q (q (q (w 0x1f602480571792 0x122052c36514f5 0x11c02b8031021e 0x16cc0888b6e8167) (w 0x2cc316826f0c86 0x1f40248031008e 0x18842a08ac48167 0x12402b807d0166)) (q (w 0x149c072407d808e 0x13f42a985690b62 0x11c43888a1b0092 0x28d2059c08906ca) (w 0x39c21c82870632 0x2ee3268813117a 0x2cc41f853d0c12 0x1c5438786c3125e))) (q (q (w 0x2104284836508e2 0x122c48b84f516ce 0x1240ad8089004a 0x20ec2dd8057008e) (w 0x24bc05d40b380fa 0x1bcc1d440bb8d7a 0x22430480d38176 0x36e02b807d02b6)) (q (w 0x1bdc1d440e586ca 0x20fc27e85530e92 0x14242b4836501ca 0x19041da85a91082) (w 0x15c05984f913fe 0x16ec02380310092 0xed43ba40b39076 0x122c3b384f91202))))))) (q (q (q (q (q (q (w 0x210427e80a50b82 0x942858507160a 0x16ec11780890062 0x20ec023804900ae) (w 0x29605985d500fa 0xbd40ba853f01a5 0x22409a88250c12 0x15c023804902b6)) (q (w 0x21041b285bb0a12 0x14fc05d40d380fa 0x11c30482f502ea 0x11dc6b2870f104a) (w 0x22426682df01a6 0x182440985d502b6 0x16ec28480a5107e 0xed441d884106ca))) (q (q (w 0x1242fe85f507ce 0x11c059805700fa 0x34c2d480da81a7 0x16ec28480a5107e) (w 0xed441d884106ca 0x28cc48b40d38092 0x201a072c4f90c72 0x256c10c81bb0412)) (q (w 0x5d41bf8d2b0aca 0x209411a8b730d62 0x1b0c0738c29050a 0x13ec2e0876b0d5e) (w 0x34c2fa857f160a 0x22f407284f50bfa 0x29441f86091026 0x56c04480250c9a)))) (q (q (q (w 0x1f42dd822f0062 0x1754023804900ae 0x1ce455e40a58166 0xd843b38697118a) (w 0x1d942e08615068a 0x13f41908c0b040e 0x10cc30788468167 0xc8405980f30e06)) (q (w 0x12403e80890b2a 0x3bc50f88248167 0xd743648485161a 0x182406d88130176) (w 0x15a42d480b3107e 0x190416f88410a12 0x103420f898b13fe 0x2a427c8ca5076a))) (q (q (w 0x16ec052846d0962 0x12403e815b0112 0x1f602b80470062 0xc8404d40a598e6) (w 0x20ec303877501ce 0x13e465283b510ee 0x1240ad8089004a 0x1f442280570062)) (q (w 0x26e0528841107e 0x2f2c054c60701cd 0x12c441d83650642 0x224420809b0916) (w 0x211402b804702b6 0x26e052883f00fa 0x1cd438280a90871 0x2c1427d83210a26))))) (q (q (q (q (w 0x2dfc25884c30a4e 0x26c2bf897d194a 0x1f442280a5107e 0x1240ad8089004a) (w 0x15e02b80470062 0x12c448b84f516cd 0x3bc0fd83a880fb 0x22623f8c0706ba)) (q (w 0x116412086630e11 0x33c55c82890c2e 0x18240bb881311ca 0x20fc1d4852506d2) (w 0x37435e892f1202 0xc6419083230636 0x25cc0b2868b0d1a 0x1394077813d0296))) (q (q (w 0x19141f8840d07d6 0x21042018509108a 0x107c32085a913fe 0x1fcc1da83e70112) (w 0x13d42fe864d00ae 0x26e024804712ea 0x8c440984fd028d 0x1a4451089d11752)) (q (w 0xd741d486f90de2 0x2114420809b090a 0x22420f840313fe 0xed402b87f30c9a) (w 0x17f402384f507ce 0x1f72044c9750092 0x300405f87c302be 0x26e4ba864d029a)))) (q (q (q (w 0x175427d89371089 0x15fc4ff8b0512fa 0x24041d483651082 0x26c344868d13a2) (w 0x13d42fe80891076 0x1fcc01283b507c6 0x11c024897500ae 0x13ec58d883e8113)) (q (w 0x2dfc5828b310a4e 0x12fc012857f00fa 0x26c345877d0986 0x22427c84b11076) (w 0x11c018804912ea 0x20ec53980570fe6 0x13e424584b1098e 0x15c3f9864d0112))) (q (q (w 0x1f6023803112ea 0x16da044c58b0085 0x6bc0f1409b8a82 0x6dc316863f06c6) (w 0x201c30081751856 0x165411382290456 0x15042db85ff11ea 0x12c425c84b5062e)) (q (w 0x11c018804900fa 0xd6c0f0874c814b 0x8b44db81b10c5a 0x15042db88f5004a) (w 0x1f425c84b5062e 0x29402380310092 0x12e425a83170112 0x2a6023804900fa)))))) (q (q (q (q (q (w 0x804300875d0669 0x2a4112822102ea 0x150401285b7014a 0x12425c84b5062e) (w 0x11c258807d0062 0x20fc19080b0804b 0x1f430186011026 0x941da80570fe6)) (q (w 0xc6301807c804b 0x240421c8b190759 0x33c345868d125e 0xc440940479752) (w 0x180441f8321008e 0x15c3f9802500fa 0xc62c58b7a804b 0x2fa2023cd0f1075))) (q (q (w 0x2ea406783fb0642 0x17fc42286031026 0x9441d80570fe6 0x9603e8601107e) (w 0xca024cbd50c59 0x24e44084025804a 0x2032019ca9b105a 0x27e40ba8b3b0422)) (q (w 0xe41ca8bff0706 0x16ac55686410c86 0x281c2a085430c42 0x944584057863e) (w 0xac43f9807d8f7a 0xa4c44a86031706 0x15c316831f11ea 0x16c11640a58be6)))) (q (q (q (w 0xc7c0b880a500d6 0x29602b85b10b16 0x18ec5fe891d0065 0x26dc31680090f2a) (w 0x184033805b100e 0x864012839900d6 0x2c61fd84388153 0x18ec403899f0065)) (q (w 0x24740ba81a9044a 0x17fc10c86030f2a 0x237418f82930b16 0x2940548603004a) (w 0x23d42d8858b0526 0x1804301831f00ae 0x150c05485b68067 0x180c0358ad702ea))) (q (q (w 0x1eea02bc57f0c02 0x2a2052c3171282 0x16dc31689c103ce 0x2409180a50a82) (w 0x180401989d30c06 0x19c02b85f30afe 0x256458b405780c2 0x26845108852814b)) (q (w 0xbe40978793151e 0x15fc012817516ea 0x17c40d4864511ba 0x101421440a98b16) (w 0x2a40ba82710012 0xde42f886450352 0x17fc55683171282 0x274c052858b0c06))))) (q (q (q (q (w 0x2ce0d481748153 0x22ba05dc58b0c76 0x2b40b340d381de 0x240ba8d570096) (w 0x274c52287fd0176 0x18e4059404b8b16 0x1f2025c58b0096 0x12c2f9862d0562)) (q (w 0x1fcc05485410eba 0x2942c5805711ba 0x1804301803313a6 0x944a6883c8067) (w 0xcc00e83dd076a 0x111c15987c28097 0x20f401288bb02ea 0x741ee83b5051a))) (q (q (w 0x199c322804904d6 0xce019804b0916 0x1332024c0251299 0xe4c54b404b8afe) (w 0x88462f40578ac2 0x26b40fa864680fb 0x1e4a052c58b13f2 0x20e2054c5c31342)) (q (w 0x26543ca40ad8066 0x113405f84348167 0x36e38288ac8177 0x1c1421c40dd8872) (w 0x3ce656863281cb 0x2a3a07bc0251159 0x24043ca410f984e 0x4be33787948223)))) (q (q (q (w 0xcc209ac53f0b6d 0x286c3ca413d8032 0x15ac32a80f28353 0x6be051825481e7) (w 0x11da0d8c0251165 0x76c4fc41b58b7e 0x14941a5813c836f 0x4f629f8189026a)) (q (w 0x7862d98d151349 0x14920f1c2a11185 0xd9409741938326 0x79e25e8166825f) (w 0x7820f4c0250ca1 0x261434341e19a9a 0x8063c6883e83f7 0x141452c855b1559))) (q (q (w 0x110c3704205940e 0xee43704207887a 0x14242924229877e 0x12844a6422f8c0a) (w 0x9445d42318cae 0x22b2128c0410467 0x99e1908265977e 0x1e42135c4071361)) (q (w 0xf3c4a4426f8bae 0xa4416e42718792 0x9f664a8bc084eb 0xa16012801d1161) (w 0xa2e012801d151d 0x2d2a0d4c1a90ab1 0x1fe2148c6b103be 0x2ac24142938dbe)))))))) (q (q (q (q (q (q (q (w 0x17fc2e685cb05ae 0x7fc31f8a608157 0xab601281a88553 0x28c2158c5d70b85) (w 0x162c4c842b5804a 0x8fc54142b982de 0xb261978524858f 0x2b2169c9271851)) (q (w 0x16041aa42e39762 0xbb6655830485d7 0x7761bd81dd0acd 0x27ac4a08b9913fd) (w 0x25dc4d8430587b6 0x23d2184c0070256 0x3b20d9cd390366 0xacc205809d012e))) (q (q (w 0xc4c188802308be 0xbdc08982d88047 0x27e04f8d628567 0x2ea218dc1df18c1) (w 0x85a18ec0cf17d2 0x91e12387a11932 0x213a054c4fd0151 0x212c42a88510f9e)) (q (w 0xc8e4c78866863f 0x24bc45c8cd90869 0xc84058432d8f26 0x2ce05985a68163) (w 0xcbe012801d1159 0xcc62fb87ad10d5 0x315a19ac65b1149 0x104545433f9956)))) (q (q (q (w 0xd361e383aa8697 0xd460a188db115d 0x111c1a9c0c3086d 0x1434290820486ab) (w 0xc545b4837307ae 0xfec38642058622 0x21143e7883a86af 0x21121afc841107e)) (q (w 0x94420883f0152 0xc0e0b983028153 0x2d821b1cd471471 0x3b40b443678972) (w 0xdee22288aa86e3 0x16da1c1c44509d9 0x1444bc43858a86 0xe5618388d28717))) (q (q (w 0x128a020c04118ad 0x196c06f43998ca6 0xe761cf87d681bf 0x184a1d0c65311bd) (w 0x1c13543a5800e 0xe9e18588d484d7 0x6a1e7ca7d1895 0xc1c5401b804a)) (q (w 0xf5632b8a908717 0x4f21ecc6591199 0x1c148413d844a 0x2a600e80a88523) (w 0x22e21f1c01d16a9 0x183406f43e5804a 0xf9e32c888481bf 0x9ba183c3070d55))))) (q (q (q (q (w 0x4b469a426f8ca6 0xfae32e8b3c87d3 0xf21f1c02507c5 0x7fc2c8403d83b6) (w 0x2ae05585d287f3 0xcd2204c3210639 0x33c5fa4335888a 0x108e1738c188837)) (q (w 0x361a212c35d015d 0x337c45c44298222 0x19d4197442b9176 0x112e50881748883) (w 0x15c2da8d7b0b61 0x2a3202bcc430b02 0x2594555445985ee 0x282c097445b978a))) (q (q (w 0x1ea442d884d10d2 0x11861e2894c88bb 0x209202bc0571609 0x9441d883909b6) (w 0x2ac2231c01d0fe6 0xc842194465804a 0x121461d848888d7 0x97c1c7857888df)) (q (w 0x344431881a503e2 0x1ddc3c286190c3a 0x289212fc4910bae 0x24a41bb86a5122a) (w 0x115c15182a488e7 0x9416342a588a2 0x206c06787fa858f 0x10844488bd888a3)))) (q (q (q (w 0x115e62a88428843 0x11421c2c2250709 0x10d42198ab91916 0x345a219c4331a02) (w 0x114627684f1077a 0x307a23ac391094d 0x38c21c44798e76 0x2d4a23ec3fb11c2)) (q (w 0x2f1c4234493843a 0x12560128843107e 0xea224bc7810f29 0x13f43c644a386ca) (w 0x27c16a44a78642 0xe40a2409f85b2 0x945bc81fa828b 0x19d4626881483f7))) (q (q (w 0x12ae45788ad019e 0x242450f89fd1845 0x89469544b593a2 0x175430480a88973) (w 0x7dc16a823516e6 0x12fe14682f50c8e 0x943c989a106bd 0x7dc16a8235003a)) (q (w 0x12fc30484b105ea 0x7de17a81731ac2 0x181c0fb860318c5 0x12fe0e1830683ef) (w 0x154a11ec0c90479 0x14521c7c387071e 0xbaa0cec1a5033a 0x27ac04d41a5862a)))))) (q (q (q (q (q (w 0x23442d3409b862e 0xe52175c345068e 0x740f44347838a 0x130600e8c48872b) (w 0x442261c6f70759 0x8b226dc01d004a 0x16da273cd390366 0x1e4c10c877d0d0a)) (q (w 0xeac42183b51272 0x7401284db069a 0x23cc58644db8642 0x101c0918a4889d3) (w 0x125a091c83912aa 0x125e00e802518fe 0x12241ae84eb8c0a 0x134004892b080e))) (q (q (w 0x13ac09144f380a6 0xc1c40944eb86ba 0x942b381bb0c0e 0x181441f8c5b100e) (w 0x13ae2758489080e 0x140c24b835d1115 0x13d6002895509d6 0x2a4c27d89f1051d)) (q (w 0x125c3c9835d0efa 0x7440380250a16 0x4a401a8065023a 0x13aa27bc1231256) (w 0xe6413144eb8a06 0x1bac2b487dd0daa 0x23cc1b785650966 0xf040148037107a)))) (q (q (q (w 0x11ac00483c50776 0xfc4203848b0756 0x12143c286f70e0a 0xd7445988ad0912) (w 0x13ac41f8c7f092e 0x15342dd84f709ea 0x1e9c236801d004a 0x1e9a091c12309e6)) (q (w 0x2554403828f09b6 0x20fc002806500a6 0xfcc06e43998c0a 0x73a06ec3ad0782) (w 0x41458981070d46 0xc1c49c835103d6 0xa3a0e7c025051e 0x153440381cf019e))) (q (q (w 0x20ec1cc87f30016 0x2dda0e7c605107e 0x204c067811101ba 0x1e9c41c82790c0e) (w 0x940e7805500d2 0x181441f800b003a 0x37641d83990fe6 0xed41bb8a050909)) (q (w 0x74239883d1252 0x11040a54111804a 0x7408880ef039f 0x37400c83990fe6) (w 0xd4600e81ce83d7 0xa3a1ddc3990fe6 0x10b427643c1863a 0x258c348871d029a))))) (q (q (q (q (w 0xd7424583ad0df2 0xf041f884890906 0x7401283bb01de 0x9e441c83990fe6) (w 0xeee0f5860501ba 0xfce244835d092d 0x7401280db08d5 0x3bc270828e81b7)) (q (w 0x20fc06d83f107e6 0x1a6454440db8fe6 0x1d541ad89490a4e 0x11fc1da83870682) (w 0x1df4480835d16ee 0x3bc345868d154e 0x10b420783f3029a 0x742a685bb07e2))) (q (q (w 0x20f441f87f30026 0x9e41dd80db0876 0xe6406e81eb1072 0x9e41e080190c0a) (w 0x18141cc87f303d6 0xd408c80088027 0x376473867081b7 0x292408cc4971071)) (q (w 0x36c0f5c48906ba 0xd24103428f8026 0x1c145bb846b076e 0x194445686910dee) (w 0x1fcc00e80251072 0x98a1a4c83d0052 0x253445c87850792 0xc7440980df1166)))) (q (q (q (w 0x15942b481110632 0x21241a480510f4e 0x12cc25e8337107a 0xe464f8b9d0916) (w 0xfc42038009006e 0x942dd80db051e 0x48c3f98013003a 0xc641e040db8a16)) (q (w 0xfc409187f30222 0x2dda088c0390912 0x1a341b78901070e 0x1bb40788041154e) (w 0x1d406380cd0cd6 0x1fcc236801d01e2 0xc7440940418fba 0x9e402088250e86))) (q (q (w 0x12241f881111072 0x153401480370072 0x36c28581230fe6 0x2420381ea8053) (w 0xa628580130052 0x10600e8025067d 0x4ac3ee87f3104a 0x36c01480350012)) (q (w 0xa608e81230026 0x20ec4208365092d 0x15fc5918b0480eb 0xf7c1ee888681b7) (w 0x15fc18084e68223 0x48e0dc8d4e823b 0x24820dcc4910c95 0xf1445d41eb888a))))))) (q (q (q (q (q (q (w 0xfec0838476851f 0x2a4c1bb883b06ba 0x333c45d4301904a 0x9400e83dd107a) (w 0x180c24a4337876a 0x2a941da8337110e 0x9400e88b30ea6 0xcfe0348806866f)) (q (w 0x211219bc609066e 0x6a430386090bc6 0xd740128825038a 0xcdc19f8841003a) (w 0x2de418041a98012 0x4c3f988451412 0x740d4813712aa 0x4e00480250746))) (q (q (w 0x221c65989f30b41 0x97a09bc7a71086 0x20f442481b9088a 0x1654411815f023a) (w 0x9457e87c3026e 0xfec00e88070a9a 0x30043ee8b810ea6 0x22b43ca8675123a)) (q (w 0x9441f85071166 0x182400e8607108a 0xe8c00989550fe6 0x1fca08ec83b016a) (w 0x11bc0778129039e 0x1a408e83770c0e 0x2d40098009003a 0x3bc094819a823b)))) (q (q (q (w 0x5ec2ef88f2826f 0x10c421688c709da 0x94459871d1162 0x743f9848b07fe) (w 0x71c241806708da 0x2a45a283f1037e 0x11bc11a835d0b8e 0xcbc33a8137138a)) (q (w 0x13f40128a8f13a2 0x21140048609107e 0x4c00e88070c0e 0x4de08e8841016a) (w 0x5220cdc3a312a9 0x40468149818e 0x9740cd87f309ba 0xd7c41d83fb166e))) (q (q (w 0x182441f84fd026e 0x2a3c33a871313a2 0x743038845065e 0x24005802504ee) (w 0x210405a80130576 0x140048069023a 0x1c1421a40138006 0x2d64f587ea811b)) (q (w 0x20f43d388d71085 0x27404c8a48823b 0xe6c1cf85b88133 0x7441108216826f) (w 0x5c452b419b831a 0x6e62ea83348353 0x18b20e7cd890ac5 0x244c678425d8246))))) (q (q (q (q (w 0x34a12fc1db039e 0x198c33d40d3803a 0xcd64fb8d8c8603 0x11da19bc2f511b1) (w 0x1c4c08088af0116 0x7e43234349915a 0xd6e2bf8d3909ce 0xe662738bff12d1)) (q (w 0x22ba069c02501a5 0xa1a1cdc01d004a 0x148c64e439f8542 0xf061e182308777) (w 0x27fa1a9c44d06a5 0x29ac02543df912e 0x2cbc26685b48097 0x103e012878887e7))) (q (q (w 0x37a216c0251505 0x34e20c7c18d031e 0xeec10b404b8096 0x6b20e9c1d30442) (w 0x3f43ee43bb8b56 0xb061ae82c08863 0x3ca174c2e90f0d 0x943cc40f38bae)) (q (w 0x12342478948886b 0x4a44e1846e8883 0x1f24061886c88e7 0x2f605e87c288ef) (w 0x152c189834f0169 0x12362dd860a816b 0x31920c9c1930b6d 0x122c25a448f8b76)))) (q (q (q (w 0x125e1088c20892b 0x2902249c3c70925 0x3cc42143e987d2 0x2ca079c8491082) (w 0x4040a440b3804a 0x52610088428203 0x2112100c24d1089 0x239c422424d8bde)) (q (w 0x13362dd8508896b 0x95226dc5cf1089 0x9427842558b76 0x138601284ec89bb) (w 0x1872273c5ed1089 0x9430c44eb804a 0x13c6012861a89db 0x102a201c4031089))) (q (q (w 0x101c422440b8b76 0x13ce01285a4880f 0x18ca27ac0250b3d 0x944b044f7804a) (w 0x14262e588448a07 0x141a129c2531089 0x9454f45078b76 0x14660128aa08a2f)) (q (w 0x1cca28ec97d1089 0x9446145218b76 0x14d60128b268a4b 0x1e5229dc0250f25) (w 0x943c14545804a 0x98e01282628a8f 0x2d5a2a4c5bb16c9 0x18dc422454b8b76)))))) (q (q (q (q (q (w 0x155e2dd8a4c8a9f 0x2caa2acc0250f2d 0x9451745798b76 0x16162dd8c1a8af7) (w 0x3aa2c3c0251665 0x9437a40eb8b76 0x163601288c68b13 0x21122cbc025166d)) (q (w 0x16ec4b445999902 0x167e64488448b3b 0x1d62139c5bb04e5 0x945a245a1804a) (w 0x16960128a5e8b47 0x18d22d3c0251271 0x9427145a9804a 0x135601284d489c7))) (q (q (w 0x267a277c02509dd 0x9436345ab8b76 0xf3601283cc8b5b 0x26d22dcc5bb0bf1) (w 0x9445a45bf804a 0xf3e2dd83ce8b83 0x13a2e4c5bb17c1 0x16ec3d9404f804a)) (q (w 0xd2e012834a8b97 0xd9a1cec5bb0739 0x9418343678b76 0x173654a8844860f) (w 0x1ca2e7c0251879 0x1d0c4224073804a 0x174e2dd8a408ba3 0x28aa1acc5bb06b1)))) (q (q (q (w 0x9ac42245e38b76 0x99e012826684d7 0x4ba136c02504d9 0x16ec148412f804a) (w 0x8e2dd80228523 0xcb21c1c0250705 0x94132432d804a 0xd7e2dd835e84cb)) (q (w 0x2a218fc5bb063d 0x16ec5a640a98b76 0x10ae012842a8bcb 0x2112087c025021d) (w 0x9421440ab8156 0x108e01284228853 0x11ba181c5bb0605 0x94255446f8b76))) (q (q (w 0x7ee2dd81fa8957 0x32ba22cc4591089 0x940f145eb804a 0xbb601282ec83c7) (w 0xbaa228c02508a1 0x9425f42eb804a 0xa60148844897f 0xe62230c02508c1)) (q (w 0x37442243998b76 0x6be2dd81ae81bb 0xd22147c025051d 0x16ec13e4025804a) (w 0xd262dd847284fb 0xfa2239c5bb08ed 0x223c0e543e98b76 0x11de6ca886e8397))))) (q (q (q (q (w 0x4ce41f81331075 0x17b650d85bb9082 0x1f72230c4611071 0x13f468e45ef8a8e) (w 0x8fc05445f18a8a 0x336c40945f59026 0x17aa2fbc83f1082 0x128417445eb847e)) (q (w 0x152e491854a8bf3 0x13da2fdc15b1179 0x11d62eb86cf08ea 0x17fe5e1892f0a75) (w 0x12226ec71d09b9 0x11141f246058922 0x211c00e8607907a 0xae2305c4b10916))) (q (q (w 0x191c0fc860f98e6 0x182e5e4858b0c16 0x184e5c681f9112d 0x185602483b50085) (w 0x86411085a7100d 0x18f430a886707e6 0x122c25886131282 0x184e300801d0b16)) (q (w 0x16b42e280ef090d 0x2ffc1c98825047e 0x7429d89a10baa 0x191c16f8541162e) (w 0xa3430583370b16 0x191c0fc85b30c26 0x2102146c58b0c26 0x201c412823f056a)))) (q (q (q (w 0xb7c28382af0b96 0x182c146859d05ea 0xad428f88068727 0x7d416f823f1082) (w 0x7e42c583930b66 0x2094305828d0b3a 0x182c146859d05ea 0x147c28d85628a3f)) (q (w 0x7e40fa83930b66 0x162c305828d0b3a 0x5cc17a848e851b 0x162c26386468727) (w 0x224264448f85f6 0x1dd443340898062 0x124480885b10d2 0x167c28380db0a8a))) (q (q (w 0xe8c24582fb0b16 0x2241da8601015a 0xc4247801d051a 0xf9449784728113) (w 0x22421d845f0a76 0x123c018848b0996 0xa342c5859f003a 0x131c303403185f6)) (q (w 0xbec2c586470916 0xc60188847003a 0x7ac044c4770fd9 0x7441b542fb8092) (w 0xe8c171416f82de 0x1082052c0a5160a 0x16aa1b5c62912b2 0x11ce4208a690376))))))))) (q (q (q (q (q (q (q (q (w 0x11cc05688910b61 0x1f440385f70a4e 0x210417a864709fa 0x9dc052883b104a) (w 0x1df4283858b02e6 0x742a28a1b0a76 0xe4c412407d851a 0x25fc21a44738b16)) (q (w 0xdac427447790ba 0x190c2458477015a 0x20b443982f50c8e 0x162c23980a500fa) (w 0x1f6283828d003a 0x27e432185d50be9 0xb1c2d681bb05be 0x162c13b883b01fa))) (q (q (w 0x1f7403e8507051a 0x18042ce407d8062 0x3f6218883a814b 0xc405282df143e) (w 0xa340f4867700fa 0x18041c98825003a 0x183c018c58b00fa 0x20fa03ec0311792)) (q (w 0x88440382190b4e 0xc60188c7300fa 0x51a03ac0751071 0x1bdc0e5834d0a22) (w 0x7a407b80b30d5e 0x201c2ca8887003a 0x14c62d87a7078e 0x1594117407d92aa)))) (q (q (q (w 0xea40dd856906ba 0x1bdc293820909e6 0x3dc05986af0ea6 0x169c41f81e90362) (w 0x5c00c801d1026 0x316c4038595110e 0x255402987a7078e 0x1594420401980fa)) (q (w 0x13cc1d485690aa2 0x1abc3a986f70412 0x740f481b101ee 0xf1c4038595110e) (w 0xe401b804d0f4e 0x255462d80190012 0xde31f8a188033 0xefc1dc84191649))) (q (q (w 0x128c21a80fb075a 0x2fdc42081fb06ca 0xfec08785c709f6 0xacc16e87dd046a) (w 0x640908083000e 0x268407b86f70746 0x13641d801d0a76 0xd942518bc515d9)) (q (w 0x1f600e80f70dee 0xfec2e384fb1859 0x1f442082dd046a 0x20ec026853b1342) (w 0x64090801d0b2a 0x122c22d88f2809b 0x29639e853480fb 0x292059c3fb0651))))) (q (q (q (q (w 0x29641086dd19da 0xcc400e804908b9 0xa844f64049932e 0x30c2ff886510c6) (w 0x27b413d810e81f7 0x1f4c1fd85ff0bae 0x43e3df87c70faa 0x216a0a3c1250b09)) (q (w 0x1f2440c80c30bfe 0xfec57b883c845f 0x8545fe427b9076 0xa360a3800913f6) (w 0xa32159cbe502e9 0x64630481890322 0xa3626c80371605 0x13641c804d1085))) (q (q (w 0xc5429042c797c6 0x210a0a2c37f028a 0x11b450c883900fa 0xb1c1ae855b028a) (w 0x28c50a8225051a 0x18bc0908bfd0ce2 0x2403581db028e 0x18040a3895300ca)) (q (w 0x13203ec1910c12 0x31ac0908be51936 0x13603581470422 0xed41e385b51085) (w 0x210409785890ad2 0x6ec41d88390f4e 0x1ac02c804d042e 0x13a2026c609003a)))) (q (q (q (w 0xf1c1d481eb06ba 0x151448087a71086 0x5d2097c46d003a 0x34145de812f027a) (w 0x1344d883e90146 0x1ac02c884712a2 0x18240a3862f00ca 0x18040c8807d099a)) (q (w 0x39407b404d900e 0x56c0a9804880fb 0x6bc4d885190f86 0x211c02c8171027a) (w 0x17c032801d12a2 0x5d411a84cd0c12 0x254416b80090496 0x76c30486011026))) (q (q (w 0x13403582170376 0x26ba024c05f00ca 0x16fa024c0490422 0x331c241822f08ca) (w 0x6bc0ab8153027e 0x25445f282dd05fe 0x1ac3048601003a 0x12402c8065009a)) (q (w 0x1b9463788bc81cb 0x226c2938d4b09e2 0x1e1c2eb8c97117e 0xb7c42480f30a76) (w 0x18243008847003a 0x12407281db0422 0x25441594049809a 0x13610a818900ca)))))) (q (q (q (q (q (w 0x20ec3ee84990f0d 0x13402440e59092 0x13607988468093 0x2122024c049100d) (w 0x15ac2f840f3949e 0x4f603480de825f 0x20f20a2c21d0b4d 0x2e414241898036)) (q (w 0x7403e41918fe6 0x856441888c80fb 0x7441e81eb108d 0x2092146c3b5045f) (w 0x33d42d340f381e6 0xace0318b97100e 0x64403086610321 0x7a660881e88323))) (q (q (w 0x43c07d88171031 0xb8417240fb803a 0x3e407a82b50cbe 0x5e40be85eb047e) (w 0x43e061839e81eb 0x1e40a581390089 0x19f407b867f0cea 0x13cc2b7856d0dc2)) (q (w 0x11610e82eb082a 0x3c04383010019 0x82c0a6814b00f6 0x1abc348868116c6) (w 0x235c28180450ebe 0x1e2006c465043a 0x32cc01586ad0cfe 0x3e10e81c7074e)))) (q (q (q (w 0x36007830b0019 0xc4c2588b4f1949 0x2843858722801f 0x4140a5402b831a) (w 0x740d582ac808b 0x2dac2da40798a9a 0x28634782d480f7 0x2a641bb88b71a45)) (q (w 0xea44b184dc81ef 0x4e65088254820b 0x1c20bcc47b0c8d 0x5f6003800502aa) (w 0x14bc289833b09d9 0x36e06d8258838f 0x135201fc03f08dd 0x292c2d0420b82a6))) (q (q (w 0x87600e8449087e 0x6c2163c01d08c9 0x7411941b1803a 0x15e06d80568467) (w 0xe0a06dc2250b6d 0x7428b42e1858e 0x1634140843885cb 0xb1c2814281803a)) (q (w 0xbae00e83e4858f 0x43a180c6030311 0x2f2087c01d02fe 0x74104430b82c6) (w 0x83600e820c8413 0x52a0a6c01d0299 0x74143414b803a 0xa0e00e8282850f))))) (q (q (q (q (w 0x291a144c01d0511 0x744f64329803a 0xd3600e871a8677 0x14921b5c01d0a31) (w 0x7429d437f803a 0xe7e00e85448727 0x15621d3c01d0869 0x7460043b9803a)) (q (w 0xf9600e8ad2877f 0x165a1f4c01d0b19 0x744644415803a 0x10d600e87868863) (w 0x168221cc01d138d 0x74490443f803a 0x116e00e864a8893 0x283a22ec01d0b45))) (q (q (w 0x742d24465803a 0xf3600e83cc88e7 0x17021f3c01d07cd 0x741ea4477803a) (w 0xfae00e83ea87ab 0x1ca1ecc01d07b1 0x741374073803a 0x99e00e826684df)) (q (w 0xab2136c01d04d9 0x7411842ad803a 0xcb600e832c8463 0x10aa132c01d04c9) (w 0x74214442b803a 0x123e00e84aa8853 0x78a0fdc01d03f5 0x7411e41e3803a)))) (q (q (q (w 0xbb600e82ec847b 0x92147c01d051d 0x741e04025803a 0x72e00e81ca8783) (w 0x4020f5c01d03d5 0x740724101803a 0xbee00e82fa81cb 0x17e20f4c01d03d1)) (q (w 0x742304499803a 0x4be00e812e88c3 0x1812174c01d05d1 0x742f844a3803a) (w 0x13600e804c8957 0xbaa00ec01d0089 0x1e3c01e40458916 0x209402087dc807b))) (q (q (w 0xcae195838a8083 0xde4003803508dd 0x16b4409438b99ca 0x245419544c9904a) (w 0x204a195c0630eaa 0x137614284cb819e 0x13743f882b30ff5 0xe2c1bc80070e5a)) (q (w 0xace030894b0656 0x1fc467a85a70ff5 0x184195805109ba 0x252c1c58063100e) (w 0x136e26d89f68657 0xacc1a7832b159e 0x12b448a87550816 0x1c4a584b1095e))))))) (q (q (q (q (q (q (w 0x32159c3790912 0x1e8c40f881d07a6 0xcae0678284801b 0x1440f3400d801a) (w 0xde424282b300c2 0xc744a182ea83cf 0x14344e98319175a 0xacc028800d13d6)) (q (w 0x121420e848b07e2 0xe2c1bc848903ce 0x2062006c063100e 0xe2c159800d0656) (w 0xde4003846f18e6 0x2b6c3a68332801b 0x98c401850d0ad2 0x11141da88c10792))) (q (q (w 0x119416387850886 0x1fe43cf88050362 0x14400181e7001a 0x1c23782b300c2) (w 0x1224242841d0916 0x122423784db06f2 0x3601a8379000e 0xd60068d210011)) (q (w 0x29a42a981ed18b1 0x10bc1d5405186ca 0xcbc2de808c83cf 0xa8406181e305ca) (w 0x78e382832e811b 0x20fc4218d870f4d 0xc5048c9084c7 0x19423142a180d2)))) (q (q (q (w 0x85a150c2a100d2 0xfbc20542b39226 0x2fc0af87c285cb 0x1943f982850082) (w 0x91c05081748083 0x2860c6819b0f42 0x97c05fc6090a0d 0x3394642817503ee)) (q (w 0x15400a80a10352 0x63402081db042e 0x12c416685b88337 0x180c283825f05ca) (w 0x6a40cd8609052a 0x76c67282170142 0x15403482a10082 0x1060c68005002a))) (q (q (w 0x722034c4b104b1 0xb416240a186d2 0x278c420419b8586 0x72621e8a4a8353) (w 0xcba0edc5690955 0x170a150c3210986 0xe2416342c58a1e 0xcbc37b83b70752)) (q (w 0x4d61158134859b 0x2092172c3250759 0x170a18ec83b020e 0x16b21a7cd0309fe) (w 0x16d4443436981e6 0x16440343798432 0xe26113880680b3 0xdbe33286eb06dd))))) (q (q (q (q (w 0x11da1c5c0ef0659 0xab21f7c23314e2 0xa22016c02d005e 0x884403440b847e) (w 0x7460e88806883b 0x2f0a231c4fb1475 0x1b4422042d385a6 0x1c1447083390166)) (q (w 0x2ce19782eb0466 0x1fec3fa83b90fed 0xef41fe84008673 0x24bc4808b090936) (w 0xe4c1cf82eb0466 0xa14680826487fb 0xe161c2880684cb 0x9140a5802f0541))) (q (q (w 0x240458483bd08d6 0x8cc0668691125e 0xe541c9839f05d6 0x201a200c32104ce) (w 0x33c20544659926 0x12b6222834c8817 0x5ba243c48b090d 0x11141e6416f8442)) (q (w 0xf3627389ea8443 0x200a03dc22700f5 0xcbc0f58675029a 0x10bc1d58856829b) (w 0x53411981eb0dee 0x5c4116414d865e 0x12c6538b2901d6 0x10d2075c57f0b3a)))) (q (q (q (w 0x127c28142278916 0x107c60343ab876e 0x12c535831707be 0x250412c43b786ce) (w 0xc144a08b0e87bf 0x130e30484dc895f 0x136e3aa89151749 0x12c447980f30d9d)) (q (w 0x1394236848b0966 0x81e103845089cf 0x135c370844f08a1 0xd0c27644518756) (w 0x14f40c940a5814a 0xe2e1c5839a8327 0xa1406580c50cd5 0x32e1f882c0818b))) (q (q (w 0x2aac26b844f03dd 0x16a20f7c3c307d6 0x128c1a6844f08a6 0xb060d887850922) (w 0xf0e0e085730aa9 0xbf203bc21100ed 0x1a45618a5b0572 0x125c41d400f801e)) (q (w 0x122c3d3819f08c2 0x16540258647010a 0x21647b835d0afe 0xedc3ee82251b01) (w 0x103c077831d01e2 0x202c0dd808505be 0x209428385cb13f2 0x216261832f0e26)))))) (q (q (q (q (q (w 0x20fc09e84011071 0x3bc5af831c827b 0x121418e419f80f2 0x67c08d422581de) (w 0xeda0cfc82503da 0x3bc18e80690446 0x6ec03b82df081e 0x141c2e589f91016)) (q (w 0x892034c8250986 0x257a03bc31d0962 0x3bc18e80770196 0x214034883c8447) (w 0x12ac15f814a80d3 0xcbc33a883f104a 0x113c58340859082 0xbac1c78341098a))) (q (q (w 0x7c465b82b9858e 0x165416f80850ad2 0x6ac1458a211092 0x333c09e40859082) (w 0xb8424582250992 0x32c42a9880706ba 0x6ac1458a21104a 0x12f43ee413d9082)) (q (w 0x46c0cf831d01e2 0x1034290419f904a 0x209408380f10952 0x1b6c0a5848b1092) (w 0xae45a0857d0e9e 0x21409e8569033e 0xcbc33a8595108e 0xa2c51083950cee)))) (q (q (q (w 0x1a442084c30356 0x88c41240859092 0xa2c51083931342 0x2104042883d0296) (w 0xcbc33a80690356 0x20ea034c8490986 0xc64146892905da 0xe4c3be88470292)) (q (w 0x17419a40859072 0x6d4216405d863a 0xddc0dd883b063a 0x20942b0856306ba) (w 0x52a09ec32f0e26 0x13d41e987a700ba 0x20e4042813d0ad2 0x2094283883d03de))) (q (q (w 0x20fc42388430a52 0x19d40d887530e3a 0x15342618069065e 0x584074883880bb) (w 0x3c403b87dd06ee 0x209427a8351063a 0x20fc42388430a52 0x130c03481b10ea6)) (q (w 0x1482034c84900ba 0x257c2588641083e 0x15a40a580ef063a 0x19d4424805d00d2) (w 0x32c112405d865e 0x3c43ee84bd09a6 0x268441280ef063a 0x1a61458a210726))))) (q (q (q (q (w 0x6ac19786750296 0x130c424805d1082 0xaf4113848280bb 0x175c20a85c307e2) (w 0x1de07783931342 0x13dc24582bd1151 0x21607785d704de 0x314005801b1025)) (q (w 0x4f441c84510cd6 0x3fc03b80850ad2 0x211c41285070206 0x6c43c2871d00ba) (w 0x1de26183931342 0xb9c298844509d9 0x13dc474849f0936 0x1ddc2eb882504de))) (q (q (w 0x19aa065c1b10f0a 0x1dc0a540e98486 0x1742eb82c11076 0x15341978675108e) (w 0x2ec3e140778b2a 0x1f74241815f07e2 0x3bc18e80f109ce 0x6c43c28847104a)) (q (w 0x20f40a5832f0e0a 0x1de197867500ee 0x210c0d8877706f5 0x1742eb84c3107e) (w 0xa9406a40ff908e 0x1f7404285750aee 0x1e14412831d01e2 0x52c1c989a10362)))) (q (q (q (w 0x210c2188cef01fe 0x1742eb883f00ee 0x19d40d88777108e 0x14c203bc4c3065e) (w 0x111427084ed0936 0x1c7441f80cb0ae2 0x1e142eb84230eee 0x216412823b0362)) (q (w 0xaf421a841108e9 0x2140a5810701e2 0x1df43bb81c71082 0x6ac20a883f0726) (w 0x1e142eb80770152 0x2094423805d0362 0x176261832f0cea 0x1de02b846311e9))) (q (q (w 0x2c3a03dc07b100d 0xe0c373848b076a 0x15602a8806810b 0xeb41c3802f06dd) (w 0x132a017c0cd16ee 0x20ec1a580cb99ca 0x69a07fc05d104a 0x32c1c541038dbe)) (q (w 0x17407f8847088a 0x120c25987dc8197 0x352083c0ef01e2 0x41c3ee83f10176) (w 0x32c081883d01e2 0x3fc19786750e0a 0x17602e8825108e 0x40405880cd0439)))))))) (q (q (q (q (q (q (q (w 0x1c1433a83b90642 0x6ac0a440cb865e 0x20a42518836819b 0x26fc0f9804a81ab) (w 0x1902025c80d13f2 0x17541f88673170a 0x102a078c5c30b8e 0x8e44e640ff82fe)) (q (w 0x2c441341018482 0x9c2058c82d1052 0x71418341038a02 0x15fc3a68928827b) (w 0xfaa0b0c305095e 0x3240e4419f888a 0xef41a6832901a2 0x209c06a88370162))) (q (q (w 0x2c61fd832f0e0a 0x11ba064c3c50945 0x356003812706fa 0x1fd43fd87d10ffd) (w 0x7a2093c32f0dee 0xd341fe41a78432 0x1ae0358334836b 0x9620e4ccc70675)) (q (w 0xab2022c445008a 0x26842e383f10dde 0xa3c3ef41ef8726 0x8c20f9c79d0bc2) (w 0x1e943ed8827078a 0x1284277421d906e 0x7ce21581f31b06 0x13c2111c51108ed)))) (q (q (q (w 0x8fc2eb8945058a 0x236226808c844b 0x29d2113c49500e5 0x1cec23c84f90a82) (w 0x614403423187ba 0x6360c68806830b 0x201a0c3c187100d 0x80c038406580ca)) (q (w 0x1b6101806c80e3 0x79210bc217100d 0x80c11641e58406 0x7660ec8806845b) (w 0x201a02fc05f100d 0x83c40342118422 0x8e61018718841f 0x2a4a120c20312ed))) (q (q (w 0x161440342438406 0x9c61018b4684df 0x201a147c2af100d 0x321440342a598ba) (w 0xabe6488806855b 0x201a15ccd07100d 0x18c40342bd99fe 0xafe3ab880680c7)) (q (w 0x201a162c2030669 0x14cc40342ed8f42 0x12e101804a85fb 0x201a153c203054d) (w 0x1ee440343058e46 0xd0610189c4866b 0x201a1a5c2030b99 0x80c56b41ad835a))))) (q (q (q (q (w 0x65e0cb880686df 0x201a1bdcbeb100d 0xf4403437d8ce2 0x6de0db8806807b) (w 0x201a0eec1dd100d 0x80c18441e183c2 0x91e12388068613 0xd6a1c3c4d9100d)) (q (w 0x74c403435b8406 0xe2e101839883a7 0x201a06ec0dd100d 0xeec403425f84be) (w 0xeb622c88068733 0x201a0e5c2030395 0x253c403418f831e 0x5be0b788068777))) (q (q (w 0x201a0a3c147100d 0xac40343bd97de 0x5f6101817c8057 0x201a06dc0db100d) (w 0xacc40340418082 0xff625c88068567 0xb0a075c20301d5 0xa6c1a781bd05ce)) (q (w 0xcec36186771342 0x80e11f83950726 0x1232173c05d0fe5 0x88441f434f84ee) (w 0x18bc423883d1086 0x28fc1734221869e 0xf1405b8d388803 0x20e42228251076a)))) (q (q (q (w 0x8842008825107a 0xed437340b7908e 0x1df428a852711ea 0x13ec197839311fe) (w 0x20f441f817f0096 0x2de11080b7108e 0x23d424583b508b5 0x11dc2ea852713fe)) (q (w 0x1302110c44506fe 0x2142604251888a 0x20f40d8871d088a 0x54c45e437f816e) (w 0x126411287dd0817 0x6c43bb883d107e 0xe4c4d083950d86 0x9dc41280b71092))) (q (q (w 0x11140da440d85ce 0x20f420681b584f2 0xdfc41c80b71092 0xc341f340b7908e) (w 0x9dc41f88430bf6 0x1da186c2e7016e 0xd3c2cc851d0bfa 0x55c0078a3f1072)) (q (w 0x1df4186857f107e 0x1de17380b70726 0x1b0c23b842f050d 0x14a40bf8989072a) (w 0x210c2fd83930efa 0x2dfa186c277107e 0x20fc28e817f184a 0x15fc02584fb0a0e)))))) (q (q (q (q (q (w 0x2dc1c9877d061a 0x28f203bc07705ce 0xcbc382859906a6 0xa6c0f681cc861b) (w 0x66c16184f7053e 0xc3411f85d7044a 0x55c0798a3f1072 0x1534412883f1092)) (q (w 0x1b0c0d887850eee 0xe4c4d083950cee 0xa6e0ab80f2844b 0x1dc1738225016d) (w 0x9dc037828680ef 0x5fc2fd83950d86 0x2dc112c277107e 0xd4a03bc07705ce))) (q (q (w 0x1dc42340b78a22 0xa7e5d487f280ef 0x20e2186c3950d22 0x210c51f834f8fa2) (w 0xcbc37b883f107a 0x1db42f4437f861a 0x106413080d10cbe 0xa2411e810b08e2)) (q (w 0x89c1fd8c230506 0x20fc41d823f02fe 0x1b0c145862f104a 0x26841978713072a) (w 0x184121835d0726 0x1dc3068507058a 0xdfc1868bc90217 0x79c144422780ee)))) (q (q (q (w 0x115c11f817f07d6 0x20fc41e88431072 0x1bdc1ca86c3104a 0xdfc1138bc9065e) (w 0x28fc14f41e780ee 0x39a113c3950d22 0x9dc614895d0332 0xfc40834243847e)) (q (w 0x33c36f807d063a 0x41e41283950d22 0xfc427c842508fd 0x1f441d88f30876) (w 0x1f0c073847d04ce 0x90c08387f302b6 0x209441f883904f2 0x79c272862f04ee))) (q (q (w 0x1c1437b83950d86 0x1dc5e48227065e 0xa2418587a680fb 0x210c3f9817f028a) (w 0x8fc1ca86c3107e 0x51603e81e7104a 0xa24249808101cd 0x20fc421883902fe)) (q (w 0x8fc1ca86c304ee 0x79c0a2810b104a 0x1f603b8bc900fa 0xddc07b8af50069) (w 0x3de6ac87dc8103 0x212441d8547150a 0x1f4035883d1086 0x1e1438e830d0a0e))))) (q (q (q (q (w 0x1c4c1ca86770362 0x210a035c825065e 0x1bdc41f883d069e 0x17ba035c06b065e) (w 0xb0a085c83b02ae 0x5dc15981bb0536 0x8fc0ad80e70512 0xe5433b86c3104a)) (q (w 0x9dc03e806b0a0e 0x1bc144407d861a 0x8fc186883f02fe 0x1b0c0358277104a) (w 0x1fca035c07d072a 0x1a6a03ec83f01fe 0x128c41d40ff8a56 0x1da0a2c84908ae))) (q (q (w 0x1ae03581e79792 0x151c07189190fb9 0x130441d89450512 0x12c162817f1092) (w 0x20f411f830d147e 0x1e140358825107e 0xe5433b86c30362 0x38e283832f0e26)) (q (w 0x90e1d18a7f05c5 0x16d2071c0e303cd 0x16041eb8373057e 0x13dc1cc8b9a83cf) (w 0x11e408b8c7a8507 0xd5a08bc3dd070a 0x20943f9883b019e 0x79c52e8a430916)))) (q (q (q (w 0x1ac0718507022e 0x1dc5e48a3f00ee 0x209407e85ac819f 0xb14186815701e6) (w 0x38c06785070486 0x1dc5e4807700d6 0xb7c2f98ca6819f 0x29ac16180e11af2)) (q (w 0x15fc4fc8b170376 0x7b414140e3967e 0xb0c0dd81cd0ac6 0x10a08bc54d0336) (w 0x23dc58b835d015e 0x872021cb3f0afe 0x1f04021815302b2 0xcbc37b870506aa))) (q (q (w 0x20ac41688270642 0x1dc1868507019e 0x11843d3404380d6 0x54c0ac80af8dca) (w 0x20f413c83550f86 0xcbc33b870501c6 0x10c11f8507072a 0xc34067806b00ee)) (q (w 0x20ac05888288087 0x1ac283804300ae 0x118407b40b1819e 0x20ec42484910a8e) (w 0x19dc0d88785107a 0x2c41978713072a 0x141c067804300ae 0x1dc5e4830d00d6))))))) (q (w 0x34433582068087 0x12fc14483ab047a 0x20e4424823f02fe 0x1c74412883f107a) (w 0x33c1ca86c30362 0x10c03585070096 0x21c0771792 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,14698537099),(7,5132063720829809803322679857987740),(9,13893034119),(12,10671505521),(13,1117019163707097185),(14,157236269932555),(15,87419563778139),(16,1008923428546789520),(17,9187428918740993122419),(18,50032745373715),(20,15772377202),(21,71032730817071915744944174),(22,58830448975883),(23,55497419014481076609429381625258631186),(24,139104395567159),(25,9335174030109896728654),(26,1058466873409659014),(27,76473302833720013427794067),(29,129207784136843),(30,8670987630975223283758),(31,8080444104493258334323),(32,1058469619772219438),(33,1058472371303170103),(34,9335137998011993366625),(35,12323479010009252757583),(36,8523238029752802369582),(37,9335137998015013797935),(38,9298276037814301646908),(39,9150666050926625734753),(40,60149737269758787654810196241998233606),(42,9731891246),(43,9335137998015014060238),(44,10671497262),(46,16644522015),(47,10671448110),(49,13892673582),(50,10671415342),(52,76471420797393502849982491),(53,1080993118621745207),(54,711647915223859247),(55,123707273240599),(56,927820697337643055),(57,63228093358106),(58,128658297274574),(59,1117021915640709175),(60,1035891143395065898),(61,1085497266796634158),(62,93700237234039634436481071),(64,9298240006267967594703),(66,12987566294214372171873),(68,9150593986733705986141),(70,66528171450393),(71,28110587807869520008265734),(76,1058466322848080019),(77,9187564032779678744752),(79,8043627195683057156252),(80,13355924648407215857675),(82,281379258510763385941133587263205122780148179197894710),(83,851248505401106459),(84,1053968764427460658),(85,68312389427989571186147442),(86,1139547611097399374),(87,1135020366265188449),(89,4243210557447610237006),(90,614091105900306089425457766568),(91,103367622162051221562908697),(93,1540297598517370905),(94,83566574952471),(95,15235211379),(98,224853819121674),(100,563003285842812945),(101,4464630036425815482399),(102,108207716346633456483983430),(103,1058472370162319415),(105,10402127894),(106,1058466319626756211),(109,1085495067505139758),(110,71031291678273249297186862),(111,1035928528602734689),(112,132503030800430),(113,52177330900754657899830492637876863022),(114,9298140883638408863804),(115,12215058455),(116,15089954598690576482310),(117,5132063720829809807805934358913071),(120,7505118023555179703296150748282930),(121,138550948626493),(122,34760565182894980355907613),(125,623996741465770995364395901016),(126,119857236893723),(127,279806186981668449480836743208),(128,284758549830683712087677796358),(129,59485265268544525803150469104295788561),(130,436897547735916618),(131,1013412175437815839),(132,13892722734),(133,7708172398803799100703883526037563),(134,15099740188),(135,11437526317883374034969),(136,1013424829015400495),(139,156338702551619783127629857190396241358459945764475866244800954408),(140,15436726346),(141,1414190210337841178),(142,1585399025263312984),(145,128102769434758),(147,8855473096555181645854),(151,4612203994514123972650),(153,109416273159295822887477290),(154,1085494517749325969),(155,1085495068377850032),(156,9335043393282626437235),(158,481941788937347119),(160,792727003308638254),(162,1135039062124118113),(163,6899902026120057217070),(164,13208949747138566045766),(165,19193389082),(166,1117005967889539152),(176,1139543212648259791),(182,220455571390504),(183,8892366574258851520558),(188,9335115471219240435867),(189,31131758528153741401669642),(190,927828944950026287),(194,100616656707630),(195,92919940833326),(196,1117019166458962054),(198,100616522227758),(199,824250549150687278),(200,13893034135),(201,72846304045471340074418358),(202,119857237205085),(203,4665464295148688577252307927875630),(204,15100747806),(206,1612345298024603689),(207,66528037576783),(210,1121528814138679501),(211,11878653994),(212,128655343083563),(213,128658296430691),(214,8597218666330316947502),(215,950359589014364275),(216,413),(217,1139543212648169641),(218,69520835249416027406868559),(219,9335137998015013806126),(220,1103448435669565496),(227,113652235457531251960594505),(228,74961665642067901669072952),(229,1360166259886776358),(231,9298240006267967348906),(232,102815948431406),(233,1085496718316118062),(236,102815813951534),(237,1067416340786896938),(238,1058470171138678830),(240,76171219020335034714685486),(241,343),(242,1053936882281431087),(244,3221610538),(245,8120967248),(247,66194370739048437453832234),(249,7140032177226853706167307669209185),(251,1139534413333717165),(253,1053962173397491738),(256,102816485367922),(257,20771641892938202008934586470543843375),(258,132506923425997),(260,166029477404714),(261,871585959134056324671609110625),(262,166029410254886),(263,97318256042030),(264,11879669806),(265,8043492070650799120522),(266,1135043460572610649),(267,96768433111086),(272,9335137998007966638136),(273,4464575984982607462439),(274,9150621012179961700399),(275,13891985454),(276,1837530776011939919),(278,797231703320035375),(279,16644833360),(280,623997044324487281515031126223),(281,6510280784),(283,11585118260682304167978),(284,111226488611836796655501359),(288,1053958323831988271),(290,4243124977508542398470),(291,72844680538322124657705006),(292,132503232192558),(294,139104664068210),(296,138553095823457),(297,102816350888050),(298,819754100241612915),(300,1139543212648267957),(302,75264635254997320633229446),(303,9298240006267967332398),(305,1504334232373297231),(306,1035941174596796438),(307,56630755057686),(308,134702725243050),(309,8634062628074497925234),(310,6107160605),(311,6899902023371278147630),(312,76473192009122788559372335),(313,75264192573692292235722867),(314,842273747042099354),(316,15436726343),(317,12618581872588349693977),(318,626472622134709627167687671923),(319,1099002567986659442),(320,846785747436581176239911788595),(322,253974),(323,1396146674501730326),(324,1396146124410372118),(325,416),(326,16644833489),(327,9335169526511208603694),(328,71031291804385585078034547),(329,10552546503346256011290),(336,6912860234),(338,846779546095403054),(339,467997858884264295008499187759),(340,130307833176253),(341,6936818045460759527558),(342,101716235460654),(343,71032730812578761746235438),(344,13651153631026661310514),(346,481918149437308975),(348,846779545893888046),(350,8080516174183534911534),(352,37783396497502135961526363),(353,1414163272303001642),(354,8670987648569691291695),(355,6510313552),(356,8560329705973458714759),(358,6510207053),(361,34759975017691210471366678),(368,8120967260),(369,9335174030111171772494),(370,1504258905692782599),(371,16644522142),(372,4612231017210392829981),(373,6510313560),(374,1085468126920122414),(381,9150593986733705797712),(382,6936818045460759494702),(384,126458871079046),(385,9334894774494520754291),(386,71031291808886434852552750),(387,56628540203050),(388,8634062628076712517679),(391,220457719136328),(397,1058449279075737739),(399,916146359718113031114648567858),(401,8634112177563386011744),(404,563003285842837578),(405,450591),(406,986372987299758102),(407,428),(408,1080987069696835665),(410,6899911046514793930798),(411,1139543211641364653),(412,69521278336085707285266462),(413,563016481593032760),(414,136901614207129),(415,13892640814),(416,8633918497493259206703),(419,91277847448039477437923375),(420,8080583734776156119155),(421,70729060223369592003510319),(422,68725987041368),(424,253978),(425,1540297597712261145),(428,6936818046562150465651),(429,76473450479735695974989871),(431,13651644583316340760626),(433,8892344070006086434985),(435,9335169526510470668403),(436,76169189527141825707958298),(437,66524144877593),(438,32039633624114613744893979),(439,128654404575279),(440,554662426383214016270531952776),(444,1062963870932803631),(445,1058449279075696686),(446,1058448728715903022),(449,193522167455836),(450,1121528812326428718),(451,8670987648019868377134),(452,132503030603822),(453,626472622171607629907098492975),(455,1630361895557537869),(457,420),(458,432),(460,72846525437937515333238830),(461,2080587798),(462,130306826412147),(463,424),(464,13872514559911175585817),(466,8634062628076712550547),(467,481935743771099215),(468,183623811194954),(470,9334894760748007702574),(475,626472622171607635956560248947),(476,517970588104065103),(477,842267148361449518),(478,8633913992795328397358),(479,157236269932573),(480,563012082338488349),(481,13356005718149585920045),(486,9335156015710917484658),(487,1058470171944525939),(490,68725987016733),(492,544997684231667760),(495,9335137998014544150709),(497,1294358),(498,563012083009781840),(499,544997684231733304),(500,517972787932479526),(501,62128917250127),(503,8892123343589384847416),(505,1139543212715114672),(508,1135037413930401981),(510,9335137998015349202990),(512,136353334902830),(513,120410819158130),(515,120410684416114),(516,463915846897950751),(517,1116992773817606201),(521,921139219441970303187357696050),(522,63779392733266),(525,12618036862264231256095),(526,132503030833198),(528,1085495068377948360),(529,14020088509751536082989),(532,62129319829521),(533,9298086840444423774296),(537,103371644007166290231492690),(538,563016481593065532),(539,188022394503190),(540,4612194984014454849553),(543,50033081270342),(544,1747449987975569480),(548,66526963761232),(549,1139531664017686696),(552,15054128499943426236495),(555,131955220553809),(557,66526963794000),(558,517972787932512298),(559,136903761952921),(562,1058470170803527726),(564,136354476007629),(565,1540287703315791951),(567,986399379404505203),(569,26391433527334),(571,66527433523256),(579,986399379404070995),(582,136354878374003),(583,113261911728154),(588,4612231017210728374301),(593,68725987041360),(595,108203325485551235583762511),(597,517973337956999210),(598,68727597703259),(602,842271545871089778),(605,121510733349021),(608,138553095626840),(609,1892383),(614,15705333875),(615,1135028616763613340),(618,106394770402106484743864417),(619,1585333595798102089),(621,8523409193480704614602),(622,1490975),(623,183625354698826),(625,43433863667734),(627,114856254893638867550675059),(629,1693419988130136120),(630,1693419988130267224),(631,106394622638973023098249308),(635,1711436585663037500),(643,15436898419),(644,16443400306),(656,9335169523761758765171),(664,36573880323514957748928556),(666,931039717331005828323848421448),(675,940939013525403965817992208413),(676,70730278001253119375802483),(677,990912329109028979),(679,986399381619105906),(683,1058469622188712051),(700,9335169523761758806131),(701,3383355),(707,7626493056676983223126425174900808),(711,1080994218401956011),(713,9298240006267967209642),(723,56628540211247),(725,6936818044912748806259),(733,109416420787298211269074986),(735,871585959134110393705593700449),(740,1139531114798620787),(743,1585320401255915597),(744,842273747041992818),(745,70730241049186286936604787),(753,1103481976277581939),(754,6899902032168378056819),(757,4243233054552609906714),(758,128457002446228620770697258),(762,8634112154473709068347),(763,108207494967663784778072111),(765,1117016414861123641),(766,132506252378321),(815,213856219643910),(821,224851335921670),(822,224853617901608),(826,3514655),(827,3547451),(840,3547423),(842,1085496717511073962),(843,216059672625224),(848,1139544862318362829),(855,3547439),(856,1058448728715944075),(860,13909362977973501091862),(865,3547447),(879,157233854013466),(880,224306009833544),(882,138548934877277),(883,193522167455824),(891,3514703),(898,3514711),(905,3514715),(915,986403780672577675),(916,8634008574435555270803),(925,75264524637605818181296335),(958,3449191),(990,100066162573335),(999,13651108587333000847410),(1012,76171219020328988810018988),(1013,614091105900292572028834799814),(1024,129205167022126),(1041,1085496717980688557),(1047,1062978719843835950),(1091,131951059410991),(1098,102816753819818),(1099,9335137990317962666160),(1100,11437733490063571353655),(1107,1053957225595887754),(1118,136351656902713),(1122,3481959),(1136,1540294300586934342),(1137,1360145915297792047),(1142,129758144053387),(1145,121504357154906),(1147,1139543212648317130),(1151,3514721),(1153,2744623),(1160,102814874558598),(1162,1013431426891784399),(1165,1139531116141191322),(1167,113810124980358),(1172,1058466322915647686),(1173,120407194820742),(1184,139103053766856),(1185,1117015865104736310),(1186,11437499272096421175334),(1188,213310893555784),(1194,10671505486),(1199,1139534415481421978),(1202,2892111),(1216,716158658924912719),(1222,120410617782426),(1229,129206173802669),(1230,100954604024655382099796042),(1232,3449203),(1234,9298244509318241452204),(1235,623996742093032377855052742828),(1236,623996742093032377854448730280),(1237,10537345054),(1240,8634062630277010899082),(1245,1135028614817284268),(1246,8486484158686758821927),(1248,102816753819802),(1249,986399381686542483),(1253,1918659564040838266886),(1257,1035948324778795213),(1259,138546586230899),(1260,13651153631026661179442),(1263,9298167940976408625341),(1264,76170591763467142023053466),(1266,990912328639144095),(1269,132505379938511),(1274,72846488503903778604712080),(1275,15772434571),(1276,1139543212648317098),(1279,1139544862318485724),(1280,129207314767950),(1283,2040035),(1284,1859767),(1290,139100906021032),(1292,990912328639144083),(1293,3481963),(1296,3416427),(1307,986391134678106271),(1310,15100796952),(1311,13892837422),(1313,1085491220020134095),(1314,9335137992516986142927),(1316,1058466323049865370),(1320,121510599155912),(1321,8634067138824709456076),(1324,9150670557827942711496),(1326,136904298930380),(1329,986391685037965471),(1330,13356005721448725102666),(1335,123709622419609),(1340,1008927827197239452),(1347,8486322008206566809616),(1365,1585329197751697487),(1366,1035942277397692616),(1383,9298244509318241714380),(1401,1139544860908806301),(1403,1540284404378034201),(1405,1085481323140030609),(1416,4381495706021261461097490666356870),(1430,940872213253382008009491488797),(1434,76473450488742895968469198),(1436,130305953980587),(1439,1085496717980950733),(1441,198465338834984),(1444,132506990739537),(1454,9298244509318174605513),(1467,183625354707023),(1476,986403230916870298),(1487,13651153627726985224245),(1489,129207784562827),(1494,76171514199766512648708300),(1497,1288079525166899231),(1498,9298244509318241714379),(1508,2039922),(1511,9335137988668561154249),(1512,94909975052706117683920943),(1521,986403780672577695),(1522,102816485294234),(1526,120960977551507),(1528,120411087610010),(1534,103366643761299),(1537,136905037275306),(1539,1139531116342476954),(1546,1135011021960085660),(1547,1135011021960126620),(1556,11437499272096421175318),(1560,71637525817823699488276651),(1567,128108541304966),(1568,126458401448070),(1569,129207784546474),(1571,11585118260681968443421),(1590,1504258906900783121),(1592,10671505454),(1593,1892466),(1594,8080516178031825715357),(1596,842273747646120104),(1597,1121528813467541680),(1598,10671562780),(1599,15435685959),(1618,1085491220020134100),(1619,1139544862318485692),(1624,13355929156955920621615),(1635,136354475475033),(1639,12281716825),(1641,9298280541963685331113),(1642,102816485187731),(1646,9298086833846011830353),(1649,114852565094406981922807837),(1650,1499250),(1654,9150404784419448447030),(1662,12618117945200270843926),(1665,11437526291494759424041),(1666,1139513522210095258),(1668,8486430115490425069607),(1669,8265123242997524987979),(1680,1058466873409659027),(1684,1035951624051876045),(1693,1085495068646301872),(1696,1085497268072161425),(1701,103916399558813),(1705,9298001285247925452954),(1724,98967926169768),(1736,842273747645841542),(1737,9335110970919221846163)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45a058c0e300ad 0x30a414b829d0532 0x55c3e180e701e6 0x41c52e87f302b6) (w 0x6c43c280430aae 0x212413c82770d86 0x8fc1ca86770162 0x1ac0678507104a)) (q (w 0x151c08640d180ee 0x2124068883b1766 0x1a4433b87130162 0x6c41ca832f0f0a) (w 0x1ac03b8825047e 0x1ae2838043019e 0x5fc144806f00f9 0x1b0c0218277107e))) (q (q (w 0x1ac412823f072a 0x1fca021c0771792 0x1114059406b947e 0x1be423883d1076) (w 0x130c03540778a16 0x67c41c407d8086 0x2c6423883d1086 0x130c3f9407d80fa)) (q (w 0x28f2067c0430167 0x346423823f06d6 0x2092071c0c30fa5 0x1f407bc0cf01a2) (w 0x122c0dc8ca680fb 0xff40ba825905f2 0x54c07341078062 0x13ac3bf86c31852)))) (q (q (q (w 0x41c42485d7088a 0x211c13b840b04ee 0xff40228174820f 0x2122022c0430062) (w 0x41c3ee80450932 0x1f40218847107a 0x23ca022c0cf104a 0x5d4226825905a6)) (q (w 0x18bc13b87c301ce 0xff40ad85fb0062 0xe82083c4e504ee 0x22f43e180e70d72) (w 0x43613b884902b6 0x1144128043020e 0x116423807d019e 0x2c41f5808500dd))) (q (q (w 0x210c41e8847088a 0x10c285857b0e3a 0x80a037c0f7104a 0x5d203ec8490bae) (w 0x1f401881b304b2 0x11141c183b50916 0x15342bd871d045e 0x209403780450a16)) (q (w 0x3dc41e8043108e 0xf740ae838a808b 0x114639804280df 0x1f60a2883c808b) (w 0x10e02186010089 0x21040d580690dbd 0x10c1ca86910fe6 0xcac09387f8808b))))) (q (q (q (q (w 0x26841af4069844e 0x33e02180858726 0x6ac163848b01e1 0xe4c4d0883d08ae) (w 0x209451f8043047e 0x8fc021808500d2 0x4541b44085904a 0xd7424340f781de)) (q (w 0x6ac5328aab0b8e 0x212442188391082 0x26840d8871d107a 0x28fc1458a210726) (w 0x8fc034804301ee 0x1a207bc085104a 0x21407b807d147e 0x12c40d580f080d3))) (q (q (w 0x1a402183931342 0x34a03ec825047e 0x57c2598481017a 0x171c1ae87dd07e2) (w 0x21040d58a65188e 0x19dc424884300d6 0x28841c989a1072a 0x8fc03480430516)) (q (w 0xf92042c07d104a 0x31437082290a56 0x299405085dd06c2 0x1fcc42081ab0bea) (w 0x20fc42488431072 0x10c1458a2104ee 0x2f6042807d104a 0xd841f2821f01fd)))) (q (q (q (w 0x177c2ee83c70872 0x17d43d383c314ca 0x210c41c88410356 0xa2c510883f1092) (w 0x1f404280bd02ba 0x1a40218277104a 0x1a6412823f019e 0xffc0d081831395)) (q (w 0x171c2ef83e90a26 0x17d413c83c30142 0x212441c88410356 0x28843be8277107e) (w 0xe4c4d0823f0516 0x21cc21487b080fb 0x166c658408590a2 0x21040d585f7068e))) (q (q (w 0x209413b883f1086 0xe4c3be83950d5e 0x1a4021828b1442 0x47205ec0b300d3) (w 0x6c438e844500b6 0x2f4058883d108e 0x342062c0690c02 0x2f403480c50c02)) (q (w 0x2f65e48069904a 0x20fa058c4010161 0x21040e280c5860e 0x34e4128043019f) (w 0x2f240348c730162 0x1740cc40b180d2 0x22f422683e681e3 0x31cc41f80f10f86)))))) (q (q (q (q (q (w 0x1a44218277108e 0x2262034c0bd0162 0xe240ac83bd117a 0x1a4412804304ee) (w 0x1b9a058c05d0fe6 0xb8205ec839078a 0x1ac05e40f1832a 0x15ec38e805d108e)) (q (w 0x1b0c05887a7104a 0x20f40348031072a 0xf1403588388163 0x1ae3f981590f4e) (w 0x39c23b80b7050d 0x8bc03588bd0f86 0xe5419786c30e0a 0x2c4639883f088a))) (q (q (w 0x1744238277107a 0x1743f980d100d7 0x88c1a940b1904a 0x1f0c0738287089a) (w 0x1b0c382815b117a 0x31cc41f8395065e 0x211c13b806b0162 0x31f2035c05d0fe6)) (q (w 0x1fcc42382e10276 0x8fc15a85eb00ba 0x10c420806b104a 0x2c41b587c28163) (w 0x2c64238825047e 0x120a05bc05d1355 0x344958009080e 0x5ac2f340bd80ce)))) (q (q (q (w 0x1dbc39c85370a6a 0x135c18786970b0e 0x127409e80bd1072 0xe0c1c6848b032a) (w 0x2dc3ee844503d6 0x211c412862f0b2a 0xcbc47f805d0fe6 0x210403581b10eee)) (q (w 0x20f4058804300d2 0x1b0c087883e8163 0x86447140b7872a 0x22f43e1845507de) (w 0x211c13b883d0162 0x1ac1ca86af104a 0x2c602180691082 0x25140ab80f50fb9))) (q (q (w 0x2c205ec3950d86 0x1743f9806b044a 0x56c45e80bd18e6 0x21043f9806b0162) (w 0x1740218277104a 0x2c65a1853880d7 0x95c32f876d0825 0x38441c81750142)) (q (w 0x60c04583bd147e 0x18bc4a28c2902ee 0xe54361860d0062 0x10c420828b1442) (w 0xe4c4d0823f0b8e 0x6ac022806b00d2 0x33c4128043107e 0xb0a018c8250086))))) (q (q (q (q (w 0x5b40e084ab03e2 0x984209819d0ede 0x2104054883f0356 0x26843be83950cee) (w 0x209411f80310726 0x1ac306862f0086 0x1ac300806b1792 0xc4421086a08063)) (q (w 0x211c4eb80a8808b 0x2094113807c80d7 0x1f606980430062 0x1f43f98bc900b9) (w 0x28fc0da88388117 0xc4424808b00fa 0x3465e48846819f 0x33e03e883d019e))) (q (q (w 0x20e4061844d04cd 0x6643e1883f147e 0x33c03e80d10286 0x2eb203ec0d30116) (w 0x20e2045c9eb13a6 0xe0c51f86e51302 0x6c438e883d045e 0x43442340c3908e)) (q (w 0x20943f980c318e6 0x30e018805d00fa 0x112427683430a69 0x108c336873f088a) (w 0x165411f85d71a06 0x1ddc03e850b00d2 0x8dc36181b10f0a 0x20941ca8677038a)))) (q (q (q (w 0x1f463980311092 0x22f40af8bd080d3 0xc413b80bd047e 0x1743f988250086) (w 0x211c034883d18e6 0x21041ca867700fa 0x1f2018c0c30086 0x204c018c0310c02)) (q (w 0x10a02ec6090087 0x180c17340698c06 0x2f651f807d8086 0x8ec37083f70b89) (w 0x6f40bd866b0bb6 0x8241e583d10386 0x1e9c11c80830302 0x16c4aa81cb110e))) (q (q (w 0x210c41f88471076 0x141c16283a3104a 0xe5435781b10ea6 0xb9c05e83931342) (w 0x822041c04319ca 0x20c02d88870352 0x2f41ca86af05ce 0x30e00980428107)) (q (w 0x141c42482c50215 0x20941738ce500de 0x1c4c00d883d0106 0x19dc0d88785065e) (w 0x33e02180bd072a 0x238c1bc81db19c9 0x33c42081a900b6 0x20f41ca83dd0d5e))))))) (q (q (q (q (q (q (w 0x2f4412883f0036 0x30c17380430106 0x20e03480430c12 0x2f61d181a505c5) (w 0x20e44098ccf07d5 0x20f404180311086 0x20fc21487a68063 0xc40ae80831072)) (q (w 0x104004403185ce 0x1a401888428187 0x37a018c0430c12 0x135441e40cf80aa) (w 0x54c04181b10e3a 0x1c742df883c81a3 0xf140f540d38106 0x21fc42887b101eb))) (q (q (w 0x3fe032818881ef 0xbaa083c07d0086 0x12c0aa84450dca 0x42e42385070062) (w 0xc4025883d01a2 0x34603e81070a0e 0x5c14a82970391 0x37c4ec80d9046a)) (q (w 0xd741f8899d108e 0x45424584850906 0x42c06881f309de 0x1bdc47f89a1107a) (w 0xc4025832f0726 0x41c02180830a0e 0x14c06f401780fa 0x15a44fa40d1908e)))) (q (q (q (w 0x210447184ab0432 0xc4412883f0352 0x3441ca86af0106 0xc41b38043107a) (w 0x114405080e881b3 0x21240d5806b1082 0x286c04188251072 0x37c06c800b073e)) (q (w 0xcbc47f883d108e 0x1f40838043002e 0x1ae0688042802f 0xc4025820b01a5) (w 0xcbc47f81b10a0e 0x12e41e806b0106 0x5c025808300e9 0x5e02e807d020e))) (q (q (w 0x294a025c15700f9 0xc4041800f06ce 0x91407c811a801f 0x1294151852f0a62) (w 0xba419d84ed09ee 0x3c42480f30bae 0x11ac06083f107ea 0x17441f844d04ce)) (q (w 0x56c3e180831072 0xe5433b877700fa 0x12c3ee832f0e0a 0x20942bd878509ce) (w 0x5a007c017108e 0x15c0fd40178096 0x1f7407e8ce31092 0xc404188251076))))) (q (q (q (q (w 0x6c43c280170a0e 0x211c0218609001e 0x20ec67e87c2801f 0x1e6c63687ca802f) (w 0x1a400740318f8a 0x1f7c1ea8858801f 0x3c672404b909a 0x574038400f8086)) (q (w 0x17615d800e8087 0x3c4008a010acd 0x159c1ae82a080d3 0x1a400788010a0e) (w 0x4e2034c83f0a0e 0x1a4014406b88f6 0x153c19f800880d3 0x141c007806306ee))) (q (q (w 0x18e007837708ca 0x1ae007806b0bc9 0x1ac5fe80a3006d 0xa341d94037801e) (w 0x1e40a4835d0632 0x231442088470356 0xe0c43f406b873e 0x28641ae848b08ba)) (q (w 0x1e600789c30146 0x1f643c812f1119 0xb7413781af1361 0x3a041c00f17ca) (w 0x80400740a18496 0x346178800e8183 0x3a069c2ef001d 0x77c00740d983ae)))) (q (q (q (w 0x3ce400800e81d3 0x3a07cc4b5001d 0x4ac00740fd825a 0x42e08f800e820f) (w 0x3a086c129001d 0xb44007410f824a 0x44e089800e822b 0x3a08bc121001d)) (q (w 0xb64007411b85aa 0x48616d800e823f 0x3a092c2d7001d 0xb74007412785ee) (w 0x4ae0e8800e8253 0x3a096c1d9001d 0x93c007413984a6 0x4f6165800e8277))) (q (q (w 0x3a0a1c1d5001d 0xbcc007414585ea 0x556167800e8293 0x3a0b5c729001d) (w 0x9a4007416d9382 0x5ee120800e82ef 0x3a0c1ca19001d 0x9bc00741998e4e)) (q (w 0x676138800e8337 0x3a0cfc2a5001d 0x225400741a1855e 0x6d663c800e8353) (w 0x3a0dcc9c3001d 0xae400741bd9a0a 0x70e66a800e8383 0x3a0e2c2bd001d)))))) (q (q (q (q (q (w 0x244400741c9942a 0x7466a5800e839b 0x3a0eac5c9001d 0xa9c00741d785fa) (w 0x76e182800e83b3 0x3a0efc2ab001d 0x354c00741e7866a 0x7c61a0800e83db)) (q (w 0x3a0f9c34b001d 0xd6400742018ba2 0x81e2d5800e8407 0x3a10ec37b001d) (w 0xdf4007421f8d62 0x8964f2800e8447 0x3a01ec03d001d 0x31d40074227874a))) (q (q (w 0x8be417800e8453 0x3a0dbc1b7001d 0xc2400741e183c2 0x8e613a800e846f) (w 0x3a11dc291001d 0x2f8c007423d8636 0x906123800e847f 0x3a121c5e5001d)) (q (w 0x298c00742459046 0x2ae055800e848f 0x3a125c303001d 0xe1c00741f783ee) (w 0x27e04f800e849f 0x3a129caf3001d 0x17400040dd81ba 0x95e12f800e8003)))) (q (q (q (w 0x3a12cc337001d 0xd24007425f97ca 0x99e51b800e84c3 0x3a134c3ad001d) (w 0x5bc007426f8776 0x126024800e82df 0x3a0a3c147001d 0x3644007402b8056)) (q (w 0x14602e8050801f 0x214202ec4dd0fe5 0x9c644087e70782 0x9bc07c84070155) (w 0x12e1f5804a84eb 0x1ae0dd806b19c9 0xa0e002812d0ba5 0x9f414a4287809e))) (q (q (w 0x2e41cd87f284fb 0x3bc08a815504fa 0x13c0c6812b050e 0x854596807c8173) (w 0x42c3ee804b04e2 0x6c43c280b9050e 0x12e67281bb1086 0x231443484a710cd)) (q (w 0x21bc4268ce5073e 0x210c034806b0096 0x41c094404b80ba 0x34009800f0012) (w 0x154198814c80d7 0x129c434407d809e 0x1f44378867109a 0x3394421839f118a))))) (q (q (q (q (w 0x1a402e804b00d6 0x215a025c05d0c06 0x111440188790836 0x1212035c4331286) (w 0x5d41c080e1112e 0x4b407980d106ce 0x2be1c480ae80fb 0xcfc197870500d5)) (q (w 0xfc4203883d0012 0x1414246812d0156 0x18e459a40ab81e6 0x9340ba80e107e6) (w 0x2e402a84d48173 0x55403583f104fe 0x1c140d8871d0216 0x41c004833f065e))) (q (q (w 0x1414246812d0156 0x156079804b02de 0x1a4402a82931031 0x15605580ef072a) (w 0x1c74222807910f1 0x60c24581b105d6 0xcac3fc40798146 0x6ec13780791032)) (q (w 0x1e60798055027a 0x45414140ab867e 0x15403c80ab01e6 0x219c204884c80f3) (w 0x78c03588190ff2 0x3e419f89b107e2 0x4b402a811500f2 0x2bc41e405581e6)))) (q (q (q (w 0x28c4dd818280d7 0x1e610e824304be 0x1a4440986df0fe5 0x6b41d780da8157) (w 0x28c12481750912 0x90c041825f0252 0x2ac1ca40af82de 0x277a05cc12901de)) (q (w 0x12142018897026e 0x61c00480390332 0x85c0a0819f035a 0x30409c824902ea) (w 0x5bc02a848d0172 0x1e411140558096 0x9e421b407981e6 0x18b421d845f0f7a))) (q (q (w 0x2ac0bb81a90e0e 0x992055c0f305fe 0x18b421d845f0f7a 0x2ac101811b0bc6) (w 0x1e4077810b020e 0x1a5460181b70732 0x281c0b780f300c6 0x1e602a804b1792)) (q (w 0xcc5f882110135 0x2e22019c3a31236 0x164410885b5075e 0xcc0458313062a) (w 0x2f2403c816f015e 0x59a019c04b00aa 0xce019810b0212 0x16cc5f683970a91)))))))) (q (q (q (q (q (q (q (w 0x5d40708543112e 0x26e0928bc9037a 0x150403d839d062d 0x1466981e1032e) (w 0x26c405184050136 0x5bc5e4819b0ba6 0x35e40e1806a80f7 0x101404d807b01c2)) (q (w 0x2bc4d885d30146 0x12c5e4816f0336 0x15603c803300aa 0x154077848f0fe5) (w 0x141c01540338066 0x3cc11182010482 0x540c682948057 0x72417f81a90012))) (q (q (w 0x71420e81b50236 0x8a401580fd020e 0x62200ac0f305da 0xcc301802b8026) (w 0xe040dc85d280ab 0x1e61b3812d00fa 0x1e403dc239042d 0x1e600a8603051e)) (q (w 0x26a44d381850529 0x174c09d82270157 0x180c00a812b025a 0xac443840b980f2) (w 0x85c0c782350646 0x1e405c88470252 0x5430183931342 0x1f4069806a802b)))) (q (q (q (w 0x6d409481251af2 0x339400a841d01c2 0xcc02580550c06 0x3bc0a587f2802b) (w 0x54019c3950d22 0x1fcc1df87dc802b 0x49c1ca86911076 0x15612888468097)) (q (w 0x68201dc03b0341 0x1ae283803b0336 0x6a03cc0130035 0x1e603c81a10006) (w 0x76c0e6826d0fc5 0x141c02e801303ba 0x93c00a885b0ff2 0x17400a850700f2))) (q (q (w 0x17203cc05d19ca 0x3d43d5407d8056 0xfdc1d340b99096 0x19ac32f86e10882) (w 0x173c00e84d7004a 0x3dc05c883906ca 0x6c438e83950d22 0x2e422283388173)) (q (w 0x211c06f80cf0016 0x1f403c805d002a 0x144192843e8173 0x342c4268025003a) (w 0x219c42d88690646 0x1a4450d80b90ff2 0x1e403e8395073e 0x180c02e8ce5002a))))) (q (q (q (q (w 0x5140e0401580ba 0xb94028407982ea 0x372028c36509fa 0x5203ec05f00ca) (w 0x19400440b9947e 0x4341358c708183 0x54086807d0172 0x45c06040cf891a)) (q (w 0x211c0ca83828183 0x33c246806504d2 0x20f400a81b10e3a 0x15641e80cf00aa) (w 0x3a060c10f0181 0x88c03280cf80be 0x144c308841481a7 0x13f446283fb0772))) (q (q (w 0x216c434839f19ca 0x5206dc8670642 0xe1202ac05501fe 0x4fc26885930042) (w 0x8bc24181750c7e 0xf3c02c81af007a 0x88c10e825f0a0e 0x43402a80f300fa)) (q (w 0x11744274021802a 0x25045f6835d0752 0xcc44218023010a 0x154068809b00f2) (w 0x91c0868059080a 0x2782011c0150146 0x3b401383110702 0x7b421581710876)))) (q (q (q (w 0xc40a9833d0046 0x25c02c881315ee 0x26c411383f10146 0x51c0dd812b04de) (w 0x1bdc08680550106 0x8400a832f0e0a 0x19402a8bc90172 0xfc41404023802a)) (q (w 0x51c0dd81ef1362 0x206408680830646 0x219c426832110d2 0x1545e4832f0e0a) (w 0x8c00a80b90042 0x28fc035807c8043 0x9e12e80ec8047 0x8451f802300e9))) (q (q (w 0x1ac5e44015802a 0xc605c802100aa 0xc402cc0ef03f5 0x2f2401080150172) (w 0x5602a860300aa 0x13e2010c12d04e9 0x3292018c485114e 0xe7a02ac5fd0fd2)) (q (w 0xb7c026406b8bda 0x216131883880fb 0x33205cc32f0dee 0x1cec52240cd84f2) (w 0x8d41af40dd8462 0x5c42340df8252 0x3b651f805c802f 0x1f0c423827906a5)))))) (q (q (q (q (q (w 0x3b40ad832f0e0a 0x3d602e80151026 0x8740ab80371829 0x2f24011803d0446) (w 0x5450385671806 0x8e07980f500ba 0x8c0868a3f0075 0x8e07a805d140e)) (q (w 0xcbc37b815d0109 0xde02e80ed002a 0x8444d2862500a9 0x174c05184050136) (w 0x3d40b78bc9015e 0x17402f89b1002a 0xde01b80ed0046 0x8c01b80ed00e9))) (q (q (w 0x4340768058806f 0x2f2402e8023006e 0xab414a402381ea 0x3441098175030a) (w 0xde079811b024e 0x24c0d484cf1621 0x84c098817509f2 0xf740af8a6f02c6)) (q (w 0x4240e88164807b 0xdc12b82ed007a 0x3c0ed811b03fe 0x141c1178c4303ba) (w 0x54020806319ca 0x27da01bc0f30046 0x88c100800f0a0e 0x3cc01180150082)))) (q (q (q (w 0x1a4504803a807b 0xde01e80370046 0x12c44af84050a41 0x163c0eb82df009a) (w 0x4a413780151a52 0x3394009800d001e 0x8c30180370046 0x8c00981d70096)) (q (w 0x4c0eb82df009a 0x180c0118ce5006e 0x3841b1403b8046 0x257c0688079080a) (w 0xfe410885b4807b 0x4a4694826f007a 0x4c00681d7001e 0xf600a83dd0046))) (q (q (w 0x4c61f82110b6d 0x541ee87eb0046 0x12e0da81288083 0xbb405a85b7083a) (w 0xf74011803d0082 0x180c011403d802a 0xee01b803b007a 0x2ce432085790a11)) (q (w 0x5425884850062 0x75a018c12d1362 0x84018802300fa 0x8601b803b0a0a) (w 0x8400285d319c9 0xdc01d8023025a 0x11bc01c85d28043 0x8410081290276))))) (q (q (q (q (w 0x8601180370076 0xec011806b19c9 0xe60dd8021006e 0xe4c4d0802101bd) (w 0xdc01180390402 0xe60fb804a8043 0x8601186030041 0x286c018c0310b75)) (q (w 0xec0118ce5073e 0xa52020c1bb006e 0x83c070817502da 0x174c04e813b0156) (w 0x4ac0118ce51362 0x6ec02085bb025a 0x84672839f1436 0x10601b803b0046))) (q (q (w 0x47c0948c1700f5 0x94028404b8452 0x20e441d8365003a 0x1bdc33a883f1082) (w 0x1fcc1cf8a1b065e 0x10417680390096 0x8467280370076 0x8c3018023002a)) (q (w 0x860668846803b 0x72012c39f118a 0x84672401d8066 0x34c1cf88c5147e) (w 0x30a010c01d0046 0x82019c117021e 0x269a010c01d0182 0x9bc0f382110062)))) (q (q (q (w 0x19467281bb0256 0x8401e839f1436 0xc600e802301a6 0x48416f815701c9) (w 0x12c423801d19ca 0xc417680150072 0x19406780230042 0x162010c01d0046)) (q (w 0x840868033147e 0x8c00a8ce5003a 0x85a00ac0230c06 0x47a00ec1f90a46) (w 0x2cc00a402180fa 0xc630080148047 0x4ac019c04918e5 0x81a01bc023002a))) (q (q (w 0x1241258257003a 0x8400a8023006e 0x8c01b80490496 0x7600a8c73002a) (w 0x5400e81730065 0x304011401d8046 0x54300801d0043 0x204c0738288803b)) (q (w 0xde0e980488067 0x47c16f814901c9 0x28fc01b80830496 0xc4024812b108e) (w 0x7401180150042 0x54304801518e6 0x7622f8026802b 0x14b414483270201))))))) (q (q (q (q (q (q (w 0x17dc0bf812f07d2 0x8641f88491082 0x23a011c23503e1 0x96c21a84f70722) (w 0xfa2000c0910002 0xb400081810022 0xcbc33a82850296 0xe4c4d085c30f0a)) (q (w 0x1ddc1cf88c5038e 0x6fc05840018362 0x462d383070346 0x81a013c17f08e5) (w 0x5540bc4031839e 0x15c4fc857f11ee 0x20f42568846806f 0x2941c140399076))) (q (q (w 0x208440c894303d6 0x180c02e403b99da 0xed42a584f8807b 0x10626f8b7706ba) (w 0xd4406580c7005d 0x20e442383e304f2 0xbe19786f7107e 0x1fcc059854d007a)) (q (w 0xf405980248093 0x420a40258092 0x137c48182088003 0xd740dd83b70432) (w 0x23dc4fc803700ae 0x2a201bc839002a 0x197c11a89490bb2 0x135c001800b033a)))) (q (q (q (w 0x23fc423801b059a 0x12c4020400b865e 0x29c08f40419072 0x104099883b0376) (w 0x21c510800b107a 0xa2c01686f701de 0x6ac19784e306a2 0x141c42480371082)) (q (w 0x2e41f8839002a 0x2016c54d005d 0x175c01688410356 0x9dc41f88470016) (w 0x2cc00a802500ba 0xc2e94001807a 0x600087f28017 0x24007810703e1))) (q (q (w 0x23ca012c015001a 0x11b404080350c5e 0x57c13687dc805b 0x20f41fd80bb0f86) (w 0xcbc38288471076 0x141c027802d005f 0x13c017402d8026 0xf4059802d004a)) (q (w 0x4009805d0002 0x2bec0ba402d80ba 0x6e41f081d9155a 0x644004806d020e) (w 0x4c122801506ee 0x6c01740359746 0x141c01680350026 0x174000803d0166))))) (q (q (q (q (w 0x131c1b7809e805f 0x290c0fe8acf0552 0x310469d85b10622 0xf743f58c3f0666) (w 0xbc00980250056 0x17400a802d0166 0x2122000c03d0002 0x43f940138072)) (q (w 0x6ec11a81288003 0xae09380ea804b 0x792016c0710029 0x7c4121825502e6) (w 0x210a01ac005005f 0x50c1b740198032 0x24121823b006f 0x9ea01cc001002a))) (q (q (w 0x39c3e18447065a 0x204c41e832f0e0a 0xf40ac81ca807b 0x1abc41f881302fe) (w 0x400a8843072a 0x65403940418c02 0x434089883d1076 0x4020804981de)) (q (w 0x56403840418c06 0x56408e404b800e 0xcbc04688ff0f86 0x211c22288130002) (w 0x622026c83d0082 0x10602680410c12 0x402080050031 0x90c01f80088033)))) (q (q (q (w 0x8ec3008074807f 0xfe000803f0012 0x401f804b0079 0x8ec004403d802a) (w 0x39c196403f8002 0xe4025803d198e 0x222020c0150002 0x3ec17582210056)) (q (w 0x6466388bd0082 0x401c804b007a 0x4d42254041802a 0xb41da848b04b2) (w 0x8cc17580fb03e2 0x331c0038041046e 0xe4025803d0032 0xf424680150002))) (q (q (w 0x206404687c88083 0xe4025804110de 0xe60008015007a 0x5402981a713e9) (w 0x15745038b3f0376 0x14121801908de 0x2a1a01ec0010072 0x8344de8d090192)) (q (w 0xe5435780531092 0x1804503803d00ae 0x90c0dd8019002a 0xf60008039000a) (w 0x8ac6a083df02e9 0xfb40c582c88083 0x1041c5822d0b5e 0x6400a83b7091a)))))) (q (q (q (q (q (w 0x15742af837501b2 0x106002824308de 0x85442c8cdd0209 0xcb419d80e2809b) (w 0xec0a988bd198e 0x6c447f877709aa 0xd74029804d065e 0x123201dc00508de)) (q (w 0x4020803b0a16 0xf400c80390b2a 0x146c5a482fa8077 0x5402b857f0056) (w 0x331c07d402b8032 0x1040ac820a8083 0x15c01585068083 0xec19788ff0082))) (q (q (w 0xbc00c8001007a 0xe40028003002a 0x1fc0d9402b907a 0x7d40b4817503da) (w 0x5f4025826703b2 0x2400781df01ae 0x182408c4039802a 0xe4002846f06ba)) (q (w 0xac00c800101aa 0xee10585be8073 0xac30186090035 0x1065048056807b) (w 0x14c19788ff0076 0x43018039007a 0xe641e802b0032 0x2c01dc6090601)))) (q (q (q (w 0x5401c82370056 0xf606d886e8017 0x1824301801b109a 0x1ebc3e787aa8037) (w 0x268418f80f7078a 0x11c301803d0726 0xe4c37b89a1063e 0x14c0f88235065e)) (q (w 0x54304801b0006 0xac01c800b0002 0x5c40b68b108017 0xbfc18881a508d2) (w 0x4fc0b4816109a2 0x16c20280971336 0x2641bb8d210372 0x1dc246401b9492))) (q (q (w 0xe8c10282e30057 0x64005803f0036 0xf241b640398002 0x1cc1948443087a) (w 0x1e9c00f84a307f6 0x20f441d88490982 0xe42a683a300b6 0x64005803f0036)) (q (w 0x2c00080670002 0x2e7c1a280108037 0x6ac2fb88490982 0x20f4409883f1082) (w 0x461c989a10efa 0xe3c227821b0a61 0x7c22d85a7173e 0x17dc42484c10f4e))))) (q (q (q (q (w 0x20ec41f88410356 0x1df441e8813108e 0xa2c51083931342 0xe623380ac803f) (w 0xec401c81930919 0x301c11f816907b6 0x400c83a303aa 0x94c22f81688073)) (q (w 0x188c5e78421008a 0xac1d180ad0c4a 0x184004817b0072 0xe8c000801500b6) (w 0x6c26680190016 0xe60a880008057 0xde01780370485 0x12dc313801d02d1))) (q (q (w 0x18040458bb5084e 0x12ec15b8370803b 0x2d7429f812314a2 0xebc00e848d176a) (w 0x25411f8225131a 0xbc0f8817b0142 0xac00d8019002a 0x2c01c805b00c2)) (q (w 0x1804008401d8002 0x642ca80150c1a 0x4600d801d0056 0x4400f83a300ed) (w 0x54015805b003a 0x4600d800b0002 0x6c00880030069 0x2c033803b002a)))) (q (q (q (w 0xe00080490002 0xb4005c00102ba 0x6600080d50023 0x5411d800b00e1) (w 0x182405c401b8002 0x7fc476401d8082 0x3a410f823d182a 0x2c000801d0012)) (q (w 0x740038070803b 0x5400c801b0016 0x6604688468017 0xc00081570015) (w 0xc42c18c148017 0x97c09482070ac6 0x5e07380168037 0xca00ec0031b26))) (q (q (w 0x20fc0bf8027004a 0x180405e88871026 0xe5438286c3003a 0xc0ae8015065e) (w 0x30fc139401d8002 0x7b4246892902da 0x28c13084db122a 0x452483771a42)) (q (w 0x5a00fc03f0006 0x9619787050c02 0x9e4098027107d 0x8641bc8c7b1861) (w 0x123400a8111110e 0x141c00d81bb004e 0x5400e801f004a 0xfc000800302ba))))))))) (q (q (q (q (q (w 0x400181570016 0x7605f8ba28037 0x7b4037888703d1 0x55c06b81bb03b2) (w 0x3c0ef80090252 0x57400d8603003a 0xc00080150016 0x2e00a80370013)) (q (w 0x3e00580070021 0x46403a835d08dd 0x3e004800f0c12 0x5400780070085) (w 0xd7a007c0030002 0x461c989a10c02 0x257c003819d046a 0xcbc382801702f6))) (q (q (w 0xc00a817b12be 0x210a00bc00b0012 0x5430080dd0042 0xe4c3be83950d86) (w 0x4200dc8130006 0x54073801b0046 0x5c005800f000e 0x643e140078012)) (q (w 0x1e003800b9026 0x5ac000891f001d 0x4004800f000e 0x540628812800f) (w 0x1412181bb0c02 0x20ea004c00b000e 0x464470835d08de 0x1824226870518fe)))) (q (q (q (w 0x1f0c41c8847065e 0x243018067000a 0x40ad8001000e 0x6000814f0006) (w 0x467240039792 0x1e0008c72800b 0x463980b70029 0x2e00080288013)) (q (w 0x339440980090f85 0x2600188470002 0x7ca002c00500b9 0x22006c00d00ce) (w 0x32007c00502b2 0x360008015021a 0xf62008c1530011 0x211c42187a707a6))) (q (q (w 0x3c443883d107e 0x5e00380150006 0xf1463689650dcd 0x20fc3d38839108e) (w 0x1c001800f107a 0x27fc1e6835a8007 0x296200cc001002a 0x15fc00c8a79051a)) (q (w 0x2f24008800f02c2 0x5c0018001000e 0x3c44234019800a 0x2f2400c800d107a) (w 0xc00280010022 0x105c3be81028023 0xe4c1a684a30c22 0x212441d817f0582))))) (q (q (w 0x20fc3d3800b108e 0x165400a8813107a 0x2f242a68011001e 0x1e00380170002) (w 0x1c00680110025 0x400280031792 0x3394002800902b6 0x2)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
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
  intro h32 h55 h59 h61 h71 h80 h95 h96 h107 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u43 := (R (R (R Z4068 u32 32) u96 96) u107 107)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3978,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1126,(R Z2089 u33 33),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u80 Z393 80),Z4161,(R u80 Z393 80),(R u80 Z393 80)⟩,Z1355,(R Z2324 u111 111),Z3399⟩,⟨Z631,(R u63 Z1566 63),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3719⟩,⟨Z936,(R Z1901 u97 97),Z2782,Z3866⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4048,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1212,(R u98 Z2154 98),(R u123 Z3099 123)⟩,⟨(R u65 Z450 65),Z1404,Z2345,Z3521⟩,⟨Z656,(R u43 Z1763 43),(R u123 Z2634 123),Z3760⟩,⟨(R u18 Z974 18),Z1955,(R Z2881 u55 55),Z3900⟩⟩,⟨⟨⟨Z249,(R (R Z4074 u32 32) u96 96),Z249,Z249⟩,Z1251,(R u43 Z2227 43),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u43 Z521 43),Z1464,Z2368,Z3578⟩,⟨Z722,(R u34 Z1810 34),Z2690,Z3801⟩,⟨Z1032,Z2018,(R (R Z2933 u59 59) u61 61),Z3924⟩⟩,⟨⟨⟨(R u71 Z341 71),Z4129,(R u71 Z341 71),(R u71 Z341 71)⟩,(R u18 Z1303 18),Z2266,Z3318⟩,⟨Z574,Z1506,(R u63 (R u43 Z2401 43) 63),Z3641⟩,⟨(R u80 Z818 80),Z1855,(R (R Z2747 u119 119) u125 125),Z3833⟩,⟨(R Z1070 u81 81),Z2047,Z2977,Z3951⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4024,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1153 u7 7) u55 55),(R (R Z2111 u97 97) u107 107),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4165,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1367 u59 59),(R (R Z2328 u111 111) u125 125),Z3462⟩,⟨Z637,(R u63 Z1572 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3726⟩,⟨Z950,(R u34 Z1910 34),Z2793,Z3875⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,Z1224,Z2166,Z3111⟩,⟨Z460,Z1424,Z2354,Z3539⟩,⟨Z660,(R Z1769 u33 33),Z2652,Z3765⟩,⟨(R u82 Z998 82),(R (R Z1982 u7 7) u55 55),Z2897,Z3906⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4078 u32 32) u96 96),(R Z295 u66 66),(R Z295 u66 66)⟩,Z1264,(R u43 Z2231 43),(R Z3229 u128 128)⟩,⟨(R u43 Z528 43),(R Z1473 u61 61),Z2374,Z3593⟩,⟨(R Z747 u16 16),Z1824,(R Z2696 u114 114),Z3808⟩,⟨Z1043,Z2026,(R u123 Z2940 123),Z3931⟩⟩,⟨⟨⟨(R u71 Z345 71),Z4136,(R u71 Z345 71),(R u71 Z345 71)⟩,(R u82 Z1323 82),(R Z2270 u107 107),Z3325⟩,⟨(R Z590 u16 16),Z1510,Z2456,Z3661⟩,⟨(R (R u80 Z829 80) u96 96),Z1868,Z2753,Z3840⟩,⟨(R Z1075 u81 81),Z2056,(R Z2991 u50 50),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u71 Z1158 71),(R u34 Z2122 34),Z3085⟩,⟨(R u1 Z426 1),(R u123 Z1382 123),Z2332,Z3467⟩,⟨Z646,(R u98 Z1735 98),Z2604,Z3738⟩,⟨Z962,(R u34 Z1922 34),(R Z2804 u114 114),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4061,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R Z1233 u96 96),(R u43 Z2185 43),(R Z3198 u61 61)⟩,⟨Z495,Z1436,Z2358,Z3553⟩,⟨Z666,(R (R Z1794 u97 97) u107 107),Z2656,Z3787⟩,⟨(R u82 Z1008 82),(R u71 Z1997 71),(R (R Z2906 u119 119) u128 128),Z3913⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4109,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1274,Z2239,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨(R u43 Z532 43),Z1490,Z2381,Z3608⟩,⟨(R u80 (R u71 Z755 71) 80),(R u98 Z1836 98),Z2710,Z3823⟩,⟨Z1051,Z2030,(R u123 Z2953 123),Z3937⟩⟩,⟨⟨⟨(R u71 Z349 71),Z4140,(R u71 Z349 71),(R u71 Z349 71)⟩,(R u82 Z1331 82),(R Z2297 u61 61),Z3333⟩,⟨Z621,Z1533,(R Z2460 u16 16),Z3682⟩,⟨(R u82 Z907 82),Z1880,Z2761,Z3848⟩,⟨(R u18 Z1094 18),Z2064,Z3003,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4041,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1182,(R u34 Z2134 34),(R Z3092 u59 59)⟩,⟨(R u65 Z443 65),Z1397,Z2339,Z3493⟩,⟨Z651,Z1746,(R (R Z2620 u55 55) u59 59),Z3747⟩,⟨(R Z969 u81 81),(R u98 Z1938 98),Z2871,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4067 u32 32) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1239,(R (R u43 Z2196 43) u59 59),Z3220⟩,⟨Z512,(R Z1446 u96 96),Z2363,Z3572⟩,⟨Z680,(R u34 Z1800 34),(R Z2673 u50 50),Z3794⟩,⟨(R u82 Z1012 82),Z2014,(R Z2911 u128 128),Z3917⟩⟩,⟨⟨⟨(R u71 Z334 71),Z4113,(R u71 Z334 71),(R u71 Z334 71)⟩,(R u18 Z1290 18),Z2249,(R u63 Z3269 63)⟩,⟨Z555,(R (R Z1497 u95 95) u125 125),(R u63 (R u43 Z2394 43) 63),Z3633⟩,⟨(R u80 Z808 80),(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3829⟩,⟨Z1063,Z2042,Z2968,Z3944⟩⟩,⟨⟨⟨(R (R Z377 u7 7) u16 16),Z4156,(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,Z1342,Z2307,Z3341⟩,⟨Z626,Z1545,(R (R Z2482 u111 111) u128 128),Z3688⟩,⟨Z922,Z1893,(R Z2776 u50 50),Z3859⟩,⟨(R u82 Z1113 82),Z2074,(R Z3015 u114 114),Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3979,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1129,Z2096,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z406,Z4162,Z406,Z406⟩,(R Z1363 u59 59),(R (R Z2325 u111 111) u125 125),Z3439⟩,⟨Z632,(R u63 Z1568 63),Z2525,Z3721⟩,⟨Z937,(R Z1903 u97 97),Z2783,Z3868⟩⟩,⟨⟨⟨Z187,Z4049,Z187,Z187⟩,Z1214,(R u98 Z2157 98),(R u123 Z3100 123)⟩,⟨(R u65 Z452 65),Z1410,Z2348,Z3524⟩,⟨Z657,(R u43 Z1764 43),(R u123 Z2635 123),Z3761⟩,⟨(R u18 Z983 18),Z1958,(R Z2882 u55 55),Z3901⟩⟩,⟨⟨⟨Z261,(R (R Z4075 u32 32) u96 96),Z261,Z261⟩,Z1254,(R u43 Z2228 43),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u43 Z522 43),(R Z1469 u61 61),Z2369,Z3579⟩,⟨Z724,(R u34 Z1811 34),Z2691,Z3803⟩,⟨Z1037,Z2019,(R (R Z2934 u59 59) u61 61),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z342 71),Z4131,(R u71 Z342 71),(R u71 Z342 71)⟩,(R u18 Z1306 18),Z2267,Z3319⟩,⟨Z575,Z1507,(R u63 Z2402 63),Z3642⟩,⟨(R u80 Z821 80),Z1860,(R (R Z2748 u119 119) u125 125),Z3835⟩,⟨(R Z1071 u81 81),Z2051,Z2978,Z3952⟩⟩⟩,⟨⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R (R Z1154 u7 7) u55 55),(R (R Z2114 u97 97) u107 107),(R u123 (R Z3068 u107 107) 123)⟩,⟨⟨(R u1 Z421 1),Z4166,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u123 Z1371 123),Z2329,Z3463⟩,⟨Z638,(R u63 Z1573 63),Z2594,Z3733⟩,⟨Z953,(R u34 Z1911 34),Z2794,Z3876⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4056,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1227,(R u43 Z2172 43),Z3112⟩,⟨Z472,Z1428,Z2355,Z3540⟩,⟨Z663,Z1778,Z2653,Z3774⟩,⟨(R u82 Z999 82),(R (R Z1983 u7 7) u55 55),Z2898,Z3908⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4104,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1267,(R u43 Z2232 43),(R u63 Z3235 63)⟩,⟨Z529,Z1478,Z2375,Z3594⟩,⟨(R (R Z748 u7 7) u16 16),(R u98 Z1826 98),(R Z2697 u114 114),Z3809⟩,⟨(R Z1044 u17 17),Z2027,(R u123 Z2941 123),Z3934⟩⟩,⟨⟨⟨(R u71 Z346 71),Z4137,(R u71 Z346 71),(R u71 Z346 71)⟩,(R u82 Z1325 82),(R Z2273 u107 107),Z3327⟩,⟨(R u80 Z603 80),Z1519,(R Z2457 u16 16),Z3665⟩,⟨(R u18 Z891 18),Z1872,Z2755,Z3841⟩,⟨(R u18 Z1077 18),Z2057,Z2992,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4035 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1161 71),(R u34 Z2125 34),Z3086⟩,⟨(R u65 Z437 65),(R u123 Z1383 123),Z2333,Z3488⟩,⟨Z647,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨(R Z964 u81 81),(R u98 Z1932 98),(R Z2805 u114 114),Z3883⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4062,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1234 u96 96),(R (R u43 Z2191 43) u59 59),(R Z3199 u61 61)⟩,⟨(R Z506 u66 66),Z1440,Z2359,Z3559⟩,⟨Z669,(R (R Z1796 u97 97) u107 107),Z2664,Z3789⟩,⟨(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),(R (R Z2907 u119 119) u128 128),Z3914⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4110,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1280,Z2240,(R u63 Z3265 63)⟩,⟨Z539,(R Z1494 u95 95),(R u63 Z2385 63),Z3613⟩,⟨(R u80 Z804 80),(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3826⟩,⟨Z1053,Z2031,(R Z2963 u125 125),Z3938⟩⟩,⟨⟨⟨(R u71 Z352 71),Z4153,(R u71 Z352 71),(R u71 Z352 71)⟩,(R u82 Z1332 82),(R Z2299 u61 61),Z3335⟩,⟨Z622,Z1534,(R u80 Z2474 80),Z3683⟩,⟨(R u82 Z910 82),Z1881,Z2762,Z3849⟩,⟨(R u82 Z1103 82),(R u43 Z2065 43),Z3004,(R (R Z3966 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1185,(R u98 Z2145 98),(R Z3093 u59 59)⟩,⟨(R u65 Z446 65),Z1398,Z2341,Z3495⟩,⟨Z652,(R u43 Z1751 43),(R u123 Z2622 123),Z3756⟩,⟨Z970,(R u98 Z1942 98),Z2872,Z3895⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4069 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1242,Z2223,Z3221⟩,⟨(R u43 Z516 43),Z1447,Z2364,Z3574⟩,⟨Z681,(R u34 Z1801 34),Z2678,Z3797⟩,⟨Z1023,Z2015,Z2912,Z3918⟩⟩,⟨⟨⟨(R u71 Z335 71),Z4124,(R u71 Z335 71),(R u71 Z335 71)⟩,(R u18 Z1293 18),Z2261,(R u63 Z3270 63)⟩,⟨(R Z560 u107 107),(R Z1498 u125 125),(R u63 Z2396 63),Z3635⟩,⟨(R u80 Z810 80),Z1850,Z2732,Z3830⟩,⟨Z1064,Z2043,Z2969,Z3945⟩⟩,⟨⟨⟨(R (R Z378 u7 7) u16 16),Z4157,(R (R Z378 u7 7) u16 16),(R (R Z378 u7 7) u16 16)⟩,Z1344,Z2311,Z3352⟩,⟨Z627,Z1546,Z2488,Z3697⟩,⟨Z924,Z1894,(R Z2778 u50 50),Z3860⟩,⟨(R u82 Z1114 82),(R u43 Z2076 43),(R Z3016 u114 114),Z3975⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3980,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1151 u55 55),Z2097,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u1 Z414 1),Z4163,(R u1 Z414 1),(R u1 Z414 1)⟩,(R Z1364 u59 59),(R (R Z2326 u111 111) u125 125),Z3445⟩,⟨Z633,(R u63 Z1569 63),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3722⟩,⟨Z948,(R Z1904 u97 97),Z2787,Z3873⟩⟩,⟨⟨⟨(R Z188 u66 66),(R (R Z4050 u32 32) u96 96),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1215,(R u98 Z2158 98),(R u123 Z3105 123)⟩,⟨Z455,Z1414,Z2349,Z3536⟩,⟨Z658,Z1765,(R Z2643 u119 119),Z3762⟩,⟨(R u18 Z985 18),Z1959,(R Z2883 u55 55),Z3902⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4076 u32 32) u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1256 u17 17),(R u43 Z2229 43),(R (R Z3226 u125 125) u128 128)⟩,⟨Z524,(R Z1470 u61 61),Z2370,Z3589⟩,⟨Z736,(R u34 Z1813 34),Z2692,Z3805⟩,⟨Z1038,Z2020,(R (R Z2935 u59 59) u61 61),Z3928⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4132,(R u71 Z343 71),(R u71 Z343 71)⟩,(R u82 Z1316 82),Z2268,Z3321⟩,⟨Z585,Z1508,Z2435,Z3651⟩,⟨(R (R u80 Z824 80) u96 96),Z1866,(R (R Z2750 u119 119) u125 125),Z3837⟩,⟨(R Z1072 u81 81),Z2053,(R Z2989 u50 50),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4031,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1155 u7 7) u55 55),Z2117,Z3071⟩,⟨⟨(R u1 Z423 1),Z4167,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u123 Z1376 123),Z2330,Z3464⟩,⟨Z639,(R Z1574 u32 32),Z2597,Z3735⟩,⟨Z960,(R u34 Z1916 34),Z2795,Z3880⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4059,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1229 u96 96),(R u43 Z2174 43),(R Z3123 u128 128)⟩,⟨Z488,Z1429,Z2356,Z3542⟩,⟨Z664,Z1779,Z2654,Z3784⟩,⟨(R u82 Z1000 82),(R (R Z1984 u7 7) u55 55),Z2901,Z3909⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4105,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1268,(R u43 Z2233 43),(R u63 Z3236 63)⟩,⟨(R u43 Z530 43),Z1479,Z2377,Z3595⟩,⟨(R (R Z749 u7 7) u16 16),(R u98 Z1827 98),Z2700,Z3813⟩,⟨(R Z1046 u17 17),Z2028,(R u123 Z2942 123),Z3935⟩⟩,⟨⟨⟨(R u71 Z347 71),Z4138,(R u71 Z347 71),(R u71 Z347 71)⟩,(R u82 Z1328 82),Z2276,Z3328⟩,⟨Z615,Z1520,(R Z2458 u16 16),Z3670⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),Z2756,Z3842⟩,⟨(R u18 Z1083 18),Z2059,Z2997,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4038,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),(R u34 Z2128 34),Z3088⟩,⟨(R u65 Z440 65),(R Z1388 u95 95),Z2336,Z3489⟩,⟨Z648,(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3741⟩,⟨(R Z966 u81 81),(R u98 Z1936 98),Z2859,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4063,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1235,(R (R u43 Z2193 43) u59 59),(R Z3200 u61 61)⟩,⟨(R Z509 u66 66),(R Z1441 u96 96),Z2361,Z3560⟩,⟨Z670,(R (R Z1798 u97 97) u107 107),Z2665,Z3791⟩,⟨(R u82 Z1010 82),Z2011,(R (R Z2909 u119 119) u128 128),Z3915⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4111,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1285 u81 81),Z2242,(R u63 Z3266 63)⟩,⟨Z541,(R (R Z1495 u95 95) u125 125),(R u63 (R u43 Z2388 43) 63),Z3620⟩,⟨(R u80 Z805 80),(R u98 Z1838 98),(R (R Z2722 u55 55) u61 61),Z3827⟩,⟨Z1057,Z2039,Z2965,Z3939⟩⟩,⟨⟨⟨Z353,Z4154,Z353,Z353⟩,(R u82 Z1334 82),(R Z2300 u61 61),Z3337⟩,⟨Z624,Z1535,(R u80 Z2476 80),Z3684⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,Z2767,Z3854⟩,⟨(R u82 Z1107 82),(R u43 Z2067 43),Z3010,Z3969⟩⟩⟩,⟨⟨⟨⟨Z146,Z4045,Z146,Z146⟩,Z1192,(R u98 Z2148 98),(R Z3094 u59 59)⟩,⟨(R u65 Z447 65),Z1402,Z2342,Z3496⟩,⟨Z653,Z1752,(R u123 Z2628 123),Z3758⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z2873,Z3896⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4070 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1247,(R u43 Z2224 43),Z3222⟩,⟨Z518,Z1453,Z2365,Z3575⟩,⟨(R u80 Z700 80),(R u34 Z1802 34),Z2679,Z3799⟩,⟨Z1025,Z2016,Z2922,Z3919⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4127,(R u71 Z336 71),(R u71 Z336 71)⟩,(R u18 Z1297 18),Z2262,(R u63 Z3272 63)⟩,⟨Z565,(R (R Z1499 u95 95) u125 125),(R u63 Z2398 63),Z3637⟩,⟨(R u80 Z812 80),Z1852,Z2736,Z3831⟩,⟨Z1065,Z2045,Z2971,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u80 (R u71 Z387 71) 80),Z4158,(R u80 (R u71 Z387 71) 80),(R u80 (R u71 Z387 71) 80)⟩,Z1347,Z2320,Z3380⟩,⟨Z628,(R Z1547 u96 96),Z2499,Z3716⟩,⟨Z934,Z1898,(R Z2779 u50 50),Z3861⟩,⟨(R u82 Z1115 82),(R u43 Z2077 43),(R Z3017 u114 114),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4019 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1152 u7 7) u55 55),Z2109,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u1 Z417 1),Z4164,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1366 u59 59),(R Z2327 u125 125),Z3460⟩,⟨Z634,(R u63 Z1571 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3724⟩,⟨Z949,(R u34 Z1906 34),Z2788,Z3874⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4053,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1218,(R u98 Z2160 98),(R u123 Z3106 123)⟩,⟨Z459,Z1423,Z2351,Z3538⟩,⟨Z659,(R u43 Z1766 43),Z2647,Z3763⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),(R Z2884 u55 55),(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R (R Z4077 u32 32) u96 96),(R Z294 u66 66),(R Z294 u66 66)⟩,Z1262,(R u43 Z2230 43),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u43 Z525 43),(R Z1471 u61 61),Z2371,Z3591⟩,⟨(R (R Z746 u7 7) u16 16),(R u34 Z1814 34),Z2693,Z3806⟩,⟨Z1039,Z2021,(R (R Z2938 u59 59) u61 61),Z3930⟩⟩,⟨⟨⟨(R u71 Z344 71),Z4135,(R u71 Z344 71),(R u71 Z344 71)⟩,(R u82 Z1319 82),Z2269,Z3323⟩,⟨(R Z588 u16 16),Z1509,Z2452,Z3652⟩,⟨(R (R u80 Z827 80) u96 96),Z1867,(R (R Z2752 u119 119) u125 125),Z3839⟩,⟨(R Z1074 u81 81),Z2054,(R Z2990 u50 50),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4033,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1156,(R u34 Z2119 34),Z3083⟩,⟨(R u1 Z424 1),(R u123 Z1377 123),Z2331,Z3465⟩,⟨Z645,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2598,Z3737⟩,⟨Z961,(R u34 Z1917 34),(R Z2802 u114 114),Z3881⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4060,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1232 u96 96),(R u43 Z2179 43),Z3177⟩,⟨Z491,Z1430,Z2357,Z3543⟩,⟨Z665,Z1782,Z2655,Z3786⟩,⟨(R u82 Z1007 82),(R u71 Z1988 71),Z2904,Z3912⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4108,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1273,Z2235,(R u63 Z3246 63)⟩,⟨(R u43 Z531 43),Z1481,Z2380,Z3596⟩,⟨(R u80 (R u71 Z752 71) 80),(R u98 Z1828 98),Z2706,Z3816⟩,⟨(R Z1048 u17 17),Z2029,(R u123 Z2952 123),Z3936⟩⟩,⟨⟨⟨(R u71 Z348 71),Z4139,(R u71 Z348 71),(R u71 Z348 71)⟩,(R u82 Z1329 82),Z2283,Z3331⟩,⟨Z618,Z1532,(R Z2459 u16 16),Z3680⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),Z2757,Z3847⟩,⟨(R u18 Z1089 18),Z2060,Z2998,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2131 34),Z3090⟩,⟨(R u65 Z441 65),Z1394,Z2338,Z3491⟩,⟨Z650,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3745⟩,⟨(R Z967 u81 81),(R u98 Z1937 98),Z2870,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4064,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1236,(R (R u43 Z2195 43) u59 59),(R Z3201 u61 61)⟩,⟨(R Z511 u66 66),(R Z1442 u96 96),Z2362,Z3561⟩,⟨Z671,Z1799,(R Z2670 u50 50),Z3792⟩,⟨(R u82 Z1011 82),Z2013,(R (R Z2910 u119 119) u128 128),Z3916⟩⟩,⟨⟨⟨(R u71 Z333 71),Z4112,(R u71 Z333 71),(R u71 Z333 71)⟩,Z1288,Z2243,(R u63 Z3267 63)⟩,⟨Z550,(R (R Z1496 u95 95) u125 125),(R u63 Z2390 63),Z3632⟩,⟨(R u80 Z807 80),(R u98 Z1839 98),(R (R Z2724 u55 55) u61 61),Z3828⟩,⟨Z1058,Z2040,Z2966,Z3943⟩⟩,⟨⟨⟨(R (R Z375 u7 7) u16 16),Z4155,(R (R Z375 u7 7) u16 16),(R (R Z375 u7 7) u16 16)⟩,Z1341,(R Z2302 u61 61),Z3339⟩,⟨Z625,Z1536,(R u80 Z2479 80),Z3686⟩,⟨Z917,Z1892,Z2768,Z3858⟩,⟨(R u82 Z1109 82),Z2070,(R Z3013 u114 114),Z3971⟩⟩⟩,⟨⟨⟨⟨Z159,Z4046,Z159,Z159⟩,Z1201,(R u98 Z2151 98),(R Z3096 u59 59)⟩,⟨(R u65 Z449 65),Z1403,Z2343,Z3519⟩,⟨Z654,(R u43 Z1754 43),(R u123 Z2629 123),Z3759⟩,⟨(R u18 Z973 18),(R u98 Z1948 98),(R Z2880 u55 55),Z3897⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4073 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1248,(R u43 Z2226 43),Z3223⟩,⟨(R u43 Z519 43),Z1455,Z2367,Z3577⟩,⟨(R u80 Z713 80),(R u34 Z1803 34),Z2680,Z3800⟩,⟨Z1027,Z2017,Z2932,Z3923⟩⟩,⟨⟨⟨(R u71 Z340 71),Z4128,(R u71 Z340 71),(R u71 Z340 71)⟩,(R u18 Z1299 18),Z2265,Z3317⟩,⟨Z573,Z1500,(R u63 (R u43 Z2399 43) 63),Z3639⟩,⟨(R u80 Z816 80),Z1854,Z2745,Z3832⟩,⟨Z1069,Z2046,Z2972,Z3949⟩⟩,⟨⟨⟨(R u80 (R u71 Z388 71) 80),Z4160,(R u80 (R u71 Z388 71) 80),(R u80 (R u71 Z388 71) 80)⟩,Z1352,(R (R Z2323 u111 111) u125 125),Z3397⟩,⟨Z630,(R Z1552 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3718⟩,⟨Z935,(R Z1900 u97 97),Z2781,Z3864⟩,⟨(R u82 Z1120 82),(R u43 Z2080 43),(R u127 (R u123 Z3045 123) 127),Z3977⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
