import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2386822 : Store4 := (node (node (node (node (node (lf 90119) (lf 13490512009) (lf 3440987) (lf 90119)) (node (lf 12013723795) (lf 14832804051) (lf 12013723795) (lf 12013723795)) (node (lf 123156108083344) (lf 1612345848116068390) (lf 123156108083344) (lf 123156108083344)) (node (lf 12416622771) (lf 136905574121656) (lf 12416622771) (lf 12416622771))) (node (node (lf 13356032135) (lf 14832738507) (lf 3424627) (lf 13356032135)) (node (lf 3691175943) (lf 118211594469526) (lf 3691175943) (lf 3691175943)) (node (lf 12416524455) (lf 1117020816129196200) (lf 12416524455) (lf 12416524455)) (node (lf 101167352135830) (lf 3326211) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 86321394720907) (lf 53331750412361) (lf 3441023) (lf 86321394720907)) (node (lf 101715631349911) (lf 23220420682) (lf 101715631349911) (lf 101715631349911)) (node (lf 11879686285) (lf 131957301805228) (lf 11879686285) (lf 11879686285)) (node (lf 1116994424494424216) (lf 3244331) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 113811198713999) (lf 123709085524113) (lf 126454307012636) (lf 113811198713999)) (node (lf 19193397270) (lf 53332287299617) (lf 19193397270) (lf 19193397270)) (node (lf 97318524526737) (lf 203416228479026) (lf 97318524526737) (lf 97318524526737)) (node (lf 56630151028807) (lf 3162439) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 1204363) (lf 1663051) (lf 3375457) (lf 1204363)) (node (lf 14161436819) (lf 14832803989) (lf 14161436819) (lf 14161436819)) (node (lf 12081004712) (lf 127558852821158) (lf 12081004712) (lf 12081004712)) (node (lf 12685090997) (lf 1711438234930479196) (lf 12685090997) (lf 12685090997))) (node (node (lf 900812294115631238) (lf 1695823) (lf 3252619) (lf 900812294115631238)) (node (lf 118207768879251) (lf 66526963769431) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416524425) (lf 15906463915) (lf 12416524425) (lf 12416524425)) (node (lf 1515577) (lf 3514795) (lf 1515577) (lf 1515577))) (node (node (lf 918828891648401546) (lf 123709085573325) (lf 83572547584016) (lf 918828891648401546)) (node (lf 828746454143238280) (lf 6510321741) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 25841409253391) (lf 132507057856721) (lf 25841409253391) (lf 25841409253391)) (node (lf 21072592938) (lf 3424567) (lf 21072592938) (lf 21072592938))) (node (node (lf 927837190347636870) (lf 8855378520966094717072) (lf 123157516910646) (lf 927837190347636870)) (node (lf 1318945) (lf 12987084341976047943712) (lf 1318945) (lf 1318945)) (node (lf 132503030849681) (lf 136905641074869) (lf 132503030849681) (lf 132503030849681)) (node (lf 118211393167559) (lf 3408207) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 9597689991) (lf 13893214411) (lf 3342691) (lf 9597689991)) (node (lf 954862087519248530) (lf 1540279456911474710) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 127005875314855) (lf 66528037642343) (lf 127005875314855) (lf 127005875314855)) (node (lf 31339772698647) (lf 1056889) (lf 31339772698647) (lf 31339772698647))) (node (node (lf 5033517067) (lf 1504246261309030414) (lf 3187075) (lf 5033517067)) (node (lf 118209782145171) (lf 66526426882073) (lf 118209782145171) (lf 118209782145171)) (node (lf 11745468587) (lf 129757540335786) (lf 11745468587) (lf 11745468587)) (node (lf 101717107974297) (lf 3408159) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 5301739535) (lf 114912858284177) (lf 100065759117336) (lf 5301739535)) (node (lf 10403070090) (lf 761885) (lf 10403070090) (lf 10403070090)) (node (lf 97318524477583) (lf 132506990739664) (lf 97318524477583) (lf 97318524477583)) (node (lf 499741) (lf 3506491) (lf 499741) (lf 499741))) (node (node (lf 7674566190327676371080) (lf 712787) (lf 1884262) (lf 7674566190327676371080)) (node (lf 2214797329) (lf 15101296800) (lf 2214797329) (lf 2214797329)) (node (lf 1080961228892078224) (lf 13872528070710125199448) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118211393151111) (lf 3359063) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 11208351879) (lf 6241755211) (lf 3375473) (lf 11208351879)) (node (lf 3691192343) (lf 14430126278) (lf 3691192343) (lf 3691192343)) (node (lf 127005875298439) (lf 136904835915945) (lf 127005875298439) (lf 127005875298439)) (node (lf 1396146124410372118) (lf 8658034785) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 11476787339) (lf 114363102445710) (lf 3416479) (lf 11476787339)) (node (lf 1253401) (lf 53332287234073) (lf 1253401) (lf 1253401)) (node (lf 7315365933) (lf 1639371844329504812) (lf 7315365933) (lf 7315365933)) (node (lf 136901614297241) (lf 3522847) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 5301985295) (lf 132506252353741) (lf 123155503644696) (lf 5301985295)) (node (lf 8117414157133615939732) (lf 123709890863261) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96768768655502) (lf 7852417075) (lf 96768768655502) (lf 96768768655502)) (node (lf 1745097) (lf 3178821) (lf 1745097) (lf 1745097))) (node (node (lf 7674638256168252833928) (lf 14363033811) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 123705863938201) (lf 23757373539) (lf 123705863938201) (lf 123705863938201)) (node (lf 100617462112403) (lf 136905641238713) (lf 100617462112403) (lf 100617462112403)) (node (lf 1035945575462789254) (lf 3490135) (lf 1035945575462789254) (lf 1035945575462789254))))) (node (node (node (node (lf 141838208024582) (lf 15638077641) (lf 3490139) (lf 141838208024582)) (node (lf 14161207443) (lf 16443416787) (lf 14161207443) (lf 14161207443)) (node (lf 160532187676712) (lf 128108608643271) (lf 160532187676712) (lf 160532187676712)) (node (lf 12685058227) (lf 16712007864) (lf 12685058227) (lf 12685058227))) (node (node (lf 84122371432583) (lf 14832771277) (lf 3473779) (lf 84122371432583)) (node (lf 5838659591) (lf 53332287348821) (lf 5838659591) (lf 5838659591)) (node (lf 11342766217) (lf 1117024664621220008) (lf 11342766217) (lf 11342766217)) (node (lf 828762948696850582) (lf 3350935) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 95117487743115) (lf 62128917192783) (lf 3473791) (lf 95117487743115)) (node (lf 6789122479188201341064) (lf 23220338762) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15906250925) (lf 1974385) (lf 15906250925) (lf 15906250925)) (node (lf 172627352502314) (lf 3326251) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 113811198697611) (lf 132505178546321) (lf 1425454) (lf 113811198697611)) (node (lf 19193397262) (lf 12987084341976316444752) (lf 19193397262) (lf 19193397262)) (node (lf 132503030849709) (lf 2007157) (lf 132503030849709) (lf 132503030849709)) (node (lf 56630687948871) (lf 3211591) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 9799024774) (lf 5302231115) (lf 3440993) (lf 9799024774)) (node (lf 86321931657363) (lf 1098999269653364884) (lf 86321931657363) (lf 86321931657363)) (node (lf 1368103) (lf 127558852591782) (lf 1368103) (lf 1368103)) (node (lf 12416622741) (lf 1711438234930479164) (lf 12416622741) (lf 12416622741))) (node (node (lf 900812294652502150) (lf 44535523139599) (lf 3375481) (lf 900812294652502150)) (node (lf 100615582834823) (lf 53332287348761) (lf 100615582834823) (lf 100615582834823)) (node (lf 15637881001) (lf 1859755) (lf 15637881001) (lf 15637881001)) (node (lf 66524279136309) (lf 3547567) (lf 66524279136309) (lf 66524279136309))) (node (node (lf 918828892453707914) (lf 132505178595533) (lf 1179664) (lf 918828892453707914)) (node (lf 828750302635278472) (lf 794717) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1360113478899384334) (lf 132507057856689) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1548349) (lf 3473719) (lf 1548349) (lf 1548349))) (node (node (lf 114908697059465) (lf 1728595) (lf 1687630) (lf 114908697059465)) (node (lf 2214830105) (lf 123709890896033) (lf 2214830105) (lf 2214830105)) (node (lf 132503030833297) (lf 16443408564) (lf 132503030833297) (lf 132503030833297)) (node (lf 127008023060679) (lf 3440975) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 10134560903) (lf 13893197963) (lf 3424615) (lf 10134560903)) (node (lf 1237015) (lf 1540279456911376406) (lf 1237015) (lf 1237015)) (node (lf 100617059360903) (lf 66527500755017) (lf 100617059360903) (lf 100617059360903)) (node (lf 1396146674501828646) (lf 1056881) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 9597722763) (lf 114912858267791) (lf 3219847) (lf 9597722763)) (node (lf 118209782145159) (lf 66526963769429) (lf 118209782145159) (lf 118209782145159)) (node (lf 11745452171) (lf 1941613) (lf 11745452171) (lf 11745452171)) (node (lf 136901614297269) (lf 3440927) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 3154239499) (lf 132506252353743) (lf 1245208) (lf 3154239499)) (node (lf 10478164998020239958036) (lf 6510321749) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 96768768688294) (lf 132506990739632) (lf 96768768688294) (lf 96768768688294)) (node (lf 12685050028) (lf 3522875) (lf 12685050028) (lf 12685050028))) (node (node (lf 7674638247921714299016) (lf 5839151123) (lf 1966192) (lf 7674638247921714299016)) (node (lf 6509830169) (lf 123709823778976) (lf 6509830169) (lf 6509830169)) (node (lf 1466419) (lf 13872528070710125199416) (lf 1466419) (lf 1466419)) (node (lf 127008023044231) (lf 3408215) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 13355835527) (lf 7315497035) (lf 3457393) (lf 13355835527)) (node (lf 5838675991) (lf 118211594469526) (lf 5838675991) (lf 5838675991)) (node (lf 1035923583082487942) (lf 136905372803273) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 101717107957911) (lf 8657969249) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 13624270987) (lf 113813011087502) (lf 3359103) (lf 13624270987)) (node (lf 48929945346069) (lf 66526963769369) (lf 48929945346069) (lf 48929945346069)) (node (lf 11879686315) (lf 16175177933) (lf 11879686315) (lf 11879686315)) (node (lf 136901614280857) (lf 3227941) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 96216999387275) (lf 123709085556881) (lf 126454038577176) (lf 96216999387275)) (node (lf 8117414155484147122316) (lf 123160135106764) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 96218677297294) (lf 203417436569682) (lf 96218677297294) (lf 96218677297294)) (node (lf 1745101) (lf 3195205) (lf 1745101) (lf 1745101))) (node (node (lf 10134659219) (lf 14228807826) (lf 10134659219) (lf 10134659219)) (node (lf 123705863938193) (lf 1884387) (lf 123705863938193) (lf 123705863938193)) (node (lf 100067639189650) (lf 16712106216) (lf 100067639189650) (lf 100067639189650)) (node (lf 5436416071) (lf 3539287) (lf 5436416071) (lf 5436416071))))) (node (node (node (node (lf 1138823) (lf 14027399305) (lf 3539291) (lf 1138823)) (node (lf 12013756563) (lf 14295916693) (lf 12013756563) (lf 12013756563)) (node (lf 1482921) (lf 128108608413863) (lf 1482921) (lf 1482921)) (node (lf 12148170901) (lf 7852630109) (lf 12148170901) (lf 12148170901))) (node (node (lf 92919001391241) (lf 15906513101) (lf 3506547) (lf 92919001391241)) (node (lf 5838921751) (lf 66526426882133) (lf 5838921751) (lf 5838921751)) (node (lf 12416589993) (lf 1941731) (lf 12416589993) (lf 12416589993)) (node (lf 101167352037526) (lf 3449251) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 95118293082253) (lf 62127843434513) (lf 3506559) (lf 95118293082253)) (node (lf 720660063086346376) (lf 1810525) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12684992653) (lf 13577380161132188991568) (lf 12684992653) (lf 12684992653)) (node (lf 21072674866) (lf 3522863) (lf 21072674866) (lf 21072674866))) (node (node (lf 113811198697607) (lf 132506252353681) (lf 1490998) (lf 113811198697607)) (node (lf 157232310435854) (lf 12987084341976316444704) (lf 157232310435854) (lf 157232310435854)) (node (lf 97318524493969) (lf 991349) (lf 97318524493969) (lf 97318524493969)) (node (lf 56630151012359) (lf 3162443) (lf 56630151012359) (lf 56630151012359)))) (node (node (node (lf 1543626759) (lf 5302214667) (lf 3490145) (lf 1543626759)) (node (lf 99516339658901) (lf 48934106587159) (lf 99516339658901) (lf 99516339658901)) (node (lf 56628540203047) (lf 127008761233574) (lf 56628540203047) (lf 56628540203047)) (node (lf 16443187381) (lf 1711438234930348092) (lf 16443187381) (lf 16443187381))) (node (node (lf 1138699) (lf 43435743043599) (lf 3449251) (lf 1138699)) (node (lf 118207768879239) (lf 66526426882121) (lf 118207768879239) (lf 118207768879239)) (node (lf 1400875) (lf 15235375275) (lf 1400875) (lf 1400875)) (node (lf 66524279136297) (lf 3383707) (lf 66524279136297) (lf 66524279136297))) (node (node (lf 1171471) (lf 114912858316945) (lf 113259361976336) (lf 1171471)) (node (lf 10470252690) (lf 761941) (lf 10470252690) (lf 10470252690)) (node (lf 97318524510375) (lf 132507057660081) (lf 97318524510375) (lf 97318524510375)) (node (lf 499765) (lf 3522871) (lf 499765) (lf 499765))) (node (node (lf 97317584773263) (lf 5839167571) (lf 1753174) (lf 97317584773263)) (node (lf 2214830097) (lf 15101296848) (lf 2214830097) (lf 2214830097)) (node (lf 132503030800529) (lf 2039929) (lf 132503030800529) (lf 132503030800529)) (node (lf 118210990497927) (lf 3457359) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 13355786375) (lf 113263389532298) (lf 3457383) (lf 13355786375)) (node (lf 1677910035) (lf 1540278906820018198) (lf 1677910035) (lf 1677910035)) (node (lf 127005875364007) (lf 66527500754985) (lf 127005875364007) (lf 127005875364007)) (node (lf 1396146674501828630) (lf 1056865) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 10403029131) (lf 114363102478534) (lf 3375485) (lf 10403029131)) (node (lf 819738705199775878) (lf 53332287332377) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 95669055742090) (lf 7584194637) (lf 95669055742090) (lf 95669055742090)) (node (lf 101717107875993) (lf 3473695) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 5301723147) (lf 123709085573265) (lf 113259898847256) (lf 5301723147)) (node (lf 6936696433977169445004) (lf 6510321741) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 792729753094504590) (lf 132506990543024) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 178126521466952) (lf 3350935) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 7674638256168252850316) (lf 679955) (lf 2031736) (lf 7674638256168252850316)) (node (lf 6509830161) (lf 15101198496) (lf 6509830161) (lf 6509830161)) (node (lf 450611) (lf 13872528070710125068344) (lf 450611) (lf 450611)) (node (lf 963883583378350214) (lf 3424599) (lf 963883583378350214) (lf 963883583378350214)))) (node (node (node (lf 11208417415) (lf 7315529805) (lf 3482023) (lf 11208417415)) (node (lf 3691175955) (lf 14430126230) (lf 3691175955) (lf 3691175955)) (node (lf 3825541159) (lf 136905372803241) (lf 3825541159) (lf 3825541159)) (node (lf 828762948696850582) (lf 3162371) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 11476885643) (lf 1712209) (lf 3383707) (lf 11476885643)) (node (lf 48930482233367) (lf 190221686292554) (lf 48930482233367) (lf 48930482233367)) (node (lf 12684992683) (lf 16175177901) (lf 12684992683) (lf 12684992683)) (node (lf 833265998702641304) (lf 3309861) (lf 833265998702641304) (lf 833265998702641304))) (node (node (lf 113809185431691) (lf 132505178579089) (lf 1277980) (lf 113809185431691)) (node (lf 8117414157133615890572) (lf 121510263619740) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1450033) (lf 203417436569650) (lf 1450033) (lf 1450033)) (node (lf 14228750536) (lf 3293509) (lf 14228750536) (lf 14228750536))) (node (node (lf 12013707411) (lf 14363025554) (lf 12013707411) (lf 12013707411)) (node (lf 123705863905425) (lf 1892455) (lf 123705863905425) (lf 123705863905425)) (node (lf 12081062034) (lf 136905574121656) (lf 12081062034) (lf 12081062034)) (node (lf 14027399367) (lf 3359067) (lf 14027399367) (lf 14027399367))))) (node (node (node (node (lf 1204359) (lf 1044949476249747592) (lf 3318163) (lf 1204359)) (node (lf 14161240211) (lf 16443482325) (lf 14161240211) (lf 14161240211)) (node (lf 1482925) (lf 127558852821190) (lf 1482925) (lf 1482925)) (node (lf 16443154611) (lf 7852499005) (lf 16443154611) (lf 16443154611))) (node (node (lf 110511187435657) (lf 15906611405) (lf 3539315) (lf 110511187435657)) (node (lf 100615582834835) (lf 53332287348809) (lf 100615582834835) (lf 100615582834835)) (node (lf 15637815465) (lf 1941707) (lf 15637815465) (lf 15637815465)) (node (lf 100617260679318) (lf 3482023) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 112710479126669) (lf 62128917192781) (lf 3539327) (lf 112710479126669)) (node (lf 828750302635278484) (lf 6510321749) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1433647) (lf 13577380161131920359472) (lf 1433647) (lf 1433647)) (node (lf 21072674858) (lf 3408183) (lf 21072674858) (lf 21072674858))) (node (node (lf 783705509597364358) (lf 8855446076609906966728) (lf 117659958689846) (lf 783705509597364358)) (node (lf 19193315342) (lf 12987084341976316379168) (lf 19193315342) (lf 19193315342)) (node (lf 132503030849705) (lf 8121131061) (lf 132503030849705) (lf 132503030849705)) (node (lf 12027736546106405347334) (lf 3342667) (lf 12027736546106405347334) (lf 12027736546106405347334)))) (node (node (node (lf 4764917767) (lf 1486230763086635018) (lf 3514795) (lf 4764917767)) (node (lf 117108525703317) (lf 1540279456911474758) (lf 117108525703317) (lf 117108525703317)) (node (lf 100617059377319) (lf 1908841) (lf 100617059377319) (lf 100617059377319)) (node (lf 16443154581) (lf 3129472) (lf 16443154581) (lf 16443154581))) (node (node (lf 5033287691) (lf 1504246261309063238) (lf 3506553) (lf 5033287691)) (node (lf 118209782161559) (lf 48934106505241) (lf 118209782161559) (lf 118209782161559)) (node (lf 1342097980676988938) (lf 1663147) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 66524279136281) (lf 3522845) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 3154255887) (lf 123709085573321) (lf 123154966773776) (lf 3154255887)) (node (lf 10470252682) (lf 761933) (lf 10470252682) (lf 10470252682)) (node (lf 97318524510351) (lf 132506789224625) (lf 97318524510351) (lf 97318524510351)) (node (lf 499757) (lf 3391803) (lf 499757) (lf 499757))) (node (node (lf 114908697043081) (lf 696403) (lf 1835104) (lf 114908697043081)) (node (lf 6509830173) (lf 123709823778976) (lf 6509830173) (lf 6509830173)) (node (lf 797232803100295312) (lf 66528306077785) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 127008023109831) (lf 3490127) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 10134610055) (lf 5436448843) (lf 3309933) (lf 10134610055)) (node (lf 1677910023) (lf 118211661586583) (lf 1677910023) (lf 1677910023)) (node (lf 127005338427527) (lf 136905372803303) (lf 127005338427527) (lf 127005338427527)) (node (lf 1396146674501730326) (lf 8658034801) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 10403045515) (lf 114363102478478) (lf 3391869) (lf 10403045515)) (node (lf 963853893275631750) (lf 66526963769417) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4094009387) (lf 7584194605) (lf 4094009387) (lf 4094009387)) (node (lf 136901614297257) (lf 3490079) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 5301723143) (lf 132505178595473) (lf 117657945423896) (lf 5301723143)) (node (lf 8117288054694580748428) (lf 123709890928797) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96768768688270) (lf 132506722107568) (lf 96768768688270) (lf 96768768688270)) (node (lf 1679561) (lf 3547567) (lf 1679561) (lf 1679561))) (node (node (lf 7674638256168252850312) (lf 118211795902611) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 88521223381137) (lf 1859683) (lf 88521223381137) (lf 88521223381137)) (node (lf 417811) (lf 13872528070709319761976) (lf 417811) (lf 417811)) (node (lf 1035941177416278150) (lf 3473751) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 13355901063) (lf 14027432139) (lf 3391859) (lf 13355901063)) (node (lf 5838659603) (lf 14430027926) (lf 5838659603) (lf 5838659603)) (node (lf 11879653543) (lf 1080992019110232232) (lf 11879653543) (lf 11879653543)) (node (lf 101167352135846) (lf 3187075) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13624369291) (lf 53331750412365) (lf 3408255) (lf 13624369291)) (node (lf 48932092846103) (lf 23220420690) (lf 48932092846103) (lf 48932092846103)) (node (lf 12685025453) (lf 132507057627309) (lf 12685025453) (lf 12685025453)) (node (lf 1116994424628740264) (lf 3326245) (lf 1116994424628740264) (lf 1116994424628740264))) (node (node (lf 113809185431687) (lf 132506252353737) (lf 113260167282716) (lf 113809185431687)) (node (lf 2214780943) (lf 1843297) (lf 2214780943) (lf 2214780943)) (node (lf 62125695688721) (lf 203417436438578) (lf 62125695688721) (lf 62125695688721)) (node (lf 1630279) (lf 3342661) (lf 1630279) (lf 1630279))) (node (node (lf 10403111059) (lf 1744981) (lf 10403111059) (lf 10403111059)) (node (lf 88521156264080) (lf 57731273482279) (lf 88521156264080) (lf 88521156264080)) (node (lf 4094107701) (lf 16712106168) (lf 4094107701) (lf 4094107701)) (node (lf 15638012103) (lf 3391835) (lf 15638012103) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def p2386822 : Prog := (q (q (q (q (q (q (q (q (q (w 0x57e225815f08c5 0xdc2205c42d0815 0x11141c744778622 0x11ee1db83a908f3) (w 0x10ec1c7447d81ca 0x11fe21583ad875a 0x10ee204843d0875 0xba61748481871e)) (q (w 0x40c1ee84070779 0xe9c20a448383aa 0x121e09081a0890b 0x8e223bc47f08ed) (w 0x9440ee4489802e 0xea4217424d849a 0xee61d583b8885f 0x122e1c7844701c6))) (q (q (w 0x12361c783ab088d 0xe441b381cd0715 0x5ee0c0817a86cf 0xc22247c0f908dd) (w 0x94c17a4491822a 0x1036207840c8927 0xbd21f6c41d07d9 0x103c1f7441d84be)) (q (w 0xe961d283c887df 0xf26204843d07f9 0xec41fec439079d 0x1106220838e892b) (w 0x332246c48d0799 0x772066c0cf0012 0x10bc1ba40cf8492 0x10be21683f48493)))) (q (q (q (w 0xfc6215843d07e1 0xf121d2c3a50765 0x10f60a583c58756 0xfaa124c24907f1) (w 0x4540d34497885e 0x126e21c84368933 0x7521d4c3a9076d 0xe8c1df43b787b2)) (q (w 0xd1c23943a38206 0xf1e1fe83c6877f 0xfcc24ec43907fd 0x11d2250c2bf093f) (w 0xfb41da44a38722 0x2a406444a58462 0x8d401d8066894f 0x4540ad44a98472))) (q (q (w 0x12b618883008957 0x1112257c2770539 0xe9c20d4445881e 0xd0611283408837) (w 0xe72210c42d0841 0x10e420f44b18862 0x6760b9819c883f 0xe761cf839d0005)) (q (w 0x8e21cfc1fd03f1 0xd941af44b3803e 0x8ec1cf8236896b 0x12de03f800a873f) (w 0xe321d5c3ab07a5 0xe9c1e543d386ca 0xf2e054829a874f 0x55a103c30f040d))))) (q (q (q (q (w 0xe9c20a44b9823e 0x10560ba81c4874f 0xbb21f2c43107c9 0x6bc23a44bb84a6) (w 0x12f60f4829e835f 0x46a209c42d0825 0x5f40d0442d890e 0x12fe01b8236890f)) (q (w 0x5c2260c1d108b9 0x49c19044c3820e 0x772190c35106aa 0x6341b544c58502) (w 0xa72263c37b0706 0xac41ba44c9810e 0xc041d3819686eb 0xdfc095831e832f))) (q (q (w 0x93c06743a786f6 0x132e1298234819f 0x214216c42d034d 0xc25883d8899b) (w 0xa0417843d983aa 0x97c0ee44b1853a 0xbd411182f0899f 0xdec095837e89a3)) (q (w 0x135604d80e089a7 0xec226bc1790341 0x120417244d98872 0x136e24e843e8903) (w 0x1376105820d07b1 0x71e26a8495038d 0x137e0ca83a501c9 0x4a400a82010055)))) (q (q (q (w 0x80626c83fe8057 0x9b6139826d07b1 0xa8212cc259099d 0xb2c16042a183de) (w 0xffe25c815a87b3 0xe3a01fc03f097d 0xf541f3443f887e 0x12e6001820f0742)) (q (w 0xe3a246c48d0329 0x11ec07044438886 0xfd420582e4897f 0xfd6121834485cb) (w 0xfe2205c11f0235 0xa4c222c38f088a 0x10e621c843e8527 0x133e1c48437886e))) (q (q (w 0x75226cc2cb0901 0xd241bd43df87be 0xfe620783f88693 0xe3c0e483ab088d) (w 0xf361eb83cc89c3 0x138e14c801f0539 0x6e11b801b0469 0x662272c1d10389)) (q (w 0x7dc14c44e7879a 0x6c0fc44e989c6 0x7408d401b846a 0x382275c19f0342) (w 0x89417644ed814a 0x4441844225844e 0xc2401081f489df 0x10e41e74021860e)))))) (q (q (q (q (q (w 0xf3e18b837a860f 0x100a1eec3dd03a9 0x2940ca4403881e 0xc1e18381c4881f) (w 0x10e61c7843b05cd 0x136c15f443b8596 0x7bc14c44db871e 0x13ce02880e289e3)) (q (w 0x14427ac4a501c5 0x13e605484ae89ef 0x40a001c3a10005 0xef408143a18776) (w 0x7561ed81d48207 0xeba1c7c447071d 0x10c41f043af87ae 0x75621981d48777))) (q (q (w 0xf721d0c4290741 0xf541e143bd880e 0xe1ea80028787 0x13620e3c0eb038d) (w 0xe5421d43d5872a 0x5ee0cd817a87af 0x120a0cdc22706a9 0xa189c313062a)) (q (w 0x67a18ac0a3013e 0x9d426e43db823e 0xf8621b838c87bb 0xe342728359057d) (w 0xd661ac838c880f 0x2a214c093053d 0xef420b44318032 0xa7209cc1390672)))) (q (q (q (w 0xd8c1bf433984d6 0xb4420344178352 0xb4616882be880f 0xa7c14c808304f5) (w 0x7fc0fe83508867 0x111e057829e8877 0xc22241c1df053d 0xa3a27dc30d03fe)) (q (w 0xcd41a244fd83c6 0x7640f58432866b 0xce6049833883d7 0xe861d083c1025d) (w 0x69c0d2818102f9 0x13fe18d81dc8783 0xf3c280c287098d 0xc6c2634503862e))) (q (q (w 0xdac1bf450583b2 0xa7c18281a48a0f 0x6760d4819c860b 0xc64284c1b70705) (w 0x142e01280ca8633 0x143610f822105d9 0x143e18f810506d5 0x13f2137c26f07b9)) (q (w 0x111622283dd84e2 0x101a27ec1b906fd 0xda41bf440783a2 0x7c4244829e8a23) (w 0x144e02e823a8913 0x83a28ac05d0015 0x3221f2c3b707ca 0x145e0fc801f002a))))) (q (q (q (q (w 0xa44147800f03cd 0x7640f48432801f 0x146e244800a8a33 0x131228ec213046d) (w 0x11fc1bb44c58442 0xa46138829086ef 0xd1a147c271051d 0x127c14a447f8622)) (q (w 0x20c005449f857a 0xa7a290c01d0a3f 0xf400541f183e2 0xb6416b81dc807b) (w 0x55a291c2ed05b3 0x58c0ab434d869a 0x149e031823a8a4b 0x14a614782710941))) (q (q (w 0xbca25cc02f0971 0x14041bd42f384aa 0x131c28783a686f7 0xe061b183808a03) (w 0x2a287c34f02ad 0x4540d2452b8102 0x14be0f7830c8a5b 0x46c0828121090d)) (q (w 0x5d41af44878782 0x14ce20f835e8a63 0xa7a0c9c1750325 0x7fc14f41ef83de) (w 0xbd416b80ce8a6b 0x7e229cc2f10a6f 0x13c226453b83fe 0x78c118444d80b2)))) (q (q (q (w 0x14fe12283468a7b 0x150623780f50895 0x11aa2a1c0a509bd 0xe6c1fa45458486) (w 0x54c01b84308737 0x18c00543f582ae 0x118a2a3c0650863 0x13ec0fa45498226)) (q (w 0x11c40f1846c83eb 0x49409081528a97 0x153e098815a8a9b 0xd5a2a8c11302b5) (w 0x44c0d3455384b2 0xb9617282908aab 0x82e106820b04d9 0x75e0eb81d905b9))) (q (q (w 0x83612d826103b9 0x7600b801d02b1 0x59e0b381630211 0x42212dc2fb0661) (w 0x312130c16b02da 0xc5c1a9426d804e 0x156612c82ec8aaf 0x7da131c26303b9)) (q (w 0x156e13d8433000e 0x127a2aec39508dd 0x80c191449f84e2 0x61c044817c8abf) (w 0x80c287831e8ac3 0x7640ed82688a1f 0x15960c3819e8ac7 0x13a22b3c0b10015))))))) (q (q (q (q (q (q (w 0x54a2b4c29903fe 0x2040be40398072 0xa22b5c1a5033e 0xe40ac456d840a) (w 0x94c132844c8073 0x14ec28782388adf 0xf0e1e183e68a1f 0x14921e9c39107a5)) (q (w 0x2cc2aa43e78262 0x11de1cb84768a4b 0xf021ffc3ff0a1d 0xd9412441138226) (w 0x1c08d4249851e 0x7dc14f450f82fa 0x155609881088a77 0xc8a01ec03d07e9))) (q (q (w 0xc32191c30909f6 0x84c1cf41f583ea 0x18403943f5800a 0x15ce05781a08ae3) (w 0x14022bac28306d5 0xc441b94577850e 0xe04b80028af3 0xa4204bc16902ad)) (q (w 0x14942b3457b8562 0x6400b81a48acf 0x80e10183828033 0xf4a2bec115033d) (w 0x6521e9c391086e 0x6dc084443782ea 0x144245457f8366 0xd7421083b28b03)))) (q (q (q (w 0x29404c84568b07 0x65e086819688af 0x119a2c2c0930539 0x114622b84510136) (w 0x113e07880f3089d 0x2d222bc0ad0015 0x2400281bb0366 0x35402382da88cf)) (q (w 0x9c4298458781b2 0x81403580288a63 0x57e0af847280d7 0xcd21dec2d30779) (w 0xb4c1ef4247848e 0xb541de433585aa 0x46405581a4877b 0x6b40d583a28233))) (q (q (w 0x6b602080d48357 0xdf21d1c13302ad 0xb5c106437d862e 0xbd216bc2f505e2) (w 0x2841ce4589841a 0xe7618d85528143 0x15e22a9c175060d 0x2740504397872e)) (q (w 0x28615b82e2813b 0xd541ab833f09fd 0xcfc12e8262867f 0xe400e852a84bb) (w 0x7608a852d033e 0x322131c12b09dd 0x6240cf40c9804e 0x164071419f8306))))) (q (q (q (q (w 0x95407d82f4867f 0x13fe087856a89df 0x118a2bcc0fd05e1 0x1940ad458b82b2) (w 0xb4613882d080cb 0xd5a1f0c2cb07c1 0x5b612b831d02da 0x114a1abc16102ad)) (q (w 0x16407241af835e 0x43c0ac458d8136 0xa3415f410f82ca 0xf8c0f3428d8806) (w 0x11e414684be83cf 0xb1406d428d8902 0x446088856a87c7 0x4e22c7c3170705))) (q (q (w 0x4e61c4838d043a 0x10e424e82170581 0x35a10bc2c9087e 0x234061421d808e) (w 0xe260da850a8187 0x1c2046c08d018d 0x904050438d8082 0xb0413782be8143)) (q (w 0x142e0dd810884df 0x14c22c8c08f018d 0x51406b453186c6 0x3bc22e414583a6) (w 0x164e13882be81df 0x114a2cac13b0211 0x3cc224459781e6 0x10c03940f381ea)))) (q (q (q (w 0x3d6059800a8087 0x442224c2130a25 0x29c26b4111820a 0x13ac287856a89af) (w 0x144e1b284768a1f 0x57a008c01100d5 0xe4c123406b828e 0x2861cc80a082bf)) (q (w 0xb5a123c1d90739 0xe541f0439981ee 0x9261c88248872b 0x71a12ec16b04b9) (w 0x91429e439d83a2 0xb9616582e487c3 0x10a21fac06307e9 0x53c11b442983be))) (q (q (w 0x41427f414f84b6 0x12c6258820c89ff 0xe8a1edc3db09d5 0x90c29e43a380b6) (w 0x46e091811a8487 0x48e238851308e5 0x96c11b81430681 0x4cc109806302ae)) (q (w 0x55e1b283948287 0x48c1a0c2bb08a5 0xdcc085819c872b 0xc44256836506be) (w 0x2241e0419d88e2 0x104c0ce44eb834e 0x10fc220842b083e 0xa7c0ef826b075a)))))) (q (q (q (q (q (w 0xaa423680af053a 0x48e2398123072a 0x11b20cec05d0a39 0x144e1548395853a) (w 0x1ce205811b00e5 0x35208dc09301c1 0x6b4077440b81ee 0x5f40c1818501d2)) (q (w 0x48e0918474835b 0x147613d81d90a75 0x14ee16581390871 0x242438093097d) (w 0x12fe28e829c890f 0x136623682a909b1 0x18c11b834d0661 0xf521a6c1330426))) (q (q (w 0xd3425f80af0682 0x48c17d848709b2 0xaa41ea42fb8012 0x10d429d434188da) (w 0xacc180836f075a 0x11c42208413056e 0x2c414f81df0686 0x144c275810b0246)) (q (w 0xd0400580b107aa 0x2bc24142fb85f6 0xd362a5846a8683 0xdbe238844508d5) (w 0x10fc24e82cb0b25 0x9842a0448388da 0x6b40d1426185be 0x1d403982610362)))) (q (q (q (w 0x12fc020825700ba 0xb7c2a080e90016 0x1ce2cb80af01de 0x3a42c381cb02ad) (w 0x55e07782df0a82 0x120c039808b09f2 0xbec091859701de 0x12fc12b803e80e7)) (q (w 0x2bc16f85410016 0x120c05784cd0b2e 0xbec09180730b2e 0x15040b483a2807f) (w 0xc4c1b8407385be 0x73c135821b0a26 0xf6415f84cf039a 0x9fc165836507a6))) (q (q (w 0x12741d6842b02ae 0x2c04580a7087e 0x11c403980ef0b2e 0x1ce09182fb007e) (w 0x8e403b802703f1 0x11b41b7806104ae 0x15040b4859701d2 0x21c289829d05be)) (q (w 0x15040b4803d00fe 0xfc17d82df00e6 0x31201ec4750246 0x5ac021403f850a) (w 0x7da021c05d0212 0x15dc1d3407383fe 0x1fe0f6829a80ef 0x2420abc2d905e1))))) (q (q (q (q (w 0x24606280cb0316 0xafa0b5c1af08c9 0x11620d1c0e10402 0x11ba079c0f3089e) (w 0x3ac22941ad8b2e 0x88c0cd41af88ba 0x73618e85088337 0x15ca0bdc08102f5)) (q (w 0xe4c23941ed8372 0x3be077846e83f3 0x7fe04580a90189 0x45e0f981170619) (w 0xd420f9c28109d1 0x7cc2ad421b863a 0x7ac16c426189d2 0xbee2b381a685bf))) (q (q (w 0x114a1a8c0170aa1 0x29404d84650372 0xe8e078844a86df 0x1342b7810b0b15) (w 0xfb4242853d0602 0xa621e9c1e3047a 0x1182227c4cb098a 0xfdc14a445983a2)) (q (w 0x11521e9c3d303c6 0x11821cec45f073a 0xf4c22d8459038e 0x71e228846d073a) (w 0xb721cec49d057d 0x39216ec5590336 0x10a411843d380a2 0x163c0c6857487ef)))) (q (q (q (w 0xae41ef418d879e 0x77c11842b5856a 0x6cc2b2837e8573 0x114602e82388853) (w 0x7c222ac0b1095d 0xb2417341f18166 0x14d418f423f847e 0x116609284fe863f)) (q (w 0xdf60d9856506f9 0x2de0028009016d 0x39a22dc33d0aad 0x1741c6445f88f6) (w 0x196032843080bb 0x112a1c6c0f108a5 0xfc41ba443180a2 0xf721bac57b06ca))) (q (q (w 0x136a1eec53d092e 0x9c416143f184e2 0x11ee10082c288c3 0x128c0fc837b0975) (w 0x26c24f44838aba 0x3f411c845303be 0xb14129849300da 0x3f60fc855d0976)) (q (w 0x124c07f836f0a2d 0x8840ee82890a46 0x82416281df093e 0x11b4241831b0036) (w 0x157425d850304a6 0x38a243c1f90946 0x3f42438239009a 0x10141dc849301d2)))))))) (q (q (q (q (q (q (q (w 0x94c00d8209057a 0xc6c13882c50a06 0x12ec251846d0906 0xd5207ec1f90aba) (w 0xc6c00d80fd064e 0x94c25d85030906 0x6e2ae84a303f2 0xa5207ec2210429)) (q (w 0x10a423280a50942 0x4ec0848135029a 0x8940cd821b04b6 0x9c41768503058a) (w 0x4d62ae84a303f2 0x2ec23284fd08a5 0x10bc0698415052a 0x101420083af0756))) (q (q (w 0x117415f81d10a52 0xa1c05dc4a304e2 0x3a407e813503ba 0x11c40f182c505ea) (w 0x75c00d846b0a06 0x128c0fc846d05da 0x14c405d40d38aba 0x29414a83f3083e)) (q (w 0xf6a07ec27101d2 0x8840c3825b0266 0x7741b582250336 0xdec05d828706f2) (w 0x75c06980fd08ca 0x78c16282f501d2 0x1574176850308e2 0x6c23584a303f2)))) (q (q (q (w 0x141416c40d388da 0x7e42ae82ed01a6 0xdbc1c140d38946 0x14f41f5842f052a) (w 0x11b4251847103c6 0x13411e801b08d6 0x58c0a5846281fb 0x42419e835302ba)) (q (w 0x77c185810b0242 0x108c1e283ed0462 0x8417b835b084e 0xf3c1b183690706) (w 0x6c23584a301fa 0x34c12c825f047a 0x9c4026855d03f2 0x1f414540fd88da))) (q (q (w 0x13ac1e081a706f2 0xbac0528465034a 0x15740fc82590946 0x2f422941358126) (w 0xa1c14480bb018a 0x4d417882c505b2 0x9c41ee82950126 0x10bc20983010216)) (q (w 0x440f1853d07d6 0xc3c18b831d08e2 0x11b4251804d01fa 0x97c11e801b08d6) (w 0x15740fc80d304b2 0x2ee1ce83e88023 0x4240d981bb038d 0x118c12d83e7025a))))) (q (q (q (q (w 0x14f4117844d0412 0xdfc187834f0176 0x8f41bd84d30692 0xb64162801104ca) (w 0x11c40f18259050e 0x9c400d846b0a06 0x7e423680d304be 0xd7a05dc55d0946)) (q (w 0xf3420f8437082e 0x5d414a83fb07e6 0x42205ec4a3014a 0xda428780fd87ce) (w 0x4d60e6858f06fe 0x3f4231844d09e9 0x11940e681350366 0x8f400d846b017a))) (q (q (w 0x44069826504b2 0x9c405d82f101d2 0x157425181f908da 0x574226843c8177) (w 0xd6c1a98463084e 0xc94085812101fa 0xc2c1b1836905ee 0xc5c1e780210b1e)) (q (w 0x2ec0ef81e308e2 0x11b4251801104e2 0x97c132801b08d6 0x15740fc80d304b2) (w 0x11ac13284308023 0x6e2ae81f904a6 0x4b40e4817709b9 0x794161820904b6)))) (q (q (q (w 0x13dc1fe849d03c2 0xd2400d80e30762 0x11c4274826b0506 0x8f425180110a0a) (w 0x94c23582650896 0x15740fc825904fe 0x12941e9401b81d2 0xa6404981df00a2)) (q (w 0x3a400d818d053a 0x112c11e84a30022 0x7e4129846b04ca 0x140c0f9401b8aba) (w 0x94c12c801b05e2 0x128c2ae80110a0a 0x146c130401b83f2 0x7e428282ed0a06))) (q (q (w 0x6c00884a30aba 0x11540d980430043 0x113c015837b063a 0x30407f850304c2) (w 0xdfc17a8281053a 0x6c29182ed050e 0x7e425180110a0a 0x5a42b840438aba)) (q (w 0x41c23384630096 0x10c23281bd032e 0x3040d4802b01fe 0xa1c14e837f0126) (w 0x148c17a81db0502 0xdec18e830f08e2 0x140c130844f03be 0x7e425180110a0a)))))) (q (q (q (q (q (w 0xae2ae801b05da 0x10e03681bb01fd 0x10c084816300cd 0x129c07f404380da) (w 0x1b41bf836b031e 0x1b401480210086 0xb740ee850d046e 0x122417a85230056)) (q (w 0xdec18e850304c2 0x44282801b05da 0x860fc84a30aba 0xa7408380c10a0d) (w 0x18c13d80ff02de 0x8dc03680210012 0xac0ee82dd0a1a 0x140c1bd8261063a))) (q (q (w 0x6c17a82ed0a46 0x7e425180110a0a 0x82423040118aba 0x862ad82788037) (w 0x11f2015c04d08f9 0x9c414a40438022 0x19e00883ac8097 0x4ba036c0110871)) (q (w 0xc410c820f0786 0x71415f82c3026e 0x10941d584030392 0x10fa018c361084e) (w 0x4423c40bb8022 0x306008848c817b 0xa52069c13106ad 0x127405d412187f2)))) (q (q (q (w 0x4d6299843e825f 0xa5209dc05901cd 0x52e16180e7045a 0x2f20a6c41d02ad) (w 0x12020abc0e10752 0xae4185416f8022 0x53607c814c82ef 0xf7a0c3c011071d)) (q (w 0xba20c7c2a3054e 0x78c14941978022 0x69e00884408337 0xbb20e2c365099d) (w 0x16c0b841c784c2 0xcc201cc03902b6 0x139c1c741718606 0x7360ba84e08393))) (q (q (w 0x39a0e8c39308f1 0x9b20ebc4e5092a 0x78c02541e181ee 0x796148846c8097) (w 0x7e61bf828304f5 0xe0a107c2cb0519 0x87c11c42158372 0xac41bb421b8476)) (q (w 0x89612a844a843f 0x39a116c4510951 0x112a12cc3fb0772 0x1352076c45d01da) (w 0x6c426b40eb81d6 0x7ce0ec81f284bf 0xdd201ec0110079 0x22414e426d8722))))) (q (q (q (q (w 0x16002822c84f3 0x712040c08104f1 0x80407141c58722 0xd406e4201857e) (w 0x36201ac0d1019a 0xdc06840cd828a 0x11ac2c0844a828b 0x51406d422d8022)) (q (w 0xd406c41458066 0x4cc032815a806b 0x15f408a80a70a56 0xaac17240658a5a) (w 0x114c008846f035a 0x75400081e681b3 0xa4414a82af07ca 0xb3c24e842f0586))) (q (q (w 0x68c1d883b3059a 0x440e6400181c2 0x7562a284728347 0xe20f3c1610a81) (w 0x6e418240398266 0x106c1df4289815e 0x11d2145c0110886 0x44239847108fe)) (q (w 0xa4600883f0851b 0x114a149c0110885 0xc32151c46b0b1a 0x6e408c42ab8656) (w 0x954129806a8233 0x112c0a6838c80d7 0xae61098526855f 0x3fa166c01f0781)))) (q (q (q (w 0x44a167c28709fa 0x5c2594113800e 0x30e0d880c285bb 0x1c4126808f0189) (w 0xe2408442e5808a 0x8c07780c305ca 0x2ac074854100be 0xb4422e4023835a)) (q (w 0x3a425882f480bf 0xbd2061c0ef01da 0xf1c0e142d181d2 0xb9608284c28387) (w 0x4ae184812b0645 0x382175c0ab0225 0xf2415e40998132 0x7d400382cc857b))) (q (q (w 0x5da166c32b0556 0xb5a0a8c04d02a2 0x9041ef40fb81f6 0xad424082e9058e) (w 0x5de23c840d047e 0x52e139809f0295 0xc2a139c1810931 0x12da08fc127023e)) (q (w 0xb7c0804127806e 0x62c05b80d5028a 0x126408a81b1033e 0x406019805b0afa) (w 0x14fc0a2c30f02a1 0x4240b18473048a 0xfb4203845d0202 0xff424e849b0836))))))) (q (q (q (q (q (q (w 0x112c07383b1076a 0x2c031805b08d6 0x15f42a680930022 0x4540a9815d009a) (w 0x18e24c84ab024e 0xafc09f814107c5 0x6cc24e810900be 0x9b407384750762)) (q (w 0x79202fc1a904e2 0x17c229410184b2 0x2c4053807b08da 0x1534026812700c6) (w 0x15f408a84ab02a6 0x3b2031c4990126 0x8cc06c80010a46 0xaac114806109f6))) (q (q (w 0xbf416682710656 0x45417d846d0126 0x4cc00580a708a6 0x922000c49900c6) (w 0x11d415882ab03be 0x56409281090366 0x11b405384530002 0x4c409982fb0016)) (q (w 0x6a424c811500c6 0x87c23a40018afa 0x114c236830f0afe 0x2ac292854f0616) (w 0x6a4000801f002e 0x45400884990afa 0xd4409684e08003 0x441e080638016)))) (q (q (q (w 0x1ee0008173022a 0x704131832b0a99 0x408a81790ad6 0x2dc03d40b18172) (w 0x2e408a80b10782 0x5141a3407b86da 0xeb4221841907da 0x402058c15d048a)) (q (w 0x4242a7804d0136 0x4540bc856b036e 0x1ec23a846d0002 0xdf401c8062816f) (w 0x5f41e08105020e 0x4403d8475016e 0x18e0008173022a 0x54c026809b00bd))) (q (q (w 0x21403e81310a9e 0xc642b5817d0212 0x18c15884750852 0x17e2368001022a) (w 0x112c05882710061 0x4ac255816105ee 0x165408481b908e6 0x440bc856b02ce)) (q (w 0x11640008173022a 0x3a41e9403188c6 0x117421380d50772 0xbdc1b281d706ba) (w 0x49c019844b08ea 0xdf423581f5009a 0xe403284ab02d2 0x60c0c280930266))))) (q (q (q (q (w 0xf0400581070362 0x45422c803102fa 0xbac236800102e6 0xc6231805f08a6) (w 0x54c0c081b50aa9 0x17c2298031003a 0xc62318001022a 0x15ac0be817b04f1)) (q (w 0xd2c198405f820e 0x5e400580390076 0x124408b805f0212 0x12ac22c8001022a) (w 0x3941b285828077 0xdf422580f108ea 0x2bc01c805b08a6 0xf0400c80930a56))) (q (q (w 0x45408481790302 0x66026800102e6 0x22415080b108d5 0x5f4239844b02f6) (w 0x41c0b181610ad6 0x12ac01d82f70032 0x116400081150022 0x5e407a83c08033)) (q (w 0x116400c81330b2a 0x98a00cc001022a 0x60409881090656 0xc400c801d02a6) (w 0x623181150002 0x6602883f707a5 0xa9c170820b045d 0xfbc0f1819b052a)))) (q (q (q (w 0xeda018c47907f2 0xa7201dc2c70592 0x1441f0405b8ac2 0xae008802a80bf) (w 0xd62031c2770795 0xeb418384db086a 0x1274203407b8022 0xeb421f843507fa)) (q (w 0x122a03ec01108ba 0x72202cc01100b2 0x440e681750292 0x2de00883708163) (w 0xd1205cc01106e5 0x441c540d98022 0x3c600882e681cb 0xd1a07ac01105c5))) (q (q (w 0x4420341018022 0x41e0088444820b 0x85a08bc0110271 0x442a941278022) (w 0x48e00881228257 0x8fa099c01109b5 0x4422f41398022 0x516008820e8283)) (q (w 0x122a09ac0110269 0x440bb41498022 0x46008803082a3 0xdfc0f680af00b5) (w 0x9dc26340318372 0x20a9c29d00b7 0x15c0734161828e 0x1034050826e82cf)))))) (q (q (q (q (q (w 0x1182050c0bd0806 0x834177402f805e 0x4fe09f81d282e7 0x9c16c808f02e5) (w 0x5de07c853882e7 0x10ca0bcc38500d9 0x9c409a417b8876 0x3060ba80c08303)) (q (w 0x5020c1c0170015 0x9c400740b18162 0x2f2007c03b0776 0xe1c09a41218242) (w 0x5d4138812b0522 0x2ce0598112830b 0x8ea078c2bd01e1 0x62e0f880830a2a))) (q (q (w 0x24c06781ad0055 0x10a015c235015e 0x3b20cdc04d0126 0xcc0cd80e901ae) (w 0xa04142818b006e 0x7c4041800b0056 0xe8c229402b8476 0xde23d80e08067)) (q (w 0x7c400582130055 0x82401b402b8106 0xac13e40378126 0x24c0ab402b8106) (w 0x10c026823a8317 0x77c13581208087 0xac14b809308da 0x8f4035828c8057)))) (q (q (q (w 0x486033841904a6 0x3c20cdc08304f9 0xb7411d823d0412 0x11bc1658017003e) (w 0xac13580b501e6 0x84c021401f8106 0x2b42a0800b0087 0xa5c0418093003e)) (q (w 0x20c22b401f8336 0xdc11d40f18336 0x3c405a8297002e 0x9ac0cd80830056) (w 0x5c07881ac802f 0x66c14b801f0892 0x7e0418182802f 0x72c0ba81c3086d))) (q (q (w 0x3fc0b5846501b6 0x4b4098804905e2 0x94c12a83a702b6 0xa0c142824f098a) (w 0xdfc2af4037819e 0x554172811f037a 0xdc185852f065a 0x95410d823b01a2)) (q (w 0x8e4067828304a6 0x8f4035828a806f 0x126185830f04a6 0x118c02483a70241) (w 0xa0c28f80ad006e 0x8e412780cf04a6 0x20c0498521003e 0x5c0cd82970056))))) (q (q (q (q (w 0xbc40748042803f 0x24c00280cf0502 0x66c00b801f052e 0x66c14b801f0572) (w 0x5e0ba84b4800b 0x16278800503dd 0xa00fc05501c5 0x54400f80e1012a)) (q (w 0xee42378453035a 0xa0414e4003830e 0x1374161402b85b6 0xde13882ad054a) (w 0x90400f809d0075 0x2f40cb816f0752 0x6541d280e08077 0x7fc09480c68087))) (q (q (w 0xbd2024c08b01f2 0x7fc0248029040a 0x150415780ec8053 0x1ae095846480ab) (w 0x112a041c11506f9 0x17e238847300be 0xf4c22e80fb0895 0x2d60c58112812b)) (q (w 0x3a401982d7035d 0x44c05580b5019f 0x3462968462816b 0x71206dc2730a59) (w 0xacc1db40f18596 0xea400f809d0076 0x164231401f817a 0x276049814080b3)))) (q (q (q (w 0xfe048803f0539 0x6b2048c585086d 0x4c14f40f3819e 0x4942ca4013802a) (w 0x1fa00ac15902b6 0x23c17882d904f6 0x33c05680c5000e 0x2b401f801301d2)) (q (w 0x4c00380e9019e 0x138c003827a807f 0x4c05680c5011e 0xfc07480ef035a) (w 0x4040ef8206800f 0x1e4026815d0462 0x3ec0d7401380e2 0x1c603e8399007f))) (q (q (w 0x2a40ff80490ad9 0x9a2024c00701d2 0x27414d407989a2 0x1344134827b03fa) (w 0x3a422580510ac6 0xcc0768049029a 0x35a024c07108d6 0x1bc0ee82230992)) (q (w 0x2a407481ff03c2 0x150407781ad0116 0x4740cc406f8092 0x61c0bf83cd0742) (w 0x2c40d180c1026e 0x2bc232806b02ea 0x1c613d829d0126 0x1bc005802d035a))))))))) (q (q (q (q (q (q (q (w 0xd2037c0070092 0x3bc074800904c2 0x1fc031800a80ff 0x7dc223806b0396) (w 0x6b404781d9000e 0x59c26e406381de 0x11d40498275056e 0xac15f82c101ea)) (q (w 0x10341d482c50a06 0xa74057806a8057 0x1fe0d682bf04d6 0x3a401a81cb0596) (w 0x2f204ec0ef08de 0x4bc237809d0056 0x76c235806309f2 0x3bc0d6808f04fe))) (q (q (w 0x1bc0ec81db04ce 0xd2015c23d0092 0xb2c03d81cb00ee 0x6b404780e909f2) (w 0x96a024c46f01de 0x4b423783d90412 0x119406c81a30666 0x12423a81230622)) (q (w 0x19c05e84190806 0x95c11e846f08e6 0x14238824d04a2 0x3b2024c02b0a82) (w 0x12412a803302ee 0x146416c402b8056 0x3a42a080ed05de 0x146416c807c8093)))) (q (q (q (w 0x18e01580e905de 0x25a037c06108c5 0x1ee03083210652 0x18411b832f02b5) (w 0x12b4085802b0092 0x8e40ef807b08e6 0x69c2098061046e 0x11c423a802b0092)) (q (w 0x1ee040842c80c3 0x6a4040c10d0325 0x22c03d80c708ca 0x118c00380e90152) (w 0x25e0ce800a80f7 0x61c1e6806100f6 0x3bc0158049000e 0x2a030c06308e2))) (q (q (w 0x184013805d03fe 0x1c074806301de 0x6b202ec02b0092 0xac024805d007e) (w 0x12601582d0807f 0x5ea02ec0f108dd 0x4a030c32103b2 0x2c020846f05c2)) (q (w 0x1c074802703fe 0x4e2a080ef0056 0x111c135801708c9 0x11dc00981f709d2) (w 0xac003806108e6 0x2f41f7841901e6 0xccc1b280bb083e 0x11ac238806700ba))))) (q (q (q (q (w 0x4e0248475007e 0x13e4063825d0a15 0x5b404b80a90116 0x3bc003851900ee) (w 0x3a417a81ad0a82 0x6a40608464802f 0x12fc1c18093015e 0x9c21981ff00e6)) (q (w 0x1c00b826103e6 0xbd40d6854101de 0x15a41c1401781d2 0x119406081a903f2) (w 0x1c25f8093015e 0xa740f08020804f 0x9c054808b09f2 0x860d6854101de))) (q (q (w 0xa740ee80870439 0x9e054808b09f2 0x1c0108519012e 0x5c0d6854101de) (w 0xac00980e905ea 0xcc418181528027 0x1d40348499037e 0x624084813f027a)) (q (w 0x94043808901aa 0x7fc14e829f018e 0x4c015800701d2 0x1404580a90012) (w 0x77402382270442 0x784013801309f2 0x5e04580a901d2 0x3a400b80290a81)))) (q (q (q (w 0x2a406180a9000e 0x9ac2c280e6802f 0x2f409980570752 0x8623784750142) (w 0xa64104833302e1 0x106413582c101b2 0x19c099812d0806 0xa2423281a3017a)) (q (w 0x11cc0ea837b061e 0xb1423780210a06 0x4c002804908d6 0x37404780708027) (w 0x2f4201807f0396 0x2c020802d01d2 0x15040778007002e 0x11bc16580490026))) (q (q (w 0x5a423140078092 0x1e00380f28027 0x5e0ab83390265 0x10240ab8139003d) (w 0x58c231401f80ce 0xa3c0fd800e8043 0x2f40b7819707f2 0x960dd808c801f)) (q (w 0x63a014c42f03c9 0x3c0ab8127062a 0x3c0178148801f 0x13b405e840308d2) (w 0xae23680bd0752 0x7200ac0150a59 0xcfc235401d8372 0x45406d8014805b)))))) (q (q (q (q (q (w 0x1b411582c0802b 0xfe0b08058805f 0x38c049804d0029 0x5605e83a902ae) (w 0xaa020c26505e9 0x114a015c2fd000a 0xadc01d40478136 0xa1401a401f803e)) (q (w 0xa740f5802704f6 0x3c236402781ee 0x118c049805303de 0xbf40a48157002a) (w 0x6c236400f8452 0x100c0268005046e 0x9a00ac0bd0292 0x11bc0f584c105b2))) (q (q (w 0x7c0e5845308da 0x11940358099014a 0xfc11683b90126 0x6e235818702ae) (w 0x11bc00782290055 0x13c112400f8036 0x560008149002a 0x55c052800508d9)) (q (w 0x6c007801508ca 0xbc4165846e801f 0x11b40748291058a 0x3e23a800f000e) (w 0xca00ac0930729 0x6e074817705e6 0x118404f82190971 0x45a006c00d0522)))) (q (q (q (w 0xf5c1ea82b3056e 0x7e03384350596 0x47423283410601 0xcd422981030356) (w 0xadc15d846d077a 0xc4c05c80b70552 0xd9c16a82d3039e 0x10ac1b281c501ca)) (q (w 0x69c2098067086a 0x11d41b2801e804f 0x12f4291401f8686 0x11b407d822d04a6) (w 0x11740a6845309aa 0x100c0338435020a 0x55c04981870756 0x7c23780bd0752))) (q (q (w 0x6ac0918464803f 0xacc15b833707be 0xc4420c802702be 0x11dc033842b072e) (w 0xd94007847108e6 0x341ca402788ea 0x5cc13d844b09e6 0x31c065808b011e)) (q (w 0x10d4082845d091e 0x61c1d5840300ce 0x2f41d480e308de 0x2fc22981570126) (w 0xe5c0d4802702ae 0x11c400f847308ee 0x19c215847506ca 0xb2c00b400d801e))))) (q (q (q (q (w 0x2f4201802e802f 0x114a00fc46b0292 0x28c01b40278af2 0xea4083814b0096) (w 0x11b405e840307f2 0xf2017c0070057 0xa201ac46f0046 0x11ac01a8465014a)) (q (w 0x3c23881a7005e 0x11b423a846f0552 0x11d2014c00d000e 0x1c23584710056) (w 0x6a007c00f001a 0x1f42368291058a 0x34003800f0052 0x34c0878108801b))) (q (q (w 0xa60db84fe801f 0xbe420881ab0121 0xd740e7826b08da 0xd9409584b50302) (w 0x61c1e6817505fa 0x118a015c1a70842 0x51c034402f822a 0xde0b28462806b)) (q (w 0x118a01dc54708c5 0x53c231403d87fe 0x1260a18462807f 0x118a025c3f508c5) (w 0x194231405381fa 0xe601c846280b3 0x118a02ec08308c5 0x2d4231406183ce)))) (q (q (q (w 0x7600e846280c7 0x118a007c00f08c5 0x2cc23140298052 0x1a6003846c80cb) (w 0xe0200cc2450031 0x9ac1808135061e 0x24c14f829d03be 0x104c0c383cd0332)) (q (w 0x7a41d3406b834e 0x9ac09a8363053e 0x24c207846d053a 0x340c383cd086e) (w 0x5e41cd406d82ea 0xbfc036846b03aa 0xa74135813506c2 0x64c21b846d0126))) (q (q (w 0x19c20c8175081e 0x69c2108187079a 0x1aa038c47308e2 0x13b423681570322) (w 0x340c383b902ea 0x1c4035c1a908e2 0x1ac040407188de 0x1ce0c383cd08e2)) (q (w 0x1c403bc18500d1 0x1ae035806c80e3 0x6607d80190895 0x6423680fb00bd) (w 0x139422e806b08d6 0xfbc1d4817500e2 0x61c1d5847303a2 0x17c0bb846a80d7))))))) (q (q (q (q (q (q (w 0x1a403e82d70066 0x7441f7806b01d2 0x6a02fc07108e6 0x11b200dc0e90a6e) (w 0x61c1dc84ed002e 0xfc1aa406b88de 0xfe19d824b0422 0x382035c07700d5)) (q (w 0x10541e880a50752 0x1b400a804280db 0xa041bf81a902ea 0x148c0ee84c1050e) (w 0xbd407484bb0a0a 0x17c0358253007e 0x124a021c073001a 0x1ac021806d81d2))) (q (q (w 0xb2c00f404380be 0x7e03b804308de 0x14140e382650459 0x34021801f00be) (w 0x10e276846c803f 0x1dc0c383b9003e 0x7c0158474803f 0x140c2846c8057)) (q (w 0xb2c1484005803e 0x6c03e405f88de 0x117400c80428037 0xee41d583ef09ca) (w 0x11ac0ba8187017a 0x66002806b08e6 0x1442a1801509bd 0x14235844b02ea)))) (q (q (q (w 0x9942c781a9031a 0x7c18b837b05da 0x1dc03580190056 0x561018078800b) (w 0x11b200cc00508c9 0x5e2378017028a 0x3a00fc0010031 0x6b4005806f04be)) (q (w 0xae02580230a82 0x1400b8465000e 0x3c0d880588087 0x8c2a081ad00de) (w 0x5c021800508ca 0x146422a8500801f 0x85402381568047 0x11b41cf832f007a))) (q (q (w 0x124031800b0046 0x8e00c800d001e 0x6c011804d0291 0x772007c01f001e) (w 0x14c0d985050a22 0x141422a81dc8047 0x8e01f8022807b 0x64007803d0075)) (q (w 0x9c416582008077 0x13401f803b08da 0x6400680290046 0x77201dc46f001e) (w 0x141425d8523059e 0x1bc01d825305ea 0x3401f80290046 0x640008019001e))))) (q (q (q (q (w 0x424010845a8047 0x1c036802a8043 0x140118465001e 0x1c02e8020800f) (w 0x1194007800d0052 0x13bc22e4007800a 0x13c24e81050896 0x52405d84350756)) (q (w 0x5c0038067030e 0x3e02f8068800f 0x1e003801b000e 0xa7418f805b097d) (w 0x3400c80650052 0x61c1dc811b000e 0x135416280268037 0xee423680170522))) (q (q (w 0x1c116801b030e 0xea4003802c8037 0x400d8021817a 0x42000c0210032) (w 0x11bc12180df00ae 0x1c235829307da 0x692008c06908e2 0x200dc0ab0a92)) (q (w 0xa1c2c440118022 0xb5c0d784fd0af2 0x3407480110047 0x46002800108ca) (w 0xcc17a81b90029 0x3407480070a82 0x56002800108ca 0xdc05380390015)))) (q (q (q (w 0x74068801b00c2 0x542398011005e 0x423281ad0372 0x5f2005c00d000a) (w 0x6e407481a1004a 0x34002800108ca 0x1c09d846a8037 0xea4077801b0126)) (q (w 0x400581ad017a 0x88c09f80748037 0x774022840b019a 0x6840648109010a) (w 0x22c12f80350b22 0x1c00d8009014e 0x46400580ef01d2 0x5423980110222))) (q (q (w 0x423281ad0372 0x54011800d000a 0x4232800d01d2 0x10a42b54001800a) (w 0xe0c18783010216 0xc41a68293090a 0x1423284710372 0x11aa002c00d000e)) (q (w 0xe00380050006 0x4c1328247038d 0xc00084f30896 0x1c0c383b908d6) (w 0x3ac04a4009801a 0xee4004846d0136 0x114c2358003030e 0xe0108007000a)))))) (q (q (w 0x2f41d480070545 0x77c27b400588da 0x8f413282990896 0x5c28182ed031a) (w 0xc003846b0002 0x85400f8005001a 0x400183170032 0x1040074003801a)) (w 0x4001805501d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2386822 : (runProg 5 (evenMask 217) (s2386822,get4 s2386822 0) p2386822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  intro h32 h55 h59 h61 h79 h95 h96 h97 h108 h117 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u29 := (R (R (R Z4050 u32 32) u93 93) u96 96)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u31 := (R u63 (R u29 (R u15 Z1569 15) 29) 63)
  have u47 := (R u63 (R u45 (R u15 Z2398 15) 45) 63)
  have good : Claims4 f s2386822 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u98 Z1829 98),Z3737,(R u1 Z8 1)⟩,⟨(R u65 Z446 65),(R u98 Z2148 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z828 u79 79) u96 96),(R (R Z2619 u55 55) u59 59),(R (R Z828 u79 79) u96 96),(R (R Z828 u79 79) u96 96)⟩,⟨(R u82 Z1316 82),(R (R Z3121 u108 108) u123 123),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1936 98),Z3837,(R u65 Z130 65)⟩,⟨(R u15 Z529 15),(R (R Z2222 u111 111) u123 123),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u82 Z998 82),(R Z2697 u114 114),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3327,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z275,Z2016,Z3883,Z275⟩,⟨Z597,(R (R (R u45 (R Z2300 u13 13) 45) u47 47) u61 61),Z597,Z597⟩,⟨(R u82 Z1114 82),(R (R Z2805 u114 114) u126 126),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z1446 u96 96),Z3521,(R Z1446 u96 96),(R Z1446 u96 96)⟩⟩,⟨⟨Z336,Z2055,Z3955,Z336⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),Z2453,(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z747 u13 13) 15) u31 31) u47 47)⟩,⟨Z1211,(R (R (R u57 Z2938 57) u59 59) u61 61),Z1211,Z1211⟩,⟨Z1752,Z3642,Z1752,Z1752⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1852,Z3758,(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R u98 Z2161 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2642 u119 119) u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1325 82),(R u62 (R Z3198 u61 61) 62),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1958,Z3854,(R Z190 u66 66)⟩,⟨Z542,Z2229,Z542,Z542⟩,⟨(R u82 Z1010 82),(R u117 Z2736 117),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1394,Z3337,Z1394,Z1394⟩⟩,⟨⟨(R Z296 u66 66),Z2039,Z3895,(R Z296 u66 66)⟩,⟨(R Z615 u108 108),(R u45 Z2331 45),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1141,Z2897,Z1141,Z1141⟩,⟨(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),Z3575,(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1473 u13 13) 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z352 u79 79),Z2060,Z4041,(R Z352 u79 79)⟩,⟨Z777,(R Z2460 u47 47),Z777,Z777⟩,⟨Z1218,Z3007,Z1218,Z1218⟩,⟨Z1777,Z3682,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u117 Z1881 117),Z3774,(R u65 Z115 65)⟩,⟨(R Z510 u66 66),(R (R Z2193 u47 47) u59 59),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z952,Z2652,Z952,Z952⟩,⟨Z1349,(R u63 (R u62 Z3265 62) 63),Z1349,Z1349⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1983 u47 47) u55 55),Z3866,(R u1 Z213 1)⟩,⟨Z554,Z2233,Z554,Z554⟩,⟨(R u117 Z1053 117),(R (R u117 Z2749 117) u119 119),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1423,Z3462,Z1423,Z1423⟩⟩,⟨⟨(R u15 Z309 15),Z2044,Z3923,(R u15 Z309 15)⟩,⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R u62 (R u45 Z2339 45) 62),(R (R (R Z670 u79 79) u93 93) u109 109),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,⟨Z1161,(R (R Z2906 u119 119) u128 128),Z1161,Z1161⟩,⟨(R u62 (R u29 Z1510 29) 62),Z3595,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩⟩,⟨⟨Z401,(R u57 (R u45 Z2076 45) 57),(R (R Z4073 u32 32) u96 96),Z401⟩,⟨(R u15 Z782 15),(R (R (R Z2484 u108 108) u111 111) u128 128),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R Z1234 u96 96),(R Z3092 u59 59),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z1790,Z3716,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u34 Z1910 34),Z3826,(R u65 Z126 65)⟩,⟨(R u15 Z518 15),(R (R (R Z2217 u108 108) u111 111) u123 123),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z963,Z2682,Z963,Z963⟩,⟨(R (R Z1367 u31 31) u59 59),(R u63 Z3270 63),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z2009 u111 111) u119 119),Z3875,(R u65 Z232 65)⟩,⟨Z565,Z2241,Z565,Z565⟩,⟨(R u18 Z1094 18),(R (R Z2776 u50 50) u53 53),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1430,Z3467,Z1430,Z1430⟩⟩,⟨⟨(R u15 Z320 15),Z2051,Z3931,(R u15 Z320 15)⟩,⟨Z720,Z2370,Z720,Z720⟩,⟨(R (R Z1180 u95 95) u119 119),(R u57 Z2922 57),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R u98 Z1736 98),Z3632,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z405,(R (R (R Z2111 u97 97) u109 109) u121 121),Z405,Z405⟩,⟨Z816,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z816,Z816⟩,⟨Z1264,Z3112,Z1264,Z1264⟩,⟨(R Z1796 u97 97),Z3722,(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u98 Z1837 98),Z3739,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),(R u98 Z2151 98),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2623,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1319 82),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z172,(R u98 Z1942 98),Z3839,Z172⟩,⟨(R u15 Z530 15),Z2224,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u82 Z999 82),(R Z2699 u114 114),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1391 u123 123),Z3328,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z276,Z2019,Z3884,Z276⟩,⟨Z612,(R (R (R u45 (R Z2302 u13 13) 45) u47 47) u61 61),Z612,Z612⟩,⟨(R u82 Z1115 82),Z2859,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z3525,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨Z342,Z2056,(R (R Z4019 u32 32) u96 96),Z342⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),(R Z2456 u47 47),(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z748 u13 13) 15) u31 31) u47 47)⟩,⟨Z1212,Z2965,Z1212,Z1212⟩,⟨Z1763,Z3644,Z1763,Z1763⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u45 Z1854 45),Z3760,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z486,(R Z2166 u108 108),Z486,Z486⟩,⟨Z917,(R (R Z2645 u119 119) u123 123),Z917,Z917⟩,⟨(R u82 Z1328 82),(R u62 (R Z3199 u61 61) 62),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1962,Z3858,(R Z191 u66 66)⟩,⟨Z546,Z2230,Z546,Z546⟩,⟨(R u82 Z1011 82),(R u125 (R u117 Z2744 117) 125),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1398,Z3339,Z1398,Z1398⟩⟩,⟨⟨(R Z298 u66 66),Z2040,(R (R Z3903 u32 32) u96 96),(R Z298 u66 66)⟩,⟨(R Z616 u108 108),(R u62 (R u45 Z2332 45) 62),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2898,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1500,Z3577,Z1500,Z1500⟩⟩,⟨⟨Z386,Z2064,(R (R Z4067 u32 32) u96 96),Z386⟩,⟨(R u15 Z778 15),Z2476,(R u15 Z778 15),(R u15 Z778 15)⟩,⟨Z1224,(R (R (R Z3016 u114 114) u121 121) u126 126),Z1224,Z1224⟩,⟨Z1780,Z3683,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u117 Z1894 117),Z3787,(R u65 Z116 65)⟩,⟨Z512,(R (R Z2195 u47 47) u59 59),Z512,Z512⟩,⟨Z960,Z2655,Z960,Z960⟩,⟨(R (R Z1363 u31 31) u59 59),(R u63 (R u62 Z3266 62) 63),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z221 65),Z1991,Z3868,(R u65 Z221 65)⟩,⟨Z558,Z2235,Z558,Z558⟩,⟨(R u117 Z1065 117),Z2753,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1424,Z3463,Z1424,Z1424⟩⟩,⟨⟨(R u15 Z314 15),Z2045,(R (R Z3925 u32 32) u96 96),(R u15 Z314 15)⟩,⟨(R Z694 u13 13),(R u62 Z2341 62),(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2907 u119 119) u128 128),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨(R (R (R Z1548 u93 93) u96 96) u126 126),Z3596,(R (R (R Z1548 u93 93) u96 96) u126 126),(R (R (R Z1548 u93 93) u96 96) u126 126)⟩⟩,⟨⟨Z402,(R u45 Z2077 45),(R (R Z4075 u32 32) u96 96),Z402⟩,⟨(R u15 Z784 15),(R (R Z2485 u111 111) u128 128),(R u15 Z784 15),(R u15 Z784 15)⟩,⟨Z1235,(R Z3093 u59 59),Z1235,Z1235⟩,⟨Z1792,Z3718,Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u34 Z1911 34),Z3829,(R u65 Z127 65)⟩,⟨(R u15 Z519 15),(R (R Z2218 u108 108) u111 111),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z966 u81 81),Z2690,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1370,(R u63 Z3272 63),Z1370,Z1370⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2010 u111 111) u119 119),Z3880,(R u65 Z233 65)⟩,⟨Z569,Z2242,Z569,Z569⟩,⟨(R u82 Z1103 82),(R u117 Z2782 117),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1436,Z3491,Z1436,Z1436⟩⟩,⟨⟨Z329,Z2052,Z3934,Z329⟩,⟨Z722,(R (R Z2376 u109 109) u126 126),Z722,Z722⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R u98 Z1739 98),Z3633,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z2115 u97 97) u109 109) u121 121),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z818,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z818,Z818⟩,⟨(R (R Z1282 u81 81) u93 93),(R (R (R Z3118 u108 108) u123 123) u128 128),(R (R Z1282 u81 81) u93 93),(R (R Z1282 u81 81) u93 93)⟩,⟨(R u34 Z1800 34),Z3724,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1838 98),Z3741,(R u65 Z24 65)⟩,⟨(R u65 Z449 65),(R u98 Z2152 98),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u82 Z907 82),Z2630,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1322 82),(R u62 Z3194 62),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z184,(R u98 Z1943 98),Z3840,Z184⟩,⟨(R u15 Z531 15),Z2226,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u82 Z1007 82),(R u125 (R u117 Z2731 117) 125),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3333,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z287,Z2021,Z3885,Z287⟩,⟨(R Z613 u108 108),Z2329,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u82 Z1119 82),(R Z2880 u55 55),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),Z3543,(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1470 u13 13) 29) u31 31) u61 61)⟩⟩,⟨⟨Z345,Z2057,(R (R Z4035 u32 32) u96 96),Z345⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R Z2458 u47 47),(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨Z1214,(R u62 (R u57 Z2966 57) 62),Z1214,Z1214⟩,⟨Z1765,Z3661,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u45 Z1867 45),Z3762,(R u1 Z99 1)⟩,⟨Z497,Z2174,Z497,Z497⟩,⟨Z935,(R (R Z2646 u119 119) u123 123),Z935,Z935⟩,⟨(R u82 Z1329 82),(R u62 (R Z3200 u61 61) 62),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z194,Z1971,Z3861,Z194⟩,⟨Z547,Z2231,Z547,Z547⟩,⟨Z1023,(R u117 Z2745 117),Z1023,Z1023⟩,⟨Z1403,Z3341,Z1403,Z1403⟩⟩,⟨⟨Z300,Z2041,Z3906,Z300⟩,⟨(R (R (R Z667 u79 79) u93 93) u109 109),(R u62 (R u45 Z2335 45) 62),(R (R (R Z667 u79 79) u93 93) u109 109),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,⟨Z1156,Z2901,Z1156,Z1156⟩,⟨(R u62 (R u29 Z1507 29) 62),Z3579,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩⟩,⟨⟨Z387,(R u45 Z2065 45),(R (R Z4068 u32 32) u96 96),Z387⟩,⟨(R u15 Z779 15),(R (R (R Z2482 u108 108) u111 111) u128 128),(R u15 Z779 15),(R u15 Z779 15)⟩,⟨Z1227,Z3071,Z1227,Z1227⟩,⟨Z1781,Z3684,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1900 u97 97) u109 109),Z3789,(R u65 Z118 65)⟩,⟨(R u15 Z513 15),(R (R Z2196 u47 47) u59 59),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z961,Z2656,Z961,Z961⟩,⟨(R (R Z1364 u31 31) u59 59),(R u63 (R u62 Z3267 62) 63),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z2005 u111 111) u119 119),Z3873,(R u65 Z225 65)⟩,⟨(R Z559 u79 79),Z2236,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R (R Z1070 u81 81) u93 93),(R u62 Z2767 62),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨Z1428,Z3464,Z1428,Z1428⟩⟩,⟨⟨(R u15 Z315 15),Z2046,Z3928,(R u15 Z315 15)⟩,⟨Z718,(R u62 Z2343 62),Z718,Z718⟩,⟨(R Z1178 u119 119),(R (R Z2909 u119 119) u128 128),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3613,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨Z403,(R u57 (R u45 Z2083 45) 57),(R (R Z4077 u32 32) u96 96),Z403⟩,⟨(R u15 Z786 15),(R (R (R Z2486 u108 108) u111 111) u128 128),(R u15 Z786 15),(R u15 Z786 15)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z3094 u59 59),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z1794 u97 97),Z3719,(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1917 34),Z3830,(R u65 Z128 65)⟩,⟨(R u15 Z524 15),(R (R (R Z2219 u108 108) u111 111) u123 123),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u18 Z972 18),Z2691,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1388 u95 95),Z3317,(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z237 65),Z2011,Z3881,(R u65 Z237 65)⟩,⟨Z572,(R (R (R u45 Z2297 45) u47 47) u61 61),Z572,Z572⟩,⟨(R u82 Z1107 82),(R u117 Z2783 117),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1441 u96 96),Z3495,(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩,⟨⟨Z330,Z2053,(R (R Z3946 u32 32) u96 96),Z330⟩,⟨Z723,(R (R Z2380 u109 109) u126 126),Z723,Z723⟩,⟨Z1182,(R (R (R u57 Z2934 57) u59 59) u61 61),Z1182,Z1182⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3639,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z2116 u97 97) u109 109) u121 121),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z821,Z2594,Z821,Z821⟩,⟨(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R Z3119 u123 123) u128 128),(R (R (R Z1286 u81 81) u93 93) u121 121),(R (R (R Z1286 u81 81) u93 93) u121 121)⟩,⟨(R u98 Z1826 98),Z3733,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1850 u108 108),Z3756,(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R u98 Z2160 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 Z910 82),(R (R Z2641 u119 119) u123 123),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u82 Z1323 82),(R u62 Z3196 62),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z185,(R u98 Z1948 98),Z3841,Z185⟩,⟨Z541,Z2228,Z541,Z541⟩,⟨(R u82 Z1009 82),(R u125 (R u117 Z2734 117) 125),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3335,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z288,Z2025,Z3886,Z288⟩,⟨(R Z614 u108 108),(R u45 Z2330 45),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1129,(R Z2884 u55 55),Z1129,Z1129⟩,⟨(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),Z3574,(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61),(R (R (R u29 (R Z1471 u13 13) 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z347 u79 79),Z2058,Z4039,(R Z347 u79 79)⟩,⟨(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R Z2459 u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u13 13) 15) u31 31) u47 47)⟩,⟨Z1215,(R u62 Z2978 62),Z1215,Z1215⟩,⟨(R Z1769 u33 33),Z3670,(R Z1769 u33 33),(R Z1769 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1875 u33 33) u53 53),Z3763,(R u1 Z103 1)⟩,⟨Z498,(R (R Z2191 u47 47) u59 59),Z498,Z498⟩,⟨Z948,Z2647,Z948,Z948⟩,⟨(R u82 Z1334 82),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1979 u47 47) u55 55),Z3863,(R u1 Z207 1)⟩,⟨Z548,Z2232,Z548,Z548⟩,⟨(R (R Z1046 u17 17) u53 53),(R u125 (R u117 Z2746 117) 125),(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩,⟨Z1404,Z3458,Z1404,Z1404⟩⟩,⟨⟨(R u15 Z308 15),Z2042,Z3909,(R u15 Z308 15)⟩,⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R u62 (R u45 Z2337 45) 62),(R (R (R Z668 u79 79) u93 93) u109 109),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,⟨Z1158,Z2904,Z1158,Z1158⟩,⟨(R u62 (R u29 Z1509 29) 62),Z3591,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩⟩,⟨⟨Z392,(R u57 (R u45 Z2070 45) 57),(R (R Z4070 u32 32) u96 96),Z392⟩,⟨(R u15 Z781 15),(R (R Z2483 u108 108) u111 111),(R u15 Z781 15),(R u15 Z781 15)⟩,⟨(R Z1229 u96 96),Z3085,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1789,Z3686,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1906 34),Z3816,(R u65 Z125 65)⟩,⟨(R u15 Z517 15),Z2211,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z962,Z2678,Z962,Z962⟩,⟨(R (R Z1366 u31 31) u59 59),(R u63 Z3269 63),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z2008 u111 111) u119 119),Z3874,(R u65 Z231 65)⟩,⟨(R Z560 u79 79),Z2240,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u18 Z1081 18),(R u62 Z2768 62),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1429,Z3465,Z1429,Z1429⟩⟩,⟨⟨(R u15 Z318 15),Z2047,Z3929,(R u15 Z318 15)⟩,⟨Z719,Z2368,Z719,Z719⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2910 u119 119) u128 128),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨(R u98 Z1735 98),Z3620,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z404,Z2094,Z404,Z404⟩,⟨Z814,Z2488,Z814,Z814⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z3096 u59 59),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R Z1795 u97 97),Z3721,(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z1932 98),Z3835,(R u65 Z129 65)⟩,⟨(R u15 Z525 15),(R (R (R Z2221 u108 108) u111 111) u123 123),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u82 Z997 82),(R Z2696 u114 114),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3318,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),Z2013,Z3882,(R u65 Z238 65)⟩,⟨Z575,(R (R (R u45 (R Z2299 u13 13) 45) u47 47) u61 61),Z575,Z575⟩,⟨(R u82 Z1113 82),Z2795,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1442 u96 96),Z3496,(R Z1442 u96 96),(R Z1442 u96 96)⟩⟩,⟨⟨Z333,Z2054,Z3949,Z333⟩,⟨(R u15 Z729 15),Z2435,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1192,(R (R (R u57 Z2935 57) u59 59) u61 61),Z1192,Z1192⟩,⟨Z1746,Z3641,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z443 65),Z2117,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z824 u79 79) u96 96),Z2598,(R (R Z824 u79 79) u96 96),(R (R Z824 u79 79) u96 96)⟩,⟨(R u18 Z1299 18),(R (R (R Z3120 u108 108) u123 123) u128 128),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R u98 Z1828 98),Z3735,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2386822 ok2386822)
