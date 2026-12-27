import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2521488 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16107462768) (lf 155655) (lf 155655)) (lf 1384489) (lf 14832738507) (lf 68727597867093)) (node (node (lf 10671480971) (lf 136353804124246) (lf 10671480971) (lf 10671480971)) (lf 3959857203) (lf 14832836821) (lf 3449251)) (node (lf 118207768879239) (lf 136902151184565) (lf 138003542139091) (lf 3162451)) (node (lf 157232243359758) (lf 175926223011896) (lf 1908965) (lf 136349106503696))) (node (node (node (lf 4764852231) (lf 136351119769646) (lf 4764852231) (lf 4764852231)) (lf 90068884478223274941366282) (lf 13557612686) (lf 16577650871)) (node (node (lf 3422724115) (lf 16108003440) (lf 3422724115) (lf 3422724115)) (lf 3825639445) (lf 135804116164759) (lf 3490077)) (node (lf 10330573011789929414664) (lf 1414163272302936090) (lf 68725718605901) (lf 3375457)) (node (lf 15101075615) (lf 1876169) (lf 16175145129) (lf 138548666662936))) (node (node (node (lf 1006739467) (lf 117660227125306) (lf 1006739467) (lf 1006739467)) (lf 1417357) (lf 132506252353741) (lf 16980599003)) (node (lf 1220629) (lf 1396146674501828630) (lf 66526963769429) (lf 3277107)) (node (lf 50029859659787) (lf 35738222026797) (lf 139103053766861) (lf 3424627)) (node (lf 1008911880117485712) (lf 5436416071) (lf 68726792478765) (lf 10940039198))) (node (node (node (lf 7453250302387237781643) (lf 131954281152576) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12953444521) (lf 981902380739747986) (lf 1139548161054703836)) (node (lf 47830433718279) (lf 66524816023607) (lf 136904298930377) (lf 3408193)) (node (lf 120407194820747) (lf 139100906021045) (lf 53332555800657) (lf 3391869)) (node (lf 1876137) (lf 1663051) (lf 7584194641) (lf 11678277678)))) (node (node (node (node (lf 1204359) (lf 16912769148) (lf 1204359) (lf 1204359)) (lf 7046766601) (lf 15906513101) (lf 139104933028021)) (node (node (lf 11745222791) (lf 14630600794) (lf 11745222791) (lf 11745222791)) (lf 102816619602099) (lf 16443416725) (lf 3244303)) (node (lf 118209782145171) (lf 136902151184537) (lf 120410684874907) (lf 3424599)) (node (lf 10671546511) (lf 12953559225) (lf 15637995687) (lf 95667712540696))) (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 837765199746654370) (lf 62128917192777) (lf 1693419988130267192)) (node (node (lf 5570453523) (lf 16913309820) (lf 5570453523) (lf 5570453523)) (lf 12148170901) (lf 1108004270019068054) (lf 3490079)) (node (lf 14563877015) (lf 103916399583387) (lf 53332555767837) (lf 3514795)) (node (lf 12953297041) (lf 1630279) (lf 136905372803241) (lf 102265050841116))) (node (node (node (lf 2885804043) (lf 15369453626) (lf 2885804043) (lf 2885804043)) (lf 3154468903) (lf 8855446076609772716176) (lf 2072701)) (node (lf 99516071190675) (lf 101717107957911) (lf 123709622509781) (lf 3506487)) (node (lf 87421711769747) (lf 68723570860085) (lf 123709890928797) (lf 3309941)) (node (lf 811043) (lf 7047094345) (lf 132507057627309) (lf 105563719991326))) (node (node (node (lf 918828891648401546) (lf 14630469699) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174817455) (lf 1744981) (lf 1139544861982818492)) (node (lf 47832446984211) (lf 66524816023593) (lf 9150593986187843240136) (lf 3547567)) (node (lf 8043492070650799079562) (lf 106115557138589) (lf 193520556769360) (lf 3383707)) (node (lf 1026919682631073954) (lf 14698520779) (lf 16175177937) (lf 12483584058)))) (node (node (node (node (lf 1335443) (lf 11677491246) (lf 1335443) (lf 1335443)) (lf 1515689) (lf 14027415751) (lf 1135043461982748852)) (node (node (lf 9731956873) (lf 15369764960) (lf 9731956873) (lf 9731956873)) (lf 837769598330101922) (lf 1540279456911474758) (lf 3326229)) (node (lf 118209782145159) (lf 9150449853405433594008) (lf 1126020867820175514) (lf 3293529)) (node (lf 10671595665) (lf 614467) (lf 135255501324454) (lf 10201096216))) (node (node (node (lf 11208417415) (lf 12214640694) (lf 11208417415) (lf 11208417415)) (lf 3020251149) (lf 16174948557) (lf 136905641238745)) (node (node (lf 14161191059) (lf 136355548954736) (lf 14161191059) (lf 14161191059)) (lf 12685058197) (lf 53332287348821) (lf 3309861)) (node (lf 7969822186296669536392) (lf 138001260044443) (lf 105181121517887267174711324) (lf 3342691)) (node (lf 15100747921) (lf 13490512007) (lf 7315742763) (lf 119857237147676))) (node (node (node (lf 5033517067) (lf 138550948364346) (lf 5033517067) (lf 5033517067)) (lf 11745452199) (lf 6107619411) (lf 1711436585662906428)) (node (lf 117108525703317) (lf 1107986675685277862) (lf 136904298930391) (lf 3326265)) (node (lf 102814874558611) (lf 68723839311925) (lf 139103053717661) (lf 3408249)) (node (lf 1859747) (lf 14564270279) (lf 1080994217999302828) (lf 123155906297886))) (node (node (node (lf 17043571204103) (lf 16643981379) (lf 17043571204103) (lf 17043571204103)) (lf 16174817425) (lf 5704933397) (lf 3187075)) (node (lf 47832446984199) (lf 101717107974297) (lf 9150593986187843141784) (lf 3260741)) (node (lf 10478164980977407000588) (lf 139100905971869) (lf 123709823844560) (lf 100065222246416)) (node (lf 11745435815) (lf 5436448843) (lf 203417436569682) (lf 14362632278)))) (node (node (node (node (lf 2617319431) (lf 11677769774) (lf 2617319431) (lf 2617319431)) (lf 1400875) (lf 13960298694) (lf 16712130775)) (node (node (lf 1712273) (lf 138553498501216) (lf 1712273) (lf 1712273)) (lf 4094074931) (lf 1540278906820018198) (lf 3522841)) (node (lf 7896026202252887867526) (lf 33539064422427) (lf 53332555817037) (lf 3490139)) (node (lf 12953313433) (lf 630857) (lf 1908841) (lf 15369175064))) (node (node (node (lf 40133852274697) (lf 136351656640566) (lf 40133852274697) (lf 40133852274697)) (lf 1417387) (lf 14027399313) (lf 1121531563521933496)) (node (lf 12013756563) (lf 1499191) (lf 53332287348761) (lf 3309867)) (node (lf 32437539397643) (lf 1126003273486385306) (lf 139103322218715) (lf 3285391)) (node (lf 1008893188419813520) (lf 14430036103) (lf 7181262891) (lf 131951865233436))) (node (node (node (lf 13624270987) (lf 123158187999296) (lf 13624270987) (lf 13624270987)) (lf 96218677297294) (lf 118211795902611) (lf 139105067180221)) (node (lf 1237015) (lf 1515577) (lf 136903762043033) (lf 3506491)) (node (lf 120409073885339) (lf 106115557187757) (lf 9298167940976811278492) (lf 3539321)) (node (lf 1417379) (lf 15638077641) (lf 876591) (lf 131951999451166))) (node (node (node (lf 9731956875) (lf 14362124374) (lf 9731956875) (lf 9731956875)) (lf 1080969475363504272) (lf 14564368595) (lf 3293443)) (node (lf 87421443301511) (lf 136902151184567) (lf 1558296054712647706) (lf 3211591)) (node (lf 14832607389) (lf 9298023808194401632412) (lf 827491) (lf 119856431841296)) (node (lf 12282355879) (lf 5436448781) (lf 2007157) (lf 1876131))))) (node (node (node (node (node (lf 548871) (lf 16643981347) (lf 548871) (lf 548871)) (lf 3825541159) (lf 15906480331) (lf 68727597867061)) (node (node (lf 11745222795) (lf 138552827412566) (lf 11745222795) (lf 11745222795)) (lf 3959873587) (lf 16443449557) (lf 3514795)) (node (lf 118209782161559) (lf 136901614280857) (lf 138003542139083) (lf 3342675)) (node (lf 157232243326990) (lf 21475369020) (lf 1941733) (lf 85772107743256))) (node (node (node (lf 2617434119) (lf 138550143057966) (lf 2617434119) (lf 2617434119)) (lf 102816082665643) (lf 1712209) (lf 2039929)) (node (node (lf 5570207763) (lf 16643981413) (lf 5570207763) (lf 5570207763)) (lf 7852204085) (lf 135804116066455) (lf 3359007)) (node (lf 10330573028832560988180) (lf 1414162721943142426) (lf 51133398229021) (lf 3408225)) (node (lf 10537345169) (lf 1745101) (lf 16712016073) (lf 86871887822876))) (node (node (node (lf 2885787659) (lf 119859250413626) (lf 2885787659) (lf 2885787659)) (lf 1941677) (lf 123709085556881) (lf 16980598971)) (node (lf 10182981059645284720658) (lf 1396146674501730326) (lf 66526963769417) (lf 3359031)) (node (lf 50031738740763) (lf 35738222026781) (lf 121510733389981) (lf 3506547)) (node (lf 319523) (lf 5973286983) (lf 68726792233005) (lf 95668115193886))) (node (node (node (lf 15944059559947) (lf 136352327729216) (lf 15944059559947) (lf 15944059559947)) (lf 11745435793) (lf 117661972979858) (lf 1139548161054703804)) (node (lf 47832447000599) (lf 66524279136297) (lf 123709622395033) (lf 3440961)) (node (lf 120409073901723) (lf 103916399599773) (lf 1585320401323098192) (lf 3416479)) (node (lf 1482925) (lf 58829979623499) (lf 7584161873) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 100067235512366) (lf 1335431) (lf 1335431)) (lf 1384615) (lf 15906611405) (lf 136905641074869)) (node (node (lf 11745353871) (lf 131956025983066) (lf 11745353871) (lf 11745353871)) (lf 100617462112403) (lf 9003002018649834406036) (lf 3178773)) (node (lf 100615985488007) (lf 136901614182553) (lf 1126020867820241098) (lf 3490135)) (node (lf 87421577519247) (lf 1581245) (lf 15235342503) (lf 100065759117336))) (node (node (node (lf 10134610055) (lf 117659958689846) (lf 10134610055) (lf 10134610055)) (lf 783720904639398026) (lf 53331750363153) (lf 1693419988130136120)) (node (node (lf 10134659219) (lf 16107044970) (lf 10134659219) (lf 10134659219)) (lf 16443154611) (lf 1108004270018969750) (lf 3522847)) (node (lf 14563877013) (lf 138001394393259) (lf 68725987057741) (lf 3539297)) (node (lf 15100780689) (lf 1468213065706651654) (lf 9150666052578913616040) (lf 105563585773596))) (node (node (node (lf 5033287691) (lf 12483117114) (lf 5033287691) (lf 5033287691)) (lf 3154468879) (lf 1728595) (lf 68727329235005)) (node (lf 99516339626131) (lf 101717107859607) (lf 136903762043093) (lf 3522871)) (node (lf 87421711769739) (lf 33539064438813) (lf 139103322218701) (lf 3342709)) (node (lf 1368227) (lf 5436416009) (lf 139104127393965) (lf 10603749406))) (node (node (node (lf 918828892453732493) (lf 15033172035) (lf 918828892453732493) (lf 918828892453732493)) (lf 16174669969) (lf 5973385299) (lf 2056439)) (node (lf 30238650327047) (lf 66524816023577) (lf 8265118743802991411352) (lf 3178821)) (node (lf 1286173) (lf 139101174472885) (lf 15101305049) (lf 83572547584016)) (node (lf 1368103) (lf 13758980235) (lf 16175145169) (lf 12885426211)))) (node (node (node (node (lf 89070240874630) (lf 117659421818926) (lf 89070240874630) (lf 89070240874630)) (lf 1908905) (lf 14027415695) (lf 1117027413064843444)) (node (node (lf 9731956873) (lf 15033253984) (lf 9731956873) (lf 9731956873)) (lf 819754100241744018) (lf 12617969311018801217558) (lf 3375385)) (node (lf 6715326495144419672198) (lf 9150449853405433495704) (lf 1126020317460381850) (lf 3359067)) (node (lf 12953313437) (lf 680003) (lf 127558517047462) (lf 117657945423896))) (node (node (node (lf 13355901063) (lf 15369420854) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 14027432081) (lf 136905641238713)) (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 16443220149) (lf 48934106603545) (lf 3326245)) (node (lf 1269787) (lf 846779546229620890) (lf 105181121531399715324264476) (lf 3178857)) (node (lf 15101075609) (lf 14430052551) (lf 59930565173323) (lf 123155772080156))) (node (node (node (lf 13624254603) (lf 12885450816) (lf 13624254603) (lf 13624254603)) (lf 11745452175) (lf 5839151123) (lf 1711436585126035516)) (node (lf 117110136316053) (lf 1107986675685277846) (lf 123709622509721) (lf 3359035)) (node (lf 120407060603027) (lf 68723839311917) (lf 139103053652125) (lf 3424633)) (node (lf 368681) (lf 15638012103) (lf 1135037413527748780) (lf 10604027934))) (node (node (node (lf 25840603766799) (lf 16912449603) (lf 25840603766799) (lf 25840603766799)) (lf 864786797510852752) (lf 7852499029) (lf 3195139)) (node (lf 87421443301523) (lf 136901614297269) (lf 9150593986187708924056) (lf 3293509)) (node (lf 10478164998020038606868) (lf 139100905906333) (lf 1859683) (lf 102264245534736)) (node (lf 100616656707719) (lf 6241755211) (lf 203417436569650) (lf 14630469667)))) (node (node (node (node (lf 4764803079) (lf 15369355310) (lf 4764803079) (lf 4764803079)) (lf 58827831877675) (lf 114362766901390) (lf 16712130743)) (node (node (lf 1204243) (lf 868453) (lf 1204243) (lf 1204243)) (lf 3557187605) (lf 119311441748119) (lf 3244315)) (node (lf 7896026205551489900678) (lf 32439015923739) (lf 68725987057755) (lf 3539291)) (node (lf 15100797081) (lf 11953940565911115726914) (lf 13282160193960214593576) (lf 10201415704))) (node (node (node (lf 756688309946753158) (lf 138550679928886) (lf 756688309946753158) (lf 756688309946753158)) (lf 12684992683) (lf 16175079633) (lf 1121531563521802424)) (node (lf 14161240211) (lf 31339772796967) (lf 66526426882121) (lf 3326251)) (node (lf 50031738724379) (lf 1126002723126591642) (lf 123709890977949) (lf 3309935)) (node (lf 1008911880251736216) (lf 1630343) (lf 1941613) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 12885729344) (lf 11476885643) (lf 11476885643)) (lf 12953444525) (lf 120410819158163) (lf 139104664527069)) (node (lf 17044108140563) (lf 66524279136309) (lf 136904298930389) (lf 3522875)) (node (lf 102815008776339) (lf 106115557187741) (lf 9298154428528259072156) (lf 3187075)) (node (lf 1482915) (lf 15638143177) (lf 201218144944174) (lf 136350046027806))) (node (node (node (lf 10671497359) (lf 15369683030) (lf 10671497359) (lf 10671497359)) (lf 1080969475229286544) (lf 14832804051) (lf 3326211)) (node (lf 100615985504407) (lf 136901614297257) (lf 1558296054712582170) (lf 3342663)) (node (lf 8117414155484147122316) (lf 9298023808193998979228) (lf 860261) (lf 123154966773776)) (node (lf 11745419399) (lf 7315628109) (lf 8389599349) (lf 868387))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16644333688) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 13758980237) (lf 112434676557187076642734132)) (node (node (lf 96217938911367) (lf 123159932829786) (lf 96217938911367) (lf 96217938911367)) (lf 3691405331) (lf 14564368533) (lf 3547567)) (node (lf 100615985488019) (lf 106115288604825) (lf 121510733373595) (lf 3359063)) (node (lf 1288046537603203086) (lf 21475369016) (lf 2007269) (lf 86871619387416))) (node (node (node (lf 4764917767) (lf 102266795671606) (lf 4764917767) (lf 4764917767)) (lf 96218878664843) (lf 62128917192781) (lf 66528305946681)) (node (node (lf 1812127763) (lf 16644874360) (lf 1812127763) (lf 1812127763)) (lf 12416622771) (lf 1108004270019068102) (lf 3408159)) (node (lf 10330573028832560988168) (lf 103916399648939) (lf 68725718605853) (lf 3440993)) (node (lf 12953297049) (lf 1876181) (lf 16712016041) (lf 95667980976156))) (node (node (node (lf 5033271307) (lf 123157785346106) (lf 5033271307) (lf 5033271307)) (lf 15906349229) (lf 132506252353737) (lf 16846119099)) (node (lf 10182981059645553156114) (lf 1396146124410372118) (lf 66526963769369) (lf 3408183)) (node (lf 50031738707987) (lf 68723839311931) (lf 139103053766813) (lf 3539315)) (node (lf 352291) (lf 7047028807) (lf 139104396091597) (lf 100066161770526))) (node (node (node (lf 42333143965709) (lf 138551351017536) (lf 42333143965709) (lf 42333143965709)) (lf 16174669993) (lf 119860996235410) (lf 1139548161054572732)) (node (lf 30238650327059) (lf 66524279136281) (lf 136904298930329) (lf 3506497)) (node (lf 120409073868947) (lf 139100906021037) (lf 193520556802136) (lf 3441021)) (node (lf 1876141) (lf 58829979607051) (lf 132507057856721) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 102266258800686) (lf 1204363) (lf 1204363)) (lf 12416524455) (lf 14832738445) (lf 139104664330421)) (node (node (lf 6420178585566483398790) (lf 136354072559706) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 102816485367955) (lf 1761367) (lf 3277077)) (node (lf 118208171532423) (lf 7084382990303170461848) (lf 990912328639266970) (lf 3539287)) (node (lf 87421510402190) (lf 1581241) (lf 16577519783) (lf 102264782405656))) (node (node (node (lf 11208351879) (lf 119858981978166) (lf 11208351879) (lf 11208351879)) (lf 837764100167843978) (lf 62128917192721) (lf 1693419987324829752)) (node (node (lf 10403094675) (lf 16643981418) (lf 10403094675) (lf 10403094675)) (lf 12685090997) (lf 1108003719927611542) (lf 3178789)) (node (lf 12416393353) (lf 138001394393243) (lf 53332555702301) (lf 3162467)) (node (lf 15101075613) (lf 14430052551) (lf 7315742819) (lf 10469531676))) (node (node (node (lf 2885902347) (lf 131953878499386) (lf 2885902347) (lf 2885902347)) (lf 3154436111) (lf 5839167571) (lf 1711436585663037532)) (node (lf 117108525670547) (lf 135802102669463) (lf 119311441764505) (lf 3211577)) (node (lf 102815008792731) (lf 68723570860077) (lf 123709890863261) (lf 3252619)) (node (lf 1400995) (lf 7047028745) (lf 1135039063399366860) (lf 117658348077086))) (node (node (node (lf 1171471) (lf 868419) (lf 1171471) (lf 1171471)) (lf 16174817453) (lf 6241820755) (lf 2048246)) (node (lf 47830836371463) (lf 94300641436780481642561560) (lf 9150593986187843240088) (lf 3195205)) (node (lf 51129237069845) (lf 139101174472877) (lf 15101305041) (lf 85771570872336)) (node (lf 10846892702916925472774) (lf 14698504331) (lf 132506990739664) (lf 12886237248)))) (node (node (node (node (lf 1105927) (lf 119858445107246) (lf 1105927) (lf 1105927)) (lf 15637881001) (lf 14027382927) (lf 1135041811574325428)) (node (node (lf 1187983) (lf 131956428636256) (lf 1187983) (lf 1187983)) (lf 837768498751226002) (lf 1540279456911474710) (lf 3424537)) (node (lf 7895918115861830975622) (lf 9150449853405299277976) (lf 1810525) (lf 3391835)) (node (lf 15100797085) (lf 811075) (lf 135255501095078) (lf 119856968712216))) (node (node (node (lf 13356032135) (lf 12214681654) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 15101206729) (lf 136904835801273)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 16443154581) (lf 53332287348809) (lf 3162407)) (node (lf 32437673631771) (lf 1126003273486450858) (lf 123709890978005) (lf 3211625)) (node (lf 15101075601) (lf 13490512007) (lf 7181459531) (lf 15369207836))) (node (node (node (lf 10403045515) (lf 117660629778496) (lf 10403045515) (lf 10403045515)) (lf 11745419407) (lf 102157552558725185994768402) (lf 139105067245805)) (node (lf 117110136348821) (lf 1107986675685179542) (lf 136903762043081) (lf 3391803)) (node (lf 102814874558603) (lf 68723839311901) (lf 8265136760400524181660) (lf 3449251)) (node (lf 10773348927599370633250) (lf 13490512009) (lf 925803) (lf 15369224222))) (node (node (node (lf 25840603750411) (lf 119861129461846) (lf 25840603750411) (lf 25840603750411)) (lf 1080959579624636560) (lf 6241820693) (lf 3227907)) (node (lf 100615582834835) (lf 106115288719529) (lf 1794139) (lf 3342661)) (node (lf 10478164998020038606860) (lf 7084401006900703232156) (lf 13060772240729089523746) (lf 105562780467216)) (node (lf 12282306727) (lf 5167996941) (lf 203417436438578) (lf 14631067738)))) (node (node (node (node (lf 1543626759) (lf 11677810734) (lf 1543626759) (lf 1543626759)) (lf 58827831894059) (lf 13960298638) (lf 2023639)) (node (node (lf 1543675923) (lf 1876074) (lf 1543675923) (lf 1543675923)) (lf 7852171315) (lf 119311441649815) (lf 3375389)) (node (lf 7896026205551422750854) (lf 1414163272303001642) (lf 53332555816989) (lf 3244381)) (node (lf 12953313425) (lf 1679561) (lf 16712081641) (lf 131951596797976))) (node (node (node (lf 900812294115631238) (lf 105565599039546) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 15101206673) (lf 1121531562716496056)) (node (lf 14161436819) (lf 31339772796951) (lf 48934106505241) (lf 3359023)) (node (lf 32437673615379) (lf 1548349) (lf 139103053766869) (lf 3359091)) (node (lf 1008911880251736208) (lf 14430036103) (lf 68727060930667) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 15369502784) (lf 13624369291) (lf 13624369291)) (lf 11745468561) (lf 120410953375891) (lf 139104664395965)) (node (lf 30238650343447) (lf 35737953558569) (lf 123709622493337) (lf 3350935)) (node (lf 120407194820755) (lf 139101174472891) (lf 9298167940976408625308) (lf 3219847)) (node (lf 1417385) (lf 15638012041) (lf 1974385) (lf 138549069316126))) (node (node (node (lf 11745239183) (lf 14362165334) (lf 11745239183) (lf 11745239183)) (lf 1466419) (lf 16443416787) (lf 3350935)) (node (lf 118208171548823) (lf 136901614297241) (lf 1558295504352788506) (lf 3162443)) (node (lf 1302559) (lf 1581121) (lf 958565) (lf 9664544784)) (node (lf 12282290311) (lf 7315496973) (lf 8121131093) (lf 1335402))))) (node (node (node (node (node (lf 1138823) (lf 16912449571) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 14832771277) (lf 139104933028053)) (node (node (lf 10671480967) (lf 15369715802) (lf 10671480967) (lf 10671480967)) (lf 92484965266054652776169490) (lf 16443482325) (lf 3383707)) (node (lf 118208171532435) (lf 136902151184553) (lf 138003407855819) (lf 3408215)) (node (lf 10671579287) (lf 12953559225) (lf 16577798343) (lf 10939990040))) (node (node (node (lf 4765048839) (lf 105565330604086) (lf 4765048839) (lf 4765048839)) (lf 102816082649227) (lf 53331750395921) (lf 1693419988130267224)) (node (node (lf 5570256915) (lf 16912449637) (lf 5570256915) (lf 5570256915)) (lf 12685058227) (lf 972895731106496662) (lf 3440927)) (node (lf 12416393367) (lf 138001394393267) (lf 68725987057749) (lf 3490145)) (node (lf 15100780697) (lf 125358554317000) (lf 136905372803273) (lf 100066027552796))) (node (node (node (lf 1812062219) (lf 12483076154) (lf 1812062219) (lf 1812062219)) (lf 1433647) (lf 123709085524113) (lf 138555311210682)) (node (lf 86321931657363) (lf 101717107957927) (lf 103972048106303450790821912) (lf 3424567)) (node (lf 85232590957988797898440714) (lf 33539064504349) (lf 139103322218709) (lf 3178869)) (node (lf 417827) (lf 5973352521) (lf 139104396091565) (lf 102265185058846))) (node (node (node (lf 112709673787531) (lf 14362001475) (lf 112709673787531) (lf 112709673787531)) (lf 12953444497) (lf 119861130453138) (lf 1139548160517701820)) (node (lf 47830836371475) (lf 66524816023605) (lf 136903761928345) (lf 3522881)) (node (lf 120409073868939) (lf 139100906021021) (lf 193520556802128) (lf 3539325)) (node (lf 1876149) (lf 12175328511995280900106) (lf 16175177961) (lf 12482723875)))) (node (node (node (node (lf 1335435) (lf 105564793733166) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 15906480269) (lf 1135043461982748884)) (node (node (lf 1187857) (lf 138553095848026) (lf 1187857) (lf 1187857)) (lf 102816619585683) (lf 48934106587159) (lf 3293461)) (node (lf 118209782210711) (lf 9150449853405433594024) (lf 1126020867820241050) (lf 3211609)) (node (lf 10671595673) (lf 581699) (lf 135255501324486) (lf 105563317338136))) (node (node (node (lf 13355835527) (lf 123157516910646) (lf 13355835527) (lf 13355835527)) (lf 4094009387) (lf 15101206733) (lf 136905775554745)) (node (node (lf 12013707411) (lf 16912449642) (lf 12013707411) (lf 12013707411)) (lf 16443187381) (lf 1777753) (lf 3195173)) (node (lf 14564139161) (lf 102816351084699) (lf 68725987057693) (lf 3309923)) (node (lf 12953264273) (lf 1646791) (lf 7315742795) (lf 117658213859356))) (node (node (node (lf 5033385995) (lf 136351925076026) (lf 5033385995) (lf 5033385995)) (lf 1360112928808026126) (lf 6107603027) (lf 1711436585663037500)) (node (lf 99516339658901) (lf 100617327796375) (lf 123709622509769) (lf 3309881)) (node (lf 120407194837147) (lf 68723570860061) (lf 139103322218653) (lf 3375481)) (node (lf 1466531) (lf 14027399367) (lf 1135039063399366828) (lf 119857371365406))) (node (node (node (lf 17043571204107) (lf 16107044931) (lf 17043571204107) (lf 17043571204107)) (lf 16174817449) (lf 7852433491) (lf 3162371)) (node (lf 47832447049751) (lf 106115288719541) (lf 9150562459341049888920) (lf 3227973)) (node (lf 51131384569877) (lf 139101174472861) (lf 15101272273) (lf 95667175669776)) (node (lf 100617059377319) (lf 119860459298954) (lf 7852417075) (lf 14362001443)))) (node (node (node (node (lf 1006706695) (lf 123156980039726) (lf 1006706695) (lf 1006706695)) (lf 15637749897) (lf 13624729743) (lf 2040055)) (node (node (lf 14026940557) (lf 136354475212896) (lf 14026940557) (lf 14026940557)) (lf 837769598262853778) (lf 1540279456911376406) (lf 3490073)) (node (lf 7896026205551489900690) (lf 1531963) (lf 53332555817045) (lf 3440987)) (node (lf 10671562897) (lf 598083) (lf 135255098441894) (lf 123155503644696))) (node (node (node (lf 13745036271623) (lf 131953610063926) (lf 13745036271623) (lf 13745036271623)) (lf 7315234829) (lf 16174948553) (lf 1121531563521933528)) (node (lf 14161207443) (lf 9002857885867424759956) (lf 66526963769431) (lf 3309863)) (node (lf 50029859676187) (lf 1126003273486450842) (lf 123709890977997) (lf 3309929)) (node (lf 864778000343957648) (lf 1761479) (lf 7181459499) (lf 10469851164))) (node (node (node (lf 11476787339) (lf 119859653066816) (lf 11476787339) (lf 11476787339)) (lf 96218744414351) (lf 120410953392339) (lf 139105067180253)) (node (lf 954862087519248530) (lf 1107986125593821334) (lf 119311441666201) (lf 3440955)) (node (lf 120407060603019) (lf 106115557187765) (lf 9298167940976811344028) (lf 3506553)) (node (lf 1384611) (lf 14564335817) (lf 925743) (lf 10604068894))) (node (node (node (lf 9961448974183116652550) (lf 123159664394326) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1080969475363537040) (lf 7852433429) (lf 3260675)) (node (lf 118207768879251) (lf 106115288719513) (lf 1558296054712647754) (lf 3162439)) (node (lf 14832345243) (lf 9298023808194401697948) (lf 15302680738) (lf 117657408552976)) (node (lf 100617059360903) (lf 6241787981) (lf 203416228479026) (lf 15033720928)))) (node (node (node (node (lf 2617368583) (lf 131953073193006) (lf 2617368583) (lf 2617368583)) (lf 58827831861259) (lf 13960265870) (lf 2023607)) (node (node (lf 1812111379) (lf 16107044965) (lf 1812111379) (lf 1812111379)) (lf 4094107701) (lf 118211661586583) (lf 3391773)) (node (lf 1253401) (lf 1414163272303001626) (lf 51133398294557) (lf 3318163)) (node (lf 15100797073) (lf 1745097) (lf 16175145161) (lf 136349643374616))) (node (node (node (lf 1138699) (lf 12482797626) (lf 1138699) (lf 1138699)) (lf 1548461) (lf 16174948497) (lf 1121530463204868280)) (node (lf 7748434236364146507923) (lf 1396146674501828646) (lf 66526426882073) (lf 3162419)) (node (lf 32437673615371) (lf 35738222026805) (lf 121510733455517) (lf 3391859)) (node (lf 1008911880251703440) (lf 1646665) (lf 68726792478797) (lf 10603487262))) (node (node (node (lf 13624500363) (lf 12885770304) (lf 13624500363) (lf 13624500363)) (lf 16174669997) (lf 119861130461395) (lf 139104127525053)) (node (lf 47830836387863) (lf 35737953558553) (lf 136903762026649) (lf 3375425)) (node (lf 102815008776331) (lf 103916399665309) (lf 1843297) (lf 3375485)) (node (lf 1482921) (lf 8560262142083443769480) (lf 7584194665) (lf 11677319203))) (node (node (node (lf 96217938911371) (lf 131955757547606) (lf 96217938911371) (lf 96217938911371)) (lf 3691421747) (lf 14295916693) (lf 3416479)) (node (lf 100615582834823) (lf 106115288703129) (lf 121510733439179) (lf 3342667)) (node (lf 157232243359766) (lf 175926223011896) (lf 1876195) (lf 131951059927056)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 8389566549) (lf 16107044899))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107245bc3d7074d 0x1a8a45cc421079e 0x22f636f88bb8ed2 0x1da436f48bf82fe) (w 0x230e45e83829183 0x22c444a84c50f39 0x231e0a1817e918b 0x232603e84330839)) (q (w 0xe14373c6850dcd 0xe1434186e49197 0x1d543a948cd8d52 0x18a4468c6e3119f) (w 0x135c1d348d3870a 0x1af63b486bc89af 0x1d4c46ac7550e49 0x18ac46cc56911af))) (q (q (w 0x237645d872091b7 0x1b4a46fc7690e9d 0x237c36146d38ed2 0x238616c82d291bf) (w 0x107a471c20f0b55 0xffc45b48e58056 0xe9a474c41f11cf 0xe9a219c4330872)) (q (w 0x1a14355443987d6 0x222c28e87b88d57 0x23b607788c691d7 0x107a477c3430f71) (w 0x10b42b448f18752 0x23d60a1818091e7 0x107a474c8e90841 0x1d6c35f48f7887a)))) (q (q (q (w 0x23e6087818c8d7f 0xdfa47dc2e1057d 0xf5c25548fd868a 0x3740c148ff879e) (w 0x240e36986de9203 0x215c42c853910c9 0x239e23c88e6920b 0xe6c38e874d0ddd)) (q (w 0x24260fc8590920f 0x203c413861b0b3a 0x19b2485c86310c2 0x22f40c1490d8c42) (w 0xbfc0f4490f8706 0x1d843b1872285ff 0xd9c32183369223 0x245630e866c9227))) (q (q (w 0x202a48bc7f10025 0x1a1c3af49198116 0x1c9e39487269237 0x247e2b3891d8dca) (w 0x1a8a363c6810d8d 0x23742b346a39236 0x1d843b186e09237 0x4a491c3831243)) (q (w 0x1c4a492c15302ae 0x249e39087138ed2 0x1b52494c6830db1 0x24ae35286d58ec6) (w 0x210a494c9290e31 0x4a492c7e9124a 0x5440aa87f58fea 0x1d7a492c92502b2))))) (q (q (q (q (w 0x247c1c1492d8e26 0x24be4048012923f 0x4a3f6c7ed0025 0x1fa400947f78fee) (w 0xe6c33e86f48fd3 0x10d41d349318d66 0x24d61db84189267 0xe9a499c5371265)) (q (w 0x199a49bc54b0a8e 0xc1417f49398486 0x15041f4851085ff 0x133426b43058c82) (w 0x24ee48e838289af 0x209a49ec0810fed 0x10bc1d3493f8586 0xe9c3fc80129283))) (q (q (w 0x250e3b486c28ff3 0x1b7a4a2c8d10c55 0x252616189479286 0x1b224a5c62105a5) (w 0x1aa4161894d8d06 0x160c2c28660929f 0x254e3aa870892a3 0x255e24b89558d4e)) (q (w 0x1d3c4acc7690e09 0x257636386a692b7 0x257e354894d0589 0x4a4b0c0b30239) (w 0xb8444047e58fca 0xb5a4b1c8551056 0x15041d3496583f2 0x25a614182c492cf)))) (q (q (q (w 0x20bc41584b71071 0x25b64ac872092d7 0x1aa24b7c7630ec1 0x136431d46838d06) (w 0x1c1646087048d53 0xb8444b48c18706 0x1aba4b8c82f10b2 0x1b360ea86cd0eba)) (q (w 0x1fc643d87f103d1 0xcd24b9c6eb0735 0x198a4bac1cd039e 0x25d417f85830b0a) (w 0x20240f442ff8c86 0x175c2cd48099152 0x75433e86b292eb 0x1ace04182588cfb))) (q (q (w 0x190c3364977844e 0x25ee05b850e92f3 0x25f61ac82390669 0xce24bfc35d066d) (w 0x1fb24c0c35d0c86 0x73c16b49838102 0x17142f649858396 0x262603f818c930f)) (q (w 0x56c009498b82be 0x22c0c6498d82be 0xc7c36a86c4931f 0xa0c18f4991858a) (w 0x2656320866c9327 0x1c1c4cbc7630e29 0x107a4cdc4f91333 0x114427c499d875a)))))) (q (q (q (q (q (w 0x26862ce887e933f 0x107c20c80590119 0x26964ab81829347 0x142a4d3c7c31026) (w 0x17543eb49a987da 0x7e412c49ab8fb2 0x10744d7c05f135b 0xd0c3de49b18106)) (q (w 0x89c12c49b3868a 0x19142288856936b 0x26e62ec884a936f 0xd5441149bb901a) (w 0xd5445749bd8f4a 0x23340c149bf8f6e 0x1f863f08012919b 0x261631089850025))) (q (q (w 0x221206bc2a901ad 0x12a24e0c7b3026e 0x271626689c388b2 0xcd24e3c2ab0529) (w 0x18e24e4c3570512 0x11224e5c5810b0a 0x107c21083d707fe 0x22ac2ec881e939b)) (q (w 0x175c2ea881c903f 0x12dc410481f903e 0x176444949cf9026 0x22124e9c81713a3) (w 0x27563d988990a4a 0x275e1cf83a30891 0x107a4ecc5fb0c55 0x87419049db8776)))) (q (q (q (w 0x77c18849dd869e 0x1d3c4ec43118626 0x277e20885ec8627 0xfba3a0c7550e81) (w 0x1da439e49e187fe 0x1da62fd86508e7b 0x1b8433fc67f0ec2 0x84413947618702)) (q (w 0x2796490838093c7 0x248432849e78ca2 0x1cfc3b186c493d3 0x27b63a7862c93d7) (w 0x1d4c32886810ec9 0x1d4e211841e8d03 0xcda4f7c5830ba5 0x19ac4f8c2a5055a))) (q (q (w 0x27d64b7875093e7 0xe044fbc903063d 0x8aa4fdc28313f3 0x263419b833b0476) (w 0x26363358081010e 0x1ab44fec75b0cdd 0x18a24ffc1d5000a 0x17f43154a018b32)) (q (w 0x2816262862a9407 0x1cfa503c5fb0fb5 0xa3c4c6473f8ec6 0x185c30e8880931b) (w 0x282e36f83829413 0x283645682e110bd 0x12503ca070fb9 0xb02337c6710cde))))) (q (q (q (q (w 0x107a338c6870d86 0x25ec0c64a0f8066 0x17d24bdc66b02ba 0x284e1418a118bf6) (w 0x18b250ac2830639 0x28661618a1791be 0x164a50dc2390459 0x286c12c49df93be)) (q (w 0x287e14182c0943b 0x1b7c343c6870d86 0x28861a283810d87 0x28740e581cd04b1) (w 0xb7c170879e943b 0x289648183209447 0x876427821d1041 0x289e40582e1101d))) (q (q (w 0xe9a514c1630a1d 0x1a1436d4a2b886e 0x1b6e1728a048d0b 0x1e5a502c6d30ebd) (w 0xae44b882e50332 0xb841c24a2d912e 0x7ac10c8258945f 0x28ce17087c89463)) (q (w 0x28d630d86191055 0x142c4b3c53d12cd 0x28e62418612946f 0x129a51dc9470581) (w 0x199251ec4d701ee 0x290628a8a3f8bf2 0x1982521c1650a1d 0x962522c6670566)))) (q (q (q (w 0x292650e8a4780b6 0x107a525c47d08c5 0x17a42e84a4d886e 0x29462dd85ec949f) (w 0x1c02529c4870ccd 0x1bf2380c6eb0eb6 0x14d449946fd8eb6 0x295621d85709267)) (q (w 0x295e043808b0fc1 0x194a52cc35d0cc9 0xb944314a5b8b7a 0x21c018818c94bb) (w 0xeb426483a694bf 0x12aa530c4ad0952 0x19a2531c4cf075a 0x14240c64a65855e))) (q (q (w 0x29a61db842094cf 0x1eaa535c537074d 0xd42564a6d869e 0x12041d34a6f8062) (w 0x29ce045841c94e3 0x260a53ac3ad0831 0x5740c64983810e 0x29e60f1827a94ef)) (q (w 0xe9a473c8e70955 0xdd253dc4c9099e 0xee42564a7d847e 0x2a0627083a694ff) (w 0xc52541c3d1074d 0x11ec1d34a8583ba 0x18f41578614950f 0x14d45354a898c6e))))))) (q (q (q (q (q (q (w 0x2a36322866c9517 0x9da547c4bf0c55 0x250213bc27903ba 0x22c2104279886a) (w 0x2a4621d84189283 0x1baa3c3c7870025 0x1bae1cd800513fa 0xe9a0ebc1d70025)) (q (w 0x24c40ea4445888a 0x27f624186609263 0x1eba549c47908c5 0x1e2254ac8750276) (w 0x159254bc80b05be 0xe8c2ac4a999276 0x14e433245578aae 0x202c03987708ab3))) (q (q (w 0xff411b89309537 0x194c17382e908ee 0xe040b981750ca2 0x8de36f869d0ebe) (w 0x143a1fec8dd0ac9 0x5fa34ec5130802 0xa2c169493181be 0x2a7e3b186a4953b)) (q (w 0x8de1aa8137046d 0x2a861ec83cf0b29 0x4d4498892b0641 0x2a9626884a89547) (w 0x2a9e160895d0305 0xe02554c3550701 0x102c2e94945928a 0x2aae0b183368ba7)))) (q (q (q (w 0x125c556c96d0ad1 0x1c5654f8714955f 0xe9a54fc6170c71 0xe12271c4e309ba) (w 0x136c5404ab185d6 0x111622084449503 0x2ace2f682430ba5 0x2ad615582b30669)) (q (w 0x60455bc8dd0ad1 0x2aee09a817e9573 0x24c406f84b912ad 0x2afe1db84ac957b) (w 0x962560c51b09f5 0xb44d14ac38416 0x15420e4ac5883e 0x249c2b24ac780ba))) (q (q (w 0x1ca43a14ac989f2 0x1bfa565c7190be2 0x141f3867b0dba 0x25364a6870a959b) (w 0x25741604acf8582 0x1592569c17f15a3 0x60a384c70911aa 0x2b5624a88d592aa)) (q (w 0x5fa55bcab702fd 0x2b5e077895792ae 0x2b660fa85a10b21 0x194a37ac6f50735) (w 0x1b40c14adb9242 0x2b7e211856695bb 0x1c2a570c0e3155d 0x1ba4365470b8e52))))) (q (q (q (q (w 0x2b8e0d8808c8d97 0x2b9625280330951 0x2b9e1d484230831 0x2ba620e802f0831) (w 0xc7a575c345101d 0x249c2b34aed869e 0x2bc619c880c95df 0x15c2579c0ef02fd)) (q (w 0x125257ac40b0812 0x2dc1694af792a6 0x1644106863c95f3 0x7d42c84afb8b4a) (w 0xe6a57fc5a515fb 0xeec2cb46ef8dde 0x163c47185969603 0x2c0e2ce863691c7))) (q (q (w 0x289c17281b30f11 0x50c27d4b059016 0x125c4b68562960f 0x12b408184f29613) (w 0x1bcc1cd4b0b894a 0x2c3646b86268de7 0xe6a587ca270701 0xe0c40747018e02)) (q (w 0x1c6639487189623 0xb02589c1670a25 0x2c3c4074b1581de 0x2c5e4688380961f) (w 0x202a58cc6611045 0x16643134b1b81de 0x2c7e1db84a4963b 0x35a590c59d0bd9)))) (q (q (q (w 0x73c14a40d7815e 0x7fe0e581fe852b 0x184a307c5850c1d 0x161430a46138b0a) (w 0x15de0e885768c2b 0x8a2149c1cf0525 0x7341164229839a 0x8ae0e6822a845b)) (q (w 0x184214bc1cf052d 0x73c14846118b0a 0x17462c185d08523 0x17322d5c5810b55) (w 0x160c2e745cd8b06 0x271e0e789c68b9f 0x28e252bc08114ad 0x73450d4a398b0a))) (q (q (w 0x2c0e30b8b029437 0x88255fc61d157d 0x15ec2cd41c5838a 0xf9e1c883e68443) (w 0xa1a2cdc57d0c09 0xe4c22a41c7838e 0x7b60e181ec850f 0x15d21d5c38f0755)) (q (w 0x15ec4ba44558392 0x181607b89c48aeb 0x15624bac583149d 0x186c57f45598c82) (w 0x293e30b8afa938b 0x2632566c3911599 0x12e4570498d8022 0x19e633c800495c3)))))) (q (q (q (q (q (w 0x1233dc67b0009 0x19d400246738ce6 0x1633b80048ceb 0x75233bc6ad03a9) (w 0x1ac40ea46ad8d5e 0x1abe376839a83ab 0x176a1cdc6f10735 0x1d8c34f45db8e76)) (q (w 0x1a563aa86948d3f 0x1a8234bc7290d2d 0x1ba434c46a18e52 0x1ac63ad872c8d33) (w 0x1ad2374c75b0ded 0x1d7433946b58eb6 0x1ab63ae86ac8ce7 0x19d2357c75d0d5d))) (q (q (w 0x1d3437746758e9a 0x1639c80048ddb 0x1a3a1cdc7390735 0x1c7c388468f8e3e) (w 0x19e638f86788ddf 0x1a42378c71f0de5 0x1b7435d46918dba 0x1b4636e86d08d77)) (q (w 0x4a33dc6dd0cf5 0x76c00941cb8396 0x7460e8801283b7 0x4a0e6c1cd0025) (w 0x76400941cf839e 0x1b763e0801283b3 0x4a379c8010025 0x1ff400946f7900a)))) (q (q (q (w 0x2e00581e88027 0x7a2007c00f03d1 0xe5422a40118022 0x15fc2bb41e98af2) (w 0x15de204897488ab 0x263217fc35d05fd 0xea420c47118116 0x1ca636a831e8e3f)) (q (w 0x2bb2396c24313dd 0x2c0e747398276 0x50c498473b801e 0x69c0ca87890f86) (w 0x1d561a183808e9b 0x8aa3adc05b0455 0x1d7619d83370476 0x6023b1c00d0176))) (q (q (w 0x256c24a47c18e2a 0x2c1407787fd8c56 0x1ca435248019016 0x201609b8af28e53) (w 0xfba4bac1810f85 0x107c20c898d80b2 0x1cb639685ec95db 0x2bee33282450ba1)) (q (w 0x60c07680e70cf5 0xd4e1a9867c95ff 0x2c8e085810503a1 0x1182592cadb0705) (w 0x15c1154b27816e 0x194c35181809653 0x2cae1f089348d47 0x2cb61c288d10c59))))) (q (q (q (q (w 0x1f82597c5ed0b32 0x2cc600780110016 0x24c2599c13309f9 0x6b43c487a5026e) (w 0x16745594b358366 0x2ce613e88e0966f 0x16742f685bb1649 0x1a9c25f8af6964b)) (q (w 0x2cee1ae866695ef 0x2cf608481110fc1 0x2cfe3e189310f11 0x13e25a0c3e90839) (w 0x266424a4b43925a 0x114425f80df09f2 0x1e2425f8800968b 0x20060d081b30f86))) (q (q (w 0x203c4de89e91551 0x204c58284511002 0x1e9428a861d0c3e 0x17ec29a88150a92) (w 0x208433685471046 0x1ff2400c81b074e 0x185c33647fd81c6 0x2cc2400c801168f)) (q (w 0x2d2640d8301060e 0x24c45a5c71509f1 0x6cc3e18789026e 0x2d0c3284b4d8342) (w 0x19325a1c34f0276 0x25bc27b85f10b66 0x1d3c3a887130e7a 0x1c4c27c45b38bf6)))) (q (q (q (w 0x203c3e18237026e 0x12ec3c481b30336 0x16642d98627097e 0x114440e843b0e5a) (w 0x1f7c40888191026 0x20542a487a50a2a 0x208c41085fb0a6a 0x207c40d83a70a8e)) (q (w 0x19ac23d8481163e 0x8de40d83a71002 0x121c11b8b03103d 0x8de40d83a70902) (w 0x12542d9c7050709 0x1f0c25f82eb01be 0x69c0ca880f0f12 0x11f43324801835a))) (q (q (w 0x2d461418ad2969f 0x14941aa89230ca1 0x5fc3e149238bf6 0x2bde06f8af696a7) (w 0x6843e18451166a 0x204a59ac1b30f12 0x2d5e59a8b558c3a 0x12fc5acc0e30929)) (q (w 0x20143e1819b0f12 0xe1436f88bb12b2 0x1e9430f880b160a 0x2d5c40784511002) (w 0x2006410866d16aa 0xdfa3fec2e50ff9 0x1a0431547058e0a 0x17ec29283550d03)))))))) (q (q (q (q (q (q (q (w 0x12fc06f8ad496ab 0x1f0c06f849496af 0x187c3364b5b92b2 0x2aa429289e896bb) (w 0x2d7e02c87e093d3 0x1082478c06d11e1 0x1f825b0c18100da 0x142c28780b300ba)) (q (w 0x2b9622b84a915ca 0x14245638ae90fc1 0xb042f7862a96c7 0x2c164058b0516cb) (w 0x2d9e11b8a55103d 0x233c5ae8b050929 0x24c435386c712a6 0x2c160d087c301be))) (q (q (w 0x22ec5b4c6df1561 0x295c4ed87e096d7 0x2dac49887c302ba 0x207c21d8b05101e) (w 0x143c3c4813300ba 0x11e426e88130a16 0x20545b384af0992 0x8dc40d83a71002)) (q (w 0x14945a142379042 0x2c1621d881e9003 0x2d0e0b0815d0fc1 0x1e943a7819516b5) (w 0x11442fd8b550c56 0x16e427e4b5585d6 0x1b7c36987130642 0x1e941a1813b0702)))) (q (q (q (w 0x20744068b6b0e9a 0xbac5aa88230c86 0x1d362288b35101e 0x16c4352896f0c9d) (w 0x37c09a8aa302fe 0x6843d287c3069e 0xd144a24aa3835a 0x2a8c40782eb16ab)) (q (w 0x207440688230bf6 0x1d3440a86450c82 0x132426e88130f12 0x206c1d38b67095e) (w 0x5fa11bc2371042 0x2bec330474d8266 0x2d9a57dc6071547 0x8dc40d83a709b6))) (q (q (w 0x4dc29284f8846f 0x17e42fd8b1896b7 0x2d9e15986129633 0x17b2565cacb09ed) (w 0x233c3138b6b8b32 0x199a5b6c4f70e2e 0x2db25b3c66116ce 0x2cc25b6c3e107fe)) (q (w 0x7ac2c84b319036 0x81c1104b6f8b32 0x15442a983a696e3 0x154e24089fc8aa3) (w 0x19324fec2eb0701 0x2dc23245bd8b7a 0x163a5b9c4ab094a 0xecc30e8b758b3e))))) (q (q (q (q (w 0x19342cc8a5096ef 0x40c0ff4a518c4e 0x2dee0f485f296f3 0x163a5bec4550b1d) (w 0xf3c2f64b7f8766 0x37c3e14b8187a6 0x2e0e0d281930f12 0x2dc43154b85901e)) (q (w 0x2bac0e34b718c4e 0xa6614c82bd1706 0x2bae357873516e1 0x14c25c3c1530fc1) (w 0xb4a298c6ed0e3a 0xaf440586ed8c3e 0xb6406c85f504fa 0x17c405482868e3b))) (q (q (w 0x1c7424a4b898be6 0x194448885648e3b 0xe0448e85649223 0x1c063808b88923b) (w 0x4c22dec5fb0b79 0x1adc0f640d781ae 0x165c1e985909713 0x2e361a18a989717)) (q (w 0x12aa5c7c4230bd9 0xa4a5c8c61d077a 0xcec19c8b93854e 0x246e48d817e972b) (w 0x1f825cbc1550671 0x118a5ccc10101ee 0x1cb25cdc5110176 0x37c24b4b9d87b6)))) (q (q (q (w 0x2e8605e8762973f 0x2e8e1cf83cf16e5 0x18741d9c3b316e5 0x167c3964ba5873e) (w 0x112c2fa4ba7873a 0x25bc4678a509753 0x150c29f83a694a3 0xb642fc8a9e9757)) (q (w 0x1b9c4b783810ca2 0x108c2b3872b0e46 0x7fa592c59d164a 0x2eb62c8858f006a) (w 0xb5c16a82a50529 0x135426583a6975f 0x2ece2d1858e9763 0x2dfe30b85a316fd))) (q (q (w 0xe9a5c8c1111721 0x1852273c4e709be 0xbf454f82d30556 0x37c07787891016) (w 0x2a225dac61701b2 0x167430b8b03090e 0x120420388b6976f 0x2a262d18a88916f)) (q (w 0x203a5cdcb9b0a15 0x54c2874bb991fa 0x2ef61a283829777 0x2efe30482f30c71) (w 0x18245e0c3610cc9 0xce405c82929787 0x37c5574bc5866a 0x2a2630b8a88978f)))))) (q (q (q (q (q (w 0x18525e4c28f05ad 0xe8c11b4bcb8566 0xdcc5984bcd873e 0x43c5a94bcf86e2) (w 0xbcc5984b5381b2 0x2f4e5e7866897a3 0x2c925eaca4f1759 0xf5c5d34bd7868a)) (q (w 0x2f6e06e817e97b3 0x2f7620584030a15 0x18ea5efc407074d 0x171c3314be185fa) (w 0x1c7e1f0871e97c7 0x4ec3e181910f49 0x1c7c27b4be58286 0x1c7e4ac87130922))) (q (q (w 0x163a5f3c59d103d 0x1c242484be9876e 0x1f0a5f6c45117d7 0x14341d18b43176a) (w 0x17b4559872d0806 0x137c59f4bef9036 0x14341d381331686 0x2fbc45b84310822)) (q (w 0x256424884970896 0x159439587210d56 0xea45ec84af1036 0x204c5f688150776) (w 0x207c2c78be90752 0x12bc40b8be708aa 0x261c40f4b3f8c2e 0x261c218881e930f)))) (q (q (q (w 0x2cfc40d8bb117ce 0x1c7c3908564930f 0x2df25f8c4af17db 0x1c844ac84910752) (w 0x2f9c5f884230ac6 0x205c4c3881308a2 0x295c4ba4987895e 0xfa45cd4bf180da)) (q (w 0x261c4ca881497e7 0xeaa4c3c617167e 0x19ec56686fb0732 0x13e4012804f014a) (w 0x13e24a849109ee 0x144c0998b4312e9 0xea403684910896 0xe6620c841d15d2))) (q (q (w 0x12aa4bac60b0c75 0x2fa2472c3b911ca 0xe9a59fc45517ce 0x181c1d34bf588fa) (w 0x1e2425c8bea97ef 0x163c5ea83a905fa 0x114422a8be70c7a 0x261c40b8b3f1026)) (q (w 0x2d6625c8b5897d7 0x18f45ea824317a1 0x293c40f8be70bda 0x18f417e8bd497a3) (w 0x2bee57d83a697f3 0x20325fdc3a317e5 0xbe4322880f17ae 0x2f9c31e8bd50cda))))) (q (q (q (q (w 0x11544ca8823103e 0x2fac40a8987102e 0x23945af841e930f 0xcda5afc3b7126a) (w 0x4cc5f84bd5816a 0x261e30b898697d7 0x125424880250755 0x2d7c05b84aa97fb)) (q (w 0x19325afcb1f076e 0x2ffe2fd86270bbe 0x1c92027c451009d 0x1594528c72314a2) (w 0xece1cf83b29803 0x2ffa02bc0570839 0x1c8c392896f119e 0x2e643c44bff8ac6))) (q (q (w 0x2e6625784c50956 0x18b25b1c0bb16c5 0x1c5c46788e191c2 0x2c2c22580bd09ee) (w 0x1f840ff83a3167a 0xf6c02c802d07de 0x24d420f8b2b095e 0x16644c3882116be)) (q (w 0x2fa41db8597041e 0x238a38bc81508aa 0xf644c383b70bd6 0x206c22a8be90e2e) (w 0x1e240038b788e2f 0x12bc2628b990956 0x115c0848abe9657 0xb41d387e103fe)))) (q (q (q (w 0x107c1ed83e907da 0xedc40d8b5f126a 0x19042a94b3d841e 0x17ec58f882316f3) (w 0x233c1d3862708ae 0x238c39285e50862 0x2cf421183d90ac6 0x16641078b2b0e2e)) (q (w 0x206c1db8be90b2e 0x11544c38821102e 0x20542288bec8e2f 0x9f447081fe9733) (w 0x17dc1078599005a 0x16d42cb858f0842 0x13dc1d480d907c2 0x1cf44678491092a))) (q (q (w 0x1c8439289590e26 0x11445cc84230ac6 0x3002470c81d102a 0x19b432088230bf6) (w 0x115440988e1103e 0x114c14c8b089733 0x17cc3d283a90d7e 0xd242c786770be2)) (q (w 0x81c2e085ad069e 0x1934328862b0b32 0x203441185fb0c4e 0x1f7c40c86450c82) (w 0x2c644b38822840f 0x16642f286270bf6 0x81c33642999036 0x1c9439e896f119e))))))) (q (q (q (q (q (q (w 0x108c2b187210e46 0x204c4e788e11732 0x261c41088170e2e 0x1592103c81d08aa) (w 0xdac598456391ae 0xe7c2aa45c186da 0x1c5e30e82068d7f 0x178c32689f50c4d)) (q (w 0x235e2fd8bff0bc2 0x2d64470c5ef0581 0x1cac36580e305ca 0x60a58cc72112b2) (w 0xf145844b9981de 0x17cc575880b057a 0x16b42df84690c3e 0x1934313862b074e))) (q (q (w 0x233c2118431086e 0x1c94528873d12de 0x206440d87210e46 0x15942fd85dd1022) (w 0x204c40f881d1046 0x4d40998af08b7f 0x1e943e180ef02fe 0x8ac2e081a50332)) (q (w 0x17b41f685c704de 0x6643e14a518732 0x143c0998af315e3 0x206c528843712ce) (w 0x114440a8bed8cd6 0x289c3c4871d0896 0x189c31586db0b32 0x1cf44ac872b0d56)))) (q (q (q (w 0x187c4058725119e 0xf143164bff8e42 0x17dc33782bd12e6 0x3a42da83e307ca) (w 0x124424a84f7004a 0x1704332402588a2 0x206c2cf85a112ce 0x3bc57840e98cd6)) (q (w 0x3a45f6844b092a 0x3a630f880b144e 0xaf61c28a51101d 0x112c2e0c5b70bed) (w 0x20341418bed063a 0xcf41c0880f06ba 0xaf421b89670cca 0x206c074862d0b32))) (q (q (w 0x207430f880b0cd6 0x2c643c48025102a 0x202c5ff85f90bfa 0x1c4c39e88cf0c3e) (w 0x1b9c355868512b2 0x206439587210e4a 0x207c40e87df1022 0x81c41085bf0aca)) (q (w 0x261c38b89cf1026 0xb40ff4025902e 0x81e2008a7081d3 0x24d415ec4030bd9) (w 0x1f0a2dfc4310b3a 0x10c4515471791ea 0x10dc2d3872c930f 0x10dc53a4a2b874e))))) (q (q (q (q (w 0x29c6465872a94a3 0xedc49a898d083d 0xe741d184e8931b 0xb6417b8bb894eb) (w 0x2c661d68aec95e3 0x2a1a15ec2bd0e59 0xea424b4a878802 0xcf41ae8b0e9773)) (q (w 0x2564389804e961f 0x13e2027c5650e42 0x1b040e347c18f82 0x1b0613e85f6838f) (w 0x15a256ec6ab15b9 0x16745f44bed896e 0x301620b850c9807 0x19ac59f4c07895a))) (q (q (w 0x189c21188d8967f 0x165c2cc8b3d11b3 0x20842fd83b717d2 0x146c40a8455167e) (w 0x19ac40b80251046 0x165c2d08b2a9813 0x2cae41083b717d2 0x19ac4098c09167e)) (q (w 0x2cfe40b8455103e 0x108c0368b410e59 0x2d062468aaf134e 0x2ed43c484df17f1) (w 0x163c1d48b4101be 0x137e22a817d17ce 0x1b45dac3a90ea5 0x1c9c0c184970ad2)))) (q (q (q (w 0x1d3c3ab86ab12b2 0xf145a04c098eb2 0x302457586270b32 0x17740be88111032) (w 0x165c0d18ac49683 0x2bc416a4c098cd6 0x15a42118c090b12 0x1d643ab86e70e4e)) (q (w 0x14bc3d285990c4e 0x2054322880d0cd6 0x205c01288230a36 0xd145c24af19042) (w 0x9f42f985ad0c9e 0x233c31582d905a6 0x1c8c392873d12de 0x2e1606c85fb0e42))) (q (q (w 0x33c09880930079 0x172420e8b3105e2 0x1cb42f68a7507d2 0x7d45c285690846) (w 0x163c2c883af0776 0x37c405878915e2 0x17ec5a080d901de 0x14ac29384df1042)) (q (w 0x19ac0be852f0f4a 0x207c40e8645101a 0x9428d881508aa 0x2cfc2468823102e) (w 0x33e5f38bf88127 0x12bc4e784b90f12 0x115459f848d0126 0x2362049c8170cd6)))))) (q (q (q (q (q (w 0x16644108b3d0bf6 0xedc5f48c030b2e 0x9428d88150c3a 0x137e4098823102e) (w 0x236630e8c031655 0x137e40b881309be 0x15a431383c915d5 0x143a578c7210e9e)) (q (w 0xeec22589a9170e 0x18ac2cc858f0e3a 0x116c2874b2b8c4e 0xe9c0c087e10266) (w 0x165c2cf806d005a 0x2cfe40d858f083e 0x12443f0844b1775 0xfa459f83a90776))) (q (q (w 0x15a4211839907da 0x145459587570e4e 0x146c40a852f0f4a 0x2bc439e89591176) (w 0x149c29585dd0bf6 0x20644088817004a 0x187c58d8b408733 0x2d1c41085fb0732)) (q (w 0x146c40a852b0a4e 0x115426f8817004a 0xe66049881f1046 0x185c2ce8b5d1759) (w 0xe6425789cf149e 0x207c22a84df091a 0x301a049c8170126 0xe6652b810708ba)))) (q (q (q (w 0x203c4058a971441 0x64c0c780d9021e 0x19ac0a78399031a 0x2fba1ccc645101a) (w 0x364225818d082a 0xea42ce84970922 0x66413944df8776 0xe8c2e4820b09d6)) (q (w 0x108c5e8872d0bda 0x137c4a987250ad2 0x16742c78591075e 0x64440f84550cd6) (w 0x1f0c1cc8813029e 0x145429787a50126 0x208c012851b102a 0x105c0c644df902e))) (q (q (w 0x2a5e22580d90a1a 0xf1438e858f092e 0x189c575862b0b32 0x122a38ec8111032) (w 0x63c14584f10c22 0xe9c08280cd017e 0x141c1f48a5703fe 0x106420f85a1005a)) (q (w 0x53c40d858f0b2e 0x2bae5d384550cd6 0xea424b8a970921 0x1c9c2b4842315d6) (w 0x256439e871d0eae 0x137c41085fb15e2 0x115433588111032 0x204c0a7881f0bba))))) (q (q (q (q (w 0x1e9404987c30732 0x14ac40a85150a5e 0x208c012851b0a4e 0x63c3c444df902e) (w 0xe6440984df0972 0x205404987c30a2a 0x208c29787a50a36 0x26721ccc817004a)) (q (w 0x11741d38a57086e 0x143c40d881f08ae 0x53c1cc851107d2 0x14bc3d280930f86) (w 0x208c28d88150a2a 0x203226fc817004a 0x1e243b182eb16aa 0x64c0c78a57101e))) (q (q (w 0x17d406c827d031a 0x2bc44ac873d092a 0x20645a388210bf6 0x204c40f85dd1022) (w 0xe64287844b09be 0x1f0c40a8515029e 0x14ac29787a50126 0x208c012851b0a4e)) (q (w 0x2d1c4e74093902e 0x205c1cc84df0126 0x53e0fe8b008127 0x1c5a1ccc3bb0b29) (w 0x119226fc07b00da 0x1c7655f871788f2 0x107c02c87e10056 0xedc30e893516be)))) (q (q (q (w 0x12ac05b8b1e8ec7 0x2c2a4cec3b70c3a 0xe8c0bd81ff0162 0x26343b18405005a) (w 0x165c1078935083e 0xedc30e84550b1e 0x11f42418b1e931b 0x10c42f283a70cd2)) (q (w 0x2ddc1078bcf131a 0x11542cb858f1806 0x24c28a881b103e 0x9440a851d0f4a) (w 0x204c1db861d102e 0x2ec0598abe931b 0x108402e89e0952f 0x15a439586ab17e2))) (q (q (w 0x4cc54b87630846 0x204c40b83b7131a 0x7fc165863a8ec7 0x11f4471820f0062) (w 0x163c46c8b730956 0xedc58f8ba50b2e 0x1154257881b0c3a 0x1d8e40b88130ec6)) (q (w 0x23662c783db11c5 0x2ff24c6cb0d0ad1 0x2c42575c9730dd2 0x1d0a1b7c33d06de) (w 0x2efc0ff4b0b8e16 0x17b410582431662 0x254c39285690846 0x16441d483bb0922))))))))) (q (q (q (q (q (q (q (q (w 0x2c3630b859d0b1e 0x16842e285f917a5 0xf142c78aed0c4e 0x233c2488aeb0752) (w 0x2064390872512b2 0x2ccc0bd4b119022 0x184c57882b50e26 0x10145e786690bf2)) (q (w 0x16841d185c507c2 0x20642c78aed0832 0x177422a88151022 0x137c20e42b59042) (w 0x137e5f284fd07c2 0x17b433485a1179d 0x1a4066817a9637 0x1f0c52b80810292))) (q (q (w 0x482066c06d11ea 0x3443c480e1006e 0x5ec0a2867b0182 0x17402984fd007e) (w 0x33420e83e107de 0x171c2e28659074e 0x1dbc21586f51636 0x265c57885f909be)) (q (w 0x1c1c4ac86ab0d32 0xea41d784910e1a 0x20345888569056a 0x206440d866b0c86) (w 0x1e9428a87df1022 0x2c3441085dd0a3a 0x9428c8517103e 0x1d8c40a845108aa)))) (q (q (q (w 0x2d9a01bc8170126 0x1992060c3a30b8a 0x1b9c57885f906de 0xea4248870d12b2) (w 0x206401b80c115da 0x14743d285151022 0x207c58688210bba 0x115401285190a2e)) (q (w 0x24c3b1881508a2 0x17945e94037902e 0x187c2cb858f03ea 0x189c2fc8b83144e) (w 0x2bac1d483c50c5a 0x256446784950922 0x108c2b487210e4a 0x2c3441088111032))) (q (q (w 0x24c28a881f006e 0x14743d285170a32 0x1d8c2288817004a 0x18f201bc455102a) (w 0x33630b85a50616 0x1e2430b8455019d 0xdc25789cf0972 0xde40b8763091a)) (q (w 0x29bc0998b5303fd 0x33e30e850f157e 0xfa41828beb0841 0x33c22b845d074e) (w 0x33e1db86411036 0xc143f080550841 0x12ac1d3803107d2 0x15a42578ae5133a))))) (q (q (q (q (w 0xf6406788bb0e42 0x165c59e820f0846 0x18741db845517d2 0x9428a88171036) (w 0x33e04980370c82 0x24a068c3af1765 0x1f0a070c037132a 0x4cc5f8818102ba)) (q (w 0xc7c406412180da 0x17bc332833d161e 0x17541fb8af10bf2 0x1b5436f87210ad2) (w 0x204440c86a51176 0x204c226881d102e 0x112c2878133019e 0xdc32080250a2a))) (q (q (w 0x185c410861f0126 0x28fc5ff414581c2 0x1a1418f881f067a 0xa0c21185690e56) (w 0x58c1dd880d083e 0x2bcc09087c31686 0x187c410880b028a 0x204c40b80e10c2e)) (q (w 0x112c2878133019e 0xdc32080250a2a 0x14a457541458126 0xe9c3d283bf0a5a) (w 0x1f0c52b845b031e 0x2d6428780ef0f12 0x22ec4ac8121092a 0x145440888191036)))) (q (q (q (w 0xdbe10581fe856b 0x116c1d3859f0b26 0x2e643e18a57010e 0x1b440d81210a1e) (w 0x202c20c83e9083e 0xa0c2e0831c8243 0x202c19e8b0f101a 0x17e43998b7089bf)) (q (w 0xf041d586650dd2 0x125424884df01e2 0x1a9c36a873f12a6 0x1d3c2b481210d4a) (w 0x177415a86df0e42 0x187c410880b103e 0x10641f480e10c2e 0x9428a8817083e))) (q (q (w 0x204c04980370c82 0x51440e8455019e 0x19945ae84de81c3 0xe9c2348af10bf2) (w 0xfdc58688210182 0x1c942b4881f0baa 0x256437386850e7e 0x1244386870712a6)) (q (w 0x206c07083a9075e 0x145440b88111032 0x24c01b8641004a 0x207422a80cf1026) (w 0x137c51f40e1828a 0xa642c7861f17fe 0xea458684371042 0x1cf44678491103e)))))) (q (q (q (q (q (w 0x1c94373868512b2 0x108c2b4872b0e42 0x9428a881701c2 0x204c04980370c82) (w 0x51440e8455019e 0x38630b8994804b 0x205c0678025139e 0xe9a012c0370126)) (q (w 0xe8c2e840378812 0x33e20189348127 0xfa41828b630a15 0x51622884948243) (w 0x13da14cc4510921 0x6ac01242b588a2 0x17062fd894489bf 0x107c1e883b709dd))) (q (q (w 0x206c0128bcd04f2 0x1dbe5f385ec8ec7 0x8dc2018763103e 0x9e420e841f07a2) (w 0x1d8e40d8025179a 0x1f7e06f845115a9 0xbac40f80cf165d 0x204c2688a7b1042)) (q (w 0x945e682790fbe 0x1d8c03684af1036 0x269a067c789102a 0x204c20c80df0752) (w 0x206c54084d107d2 0x1d62406c7c3095e 0x206631588179196 0x2084175881d8bf6)))) (q (q (q (w 0x6542b884af101a 0x69c3c481ad101e 0x1b440d8bcd04f2 0x203c3e180cf0ec6) (w 0x15c40d68195034e 0x206c0128bcd04f2 0x266424c40cf9046 0x269e228876389ee)) (q (w 0xea41d6881301be 0x9e420e841f07c2 0x9411b881b179a 0x119425349cf8f12) (w 0xeb44d180090056 0x2d5c5448820894f 0x9e4253881308a2 0x205440d8025179a))) (q (q (w 0x1e244e7806d0f86 0x15ac0ca81a70f86 0x153429d8237102a 0x137c01280cf0a2a) (w 0xe7422a88e2819f 0x129e40d861d076e 0x2545628189157d 0x2db430e85970896)) (q (w 0x107c20c840308aa 0x20842fd84a7076e 0x2f3413c84d114f6 0x2054292881b004a) (w 0x12bc06787a51046 0x1b7c4de8382894f 0x11445a6871f101e 0x9e425784a71026))))) (q (q (q (q (w 0x149440d8025179a 0x33c3d28823102a 0x156c2008934894f 0x9e42538571019e) (w 0x137e012881b179a 0x207c5db89231041 0x204c2288b4d101e 0x1494253857109be)) (q (w 0x945e68279102a 0x208c06787a51036 0x129e1f48934819f 0x945e6827914f6) (w 0x2e7411b44df9036 0x156e40d8bcd04f2 0x25410581a104e5 0x17b42c8880d0b92))) (q (q (w 0x1b4272859d0f12 0x14322e4c3e9083a 0x34563871f88c6 0x13bc0cd81b1011a) (w 0x107422a866b0b92 0x14dc1f48ae91736 0x137c40f855b073a 0x206c0128bcd04f2)) (q (w 0x2e9c40f44df819e 0x137c2b88537046e 0x945e68279019e 0x37c0c140cf9036) (w 0x156e29b8b9a89bf 0x1dba2e4c3d115d9 0x2f3413c8a810b8a 0x1dbe01280cf1036)))) (q (q (q (w 0x68440782eb165d 0x107c2cb8095158a 0x12bc26983b70f12 0x1e9640d8bcd04f2) (w 0x78c11f86130cd1 0x13bc59a81b104e6 0x19ac10987a51026 0x171406084550bda)) (q (w 0x2f3413c8237126e 0x208401280cf1036 0xe742e447a58ede 0x9e440f87a50b93) (w 0x205440d8025179a 0xece30c83b28f4b 0x24dc2a583af15d9 0x2f3413c87a50ae2))) (q (q (w 0x1e9601280cf1036 0xf6c22a8ac50b25 0x8dc1e8841f012a 0x14e42b886410242) (w 0x2f3413c80cf0f4a 0x164a406c0251036 0x20340d082730416 0xf6c1e8841f012a)) (q (w 0x4845b382370b8e 0x15c422a881f0ede 0x33c3d286410a72 0x9440d8bcd04f2) (w 0x33e304863a804b 0x17b2090c0dd154d 0x165a11bc3a70816 0xa0c4c8476f958a))))))) (q (q (q (q (q (q (w 0x20362ce858e8f4b 0x18f240dc0bd08c5 0x14e452a4821860e 0x264631885ec9047) (w 0x1c8a4dec2430cc5 0x18524e7c5650cfe 0x19b2513c6390906 0x14bc4884a3f8c36)) (q (w 0x295e09d84f89223 0x72a537c61b0c79 0x15a2544c031016e 0xd0c49d4ae594e2) (w 0x2bae0a487e49277 0x2a62578c4d30955 0x2b22586c3550a5e 0xbac41c4b0f88a2))) (q (q (w 0x131407e878a9623 0x2c6e2af883912d6 0x23a2595c3551075 0x29fc1dc84ab08f2) (w 0x2bae0a58aea94ff 0x20e256dcadb1779 0xbac48e4b338bf6 0x4fc33d4b35898a)) (q (w 0xa8c3284b3d827a 0x2ef2151c3510702 0xe9a59fc345144a 0x15c42a4c54d0a92) (w 0xce4153833a9683 0x209449d85689687 0x1f940a981650f4e 0x185c30e81fb12d6)))) (q (q (q (w 0x108c41783ed04b2 0x11444924b4d883e 0x1e9c41285f50672 0xd545de85fb04fa) (w 0x154c241883b056e 0xcf433580d30262 0x4400787e481a7 0x2e343d34b539066)) (q (w 0xce428a8bab104a 0x11444168b4d0a1e 0x34c06c84950896 0x10dc3c583a7007a) (w 0xbac19e84210862 0x1cf41c2838305b2 0x1cac39086e712b2 0x20cc21185e90ad2))) (q (q (w 0x9ac30e882b0cd6 0x2d4c4178269104e 0x34e12c820b04be 0x152c595cb2b0f4d) (w 0x17ec2f84b4d8a9a 0x115412a859296ab 0x20d42ec880b11d2 0xf441ed839f1066)) (q (w 0x20dc2ea883496bf 0xb412a836e96c7 0x107c22a859306df 0x2e0e1b7859696db) (w 0x2d4a5c2c455083e 0x171c33281bd06d6 0x189c2fd883b0aa6 0x54c0c086a7119e))))) (q (q (q (q (w 0x11e4576850f0266 0x13a453a84810906 0x12bc5c2866b0c3a 0x1f9448c87c500da) (w 0x20e42cc841900b2 0x20dc5b685a10b3a 0x22403e8b5f0baa 0x20d42ec880b083e)) (q (w 0x1e9c49188268b43 0x6cc5c2c83b105a 0x13bc06083e9034e 0x20dc5af8833074e) (w 0x2e1e2b588390baa 0x143c0a98269036d 0xe8c26e847915da 0x19ac30e856b170e))) (q (q (w 0x2243f2807d1232 0x106402c85d91016 0x20dc5b6859d083e 0x2e0c2d088350baa) (w 0x300226ec41f08aa 0x2b222d0c5fb0a36 0x168441d4b6d8a3a 0x2e0e0058b528b43)) (q (w 0x107a5c3c06d083d 0x2b3427e4b9d86de 0x175c4054bb388a2 0xdc41b581bc9777) (w 0x164c0f881fb16a6 0x19942f285c708aa 0x176440588b70aa6 0x2d7c21883a70906)))) (q (q (q (w 0x10ec21f817d1066 0x20d42ea883709ba 0x11542f5858e8aa7 0x175441b85530cd6) (w 0x189a2a9c4dd106a 0x16642ce88390bf6 0x175441b84550b1e 0x16e41914bcd906a)) (q (w 0x154c5e6883a8b73 0x108c2b48725119e 0x175441b843b105e 0x2f3e257883509ba) (w 0x114432685ad0be1 0x187441c882b0bf6 0x20ec28d8bcf0c2e 0x1c8c39e896f0aa6))) (q (q (w 0x108c25785690e42 0x175441b843b105e 0x27f22a9c83509ba 0x5ec41c86e7067a) (w 0x7045d888270e56 0x46413485690f16 0x174029818d0252 0x25041f78007001a)) (q (w 0x13d42a987c51232 0x202c45b8423095e 0x10ec417843f0bb2 0x20dc21883a7090a) (w 0x2d7c26e88350baa 0x3cc0c645539066 0x185c5be49fd82ba 0x17945bc4b7d8b3a)))))) (q (q (q (q (q (w 0x11545e6858f1076 0x12bc2b48725119e 0x20b4211843b105e 0x2d7c21883a70aa6) (w 0x137441a85d5106e 0x94406945e59066 0x104c2f5859303f6 0x1794335850b08aa)) (q (w 0x10ec2ec880b095e 0x154c4168b7d1072 0x2d7c21883a708f2 0x22dc41a85d5106e) (w 0x1082069c83309ba 0x2e3441344138106 0x209441d82690a5e 0x55c0b386410f4e))) (q (q (w 0xe9c23c850d1352 0x12bc21d8431105e 0x20c20e88b716be 0xa6226ecb631066) (w 0x1796390855392b2 0x20ac21183a90ad2 0x20b406984af076e 0x26a65b1843b105e)) (q (w 0x137626e8083083a 0x19925bcc70b0531 0x16343364b8d854e 0x17c0698259179b) (w 0xa641a188c0979f 0x190c0bd88250f4e 0x209c2f6872d0cb2 0x2f3c12c82690b12)))) (q (q (q (w 0x175441b83b71056 0xe9c41a8481090a 0x17402f8053105a 0x137420883ed07d6) (w 0x2d7c25788330106 0x20d2242c0d30752 0x196640584dd8bb2 0x11444cd4485890a)) (q (w 0x2e7c3c548c18532 0x20cc53d84e31056 0x266e06983a9095e 0x24c22adc55b074d) (w 0x5743e2899b12aa 0x11e43c5850f0266 0x20cc1d384e30902 0x1f941db882b16be))) (q (q (w 0x2e7e24280d30776 0x2e7c1d183e90ab5 0x34c1db8b5f1066 0x1e9c0d3878a8ab7) (w 0x6040c1813501be 0x2f3e2d8864e973f 0x20e41a785fb0642 0x4cc0a984e50f4e)) (q (w 0x112c06f850d0f16 0x25bc4a98491092e 0x2e7c35286a70daa 0xedc41583a9095e) (w 0x121406983bb0fca 0x191441286411076 0x202c53987c50ab6 0x10ec20e806d0bb2))))) (q (q (q (q (w 0x2e7e41a85d5106e 0x2872535c48114d5 0xfa45e8c72d0b12 0x19145358b9f082e) (w 0x20cc21d855b0c82 0x202c24280d316be 0x20d42ea88370bb2 0x29ae3208bd08ab7)) (q (w 0x54c134826b0379 0x202c535850f02ba 0x1f942ea88370bb2 0x156c24288350776) (w 0x11e40698411082e 0x20cc5af83e9074e 0x290e3228a4294d7 0xfa41d3847914d6))) (q (q (w 0xeec3f28b5f1066 0x142a535c48501a6 0x16425cfc5110176 0x167420e8bd186de) (w 0x20cc1d384e90862 0xedc2ea883716be 0x2e7c22a866b0ab6 0x20d41dd87e514d6)) (q (w 0x20e25e9c48501a6 0x159427387230cfe 0x2af4297834f0f16 0x5740a987c50f4e) (w 0xe8c23c850d0266 0x191441d882517a6 0x20cc5358b9f0c82 0xedc41583a9095e)))) (q (q (q (w 0x121406983bb0fca 0x13a233fc55b105e 0x120445b8967166e 0x2d7c419855b0cfe) (w 0x20d41db85d5106e 0x2d34505455b81a6 0x4dc0c088271176 0x10743d3806d04d2)) (q (w 0x1f1459084e90a9a 0xe9c205840114e6 0x2d7c4198481116e 0x175441b85d91016) (w 0x20b40698835076e 0x154c36f44e98ab6 0x19fe32186668aa7 0xd541a1883b104a))) (q (q (w 0xea42a98383067a 0xd5429286a29417 0x171420e883b00da 0x4dc50585bb0806) (w 0x69c3e288270f4e 0x29d4277819b0366 0x20dc5af84af0746 0x20d41db882b0baa)) (q (w 0x13a42ad882d01a6 0x1e2c3738ab08d47 0x20cc4cd84e30e1a 0x12141f78a730f8a) (w 0x20d42ec880b0ab6 0x12bc2a983829337 0x34c1db882b0752 0x2f422a9c55b105a)))))))) (q (q (q (q (q (q (q (w 0x1994335841d08aa 0x13a412f85e713de 0xe9c241855b07de 0x175441b883316be) (w 0x121441a85d91016 0x282c33485a09417 0x266c2a9882f067a 0x13a42ad882d095e)) (q (w 0x20cc5af83a70906 0x175441b8269104e 0x1a8c41a85d91016 0x156c4d445539072) (w 0x18e41568a0a8b43 0x2c8430b85c50c12 0x34c1dd826516a6 0x16842a9859d04be))) (q (q (w 0x175441b85d91016 0x5440bd46a3906a 0xd5406488250f4e 0x2c942758bd7067a) (w 0xedc5af855f0a36 0x156c41684850fca 0xeec1328b5309d2 0xe8c41d825f01a6)) (q (w 0x2c84351872d081e 0x154c2ce8269104e 0x20dc2ec880b0b42 0x2692242c8350baa) (w 0x1e2c03684e981be 0x121441784e5083a 0x1cb42018a730f8a 0x154c2ce8b210d46)))) (q (q (q (w 0x20dc1db882b0b42 0x20d42ec85d51016 0x34e06983a9095e 0x1702242c1f10b21) (w 0x11e42874553868a 0x107a2adc66b0902 0x11e459345a18116 0x159449384f68d47)) (q (w 0x13f44cc8490924f 0x57c0ad87e49333 0x1fc02e818c9337 0x13b41cf84f0934b) (w 0x13c64198b8289db 0x2a0a4d4cbbb106d 0x282e20e841f0802 0x29ae30b861d12d5))) (q (q (w 0x131425c8a351071 0x19ac11f893894eb 0xcc25181189273 0xd641ab84f09507) (w 0xce405c8334957b 0x1c844ac8144964f 0x2d3609b8180966f 0xc145a9c3af074d)) (q (w 0x2e0e22a859696bf 0x143a51bc641146d 0x1e8a5ddc64112ce 0x1542864bd186aa) (w 0xfb420c8421116e 0x2f9614185f297a7 0xa4a5f3c4370831 0x27ac1614beb8556))))) (q (q (q (q (w 0x18f42fc82d90be2 0x2a2425549eb8c6e 0x7ac50c4bef894a 0x28662c785970b32) (w 0x29da589c6451625 0x28941c14a77820e 0x25264a48384944b 0x2f7a5f8c0b5039d)) (q (w 0x2f7e289851108f6 0x25044f0c9e1083d 0x239e473841e97f3 0xb525ffc2271729) (w 0x101c2864c0183f2 0x7340e58258980f 0x302e13481c09813 0x2522606c3b7083d))) (q (q (w 0x83c0ff494985be 0xafa607c58f0b2e 0xd0c1c142bf8506 0x304e1db85969823) (w 0x108420e83cf17bd 0x305e1db8c0e982b 0x229260cc2830be9 0x101c2244c1b9396)) (q (w 0x15fc2c08be8983b 0x29a44738abe983f 0x15e44ff48e7876e 0xf4c25549ff872a) (w 0x19745e54c2187b6 0xb401785968cbb 0x308e32283389797 0x2c62612c4f30951)))) (q (q (q (w 0x632613c39d11fe 0x245a614c15d016e 0x118a615c10b020a 0x30be2888c2d88f6) (w 0x3408c4b139626 0x30bc2894c31800e 0xb440858bf0985f 0x27d43274c3385aa)) (q (w 0x2e4e05a8b9293eb 0x107a1d8c3b11499 0xf4e21b872d07a6 0xe7c29e8b4f1775) (w 0x30d62ce8590969f 0x1a062fd84c50d01 0x24da61bc08713b5 0xeec5c14c39875e))) (q (q (w 0x30f620083ee9877 0x17b261fc2a70529 0x3bc24a4c418b4e 0x31161aa87b29887) (w 0x1ee2567cacf16b1 0x311e42687d9026a 0x2a9a624c52f0ac9 0x190c59d4c4b81de)) (q (w 0x98412d800a9677 0x98412d873a989b 0x3c00587e8989f 0x191419d4c519092) (w 0x446284c5382c6 0x3156149833698a3 0x73262bc2930665 0x3c36e4c59844e)))))) (q (q (q (q (q (w 0x1f5400887d50016 0x198c243861298b7 0x27d43144c5d8cce 0x317e00887ec93eb) (w 0x217411182270016 0x2c0078c5e98c3 0x56c0c64c5f90ba 0x17ec4004c6381e6)) (q (w 0x158e2b1862a9003 0x83415282c7061d 0x31961568334858f 0x1182633c3651789) (w 0x294c3094c6988f6 0x88c11f833894a7 0x31961528c6498d7 0x1ef2529ca530c21))) (q (q (w 0x13ca636c51b0a3a 0x11542c84c6f88f2 0x211428e87a898e3 0x31d6042818c98e7) (w 0x22c53b4c77821a 0x89c0b18c77039a 0x31ee087898498f3 0x31f631081f705ad)) (q (w 0x31fe4ce863517d1 0x18da22cc459074d 0x5ec0e04c818b12 0x308e0b18c229907) (w 0xe8c612c4651849 0x27c462a4c85873a 0xe841d28c2493e3 0x1ec4297888e984b)))) (q (q (q (w 0x12042aa4c5598da 0xccc05a8c5698db 0x1c263848144990f 0x1742399c6b50e65) (w 0x19943318c898816 0xd5c14683329917 0x94c12d82610022 0x323e22a8592991b)) (q (w 0xc4a4eacc5513a9 0x3224332431392b2 0x31c63358c7098ab 0x110e2218447074d) (w 0x111e132825f18b5 0x101c49b89670aa9 0x2e9a203c4870aa2 0x199a5d3c39f088a))) (q (q (w 0x198a203c663080e 0x3226321860906c2 0xc043e48a710ac9 0x18dc31c84af05b2) (w 0x324628a86090c2e 0x6dc02d826b0455 0xc0418189f318ca 0x13842a786370c7e)) (q (w 0x179c64887d1126e 0x1f543048bc31912 0x84431e49f38c86 0x196c2f64bc38b52) (w 0x2f0c45b82110c72 0x319630b85a90faa 0x1f0a222c4450ae1 0x32263eb84470bb2))))) (q (q (q (q (w 0x185c5e149f393e6 0xd0c09d89fa9787 0x316c3048b0293f7 0x32443e84bc39786) (w 0x17b43ea85c51502 0x316a648c7d5116e 0x16745e18c9118ca 0x32462ec87d698cb)) (q (w 0xab431c47c38f86 0x182433086690cd6 0x38c1418ace9927 0x1f3c3e282d908a2) (w 0x19ac3208bbf0c72 0x2a7a567c6090f8e 0x1f445678665055a 0x139c54087cd0f0a))) (q (q (w 0x182464985c51762 0x2f0c2ce8c651912 0x143a4f9c7d513e6 0x16aa567c1590c8a) (w 0x18d631a821507b6 0x16425e1c51b0f9d 0x12fc3fe4c658b4a 0x10f403e841c8ffb)) (q (w 0xddc0f183789913 0x15441b9866886ef 0x325617c82d086f3 0x325e41c84bf0f15) (w 0x29ba64cc3d90b55 0x12fc3cb4c9b85f2 0x12e444b4c9d896e 0x1e4a64ecc9d0f3e)))) (q (q (q (w 0x72a64fc877098a 0x13f2650c15d02c2 0x327c4404ca388a2 0xaac1684c9f993a) (w 0x329e4c28916994b 0x32a644984b90f35 0xa52655c47d08c9 0x32b616a82d1016a)) (q (w 0x17da606c0831819 0x2c2e22881451616 0x22e21e9c39d07a5 0x1062657c39d07de) (w 0x2bb2658c8b7040e 0xf6c1ce8ab30a8a 0x240451f88349967 0x1f5c479872b0d56))) (q (q (w 0x32cc0c9877d1156 0x224c257879b0352 0x22dc57684190a06 0x23a40368cb1073a) (w 0x15ac2768481113a 0x137e26f87d69967 0x207a65ac06d0f36 0x1aac65a8cb78116)) (q (w 0x32d644985650e56 0x31041c6865b153d 0x1454659855d196a 0x120447483db095e) (w 0x227445b8cb1073a 0x196e2b584ed10fa 0x6ee0e0807b0375 0x15145158cb709bd))))))) (q (q (q (q (q (q (w 0x159439586ab0376 0x145443e84ed0cb6 0x1b444984af0f36 0xe74576848111d2) (w 0x227445b856b1962 0xce41138bf08377 0x1aec37f44df866e 0x15ae30683a689db)) (q (w 0x1f9232dc343123d 0x15da35dc0f301f2 0x126c35145778486 0x1976243865c8d47) (w 0x2fa22e9c5830ba5 0x186c5df46ff8c3a 0x34630b80d0923f 0x29aa5dfc10f1855))) (q (q (w 0x3ec35d4a6b8c3e 0x2fa630b8c028d77 0x310239dc0110e75 0x44463e4c03886e) (w 0x2e8e1eb8ba29857 0x27fa2e4c3d70b91 0x187463f41c98392 0x2f1e25c8bc693ff)) (q (w 0x2d3a505c4811415 0x7941bc4b4f874a 0x45c004811a86f3 0x46e30e8b1e822f) (w 0xeca58fc61d1825 0x22dc50543b389aa 0x282e0068bfe89ab 0x2d3a5ffc61d182d)))) (q (q (q (w 0x22c5fc4b4f8c82 0x304e11e85d097f3 0x1de33a868900ed 0x1a2602e850507dd) (w 0x279a60bc84918a1 0xc4c14c4c4186aa 0x147409d8b0e8627 0x31460828a9c961f)) (q (w 0x1bb2488c5fb1221 0x2d461f46ed854e 0x300261fc2d505a2 0xf844cc4c7d8c36) (w 0xa6263fc41d0752 0x2e2c2d54cb192a6 0x31440084cb38b22 0x32d61a7891098a3))) (q (q (w 0x198a65cc1f51959 0x25bc2de4cbb870e 0x23064ea88c08b7b 0x32f6082810b1811) (w 0x1b7265fc2b30c71 0x283a660c0890106 0xaac1694cc38112 0x3002662c61b0c72)) (q (w 0xd3c3b44c018c3e 0x33260088c08998f 0x96c1308c4d001e 0x3c00886f6989b) (w 0x632665c8a50016 0x10340354ccd820a 0x10361f680610a1a 0x333e442814510ed))))) (q (q (q (q (w 0x220a668c4551965 0x275c2754cd38bf6 0x16442f58a7299ab 0x17b4207872c99af) (w 0x33660598168881f 0x24b65ad892d0ca1 0xcca66dca271935 0x337600680b30456)) (q (w 0x78c4e4875b066d 0x40c4a549c986ae 0x31763218c5c99bf 0x2f8e2e38a5317c5) (w 0x22a645285fb1151 0x4437b85fb125d 0x22a6454800b001e 0x2c007801103a1))) (q (q (w 0x7e4659492f8afe 0x338e144873a99c3 0x3c672c0110395 0x185623e861499cf) (w 0x2232674c5fb1165 0xada675c7bb0a4a 0x5a2676c47f08fa 0x33be593833900ba)) (q (w 0x183a678cc971055 0x84c31f4cf38906 0xd7c144833299eb 0x33e601982d499ef) (w 0xc40f98ce305a5 0x33ee321866283e7 0x33ea67ec49d0229 0x15c43e84a5394a6)))) (q (q (q (w 0x340625f814499ff 0x31563218c5519f5 0x190c52980930c25 0x1414677409398aa) (w 0x1344272811494a7 0x34160fb82589a07 0xccc33580b305a5 0x1e12683c28f066a)) (q (w 0x84c6594d098206 0x3436084894a9a17 0x187c687c1f905a1 0xb540fa8ce29a23) (w 0x336a689c61f05a6 0x17c66b4d158b52 0x7e404589ad143a 0x203266bc4550cd6))) (q (q (w 0xd8419b480d8cd6 0x42c3c34d178c86 0x443c34d19820a 0x1e640058799001e) (w 0x347632086649a37 0x44007800b0025 0x88c5934d1f913a 0x4400581cc9a43)) (q (w 0x34962ec80129a47 0xa2c16847e18fc2 0x34a609a87b09a4f 0x198c335859d0c71) (w 0x34b62ec8d1e9a57 0xf4401285d90375 0x139c3328481074e 0x18e431f866b0c32)))))) (q (q (q (q (w 0x34ac2c185c50bce 0x190c19a41bb84d2 0x2eb62ce8bac9a57 0x6ec3048d2d1661) (w 0x6ee136826f04d2 0x1764598c2691661 0x6ec1b5836d1a3e 0x34b63a086a68377)) (q (w 0x6ea694c1431a51 0x17645a441bb84de 0xc042e38d1f04d2 0x18bc65d81bb060e) (w 0x34aa317c1bb0cd6 0xd7467d4b4986ba 0xbe41238bac9977 0xc04183892f0c5e))) (q (q (w 0xc1c1808b310376 0x1e4a0ddc26d0376 0x2222317c0ef01ba 0x2c3fb4b318bb2) (w 0x2f6a695c00f0022 0x50c3d14d2f8286 0x4dc3d44d318276 0x1e2c06f882a9a67)) (q (w 0x22446954d358c5e 0x1cc25f87de9a57 0xedc3eb879b10fa 0x22b42c781a10366) (w 0x19ac0dd85d90efa 0x9a4012827108aa 0x9a432080251662 0x21f269bc26913a6)))) (q (q (w 0x131456484510dfe 0x147409d81990f36 0x6ec2ec88ad0f6e 0x9a469b802508aa) (w 0x190c01289b90326 0x943208b3104d2 0x32c43534d3984d2 0xea443e8181096e)) (w 0x163c37f814300e6 0x9c42ec877d0fae 0x1963 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,80273610948714),(18,1425454),(27,1067478470241165512),(39,262472608174237058549099806754),(43,114362766680203),(59,163421989087055435124835434502),(73,76473708756653132450529452),(96,9335178537559492624589),(102,136903694557337),(103,9335174032858675609781),(104,16711958729),(105,14564114486),(107,534854176828931903333271257224),(112,16980582619),(116,819750800968704143),(139,963870386419859607),(141,14497276114),(144,2066283061724846432270),(162,1540281106246066198),(167,135255098318983),(221,139104932995265),(226,10994736874783114616842),(227,14757656497436332810258),(228,29922832695026112912244742),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(244,23757406307),(246,1324083581899038726),(249,609135415000036175628993880199),(255,819750800968704134),(259,1026942225639629000),(270,9150422825756194070571),(272,1621357445551554600),(276,102266259734699),(277,95669055742090),(278,102266125508746),(283,72846340947973834312122568),(315,131954281660560),(316,125359426797777),(323,12470404365078758055954),(328,102266796671155),(329,100067639189650),(330,102266662445202),(331,102266796662930),(332,1540281106246066246),(337,14020966716625669070901),(346,1558296054712688714),(350,1135039612819472587),(351,1396148323836420134),(355,1116998273120755879),(383,9334921798841869369497),(386,139102919434394),(392,1116998273120780440),(393,37783396384898949862441016),(425,1012672734756945604285477224482),(439,12215181455),(443,1135012671898730652),(444,9335151509361906786461),(460,135255500832903),(461,14794739153262386675778),(469,179225227747334),(472,132504641192071),(473,136903829151945),(489,138554639982734),(499,1486246156249423882),(510,157786428899416),(515,76473782525637020488368316),(518,4442367690006298521620235353702539),(519,1135039612819472525),(521,111063963394187),(537,125358554357905),(540,1026937276897755275),(545,1026944424327389329),(546,8892357587952868196564),(547,1085466477988134942),(554,227),(556,8412683687543608770707),(578,1108013066850001065),(595,120410953351373),(618,125359158403214),(619,1026940026482163865),(622,12214255663),(623,75564800543955386132258950),(625,1026944424662892697),(627,1121521666105114777),(628,3247018808625449869326),(630,2711851),(632,819754099772031030),(664,2515266406971510306941989988876316),(676,1026944424931295389),(680,1139536064882999453),(681,4612231002365173915704),(683,1135030266232520860),(684,1139544861244612796),(685,1112509519048122522),(689,4464634536726975152184),(693,9335156008563756302517),(698,1621353595046060072),(699,1941713),(717,13724936103172250435636),(720,114362498277535),(725,1117024664621220008),(729,23018872888),(732,11585037204685372932122),(734,15385147573955225018460),(735,136905372655821),(736,4612231002365173923896),(740,14631510217),(742,138554573168844),(743,138554573168812),(744,131957301805228),(745,138554371711148),(749,222108865871918),(754,1589820702147141702),(770,1108003720128569491),(775,138555110105300),(776,138555110105268),(777,136355885252788),(778,138554908500148),(791,963853886832238615),(794,131957033476281),(812,12215238710),(813,3579082725450198769693),(814,16443482301),(823,14351864145614343323654),(824,1860017436120989718),(825,14499438098204019736582),(826,14647012050793696149510),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,1139540462862303419),(832,37783396411922744837865497),(833,3514655),(834,3547451),(835,1860019085455581206),(836,121509726740635),(839,3318037),(840,3350805),(842,3449113),(843,3514649),(844,3547417),(846,1126020317460406426),(847,3416349),(848,3514653),(849,119861331779735),(852,9187586568370538348697),(853,3547423),(854,14499591230488700059682),(855,14499591248083033849922),(856,3187043),(857,96218677297291),(858,3186983),(861,716156463526002742),(862,3383599),(863,8265136760399987286172),(864,203421664428114),(865,1445687919737495574),(867,3449143),(869,3547447),(870,11548112178695171801122),(872,3350841),(873,3383611),(874,3416379),(877,13872496542762679066649),(878,711649014735487006),(883,3547457),(884,3187015),(885,2028448957264014187361744988487686),(886,851281496925184150),(887,3318105),(888,14942313105852063088706),(889,1080944184179867760),(890,15052993570294320398402),(891,1116972981198831736),(894,3187019),(895,15571108055),(896,61479147812184012576028156833982644290),(898,188570606731320),(900,3579082731499056455702),(901,3514711),(904,9113533846158822236303),(905,3383643),(906,2842911),(907,119861331779730),(908,3514715),(910,981904030208016530),(911,66499000716595771439530130),(915,3514721),(916,1292566082363998234),(918,1135039612819472588),(921,2957607),(924,11585118278274758623261),(925,1026919683100868776),(926,3383667),(927,3416435),(928,3449203),(934,157240564899862),(937,13288718417),(938,1441187618846343197),(941,95669055742107),(942,9224214307853307166858),(944,4612231004564197179448),(945,27808651550416138681237526),(948,1711436585998450748),(951,74357276771478596784210064),(963,684627416971264024),(978,2213875031462281166870),(992,3394610782210705539086),(993,11678236702),(1007,3357703786013183385614),(1008,95667310641286),(1010,819735405792378934),(1012,837749804301860922),(1014,864771402066083904),(1016,963869287847886934),(1018,981864992377716826),(1019,1008886590141939808),(1020,7822338331537795268742),(1022,4464634531228745654297),(1024,4612231004015582208029),(1026,10551947485560401289245),(1028,1135006073687965820),(1030,1130540411842740422),(1035,25300574264),(1036,544999332492353592),(1037,117661972979891),(1038,563016479780905016),(1039,1966254),(1040,9187586561773535764649),(1041,1139543211977171160),(1108,9298276004824792498293),(1115,125359158403281),(1116,13557637262),(1117,3383583),(1118,2629919),(1119,176473696845846),(1120,5111721883150033760222099974701082),(1121,19260776508),(1122,9150666047626010296409),(1123,1288079525166702614),(1124,112713499271313),(1125,29058670648),(1126,292764764185214990),(1127,3449209),(1128,3088705),(1129,544999333566095416),(1130,188568324718606),(1131,4612231016111217016920),(1132,74962477695180543994044614),(1133,4464634536726706651192),(1134,2892063),(1135,3088695),(1136,11437508292489815449622),(1137,74962477695180543993905350),(1138,1108004270019051655),(1139,1108010867088343182),(1140,1026940026280788110),(1141,8855419025868775497821),(1142,10551947485560669921311),(1143,8855139778499468304443),(1144,13959225359),(1145,1585329197751664657),(1146,1288079525166702606),(1147,123708346867854),(1148,968374535870169230),(1149,11437526296992653131814),(1150,1441220604597854264),(1151,1108003719860527254),(1152,1288059732078305294),(1153,2629947),(1154,8154325639884241059904),(1155,12876277769596593307714),(1156,1108013066850066607),(1157,68311392898444385069744174),(1158,16778977463),(1159,292766963208470542),(1160,4612231007314519752733),(1161,1139513522008596634),(1162,2048215),(1163,963850593868234838),(1164,819742552952848430),(1165,3579082725447916797974),(1166,3579082729848245289016),(1167,1139547610493149365),(1168,3121473),(1169,563016479982231581),(1170,707150362641645626),(1171,3579082731499056414794),(1172,2842939),(1173,2580767),(1174,309520072064724675183499272221),(1175,124806650757288),(1176,1288077324264357913),(1177,1026944424931451089),(1178,14430109898),(1179,1139536065151606984),(1180,139104798605485),(1181,194068164861981),(1182,8264857497636577525856),(1183,93698835389548385819475990),(1184,111063963394207),(1185,3383607),(1186,4464634531777360658488),(1187,2629943),(1188,292764214899187734),(1189,968375087236792470),(1190,2810167),(1191,1292563883072208918),(1192,139105000005852),(1193,3449175),(1194,2810143),(1195,3247018808625449877526),(1196,3383639),(1197,3088727),(1198,2547999),(1199,1292563332980850710),(1200,7896026205551691227270),(1201,9150548936445525671993),(1202,1107986125593895062),(1203,1139536064883155144),(1204,1396148323769171990),(1205,9150593984536427307062),(1206,2892119),(1207,3416445),(1208,9150593972441799458873),(1209,14315123807345938333762),(1210,9187586552977241342133),(1211,102816082608267),(1212,16980558011),(1213,9113682484737734762638),(1214,1126006022265520301),(1215,9335178507319298637978),(1216,1139516821147566234),(1217,864778549428609088),(1218,7932924192900087103622),(1219,132506453704913),(1220,788217356300238987),(1221,842269348257251467),(1222,4464634540575601393744),(1223,96217939001494),(1224,9187582063123053093072),(1225,1414163272303042586),(1226,16980558043),(1227,3416411),(1228,27506309415048039130251290),(1229,6899902026121131114550),(1230,14497276051),(1231,1558296054712688666),(1232,1121524414682103894),(1233,7674737343057508827270),(1234,914326942295179403),(1235,3394610784962370650134),(1236,131953610571830),(1237,16107421726),(1238,100617059385486),(1239,914331341415366795),(1240,114361491644555),(1241,1134992872366907451),(1242,842269348726947979),(1243,9261130318940826394688),(1244,12482723887),(1245,12483674170),(1246,1139548161054310573),(1247,1134992875118403645),(1248,8265123215508995563547),(1249,9076770979996406825107),(1250,136904365760681),(1251,134702658117778),(1252,75564985011400523086446766),(1253,136905708314808),(1254,8855446081007416115342),(1255,4612231007314788417596),(1256,15033172015),(1257,15033811040),(1258,1135030266030686301),(1259,1080987070167130256),(1260,1693422187488935992),(1261,13959807111),(1262,94905289007684416478355482),(1263,8892393620598580404390),(1264,981896332485705866),(1265,864792844959056016),(1266,209461327659064),(1267,4612208486566060326968),(1268,37783211917445566571151389),(1269,5050929127934261315144297748938774),(1270,1855549573910167608),(1271,138554371571884),(1272,75564800543960885569470610),(1273,9335174030106943537182),(1274,37783396497499936803749944),(1275,1445688469694595098),(1276,2398346977999235465242),(1277,3357600187830269042717),(1278,986375739837407374),(1279,1121520566459113619),(1280,1693481561117065272),(1281,1693419986251063352),(1282,3121467),(1283,1135043456143368222),(1284,16576872534),(1285,9224214310052397531275),(1286,1116998267818156087),(1287,114359343890567),(1288,1666400589724663858),(1289,13651153631024446398519),(1290,1414163272303042602),(1291,1400686011545747512),(1292,609134810942670958924904456214),(1293,12483649674),(1294,837765749099577482),(1295,1396148323836420118),(1296,4611978784842518552598),(1297,1116976274834137143),(1298,292766965087682586),(1299,76171514222283411609288884),(1300,9224362949183414952095),(1301,9298280541963282972876),(1302,9150593954294085918775),(1303,175929981149239),(1304,96216797241383),(1305,7084261359569871495198),(1306,136905774252086),(1307,9335079442422691348680),(1308,136355885293748),(1309,1445686270402904086),(1310,68916704763853643288092819),(1311,16779255991),(1312,1139548157295632477),(1313,990912328639144083),(1314,1139548160517701813),(1315,788221204657979531),(1316,837765749099683982),(1317,134704537428114),(1318,132504641650830),(1319,136904366031017),(1320,132505581207753),(1321,5071149631770203907549063053279387),(1322,132506252443864),(1323,12765561280206010277917),(1324,9335178535359059861691),(1325,14020088508102268911676),(1326,9150449786876590481433),(1327,91819892490375),(1328,74357350635025433552846998),(1329,1108009217821319318),(1330,9335115471767989592245),(1331,8080624275417260540046),(1332,14430060686),(1333,135804719145014),(1334,7084252354570109820987),(1335,1121523865061097655),(1336,23689961528),(1337,114362766712991),(1338,9113511280876987007001),(1339,986406526565638286),(1340,1080969475833266320),(1341,1026944424662982860),(1342,864795044787683484),(1343,9076825023187707347079),(1344,1121521666642092236),(1345,9113587888804125139090),(1346,9150449853405299318936),(1347,1026942225236975816),(1348,116009685147786),(1349,1026944424931451080),(1350,16510574779),(1351,13872496542762007986201),(1352,132506252296390),(1353,119311374639250),(1354,8043744272225300602907),(1355,14429675667),(1356,436899747295928380),(1357,6715398548333900587023),(1358,9076626847213997441171),(1359,136905574121656),(1360,135253957615782),(1361,9335178535360402260172),(1362,9187586557925178097814),(1363,2066283061724846407694),(1364,1441220604597829661),(1365,9224358428539813773471),(1366,188572754444368),(1367,3579064714900986707990),(1368,175929981149209),(1369,9298244508218461757648),(1370,1126034609567867050),(1371,3579064711049407315990),(1372,3579064711049407315982),(1373,1288061931101593622),(1374,7121294495598012334134),(1375,14430126230),(1376,12765709902292852490266),(1377,96218677321870),(1378,7674737343058112921744),(1379,13959913611),(1380,3579082731499056414746),(1381,4280086028447740739658),(1382,32039338462675541940060166),(1383,990912328639144093),(1384,1292563883072307222),(1385,2066283061724846440470),(1386,3247018815222519611406),(1387,3247018808627060531226),(1388,1108018014652391593),(1389,4612172457769041363003),(1390,238053864235030),(1391,193528073035868),(1392,3579060207452397428761),(1393,68008497531913405362946182),(1394,436897547735801912),(1395,13556654151),(1396,13960298631),(1397,6715331001493094449206),(1398,119860727742662),(1399,190771777732688),(1400,9076811512392046551190),(1401,1288077325875011610),(1402,130307229155533),(1403,10588976081698453446681),(1404,9076748444953826705555),(1405,626473226929687871399392805064),(1406,1108013066850066601),(1407,1012721393541574235948121702410),(1408,135255098179719),(1409,136905574195416),(1410,15101206702),(1411,12765561280205473407007),(1412,29319845722928921377816598),(1413,3615971714397513334806),(1414,563003285641371677),(1415,3579078226250094305309),(1416,9150404751430072582169),(1417,619036216227430331883967365259),(1418,11437373169657520209951),(1419,207262304403512),(1420,981902930227069129),(1421,74960116147105199498666038),(1422,1693481561117065304),(1423,15168364710),(1424,136905372827856),(1425,1022417731398590602),(1426,75264524164657480039145532),(1427,1126003273486385299),(1428,95669055742095),(1429,9297978754048064987190),(1430,544992735422586936),(1431,72846488431799447537066040),(1432,14630469679),(1433,1116992771535577142),(1434,4464548965583463874585),(1435,1589820702147141654),(1436,1107986123713880115),(1437,1139540462862344379),(1438,123615100291544634567647238),(1439,562985691508981786),(1440,8412728726288929980573),(1441,1126002723327918234),(1442,36573400654127492019470361),(1443,2048249),(1444,1139516821147631786),(1445,1292583676697788442),(1446,1288079523287638030),(1447,1139531116543705242),(1448,2176968032515510190102),(1449,125358554316999),(1450,1666400589724794962),(1451,4464503924087350042638),(1452,12618009843415447429145),(1453,12765709898993713274909),(1454,2048183),(1455,9335079442422825541786),(1456,1288140557390176282),(1457,16107618358),(1458,931024605758134528723592339478),(1459,9335178537559157080276),(1460,226507516026905),(1461,132506990542953),(1462,3579078226249758515226),(1463,135255097679911),(1464,113652309244507547402698824),(1465,9076779987745552105670),(1466,1108018014652539078),(1467,132506319511753),(1468,1932094273827299398),(1469,1666526483470696498),(1470,16712081606),(1471,136904366022857),(1472,132506990485703),(1473,16510402726),(1474,76170370280928969854230582),(1475,13960265743),(1476,1819479540909793286),(1477,135255098466470),(1478,9335178535359059763379),(1479,132506990739537),(1480,118761685704839),(1481,103916064104599),(1482,9224214310052061986962),(1483,9224218816400468451467),(1484,1288077325875011598),(1485,9224362949183683592394),(1486,114362498334887),(1487,1126020867820175507),(1488,1126015917870137491),(1489,1108005369530687689),(1490,119861264703689),(1491,1135039612551176393),(1492,203423812059186),(1493,1026942225773822109),(1494,75264709154586698450321576),(1495,9076635854412245549202),(1496,1121521666105204940),(1497,57491260978446982670728657867993333766),(1498,9530122311),(1499,9298280541963283046616),(1500,1540340479873966102),(1501,9335079442422691332250),(1502,175930249584699),(1503,824246153117778006),(1504,9335178535359059812533),(1505,8043492053604476100638),(1506,9224218816401273946282),(1507,3579060207452397232153),(1508,9076640358011872919699),(1509,135255097991303),(1510,16778846375),(1511,14020088509751536091179),(1512,5829873757557927419934),(1513,8412701705241055772811),(1514,9224218816399394660499),(1515,75264524164657480039145531),(1516,138554640113865),(1517,1288059732078313497),(1518,1126030213669077197),(1519,75566276427615165891543194),(1520,9187586568370605449369),(1521,76473782579687361432944813),(1522,1666395640378646583),(1523,132504708784326),(1524,136905372745943),(1525,134702389682322),(1526,1585333595798167632),(1527,9076770979995400331402),(1528,98416425255046),(1529,9224362949183683592397),(1530,1103507267192979656),(1531,9335174032309725266120),(1532,981893582163271818),(1533,1126020867820273869),(1534,12619041168280206852168),(1535,1017931725500956806),(1536,101167352111254),(1537,136905372827849),(1538,8117553796212673691791),(1539,8080619775119255486618),(1540,788210208669253766),(1541,8892339546062272528528),(1542,118211460063371),(1543,9076816006644751515782),(1544,175926223003677),(1545,131957301805227),(1546,9224398977979896774798),(1547,837768498281513018),(1548,1666395639304904759),(1549,135255299653752),(1550,8855446083207178027152),(1551,16510656727),(1552,1108013615867830422),(1553,986391685037899935),(1554,5030646717424210968419637287633042),(1555,1108005369530622102),(1556,986404327542382734),(1557,968374537145409671),(1558,121510397894802),(1559,9224358442834471370898),(1560,963870386017198219),(1561,9076626847212990881930),(1562,1121531563320557734),(1563,13959946375),(1564,1139536065151606983),(1565,16510140551),(1566,121510666264714),(1567,9076649366861603332262),(1568,4612208486566060294173),(1569,12617969311018801094687),(1570,8264843975289668640829),(1571,8855274911783164182555),(1572,1585335794821431325),(1573,3209985700644520189966),(1574,1026926829993582734),(1575,8412584591307698462866),(1576,609135414889351201539526746259),(1577,986391134678106271),(1578,9335151511560124850348),(1579,56826413423925238221193362),(1580,842269349062525062),(1581,810742502202261534),(1582,9335169523759611076788),(1583,864790096045736000),(1584,58035339234529919429312576),(1585,842260551761551502),(1586,1121531562313457830),(1587,76473782304935348033396906),(1588,995415378779332754),(1589,1126002722925289626),(1590,8265136760400859725980),(1591,9150593986187641815192),(1592,16846225574),(1593,8264979100320718872634),(1594,788217356300238983),(1595,968370137823658119),(1596,8080642281020750913695),(1597,7932924197847889428614),(1598,1121497474567364758),(1599,515043205641529215043431448602),(1600,9187586568370605580455),(1601,4543804502870635753196970512089228),(1602,5030646715912832319456169864380562),(1603,56826413423925238221193367),(1604,123708615549073),(1605,9335178535360401997996),(1606,68915893003515662766858383),(1607,15570878630),(1608,10603585566),(1609,9335174027362191507637),(1610,9187586540330844307622),(1611,9150404799260976144438),(1612,1117024664621293736),(1613,1121523865061171383),(1614,1117015863091470423),(1615,1117015867252736089),(1616,986380138286637190),(1617,1558295504688332826),(1618,9076901567341157327014),(1619,6752183951195412414550),(1620,1008889886528970839),(1621,134704805863570),(1622,9076635854963142459558),(1623,119860257472650),(1624,334877896749655103920076883662604799008815),(1625,9150693078024834056358),(1626,4612231007314519744541),(1627,16107430031),(1628,9076635854963142459561),(1629,1139544861982597307),(1630,6752296548333794738314),(1631,9187586561771723751605),(1632,788216806007496734),(1633,114360954577031),(1634,9187523484988258820246),(1635,14020088512499308519453),(1636,564555066033151200969620537478),(1637,1116991675178483832),(1638,824246153319178382),(1639,103371422700298189270614038),(1640,1117027963625603238),(1641,1135024761962668118),(1642,594278926709731764407953981584),(1643,9261350994779254939807),(1644,8043492070650799120522),(1645,623997044508945694709155029172),(1646,56826413405907541311021203),(1647,968375087236792473),(1648,74962477695179441596391592),(1649,8412557571359201657000),(1650,68915413320611904489603206),(1651,8412526040113757872262),(1652,1135039055613829232),(1653,9150566931049000927325),(1654,7859263338288086687922),(1655,619035913590084008211354206364),(1656,9150548930945954291766),(1657,138555110105305),(1658,1121530462130864297),(1659,6899906541816393212058),(1660,9076694401758298161287),(1661,1139544861982556347),(1662,65591568229887283272237190),(1663,8117540284311528013854),(1664,12618117932005862875158),(1665,75263934283211826116313222),(1666,824254950485901447),(1667,6936818046012461760659),(1668,7932924197298468274200),(1669,9150693078025304293542),(1670,968375087236792467),(1671,1107986675685277871),(1672,101167352135855),(1673,8412557571909225906326),(1674,5111783788617615172450724770906281),(1675,1139513522210095258),(1676,6752224486891466080280),(1677,810742502202212376),(1678,1139544860909068476),(1679,98967590600810),(1680,9224218816400804126867),(1681,8412526040113959207050),(1682,80273610948655),(1683,9076626847213997572243),(1684,981870484633411611),(1685,1008905284121591904),(1686,3039519),(1687,10551947470167238500377),(1688,711654509138894875),(1689,6862891406993494630427),(1690,963870386016215063),(1691,9335183037310225096800),(1692,9335183037310225096863)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521488,get4 s2521488 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521488 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32c469dc5d91159 0x34e459889b908aa 0x19041348d37004a 0x32c60dd866b0c86) (w 0x2f6a69bc0ef0585 0xb7c1c04d39826a 0xc7c02681c49a7b 0xbcc0894d3f863a)) (q (w 0x350600680070606 0x224c6a1c5d51129 0x351e03988cc9a8b 0x18da60cc4511831) (w 0x24b26a4c5850b02 0x2a12496c3550a4a 0x34d45a84a8583c6 0x175443f4d4b9056))) (q (q (w 0x6026a7c87d1a9b 0x354e0a18d5180e6 0x1bc26aac0730f99 0xd441a94d578a4e) (w 0x14ac29386f486a3 0x355e2958d5686a7 0x342a580c1fb1601 0xcda6acc90903f2)) (q (w 0x74c0f64d5b851a 0xa0c15f80231a7e 0x74e3698943143e 0x19f2685cd0b0b21) (w 0x245a69fc2e305b6 0x8641914d5d82a2 0x2f966698be49abf 0x7b26b0c0d905ad)))) (q (q (q (w 0x8c33b86b58d6a 0x35966938cac9ac7 0x245a6b3c0891439 0xfb45444d698106) (w 0x14ac39e87009ad7 0x1b7c26084c30a36 0x13061c085c113ce 0x1e4380c3ed0839)) (q (w 0x35be0ad89169adb 0x2a7a6b8c13f0cdd 0x139431d4d738b3a 0x31960f88c649aeb) (w 0x1fc26bbc1350f5d 0x16426bcc26504be 0x35f64d08d7b84a2 0x19e435b86b903a5))) (q (q (w 0x17fc14341d3809a 0x2cf42f985f70e06 0x39407585b70286 0x1cf450f831d063e) (w 0xe0436f89430da6 0x258a143c283068a 0x219c14385ff968e 0x21f441588550fde)) (q (w 0x21f235cc7cd1082 0x20ac3f78867050e 0x1082143c8550f9a 0x95420e4703806a) (w 0x1644273843107d2 0x175443f89a10c7a 0x21ec43e864708aa 0x258c16c866b0c92))))) (q (q (q (q (w 0x210414382df0f26 0xa1e35c882b10aa 0xc7c06c8133131d 0xa0c4a186d3143e) (w 0x35fe0c78a948d73 0x159c1f0842314e5 0x1b6438c87271582 0x21d428d8d7f063e)) (q (w 0x29401181d29583 0x287c15f831f063a 0xe0436f89430da6 0x1ccc11040238506) (w 0x1b8447e40a583da 0xc742db8be483a7 0xb840e986d50e7e 0x21f43368a090506))) (q (q (w 0x21541a286491056 0x1cce0f582c483a7 0x1b7a0e9c1d31081 0xd1435cc3810d72) (w 0x2b061a28ac097cb 0x63c12f8ca10819 0x27f452583bb0396 0x9ac6b9880d0b22)) (q (w 0x35f443f89a10116 0x2b0443e84550baa 0x1e4c0cd88770cd6 0x2f9416c896305be) (w 0x74c415828310aa 0x21f20e9c841050e 0x9a46a742878baa 0xe8c29b8bf2881b)))) (q (q (q (w 0x74e20681d29583 0x34d416f8a3b1a79 0x23ea51dc82b0f26 0x3ac3374be583d6) (w 0x741e386ea97e7 0xfe40208477013a 0x5fc2b285670ca2 0x1d7c0ba81730302)) (q (w 0x1b4c35086830e4e 0x4d4297831f0db2 0xa943f84041869e 0xdc41b987f0813b) (w 0xfe613c8570878f 0x8a6bec51d14ad 0x1fbc43385d50bfe 0x17ca011c82b10aa))) (q (q (w 0x19942fc887d0b6e 0x8c43f8265078e 0xc740a188750c82 0x1b7c369873d063e) (w 0xa0c42a82470706 0x166a011c7cd1056 0x1d1c47d83c788de 0x19bc0f585f30bee)) (q (w 0x179c2c880490b6e 0x21fc19180e501d6 0x17540a188c711ea 0x190443e845510ea) (w 0x219c33286690cd6 0xcf414188830fde 0x1b4c4a188bb067e 0x8146b1446f8e7a)))))) (q (q (q (q (q (w 0x258c31488fb143e 0xa0c3f788791102 0x215419f83411056 0x164414389a08b37) (w 0x188c2b981eb1412 0xc8c02481808bff 0x39407581c9027e 0xafc16282dd0393)) (q (w 0x17e42f9859b0bfe 0x1b4c39e88cf08de 0x1b7c37188bb1286 0xcfc1a0882b0506) (w 0x179c6a6446f90aa 0x19a4335863910fa 0x724162459b8cca 0x1b4c39e85f30bfe))) (q (q (w 0x72614188bb1286 0x18f43bb84af11e5 0x994109826310fe 0x97c6a745ff90ee) (w 0x1fc450485fe8e8f 0x18240e487210e8e 0xb8416e859b0bf2 0x11bc1c282d912c6)) (q (w 0xcf444182471056 0x72642a833f0682 0x220c01187cd034e 0x2152011c1d31082) (w 0x1b4c36f846f8706 0x4d44158283063e 0x210442a87af0686 0x2102011c7cd0046)))) (q (q (q (w 0x1f322ffc82b0506 0x17e45d447479476 0x21d432085590a1e 0x1b1409981430e7e) (w 0x220c0e48a1f1a96 0x1e4c16f87cd1a6a 0x21543a3833d1056 0x17fc0e988410046)) (q (w 0x11ac1f886ea8047 0x394075804b0393 0x2c1c27c85650ace 0x1c6439388c711ea) (w 0x50c18f86d90d06 0x153c43a83bf10ee 0x21e443385450aa2 0x14543e687ef10f6))) (q (q (w 0x11bc09a89f687e3 0x1f3441583f10f5e 0x3ac02481c887e3 0x13e42b2856701ca) (w 0x5fc0c08323160e 0x22ec36987130e4e 0x7260a186df0dca 0x12c1918929160d)) (q (w 0x394075866f0092 0x1260a1817f0302 0x13e42b2844f098d 0x1a9445d89970e42) (w 0x19dc0ea86ef0092 0x21e443382e105ba 0xefc08f882b0fde 0x7241c288550286))))) (q (q (q (q (w 0x153c43a83bf10ee 0xcfc3d785450aa2 0x219c1f883410686 0x20ac3f7887b10f2) (w 0x12628a87cd10aa 0xefc43b81c90709 0x15142a8854f10ea 0x1fbc43d887910ce)) (q (w 0x34e2025c2df0a2a 0x1ebc1a181350e52 0x8c02487930096 0x220c41588410bfe) (w 0x8e3e6885503a6 0x1ae40114049831e 0x9640998d5e8097 0x3640f5808b131e))) (q (q (w 0x1b4c1418a1f057e 0xb7c1c286df1286 0x215402488410f26 0x1ae2024c82b0046) (w 0x21544158d7312c6 0x77c15982ad04f6 0xd0c011823f06ea 0x215442080490f5e)) (q (w 0x143c0798a4a81d7 0x2a542cd898f0c82 0xc7c16c89630266 0xd0c41582830d72) (w 0x215460886df0da6 0x74c44180eb0f5e 0x1244208023032e 0x72628e865a81d7)))) (q (q (q (w 0x12a1f8c1331325 0x20ac16f88410686 0x1ebc42a80eb0f26 0x2a5427d404b8092) (w 0x3ae420899510ea 0x163412c82191429 0x168420e83e101d6 0x74c441882b0116)) (q (w 0x145432d84230046 0x1b7c38986d30096 0x1ebc1a188770706 0x8e42a88410092) (w 0x3ae36f86d31325 0x8c29c8a951822 0x12c0e988831056 0x210402487af0686))) (q (q (w 0x3ac1c1402390aa 0x22e460e841c8093 0x8e20680228097 0x7ac2cc8a17057d) (w 0x74e2ec887c81d7 0x15a42dd84231641 0x18f42fc84af0c9e 0x103643f89a11ae6)) (q (w 0x8c235c1d31025 0x11be35588f48047 0x2fca2acc13d1ae1 0x146c32840e581ca) (w 0x17fe35881e88b37 0x17da35cc607130d 0x7a41e3c5f3078e 0x19dc33e86b10e96))))))) (q (q (q (q (q (q (w 0x1ac669a87cc8cfb 0x2e6a377c4af0ae1 0x16b40f447298c82 0x25bc6ab864f0e5e) (w 0x170426086e10986 0x21dc1a2838113ce 0x334c43388791082 0x26c2260c8811106)) (q (w 0x11544848cb30bd6 0xb4407f81df17e2 0x187c0fc8c01195a 0xbac3c9846b0046) (w 0x130644084c105b2 0x130e17982fb0fe1 0x131e357870f098d 0x1b944b787270819))) (q (q (w 0x97c1c184c30dc2 0x2104441834510ee 0x177401184c10c36 0x21540e98d4f1026) (w 0x1d6456e8a1c881b 0x36408a862d001a 0xa9417882d7193e 0x16641dd825f0fe2)) (q (w 0x8440fc89090b2e 0x220401182d908aa 0x26c45f844c18f9a 0x24242cb85eb0776) (w 0x7e460082d108aa 0x8c30f80230982 0x335c33644c190fe 0x8c260861f0046)))) (q (q (q (w 0x268448f44c190fe 0x1304011887f1af2 0x10364098287081a 0x130630f821515f9) (w 0x2b62261c0d90261 0x74c20645ad8c3e 0x1c3e0f78cac881b 0x1cbe15382ad05a1)) (q (w 0x35e4487828b1ac1 0x22c04487cd122e 0x10ec4d88a1d00da 0xd1420685d510fe) (w 0x187c42a88411106 0x1d1e43e802303f2 0x19b23a5c4e30ae1 0x1d1c40947ef8c8e))) (q (q (w 0x8e404e474783a6 0x30044d682d70422 0x1b406c861f03f2 0x210445d88f5118e) (w 0xaac334409d8046 0xb446568d590bce 0xe0c1c2833d05b2 0x24dc30f890903f2)) (q (w 0x115430f81f91716 0x8c43d809d0dbe 0x215443a8747081a 0x19b466b8d58813b) (w 0x115404e87cd0c3e 0x19045ae409d8046 0x1d1c011809d081b 0x2684484409d88d6))))) (q (q (q (q (w 0x21f422a861b0baa 0x2762358023013a 0x1e9a3a3c2e10701 0x1144508481385c2) (w 0xe04325862a90f3 0xd8c27849a18e9e 0x11442fa49f786be 0x28561138b968beb)) (q (w 0x34da50bc06d121d 0x22412c495d92ba 0x1edc2ea87b89477 0xcec11d837a952b) (w 0x1b7c1c2423b866e 0x19d434d814695b3 0x19d62ec88ae828f 0xb0434dc94315b1))) (q (q (w 0x60257ec0ef15bb 0x2e5e1c28b07917a 0x12625cdc4af1531 0xe125d4c38f0726) (w 0x17640124bf385ba 0x3bc5688af2983b 0x1b7c077867099af 0x352e0418ac28ce3)) (q (w 0x926a6c073121d 0x34c31d4c6b98d6 0x2d6e2288b5a9a9f 0x2e626acc5d51115) (w 0x9a40124d5f80da 0x237646e8b4c9ac3 0x20da5a6c4b70ac9 0xf7401e4d638b3a)))) (q (q (q (w 0x35c62eb87d887bb 0x1652095c12b056d 0x176442f4d7f8b4a 0x360e28d87089b03) (w 0x2c465118b110f15 0x29765118a5d0f1d 0x123469a80e30f09 0x361e4d680249b0b)) (q (w 0x362624a84511119 0x33ea691c00f1a45 0x18ea6c5c5850b06 0x363e3048d8d8606) (w 0xff26c8c00d0455 0x13a1fec8050a3a 0x2cc40124d938bb2 0x1fec28e804e9b2b))) (q (q (w 0x365e25b87b710da 0xa4c006822b164d 0x1e0417087709b33 0x36760e582d09b37) (w 0x22ca5e1cbc30fb9 0x5a26cfc7b906aa 0x4dc4454da180aa 0x14a437a4da38f72)) (q (w 0x92419145298a5a 0x1b1c0778283058a 0x369635286a70daa 0x24726d3c423165d) (w 0x2bca6d4c4b705c2 0x230c0c04da59b4a 0x36b61a187b69b57 0x230a6a9cd530ef9)))))) (q (q (q (q (q (w 0x92c59f4dad9b5a 0xd140a188c311ea 0x92e1258a24967f 0x15ee2be857b0c4d) (w 0x36be2ec80730ef9 0x167431e4db1804a 0x21d4077882c9b67 0x36de4a38d369b6b)) (q (w 0x5546ae4db9870a 0x1c00481689abb 0x22b46cb88889b77 0xd4e1a883529b2f) (w 0x20926dec2ab0e75 0x181c31d4dbf8286 0x36760e78d9c9b83 0x2e3a10ec21d1159))) (q (q (w 0x3d436e4b8f8b32 0xb8425b862c9b87 0xd8c1af8c5a9b8b 0x37261af87f09b8f) (w 0x332a409c8130f75 0x24726e5c4f105c2 0x44379491d896e 0x17da6e6c00f0016)) (q (w 0x22226e7c28308a2 0xbb26e8c8af0a36 0x1aac0c246cd8d9a 0x11343754dd38e8a) (w 0x375e28e87aa9bab 0x13f26ecc5c51641 0x348a1f2c14107ca 0xdb45f14ddb8472)))) (q (q (q (w 0x377609a818086db 0x354e4258d530fad 0x377e0f1836b1915 0x35e08180d719bd) (w 0x337e0ef81e304e9 0x22226bbcd771081 0x365c43e4d539aa6 0x91c40f4de18bb2)) (q (w 0x379603987de9bc7 0x33a6e6c8a11b99 0x348c5a44de785e6 0x1ddc6a887cc9bd3) (w 0x37ae2ea8d1e9aa3 0x1cc27483a90edd 0x11543b7c2470efa 0x3244138861f0bb2))) (q (q (w 0x37b6123881f0846 0x176440f843f0ef9 0xea40368073083e 0x91c06f8bc70306) (w 0x32442b4872b0d56 0xdb25e3c4b91bda 0x2554463436d83c6 0x37443844ded828a)) (q (w 0xcdc5a7881a9bdf 0x190c0ac8545159e 0x2d3e13687f09037 0x12aa6f8c24102f5) (w 0x17ac4d14df391b2 0x91c0e983b70dfe 0x37d60188455178e 0x14326fbc5d51159))))) (q (q (q (q (w 0x331466d4df982ae 0x2f455f4cdb85f2 0x37f62f586fe9bf7 0x7f465383ed126a) (w 0x37fe22a828b03a6 0x2b142558479130d 0x380655f83b7183e 0x37ca701c455163d)) (q (w 0x24d26f9c3b7183e 0x326408d8ba51ad6 0x307c37f88d911c6 0x32e25d2ccb3076e) (w 0x2d3a65cc1df0c3e 0xb4c16a82891c02 0x9c46fa8e00969f 0x11542ec887d163e))) (q (q (w 0x27225e3cbc7048e 0x16042c749c98512 0x2f1e5e38de29ad7 0xbd617a81df1a29) (w 0x12aa5e3c61f178d 0x2c6724d15876e 0x9c47004ce5801e 0x179c6584df5963e)) (q (w 0xdac15586650cd2 0x38060dd8d3a86d7 0x23a24dec9bd1915 0x31cc4214e05876e) (w 0x381e30f897898e7 0x1982704cac5163d 0x35dc6a84e0b8cd6 0x38362ec879a9aa3)))) (q (q (q (w 0x167464d812919b5 0x32d43db4e0f8c3e 0x176433a884b115a 0x383470781a51c23) (w 0x384e123881f178e 0x326a54ec0f51539 0x2f1c7064c9b8b3a 0xf422b80d6978f)) (q (w 0x40c5c88b770952 0x1b544ee40d78c3e 0x220c6bb88410d4a 0x12dc6a8887d0f5e) (w 0x9c40d280d71a76 0x32e422a8647178e 0x384c2578b5d1936 0x2f1a06bcc911bc6))) (q (q (w 0x2f1a06bc0d705ee 0x231c3d849dd834a 0x38046f14d519576 0x40c6fa4d7781ae) (w 0x19042ec8d9710fa 0x2f1c4ee824716ba 0x187c22a8d770c46 0x35e123881f01ae)) (q (w 0x2f1c40f8e0f1a75 0x40c5a749dd848e 0x365c43e827104de 0x2d7432285d9103e) (w 0x188c06b8247034a 0x187c5e382f713ba 0x7d4109859085ef 0x381c17b49dd8c3e)))))))) (q (q (q (q (q (q (q (w 0x127427540d781ae 0x2f6466d82f78906 0x326c2ce8d73101a 0x38425a7c4550c3e) (w 0x2d3c06b8193193e 0xa525e3c55f16ba 0x123455f8dff08ba 0x2f1c08782d305aa)) (q (w 0x2d7406b861f0c8e 0x1e7425c887e978f 0x35de654887c99b7 0x2f1e1238bc7103d) (w 0x30ce6ce81fd1865 0xe3406b8199178d 0x365e2578d14978f 0x2d3e17c8b4f16b9))) (q (q (w 0x37826fac0810319 0x2d743228199169e 0x35c0c9855f178e 0x344c1478c249bff) (w 0x191430f826d1296 0x27644574c2596ba 0x1c9446785d9115a 0x309416c8d970aca)) (q (w 0x19144ea8dff021e 0x2d3c0c9861f16ba 0x157c5e380d70332 0x1a26200868893b3) (w 0x32525a7c08b1981 0x3ec68c4bc78c36 0x325615c8d84984b 0x2e9a473c61d11cd)))) (q (q (q (w 0x6ec1b643a18742 0x2e9e1798cc486db 0xbd2660c0b519b9 0xab437642f58376) (w 0x2f8e0f18be28ddb 0x206a5d6c6171759 0x294c19c481b86ce 0x242630f890894a7)) (q (w 0x37ca17ac61b05e9 0x18745d24cc58c3a 0x42c08281cc974b 0x91c4ec881e99bb) (w 0xe3c14c886693b3 0x30ce0078c329a33 0x2db26c2c73b1bd1 0x261c5b54b6d8276))) (q (q (w 0x27642068de09b2f 0x15aa6f0c0d70326 0x19044b386650182 0x6ec40f4de983ce) (w 0x30ce6288c329be7 0x91c4ec8df31bc1 0x37ce11c822a9bc3 0xa52486c6431219)) (q (w 0x1a1418f4dfb9bf6 0x31b42554dff8e36 0x30cc1b58589190a 0x252c13682d518a2) (w 0x26540cc8193021e 0x32c42c0826f0c42 0x31bc256436b96ba 0x37ec16b85890956))))) (q (q (q (q (w 0x32c4610836b05de 0x157c6f18e0716ba 0x3784310810f13b2 0x37ea177c0d70332) (w 0x43c17c894b121a 0xbbc0ce81bb19be 0x35c6f089d9048e 0xbbe0d080d793a2)) (q (w 0x11543cd843b0edd 0x1f5c30f836b8bb2 0x38323b7cde30bb2 0x34ec0e9876f097e) (w 0xbbc06b81b50366 0x1e0425f876a83a7 0x1dbe06f8aba85df 0x21f41b584af1935))) (q (q (w 0x186c123881f0fae 0x74c0da85d90366 0x14320e9c0d70342 0xd5c665436b88f2) (w 0x2ea4433490d86b2 0x21f425f879a9297 0x3086130802493b3 0xa3c0e74c3383a6)) (q (w 0x31b66fb88b098a3 0x1154642c61f19c1 0x30ce0e980251866 0x210642084b71089) (w 0x92002c005038d 0x1dbc3dc41c7990a 0x30ca3b7c79d0fb2 0x21320e9c1d31ac2)))) (q (q (q (w 0x220a3b7c87f0ede 0x1072619c899096e 0x77c3874cb184a6 0x33141078ba48e1f) (w 0x32125d2c6ff163e 0x331622a881f13ba 0xd3c66fc135063d 0x35e06b80249bc3)) (q (w 0x10ec7044dfb8342 0x331a700c455076e 0x6d47004cc78a4a 0x33140e98dfb01ae) (w 0x14dc1d083a681af 0x9a406b41d38a6a 0x12dc69540d7998a 0x225229ac7f11996))) (q (q (w 0x14de458887f096e 0x2232420c841109d 0x7ac50e4cc58a3a 0x34c469487ce9a57) (w 0x34361478d0c9a53 0x2eba698c2231a45 0x1c226fdc2d7017a 0x1ec0c64e018a3a)) (q (w 0xeb418283a69c13 0xcdc14781cc860b 0x3ec6e14e0f8672 0x27431084a89b87) (w 0x2cb2708c4af096e 0x178e53885690bc6 0x143a538cdd710ad 0xd9c7074b2d8a8a)))))) (q (q (q (q (q (w 0x4144c74dd78c86 0x15a41f08ae69c1f 0x254c39084fd0922 0x1a9435388bb132e) (w 0x1fc47c4ae791ea 0x56c0af86f69c27 0x1ae218806a9c2b 0x1e6a02bc05f00ad)) (q (w 0xba41c24e17831e 0x1c3e108870e9c33 0xa5415582a70cd1 0x32f60c48cbc852b) (w 0x2e3257cc0bd15f1 0xf540984b8d8556 0x1cf44f643d587a2 0x386e4c3841893db))) (q (q (w 0x3876432852f0f55 0x2cb270fc4b7139d 0x38864328b2d8c82 0x107a711c3e90a19) (w 0x114c6ea4e25887e 0x35b621f8d6c88a7 0x1b641c08b39063d 0xfa45404b398dca)) (q (w 0x7f60fe8c3a9bab 0x34c261dc1f71acd 0x302698c2590422 0x5846fa4d678c82) (w 0x38a60458c089c4f 0x107a715c2270675 0x59c5894e2d80b2 0x11645304b13801a)))) (q (q (q (w 0x160c2f6445994c6 0x35ac46c4a618b02 0x2fbc0e88b1e91b3 0x290a531c3b7133a) (w 0x130465c4d6b88ba 0x27964f2864e9c5f 0x2c4a718c3e914f5 0x32543584e3387da)) (q (w 0x32561368d228d63 0x63271ac4ff0835 0x75c6594e379862 0xd543b04e398396) (w 0x78418689ca9c77 0x163450e4e3d83ce 0x167410585909c7f 0x57c3794e41975a))) (q (q (w 0xfbc2104e4382b6 0x391e043818c9c8b 0x1e6a52eca5d104d 0xac2554e4985ca) (w 0x50c27c402f805e 0x392e46387150957 0x2fc2726c6e71779 0xb9450c4e4f821a)) (q (w 0x34f406e88be9ca3 0x39561a288609ca7 0x1afa4a7c94f02fd 0x23bc43046bf873a) (w 0x395e588838491df 0x2f6a5e8cbd10fb9 0x7c46bf4e59826e 0xef40fd85969aff))))) (q (q (q (q (w 0x32561378c94877b 0x1ce66638a050e71 0xb5c61581090399 0x9f44fc4a058c42) (w 0x7e460082d705b2 0x73c015825893f3 0x3412615c28f059e 0x16a44104cc78056)) (q (w 0x25d618089749043 0x16a41838a271041 0x125a183c1bb03be 0x1ac43e245a98e16) (w 0x6543d546b19a6a 0x33e601a8cf89043 0x34ca682c9550931 0x1dda699c17f118e))) (q (q (w 0xbc53147779aaa 0x319e3218c669aab 0x2c0c6d982af0c29 0x396e32189148c2b) (w 0x31c2186c2af0619 0x376272ec59d0416 0x329431d44418882 0x2c1c6084ca585e6)) (q (w 0x1e420f4b07826a 0x270e08489c29bb3 0x18f431d85a717e9 0x25e04b827a97eb) (w 0x45272fc0b102f5 0x1baa730c007001a 0x1baa053c46d014e 0x2afa236c475013e)))) (q (q (q (w 0x181c581447588ba 0x398e1218b208dd7 0x36c091809f02fd 0x233c5b5862c813f) (w 0x51442b40db8dc6 0x399604181ce96d7 0x2cc19d4e679476 0x27842104e69851e)) (q (w 0x39ae30f859693c3 0x1ae20e806b00c1 0x34042fd895b151d 0x340622a8e6a92b7) (w 0x146c42c85251041 0x39b6149823a9043 0x39aa589c6451625 0xd44f04e6f83f2))) (q (q (w 0x39ce21d8e629ce3 0x1fb273ac0990891 0x61273bc10d020e 0x4d466b41859a0a) (w 0xa0c66b4e798506 0x39f64a684969cf7 0x1f6a3d2c0ef0f49 0x99401249f393e6)) (q (w 0x1c5638a84fc9cff 0x33225f0c61b17c1 0x2e0a664c00f0016 0x32c41154e8184aa) (w 0x8e402b83ef1963 0x30e661c8aec9d07 0xc2e18583031a45 0x14ce25e89070a65))))))) (q (q (q (q (q (q (w 0x241e09b87151009 0x143a742c1df04f5 0x9272fc1531cbe 0x17c5894e8784b2) (w 0x38c4134b138456 0x8cc1904e898f1e 0x2c4452e4233846a 0x3062a580c0846b)) (q (w 0x4cc24a895502fd 0x100c5ee85110896 0x2976228849892ab 0x18da5eec9090049) (w 0x151e30385471c16 0x293a114cb130451 0x1c5447a4b1388aa 0x3443fc4e0b8286))) (q (q (w 0x44007800b0b8a 0x261c7318b21125e 0x1bac58985850c12 0x259c68e400b9606) (w 0x1fe64a98a5c8dd7 0x210a380c0810e01 0x17ac31f4b219a66 0x2c866a88b209a3b)) (q (w 0x394a35cc5850d71 0x216441787971382 0x379e30d8de69aa3 0x712729c0dd1291) (w 0xfcc0e2c3e709da 0x12ac27e822f00a2 0x1a1438c8323063e 0x50c2fb87450e86)))) (q (q (q (w 0x12bc52a887680a3 0x31044a285150a5e 0x245c6ae8d5a8957 0x21de133802489db) (w 0x3722620c51b0ac9 0xab465f4dc986c6 0x8ac5948e36997f 0x18dc186863c9653)) (q (w 0x107c1f48b52861b 0xa4a31bc433083a 0x147427d4b53817a 0x3a2e0fd8a3a9c6f) (w 0x322a746c4490b41 0x3a0a747c1e30c12 0x345c59381650bd2 0xd842e28643051a))) (q (q (w 0x89c19a4e839af2 0x7ec47d891704fa 0x28ec6b44e9183d6 0x179c2c94d6984b2) (w 0x35a411389170776 0x35e41b08e831d22 0x365c3144d698c86 0xd8467d85f90c1a)) (q (w 0x1b8c467887b1af2 0xe1436f89431ad2 0x2ad467d4d6985c2 0x21fa67dc64306c2) (w 0x20ac01182871ad2 0x35a413488549ad3 0x22026b4c28710fe 0x8c3218d69168e))))) (q (q (q (q (w 0x1f340af8d6e9ad3 0x21541288e530666 0x7ac65f8301054a 0x2a7c6bc83030f26) (w 0x28242c8858f006a 0x35e23c9c8810b3a 0xdbc20e4d6f855e 0x120c4c38d97857a)) (q (w 0x8c3c98d6f1b66 0x16446b4887b1056 0x21fc440859d1412 0x28542764483850e) (w 0xd5425544ed9b92 0x3a2c255c4ed0f5e 0x994134885512c6 0x8c143887f1af2))) (q (q (w 0x2f92276c8830c46 0x16641998c7104fa 0x233c74586291aba 0x1b7c3718dc91286) (w 0x258c49183850f5e 0x21d4132826910aa 0x21fc41584ed0c8a 0x220c3118023050e)) (q (w 0x164c1dd84aa89db 0x233c314859918e2 0x21544b183850dc6 0x35e4132826904a2) (w 0x188c143887f0046 0x220c2418cd309da 0x234a011c4551ad2 0x11aa143c5ed0b32)))) (q (q (q (w 0x2e742c940238046 0xcdc3ad833488d7 0x20bc4b589108907 0x12ae3d3883b1072) (w 0x2d82276c4010831 0x14143f287c50776 0xce45938c230266 0xd3c255475b8cd6)) (q (w 0x12d437a47938f4e 0x185c41c46f58962 0x12aa3d7c827166a 0xd741c48abd19ea) (w 0x31e419e81790f5e 0x20bc28a85f9066e 0xe26281866d0a0a 0x2ccc2ea8d630c7d))) (q (q (w 0x27c42bb86631076 0xc945f880b51986 0x1e2c26a8a1b0712 0x20cc4c7808b0d76) (w 0x20d428285030bf2 0x1764405438980be 0x164a1c4c8350712 0x1d6c0188389163a)) (q (w 0x20e4282850309be 0x233c39586ab08aa 0x33c441785650e4a 0x145430e86170d76) (w 0xd7421981c089ab 0xcf40bc84ab0a7a 0x20cc20f856d09aa 0x135635d861d0c2e)))))) (q (q (q (q (q (w 0x1c1c41d85bd106d 0x161c24b8967057a 0x20cc1d48411075e 0x8c30b88390a2a) (w 0x20ea2dec8350c3a 0x14f429f88250f26 0x20dc405898709aa 0x107c2b685d50bb2)) (q (w 0x36435d8cf10b7a 0x18742828833031a 0x140c33688350c2e 0x13542ec891889ab) (w 0x26f226ac3ed106a 0x2fac0f18b2904d2 0x2d44c08e4f0526 0x1082282c35d066e))) (q (q (w 0x2d4541850500be 0x6241ae8981066e 0x187461845058332 0x2ca41348e8c8b7b) (w 0x15741cf869d03c6 0x20b4225869d1452 0x2a0c0118709092a 0x36405a82931c9e)) (q (w 0x1c842de8959033a 0x14bc3c58a751892 0x64c3d381a1105e 0x15760cc85051076) (w 0x112c28983891451 0x28d43848495105a 0xcf44e786511072 0x14bc06c855d066e)))) (q (q (q (w 0x1c8c4b7872112b2 0x6643c58a751892 0x64c3d381a1105e 0xce21c4c5051076) (w 0xe261c4833b1726 0x1f92282ca7b14a9 0x19ac08681071416 0x16f63358a0a8abb)) (q (w 0x19ac41984d51829 0x20bc49b883a8c7f 0x20b46578e0112b6 0x20cc0bc87a70c7e) (w 0x51231fc6171072 0x18fc514882d0e0a 0x2dc30b8cf1046a 0x1f9419e88270f16))) (q (q (w 0x137c1c480230d76 0x263c06c855d0b7a 0x1576045866b1336 0x323c2f5821304f5) (w 0x2644c7866b0712 0x12e459b85688713 0x8e41c48a1c8c7f 0x297c0198cc31476)) (q (w 0xe26003808b131e 0x1c35dc1fb1439 0xeec5fc47058116 0xe2438281630eb7) (w 0x163412c4389800e 0x17c71f47058116 0x22c20f841d0e0a 0x29ac28e8b088f27))))) (q (q (q (q (w 0x63c0cd87a7105e 0x128c541882d0046 0x16c6fa8bdf01b2 0x1c142088e3f001a) (w 0x19ac41983a9079e 0x15743c984230116 0x13544bd43cf8712 0x2db2251c7e507de)) (q (w 0x11443d3882f14d6 0x30c4416818f0336 0x128c02e8df507da 0x10841ff861d0046) (w 0x20940458793079e 0x38da1c4c3890aba 0x10ac4b943cf8276 0xa6444544a3884e))) (q (q (w 0x4b401d44d58c82 0x107c10680910052 0xebc31e83df0b2a 0xa630b84e10b46) (w 0x1bca01dc61f12c9 0x3732048c15102aa 0x4b61568211047e 0x34c2106c1f912ed)) (q (w 0x1bcc14488a10112 0x7e4600820d051e 0x13865e589ac87bf 0x38aa1efc3df0075) (w 0x41408586f31c86 0x8446e6455d87be 0xb2c1668cd08e0b 0xb3638281df07be)))) (q (q (q (w 0xb3417982fb1b99 0x1c1645f8380859b 0x62c048805519b1 0x34c40968cc70666) (w 0xb2416588a10c8a 0xb3411181e307be 0x1ebc09683348f5f 0xf7c16482cd0446)) (q (w 0x331c02a86f2825b 0xe0a164c3df04b2 0xd5c43082cd917e 0xcf4450823f1992) (w 0x1bcc02a81330fb2 0xcec16481ef03ee 0xf7c73480d90aba 0x218448787d883ef))) (q (q (w 0x30ac0368c4f00fe 0x7dc14482cf04b2 0x39a406c88a1067a 0x15461541f787be) (w 0xcd419c82cf04b2 0x26b20fbc3df03ee 0x341c37982c98106 0xf7e1ef8cc7025a)) (q (w 0x19ac1ef83271a1d 0x338a0fbc12d03ee 0x187c16883df93ba 0x4b422a82231142) (w 0x29ba096c1f903ee 0x44437941f7944e 0x114457b455d8212 0x125c6da87ce8f5f))))))))) (q (q (q (q (q (q (q (q (w 0xb8441e482b8532 0x269c42b4875909e 0x222c0a1884c9107 0x234e6fe8c0c917f) (w 0x174a488c6171b65 0x35a2e9c2450cbe 0x2f3c18e465f8c36 0x164a48cc6d512de)) (q (w 0x24ac6f043b5876a 0x25961418d3912c7 0x125c4bbc94d143d 0x12fc4dec0e31337) (w 0x28562f5805693e3 0x2f5250dc33f03a9 0x187468a4a278166 0x29ae0d18068946b))) (q (q (w 0x48253ac0b91b41 0x34145cc4a7b85be 0x186c0fb4a8381de 0x13446ba811483ef) (w 0x99412f873a957b 0x166a584c28915ef 0x34022cdc3831242 0x24866288033059e)) (q (w 0x215258ec4b90ed5 0x115461a4b2996d6 0x452167c2cf0c36 0x273259acbb109ce) (w 0x26d22b7c41f0ade 0x336c44a49b58102 0xb3e167881e966f 0x18ea106c20d1241)))) (q (q (q (w 0x370238bc7171956 0x2af431d492189b6 0x2d865e187d0957b 0xb3a5b5cc4510b1) (w 0xbec689420d841a 0xa2610682890e76 0x392a167c7091115 0x31225c9c4510a36)) (q (w 0x13945374bc3896e 0x38c24b4a6f85fa 0xcca5eac4b9179f 0x16c4d64bdf847e) (w 0x4a467e856e97cb 0x2e340bb8a529857 0xd743218b491302 0x10742bb840682ef))) (q (q (w 0x100c60944079172 0xcdc20386891676 0x96c6458c4d0556 0x31f2203c64306ba) (w 0x3352344c0d705f2 0x73461580570342 0x9642b78033076e 0xac7324a538252)) (q (w 0xaac31c83db14a6 0x2f1c65680b5194a 0x197c06b82f903f2 0x107a31cc68904ce) (w 0x1f621ffc42107fe 0x22544268abb0342 0x258c55d46898f72 0x18e631c881e92c7))))) (q (q (q (q (w 0x35ca529c1a11a05 0x2f1c16a80b5138e 0x271e31c80d705f2 0x2cee17c82ab1ae5) (w 0x2d2608a849d1345 0x62408783d309d5 0x261c0948a531692 0x10725a4c2f91396)) (q (w 0x4140468c2b857a 0x182c4c38b49001a 0x16740188c9b1ae6 0x272c1388b3b05a6) (w 0x9b46724b3b85f2 0x35c59d82f91396 0x1dda4e3c639138e 0x271a177c07305de))) (q (q (w 0xc1c06b47778cbe 0xc1e31c87770cbe 0x18e418381bb01ad 0x343a183c63904d2) (w 0xbe44e5825b0512 0x207c18380d70c36 0x83610682d48c73 0x197e17c861b178e)) (q (w 0x2f64529812905ed 0x330464d8d73101a 0xd5c13489c908aa 0x7cc16982f519ce) (w 0x6ec32f826d0512 0xc1c30d82f91396 0x10ec53041f38c72 0x35e0f980d68513)))) (q (q (q (w 0x16820f9c54117f5 0xa4a17ac437075e 0x78c63342f7971a 0xc1e60985d105f3) (w 0x83630d820d05a1 0x18e61cf84571775 0x1aa232fc61718c9 0x289c0c646a98c32)) (q (w 0x271e6ec89a28eef 0x35fa07fc0ff1b85 0x18741de49c98c2e 0x294e3218a58877b) (w 0xa2514c6451451 0x19145554029886a 0x2a761788a9c94b3 0x270a2a0c5411acd))) (q (q (w 0x187c27049c38c42 0x7ce32081f289c3 0x151a30ac6170c29 0x186c65244db89b6) (w 0x2aae30e8d548a8f 0x2aca1d2c3a50c71 0x14e40e9463994c2 0x27c617289f083a7)) (q (w 0xbba530c05517c9 0xc1c2e642ef82fa 0x173600389c6860f 0x29a4e3c6171c81) (w 0x123441540a78726 0x114e1c984529057 0x2552559c61d1d01 0x1914719440b8816)))))) (q (q (q (q (q (w 0x298e30e8a6292ab 0x36aa4fcc61f13f1 0x9144f74b3b80e6 0x2d2607c8c74848b) (w 0x1f125e3c4b70ac5 0x24743e84a339466 0x17e4529491d8f92 0x1c7028bee97cb)) (q (w 0x2ffc58f8bcb076e 0x22e401b841c97f7 0x311609d87b2806f 0x313e1ae8d8b1b09) (w 0x21e63e788790fb5 0x446088810903b1 0xf2632cb8d0e75 0x1212633c131035e))) (q (q (w 0x9740124c758426 0x31f651987da98f3 0x22c243ac8751049 0x326e41b886105c2) (w 0x5ea652c2e111f9 0xd54428474d8e9a 0x1e82657c9b30f52 0x399c12c4cc196d2)) (q (w 0x2b6e1a28ada998f 0xea420e806d0309 0x15a668ca910876 0x5743f64cd38876) (w 0x11544694cd582c2 0x263c08681070fda 0xf8415a4cd9804a 0xea452e42b590aa)))) (q (q (q (w 0x256438982b50842 0x22c28d85670e42 0xad642a80d9004a 0x1e3c43181271221) (w 0x297625784b9096e 0x14fc5678d2b0585 0x1fb2673c1c1046a 0x339a5a4cb4913fa)) (q (w 0x32f44138b4916fa 0x250424a83ed0896 0x1c841d486cb12b2 0x29742b48aaf0e56) (w 0x336442a82b510ae 0x17544308987087e 0x108c42e898f01b2 0xad62af80250116))) (q (q (w 0x20f450e81eb12d1 0x312229fc53f159e 0x215425c8bd512da 0x330c1d487ed14ee) (w 0x2eec43282b50b42 0x22c123885d131e 0x58c35d8cd494bb 0x29dc42a4b7d8116)) (q (w 0xea43f6870b17aa 0x14fc2d08cc30d92 0x36443287ab056a 0x2df44c78bbb14ba) (w 0x217c045824710ba 0x14fe1cf88590f1e 0x1c842b48423186d 0x215425c8b5912b2))))) (q (q (q (q (w 0x112c22d84570fda 0x14fe42c878f0a7e 0x22c20e8cc314cd 0x209c29f846294bb) (w 0x1fb44c78cbd021a 0x2872533c08b1852 0x58c284c5090e06 0x22c61487ed14ce)) (q (w 0x70415a8e208e07 0x264514893310b2 0x297c661885f143a 0x91c42e898f1692) (w 0x22c35d4a298116 0x702514ca2902c6 0x297e42e80991266 0x21740e0853f0c6d))) (q (q (w 0x5e470788271692 0x290c322808b0eee 0x299e5148cd50fda 0x2a2c11d8b811d09) (w 0x16845338539033e 0x88c0bc85d314be 0x287432287771486 0x22c5a4885d04b2)) (q (w 0x33544c787ed016a 0x16342d0423b9452 0x290c53389330cda 0x28a43f6885d0c8a) (w 0x1e4c33645d38476 0x29523c9c50f1266 0x74c431841d1baa 0x246443085fb0876)))) (q (q (q (w 0xd3c16286c50baa 0x1e4c32088650506 0x22c42e81950f56 0x335442f898f01b2) (w 0x16a21a7c83d104e 0xb142d086c90752 0x19044328283056a 0x16a64c780d9048e)) (q (w 0x17541d78a4d10c1 0x12e42d4869d074e 0x20f41a788590a7e 0x215411d81eb0ba6) (w 0x29dc3c7885f104e 0x33543f68b491c1e 0x8ee045885d1452 0x10ec1a7c5d510c1))) (q (q (w 0x2d2442f87030a7f 0x22c61487ed14ba 0x142411d45a98476 0x22c0b18cd502c2) (w 0xad429f88588477 0x3054320885f10ca 0x8ec2d483ed0e02 0x8ee045824710ba)) (q (w 0x1426162894d0931 0x21646be8a7115dd 0x3a240c7819b0f56 0x1bfc42a84510a12) (w 0x108c0f585890b16 0x108453982590752 0x209c14188570116 0x162e13e803a8a7f))))))) (q (q (q (q (q (q (w 0x8da2d4c129131d 0x8a11bc481116e 0x12a204ec09d01ae 0xbac3ed44a989b2) (w 0x43c68445d38f0a 0x261c7168a508e07 0x195c31c4793875a 0x2aa43d14a298bda)) (q (w 0x167411b8bb6949b 0x1f5449b89ab14a3 0x297e49187c894bb 0x1e8c3ed87cf01ae) (w 0x24dc5458a5d0fba 0x117a52ec7d50a92 0x11ec5438279126a 0x24a44c94a679516))) (q (q (w 0x1ce614187389253 0x6cc22887fd0f09 0x1f24533811b0f9a 0x281c315837f095e) (w 0x2a2c3e78a5d0f8a 0x1d9446787670dce 0x29443ed85150ed2 0x1f5449b87dd1356)) (q (w 0xb940d9878486ff 0x1d963ed87c518fa 0x1ff23e6c2690f85 0x1f343e44a6788a2) (w 0x29443b2837f06aa 0x24dc3ee8a5d1356 0xdfe3ea85490f46 0x1d9630d82fd1ae9)))) (q (q (q (w 0xdd252ec23f17c5 0xab4321827b0356 0x18cc3348661070e 0x160413c43878426) (w 0x24dc1c389210ae2 0x168c2ce86170b02 0x18ce2178570870f 0x7741ec8bf71931)) (q (w 0x1ac449f4a7183ca 0x20f249fc2351cae 0x14fe0cd8e570a7e 0x1d360db86b10e99) (w 0x69c09880d91641 0x1754425474d8e9a 0x28bc4564a77909a 0x2182543c85f106a))) (q (q (w 0x17543dc8c9b0eaa 0x1b7c49f81a7150e 0x1d3435388bb0d8e 0x13523a6ca771356) (w 0x13563ce88b1097e 0x20d445689f10f35 0x1b7c4ac84d50baa 0x29dc3a6819b0a7e)) (q (w 0x7ac011830f007a 0x96c74583a90822 0x207c47185910236 0xe7c23e84db0912) (w 0x9040f281dd03c6 0x190433f89390472 0x18cc538809908aa 0x90c33486670ae2))))) (q (q (q (q (w 0x15c40f28279047e 0x35c48482768473 0x19a43198a710472 0x90c2b8809908aa) (w 0x8e62b8843b047e 0x8e40f28029126d 0xce453a83348473 0x12265a5817e84ef)) (q (w 0x1a2a26acdbf1059 0xe406283ab0dd2 0x48c09284710536 0x2d5c35380a90d2a) (w 0x49201cc4bf0306 0xe4353801b0d2a 0x12fc06e81210306 0x164531401b85ca))) (q (q (w 0x18744728935083e 0x2a61a188c28073 0x25644a188e10929 0x20bc66b87d08537) (w 0x136e1e5846c88e3 0x40607b81010fd9 0x9229fcac71be9 0x85c1ee46338112)) (q (w 0xf762fd8c18842f 0x1a5643085d510bd 0x13f23a6c26b0049 0x187c0fe48e18286) (w 0x23960858e4683fb 0x1fb20a7c61f029d 0x124249cc0d703fa 0x1cc3ec493f896e)))) (q (q (q (w 0x8546714a718efe 0x29d62c082d505ae 0x1f6445f89310f39 0x23f445e88c69553) (w 0x2c860038c3a95df 0x386a507c02b141d 0x12945fa847d07d6 0x1825a4c6191396)) (q (w 0x2b1c1f5806700ae 0x77c53c406780f2 0x2d2e0fd8d0a94f3 0x8562c882151965) (w 0x1c344ac86e71341 0x2d5e2ea87b69343 0x32622cac3b70b29 0x2ffc606821311a6))) (q (q (w 0x30d25bec10d0dfe 0x2e72497cce5125e 0xedc37f8b1f0bd6 0x3a40188a7e973b) (w 0xe9a53fcb1f17fe 0x2ede1db8c1f07fe 0x1d825fbcd7d0f6d 0x1bda3b0c8391622)) (q (w 0x7ac58f4c298c36 0x9a42ea88b09877 0xb1265ec21d115a 0x7ac06c8383128e) (w 0x20e2661c259131e 0x1f6c0458cc3135a 0x87410c8cbd10c6 0x213c18c831b0266)))))) (q (q (q (q (q (w 0xc66321897e843b 0x3745ed82e515a1 0xbac2628ae492ff 0x2b9626285e295a3) (w 0xb0a5edc26b1815 0x24ac6ee4c0b85ca 0x1940e24cbd9bc2 0xc8427d82310086)) (q (w 0x1a7c36a899702ea 0x19625f8bce8087 0x71617e861b05a5 0x2782118c2a50075) (w 0x2f22190c42100be 0x2f9a5e7c1f90c3e 0x95458f4be7875e 0x2ed42b44cc391ce))) (q (q (w 0x22ec4a98721092e 0x128c2b44cd58d4e 0x1b9454c87270a4e 0xe1a293cbbd068a) (w 0x134420f82390aee 0xedc37f8ba51566 0xc4c42b423988aa 0x188c2ea890a870f)) (q (w 0x35c129880e9217 0x217c15c890a9567 0x107266cc0d708aa 0x33646598ce78bd6) (w 0x38bc5598a1d00be 0x115448481f90c3e 0xf7a02fc0d7101e 0x115442e805f0446)))) (q (q (q (w 0x219202fc0d7101e 0x345c32284bf070e 0x2cc26f88630f1e 0x1cbc17982f110aa) (w 0x89c6308a0503b6 0x2a12178c2d901ae 0x35c11681d901ea 0xbc44848215142a)) (q (w 0xec68880330982 0x115473783a900be 0x35c30f880f03f2 0x203c164805f99b2) (w 0x12fc274421581ae 0x41442a878f0f92 0x8540ed810901ea 0x218c659825f18be))) (q (q (w 0x31d40fc8e6f0752 0x1b422a84e10c3e 0x35c407805f135a 0x115442f82b91216) (w 0x2bdc1a7405f81ae 0x17c600803b054a 0x35c42f880f10ba 0x85612a802480bf)) (q (w 0x11543cd8b1f0bb2 0x132430e84cf176e 0xbc63738e568593 0xe21c3c39f0f25) (w 0x130621d83df876e 0x1302267c27d1a21 0x17543cd44c18592 0x13043c9c79d09c3))))) (q (q (q (q (w 0xbc4ce8ca68983 0xc1a017c48d0c42 0x38343c4480f95ea 0x145c28c89728f13) (w 0x9a41ae8c5490ab 0xd746c584069217 0x313c4858ab504a6 0x101e321826904c2)) (q (w 0x35c203822305f1 0x190c1b6881e880f 0xd74645490b880e 0x2faa4cec6430376) (w 0x18245e284831b22 0xd7432180d7133a 0x16424cec90b080e 0x389c1154ab38c2e))) (q (q (w 0x38c41b4ab59846 0x6c2744af58f3a 0x14545f2401b80e6 0x322e1148c2297cb) (w 0x64c3d38e01105a 0x325c485840706ba 0x329e4ce80d70046 0x14541378c650905)) (q (w 0x1c844798565106e 0x1f1454d81831176 0x362c3218771194e 0x325c485840706ba) (w 0x329e4ce80d70046 0x120c04982ab18a9 0x9c44d44cd98c86 0x329e06b8407194e)))) (q (q (q (w 0x5da4d4c0d71351 0xea44168a910452 0x313c54d84e90fbe 0x26a40d0826f0f8a) (w 0x8c64b890b080e 0x35c653882f0f16 0x329c41781b5133a 0x14746c9417781ae)) (q (w 0x20b43d381a1105e 0x3643588ab50326 0x1f8c485835d02ee 0x8c4ce8c971052) (w 0x5de06b84071016 0x3362405c29b0e41 0x101c4ce89a986ba 0x2ad61388a9b9216))) (q (q (w 0x2f965338be50e11 0x1e144f987d10f9e 0x33666d787de994f 0x6e66c801b0ef1) (w 0x6c3c08de51119 0x51403988d48037 0x329c00d87950ed6 0x6e4012816b1036)) (q (w 0x35c48584070046 0x267464f8ab502ee 0x1eec5f287b08037 0x20547008b308373) (w 0x6e60c981b91c02 0x6e43c18e010f29 0x9f424141b98326 0x333c38686cb0582)))))))) (q (q (q (q (q (q (q (w 0x190c01181b9145a 0x35c485840706ba 0x6c4ce8c9f02ee 0x101c1ae801b1916) (w 0x38c3c4401b9216 0x35c20380230036 0x14e461c401b82ee 0x1e5425f888c82ef)) (q (w 0x6e624b849908a2 0x77c632856d02ed 0x267400d80c11b16 0xd74203890b0906) (w 0x35c2418d990c86 0x242c203835d0c86 0x267448589a88037 0xb3a00dc4070036))) (q (q (w 0xb3e44a8af511d6 0x16642b2862d112d 0x7ac2c988cf0e42 0x253c1d486a71176) (w 0x37a22b6cad715e6 0x7fc0dd8dbb0762 0xdbc1058c4f04ea 0x6640d780d7034a)) (q (w 0x6c203835d1216 0x36ec1da8de883ff 0xf5411b8c668417 0x179c2c9820b12c2) (w 0xcbc5c682a919f6 0x6ec1378c4f0906 0x6640d28d8b01ae 0x242c17f864303fe)))) (q (q (q (w 0x2a6c00d840706ba 0x120463341ff88aa 0x1c2aa86bf023a 0x32ec2e28df30452) (w 0x3194155828d0552 0xc6440f826f192a 0x6cc0cc81ff1302 0x242c00d81a505fe)) (q (w 0x190c1ae8d8b080e 0x11544e3401b81ae 0x16146de41ff81ae 0x9d606e84c08417) (w 0x143a17fc2ab0521 0x3743c643198a72 0xed621d841c8763 0xdb6321836d0905))) (q (q (w 0xc7a1eac4510a11 0x373a140c3470502 0xd1e07781431ba6 0x241a13ac2750c5d) (w 0x174209440788a2 0x120654b83b70dee 0xf8428e8cd1112d 0x22c42288ca30912)) (q (w 0x1a944cb88ad0baa 0x220441c80ef15e6 0x1eec4468a970076 0x56c0a881650fb6) (w 0x155609980b30172 0x3bc57987f90d4d 0x223421088390752 0x20c02e8a611102))))) (q (q (q (q (w 0x1bdc24087db02ce 0x12060998e8b1c2a 0x225c39389d515bd 0x66c3728361083e) (w 0x9641c18dcb006a 0x8fc70a814d02c6 0x15540bf87db169e 0x8d4431833d0266)) (q (w 0x16bc27b4035921a 0x25bc32886530bde 0x1b7c3708ceb0e26 0x8fc6e5838306be) (w 0x22344868863067a 0xd419d88ad0c8a 0x22ec4a182c50586 0xd8415386df116a))) (q (q (w 0x8fc0f58ccb0706 0x2434431833d04b2 0x243c3ed40359072 0xd40a6c06d0116) (w 0xd64868863067a 0x218c01a814d1359 0xcca01ac33d121a 0x22437b8555051e)) (q (w 0x53601a89ad0106 0x332c2ea825f1161 0xd419988ad051a 0x192c2da84f68c5f) (w 0xe0c22885f50bee 0x9a45ce88631102 0x1cfc36f85d51162 0x1b2436289430e32)))) (q (q (q (w 0x18bc66381eb058a 0x1154456814d1072 0x190c45a833304fa 0xd419c8645111a) (w 0x2247388a3a806b 0x12062aa8480829b 0x31c45934035806a 0x84c036890f067a)) (q (w 0x22942aa8c8d10c6 0x1f6c6a580890dee 0x22022facac30116 0xcec07780bd157e) (w 0x3646008c711072 0x1f6c10882130bea 0x22437b85550116 0x17d60f88d4b1586))) (q (q (w 0x18be44080ef0069 0x3640778cc31101 0xc9c6888839006a 0xc9e22a85f5114a) (w 0x2fc405e8abf0c5d 0xc9c68383331072 0x155400680090bea 0x332c12d830e864f)) (q (w 0x332a187c28f051a 0xccc156862f847e 0x15542fa8327061e 0x63406c8034861f) (w 0x17d418787db0116 0x2d0c317430f8aaa 0x17d42aa830f164e 0x2d0c3178338861f)))))) (q (q (q (q (q (w 0x1bda193c4810bea 0x17ac64c414d829a 0x1f6a240c58f083e 0xd406c80ef1316) (w 0xedc44081f91072 0x17d433584550902 0xc3c0a6808304b2 0x94c01ac3270c8a)) (q (w 0xc3e2a58176829b 0x1f243ee88fd0f8d 0x1556228892c864f 0x17d60a18345063d) (w 0x18be1f68bab1bf1 0x213235fcd9b0ee9 0x22c473476b91de 0x1e2666288968eeb))) (q (q (w 0x58c00383b917f1 0x41c4c743b998ee 0x205622a8ba48ff3 0x25d4626481b84d2) (w 0xedc60f8bb7139a 0x68422a819d16fe 0x9a440d86190116 0xee40af8e289037)) (q (w 0xee471448d582b6 0x23be1708e3a8773 0xee646a87f90771 0x282a3fccc7b0fc9) (w 0x241e1dc88d51c26 0x1e742fd8be90069 0x1e543d085d50b36 0x11544a4879b0f2e)))) (q (q (q (w 0x218c11a86808b37 0x2fa443046818f1e 0x217c362896f14b6 0xacc6b9834e9217) (w 0xb64199823f19ca 0x242c16282c304fa 0x219442c88210d02 0x166c42e885f10ae)) (q (w 0x2b0c4c580fd01b2 0x384c40d864308aa 0x9640f5864511aa 0xee403f8227120e) (w 0x2c9452d88368b37 0x146c370876112de 0x20b441d882f0706 0x3f42cd8827106a))) (q (q (w 0x384c40d86431316 0xee4483864511aa 0x296c6b1830c8b37 0x1b8441c896f09a2) (w 0x1e9c1c189230a4a 0x209c41a882d1076 0x162438b84a48d03 0x1344161830d05b2)) (q (w 0x2df40f584551216 0x252442b88651042 0x166c0ca84c10d02 0x3f406c85bd001a) (w 0x190c22a8ac31316 0x235470986451036 0x89c483825903d6 0x29e2252c3b900fe))))) (q (q (q (q (w 0x11540cf859b91a6 0x347098c571036 0xee411384a5067a 0x6442cd45bd91aa) (w 0x209c41d83550f4e 0x241c22a86431036 0x384c252833d18ae 0xee4113800d11aa)) (q (w 0x35cc2ea879c8b37 0x1a064a48e570f36 0x219442c82b51819 0x250c36f868110be) (w 0xa942de859b058a 0xccc62b827d17d6 0x9640f584a5067a 0x36407e89070c86))) (q (q (w 0x89c03f898b1c26 0x206c46a83b9001a 0xad442c43b9848e 0x3034534843b00ba) (w 0x217c43282470d2a 0x39dc3ba42b580fe 0x262215ac85d056a 0x2524260414b8296)) (q (w 0x2e8c04c81eb0892 0x2c7c1ff88d307da 0x3f41db8a690b42 0x1fc30e898901b2) (w 0x129402e8a68894b 0x8e4224405d80fe 0x234c1f68ba30132 0xedc53485a107fe)))) (q (q (q (w 0x38a203fc07f0c3a 0x17608383bd00ba 0x199c33285c50ad5 0x12dc446423983ce) (w 0x32c0bd44a5910a 0x19ac1288c348ad7 0x16f63358d7a8b37 0x1d8633585e70b21)) (q (w 0x36d240dc0d502f5 0x32c2410c0d90076 0x27bc218840300ae 0x17945a648d3847a) (w 0x15a2f2c51d096e 0x234c321822d0aee 0x15c11648d3847a 0x304c2e784090c86))) (q (q (w 0x13c211ec23d11a6 0x305c16c82fd057e 0x19ac527863b1b1e 0xb6426145cf8c86) (w 0xa0c15f803d058a 0x324074896b1192 0x14d465981db153a 0x326257839d0cd6)) (q (w 0x322074cd591111 0x3002064c4af0b9e 0x1ac468d8c9f05e6 0xa6425785710192) (w 0x36406f86c712a6 0x50c47a81850d4e 0x31d44d580e908a2 0x27440f8a770116))))))) (q (q (q (q (q (w 0x1904321866b126a 0x172c22a86550cae 0xe8c01b806d15d2 0x100c20c83a90b06) (w 0xc246a740c98812 0x11440c28d3501de 0x9ec04e814301ae 0x31d449a89ab1966)) (q (w 0x29dc074808b1192 0x1b422a866b103e 0x3240f584190752 0x100c2e58409006e) (w 0x190432185830746 0x190407440378caa 0xdc12185d08193 0x15dc45b8668806f))) (q (q (w 0x33e45f8881f1362 0x165c16a82d1187e 0x90e32184550cd6 0x81c27c8a731a51) (w 0xb5628a8551116e 0x50c12c808b1355 0x32418e89930432 0x190c53b8283103e)) (q (w 0x8f435980368433 0xb5410c833d0cd2 0x190c40f8a7701a6 0x265c12180c90c82) (w 0xa6438687070d0a 0x165c5c586310752 0x114425784551566 0x306c0648643013a)))) (q (q (q (w 0x1d4a01bc6230cd6 0x18d42c8421980da 0x2c7c22a866b006e 0x1ebc498403788aa) (w 0x6840d986b08487 0x6840cd823485ab 0xe764c886688613 0x2c6401186b112b5)) (q (w 0x10d40ca882d0f16 0x15242a6853b1076 0x8d441c88330a9e 0x34c52a8b628813) (w 0x130c0d684088987 0x20cc5a081a70052 0xa65b1843b01a6 0x169c2f688b70015))) (q (q (w 0x10262e381e512ce 0x171c204823f0ccd 0x10263208a5d0c82 0xf5c5f18a290cd1) (w 0x171c1bc837307b6 0x31721bcc1e31472 0x15421b2c1e306ca 0x261c1ce43d79806)) (q (w 0x171c334860703ca 0x77412f8bac873b 0xdcc1ce800a83bb 0xe762e381e507ae) (w 0x2e045ba437986f2 0xf5c0f2855087af 0xdcc5f1866b08aa 0x236a261c5c7073a))))) (q (q (q (w 0x69c21188451082 0x20f443a878d050e 0x15a45c7862689f3 0x1d3c3a18727096e) (w 0x63c3cb454d8e7a 0x23b42a68a550fa2 0x13e460c87450d56 0x9b41b282b914ce)) (q (w 0x19a41ce85f906f2 0x12342e383730986 0x221425b88da86cb 0xb84143842314aa) (w 0x9b4204836510ae 0x130c33485f906f2 0x8a1b2c5c706e6 0xde415c83650236))) (w 0xe740f1861308fa 0x171c1b984c30cd2 0x6cb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338782651207984607975840436797446),(5,139104932995288),(7,1026919682631073931),(8,1026919682631073939),(9,80273610948714),(13,139102583791803),(17,14362787926),(18,1425454),(20,123707273224246),(23,7969961814377792397450),(26,1116995523670524024),(27,9335183041708808675494),(28,118761685909702),(29,100617260753046),(32,2535548817783202240660741470543901),(33,69288159443515199456957111334787563537),(36,292766965087789082),(37,8855446083206707806350),(39,262472608174237058549099806754),(40,262472910368757925716926251039),(43,13960044683),(46,68312241696395599576309815),(47,12281446446),(50,12618117929805699014681),(51,114362967793803),(53,4888560894246006704862676496007307),(59,163421989087055435124835434502),(63,9335070433022064189579),(72,8855279414832968810608),(73,76473708756653132450529452),(75,8855378513267365576845),(78,14362820694),(79,86448526675474818955157523),(82,33853797089749560520400902),(83,2028471242300489109506482273075206),(84,157784281145373),(96,9335178537559492665549),(100,139105067204698),(102,136903694557337),(103,9335174032858675609781),(104,16711958729),(105,14564114486),(107,1581239),(109,97025189417681388663668792),(112,16980582619),(114,117570471175457090184601610),(116,16107913306),(117,70426090750056705800208439),(127,824242854582894622),(128,7932964726946336424000),(136,968374536809668746),(139,963870386419859607),(141,14497276114),(144,2066283061724846432270),(149,73752481730198266766049433),(150,1080966727188471920),(162,1540281106246066198),(163,1825580289944514897476308764278790),(165,788217356501565579),(166,1116995523670302840),(167,15168102535),(187,9335079445721964478668),(194,26297162157915291007500302),(220,103372308143979641864503318),(221,139104932995265),(226,1121496924475826326),(227,9150666048727602757678),(228,3579078221850571399197),(229,91819019944070),(230,94018043199622),(231,98416089710726),(232,124804368777350),(233,1085492869623161051),(234,14905419600110310195234),(235,92918531571846),(236,95117554827398),(237,99515601338502),(238,1121528813534494893),(244,23757406307),(246,1324083581899038726),(249,139102919508173),(251,9298280537012527620276),(254,1499271),(255,136905372475566),(259,1026942225639629000),(261,134702188298408),(262,1121499123901980838),(266,11208351790),(267,128102769434758),(268,13288218639),(270,9150422796064212107291),(272,1621357445551554600),(276,986405977816662187),(277,95669055742090),(278,102266125508746),(280,833266548525621398),(281,1414190210337841178),(282,1116998272919207993),(283,8892375604000712237256),(284,76473782548150619974631605),(285,986393883255758912),(286,16846266539),(289,4464521941234638602265),(290,138554371571901),(293,2398346977998631288847),(314,1013393482733314071),(315,619035913036677173053786128527),(316,125359426797777),(320,1414162722144362522),(323,72846488431799449416114232),(324,16175112417),(328,102266796671155),(329,100067639189650),(330,9335115471767855325330),(331,102266796662930),(332,1540281106246066246),(333,124825907809688310046449686),(337,14020966716625669070901),(346,9298127392634360291392),(350,1135039612819472587),(351,1396148323836420134),(355,1116998273120755879),(356,1013429227599626264),(358,292766963208503318),(359,4868332967907173238595727684993111),(362,1013427576856035351),(375,614082942625356764696279244815),(376,1950194990308327489),(378,132504641462431),(379,9335178522162370076818),(380,1139513522277163178),(383,134702658142387),(386,76472970792329436978536602),(387,1080994216388550838),(388,1117016414861123641),(389,9187505471138766872729),(390,616568497062287809880083726488),(391,1139536065151606992),(392,1116998273120780440),(393,37783396384898949862441016),(396,9335178524913632428186),(400,119860056383630),(403,96723363592976877230686238),(419,29622040279825436784189454),(423,131954281111616),(424,123617277192009961460531234),(425,20771215915288153484462613428554760226),(434,9335137963925522292791),(437,8117553800061904306330),(438,76473450290566918030377134),(439,12215181455),(443,1135012671898730652),(447,1013431425616298014),(451,1085492868951908491),(452,1112489175263993910),(460,135255500832903),(461,14794739153262386675778),(462,1139547611097047197),(464,138554640179401),(466,1139531116678127770),(469,179225227747334),(472,6862873374452841963543),(473,136903829151945),(474,132506252296334),(476,118210050777247),(478,124259243778183),(483,112443752373287389384572978),(487,12765583798203610259485),(489,138554639982734),(490,27506272444983853027999766),(491,1108018015323832521),(494,111830250545357214578073655),(495,14497276112),(498,12765628834200420605963),(499,1486246156249423882),(504,1414215499172503607),(508,1026944424864317652),(510,29319808829440772280672285),(511,13758939278),(515,3357699275268341096477),(516,139104395944109),(517,619041656578099494820908359702),(518,16980336823),(519,1135039612819472525),(521,111063963394187),(537,125358554357905),(540,1026937276897755275),(544,1139547611097473229),(545,1026944424327389329),(546,8892357587952868196564),(547,1085466477988134942),(553,247614305056154502556540813318),(554,227),(556,74357350635025433149751443),(565,1044959372324159670),(566,16617236399593237087901235419493253126),(567,1950108670390165518),(568,554652149554246349471216975898),(570,120410952876179),(576,9150693070326373613710),(577,9224218816401005461676),(578,1108013066850001065),(580,3394610782210705539094),(593,117269494288329120636485649),(594,9150593986729276547159),(595,120410953351373),(596,9187586552427283947670),(597,623996741465752980966154403894),(608,123709487775768),(611,2434136767347830231678982132613144),(615,101167352111155),(618,8043618185727237677083),(619,1026940026482163865),(621,136128400686889749762659555718424179056646),(622,12214255663),(623,75564800543955386132258950),(624,10201473048),(625,1026944424662892697),(627,1121521666105114777),(628,3247018808625449869326),(630,121509995192518),(632,819754099772031030),(642,8892357587952868188364),(644,26297162157928486757777430),(659,7869884441453394024629342755577873),(660,123314123386407213708361757),(664,2515266406971510306941989988876316),(665,168796671290074395025922142542957067337753),(666,74961665921321318558793817),(667,9150666047630171045977),(671,114359880827019),(672,1139547061341610189),(675,1121515066753458342),(676,1026944424931295389),(680,1139536064882999453),(681,4612231002365173915704),(682,37783211917457661534396445),(683,1135030266232520860),(684,117570471193471488694116358),(685,1112509519048122522),(686,8855405529915917942896),(689,4464634536726975152184),(693,66497856869814173953056908),(694,337597663219939438413857845279017801039894),(695,1080983220869267598),(698,1621353595046060072),(699,1941713),(701,206716307021912),(709,100617059221555),(714,135255501234342),(717,9261387053815729348779),(720,114362498277535),(724,977377337078399129),(725,1117024664621220008),(726,132506319249577),(729,23018872888),(732,11585037204685372932122),(734,1130531064986853547),(735,136905372655821),(736,4612231002365173923896),(740,14631510217),(742,936857585822449803),(744,131957301805228),(745,9150296712868308394014),(749,222108865871918),(753,4464621025927824416824),(754,4464548965035184537629),(762,94905288935630121780789279),(767,26106216547),(770,1108003720128569491),(775,138555110105300),(776,138555110105268),(777,136355885252788),(778,1135044011470029011),(791,8412701701392093651083),(793,9597673518),(795,1026941125791981710),(796,1135039612819579088),(799,3579078225699868450838),(812,12215238710),(813,3579082725450198769693),(814,16443482301),(815,136904365695145),(823,14351864145614343323654),(824,11843201539279130345503),(825,14499438098204019736582),(826,16912449583),(827,14315123789751604543522),(828,14942159955973048975366),(829,15089733908562725388294),(830,61479310120980861581227729059322331170),(831,1139540462862303419),(832,6490975243525008802935924676935702),(833,3514655),(834,3547451),(835,1860019085455581206),(836,708174245141695362744783208470),(839,3318037),(840,3350805),(842,16107700288),(843,3514649),(844,3547417),(845,20871389240),(846,1126020317460406426),(847,3416349),(848,3514653),(849,119861331779735),(852,1121530462063755417),(853,3547423),(854,14499591230488700059682),(855,14499591248083033849922),(856,963870386419859479),(858,1751925546499235846),(860,1139547611366039761),(861,837765747488931975),(862,3383599),(863,9150449851753615007760),(864,203421664428114),(865,1445687919737495574),(867,3449143),(869,3547447),(870,2434136759790973803798492227059736),(872,3350841),(873,3383611),(874,3416379),(877,13872496542762679066649),(878,711649014735487006),(883,3547457),(884,3187015),(885,9335151504965135564988),(886,103916131229846),(887,123709823778905),(888,14942313105852063088706),(889,1080944184179867760),(890,123314123386405015691821122),(891,1116972981198831736),(894,3187019),(895,15571108055),(896,120410483187851),(897,968374535332282392),(898,2398346976348290105366),(900,3579082731499056455702),(901,3514711),(903,1107987775196881065),(904,9113533846158822236303),(905,3383643),(906,1292583126337929242),(907,9187586554076618752146),(908,3514715),(910,981904030208016530),(911,66499000716595771439530130),(915,3514721),(916,9335043413625940902090),(918,1135039612819472588),(919,1107989424464371878),(921,1396207697397170198),(924,4612231004014038671389),(925,1026919683100868776),(926,3383667),(927,3416435),(928,3449203),(931,1441218405574606903),(933,8412728728487953268889),(934,16174424110),(938,1441187618846343197),(941,981880936705638535),(942,9224214307853307166858),(944,1130536013527793830),(945,27808651550416138681237526),(946,1121530462734835865),(948,1711436585998450748),(949,8855301948774091194429),(951,708174245916458614943049252976),(954,1026938924285812886),(955,75564800543946590039203982),(963,684627416971264024),(964,9150593986731289845789),(969,16107372568),(978,26296350451649646831067162),(992,3394610782210705539086),(993,11678236702),(998,132504104452126),(1007,3357703786013183385614),(1008,95667310641286),(1010,819735405792378934),(1012,837749804301860922),(1014,864771402066083904),(1015,138554975666362),(1016,963869287847886934),(1018,981864992377716826),(1019,1008886590141939808),(1020,7932816104309470052406),(1022,4464634531228745654297),(1024,4612231004015582208029),(1026,10551947485560401289245),(1028,1135006073687965820),(1029,106692020515468872425857046),(1030,1130540411842740422),(1031,8855504632201826754742),(1033,9150404801458388541468),(1034,16644964567),(1035,25300574264),(1036,544999332492353592),(1037,66498779238556251163148428),(1038,563016479780905016),(1039,1966254),(1040,65894353177197784689008663),(1041,1139543211977171160),(1045,103371201177208931308200006),(1056,9150593984536695742522),(1066,117269494288334069109948482),(1082,9150449853955188408377),(1083,12953198638),(1084,916150590515489564037988368414),(1089,539799888962360065473171161110),(1108,9298276004824792498293),(1115,125359158403281),(1116,13557637262),(1117,3383583),(1118,2629919),(1119,8855419042361449373723),(1120,5111721883150033760222099974701082),(1121,19260776508),(1122,9150666047626010296409),(1123,1288079525166702614),(1124,112713499271313),(1125,29058670648),(1126,292764764185214990),(1127,3449209),(1128,3088705),(1131,4612231016111217016920),(1132,9150693078024834457798),(1133,4464634536726706651192),(1134,1589820698321461262),(1135,3088695),(1136,12765556771658043711519),(1137,74962477695180543993905350),(1138,100615985512583),(1139,125358755201166),(1140,1026940026280788110),(1141,8855419025868775497821),(1142,10551947485560669921311),(1143,4612231004564197138461),(1144,13959225359),(1145,1585329197751664657),(1146,1288079525166702606),(1147,123708346867854),(1148,968374535870169230),(1149,11437526296992653131814),(1150,1441220604597854264),(1151,1108003719860527254),(1152,1288059732078305294),(1153,2629947),(1154,8154325639884241059904),(1156,127558516924591),(1159,292766963208470542),(1160,136905372663992),(1161,1139513522008596634),(1162,2048215),(1163,963850593868234838),(1164,126035128903319903525101618),(1165,3579082725447916797974),(1166,4543735167950094162212434165039134),(1167,1139547610493149365),(1168,9335174032859279827128),(1170,707150362641645626),(1171,3579082731499056414794),(1172,1562782060006268954),(1173,2580767),(1174,37783211917454912755327005),(1175,75264709154587797827715240),(1176,1288077324264357913),(1177,1026944424931451089),(1179,1139536065151606984),(1180,100615112966208),(1181,194068164861981),(1182,8264857497636577525856),(1183,12618117935304398225478),(1184,111063963394207),(1185,3383607),(1186,4464634531777360658488),(1187,2629943),(1188,292764214899187734),(1189,188030850195478),(1190,2810167),(1192,139105000005852),(1193,3449175),(1194,120410886070411),(1195,3247018808625449877526),(1196,3383639),(1197,37783396384898398025883670),(1198,10588822942266880737311),(1199,1292563332980850710),(1200,7896026205551691227270),(1201,4611951758295274070038),(1202,4611951761044053139481),(1203,1139536064883155144),(1204,1396148323769171990),(1205,9150593984536427307062),(1206,2892119),(1207,3416445),(1208,9150593972441799458873),(1209,14315123807345938333762),(1211,1544767111539646486),(1212,16980558011),(1213,9113682484737734762638),(1214,1126006022265520301),(1215,4464359791307088150553),(1217,864778549428609088),(1218,7932924192900087103622),(1219,132506453704913),(1221,842269348257251467),(1222,4464634540575601393744),(1223,96217939001494),(1225,1414163272303042586),(1226,16980558043),(1227,3416411),(1228,27506309415048039130251290),(1229,26599578080275080573018134),(1231,1558296054712688666),(1232,103670001262959567227592760),(1233,7674737343057508827270),(1234,914326942295179403),(1235,3394610784962370650134),(1237,16107421726),(1238,100617059385486),(1239,914331341415366795),(1240,114361491644555),(1241,1134992872366907451),(1242,842269348727087243),(1243,9261130318940826394688),(1244,12482723887),(1245,12483674170),(1246,26599578080275080573018137),(1247,1134992875118403645),(1248,8265123215508995563547),(1249,972895731307700371),(1250,136904365760681),(1251,1121528813534494894),(1252,136902486646953),(1253,136905708314808),(1254,8855446081007416115342),(1255,4612231007314788417596),(1256,15033172015),(1257,15033811040),(1258,1135030266030686301),(1259,1080987070167130256),(1260,963853891262038105),(1261,13959807111),(1262,15168102569),(1263,8892393620598580404390),(1264,119860056146058),(1265,864792844959056016),(1266,4612208495362153349176),(1267,4612208486566060326968),(1268,37783211917445566571151389),(1269,5050929127934261315144297748938774),(1270,1670901989187977272),(1272,4464503917492159569945),(1273,9335137963375833579550),(1274,37783396497499936803749944),(1275,6973711533059362496566),(1276,55314813283370765346365466),(1277,3357600187830269042717),(1278,986375739837407374),(1279,1121520566459113619),(1280,1693481561117065272),(1281,1693419986251063352),(1282,64986515114354248252702858),(1283,1135043456143368222),(1284,16576872534),(1285,9224214310052397531275),(1286,1116998267818156087),(1287,13959880839),(1288,1666400589724663858),(1289,13651153631024446398519),(1290,132506788913291),(1291,644050484868669462),(1292,609134810942670958924904456214),(1293,1000285777286429109445917474850),(1294,837765749099577482),(1295,1396148323836420118),(1296,4611978784842518552598),(1297,1116976274834137143),(1298,292766965087682586),(1299,1126003273486229651),(1301,9298280541963282972876),(1303,175929981149239),(1304,96216797241383),(1305,7084369466306188484638),(1306,14497276054),(1307,9335079442422691348680),(1310,68916704763853643288092819),(1311,16779255991),(1312,1139548157295632477),(1313,990912328639144083),(1314,1139548160517701813),(1315,788221204657979531),(1316,837765749099683982),(1317,134704537428114),(1318,96719895442927891903873054),(1320,9298280541963283046600),(1321,1139544860908855483),(1322,132506252443864),(1323,12765561280206010277917),(1324,986391685037965471),(1326,1139548161323180205),(1327,58034269075645972586151965),(1328,100617059262603),(1329,118761685336198),(1330,9335115471767989592245),(1331,4464634533428104454169),(1332,14430060686),(1333,7527046287531336376458),(1334,7084252354570109820987),(1335,1121523865665069209),(1336,8855148803294063091727),(1337,114362766712991),(1338,74357534931311790071791766),(1339,16107651130),(1340,131954281717904),(1341,2398324455051618361358),(1342,864795044787683484),(1343,74357350639529031300923560),(1344,1121521666642092236),(1345,3210102802481504575502),(1346,1116998273120706712),(1347,1441288233086795882),(1348,116009685147786),(1349,1026944424931451080),(1350,16510574779),(1351,13872496542762007986201),(1352,132506252296390),(1353,119311374639250),(1354,16107405340),(1355,14429675667),(1356,436899747295928380),(1358,1107986125795041427),(1359,136905574121656),(1360,135253957615782),(1361,9335178535360402260172),(1362,9187586557925178097814),(1363,2066283061724846407694),(1364,708174246064032567532456902743),(1365,118761685377162),(1366,188572754444368),(1367,3579064714900986707990),(1368,175929981149209),(1369,136904768766118),(1371,3579064711049407315990),(1372,3579064711049407315982),(1373,1288061931101593622),(1374,5050929131561371202732867884040326),(1375,14430126230),(1376,1126023616599343309),(1377,96218677321870),(1378,7674737343058112921744),(1379,13959913611),(1380,3579082731499056414746),(1381,4280086028447740739658),(1382,32039338462675541940060166),(1383,990912328639144093),(1384,544988886595018777),(1385,2066283061724846440470),(1386,3247018815222519611406),(1387,3247018808627060531226),(1388,27649384504),(1389,563009333223759931),(1390,292764765796057110),(1392,3579060207452397428761),(1393,68008497531913405362946182),(1394,4464621025926280839193),(1395,1967619063240940104651189438857230),(1397,6715331001493094449206),(1398,119860727742662),(1399,37782289463144991978414102),(1400,9076811512392046551190),(1401,1288077325875011610),(1402,8855256894083166822423),(1403,1085492866602918063),(1404,1108001519159402643),(1405,626473226929687871399392805064),(1406,3210026233591258038303),(1407,1012721393541574235948121702410),(1408,135255098253447),(1409,136905574195416),(1410,15101206702),(1411,292766413452713998),(1412,8892357567059663937711),(1413,3615971714397513334806),(1414,563003285641371677),(1415,3579078226250094305309),(1416,1116992773347090489),(1417,16711876777),(1418,11437373169657520209951),(1419,207262304403512),(1421,74960116147105199498666038),(1422,5608458770086332391440),(1423,15168364710),(1424,102266863739015),(1425,1022417731398590602),(1426,75264524164657480039145532),(1427,1126003273486385299),(1428,103371201321342811081539606),(1429,9297978754048064987190),(1430,1139531116342124698),(1431,72846488431799447537066040),(1433,1116992771535577142),(1434,616563056342643159948204327046),(1435,8855446079355061403737),(1436,1059751029318375721667851149338),(1437,2398346971400487780369),(1438,123615100291544634567647238),(1439,4612095881731566329887),(1441,1126002723327918234),(1442,36573400654127492019470361),(1443,2048249),(1444,616568195162874312195019571339),(1445,9150693078024834113671),(1446,1585333595798208599),(1447,96217066496030),(1448,2176968032515510190102),(1449,116010692018355),(1450,1666400589724794962),(1451,10469908508),(1452,12618009843415447429145),(1453,12765709898994048819229),(1454,2048183),(1455,9335079442422825541786),(1456,9298167939323516395550),(1457,16107618358),(1458,931024605758134528723592339478),(1459,9335178537559157080276),(1460,226507516026905),(1461,8265006121920630620221),(1462,3579078226249758760989),(1463,135255097679911),(1464,113652309244507547402698824),(1465,9076779987745552105670),(1466,1108018014652539078),(1467,132506319511753),(1468,1932094273827299398),(1469,1666526483470696498),(1470,74961739712802311663444107),(1473,16510402726),(1474,76170370280928969854230582),(1475,13960265743),(1476,1819479540909793286),(1477,135255098466470),(1480,118761685704839),(1481,37782510941182860168781846),(1482,9224214310052061986962),(1483,292764764185247758),(1484,1288077325875011598),(1485,977334451627892796),(1486,132506319511734),(1487,1126020867820175507),(1488,1126015917870137491),(1490,136355549823191),(1491,1121523862846480534),(1492,188022327369750),(1493,1026942225773822109),(1495,9076635854412245549202),(1496,1121521666105204940),(1497,57491260978446982670728657867993333766),(1498,9530122311),(1499,1108003720061845646),(1500,1540340479873966102),(1501,9335079442422691332250),(1502,175930249584699),(1503,824246153117778006),(1504,9335178535359059812533),(1505,12987070844371909402653),(1506,9224218816401273946282),(1507,4464634536726975143992),(1508,9076640358011872919699),(1509,135255097991303),(1510,16778846375),(1511,842273747377504403),(1512,9297870667657008095262),(1513,8412701705241055772811),(1514,12618009843414642122777),(1515,75264524164657480039145531),(1516,138554640113865),(1517,1085490667243929752),(1518,127558516924462),(1519,842270998464381082),(1520,1121530462130856089),(1521,9335178537559492362413),(1523,16174891209),(1524,136905372745943),(1525,134702389682322),(1526,1585333595798167632),(1527,9076770979995400331402),(1528,98416425255046),(1529,175926222970921),(1530,616568497394383259598470086840),(1531,104577839258251313914986555),(1532,981893582163271818),(1533,74357350639529033314255022),(1534,12619041168280206852168),(1535,1017931725500956806),(1536,101167352111254),(1538,8117553796212673691791),(1539,8080619775119255486618),(1540,788210208669253766),(1541,11437526291493953937430),(1543,9076816006644751515782),(1544,175926223003677),(1546,9224398977979896774798),(1548,13651113082135461191735),(1550,1425515),(1551,16510656727),(1552,12953395246),(1553,986391685037899935),(1554,824246153117777944),(1555,1108005369530622102),(1556,9113515811417938247800),(1557,1135039612819472526),(1558,121510397894802),(1559,9224358442834471370898),(1560,963870386017198219),(1561,9298167937122211668057),(1562,1121531563320557734),(1563,13959946375),(1565,15168364583),(1566,121510666264714),(1568,1585335794821455960),(1569,12617969311018801094687),(1570,8264843959346414444571),(1571,8855274911783164182555),(1572,1585335794821431325),(1573,3209985700644520189966),(1574,1026926829993582734),(1575,9334921798841533825192),(1576,842273747645841542),(1577,986391134678106271),(1578,9335151511560124850348),(1579,56826413423925238221193362),(1580,842269349062525062),(1581,810742502202261534),(1583,864790096045736000),(1584,58035339234529919429312576),(1585,842260551761551502),(1588,995415378779332754),(1589,1126002722790916142),(1590,16644964472),(1591,9150593986187641815192),(1592,16846225574),(1593,8265123232005697019962),(1594,135255098253481),(1596,11611021358),(1597,7932924197847889428614),(1598,9150449851754554531870),(1599,515043205641529215043431448602),(1600,9187586568370605580455),(1601,4543804502870635753196970512089228),(1602,9150666048727602815144),(1603,56826413423925238221193367),(1604,123708615549073),(1607,15570878630),(1608,10603585566),(1609,9335174027362191507637),(1611,9150404799260976144438),(1612,1117024664621293736),(1613,9150666030035837517881),(1614,1117015863091470423),(1615,1117015867252736089),(1616,986380138286637190),(1617,1558295504688332826),(1618,11806479223652350386231),(1620,1008889886528970839),(1621,134704805863570),(1622,9076635854963142459558),(1623,1135009371148263485),(1625,9150693078024834056358),(1626,4612231007314519744541),(1627,16107430031),(1628,102266930913449),(1630,4611951758295274070030),(1631,1121531562716274869),(1632,15201252107413974097985),(1635,806240551976616082),(1636,8412526041763293757582),(1637,1116991675178483832),(1638,824246153319178382),(1641,132506252042379),(1642,10589070662788589477910),(1643,3209985700644520189978),(1644,43524687209912664546598937),(1645,8855401009271242760281),(1646,824252750724522122),(1647,11584825526706189361181),(1648,74962477695179441596391592),(1649,8412557571359201657000),(1650,1026919682631073959),(1651,132506789167246),(1652,1135039055613829232),(1654,7859263338288086687922),(1655,619035913590084008211354206364),(1656,9150548930945954291766),(1657,138555110105305),(1659,6899906541816393212058),(1661,1139540460647653546),(1663,8117540284311528013854),(1664,13289054374),(1665,75263934283211826116313222),(1666,1292580927314640918),(1669,1117027963626078374),(1670,968376736571383955),(1672,101167352135855),(1675,1139513522210095258),(1676,1540348726412509251),(1678,9187577559522083479736),(1679,98967590600810),(1680,9224218816400804126867),(1681,1026919682631098536),(1682,80273610948655),(1683,9076626847213997572243),(1684,981871590654828571),(1686,3039519),(1687,10551947470167238500377),(1689,10552375365460568563734),(1691,11437373169657520111647),(1693,16643981359),(1694,1441187618913443865),(1695,123617129618052973334986786),(1696,9187311814154826997899),(1697,131956428595296),(1698,16107962464),(1699,2398328957001978265617),(1700,136905708314840),(1702,2398346971400487747601),(1704,4543799551110257259754182165364767),(1705,86446239720618525130047535),(1707,122408351372412926619615298),(1709,9224218816401206624403),(1711,1288108114348269599),(1712,16174817326),(1714,9076635854963142344851),(1717,990912328974688403),(1718,132505849176203),(1720,131951998918686),(1721,136905574195384),(1723,1008923974476578905),(1726,12765583798204147130397),(1728,12885426223),(1729,4612122917624928198678),(1731,100616723611694),(1732,103372308143962049745707030),(1734,9187586568370605432985),(1738,14631157850),(1739,9298244508217119260839),(1742,9076626847211648532614),(1743,9298239962829606625341),(1745,8855419025868774957083),(1746,3209999211443200974874),(1747,72846488039968137544212536),(1748,36573585126071831024336951),(1750,1292618862076371003),(1751,79167991570447),(1752,95667175546895),(1755,11843201539279130247199),(1756,3210026233591257939999),(1762,113643491624268673533354039),(1763,6973711525362110013470),(1765,74960116241692341310070841),(1766,1080962878159519856),(1768,1135026959979126877),(1771,76471457997153916479946886),(1772,114362498031755),(1773,125356406562984),(1774,1288061931101593614),(1775,9335178535360402038965),(1776,11585118260681968443421),(1777,1966127),(1779,1139547609419407541),(1781,98967590600817),(1782,3357703786015062482966),(1783,623987670168147298663145332758),(1784,8117414164280441520276),(1786,87421510402187),(1787,16643981425),(1789,9076748446053338235030),(1791,1562782060006227994),(1793,1761446),(1795,16980074679),(1796,87421510402193),(1797,3357676757270472679438),(1798,10200932376),(1799,824254949747802259),(1800,519992851802214254281273122905),(1802,9150427321111833264248),(1803,87421711368216),(1804,175929981149225),(1805,1085492868750590150),(1806,9298023790046486437952),(1807,4612231007314788409404),(1809,990912328639291546),(1810,132504439890062),(1811,120407194779787),(1812,788217355763269766),(1815,124257297686697),(1816,8412728727938801524939),(1818,8154447284910452949134),(1820,74962477695179439113060486),(1822,9187586560122657620120),(1825,8855279415932480438384),(1826,981896882241519754),(1827,87421510402183),(1828,684613670927802423),(1829,3394610782212584628246),(1830,238052656554043),(1832,609134810942670958924837101590),(1833,292764214899236889),(1834,8855301915236033339451),(1836,10551947467966604615705),(1837,16980304059),(1838,138005421367465),(1839,75565981279698438646292620),(1840,963857191877664907),(1841,136905372598445),(1845,124258102993062),(1846,5111786248175202880512023342563474),(1847,124258102993071),(1849,136905372737709),(1850,1080987069898653896),(1851,7932964730244871307328),(1852,3209999211993493659677),(1853,3209999211993493659674),(1854,1400667868462891030),(1855,16174620718),(1859,93469629595694),(1860,7084369463005371957271),(1861,11745443975),(1863,9335178538109181067445)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521488 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22b41b9c25f1839 0x921b2c39d06ca 0x27ec425437984be 0xe7644487b710be) (w 0xd942048373141a 0x11540ee864304da 0xd0c02443658572 0x77622a81dc86e7)) (q (w 0x2232261cc451109 0x2c5c31444f98276 0xae40ee8a5c8a9b 0xb842a641dd86ca) (w 0x13e627c87ba86cb 0x1d241f385b5078d 0x30c345868f0dfa 0x28c22782e105be))) (q (q (w 0x1d541fa80450542 0x5d40b98a5709f6 0x1a8438c87410dbe 0xc7c36c86d70da6) (w 0x116141813b0686 0x1ab41a685c30ca5 0x9c1d586f90d5e 0x2992051c205078a)) (q (w 0x1d842238d270e5e 0x11545a7866b03f2 0x12dc67f41758116 0x28cc2f58b2f095e) (w 0x9a404e85910f92 0x19ac0458b9d04aa 0x1f140ee89f30c86 0xdbc3b042558116)))) (q (q (q (w 0x11540ba825508aa 0x942ec889c82eb 0xf1e60e877c84ab 0x2dc21f3cdeb1b99) (w 0x20c46ab8b330e6e 0xfd646788391052 0xa422d3c2131991 0x336c16742a7854e)) (q (w 0x172e2fd87fc8b87 0x117a2e7c0e3143d 0x57c505463188f6 0x20d447788ac8c6b) (w 0x195645787b710be 0x195e4268b6d0f71 0x1a3e04281fb04b1 0x20dc3b589291af9))) (q (q (w 0x1dea350c84d0f72 0xabc49746b3963a 0x99412f89111606 0x1b5e589830c855f) (w 0x1bf60fa820d1971 0x94419d8bf1131d 0x190c31a81cb02b6 0x38523a0ce0703f6)) (q (w 0x1c323a4c1630eb6 0x126463182f185e2 0xea41dd845118b2 0x63406c8bf9111a) (w 0x18dc0e047538e92 0x2dc4bd83190a7a 0x14f60c6864318c6 0x17ac3adc2131931))))) (q (q (q (q (w 0x1ebe61b83bb0b26 0x137c3a983670a79 0x22944318749031a 0x316430b86430c6a) (w 0x2f6c2ea8dcc91a7 0x14f418c81e1113a 0x1ddc1b3836118c6 0x56c0c680b70c86)) (q (w 0x318413288608a7b 0x1b9c3a38a870baa 0x2fe41d481b90e1a 0xcf41b080d90a7a) (w 0x234c0ad8777031a 0x9643d78c5918c6 0xe243a084550116 0x8c31a89790c2e))) (q (q (w 0x190c00d80251c0e 0x219422885ca8a7b 0x1b9c3a388570f1e 0x2fe41d481b90e1a) (w 0x12fc14d8a8e8e83 0x25bc46787690f42 0xe0436f86e10dc6 0x1d0411d897b0a2a)) (q (w 0x63411a833d01b2 0x22c0ad8c630eee 0x234e33586350712 0x38a43d7c1fb0f5d) (w 0x18d430b845511a6 0x25ea469c66b0c3e 0xd7c5ed87531516 0x22c413282f51996)))) (q (q (q (w 0x302426f8c630baa 0x22b443188a5006a 0x18d430b8749031a 0x1ebc045866b0c3e) (w 0x185c011845511a6 0x175459b42f58c3e 0x256424b86359aee 0x367a3a4c3830dbe)) (q (w 0x1ebe3a489bf0baa 0x1ebc11d89d51105 0x64404c8a7307c2 0x1d4a3d7c27b033e) (w 0x1674431866d0c8a 0x318c0c680d90f5e 0x302410983a902b6 0x26d412c85910b2e))) (q (q (w 0xbd422a8b010116 0xe0419e8a588ea7 0x250c38586df0372 0x36411a82c30d92) (w 0x31640c6828d18c6 0xd44318e151996 0x33923d7c08b1072 0x9441998cbf1c7a)) (q (w 0x56c631818d17e2 0x1154580808b001a 0x220e2c481f105ea 0x30c42d481270c79) (w 0x220c714898b02be 0x2c041d485890f5e 0x7c40f582f508aa 0x26453c47538ea6)))))) (q (q (q (q (q (w 0x16042d385a10bd6 0x22c22a87530b1e 0x2f3c62c475385ea 0x7f44d689b519ba) (w 0x183a3d7c08b03f2 0xcac1f782b70746 0x169c539866d0c8a 0x342c2c885eb0b02)) (q (w 0xc4412884550116 0x245f8862318c6 0x56c0c680ab001a 0x33c418943118116) (w 0xea43a0882d1076 0xccc6298481067a 0x2fc422a83111586 0x318c0c6823501b2))) (q (q (w 0x22c004800d02b6 0x8c3a9862305ea 0x115458043118f5e 0x10442c4872c8627) (w 0x9ec035848107d6 0x30c40cb818f08aa 0x26d44c5815f1586 0xc441898e2918b2)) (q (w 0x22c17a87530c46 0x30c217ac7af0046 0x3262188c98b0332 0x9841348c8f0c2e) (w 0x30dc1dd81fb0626 0x19ac1c587768627 0xc4c714815b0116 0x169e3d782f50622)))) (q (q (q (w 0x3a42ea87091125 0x8c1348635059e 0x56c0c680d918c6 0x169c336864513aa) (w 0xc4c71481a10326 0x22c17a87af0622 0x280217ac53d031b 0xbd401243118bf6)) (q (w 0x32bc536886485eb 0x169e292899e8627 0x228231ac5d51139 0x198a144c6350512) (w 0x19ac2c185850716 0x1d040bc83748e83 0x161433181e503ce 0xdd633589510b06))) (q (q (w 0x20cc6d4861d10f5 0x198c4a88515067a 0x224433585830b0a 0xdd46278c5f0512) (w 0x22940f281e703c2 0x22821bac61f0c2e 0x9a412a45858c6a 0x22a446d8dcb10ba)) (q (w 0x7940f385350c3e 0x16142f6842303c2 0x224445285830b02 0xdd430b861d0512) (w 0xb644e58dca86eb 0x1d0629d8ace8c6b 0x34da3a9c4af0c4d 0x16443f88c5b03d6))))) (q (q (q (q (w 0x1b7c37f818d1286 0x317c1ba8581070a 0x15fc0f281e703c2 0x317c1ba82b90c6a) (w 0x6360f281e703c2 0x15fc0c689091065 0x14d20c6c2550b02 0x15a42578d49183e)) (q (w 0x108c5de86e50e4e 0xdd42c185810bda 0x2024144889118be 0x21240f381e503c2) (w 0x242412a418d831a 0x1ed231ac5810afe 0x3bc3ea818f0392 0x1e6444384510a12))) (q (q (w 0x7ac1d48ae1132a 0x307c2c8858f0fe2 0xdd42bf88490506 0x7940f381e118be) (w 0x17b421182891122 0x20cc0c685830b02 0xdd44bc41c98c6a 0x178a0c6c1c9031a)) (q (w 0x16120e4c2e1096e 0x9542c28269031a 0x74458f8c2e831b 0x2dc01580811512) (w 0x1f0a0f0c4ff0a02 0x119a0f2c0b7169e 0x255423341e787da 0x17542f587d884ab)))) (q (q (q (w 0x15c3eb84550b22 0x7e44d6861f01fe 0x45207fc0b7169e 0x3fe05b80ff03fa) (w 0x2d3c4d68cd31355 0x3fe07f87c28513 0x3fc24d827907bd 0xa240124375831a)) (q (w 0x11ec52a87d90bae 0x126c5c886dd06ea 0x380a144c0b701fe 0xdd631d82cb8596) (w 0xdd43ed85d315c9 0x1f4438187c90fb2 0xa2423e810301ae 0x15fe07f849b0942))) (q (q (w 0x40c06b8289037d 0x10fc6ec428981fe 0x2e4436e849f0512 0x15fc05b80ff0936) (w 0xe1c21c8e1a8513 0xfb42324387831a 0x126c5c886dd0512 0x1082144c0ff016e)) (q (w 0x3fc24f828903ca 0x108403c8a6281ff 0x9ea0f2c49b1722 0x2dc04181d70222) (w 0x207c24d8b9101ae 0x4460c681e51c36 0x22c2144c0d7037d 0x233416c82eb157a))))))) (q (q (q (q (q (q (w 0xa242608a9110c2 0x40c06b80d90bae 0x126c5c880b7004a 0x1b407f81e50942) (w 0x446209811108fa 0x1fb46ce82d91199 0x364036811103cb 0x126c5c880d7016e)) (q (w 0x44621080ff0942 0x6fa144c1430e29 0x35c123881f0876 0x231a081c103083e) (w 0x26bc60442898512 0x2e440888103004a 0x792081c0b70936 0x364081806d00b2))) (q (q (w 0x2e4407f80d7016e 0x16608884a10936 0x128424d83751749 0x10cc21f845508fa) (w 0x63402c8079083e 0x2e4425082cb1b3a 0x15c202cc0b70936 0x2a2468041039c6a)) (q (w 0x217c6d6884a8223 0x16423341e5983a 0x12dc56a42cb816e 0x22b452a806d13a6) (w 0x2f8460e881f0842 0x118c525847908f6 0x3fc730844b01b2 0x95404e83ed0826)))) (q (q (q (w 0x16405b81110596 0x24242f58c8480b3 0x11545f08e2f1b62 0x3640c1806d083a) (w 0x38bc670411187da 0x35b422a881f17c2 0x1c3430f86ab0222 0x118c52584790932)) (q (w 0x112c06c8255013a 0xcc08a83a901fe 0x119c02c849f016e 0x44602c849f016e) (w 0x164165c49f08cd 0x26b43f04375816e 0x73429a8ad500da 0x76c0ec891703ae))) (q (q (w 0x186c17e8d9c839b 0xfe20e6c44b039a 0x1d942d1847d1516 0xdd40e68d0314de) (w 0x127c01981150222 0x36405b80ff00b2 0x4a452a4439831a 0x187c1d78cb31516)) (q (w 0xdd40e68439031a 0x44454481d703a2 0x16424f8033022a 0x16605b80d901fe) (w 0x106c27f83e90e95 0x84c2d540ff831a 0x276c64784350876 0x47401580330062))))) (q (q (q (q (w 0x18ea088c059016e 0x9e423e81270c2e 0x45c08884e501fe 0x2dc08e802b0066) (w 0x22d207fc18d00b2 0x32bc41e41119866 0x2ab424a41158626 0x73621f875a8253)) (q (w 0x185c0e685eb0891 0xffc5c18c8f07b2 0xac0198031141e 0x3fc02c80b7023a) (w 0x288207fc0b708ce 0x2a2458f411d85be 0x3fc0ebc455039b 0x84c209881e8427))) (q (q (w 0x3fc22b849f1c36 0xfb40e64313831a 0x73607f84550626 0x2a245558aa1176d) (w 0x127c24d80390942 0xc4e22a8b9c8073 0x2e940078d410d51 0xc45ff81f104ba)) (q (w 0x2bb418989d7031a 0x1645f780310226 0xe8c22a80b71956 0x128424d849f16e6) (w 0x3fc58f81cd01fe 0x261c50741cd88aa 0x9e408141f1831a 0x2182081c18d08ae)))) (q (q (q (w 0x175c3bf8c9b1a8e 0x9421e843b1ae2 0x6cc24f80d90b9a 0x16410980070226) (w 0x97607f81cd016e 0x3fc109849f0b99 0x115c093871686eb 0x128412e837504f2)) (q (w 0x1c08981cd01fe 0x63405b80590426 0x49c3548ba484bb 0x9e421d847d08aa) (w 0x44c12e8083083e 0x127c0e68213000e 0x63405b805901fe 0x19b403f864680b3))) (q (q (w 0x128422b8c0908aa 0x9e405b810d0772 0x1fe0c680590116 0x29e432286611cd9) (w 0x30c40188a1d0aee 0x6840ca81870232 0x11f421d843d0336 0x164045827908f6)) (q (w 0x63405b807f08ce 0x66c08c407f960a 0x40c23240ff816e 0x127c2b8818908f6) (w 0x283c07f80b70936 0x15c203fc05900fe 0x1fc08780b7185a 0x43c05b8a9300b2)))))) (q (q (q (q (q (w 0x2efa07fc05900fe 0x43c05b809d04aa 0x1c3c13d410380b2 0x187c4d68225030f) (w 0x6245828c0904aa 0x43c07f843d0876 0x2dc03f80d70216 0x39d44d8407f80b2)) (q (w 0x3024231839f0746 0x42c03f80b70116 0x3fe40f8059021e 0x6262b4896d0925) (w 0xb420e6c70108cd 0x84e16c82eb1852 0x3641d485b30925 0x84c08184b90896))) (q (q (w 0x2a24612893917e2 0x39ac05b80590216 0x84e02c8a891646 0x11f412acb03193d) (w 0x108c4c3856908f2 0x1c9c0e6825d831a 0x11fc64143758dca 0x10742308c6900a6)) (q (w 0x106e0408701158e 0x25642ec8d770929 0xcf420d825d0e42 0x112c04783750706) (w 0x1acc094408f81ae 0x7342258423087e 0x3ec03f80b701b2 0x84c07f8103021e)))) (q (q (q (w 0x79c210412980b2 0xea412a8188839b 0x11f44d88423039a 0x23c012846308f2) (w 0x3ec03f844b01b2 0x84c04080ff0206 0x4a405b8059021e 0x108c1d48188811f)) (q (w 0x12e40f3841d0842 0x84c040808f0f1e 0x35c05b844b01b2 0x40c02c810f01f6) (w 0x4a617585b2811f 0x2c0c64e88970926 0x10744c3847908fa 0x3fc081844b01b2))) (q (q (w 0x1e5c06b8859127a 0x1fc085808f01f6 0x3ee0c680b700b2 0x1fdc20889b113a5) (w 0x16408580b7011e 0x7341d480fb00fe 0x43c047893d0fee 0x1fc02c80b70216)) (q (w 0x32741788494811f 0x3ee42c844b01b2 0x1fc23c81f11a89 0x40e23e8b0281ff) (w 0x224c2ea889503e2 0x46407d80ff00fe 0x1fc04780b7091a 0x115402e8c0e81f7))))) (q (q (q (q (w 0x8c08684a1093e 0x164417885901f6 0x2ffa07dc08f00fe 0x23c02c810d00ba) (w 0x42e2118aac81ff 0x327c0c4ca0f092a 0x112c06c80230232 0x736047807f016e)) (q (w 0x3fa0f3c1eb1d0d 0x261a07fc1cd08aa 0x3fc24d83df0206 0x40a109c18d01f6) (w 0x84c08c81f108f2 0x3ec04780b701fe 0x2c6c005883a81ff 0x1c9c27b85690a36))) (q (q (w 0x1b941c241038e32 0x107c41684230206 0x127c3f2808107da 0x2dc225810d0936) (w 0x40e1f0808f00b2 0x8c08c84b90311 0x36407f878b0206 0x3ec04780b70896)) (q (w 0x11e423e8d1c81ff 0x2dc08c81f1141e 0xb7c3c34103811e 0x127c31d8b490fca) (w 0x40c086849b0942 0x2dc07f82d9046a 0x8d207fc08f00b2 0x40e0c682d917ea)))) (q (q (q (w 0x2c0c43184c51431 0xe1c23e84550206 0x128424f8e7707fe 0x260c07d80d90936) (w 0x209c3c78059016e 0x283a081c08f01fe 0x46425c8b590216 0x1e3c41381030046)) (q (w 0x23c05b844b01fe 0xf6473a40ff81f6 0xf7c22a81038dfe 0x75c1f5849b00fe) (w 0x185c5c140ff81fe 0xc407d81cd0217 0x2dc04781190066 0x7344e9403181fe))) (q (q (w 0x1fc5ed8b0300fe 0x3ec4eb841e81f7 0x21c03f847908fa 0x23c08c803300b2) (w 0x64c0ce8463016e 0xc602c8031016e 0xe622b83ed0071 0x127c250849b16e5)) (q (w 0x40a07dc0310072 0xf7c37f8b7d0b3a 0x16424d808f00fe 0x3ec1d183ef08aa) (w 0x119a018c0310072 0x2dc02c803101fa 0x3ee71487e08073 0xc407c803907da)))))))) (q (q (q (q (q (q (q (w 0x3054018c059016e 0x16428881e1031a 0xac60740398062 0x22ba015c08f0842) (w 0x20d4456884b1426 0x207c60e873f0c2a 0xac1d484990e0e 0x8c22a844b01b2)) (q (w 0x2dc2318479011e 0x97c1328dca8057 0x18ec373838119da 0x4541bb823b13ae) (w 0x6640cb81270e1a 0xea408c8499031e 0x22c2108b0114e6 0x118c52584790056))) (q (q (w 0x16422580d90046 0x1904335803100fe 0xe4322829708aa 0x2ffa015c0b7011e) (w 0xac086849f1282 0x1154018808f00b2 0x62c01884208057 0x3ea01cc02b00b2)) (q (w 0xac0b080390066 0xb2a015c059016e 0x2aaa01cc02b016e 0xe423384210102) (w 0x2dc018802b0d46 0x1334474402b80b2 0x442018c18d093a 0xe6314862d0bf6)))) (q (q (q (w 0x21b43fd8dd1009d 0x6341d340599112 0x23e0c6893680ff 0x259a07cc18d09ad) (w 0x63451e40fb831a 0x40e0c6827881ff 0x23a2086c18d11c5 0x6345404189831a)) (q (w 0x6760c684e28317 0x3a008c18d0021 0x634515400f831a 0x75e0c68bb0839b) (w 0x22da0f0c18d15f5 0x6345d541f1831a 0x9560c684e68427 0x2f4a12ec18d0aa1))) (q (q (w 0x6344734279831a 0xb2e0c68c14852f 0x28da178c18d0e75 0x6345dd4375831a) (w 0xe9e0c68b5e86ef 0x11121efc18d0885 0x63449943eb831a 0x10e60c689868837)) (q (w 0x3132103c18d040d 0x6346714443831a 0x11260c68d22888b 0x386a0e9c18d03a5) (w 0x63422c4461831a 0xc160c6830488b3 0x2a2a232c18d1c61 0x6342a4447b831a))))) (q (q (q (q (w 0xc2e0c6830a88ff 0x3322249c18d0dd5 0x6346ed449b831a 0x10ce0c68432893b) (w 0x2c2224fc18d19c9 0x6345fd44a1831a 0x135e0c68b348983 0x2bda11bc18d046d)) (q (w 0x63431b44e3831a 0x139e0c68a5089cb 0x24ba29ac18d14fd 0x6341fc4549831a) (w 0x15460c6862e87f3 0x5da187c18d061d 0x6343ba4177831a 0x14160c685048aef))) (q (q (w 0x274a0c6c18d055d 0x38c60542af84d2 0x224c1578d428aff 0x16061348d44855f) (w 0xfdc09184db0249 0x160e077894a89b7 0x16161c9839516a9 0x7fa2d5ce5b0035)) (q (w 0xac51a45cd84d2 0x9a460e411b8236 0x18a60eb811a8ba7 0x1c2c2c145bf8b7e) (w 0x161446987430f96 0x185c43888670c92 0xc10280a48b07 0x3040bb4003872e)))) (q (q (q (w 0x12bc4358a550876 0x34dc001862d1b8a 0x1c344ac86cb0e9e 0x14f43e580ef1752) (w 0xb842c1887303ba 0x245430b886710e2 0x174c42985dd0cda 0x34f43c84003848e)) (q (w 0x21ac2f881a70c96 0x146c373873f0f5a 0x1d8c38687070a4a 0xe441c780ef1752) (w 0xbd2052c393072a 0x123405287cb04be 0x21cc12385d310a6 0xc32288690c86))) (q (q (w 0xb844f68584814b 0x2fa4257859910e2 0x294433811b0dfe 0x214c001864310e6) (w 0xe60e84550ba6 0x63c4c983430f59 0x1f2c3c8898f0266 0x2ea406c80ef01c6)) (q (w 0x1d143a186850e16 0xe4c1ca82830bee 0x307441f85d310a6 0x382c43440a58006) (w 0x10c41ff84a700da 0xedc1c9839101f2 0xa0c53d41778236 0x219c0bb879100da)))))) (q (q (q (q (q (w 0x214c001883f014a 0x10fc0df43978ba6 0x5f41db8397083e 0x20fc052886702ee) (w 0x2a420dfc5d30006 0xa2443481bf08ca 0xe440bb879101ba 0xedc001883f0726)) (q (w 0xe05288670236 0x1e440bbc1eb1291 0x17ac06c80fd0b2a 0xc3e585770b42) (w 0x294433861d076e 0x21b42e98853183a 0xe4c1c888e08007 0x3f62578d18814b))) (q (q (w 0x1b9c134838510a5 0xe3c25b84910e1a 0x175c40841bf8726 0x134408d439790de) (w 0xe4c1c7893e88cb 0x21bc2ea886c891b 0x6543d640038006 0x29427e87cb0276)) (q (w 0x15c2052c3930722 0x307443644fd861e 0x300448883968a7b 0x12e4438879105fa) (w 0x124424680d9095e 0xe4c1c788671296 0x337a1c7c0031052 0x91c29e43978686)))) (q (q (q (w 0x1cfc3608d10891b 0xe3c0df870705b2 0x167458f887110ce 0x115448485d510de) (w 0x7e44358393072a 0xc414848d1022 0xe3e03688cc837f 0x6220dfc1bf10d9)) (q (w 0x12361db811b0992 0x2952264c47b14a9 0x145438583b701fa 0x1754565874310de) (w 0x21cc73785fb0b0a 0x25e4436845510d2 0xe4c1ca8391151a 0x20a430f8871037e))) (q (q (w 0x295207ec53d0006 0x242443785990ea6 0x145443684550baa 0x1cf43a7875f0ca2) (w 0x214c2fd8585068a 0x20a429e81bf01ae 0x1c6405243918006 0x6fc32088690e86)) (q (w 0xc540d38a7c814b 0x9f43348d110e5e 0x2942f885f70bf2 0x38bc0478c850ec2) (w 0xe4443984551716 0x7e407e883f0cda 0xe4c1ca88710c3e 0x20a429e81bf01ae))))) (q (q (q (q (w 0x175443740a58006 0x186c4368455186a 0xc414853d03f2 0x3f606c858a8007) (w 0x356a001c0030149 0x4b442640a586be 0xe461ef8570837f 0x235c5d284b70045)) (q (w 0x1bfa1c9c4550bba 0x11d21cac11b07b6 0x329442641098212 0x22cc43088371162) (w 0x14343358dfa87b7 0x12e42b443df973e 0x14e45a688948a7b 0xedc46c45838a2a))) (q (q (w 0x46c26c8ba48b0b 0x165601d80248b17 0x25fc45980e11161 0xa0c3dc87d912ca) (w 0x7cc2e8462f909a 0x1c846e68583148a 0x2bcc45d826104b6 0x384458891510fe)) (q (w 0x18d609987d90c82 0x1a0c579847510fd 0x18d44598de10db2 0xa0c3dc87d90166) (w 0x5740b28153109a 0x282425446358266 0x1d543a3887f1936 0x1b4c34186df15e6)))) (q (q (q (w 0x21843b583970db2 0x4cc317879d0c6a 0x5743ec80bb0166 0x213414181530f72) (w 0x3772254c83702ca 0x4cc125c8c30496 0x1dac3dc884d0fb2 0x54c0ae886102ca)) (q (w 0xec2544635804a 0x21fa254c0b90166 0x35c23a88371b4a 0x4cc25480250c6a) (w 0x21340ae87d90166 0x4b43ae44a982ca 0x225446285628c6b 0x28c31646379162))) (q (q (w 0x25bc467857f092e 0x180430186cb12b2 0x1cac39087230e4a 0x1ffc1728b4d178e) (w 0x1f640778515113e 0x2cb43b540a38006 0x20dc43083db1b52 0x22c45a6872b0dce)) (q (w 0x2c5446f862a87b7 0x180e4b187b88c03 0x192e3ec827d0346 0x240068bf108e9) (w 0x2cb46ef876a8ca3 0x1a162ec88aa8cc3 0x22c405181a50f39 0x14ec06888950a6e))))))) (q (q (q (q (q (q (w 0x1f62051c87f0426 0xf6c44a46038c06 0x84c29d80a301a2 0x143c28a884d0c06) (w 0x2d7441b87d901de 0x326c38240a390fe 0x377c3308c4710c2 0x28c4598b2d1d1e)) (q (w 0x944c787d901de 0x20dc15382910d0a 0x345f8827d16ba 0x2f425484550012) (w 0x20da051c65110fe 0x311c30180ef13f2 0x94004800d17e2 0x22ac43083450bb2))) (q (q (w 0xa9e3ec827d109a 0xf6e50e82131809 0x7e47378c850b46 0x11540068e2f1212) (w 0x944c782a70cc3 0x345f888ab0bb2 0x28c06488b30012 0x12a4328887f09ea)) (q (w 0x1f453c42a7817a 0x394c325879c8d0b 0x1a1450e81eb04f6 0xa4407781df03c6) (w 0x263c3ec82a7106e 0x2fc443085d9004a 0x22ac4268009001a 0x22cc328887f0952)))) (q (q (q (w 0xa9e27a80a30192 0x2f5429e83c10755 0x2cf438587270df6 0x2e6416280710d92) (w 0x96466a81eb1262 0x2e0a325c00301de 0x1b41b784e90752 0x1e7444a8b370c96)) (q (w 0x3bc30181a5035a 0x263c13387d90efe 0x19ac43f84a90ffe 0x20dc27a80c91166) (w 0x78c1168c1d01ae 0x28c15380d70522 0x9f442688ab0ca2 0x28e004800d17e2))) (q (q (w 0x96c148c2611b99 0x28c146881f054f 0xdec18c81bc86df 0x2f14561807d02f2) (w 0x5e66e6898f0c8a 0x158c29b83ad01fd 0x1d0410988950c6e 0x191434e88ef0f72)) (q (w 0x188c52185150952 0x3fe4598ce905c2 0x198c07f865f1161 0x290c6e68179064a) (w 0xc1c22a828d106e 0x12a4322869d051e 0x2184004800d17e2 0x3fe05e80a306de))))) (q (q (q (q (w 0x191407f823f1a41 0xb2a07fc81f0146 0x5e63ec86451abe 0x5e21b7c645168d) (w 0x14da0bcc6830952 0x1fc25780d107f2 0x112c22d84ff1886 0xeb61f4887f06f7)) (q (w 0x1f6420d8d5f083d 0x159c10c8b988837 0x1c9c341841b112a 0x14da10cc5150fb2) (w 0xebc24b847b06de 0xeb452182190752 0xbd43ec80ef02f2 0x91c19d84550446))) (q (q (w 0x1c2c41b887f0952 0x1d74301c0ff0c8a 0x3403f848701fe 0x290c1f486450952) (w 0xebc20d85368c6f 0x1a0c24b863701a2 0x20dc3ec80ef0e16 0x106e521845510fe)) (q (w 0x121c30980d100fd 0x862243c0ff051a 0x21fc521841b0752 0xfa422a837b106e) (w 0x21fc41b87d90e16 0x5e641b887f02f2 0x108c08185671129 0x2f4045875c8433)))) (q (q (q (w 0x12a400685130596 0x2e821bdc1790c8a 0x137a20dc0b7131e 0x24301898f0cba) (w 0x19140bc841b1486 0x121c3ae44df8952 0x115420d8a4309be 0x19140bc837b07d2)) (q (w 0x18d20bcc4a9001a 0x28721bdc00d051e 0x105e73781f9082e 0x144c006837b103e) (w 0x164a20dc4a908aa 0xb1410b857303d6 0x1cfc36381310bee 0x1a9435383a9095e))) (q (q (w 0x3bc5cc8a8315aa 0x21fc058844b0012 0x12a44c787d908ba 0xfe459b40b1816e) (w 0x85e43f8ad5095e 0x85c05882d91895 0x1f64077845b0896 0x21fc05b84a9131e)) (q (w 0x1f427240b188ba 0x1c8410c8418842f 0x2e6454188bb0752 0x112c058851509fe) (w 0x263c3ec845d10fe 0x12a422d8217016e 0x140427f82ca8163 0x28740f585088433)))))) (q (q (q (q (q (w 0x144421086450752 0xf640f58c8e89bf 0xebc1d5841f0a12 0x137c1f4807f077e) (w 0x1bc33986f90432 0x1dfc058806d00e2 0x1ffc04d800d042e 0x1f64077845b0896)) (q (w 0x21fc05b84a9131e 0x20da058c00308ba 0x85e28380b116ba 0x15a21d5c50716b9) (w 0x40c39088950a6e 0xeb420f89590846 0xeac41b80d1075e 0x116c22e83e900fe))) (q (q (w 0x115405b898f0fb2 0x137a1d5c4a900da 0x20dc14183d981de 0x1444322803b109a) (w 0x3403682190756 0x117443f80bd0896 0x2dc254898f0fb2 0xec1ec88368757)) (q (w 0x2f4225800d042e 0x263c3ec845d10fe 0x85e2548219016e 0xeb438686ab1731) (w 0xa0c42686450a22 0x263c3ec845d10fe 0x115410c83ab016e 0x20da10bc2170952)))) (q (q (q (w 0x2dc05e82170076 0x2dc05e803a842f 0x213414180b08433 0x14da058c219106e) (w 0xeb430b84190206 0x1a9c1d489530b2e 0x95c5cc8a8315aa 0x2c4322833b08aa)) (q (w 0x85c10c883701de 0x12a44c787d90756 0x2f422d80b70896 0x2c640f845d10fe) (w 0xe2c221838d056d 0x17cc2fc838310c2 0x14f205bc31d0b6e 0x1dac3448bd5176a))) (q (q (w 0x22ca10bc87f01b2 0x85c59681931caa 0x1b5439f86df016e 0x250c341870b0e4e) (w 0x7ac16286c90d8a 0x3cc05a8a1d0f3a 0x22c06c81070156 0x2c4455800d131e)) (q (w 0x2134141881f0952 0x3441ed85968157 0x287c0f58c9b0c2e 0x115400686c5058a) (w 0xae440f84a90162 0x2de06c884d0506 0x14341f482550c75 0x185c06885f90426))))) (q (q (q (q (w 0x22ac16c8c9b1232 0x22cc43083450572 0x1154510884d165a 0x2cb445988610506) (w 0x4743ce4217909a 0x218406c80b7042e 0x12a40588b2d1166 0x37451040b7909a)) (q (w 0x28e17f80a2823b 0x31c3ce82df0239 0x213443080b7017e 0xae405180ab0fb2) (w 0x12a40588b2d1166 0x2fc06582a6816f 0xae405180b10952 0x75a051c81f016e))) (q (q (w 0x298c5d282131c46 0x28c0d28117072a 0x11540068009016e 0x2ac15c84a90162) (w 0x2de623862e8147 0x38428785831161 0x22ec45987210c82 0x21fc0778af312c6)) (q (w 0x213414184550b16 0x311c05b879d0f72 0x2c405587d90146 0xb6438240a38952) (w 0x7e406c80b505a2 0x1f643358c4713f2 0xd14254881f1c1e 0x2c420d80c91166)))) (q (q (q (w 0x20dc06b886109ea 0x20dc330884d0146 0x12a4058881f0146 0x3fc130820a8147) (w 0xd5c14840ab84b6 0x96c25480ab066e 0x2e92055c0a30c8a 0x1b940bc8a6303ae)) (q (w 0x115400680090702 0x28c322869d06f6 0x2ac43080b10952 0x2dc1b78c9a816f) (w 0x19141bd8337067a 0x121c05580a30952 0x191434e8a4308aa 0x207c25480b10146))) (q (q (w 0x2aec49583968147 0x2c636187548157 0x3cc05bc98f103d 0x15943938b3881c3) (w 0x21344758e110c3e 0x22c406b876b10c2 0x4760cd889481ff 0x4cc07981c501fe)) (q (w 0x2472180bb0172 0x2ee07081490146 0x52405188eb0239 0x1ce426340f381c2) (w 0x113c2158427008a 0x227c49d85670d42 0x1ee4051884d1116 0x1160018861106e))))))))) (q (q (q (q (q (q (q (q (w 0x2a6402281970efd 0x47c0cc88610ed6 0x3cc0048e430266 0x3840a4819b112a) (w 0x114435040458176 0x2472181331116 0x22540a480450146 0x66407080bb0336)) (q (w 0x2ee16f88ca808b 0x64c0a288610e1a 0x263c70780d9106e 0x1143ce80a31116) (w 0x21fc66d881f0292 0xb7c1c240e1808a 0x3840ca889481e7 0x3640ad8e0881c3))) (q (q (w 0x2cdc47587090cae 0x1144022819f112a 0x384051888b10fe 0xb3c06b81c081ff) (w 0x114051887f166e 0x4b6096881e823b 0x2c205bc105016d 0x684430414985be)) (q (w 0x2f7a0bcc8370292 0x263c05a82f50446 0x5e4426881f048e 0x1143ce80b715ea) (w 0x3fc08e87b910fe 0x38c0bc40b581c2 0xec40f40b78572 0x390c42680b7106e)))) (q (q (q (w 0x47405a80b30172 0x21fc07087b901fe 0x116022879d0012 0x1140838cb7052d) (w 0x2ce16f8754808b 0x2d63a388bd1731 0x2de05186210fdd 0x2ce434181a71551)) (q (w 0x28c02287d9117e 0x35c430884d068a 0x90c0d3879c8173 0x21fc05c861b1162) (w 0x1143ec88bf016e 0x2e632480a31116 0xd1405c80d90599 0x213402287d9117e))) (q (q (w 0x4b405180d710c2 0x240a88dd68173 0x29c45cb40e1801a 0xc5207fc7d9004a) (w 0x2f41458211154a 0x218416c80ff0076 0x1143ec88bf01ae 0x1884006855d0146)) (q (w 0x3004046848c8077 0x157402280090076 0x2e445980e1001a 0x125425985328077) (w 0x392c144895307e6 0x114455480df0d4e 0x21343ec888b113e 0xea05ec0030f3a))))) (q (q (q (q (w 0x28c05e887f0356 0x3840b5855f008a 0xee0d380b91166 0x19fa05cc73f1831) (w 0x2f62a78367101e 0x38642688bf16a1 0x46c22a84d11749 0x41e2d9814481ff)) (q (w 0x25cc29083e3134d 0x1c44f0866f0752 0x2e640a088ab00da 0x1ffc04d800d1262) (w 0x1f64051888b113e 0x42a08ec003008a 0x34dc24c81eb0752 0x47435386c712a6))) (q (q (w 0x12cc228895b1162 0x1dfc16f8107097a 0x9d40d688610356 0x1143ec803b106e) (w 0x69c3ce80a31116 0x22ca085c0ff10fe 0x41c08584af017a 0xb7c07080ff10fe)) (q (w 0x1e7413a81ad10c2 0x222c01d8837034e 0xee02287d90146 0x2a8a05ec5b50bb5) (w 0x17c442685f90c86 0x23412380bd068e 0x10bc21e842100da 0xea41e185710de2)))) (q (q (q (w 0x147c29183e1095e 0x51424c88b30a2a 0x11442d3899f1946 0x222c44f800d0012) (w 0x1a9439f89970f72 0x368c0bf86a712a6 0x1143ec80a30076 0x134453140bd8006)) (q (w 0x1e7207fc00d0012 0x3841728c9b0366 0x28c15c86231cb6 0x2f443f80450fb2) (w 0x3fe07f88b0820f 0x41e05e887f020e 0x3fa085c5af1155 0x13ec085864d19d2))) (q (q (w 0x222c08388b30a4a 0x1a944b789970f72 0x28c01d8da302fe 0x2f443f80450fb2) (w 0x9d42698a62817b 0x2f4077887f001a 0x2f600480450fb2 0x343422a89ff1749)) (q (w 0x2de05e8837016e 0x33a43ce87651161 0x122449680df0bf2 0x149405b887f08a2) (w 0x368c3dc888b1166 0x35c43080a30fb2 0x11401d80bd106e 0x3fe60881be816f)))))) (q (q (q (q (q (w 0x1e740d88a71004a 0x1f0438d80df0dce 0x1ee43ec899f0912 0x41e22880d710c2) (w 0x1dac59d89f90049 0x20dc06b8861109a 0x28c01d8da3017a 0x1e740d8877f01b2)) (q (w 0x381c02287d901be 0x42e05b80bd106e 0x10f421080ff0119 0xf8425783a90ae2) (w 0x1b7c65181450932 0x1a9c45d899712a6 0x1454085817f0d4a 0x340048451020e))) (q (q (w 0x1f646d187b91116 0x20dc06b88610146 0x236022803b017a 0x188426884550b09) (w 0x2f441b808d10fe 0x15742a5845881ff 0x23443f8621001a 0x2de05b80bd106e)) (q (w 0x20dc07f89c30722 0x3fe046887f017a 0x35c01d8045036d 0xee07f80bd106e) (w 0x134c30280b707f1 0x23443f86210076 0x19e201dc0bd106e 0xc33d408d8006)))) (q (q (q (w 0x3fe0018afe816f 0xe6a083c0030a61 0xc378410b8006 0x4b60018972823b) (w 0x19ba0b5c0030d5d 0xc02741798006 0x65e0018d56809f 0x392020c0030081)) (q (w 0xc2ac40e58006 0x7160018528837f 0x11b20a3c003028d 0xc37a420b8006) (w 0x86600184a2842f 0x1203bc00300ed 0xc29340058006 0xa46001835284c3))) (q (q (w 0x136a153c00310a9 0x20c37940038006 0xb4618b809c859b 0xc6217fc6171869) (w 0x185c2a443198c82 0xd4e3358b82868f 0x63216ac0d705a9 0xd741b6418d8c2e)) (q (w 0xd9e15c868086bb 0x162a1b6c71d0235 0xac289437b88aa 0xe2e1f681611c4e) (w 0x1f5c3be8b3b10bd 0x20c6738908871b 0xfb422a89bb0723 0xfb41c88c1c872b))))) (q (q (q (q (w 0x22b417e89108737 0x12bc25b8d770757 0x2ef437287270ad2 0x29a44498423013a) (w 0x35c42f83b5083a 0xc6c24785f6875b 0x7ac449824f04c2 0x1cc45d781a703d2)) (q (w 0x37c07f81bf0f36 0x226c3fd809d01da 0x36458387b71676 0x1af445d83451a9a) (w 0x217c5de86df0e7a 0x115c1c340ff81ae 0x36407f83b7157e 0x1b404087d71a9a))) (q (q (w 0x22bc42f8345075a 0x35c01f800d0736 0x11541c880250c3e 0x35b41e3839507da) (w 0xfe1f684550722 0x46c1c3847904f1 0x255401f40ff876e 0x3fe40f803f81fe)) (q (w 0x2c1c3dc41e994c2 0x35c42eb8861109a 0x1b40408083004a 0x9ea127c0d7007e) (w 0x7e468589c5044a 0x61a130c0d7135a 0x19ac130418781ae 0x207c22a83ed0596)))) (q (q (q (w 0x9860f4824f007e 0x36426b85a90e91 0x112404e8baf0a8e 0x17c0fc8c85044a) (w 0xea433589ad14d2 0x23241318c890596 0x98407f82470826 0x4540f4824f08aa)) (q (w 0x35c1f6800d000e 0x7e46fd41e9807e 0xb2c2a8866b0056 0x55c1f680831172) (w 0x23fc20c41e983d2 0xfc0f4881e849f 0x3fc04182ca807f 0xfb401f864502ce))) (q (q (w 0x3ec182824e807f 0x144431083a50056 0xfb40068c2f0a26 0x29a207fc03f0c82) (w 0x3fc02a81e987da 0x35b460e838c849f 0x35c332833d1546 0x7cc09980250716)) (q (w 0x1904285872908fa 0x3fc1f6824f007e 0x93c45c80fa849f 0xfc1f680ff00aa) (w 0x20c53082ca81f7 0xfb401f864101f6 0x3ee04181e8807f 0x19ac2c68a470595))))))) (q (q (q (q (q (q (w 0x3fe1f680830826 0x3414579424f8cda 0x7cc0f0426181de 0x98e4ab87d083c3) (w 0x281c3e8852f13cd 0x31f43e487dd0f46 0x98e557826284f3 0xc1663e891d0fb5)) (q (w 0xc6e53b87a516c5 0x9e418d8d6d0379 0x16c041825903d6 0x3ec0118641022a) (w 0x55c0b0824f0266 0x26aa13cc03f02ce 0x1ac4131431b8636 0x9e40c684af04aa))) (q (q (w 0x10c421184130752 0x19040ab81150636 0x93c02d825903d6 0x8c099816702c2) (w 0x20c20e803f01f6 0x45418d83b507da 0x59c0ab813307da 0x3ec011864102c2)) (q (w 0x93c12c81eb007e 0x5fa127c05b0106 0x26ac5b1828312be 0x3bc5b1426394ee) (w 0x8c13182799356 0x9640f5824f04d2 0x4cc02d816702c2 0x16e07d8083007e)))) (q (q (q (w 0x344eb804b0e3d 0xfb4041824f883a 0x98e133805b01f6 0x1aac3b78abb16ad) (w 0x126453b89ab0e1a 0x143435881ad0896 0x98c23d81b30342 0x191420983a91172)) (q (w 0x20c1f6805b0596 0x9a401f80fb0046 0xc9c69b882684c7 0xc6e37386cb070a) (w 0x3bc1418a110fb5 0x12644b588410222 0x8c38687450922 0xb6409882348223))) (q (q (w 0x263c30a81110636 0x354225802b08f2 0x164403581eb0aa2 0xea400785eb0b7a) (w 0x3fc01f80230826 0x10e422a86450c82 0x3ec132803d083a 0x98c1da80071172)) (q (w 0xfb402d82cb1ada 0x182007c25f0106 0x25a035c2250482 0x20c03580611586) (w 0x25e0f8836a80c3 0x342c2d2809904f5 0x1ac03082510b22 0xfb422a80ff083a))))) (q (q (q (q (w 0x3c131808300b6 0xfb41da881e801f 0xfb4127405b801e 0x1ae007881e80c3) (w 0x49c4888c1d0ca9 0x3c01f8e270382 0x107421c809700b6 0x190445c82130a2a)) (q (w 0x6f41f6806b0596 0xfb445c805b0426 0x212c65288ac81ab 0x3074457883510be) (w 0x389c30a81110dce 0x1434225802b08ae 0x1904322809701aa 0x107416583a90872))) (q (q (w 0xfc1f6806b0842 0xb2a035c05b001e 0x36c45cc40d587da 0x1aac60e88350fae) (w 0x118c04b86150222 0x112c0f4802300c2 0x1914320800f001a 0xfb421083a9083a)) (q (w 0x16e02d803f01aa 0x1edc1418db11979 0x22bc41a884b0fae 0x16c2a88061983a) (w 0x22e43228641001e 0x16e01f80d507da 0x389c0cc8a690231 0x34003806b00b6)))) (q (q (q (w 0x207a02dc03f07da 0x16e007805b1ada 0xfc003845517fd 0x112c541406b801e) (w 0x20d43eb855101ab 0xebc1d48c1d00c2 0x19043228455181e 0x1b400780070cd6)) (q (w 0x8c02d808100f2 0x1ac617803f00d6 0x1f0a02dc3ed001a 0x1ae02d8161001e) (w 0xdd422582610cb1 0xea445c8133001e 0x29a4011806b0842 0x16c01f805507da))) (q (q (w 0x207c6b6806080ab 0x59c0ab800f00aa 0xfe01f805b02c2 0x280c14281790259) (w 0xb845b240558582 0x18606c8ad480b7 0x13618e804d063d 0x1ae16f80dd01c1)) (q (w 0x1a9414486d50b71 0x3bc579845100f3 0x22ac22a858b0046 0x27207dc2830572) (w 0x335c07fc0d9052e 0x22fc426828301c2 0x1ac1bd879c8223 0xa0c45f8cd7013a)))))) (q (q (q (q (q (w 0x1bc072406b909a 0xd34119865281cb 0x27c00b81468233 0x82a04fc047024a) (w 0x15a41e580170a32 0x1c9c09281230aca 0x2b4c02386c90d2e 0x11e06e81210582)) (q (w 0x15a400b81410005 0x4940bf89010aca 0x37434b86830e4e 0x14642f78ac88007) (w 0x1a340bc810b0282 0x28423b80c50d16 0x49409183cd0032 0xf2402a4017853a))) (q (q (w 0x15a40a0801f0a32 0x1cac0bf89010aca 0x5c34986991176 0x1b2436d862d0586) (w 0x37402380030eae 0x2dbc3164003898a 0x2564365874f0afe 0x39441d484970e1a)) (q (w 0x5e17280e308aa 0x5c01183b71ca1 0x1bfa023c45501ae 0x250c3a7862d0b32) (w 0x11d40e5405588aa 0x11c06c800f163e 0x5c0118455077a 0x8c4600400f81ae)))) (q (q (q (w 0x23ec5188322802f 0x2860368b96808f 0x32b424e82d9135a 0x25fa062c1f90e1e) (w 0x240c3a341218506 0x97411c41279326 0x50c41e414186e2 0xc408d414790ae)) (q (w 0x28740124031852e 0x964108849c82af 0x5fe257811a82c3 0x1b320f4c0bd0de5) (w 0x136408d41f18406 0xdec13484c08417 0x46c266845501ae 0x6943db42118c3a))) (q (q (w 0x374424481370463 0x35c41a80ef0036 0x222422881990fae 0x8c2119c21110fa) (w 0x8cc4258e4b0a3a 0x21f4077888908a2 0x1f5c06b88350422 0x102c2e842338332)) (q (w 0x1b3412d8269096e 0x9241018667004a 0xb1419e829f045e 0x1b5436389930646) (w 0x2bcc66b86a50d4e 0x47c1be889b0ff6 0x1f5c108887d01de 0x20d442582830332))))) (q (q (q (q (w 0x8be119864101ae 0x1f5c11781350461 0x7c2117c84b0332 0xa041628b4d0696) (w 0x1b5436387211326 0x39e435286a71176 0x15143db81351576 0x226c3fd822f0a2a)) (q (w 0x21f4077811f06fa 0x8cc0cc87d70422 0x35c41a884b0506 0x2d341a481f0845f) (w 0x1c844c98119058a 0x22ec36a896f0d8e 0x2bcc66b86a50d4e 0x266a08cc28301de))) (q (q (w 0x108c2b0841f0752 0x22bc020823083e3 0x1fec4258283045e 0x1f5c06b88351136) (w 0xa7c0b9422f8332 0xb1410182ed0542 0x1a9434f80ef19ae 0x92657986a70d8e)) (q (w 0x5c403181af0ef9 0xa1413f80b70186 0x1fec34886d10492 0x1a9434f811f06fa) (w 0x18e06b883515e6 0x109c45582710ef9 0x59462c40b7884a 0xcf419b83350906)))) (q (q (q (w 0x9fc4be80c302e6 0x92400a800104fa 0x85c367868d00c6 0x12c405b811d0216) (w 0x2f0c29784b51236 0x1c840d287b71892 0x2bcc35288bb0d3e 0x3bc08f837d1136)) (q (w 0x1f5c06b883510fa 0x22bc11986450332 0x6108822f0036 0x250c5cc801f0589) (w 0x8a200ac0ef1176 0xce4455826d04d2 0x12dc4e7833d0726 0x191443e80d70c46))) (q (q (w 0x8bc00d88af0466 0x600081330422 0x4456836f0465 0x14bc1184001845e) (w 0x8bc00d88af0002 0x46c6bb40018422 0x12bc2af800100c7 0x1b2c3998352816f)) (q (w 0x23cc557872b0752 0x22ac133877d085a 0x1914425828304d2 0x21f407180b70cda) (w 0x35c41a80010f36 0x2a5c60340c38c2e 0x4c25383e908ba 0x186401f8b010c52)))))))) (q (q (q (q (q (w 0x1f5a061c0c308aa 0x1874007410b9202 0x1e6c06188ad016e 0x47e06b88350002) (w 0x57442581210fad 0x5762878a430266 0x294c3658a1f1095 0x172c2fc870d115e)) (q (w 0x38c17287fd16b2 0x35c41a80010f36 0x48404287d682e3 0x216099884b1492) (w 0x1f5c2b6852f0f6d 0x6c0b18159115e 0x4cc00981fb010a 0x5c4225850f02ba))) (q (q (w 0x38c172803f0abe 0x19ac22a811f10fa 0x2dc06188ad001e 0x35c41a80010f36) (w 0x15944058bc6801f 0xb9405b800f0a2a 0x21f407180c3115a 0x20d4000879b023e)) (q (w 0x6ec6f7400f81ae 0x1e6c071800f1112 0x22b406b88350002 0x250461889a4810b) (w 0x192402c40b797f2 0xa9a02cc87d001e 0x1c242148b0b0bfe 0x6c425863f0506)))) (q (q (q (w 0x2144558059115e 0x38c00788891136 0x20d4000879b10fa 0x1ad4153405981ae) (w 0x18b41e580190412 0x1d3c092857f169a 0x256434c86cb0e42 0x38c0328aaf0e1a)) (q (w 0xff4001401985ca 0x641d480b70fae 0x226c3fd805905ca 0x21f40078889048e) (w 0x35c41a80010f36 0x10b413488aa8033 0x42a02cc2670efa 0x35c41a806d0116))) (q (q (w 0x2732042c0010f36 0x9a408d83b70352 0x15a439586ab010a 0x16600c855f00b2) (w 0x212c1e783e114d1 0x396404287d70772 0x1cac39086ab0e26 0x1643db851d0aca)) (q (w 0x43cd80d7106a 0x3e00c800f1112 0x157c00784af00c5 0x7fc40f400f8002) (w 0x9bc68f4019801e 0x166007881f04da 0x474031c7370ae9 0xf2c1fb84730412))))) (q (q (w 0x15a42b286db0c5a 0x1a4c390874f024a 0x226c34384c505ca 0x22b4172800f004a) (w 0x20d4000879b0032 0x64c3eb408581ae 0x1fec4448003016f 0x35c41a82e51136)) (q (w 0x43cd8019115a 0xfc11540038f6e 0xc32281590672 0x78c00780851096) (w 0xe3db805906d2 0x1edc00180dd016d 0x43cd80d7106a 0x7))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,106113140605025),(1,106109986414620),(2,143617366974359995321851920390),(5,139104932995288),(7,106114617000033),(8,98967590600851),(9,80273610948714),(10,15237402448291596328967),(11,100617462079638),(12,136902150537313),(13,139102583791803),(17,14362787926),(18,1425454),(20,123707273224246),(21,1728663),(23,7969961814377792397450),(24,14429659278),(26,1116995523670524024),(27,9335183041708808675494),(28,931007081019835672894481694776),(29,131956496031856),(31,1794187),(32,309515236545769524621889232925),(33,69288159443515199456957111334787563537),(34,131952066846832),(35,52178486814857015110190098567072727066),(36,292766965087789082),(37,8855446083206707806350),(38,1414163272303001611),(39,32040113302519172186169378),(40,262472910368757925716926251039),(42,1400737689733103672),(43,13960044683),(45,931024605758134528724196319254),(46,68312241696395599576309815),(47,12281446446),(48,5571313074861752180750),(49,1819511978650361896),(50,12618117929805699014681),(51,114362967793803),(53,594277112176844763557706260511),(59,13903901385238838151036934),(60,5821316502922524411052459508842518),(63,14228750536),(70,1823976541990764550),(71,139103322218696),(72,8855279414832968810608),(73,76473708756653132450529452),(75,8080651302515938771098),(78,14362820694),(79,26127463994133958726140578879988668452342176333839),(80,644050484600234010),(81,131956093378672),(82,9224214309501433757843),(83,2028471242300489109506482273075206),(84,157784281145373),(85,2398342469450127876118),(88,2398342472750273372182),(89,11806208973589176360985),(90,36573216069578322816000014),(92,15385107025064159043639),(93,238048629940249),(94,1080987615492964407),(96,9335178537559492665549),(98,609122721131338250629245296666),(100,139105067204698),(102,136903694557337),(103,9335174032858675609781),(104,16711958729),(105,14564114486),(106,7784917850759610228750),(107,1581239),(109,97025189417681388663668792),(112,594277112176844758609836630038),(114,117570065252510226595323919),(116,16107913306),(117,70426090750056705800208439),(121,175926222970905),(124,119311441690777),(125,594257464402063324033826676762),(126,100617058410519),(127,102264111546391),(128,7932964726946336424000),(129,15101231313),(131,307039356319764441765379637276),(132,120410953146515),(134,9150693078024834318534),(136,594277112176979897385050628127),(138,1135012671697158205),(139,963870386419859607),(140,1393932703973687967727920480254678324679491608),(141,1769687),(142,1824012830304206920),(144,4464377808454376701977),(147,4464404832802799280154),(148,188574364868633),(149,73752481730198266766049433),(150,1747451636638908488),(160,9335178533708450144413),(162,1540281106246066198),(163,8043645209524696244251),(164,2398342472198772695062),(165,788217356501565579),(166,1116995523670302840),(167,15168102535),(171,837760799686606894),(176,833264898855452814),(181,1769969634775760968),(186,76473819441638765715644446),(187,752136875589967894),(188,1751918947952836614),(191,1761369),(194,26297162157915291007500302),(195,74357793181225222579519632),(196,119311240315022),(197,136904298930380),(198,136905372663983),(203,14942425704640249831496),(206,123709622419609),(220,103372308143979641864503318),(223,14351832620417824284678),(226,15052993577442286829597),(227,9150666048727602757678),(228,4464621025927757307959),(229,91819019944070),(230,1135044011469996236),(231,98416089710726),(232,124804368777350),(233,132506252452059),(234,14905419600110310195234),(235,136903762043084),(236,95117554827398),(237,99515601338502),(238,139104395567159),(240,626473226929687867001279267016),(242,1292638658655273116),(243,93468018196519),(244,8855450541172038959159),(246,1324083581899038726),(248,2880342352196893968306803055190038),(249,139102919508173),(251,9298280537012527620276),(254,1499271),(259,121510599155912),(261,16711868569),(262,1121499123901980838),(265,121510733349021),(266,11208351790),(268,14315123814493300858897),(270,9150422796064212107291),(272,1621357445551554600),(277,95669055742090),(278,102266125508746),(282,1116998272919207993),(283,1085495068377948360),(284,76473782548150619974631605),(285,986393883255758912),(286,16846266539),(289,4464521941234638602265),(290,138554371571901),(293,19647258443764787853893658),(298,136903761952921),(302,139103053611165),(304,3210102802481504575514),(314,1013393482733314071),(315,619035913036677173053786128527),(316,1080963976730959895),(323,72846488431799449416114232),(324,3357676757270472679446),(328,2535548817784198423395765091368994),(329,100067639189650),(330,9335115471767855325330),(331,14429634702),(332,1540281106246066246),(333,124825907809688310046449686),(337,14020966716625669070901),(339,14315123814493904920648),(343,15033966688),(346,9298127392634360291392),(350,1135039612819472587),(351,1396148323836420134),(355,1116998273120755879),(356,1013429227599626264),(357,1126020316923117710),(358,8855225365589321105520),(359,4868332967907173238595727684993111),(360,14362001467),(362,123709421002775),(375,614082942625356764696279244815),(376,98968060395688),(378,963873136138510382),(379,9335178522162370076818),(380,1139513522277163178),(383,136905372745894),(386,5030592236878368783466428287647774),(387,1080994216388550838),(388,1117016414861123641),(389,1121498023584948377),(390,616568497062287809880083726488),(391,139103322218704),(392,1693481561385541688),(393,16174997686),(396,1139534415481421978),(400,119860056383630),(419,1121528810447405224),(423,131954281111616),(424,123617277192009961460531234),(430,9335137974922652303534),(434,4464634540573453680695),(435,792355376406726270321391091734),(438,119861197062290),(441,292766415063326746),(443,1139531116342476954),(444,16174653486),(447,1013431425616298014),(452,1112489175263993910),(455,644050484600234006),(459,11584848044704326213661),(460,135255500832903),(462,65893541556476894201184311),(464,138554640179401),(467,1139531116476686490),(469,8892303521663098486890),(472,6862873374452841963543),(473,136903829151945),(474,132506252296334),(476,118210050777247),(478,124259243778183),(489,138554639982734),(490,27506272444983853027999766),(491,1108018015323832521),(494,111830250545357214578073655),(495,4462672391598191393412995985096851),(498,12765628834200420605963),(499,131953476337832),(501,1085491220020134100),(504,1414215499172503607),(506,69955653766410860790076935498554212406),(508,123709823844564),(510,29319808829440772280672285),(511,13758939278),(515,3357699275268341096477),(516,139104395944109),(518,16980336823),(519,1135039612819472525),(521,111063963394187),(523,8338842654307937280138),(537,14228791441),(540,16174973137),(544,1139547611097473229),(546,842273747646120104),(547,1085466477988134942),(548,98967590625448),(553,247614305056154502556540813318),(554,227),(560,132505379881158),(562,16711950551),(565,1044959372324159670),(567,1950108670390165518),(568,554652149554246349471216975898),(570,120410952876179),(573,123709890977992),(575,123709890822301),(576,9150693070326373613710),(578,1108013066850001065),(580,3394610782210705539094),(582,15101255822),(585,1139544860841803964),(589,810744151738220686),(591,98967590600871),(592,1085470326815875247),(594,9150593986729276547159),(595,120410953351373),(597,623996741465752980966154403894),(609,8265123215508995792923),(612,1085491219953025224),(615,101167352111155),(618,8043618185727237677083),(622,12214255663),(624,10201473048),(625,132503232209071),(627,1135044011470069960),(628,3247018808625449869326),(630,121509995192518),(632,819754099772031030),(636,9150566931048664883227),(638,139103322177744),(642,1085491220020125900),(644,26297162157928486757777430),(666,9076816015990600351912),(667,9150666047630171045977),(671,114359880827019),(672,1139547061341610189),(678,4464634540573453680696),(681,4612231002365173915704),(682,37783211917457661534396445),(683,1135030266232520860),(685,1112509519048122522),(689,4464634536726975152184),(693,66497856869814173953056908),(695,1080983220869267598),(698,1621353595046060072),(699,118209245339798),(701,206716307021912),(704,123158255755360),(706,9150693078024834457815),(709,131956563697817),(714,100617260548142),(717,9261387053815729348779),(720,114362498277535),(723,12765709898994048802842),(725,16980123835),(726,132506319249577),(735,16712081623),(736,4612231002365173923896),(737,39881383673105235536381846452110630999),(740,14631510217),(741,4612231001816558919705),(742,16712081601),(743,11437373171306854801433),(745,16174817387),(753,4464621025927824416824),(754,4464548965035184537629),(762,94905288935630121780789279),(767,26106216547),(768,299616551602849651702133833759),(775,138555110105300),(776,138555110105268),(788,16711868620),(792,121510666354899),(793,9597673518),(796,1135039612819579088),(811,594267439663483219696270639186),(813,3579082725450198769693),(815,136904365695145),(824,11843201539279130345503),(826,16912449583),(827,14315123789751604543522),(830,61479310120980861581227729059322331170),(833,3514655),(835,1860019085455581206),(839,96218677239943),(842,16107700288),(843,3514649),(844,3547417),(845,20871389240),(853,3547423),(854,14499591230488700059682),(856,963870386419859479),(860,1139547611366039761),(861,837765747488931975),(863,9150449851753615007760),(867,3449143),(869,3547447),(873,3383611),(874,3416379),(875,75264709114048804917002392),(878,711649014735487006),(883,3547457),(884,3187015),(886,103916131229846),(887,123709823778905),(889,1080944184179867760),(891,1116972981198831736),(894,136901547188393),(895,15571108055),(898,2398346976348290105366),(900,3579082731499056455702),(901,3514711),(904,9113533846158822236303),(905,3383643),(915,3514721),(918,1135039612819472588),(919,1107989424464371878),(926,3383667),(927,3416435),(931,1441218405574606903),(934,16174424110),(938,1441187618846343197),(941,136355549880529),(942,9224214307853307166858),(944,1130536013527793830),(948,1711436585998450748),(949,8855301948774091194429),(964,9150593986731289845789),(969,16107372568),(998,132504104452126),(1007,3357703786013183385614),(1010,819735405792378934),(1012,837749804301860922),(1014,864771402066083904),(1015,138554975666362),(1018,981864992377716826),(1020,7932816104309470052406),(1024,4612231004015582208029),(1026,10551947485560401289245),(1030,1130540411842740422),(1033,9150404801458388541468),(1034,16644964567),(1035,25300574264),(1036,544999332492353592),(1037,66498779238556251163148428),(1038,563016479780905016),(1039,1966254),(1040,65894353177197784689008663),(1041,1139543211977171160),(1045,103371201177208931308200006),(1056,9150593984536695742522),(1082,9150449853955188408377),(1083,12953198638),(1084,916150590515489564037988368414),(1117,3383583),(1119,8855419042361449373723),(1120,5111721883150033760222099974701082),(1122,9150666047626010296409),(1123,1288079525166702614),(1124,112713499271313),(1125,29058670648),(1126,292764764185214990),(1127,3449209),(1128,3088705),(1133,4464634536726706651192),(1134,1589820698321461262),(1138,100615985512583),(1142,10551947485560669921311),(1144,13959225359),(1145,1585329197751664657),(1146,1288079525166702606),(1147,123708346867854),(1148,968374535870169230),(1149,11437526296992653131814),(1150,1441220604597854264),(1154,8154325639884241059904),(1156,127558516924591),(1159,292766963208470542),(1160,136905372663992),(1161,1139513522008596634),(1164,126035128903319903525101618),(1167,1139547610493149365),(1168,9335174032859279827128),(1170,707150362641645626),(1171,3579082731499056414794),(1172,1562782060006268954),(1173,2580767),(1174,37783211917454912755327005),(1185,3383607),(1186,4464634531777360658488),(1187,2629943),(1190,2810167),(1193,3449175),(1196,3383639),(1197,37783396384898398025883670),(1198,10588822942266880737311),(1200,7896026205551691227270),(1201,4611951758295274070038),(1204,1396148323769171990),(1205,9150593984536427307062),(1207,3416445),(1208,9150593972441799458873),(1211,1544767111539646486),(1212,16980558011),(1215,4464359791307088150553),(1218,7932924192900087103622),(1222,4464634540575601393744),(1223,96217939001494),(1225,1414163272303042586),(1226,16980558043),(1227,3416411),(1228,27506309415048039130251290),(1229,26599578080275080573018134),(1231,1558296054712688666),(1232,103670001262959567227592760),(1233,7674737343057508827270),(1235,3394610784962370650134),(1237,16107421726),(1238,100617059385486),(1240,114361491644555),(1241,1134992872366907451),(1243,9261130318940826394688),(1244,12482723887),(1246,26599578080275080573018137),(1248,8265123215508995563547),(1250,136904365760681),(1251,1121528813534494894),(1252,136902486646953),(1255,4612231007314788417596),(1256,15033172015),(1257,15033811040),(1258,1135030266030686301),(1260,963853891262038105),(1261,13959807111),(1262,15168102569),(1263,8892393620598580404390),(1264,119860056146058),(1265,864792844959056016),(1266,4612208495362153349176),(1267,4612208486566060326968),(1268,37783211917445566571151389),(1269,5050929127934261315144297748938774),(1272,4464503917492159569945),(1274,37783396497499936803749944),(1275,6973711533059362496566),(1276,55314813283370765346365466),(1278,986375739837407374),(1279,1121520566459113619),(1281,1693419986251063352),(1282,64986515114354248252702858),(1283,1135043456143368222),(1286,1116998267818156087),(1288,1666400589724663858),(1290,132506788913291),(1291,644050484868669462),(1292,609134810942670958924904456214),(1293,1000285777286429109445917474850),(1294,837765749099577482),(1295,1396148323836420118),(1296,4611978784842518552598),(1297,1116976274834137143),(1298,292766965087682586),(1299,1126003273486229651),(1303,175929981149239),(1305,7084369466306188484638),(1306,14497276054),(1311,16779255991),(1312,1139548157295632477),(1317,134704537428114),(1318,96719895442927891903873054),(1322,132506252443864),(1327,58034269075645972586151965),(1331,4464634533428104454169),(1333,7527046287531336376458),(1338,74357534931311790071791766),(1339,16107651130),(1340,131954281717904),(1341,2398324455051618361358),(1345,3210102802481504575502),(1346,1116998273120706712),(1347,1441288233086795882),(1350,16510574779),(1351,13872496542762007986201),(1352,132506252296390),(1354,16107405340),(1355,14429675667),(1358,1107986125795041427),(1359,136905574121656),(1363,2066283061724846407694),(1367,3579064714900986707990),(1368,175929981149209),(1369,136904768766118),(1371,3579064711049407315990),(1372,3579064711049407315982),(1373,1288061931101593622),(1375,14430126230),(1376,1126023616599343309),(1377,96218677321870),(1378,7674737343058112921744),(1379,13959913611),(1380,3579082731499056414746),(1382,32039338462675541940060166),(1384,544988886595018777),(1385,2066283061724846440470),(1386,3247018815222519611406),(1387,3247018808627060531226),(1388,27649384504),(1389,563009333223759931),(1390,292764765796057110),(1393,68008497531913405362946182),(1395,1967619063240940104651189438857230),(1397,6715331001493094449206),(1398,119860727742662),(1399,37782289463144991978414102),(1400,9076811512392046551190),(1401,1288077325875011610),(1402,8855256894083166822423),(1404,1108001519159402643),(1406,3210026233591258038303),(1408,135255098253447),(1409,136905574195416),(1411,292766413452713998),(1414,563003285641371677),(1415,3579078226250094305309),(1416,1116992773347090489),(1418,11437373169657520209951),(1423,15168364710),(1424,102266863739015),(1426,75264524164657480039145532),(1427,1126003273486385299),(1428,103371201321342811081539606),(1429,9297978754048064987190),(1430,1139531116342124698),(1431,72846488431799447537066040),(1433,1116992771535577142),(1435,8855446079355061403737),(1439,4612095881731566329887),(1441,1126002723327918234),(1442,36573400654127492019470361),(1443,2048249),(1445,9150693078024834113671),(1446,1585333595798208599),(1448,2176968032515510190102),(1449,116010692018355),(1453,12765709898994048819229),(1454,2048183),(1456,9298167939323516395550),(1457,16107618358),(1459,9335178537559157080276),(1460,226507516026905),(1461,8265006121920630620221),(1462,3579078226249758760989),(1466,1108018014652539078),(1467,132506319511753),(1468,1932094273827299398),(1469,1666526483470696498),(1474,76170370280928969854230582),(1475,13960265743),(1476,1819479540909793286),(1477,135255098466470),(1481,37782510941182860168781846),(1482,9224214310052061986962),(1483,292764764185247758),(1484,1288077325875011598),(1485,977334451627892796),(1486,132506319511734),(1490,136355549823191),(1491,1121523862846480534),(1497,57491260978446982670728657867993333766),(1499,1108003720061845646),(1500,1540340479873966102),(1502,175930249584699),(1504,9335178535359059812533),(1507,4464634536726975143992),(1508,9076640358011872919699),(1509,135255097991303),(1510,16778846375),(1511,842273747377504403),(1512,9297870667657008095262),(1514,12618009843414642122777),(1515,75264524164657480039145531),(1516,138554640113865),(1518,127558516924462),(1521,9335178537559492362413),(1523,16174891209),(1525,134702389682322),(1526,1585333595798167632),(1529,175926222970921),(1531,104577839258251313914986555),(1532,981893582163271818),(1534,12619041168280206852168),(1535,1017931725500956806),(1540,788210208669253766),(1550,1425515),(1552,12953395246),(1553,986391685037899935),(1555,1108005369530622102),(1557,1135039612819472526),(1560,963870386017198219),(1563,13959946375),(1565,15168364583),(1566,121510666264714),(1568,1585335794821455960),(1569,12617969311018801094687),(1573,3209985700644520189966),(1576,842273747645841542),(1578,9335151511560124850348),(1579,56826413423925238221193362),(1580,842269349062525062),(1583,864790096045736000),(1589,1126002722790916142),(1590,16644964472),(1591,9150593986187641815192),(1592,16846225574),(1593,8265123232005697019962),(1594,135255098253481),(1596,11611021358),(1597,7932924197847889428614),(1598,9150449851754554531870),(1599,515043205641529215043431448602),(1600,9187586568370605580455),(1602,9150666048727602815144),(1603,56826413423925238221193367),(1607,15570878630),(1608,10603585566),(1609,9335174027362191507637),(1611,9150404799260976144438),(1612,1117024664621293736),(1613,9150666030035837517881),(1615,1117015867252736089),(1616,986380138286637190),(1617,1558295504688332826),(1620,1008889886528970839),(1622,9076635854963142459558),(1625,9150693078024834056358),(1626,4612231007314519744541),(1631,1121531562716274869),(1632,15201252107413974097985),(1635,806240551976616082),(1638,824246153319178382),(1642,10589070662788589477910),(1643,3209985700644520189978),(1644,43524687209912664546598937),(1655,619035913590084008211354206364),(1657,138555110105305),(1659,6899906541816393212058),(1661,1139540460647653546),(1670,968376736571383955),(1672,101167352135855),(1675,1139513522210095258),(1679,98967590600810),(1682,80273610948655),(1683,9076626847213997572243),(1684,981871590654828571),(1686,3039519),(1687,10551947470167238500377),(1689,10552375365460568563734),(1691,11437373169657520111647),(1693,16643981359),(1695,123617129618052973334986786),(1704,4543799551110257259754182165364767),(1705,86446239720618525130047535),(1712,16174817326),(1714,9076635854963142344851),(1717,990912328974688403),(1721,136905574195384),(1723,1008923974476578905),(1726,12765583798204147130397),(1728,12885426223),(1729,4612122917624928198678),(1731,100616723611694),(1732,103372308143962049745707030),(1734,9187586568370605432985),(1738,14631157850),(1739,9298244508217119260839),(1742,9076626847211648532614),(1747,72846488039968137544212536),(1748,36573585126071831024336951),(1751,79167991570447),(1752,95667175546895),(1755,11843201539279130247199),(1756,3210026233591257939999),(1763,6973711525362110013470),(1766,1080962878159519856),(1768,1135026959979126877),(1774,1288061931101593614),(1777,1966127),(1779,1139547609419407541),(1782,3357703786015062482966),(1784,8117414164280441520276),(1786,87421510402187),(1787,16643981425),(1791,1562782060006227994),(1795,16980074679),(1798,10200932376),(1803,87421711368216),(1804,175929981149225),(1806,9298023790046486437952),(1807,4612231007314788409404),(1810,132504439890062),(1812,788217355763269766),(1815,124257297686697),(1820,74962477695179439113060486),(1826,981896882241519754),(1827,87421510402183),(1828,684613670927802423),(1830,238052656554043),(1838,138005421367465),(1839,75565981279698438646292620),(1841,136905372598445),(1847,124258102993071),(1849,136905372737709),(1852,3209999211993493659677),(1853,3209999211993493659674),(1854,1400667868462891030),(1855,16174620718),(1859,93469629595694),(1860,7084369463005371957271),(1861,11745443975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521488 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28d455f8c2718dd 0x36400c855f0c3a 0x43cd80e310fa 0x13ca02cc0d7106a) (w 0x2afc4ca847917b2 0x16440f861d146a 0x36400c800f0abe 0x35c41a80e310fa)) (q (w 0x21f202cc0010f36 0x1b2c14d82c31876 0x15942b1872b0e42 0x22b402c84c505ca) (w 0x20d4000879b0032 0x264a042c45501ae 0x1b54091816d02de 0x287c36486c50d2e))) (q (q (w 0xbdc1ae881e816f 0x2dc425801b1ad6 0x14bc44488af0c82 0x16404285150a3a) (w 0x22b417284c50006 0x43cd800f0032 0x1d1a000c0d7106a 0x1b9c001c665067a)) (q (w 0x15a446d872b0bf2 0x6e36f8a86801f 0x188c15c8a1f1286 0x15d401240598002) (w 0x2f02042c20104ca 0x81411040b78c86 0x347c05b884b057e 0x4740ee8737010a)))) (q (q (q (w 0x17ec1e483f7115e 0x18b450185690bf2 0x250c46787270c56 0x226c36f86e30dca) (w 0x217c2f188ab0a2a 0xae454340858002 0x21600080850c46 0x215c4478b0d1109)) (q (w 0x96c01240b78f62 0x42e11180248187 0x47e4768d2d07b9 0x3072091c9c90049) (w 0x51c12141259cde 0x25dc0a2414790ae 0x2bcc04f8b9882b3 0x5765a58024813f))) (q (q (w 0x90a0a3c1470f91 0x20b43e288251a52 0x51e0a380d70052 0x12520b6c51b009d) (w 0x233c363895300b6 0x210c6c1885080b7 0x209405d883c82df 0x37c0a28ded0e1a)) (q (w 0xb7c34d8a1e8177 0x2ec42b882d1086 0x5bc42240bb81be 0x6600c8892828b) (w 0x5c60f6808d0d6d 0x12220a2c8410289 0x16c6c44173826e 0x6a64a98b2912a6))))) (q (q (q (q (w 0x6be29b84b71bed 0x11540ddce2f1909 0x228c153848883db 0x12d407784510286) (w 0xb444b584a5096e 0x8160e4888a83ff 0x25a2052c1510149 0x28c379420981de)) (q (w 0x31f42f187d88423 0x37b210bc7c90fb6 0xa43d3422181de 0x88e1a28801024e) (w 0x8a645985d5115d 0x2e62117c3a91431 0x15ec451423192ba 0x9261a181268467))) (q (q (w 0x20e445a83451325 0x3644fc424f90c6 0x17d416c84ce84b3 0x231c35286d515de) (w 0x32b4693829484c7 0x99e0fc861f1a22 0x50c1a2825904c5 0xedc04a848084b3)) (q (w 0xedc04a8ac484c7 0x9b621d848d163e 0x18b20bfc17f0139 0x9743a7826705b2) (w 0x179414c87a912b2 0x1d842cc809d1082 0x242458f8b8b0752 0x30740fc8e6f16ba)))) (q (q (q (w 0x187c427884b108a 0x98c4d1426f88aa 0x50c0be8ab90846 0x98e08d84af076e) (w 0x9c60368e251b61 0xedc73789d304c6 0x98e0a785ad0c3e 0x7e44d68a151439)) (q (w 0x36400b80c484ff 0xea413f806d030a 0x91c737890900be 0x2b9a0c2c4550c3e) (w 0x2662140c4510286 0x1d41388acd0752 0x39c07685190502 0x1fec25b8ded1592))) (q (q (w 0x944e98c1d115a 0x98c04e8451030a 0x1d622a826f0286 0x4bc2748b2f0f3d) (w 0x274133806d05b2 0x2c7c3b083a904fe 0x19b4737890900be 0x115430f824703f2)) (q (w 0x10ec27e84af061e 0x69c0f28d52830b 0x50c121879b0362 0x9b442588ad013a) (w 0x11540c28025183a 0x34ca03ac17d00ea 0x1b8c1c24185834e 0x3bc427884100b6)))))) (q (q (q (q (q (w 0x6143c641e5813a 0x12bc02d80bb0d4e 0x3bc0f2843b09fa 0x209443a8b9d013a) (w 0x115403a883d109e 0xa0c07780788177 0x50c41c88ad11da 0xb84238407988a2)) (q (w 0x6164b584b70506 0x286a0f2cc7f083d 0x2341c18e190682 0x1dc4395806f0dce) (w 0x794211843f17da 0x39c076828100da 0x37b441788310fc6 0x50c0be81850442))) (q (q (w 0x12dc110424388a2 0x90c413885904c7 0x884069407980f2 0x1e421d84fd095e) (w 0x1d405d8313013a 0x1e630f87ef00eb 0x22bc59f82590049 0x69c0a240bb90be)) (q (w 0x3bc496878d0f52 0x2e7404e845114ce 0x209442885fb08aa 0x1e403a883d109e) (w 0x3fe03680fe828b 0x1a0c47a88c711da 0x50c41c824f0db2 0xa0c1708cd6849f)))) (q (q (q (w 0x50c12182231076 0x47c432422388a2 0x47e04e8223104e 0x156170805511f5) (w 0x189c036846f0eb1 0x21943c785fb0062 0x1bfc0f5859900aa 0x11541418121163e)) (q (w 0x47c08d84af01a6 0x1e40a28143049e 0x13b4576405580ea 0x26c41c78a1c80eb) (w 0x5e06c801680f3 0x295420184af165d 0x10ec03a8a9115da 0x4864ac8064823f))) (q (q (w 0xedc22a81251111 0xa2c4108078824b 0x97c6b2801105b2 0x9fc20a80830fea) (w 0x11542d68e6f1212 0x49430f81f903fa 0x49602a88571b2a 0x16645de88d10c4d)) (q (w 0x1d9a0a2c5fb0bda 0x5142dd864f1c9a 0x3aa0a2c5fb068a 0x46c58f86ff095e) (w 0x3ac57e809c81d7 0x215c44682e108aa 0x210c092882d0506 0x46c420405580aa))))) (q (q (q (q (w 0x15453b4125895e 0x7b60f6881e8447 0x12bc25b811b0139 0x7b602a81ec8487) (w 0x15441b8c9b00d5 0x178c422406b83da 0x966092884f10ea 0x1aac47a80e5118d)) (q (w 0xa0c33b867d0e8a 0x2b4c07f8b9681cb 0xcfc07282dd19ae 0xa0c0a180490682) (w 0x1442ff81fe81cb 0x225c04e84510442 0x1aa028c8390506 0x1c4c5d940ff9bee))) (q (q (w 0x1c403780e70a32 0xa046f6804f0e42 0x46c04e896b17da 0x1afc3f180d3085a) (w 0x9640a182e112e2 0x5fe0bf85e283ff 0x99e3b8877b0392 0x61407788f3105d)) (q (w 0x231c06c8297013a 0x1b9403688bb0e4e 0x99c1c28b970dbe 0x9640a1817d03fe) (w 0x2db40d187a683ff 0xc404e896b08a2 0x99e1708b1112e2 0xa5c06980d916a1)))) (q (q (q (w 0x178c417426d8236 0x9b404e81850442 0x3fc0ff807d04ce 0x175401282590286) (w 0x7b40be806b0bae 0x724170817e81ff 0x22344458885105a 0x3fe0f6805501fe)) (q (w 0x200c45185d501c9 0x2b4a0bfc839109e 0x6c411a818584ea 0xa0c324817f0f02) (w 0x213c41c824f0286 0x5fc1708b6282ff 0x134c141818482ff 0x2b320c2c11b01a6))) (q (q (w 0x1c4c0218ca30a46 0x1bc36f86e101ce 0x2c1c1c2870500e2 0xa43b887a70686) (w 0x27473d81430fc6 0x175c2ea817f030a 0x6c464b40438286 0xea422881e504c2)) (q (w 0x1f424688f7013a 0x10c21e85d7004a 0x15403582230286 0x15407480ff03da) (w 0x1a9431280b88087 0x27411088ed19ae 0x154021869480d7 0x1562c2811a8087))))))) (q (q (q (q (q (q (w 0xc72037c0890599 0x22ec369818301fa 0x92038c3810dbe 0x36a441d407d8376) (w 0x288205cc4b7139e 0x3fe44c80fd81de 0x1ef20bfc0ef00b5 0x3f63d3881301fa)) (q (w 0x14ec48289630f55 0x21120c2c55f09ea 0x920d8c84f169a 0x36455d41e59cde) (w 0xd1409a89f90152 0x2c7c08481ca8153 0x3aa084c14f007e 0x7b608d80d305c2))) (q (q (w 0x10ac3738e190521 0x26342e08bc70eb2 0x35942fd82d90c4e 0x26543b9859910a2) (w 0x3074135890903f2 0x211442581250fd2 0xfc42387e7109e 0x7fe22a814f0c3e)) (q (w 0x84c286802b07bd 0x22d405487bb02a6 0x7e44ca8417075e 0x22b437b8c1d1cde) (w 0x7fc0a7861f007e 0xae22a8109013a 0x187c0fc8d651b39 0x189c1df85748153)))) (q (q (q (w 0x347c2fc87350282 0x2f8c33286ad0f6e 0x50619e83410686 0x11a403f83a716e9) (w 0x13d43db810702a6 0x4d412542138c92 0x4c30f82130447 0x1eda125c03f029e)) (q (w 0x116c1bb81530446 0x50412583bf00fe 0x2d345f6851507ee 0x12dc2d6872b0eb2) (w 0xfc22a814f0026 0x397a0a0c5410c82 0x2f8c3db854514d6 0x1b9c1c1833d0686))) (q (q (w 0x4c32085410282 0x50601f8455029e 0x189c1e4819700c5 0x12dc395875917da) (w 0xd142fd89cf1c9a 0x30743cd8141115e 0xbac17380a9004a 0x53c01f82d905d2)) (q (w 0x1154084809d096e 0x166440b803880c7 0x42430f8909132a 0xd0c111414188aa) (w 0x18b41fb83c90426 0x1cac3ac8b4d17da 0x22bc2a088cb096e 0x5040128c1d0026))))) (q (q (q (q (w 0x187c01f80630aa6 0x27425b81ff029e 0x18e01584550212 0x229c0a0c2d90aa5) (w 0x226c60e89950152 0x50440341978c3e 0x1fec60e89950152 0xfc25b819700c6)) (q (w 0x2740ff814f0c3e 0x18e01584550212 0x1b44fa85b100e1 0x287416c83450bf6) (w 0x265405485991132 0x224c4e9890903f2 0x2740ff802b00c6 0x53c30f803f0212))) (q (q (w 0x6ec40f402b88aa 0xae22a802b00c7 0xddc11a8a211169 0x117454b80d901ee) (w 0x2c7c1de81cb08ea 0x1c641c803f16ee 0x1fc1d3859f08d5 0x54c596845b0872)) (q (w 0x3dc74586f681ef 0x11542a08409045a 0x2e241044141807e 0x4fc4a18015011a) (w 0xa0c1c180490dbe 0xb74024813d032f 0x22d41a288391006 0x1eec0a088b51442)))) (q (q (q (w 0x1c404e80ef0156 0x20e42ec8c1d0506 0xac22a884f115a 0xec450c40718086) (w 0x187408d83b701f2 0x18ac19e8a4081f3 0x1c943ac87470362 0x2740bf88cb0dc6)) (q (w 0x1154320854101f2 0x129c07c4141824a 0x50440e885081f3 0xac092882510ea) (w 0x1f920a0c0710086 0x1e9c11680f71d16 0x115419e834317c6 0x6c62a08641007e))) (q (q (w 0x23455d801d1bb9 0x86c10f88bb03aa 0x4d41c18a250dbe 0x1f9404d80f70f4e) (w 0x20c417382e9007e 0x1aea00ec2e10fc6 0x6c400e80898112 0xfc1708835183a)) (q (w 0x1154038802b0282 0x16200ec0430a82 0x236449883501de 0xe5c37c85ef17f9) (w 0xf241fb810702d6 0x1c9c3168b4d17da 0x17f43698959119e 0x251436f86e30dca)))))) (q (q (q (q (q (w 0x13d441881b10702 0x7b404e84b70c92 0x7c45f6410788aa 0x312c392806d169a) (w 0x5ae14180ef02fe 0x7b404e84b7020e 0x292c001410788aa 0x151407b8b2d0dbe)) (q (w 0x2c543d981331286 0x20bc1418e7908e2 0xe32081ed02fa 0x23400181071839) (w 0x7b404e8541003a 0x1c4021802b0282 0xf141fa400388aa 0x2fb4557898d0e4a))) (q (q (w 0x17ec2ee81450846 0x99401e401d896e 0x4c40d18145086e 0x1f94063801d01b2) (w 0xd1405c80d3007e 0x12dc41d8cb50f4e 0xb8441a8c1d0112 0xfc16c8b1112e2)) (q (w 0xac0a081ed013a 0xc22a80710086 0x154c0b5883a803b 0x3fc4174107896e) (w 0x274001801d020e 0x1154038814103da 0x842001c0430056 0xb84046801d8baa)))) (q (q (q (w 0x207c04e808918da 0xc5b18ba514ee 0x10c01f84550056 0x217c2ec805e8007) (w 0x11d408082348057 0x209c431803f01d6 0xd2c69f81c480e3 0x1b543908993169a)) (q (w 0x2adc35288bb0782 0x4d473c8abb15ae 0x3da046c0ef096e 0x540df40f78a82) (w 0xa0c2b281190e42 0x68c12f8068802b 0x19dc00a851502f6 0x12dc01f833d069a))) (q (q (w 0xb9416d82e302a6 0x216c04687ab018e 0xf2422940158fd6 0x310c24b813f0042) (w 0x189c5798b9917da 0x1a9439187070a56 0xa0c48c89cf0ea2 0x1a62fd80ef096e)) (q (w 0x14341d4806d01a9 0x10c42a18461083a 0x8d2063c3a307d2 0x1eac0a980c7002a) (w 0x1fac42d8863011a 0x17ec0348601104e 0x2343d580f710ca 0x1fb4038809d096e))))) (q (q (q (q (w 0x209c1418c1d0112 0x10c01f84550056 0x218c41e885b0fd6 0xd3c001885910be) (w 0x1eda001c00310be 0x103402140158356 0xc5400b807880d3 0x7e405482d9025e)) (q (w 0x11542d6814f007e 0x1a41d0847b14aa 0x5e001843b0086 0xfa42778ae30769) (w 0x154a03cc03f0746 0x212c45688af05d6 0x1e40ce85d91c1a 0x4240a78017004a))) (q (q (w 0x11ec52a84af08aa 0x5f402180690742 0x1154031802b0006 0x5fc3718ab0802f) (w 0x312a015c84f0f1a 0xa0c031c99b11e2 0x27411a82750056 0x141406984af033a)) (q (w 0x14e421d85411046 0xae00b80030086 0x175400d406994ee 0x22450f81e91286) (w 0x3bc636881f05c2 0x2e9404e806916c6 0x10c01f84550056 0x27a00dc003002e)))) (q (q (q (w 0x1d64353878d0d32 0x18ac0bf80ef034e 0x17ec04e811506aa 0x21d442880f90b82) (w 0x115427a87e7109e 0x295406984af0876 0x10c00d83a108f6 0xe02015c0170006)) (q (w 0x8d413a82c1128e 0xea409a8ad680d3 0xfa404e841901fa 0x454034819d09a6) (w 0xac14184af0876 0xe8423d8a5501a6 0x5c00180430036 0x250c66088b480d3))) (q (q (w 0x8d413a82c11442 0xac1418069034e 0xe8423d8a5501a6 0x5c00d80030086) (w 0xac00b8b628057 0x1e60158a7680d3 0x23664d82e11bed 0x1e40468a210451)) (q (w 0x2e9404e806901de 0x6c00b84550056 0x8d413a80628037 0x1414257819d013a) (w 0xa0c21d85411046 0x5c00d8827107a 0xd3c02180030a72 0x266a015c01b10be)))))))) (q (q (q (q (q (q (q (w 0x12bc11a855b045e 0x29540d380c700fe 0xd3c07784550742 0x6144b187ab02a6) (w 0x1fb4038809d01de 0x21942ec80250112 0xc22a82830056 0x218c41e8043007e)) (q (w 0x5c00d882710be 0x22245fb88928007 0x6e17080a0802f 0xae4a186d3008d) (w 0x10ec021c6ef0289 0x18e5908024808f 0x312034c60700fd 0x34c0c640718c2e))) (q (q (w 0x27e2ea87fa80f3 0x28610181c302e1 0xb12062c5810049 0xa0c50f813d0142) (w 0x356202817a8143 0x3e60da81b305dd 0x185c08d84cb176d 0x20d42e98b6281fb)) (q (w 0x4745c440ff81ae 0x11341e0802707ee 0x8cc24b85690aca 0x9a40d7402795aa) (w 0x42ec8c1d004e 0x824101855f013a 0x233c36389530e42 0x2e6462586a71176)))) (q (q (q (w 0x3fc141809d01de 0x302413480a281ff 0x460e85d50112 0x3fe07f806d007e) (w 0x2d8c41183a10991 0x40606b882f01a6 0x7a2083ce491159 0x30742ea808904d2)) (q (w 0x41e01f81b3020e 0x27408082831896 0x36c208cc0ff055e 0x2a5200acc1d002a) (w 0xea420f843b035a 0x824364870b092e 0x2aec00a8a1d03d6 0xabc08080ef007e))) (q (q (w 0x41c50f401580da 0x3bc00a86a70d8e 0x3fc157809d0202 0x12fc3c140158232) (w 0x1b243418abb0f76 0x6b450e81eb0412 0x5407c81b3004a 0xfc157811900da)) (q (w 0x27407f810101de 0x212c2e98a76802b 0x2e742c24015802a 0x5408d861d08aa) (w 0x80c013401581ae 0x1b1c4a987210412 0x2a9c35388bb119e 0x9e14180ef1732))))) (q (q (q (q (w 0x1dc364872711e5 0x1de09e813f0142 0x7c0108e7d0589 0x17bc4678a8e803f) (w 0x2e6456a8aa70d4e 0x2d8a010c2e501de 0x98c45840a181ae 0x1dc57940f99116)) (q (w 0x1b400f87f319aa 0xa0c07780270442 0x129425b8050803f 0x3e42ea85d7003e) (w 0x157c06b809d0142 0x7e53b8015102a 0x7c1348c1d0001 0x6cc5a2878a803f))) (q (q (w 0x46c52a809d0a2a 0x20e4417882d09aa 0x3832013c0d701a6 0xa0c0a1897f0366) (w 0x274c42588ad1112 0x207c0138c1d004a 0x1e2a013c01f002a 0x46c04e81470366)) (q (w 0xdf40698839105e 0xa0c035405181ae 0x29dc6368143174a 0x7c02880e908aa) (w 0x9c134817d002a 0x64044801c802b 0x7601f8015103e 0x2a540d9827512c5)))) (q (q (q (w 0x2d8c1148283035a 0x35c00e899514ee 0xda00ec0150c2e 0x373416280cf03d6) (w 0x1a9c16c825b0d8e 0x1e7406e8d2f01c2 0x197c2ea828301f6 0x29dc5b186470286)) (q (w 0x185c07484550032 0x35c00e881f168e 0x24841fc4019802a 0x33c24f8596803f) (w 0x12bc16c825b0752 0x11441108cd704c2 0xa0c32f81430c2e 0x3a422a8b630c8e))) (q (q (w 0x207c5a3801d01ae 0x5400c8465013a 0x5600a85cd14ee 0x3074000c0011125) (w 0x7625b816c8033 0x3f200cc2690031 0x544d540278766 0x1ae04486f280a3)) (q (w 0x23145d282cf0139 0x9c2e1809c80ef 0x114035803f00ee 0x115440f85d50116) (w 0x64c0cc800101ae 0x6600c82af00a2 0x92013c1d11c71 0x7ec012407783de)))))) (q (q (q (q (q (w 0x33e123822a8143 0x92070c24704e5 0x7e401240f9844e 0x40612b802481ff) (w 0x92041c0830049 0x94c012408b8116 0x4661288024820f 0x9208ec2250049)) (q (w 0x91c4f141359362 0x4fe4648024827b 0x920a0cac30049 0x91c5ff414597f2) (w 0x53e2238024828f 0x920b5c98f0049 0x104c012416d8b42 0x5f612389c682e3))) (q (q (w 0x1d720c2c65f0049 0x28140124193848e 0x6c624d80248333 0x920ddc3890049) (w 0x121401241bf9d16 0x7466888024838b 0x920eac4a10049 0x331c01241ef8476)) (q (w 0x7ee271802483f3 0x14d20ffcc750049 0x2f3c0124203848e 0x5360a680248423) (w 0x9201ac0350049 0x5d4012421398b2 0x6360c6802482eb 0x9210dc5770049)))) (q (q (q (w 0x174012421f9602 0x88e2cd802480bb 0x92112c2b50049 0x38a401242278d1e) (w 0x8b61dc80248457 0x920a5c14b0049 0x5840124187830e 0x1be037802482c3)) (q (w 0x92117c24704e1 0x1ac01240a98152 0x226044802480d7 0x9203cc0790049) (w 0x1c4012402b8056 0x168c034863a804b 0x640d0805080d3 0x14400a87cc80a3))) (q (q (w 0x5aa00ac0190342 0xac00cc0d90266 0x369c5f6402b943e 0x640934051896e) (w 0xb843de89b30162 0x15f42bc85f28033 0x1b4c1f8816a80e3 0x23f451086df01b2)) (q (w 0xf842104233868a 0x13dc036823b8752 0x256438981830932 0x91e39587210d56) (w 0x92e42c8b9310ad 0x93e476892b0be9 0x92e3e480ef0495 0x1e3c74484b90e11))))) (q (q (q (q (w 0x2882128c7ab031e 0xe02129c2df01c6 0x3bc4b142578ce2 0x7be0f787c884b3) (w 0x1f6c3e884b7042d 0x816102888c842f 0x22120a5cc310295 0x13e41b94205840a)) (q (w 0x1eea12dc2430f76 0x96c32b8b6d0392 0xae4011820508a2 0x1ecc2618248840b) (w 0xb0a102c205112e 0x2fcc33e4249929a 0x954034863c84b7 0x9546c640698c2e))) (q (q (w 0x98e2288a8284bf 0xd1a132c51b17ad 0x95448880cd0606 0x1e6c05987b6819b) (w 0x540018a068167 0x9a600a869484cf 0x224a09fc3e1027d 0x52a0e4c5d50392)) (q (w 0xfc102826b831e 0x29dc0e4804500d6 0x5400189ab18da 0xae422a8ba50046) (w 0x5240ca8a94840b 0xae4011879b01c6 0x5240a58a9484db 0x2f43ce8af500d6)))) (q (q (q (w 0x8140cd826d0baa 0xc5d289ab0046 0x9a422a82b9002a 0x29ec3c9414994ee) (w 0x3f4036808b1356 0x3f622a80d10b16 0xd0439f86df04b5 0x95c3628943067e)) (q (w 0x1df20a5c283162a 0x11440728289027e 0x188c32481f301d2 0x3f401182791356) (w 0x9a453b82830292 0x17543fd889b0572 0xb7c034879a81cb 0x1fec0a582d901ca))) (q (q (w 0x188c32485d51136 0xa0c0a480fd0046 0x26ac15c826914ee 0x39632081e080d3) (w 0x22fc11080fb166d 0x2a5412e80e501d2 0x26ac13c80690156 0x3f4011845501a2)) (q (w 0x9a453b82830292 0x4ec49440e58572 0x2a5400b834301f7 0xb7c0718158802f) (w 0x5c0c7879b1aee 0x5e15c802308a2 0x2a543b580fb1af9 0x9ac07dca77002a))))))) (q (q (q (q (q (q (w 0x175444a804500d6 0x3243208451002e 0x8c30b80e50cda 0x29dc141814901fa) (w 0x7a00bc2b904d2 0x44411082d9095e 0x23c037803f01d2 0x26ac03480bd03d2)) (q (w 0x115430b821f01a2 0xa0c0a480fd0046 0x5c15c826914ee 0xd0c09d8048803f) (w 0x19b40ca80c9152a 0x52430b8017003e 0x65a00bc26914ee 0x27c2ea80130136))) (q (q (w 0xa0c1a2825705ba 0xfc051806a803f 0x1260d3879a808b 0x3a401f801f0089) (w 0x87c07e8023049e 0xae44d580030c2e 0xa0c00b822908aa 0x7e00a869514ee)) (q (w 0x14bc32d85e115b5 0x224c3cd818f152a 0x1a611982df0baa 0x63c074845101f5) (w 0x1a444a879d008a 0x23407e802305be 0x5c114801f0466 0x29dc14180150d2a)))) (q (q (q (w 0x138402240698572 0x1a45a386470336 0x7c119808d05be 0x541148a770d2a) (w 0x5e6f180170572 0x7e1db83ff0c51 0xc43d58b0f0045 0x562034c08b031e)) (q (w 0x8d407580231d12 0x90c0f7885700d2 0x1f24431883d0572 0x216422a80150006) (w 0xea44f84069802a 0x3ac21d816d0046 0x11540cd82350f1e 0x218c41e80170572))) (q (q (w 0x1a400a80030f92 0x5442f85d900d3 0x1be1d7807e80d7 0xfc4fe80890455) (w 0x8ec493407f8116 0x210c63984510bca 0xc43d4802300fe 0x22c42282b9031e)) (q (w 0x17602e821a811b 0x31ca04fc17702ad 0x27c2b2826b007e 0x8c071805b0e4a) (w 0x22c046878d00ba 0x1ac15c8845024a 0xc3e3884f08aa 0x4845b440bd802a))))) (q (q (q (q (w 0x5b43c680230752 0x2f421d819b00ba 0xc15c884f0f8e 0x115400b806b002a) (w 0x18b41e4812c817b 0x4e4467800f02f2 0x3c428a852d08e6 0x36a409389450dc6)) (q (w 0x1e8c1a187550162 0x22436e809b01ee 0x31f400b8641007e 0x8c12187d30f7e) (w 0x1f6c035845503da 0xae405e80150006 0x108c2e28aec801f 0x20ac2b480510752))) (q (q (w 0x1b7c37289590e4e 0x90c011800f070a 0x1f4463e87db03da 0x1ac00a80030572) (w 0x3e05e8455002e 0xb8414189430055 0xb8456c802b8116 0x3c05e806b00a3)) (q (w 0xd0c6ff899e8113 0x1eec3c4888d09f2 0x1eea04dc18f00fe 0x38c058809f04d6) (w 0x8c04d82350f3e 0x54044808b00ba 0xa0c22a806b0572 0x2da2007c00f017a)))) (q (q (q (w 0x6743c286b10d0e 0x13f42578b2f0b8a 0x5c035843b03da 0x31f400780bd08aa) (w 0x5400187db0572 0x1ac05e80510113 0xea425789bc80a3 0x5b427e879f0046)) (q (w 0x10ec0cd805d0612 0x1ac00b82b900a2 0x22400780bd08aa 0x540018c90801f) (w 0x38c70b4051801e 0x115402c81ed0046 0x1664568a0d0572 0x1b9439380850ac9))) (q (q (w 0x90c02c87b70eaa 0x27444258a0d115a 0x3c03580150bb2 0x173c011405980a2) (w 0x36c4a185c50a0a 0x1e6c05984af0dbe 0x66c0ca830f09fa 0xb842ec884b0876)) (q (w 0x164028800f00d6 0x3c69d80170572 0xafc16c8d72801f 0x2acc1a381eb0c12) (w 0x16740ee8455030a 0x38c1248bd480a3 0x1e5202cc8450f1a 0x1444de86c916f2)))))) (q (q (q (q (q (w 0x17140eb802300b2 0xc0c24982371926 0x35cc25783d105b2 0xd1c3048cbf1606) (w 0x163c0e281eb0752 0xae422a8ab302fa 0x3c2ce861703ba 0x33436b4051802e)) (q (w 0x185c2ce84410316 0x77415c801500a2 0x5b2007c00f002e 0x11540be40518752) (w 0x8c28d825080b3 0x7bc1128cb510ae 0x1f2442c85d90486 0x20f442f886510c6))) (q (q (w 0x54001800f0572 0x108c028806480d7 0x236c011878d1342 0x17404685fb0ac6) (w 0x21143e385d9024a 0x212c428884f10ea 0x54001800f0572 0x7c2028c06b08aa)) (q (w 0x2fb45a687a101c6 0xac011818f0e42 0x17400c808b05c2 0xae444c88b50fba) (w 0xc442c8402b88aa 0x264c18e81eb043a 0x250c36988cf057e 0xc47e86df0dc6)))) (q (q (q (w 0xd141418455002a 0x19402e8c7c80cb 0x5400182b90c3a 0x12ec053405d88aa) (w 0x154c50889e507f6 0x70c10e85fb0ed2 0x264c18e804d00e2 0x1b4c39e896f057e)) (q (w 0x1b7c37080f11286 0x5400188fd1442 0x288a026c3450506 0x13463e82e10136) (w 0xae4015805d0046 0x1ac00a8003001e 0x154a015c0510506 0x22bc4568a0d0486))) (q (q (w 0x14401585d913a2 0xae007801500d6 0x22d43ee81950031 0x54001800f10ca) (w 0x11a00cc0bd0056 0x11e3ed87c906fe 0x17401183090099 0x2f400c804700d2)) (q (w 0xe8400a80030572 0x6600b800f0056 0xe841ce847b0085 0x212c00a885f002e) (w 0x10ec0ca800f115e 0x17643eb88ad141a 0xac00a80030032 0x10442864019802e))))) (q (q (q (q (w 0x31c225872d0057 0x139c3d581530a12 0xfc0f581cb0752 0x87c2c780d10082) (w 0x1154141824b05fe 0x216c3f5859d0c2e 0x1f24077885910ca 0x10615c85bf0046)) (q (w 0x20f2023c0a10731 0x6400780150082 0x116c0154041802e 0x31c0e6872d0057) (w 0x13d401f89250fd2 0x163c15c85bf0046 0x344273859d0c2e 0x5c00c800f08aa))) (q (q (w 0x269c2da89ea809b 0x210c257851b08a2 0x1f1c077804d02de 0x3c4258851108a) (w 0x7ac15c85bf0046 0x11542c783a905fe 0x5c00c859d0c2e 0x125c257818c809b)) (q (w 0x3bc10486c90e16 0x163c1d482ff03d6 0x1462ce861708aa 0x365a015c02b0871) (w 0x54c015405d8b3a 0x9943e7803f0dba 0x13402887d10fba 0x10402385bf0046)))) (q (q (q (w 0x139c2ce86170b1e 0x115417f805d01a2 0xae400b800f0032 0x1ea42978b24809b) (w 0x6400b8851108a 0x14600a800f022a 0x1f743de80ef0155 0xb6412a891080cb)) (q (w 0x1a612c82570f06 0x1f443d1852f17ad 0xa0c032825300d2 0x10c4026811500a2) (w 0x5422a82ff00ba 0x642df8023001e 0x10602082b9002e 0xc342758411012d))) (q (q (w 0x163c03f8ca100ba 0x5422a864705fe 0x11c2df866d0572 0xf4c73f86170b3a) (w 0x3c00b80190116 0x6415c80590082 0x115417f4041802e 0xae421d805d008f)) (q (w 0x10400b8019001e 0x115403e8b62801f 0x3c5b14017801e 0x17c0a180248033) (w 0xdc6f38a771356 0x3fc00b8b5d0192 0x2640c340258032 0x361c0ab811d00ae))))))))) (q (q (q (q (q (q (q (q (w 0x10607f8617006f 0xd143cd80df121d 0x191c02282290baa 0x29dc05482fd16ba) (w 0x10403680831356 0x9422a8b1f013a 0x640fe80ff00be 0x3fc01b4025802e)) (q (w 0x185c012808b0032 0x4a424c4017802e 0x5140b583a901b2 0x63c1358aeb0f16) (w 0x20b42288b6d0f4e 0x20ec11a85528033 0x25ac00c899500fe 0x34c08d809d105e))) (q (q (w 0x1f140dd821f1072 0x209c41280790006 0x11540078015002e 0x13f428186468033) (w 0x6421d83b514aa 0x1f1404581bb0cda 0x5c06980790006 0x2d8200cc00f002a)) (q (w 0x279c257851514aa 0x963ee83450aa6 0x2a41a282d90a99 0x265401f87dd04ce) (w 0x1664031861f00be 0x1f6c00c845517ba 0xde00a80030f8e 0x2cbc0478a9d193d)))) (q (q (q (w 0x2d743b08175029e 0x2e2c58f805f002e 0xc3ed80ff0c3e 0x640f28415002a) (w 0x10413380248083 0x55c05486dd05b2 0x1154031805f002e 0x1f1c3ed801901fe)) (q (w 0x9601b80150006 0x9201bc5eb0269 0x2f7401b81570116 0x6407f801708aa) (w 0x6407f8017008e 0x540018c91002f 0x1ba44ac8bfc8007 0x20d42ec80168033))) (q (q (w 0x378c00b400f801e 0x5c00a8d80804b 0xbac70b87b6806f 0x212c4578553196a) (w 0x90c4ca80370bb2 0x3c001861f002e 0x2cba020c0171a76 0x179c57c85eb05b2)) (q (w 0x43c37f84ad06da 0x2da2022c61f076e 0x2b4410c842b0032 0x6440c7877d0f36) (w 0x114428e85170f6e 0x1154022809d009e 0xdc01282430006 0x22243fd889b001e))))) (q (q (q (q (w 0x34ec00b85d90082 0x6600b89d1002e 0x14fc20f80d91771 0x10d420f40418102) (w 0x26e400b4045821a 0x74c0218674808f 0x187c21d8017132a 0x3c0128047006e)) (q (w 0xbac08f40438032 0xa62026c3b70592 0x1764444879b0252 0x13bc1d18aed0752) (w 0x12bc2e4804d013a 0x10c323819b09fa 0x9421d866d006e 0x187c00c8003002e))) (q (q (w 0xe00b8d3b001e 0x10cc20f806700dd 0xde30d89948033 0x398c11f86b90cd1) (w 0x2714021c49f0b8e 0x172411b845505fe 0x1674005891f006e 0xd1c65f856a806f)) (q (w 0x54c0158e63081e 0x22bc5eb852f0f6e 0x11c2ec89d110be 0x3442c781cb09ce) (w 0xfc22a82ff138a 0xdc2ce861b03fa 0xc0078025002e 0x2ec4444051802a)))) (q (q (q (w 0xdc02880470bb2 0x5c0078003002a 0x11e00b8c91004a 0x27741da809501c1) (w 0x39cc01b82bd08aa 0x5c00780150b3a 0x94023843b0006 0x11e0878abe806f)) (q (w 0x11c22a89ff15f1 0x8dc02140478c2e 0x167417f89c5123e 0x2c4ca85c908aa) (w 0xc007861b004a 0x1ec73180e08017 0x72c2738ccd0056 0x271440680d11942))) (q (q (w 0x1154323803f05fe 0x28fc0fe8017002a 0xc01b8025001e 0x2e18b80038016) (w 0xa007c28d0005 0xd84001401586ae 0x961af8002802f 0xa015c1670005)) (q (w 0x58c001403782ca 0x1460af80028087 0xa02bc32f0005 0x5540014059865a) (w 0x196198800280c7 0xa033c15b0005 0x544001406986b6 0x1be19a800280d7)))))) (q (q (q (q (q (w 0xa038c3390005 0x190c0014079866e 0x1fe19d800280fb 0xa040c3330005) (w 0xcac00140898c8a 0x23e0858002811b 0xa04ac0f90005 0xa3c001409786b2)) (q (w 0x27619280028137 0xa04fc3630005 0x26dc00140a78652 0x2ae38880028153) (w 0xa058c9790005 0x308c00140b3964e 0x2f664380028177 0xa063cc570005))) (q (q (w 0x2f2400140c998d6 0x36e2228002819b 0xa06fccf70005 0x24c00140e599de) (w 0x3ae68b80028127 0xa078cc550005 0x343400140f79b8e 0x3ee0c9800281f3)) (q (w 0xa07ece070005 0x33ec001410b951a 0x4564fb80028223 0xa048c0910005) (w 0xc1c001411d944e 0x4861068002823f 0xa092c1d50005 0xbe40014127972a)))) (q (q (q (w 0x4b613b80028253 0x1209aca750005 0x84400140058016 0x4e65a180028017) (w 0xa09dc14d0005 0x84c0014035806a 0x50e1168002827f 0xa0a2c2f50005)) (q (w 0x314400141498b56 0x29605280028297 0x6c2001c9130005 0x4e406481418282) (w 0xbec03b81208193 0x317c00d84f080ef 0x39fc6b08141029e 0x18c03581da8037))) (q (q (w 0x53e30d80b0829b 0x40422482f30241 0x17da0a8c077011e 0xf9427b80050b6a) (w 0x25bc07380ed0546 0x91c37387130e7a 0x114439587210e46 0x27604e8092800b)) (q (w 0x39e01186b10371 0x1e9c41d83550705 0x1f72076c8270052 0x1f6c51987c9149a) (w 0x556610844882a7 0x2d9a0abcbd10f91 0x22429c831908b6 0x1754000869482b3))))) (q (q (q (q (w 0x8c5b18c6d0392 0x28e0518455174a 0x3a411481af1b05 0x8c0a480c504f2) (w 0x8a20adc455174a 0x1c2454a851b0006 0x72444a853707fa 0x31b413c80e90d2a)) (q (w 0x8c0ad821716c6 0x28e0518455174a 0x22403c801502a9 0x6cc3cd415b811e) (w 0x175411484510b96 0x56c5b18c6d01d2 0x11545d280230292 0xd920adc0a30076))) (q (q (w 0xb842fd89e50bbe 0x2d8c34a8c6d0452 0x2b0419e811f02b2 0x11545d2808900f2) (w 0x1d1c446411f8076 0x5665b18695100a 0x57e413880510ad 0xd5441d8805111d)) (q (w 0x2a540a9815902be 0xcf409b870482a7 0x1f40018079152a 0x256c0248a948007) (w 0xc11485fb125a 0x1a542ea82e108a2 0x31b44d5827901d2 0x8c0ad811f16c6)))) (q (q (q (w 0x28c01d8455174a 0x107c3ad85928007 0x12605083bb0c66 0xe22a8003027e) (w 0x25e00a8097093d 0x1b7c4a18d371355 0x1543a382e10046 0x7fc65981eb006a)) (q (w 0x27c012849e80ab 0x25c02a86948147 0xcf40ff8b631966 0x1fc040866b08aa) (w 0x326464740038006 0xeec31989db03be 0x15609f82930142 0xc02a800f02a9))) (q (q (w 0x98c5b14097811e 0x3c04e411f81d2 0x276047800300aa 0xb842fd85371031) (w 0x31b434a82290392 0x11545d2802316c6 0x1d143988b7a82ab 0x226c12b88cb06a2)) (q (w 0x175417085fb0ff6 0x31b44d586950452 0x2740aa803b16c6 0x8c00784490402) (w 0x23c13e8ba500aa 0xee22a80970006 0x49c02ac0c30021 0x3a204bcc210272))))))) (q (q (q (q (q (q (w 0x12dc13c82291b06 0x1b2c1628b62813b 0xb541d480e70e1a 0x27406281b3008a) (w 0x22413e80270106 0x32cc0f5815d0006 0x8c01a80970cd6 0x5246108455174a)) (q (w 0x3c02a40458076 0x1160018c21008a 0x1a5202ac1a90d4d 0x1b44d58b63016a) (w 0x1c4064833d012f 0xf540744071806a 0x4341d48b6304f2 0x20c53c8019073e))) (q (q (w 0x8c13e80270526 0x20ba013c455174a 0x31642c88950392 0x54c34a81a706cd) (w 0x1b244a186830dbe 0x27406280ef058a 0x11545d280231356 0x3240148b848193)) (q (w 0x3c308809d018a 0x32cc0f582c7004e 0x19ac03e808903fe 0xd45d2802300e2) (w 0xec001827d037e 0xbc2001c455008a 0x9e03e81290272 0x107a01dcd610005)))) (q (q (q (w 0xeec31985930bd6 0x387470f40458142 0xe02038c86510b2 0x161c20f409d9b6e) (w 0x9144ef85eb0cda 0x41c08c82cb07d2 0xc82062c00308aa 0x3261db8b1f0202)) (q (w 0x2e417089c10e09 0x1c607789d500e2 0x1eec228813704c1 0xc841d48071111a) (w 0x27542558305020e 0x23c73f8449014a 0x11540648023067a 0xc842c38c2a814b))) (q (q (w 0x29421d866d020e 0x4fc01d8079018a 0x39fc22480eb008a 0x1e6047800308aa) (w 0xfac277812f0255 0x1004307856b037a 0x10741f784050746 0x41c08c8c710bd6)) (q (w 0x8f404683d70192 0x3ac03c866b0112 0x11243a6803b012a 0x11409f808f1cfe) (w 0x4fc007800308aa 0xc73f8449008a 0x1fa03cc455011e 0x317a013c07d004e))))) (q (q (q (q (w 0x940778e87142e 0x45404f80a301ee 0x1c425540a3867a 0x14940b940718046) (w 0x21943d588570152 0x1b40f340a58112 0x29417080b5013a 0x2ccc2aa409d81de)) (q (w 0x209c41d882d0f4e 0x1e8a04ec089013a 0x1f3c3ee8a0713d2 0xd205ac7c918fa) (w 0x8c05180b5013a 0x22419e8d610626 0x39fc013807f0102 0xbc203fc0790006))) (q (q (w 0x39fc044813906f2 0x31609c81fa8173 0x12073c3130005 0x25ac4178c410a36) (w 0x21940548a10800b 0x250c39f86df145e 0x2a607782c50d8a 0x163f180050045)) (q (w 0x20d441d882d0052 0x7e40f580a9104e 0x8c13e81fb001e 0x232c3a24029806a) (w 0x1f2463e87dd10f2 0xa6011827d0052 0x29641380ef0149 0x2cac07782e115b9)))) (q (q (q (w 0x2d204ec09d014a 0x1f243ee87a306aa 0x9f401a8029013a 0x2e406280e70046) (w 0x39fc013807f0076 0x14da001c0790006 0x1a9c34a817f0392 0x9e0118b6315e6)) (q (w 0x34c077805515e5 0x40c27e8029895e 0x8c01380f10c1a 0x9e4d58455174a) (w 0xdc053808f0266 0xc22a8049027e 0x265c2d3403b8292 0x1a9411480e900ab))) (q (q (w 0x26ac5b1807995e6 0xdc01d807f952a 0x31b4024813f00d6 0x4cc22a8ba50046) (w 0x24c03f403b8006 0x4fc01b806b0076 0x4cc5d280230092 0x115400180a7011e)) (q (w 0xdc022813e8077 0x12601d84550006 0xfbc1878be70471 0x5240de80c10876) (w 0x1d3403280a7012a 0x1240478e7f0892 0x1154022813f00d6 0x1292054c0030076)))))) (q (q (q (q (q (w 0x1a9c0d48997133e 0x2e657980ef0d4a 0x20ec4168005104d 0x8c4ea80b9106a) (w 0x1d42c38638800b 0x6dc09782b680eb 0x19b403a8a5519e6 0x55c18240b98876)) (q (w 0x358405c89d5000a 0x8c03580ad0152 0x1140648449027e 0x23c099874d1cfe) (w 0xc02b8065014e 0xee024803b08aa 0x6fc00985d50de5 0xc01b802b008b))) (q (q (w 0x25c0a040498076 0xd40a48129002e 0xcf422a8ba50046 0x1ac031804480af) (w 0x8c02b807e808b 0x24a02bc455174a 0xd40a48129004e 0xec024804500ae)) (q (w 0x11403f80030266 0xc0998ba50046 0x9e02484550076 0xac0ed81d90035) (w 0xae0df8133006e 0x2cc2f48ac7039d 0x6c00b811100de 0x6fc099807d0252)))) (q (q (q (w 0x20b402a87a6802f 0x60411886a51076 0xb8436f80ec808b 0x11400280a51176) (w 0x11601180350302 0x19b403a80290ae1 0x16405a80710876 0xa60118133067a)) (q (w 0x3947438bcd0841 0x31f45e34049825a 0x144ea87d1140e 0x162461540058046) (w 0x4c202ace87083e 0xb6411a82bb01a6 0x2740528045172e 0x1e8a022c023006a))) (q (q (w 0x1143e787dd14be 0x5a4056805500da 0xe8421d803d158e 0x5340148049000a) (w 0xde400d8b9d12c2 0x1d3401580171ac2 0xc09981bf006a 0x115401d80271cfe)) (q (w 0x162ea80128007 0xc22a89dd038d 0xfac01c8880802f 0xe8c20081b909de) (w 0x1b8c1f78959119e 0x17ac1c2841d0dbe 0x3d416c8089020e 0x7440cc80d9023a))))) (q (q (q (q (w 0xea4019872f03b6 0x112406d8599026a 0x16b42c881e51716 0x17c047809508aa) (w 0x187c00b80b101fe 0x179c143401b8006 0x23342c88a070bd6 0x74406c82d908aa)) (q (w 0x494036813b0b2a 0x3fc02f801b1b0e 0xc30f80170162 0x2fc305845e8007) (w 0x29e200bc00f056e 0x5c08b81a50346 0x3541f740178196 0x26405f841d0c62))) (q (q (w 0xc041858a79022e 0x22400780cb002e 0x4dc03c4017811a 0x3a4013ca950037) (w 0x19b4044802316c6 0x26aa014c9ab0c2e 0x2d8c0748a950036 0x19b400b80288037)) (q (w 0x4fc00780eb012a 0x185c04781850892 0x41c001801f08aa 0xa603e8b46802f) (w 0x11540018617043d 0x1945a34017802e 0x2d1a00bc003002e 0xd6001802b8112)))) (q (q (q (w 0xe61b6858b0225 0xf9a01dc0690145 0x185c0ff80c7047e 0xf600b84550006) (w 0x62402982071035 0x2a7c31d858902e2 0xec0408beb054a 0x1154068861703fe)) (q (w 0x15ba022c0831d0e 0x2fac54f863b0b12 0x5418088770102 0x122a024ce870c2e) (w 0xcf41588d511736 0x34c01380b680a7 0x204154848b095e 0x27544d580a500a6))) (q (q (w 0x9e30580230aae 0x9c47b818b1901 0x641d1860b04be 0x3a1c022804904f6) (w 0xf40f181db0106 0x7fc01c802308ce 0xa430b812708aa 0x6601a80170006)) (q (w 0x20405e8b53157d 0xedc0918011013e 0x165c1d4811e804f 0x30f4025806d042a) (w 0x31e44d5824102f6 0x185c22a81ff0076 0x11fc6f8403d8046 0xec04080af007a)))))))) (q (q (q (q (q (w 0x11540ff80d10022 0xc30b80270046 0x640068035002e 0x3a446e8a94804f) (w 0x2dac6a8403b8aca 0x30c4d5803b1132 0x82c4ea84af00da 0xa4232811b003e)) (q (w 0x6c011403d8006 0x7fc008803d0037 0xc014861708aa 0x4600c8035004e) (w 0x1b44d5803b1aa1 0x119400f820b13aa 0x12bc00d80030052 0x5415682b30c76))) (q (q (w 0x3c040833d004a 0xa430b80190022 0x3e01a80170006 0x1ac03180050121) (w 0x2a5c01c4005801e 0x4403f80228023 0xa422a802b000a 0x1600781330006)) (q (w 0x28474384551795 0xc00b80050c2e 0x3e1bc8346800b 0x4630b866d1cba) (w 0x5615582a51ae5 0x10ec01188c1016d 0x4cc0a685bf00ba 0x63425780150102)))) (q (q (q (w 0x2840088cbf1ac2 0x203463882230752 0x167433684550112 0xc0148617000a) (w 0x2c0fc82d6800b 0x185c4d588cd01b2 0x54403682d900be 0xc09082f302c2)) (q (w 0xbcc007800501fe 0x1407f80770242 0x8fc05e40038006 0x89c0ec400582d6) (w 0xc0338051011e 0x5140f1808f000a 0x361a002c0030286 0x50c0a2808f0116))) (q (q (w 0x8a001c0050006 0x5f41db8a0d1b72 0x9346f1822f10be 0x52422a80030bb2) (w 0x2e6f18002800b 0xc458f802d028d 0x374077879b0046 0x176442f8a0d119a)) (q (w 0x14005817d0292 0xc64884550006 0x80a002c00309ba 0x187458f86ff041e) (w 0x217c50688cc801f 0x28346dc40118bb2 0x442ec824d10be 0x5f4007802301de))))) (q (q (q (q (w 0x46005800308aa 0x22b2000c5d90001 0x12bc2ec8e0d0042 0x11ec2c38a55170e) (w 0xe8456081b30e5a 0x22433680010876 0x3c011800502fa 0x2c008800308aa)) (q (w 0x22245ad87b6802b 0x1a942ec8997115e 0x101c3bc40179732 0xed40da876d07c2) (w 0x6b400b806d00e6 0x8c00880150002 0xc0058455001e 0x13740018c91000a))) (q (q (w 0xbec37e40058006 0x5621f8c2a8023 0x1e6c7398d770fbd 0x4417982fd068e) (w 0x2e9a008c5bf10fa 0x24440fb84af00c2 0x21f4228859d0022 0x546d740118b7e)) (q (w 0x42c444801100da 0x176430d800b0b3a 0x46002814f0006 0x22401f814b01f5) (w 0x2bc402640158006 0x60c62080d913a2 0x1d643ab86ab0e4e 0x166411784af0c4e)))) (q (w 0xedc08d85fb1112 0x217c45781090dfe 0x18840588455115a 0x1764008800501ae) (w 0xbc00b0006 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,15033966639),(1,46),(2,1491102),(5,240),(7,124259243835439),(8,16711401503),(9,80273610948714),(10,120408805425286),(11,14429700127),(14,37783396452457892343898146),(17,14362787926),(23,7969961814377792397450),(27,14698111123),(31,1794187),(32,12618509782560329629783),(33,14698143899),(35,1121514516997464211),(39,32040113302519172186169378),(40,10671579275),(45,127243907022870158676254742),(51,10671579283),(64,103366039781530),(66,36573917189986456011472951),(68,2056411),(77,12282388627),(85,1112489723945967759),(93,120409141100703),(102,1107986124788383891),(103,94569476735023),(107,1581239),(111,824258249020907674),(112,864785697730592815),(121,175926222970905),(124,118209849516179),(125,1125997773713391663),(126,2072759),(147,1125999973810520210),(158,864792844824608815),(163,1017931725500629039),(190,1121528813534494767),(238,139104395567159),(254,1499271),(329,100067639189650),(469,8892303521663098486890),(554,227),(726,132506319249577),(886,103916131229846),(1020,7932816104309470052406),(1138,100615985512583),(1148,968374535870169230),(1174,37783211917454912755327005),(1196,3383639),(1218,7932924192900087103622),(1256,15033172015),(1260,963853891262038105),(1261,13959807111),(1264,119860056146058),(1286,1116998267818156087),(1346,1116998273120706712),(1460,226507516026905),(1507,4464634536726975143992),(1563,13959946375),(1597,7932924197847889428614),(1608,10603585566),(1620,1008889886528970839),(1638,824246153319178382),(1644,43524687209912664546598937),(1682,80273610948655),(1748,36573585126071831024336951),(1768,1135026959979126877),(1777,1966127),(1786,87421510402187),(1826,981896882241519754),(1827,87421510402183),(1849,136905372737709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2521488 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0xfc00a80370025 0x27640d58cd88033 0x27443db81a70f36 0x2224228801d125a) (w 0x3f445785fb0032 0x22b43fd885f10fa 0x442ec801703fa 0x324400280d70006)) (q (w 0x78c06740058006 0x4607d81270526 0x31ea00bc08913c1 0x7f40878df5008e) (w 0x6e0be80028033 0x5a00fc6ed0101 0x10c472240218066 0x51a012c9db0776))) (q (q (w 0x33a013c00308aa 0x2ec01f88af03ba 0x2f1c19e88890bf6 0x12dc0428da9009e) (w 0x217c00d8a0d115a 0x11544e888350ff6 0x2c00280270046 0x37a00dc0030bb2)) (q (w 0x2a1418a81c1019e 0x33407c81f5025e 0x37d403d87f9005e 0x64310810f11f2) (w 0x32a2013c2b90006 0x13c00e84af0756 0x222407e8dd1115e 0x274400a87fb10fa)))) (q (q (q (w 0x2c002801b004e 0x4200ac0030bb2 0x391c0fe8033002e 0x540038009010e) (w 0x4a00ac003000a 0x5e002806700a2 0x10c00b80870049 0xc2ec801500a2)) (q (w 0xa00ac00b000a 0xa000c0150002 0x16a007c455001e 0x3cc45686e313b2) (w 0x1e6c41a817d01c6 0x8c2ec8de310be 0x3e22a8003001e 0x261407c8a850279))) (q (q (w 0xc08780191bea 0x560028001033e 0x378c73985ad01c1 0x40cf84550006) (w 0x33c00f4017800a 0xb4c0fa8a85062a 0x333408280ab019a 0x102006c00d0136)) (q (w 0x10ec4ec8b6912b2 0x1e6c43e88ad0026 0x342ec8de310be 0xc0078015002e) (w 0x391a006c001000a 0xc00880870042 0x340048007000a 0x66c002800d11ca))))) (q (w 0x12003c001000a 0x1e00380010342 0x2c692843b186d 0x19c02880010006) (w 0x5000e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h80 h88 h95 h97 h103 h111 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u51 := (R u115 Z2594 115)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521488 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4010,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u98 Z1936 98),Z2977⟩,⟨⟨(R u103 Z341 103),Z4122,(R u103 Z341 103),(R u103 Z341 103)⟩,(R u57 Z1242 57),(R u98 Z2154 98),Z3333⟩,⟨Z547,Z1433,Z2308,Z3697⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3916⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1046,(R (R (R u103 Z2010 103) u111 111) u119 119),(R u127 Z3063 127)⟩,⟨⟨(R u1 Z414 1),Z4146,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1302 18),Z2212,Z3456⟩,⟨(R Z587 u16 16),(R (R Z1471 u31 31) u61 61),Z2337,Z3758⟩,⟨(R u80 Z813 80),(R u98 Z1737 98),(R u115 Z2680 115),Z3939⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4054,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u88 (R u82 Z1114 82) 88),Z2051,(R u127 Z3153 127)⟩,⟨Z459,(R (R Z1364 u31 31) u59 59),Z2235,Z3559⟩,⟨Z633,Z1502,Z2363,Z3837⟩,⟨(R u80 Z829 80),(R u34 Z1800 34),Z2762,Z3962⟩⟩,⟨⟨⟨Z244,Z4075,Z244,Z244⟩,(R u88 Z1213 88),(R Z2112 u97 97),(R Z3224 u128 128)⟩,⟨Z521,Z1401,Z2266,Z3615⟩,⟨Z659,Z1533,Z2446,Z3874⟩,⟨(R u82 Z909 82),Z1852,(R u55 Z2862 55),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z986 18),(R u98 Z1943 98),Z3004⟩,⟨⟨(R u103 Z345 103),(R Z4128 u117 117),(R u103 Z345 103),(R u103 Z345 103)⟩,Z1262,(R u98 Z2163 98),Z3385⟩,⟨Z554,Z1439,Z2320,Z3719⟩,⟨(R u80 Z755 80),(R u80 Z1644 80),(R u115 Z2630 115),Z3922⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1071 u117 117),Z2028,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u1 Z426 1),Z4152,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1322 82),(R Z2219 u111 111),Z3465⟩,⟨(R u80 Z598 80),Z1481,Z2342,Z3763⟩,⟨(R u80 Z817 80),Z1746,Z2691,Z3945⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4058,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u55 Z1142 55),Z2063,Z3177⟩,⟨Z488,Z1370,Z2250,Z3578⟩,⟨Z645,Z1507,Z2368,Z3848⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),Z2795,Z3966⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4083,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u88 Z1217 88),Z2117,(R Z3229 u128 128)⟩,⟨Z528,Z1412,Z2270,Z3620⟩,⟨Z666,Z1538,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3881⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1880 103),(R u88 Z2901 88),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u88 (R u82 Z1007 82) 88),(R u103 Z1985 103),(R Z3013 u121 121)⟩,⟨⟨(R u80 Z384 80),Z4134,(R u80 Z384 80),(R u80 Z384 80)⟩,(R Z1283 u121 121),(R (R Z2191 u47 47) u59 59),Z3420⟩,⟨Z558,Z1443,(R Z2326 u111 111),Z3730⟩,⟨(R u80 Z805 80),(R u34 (R u1 Z1666 1) 34),(R (R u115 Z2642 115) u119 119),Z3926⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1082 18),(R u103 Z2040 103),Z3111⟩,⟨⟨(R u65 Z441 65),Z4163,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1331 82),Z2224,Z3495⟩,⟨Z615,Z1493,Z2354,Z3774⟩,⟨(R u80 Z821 80),(R u103 Z1779 103),(R u55 Z2704 55),Z3951⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4064,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u88 Z1156 88),(R u57 Z2076 57),(R (R Z3200 u61 61) u64 64)⟩,⟨Z498,(R Z1389 u95 95),Z2255,Z3587⟩,⟨Z650,Z1513,Z2374,Z3859⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R Z2802 u117 117),Z3972⟩⟩,⟨⟨⟨Z305,Z4099,Z305,Z305⟩,(R u88 Z1228 88),(R u34 Z2126 34),Z3318⟩,⟨Z532,Z1423,Z2274,Z3637⟩,⟨(R Z693 u16 16),Z1545,(R (R Z2482 u111 111) u128 128),Z3901⟩,⟨(R u115 Z950 115),(R u34 Z1906 34),(R (R (R u57 Z2933 57) u59 59) u61 61),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4026,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1023,(R (R (R u103 Z2005 103) u111 111) u119 119),(R u127 Z3050 127)⟩,⟨⟨(R u88 (R u80 Z399 80) 88),Z4140,(R u88 (R u80 Z399 80) 88),(R u88 (R u80 Z399 80) 88)⟩,(R u18 Z1293 18),(R (R Z2196 u47 47) u59 59),Z3439⟩,⟨Z562,Z1455,Z2331,Z3739⟩,⟨(R u80 Z809 80),(R u34 Z1719 34),Z2647,Z3933⟩⟩,⟨⟨⟨Z159,Z4048,Z159,Z159⟩,(R u88 (R u82 Z1103 82) 88),(R u103 Z2044 103),(R Z3119 u128 128)⟩,⟨(R u65 Z449 65),Z1341,Z2230,Z3524⟩,⟨Z626,(R Z1497 u95 95),Z2358,Z3823⟩,⟨(R u80 Z825 80),(R u103 Z1790 103),(R u55 Z2716 55),Z3957⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4070,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1181 u95 95) u119 119),Z2094,Z3212⟩,⟨Z512,Z1394,Z2259,Z3595⟩,⟨Z654,Z1528,Z2379,Z3864⟩,⟨(R u82 Z902 82),(R u98 Z1837 98),(R u63 (R u55 Z2821 55) 63),Z3977⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4116,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u88 Z1233 88),(R u98 Z2145 98),Z3325⟩,⟨Z543,Z1427,(R (R Z2299 u47 47) u61 61),Z3644⟩,⟨(R u80 Z713 80),Z1550,(R u34 (R u18 Z2551 18) 34),Z3908⟩,⟨(R u115 Z961 115),(R u34 Z1918 34),Z2965,Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4013,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z972 18),(R u98 Z1937 98),Z2978⟩,⟨⟨(R u103 Z342 103),Z4123,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u57 Z1248 57),(R u98 Z2157 98),Z3337⟩,⟨Z548,Z1436,Z2310,Z3706⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3918⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4033,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1051,Z2011,Z3071⟩,⟨⟨(R u1 Z415 1),Z4149,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u18 Z1303 18),Z2216,Z3460⟩,⟨(R Z588 u16 16),(R (R Z1473 u31 31) u61 61),Z2338,Z3759⟩,⟨(R u80 Z814 80),(R u98 Z1739 98),(R u115 Z2681 115),Z3940⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4055,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u88 (R u82 Z1115 82) 88),Z2052,(R u127 Z3154 127)⟩,⟨(R Z483 u2 2),(R (R Z1366 u31 31) u59 59),Z2240,Z3572⟩,⟨Z634,Z1503,Z2364,Z3840⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1801 34),Z2773,Z3963⟩⟩,⟨⟨⟨Z249,Z4077,Z249,Z249⟩,(R u88 Z1214 88),(R (R Z2114 u97 97) u121 121),(R Z3225 u128 128)⟩,⟨Z522,Z1403,Z2267,Z3616⟩,⟨Z660,Z1534,(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨(R u82 Z910 82),Z1860,(R u55 Z2865 55),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u88 (R u82 Z997 82) 88),(R u98 Z1948 98),Z3007⟩,⟨⟨(R u103 Z346 103),Z4129,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1264,Z2166,Z3412⟩,⟨Z555,Z1440,(R Z2323 u111 111),Z3722⟩,⟨Z761,(R u88 (R u80 Z1646 80) 88),(R u115 Z2636 115),Z3923⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4039,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1072 u117 117),Z2029,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4158 u117 117),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1323 82),(R Z2221 u111 111),Z3467⟩,⟨(R u80 Z604 80),Z1482,Z2343,Z3764⟩,⟨(R u80 Z818 80),(R (R Z1769 u39 39) u51 51),Z2699,Z3946⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4060 u117 117),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u55 Z1145 55),Z2064,Z3196⟩,⟨Z491,Z1375,Z2252,Z3579⟩,⟨Z646,Z1508,Z2369,Z3849⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1812 34),Z2799,Z3967⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4085,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u88 Z1218 88),(R u34 Z2119 34),(R u127 Z3253 127)⟩,⟨Z529,Z1413,Z2271,Z3632⟩,⟨Z671,Z1539,(R u80 Z2474 80),Z3895⟩,⟨Z917,(R u103 Z1882 103),(R u88 Z2904 88),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4023,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u88 (R u82 Z1009 82) 88),(R u103 Z1988 103),(R Z3015 u121 121)⟩,⟨⟨(R u88 Z385 88),(R Z4136 u117 117),(R u88 Z385 88),(R u88 Z385 88)⟩,(R Z1285 u121 121),(R Z2192 u47 47),Z3432⟩,⟨Z559,Z1445,(R Z2328 u111 111),Z3733⟩,⟨(R u80 Z806 80),(R u34 (R u1 Z1668 1) 34),(R (R u115 Z2643 115) u119 119),Z3929⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),(R u103 Z2041 103),Z3112⟩,⟨⟨(R u65 Z443 65),Z4164,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1332 82),Z2227,Z3496⟩,⟨Z618,(R Z1494 u95 95),Z2355,Z3793⟩,⟨(R u80 Z822 80),(R u115 Z1780 115),Z2706,Z3952⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4065,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1158 88),(R u57 Z2080 57),(R (R Z3201 u61 61) u64 64)⟩,⟨Z501,(R Z1390 u95 95),Z2256,Z3589⟩,⟨Z651,Z1515,Z2375,Z3860⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),(R Z2804 u117 117),Z3973⟩⟩,⟨⟨⟨Z308,Z4101,Z308,Z308⟩,(R u88 Z1229 88),(R u34 Z2134 34),Z3319⟩,⟨Z539,Z1424,Z2275,Z3639⟩,⟨(R Z694 u16 16),Z1546,Z2488,Z3902⟩,⟨Z951,(R u34 Z1910 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4027,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1032,(R (R u103 Z2007 103) u119 119),(R u127 Z3051 127)⟩,⟨⟨Z406,(R Z4143 u117 117),Z406,Z406⟩,(R u18 Z1296 18),Z2200,Z3445⟩,⟨Z563,Z1464,Z2332,Z3741⟩,⟨(R u80 Z810 80),(R u34 (R Z1729 u2 2) 34),(R Z2670 u51 51),(R Z3935 u117 117)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4049,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u82 Z1107 82),(R u103 Z2045 103),(R Z3120 u128 128)⟩,⟨(R u65 Z450 65),Z1343,Z2231,Z3525⟩,⟨Z628,(R Z1499 u95 95),Z2359,Z3824⟩,⟨(R u80 Z826 80),(R u115 (R u103 Z1791 103) 115),Z2753,Z3959⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4071,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u88 Z1210 88),Z2097,Z3220⟩,⟨Z513,Z1398,Z2261,Z3596⟩,⟨Z656,Z1529,Z2380,Z3866⟩,⟨(R u82 Z903 82),(R u98 Z1839 98),(R u55 (R (R Z2829 u39 39) u51 51) 55),Z3979⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4117,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u88 Z1234 88),(R u98 Z2148 98),Z3327⟩,⟨Z544,Z1429,(R (R Z2300 u47 47) u61 61),Z3651⟩,⟨Z722,Z1552,(R u34 (R u18 Z2557 18) 34),Z3909⟩,⟨(R u115 Z962 115),(R u34 Z1922 34),(R u57 Z2966 57),(R Z4007 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4014,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R u98 Z1938 98),Z2991⟩,⟨⟨Z343,Z4124,Z343,Z343⟩,(R u57 Z1251 57),(R u98 Z2158 98),Z3339⟩,⟨Z550,Z1437,Z2311,Z3716⟩,⟨(R (R Z750 u31 31) u47 47),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3919⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4034,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1052,Z2025,Z3087⟩,⟨⟨(R u1 Z417 1),Z4150,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1316 82),(R Z2217 u111 111),Z3462⟩,⟨(R Z590 u16 16),Z1478,Z2339,Z3760⟩,⟨(R u80 Z815 80),(R u98 Z1742 98),(R u115 Z2682 115),Z3943⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4056,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u82 Z1120 82),Z2054,(R u127 Z3166 127)⟩,⟨(R Z484 u2 2),(R (R Z1367 u31 31) u59 59),Z2242,Z3574⟩,⟨Z637,Z1504,Z2365,Z3841⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1802 34),Z2793,Z3964⟩⟩,⟨⟨⟨Z262,Z4078,Z262,Z262⟩,(R u88 Z1215 88),(R (R Z2115 u97 97) u121 121),(R Z3226 u128 128)⟩,⟨Z524,Z1404,Z2268,Z3618⟩,⟨Z663,Z1535,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3876⟩,⟨(R u82 Z912 82),Z1872,Z2897,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4018,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z998 82),(R u98 Z1949 98),Z3010⟩,⟨⟨Z347,Z4131,Z347,Z347⟩,Z1267,Z2170,Z3417⟩,⟨Z556,Z1441,(R Z2324 u111 111),Z3724⟩,⟨(R (R Z776 u95 95) u111 111),(R u88 (R u80 Z1649 80) 88),(R u115 Z2640 115),Z3924⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1074 u117 117),Z2031,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z437 65),(R Z4160 u117 117),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1325 82),(R Z2222 u111 111),Z3488⟩,⟨(R u80 Z608 80),Z1483,Z2344,Z3765⟩,⟨(R u80 Z819 80),(R u103 Z1777 103),(R u55 Z2701 55),Z3947⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4061,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u55 Z1148 55),(R u57 Z2067 57),(R (R Z3198 u61 61) u64 64)⟩,⟨Z492,Z1377,Z2253,Z3582⟩,⟨Z647,Z1509,Z2370,Z3854⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1815 34),(R Z2800 u117 117),Z3970⟩⟩,⟨⟨⟨Z300,(R Z4093 u117 117),Z300,Z300⟩,(R u88 Z1223 88),(R u34 Z2122 34),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u119 119) 127) u128 128)⟩,⟨Z530,Z1420,Z2272,Z3633⟩,⟨Z678,Z1541,(R u80 Z2476 80),Z3896⟩,⟨(R Z940 u51 51),(R u103 Z1893 103),(R (R Z2906 u119 119) u128 128),Z3988⟩⟩⟩,⟨⟨⟨⟨Z88,Z4024,Z88,Z88⟩,(R u82 Z1011 82),(R u103 Z1991 103),(R Z3016 u121 121)⟩,⟨⟨(R u88 (R u80 Z387 80) 88),Z4137,(R u88 (R u80 Z387 80) 88),(R u88 (R u80 Z387 80) 88)⟩,(R Z1286 u121 121),(R (R Z2193 u47 47) u59 59),Z3434⟩,⟨Z560,Z1446,Z2329,Z3735⟩,⟨(R u80 Z807 80),(R u34 (R u1 Z1669 1) 34),(R (R u115 Z2645 115) u119 119),Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4045 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),(R u103 Z2042 103),Z3117⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1334 82),Z2228,Z3498⟩,⟨Z621,(R Z1495 u95 95),Z2356,Z3794⟩,⟨(R u80 Z823 80),(R u115 Z1782 115),(R u55 Z2712 55),Z3954⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4068,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1161 88),Z2086,Z3208⟩,⟨Z504,(R Z1392 u95 95),Z2257,Z3591⟩,⟨Z652,Z1516,Z2377,Z3861⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1829 98),(R u63 (R u55 Z2808 55) 63),Z3974⟩⟩,⟨⟨⟨Z314,Z4114,Z314,Z314⟩,(R u88 Z1231 88),(R u34 Z2135 34),Z3321⟩,⟨Z541,Z1425,Z2276,Z3641⟩,⟨(R Z695 u16 16),Z1547,(R Z2511 u51 51),Z3903⟩,⟨(R u115 Z952 115),(R u34 Z1912 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4029 u117 117),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1038,(R (R (R u103 Z2008 103) u111 111) u119 119),(R u127 (R u115 Z3061 115) 127)⟩,⟨⟨(R u1 Z408 1),(R Z4144 u117 117),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1297 18),Z2205,Z3451⟩,⟨Z564,(R (R Z1469 u31 31) u61 61),Z2333,Z3745⟩,⟨(R u80 Z811 80),(R u98 Z1735 98),(R u115 Z2678 115),Z3936⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4050,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),(R u103 Z2046 103),(R Z3122 u128 128)⟩,⟨(R u65 Z452 65),Z1344,Z2232,Z3536⟩,⟨Z630,Z1500,Z2361,Z3833⟩,⟨(R u80 Z827 80),(R u115 Z1792 115),Z2755,Z3960⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4072,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u88 Z1211 88),Z2103,Z3222⟩,⟨Z518,Z1399,Z2262,Z3613⟩,⟨Z657,Z1530,Z2381,Z3868⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2859,Z3980⟩⟩,⟨⟨⟨(R u103 Z336 103),(R Z4119 u117 117),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1235,(R u98 Z2151 98),Z3328⟩,⟨Z545,Z1430,(R (R Z2302 u47 47) u61 61),Z3661⟩,⟨Z724,Z1606,(R u34 (R u18 Z2561 18) 34),(R Z3913 u117 117)⟩,⟨(R u115 Z963 115),(R u34 Z1924 34),(R u57 Z2968 57),(R Z4008 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4015,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),(R u98 Z1942 98),Z3003⟩,⟨⟨(R u103 Z344 103),Z4126,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1256,(R u98 Z2160 98),Z3341⟩,⟨Z551,Z1438,Z2319,Z3718⟩,⟨(R u80 Z751 80),(R u88 Z1643 88),(R u115 Z2628 115),Z3921⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4035,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1063,Z2026,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u1 Z424 1),Z4151,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1319 82),(R Z2218 u111 111),Z3463⟩,⟨(R u80 Z597 80),Z1480,Z2341,Z3762⟩,⟨(R u80 Z816 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2690,Z3944⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4057,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1129,Z2055,(R (R Z3175 u117 117) u121 121)⟩,⟨Z486,Z1369,Z2247,Z3575⟩,⟨Z643,Z1506,Z2367,Z3842⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),Z2794,Z3965⟩⟩,⟨⟨⟨Z277,Z4081,Z277,Z277⟩,(R u88 Z1216 88),(R (R Z2116 u97 97) u121 121),(R Z3227 u128 128)⟩,⟨Z525,Z1407,Z2269,Z3619⟩,⟨Z664,Z1536,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3879⟩,⟨(R u82 Z914 82),(R Z1875 u39 39),(R u88 Z2898 88),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4019,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R u98 Z1950 98),(R Z3012 u121 121)⟩,⟨⟨Z353,Z4132,Z353,Z353⟩,Z1273,Z2174,Z3418⟩,⟨Z557,Z1442,(R Z2325 u111 111),Z3726⟩,⟨(R u80 Z804 80),(R u34 (R u1 Z1663 1) 34),(R (R u115 Z2641 115) u119 119),Z3925⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1081 18),(R u103 Z2039 103),Z3101⟩,⟨⟨(R u65 Z440 65),(R Z4161 u117 117),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1329 82),Z2223,Z3489⟩,⟨(R u80 Z610 80),Z1490,Z2345,Z3773⟩,⟨(R u80 Z820 80),(R u115 (R u103 Z1778 103) 115),(R u55 Z2703 55),Z3950⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4063,(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1150 u24 24) u31 31),(R u57 Z2070 57),(R (R Z3199 u61 61) u64 64)⟩,⟨Z497,Z1381,Z2254,Z3586⟩,⟨Z648,Z1510,Z2371,Z3858⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R Z2801 u117 117),Z3971⟩⟩,⟨⟨⟨Z302,Z4095,Z302,Z302⟩,(R u88 Z1226 88),(R u34 Z2125 34),Z3317⟩,⟨Z531,Z1421,Z2273,Z3635⟩,⟨Z690,Z1542,(R u80 Z2479 80),Z3900⟩,⟨Z948,(R (R Z1903 u97 97) u117 117),(R u57 Z2922 57),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4025,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1012 82),(R u103 Z1997 103),(R u127 (R u115 Z3049 115) 127)⟩,⟨⟨(R u88 Z395 88),Z4139,(R u88 Z395 88),(R u88 Z395 88)⟩,(R Z1287 u121 121),(R (R Z2195 u47 47) u59 59),Z3437⟩,⟨Z561,Z1447,Z2330,Z3737⟩,⟨(R u80 Z808 80),(R u34 Z1714 34),(R (R u115 Z2646 115) u119 119),Z3931⟩⟩,⟨⟨⟨Z146,Z4046,Z146,Z146⟩,(R u18 Z1095 18),(R u103 Z2043 103),(R Z3118 u128 128)⟩,⟨(R u65 Z447 65),Z1337,Z2229,Z3505⟩,⟨Z622,(R Z1496 u95 95),Z2357,Z3799⟩,⟨(R u80 Z824 80),(R u115 (R u103 Z1789 103) 115),(R u55 Z2713 55),(R Z3956 u117 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4069,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1167,Z2091,Z3211⟩,⟨(R Z510 u66 66),(R Z1393 u95 95),Z2258,Z3593⟩,⟨Z653,Z1527,Z2378,Z3863⟩,⟨(R u82 Z901 82),(R u98 Z1836 98),(R u63 (R u55 Z2815 55) 63),(R Z3976 u117 117)⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4115,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u88 Z1232 88),(R u34 Z2137 34),Z3323⟩,⟨Z542,Z1426,(R (R Z2297 u47 47) u61 61),Z3642⟩,⟨(R u80 Z701 80),Z1549,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3907⟩,⟨Z960,(R u34 Z1916 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4030,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1043,(R (R (R u103 Z2009 103) u111 111) u119 119),(R u127 (R u115 Z3062 115) 127)⟩,⟨⟨(R u1 Z411 1),Z4145,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1299 18),Z2211,Z3452⟩,⟨Z565,(R (R Z1470 u31 31) u61 61),Z2336,Z3756⟩,⟨(R u80 Z812 80),(R u98 Z1736 98),(R u115 Z2679 115),Z3938⟩⟩,⟨⟨⟨Z194,Z4051,Z194,Z194⟩,(R u88 (R u82 Z1113 82) 88),(R u103 Z2047 103),(R Z3123 u128 128)⟩,⟨Z455,(R (R Z1363 u31 31) u59 59),Z2233,Z3553⟩,⟨Z632,Z1501,Z2362,Z3835⟩,⟨(R u80 Z828 80),Z1799,Z2761,Z3961⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4074 u117 117),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u88 Z1212 88),(R (R Z2111 u97 97) u121 121),Z3223⟩,⟨Z519,Z1400,Z2265,Z3614⟩,⟨Z658,Z1532,Z2435,Z3873⟩,⟨(R u82 Z907 82),Z1850,(R u55 Z2860 55),Z3981⟩⟩,⟨⟨⟨Z340,Z4120,Z340,Z340⟩,(R u57 Z1239 57),(R u98 Z2152 98),Z3331⟩,⟨Z546,Z1432,Z2307,Z3670⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1628 u24 24) u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3914⟩,⟨Z964,(R u98 Z1932 98),(R u57 Z2971 57),Z4009⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
